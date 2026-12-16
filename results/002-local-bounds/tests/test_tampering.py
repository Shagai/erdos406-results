"""Corrupt a witness, a boundary and two transcripts without touching the originals."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import certificate, check_boundary, check_witnesses

DATA = certificate.HERE/"certificates"


class CertificateChecks(unittest.TestCase):
    def bad_example(self, filename, validator, change):
        lines=(DATA/filename).read_text(encoding="ascii").splitlines()
        original=lines[1].split("\t")
        replacement=change(original.copy())
        self.assertNotEqual(replacement, original)
        lines[1]="\t".join(replacement)
        with TemporaryDirectory() as work:
            bad=Path(work)/"bad.tsv"
            bad.write_text("\n".join(lines)+"\n", encoding="ascii")
            with redirect_stdout(StringIO()), self.assertRaises(ValueError):
                validator(bad)

    def test_exponent_parity(self):
        self.bad_example("witnesses.tsv",check_witnesses.verify,
                         lambda w:w[:2]+[str(int(w[2])+1)]+w[3:])

    def test_offset_outside_window(self):
        self.bad_example("witnesses.tsv",check_witnesses.verify,
                         lambda w:w[:3]+["0,2,4,"+w[0],w[-1]])

    def test_carry_substitution(self):
        self.bad_example("boundary.tsv",check_boundary.verify,lambda w:w[:-1]+["0000"])

    def test_root_history(self):
        with TemporaryDirectory() as work:
            dest=Path(work)
            for method in ("units","exponents"):
                (dest/method).mkdir()
                data=(DATA/method/"long.txt").read_text(encoding="ascii")
                if method=="units":
                    row=data.splitlines()[1].split()
                    self.assertEqual(row[2], "1")
                    # Zeroing a late non-leaf count cannot admit the recorded children.
                    row[12]="0"
                    data=data.replace(data.splitlines()[1]," ".join(row),1)
                (dest/method/"long.txt").write_text(data,encoding="ascii")
            with self.assertRaises(ValueError):
                certificate.compare_searches(dest,"long",range(32768))

    def test_ancestor_census(self):
        # These parser fixtures meet the branch-count and coverage identities.
        # Leaves 0 and 3 share a parent. Leaves 0 and 1 force two parents.
        for kind, header in (("units", "parameters 1 1 2 1 3 2"),
                             ("exponents", "exponents 1 1 2 1 3")):
            with self.subTest(kind=kind):
                data = header + "\nroot 0 1 1 2\nleaf 0 0\nleaf 0 3\nend\n"
                args = (kind, 1, 1, 2, 1, 3, 2)
                self.assertEqual(certificate.rows(data, *args)[1], {0, 3})
                with self.assertRaisesRegex(ValueError, "too few live ancestors"):
                    certificate.rows(data.replace("leaf 0 3", "leaf 0 1"), *args)

    def test_drop_last_root(self):
        data=(DATA/"units"/"short.txt").read_text(encoding="ascii")
        damaged=data.split("root 2186 ")[0]+"end\n"
        with self.assertRaises(ValueError):
            certificate.rows(damaged,"units",12,125000,4,19,57,3495)


if __name__=="__main__":
    unittest.main()
