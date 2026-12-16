"""Render just the depth-57 rows. The Lean theorems check the data, not the generator."""
import csv
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
def render():
    with (HERE.parent / 'certificates' / 'starts.tsv').open(encoding='ascii') as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    result = ['import LocalBounds.Engine', '', '-- Generated from certificates/starts.tsv by generate.py.',
              'namespace LocalBounds', '']
    for case, expected in [('short', 260), ('long', 620)]:
        data = [row for row in rows if row['search'] == case and row['depth'] == '57']
        if len(data) != expected:
            raise ValueError(f'{case} has {len(data)} depth-57 rows')
        chunks = []
        for i in range(0, len(data), 20):
            name = f'{case}Part{i // 20}'
            chunks.append(name)
            result.append(f'def {name} : List Entry := [')
            items = []
            for row in data[i:i+20]:
                x = int(row['first_unit'])
                offsets = [int(t) for t in row['offsets_in_powers_of_four'].split(',')]
                items.append(f'  ⟨{x}, {offsets}⟩')
            result += [',\n'.join(items) + ']', '']
        result += [f'def {case}Table : List Entry :=', '  ' + ' ++\n  '.join(chunks), '']
    return '\n'.join([*result, 'end LocalBounds', ''])

if __name__ == '__main__':
    path = HERE / 'LocalBounds' / 'Tables.lean'
    if sys.argv[1:] == ['--check']:
        if path.read_bytes() != render().encode():
            raise SystemExit('Depth-57 tables differ from certificates/starts.tsv')
        print('Depth-57 tables match 260 short and 620 long rows')
    elif len(sys.argv) == 1:
        path.write_text(render(), encoding='utf8')
    else:
        raise SystemExit('usage: python3 generate.py [--check]')
