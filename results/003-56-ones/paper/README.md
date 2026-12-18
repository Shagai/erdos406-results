# Manuscript source

The manuscript is [56-ones.tex](56-ones.tex). [56-ones.pdf](56-ones.pdf) was typeset with pdfTeX 1.40.25, TeX Live 2023, on A4. It uses New TX, Source Sans Pro and Inconsolata. Page numbering and cross references require two passes.

From the package root, with the TeX dependencies available locally, build in a new temporary directory.

```sh
out=$(mktemp -d)
export SOURCE_DATE_EPOCH=1797465600 TZ=UTC
for pass in 1 2
do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode \
    -output-directory="$out" paper/56-ones.tex || exit 1
done
printf '%s\n' "$out/56-ones.pdf"
```

The package manifest pins the distributed PDF. Byte identity of a new rendering can depend on the TeX installation. Check the numerical tables in the source with `python3 -IB checks/manuscript.py`.
