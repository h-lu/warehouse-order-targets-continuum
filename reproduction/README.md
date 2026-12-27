# Reproducing *From one warehouse order target to a continuum*

The 39-page article and four-page supplement, their complete modular TeX sources, and the finite mathematical verification programs and transcripts included here are the exact published scientific files. The public archive is a clean distribution of these files and newly written distribution documentation, rather than an archive of the manuscript's development history.

## Verification

```sh
sha256sum --check --strict SHA256SUMS
python3 -B tools/check_edits.py | diff -u evidence/editorial-checks.txt -
bash tools/build.sh
```

The finite tests verify the disclosure and author credits in both sources and PDFs, 120 generated-tail windows, 2,080 rounding inputs, and 20 exact rational quotients. The build uses four pdfLaTeX passes per document in a clean directory, checks the logs and compares the output byte for byte with the supplied PDFs.

Two additional independent finite calculation sets are preserved with their original reference transcripts:

```sh
python3 -B tools/check_revision.py | diff -u evidence/revision-checks.txt -
python3 -B evidence/mainline-checks.py | diff -u evidence/mainline-checks.txt -
```

These check explicit feasible histories and arithmetic comparisons. The main theorems and the lead-time asymptotics are proved analytically in the documents.

The reference environment used Bash 5.3.9, Python 3.14.4 (standard library; Python 3.10 or later), Poppler 26.01.0 and pdfTeX 1.40.28 (TeX Live 2025/Debian). Requirements include ordinary shell utilities, pdflatex, pdftotext, LaTeX article, T1 and Latin Modern, amsmath, amssymb, amsthm, microtype, hyperref and cleveref. PDF binary identity can depend on TeX versions and fonts.

## Deterministic package

```sh
python3 -B tools/package.py
```

This creates a gzip-compressed USTAR archive under `.work/` from exactly the named public manifest entries, with fixed member order, metadata and timestamp. Compare its printed SHA-256 to the detached archive digest. No review files or private source history are required.

The [license](LICENSE.md) applies to the article, supplement and their LaTeX sources.
