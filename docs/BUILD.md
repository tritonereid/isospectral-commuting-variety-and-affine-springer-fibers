# Building and archiving a draft

To compile the current draft with pdfLaTeX, run this command at the repository root.

```sh
latexmk -no-shell-escape -pdf -outdir=build "fiberv$(cat VERSION).tex"
```

The source includes the bibliography. The compiled PDF is in `build/`.

## New draft

1. Run `python3 scripts/bump_version.py --dry-run` to check the next number. Run the same command without `--dry-run` to copy the current TeX file and update the version, links and citations.
2. Edit the new source and compile it. Check the page count and the links to individual statements in the [README](../README.md).
3. Commit the new source, `VERSION`, README and citations. Keep all previous numbered TeX and PDF files at their original paths.

GitHub Actions compiles the source on each push. On the default branch it adds the compiled PDF to the repository and publishes a Release for the new version. The tag records the matching TeX and PDF. Previous releases stay unchanged.

For a permanent download link use `releases/download/vN/fibervN.pdf`, replacing both occurrences of `N` with the draft number.
