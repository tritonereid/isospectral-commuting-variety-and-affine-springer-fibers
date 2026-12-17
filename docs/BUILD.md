# Building and archiving a draft

Run `latexmk -pdf -no-shell-escape fiberv98.tex` at the repository root to compile version 98 with pdfLaTeX. All references are included in the source. For a later version, use the filename linked in the [README](../README.md).

## New draft

1. With the working tree clean, run `python3 scripts/bump_version.py --dry-run` to check the next number. Run it again without `--dry-run` to rename the TeX file and update the draft number, PDF and source links, and citations.
2. Edit the new TeX file and run latexmk on it. Check the new PDF, README page count, and source line links. Remove the old root PDF once the new one is ready.
3. Commit the source, compiled PDF, version, and metadata together.

GitHub Actions compiles pushes and pull requests. After a successful build on the default branch, it updates the reading copy and creates a release for each new draft number. Its tag preserves the matching TeX and PDF. Existing releases remain unchanged.
