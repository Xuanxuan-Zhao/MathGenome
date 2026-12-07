# Building GEO-01-01

Extract the LaTeX ZIP. In the extracted directory, use TeX Live 2026 and run the following in PowerShell.

```powershell
$env:SOURCE_DATE_EPOCH = '1796428800'
$env:FORCE_SOURCE_DATE = '1'
foreach ($pass in 1..3) {
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode GEO-01-01.tex
    if ($LASTEXITCODE -ne 0) { throw "pdfLaTeX failed" }
}
```

Keep the companion `GEO-01-02.pdf` beside the rebuilt PDF to follow the cross-volume references.
