# Analysis and differential equations

The four books cover real analysis, several complex variables, partial differential equations and ordinary differential equations. Each entry links the statement, its argument and the corresponding Lean declarations. The source maps provide titles and statements in English and Chinese.

| Volume | Pages | Original entries | Supporting entries | Lean declarations | Definition values | Files |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [AN-01 · Real Variables and One-Variable Analysis](notes/AN-01/AN-01.pdf) | 66 | 71 | 31 | 332 | 46 | [LaTeX](notes/AN-01/AN-01-latex.zip) · [Map](notes/AN-01/reviewed-source-map.json) |
| [AN-05 · Several Complex Variables and Analytic Spaces](notes/AN-05/AN-05.pdf) | 149 | 78 | 143 | 732 | 326 | [LaTeX](notes/AN-05/AN-05-latex.zip) · [Map](notes/AN-05/reviewed-source-map.json) |
| [EQ-01 · Partial Differential Equations](notes/EQ-01/EQ-01.pdf) | 149 | 107 | 123 | 685 | 220 | [LaTeX](notes/EQ-01/EQ-01-latex.zip) · [Map](notes/EQ-01/reviewed-source-map.json) |
| [EQ-02 · Ordinary Differential Equations](notes/EQ-02/EQ-02.pdf) | 129 | 106 | 88 | 604 | 130 | [LaTeX](notes/EQ-02/EQ-02-latex.zip) · [Map](notes/EQ-02/reviewed-source-map.json) |

## Using the formal results

To use all four books, add `import MathGenome.AnalysisRealComplexPDEODE`. To use one book and its dependencies, choose one of the examples below.

### AN-01 · Conditional completeness of the real order

[AN01-C01-01](notes/AN-01/AN-01.pdf#page=7)

```lean
import MathGenome.AnalysisRealComplexPDEODE.Topics.FourVolumes.AN01

#check FourVolumes.AN01.realSupremumBounds
```

### AN-05 · Local pluriharmonic potentials

[AN05-C04-PLURIHARMONIC](notes/AN-05/AN-05.pdf#page=26)

```lean
import MathGenome.AnalysisRealComplexPDEODE.Topics.FourVolumes.AN05

#check FourVolumes.AN05.pluriharmonic
```

### EQ-01 · Brezzi stability

[EQ01-C07-07](notes/EQ-01/EQ-01.pdf#page=49)

```lean
import MathGenome.AnalysisRealComplexPDEODE.Topics.FourVolumes.EQ01

#check FourVolumes.EQ01.C07_07.brezzi
```

### EQ-02 · A polygon with changing velocities

[EQ02-D03-09](notes/EQ-02/EQ-02.pdf#page=72)

```lean
import MathGenome.AnalysisRealComplexPDEODE.Topics.FourVolumes.EQ02

#check FourVolumes.EQ02.D03_09.relativeLimit
```

## Following the references

In the [four-book archive](https://github.com/Xuanxuan-Zhao/MathGenome/releases/download/v0.56.0/MathGenome-Analysis-Equations-Notes-v0.56.0.zip), find an identifier in `index.tsv`. It gives statement, proof and declaration-index page numbers, counted from the first PDF page. Look up the same identifier in `bindings.tsv` for each implementation and specification. The `value` column identifies definitions with a separate value specification.

For reusable public names, use the `actual` column in `bindings.tsv`. The common format includes `supplementary.tsv`, which has no extra declaration rows for these volumes.

To rebuild a book, extract its LaTeX ZIP into a separate folder and run `pdflatex main.tex` three times there. Keep the four published PDFs in one folder under their supplied names to follow links between books.
