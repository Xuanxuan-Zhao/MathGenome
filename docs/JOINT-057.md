# Analysis and geometry

Choose a PDF to read a result or its proof. In the nine new books, the source map connects each identifier to its text, PDF page, proof or construction, and Lean declarations. The 42 revised books below use their own lists of results and references.

| Volume | Pages | Original results | Formal targets | Lean declarations | Source |
| --- | ---: | ---: | ---: | ---: | --- |
| [AN-13 · Approximation Theory and Orthogonal Expansions](notes/AN-13/AN-13.pdf) | 111 | 82 | 176 | 435 | [LaTeX](notes/AN-13/AN-13-latex.zip) · [Map](notes/AN-13/reviewed-source-map.json) |
| [AN-14 · Special Functions](notes/AN-14/AN-14.pdf) | 107 | 66 | 175 | 454 | [LaTeX](notes/AN-14/AN-14-latex.zip) · [Map](notes/AN-14/reviewed-source-map.json) |
| [AN-15 · Asymptotic and Perturbation Analysis](notes/AN-15/AN-15.pdf) | 78 | 54 | 117 | 235 | [LaTeX](notes/AN-15/AN-15-latex.zip) · [Map](notes/AN-15/reviewed-source-map.json) |
| [AN-19 · Microlocal and Pseudodifferential Analysis](notes/AN-19/AN-19.pdf) | 140 | 70 | 251 | 908 | [LaTeX](notes/AN-19/AN-19-latex.zip) · [Map](notes/AN-19/reviewed-source-map.json) |
| [AN-16 · Integral Transforms and Integral Geometry](notes/AN-16/AN-16.pdf) | 85 | 49 | 137 | 508 | [LaTeX](notes/AN-16/AN-16-latex.zip) · [Map](notes/AN-16/reviewed-source-map.json) |
| [AN-18-01 · Geometric Measure Theory · Volume 1](notes/AN-18-01/AN-18-01.pdf) | 78 | 37 | 143 | 521 | [LaTeX](notes/AN-18-01/AN-18-01-latex.zip) · [Map](notes/AN-18-01/reviewed-source-map.json) |
| [AN-18-02 · Geometric Measure Theory · Volume 2](notes/AN-18-02/AN-18-02.pdf) | 95 | 44 | 167 | 434 | [LaTeX](notes/AN-18-02/AN-18-02-latex.zip) · [Map](notes/AN-18-02/reviewed-source-map.json) |
| [AN-20 · Optimal Transport and Wasserstein Geometry](notes/AN-20/AN-20.pdf) | 116 | 69 | 210 | 520 | [LaTeX](notes/AN-20/AN-20-latex.zip) · [Map](notes/AN-20/reviewed-source-map.json) |
| [GEO-04 · Convex and Discrete Geometry](notes/GEO-04/GEO-04.pdf) | 123 | 60 | 206 | 638 | [LaTeX](notes/GEO-04/GEO-04-latex.zip) · [Map](notes/GEO-04/reviewed-source-map.json) |

## Lean imports

Use the appropriate module in your Lean source file. A declaration’s file path gives its defining module. The public imports below also load the supporting results.

```lean
import MathGenome.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms
import MathGenome.PC2GeometryTransportA056
import MathGenome.NotesSupplements057
import MathGenome.Review057
```

AN16-DAMPING is a background example on absolute inversion. It has no separate formal target.

## Building the books

Extract each source ZIP into its own directory and retain the supplied style file. Use pdfLaTeX three times on `main.tex` for the nine new books. For the earlier books use the filename in the following table. Keep PDFs from the same series together to follow cross-volume links.

| Earlier volume | Pages | LaTeX entry |
| --- | ---: | --- |
| [D03 · Single-variable analysis](notes/D03/D03.pdf) | 184 | [D03.tex](notes/D03/D03-latex.zip) |
| [D04 · Multivariable analysis](notes/D04/D04.pdf) | 129 | [D04.tex](notes/D04/D04-latex.zip) |
| [D05 · Linear algebra](notes/D05/D05.pdf) | 166 | [D05.tex](notes/D05/D05-latex.zip) |
| [D07 · Abstract algebra](notes/D07/D07.pdf) | 272 | [D07.tex](notes/D07/D07-latex.zip) |
| [D10 · Point-set topology](notes/D10/D10.pdf) | 114 | [D10.tex](notes/D10/D10-latex.zip) |
| [D11 · Real analysis](notes/D11/D11.pdf) | 166 | [D11.tex](notes/D11/D11-latex.zip) |
| [D12 · Complex analysis](notes/D12/D12.pdf) | 149 | [D12.tex](notes/D12/D12-latex.zip) |
| [D13 · ODEs and dynamical systems](notes/D13/D13.pdf) | 129 | [D13.tex](notes/D13/D13-latex.zip) |
| [D16 · Functional analysis](notes/D16/D16.pdf) | 494 | [D16.tex](notes/D16/D16-latex.zip) |
| [P1-02 · Fourier analysis and Sobolev spaces](notes/P1-02/P1-02.pdf) | 83 | [P1-02.tex](notes/P1-02/P1-02-latex.zip) |
| [P1-03 · Algebra Core](notes/P1-03/P1-03.pdf) | 94 | [P1-03.tex](notes/P1-03/P1-03-latex.zip) |
| [P1-04 · Smooth manifolds and differential geometry](notes/P1-04/P1-04.pdf) | 99 | [P1-04.tex](notes/P1-04/P1-04-latex.zip) |
| [P1-05 · Probability foundations](notes/P1-05/P1-05.pdf) | 77 | [P1-05.tex](notes/P1-05/P1-05-latex.zip) |
| [P1-06 · Variational methods, convex analysis, and basic optimality](notes/P1-06/P1-06.pdf) | 94 | [P1-06.tex](notes/P1-06/P1-06-latex.zip) |
| [P2-01 · Classical and weak linear PDE](notes/P2-01/P2-01.pdf) | 93 | [P2-01.tex](notes/P2-01/P2-01-latex.zip) |
| [P2-02 · Algebraic topology and Riemannian geometry](notes/P2-02/P2-02.pdf) | 111 | [P2-02.tex](notes/P2-02/P2-02-latex.zip) |
| [P2-04 · Finite combinatorics](notes/P2-04/P2-04.pdf) | 73 | [P2-04.tex](notes/P2-04/P2-04-latex.zip) |
| [P2-05 · Extremal methods, networks, and matroid optimization](notes/P2-05/P2-05.pdf) | 53 | [P2-05.tex](notes/P2-05/P2-05-latex.zip) |
| [P2-06 · Foundations of numerical analysis](notes/P2-06/P2-06.pdf) | 67 | [P2-06.tex](notes/P2-06/P2-06-latex.zip) |
| [P2-07 · Discrete Markov chains and martingales](notes/P2-07/P2-07.pdf) | 53 | [P2-07.tex](notes/P2-07/P2-07-latex.zip) |
| [ALG-01 · Symmetric powers and Witt theory](notes/ALG-01/ALG-01.pdf) | 16 | [ALG-01.tex](notes/ALG-01/ALG-01-latex.zip) |
| [ALG-02 · Group theory supplement](notes/ALG-02/ALG-02.pdf) | 25 | [ALG-02.tex](notes/ALG-02/ALG-02-latex.zip) |
| [ALG-03 · Rings, Modules, and Associative Algebras](notes/ALG-03/ALG-03.pdf) | 29 | [ALG-03.tex](notes/ALG-03/ALG-03-latex.zip) |
| [ALG-04 · Advanced Field Theory](notes/ALG-04/ALG-04.pdf) | 29 | [ALG-04.tex](notes/ALG-04/ALG-04-latex.zip) |
| [ALG-04-D · Topics in Field and Galois Theory](notes/ALG-04-D/ALG-04-D.pdf) | 48 | [ALG-04-D.tex](notes/ALG-04-D/ALG-04-D-latex.zip) |
| [ALG-05 · Advanced Commutative Algebra](notes/ALG-05/ALG-05.pdf) | 94 | [ALG-05.tex](notes/ALG-05/ALG-05-latex.zip) |
| [ALG-05-D · Topics in Commutative Algebra](notes/ALG-05-D/ALG-05-D.pdf) | 81 | [ALG-05-D.tex](notes/ALG-05-D/ALG-05-D-latex.zip) |
| [ALG-06 · Universal Algebra (Core)](notes/ALG-06/ALG-06.pdf) | 63 | [ALG-06.tex](notes/ALG-06/ALG-06-latex.zip) |
| [ALG-06-D · Topics in Universal Algebra](notes/ALG-06-D/ALG-06-D.pdf) | 115 | [ALG-06-D.tex](notes/ALG-06-D/ALG-06-D-latex.zip) |
| [ALG-07 · Advanced Finite Group Representation Theory](notes/ALG-07/ALG-07.pdf) | 36 | [ALG-07.tex](notes/ALG-07/ALG-07-latex.zip) |
| [ALG-07-D · Topics in Representation Theory](notes/ALG-07-D/ALG-07-D.pdf) | 75 | [ALG-07-D.tex](notes/ALG-07-D/ALG-07-D-latex.zip) |
| [ALG-08 · Lie Algebras and Finite-Dimensional Representations](notes/ALG-08/ALG-08.pdf) | 100 | [ALG-08.tex](notes/ALG-08/ALG-08-latex.zip) |
| [ALG-08-D · Topics in Lie Theory](notes/ALG-08-D/ALG-08-D.pdf) | 40 | [ALG-08-D.tex](notes/ALG-08-D/ALG-08-D-latex.zip) |
| [ALG-09 · Linear Algebraic Groups](notes/ALG-09/ALG-09.pdf) | 352 | [ALG-09.tex](notes/ALG-09/ALG-09-latex.zip) |
| [ALG-10 · Advanced Homological Algebra](notes/ALG-10/ALG-10.pdf) | 86 | [ALG-10.tex](notes/ALG-10/ALG-10-latex.zip) |
| [ALG-10-D · Topics in Homological Algebra](notes/ALG-10-D/ALG-10-D.pdf) | 84 | [ALG-10-D.tex](notes/ALG-10-D/ALG-10-D-latex.zip) |
| [ALG-11-01 · Algebraic K-Theory](notes/ALG-11-01/ALG-11-01.pdf) | 95 | [ALG-11-01.tex](notes/ALG-11-01/ALG-11-01-latex.zip) |
| [AN-06-01 · Classical Fourier Methods and Core Estimates](notes/AN-06-01/AN-06-01.pdf) | 69 | [AN-06-01.tex](notes/AN-06-01/AN-06-01-latex.zip) |
| [AN-06-02 · Time–Frequency, Group Fourier Analysis, and Further Estimates](notes/AN-06-02/AN-06-02.pdf) | 63 | [AN-06-02.tex](notes/AN-06-02/AN-06-02-latex.zip) |
| [GEO-01-01 · Foundations of Algebraic Geometry](notes/GEO-01-01/GEO-01-01.pdf) | 121 | [GEO-01-01.tex](notes/GEO-01-01/GEO-01-01-latex.zip) |
| [GEO-01-02 · Part A](notes/GEO-01-02/GEO-01-02.pdf) | 219 | [GEO-01-02.tex](notes/GEO-01-02/GEO-01-02-latex.zip) |
| [GEO-06 · Smooth Manifolds and Manifold Calculus](notes/GEO-06/GEO-06.pdf) | 87 | [GEO-06.tex](notes/GEO-06/GEO-06-latex.zip) |

Use the [unit index](notes/legacy-057/units.tsv) and the [guide to the earlier volumes](notes/legacy-057/README.md) to find their Lean references. The [complete lecture index](NOTES.md) includes the other subjects in the library.
