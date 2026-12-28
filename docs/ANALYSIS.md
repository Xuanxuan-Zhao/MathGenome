# Analysis volumes

The [lecture directory](NOTES.md) lists the PDFs and LaTeX sources. The two groups below have separate Lean imports.

## Calculus, complex analysis, operator theory and variational methods · v0.54.0

The four new books retain the edition number v0.53.0 on their covers. Their first public release is v0.54.0. Use `v0.54.0` when pinning the Lean dependency.

The books retain 312 original entries. The other 322 formal targets cover definitions, constructions and supporting results. A single entry can correspond to several Lean declarations.

| Book (PDF) | Original entries | Formal targets | Lean bindings | Values checked | Source map |
| --- | ---: | ---: | ---: | ---: | --- |
| [AN-02 · Multivariable and Banach-Space Calculus](notes/AN-02/AN-02.pdf) | 69 | 102 | 355 | 65 | [JSON](notes/AN-02/reviewed-source-map.json) |
| [AN-04 · One-Complex-Variable Function Theory](notes/AN-04/AN-04.pdf) | 67 | 157 | 485 | 118 | [JSON](notes/AN-04/reviewed-source-map.json) |
| [AN-09 · Operator, Spectral, and Unbounded-Operator Theory](notes/AN-09/AN-09.pdf) | 87 | 169 | 454 | 94 | [JSON](notes/AN-09/reviewed-source-map.json) |
| [AN-17 · Variational Methods and Nonlinear Functional Analysis](notes/AN-17/AN-17.pdf) | 89 | 206 | 427 | 83 | [JSON](notes/AN-17/reviewed-source-map.json) |
| Total | 312 | 634 | 1,721 | 360 | |

### Imports and examples

To use the four books together, import `MathGenome.AnalysisCalculusComplexSpectralVariational`. To use a single book, choose the corresponding line below.

```lean
-- AN-02
import MathGenome.AnalysisCalculusComplexSpectralVariational.Topics.FourVolumeAnalysis.AN02
-- AN-04
import MathGenome.AnalysisCalculusComplexSpectralVariational.Topics.FourVolumeAnalysis.AN04
-- AN-09
import MathGenome.AnalysisCalculusComplexSpectralVariational.Topics.FourVolumeAnalysis.AN09
-- AN-17
import MathGenome.AnalysisCalculusComplexSpectralVariational.Topics.FourVolumeAnalysis.AN17
```

For example, after building the library, save these lines as `Example.lean` in your project and run `lake env lean Example.lean`. Lean will print the type of the declaration.

```lean
import MathGenome.AnalysisCalculusComplexSpectralVariational.Topics.FourVolumeAnalysis.AN02

#check FourVolumeAnalysis.AN02.banach_inverse_function
```

| Entry | Topic | Example declaration |
| --- | --- | --- |
| [AN02-D01-01 · p. 23](notes/AN-02/AN-02.pdf#page=23) | Inverse function theorem in Banach spaces | [`FourVolumeAnalysis.AN02.banach_inverse_function`](../MathGenome/Internal/AnalysisCalculusComplexSpectralVariational/FourVolumeAnalysis/AN02/D01_01.lean#L7) |
| [AN04-C05-04 · p. 23](notes/AN-04/AN-04.pdf#page=23) | Mergelyan's theorem for connected complement | [`FourVolumeAnalysis.AN04.C05_04.mergelyan`](../MathGenome/Internal/AnalysisCalculusComplexSpectralVariational/FourVolumeAnalysis/AN04/C05_04.lean#L13) |
| [AN09-D01-04 · p. 56](notes/AN-09/AN-09.pdf#page=56) | Kato–Rellich with the domain specified | [`FourVolumeAnalysis.AN09.katoRellich`](../MathGenome/Internal/AnalysisCalculusComplexSpectralVariational/FourVolumeAnalysis/AN09/D01_04.lean#L31) |
| [AN17-C03-01 · p. 15](notes/AN-17/AN-17.pdf#page=15) | Biconjugation and equality in Fenchel's inequality | [`FourVolumeAnalysis.AN17.fenchel_moreau`](../MathGenome/Internal/AnalysisCalculusComplexSpectralVariational/FourVolumeAnalysis/AN17/C03_01.lean#L10) |

The entry links open the relevant PDFs. The declaration links point to the Lean sources. For every entry, the source map records the statement, the proof or definition, the corresponding declarations and their expected types. It also records expected definition values where available. Page numbers count from the first page of the PDF.

### Verification in the combined release

The [combined verification](TOPOLOGY.md#verification-in-the-combined-release) covers these books alongside the topology volumes. The nine supplementary declarations for AN-04 and AN-09 are listed separately in the download.

## Measure theory, functional analysis, Banach spaces and distributions · v0.52.0

Each volume connects the arguments in the text to their Lean counterparts. The four books retain all 334 original identifiers. An additional 327 entries cover definitions, constructions and intermediate results used in the proofs.

| Volume | Subject | Original entries | Formal targets | Lean bindings | Definition values checked | Index |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| [AN-03](notes/AN-03/AN-03.pdf) | Measure, Integration, and Real-Function Theory | 91 | 138 | 533 | 66 | [Source map](notes/AN-03/reviewed-source-map.json) |
| [AN-07](notes/AN-07/AN-07.pdf) | Topological Vector Spaces and Functional Analysis | 81 | 158 | 386 | 57 | [Source map](notes/AN-07/reviewed-source-map.json) |
| [AN-08](notes/AN-08/AN-08.pdf) | Structure and Geometry of Banach Spaces | 91 | 184 | 400 | 74 | [Source map](notes/AN-08/reviewed-source-map.json) |
| [AN-11](notes/AN-11/AN-11.pdf) | Distributions, Generalized Functions, and Function Spaces | 71 | 181 | 589 | 178 | [Source map](notes/AN-11/reviewed-source-map.json) |
| Total | | 334 | 661 | 1,908 | 375 | |

### Use the results

To import the four volumes together, put the following line at the start of a Lean file.

```lean
import MathGenome.MeasureFunctionalBanachDistributions
```

For a smaller import, select the module for a single volume. For example, this file checks a declaration from AN-08.

```lean
import MathGenome.MeasureFunctionalBanachDistributions.Topics.JointAnalysis.AN08

#check JointAnalysis.AN08.C01_01.goldstine_and_reflexive_ball
```

The other three modules end in `AN03`, `AN07` and `AN11`. The [lecture directory](NOTES.md) provides PDFs and standalone LaTeX sources. Each source map points to the mathematical statement and its proof or definition, the corresponding Lean declaration and the expected type. For definitions with a separate expected value, the map also identifies that value. Page references use the PDF page count.

### Verification scope

The joint build used Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The full check covered 31,957 modules and 91,786 registered declarations, including 91,763 specification comparisons. Incremental kernel verification reused evidence for unchanged inputs. The permitted axioms were `Classical.choice`, `Quot.sound` and `propext`.

An additional joint check brought together the four analysis books, the three geometry books and both parts of *No Invariant Line Fields*. It checked 9,852 type correspondences, 3,065 definition values and the transitive axioms of 9,854 declarations. Separate downstream projects exercised the shared import and the four individual imports.

All five final automated reviews of the analysis project accepted the 661 targets. A separate editorial review compared each entry with its Lean statements and checked the arguments under the stated prerequisites. The reviewers revisited 75 entries after revisions. The kernel checks the formal declarations. The comparison with the mathematics in the lecture text is a separate judgment.

## Attribution and reuse

The eight volumes credit their mathematical sources in their bibliographies. The project's original lecture text and LaTeX sources are available under [CC BY 4.0](../LICENSES/CC-BY-4.0.txt), and its Lean code is available under [Apache 2.0](../LICENSES/Apache-2.0.txt). See [third-party notices](../THIRD_PARTY_NOTICES.md) for material governed by other terms.
