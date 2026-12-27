# Four analysis volumes

Each volume connects the arguments in the text to their Lean counterparts. The four books retain all 334 original identifiers. An additional 327 entries cover definitions, constructions and intermediate results used in the proofs.

| Volume | Subject | Original entries | Formal targets | Lean bindings | Definition values checked | Index |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| [AN-03](notes/AN-03/AN-03.pdf) | Measure, Integration, and Real-Function Theory | 91 | 138 | 533 | 66 | [Source map](notes/AN-03/reviewed-source-map.json) |
| [AN-07](notes/AN-07/AN-07.pdf) | Topological Vector Spaces and Functional Analysis | 81 | 158 | 386 | 57 | [Source map](notes/AN-07/reviewed-source-map.json) |
| [AN-08](notes/AN-08/AN-08.pdf) | Structure and Geometry of Banach Spaces | 91 | 184 | 400 | 74 | [Source map](notes/AN-08/reviewed-source-map.json) |
| [AN-11](notes/AN-11/AN-11.pdf) | Distributions, Generalized Functions, and Function Spaces | 71 | 181 | 589 | 178 | [Source map](notes/AN-11/reviewed-source-map.json) |
| Total | | 334 | 661 | 1,908 | 375 | |

## Use the results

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

## Verification scope

The joint build used Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The full check covered 31,957 modules and 91,786 registered declarations, including 91,763 specification comparisons. Incremental kernel verification reused evidence for unchanged inputs. The permitted axioms were `Classical.choice`, `Quot.sound` and `propext`.

An additional joint check brought together the four analysis books, the three geometry books and both parts of *No Invariant Line Fields*. It checked 9,852 type correspondences, 3,065 definition values and the transitive axioms of 9,854 declarations. Separate downstream projects exercised the shared import and the four individual imports.

All five final automated reviews of the analysis project accepted the 661 targets. A separate editorial review compared each entry with its Lean statements and checked the arguments under the stated prerequisites. The reviewers revisited 75 entries after revisions. The kernel checks the formal declarations. The comparison with the mathematics in the lecture text is a separate judgment.

## Attribution and reuse

The four volumes credit their mathematical sources in their bibliographies. The project's original lecture text and LaTeX sources are available under [CC BY 4.0](../LICENSES/CC-BY-4.0.txt), and its Lean code is available under [Apache 2.0](../LICENSES/Apache-2.0.txt). See [third-party notices](../THIRD_PARTY_NOTICES.md) for material governed by other terms.
