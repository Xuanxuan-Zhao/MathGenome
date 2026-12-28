# Topology volumes

Differential topology spans two volumes. The first covers Chapters 1–5. The second continues with Chapters 6–8, including surgery and cobordism. The other two books cover homotopy and obstruction theory, fiber bundles and characteristic classes.

| Book (PDF) | Original entries | Formal targets | Lean bindings | Values checked | Source map |
| --- | ---: | ---: | ---: | ---: | --- |
| [TOP-02-01 · Differential Topology: Core and Further Topics · Volume 1](notes/TOP-02-01/TOP-02-01.pdf) | 57 | 240 | 661 | 186 | [JSON](notes/TOP-02-01/reviewed-source-map.json) |
| [TOP-02-02 · Differential Topology: Core and Further Topics · Volume 2](notes/TOP-02-02/TOP-02-02.pdf) | 46 | 178 | 404 | 116 | [JSON](notes/TOP-02-02/reviewed-source-map.json) |
| [TOP-04 · Homotopy and Obstruction Theory](notes/TOP-04/TOP-04.pdf) | 67 | 221 | 655 | 206 | [JSON](notes/TOP-04/reviewed-source-map.json) |
| [TOP-06 · Fiber Bundles and Characteristic Classes](notes/TOP-06/TOP-06.pdf) | 58 | 240 | 854 | 262 | [JSON](notes/TOP-06/reviewed-source-map.json) |
| Total | 228 | 879 | 2,574 | 770 | |

The 879 targets include 228 original entries and 651 supporting entries. The books also describe 24 shared proof modules. The download lists 27 supplementary declarations separately from the 2,574 bindings.

## Imports and examples

To use the four books together, import `MathGenome.DifferentialTopologyHomotopyBundles`. To use a single book, choose the corresponding line below.

```lean
-- TOP-02-01
import MathGenome.DifferentialTopologyHomotopyBundles.DifferentialTopology
-- TOP-02-02
import MathGenome.DifferentialTopologyHomotopyBundles.CobordismAndSurgery
-- TOP-04
import MathGenome.DifferentialTopologyHomotopyBundles.HomotopyAndObstructions
-- TOP-06
import MathGenome.DifferentialTopologyHomotopyBundles.BundlesAndCharacteristicClasses
```

For example, after building the library, save these lines as `Example.lean` in your project and run `lake env lean Example.lean`. Lean will print the type of the declaration.

```lean
import MathGenome.DifferentialTopologyHomotopyBundles.DifferentialTopology

#check JointTopology.MorseStability.stability
```

| Entry | Topic | Example declaration |
| --- | --- | --- |
| [TOP02-4.9 · p. 46](notes/TOP-02-01/TOP-02-01.pdf#page=46) | Stability of a Morse function with distinct values | [`JointTopology.MorseStability.stability`](../MathGenome/Internal/DifferentialTopologyHomotopyBundles/JointTopology/Differential/C4_9.lean#L255) |
| [TOP02-6-A1 · p. 15](notes/TOP-02-02/TOP-02-02.pdf#page=15) | Geometric cancellation of two consecutive handles | [`JointTopology.Cancellation.cancel`](../MathGenome/Internal/DifferentialTopologyHomotopyBundles/JointTopology/Surgery/C6_A1.lean#L1402) |
| [TOP04-2.8 · p. 22](notes/TOP-04/TOP-04.pdf#page=22) | Absolute and relative Hurewicz theorems | [`JointTopology.Homotopy.C2_8.hurewicz`](../MathGenome/Internal/DifferentialTopologyHomotopyBundles/JointTopology/Homotopy/C2_8.lean#L302) |
| [TOP06-2.14 · p. 34](notes/TOP-06/TOP-06.pdf#page=34) | Whitney formulas | [`JointTopology.Characteristic.whitneyReal`](../MathGenome/Internal/DifferentialTopologyHomotopyBundles/JointTopology/Bundles/C2_14.lean#L1293) |

The entry links open the relevant PDFs. The declaration links point to the Lean sources. For every entry, the source map records the statement, the proof or definition, the corresponding declarations and their expected types. It also records expected definition values where available. Page numbers count from the first page of the PDF.

## Reading and rebuilding the books

The [lecture directory](NOTES.md) links to the PDFs and LaTeX sources. For links between the two differential topology volumes, copy `TOP-02-01.pdf` and `TOP-02-02.pdf` into the same folder. Use a PDF reader that supports links to local files.

To rebuild a book, extract its LaTeX ZIP to its own directory. Run `pdflatex main.tex` three times there and rename `main.pdf` to match the volume code.

## Verification in the combined release

The combined library uses Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The verification covered 96,081 registered declarations, including 96,058 specification comparisons. Incremental kernel checking reused evidence for unchanged inputs. The permitted axioms were `Classical.choice`, `Quot.sound` and `propext`.

A separate check compared 14,147 types and 4,195 definition values and examined the transitive axioms of 14,149 declarations. It covered the topology books, both groups of [analysis books](ANALYSIS.md), three geometry volumes and both parts of *No Invariant Line Fields*.

The remaining topology proofs were completed manually. Independent editorial review compared the statements, hypotheses and arguments in the text with the Lean sources. The Lean kernel checks the formal proofs. Assessing whether a declaration faithfully represents the mathematics in the text requires that separate review.

## Attribution and reuse

Preserve the credits supplied with each volume and identify the title, version, license and any changes. The original lecture text and LaTeX sources are available under [CC BY 4.0](../LICENSES/CC-BY-4.0.txt) and original Lean code under [Apache 2.0](../LICENSES/Apache-2.0.txt). See [third-party notices](../THIRD_PARTY_NOTICES.md) for other material.
