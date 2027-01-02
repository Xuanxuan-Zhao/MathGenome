# MathGenome v0.58.0

This edition adds eight volumes and 1,089 pages. Each entry links a mathematical statement or construction to its actual Lean declarations. A numbered theorem can require several supporting results, and an entry can bind more than one declaration. Definition values are a subset of the bindings.

| ID | Lecture | Pages | Numbered | Entries | Bindings | Values | Files |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| AN-10 | [Banach and Operator Algebras](notes/AN-10/AN-10.pdf) | 109 | 98 | 225 | 608 | 205 | [TeX](notes/AN-10/AN-10-latex.zip) · [map](notes/AN-10/reviewed-source-map.json) |
| TOP-05 | [Stable Homotopy and Topological K Theory](notes/TOP-05/TOP-05.pdf) | 170 | 55 | 482 | 1,492 | 351 | [TeX](notes/TOP-05/TOP-05-latex.zip) · [map](notes/TOP-05/reviewed-source-map.json) |
| GEO-12 | [Geometric Analysis and Index Theory](notes/GEO-12/GEO-12.pdf) | 187 | 75 | 540 | 1,489 | 372 | [TeX](notes/GEO-12/GEO-12-latex.zip) · [map](notes/GEO-12/reviewed-source-map.json) |
| TOP-08 | [Manifolds and Geometric Topology](notes/TOP-08/TOP-08.pdf) | 164 | 44 | 471 | 1,287 | 198 | [TeX](notes/TOP-08/TOP-08-latex.zip) · [map](notes/TOP-08/reviewed-source-map.json) |
| TOP-01 | [General, Metric, and Uniform Topology](notes/TOP-01/TOP-01.pdf) | 36 | 46 | 73 | 219 | 54 | [TeX](notes/TOP-01/TOP-01-latex.zip) · [map](notes/TOP-01/reviewed-source-map.json) |
| FND-04 | [Proof Theory and Type Theory](notes/FND-04/FND-04.pdf) | 130 | 85 | 239 | 1,358 | 586 | [TeX](notes/FND-04/FND-04-latex.zip) · [map](notes/FND-04/reviewed-source-map.json) |
| FND-05 | [Computability and Effective Mathematics](notes/FND-05/FND-05.pdf) | 135 | 99 | 281 | 1,163 | 429 | [TeX](notes/FND-05/FND-05-latex.zip) · [map](notes/FND-05/reviewed-source-map.json) |
| FND-06 | [Descriptive Set Theory](notes/FND-06/FND-06.pdf) | 158 | 117 | 396 | 1,411 | 369 | [TeX](notes/FND-06/FND-06-latex.zip) · [map](notes/FND-06/reviewed-source-map.json) |
| Total | Eight volumes | 1,089 | 619 | 2,707 | 9,027 | 2,564 | [Download](https://github.com/Xuanxuan-Zhao/MathGenome/releases/download/v0.58.0/MathGenome-Joint-Notes-v0.58.0.zip) |

## Scope

TOP-05, GEO-12 and TOP-08 are selections from longer courses. Their maps list 55, 75 and 44 numbered statements respectively. The supporting results and independent constructions in each register have their own hypotheses and conclusions. A library entry covers its listed declarations. It does not certify an entire course by association.

The 1,718 entries from AN-10, TOP-05, GEO-12 and TOP-08 comprise 272 numbered statements, 1,038 prerequisites and 408 independent constructions and results. The four volumes on general topology and logic add 989 entries, including 347 numbered statements. For all eight volumes, page numbers in the maps are physical PDF pages, starting at the cover.

The 642 supporting entries in TOP-01, FND-04, FND-05 and FND-06 use related lecture excerpts for context. Several entries can share a passage. A Chinese review summary can also appear in the proof field. The exact formal statement, hypotheses and implementation are identified by each entry’s own Lean declarations and line ranges.

## Read and reuse a result

1. Open the PDF and follow a numbered result or a register entry to its argument and declaration index.
2. In the linked map, select the result ID. The source field locates the statement and proof or construction. The declarations list gives actual, expected and specified value locations and the corresponding public import.
3. For the first four volumes, each LaTeX archive includes a companion file named after the volume with the suffix `-formal.md`. Its line numbers refer to the exact Lean types, definitions and proofs in this edition.
4. The [search catalog](../catalog/knowledge-index.json) maps entries to imports. Start with the import printed in the entry. The two full component imports are shown below.

```lean
import MathGenome.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology
import MathGenome.PC2TopologyLogicD056
```

The release uses Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. To replay from source, follow the [build guide](../README.md#build) using tag `v0.58.0`. For full declaration search, save [mathgenome-v0.58.0-declarations.zip](https://github.com/Xuanxuan-Zhao/MathGenome/releases/download/v0.58.0/mathgenome-v0.58.0-declarations.zip) in `catalog/`.

## Additional proof locations

The following supplementary proofs have separate statements. A GEO12 identifier denotes an unnumbered passage adjacent to the listed entry. It does not extend the claim of the numbered theorem. These cross-references do not add registered targets.

- TOP08-2.3 · [p. 14](notes/TOP-08/TOP-08.pdf#page=14) · [TOP08-2.3](../docs/notes/TOP-08/chapters/02-embeddings-handles.tex#L43-L52) · [`IndexGeometry.TOP08.Framed.smoothFrameRealization`](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SmoothFrame.lean#L112) · [statement](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SmoothFrame.lean#L107)
- TOP08-2.9 (positive index) · [p. 16](notes/TOP-08/TOP-08.pdf#page=16) · [TOP08-2.9](../docs/notes/TOP-08/chapters/02-embeddings-handles.tex#L126-L145) · [`IndexGeometry.TOP08.Handles.smoothPerturb`](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SmoothIncidence.lean#L190) · [statement](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SmoothIncidence.lean#L141)
- TOP08-2.9 (positive index) · [p. 16–17](notes/TOP-08/TOP-08.pdf#page=16) · [TOP08-2.9](../docs/notes/TOP-08/chapters/02-embeddings-handles.tex#L126-L147) · [`IndexGeometry.TOP08.Handles.smoothPositiveEntries`](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SmoothIncidence.lean#L258) · [statement](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SmoothIncidence.lean#L196)
- C02.02 · [p. 10](notes/GEO-12/GEO-12.pdf#page=10) · [GEO12-C02-Commutation](../docs/notes/GEO-12/chapters/C02.tex#L7-L9) · [`IndexGeometry.GEO12.C02_02.smoothCommutation`](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SmoothCommutation.lean#L21) · [statement](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SmoothCommutation.lean#L12)
- C05.02 · [p. 24](notes/GEO-12/GEO-12.pdf#page=24) · [GEO12-C05-Shift](../docs/notes/GEO-12/chapters/C05.tex#L10-L13) · [`IndexGeometry.GEO12.C05_02.shiftExample`](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/DiracShift.lean#L110) · [statement](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/DiracShift.lean#L95)
- C06.04 · [p. 29](notes/GEO-12/GEO-12.pdf#page=29) · [GEO12-C06-Equivalent](../docs/notes/GEO-12/chapters/C06.tex#L114-L122) · [`IndexGeometry.GEO12.Localization.ConnectionComparison.connectionEquivalence`](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/HolderComparison.lean#L354) · [statement](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/HolderComparison.lean#L343)
- D04.05 · [p. 55](notes/GEO-12/GEO-12.pdf#page=55) · [GEO12-D04-Normal](../docs/notes/GEO-12/chapters/D04.tex#L374-L380) · [`IndexGeometry.GEO12.D04_05.sphereSign`](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SphereSign.lean#L20) · [statement](../MathGenome/OperatorAlgebrasStableHomotopyGeometricAnalysisTopology/Bridges/SphereSign.lean#L13)
