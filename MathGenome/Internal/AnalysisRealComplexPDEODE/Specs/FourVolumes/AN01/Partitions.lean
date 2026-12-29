import MathGenome.SingleVariableAnalysis.RiemannIntegral

namespace Specs.FourVolumes.AN01.Partitions
open _root_.SingleVariableAnalysis.Riemann

abbrev partitionType := ℝ → ℝ → Type
abbrev partitionValue : partitionType := Partition

abbrev nodesType := {a b : ℝ} → Partition a b → Finset ℝ
noncomputable abbrev nodesValue : nodesType := @points

abbrev cellType := {a b : ℝ} → (P : Partition a b) → Fin P.n → Set ℝ
abbrev cellValue : cellType := @cell

abbrev widthType := {a b : ℝ} → (P : Partition a b) → Fin P.n → ℝ
abbrev widthValue : widthType := @cellLength

abbrev taggingType := {a b : ℝ} → Partition a b → Type
abbrev taggingValue : taggingType := @Tagging

abbrev meshType := {a b : ℝ} → Partition a b → ℝ
noncomputable abbrev meshValue : meshType := @mesh

abbrev refinesType := {a b : ℝ} → Partition a b → Partition a b → Prop
abbrev refinesValue : refinesType := @Refines

def singleton : Prop := ∀ (a : ℝ) (P : Partition a a), P.n = 0 ∧ mesh P = 0

def maximumWidth : Prop := ∀ {a b : ℝ} (P : Partition a b),
  (∀ i, cellLength P i ≤ mesh P) ∧
  (P.n ≠ 0 → ∃ i, mesh P = cellLength P i) ∧
  (P.n = 0 → mesh P = 0)

end Specs.FourVolumes.AN01.Partitions
