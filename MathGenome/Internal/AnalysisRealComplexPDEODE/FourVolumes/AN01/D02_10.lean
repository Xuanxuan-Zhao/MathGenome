import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Partitions
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_10

namespace FourVolumes.AN01.D02_10
open SingleVariableAnalysis

variable {a b : ℝ}

noncomputable abbrev taggedSum (_h : a < b) (P : Partition a b) (t : Tagging P)
    (f F : ℝ → ℝ) : ℝ := Stieltjes.taggedSum P t f F

abbrev RefinementLimit (_h : a < b) (f F : ℝ → ℝ) (I : ℝ) : Prop :=
  Stieltjes.RefinementLimit a b f F I

abbrev MeshLimit (_h : a < b) (f F : ℝ → ℝ) (I : ℝ) : Prop :=
  Stieltjes.MeshLimit a b f F I

theorem sumFormula (h : a < b) (P : Partition a b) (t : Tagging P) (f F : ℝ → ℝ) :
    taggedSum h P t f F =
      ∑ i : Fin P.n, f (t i) * (F (P.point i.succ) - F (P.point i.castSucc)) :=
  Stieltjes.real_sum_formula P t f F

theorem refinementIff (h : a < b) (f F : ℝ → ℝ) (I : ℝ) :
    RefinementLimit h f F I ↔ ∀ ε : ℝ, 0 < ε → ∃ Q : Partition a b,
      ∀ P : Partition a b, Refines P Q → ∀ t : Tagging P, |taggedSum h P t f F - I| < ε :=
  Iff.rfl

theorem meshIff (h : a < b) (f F : ℝ → ℝ) (I : ℝ) :
    MeshLimit h f F I ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ P : Partition a b, mesh P < δ → ∀ t : Tagging P, |taggedSum h P t f F - I| < ε :=
  Iff.rfl

end FourVolumes.AN01.D02_10
