import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Partitions
import MathGenome.SingleVariableAnalysis.BoundedVariation

namespace Specs.FourVolumes.AN01.D02_10
open _root_.SingleVariableAnalysis
open _root_.SingleVariableAnalysis.Riemann

abbrev sumType := {a b : ℝ} → a < b → (P : Partition a b) → Tagging P →
  (ℝ → ℝ) → (ℝ → ℝ) → ℝ

noncomputable def sumValue : sumType := fun _ P t f F => Stieltjes.taggedSum P t f F

abbrev limitType := {a b : ℝ} → a < b → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Prop

def refinementValue : limitType := fun {a b} _ f F I => Stieltjes.RefinementLimit a b f F I

def meshValue : limitType := fun {a b} _ f F I => Stieltjes.MeshLimit a b f F I

def sumFormula : Prop := ∀ {a b : ℝ} (h : a < b) (P : Partition a b)
    (t : Tagging P) (f F : ℝ → ℝ),
  sumValue h P t f F = ∑ i : Fin P.n, f (t i) * (F (P.point i.succ) - F (P.point i.castSucc))

def refinementIff : Prop := ∀ {a b : ℝ} (h : a < b) (f F : ℝ → ℝ) (I : ℝ),
  refinementValue h f F I ↔ ∀ ε : ℝ, 0 < ε → ∃ Q : Partition a b,
    ∀ P : Partition a b, Refines P Q → ∀ t : Tagging P, |sumValue h P t f F - I| < ε

def meshIff : Prop := ∀ {a b : ℝ} (h : a < b) (f F : ℝ → ℝ) (I : ℝ),
  meshValue h f F I ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ P : Partition a b, mesh P < δ → ∀ t : Tagging P, |sumValue h P t f F - I| < ε

end Specs.FourVolumes.AN01.D02_10
