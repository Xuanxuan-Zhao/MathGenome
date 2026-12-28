import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.IntervalPrimitive
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.TangentCone.Prod

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace FourVolumeAnalysis.AN17

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Jet (V : Type) := ℝ × V × V

def jetDomain (V : Type) (a b : ℝ) : Set (Jet V) := Icc a b ×ˢ univ

def variedJet (a b : ℝ) (u φ : ℝ → V) (s t : ℝ) : Jet V :=
  (t, u t + s • φ t, derivWithin u (Icc a b) t + s • deriv φ t)

/-- The affine endpoint space is the translate of B through (u a, u b). -/
def EndpointStationary (a b : ℝ) (L : Jet V → ℝ) (u : ℝ → V)
    (B : Submodule ℝ (V × V)) : Prop :=
  ∀ φ : ℝ → V, ContDiff ℝ ∞ φ → (φ a, φ b) ∈ B →
    HasDerivAt (fun s => ∫ t in Ioo a b, L (variedJet a b u φ s t)) 0 0

variable [FiniteDimensional ℝ V]

def jetPartial (a b : ℝ) (L : Jet V → ℝ) (u : ℝ → V)
    (i : V →L[ℝ] Jet V) (t : ℝ) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    ((fderivWithin ℝ L (jetDomain V a b) (t, u t, derivWithin u (Icc a b) t)).comp i)

abbrev valueAxis (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] Jet V := (0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.inl ℝ V V)

abbrev velocityAxis (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] Jet V := (0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ V V)

def endpointFluxSpec : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} {L : Jet E → ℝ} {u : ℝ → E} {B : Submodule ℝ (E × E)},
    a < b → ContDiffOn ℝ 1 L (jetDomain E a b) → ContDiffOn ℝ 1 u (Icc a b) →
    EndpointStationary a b L u B →
    let p := jetPartial a b L u (velocityAxis E)
    let q := jetPartial a b L u (valueAxis E)
    (ContDiffOn ℝ 1 p (Icc a b)) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt p (q t) (Icc a b) t) ∧
    (∀ x y, (x, y) ∈ B → ⟪-p a, x⟫_ℝ + ⟪p b, y⟫_ℝ = 0) ∧
    ((∀ x, (x, 0) ∈ B) → p a = 0) ∧
    ((∀ y, (0, y) ∈ B) → p b = 0)

end FourVolumeAnalysis.AN17
