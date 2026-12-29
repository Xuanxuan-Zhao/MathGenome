import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Inertia

noncomputable section
namespace FourVolumes.EQ01.Characteristics
open Filter Topology
abbrev Plane := ℝ × ℝ

/-- The quadratic part evaluated on the pullback of u dr + v ds.
The principal symbol has an overall minus sign on both sides. -/
def Mixed (a b c : ℝ) (D : Plane →L[ℝ] Plane) : Prop :=
  ∃ k : ℝ, k ≠ 0 ∧ ∀ u v : ℝ,
    let x := u * (D (1,0)).1 + v * (D (1,0)).2
    let y := u * (D (0,1)).1 + v * (D (0,1)).2
    a*x^2 + 2*b*x*y + c*y^2 = k*u*v

def LocalCoordinates : Prop :=
  ∀ (a b c : Plane → ℝ) (p : Plane),
    ContDiffAt ℝ 2 a p → ContDiffAt ℝ 2 b p → ContDiffAt ℝ 2 c p →
    0 < b p ^ 2 - a p * c p →
    ∃ κ ι : Plane → Plane, ContDiffAt ℝ 2 ι (κ p) ∧
      (∀ᶠ y in 𝓝 (κ p), κ (ι y) = y) ∧
      ∀ᶠ q in 𝓝 p, ι (κ q) = q ∧ ContDiffAt ℝ 2 κ q ∧
        Function.Injective (fderiv ℝ κ q) ∧ Mixed (a q) (b q) (c q) (fderiv ℝ κ q)

def VariableType : Prop :=
  ∀ x : ℝ,
    let q : Inertia.Spec.V → ℝ := fun ξ => ξ 0 ^ 2 + x * ξ 1 ^ 2
    (0 < x → ∀ ξ, ξ ≠ 0 → 0 < q ξ) ∧
    (x < 0 → ∃ ξ η, 0 < q ξ ∧ q η < 0) ∧
    (x = 0 → (!![1,0;0,x] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1)

def Result : Prop :=
  Inertia.Spec.planar ∧ Inertia.Spec.classification ∧ Inertia.Spec.signatures ∧
  Inertia.Spec.ellipticity ∧ VariableType ∧ LocalCoordinates
end FourVolumes.EQ01.Characteristics
