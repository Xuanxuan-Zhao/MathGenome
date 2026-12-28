import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Metric Filter Topology
open scoped ContDiff
namespace JointTopology.ChartRescale
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An isotopy defined past the working disk, with ambient velocity supported
inside the requested coordinate neighborhood. -/
def Deformation (J : E → E) (R : ℝ) : Prop :=
  ∃ (Q : E ≃ₗᵢ[ℝ] E) (r : ℝ) (H V : ℝ × E → E),
    0 < r ∧ r < R ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (t,0) = 0 ∧
      InjOn (fun x => H (t,x)) (ball 0 r) ∧
      ∀ x ∈ ball (0 : E) r, H (t,x) ∈ ball 0 R ∧
        (∀ᶠ q in 𝓝 (t,x), ContDiffAt ℝ ∞ H q) ∧
        Function.Bijective (fderiv ℝ (fun y => H (t,y)) x)) ∧
    (∀ x ∈ ball (0 : E) r, H (0,x) = J x ∧ H (1,x) = Q x) ∧
    ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ tsupport V ⊆ univ ×ˢ ball 0 R ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) (r/2),
      HasDerivAt (fun s => H (s,x)) (V (t,H (t,x))) t

/-- Inverse stereographic parametrization centered at the north pole. -/
def poleChart (x : E) : ℝ × E :=
  ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2), (2 / (1 + ‖x‖ ^ 2)) • x)

/-- Ambient coordinates with the usual round ball (the product norm itself
would instead give a cylinder). Both inverse maps are smooth past the rim. -/
def ExtendsOverBall (J : E → E) : Prop :=
  let B := {p : ℝ × E | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}
  let S := {p : ℝ × E | p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}
  ∃ F G : ℝ × E → ℝ × E, InvOn F G B B ∧ MapsTo F B B ∧ MapsTo G B B ∧
    MapsTo F S S ∧ MapsTo G S S ∧
    (∀ p ∈ B, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q ∧ ContDiffAt ℝ ∞ G q) ∧
    ∀ᶠ x in 𝓝 (0 : E), F (poleChart x) = poleChart (J x)

def chartRescaleType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (J : E → E) (A : E ≃L[ℝ] E),
    J 0 = 0 → (∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ J x) → HasFDerivAt J (A : E →L[ℝ] E) 0 →
      (∀ R : ℝ, 0 < R → Deformation J R) ∧ ExtendsOverBall J
end
end JointTopology.ChartRescale
