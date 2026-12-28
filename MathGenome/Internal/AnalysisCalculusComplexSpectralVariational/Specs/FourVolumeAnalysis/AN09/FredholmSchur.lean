import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.Complement

noncomputable section
namespace FourVolumeAnalysis.AN09.FredholmSchur
open ContinuousLinearMap

variable {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup N] [NormedSpace ℂ N]

def upper (U : N →L[ℂ] M) : (M × N) →L[ℂ] (M × N) :=
  1 + (inl ℂ M N).comp (U.comp (snd ℂ M N))

def lower (V : M →L[ℂ] N) : (M × N) →L[ℂ] (M × N) :=
  1 + (inr ℂ M N).comp (V.comp (fst ℂ M N))

/-- The fixed codomain coordinates identify the range with M and the quotient
with N. Thus the determinant uses the same basis of N on both sides. -/
def Reduced {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : ℂ → X →L[ℂ] X) (s : Set ℂ)
    (p q : (M × N) ≃L[ℂ] X) : Prop :=
  ∃ (A J : ℂ → M →L[ℂ] M) (B : ℂ → N →L[ℂ] M) (C : ℂ → M →L[ℂ] N)
    (D L : ℂ → N →L[ℂ] N),
    let U := fun z => (J z).comp (B z)
    let V := fun z => (C z).comp (J z)
    let d := fun z => LinearMap.det (L z).toLinearMap
    DifferentiableOn ℂ A s ∧ DifferentiableOn ℂ J s ∧
    DifferentiableOn ℂ B s ∧ DifferentiableOn ℂ C s ∧
    DifferentiableOn ℂ D s ∧ DifferentiableOn ℂ L s ∧
    DifferentiableOn ℂ (fun z => upper (U z)) s ∧
    DifferentiableOn ℂ (fun z => lower (V z)) s ∧
    AnalyticOnNhd ℂ d s ∧
    ∀ z ∈ s,
      A z * J z = 1 ∧ J z * A z = 1 ∧
      L z = D z - (V z).comp (B z) ∧
      (∀ m n, q.symm (F z (p (m,n))) = (A z m + B z n, C z m + D z n)) ∧
      (∀ x : M × N, lower (V z) (A z x.1, L z x.2) = q.symm (F z (p (upper (-(U z)) x)))) ∧
      (IsUnit (F z) ↔ d z ≠ 0) ∧ (Module.finrank ℂ N = 0 → d z = 1)

def Spec.shears : Prop :=
  ∀ {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] (U : N →L[ℂ] M) (V : M →L[ℂ] N),
    upper U * upper (-U) = 1 ∧ lower V * lower (-V) = 1

def Spec.localReduction : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Ω : Set ℂ) (_hΩ : IsOpen Ω) (K : ℂ → X →L[ℂ] X),
    DifferentiableOn ℂ K Ω → (∀ z ∈ Ω, IsCompactOperator (K z)) →
    ∀ a ∈ Ω,
      let F := fun z => 1 - K z
      let N := (F a).ker
      let R := (F a).range
      FiniteDimensional ℂ N ∧ IsClosed (R : Set X) ∧
      ∃ (M : Submodule ℂ X) (h : Submodule.IsTopCompl M N)
        (q : (M × N) ≃L[ℂ] X) (e : N ≃L[ℂ] (X ⧸ R)),
        (∀ m : M, q (m,0) = F a m) ∧ (∀ n : N, R.mkQ (q (0,n)) = e n) ∧
        ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ Ω ∧
          Reduced F (Metric.ball a r) (M.prodEquivOfIsTopCompl N h) q

end FourVolumeAnalysis.AN09.FredholmSchur
