import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.PathLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

open Set
open scoped ContDiff
namespace FourVolumes.EQ02.Specs

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {l r : ℝ}

def dataRegular (V : Set A) (k : ℕ∞) (G : Icc l r → A → E) : Prop :=
  ContinuousOn (fun p : Icc l r × A => G p.1 p.2) (univ ×ˢ V) ∧
  (∀ t, ContDiffOn ℝ k (G t) V) ∧
  ∀ n : ℕ, n ≤ k → ContinuousOn
    (fun p : Icc l r × A => iteratedFDeriv ℝ n (G p.1) p.2) (univ ×ˢ V)

/-- Clamping outside J does not affect the within-interval derivatives. -/
def timeDerivative (h : l < r) (y z : Icc l r → E) : Prop :=
  ∀ t : Icc l r, HasDerivWithinAt (y ∘ projIcc l r h.le) (z t) (Icc l r) t.val

/-- The graph model of C¹ carries the induced maximum norm. -/
def trajectoryLift : Prop :=
  ∀ {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l r : ℝ} (h : l < r),
  ∃ S : Submodule ℝ (C(Icc l r,E) × C(Icc l r,E)),
    IsClosed (S : Set (C(Icc l r,E) × C(Icc l r,E))) ∧
    (∀ p, p ∈ S ↔ timeDerivative h p.1 p.2) ∧
    (∀ p, p ∈ S ↔ ∀ t : Icc l r, p.1 t - p.1 ⟨l, le_rfl, h.le⟩ =
      ∫ x in l..t.val, p.2 (projIcc l r h.le x)) ∧
    (∀ p : S, ‖p‖ = max ‖p.val.1‖ ‖p.val.2‖) ∧
    ∀ (V : Set A), IsOpen V → ∀ (k : ℕ∞) (y z : Icc l r → A → E),
      dataRegular V k y → dataRegular V k z →
      (∀ a ∈ V, timeDerivative h (fun t => y t a) (fun t => z t a)) →
      ∃ F : A → S, (∀ a ∈ V, ∀ t, (F a).val.1 t = y t a ∧ (F a).val.2 t = z t a) ∧
        ContDiffOn ℝ k F V ∧
        ∀ n : ℕ, n ≤ k → ∀ a ∈ V, ∀ v : Fin n → A, ∀ t,
          (iteratedFDeriv ℝ n F a v).val.1 t = iteratedFDeriv ℝ n (y t) a v ∧
          (iteratedFDeriv ℝ n F a v).val.2 t = iteratedFDeriv ℝ n (z t) a v

end FourVolumes.EQ02.Specs
