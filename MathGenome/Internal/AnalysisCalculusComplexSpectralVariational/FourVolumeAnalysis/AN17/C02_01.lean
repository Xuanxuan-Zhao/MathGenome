import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C02_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LineVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace FourVolumeAnalysis.AN17

theorem dominatedFirstVariation :
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {m d : ℕ}
    {F : Integrand X m d} {K : Set (X → State m)}
    {G : (X → State m) → X → Gradient m d} {u φ : X → State m} {B : X → Gradient m d},
    (∀ s C, AEMeasurable (fun x => F x s C) μ) →
    (∀ᵐ x ∂μ, ContDiff ℝ 1 (fun z : State m × Gradient m d => F x z.1 z.2)) →
    FiniteMinimum μ F K G u → AEMeasurable u μ → AEMeasurable (G u) μ →
    AEMeasurable φ μ → AEMeasurable B μ → DominatedDirection μ F K G u φ B →
    let D := energyDifferential F u (G u)
    (∫ x, D x (φ x, 0) + D x (0, B x) ∂μ) = 0 := by
  intro X _ μ m d F K G u φ B hF hc hmin hu hG hφ hB hdir D
  obtain ⟨r, M, hr, hM, had, hb⟩ := hdir
  obtain ⟨hi, _, hd⟩ := lineVariation hF hc hu hφ hG hB hmin.2.1 hM hr hb
  let f := fun (t : ℝ) x => F x (u x + t • φ x) (G u x + t • B x)
  have hlocal : IsLocalMin (fun t => ∫ x, f t x ∂μ) 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
    obtain ⟨hk, he⟩ := had t ht
    have eq : f t =ᵐ[μ] fun x => F x ((u + t • φ) x) (G (u + t • φ) x) := by
      filter_upwards [he] with x hx
      rw [hx]
      rfl
    change (∫ x, f 0 x ∂μ) ≤ ∫ x, f t x ∂μ
    rw [integral_congr_ae eq]
    simpa [f] using hmin.2.2 _ hk ((hi t ht).congr eq)
  exact hlocal.hasDerivAt_eq_zero hd

private theorem expandDifferential {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    L v = ∑ i, L (EuclideanSpace.single i 1) * v i := by
  have h := congrArg L ((EuclideanSpace.basisFun ι ℝ).sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, mul_comm] using h.symm

theorem distributionalEulerLagrange :
  ∀ {m d : ℕ} {Ω : Set (State d)} {F : Integrand (State d) m d}
    {K : Set (State d → State m)} {G : (State d → State m) → State d → Gradient m d}
    {u : State d → State m},
    IsOpen Ω →
    let μ := volume.restrict Ω
    let D := energyDifferential F u (G u)
    let S := fun i x => D x (EuclideanSpace.single i 1, 0)
    let A := fun i j x => D x (0, EuclideanSpace.single (i,j) 1)
    (∀ s C, AEMeasurable (fun x => F x s C) μ) →
    (∀ᵐ x ∂μ, ContDiff ℝ 1 (fun z : State m × Gradient m d => F x z.1 z.2)) →
    FiniteMinimum μ F K G u → AEMeasurable u μ → AEMeasurable (G u) μ →
    (∀ i, LocallyIntegrableOn (S i) Ω) → (∀ i j, LocallyIntegrableOn (A i j) Ω) →
    (∀ φ : State d → State m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      DominatedDirection μ F K G u φ (testJacobian φ)) →
    ∀ φ : State d → State m, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, (∑ i, S i x * φ x i) +
        (∑ i, ∑ j, A i j x * fderiv ℝ φ x (EuclideanSpace.single j 1) i) ∂μ) = 0 := by
  intro m d Ω F K G u _ μ D S A hF hc hmin hu hG _ _ hall φ hφ hk hs
  have hj : Continuous (testJacobian φ) := by
    have hd := hφ.continuous_fderiv (by simp)
    unfold testJacobian
    fun_prop
  have he := dominatedFirstVariation hF hc hmin hu hG hφ.continuous.aemeasurable
    hj.aemeasurable (hall φ hφ hk hs)
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with x
  have h₁ := expandDifferential
    ((D x).comp (ContinuousLinearMap.inl ℝ (State m) (Gradient m d))) (φ x)
  have h₂ := expandDifferential
    ((D x).comp (ContinuousLinearMap.inr ℝ (State m) (Gradient m d))) (testJacobian φ x)
  rw [Fintype.sum_prod_type] at h₂
  exact congrArg₂ (· + ·) h₁.symm h₂.symm

end FourVolumeAnalysis.AN17
