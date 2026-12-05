import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerRecovery
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TorusBasis
import Mathlib.MeasureTheory.Integral.Pi

/-! The Fourier basis, expansion, Parseval identity and uniqueness on a product torus. -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal Topology

namespace AN06.Fourier

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable (T : ℝ) (d : ℕ) [Fact (0 < T)]

/-- The torus Fourier mode regarded as an element of (L^2). -/
abbrev modeL2 := TorusBasisSpec.modeL2 T d

private theorem circle_mode_pair_integral (m n : ℤ) :
    (∫ x : AddCircle T, fourier n x * conj (fourier m x) ∂AddCircle.haarAddCircle) =
      if m = n then 1 else 0 := by
  rw [← ContinuousMap.inner_toLp]
  exact orthonormal_iff_ite.mp (orthonormal_fourier (T := T)) m n

theorem orthonormal_modeL2 : Orthonormal ℂ (modeL2 T d) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  change inner ℂ (ContinuousMap.toLp 2 (haar T d) ℂ (mode T d k))
    (ContinuousMap.toLp 2 (haar T d) ℂ (mode T d l)) = _
  rw [ContinuousMap.inner_toLp]
  change (∫ x : Torus T d, (∏ j, fourier (l j) (x j)) * conj (∏ j, fourier (k j) (x j))
      ∂haar T d) = _
  simp_rw [map_prod, ← Finset.prod_mul_distrib]
  let F (j : Fin d) (x : AddCircle T) := fourier (l j) x * conj (fourier (k j) x)
  change (∫ x : Torus T d, ∏ j, F j (x j) ∂haar T d) = _
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin d => AddCircle.haarAddCircle) F]
  simp_rw [F, circle_mode_pair_integral, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

private theorem span_modeL2_closure :
    (Submodule.span ℂ (Set.range (modeL2 T d))).topologicalClosure = ⊤ := by
  let A : C(Torus T d, ℂ) →L[ℂ] Lp ℂ 2 (haar T d) := ContinuousMap.toLp 2 (haar T d) ℂ
  let S := Submodule.span ℂ (Set.range (modeL2 T d))
  have hmap : (trigPolynomials T d).map A.toLinearMap = S := by
    change (Submodule.span ℂ (Set.range (mode T d))).map A.toLinearMap = S
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [eq_top_iff]
  intro f _
  have hf := Lp.memLp f
  obtain ⟨hm, hlim⟩ := periodFejer_lp T d 2 (by norm_num) (by simp) f hf
  have hi := memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num))
  let g (N : ℕ) := convolution T d f (periodFejerProduct T d N)
  let v (N : ℕ) := (hm N).toLp (g N)
  have hv : Tendsto v atTop (𝓝 f) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hnorm (N : ℕ) : ‖v N - f‖ =
        (eLpNorm (fun x => g N x - f x) 2 (haar T d)).toReal := by
      rw [← dist_eq_norm, Lp.dist_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((hm N).coeFn_toLp.sub ae_eq_rfl))
    simpa only [hnorm, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  change f ∈ closure (S : Set (Lp ℂ 2 (haar T d)))
  refine mem_closure_of_tendsto hv (Eventually.of_forall fun N => ?_)
  obtain ⟨_, P, hP, hPg⟩ := periodFejerConvolution_polynomial T d N f hi
  have hPv : A P = v N := by
    apply Lp.ext
    have hPg' : (P : Torus T d → ℂ) =ᵐ[haar T d] g N := ae_of_all _ hPg
    exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (haar T d) P).trans
      (hPg'.trans (hm N).coeFn_toLp.symm)
  rw [SetLike.mem_coe, ← hPv, ← hmap]
  exact Submodule.mem_map_of_mem hP

/-- The Hilbert basis given by the positive-phase Fourier modes. -/
def torusFourierBasis : HilbertBasis (Frequency d) ℂ (Lp ℂ 2 (haar T d)) :=
  HilbertBasis.mk (orthonormal_modeL2 T d) (span_modeL2_closure T d).ge

@[simp]
theorem torusFourierBasis_apply (k : Frequency d) :
    torusFourierBasis T d k = modeL2 T d k :=
  congrFun (HilbertBasis.coe_mk _ _) k

omit [Fact (0 < T)] in
private theorem mode_neg_eq_conj (k : Frequency d) (x : Torus T d) :
    mode T d (-k) x = conj (mode T d k x) := by
  change (∏ j, fourier (-(k j)) (x j)) = conj (∏ j, fourier (k j) (x j))
  simp_rw [fourier_neg, map_prod]

theorem coefficient_congr_ae {f g : Torus T d → ℂ} (h : f =ᵐ[haar T d] g)
    (k : Frequency d) : coefficient T d f k = coefficient T d g k :=
  integral_congr_ae (h.mul ae_eq_rfl)

theorem torusFourierBasis_repr (f : Lp ℂ 2 (haar T d)) (k : Frequency d) :
    (torusFourierBasis T d).repr f k = coefficient T d f k := by
  rw [HilbertBasis.repr_apply_apply, torusFourierBasis_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (haar T d) (mode T d k)] with x hx
  change inner ℂ (modeL2 T d k x) (f x) = f x * mode T d (-k) x
  rw [RCLike.inner_apply', mode_neg_eq_conj, mul_comm (conj _) (f x)]
  exact congrArg (fun z : ℂ => f x * conj z) hx

theorem torusFourierBasis_exists :
    ∃ b : HilbertBasis (Frequency d) ℂ (Lp ℂ 2 (haar T d)),
      (∀ k, b k = modeL2 T d k) ∧
      ∀ (f : Lp ℂ 2 (haar T d)) (k : Frequency d), b.repr f k = coefficient T d f k :=
  ⟨torusFourierBasis T d, torusFourierBasis_apply T d, torusFourierBasis_repr T d⟩

theorem hasSum_torusFourierSeries (f : Lp ℂ 2 (haar T d)) :
    HasSum (fun k : Frequency d => coefficient T d f k • modeL2 T d k) f := by
  simpa only [torusFourierBasis_repr, torusFourierBasis_apply] using
    (torusFourierBasis T d).hasSum_repr f

theorem hasSum_sq_torusFourierCoefficient (f : Lp ℂ 2 (haar T d)) :
    HasSum (fun k : Frequency d => ‖coefficient T d f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    ((torusFourierBasis T d).repr f)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, torusFourierBasis_repr,
    LinearIsometryEquiv.norm_map] using h

theorem torusFourier_continuous_unique (f g : C(Torus T d, ℂ))
    (h : ∀ k : Frequency d, coefficient T d f k = coefficient T d g k) : f = g := by
  let A : C(Torus T d, ℂ) →L[ℂ] Lp ℂ 2 (haar T d) := ContinuousMap.toLp 2 (haar T d) ℂ
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (haar T d)
  change A f = A g
  apply (torusFourierBasis T d).repr.injective
  apply lp.ext
  funext k
  rw [torusFourierBasis_repr, torusFourierBasis_repr,
    coefficient_congr_ae T d (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (haar T d) f),
    coefficient_congr_ae T d (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (haar T d) g)]
  exact h k

end AN06.Fourier
