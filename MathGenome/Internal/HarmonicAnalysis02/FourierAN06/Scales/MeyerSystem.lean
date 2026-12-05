import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MeyerSystem
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MeyerOnLine
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MomentTests
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Batteries.Tactic.OpenPrivate

/-! The tensor construction of the Meyer multiresolution system. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal

namespace FourierAN06.Meyer

open AN06.Wavelets (L2)
open Spec (BinaryType WaveletType Translation)

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Test (d : ℕ) := SchwartzMap (Space d) ℂ
private abbrev SpaceL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

abbrev dyadicSchwartz := @Spec.dyadicSchwartz

theorem dyadicSchwartz_apply : Spec.dyadicSchwartzApply := by
  intro d j k u x
  rfl

private theorem integral_coordinates {d : ℕ} (f : Fin d → ℝ → ℂ) :
    (∫ x : Space d, ∏ i, f i (x i)) = ∏ i, ∫ t, f i t := by
  rw [← MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp' (fun x : Fin d → ℝ => ∏ i, f i (x i))

private theorem fourier_coordinates {d : ℕ} (f : Fin d → ℝ → ℂ) (ξ : Space d) :
    𝓕 (fun x : Space d => ∏ i, f i (x i)) ξ = ∏ i, (𝓕 (f i)) (ξ i) := by
  simp only [Real.fourier_eq', Real.inner_apply, smul_eq_mul]
  rw [← integral_coordinates]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [PiLp.inner_apply, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply, Complex.ofReal_mul]

private theorem inverseFourier_coordinates {d : ℕ} (f : Fin d → ℝ → ℂ) (x : Space d) :
    𝓕⁻ (fun ξ : Space d => ∏ i, f i (ξ i)) x = ∏ i, (𝓕⁻ (f i)) (x i) := by
  simp_rw [Real.fourierInv_eq_fourier_neg]
  exact fourier_coordinates f (-x)

private theorem hasCompactSupport_coordinates {d : ℕ} {f : Fin d → ℝ → ℂ}
    (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x : Space d => ∏ i, f i (x i)) := by
  classical
  let K : Set (Space d) := {x | ∀ i, x i ∈ tsupport (f i)}
  have hK : IsCompact K := by
    have he : K = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)) ⁻¹'
        (Set.pi univ fun i => tsupport (f i)) := by
      ext x
      change (∀ i, x i ∈ tsupport (f i)) ↔ WithLp.ofLp x ∈ Set.pi univ _
      simp [Set.mem_pi]
    rw [he]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.isProperMap.isCompact_preimage
      (isCompact_univ_pi hf)
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro x hx i
  by_contra hi
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
    (image_eq_zero_of_notMem_tsupport hi))

private theorem contDiff_coordinates {d : ℕ} {f : Fin d → ℝ → ℂ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x : Space d => ∏ i, f i (x i)) := by
  apply contDiff_prod
  intro i _
  change ContDiff ℝ ∞ ((f i) ∘ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i))
  exact (hf i).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff

private def tensorSchwartz {d : ℕ} (u : Fin d → SchwartzMap ℝ ℂ)
    (hu : ∀ i, HasCompactSupport ((𝓕 (u i) : SchwartzMap ℝ ℂ).toFun)) : Test d :=
  𝓕⁻ ((hasCompactSupport_coordinates hu).toSchwartzMap
    (contDiff_coordinates fun i => (𝓕 (u i) : SchwartzMap ℝ ℂ).smooth ⊤))

private theorem tensorSchwartz_apply {d : ℕ} (u : Fin d → SchwartzMap ℝ ℂ)
    (hu : ∀ i, HasCompactSupport ((𝓕 (u i) : SchwartzMap ℝ ℂ).toFun)) (x : Space d) :
    tensorSchwartz u hu x = ∏ i, u i (x i) := by
  change (𝓕⁻ (_ : Test d) : Test d) x = _
  rw [congrFun (SchwartzMap.fourierInv_coe _) x]
  change 𝓕⁻ (fun ξ : Space d => ∏ i, (𝓕 (u i) : SchwartzMap ℝ ℂ) (ξ i)) x = _
  rw [inverseFourier_coordinates]
  congr 1
  ext i
  rw [← congrFun (SchwartzMap.fourierInv_coe (𝓕 (u i) : SchwartzMap ℝ ℂ)) (x i),
    FourierTransform.fourierInv_fourier_eq]

private theorem fourier_of_coordinate_product {d : ℕ} (U : Test d)
    (u : Fin d → SchwartzMap ℝ ℂ) (hU : ∀ x, U x = ∏ i, u i (x i)) (ξ : Space d) :
    (𝓕 U : Test d) ξ = ∏ i, (𝓕 (u i) : SchwartzMap ℝ ℂ) (ξ i) := by
  rw [congrFun (SchwartzMap.fourier_coe U) ξ, show (U : Space d → ℂ) = _ from funext hU]
  exact fourier_coordinates (fun i => u i) ξ


open private affineSchwartz affineSchwartz_apply affineSchwartz_toLp
  fourier_affineSchwartz from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MeyerOnLine

private theorem dyadicSchwartz_product {d : ℕ} (U : Test d)
    (u : Fin d → SchwartzMap ℝ ℂ) (hU : ∀ x, U x = ∏ i, u i (x i))
    (j : ℤ) (k : Translation d) (x : Space d) :
    dyadicSchwartz j k U x = ∏ i, affineSchwartz j (k i) (u i) (x i) := by
  have hc : (2 : ℝ) ^ ((j : ℝ) * d / 2) = ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [dyadicSchwartz_apply, hU, hc]
  simp only [affineSchwartz_apply, Complex.real_smul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow]
  rfl

private theorem has_true_coordinate {d : ℕ} (ε : WaveletType d) :
    ∃ i : Fin d, ε.val i = true := by
  by_contra! h
  apply ε.property
  funext i
  exact Bool.eq_false_iff.mpr (h i)

private theorem spectrum_gap_radius {ψ : SchwartzMap ℝ ℂ}
    (hψ : (𝓕 ψ : SchwartzMap ℝ ℂ).toFun =ᶠ[𝓝 0] 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, ‖t‖ < r → (𝓕 ψ : SchwartzMap ℝ ℂ) t = 0 := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hψ
  exact ⟨r, hr, fun t ht => h (by simpa [Metric.mem_ball, dist_zero_right] using ht)⟩

private theorem affine_spectrum_gap {ψ : SchwartzMap ℝ ℂ}
    (hψ : (𝓕 ψ : SchwartzMap ℝ ℂ).toFun =ᶠ[𝓝 0] 0) (j k : ℤ) :
    (𝓕 (affineSchwartz j k ψ) : SchwartzMap ℝ ℂ).toFun =ᶠ[𝓝 0] 0 := by
  have hc : ContinuousAt (fun t : ℝ => (2 : ℝ) ^ (-j) * t) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (2 : ℝ) ^ (-j) * t) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, mul_zero] using hc
  filter_upwards [ht.eventually hψ] with t ht
  change (𝓕 ψ : SchwartzMap ℝ ℂ) _ = 0 at ht
  change (𝓕 (affineSchwartz j k ψ) : SchwartzMap ℝ ℂ) t = 0
  rw [fourier_affineSchwartz, ht, mul_zero, smul_zero]

/-- The vanishing Fourier derivatives at zero are the vanishing line moments. -/
private theorem line_moment_eq_zero (u : SchwartzMap ℝ ℂ)
    (hu : (𝓕 u : SchwartzMap ℝ ℂ).toFun =ᶠ[𝓝 0] 0) (n : ℕ) :
    (∫ t : ℝ, (t : ℂ) ^ n * u t) = 0 := by
  have hg : 𝓕 (u : ℝ → ℂ) =ᶠ[𝓝 0] 0 := by
    rw [← SchwartzMap.fourier_coe]
    exact hu
  have hd := Filter.EventuallyEq.iteratedDeriv_eq n hg
  rw [iteratedDeriv_const_zero] at hd
  have hi (m : ℕ) : Integrable (fun t : ℝ => t ^ m • u t) := by
    let f : ℝ → ℂ := fun t => (t : ℂ) ^ m
    have hf : f.HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.fun_pow m
    have he : (SchwartzMap.smulLeftCLM ℂ f u : ℝ → ℂ) = fun t => t ^ m • u t := by
      funext t
      rw [SchwartzMap.smulLeftCLM_apply_apply hf]
      simp [f, Complex.real_smul]
    rw [← he]
    exact (SchwartzMap.smulLeftCLM ℂ f u).integrable
  rw [Real.iteratedDeriv_fourier (N := ⊤) (fun m _ => hi m) (by simp),
    Real.fourier_eq'] at hd
  let c : ℂ := -2 * Real.pi * Complex.I
  have he (t : ℝ) : Complex.exp (↑(-2 * Real.pi * ⟪t, 0⟫_ℝ) * Complex.I) •
      ((-2 * Real.pi * Complex.I * (t : ℂ)) ^ n • u t) =
      c ^ n * ((t : ℂ) ^ n * u t) := by
    rw [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
      smul_eq_mul, mul_pow, mul_assoc]
  simp_rw [he] at hd
  rw [integral_const_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by
    apply pow_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)

private theorem momentTests_of_coordinate_product {d : ℕ}
    (U : Test d) (u : Fin d → SchwartzMap ℝ ℂ) (hU : ∀ x, U x = ∏ i, u i (x i))
    (i : Fin d) (hi : (𝓕 (u i) : SchwartzMap ℝ ℂ).toFun =ᶠ[𝓝 0] 0) :
    U ∈ _root_.Specs.FourierAN06.Scales.momentTests d := by
  apply (_root_.FourierAN06.Scales.mem_momentTests_iff U).mpr
  intro α
  change (∫ x : Space d, (∏ l, (x l : ℂ) ^ α l) * U x) = 0
  simp_rw [hU, ← Finset.prod_mul_distrib]
  rw [integral_coordinates (fun i t => (t : ℂ) ^ α i * u i t)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (line_moment_eq_zero (u i) hi (α i))

private theorem tensor_real {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ} (h : Spec.LineFunctions φ ψ)
    {U : BinaryType d → Test d} (hU : ∀ ε x, U ε x = ∏ i, Spec.select φ ψ (ε i) (x i))
    (ε : BinaryType d) (x : Space d) : (U ε x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [hU, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Complex.conj_eq_iff_im.mpr
  cases ε i
  · exact h.scaling_real _
  · exact h.wavelet_real _

private theorem tensor_annular_support {d : ℕ} {φ ψ : SchwartzMap ℝ ℂ}
    (h : Spec.LineFunctions φ ψ)
    {U : BinaryType d → Test d} (hU : ∀ ε x, U ε x = ∏ i, Spec.select φ ψ (ε i) (x i)) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ ∀ ε : WaveletType d,
      tsupport ((𝓕 (U ε) : Test d).toFun) ⊆ {ξ | r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R} := by
  classical
  obtain ⟨r, hr, hgap⟩ := spectrum_gap_radius h.wavelet_frequency_gap
  let K : BinaryType d → Set (Space d) := fun ε => tsupport ((𝓕 (U ε) : Test d).toFun)
  have hK (ε) : IsCompact (K ε) := by
    have he : (𝓕 (U ε) : Test d).toFun =
        fun x => ∏ i, (𝓕 (Spec.select φ ψ (ε i)) : SchwartzMap ℝ ℂ) (x i) :=
      funext (fourier_of_coordinate_product (U ε) _ (hU ε))
    change HasCompactSupport (𝓕 (U ε) : Test d).toFun
    rw [he]
    apply hasCompactSupport_coordinates
    intro i
    cases ε i
    · exact h.scaling_frequency_compact
    · exact h.wavelet_frequency_compact
  obtain ⟨R, hR⟩ := (isCompact_iUnion hK).isBounded.subset_closedBall 0
  refine ⟨r, max r R, hr, le_max_left .., fun ε ξ hξ => ⟨?_, ?_⟩⟩
  · have hsub : Function.support ((𝓕 (U ε) : Test d).toFun) ⊆
        {ξ : Space d | r ≤ ‖ξ‖} := by
      obtain ⟨i, hi⟩ := has_true_coordinate ε
      intro η hη
      change r ≤ ‖η‖
      by_contra! hn
      apply hη
      change (𝓕 (U ε) : Test d) η = 0
      rw [fourier_of_coordinate_product (U ε) _ (hU ε)]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hi]
      exact hgap (η i) ((PiLp.norm_apply_le η i).trans_lt hn)
    exact closure_minimal hsub (isClosed_le continuous_const continuous_norm) hξ
  · have hz := hR (mem_iUnion.mpr ⟨ε.val, hξ⟩ : ξ ∈ ⋃ ε, K ε)
    exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖ξ‖ ≤ R)
      |>.trans (le_max_right ..)

private abbrev coordVolume (d : ℕ) := (volume : Measure (Fin d → ℝ))

private theorem coordinate_quasiMeasurePreserving {d : ℕ} (i : Fin d) :
    QuasiMeasurePreserving (fun x : Space d => x i) volume volume :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => (volume : Measure ℝ)) i).comp
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving

private theorem ae_coordinates {d : ℕ} {P : Fin d → ℝ → Prop}
    (h : ∀ i, ∀ᵐ t ∂volume, P i t) :
    ∀ᵐ x : Space d ∂volume, ∀ i, P i (x i) :=
  ae_all_iff.mpr fun i => (coordinate_quasiMeasurePreserving i).ae (h i)

private theorem memLp_coordinates {d : ℕ} (f : Fin d → ℝ → ℂ)
    (hf : ∀ i, MemLp (f i) 2 volume) :
    MemLp (fun x : Space d => ∏ i, f i (x i)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : Space d => ∏ i, f i (x i)) volume :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving (coordinate_quasiMeasurePreserving i)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hsq (i : Fin d) : Integrable (fun t => ‖f i t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hf i).aestronglyMeasurable).mp (hf i)
  have hprod : Integrable (fun x : Fin d → ℝ => ∏ i, ‖f i (x i)‖ ^ 2) (coordVolume d) :=
    Integrable.fintype_prod (f := fun i t => ‖f i t‖ ^ 2) hsq
  simpa only [Function.comp_def, norm_prod, Finset.prod_pow] using
    (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable hprod

private def tensorLp {d : ℕ} (u : Fin d → L2) : SpaceL2 d :=
  (memLp_coordinates (fun i => u i) fun i => Lp.memLp (u i)).toLp _

private theorem tensorLp_ae {d : ℕ} (u : Fin d → L2) :
    (tensorLp u : Space d → ℂ) =ᵐ[volume] fun x => ∏ i, u i (x i) :=
  MemLp.coeFn_toLp _

private theorem tensorLp_ae_of {d : ℕ} (u : Fin d → L2) (f : Fin d → ℝ → ℂ)
    (hu : ∀ i, (u i : ℝ → ℂ) =ᵐ[volume] f i) :
    (tensorLp u : Space d → ℂ) =ᵐ[volume] fun x => ∏ i, f i (x i) := by
  filter_upwards [tensorLp_ae u, ae_coordinates hu] with x hx h
  exact hx.trans (Finset.prod_congr rfl fun i _ => h i)

private theorem tensorLp_inner {d : ℕ} (u v : Fin d → L2) :
    ⟪tensorLp u, tensorLp v⟫_ℂ = ∏ i, ⟪u i, v i⟫_ℂ := by
  simp_rw [L2.inner_def]
  rw [← integral_coordinates (fun i t => ⟪u i t, v i t⟫_ℂ)]
  apply integral_congr_ae
  filter_upwards [tensorLp_ae u, tensorLp_ae v] with x hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]

private theorem norm_inner_self_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : ‖⟪v, v⟫_ℂ‖ = ‖v‖ ^ (2 : ℕ) := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow]
  simp

private theorem tensorLp_norm {d : ℕ} (u : Fin d → L2) :
    ‖tensorLp u‖ = ∏ i, ‖u i‖ := by
  have h := congrArg norm (tensorLp_inner u u)
  simp only [norm_prod, norm_inner_self_complex, Finset.prod_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

private theorem tensor_coordinate_update {d : ℕ} [DecidableEq (Fin d)] (u : Fin d → ℝ → ℂ)
    (i : Fin d) (a : ℝ → ℂ) (x : Space d) :
    (∏ j, Function.update u i a j (x j)) = a (x i) * ∏ j ∈ Finset.univ.erase i, u j (x j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private def tensorMultilinear {d : ℕ} : MultilinearMap ℂ (fun _ : Fin d => L2) (SpaceL2 d) where
  toFun := tensorLp
  map_update_add' := by
    classical
    intro inst u i a b
    let u' := Function.update (fun j => (u j : ℝ → ℂ)) i (fun t => a t + b t)
    let ua := Function.update (fun j => (u j : ℝ → ℂ)) i (fun t => a t)
    let ub := Function.update (fun j => (u j : ℝ → ℂ)) i (fun t => b t)
    have h (j : Fin d) : (Function.update u i (a + b) j : ℝ → ℂ) =ᵐ[volume] u' j := by
      rcases eq_or_ne j i with rfl | hj
      · simpa only [u', Function.update_self, Pi.add_def] using Lp.coeFn_add a b
      · simp [u', Function.update_of_ne hj]
    have ha (j : Fin d) : (Function.update u i a j : ℝ → ℂ) =ᵐ[volume] ua j := by
      rcases eq_or_ne j i with rfl | hj <;> simp [ua, *]
    have hb (j : Fin d) : (Function.update u i b j : ℝ → ℂ) =ᵐ[volume] ub j := by
      rcases eq_or_ne j i with rfl | hj <;> simp [ub, *]
    apply Lp.ext
    filter_upwards [tensorLp_ae_of _ _ h, tensorLp_ae_of _ _ ha, tensorLp_ae_of _ _ hb,
      Lp.coeFn_add (tensorLp (Function.update u i a)) (tensorLp (Function.update u i b))]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    dsimp only [u', ua, ub]
    simp only [tensor_coordinate_update, add_mul]
  map_update_smul' := by
    classical
    intro inst u i c a
    let u' := Function.update (fun j => (u j : ℝ → ℂ)) i (fun t => c * a t)
    let ua := Function.update (fun j => (u j : ℝ → ℂ)) i (fun t => a t)
    have h (j : Fin d) : (Function.update u i (c • a) j : ℝ → ℂ) =ᵐ[volume] u' j := by
      rcases eq_or_ne j i with rfl | hj
      · simpa only [u', Function.update_self, Pi.smul_def, smul_eq_mul] using Lp.coeFn_smul c a
      · simp [u', Function.update_of_ne hj]
    have ha (j : Fin d) : (Function.update u i a j : ℝ → ℂ) =ᵐ[volume] ua j := by
      rcases eq_or_ne j i with rfl | hj <;> simp [ua, *]
    apply Lp.ext
    filter_upwards [tensorLp_ae_of _ _ h, tensorLp_ae_of _ _ ha,
      Lp.coeFn_smul c (tensorLp (Function.update u i a))] with x h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, h₂]
    dsimp only [u', ua]
    simp only [tensor_coordinate_update, smul_eq_mul, mul_assoc]

private def tensorContinuous {d : ℕ} :
    ContinuousMultilinearMap ℂ (fun _ : Fin d => L2) (SpaceL2 d) :=
  tensorMultilinear.mkContinuous 1 fun u => by
    change ‖tensorLp u‖ ≤ _
    rw [tensorLp_norm, one_mul]

private theorem dyadicSchwartz_toLp_product {d : ℕ} (U : Test d)
    (u : Fin d → SchwartzMap ℝ ℂ) (hU : ∀ x, U x = ∏ i, u i (x i))
    (j : ℤ) (k : Translation d) :
    (dyadicSchwartz j k U).toLp 2 =
      tensorLp (fun i => AN06.Wavelets.dyadicTranslate j (k i) ((u i).toLp 2)) := by
  apply Lp.ext
  have hae (i : Fin d) :
      (AN06.Wavelets.dyadicTranslate j (k i) ((u i).toLp 2) : ℝ → ℂ) =ᵐ[volume]
        (affineSchwartz j (k i) (u i) : ℝ → ℂ) := by
    rw [← affineSchwartz_toLp]
    exact (affineSchwartz j (k i) (u i)).coeFn_toLp 2 volume
  filter_upwards [(dyadicSchwartz j k U).coeFn_toLp 2 volume, tensorLp_ae_of _ _ hae]
    with x hx h
  exact hx.trans ((dyadicSchwartz_product U u hU j k x).trans h.symm)


private def coordinateBox {d : ℕ} (S : Fin d → Set ℝ) : Set (Space d) :=
  WithLp.ofLp ⁻¹' Set.pi univ S

private theorem measurableSet_coordinateBox {d : ℕ} {S : Fin d → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) : MeasurableSet (coordinateBox S) :=
  (MeasurableSet.univ_pi hS).preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem volume_coordinateBox {d : ℕ} {S : Fin d → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) :
    volume (coordinateBox S) = ∏ i, volume (S i) := by
  rw [coordinateBox, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hS).nullMeasurableSet, volume_pi_pi]

private theorem coordinateBox_inter {d : ℕ} (S T : Fin d → Set ℝ) :
    coordinateBox S ∩ coordinateBox T = coordinateBox (fun i => S i ∩ T i) := by
  simp only [coordinateBox, ← preimage_inter, ← Set.pi_inter_distrib]

/-- The values of the integrals over finite-volume boxes determine a square-integrable function. -/
private theorem eq_zero_of_box_integrals {d : ℕ} (f : SpaceL2 d)
    (hf : ∀ (S : Fin d → Set ℝ), (∀ i, MeasurableSet (S i)) → (∀ i, volume (S i) ≠ ⊤) →
      (∫ x in coordinateBox S, f x) = 0) : f = 0 := by
  classical
  let F : Space d ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let boxes : Set (Set (Fin d → ℝ)) :=
    Set.pi univ '' Set.pi univ (fun _ : Fin d => {s : Set ℝ | MeasurableSet s})
  have hgen : (inferInstance : MeasurableSpace (Space d)) =
      MeasurableSpace.generateFrom (preimage F '' boxes) := by
    rw [← MeasurableSpace.comap_generateFrom, show MeasurableSpace.generateFrom boxes =
      (inferInstance : MeasurableSpace (Fin d → ℝ)) from generateFrom_pi]
    exact F.measurableEmbedding.comap_eq.symm
  have hblock (S : Fin d → Set ℝ) (hS : ∀ i, MeasurableSet (S i))
      (hfin : ∀ i, volume (S i) ≠ ⊤) :
      (f : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict (coordinateBox S)] 0 := by
    let μ := (volume : Measure (Space d)).restrict (coordinateBox S)
    have hi : Integrable (f : Space d → ℂ) μ :=
      integrableOn_Lp_of_measure_ne_top f (by norm_num) (by
        rw [volume_coordinateBox hS]
        exact ENNReal.prod_ne_top fun i _ => hfin i)
    have hv : μ.withDensityᵥ f = 0 := by
      refine VectorMeasure.ext_of_generateFrom _ ?_ hgen
        ((isPiSystem_pi (α := fun _ : Fin d => ℝ)).comap F) ?_
      · rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
        have ht : ∀ i, MeasurableSet (T i) := fun i => hT i (mem_univ i)
        change μ.withDensityᵥ f (coordinateBox T) = 0
        rw [withDensityᵥ_apply hi (measurableSet_coordinateBox ht)]
        change (∫ x, f x ∂((volume.restrict (coordinateBox S)).restrict (coordinateBox T))) = 0
        rw [Measure.restrict_restrict (measurableSet_coordinateBox ht), coordinateBox_inter]
        exact hf (fun i => T i ∩ S i) (fun i => (ht i).inter (hS i))
          (fun i => measure_ne_top_of_subset inter_subset_right (hfin i))
      · rw [withDensityᵥ_apply hi MeasurableSet.univ, Measure.restrict_univ,
          zero_apply]
        exact hf S hS hfin
    exact hi.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
      (by simpa only [withDensityᵥ_zero] using hv)
  let S (n : ℕ) : Fin d → Set ℝ := fun _ => Metric.closedBall 0 n
  have hzero (n : ℕ) : ∀ᵐ x : Space d ∂volume, x ∈ coordinateBox (S n) → f x = 0 :=
    (ae_restrict_iff' (measurableSet_coordinateBox (fun _ => measurableSet_closedBall))).mp
      (hblock (S n) (fun _ => measurableSet_closedBall) (fun _ => measure_closedBall_lt_top.ne))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hzero, Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))]
    with x hx h₀
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  refine (hx n ?_).trans h₀.symm
  intro i _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (PiLp.norm_apply_le x i).trans hn

private theorem tensorLp_indicator {d : ℕ} (S : Fin d → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hfin : ∀ i, volume (S i) ≠ ⊤) :
    tensorLp (fun i => indicatorConstLp 2 (hS i) (hfin i) (1 : ℂ)) =
      indicatorConstLp 2 (measurableSet_coordinateBox hS)
        (by rw [volume_coordinateBox hS]; exact ENNReal.prod_ne_top fun i _ => hfin i) 1 := by
  classical
  apply Lp.ext
  have h := tensorLp_ae_of (fun i => indicatorConstLp 2 (hS i) (hfin i) (1 : ℂ))
    (fun i => (S i).indicator fun _ => 1) (fun i => indicatorConstLp_coeFn)
  have ha : ((indicatorConstLp 2 (measurableSet_coordinateBox hS)
      (by rw [volume_coordinateBox hS]; exact ENNReal.prod_ne_top fun i _ => hfin i)
      (1 : ℂ) : SpaceL2 d) : Space d → ℂ) =ᵐ[volume]
      (coordinateBox S).indicator (fun _ => 1) := indicatorConstLp_coeFn
  filter_upwards [h, ha] with x hx h₀
  rw [hx, h₀]
  by_cases hx : x ∈ coordinateBox S
  · rw [indicator_of_mem hx]
    exact Finset.prod_eq_one fun i _ => indicator_of_mem (hx i (mem_univ i)) _
  · rw [indicator_of_notMem hx]
    have hi : ∃ i, x i ∉ S i := by
      by_contra! h
      exact hx (fun i _ => h i)
    obtain ⟨i, hi⟩ := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

/-- Tensor products of line classes span a dense subspace of Euclidean Lebesgue L². -/
private theorem tensorLp_dense {d : ℕ} :
    (Submodule.span ℂ (range (tensorLp (d := d)))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply eq_zero_of_box_integrals f
  intro S hS hfin
  rw [← L2.inner_indicatorConstLp_one (measurableSet_coordinateBox hS)
    (by rw [volume_coordinateBox hS]; exact ENNReal.prod_ne_top fun i _ => hfin i),
    ← tensorLp_indicator S hS hfin]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self _)) hf


section HilbertSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def closedSpan (s : Set E) : Submodule ℂ E :=
  (Submodule.span ℂ s).topologicalClosure

private theorem closedSpan_le_of_subset {s : Set E} {W : Submodule ℂ E}
    (hW : IsClosed (W : Set E)) (h : s ⊆ W) : closedSpan s ≤ W := by
  exact hW.closure_subset_iff.mpr (Submodule.span_le.mpr h)

private theorem subset_closedSpan (s : Set E) : s ⊆ closedSpan s :=
  fun _ hx => Submodule.le_topologicalClosure _ (Submodule.subset_span hx)

private theorem isClosed_closedSpan (s : Set E) : IsClosed (closedSpan s : Set E) :=
  Submodule.isClosed_topologicalClosure _

private theorem eq_zero_of_basis_inner {ι : Type*} {W : Submodule ℂ E}
    (B : HilbertBasis ι ℂ W) {x : E} (hx : x ∈ W)
    (h : ∀ i, ⟪(B i : E), x⟫_ℂ = 0) : x = 0 := by
  let y : W := ⟨x, hx⟩
  have h' (i : ι) : B.repr y i = 0 := by rw [B.repr_apply_apply]; exact h i
  have he : B.repr y = 0 := by ext i; exact h' i
  have hz := B.repr.injective (he.trans (map_zero B.repr).symm)
  exact congrArg Subtype.val hz

private theorem closedSpan_basis_eq {ι : Type*} {W : Submodule ℂ E}
    (hW : IsClosed (W : Set E)) (B : HilbertBasis ι ℂ W) :
    closedSpan (range fun i => (B i : E)) = W := by
  refine le_antisymm (closedSpan_le_of_subset hW (range_subset_iff.mpr fun i => (B i).property)) ?_
  intro x hx
  let y : W := ⟨x, hx⟩
  have hs := (B.hasSum_repr y).mapL W.subtypeL
  apply (isClosed_closedSpan _).mem_of_tendsto hs
  exact Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (subset_closedSpan _ (mem_range_self (f := fun i => (B i : E)) i))

private theorem exists_basis_of_family {ι : Type*} {W : Submodule ℂ E}
    (hComplete : CompleteSpace W) (v : ι → E) (hmem : ∀ i, v i ∈ W)
    (hv : Orthonormal ℂ v)
    (htotal : ∀ x ∈ W, (∀ i, ⟪v i, x⟫_ℂ = 0) → x = 0) :
    ∃ B : HilbertBasis ι ℂ W, ∀ i, (B i : E) = v i := by
  let v' (i : ι) : W := ⟨v i, hmem i⟩
  have hv' : Orthonormal ℂ v' := hv
  have hspan : (Submodule.span ℂ (range v'))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    apply Subtype.ext
    exact htotal (y : E) y.property fun i => by
      change ⟪v' i, y⟫_ℂ = 0
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self i)) hy
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv' hspan, fun i => by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩

private theorem eq_zero_of_closedSpan_inner {s : Set E} {W : Submodule ℂ E} (hW : closedSpan s = W)
    {x : E} (hx : x ∈ W) (h : ∀ y ∈ s, ⟪y, x⟫_ℂ = 0) : x = 0 := by
  have hle : closedSpan s ≤ (ℂ ∙ x)ᗮ := by
    apply closedSpan_le_of_subset (Submodule.isClosed_orthogonal _)
    intro y hy
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_smul_left, inner_eq_zero_symm.mpr (h y hy), mul_zero]
  have hz : ⟪x, x⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self x) (hle (hW.symm ▸ hx))
  exact inner_self_eq_zero.mp hz

private theorem orthogonal_from_basis {ι : Type*} {W : Submodule ℂ E}
    (hW : IsClosed (W : Set E)) (B : HilbertBasis ι ℂ W) {x : E}
    (hx : ∀ i, ⟪(B i : E), x⟫_ℂ = 0) : x ∈ Wᗮ := by
  have hle : closedSpan (range fun i => (B i : E)) ≤ (ℂ ∙ x)ᗮ := by
    apply closedSpan_le_of_subset (Submodule.isClosed_orthogonal _)
    rintro y ⟨i, rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_smul_left, inner_eq_zero_symm.mpr (hx i), mul_zero]
  rw [closedSpan_basis_eq hW B] at hle
  exact (Submodule.mem_orthogonal _ _).mpr fun y hy =>
    inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_span_singleton_self x) (hle hy))

private def adjacentDetail (V : ℤ → Submodule ℂ E) (j : ℤ) : Submodule ℂ E :=
  V (j + 1) ⊓ (V j)ᗮ

private theorem isClosed_adjacentDetail {V : ℤ → Submodule ℂ E}
    (hV : ∀ j, IsClosed (V j : Set E)) (j : ℤ) :
    IsClosed (adjacentDetail V j : Set E) :=
  (hV (j + 1)).inter (Submodule.isClosed_orthogonal _)

variable [CompleteSpace E]

private theorem projection_eq_of_detail_orthogonal {V : ℤ → Submodule ℂ E}
    (hV : Monotone V) (hclosed : ∀ j, IsClosed (V j : Set E))
    (x : E) (j : ℤ) (hx : x ∈ (adjacentDetail V j)ᗮ) :
    haveI (j : ℤ) : CompleteSpace (V j) := (hclosed j).completeSpace_coe
    (V j).starProjection x = (V (j + 1)).starProjection x := by
  let (j : ℤ) : CompleteSpace (V j) := (hclosed j).completeSpace_coe
  have hle : V j ≤ V (j + 1) := hV (by omega)
  let y : E := (V (j + 1)).starProjection x
  have hy : y ∈ V (j + 1) := Submodule.starProjection_apply_mem _ _
  have hr : x - y ∈ (V (j + 1))ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hy' : y ∈ (adjacentDetail V j)ᗮ := by
    simpa only [sub_sub_cancel] using (adjacentDetail V j)ᗮ.sub_mem hx
      (Submodule.orthogonal_le inf_le_left hr)
  have hyj : y ∈ V j := by
    rw [← Submodule.orthogonal_inf_orthogonal_inf_of_le hle, inf_comm (V j)ᗮ]
    exact ⟨hy', hy⟩
  exact Submodule.eq_starProjection_of_mem_orthogonal hyj (Submodule.orthogonal_le hle hr)

omit [CompleteSpace E] in
private theorem eq_zero_of_level_orthogonal {V : ℤ → Submodule ℂ E}
    (hdense : Dense (⋃ j, (V j : Set E))) {x : E}
    (hx : ∀ j, x ∈ (V j)ᗮ) : x = 0 := by
  have h : ∀ y : E, ⟪y, x⟫_ℂ = 0 := by
    intro y
    refine (isClosed_eq (by fun_prop : Continuous (fun y : E => ⟪y, x⟫_ℂ))
      continuous_const).closure_subset_iff.mpr ?_ (hdense y)
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact Submodule.inner_right_of_mem_orthogonal hj (hx j)
  exact inner_self_eq_zero.mp (h x)

/-- Orthogonality to every detail forces all level projections to coincide. -/
private theorem eq_zero_of_detail_orthogonal {V : ℤ → Submodule ℂ E}
    (hV : Monotone V) (hclosed : ∀ j, IsClosed (V j : Set E))
    (hdense : Dense (⋃ j, (V j : Set E))) (hbot : (⨅ j, V j) = ⊥)
    (x : E) (hx : ∀ j, x ∈ (adjacentDetail V j)ᗮ) : x = 0 := by
  let (j : ℤ) : CompleteSpace (V j) := (hclosed j).completeSpace_coe
  let P (j : ℤ) : E := (V j).starProjection x
  have hs (j : ℤ) : P j = P (j + 1) :=
    projection_eq_of_detail_orthogonal hV hclosed x j (hx j)
  have he (j : ℤ) : P j = P 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hs n).symm.trans ih
    | pred n ih =>
      have hn := hs (-(n : ℤ) - 1)
      rw [sub_add_cancel] at hn
      exact hn.trans ih
  have hzero : P 0 = 0 := by
    have hmem : P 0 ∈ ⨅ j, V j :=
      (Submodule.mem_iInf V).mpr fun j => he j ▸ Submodule.starProjection_apply_mem _ _
    rwa [hbot, Submodule.mem_bot] at hmem
  apply eq_zero_of_level_orthogonal hdense
  intro j
  have h := Submodule.sub_starProjection_mem_orthogonal (K := V j) x
  change x - P j ∈ (V j)ᗮ at h
  rwa [he j, hzero, sub_zero] at h

private theorem eq_zero_of_nonnegative_detail_orthogonal {V : ℤ → Submodule ℂ E}
    (hV : Monotone V) (hclosed : ∀ j, IsClosed (V j : Set E))
    (hdense : Dense (⋃ j, (V j : Set E)))
    (x : E) (h₀ : x ∈ (V 0)ᗮ) (hx : ∀ n : ℕ, x ∈ (adjacentDetail V n)ᗮ) : x = 0 := by
  let (j : ℤ) : CompleteSpace (V j) := (hclosed j).completeSpace_coe
  have hzero (n : ℕ) : (V n).starProjection x = 0 := by
    induction n with
    | zero => exact (V 0).starProjection_apply_eq_zero_iff.mpr h₀
    | succ n ih =>
      rw [Nat.cast_succ, ← projection_eq_of_detail_orthogonal hV hclosed x (n : ℤ) (hx n)]
      exact ih
  apply eq_zero_of_level_orthogonal hdense
  intro j
  have h := (V j.toNat).starProjection_apply_eq_zero_iff.mp (hzero j.toNat)
  exact Submodule.orthogonal_le (hV (by omega : j ≤ (j.toNat : ℤ))) h

omit [CompleteSpace E] in
private theorem detail_family_orthonormal {ι : Type*} {V : ℤ → Submodule ℂ E}
    (hV : Monotone V) (B : ∀ j, HilbertBasis ι ℂ (adjacentDetail V j)) :
    Orthonormal ℂ (fun p : ℤ × ι => (B p.1 p.2 : E)) := by
  have hlt {j l : ℤ} (hjl : j < l) (a b : ι) :
      ⟪(B j a : E), (B l b : E)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (hV (show j + 1 ≤ l by omega) (B j a).property.1) (B l b).property.2
  refine ⟨fun p => (B p.1).orthonormal.norm_eq_one p.2, ?_⟩
  rintro ⟨j, a⟩ ⟨l, b⟩ hne
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · exact hlt hjl a b
  · exact (B j).orthonormal.inner_eq_zero (fun h : a = b => hne (by rw [h]))
  · exact inner_eq_zero_symm.mp (hlt hlj b a)

private theorem homogeneous_basis {ι : Type*} {V : ℤ → Submodule ℂ E}
    (hV : Monotone V) (hclosed : ∀ j, IsClosed (V j : Set E))
    (hdense : Dense (⋃ j, (V j : Set E))) (hbot : (⨅ j, V j) = ⊥)
    (B : ∀ j, HilbertBasis ι ℂ (adjacentDetail V j)) :
    ∃ b : HilbertBasis (ℤ × ι) ℂ E, ∀ j i, b (j, i) = (B j i : E) := by
  let v (p : ℤ × ι) : E := B p.1 p.2
  have hs : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply eq_zero_of_detail_orthogonal hV hclosed hdense hbot x
    intro j
    exact orthogonal_from_basis (isClosed_adjacentDetail hclosed j) (B j) fun i =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self (f := v) (j, i))) hx
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot (detail_family_orthonormal hV B) hs, fun j i => ?_⟩
  change (HilbertBasis.mkOfOrthogonalEqBot _ hs : ℤ × ι → E) (j, i) = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

private theorem inhomogeneous_basis {ι κ : Type*} {V : ℤ → Submodule ℂ E}
    (hV : Monotone V) (hclosed : ∀ j, IsClosed (V j : Set E))
    (hdense : Dense (⋃ j, (V j : Set E))) (A : HilbertBasis κ ℂ (V 0))
    (B : ∀ j, HilbertBasis ι ℂ (adjacentDetail V j)) :
    ∃ b : HilbertBasis (κ ⊕ (ℕ × ι)) ℂ E,
      (∀ k, b (.inl k) = (A k : E)) ∧ (∀ (j : ℕ) i, b (.inr (j, i)) = (B j i : E)) := by
  let v : κ ⊕ (ℕ × ι) → E
    | .inl k => A k
    | .inr (j, i) => B j i
  have hcross (k : κ) (n : ℕ) (i : ι) : ⟪(A k : E), (B n i : E)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (hV (by positivity : (0 : ℤ) ≤ n) (A k).property) (B n i).property.2
  have hv : Orthonormal ℂ v := by
    constructor
    · intro p
      cases p with
      | inl k => exact A.orthonormal.norm_eq_one k
      | inr p => exact (B p.1).orthonormal.norm_eq_one p.2
    · rintro (k | ⟨j, i⟩) (l | ⟨n, m⟩) hne
      · exact A.orthonormal.inner_eq_zero (fun h => hne (congrArg Sum.inl h))
      · exact hcross k n m
      · exact inner_eq_zero_symm.mp (hcross l j i)
      · apply (detail_family_orthonormal hV B).inner_eq_zero
          (i := ((j : ℤ), i)) (j := ((n : ℤ), m))
        intro h
        apply hne
        simpa only [Prod.mk.injEq, Int.natCast_inj, Sum.inr.injEq] using h
  have hs : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hi (p : κ ⊕ (ℕ × ι)) : ⟪v p, x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self p)) hx
    exact eq_zero_of_nonnegative_detail_orthogonal hV hclosed hdense x
      (orthogonal_from_basis (hclosed 0) A fun k => hi (.inl k))
      (fun n => orthogonal_from_basis (isClosed_adjacentDetail hclosed n) (B n) fun i => hi (.inr (n, i)))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv hs, ?_, ?_⟩
  · intro k
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  · intro n i
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

end HilbertSpaces


private def tensorSubspace (d : ℕ) (W : Submodule ℂ L2) : Submodule ℂ (SpaceL2 d) :=
  closedSpan (tensorLp '' Set.univ.pi fun _ : Fin d => (W : Set L2))

private theorem tensorSubspace_mono (d : ℕ) : Monotone (tensorSubspace d) := by
  intro W Z h
  apply closedSpan_le_of_subset (isClosed_closedSpan _)
  rintro _ ⟨u, hu, rfl⟩
  exact subset_closedSpan _ ⟨u, fun i hi => h (hu i hi), rfl⟩

private theorem tensor_mem_of_basis_span {d : ℕ} {ι : Type*} (b : ι → L2)
    (u : Fin d → L2) (hu : ∀ i, u i ∈ Submodule.span ℂ (range b)) :
    tensorLp u ∈ Submodule.span ℂ (range fun r : Fin d → ι => tensorLp fun i => b (r i)) := by
  classical
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hu i)
  have he : u = fun i => ∑ a : (c i).support, c i a • b a := by
    funext i
    rw [Finset.sum_coe_sort _ (fun a : ι => c i a • b a)]
    exact (hc i).symm
  rw [he]
  change tensorMultilinear (fun i => ∑ a : (c i).support, c i a • b a) ∈ _
  rw [MultilinearMap.map_sum]
  apply Submodule.sum_mem
  intro r _
  rw [MultilinearMap.map_smul_univ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => (r i : ι), rfl⟩)

private theorem tensorSubspace_eq_closedSpan {d : ℕ} {ι : Type*} {W : Submodule ℂ L2}
    (b : ι → L2) (h : closedSpan (range b) = W) :
    tensorSubspace d W = closedSpan (range fun r : Fin d → ι => tensorLp fun i => b (r i)) := by
  apply le_antisymm
  · apply closedSpan_le_of_subset (isClosed_closedSpan _)
    rintro _ ⟨u, hu, rfl⟩
    have hz : u ∈ closure (univ.pi fun _ : Fin d => (Submodule.span ℂ (range b) : Set L2)) := by
      rw [closure_pi_set]
      intro i hi
      rw [← Submodule.topologicalClosure_coe]
      change u i ∈ closedSpan (range b)
      rw [h]
      exact hu i hi
    have hm : MapsTo (tensorLp (d := d))
        (univ.pi fun _ : Fin d => (Submodule.span ℂ (range b) : Set L2))
        (closedSpan (range fun r : Fin d → ι => tensorLp fun i => b (r i)) : Set (SpaceL2 d)) :=
      fun v hv => Submodule.le_topologicalClosure _
        (tensor_mem_of_basis_span b v (fun i => hv i (mem_univ i)))
    exact hm.closure_left (tensorContinuous (d := d)).coe_continuous (isClosed_closedSpan _) hz
  · apply closedSpan_le_of_subset (isClosed_closedSpan _)
    rintro _ ⟨r, rfl⟩
    exact subset_closedSpan _ ⟨fun i => b (r i), fun i _ => h ▸ subset_closedSpan _ (mem_range_self _), rfl⟩

private theorem tensorLp_orthonormal {d : ℕ} {ι : Type*}
    (b : ι → L2) (hb : Orthonormal ℂ b) :
    Orthonormal ℂ (fun r : Fin d → ι => tensorLp fun i => b (r i)) := by
  refine ⟨fun r => by simp only [tensorLp_norm, hb.norm_eq_one, Finset.prod_const_one], ?_⟩
  intro r s hne
  rw [tensorLp_inner]
  have h : ∃ i, r i ≠ s i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hb.inner_eq_zero hi)

private theorem tensorSubspace_basis {d : ℕ} {ι : Type*} {W : Submodule ℂ L2}
    (hW : IsClosed (W : Set L2)) (b : HilbertBasis ι ℂ W) :
    ∃ B : HilbertBasis (Fin d → ι) ℂ (tensorSubspace d W),
      ∀ r, (B r : SpaceL2 d) = tensorLp fun i => (b (r i) : L2) := by
  have he := tensorSubspace_eq_closedSpan (d := d) _ (closedSpan_basis_eq hW b)
  apply exists_basis_of_family (isClosed_closedSpan _).completeSpace_coe
    (fun r : Fin d → ι => tensorLp fun i => (b (r i) : L2))
  · intro r
    exact subset_closedSpan _ ⟨fun i => (b (r i) : L2), fun i _ => (b (r i)).property, rfl⟩
  · have ho : Orthonormal ℂ (fun i => (b i : L2)) := b.orthonormal
    exact tensorLp_orthonormal (d := d) (fun i => (b i : L2)) ho
  · intro x hx h
    exact eq_zero_of_closedSpan_inner he.symm hx (by rintro _ ⟨r, rfl⟩; exact h r)

private theorem tensorSubspace_top (d : ℕ) : tensorSubspace d ⊤ = ⊤ := by
  have he : (univ.pi fun _ : Fin d => ((⊤ : Submodule ℂ L2) : Set L2)) = univ := by simp
  change closedSpan (tensorLp '' _) = _
  rw [he, image_univ]
  exact tensorLp_dense

private theorem tensorLevel_dense {d : ℕ} {V : ℤ → Submodule ℂ L2}
    (hV : Monotone V) (hdense : Dense (⋃ j, (V j : Set L2))) :
    Dense (⋃ j, (tensorSubspace d (V j) : Set (SpaceL2 d))) := by
  let J : Submodule ℂ (SpaceL2 d) := ⨆ j, tensorSubspace d (V j)
  have hj : (J : Set (SpaceL2 d)) = ⋃ j, (tensorSubspace d (V j) : Set (SpaceL2 d)) :=
    Submodule.coe_iSup_of_directed _ ((tensorSubspace_mono d).comp hV).directed_le
  have htop : tensorSubspace d ⊤ ≤ J.topologicalClosure := by
    apply closedSpan_le_of_subset J.isClosed_topologicalClosure
    rintro _ ⟨u, _, rfl⟩
    have hu : u ∈ closure (univ.pi fun _ : Fin d => ⋃ j, (V j : Set L2)) := by
      rw [closure_pi_set]
      intro i _
      exact hdense (u i)
    refine Set.MapsTo.closure_left ?_ (tensorContinuous (d := d)).coe_continuous
      J.isClosed_topologicalClosure hu
    intro v hv
    have hv' (i : Fin d) : ∃ j : ℤ, v i ∈ V j := mem_iUnion.mp (hv i (mem_univ i))
    choose j hj' using hv'
    let l : ℤ := ∑ i, max (j i) 0
    have hl (i : Fin d) : j i ≤ l :=
      (le_max_left _ _).trans (Finset.single_le_sum (fun k _ => le_max_right (j k) 0) (Finset.mem_univ i))
    apply J.le_topologicalClosure
    apply (le_iSup (fun j => tensorSubspace d (V j)) l)
    exact subset_closedSpan _ ⟨v, fun i _ => hV (hl i) (hj' i), rfl⟩
  rw [tensorSubspace_top] at htop
  rw [← hj, Submodule.dense_iff_topologicalClosure_eq_top]
  exact top_le_iff.mp htop

/-- One line coordinate suffices to test the intersection against the total tensor family. -/
private theorem tensorLevel_zero_intersection {d : ℕ} (hd : 0 < d) {V : ℤ → Submodule ℂ L2}
    (B : ∀ j, HilbertBasis ℤ ℂ (adjacentDetail V j))
    (A : HilbertBasis (ℤ × ℤ) ℂ L2) (hA : ∀ j k, A (j, k) = (B j k : L2)) :
    (⨅ j, tensorSubspace d (V j)) = ⊥ := by
  let b (p : ℤ × ℤ) : L2 := A p
  have hb : closedSpan (range b) = ⊤ := A.dense_span
  have hspan := tensorSubspace_eq_closedSpan (d := d) b hb
  rw [tensorSubspace_top] at hspan
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply eq_zero_of_closedSpan_inner hspan.symm (Submodule.mem_top : x ∈ ⊤)
  rintro _ ⟨r, rfl⟩
  let i : Fin d := ⟨0, hd⟩
  have hri : b (r i) ∈ (V (r i).1)ᗮ := by
    cases h : r i with
    | mk j k =>
      change A (j, k) ∈ (V j)ᗮ
      rw [hA]
      exact (B j k).property.2
  have hxj := (Submodule.mem_iInf (fun j => tensorSubspace d (V j))).mp hx (r i).1
  have hle : tensorSubspace d (V (r i).1) ≤ (ℂ ∙ tensorLp (fun s => b (r s)))ᗮ := by
    apply closedSpan_le_of_subset (Submodule.isClosed_orthogonal _)
    rintro _ ⟨v, hv, rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_smul_left, tensorLp_inner,
      Finset.prod_eq_zero (Finset.mem_univ i) (inner_eq_zero_symm.mp
        (Submodule.inner_right_of_mem_orthogonal (hv i (mem_univ i)) hri)), mul_zero]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (hle hxj)


private def lineStep {V : ℤ → Submodule ℂ L2} {j : ℤ}
    (A : HilbertBasis ℤ ℂ (V j)) (B : HilbertBasis ℤ ℂ (adjacentDetail V j)) :
    Bool × ℤ → L2
  | (false, k) => A k
  | (true, k) => B k

private theorem lineStep_orthonormal {V : ℤ → Submodule ℂ L2} {j : ℤ}
    (A : HilbertBasis ℤ ℂ (V j)) (B : HilbertBasis ℤ ℂ (adjacentDetail V j)) :
    Orthonormal ℂ (lineStep A B) := by
  have hcross (k l : ℤ) : ⟪(A k : L2), (B l : L2)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (A k).property (B l).property.2
  refine ⟨fun ⟨e, k⟩ => ?_, ?_⟩
  · cases e
    · exact A.orthonormal.norm_eq_one k
    · exact B.orthonormal.norm_eq_one k
  · rintro ⟨e, k⟩ ⟨f, l⟩ h
    have hkl : e = f → k ≠ l := fun h₁ h₂ => h (Prod.ext h₁ h₂)
    cases e <;> cases f
    · exact A.orthonormal.inner_eq_zero (hkl rfl)
    · exact hcross k l
    · exact inner_eq_zero_symm.mp (hcross l k)
    · exact B.orthonormal.inner_eq_zero (hkl rfl)

private theorem lineStep_basis {V : ℤ → Submodule ℂ L2} {j : ℤ}
    (hV : Monotone V) (hclosed : ∀ j, IsClosed (V j : Set L2))
    (A : HilbertBasis ℤ ℂ (V j)) (B : HilbertBasis ℤ ℂ (adjacentDetail V j)) :
    ∃ C : HilbertBasis (Bool × ℤ) ℂ (V (j + 1)), ∀ p, (C p : L2) = lineStep A B p := by
  have hle : V j ≤ V (j + 1) := hV (by omega)
  refine exists_basis_of_family (hclosed _).completeSpace_coe (lineStep A B) ?_
    (lineStep_orthonormal A B) ?_
  · rintro ⟨e, k⟩
    cases e
    · exact hle (A k).property
    · exact (B k).property.1
  · intro x hx h
    let : CompleteSpace (V j) := (hclosed j).completeSpace_coe
    have hB : x ∈ (adjacentDetail V j)ᗮ :=
      orthogonal_from_basis (isClosed_adjacentDetail hclosed j) B (fun k => h (true, k))
    have hxj : x ∈ V j := by
      rw [← Submodule.orthogonal_inf_orthogonal_inf_of_le hle, inf_comm (V j)ᗮ]
      exact ⟨hB, hx⟩
    exact eq_zero_of_basis_inner A hxj fun k => h (false, k)

/-- In the product basis of the next level, the all-scaling type spans the preceding level.
The remaining binary types form the basis of the orthogonal detail. -/
private theorem tensorDetail_basis {d : ℕ} {V : ℤ → Submodule ℂ L2} {j : ℤ}
    (hV : Monotone V) (hclosed : ∀ j, IsClosed (V j : Set L2))
    (A : HilbertBasis ℤ ℂ (V j)) (B : HilbertBasis ℤ ℂ (adjacentDetail V j)) :
    ∃ W : HilbertBasis (WaveletType d × Translation d) ℂ
        (adjacentDetail (fun l => tensorSubspace d (V l)) j),
      ∀ ε k, (W (ε, k) : SpaceL2 d) = tensorLp (fun i => lineStep A B (ε.val i, k i)) := by
  let T (l : ℤ) := tensorSubspace d (V l)
  let v (p : BinaryType d × Translation d) : SpaceL2 d :=
    tensorLp fun i => lineStep A B (p.1 i, p.2 i)
  obtain ⟨C, hC⟩ := lineStep_basis hV hclosed A B
  obtain ⟨C', hC'⟩ := tensorSubspace_basis (d := d) (hclosed (j + 1)) C
  obtain ⟨A', hA'⟩ := tensorSubspace_basis (d := d) (hclosed j) A
  have hTv (p : BinaryType d × Translation d) : v p ∈ T (j + 1) := by
    have he : v p = (C' (fun i => (p.1 i, p.2 i)) : SpaceL2 d) := by
      rw [hC']
      simp only [v, hC]
    exact he ▸ (C' (fun i => (p.1 i, p.2 i))).property
  have hv : Orthonormal ℂ v :=
    (tensorLp_orthonormal (d := d) (lineStep A B) (lineStep_orthonormal A B)).comp
      (fun p : BinaryType d × Translation d => fun i => (p.1 i, p.2 i)) (by
        intro p q he
        exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun he i))
          (funext fun i => congrArg Prod.snd (congrFun he i)))
  have hA'' (k : Translation d) : (A' k : SpaceL2 d) = v ((fun _ => false), k) :=
    hA' k
  let v' (p : WaveletType d × Translation d) : SpaceL2 d := v (p.1.val, p.2)
  have hfinite : IsClosed (adjacentDetail T j : Set (SpaceL2 d)) :=
    isClosed_adjacentDetail (fun l => isClosed_closedSpan _) j
  have hmem (p : WaveletType d × Translation d) : v' p ∈ adjacentDetail T j := by
    refine ⟨hTv (p.1.val, p.2), ?_⟩
    have hclosedTj : IsClosed (T j : Set (SpaceL2 d)) := isClosed_closedSpan _
    apply orthogonal_from_basis hclosedTj A'
    intro k
    rw [hA'']
    exact hv.inner_eq_zero (fun h => p.1.property (congrArg Prod.fst h).symm)
  have horth : Orthonormal ℂ v' :=
    hv.comp (fun p : WaveletType d × Translation d => (p.1.val, p.2))
      (Subtype.val_injective.prodMap Function.injective_id)
  obtain ⟨D, hD⟩ := exists_basis_of_family hfinite.completeSpace_coe v' hmem horth (by
    intro x hx h
    apply eq_zero_of_basis_inner C' hx.1
    intro r
    let ε : BinaryType d := fun i => (r i).1
    let k : Translation d := fun i => (r i).2
    have he : (C' r : SpaceL2 d) = v (ε, k) := by
      rw [hC']
      simp only [v, ε, k, hC, Prod.eta]
    rw [he]
    by_cases hε : ε = fun _ => false
    · rw [hε, ← hA'']
      exact Submodule.inner_right_of_mem_orthogonal (A' k).property hx.2
    · exact h (⟨ε, hε⟩, k))
  exact ⟨D, fun ε k => hD (ε, k)⟩

/-- The real line Meyer functions generate the homogeneous and inhomogeneous bases
in every positive dimension. -/
theorem existsMeyerSystem : Spec.existsMeyerSystem := by
  classical
  obtain ⟨φ, ψ, V, h⟩ := existsLineMultiresolution
  refine ⟨φ, ψ, V, h, ?_⟩
  intro d hd
  let u (ε : BinaryType d) (i : Fin d) : SchwartzMap ℝ ℂ := Spec.select φ ψ (ε i)
  have hu (ε : BinaryType d) (i : Fin d) :
      HasCompactSupport (𝓕 (u ε i) : SchwartzMap ℝ ℂ).toFun := by
    unfold u
    cases ε i
    · exact h.functions.scaling_frequency_compact
    · exact h.functions.wavelet_frequency_compact
  let U (ε : BinaryType d) : Test d := tensorSchwartz (u ε) (hu ε)
  have hU (ε : BinaryType d) (x : Space d) :
      U ε x = ∏ i, u ε i (x i) := tensorSchwartz_apply (u ε) (hu ε) x
  let T (j : ℤ) := tensorSubspace d (V j)
  have hclosed (j : ℤ) : IsClosed (T j : Set (SpaceL2 d)) := isClosed_closedSpan _
  have hmon : Monotone T := (tensorSubspace_mono d).comp h.increasing
  have hdense : Dense (⋃ j, (T j : Set (SpaceL2 d))) := tensorLevel_dense h.increasing h.dense_union
  choose A hA using h.scaling_basis
  have hline : ∀ j, ∃ B : HilbertBasis ℤ ℂ (adjacentDetail V j),
      ∀ k, (B k : L2) = AN06.Wavelets.dyadicTranslate j k (ψ.toLp 2) := h.detail_basis
  choose B hB using hline
  obtain ⟨C, hC⟩ := homogeneous_basis h.increasing h.closed_levels h.dense_union
    h.zero_intersection B
  have hbot : (⨅ j, T j) = ⊥ := tensorLevel_zero_intersection hd B C hC
  choose A' hA' using fun j => tensorSubspace_basis (d := d) (h.closed_levels j) (A j)
  choose B' hB' using fun j => tensorDetail_basis (d := d) (j := j)
    h.increasing h.closed_levels (A j) (B j)
  have hscale (j : ℤ) (k : Translation d) :
      (A' j k : SpaceL2 d) = (dyadicSchwartz j k (U fun _ => false)).toLp 2 := by
    rw [dyadicSchwartz_toLp_product _ _ (hU _), hA']
    congr 1
    funext i
    exact hA j (k i)
  have hdetail (j : ℤ) (ε : WaveletType d) (k : Translation d) :
      (B' j (ε, k) : SpaceL2 d) = (dyadicSchwartz j k (U ε)).toLp 2 := by
    rw [dyadicSchwartz_toLp_product _ _ (hU _), hB']
    congr 1
    funext i
    dsimp only [u]
    cases ε.val i
    · exact hA j (k i)
    · exact hB j (k i)
  refine ⟨U, T, {
    tensor_apply := hU
    tensor_real := tensor_real h.functions hU
    closed_levels := hclosed
    increasing := hmon
    dense_union := hdense
    zero_intersection := hbot
    scaling_basis := fun j => ⟨A' j, hscale j⟩
    detail_basis := fun j => ⟨B' j, hdetail j⟩
    homogeneous_basis := ?_
    inhomogeneous_basis := ?_
    annular_support := tensor_annular_support h.functions hU
    moment_cancel := ?_
    affine_moment_cancel := ?_ }⟩
  · obtain ⟨C', hC'⟩ := homogeneous_basis hmon hclosed hdense hbot B'
    exact ⟨C', fun j ε k => (hC' j (ε, k)).trans (hdetail j ε k)⟩
  · obtain ⟨C', hC₀, hC₁⟩ := inhomogeneous_basis hmon hclosed hdense (A' 0) B'
    exact ⟨C', fun k => (hC₀ k).trans (hscale 0 k),
      fun j ε k => (hC₁ j (ε, k)).trans (hdetail j ε k)⟩
  · intro ε
    obtain ⟨i, hi⟩ := has_true_coordinate ε
    apply momentTests_of_coordinate_product (U ε) (u ε) (hU ε) i
    change (𝓕 (Spec.select φ ψ (ε.val i)) : SchwartzMap ℝ ℂ).toFun =ᶠ[𝓝 0] 0
    rw [hi]
    exact h.functions.wavelet_frequency_gap
  · intro ε j k
    obtain ⟨i, hi⟩ := has_true_coordinate ε
    apply momentTests_of_coordinate_product (dyadicSchwartz j k (U ε))
      (fun l => affineSchwartz j (k l) (u ε l)) (dyadicSchwartz_product _ _ (hU ε) j k) i
    change (𝓕 (affineSchwartz j (k i) (Spec.select φ ψ (ε.val i))) :
      SchwartzMap ℝ ℂ).toFun =ᶠ[𝓝 0] 0
    rw [hi]
    exact affine_spectrum_gap h.functions.wavelet_frequency_gap j (k i)

end FourierAN06.Meyer
