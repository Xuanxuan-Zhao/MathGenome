import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.TestedBlockSums
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

/-! Distributional summation for frequency-localized dyadic arrays. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology FourierTransform LineDeriv

namespace FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

variable {d : ℕ}

abbrev FourierSupported := @Specs.FourierAN06.Scales.FourierSupported
abbrev dyadicBand := @Specs.FourierAN06.Scales.dyadicBand
abbrev inhomogeneousBand := @Specs.FourierAN06.Scales.inhomogeneousBand
abbrev transposeBlock := @Specs.FourierAN06.Scales.transposeBlock
private abbrev testSeminorm := @Specs.FourierAN06.Scales.testSeminorm

private theorem isClosed_radialBand (c C : ℝ) :
    IsClosed {ξ : Euclidean d | c ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C} :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private theorem isOpen_radialBand (c C : ℝ) :
    IsOpen {ξ : Euclidean d | c < ‖ξ‖ ∧ ‖ξ‖ < C} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem exists_auxiliaryAnnular : Specs.FourierAN06.Scales.existsAuxiliaryAnnularType := by
  intro d _ c C hc hC
  let S : Set (Euclidean d) := {ξ | c / 4 < ‖ξ‖ ∧ ‖ξ‖ < C + 2}
  let T : Set (Euclidean d) := {ξ | c / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C + 1}
  have hTS : T ⊆ S := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨f, hf, -, hs, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (isOpen_radialBand (d := d) _ _)
      (isClosed_radialBand (d := d) _ _) hTS
  have hF : tsupport (fun x => (f x : ℂ)) ⊆ {ξ | c / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C + 2} := by
    apply closure_minimal _ (isClosed_radialBand _ _)
    intro x hx
    have hfx : x ∈ Function.support f := fun h => hx (by simpa using h)
    have hxS := hs ▸ hfx
    exact ⟨hxS.1.le, hxS.2.le⟩
  let b : AnnularSymbol d :=
    { toFun := fun x => f x
      smooth := Complex.ofRealCLM.contDiff.comp hf
      compactSupport := (isCompact_closedBall (0 : Euclidean d) (C + 2)).of_isClosed_subset
        (isClosed_tsupport _) (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right]
          using (hF hx).2)
      innerRadius := c / 4
      outerRadius := C + 2
      innerRadius_pos := by linarith
      innerRadius_le_outerRadius := by linarith
      support_subset := hF }
  let U : Set (Euclidean d) := {ξ | c / 2 < ‖ξ‖ ∧ ‖ξ‖ < C + 1}
  refine ⟨b, U, isOpen_radialBand _ _, ?_, ?_⟩
  · intro x hx
    have hr : c ≤ ‖x‖ ∧ ‖x‖ ≤ C := by
      simpa [Specs.FourierAN06.Scales.dyadicBand] using hx
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro x hx
    have hxT : x ∈ T := ⟨hx.1.le, hx.2.le⟩
    change (f x : ℂ) = 1
    rw [(hOne x).mp hxT, Complex.ofReal_one]

private theorem exists_auxiliaryLow (R : ℝ) :
    ∃ (b : CompactSymbol d) (U : Set (Euclidean d)), IsOpen U ∧
      Metric.closedBall 0 R ⊆ U ∧ Set.EqOn (b : Euclidean d → ℂ) (fun _ => 1) U := by
  let S := Metric.ball (0 : Euclidean d) (R + 2)
  let T := Metric.closedBall (0 : Euclidean d) (R + 1)
  obtain ⟨f, hf, -, hs, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (s := S) (t := T)
      Metric.isOpen_ball Metric.isClosed_closedBall
      (Metric.closedBall_subset_ball (by linarith))
  have hF : tsupport (fun x => (f x : ℂ)) ⊆ Metric.closedBall 0 (R + 2) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply Metric.ball_subset_closedBall
    change x ∈ S
    rw [← hs]
    exact fun h => hx (by simpa using h)
  refine ⟨⟨fun x => f x, Complex.ofRealCLM.contDiff.comp hf,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hF⟩,
    Metric.ball 0 (R + 1), Metric.isOpen_ball,
    Metric.closedBall_subset_ball (by linarith), ?_⟩
  intro x hx
  change (f x : ℂ) = 1
  rw [(hOne x).mp (Metric.ball_subset_closedBall hx), Complex.ofReal_one]

private theorem norm_dyadic_smul (j : ℤ) (x : Euclidean d) :
    ‖(2 : ℝ) ^ (-j) • x‖ = (2 : ℝ) ^ (-j) * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

private theorem dyadicBand_preimage (c C : ℝ) (j : ℤ) :
    dyadicBand (d := d) c C j =
      (fun x : Euclidean d => (2 : ℝ) ^ (-j) • x) ⁻¹' dyadicBand c C 0 := by
  ext x
  change (c * (2 : ℝ)^j ≤ ‖x‖ ∧ ‖x‖ ≤ C * (2 : ℝ)^j) ↔
    (c * (2 : ℝ)^(0 : ℤ) ≤ ‖(2 : ℝ)^(-j) • x‖ ∧
      ‖(2 : ℝ)^(-j) • x‖ ≤ C * (2 : ℝ)^(0 : ℤ))
  rw [zpow_zero, mul_one, mul_one, norm_dyadic_smul, zpow_neg]
  have h : 0 < (2 : ℝ) ^ j := by positivity
  simp only [inv_mul_eq_div, le_div_iff₀ h, div_le_iff₀ h]

private theorem support_dilate_subset (b : AnnularSymbol d) (j : ℤ) :
    tsupport (b.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) ⊆
      dyadicBand b.innerRadius b.outerRadius j := by
  let H : Euclidean d ≃ₜ Euclidean d :=
    Homeomorph.smulOfNeZero ((2 : ℝ) ^ (-j)) (by positivity)
  change tsupport ((b : Euclidean d → ℂ) ∘ H) ⊆ _
  rw [tsupport_comp_eq_preimage, dyadicBand_preimage]
  intro x hx
  change (2 : ℝ) ^ (-j) • x ∈ dyadicBand b.innerRadius b.outerRadius 0
  have h := b.support_subset hx
  change b.innerRadius ≤ ‖(2 : ℝ) ^ (-j) • x‖ ∧
    ‖(2 : ℝ) ^ (-j) • x‖ ≤ b.outerRadius at h
  simpa only [Specs.FourierAN06.Scales.dyadicBand, mem_ofPred_eq, zpow_zero, mul_one] using h

/-- The symbol at any fixed homogeneous scale is itself annular. -/
theorem exists_annular_dilate (b : AnnularSymbol d) (j : ℤ) :
    ∃ a : AnnularSymbol d, a.toCompactSymbol = b.toCompactSymbol.dyadicDilate j := by
  refine ⟨{ toCompactSymbol := b.toCompactSymbol.dyadicDilate j
            innerRadius := b.innerRadius * (2 : ℝ)^j
            outerRadius := b.outerRadius * (2 : ℝ)^j
            innerRadius_pos := mul_pos b.innerRadius_pos (by positivity)
            innerRadius_le_outerRadius := mul_le_mul_of_nonneg_right
              b.innerRadius_le_outerRadius (by positivity)
            support_subset := support_dilate_subset b j }, rfl⟩

private theorem block_apply_transpose (b : CompactSymbol d) (T : Tempered.Distribution d)
    (v : Schwartz d) : block b T v = T (transposeBlock b v) := rfl

private theorem block_eq_self_of_plateau (b : CompactSymbol d)
    (T : Tempered.Distribution d) {K U : Set (Euclidean d)}
    (hT : FourierSupported T K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hb : Set.EqOn (b : Euclidean d → ℂ) (fun _ => 1) U) :
    block b T = T := by
  ext v
  let w := (schwartzFourier d).symm v
  change Tempered.fourier d T (SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) w) = T v
  have he : Tempered.fourier d T w = T v := by
    change T (schwartzFourier d ((schwartzFourier d).symm v)) = T v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [← he, ← sub_eq_zero, ← map_sub]
  apply hT
  apply disjoint_left.mpr
  intro x hx hK
  have hz : ((SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) w - w : Schwartz d) :
      Euclidean d → ℂ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU.mem_nhds (hKU hK)] with y hy
    rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply
      (b.compactSupport.hasTemperateGrowth b.smooth), hb hy]
    simp
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx

private theorem block_eq_zero_of_disjoint (b : CompactSymbol d)
    (T : Tempered.Distribution d) {K : Set (Euclidean d)}
    (hT : FourierSupported T K)
    (hb : Disjoint (tsupport (b : Euclidean d → ℂ)) K) :
    block b T = 0 := by
  ext v
  exact hT _ (hb.mono_left (fun _ hx => (SchwartzMap.tsupport_smulLeftCLM_subset _ _ hx).2))

private theorem block_dilate_eq_self (b : AnnularSymbol d)
    (T : Tempered.Distribution d) (c C : ℝ) (j : ℤ)
    {U : Set (Euclidean d)} (hU : IsOpen U) (hKU : dyadicBand c C 0 ⊆ U)
    (hb : Set.EqOn (b : Euclidean d → ℂ) (fun _ => 1) U)
    (hT : FourierSupported T (dyadicBand c C j)) :
    block (b.toCompactSymbol.dyadicDilate j) T = T := by
  let f : Euclidean d → Euclidean d := fun x => (2 : ℝ)^(-j) • x
  apply block_eq_self_of_plateau _ _ hT (hU.preimage (continuous_const_smul _ : Continuous f))
  · rw [dyadicBand_preimage]
    exact preimage_mono hKU
  · intro x hx
    exact hb hx

/-- Taking the Fourier transform shows that a multiplier output has the symbol's support. -/
theorem fourierSupported_block (b : CompactSymbol d) (T : Tempered.Distribution d) :
    FourierSupported (block b T) (tsupport (b : Euclidean d → ℂ)) := by
  intro v hv
  change ((Tempered.fourier d) ((Tempered.fourier d).symm
    (Tempered.multiply (b : Euclidean d → ℂ) (Tempered.fourier d T)))) v = 0
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change Tempered.fourier d T (SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) v) = 0
  suffices H : SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) v = 0 by simp [H]
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (b.compactSupport.hasTemperateGrowth b.smooth)]
  change b x * v x = 0
  by_cases hx : v x = 0
  · simp [hx]
  · have hvx : x ∈ tsupport v := subset_closure hx
    have hbx : x ∉ tsupport (b : Euclidean d → ℂ) := fun h => disjoint_left.mp hv hvx h
    simp [image_eq_zero_of_notMem_tsupport hbx]

private theorem FourierSupported.mono {T : Tempered.Distribution d} {K L : Set (Euclidean d)}
    (h : FourierSupported T K) (hKL : K ⊆ L) : FourierSupported T L :=
  fun v hv => h v (hv.mono_right hKL)

private theorem transposeBlock_mem_momentTests (b : AnnularSymbol d) (v : Schwartz d) :
    transposeBlock b.toCompactSymbol v ∈ momentTests d := by
  apply Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero
  have h0 : (0 : Euclidean d) ∉ tsupport (b : Euclidean d → ℂ) := by
    intro h
    have hh := (b.support_subset h).1
    simpa using (not_le_of_gt b.innerRadius_pos) (by simpa using hh)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with x hx
  rw [SchwartzMap.smulLeftCLM_apply_apply
    (b.compactSupport.hasTemperateGrowth b.smooth)]
  change b x = 0 at hx
  change b x • ((schwartzFourier d).symm v) x = 0
  simp [hx]

/-- The localized test action agrees with the multiplier on the polynomial quotient. -/
theorem annularBlock_apply_restrict (b : AnnularSymbol d) (j : ℤ)
    (T : Tempered.Distribution d) (v : Schwartz d) :
    ∃ hv : transposeBlock (b.toCompactSymbol.dyadicDilate j) v ∈ momentTests d,
      annularBlock b j (Submodule.Quotient.mk T) v =
        restrict d T ⟨transposeBlock (b.toCompactSymbol.dyadicDilate j) v, hv⟩ := by
  obtain ⟨a, ha⟩ := exists_annular_dilate b j
  have hv := transposeBlock_mem_momentTests a v
  rw [ha] at hv
  refine ⟨hv, ?_⟩
  rw [annularBlock_mk, block_apply_transpose, restrict_apply]

private theorem finite_annular_overlap (c C l R : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hl : 0 < l) (_hR : 0 < R) :
    {j : ℤ | ¬Disjoint (dyadicBand (d := d) l R 0) (dyadicBand c C j)}.Finite := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (C / l) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (R / c) (by norm_num : (1 : ℝ) < 2)
  refine (Set.finite_Icc (-(a : ℤ)) (b : ℤ)).subset ?_
  intro j hj
  obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hj
  change l * (2 : ℝ)^(0 : ℤ) ≤ ‖x‖ ∧ ‖x‖ ≤ R * (2 : ℝ)^(0 : ℤ) at hx
  simp only [zpow_zero, mul_one] at hx
  change c * (2 : ℝ)^j ≤ ‖x‖ ∧ ‖x‖ ≤ C * (2 : ℝ)^j at hx'
  have hlow : l / C ≤ (2 : ℝ)^j := (div_le_iff₀ hC).mpr (by
    rw [mul_comm]; exact hx.1.trans hx'.2)
  have hhigh : (2 : ℝ)^j ≤ R / c := (le_div_iff₀ hc).mpr (by
    rw [mul_comm]; exact hx'.1.trans hx.2)
  have ha' : (2 : ℝ)^(-(a : ℤ)) ≤ l / C := by
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    exact ha.le
  exact ⟨(zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (ha'.trans hlow),
    (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (hhigh.trans (by simpa only [zpow_natCast] using hb.le))⟩

private theorem finite_inhomogeneous_overlap_of_bounded {K : Set (Euclidean d)}
    (hK : Bornology.IsBounded K) (R c C : ℝ) (hc : 0 < c) :
    {j : ℕ | ¬Disjoint K (inhomogeneousBand R c C j)}.Finite := by
  obtain ⟨r, hr⟩ := hK.subset_closedBall (0 : Euclidean d)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / c) (by norm_num : (1 : ℝ) < 2)
  refine (Set.finite_Iic n).subset ?_
  intro j hj
  cases j with
  | zero => exact Nat.zero_le n
  | succ k =>
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hj
    have hxr : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hr hx
    have hl : c * (2 : ℝ) ^ ((k : ℤ) + 1) ≤ ‖x‖ := hx'.1
    have hle : (2 : ℝ) ^ ((k : ℤ) + 1) ≤ r / c :=
      (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hl.trans hxr)
    have hlt : (k : ℤ) + 1 < (n : ℤ) :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        (hle.trans_lt (by simpa only [zpow_natCast] using hn))
    change k + 1 ≤ n
    omega

private theorem finite_inhomogeneous_overlap (b : CompactSymbol d) (R c C : ℝ) (hc : 0 < c) :
    {j : ℕ | ¬Disjoint (tsupport (b : Euclidean d → ℂ)) (inhomogeneousBand R c C j)}.Finite :=
  finite_inhomogeneous_overlap_of_bounded b.compactSupport.isBounded R c C hc

private theorem product_coordinates_eq_monomial {n : ℕ} (i : Fin n → Fin d) :
    ∃ α : Fin d → ℕ, ∀ x : Euclidean d, (∏ a, (x (i a) : ℂ)) = monomial α x := by
  classical
  let α (b : Fin d) := (Finset.univ.filter fun a => i a = b).card
  refine ⟨α, fun x => ?_⟩
  rw [← Finset.prod_fiberwise' Finset.univ i (fun b => (x b : ℂ))]
  simp [α, monomial, Specs.FourierAN06.Scales.monomial, Finset.prod_const]

private theorem fourier_flat_of_moments (v : momentTests d) (n : ℕ) :
    iteratedFDeriv ℝ n (𝓕 (v.1 : Euclidean d → ℂ)) 0 = 0 := by
  classical
  let h : Euclidean d → ℂ := v.1
  let F := iteratedFDeriv ℝ n (𝓕 h) (0 : Euclidean d)
  change F = 0
  have hF : F.toMultilinearMap = (0 : Euclidean d [×n]→L[ℝ] ℂ).toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ : Fin n => (coordinateBasis d).toBasis)
    intro i
    change F (fun a => coordinateBasis d (i a)) = 0
    obtain ⟨α, hα⟩ := product_coordinates_eq_monomial i
    have hm := (mem_momentTests_iff v.1).mp v.2 α
    have hInt (k : ℕ) : Integrable (fun x => ‖x‖ ^ k * ‖h x‖) volume :=
      v.1.integrable_pow_mul volume k
    have hMeas : AEStronglyMeasurable h volume := v.1.continuous.aestronglyMeasurable
    dsimp only [F]
    rw [Real.iteratedFDeriv_fourier (N := (⊤ : ℕ∞)) (fun k _ => hInt k) hMeas (by simp : (n : ℕ∞) ≤ ⊤),
      Real.fourier_continuousMultilinearMap_apply
        (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hInt n) hMeas),
      Real.fourier_eq]
    have hcoord (x : Euclidean d) (a : Fin n) : inner ℝ x (coordinateBasis d (i a)) = x (i a) := by
      change inner ℝ x (EuclideanSpace.basisFun (Fin d) ℝ (i a)) = _
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      simp
    calc
      _ = ∫ x : Euclidean d, (- (2 * (Real.pi : ℂ) * Complex.I)) ^ n *
            (monomial α x * v.1 x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        change Real.fourierChar (-inner ℝ x (0 : Euclidean d)) •
          VectorFourier.fourierPowSMulRight (innerSL ℝ) h x n
            (fun a => coordinateBasis d (i a)) = _
        rw [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
          VectorFourier.fourierPowSMulRight_apply]
        change (- (2 * (Real.pi : ℂ) * Complex.I)) ^ n •
          (∏ a : Fin n, inner ℝ x (coordinateBasis d (i a))) • h x = _
        simp_rw [hcoord]
        rw [Complex.real_smul, Complex.ofReal_prod, hα]
        rfl
      _ = 0 := by rw [integral_const_mul, hm, mul_zero]
  exact ContinuousMultilinearMap.toMultilinearMap_injective hF

private theorem fourierInv_flat_of_moments (v : momentTests d) (n : ℕ) :
    iteratedFDeriv ℝ n ((schwartzFourier d).symm v.1 : Euclidean d → ℂ) 0 = 0 := by
  change iteratedFDeriv ℝ n ((𝓕⁻ v.1 : Schwartz d) : Euclidean d → ℂ) 0 = 0
  rw [SchwartzMap.fourierInv_coe]
  have he : 𝓕⁻ (v.1 : Euclidean d → ℂ) =
      fun x : Euclidean d => 𝓕 (v.1 : Euclidean d → ℂ) ((-1 : ℝ) • x) := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg, neg_one_smul]
  rw [he, iteratedFDeriv_comp_const_smul]
  · change (-1 : ℝ)^n • iteratedFDeriv ℝ n (𝓕 (v.1 : Euclidean d → ℂ))
      ((-1 : ℝ) • (0 : Euclidean d)) = 0
    rw [smul_zero, fourier_flat_of_moments, smul_zero]
  · exact ((𝓕 v.1 : Schwartz d).smooth ⊤).of_le (by simp)

private theorem norm_derivative_le_of_flat (v : Schwartz d)
    (hv : ∀ n, iteratedFDeriv ℝ n (v : Euclidean d → ℂ) 0 = 0)
    (N n : ℕ) (x : Euclidean d) :
    ‖iteratedFDeriv ℝ n (v : Euclidean d → ℂ) x‖ ≤
      ‖x‖ ^ N * SchwartzMap.seminorm ℂ 0 (n + N) v := by
  induction N generalizing n x with
  | zero => simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ v n x
  | succ N ih =>
    let B := Metric.closedBall (0 : Euclidean d) ‖x‖
    let Dv := iteratedFDeriv ℝ n (v : Euclidean d → ℂ)
    have hd : Differentiable ℝ Dv :=
      (v.smooth (n + 1 : ℕ)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
    have hderiv (y : Euclidean d) (hy : y ∈ B) :
        ‖fderiv ℝ Dv y‖ ≤ ‖x‖ ^ N * SchwartzMap.seminorm ℂ 0 (n + (N + 1)) v := by
      have hnorm : ‖y‖ ≤ ‖x‖ := by
        change dist y (0 : Euclidean d) ≤ ‖x‖ at hy
        rwa [dist_zero_right] at hy
      rw [show ‖fderiv ℝ Dv y‖ = ‖iteratedFDeriv ℝ (n + 1) (v : Euclidean d → ℂ) y‖ from
        (norm_fderiv_iteratedFDeriv (f := (v : Euclidean d → ℂ)) (x := y))]
      rw [show n + (N + 1) = n + 1 + N by omega]
      exact (ih (n + 1) y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (apply_nonneg ..))
    have h0 : (0 : Euclidean d) ∈ B := Metric.mem_closedBall_self (norm_nonneg _)
    have hx : x ∈ B := by simp [B]
    have H := (convex_closedBall (0 : Euclidean d) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) hderiv h0 hx
    change ‖Dv x - Dv 0‖ ≤ _ at H
    rw [show Dv 0 = 0 from hv n, sub_zero] at H
    simpa only [sub_zero, pow_succ, mul_right_comm] using H

private theorem le_testSeminorm {A : Finset (ℕ × ℕ)} {k n : ℕ}
    (h : (k, n) ∈ A) (v : Schwartz d) :
    SchwartzMap.seminorm ℂ k n v ≤ testSeminorm A v := by
  exact (Finset.le_sup (f := schwartzSeminormFamily ℂ (Euclidean d) ℂ) h) v

private theorem testSeminorm_mono {A B : Finset (ℕ × ℕ)} (h : A ⊆ B) (v : Schwartz d) :
    testSeminorm A v ≤ testSeminorm B v :=
  (Finset.sup_mono (f := schwartzSeminormFamily ℂ (Euclidean d) ℂ) h) v

private theorem continuous_testSeminorm (A : Finset (ℕ × ℕ)) :
    Continuous (testSeminorm (d := d) A) :=
  Seminorm.continuous_finsetSup (s := A) fun i _ =>
    (schwartz_withSeminorms ℂ (Euclidean d) ℂ).continuous_seminorm i

private theorem seminorm_mul_le_of_derivatives (b : CompactSymbol d) (w : Schwartz d)
    (k n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ tsupport (b : Euclidean d → ℂ), ∀ i ≤ n,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ i (b : Euclidean d → ℂ) x‖ *
        ‖iteratedFDeriv ℝ (n - i) (w : Euclidean d → ℂ) x‖ ≤ B) :
    SchwartzMap.seminorm ℂ k n (SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) w) ≤
      (2 : ℝ)^n * B := by
  let bw := SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) w
  have hbw : (bw : Euclidean d → ℂ) = fun x => b x * w x := by
    funext x
    exact SchwartzMap.smulLeftCLM_apply_apply (b.compactSupport.hasTemperateGrowth b.smooth) w x
  refine SchwartzMap.seminorm_le_bound ℂ k n bw (by positivity) ?_
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (bw : Euclidean d → ℂ) x‖ ≤ _
  by_cases hx : x ∈ tsupport (b : Euclidean d → ℂ)
  · rw [hbw]
    calc
      _ ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (b : Euclidean d → ℂ) x‖ *
          ‖iteratedFDeriv ℝ (n - i) (w : Euclidean d → ℂ) x‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le b.smooth (w.smooth ⊤) x (by simp))
          (by positivity)
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        convert mul_le_mul_of_nonneg_left (h x hx i hle) (Nat.cast_nonneg (α := ℝ) (n.choose i)) using 1
        ring
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; rfl
  · have ht : tsupport (bw : Euclidean d → ℂ) ⊆ tsupport (b : Euclidean d → ℂ) :=
      fun y hy => (SchwartzMap.tsupport_smulLeftCLM_subset _ _ hy).2
    have hz := image_eq_zero_of_notMem_tsupport
      (fun hy => hx (ht (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n hy)))
    change iteratedFDeriv ℝ n (bw : Euclidean d → ℂ) x = 0 at hz
    rw [hz, norm_zero, mul_zero]
    positivity

private theorem norm_derivative_dilated_le (b : CompactSymbol d) (i : ℕ) (j : ℤ) (x : Euclidean d) :
    ‖iteratedFDeriv ℝ i (Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate b j : Euclidean d → ℂ) x‖ ≤
      ((2 : ℝ)^(-j))^i * SchwartzMap.seminorm ℂ 0 i (b.compactSupport.toSchwartzMap b.smooth) := by
  change ‖iteratedFDeriv ℝ i (fun x : Euclidean d => b ((2 : ℝ)^(-j) • x)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul _ (b.smooth.of_le (by simp))]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (b.compactSupport.toSchwartzMap b.smooth) _ _)
    (by positivity)

private theorem dyadic_natAbs_nonneg (N : ℕ) (j : ℤ) (hj : 0 ≤ j) :
    ((2 : ℝ)^(-j))^N = ((1 / 2 : ℝ)^N)^j.natAbs := by
  calc
    _ = ((1 / 2 : ℝ)^j.natAbs)^N := by
      congr 1
      conv_lhs => rw [← Int.natAbs_of_nonneg hj]
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem dyadic_natAbs_nonpos (N : ℕ) (j : ℤ) (hj : j ≤ 0) :
    ((2 : ℝ)^j)^N = ((1 / 2 : ℝ)^N)^j.natAbs := by
  simpa only [neg_neg, Int.natAbs_neg] using dyadic_natAbs_nonneg N (-j) (neg_nonneg.mpr hj)

private theorem annular_mul_seminorm_decay_of_nonneg (b : AnnularSymbol d) (k n N : ℕ) :
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ (w : Schwartz d) (j : ℤ), 0 ≤ j →
        SchwartzMap.seminorm ℂ k n
          (SchwartzMap.smulLeftCLM ℂ (b.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) w) ≤
          (D * ((1 / 2 : ℝ)^N)^j.natAbs) * testSeminorm A w := by
  let A : Finset (ℕ × ℕ) := Finset.Iic (k + N, n)
  let K := testSeminorm (Finset.Iic (0, n)) (b.compactSupport.toSchwartzMap b.smooth)
  have hc := b.innerRadius_pos
  have hK : 0 ≤ K := apply_nonneg ..
  refine ⟨A, (2 : ℝ)^n * K * b.innerRadius⁻¹ ^ N, by positivity, ?_⟩
  intro w j hj
  let a : ℝ := 2^(-j)
  let r : ℝ := 2^j
  have ha : 0 < a := by dsimp only [a]; positivity
  have hale : a ≤ 1 := by
    simpa only [zpow_zero] using
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (neg_nonpos.mpr hj)
  have har : a * r = 1 := by dsimp only [a, r]; rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have hA : 0 ≤ testSeminorm A w := apply_nonneg ..
  rw [← dyadic_natAbs_nonneg N j hj]
  have hbound := seminorm_mul_le_of_derivatives
    (b.toCompactSymbol.dyadicDilate j) w k n
    (B := K * b.innerRadius⁻¹ ^ N * a^N * testSeminorm A w) (by positivity)
  have h := hbound (fun x hx i hi => by
    let V := ‖iteratedFDeriv ℝ (n - i) (w : Euclidean d → ℂ) x‖
    have hV : 0 ≤ V := norm_nonneg _
    have hc' : b.innerRadius ≤ a * ‖x‖ := by
      have hl : b.innerRadius * r ≤ ‖x‖ := (support_dilate_subset b j hx).1
      calc
        b.innerRadius = a * (b.innerRadius * r) := by rw [mul_left_comm, har, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hl ha.le
    have hder : ‖iteratedFDeriv ℝ i (b.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) x‖ ≤ K := by
      refine (norm_derivative_dilated_le _ _ _ _).trans ?_
      calc
        _ ≤ 1 * K := mul_le_mul (pow_le_one₀ ha.le hale)
          (le_testSeminorm (A := Finset.Iic (0, n)) (k := 0) (n := i)
            (Finset.mem_Iic.mpr (show (0, i) ≤ (0, n) from ⟨le_rfl, hi⟩)) _)
          (apply_nonneg ..) zero_le_one
        _ = K := one_mul _
    have hw : ‖x‖^k * V ≤ a^N * b.innerRadius⁻¹ ^ N * testSeminorm A w := by
      rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos hc _)).2
      calc
        _ ≤ (‖x‖^k * V) * (a * ‖x‖)^N := by gcongr
        _ = a^N * (‖x‖^(k + N) * V) := by rw [mul_pow, pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((SchwartzMap.le_seminorm ℂ (k + N) (n - i) w x).trans
            (le_testSeminorm (A := A) (k := k + N) (n := n - i)
              (Finset.mem_Iic.mpr (show (k + N, n - i) ≤ (k + N, n)
                from ⟨le_rfl, Nat.sub_le ..⟩)) w)) (by positivity)
    calc
      _ ≤ ‖x‖^k * K * V := by gcongr
      _ = K * (‖x‖^k * V) := by ring
      _ ≤ K * (a^N * b.innerRadius⁻¹ ^ N * testSeminorm A w) := by gcongr
      _ = _ := by ring)
  exact h.trans_eq (by ring)

private theorem small_frequency_mul_seminorm_decay (b : CompactSymbol d) (C : ℝ) (hC : 0 < C)
    (hs : tsupport (b : Euclidean d → ℂ) ⊆ {x | ‖x‖ ≤ C}) (k n N : ℕ) :
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ (w : Schwartz d) (j : ℤ), j ≤ 0 →
        (∀ m, iteratedFDeriv ℝ m (w : Euclidean d → ℂ) 0 = 0) →
        SchwartzMap.seminorm ℂ k n (SchwartzMap.smulLeftCLM ℂ
            (Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate b j : Euclidean d → ℂ) w) ≤
          (D * ((1 / 2 : ℝ)^N)^j.natAbs) * testSeminorm A w := by
  let A : Finset (ℕ × ℕ) := Finset.Iic (0, n + (N + n))
  let K := testSeminorm (Finset.Iic (0, n)) (b.compactSupport.toSchwartzMap b.smooth)
  have hK : 0 ≤ K := apply_nonneg ..
  refine ⟨A, (2 : ℝ)^n * K * C^(k + (N + n)), by positivity, ?_⟩
  intro w j hj hw
  let a : ℝ := 2^(-j)
  let r : ℝ := 2^j
  let bj := Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate b j
  have hr : 0 < r := by dsimp only [r]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have har : a * r = 1 := by dsimp only [a, r]; rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have hrle : r ≤ 1 := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have haone : 1 ≤ a := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (neg_nonneg.mpr hj)
  have hA : 0 ≤ testSeminorm A w := apply_nonneg ..
  rw [← dyadic_natAbs_nonpos N j hj]
  have hbound := seminorm_mul_le_of_derivatives bj w k n
    (B := K * C^(k + (N + n)) * r^N * testSeminorm A w) (by positivity)
  have h := hbound (fun x hx i hi => by
    have hscale : a * ‖x‖ ≤ C := by
      let H : Euclidean d ≃ₜ Euclidean d := Homeomorph.smulOfNeZero a ha.ne'
      change x ∈ tsupport ((b : Euclidean d → ℂ) ∘ H) at hx
      rw [tsupport_comp_eq_preimage] at hx
      have h := hs hx
      change ‖a • x‖ ≤ C at h
      rwa [norm_smul, Real.norm_of_nonneg ha.le] at h
    have hx' : ‖x‖ ≤ C * r := by
      calc
        ‖x‖ = (a * ‖x‖) * r := by rw [mul_right_comm, har, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hscale hr.le
    have hxC := hx'.trans (mul_le_of_le_one_right hC.le hrle)
    have hder : ‖iteratedFDeriv ℝ i (bj : Euclidean d → ℂ) x‖ ≤ a^n * K := by
      refine (norm_derivative_dilated_le b i j x).trans ?_
      exact mul_le_mul (pow_le_pow_right₀ haone hi)
        (le_testSeminorm (A := Finset.Iic (0, n)) (k := 0) (n := i)
          (Finset.mem_Iic.mpr (show (0, i) ≤ (0, n) from ⟨le_rfl, hi⟩)) _)
        (apply_nonneg ..) (by positivity)
    have hw' : ‖iteratedFDeriv ℝ (n - i) (w : Euclidean d → ℂ) x‖ ≤
        (C * r)^(N + n) * testSeminorm A w := by
      refine (norm_derivative_le_of_flat w hw (N + n) (n - i) x).trans ?_
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx' _)
        (le_testSeminorm (A := A) (k := 0) (n := n - i + (N + n))
          (Finset.mem_Iic.mpr (show (0, n - i + (N + n)) ≤ (0, n + (N + n)) from ⟨le_rfl, by omega⟩)) w)
        (apply_nonneg ..) (by positivity)
    calc
      _ ≤ C^k * (a^n * K) * ((C * r)^(N + n) * testSeminorm A w) := by gcongr
      _ = _ := by
        rw [mul_pow, pow_add r N n, pow_add C k (N + n)]
        calc
          _ = (a^n * r^n) * (K * (C^k * C^(N + n)) * r^N * testSeminorm A w) := by ring
          _ = _ := by rw [← mul_pow, har, one_pow, one_mul])
  exact h.trans_eq (by ring)

private theorem annular_mul_seminorm_decay (b : AnnularSymbol d) (k n N : ℕ) :
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ (w : Schwartz d) (j : ℤ),
        (j < 0 → ∀ n, iteratedFDeriv ℝ n (w : Euclidean d → ℂ) 0 = 0) →
        SchwartzMap.seminorm ℂ k n
          (SchwartzMap.smulLeftCLM ℂ (b.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) w) ≤
          (D * ((1 / 2 : ℝ)^N)^j.natAbs) * testSeminorm A w := by
  obtain ⟨A, D, hD, hLarge⟩ := annular_mul_seminorm_decay_of_nonneg b k n N
  obtain ⟨B, E, hE, hSmall⟩ := small_frequency_mul_seminorm_decay b.toCompactSymbol b.outerRadius
    (b.innerRadius_pos.trans_le b.innerRadius_le_outerRadius) (fun x hx => (b.support_subset hx).2) k n N
  refine ⟨A ∪ B, D + E, add_nonneg hD hE, fun w j hw => ?_⟩
  by_cases hj : 0 ≤ j
  · exact (hLarge w j hj).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) (by positivity))
        (testSeminorm_mono Finset.subset_union_left w) (apply_nonneg ..) (by positivity))
  · have hj' := lt_of_not_ge hj
    exact (hSmall w j hj'.le (hw hj')).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (by positivity))
        (testSeminorm_mono Finset.subset_union_right w) (apply_nonneg ..) (by positivity))

private theorem annular_mul_testSeminorm_decay (b : AnnularSymbol d) (A : Finset (ℕ × ℕ))
    (N : ℕ) :
    ∃ (B : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ (w : Schwartz d) (j : ℤ),
        (j < 0 → ∀ n, iteratedFDeriv ℝ n (w : Euclidean d → ℂ) 0 = 0) →
        testSeminorm A
          (SchwartzMap.smulLeftCLM ℂ (b.toCompactSymbol.dyadicDilate j : Euclidean d → ℂ) w) ≤
          (D * ((1 / 2 : ℝ)^N)^j.natAbs) * testSeminorm B w := by
  classical
  choose Bs Ds hDs h using fun i : ℕ × ℕ => annular_mul_seminorm_decay b i.1 i.2 N
  let B := A.biUnion Bs
  let D := ∑ i ∈ A, Ds i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hDs i
  refine ⟨B, D, hD, fun w j hw => ?_⟩
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro i hi
  refine (h i w j hw).trans ?_
  have hBi : Bs i ⊆ B := fun a ha => Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
  have hDi : Ds i ≤ D := Finset.single_le_sum (fun m _ => hDs m) hi
  exact mul_le_mul (mul_le_mul_of_nonneg_right hDi (by positivity))
    (testSeminorm_mono hBi w) (apply_nonneg ..) (by positivity)

private theorem bound_testSeminorm_comp (A : Finset (ℕ × ℕ)) (L : Schwartz d →L[ℂ] Schwartz d) :
    ∃ (B : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ v : Schwartz d, testSeminorm A (L v) ≤ D * testSeminorm B v := by
  let P := (testSeminorm A).comp L.toLinearMap
  have hP : Continuous P := (continuous_testSeminorm A).comp L.continuous
  obtain ⟨B, D, -, h⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Euclidean d) ℂ) P hP
  exact ⟨B, D, NNReal.zero_le_coe, fun v => h v⟩

private theorem norm_fourier_toLp_le_testSeminorm (q : ℝ≥0∞) :
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ w : Schwartz d, ‖(schwartzFourier d w).toLp q volume‖ ≤ D * testSeminorm A w := by
  obtain ⟨k, E, hE, h⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ ℂ q (volume : Measure (Euclidean d))
  obtain ⟨A, D, hD, hF⟩ := bound_testSeminorm_comp (Finset.Iic (k, 0))
    (schwartzFourier d).toContinuousLinearMap
  refine ⟨A, E * D, mul_nonneg hE hD, fun w => ?_⟩
  calc
    _ ≤ E * testSeminorm (Finset.Iic (k, 0)) (schwartzFourier d w) := h _
    _ ≤ E * (D * testSeminorm A w) := mul_le_mul_of_nonneg_left (hF w) hE
    _ = _ := (mul_assoc ..).symm

theorem annular_transpose_decay : Specs.FourierAN06.Scales.annularTransposeDecayType := by
  intro d _ b q N
  obtain ⟨A, E, hE, h⟩ := norm_fourier_toLp_le_testSeminorm (d := d) q
  obtain ⟨B, F, hF, hdec⟩ := annular_mul_testSeminorm_decay b A N
  obtain ⟨S, G, hG, hInv⟩ := bound_testSeminorm_comp (d := d) B
    (schwartzFourier d).symm.toContinuousLinearMap
  have hAll (v : Schwartz d) (j : ℤ)
      (hv : j < 0 → ∀ n, iteratedFDeriv ℝ n
        ((schwartzFourier d).symm v : Euclidean d → ℂ) 0 = 0) :
      ‖(transposeBlock (b.toCompactSymbol.dyadicDilate j) v).toLp q volume‖ ≤
        ((E * F * G) * ((1 / 2 : ℝ)^N)^j.natAbs) * testSeminorm S v := by
    let w := (schwartzFourier d).symm v
    let m : Euclidean d → ℂ := b.toCompactSymbol.dyadicDilate j
    calc
      _ ≤ E * testSeminorm A (SchwartzMap.smulLeftCLM ℂ m w) := h _
      _ ≤ E * ((F * ((1 / 2 : ℝ)^N)^j.natAbs) * testSeminorm B w) :=
        mul_le_mul_of_nonneg_left (hdec w j hv) hE
      _ ≤ E * ((F * ((1 / 2 : ℝ)^N)^j.natAbs) * (G * testSeminorm S v)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hInv v) (by positivity)) hE
      _ = _ := by ring
  exact ⟨S, E * F * G, by positivity,
    fun v j hj => hAll v j (fun hlt => False.elim (not_lt_of_ge hj hlt)),
    fun v j _ => hAll v.1 j (fun _ n => fourierInv_flat_of_moments v n)⟩

private theorem low_transpose_bound (b : CompactSymbol d) (q : ℝ≥0∞) :
    ∃ (A : Finset (ℕ × ℕ)) (D : ℝ), 0 ≤ D ∧
      ∀ v : Schwartz d, ‖(transposeBlock b v).toLp q volume‖ ≤ D * testSeminorm A v := by
  obtain ⟨A, F, hF, h⟩ := norm_fourier_toLp_le_testSeminorm (d := d) q
  let L : Schwartz d →L[ℂ] Schwartz d :=
    (SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ)).comp
      (schwartzFourier d).symm.toContinuousLinearMap
  obtain ⟨B, D, hD, hL⟩ := bound_testSeminorm_comp A L
  refine ⟨B, F * D, by positivity, fun v => ?_⟩
  calc
    _ ≤ F * testSeminorm A (L v) := h _
    _ ≤ F * (D * testSeminorm B v) := mul_le_mul_of_nonneg_left (hL v) hF
    _ = _ := (mul_assoc ..).symm

private theorem tested_series {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (P : Seminorm ℂ V) (hP : Continuous P) (r : ι → ℝ) (hr : Summable r)
    (L : ι → V →ₗ[ℂ] ℂ) (hL : ∀ j v, ‖L j v‖ ≤ r j * P v) :
    ∃ T : V →Lₚₜ[ℂ] ℂ, ∀ v,
      HasSum (fun j => L j v) (T v) ∧ Summable (fun j => ‖L j v‖) ∧
        (∑' j, ‖L j v‖) ≤ (∑' j, r j) * P v := by
  have hS (v : V) : Summable (fun j => ‖L j v‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hL j v) (hr.mul_right _)
  have hS' (v : V) : Summable (fun j => L j v) := (hS v).of_norm
  let f : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑' j, L j v
      map_add' v w := by simp only [map_add, (hS' v).tsum_add (hS' w)]
      map_smul' a v := by simp only [map_smul, RingHom.id_apply, (hS' v).tsum_const_smul] }
  have hb (v : V) : (∑' j, ‖L j v‖) ≤ (∑' j, r j) * P v := by
    rw [← hr.tsum_mul_right]
    exact (hS v).tsum_le_tsum (fun j => hL j v) (hr.mul_right _)
  have hfc : Continuous (fun v => ‖f v‖) := by
    let Q := (normSeminorm ℂ ℂ).comp f
    let C : ℝ≥0 := ⟨max (∑' j, r j) 0, le_max_right _ _⟩
    have hC : Continuous (C • P : Seminorm ℂ V) := hP.const_smul C
    exact Seminorm.continuous_of_le hC (show Q ≤ C • P from fun v =>
      (norm_tsum_le_tsum_norm (hS v)).trans ((hb v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg ..))))
  have hf : Continuous f := by
    apply continuous_of_continuousAt_zero f
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [map_zero, norm_zero] using hfc.tendsto (0 : V)
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) V ℂ ⟨f, hf⟩,
    fun v => ⟨(hS' v).hasSum, hS v, hb v⟩⟩

private theorem regularLp_bound {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] :
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ (u : Lp ℂ p (volume : Measure (Euclidean d))) (v : Schwartz d),
        ‖Tempered.regularLp u v‖ ≤ E * ‖u‖ * ‖v.toLp (1 - p⁻¹)⁻¹ volume‖ := by
  let q := (1 - p⁻¹)⁻¹
  let : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  let : Fact (1 ≤ q) := ⟨by dsimp only [q]; simp⟩
  let L := (ContinuousLinearMap.lsmul (E := ℂ) ℂ ℂ).flip.lpPairing (volume : Measure (Euclidean d)) p q
  refine ⟨‖L‖, L.opNorm_nonneg, fun u v => ?_⟩
  change ‖L u (v.toLp q volume)‖ ≤ ‖L‖ * ‖u‖ * ‖v.toLp q volume‖
  exact L.le_opNorm₂ u _

private theorem natAbs_decay_summable :
    Summable (fun j : ℤ => (1 / 2 : ℝ)^j.natAbs) := by
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa only [Int.natAbs_natCast] using summable_geometric_two
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using summable_geometric_two

private theorem dyadic_weight_decay_le (s : ℝ) (N : ℕ) (hN : |s| + 1 ≤ N) (j : ℤ) :
    (2 : ℝ)^(-(j : ℝ) * s) * ((1 / 2 : ℝ)^N)^j.natAbs ≤ (1 / 2 : ℝ)^j.natAbs := by
  have habs : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hjs : - (j : ℝ) * s ≤ (j.natAbs : ℝ) * |s| := by
    rw [habs, ← abs_mul, neg_mul]
    exact neg_le_abs _
  have hE : -(j : ℝ) * s + -((N : ℝ) * (j.natAbs : ℝ)) ≤ -(j.natAbs : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) j.natAbs)]
  simp only [← pow_mul, one_div, inv_pow]
  rw [
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE

private theorem norm_le_of_weighted_bound {s M : ℝ} {j : ℤ} {U : ℝ}
    (h : (2 : ℝ)^((j : ℝ) * s) * U ≤ M) :
    U ≤ M * (2 : ℝ)^(-(j : ℝ) * s) := by
  rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])

private theorem norm_tested_block_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (E D M s : ℝ) (hE : 0 ≤ E) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (N : ℕ) (hN : |s| + 1 ≤ N) (j : ℤ)
    (u : Lp ℂ p (volume : Measure (Euclidean d))) (v : Schwartz d)
    (b : CompactSymbol d) (A : Finset (ℕ × ℕ))
    (hH : ∀ v : Schwartz d, ‖Tempered.regularLp u v‖ ≤
      E * ‖u‖ * ‖v.toLp (1 - p⁻¹)⁻¹ volume‖)
    (hb : block b (Tempered.regularLp u) = Tempered.regularLp u)
    (hu : (2 : ℝ)^((j : ℝ) * s) * ‖u‖ ≤ M)
    (hv : ‖(transposeBlock b v).toLp (1 - p⁻¹)⁻¹ volume‖ ≤
      (D * ((1 / 2 : ℝ)^N)^j.natAbs) * testSeminorm A v) :
    ‖Tempered.regularLp u v‖ ≤ ((E * D * M) * (1 / 2 : ℝ)^j.natAbs) * testSeminorm A v := by
  have hP : 0 ≤ testSeminorm A v := apply_nonneg ..
  calc
    _ = ‖Tempered.regularLp u (transposeBlock b v)‖ := by
      rw [← block_apply_transpose, hb]
    _ ≤ E * ‖u‖ * ‖(transposeBlock b v).toLp (1 - p⁻¹)⁻¹ volume‖ := hH _
    _ ≤ E * (M * (2 : ℝ)^(-(j : ℝ) * s)) *
        ((D * ((1 / 2 : ℝ)^N)^j.natAbs) * testSeminorm A v) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_of_weighted_bound hu) hE)
        hv (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (by positivity)
    _ = (E * D * M) * ((2 : ℝ)^(-(j : ℝ) * s) * ((1 / 2 : ℝ)^N)^j.natAbs) *
        testSeminorm A v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dyadic_weight_decay_le s N hN j) (by positivity)) hP

private theorem hasSum_block_eq_sum_of_finite {ι : Type*} (b : CompactSymbol d)
    (u : ι → Tempered.Distribution d) (K : ι → Set (Euclidean d))
    (hK : ∀ j, FourierSupported (u j) (K j))
    (J : {j | ¬Disjoint (tsupport (b : Euclidean d → ℂ)) (K j)}.Finite)
    (v : Schwartz d) (z : ℂ) (hz : HasSum (fun j => u j (transposeBlock b v)) z) :
    z = ∑ j ∈ J.toFinset, block b (u j) v := by
  classical
  rw [← hz.tsum_eq]
  simp_rw [← block_apply_transpose]
  apply tsum_eq_sum
  intro j hj
  have h : ¬ (¬Disjoint (tsupport (b : Euclidean d → ℂ)) (K j)) := by
    intro h
    exact hj (J.mem_toFinset.mpr h)
  rw [block_eq_zero_of_disjoint b (u j) (hK j) (not_not.mp h)]
  rfl

theorem inhomogeneous_tested_sum : Specs.FourierAN06.Scales.inhomogeneousTestedSumType := by
  classical
  intro d hd p hp s R c C _ hc hC
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  obtain ⟨N, hN⟩ := exists_nat_ge (|s| + 1)
  obtain ⟨b, U, hU, hKU, hUone⟩ := exists_auxiliaryAnnular d hd c C hc hC
  obtain ⟨b₀, U₀, hU₀, hK₀, hU₀one⟩ := exists_auxiliaryLow (d := d) R
  obtain ⟨A, D, hD, hdec, -⟩ := annular_transpose_decay hd b q N
  obtain ⟨A₀, D₀, hD₀, hdec₀⟩ := low_transpose_bound b₀ q
  obtain ⟨E, hE, hH⟩ := regularLp_bound (d := d) (p := p)
  let S := A ∪ A₀
  let K := E * (D + D₀)
  let r := fun j : ℕ => (1 / 2 : ℝ)^j
  have hr : Summable r := summable_geometric_two
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hRsum : 0 ≤ ∑' j, r j := tsum_nonneg (fun j => by dsimp only [r]; positivity)
  refine ⟨S, K * (∑' j, r j), by positivity, fun u M hM hUfreq hu => ?_⟩
  let L : ℕ → Schwartz d →ₗ[ℂ] ℂ := fun j => (Tempered.regularLp (u j)).toLinearMap
  have hL (j : ℕ) (v : Schwartz d) : ‖L j v‖ ≤ ((K * M) * r j) * testSeminorm S v := by
    let b' : CompactSymbol d := match j with
      | 0 => b₀
      | k + 1 => b.toCompactSymbol.dyadicDilate ((k : ℤ) + 1)
    have hRepro : block b' (Tempered.regularLp (u j)) = Tempered.regularLp (u j) := by
      cases j with
      | zero => exact block_eq_self_of_plateau b₀ _ (hUfreq 0) hU₀ hK₀ hU₀one
      | succ k => exact block_dilate_eq_self b _ c C ((k : ℤ) + 1) hU hKU hUone (hUfreq (k + 1))
    have hV : ‖(transposeBlock b' v).toLp q volume‖ ≤
        ((D + D₀) * ((1 / 2 : ℝ)^N)^(j : ℤ).natAbs) * testSeminorm S v := by
      have hP : 0 ≤ testSeminorm S v := apply_nonneg ..
      cases j with
      | zero =>
        simp only [Int.ofNat_zero, Int.natAbs_zero, pow_zero, mul_one]
        exact (hdec₀ v).trans (mul_le_mul (le_add_of_nonneg_left hD)
          (testSeminorm_mono Finset.subset_union_right v) (apply_nonneg ..) (by positivity))
      | succ k =>
        rw [Int.natCast_succ]
        exact (hdec v ((k : ℤ) + 1) (by positivity)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₀) (by positivity))
            (testSeminorm_mono Finset.subset_union_left v) (apply_nonneg ..) (by positivity))
    change ‖Tempered.regularLp (u j) v‖ ≤ (E * (D + D₀) * M * (1 / 2 : ℝ)^j) * testSeminorm S v
    simpa only [Int.natAbs_natCast] using
      norm_tested_block_le E (D + D₀) M s hE (add_nonneg hD hD₀) hM N hN (j : ℤ)
        (u j) v b' S (hH _) hRepro (by simpa only [Int.cast_natCast] using hu j) hV
  obtain ⟨T, hT⟩ := tested_series (testSeminorm S) (continuous_testSeminorm S)
    (fun j => (K * M) * r j) (hr.mul_left _) L hL
  refine ⟨T, fun v => ⟨(hT v).1, (hT v).2.1, ?_⟩, fun a => ?_⟩
  · have h := (hT v).2.2
    rw [hr.tsum_mul_left] at h
    rw [mul_right_comm K M] at h
    exact h
  · let J := finite_inhomogeneous_overlap a R c C hc
    refine ⟨J, ?_⟩
    ext v
    rw [sum_apply, block_apply_transpose]
    exact hasSum_block_eq_sum_of_finite a _ _ hUfreq J v _ (hT (transposeBlock a v)).1

theorem homogeneous_tested_sum : Specs.FourierAN06.Scales.homogeneousTestedSumType := by
  classical
  intro d hd p hp s c C hc hC
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  obtain ⟨N, hN⟩ := exists_nat_ge (|s| + 1)
  obtain ⟨b, U, hU, hKU, hUone⟩ := exists_auxiliaryAnnular d hd c C hc hC
  obtain ⟨A, D, hD, hpos, hneg⟩ := annular_transpose_decay hd b q N
  obtain ⟨E, hE, hH⟩ := regularLp_bound (d := d) (p := p)
  let K := E * D
  let r := fun j : ℤ => (1 / 2 : ℝ)^j.natAbs
  have hr : Summable r := natAbs_decay_summable
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hRsum : 0 ≤ ∑' j, r j := tsum_nonneg (fun j => by dsimp only [r]; positivity)
  refine ⟨A, K * (∑' j, r j), by positivity, fun u M hM hUfreq hu => ?_⟩
  let L : ℤ → momentTests d →ₗ[ℂ] ℂ := fun j =>
    (Tempered.regularLp (u j)).toLinearMap.comp (momentTests d).subtype
  let P := (testSeminorm A).comp (momentTests d).subtype
  have hP : Continuous P := (continuous_testSeminorm A).comp continuous_subtype_val
  have hL (j : ℤ) (v : momentTests d) : ‖L j v‖ ≤ ((K * M) * r j) * P v := by
    apply norm_tested_block_le E D M s hE hD hM N hN j (u j) (v : Schwartz d)
      (b.toCompactSymbol.dyadicDilate j) A (hH _) ?_ (hu j) ?_
    · exact block_dilate_eq_self b _ c C j hU hKU hUone (hUfreq j)
    · rcases le_total 0 j with hj | hj
      · exact hpos v.1 j hj
      · exact hneg v j hj
  obtain ⟨T, hT⟩ := tested_series P hP (fun j => (K * M) * r j) (hr.mul_left _) L hL
  refine ⟨T, fun v => ⟨(hT v).1, (hT v).2.1, ?_⟩, fun a => ?_⟩
  · have h := (hT v).2.2
    rw [hr.tsum_mul_left] at h
    rw [mul_right_comm K M] at h
    exact h
  · have hSub : tsupport (a : Euclidean d → ℂ) ⊆ dyadicBand a.innerRadius a.outerRadius 0 := by
      intro x hx
      have h := a.support_subset hx
      simpa only [Specs.FourierAN06.Scales.dyadicBand, mem_ofPred_eq, zpow_zero, mul_one] using h
    have J : {j | ¬Disjoint (tsupport (a : Euclidean d → ℂ)) (dyadicBand c C j)}.Finite :=
      (finite_annular_overlap c C a.innerRadius a.outerRadius hc (hc.trans_le hC) a.innerRadius_pos
        (a.innerRadius_pos.trans_le a.innerRadius_le_outerRadius)).subset
          (fun j hj hd => hj (hd.mono_left hSub))
    refine ⟨J, fun v => ?_⟩
    let hv := transposeBlock_mem_momentTests a v
    refine ⟨hv, hasSum_block_eq_sum_of_finite a.toCompactSymbol _ _ hUfreq J v _
      (hT ⟨transposeBlock a.toCompactSymbol v, hv⟩).1⟩


private theorem exists_compact_test_approximation (w : Schwartz d) :
    ∃ f : ℕ → Schwartz d,
      Tendsto f atTop (𝓝 w) ∧
      ∀ n, HasCompactSupport (f n : Euclidean d → ℂ) ∧ tsupport (f n) ⊆ tsupport w := by
  obtain ⟨χ⟩ := AN06.FunctionSpaces.cutoff_nonempty d
  let μ : ℕ → Euclidean d → ℂ := fun j x => (χ (((2 : ℝ)^j)⁻¹ • x) : ℂ)
  let f : ℕ → Schwartz d := fun j => SchwartzMap.smulLeftCLM ℂ (μ j) w
  refine ⟨f, AN06.FunctionSpaces.dyadicCutoff_schwartz_tendsto χ w, fun j => ?_⟩
  have hμ : HasCompactSupport (μ j) := by
    change HasCompactSupport (fun x => (χ (((2 : ℝ)^j)⁻¹ • x) : ℂ))
    apply HasCompactSupport.comp_left _ Complex.ofReal_zero
    exact χ.compactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero ((2 : ℝ)^j)⁻¹ (by positivity))
  have h := SchwartzMap.tsupport_smulLeftCLM_subset (μ j) w
  exact ⟨hμ.of_isClosed_subset (isClosed_tsupport _) (fun x hx => (h hx).2),
    fun x hx => (h hx).1⟩

/-- Fourier support can equally be stated using only smooth compactly supported tests. -/
theorem fourierSupported_iff_compact_tests (T : Tempered.Distribution d)
    (K : Set (Euclidean d)) :
    FourierSupported T K ↔
      ∀ v : Schwartz d, HasCompactSupport (v : Euclidean d → ℂ) →
        Disjoint (tsupport v) K → Tempered.fourier d T v = 0 := by
  constructor
  · exact fun h v _ hv => h v hv
  · intro h w hw
    obtain ⟨f, hlim, hf⟩ := exists_compact_test_approximation w
    have hs : ∀ j, Tempered.fourier d T (f j) = 0 :=
      fun j => h _ (hf j).1 (hw.mono_left (hf j).2)
    have hTendsto := ((Tempered.fourier d T).continuous.tendsto w).comp hlim
    have hz : Tendsto (fun n => Tempered.fourier d T (f n)) atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr (fun n => (hs n).symm)
    exact tendsto_nhds_unique hTendsto hz

/-- The prescribed Fourier support is preserved by pointwise testing limits. -/
theorem isClosed_setOf_fourierSupported (K : Set (Euclidean d)) :
    IsClosed {T : Tempered.Distribution d | FourierSupported T K} := by
  let V := {v : Schwartz d // Disjoint (tsupport v) K}
  have hset : {T : Tempered.Distribution d | FourierSupported T K} =
      ⋂ v : V, {T | Tempered.fourier d T v.1 = 0} := by
    ext T
    constructor
    · intro hT
      exact mem_iInter.mpr fun v => hT v.1 v.2
    · intro hT v hv
      exact mem_iInter.mp hT ⟨v, hv⟩
  rw [hset]
  exact isClosed_iInter fun v =>
    isClosed_eq ((PointwiseConvergenceCLM.evalCLM ℂ (σ := RingHom.id ℂ) v.1).continuous.comp
      (Tempered.fourier d).continuous) continuous_const


private theorem symbol_applied_to_disjoint_test (b : CompactSymbol d) (w : Schwartz d)
    (h : Disjoint (tsupport w) (tsupport (b : Euclidean d → ℂ))) :
    SchwartzMap.smulLeftCLM ℂ (b : Euclidean d → ℂ) w = 0 := by
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (b.compactSupport.hasTemperateGrowth b.smooth)]
  change b x * w x = 0
  by_cases hx : w x = 0
  · rw [hx, mul_zero]
  · have hw : x ∈ tsupport w := subset_closure hx
    have hb : x ∉ tsupport (b : Euclidean d → ℂ) := fun hx' => disjoint_left.mp h hw hx'
    rw [image_eq_zero_of_notMem_tsupport hb, zero_mul]

private theorem hasSum_tested_partition_of_finite {ι : Type*} (b : ι → CompactSymbol d)
    (w : Schwartz d) (T : Tempered.Distribution d) (J : Finset ι)
    (hJ : ∀ j ∉ J, Disjoint (tsupport w) (tsupport (b j : Euclidean d → ℂ)))
    (hPart : ∀ x, w x ≠ 0 → HasSum (fun j => b j x) 1) :
    HasSum (fun j => block (b j) T (schwartzFourier d w)) (T (schwartzFourier d w)) := by
  classical
  let f := fun j => SchwartzMap.smulLeftCLM ℂ (b j : Euclidean d → ℂ) w
  have hZero (j : ι) (hj : j ∉ J) : f j = 0 := symbol_applied_to_disjoint_test _ _ (hJ j hj)
  have hsum : ∑ j ∈ J, f j = w := by
    ext x
    rw [sum_apply]
    have hval (j) : f j x = b j x * w x :=
      SchwartzMap.smulLeftCLM_apply_apply ((b j).compactSupport.hasTemperateGrowth (b j).smooth) w x
    simp_rw [hval, ← Finset.sum_mul]
    by_cases hw : w x = 0
    · rw [hw, mul_zero]
    · have hOut (j : ι) (hj : j ∉ J) : b j x = 0 := by
        have hx : x ∉ tsupport (b j : Euclidean d → ℂ) := fun h =>
          disjoint_left.mp (hJ j hj) (subset_closure hw) h
        exact image_eq_zero_of_notMem_tsupport hx
      have hz := (tsum_eq_sum (s := J) hOut).symm.trans (hPart x hw).tsum_eq
      rw [hz, one_mul]
  let T₀ : Schwartz d →L[ℂ] ℂ := T
  let L : Schwartz d →L[ℂ] ℂ := T₀.comp (schwartzFourier d).toContinuousLinearMap
  have hS : HasSum (fun j => L (f j)) (∑ j ∈ J, L (f j)) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by rw [hZero j hj, map_zero])
  rw [← map_sum L, hsum] at hS
  convert hS using 1
  · funext j
    rw [block_apply_transpose]
    change T (schwartzFourier d (SchwartzMap.smulLeftCLM ℂ (b j : Euclidean d → ℂ)
      ((schwartzFourier d).symm (schwartzFourier d w)))) = T (schwartzFourier d (f j))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  · rfl

private theorem exists_inhomogeneous_band_bound (r : InhomogeneousResolution d) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j : ℕ, tsupport ((Specs.FourierAN06.Scales.InhomogeneousResolution.symbol r) j : Euclidean d → ℂ) ⊆
      inhomogeneousBand R r.annular.innerRadius r.annular.outerRadius j := by
  obtain ⟨R, hR⟩ := r.low.compactSupport.isBounded.subset_closedBall (0 : Euclidean d)
  refine ⟨max R 0, le_max_right _ _, fun j => ?_⟩
  cases j with
  | zero => exact hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  | succ k => exact support_dilate_subset r.annular ((k : ℤ) + 1)

private theorem compare_inhomogeneous_sum (r : InhomogeneousResolution d)
    (T U : Tempered.Distribution d)
    (hsum : ∀ v : Schwartz d, HasSum (fun j => inhomogeneousBlock r j T v) (U v)) :
    T = U := by
  classical
  obtain ⟨R, _, hr⟩ := exists_inhomogeneous_band_bound r
  have hEq (w : Schwartz d) (hw : HasCompactSupport (w : Euclidean d → ℂ)) :
      T (schwartzFourier d w) = U (schwartzFourier d w) := by
    let J := finite_inhomogeneous_overlap_of_bounded hw.isBounded R
      r.annular.innerRadius r.annular.outerRadius r.annular.innerRadius_pos
    have hJ (j : ℕ) (hj : j ∉ J.toFinset) :
        Disjoint (tsupport w) (tsupport ((Specs.FourierAN06.Scales.InhomogeneousResolution.symbol r) j : Euclidean d → ℂ)) := by
      have h : Disjoint (tsupport w)
          (inhomogeneousBand R r.annular.innerRadius r.annular.outerRadius j) := by
        by_contra hn
        exact hj (J.mem_toFinset.mpr hn)
      exact h.mono_right (hr j)
    have hPart (x : Euclidean d) (_hx : w x ≠ 0) : HasSum (fun j => (Specs.FourierAN06.Scales.InhomogeneousResolution.symbol r) j x) 1 := by
      convert r.partition x using 1
      funext j
      cases j <;> rfl
    have hLocal := hasSum_tested_partition_of_finite (Specs.FourierAN06.Scales.InhomogeneousResolution.symbol r) w T J.toFinset hJ hPart
    exact hLocal.unique (hsum (schwartzFourier d w))
  ext v
  let w := (schwartzFourier d).symm v
  obtain ⟨f, hf, hm⟩ := exists_compact_test_approximation w
  have hL : Tendsto (fun n => schwartzFourier d (f n)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, w, ContinuousLinearEquiv.apply_symm_apply] using
      ((schwartzFourier d).continuous.tendsto w).comp hf
  exact tendsto_nhds_unique ((T.continuous.tendsto v).comp hL)
    (((U.continuous.tendsto v).comp hL).congr fun n => (hEq (f n) (hm n).1).symm)

private theorem compare_homogeneous_sum_on_compact (r : HomogeneousResolution d)
    (T : Tempered.Distribution d) (U : MomentDual d)
    (hsum : ∀ v : momentTests d,
      HasSum (fun j => homogeneousBlock r j (Submodule.Quotient.mk T) (v : Schwartz d)) (U v))
    (w : Schwartz d) (hw : HasCompactSupport (w : Euclidean d → ℂ))
    (hw0 : (0 : Euclidean d) ∉ tsupport w) :
    T (schwartzFourier d w) =
      U ⟨schwartzFourier d w, Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero
        w (notMem_tsupport_iff_eventuallyEq.mp hw0)⟩ := by
  classical
  obtain ⟨l, hl, hlball⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport (w : Euclidean d → ℂ)).isOpen_compl 0 hw0
  obtain ⟨R', hR'⟩ := hw.isBounded.subset_closedBall (0 : Euclidean d)
  let R := max 1 R'
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hW : tsupport w ⊆ dyadicBand l R 0 := by
    intro x hx
    have hx' : x ∉ Metric.ball (0 : Euclidean d) l := fun hx' => hlball hx' hx
    have hu' : ‖x‖ ≤ R' := by
      have h := hR' hx
      change dist x (0 : Euclidean d) ≤ R' at h
      rwa [dist_zero_right] at h
    change l * (2 : ℝ)^(0 : ℤ) ≤ ‖x‖ ∧ ‖x‖ ≤ R * (2 : ℝ)^(0 : ℤ)
    simp only [zpow_zero, mul_one]
    refine ⟨?_, hu'.trans (le_max_right _ _)⟩
    exact le_of_not_gt (fun h => hx' (by simpa only [Metric.mem_ball, dist_zero_right] using h))
  let c := r.annular.innerRadius
  let C := r.annular.outerRadius
  have hc : 0 < c := r.annular.innerRadius_pos
  let J := finite_annular_overlap (d := d) c C l R hc
    (hc.trans_le r.annular.innerRadius_le_outerRadius) hl hR
  let b := fun j : ℤ => r.annular.toCompactSymbol.dyadicDilate j
  have hJ (j : ℤ) (hj : j ∉ J.toFinset) :
      Disjoint (tsupport w) (tsupport (b j : Euclidean d → ℂ)) := by
    have hd : Disjoint (dyadicBand (d := d) l R 0) (dyadicBand c C j) := by
      by_contra hn
      exact hj (J.mem_toFinset.mpr hn)
    exact hd.mono hW (support_dilate_subset r.annular j)
  have hPart (x : Euclidean d) (hx : w x ≠ 0) : HasSum (fun j => b j x) 1 :=
    r.partition x (fun hx0 => hw0 (hx0 ▸ subset_closure hx))
  have hLocal := hasSum_tested_partition_of_finite b w T J.toFinset hJ hPart
  have hU := hsum ⟨schwartzFourier d w,
    Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero
      w (notMem_tsupport_iff_eventuallyEq.mp hw0)⟩
  exact hLocal.unique hU


private theorem exists_off_origin_test_approximation (w : Schwartz d)
    (hw : ∀ n, iteratedFDeriv ℝ n (w : Euclidean d → ℂ) 0 = 0) :
    ∃ f : ℕ → Schwartz d, Tendsto f atTop (𝓝 w) ∧
      ∀ n, (0 : Euclidean d) ∉ tsupport (f n : Euclidean d → ℂ) := by
  obtain ⟨χ⟩ := AN06.FunctionSpaces.cutoff_nonempty d
  let b := canonicalLow χ
  have hS : tsupport (b : Euclidean d → ℂ) ⊆ {x | ‖x‖ ≤ 2} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_norm continuous_const)
    exact le_of_not_gt fun h => hx (by
      change ((χ x : ℝ) : ℂ) = 0
      rw [χ.eq_zero x h.le, Complex.ofReal_zero])
  let b' : ℕ → CompactSymbol d := fun j => Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate b (-(j : ℤ))
  let L : ℕ → Schwartz d := fun j => SchwartzMap.smulLeftCLM ℂ (b' j : Euclidean d → ℂ) w
  have hL : Tendsto L atTop (𝓝 0) := by
    rw [(schwartz_withSeminorms ℂ (Euclidean d) ℂ).tendsto_nhds]
    intro i ε hε
    obtain ⟨A, D, -, h⟩ := small_frequency_mul_seminorm_decay b 2 (by norm_num) hS i.1 i.2 1
    have h₁ : Tendsto (fun j : ℕ => (1 / 2 : ℝ)^j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h₂ : Tendsto (fun j : ℕ => (D * (1 / 2 : ℝ)^j) * testSeminorm A w) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (h₁.const_mul D).mul_const (testSeminorm A w)
    filter_upwards [h₂.eventually_lt_const hε] with j hj
    have h' := h w (-(j : ℤ)) (by omega) hw
    simp only [pow_one, Int.natAbs_neg, Int.natAbs_natCast] at h'
    exact (show SchwartzMap.seminorm ℂ i.1 i.2 (L j - 0) ≤ _ by rw [sub_zero]; exact h').trans_lt hj
  refine ⟨fun j => w - L j, by simpa only [sub_zero] using tendsto_const_nhds.sub hL, fun j => ?_⟩
  apply notMem_tsupport_iff_eventuallyEq.mpr
  let g : Euclidean d → Euclidean d := fun x => (2 : ℝ)^(-(-(j : ℤ))) • x
  have hg : Continuous g := continuous_const_smul _
  have hB := (hg.norm).isOpen_preimage (Iio (1 : ℝ)) isOpen_Iio
  have h0 : (0 : Euclidean d) ∈ (fun x => ‖g x‖) ⁻¹' Iio (1 : ℝ) := by
    change ‖(2 : ℝ)^(-(-(j : ℤ))) • (0 : Euclidean d)‖ < 1
    simp
  filter_upwards [hB.mem_nhds h0] with x hx
  have he : b' j x = 1 := by
    change ((χ (g x) : ℝ) : ℂ) = 1
    rw [χ.eq_one _ (le_of_lt hx), Complex.ofReal_one]
  change (w - L j) x = 0
  rw [sub_apply, show L j x = b' j x • w x from
    SchwartzMap.smulLeftCLM_apply_apply ((b' j).compactSupport.hasTemperateGrowth (b' j).smooth) w x,
    he, one_smul, sub_self]

private theorem compare_homogeneous_sum (r : HomogeneousResolution d)
    (T : Tempered.Distribution d) (U : MomentDual d)
    (hsum : ∀ v : momentTests d,
      HasSum (fun j => homogeneousBlock r j (Submodule.Quotient.mk T) (v : Schwartz d)) (U v)) :
    restrict d T = U := by
  let E : Set (momentTests d) := {v | T (v : Schwartz d) = U v}
  have hE : IsClosed E := isClosed_eq (T.continuous.comp continuous_subtype_val) U.continuous
  have hF (w : Schwartz d) (h0 : (0 : Euclidean d) ∉ tsupport w) :
      (⟨schwartzFourier d w, Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero
        w (notMem_tsupport_iff_eventuallyEq.mp h0)⟩ : momentTests d) ∈ E := by
    obtain ⟨f, hf, hfs⟩ := exists_compact_test_approximation w
    let wsub : ℕ → momentTests d := fun j => ⟨schwartzFourier d (f j),
      Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero _
        (notMem_tsupport_iff_eventuallyEq.mp (fun hj => h0 ((hfs j).2 hj)))⟩
    have hlim : Tendsto wsub atTop (𝓝 (⟨schwartzFourier d w,
        Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero w
          (notMem_tsupport_iff_eventuallyEq.mp h0)⟩ : momentTests d)) := by
      apply tendsto_subtype_rng.mpr
      change Tendsto (fun j => schwartzFourier d (f j)) atTop (𝓝 (schwartzFourier d w))
      exact ((schwartzFourier d).continuous.tendsto w).comp hf
    refine hE.mem_of_tendsto hlim (Eventually.of_forall fun j => ?_)
    exact compare_homogeneous_sum_on_compact r T U hsum (f j) (hfs j).1
      (fun hj => h0 ((hfs j).2 hj))
  ext v
  change v ∈ E
  let w := (schwartzFourier d).symm v.1
  obtain ⟨f, hf, hfs⟩ := exists_off_origin_test_approximation w (fourierInv_flat_of_moments v)
  let wsub : ℕ → momentTests d := fun j => ⟨schwartzFourier d (f j),
    Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero _
      (notMem_tsupport_iff_eventuallyEq.mp (hfs j))⟩
  have hlim : Tendsto wsub atTop (𝓝 v) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun j => schwartzFourier d (f j)) atTop (𝓝 v.1)
    have h := ((schwartzFourier d).continuous.tendsto w).comp hf
    simpa only [w, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h
  exact hE.mem_of_tendsto hlim (Eventually.of_forall fun j => hF (f j) (hfs j))


private theorem weighted_block_le_besov {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (level : ι → ℤ) (s : ℝ) (p q : ℝ≥0∞) (hq : q ≠ 0)
    (f : ι → Euclidean d → ℂ) (j : ι) :
    dyadicWeight s (level j) * eLpNorm (f j) p volume ≤ besovExpression level s p q f := by
  change dyadicWeight s (level j) * eLpNorm (f j) p volume ≤
    eLpNorm (fun i => dyadicWeight s (level i) * eLpNorm (f i) p volume) q Measure.count
  simpa only [enorm_eq_self] using enorm_le_eLpNorm_count
    (fun i => dyadicWeight s (level i) * eLpNorm (f i) p (volume : Measure (Euclidean d))) j hq

private theorem weighted_block_le_triebelLizorkin
    {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (level : ι → ℤ) (s : ℝ) (p q : ℝ≥0∞) (hq : q ≠ 0) (f : ι → Euclidean d → ℂ)
    (j : ι) (hf : AEStronglyMeasurable (f j) (volume : Measure (Euclidean d))) :
    dyadicWeight s (level j) * eLpNorm (f j) p volume ≤ triebelLizorkinExpression level s p q f := by
  let W := dyadicWeight s (level j)
  have hMeas : AEStronglyMeasurable (fun x => W * ‖f j x‖ₑ) (volume : Measure (Euclidean d)) :=
    (hf.enorm.const_mul W).aestronglyMeasurable
  calc
    _ = eLpNorm (fun x => W * ‖f j x‖ₑ) p volume := by
      rw [eLpNorm_const_mul_ennreal hf.enorm.aestronglyMeasurable, eLpNorm_enorm (f j) hf]
    _ ≤ _ := by
      change eLpNorm (fun x => W * ‖f j x‖ₑ) p volume ≤
        eLpNorm (fun x => eLpNorm (fun i => dyadicWeight s (level i) * ‖f i x‖ₑ) q Measure.count)
          p volume
      apply eLpNorm_mono_enorm hMeas
      intro x
      simpa only [enorm_eq_self] using
        enorm_le_eLpNorm_count (fun i => dyadicWeight s (level i) * ‖f i x‖ₑ) j hq

private theorem regularLp_toLp_of_temperate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Euclidean d → ℂ} (hf : f.HasTemperateGrowth)
    (hp : MemLp f p (volume : Measure (Euclidean d))) :
    Tempered.regularLp (hp.toLp f) = Tempered.regularFunction hf := by
  ext v
  change Lp.toTemperedDistribution (hp.toLp f) v = Tempered.regularFunction hf v
  rw [Lp.toTemperedDistribution_apply]
  change (∫ x, v x * (hp.toLp f) x ∂volume) = ∫ x, v x * f x ∂volume
  exact integral_congr_ae (hp.coeFn_toLp.mono fun x hx => congrArg (fun z => v x * z) hx)

private theorem exists_regularLp_of_weighted_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : ℝ≥0∞}
    (hM : M < ∞) (s : ℝ) (j : ℤ) {f : Euclidean d → ℂ}
    (hf : f.HasTemperateGrowth) (hb : dyadicWeight s j * eLpNorm f p volume ≤ M) :
    ∃ u : Lp ℂ p (volume : Measure (Euclidean d)),
      Tempered.regularLp u = Tempered.regularFunction hf ∧
        (2 : ℝ)^((j : ℝ) * s) * ‖u‖ ≤ M.toReal := by
  let W := (2 : ℝ)^((j : ℝ) * s)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hne : dyadicWeight s j ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hW
  have hLp : MemLp f p (volume : Measure (Euclidean d)) :=
    ENNReal.lt_top_of_mul_ne_top_right (hb.trans_lt hM).ne hne
  refine ⟨hLp.toLp f, regularLp_toLp_of_temperate hf hLp, ?_⟩
  have h := ENNReal.toReal_mono hM.ne hb
  change (ENNReal.ofReal W * eLpNorm f p volume).toReal ≤ M.toReal at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hW.le] at h
  rwa [Lp.norm_toLp]

theorem inhomogeneous_test_bound : Specs.FourierAN06.Scales.inhomogeneousTestBoundType := by
  classical
  intro d hd p q hp hq s r
  obtain ⟨R, hR, hRband⟩ := exists_inhomogeneous_band_bound r
  let c := r.annular.innerRadius
  let C := r.annular.outerRadius
  obtain ⟨A, D, hD, hSynth⟩ := inhomogeneous_tested_sum hd (p := p) s R c C hR
    r.annular.innerRadius_pos r.annular.innerRadius_le_outerRadius
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq.out).ne'
  refine ⟨A, D, hD, fun T v => ?_⟩
  let f := fun j : ℕ => inhomogeneousBlockFun r j T
  have hf (j : ℕ) : (f j).HasTemperateGrowth :=
    blockFun_temperate (Specs.FourierAN06.Scales.InhomogeneousResolution.symbol r j) T
  have hEmb {M : ℝ≥0∞} (hM : M < ∞)
      (hBnd : ∀ j : ℕ, dyadicWeight s (j : ℤ) * eLpNorm (f j) p volume ≤ M) :
      ‖T v‖ ≤ (D * M.toReal) * testSeminorm A v := by
    choose u hu hNorm using fun j : ℕ => exists_regularLp_of_weighted_bound hM s
      (j : ℤ) (hf j) (hBnd j)
    have huEq (j : ℕ) : Tempered.regularLp (u j) = inhomogeneousBlock r j T :=
      (hu j).trans (regularFunction_blockFun _ _ (hf j))
    have huFreq (j : ℕ) :
        FourierSupported (Tempered.regularLp (u j)) (inhomogeneousBand R c C j) := by
      rw [huEq]
      exact (fourierSupported_block (Specs.FourierAN06.Scales.InhomogeneousResolution.symbol r j) T).mono
        (hRband j)
    obtain ⟨U, hU, -⟩ := hSynth u M.toReal ENNReal.toReal_nonneg huFreq hNorm
    have hTU : T = U := compare_inhomogeneous_sum r T U fun w => by
      simpa only [huEq] using (hU w).1
    rw [hTU]
    have hs := (hU v).1
    rw [← hs.tsum_eq]
    exact (norm_tsum_le_tsum_norm (hU v).2.1).trans (hU v).2.2
  exact ⟨fun hM => hEmb hM fun j => weighted_block_le_besov (fun i : ℕ => (i : ℤ)) s p q hq0 f j,
    fun _ hM => hEmb hM fun j => weighted_block_le_triebelLizorkin (fun i : ℕ => (i : ℤ))
      s p q hq0 f j (hf j).1.continuous.aestronglyMeasurable⟩

theorem homogeneous_test_bound : Specs.FourierAN06.Scales.homogeneousTestBoundType := by
  classical
  intro d hd p q hp hq s r
  let c := r.annular.innerRadius
  let C := r.annular.outerRadius
  obtain ⟨A, D, hD, hSynth⟩ := homogeneous_tested_sum hd (p := p) s c C
    r.annular.innerRadius_pos r.annular.innerRadius_le_outerRadius
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq.out).ne'
  refine ⟨A, D, hD, fun T v => ?_⟩
  let Q : PolynomialQuotient d := Submodule.Quotient.mk T
  let f := fun j : ℤ => homogeneousBlockFun r j Q
  have hf (j : ℤ) : (f j).HasTemperateGrowth := annularBlockFun_temperate r.annular j Q
  have hEmb {M : ℝ≥0∞} (hM : M < ∞)
      (hBnd : ∀ j : ℤ, dyadicWeight s j * eLpNorm (f j) p volume ≤ M) :
      ‖T (v : Schwartz d)‖ ≤ (D * M.toReal) * testSeminorm A (v : Schwartz d) := by
    choose u hu hNorm using fun j : ℤ => exists_regularLp_of_weighted_bound hM s j (hf j) (hBnd j)
    have huEq (j : ℤ) : Tempered.regularLp (u j) = homogeneousBlock r j Q :=
      (hu j).trans (regularFunction_annularBlockFun r.annular j Q (hf j))
    have huFreq (j : ℤ) : FourierSupported (Tempered.regularLp (u j)) (dyadicBand c C j) := by
      rw [huEq]
      change FourierSupported (annularBlock r.annular j (Submodule.Quotient.mk T)) _
      rw [annularBlock_mk]
      exact (fourierSupported_block (r.annular.toCompactSymbol.dyadicDilate j) T).mono
        (support_dilate_subset r.annular j)
    obtain ⟨U, hU, -⟩ := hSynth u M.toReal ENNReal.toReal_nonneg huFreq hNorm
    have hTU : restrict d T = U := compare_homogeneous_sum r T U fun w => by
      simpa only [huEq] using (hU w).1
    change ‖restrict d T v‖ ≤ _
    rw [hTU, ← (hU v).1.tsum_eq]
    exact (norm_tsum_le_tsum_norm (hU v).2.1).trans (hU v).2.2
  exact ⟨fun hM => hEmb hM fun j => weighted_block_le_besov id s p q hq0 f j,
    fun _ hM => hEmb hM fun j => weighted_block_le_triebelLizorkin id s p q hq0 f j
      (hf j).1.continuous.aestronglyMeasurable⟩

end

end FourierAN06.Scales
