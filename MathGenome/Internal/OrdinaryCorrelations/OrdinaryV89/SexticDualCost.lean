import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticDualCost
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSeparatePhases
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRemoveSixth
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPoissonPair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticDualCost

open LocalUniformity.Eisenstein SeparationSpec
open SexticSieveDefs.Spec SexticIdealSizes.Spec
open scoped ContDiff
open Set Classical

noncomputable section

open private transformMap transformMap_apply from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial
open private idealNorm_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair
open private normCard normCard_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private def positiveCoordinate (x : ℝ) : ℝ :=
  1 / 4 + Real.smoothTransition (4 * x - 1) * (x - 1 / 4)

private theorem positiveCoordinate_pos (x : ℝ) : 0 < positiveCoordinate x := by
  unfold positiveCoordinate
  by_cases h : x ≤ 1 / 4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * x - 1 ≤ 0)]
    norm_num
  · have hm := mul_nonneg (Real.smoothTransition.nonneg (4 * x - 1))
      (show 0 ≤ x - 1 / 4 by linarith)
    linarith

private theorem positiveCoordinate_eq {x : ℝ} (h : 1 / 2 ≤ x) :
    positiveCoordinate x = x := by
  unfold positiveCoordinate
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * x - 1)]
  ring

private theorem positiveCoordinate_smooth : ContDiff ℝ ∞ positiveCoordinate := by
  unfold positiveCoordinate
  fun_prop (disch := exact Real.smoothTransition.contDiff)

private def coords : Joint ℝ ℝ →L[ℝ] ℝ × ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap

private def smoothRadius (v : Joint ℝ ℝ) : ℝ :=
  Real.sqrt (positiveCoordinate (coords v).1 * positiveCoordinate (coords v).2)

private theorem smoothRadius_pos (v : Joint ℝ ℝ) : 0 < smoothRadius v :=
  Real.sqrt_pos.2 (mul_pos (positiveCoordinate_pos _) (positiveCoordinate_pos _))

private theorem smoothRadius_smooth : ContDiff ℝ ∞ smoothRadius := by
  unfold smoothRadius
  apply ContDiff.sqrt
  · exact (positiveCoordinate_smooth.comp coords.contDiff.fst).mul
      (positiveCoordinate_smooth.comp coords.contDiff.snd)
  · intro x
    exact (mul_pos (positiveCoordinate_pos _) (positiveCoordinate_pos _)).ne'

private def jointKernel (f : SchwartzMap ℂ ℂ) (u : ℝ × Joint ℝ ℝ) : ℂ :=
  let r := smoothRadius u.2
  (r : ℂ)⁻¹ * transformMap f ((u.1 / r : ℝ) : ℂ)

private theorem jointKernel_smooth (f : SchwartzMap ℂ ℂ) :
    ContDiff ℝ ∞ (jointKernel f) := by
  have hr := smoothRadius_smooth.comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Joint ℝ ℝ → Joint ℝ ℝ))
  have hrc := Complex.ofRealCLM.contDiff.comp hr
  exact (hrc.inv (fun x => Complex.ofReal_ne_zero.mpr (smoothRadius_pos x.2).ne')).mul
    ((transformMap f).smooth ⊤ |>.comp
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.div hr (fun x => (smoothRadius_pos x.2).ne'))))

private theorem jointKernel_eq (f : SchwartzMap ℂ ℂ) {p : ℝ} (hp : 0 ≤ p)
    {v : Joint ℝ ℝ} (hv : v ∈ jointOuter Spec.normWindow Spec.normWindow) :
    jointKernel f (p, v) = Spec.kernel f p v := by
  change (1 / 2 < (WithLp.ofLp v).1 ∧ (WithLp.ofLp v).1 < 3) ∧
    (1 / 2 < (WithLp.ofLp v).2 ∧ (WithLp.ofLp v).2 < 3) at hv
  have hr : 0 < (WithLp.ofLp v).1 * (WithLp.ofLp v).2 :=
    mul_pos (by linarith [hv.1.1]) (by linarith [hv.2.1])
  have he : smoothRadius v = Real.sqrt ((WithLp.ofLp v).1 * (WithLp.ofLp v).2) := by
    change Real.sqrt (positiveCoordinate (WithLp.ofLp v).1 *
      positiveCoordinate (WithLp.ofLp v).2) = _
    rw [positiveCoordinate_eq hv.1.1.le, positiveCoordinate_eq hv.2.1.le]
  unfold jointKernel Spec.kernel RadialSpec.profile
  rw [he]
  dsimp only
  rw [transformMap_apply, Real.sqrt_div (sq_nonneg p), Real.sqrt_sq hp]

theorem kernel_bound : Spec.kernelStatement := by
  intro f C hC
  let W : Set (Joint ℝ ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm ''
      (Icc (1 / 2 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 3)
  have hW : IsCompact W := (isCompact_Icc.prod isCompact_Icc).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous
  let J := Icc (0 : ℝ) C ×ˢ W
  have hJ : IsCompact J := isCompact_Icc.prod hW
  let inj : Joint ℝ ℝ →L[ℝ] ℝ × Joint ℝ ℝ := ContinuousLinearMap.inr ℝ ℝ _
  have hs := jointKernel_smooth f
  have bd (k : Fin 5) : ∃ d : ℝ, 0 ≤ d ∧ ∀ u ∈ J,
      ‖(iteratedFDeriv ℝ k.val (jointKernel f) u).compContinuousLinearMap
        (fun _ => inj)‖ ≤ d := by
    have hc := (ContinuousMultilinearMap.compContinuousLinearMapL
      (F := ℂ) (fun _ : Fin k.val => inj)).continuous.comp
      (hs.continuous_iteratedFDeriv (by simp : (k.val : ℕ∞) ≤ ∞))
    obtain ⟨d, hd⟩ := (hJ.image hc.norm).bddAbove
    exact ⟨max 0 d, le_max_left _ _, fun u hu =>
      (hd (mem_image_of_mem _ hu)).trans (le_max_right _ _)⟩
  choose d hd using bd
  refine ⟨1 + ∑ k : Fin 5, d k, by
    have : 0 ≤ ∑ k : Fin 5, d k := Finset.sum_nonneg fun k _ => (hd k).1
    linarith, ?_⟩
  intro p hp v hv
  have he : Spec.kernel f p =ᶠ[nhds v] fun w => jointKernel f (p, w) := by
    have ho : IsOpen (jointOuter Spec.normWindow Spec.normWindow) :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    filter_upwards [ho.mem_nhds hv] with w hw
    exact (jointKernel_eq f hp.1 hw).symm
  have hh : ContDiff ℝ ∞ (fun w => jointKernel f (p, w)) :=
    hs.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨(hh.contDiffAt.of_le (by simp)).congr_of_eventuallyEq he, ?_⟩
  intro k hk
  let i : Fin 5 := ⟨k, by omega⟩
  have hvm : v ∈ W := by
    refine ⟨WithLp.ofLp v, ?_, rfl⟩
    exact ⟨⟨hv.1.1.le, hv.1.2.le⟩, ⟨hv.2.1.le, hv.2.2.le⟩⟩
  have heq : (fun w => jointKernel f (p, w)) =
      (fun u => jointKernel f (u + (p, 0))) ∘ inj := by
    funext w
    simp [inj]
  have ht : ContDiff ℝ ∞ (fun u => jointKernel f (u + (p, 0))) :=
    hs.comp (contDiff_id.add contDiff_const)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, heq, inj.iteratedFDeriv_comp_right ht v (by simp),
    iteratedFDeriv_comp_add_right]
  have hpair : inj v + (p, 0) = (p, v) := by simp [inj]
  rw [hpair]
  exact ((hd i).2 _ ⟨hp, hvm⟩).trans
    ((Finset.single_le_sum (fun j _ => (hd j).1) (Finset.mem_univ i)).trans (by linarith))


private theorem norm_q_pos (I : NonzeroIdeal) : 0 < Spec.q I := by
  exact_mod_cast idealNorm_pos I

private theorem sum_extend {α M : Type} [AddCommMonoid M] {s : Set α}
    (hs : s.Finite) (F : Finset α) (hF : ∀ i ∈ F, i ∈ s) (g : α → M) :
    (∑ᶠ i : s, if i.val ∈ F then g i.val else 0) = ∑ i ∈ F, g i := by
  let _ := hs.fintype
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype hs.toFinset (fun _ => hs.mem_toFinset)
    (fun i => if i ∈ F then g i else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hF i h), h⟩⟩

private theorem loss_columns {S : Set (Ideal Integer)} {β δ H T X : ℝ}
    (hun : ∀ i : SexticRemoveSixth.Spec.SieveData S, 1 ≤ i.1.1 → 1 ≤ i.1.2 →
      (∑ᶠ h : elementsUpTo i.1.1,
        ‖∑ᶠ b : columnsValue S i.1.2, i.2 b * sexticSymbol b.val h.val‖ ^ 2) ≤
        H * (2 * i.1.1 * i.1.2) ^ δ *
          (dualBoundValue β i.1.1 i.1.2 * ∑ᶠ b : columnsValue S i.1.2, ‖i.2 b‖ ^ 2))
    (hT : 1 ≤ T) (hX : 1 ≤ X) (F : Finset NonzeroIdeal)
    (hF : ∀ x ∈ F, x ∈ columnsValue S X) (a : NonzeroIdeal → ℂ) :
    ∑ h ∈ (SexticIdealSizes.element_count.1 T).1.toFinset,
      ‖∑ x ∈ F, a x * sexticSymbol x h‖ ^ 2 ≤
      H * (2 * T * X) ^ δ *
        (dualBoundValue β T X * ∑ x ∈ F, ‖a x‖ ^ 2) := by
  let hs := SexticSieveDefs.columns_finite S X
  let z : columnsValue S X → ℂ := fun b => if b.val ∈ F then a b.val else 0
  have hc (h : Integer) :
      (∑ᶠ b : columnsValue S X, z b * sexticSymbol b.val h) =
        ∑ x ∈ F, a x * sexticSymbol x h := by
    rw [← sum_extend hs F hF]
    apply finsum_congr
    intro b
    by_cases hm : b.val ∈ F <;> simp [z, hm]
  have hm : (∑ᶠ b : columnsValue S X, ‖z b‖ ^ 2) = ∑ x ∈ F, ‖a x‖ ^ 2 := by
    rw [← sum_extend hs F hF]
    apply finsum_congr
    intro b
    by_cases hb : b.val ∈ F <;> simp [z, hb]
  have h := hun ⟨(T, X), z⟩ hT hX
  dsimp only at h
  simp only [hc, hm] at h
  let hr := (SexticIdealSizes.element_count.1 T).1
  let _ := hr.fintype
  rwa [finsum_eq_sum_of_fintype, ← Finset.sum_subtype hr.toFinset (fun _ => hr.mem_toFinset)
    (fun h => ‖∑ x ∈ F, a x * sexticSymbol x h‖ ^ 2)] at h

private theorem dual_nonnegative {β Z X : ℝ} (hZ : 0 ≤ Z) (hX : 0 ≤ X) :
    0 ≤ dualBoundValue β Z X := by
  unfold dualBoundValue
  positivity

private def dilationCost (β D : ℝ) : ℝ :=
  2 * D ^ (1 / 6 : ℝ) + D ^ β +
    D ^ (5 / 6 : ℝ) * 2 ^ (1 / 3 : ℝ) + D ^ (1 / 3 : ℝ) * 2 ^ (5 / 6 : ℝ)

private theorem dual_dilation {β T Z X D : ℝ} (hβ : 0 ≤ β)
    (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hX : 0 ≤ X) (hD : 0 ≤ D) (h : T ≤ D * Z) :
    dualBoundValue β T (2 * X) ≤ dilationCost β D * dualBoundValue β Z X := by
  have hmono : dualBoundValue β T (2 * X) ≤ dualBoundValue β (D * Z) (2 * X) := by
    unfold dualBoundValue
    gcongr
  apply hmono.trans
  unfold dualBoundValue dilationCost
  simp only [Real.mul_rpow hD hZ, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hX]
  have hz1 := Real.rpow_nonneg hZ (1 / 6 : ℝ)
  have hzb := Real.rpow_nonneg hZ β
  have hz5 := Real.rpow_nonneg hZ (5 / 6 : ℝ)
  have hz3 := Real.rpow_nonneg hZ (1 / 3 : ℝ)
  have hx3 := Real.rpow_nonneg hX (1 / 3 : ℝ)
  have hx5 := Real.rpow_nonneg hX (5 / 6 : ℝ)
  have hd1 := Real.rpow_nonneg hD (1 / 6 : ℝ)
  have hdb := Real.rpow_nonneg hD β
  have hd5 := Real.rpow_nonneg hD (5 / 6 : ℝ)
  have hd3 := Real.rpow_nonneg hD (1 / 3 : ℝ)
  calc
    _ = (2 * D ^ (1 / 6 : ℝ)) * (X * Z ^ (1 / 6 : ℝ)) +
        D ^ β * Z ^ β +
        (D ^ (5 / 6 : ℝ) * 2 ^ (1 / 3 : ℝ)) * (Z ^ (5 / 6 : ℝ) * X ^ (1 / 3 : ℝ)) +
        (D ^ (1 / 3 : ℝ) * 2 ^ (5 / 6 : ℝ)) * (Z ^ (1 / 3 : ℝ) * X ^ (5 / 6 : ℝ)) := by ring
    _ ≤ _ := by
      simp only [mul_add]
      have h1 : 0 ≤ 2 * D ^ (1 / 6 : ℝ) := by positivity
      have h5 : 0 ≤ D ^ (5 / 6 : ℝ) * 2 ^ (1 / 3 : ℝ) := by positivity
      have h3 : 0 ≤ D ^ (1 / 3 : ℝ) * 2 ^ (5 / 6 : ℝ) := by positivity
      gcongr <;> linarith

private theorem loss_dilation {A B X T D ε : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hX : 0 ≤ X) (hXB : X ≤ B) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hTZ : T ≤ D * (X * B / A)) (he : 0 ≤ ε) :
    (2 * T * (2 * X)) ^ (ε / 3) ≤ (4 * D) ^ (ε / 3) * (2 * A * B) ^ ε := by
  have ht : T ≤ D * B ^ 2 := by
    apply hTZ.trans
    apply mul_le_mul_of_nonneg_left _ hD
    rw [div_le_iff₀ (by linarith : 0 < A)]
    calc
      X * B ≤ B * B := mul_le_mul_of_nonneg_right hXB (by linarith)
      _ ≤ B ^ 2 * A := by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg _) hA
  have hb : 4 * T * X ≤ (4 * D) * (2 * A * B) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = (3 : ℕ) from rfl, Real.rpow_natCast]
    calc
      4 * T * X ≤ 4 * (D * B ^ 2) * B := by gcongr
      _ = (4 * D) * B ^ 3 := by ring
      _ ≤ _ := by gcongr; nlinarith
  calc
    _ ≤ ((4 * D) * (2 * A * B) ^ (3 : ℝ)) ^ (ε / 3) :=
      Real.rpow_le_rpow (by positivity) (by convert hb using 1; ring) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 4 * D) (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2
      ring

private theorem smooth_rows (S : Set (Ideal Integer)) (β δ H T X : ℝ)
    (hun : ∀ i : SexticRemoveSixth.Spec.SieveData S, 1 ≤ i.1.1 → 1 ≤ i.1.2 →
      (∑ᶠ h : elementsUpTo i.1.1,
        ‖∑ᶠ b : columnsValue S i.1.2, i.2 b * sexticSymbol b.val h.val‖ ^ 2) ≤
        H * (2 * i.1.1 * i.1.2) ^ δ *
          (dualBoundValue β i.1.1 i.1.2 * ∑ᶠ b : columnsValue S i.1.2, ‖i.2 b‖ ^ 2))
    (hH : 0 ≤ H) (hT : 1 ≤ T) (hX : 1 ≤ X)
    (F G : Finset NonzeroIdeal) (hsub : F ⊆ G) (hF : ∀ x ∈ F, x ∈ columnsValue S X)
    (a z : NonzeroIdeal → ℂ) (ha : ∀ x ∈ F, ‖a x‖ ≤ ‖z x‖)
    (point : NonzeroIdeal → ℝ) (bar : Bool) :
    SmoothRows Spec.normWindow 0 (SexticIdealSizes.element_count.1 T).1.toFinset F
      (fun h x => a x * (if bar then star (sexticSymbol x h) else sexticSymbol x h)) point
      (Real.sqrt (H * (2 * T * X) ^ δ *
        (dualBoundValue β T X * ∑ x ∈ G, ‖z x‖ ^ 2))) := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  intro test _ _ htest
  let b (x : NonzeroIdeal) : ℂ := if bar then star (a x * test (point x)) else a x * test (point x)
  have htest' (x : NonzeroIdeal) : ‖test (point x)‖ ≤ 1 := by
    simpa only [norm_iteratedFDeriv_zero] using (htest (point x) trivial).2 0 (by rfl)
  have hb (x) (hx : x ∈ F) : ‖b x‖ ≤ ‖z x‖ := by
    have hm : ‖a x * test (point x)‖ ≤ ‖z x‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (htest' x)).trans (ha x hx)
    cases bar <;> simpa [b] using hm
  have hnorm (h : Integer) :
      ‖columnSum F (fun h x => a x *
        (if bar then star (sexticSymbol x h) else sexticSymbol x h)) point test h‖ =
        ‖∑ x ∈ F, b x * sexticSymbol x h‖ := by
    cases bar
    · congr 1
      unfold columnSum
      apply Finset.sum_congr rfl
      intro x _
      simp only [Bool.false_eq_true, ite_false, b]
      ring
    · have he : columnSum F (fun h x => a x *
          (if true then star (sexticSymbol x h) else sexticSymbol x h)) point test h =
          star (∑ x ∈ F, b x * sexticSymbol x h) := by
        unfold columnSum
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [ite_true, b, star_mul, star_star]
        ring
      rw [he, norm_star]
  have hmass : (∑ x ∈ F, ‖b x‖ ^ 2) ≤ ∑ x ∈ G, ‖z x‖ ^ 2 := by
    calc
      _ ≤ ∑ x ∈ F, ‖z x‖ ^ 2 := Finset.sum_le_sum fun x hx => by gcongr; exact hb x hx
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  unfold rowNorm
  simp only [hnorm]
  apply Real.sqrt_le_sqrt
  apply (loss_columns hun hT hX F hF b).trans
  gcongr
  exact dual_nonnegative (by linarith) (by linarith)


private theorem norm_weight (f : SchwartzMap ℂ ℂ) (A X Y : ℝ)
    (hA : 0 < A) (hX : 0 < X) (hY : 0 < Y) (c₀ e x y : NonzeroIdeal) (h : Integer) :
    Spec.poissonWeight f A c₀ e x y h =
      (↑(A / (Spec.q e * Real.sqrt (Spec.q c₀ * X * Y))) : ℂ) *
        Spec.kernel f (Real.sqrt (A * Spec.qElement h / (Spec.q c₀ * X * Y * Spec.q e)))
          (join (Spec.q x / X) (Spec.q y / Y)) := by
  let σ := Spec.q c₀ * X * Y
  let r := (Spec.q x / X) * (Spec.q y / Y)
  have hc := norm_q_pos c₀
  have he := norm_q_pos e
  have hx := norm_q_pos x
  have hy := norm_q_pos y
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hprod : Spec.q c₀ * Spec.q x * Spec.q y = σ * r := by
    dsimp [σ, r]
    field_simp
  have hh : 0 ≤ Spec.qElement h := by exact sq_nonneg _
  have hp : 0 ≤ A * Spec.qElement h / (σ * Spec.q e) := by positivity
  simp only [Spec.poissonWeight, Spec.kernel, join, WithLp.ofLp_toLp]
  change _ = ((A / (Spec.q e * Real.sqrt σ) : ℝ) : ℂ) * ((Real.sqrt r : ℂ)⁻¹ *
    RadialSpec.profile (fourier f) ((Real.sqrt (A * Spec.qElement h / (σ * Spec.q e))) ^ 2 / r))
  rw [hprod, Real.sq_sqrt hp, Real.sqrt_mul hσ.le]
  have harg : A * Spec.qElement h / (σ * r * Spec.q e) =
      A * Spec.qElement h / (σ * Spec.q e) / r := by ring
  have hcoef : A / (Spec.q e * (Real.sqrt σ * Real.sqrt r)) =
      A / (Spec.q e * Real.sqrt σ) * (Real.sqrt r)⁻¹ := by
    rw [← div_eq_mul_inv, div_div]
    ring
  rw [harg, hcoef, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]

theorem normalize_contribution : Spec.normalizationStatement := by
  intro Φ f C hΦ A X Y hA hX hY c₀ e t F G hF hG a b w
  let σ := Spec.q c₀ * X * Y
  let T := max 1 (4 * C) * (σ * Spec.q e / A)
  let P := A / (Spec.q e * Real.sqrt σ)
  have hσ : 0 < σ := by have := norm_q_pos c₀; dsimp [σ]; positivity
  have he := norm_q_pos e
  let K (h : Integer) (x y : NonzeroIdeal) :=
    Spec.kernel f (Real.sqrt (A * Spec.qElement h / (σ * Spec.q e)))
      (join (Spec.q x / X) (Spec.q y / Y))
  let v (h : Integer) (x y : NonzeroIdeal) :=
    (a x * star (sexticSymbol x h)) * (b y * sexticSymbol y h)
  let u (h : Integer) := if h ∈ elementsUpTo T then
    w h * ∑ x ∈ Spec.divFamily t F, ∑ y ∈ Spec.divFamily t G, v h x y * K h x y else 0
  change (idealMobius t : ℂ) * (∑ᶠ h : Integer, if h = 0 then 0 else
      w h * ∑ x ∈ Spec.divFamily t F, ∑ y ∈ Spec.divFamily t G,
        v h x y * Spec.poissonWeight f A c₀ e x y h) =
    (idealMobius t : ℂ) * (P : ℂ) * ∑ᶠ h : Integer, u h
  rw [mul_assoc]
  congr 1
  rw [mul_finsum]
  apply finsum_congr
  intro h
  by_cases hh : h = 0
  · simp [hh, u, elementsUpTo]
  rw [ite_eq_right hh]
  by_cases hm : h ∈ elementsUpTo T
  · simp only [u, ite_eq_left hm]
    simp_rw [Finset.mul_sum, norm_weight f A X Y hA hX hY]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change w h * (v h x y * ((P : ℂ) * K h x y)) =
      (P : ℂ) * (w h * (v h x y * K h x y))
    ring
  · simp only [u, ite_eq_right hm, mul_zero]
    suffices hzero : ∀ x ∈ Spec.divFamily t F, ∀ y ∈ Spec.divFamily t G,
        Spec.poissonWeight f A c₀ e x y h = 0 by
      rw [Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => by
        rw [hzero x hx y hy, mul_zero])), mul_zero]
    intro x hx y hy
    have hxh : Spec.q x / X ≤ 2 := (hF x (Finset.mem_filter.mp hx).1).2
    have hyh : Spec.q y / Y ≤ 2 := (hG y (Finset.mem_filter.mp hy).1).2
    have hqx := norm_q_pos x
    have hqy := norm_q_pos y
    have hqc := norm_q_pos c₀
    have hnorm : Spec.q c₀ * Spec.q x * Spec.q y ≤ 4 * σ := by
      have h1 := (div_le_iff₀ hX).mp hxh
      have h2 := (div_le_iff₀ hY).mp hyh
      calc
        _ ≤ Spec.q c₀ * (2 * X) * (2 * Y) := by gcongr
        _ = _ := by dsimp [σ]; ring
    have hrow : T < Spec.qElement h := by
      apply lt_of_not_ge
      exact fun hq => hm ⟨hh, hq⟩
    let d := Spec.q c₀ * Spec.q x * Spec.q y * Spec.q e
    have hd : 0 < d := by dsimp [d]; positivity
    have hc : 0 < C := hΦ.1
    have hCd : C * d ≤ A * T := by
      calc
        _ ≤ C * (4 * σ * Spec.q e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm he.le) hc.le
        _ = (4 * C) * (σ * Spec.q e) := by ring
        _ ≤ max 1 (4 * C) * (σ * Spec.q e) := by gcongr; exact le_max_right _ _
        _ = _ := by
          dsimp [T]
          field_simp
    have harg : C < A * Spec.qElement h / d :=
      (lt_div_iff₀ hd).2 (hCd.trans_lt (mul_lt_mul_of_pos_left hrow hA))
    unfold Spec.poissonWeight
    dsimp only
    have hzero : RadialSpec.profile (fourier f) (A * Spec.qElement h / d) = 0 := by
      by_contra hne
      have hs := hΦ.2.2.2.2.2
        ⟨show A * Spec.qElement h / d ∈ Ici 0 from hc.le.trans harg.le,
          subset_tsupport _ hne⟩
      exact (not_lt_of_ge hs.2) harg
    change _ * RadialSpec.profile (fourier f) (A * Spec.qElement h / d) = 0
    rw [hzero, mul_zero]

theorem dual_cost : Spec.costStatement := by
  intro S β hS hβ hβ₂ hh Φ f C hΦ ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨H, hH, hun⟩ := (SexticRemoveSixth.remove_sixth S β hS hβ hβ₂ hh).2 δ hδ
  let R := max 1 (4 * C)
  let D := 1024 * R
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨W, hW, hkernel⟩ := kernel_bound f (Real.sqrt R) (Real.sqrt_nonneg _)
  obtain ⟨K, hK, hbil⟩ := Separation.bilinear ℝ ℝ Spec.normWindow Spec.normWindow 0 4
    (by simp)
  let J := H * (4 * D) ^ δ * dilationCost β D
  have hJ : 0 < J := by
    unfold J dilationCost
    positivity
  refine ⟨2 * K * W * J, by positivity, ?_⟩
  intro A B U Z X₁ X₂ hA hB hU hZ hX₁ hXB₁ hX₂ hXB₂ hZX₁ hZX₂ c₀ e t hUσ hσZ
    F₁ F₂ G₁ G₂ hFG₁ hFG₂ hF₁ hF₂ a₁ a₂ z₁ z₂ w ha₁ ha₂ hw
  let σ := Spec.q c₀ * X₁ * X₂
  let T := R * (σ * Spec.q e / A)
  let rows := (SexticIdealSizes.element_count.1 T).1.toFinset
  let p (h : Integer) := Real.sqrt (A * Spec.qElement h / (σ * Spec.q e))
  let Q (h : Integer) := w h *
    ∑ x ∈ Spec.divFamily t F₁, ∑ y ∈ Spec.divFamily t F₂,
      (a₁ x * star (sexticSymbol x h)) * (a₂ y * sexticSymbol y h) *
        Spec.kernel f (p h) (join (Spec.q x / X₁) (Spec.q y / X₂))
  let P := A / (Spec.q e * Real.sqrt σ)
  have hq := norm_q_pos c₀
  have hqe := norm_q_pos e
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hsum : Spec.contribution f C A X₁ X₂ c₀ e t F₁ F₂ a₁ a₂ w =
      (idealMobius t : ℂ) * (P : ℂ) * ∑ h ∈ rows, Q h := by
    change (idealMobius t : ℂ) * (P : ℂ) * (∑ᶠ h : Integer, if h ∈ elementsUpTo T then Q h else 0) = _
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := rows)]
    · apply Finset.sum_congr rfl
      intro h hm
      have hr := (SexticIdealSizes.element_count.1 T).1.mem_toFinset.mp hm
      exact ite_eq_left hr
    · intro h
      simp only [Function.mem_support, Finset.mem_coe]
      intro hn
      apply (SexticIdealSizes.element_count.1 T).1.mem_toFinset.mpr
      by_contra hm
      exact hn (ite_eq_right hm)
  rw [normalize_contribution Φ f C hΦ A X₁ X₂ (by linarith) (by linarith) (by linarith)
    c₀ e t F₁ F₂ (fun x hx => (hF₁ x hx).2.2) (fun y hy => (hF₂ y hy).2.2), hsum]
  by_cases hT : 1 ≤ T
  · have hTDZ : T ≤ D * Z := by
      dsimp [T, D]
      exact (mul_le_mul_of_nonneg_left hσZ hR0.le).trans_eq (by ring)
    have hLW (X : ℝ) (hX : 1 ≤ X) (hXB : X ≤ B) (hZX : Z ≤ X * B / A)
        (F G : Finset NonzeroIdeal) (hFG : F ⊆ G)
        (hF : ∀ x ∈ F, IsGood S x.val ∧ CoeffSpec.Squarefree x ∧
          Spec.q x / X ∈ Spec.normWindow.core)
        (a z : NonzeroIdeal → ℂ) (ha : ∀ x ∈ F, ‖a x‖ ≤ ‖z x‖) (bar : Bool) :
        SmoothRows Spec.normWindow 0 rows (Spec.divFamily t F)
          (fun h x => a x * (if bar then star (sexticSymbol x h) else sexticSymbol x h))
          (fun x => Spec.q x / X)
          (Real.sqrt ((J * (2 * A * B) ^ ε) *
            (Spec.mass t G z * dualBoundValue β Z X))) := by
      have hs : Spec.divFamily t F ⊆ Spec.divFamily t G := Finset.filter_subset_filter _ hFG
      have hm : ∀ x ∈ Spec.divFamily t F, x ∈ F := fun x hx =>
        (Finset.mem_filter.mp hx).1
      have hFX : ∀ x ∈ Spec.divFamily t F, x ∈ columnsValue S (2 * X) := by
        intro x hx
        obtain ⟨hg, hsq, hband⟩ := hF x (hm x hx)
        exact ⟨hg, fun P => (hsq P).trans_lt (by norm_num),
          (div_le_iff₀ (by linarith : 0 < X)).mp hband.2⟩
      have htX : 1 ≤ 2 * X := by linarith
      have hsm := smooth_rows S β δ H T (2 * X) hun hH.le hT htX _ _ hs hFX a z
        (fun x hx => ha x (hm x hx)) (fun x => Spec.q x / X) bar
      refine ⟨Real.sqrt_nonneg _, fun test ht hsupport hb => (hsm.2 test ht hsupport hb).trans ?_⟩
      apply Real.sqrt_le_sqrt
      have hD' := dual_dilation (by linarith : 0 ≤ β) hT0.le hZ.le
        (by linarith : 0 ≤ X) hD.le hTDZ
      have hl := loss_dilation hA hB (by linarith : 0 ≤ X) hXB hT0.le hD.le
        (hTDZ.trans (mul_le_mul_of_nonneg_left hZX hD.le)) hε.le
      have hM : 0 ≤ Spec.mass t G z := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hL := dual_nonnegative (β := β) hZ.le (by linarith : 0 ≤ X)
      calc
        _ ≤ H * ((4 * D) ^ δ * (2 * A * B) ^ ε) *
            ((dilationCost β D * dualBoundValue β Z X) * Spec.mass t G z) := by
          change H * (2 * T * (2 * X)) ^ δ *
            (dualBoundValue β T (2 * X) * Spec.mass t G z) ≤ _
          gcongr
          exact mul_nonneg (dual_nonnegative hT0.le (by positivity)) hM
        _ = _ := by dsimp [J]; ring
    have hp (h : Integer) (hh : h ∈ rows) : p h ∈ Icc 0 (Real.sqrt R) := by
      have hqrow := ((SexticIdealSizes.element_count.1 T).1.mem_toFinset.mp hh).2
      refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
      apply (div_le_iff₀ (mul_pos hσ hqe)).2
      have ha := (le_div_iff₀ (by linarith : 0 < A)).mp
        (show Spec.qElement h ≤ (R * (σ * Spec.q e)) / A by
          simpa only [T, mul_div_assoc] using hqrow)
      linarith
    have hL := hLW X₁ hX₁ hXB₁ hZX₁ F₁ G₁ hFG₁ hF₁ a₁ z₁ ha₁ true
    have hR' := hLW X₂ hX₂ hXB₂ hZX₂ F₂ G₂ hFG₂ hF₂ a₂ z₂ ha₂ false
    let m₁ := Spec.mass t G₁ z₁ * dualBoundValue β Z X₁
    let m₂ := Spec.mass t G₂ z₂ * dualBoundValue β Z X₂
    let L := J * (2 * A * B) ^ ε
    have hL0 : 0 ≤ L := by dsimp [L]; positivity
    have hsep := hbil rows (Spec.divFamily t F₁) (Spec.divFamily t F₂)
      (fun h x => a₁ x * star (sexticSymbol x h)) (fun h x => a₂ x * sexticSymbol x h)
      (fun x => Spec.q x / X₁) (fun x => Spec.q x / X₂)
      (fun h => Spec.kernel f (p h)) W (Real.sqrt (L * m₁)) (Real.sqrt (L * m₂))
      hW.le (fun x hx => (hF₁ x (Finset.mem_filter.mp hx).1).2.2)
      (fun x hx => (hF₂ x (Finset.mem_filter.mp hx).1).2.2)
      (fun h hr => hkernel (p h) (hp h hr)) hL hR'
    have hQ : ‖∑ h ∈ rows, Q h‖ ≤ K * W * Real.sqrt (L * m₁) * Real.sqrt (L * m₂) := by
      apply (norm_sum_le _ _).trans
      apply le_trans _ hsep
      apply Finset.sum_le_sum
      intro h _
      unfold Q
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw h)
    have hμ : ‖(idealMobius t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      unfold idealMobius
      split <;> push_cast <;> simp
    have hqe1 : 1 ≤ Spec.q e := by
      have hn : 0 < idealNorm e := by exact_mod_cast hqe
      exact_mod_cast (show 1 ≤ idealNorm e by omega)
    have hsqrt : U ≤ 2 * Real.sqrt σ := by
      have hsq : (2 * Real.sqrt σ) ^ 2 = 4 * σ := by
        rw [mul_pow, Real.sq_sqrt hσ.le]
        norm_num
      nlinarith [Real.sqrt_nonneg σ]
    have hpref : P ≤ 2 * (A / U) := by
      unfold P
      rw [show 2 * (A / U) = (2 * A) / U by ring]
      rw [div_le_div_iff₀ (mul_pos hqe (Real.sqrt_pos.2 hσ)) hU]
      calc
        A * U ≤ A * (2 * Real.sqrt σ) := mul_le_mul_of_nonneg_left hsqrt (by linarith)
        _ = 2 * A * Real.sqrt σ := by ring
        _ ≤ 2 * A * (Spec.q e * Real.sqrt σ) := by gcongr; exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hqe1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP]
    calc
      _ ≤ 1 * (2 * (A / U)) *
          (K * W * Real.sqrt (L * m₁) * Real.sqrt (L * m₂)) := by gcongr
      _ = _ := by
        rw [Real.sqrt_mul hL0, Real.sqrt_mul hL0]
        calc
          _ = (2 * K * W) * (A / U) * (Real.sqrt L * Real.sqrt L) *
              Real.sqrt m₁ * Real.sqrt m₂ := by ring
          _ = _ := by rw [Real.mul_self_sqrt hL0]; dsimp only [L]; ring
  · have hrows : rows = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro h hh
      have hmem := (SexticIdealSizes.element_count.1 T).1.mem_toFinset.mp hh
      rw [SexticIdealSizes.element_count.2.1 T (lt_of_not_ge hT)] at hmem
      exact hmem
    rw [hrows]
    simp only [Finset.sum_empty, mul_zero, norm_zero]
    positivity


private theorem norm_ge_one (I : NonzeroIdeal) : 1 ≤ Spec.q I := by
  have h : 0 < idealNorm I := by exact_mod_cast norm_q_pos I
  exact_mod_cast (show 1 ≤ idealNorm I by omega)

private theorem conductor_norm {b₁ b₂ c₀ x₁ x₂ : NonzeroIdeal}
    (hc : conductorValue b₁ b₂ = c₀.val * x₁.val * x₂.val) :
    (conductorNormValue b₁ b₂ : ℝ) = Spec.q c₀ * Spec.q x₁ * Spec.q x₂ := by
  show (normCard (conductorValue b₁ b₂) : ℝ) = _
  rw [hc, normCard_mul (mul_ne_zero c₀.property x₁.property) x₂.property,
    normCard_mul c₀.property x₁.property, Nat.cast_mul, Nat.cast_mul]
  rfl

theorem block_scales : Spec.blockScalesStatement := by
  intro S A B hA hB k b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e hb₁ hb₂ hk₁ hk₂ he
  dsimp only
  intro hd₁ hd₂ hy₁ hy₂ hx₁ hx₂ hc
  let g := commonRadicalValue b₁ b₂
  let U := reducedScaleValue (blockScaleValue k) b₁ b₂
  let Z := dualScaleValue A (blockScaleValue k) b₁ b₂ e
  let X₁ := SexticBlockSizes.Spec.linearScale k d₁
  let X₂ := SexticBlockSizes.Spec.linearScale k d₂
  obtain ⟨⟨hg0, hU, hdiff, hlow, hhigh⟩, hsize⟩ :=
    SexticBlockSizes.block_sizes S B hB k b₁ b₂ hb₁ hb₂ hk₁ hk₂
  obtain ⟨_, hZsize⟩ :=
    SexticBlockSizes.dual_sizes S A B hA hB k b₁ b₂ e hb₁ hb₂ hk₁ hk₂ he
  have hs₁ := hsize b₁ (by simp) d₁ y₁ x₁ hd₁ hy₁ hx₁
  have hs₂ := hsize b₂ (by simp) d₂ y₂ x₂ hd₂ hy₂ hx₂
  have hgn : g ≠ ⊥ := SexticBlockSizes.common_radical_ne_bot b₁ b₂
  have hg : 1 ≤ SexticBlockSizes.Spec.q g := norm_ge_one ⟨g, hgn⟩
  have hdif : 1 ≤ SexticBlockSizes.Spec.q (differingRadicalValue b₁ b₂) := by
    have hnat : 0 < Nat.card (Integer ⧸ differingRadicalValue b₁ b₂) := by exact_mod_cast hdiff
    exact_mod_cast (show 1 ≤ Nat.card (Integer ⧸ differingRadicalValue b₁ b₂) by omega)
  have hq₀ := norm_q_pos c₀
  have hq₁ := norm_q_pos x₁
  have hq₂ := norm_q_pos x₂
  have he0 := norm_q_pos e
  have hZ : 0 < Z := by
    change 0 < U ^ 2 * SexticBlockSizes.Spec.q (differingRadicalValue b₁ b₂) * Spec.q e / A
    change 0 < U at hU
    positivity
  have hX₁ : 1 ≤ X₁ := le_max_left _ _
  have hX₂ : 1 ≤ X₂ := le_max_left _ _
  have sizeB {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
      (hs : SexticBlockSizes.Spec.q g * X * Y ^ 2 ≤ B) : X ≤ B := by
    apply le_trans _ hs
    calc
      X = 1 * X * (1 : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨hU, hZ, hX₁, sizeB hX₁ (le_max_left _ _) hs₁.2.2.2.1,
    hX₂, sizeB hX₂ (le_max_left _ _) hs₂.2.2.2.1,
    hZsize b₁ (by simp) d₁ hd₁, hZsize b₂ (by simp) d₂ hd₂, ?_, ?_⟩
  · have hU2 : U ^ 2 ≤ SexticBlockSizes.Spec.q (differingRadicalValue b₁ b₂) * U ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hdif
    calc
      _ ≤ (conductorNormValue b₁ b₂ : ℝ) := hU2.trans hlow
      _ = Spec.q c₀ * Spec.q x₁ * Spec.q x₂ := conductor_norm hc
      _ ≤ Spec.q c₀ * (2 * X₁) * (2 * X₂) := by
        gcongr
        exacts [hs₁.1.2, hs₂.1.2]
      _ = _ := by ring
  · change Spec.q c₀ * X₁ * X₂ * Spec.q e / A ≤ 1024 * Z
    calc
      _ ≤ (Spec.q c₀ * Spec.q x₁ * Spec.q x₂) * Spec.q e / A := by
        gcongr
        exacts [hs₁.1.1, hs₂.1.1]
      _ = (conductorNormValue b₁ b₂ : ℝ) * Spec.q e / A := by rw [conductor_norm hc]
      _ ≤ (1024 * SexticBlockSizes.Spec.q (differingRadicalValue b₁ b₂) * U ^ 2) *
          Spec.q e / A := by gcongr
      _ = _ := by unfold Z dualScaleValue; change _ = 1024 * (U ^ 2 * _ * _ / A); ring

theorem mass_comparison : Spec.massComparisonStatement := by
  intro family hf G parent z z' g d y t hp
  let _ := hf.fintype
  let m (p : family) : ℝ :=
    if sharedPartValue p.val g = d ∧ higherPartValue p.val g = y ∧
      linearPartValue p.val g ≤ t.val then ‖z p‖ ^ 2 else 0
  unfold coefficientMassValue
  rw [finsum_eq_sum_of_fintype]
  change Spec.mass t G z' ≤ ∑ p : family, m p
  have he (x : G) :
      (if x.val.val ≤ t.val then ‖z' x.val‖ ^ 2 else 0) ≤ m (parent x) := by
    obtain ⟨hd, hy, hx, hz⟩ := hp x
    by_cases ht : x.val.val ≤ t.val
    · simp only [m, hd, hy, hx, ht, and_self, ite_true]
      gcongr
    · simp [m, hx, ht]
  unfold Spec.mass Spec.divFamily
  rw [Finset.sum_filter]
  calc
    _ = ∑ x ∈ G.attach, if x.val.val ≤ t.val then ‖z' x.val‖ ^ 2 else 0 :=
      (Finset.sum_attach G (fun x => if x.val ≤ t.val then ‖z' x‖ ^ 2 else 0)).symm
    _ ≤ ∑ x ∈ G.attach, m (parent x) := Finset.sum_le_sum fun x _ => he x
    _ = ∑ p ∈ G.attach.map parent, m p := (Finset.sum_map G.attach parent m).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => by unfold m; split <;> positivity


open private comp comp_eq comp_linear q_mul dpart d_eq xpart x_eq val_x linear_le
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticBlockSizes

private theorem linear_column {S : Set (Ideal Integer)} {B : ℝ} {k : Fin 5 → ℕ}
    {b g d x : NonzeroIdeal} (hb : b ∈ columnsValue S B) (hk : inBlockValue k b)
    (hd : d.val = sharedPartValue b g.val) (hx : x.val = linearPartValue b g.val) :
    IsGood S x.val ∧ CoeffSpec.Squarefree x ∧
      Spec.q x / SexticBlockSizes.Spec.linearScale k d ∈ Spec.normWindow.core := by
  have hd' : d = dpart b g := Subtype.ext (hd.trans (d_eq b g).symm)
  have hx' : x = xpart b g := Subtype.ext (hx.trans (x_eq b g).symm)
  subst d x
  refine ⟨?_, ?_, ?_⟩
  · exact fun P hP hx => hb.1 P hP ((linear_le b g).trans hx)
  · intro P
    have hv := val_x b g P
    change idealValuation P (xpart b g) = _ at hv
    rw [hv]
    split <;> norm_num
  let X := SexticBlockSizes.Spec.linearScale k (dpart b g)
  let L : ℝ := 2 ^ k 0 / SexticBlockSizes.Spec.q (comp (dpart b g) 0).val
  have hXL : X = max 1 L := by simp [X, L, SexticBlockSizes.Spec.linearScale, comp_eq]
  have hX : 0 < X := by rw [hXL]; exact zero_lt_one.trans_le (le_max_left _ _)
  have hbase := norm_q_pos (comp (dpart b g) 0)
  have hband := hk 0
  rw [← comp_eq b 0] at hband
  change SexticBlockSizes.Spec.q (comp b 0).val ∈ Ico (2 ^ k 0) (2 * 2 ^ k 0) at hband
  rw [comp_linear, q_mul] at hband
  change Spec.q (comp (dpart b g) 0) * Spec.q (xpart b g) ∈
    Ico ((2 : ℝ) ^ k 0) (2 * (2 : ℝ) ^ k 0) at hband
  have hl : L ≤ Spec.q (xpart b g) := (div_le_iff₀ hbase).mpr (by simpa [mul_comm] using hband.1)
  have hu : Spec.q (xpart b g) ≤ 2 * L := by
    dsimp [L]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hbase).mpr (by simpa [mul_comm] using hband.2.le)
  constructor
  · apply (le_div_iff₀ hX).mpr
    simpa only [one_mul, hXL] using max_le (norm_ge_one (xpart b g)) hl
  · apply (div_le_iff₀ hX).mpr
    exact hu.trans (mul_le_mul_of_nonneg_left (hXL.symm ▸ le_max_right (1 : ℝ) L) (by norm_num))

theorem cut_cost : Spec.cutCostStatement := by
  intro S β hS hβ hβ₂ hh Φ f C hΦ ε hε
  obtain ⟨K, hK, hcost⟩ := dual_cost S β hS hβ hβ₂ hh Φ f C hΦ ε hε
  refine ⟨K, hK, ?_⟩
  intro A B hA hB k b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e t hb₁ hb₂ hk₁ hk₂ he
  dsimp only
  intro hd₁ hd₂ hy₁ hy₂ hx₁ hx₂ hc L R a b w ha hb hw
  let g : NonzeroIdeal := ⟨commonRadicalValue b₁ b₂,
    SexticBlockSizes.common_radical_ne_bot b₁ b₂⟩
  let U := reducedScaleValue (blockScaleValue k) b₁ b₂
  let Z := dualScaleValue A (blockScaleValue k) b₁ b₂ e
  let X₁ := SexticBlockSizes.Spec.linearScale k d₁
  let X₂ := SexticBlockSizes.Spec.linearScale k d₂
  obtain ⟨hU, hZ, hX₁, hXB₁, hX₂, hXB₂, hZX₁, hZX₂, hUσ, hσZ⟩ :=
    block_scales S A B hA hB k b₁ b₂ d₁ d₂ y₁ y₂ x₁ x₂ c₀ e
      hb₁ hb₂ hk₁ hk₂ he hd₁ hd₂ hy₁ hy₂ hx₁ hx₂ hc
  have hside (d y : NonzeroIdeal) (F : Spec.BlockSide S B k g.val d y)
      (a : NonzeroIdeal → ℂ) (ha : ∀ x : F.retained, ‖a x.val‖ ≤ ‖F.coeff (F.parent x)‖) :
      ∃ z : NonzeroIdeal → ℂ,
        (∀ x ∈ F.retained, IsGood S x.val ∧ CoeffSpec.Squarefree x ∧
          Spec.q x / SexticBlockSizes.Spec.linearScale k d ∈ Spec.normWindow.core) ∧
        (∀ x ∈ F.retained, ‖a x‖ ≤ ‖z x‖) ∧
        Spec.mass t F.retained z ≤ coefficientMassValue F.family F.coeff g.val d.val y.val t.val := by
    let z (x : NonzeroIdeal) := if hx : x ∈ F.retained then F.coeff (F.parent ⟨x, hx⟩) else 0
    refine ⟨z, ?_, ?_, ?_⟩
    · intro x hx
      let p := F.parent ⟨x, hx⟩
      have hp := F.inBlock p.val p.property
      obtain ⟨hd, _, hl⟩ := F.parts ⟨x, hx⟩
      exact linear_column hp.1 hp.2 hd.symm hl.symm
    · intro x hx
      simpa [z, hx] using ha ⟨x, hx⟩
    · have hfinite := (SexticSieveDefs.columns_finite S B).subset fun b hb => (F.inBlock b hb).1
      apply mass_comparison F.family hfinite F.retained F.parent F.coeff z g.val d.val y.val t
      intro x
      exact ⟨(F.parts x).1, (F.parts x).2.1, (F.parts x).2.2, by simp [z, x.property]⟩
  obtain ⟨z₁, hL, ha₁, hM₁⟩ := hside d₁ y₁ L a ha
  obtain ⟨z₂, hR, ha₂, hM₂⟩ := hside d₂ y₂ R b hb
  apply le_trans (hcost A B U Z X₁ X₂ hA hB hU hZ hX₁ hXB₁ hX₂ hXB₂ hZX₁ hZX₂
    c₀ e t hUσ hσZ L.retained R.retained L.retained R.retained
    (Finset.Subset.rfl) (Finset.Subset.rfl) hL hR a b z₁ z₂ w ha₁ ha₂ hw)
  have hL₁ : 0 ≤ dualBoundValue β Z X₁ := dual_nonnegative hZ.le (zero_le_one.trans hX₁)
  have hL₂ : 0 ≤ dualBoundValue β Z X₂ := dual_nonnegative hZ.le (zero_le_one.trans hX₂)
  gcongr

end

end OrdinaryV89.SexticDualCost
