import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnDerivatives
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ColumnKernels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace ComplexShiftLimits.Companion.ColumnDerivatives

open LocalUniformity.Eisenstein Set Filter
open SeparationSpec (Joint)
open scoped ContDiff Topology
noncomputable section

private theorem profile_zero_above {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {C : ℝ}
    (h : FirstPoissonSpec.BandlimitedMajorant Φ f C) {x : ℝ} (hx : C < x) :
    RadialSpec.profile (fourier f) x = 0 := by
  by_contra hn
  exact hx.not_ge (h.2.2.2.2.2
    ⟨h.1.le.trans hx.le, subset_tsupport _ hn⟩).2

/-- The weighted profile derivatives are bounded up to the bandwidth and
vanish beyond it. -/
theorem weightedProfile : ColumnDerivativesSpec.weightedProfileStatement := by
  intro Φ f C h a
  let H := RadialSpec.profile (fourier f)
  obtain ⟨_, _, _, hH⟩ := Radial.transform (fun x => (Φ x : ℂ)) f h.2.2.2.2.1
  have hc : ContinuousOn (fun x => x ^ a * ‖iteratedDerivWithin a H (Ici 0) x‖)
      (Ici 0) :=
    (continuous_id.pow a).continuousOn.mul
      (hH.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Ici 0)).norm
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hc.mono Icc_subset_Ici_self)
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro x hx
  by_cases hxc : x ≤ C
  · have he : iteratedDerivWithin a H (Ici 0) x = iteratedDeriv a H x := by
      unfold iteratedDerivWithin iteratedDeriv
      rw [← iteratedFDerivWithin_univ]
      rw [iteratedFDerivWithin_congr_set (f := H)
        (Filter.eventuallyEqSet_univ.mpr (Ici_mem_nhds hx)) a]
    rw [← he]
    exact (hB (mem_image_of_mem _ (show x ∈ Icc 0 C from ⟨hx.le, hxc⟩))).trans (le_max_right ..)
  · have he : H =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge hxc)] with y hy
      exact profile_zero_above h hy
    rw [he.iteratedDeriv_eq, iteratedDeriv_fun_const_zero, norm_zero, mul_zero]
    exact (zero_le_one' ℝ).trans (le_max_left ..)

private abbrev Plane := Joint ℝ ℝ

private def box (l u : ℝ) : Set Plane :=
  WithLp.ofLp ⁻¹' (Icc l u ×ˢ Icc l u)

private def positiveQuadrant : Set Plane := {z | 0 < z.fst ∧ 0 < z.snd}

private abbrev fstL : Plane →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
private abbrev sndL : Plane →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ

private theorem quadrant_open : IsOpen positiveQuadrant :=
  (isOpen_lt continuous_const fstL.continuous).inter
    (isOpen_lt continuous_const sndL.continuous)

private theorem box_compact (l u : ℝ) : IsCompact (box l u) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

private theorem box_positive {l u : ℝ} (hl : 0 < l) :
    box l u ⊆ positiveQuadrant :=
  fun _ hz => ⟨hl.trans_le hz.1.1, hl.trans_le hz.2.1⟩

private def reciprocalRoot (z : Plane) : ℂ :=
  ((Real.sqrt (z.fst * z.snd))⁻¹ : ℝ)

private theorem smooth_reciprocalRoot : ContDiffOn ℝ ∞ reciprocalRoot positiveQuadrant := by
  apply Complex.ofRealCLM.contDiff.comp_contDiffOn
  have hm := (fstL.contDiff (n := ∞)).mul (sndL.contDiff (n := ∞))
  exact (hm.contDiffOn.sqrt fun _ hz => (mul_pos hz.1 hz.2).ne').inv
    fun _ hz => (Real.sqrt_pos.2 (mul_pos hz.1 hz.2)).ne'

private theorem compactBounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s P : Set E} {g : E → F}
    (hs : IsOpen s) (hP : IsCompact P) (hPs : P ⊆ s) (hg : ContDiffOn ℝ ∞ g s)
    (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ HasCjBound n P g B := by
  classical
  have hb (k : ℕ) : ∃ B : ℝ, ∀ z ∈ P, ‖iteratedFDeriv ℝ k g z‖ ≤ B := by
    obtain ⟨B, hB⟩ := hP.bddAbove_image
      ((hg.continuousOn_iteratedFDerivWithin (m := k) (by simp) hs.uniqueDiffOn).norm.mono hPs)
    exact ⟨B, fun z hz => by
      rw [← iteratedFDerivWithin_of_isOpen _ hs (hPs hz)]
      exact hB (mem_image_of_mem _ hz)⟩
  choose b hb using hb
  let B := 1 + ∑ k ∈ Finset.range (n + 1), max 0 (b k)
  have hB : 1 ≤ B :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => le_max_left ..)
  refine ⟨B, hB, fun z hz => ⟨((hg z (hPs hz)).contDiffAt (hs.mem_nhds (hPs hz))).of_le
    (by simp), ?_⟩⟩
  intro k hk
  exact (hb k z hz).trans ((le_max_right ..).trans
    ((Finset.single_le_sum (fun i _ => le_max_left 0 (b i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        (by dsimp [B]; linarith)))

private theorem bound_of_eventuallyEq {g h : Plane → ℂ} {s : Set Plane} {B : ℝ} {n : ℕ}
    (hg : HasCjBound n s g B) (he : ∀ z ∈ s, g =ᶠ[𝓝 z] h) :
    HasCjBound n s h B := by
  intro z hz
  exact ⟨(hg z hz).1.congr_of_eventuallyEq (he z hz).symm, fun k hk =>
    ((he z hz).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds ▸ (hg z hz).2 k hk⟩

private theorem zeroBound (s : Set Plane) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    HasCjBound n s (fun _ => (0 : ℂ)) B := by
  intro z _
  refine ⟨contDiffAt_const, fun k hk => ?_⟩
  cases k <;> simp [hB]

/-- For a bounded row parameter, differentiate the Schwartz transform composed
with the reciprocal square root. Beyond the box-dependent cutoff, the
profile is locally zero at every point of the box. -/
private theorem profile_on_box {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {C : ℝ}
    (h : FirstPoissonSpec.BandlimitedMajorant Φ f C) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ A : ℝ, 0 ≤ A →
      HasCjBound n (box l u)
        (fun z => RadialSpec.profile (fourier f) (A / (z.fst * z.snd))) B := by
  obtain ⟨g, hg, _, _⟩ := Radial.transform (fun x => (Φ x : ℂ)) f h.2.2.2.2.1
  obtain ⟨R, hR, hRb⟩ := compactBounds quadrant_open (box_compact l u) (box_positive hl)
    smooth_reciprocalRoot n
  let T := C * u ^ 2
  let S := 1 + ∑ k ∈ Finset.range (n + 1), (SchwartzMap.seminorm ℝ 0 k) g
  have hS : 0 < S := lt_add_of_pos_of_le zero_lt_one
    (Finset.sum_nonneg fun k _ => apply_nonneg _ _)
  have hSb (k : ℕ) (hk : k ≤ n) (x : ℂ) : ‖iteratedFDeriv ℝ k g x‖ ≤ S := by
    refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g k x).trans ?_
    exact (Finset.single_le_sum (fun i _ => apply_nonneg (SchwartzMap.seminorm ℝ 0 i) g)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (by dsimp [S]; linarith)
  let D := max 1 (Real.sqrt T * R)
  have hD : 1 ≤ D := le_max_left ..
  let Q := (n.factorial : ℝ) * S * D ^ n
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q, hQ, fun A hA => ?_⟩
  by_cases hAT : A ≤ T
  · let s : Plane → ℂ := fun z => Real.sqrt A • reciprocalRoot z
    have hs : ContDiffOn ℝ ∞ s positiveQuadrant := smooth_reciprocalRoot.const_smul _
    have hb : HasCjBound n (box l u) (g ∘ s) Q := by
      intro z hz
      have hzV := box_positive hl hz
      refine ⟨(((g.smooth ⊤).comp_contDiffOn hs z hzV).contDiffAt
        (quadrant_open.mem_nhds hzV)).of_le (by simp), ?_⟩
      intro k hk
      have hderiv (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
          ‖iteratedFDerivWithin ℝ i s positiveQuadrant z‖ ≤ D ^ i := by
        rw [iteratedFDerivWithin_of_isOpen _ quadrant_open hzV]
        have hr : ContDiffAt ℝ i reciprocalRoot z :=
          ((smooth_reciprocalRoot z hzV).contDiffAt (quadrant_open.mem_nhds hzV)).of_le (by simp)
        change ‖iteratedFDeriv ℝ i (Real.sqrt A • reciprocalRoot) z‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply hr, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc
          _ ≤ Real.sqrt T * R := mul_le_mul (Real.sqrt_le_sqrt hAT)
            ((hRb z hz).2 i (hik.trans hk)) (norm_nonneg _) (Real.sqrt_nonneg _)
          _ ≤ D := le_max_right ..
          _ ≤ D ^ i := by simpa using pow_le_pow_right₀ hD hi
      have hh := norm_iteratedFDerivWithin_comp_le (g.smooth ⊤).contDiffOn hs
        (by simp : (k : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ quadrant_open.uniqueDiffOn
        (mapsTo_univ _ _) hzV
        (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hSb i (hi.trans hk) (s z))
        hderiv
      rw [iteratedFDerivWithin_of_isOpen _ quadrant_open hzV] at hh
      refine hh.trans ?_
      dsimp [Q]
      gcongr
    refine bound_of_eventuallyEq hb fun z hz => ?_
    filter_upwards [quadrant_open.mem_nhds (box_positive hl hz)] with y hy
    rw [Function.comp_apply, hg, RadialSpec.profile, Real.sqrt_div hA]
    congr 1
    simp [s, reciprocalRoot, div_eq_mul_inv, Complex.real_smul]
  · refine bound_of_eventuallyEq (zeroBound _ _ hQ.le) fun z hz => ?_
    have hprod : z.fst * z.snd ≤ u ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hz.1.2 hz.2.2 ((box_positive hl hz).2.le) hu.le
    have hlt : C * (z.fst * z.snd) < A :=
      (mul_le_mul_of_nonneg_left hprod h.1.le).trans_lt (lt_of_not_ge hAT)
    have hopen : IsOpen {y : Plane | C * (y.fst * y.snd) < A} :=
      isOpen_lt (continuous_const.mul (fstL.continuous.mul sndL.continuous)) continuous_const
    filter_upwards [quadrant_open.mem_nhds (box_positive hl hz), hopen.mem_nhds hlt] with y hy hy'
    exact (profile_zero_above h ((lt_div_iff₀ (mul_pos hy.1 hy.2)).2 hy')).symm

private theorem bound_mono {g : Plane → ℂ} {s : Set Plane} {n : ℕ} {B B' : ℝ}
    (h : HasCjBound n s g B) (hBB : B ≤ B') : HasCjBound n s g B' :=
  fun z hz => ⟨(h z hz).1, fun k hk => ((h z hz).2 k hk).trans hBB⟩

theorem profileBounds : ColumnDerivativesSpec.profileBoundsStatement := by
  intro I Φ f C h n
  have hv := I.lower_pos.trans_le I.lower_le_upper
  obtain ⟨B, hB, hb⟩ := profile_on_box h (div_pos I.lower_pos (by norm_num : (0 : ℝ) < 16))
    (show 0 < 4 * I.upper by positivity) n
  refine ⟨B, hB, fun A hA => ⟨?_, ?_⟩⟩
  · intro z hz
    have hsub (x : ℝ) (hx : x ∈ Icc (I.lower / 2) (2 * I.upper)) :
        x ∈ Icc (I.lower / 16) (4 * I.upper) := ⟨by linarith [I.lower_pos, hx.1],
          by linarith [hx.2]⟩
    exact hb A hA z ⟨hsub _ hz.1, hsub _ hz.2⟩
  · intro scale _
    have he : (fun w : Plane => RadialSpec.profile (fourier f)
        ((A / scale ^ 2) / (w.fst * w.snd))) =
        (fun w => RadialSpec.profile (fourier f) (A / (scale ^ 2 * w.fst * w.snd))) := by
      funext w
      rw [div_div, mul_assoc]
    rw [← he]
    exact hb _ (div_nonneg hA (sq_nonneg _))

private theorem mulBounds {n : ℕ} {P : Set Plane} {g h : Plane → ℂ} {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hg : HasCjBound n P g B) (hh : HasCjBound n P h C) :
    HasCjBound n P (fun z => g z * h z) ((2 : ℝ) ^ n * B * C) := by
  intro z hz
  obtain ⟨hg₀, hgb⟩ := hg z hz
  obtain ⟨hh₀, hhb⟩ := hh z hz
  refine ⟨hg₀.mul hh₀, fun k hk => ?_⟩
  obtain ⟨s, hs, hgs⟩ := hg₀.contDiffOn le_rfl (by simp)
  obtain ⟨t, ht, hht⟩ := hh₀.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvst, hv, hzv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have hm := norm_iteratedFDerivWithin_mul_le
    (hgs.mono (hvst.trans inter_subset_left)) (hht.mono (hvst.trans inter_subset_right))
    hv.uniqueDiffOn hzv (n := k) (by exact_mod_cast hk)
  simp only [iteratedFDerivWithin_of_isOpen _ hv hzv] at hm
  refine hm.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * C := by
      gcongr with i hi
      · exact hgb i (by have := Finset.mem_range.mp hi; omega)
      · exact hhb (k - i) (by omega)
    _ = (2 : ℝ) ^ k * B * C := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_num
    _ ≤ _ := by gcongr; norm_num

private theorem compLinearBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {g : F → ℂ} {B D : ℝ} (hB : 0 ≤ B)
    (hg : HasCjBound n univ g B) (L : Plane →L[ℝ] F) (hD : 1 ≤ D) (hL : ‖L‖ ≤ D) :
    HasCjBound n univ (g ∘ L) (B * D ^ n) := by
  have hs : ContDiff ℝ n g :=
    contDiff_iff_contDiffAt.mpr fun x => (hg x (mem_univ _)).1
  intro z _
  refine ⟨(hs.comp L.contDiff).contDiffAt, fun k hk => ?_⟩
  rw [L.iteratedFDeriv_comp_right hs z (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ B * D ^ k := by gcongr; exact (hg _ (mem_univ _)).2 k hk
    _ ≤ _ := by gcongr

private theorem conjBound {n : ℕ} {g : Plane → ℂ} {B : ℝ}
    (hg : HasCjBound n univ g B) : HasCjBound n univ (fun z => star (g z)) B := by
  intro z hz
  refine ⟨Complex.conjCLE.contDiff.contDiffAt.comp z (hg z hz).1, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (Complex.conjLIE.toLinearIsometry ∘ g) z‖ ≤ B
  rw [Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
    (hg z hz).1 (by exact_mod_cast hk)]
  exact (hg z hz).2 k hk

private theorem firstKernelBound {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {C : ℝ}
    (h : FirstPoissonSpec.BandlimitedMajorant Φ f C) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (W : ℝ → ℂ) (B : ℝ),
      Function.support W ⊆ Icc l u → 0 ≤ B → HasCjBound n univ W B →
      HasCjBound n univ (ColumnKernels.firstKernel f W A) (K * B ^ 2) := by
  obtain ⟨R, hR, hRb⟩ := compactBounds quadrant_open (box_compact l u) (box_positive hl)
    smooth_reciprocalRoot n
  obtain ⟨S, hS, hSb⟩ := profile_on_box h hl hu n
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let K := (2 : ℝ) ^ n * 2 ^ n * (2 ^ n * R * S)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun A hA W B hsupport hB hW => ?_⟩
  have hfst : ‖fstL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z => by
      change ‖z.fst‖ ≤ 1 * ‖z‖
      simpa only [one_mul] using WithLp.norm_fst_le ℝ z
  have hsnd : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z => by
      change ‖z.snd‖ ≤ 1 * ‖z‖
      simpa only [one_mul] using WithLp.norm_snd_le ℝ z
  have hleft : HasCjBound n univ (fun z : Plane => W z.fst) B := by
    change HasCjBound n univ (W ∘ fstL) B
    simpa only [one_pow, mul_one] using compLinearBound hB hW fstL le_rfl hfst
  have hright : HasCjBound n univ (fun z : Plane => star (W z.snd)) B := by
    apply conjBound
    change HasCjBound n univ (W ∘ sndL) B
    simpa only [one_pow, mul_one] using compLinearBound hB hW sndL le_rfl hsnd
  let P := box l u
  let H : Plane → ℂ := fun z => RadialSpec.profile (fourier f) (A / (z.fst * z.snd))
  have hWprod := mulBounds hB hB (P := P)
    (fun z _ => hleft z (mem_univ _)) (fun z _ => hright z (mem_univ _))
  have hRprod := mulBounds hRp.le hS.le hRb (hSb A hA)
  have hprod := mulBounds (by positivity : 0 ≤ (2 : ℝ) ^ n * B * B)
    (by positivity : 0 ≤ (2 : ℝ) ^ n * R * S) hWprod hRprod
  rw [show (2 : ℝ) ^ n * (2 ^ n * B * B) * (2 ^ n * R * S) = K * B ^ 2 by
    dsimp [K]; ring] at hprod
  have hon : HasCjBound n P (ColumnKernels.firstKernel f W A) (K * B ^ 2) := by
    refine bound_of_eventuallyEq hprod fun z hz => ?_
    filter_upwards [quadrant_open.mem_nhds (box_positive hl hz)] with y hy
    change W y.fst * star (W y.snd) * (reciprocalRoot y * H y) =
      ColumnKernelsSpec.firstKernelValue f W A y
    have hy' : 0 < y.fst ∧ 0 < y.snd := hy
    simp only [ColumnKernelsSpec.firstKernelValue, ite_eq_left hy', reciprocalRoot, H, mul_assoc]
  intro z _
  by_cases hz : z ∈ P
  · exact hon z hz
  · have he : (fun _ : Plane => (0 : ℂ)) =ᶠ[𝓝 z] ColumnKernels.firstKernel f W A := by
      filter_upwards [(box_compact l u).isClosed.isOpen_compl.mem_nhds hz] with y hy
      change 0 = ColumnKernelsSpec.firstKernelValue f W A y
      by_cases hpos : 0 < y.fst ∧ 0 < y.snd
      · rw [ColumnKernelsSpec.firstKernelValue, ite_eq_left hpos]
        by_cases h₁ : y.fst ∈ Icc l u
        · have h₂ : W y.snd = 0 := by
            by_contra hn
            exact hy ⟨h₁, hsupport hn⟩
          simp [h₂]
        · have h₁' : W y.fst = 0 := by
            by_contra hn
            exact h₁ (hsupport hn)
          simp [h₁']
      · simp [ColumnKernelsSpec.firstKernelValue, hpos]
    exact bound_of_eventuallyEq (zeroBound ({z} : Set Plane) n (by positivity))
      (fun y hy => (mem_singleton_iff.mp hy).symm ▸ he) z (mem_singleton z)

private def dilation (scale : ℝ) : Plane →L[ℝ] Plane :=
  scale • ContinuousLinearMap.id ℝ Plane

/-- The two factors of the normalized test combine to the same inverse
square root as in the first kernel, evaluated at the dilated coordinates. -/
private theorem secondKernel_eq_first_comp (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (A scale : ℝ)
    (hs : 0 < scale) :
    ColumnKernels.secondKernel f U A scale = ColumnKernels.firstKernel f U A ∘ dilation scale := by
  funext w
  change ColumnKernelsSpec.secondKernelValue f U A scale w =
    ColumnKernelsSpec.firstKernelValue f U A (scale • w)
  have hw₁ : (scale • w).fst = scale * w.fst := rfl
  have hw₂ : (scale • w).snd = scale * w.snd := rfl
  unfold ColumnKernelsSpec.secondKernelValue ColumnKernelsSpec.firstKernelValue
  rw [hw₁, hw₂]
  by_cases hw : 0 < w.fst ∧ 0 < w.snd
  · rw [ite_eq_left hw, ite_eq_left ⟨mul_pos hs hw.1, mul_pos hs hw.2⟩]
    rw [show scale ^ 2 * w.fst * w.snd =
      (scale * w.fst) * (scale * w.snd) by ring]
    rw [Real.sqrt_mul (mul_pos hs hw.1).le, mul_inv]
    simp only [SecondPoissonSpec.normalizedTest, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  · rw [ite_eq_right hw, ite_eq_right (by simpa only [mul_pos_iff_of_pos_left hs] using hw)]

theorem kernelBounds : ColumnDerivativesSpec.kernelBoundsStatement := by
  intro I Φ f C h n
  have hv := I.lower_pos.trans_le I.lower_le_upper
  obtain ⟨K₁, hK₁, hk₁⟩ := firstKernelBound h I.lower_pos hv n
  obtain ⟨K₂, hK₂, hk₂⟩ := firstKernelBound h (half_pos I.lower_pos)
    (mul_pos (by norm_num : (0 : ℝ) < 2) hv) n
  let K := max K₁ (K₂ * 4 ^ n)
  refine ⟨K, hK₁.trans_le (le_max_left ..), ?_, ?_⟩
  · intro A hA W B _ hWs hB hW
    exact bound_mono (hk₁ A hA W B hWs hB hW)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  · intro A hA scale hs U B _ hUs hB hU
    have hs₀ : 0 < scale := zero_lt_one.trans_le hs.1
    change HasCjBound n univ (ColumnKernels.secondKernel f U A scale) _
    rw [secondKernel_eq_first_comp f U A scale hs₀]
    have hL : ‖dilation scale‖ ≤ 4 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro z
      change ‖scale • z‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hs₀.le]
      gcongr
      exact hs.2.le
    refine bound_mono (compLinearBound (by positivity) (hk₂ A hA U B hUs hB hU)
      (dilation scale) (by norm_num) hL) ?_
    calc
      _ = (K₂ * 4 ^ n) * B ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

end
end ComplexShiftLimits.Companion.ColumnDerivatives
