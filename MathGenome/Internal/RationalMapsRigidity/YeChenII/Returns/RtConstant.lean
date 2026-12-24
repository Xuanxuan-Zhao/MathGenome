import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtConstant
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Carry
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Uniqueness

open Set Filter
open scoped Topology NNReal

namespace YeChenII

open DiskSpec (sphereFinite)

abbrev graphStrip := RtConstantSpec.graphStrip

private theorem graphStrip_mem {X : ℝ → ℝ} {w : ℝ} {z : ℂ} :
    z ∈ graphStrip X w ↔ |z.re - X z.im| < w := Iff.rfl

private theorem graphStrip_open {X : ℝ → ℝ} (hX : Continuous X) (w : ℝ) :
    IsOpen (graphStrip X w) :=
  isOpen_lt (Complex.continuous_re.sub (hX.comp Complex.continuous_im)).abs continuous_const

private theorem graphStrip_preconnected {X : ℝ → ℝ} (hX : Continuous X) (w : ℝ) :
    IsPreconnected (graphStrip X w) := by
  let S := (Complex.reLm : ℂ → ℝ) ⁻¹' Ioo (-w) w
  let H : ℂ → ℂ := fun z => z + (X z.im : ℂ)
  have hS : Convex ℝ S := (convex_Ioo (-w) w).linear_preimage Complex.reLm
  have hH : Continuous H :=
    continuous_id.add (Complex.continuous_ofReal.comp (hX.comp Complex.continuous_im))
  have himage : H '' S = graphStrip X w := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      change u.re ∈ Ioo (-w) w at hu
      simpa [H, graphStrip_mem, Complex.add_re, Complex.add_im, abs_lt] using hu
    · intro hz
      refine ⟨z - (X z.im : ℂ), ?_, ?_⟩
      · change (z - (X z.im : ℂ)).re ∈ Ioo (-w) w
        simpa [graphStrip_mem, Complex.sub_re, abs_lt] using hz
      · simp [H, Complex.sub_im]
  rw [← himage]
  exact hS.isPreconnected.image H hH.continuousOn

private theorem center_growth {C : ℤ → ℝ}
    (hC : ∀ j, (9 / 10 : ℝ) < C (j + 1) - C j) {i j : ℤ} (hij : i ≤ j) :
    (9 / 10 : ℝ) * ((j : ℝ) - i) ≤ C j - C i := by
  have hmono : Monotone (fun j : ℤ => C j - (9 / 10 : ℝ) * j) := by
    apply monotone_int_of_le_succ
    intro n
    push_cast
    linarith [hC n]
  linarith [hmono hij]

private theorem centers_cover {C : ℤ → ℝ}
    (hC : ∀ j, |C (j + 1) - C j - 1| < (1 / 10 : ℝ)) (x : ℝ) :
    ∃ j, |x - C j| < (3 / 4 : ℝ) := by
  have hlower : ∀ j, (9 / 10 : ℝ) < C (j + 1) - C j := by
    intro j
    linarith [(abs_lt.mp (hC j)).1]
  have hub : ∃ b : ℤ, ∀ j : ℤ, C j ≤ x → j ≤ b := by
    obtain ⟨b, hb⟩ := exists_int_gt (max 0 ((x - C 0) * (10 / 9)))
    have hb₀ : (0 : ℝ) < b := (le_max_left _ _).trans_lt hb
    refine ⟨b, fun j hj => le_of_not_gt fun hbj => ?_⟩
    have hj₀ : 0 ≤ j := by
      have hb' : (0 : ℤ) < b := by exact_mod_cast hb₀
      omega
    have hbj' : (b : ℝ) < j := by exact_mod_cast hbj
    have h := center_growth hlower hj₀
    have hb₁ := (le_max_right 0 _).trans_lt hb
    simp only [Int.cast_zero, sub_zero] at h
    linarith
  have hne : ∃ j : ℤ, C j ≤ x := by
    obtain ⟨a, ha⟩ := exists_int_lt (min 0 ((x - C 0) * (10 / 9)))
    have ha₀ : (a : ℝ) < 0 := ha.trans_le (min_le_left _ _)
    have ha' : a ≤ (0 : ℤ) := by exact_mod_cast ha₀.le
    refine ⟨a, ?_⟩
    have h := center_growth hlower ha'
    have ha₁ := ha.trans_le (min_le_right 0 _)
    simp only [Int.cast_zero, zero_sub] at h
    linarith
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd hub hne
  have hj' : x < C (j + 1) := by
    apply lt_of_not_ge
    intro h
    have := hmax (j + 1) h
    omega
  by_cases hx : x - C j < (3 / 4 : ℝ)
  · exact ⟨j, abs_lt.mpr ⟨by linarith, hx⟩⟩
  · refine ⟨j + 1, abs_lt.mpr ⟨?_, by linarith⟩⟩
    linarith [(abs_lt.mp (hC j)).2]

private theorem centers_neighbors {C : ℤ → ℝ}
    (hC : ∀ j, |C (j + 1) - C j - 1| < (1 / 10 : ℝ))
    {x : ℝ} {i j : ℤ} (hij : i < j)
    (hi : |x - C i| < (3 / 4 : ℝ)) (hj : |x - C j| < (3 / 4 : ℝ)) :
    j = i + 1 := by
  have hlower : ∀ n, (9 / 10 : ℝ) < C (n + 1) - C n := by
    intro n
    linarith [(abs_lt.mp (hC n)).1]
  by_contra h
  have hij₂ : i + 2 ≤ j := by omega
  have hij₂' : (i : ℝ) + 2 ≤ j := by exact_mod_cast hij₂
  have hg := center_growth hlower hij.le
  linarith [(abs_lt.mp hi).2, (abs_lt.mp hj).1]

private theorem graph_lipschitz {X : ℝ → ℝ} (hX : LipschitzWith (1 / 10 : ℝ≥0) X)
    (u v : ℝ) : |X u - X v| ≤ (1 / 10 : ℝ) * |u - v| := by
  simpa [Real.dist_eq] using hX.dist_le_mul u v

private theorem graph_shift {X : ℝ → ℝ} (hX : LipschitzWith (1 / 10 : ℝ≥0) X)
    {A u : ℂ} (hA : ‖A‖ < 1 / 50) (hu : u ∈ graphStrip X (3 / 4)) :
    u - A ∈ graphStrip X (3 / 2) := by
  rw [graphStrip_mem, Complex.sub_re, Complex.sub_im]
  have hX' := graph_lipschitz hX u.im (u.im - A.im)
  rw [sub_sub_cancel] at hX'
  have hre := Complex.abs_re_le_norm A
  have him := Complex.abs_im_le_norm A
  have heq : u.re - A.re - X (u.im - A.im) =
      (u.re - X u.im) + ((X u.im - X (u.im - A.im)) - A.re) := by ring
  rw [heq]
  have ht := abs_add_le (u.re - X u.im) ((X u.im - X (u.im - A.im)) - A.re)
  have ht' := abs_sub (X u.im - X (u.im - A.im)) A.re
  have hu' := graphStrip_mem.mp hu
  linarith

set_option maxHeartbeats 500000 in
theorem constantDisplacementReturn : RtConstantSpec.constantDisplacementReturn_type := by
  classical
  intro f h k hk K hK hprefix X hX A τ hA hτ V hV hVK hreturns
  let a (j : ℤ) : ℕ := (RtTwoSpec.carryRemainder h k j).toNat
  let t (j : ℤ) : ℂ := (j : ℂ) - (RtTwoSpec.carryQuotient h k j : ℂ) * A
  let D (j : ℤ) : Set ℂ := {w | w - t j ∈ graphStrip X (3 / 4)}
  let C (y : ℝ) (j : ℤ) : ℝ := (t j).re + X (y - (t j).im)
  have hsmall : ‖A‖ < 1 / 50 := hA.trans_lt hτ
  have ha_eq (j : ℤ) : (a j : ℤ) = RtTwoSpec.carryRemainder h k j :=
    Int.toNat_of_nonneg (carryRemainder_bounds h k hk j).1
  have ha_lt (j : ℤ) : a j < h := by
    exact_mod_cast (ha_eq j).trans_lt (carryRemainder_bounds h k hk j).2
  have ht_step (j : ℤ) : t (j + 1) - t j =
      1 - (RtTwoSpec.carryIncrement h k j : ℂ) * A := by
    unfold t RtTwoSpec.carryIncrement
    push_cast
    ring
  have hD (j : ℤ) (w : ℂ) : w ∈ D j ↔ |w.re - C w.im j| < (3 / 4 : ℝ) := by
    change |(w - t j).re - X (w - t j).im| < _ ↔ _
    simp only [Complex.sub_re, Complex.sub_im, C, sub_sub]
  have hC (y : ℝ) (j : ℤ) : |C y (j + 1) - C y j - 1| < (1 / 10 : ℝ) := by
    have hre := congrArg Complex.re (ht_step j)
    have him := congrArg Complex.im (ht_step j)
    have hL := graph_lipschitz hX (y - (t (j + 1)).im) (y - (t j).im)
    have hid : y - (t (j + 1)).im - (y - (t j).im) =
        -((t (j + 1)).im - (t j).im) := by ring
    rw [hid, abs_neg] at hL
    change |(t (j + 1)).re + X (y - (t (j + 1)).im) -
      ((t j).re + X (y - (t j).im)) - 1| < _
    rw [show (t (j + 1)).re + X (y - (t (j + 1)).im) -
        ((t j).re + X (y - (t j).im)) - 1 =
        ((t (j + 1)).re - (t j).re - 1) +
        (X (y - (t (j + 1)).im) - X (y - (t j).im)) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rcases carryIncrement_cases h k hk j with hb | hb
    · simp only [hb, Int.cast_zero, zero_mul, sub_zero, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im] at hre him
      rw [him, abs_zero, mul_zero] at hL
      rw [hre, sub_self, abs_zero, zero_add]
      linarith
    · simp only [hb, Int.cast_one, one_mul, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, zero_sub] at hre him
      rw [him, abs_neg] at hL
      rw [hre, sub_right_comm, sub_self, zero_sub, abs_neg]
      linarith [Complex.abs_re_le_norm A, Complex.abs_im_le_norm A]
  have hcover (w : ℂ) : ∃ j, w ∈ D j := by
    obtain ⟨j, hj⟩ := centers_cover (hC w.im) w.re
    exact ⟨j, (hD j w).2 hj⟩
  have hsub {z : ℂ} (hz : z ∈ graphStrip X (3 / 4)) : z ∈ graphStrip X 3 := by
    exact graphStrip_mem.mpr (lt_trans (graphStrip_mem.mp hz) (by norm_num))
  choose U g hKU hg hfinite using hprefix
  let piece (j : ℤ) (w : ℂ) := g (a j) (ha_lt j) (V (w - t j))
  have hfin (j : ℤ) (w : ℂ) (hw : w ∈ D j) :
      sphereFinite (piece j w) = (f.map.val^[a j]) (sphereFinite (V (w - t j))) :=
    (hfinite _ _ _ (hKU _ _ (hVK (hsub hw)))).symm
  have hadj (j : ℤ) (w : ℂ) (hj : w ∈ D j) (hj' : w ∈ D (j + 1)) :
      piece j w = piece (j + 1) w := by
    apply D12Complex.sphereFinite_injective
    change sphereFinite (piece j w) = sphereFinite (piece (j + 1) w)
    rw [hfin j w hj, hfin (j + 1) w hj']
    let u := w - t (j + 1)
    change (f.map.val^[a j]) (sphereFinite (V (w - t j))) =
      (f.map.val^[a (j + 1)]) (sphereFinite (V u))
    have hu : u ∈ graphStrip X (3 / 4) := hj'
    have ht' := ht_step j
    have ha' := carry_step h k hk j
    rw [← ha_eq j, ← ha_eq (j + 1)] at ha'
    rcases carryIncrement_cases h k hk j with hb | hb
    · have hz : w - t j = u + 1 := by
        simp only [hb, Int.cast_zero, zero_mul, sub_zero] at ht'
        dsimp [u]
        linear_combination ht'
      have hu' : u ∈ graphStrip X (3 / 2) :=
        graphStrip_mem.mpr (lt_trans (graphStrip_mem.mp hu) (by norm_num))
      have hexp : a j + k = a (j + 1) := by
        simp only [hb, zero_mul, add_zero] at ha'
        exact_mod_cast ha'
      rw [hz, ← (hreturns u hu').1, ← Function.iterate_add_apply, hexp]
    · have hz : w - t j = (u - A) + 1 := by
        simp only [hb, Int.cast_one, one_mul] at ht'
        dsimp [u]
        linear_combination ht'
      have hu' := graph_shift hX hsmall hu
      have hexp : a j + k = a (j + 1) + h := by
        simp only [hb, one_mul] at ha'
        exact_mod_cast ha'
      have huA : u - A + A = u := sub_add_cancel u A
      rw [hz, ← (hreturns (u - A) hu').1, ← Function.iterate_add_apply,
        hexp, Function.iterate_add_apply, (hreturns (u - A) hu').2, huA]
  have hagree (i j : ℤ) (w : ℂ) (hi : w ∈ D i) (hj : w ∈ D j) :
      piece i w = piece j w := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h := centers_neighbors (hC w.im) hij ((hD i w).1 hi) ((hD j w).1 hj)
      subst j
      exact hadj i w hi hj
    · rfl
    · have h := centers_neighbors (hC w.im) hji ((hD j w).1 hj) ((hD i w).1 hi)
      subst i
      exact (hadj j w hj hi).symm
  let W (w : ℂ) : ℂ := piece (hcover w).choose w
  have hW (j : ℤ) (w : ℂ) (hw : w ∈ D j) : W w = piece j w :=
    hagree _ _ _ (hcover w).choose_spec hw
  have hWdiff : Differentiable ℂ W := by
    intro w
    obtain ⟨j, hj⟩ := hcover w
    have hop : IsOpen (D j) :=
      (graphStrip_open hX.continuous _).preimage (continuous_id.sub continuous_const)
    have hdiff : DifferentiableAt ℂ (piece j) w := by
      have hg' := (hg (a j) (ha_lt j)).2 _ (hKU _ _ (hVK (hsub hj)))
      have hV' := hV.2 _ (hsub hj)
      exact hg'.comp w (hV'.comp w (differentiableAt_id.sub_const (t j)))
    apply hdiff.congr_of_eventuallyEq
    filter_upwards [hop.mem_nhds hj] with z hz
    exact hW j z hz
  have hWbdd : Bornology.IsBounded (range W) := by
    let P : Fin h → Set ℂ := fun a => g a.val a.isLt '' K
    have hP (a : Fin h) : IsCompact (P a) := by
      apply hK.image_of_continuousOn
      exact fun z hz => ((hg a.val a.isLt).2 z (hKU _ _ hz)).continuousAt.continuousWithinAt
    apply (isCompact_iUnion hP).isBounded.subset
    rintro _ ⟨w, rfl⟩
    obtain ⟨j, hj⟩ := hcover w
    rw [hW j w hj]
    exact mem_iUnion.mpr ⟨⟨a j, ha_lt j⟩, _, hVK (hsub hj), rfl⟩
  obtain ⟨c, hc⟩ := hWdiff.exists_const_forall_eq_of_bounded hWbdd
  have ht0 : t 0 = 0 := by simp [t, RtTwoSpec.carryQuotient]
  have ha0 : a 0 = 0 := by simp [a, RtTwoSpec.carryRemainder, RtTwoSpec.carryQuotient]
  have hVconst : EqOn V (fun _ => c) (graphStrip X (3 / 4)) := by
    intro z hz
    have hz' : z ∈ D 0 := by simpa [D, ht0] using hz
    have hval := hfin 0 z hz'
    rw [← hW 0 z hz', hc, ha0, ht0, sub_zero, Function.iterate_zero_apply] at hval
    exact D12Complex.sphereFinite_injective hval.symm
  refine ⟨c, ?_⟩
  have hVan : AnalyticOnNhd ℂ V (graphStrip X 3) := fun z hz =>
    DifferentiableOn.analyticAt (fun v hv => (hV.2 v hv).differentiableWithinAt) (hV.1.mem_nhds hz)
  have hz₀ : (X 0 : ℂ) ∈ graphStrip X (3 / 4) := by
    rw [graphStrip_mem, Complex.ofReal_re, Complex.ofReal_im, sub_self, abs_zero]
    norm_num
  apply hVan.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (graphStrip_preconnected hX.continuous 3) (hsub hz₀)
  filter_upwards [(graphStrip_open hX.continuous _).mem_nhds hz₀] with z hz
  exact hVconst hz

end YeChenII
