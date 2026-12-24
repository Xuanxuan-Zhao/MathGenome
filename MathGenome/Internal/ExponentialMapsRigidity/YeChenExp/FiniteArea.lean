import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FiniteArea
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.AreaDefect

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.FiniteArea

private theorem continuous_exp_iterate (c : ℂ) (n : ℕ) : Continuous ((f c)^[n]) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_iterate c n z).continuousAt

theorem positive_iterate_images_cover_ae : positive_iterate_images_cover_ae_type := by
  intro c hc hJ Y hY hmap hinj X hX hXY
  change planeArea (X \ ⋃ n : ℕ, (f c)^[n + 1] '' X) = 0
  let S := ⋃ n : ℕ, (f c)^[n] '' X
  have hS : MeasurableSet S := MeasurableSet.iUnion fun n =>
    hX.image_of_continuousOn_injOn (continuous_exp_iterate c n).continuousOn
      ((hinj.iterate hmap n).mono hXY)
  have hSY : S ⊆ Y := iUnion_subset fun n =>
    image_subset_iff.mpr ((hmap.iterate n).mono_left hXY)
  have himage : f c '' S = ⋃ n : ℕ, (f c)^[n + 1] '' X := by
    dsimp only [S]
    rw [image_iUnion]
    simp_rw [iterate_succ', image_comp]
  have hSS : MapsTo (f c) S S := by
    apply (image_subset_iff (f := f c) (s := S) (t := S)).mp
    rw [himage]
    exact iUnion_subset fun n => subset_iUnion (fun k => (f c)^[k] '' X) (n + 1)
  have hXS : X ⊆ S := by
    simpa only [iterate_zero, image_id] using
      (subset_iUnion (fun n => (f c)^[n] '' X) 0)
  rw [← himage]
  exact measure_mono_null (sdiff_subset_sdiff_left hXS)
    (injective_forward_invariant_diff_null hc hJ S hS hSS (hinj.mono hSY))

private theorem ae_positive_forward_return {c : ℂ} (hc : c ≠ 0) (hJ : J c = univ)
    {Y X : Set ℂ} (hY : MeasurableSet Y) (hmap : MapsTo (f c) Y Y) (hinj : InjOn (f c) Y)
    (hX : MeasurableSet X) (hXY : X ⊆ Y) :
    ∀ᵐ x ∂planeArea, x ∈ X → ∃ n : ℕ, 0 < n ∧ (f c)^[n] x ∈ X := by
  let B := X \ ⋃ n : ℕ, (f c)^[n + 1] ⁻¹' X
  have hB : MeasurableSet B := hX.diff (MeasurableSet.iUnion fun n =>
    (continuous_exp_iterate c (n + 1)).measurable hX)
  have hsub : B ⊆ B \ ⋃ n : ℕ, (f c)^[n + 1] '' B := by
    refine fun x hx => ⟨hx, ?_⟩
    intro hx'
    obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx'
    exact hy.2 (mem_iUnion.mpr ⟨n, hx.1⟩)
  have hnull : planeArea B = 0 :=
    measure_mono_null hsub
      (positive_iterate_images_cover_ae hc hJ Y hY hmap hinj B hB (sdiff_subset.trans hXY))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hxX
  have hx' : x ∈ ⋃ n : ℕ, (f c)^[n + 1] ⁻¹' X :=
    by_contra fun hm => hx ⟨hxX, hm⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
  exact ⟨n + 1, Nat.succ_pos n, hn⟩

private theorem arbitrarily_late_returns {α : Type*} {g : α → α} {x : α}
    {p : α → ℂ} (hp : Injective p)
    (h : ∀ V ∈ 𝓝 (p x), ∃ n : ℕ, 0 < n ∧ p (g^[n] x) ∈ V) :
    ∀ V ∈ 𝓝 (p x), ∀ N : ℕ, ∃ n : ℕ, N < n ∧ p (g^[n] x) ∈ V := by
  intro V hV N
  by_cases hper : ∃ n : ℕ, 0 < n ∧ g^[n] x = x
  · obtain ⟨n, hn, hfix⟩ := hper
    refine ⟨n * (N + 1), ?_, ?_⟩
    · exact (Nat.lt_succ_self N).trans_le (Nat.le_mul_of_pos_left _ hn)
    · rw [iterate_mul, iterate_fixed hfix]
      exact mem_of_mem_nhds hV
  · have hav : ∀ᶠ y in 𝓝 (p x), ∀ n ∈ Finset.Icc 1 N, y ≠ p (g^[n] x) := by
      apply (eventually_all_finset _).mpr
      intro n hn
      exact eventually_ne_nhds fun he => hper
        ⟨n, (Finset.mem_Icc.mp hn).1, (hp he).symm⟩
    have hV' : ∀ᶠ y in 𝓝 (p x), y ∈ V := hV
    obtain ⟨n, hn, hnV, hnav⟩ := h _ (hV'.and hav)
    refine ⟨n, lt_of_not_ge fun hle => ?_, hnV⟩
    exact hnav n (Finset.mem_Icc.mpr ⟨hn, hle⟩) rfl

theorem ae_forward_recurrent : ae_forward_recurrent_type := by
  intro c hc hJ Y hY hmap hinj
  change ∀ᵐ x ∂planeArea.restrict Y,
    ∀ V ∈ 𝓝 x, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (f c)^[n] x ∈ V
  have hb : ∀ U ∈ countableBasis ℂ, ∀ᵐ x ∂planeArea.restrict Y,
      x ∈ U → ∃ n : ℕ, 0 < n ∧ (f c)^[n] x ∈ U := by
    intro U hU
    have hr := ae_positive_forward_return hc hJ hY hmap hinj
      (hY.inter (isOpen_of_mem_countableBasis hU).measurableSet) inter_subset_left
    filter_upwards [ae_restrict_mem hY, ae_restrict_of_ae hr] with x hx hxret hxU
    obtain ⟨n, hn, hnX⟩ := hxret ⟨hx, hxU⟩
    exact ⟨n, hn, hnX.2⟩
  filter_upwards [(ae_ball_iff (countable_countableBasis ℂ)).mpr hb] with x hx
  apply arbitrarily_late_returns (p := id) injective_id
  intro V hV
  obtain ⟨U, hU, hxU, hUV⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp hV
  obtain ⟨n, hn, hnU⟩ := hx U hU hxU
  exact ⟨n, hn, hUV hnU⟩

theorem ae_backward_recurrent : ae_backward_recurrent_type := by
  intro c hc hJ Y hY hbij
  let e := hbij.equiv (f c)
  have hcoe : Semiconj (Subtype.val : Y → ℂ) (e : Y → Y) (f c) := fun _ => rfl
  have hinv : LeftInverse (e.symm : Y → Y) (e : Y → Y) := e.symm_apply_apply
  have hb : ∀ U ∈ countableBasis ℂ, ∀ᵐ x ∂planeArea.restrict Y,
      x ∈ Y ∩ U → x ∈ ⋃ n : ℕ, (f c)^[n + 1] '' (Y ∩ U) := by
    intro U hU
    have hnull := positive_iterate_images_cover_ae hc hJ Y hY hbij.1 hbij.2.1
      (Y ∩ U) (hY.inter (isOpen_of_mem_countableBasis hU).measurableSet) inter_subset_left
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull)]
      with x hx hxU
    exact by_contra fun hm => hx ⟨hxU, hm⟩
  filter_upwards [(ae_ball_iff (countable_countableBasis ℂ)).mpr hb] with x hx
  intro hxY
  apply arbitrarily_late_returns (g := (e.symm : Y → Y)) (x := ⟨x, hxY⟩)
    Subtype.val_injective
  intro V hV
  obtain ⟨U, hU, hxU, hUV⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp hV
  obtain ⟨n, y, hy, hyx⟩ := mem_iUnion.mp (hx U hU ⟨hxY, hxU⟩)
  have heq : (e : Y → Y)^[n + 1] ⟨y, hy.1⟩ = ⟨x, hxY⟩ :=
    Subtype.val_injective ((hcoe.iterate_right (n + 1) ⟨y, hy.1⟩).trans hyx)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  rw [← heq, hinv.iterate (n + 1) ⟨y, hy.1⟩]
  exact hUV hy.2

theorem nonperiodic_return_times_escape : nonperiodic_return_times_escape_type := by
  intro c x hnon N
  change ∃ V ∈ 𝓝 x, ∀ n : ℕ, 0 < n → n ≤ N →
    (f c)^[n] x ∉ V ∧ ∀ y ∈ V, (f c)^[n] y ≠ x
  let V := {y | ∀ n ∈ Finset.Icc 1 N, y ≠ (f c)^[n] x ∧ (f c)^[n] y ≠ x}
  have hV : V ∈ 𝓝 x := by
    apply (eventually_all_finset _).mpr
    intro n hn
    have hne := hnon n (Finset.mem_Icc.mp hn).1
    exact (eventually_ne_nhds hne.symm).and
      ((continuous_exp_iterate c n).continuousAt.eventually_ne hne)
  refine ⟨V, hV, fun n hn hle => ⟨?_, ?_⟩⟩
  · intro hr
    exact (hr n (Finset.mem_Icc.mpr ⟨hn, hle⟩)).1 rfl
  · exact fun y hy => (hy n (Finset.mem_Icc.mpr ⟨hn, hle⟩)).2

end YeChenExp
