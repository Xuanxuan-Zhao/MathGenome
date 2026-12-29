import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.CriticalPowers
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.Mixed
open CriticalPowers

private lemma powerBranches {k : ℝ} (hk : 1 < k) :
    Types.branches (Ici 0 ×ˢ univ) (field k) := by
  obtain ⟨_,hc,_,_,x,y,hx,hy,hne⟩ := powers k hk
  exact ⟨hc,_,x,y,hx,hy,1,zero_lt_one,fun _ h => h.1,fun t ht => hne t ht.1⟩

theorem separate : Types.separate := by
  intro a C k ha ha' hC hk _
  obtain ⟨hc,hb,hw⟩ := waiting a C ha ha' hC
  obtain ⟨e,he,hz,y,hy,_,hp⟩ := hw 0 le_rfl
  exact ⟨⟨_,⟨hc.continuousOn,_,_,_,hz,hy,e,he,fun _ h => h.2,
    fun t ht => (hp t ht).ne⟩,hb⟩,⟨_,powerBranches hk,(powers k hk).2.2.1⟩⟩

theorem equality : Types.equality := by
  intro a ha ha'
  obtain ⟨hp,hb⟩ := critical a ha ha'
  exact ⟨_,powerBranches hp,fun t ht x y =>
    le_min (hb t ht x y) ((powers _ hp).2.2.1 t ht x y)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z v : ℝ → E} {s b a C k : ℝ}

private lemma growth (ha : 0 < a) (ha' : a < 1) (hC : 0 < C)
    (hs : s < b) (hz : z s = 0) (hv : v s = 0)
    (hc : ContinuousOn z (Icc s b))
    (hd : ∀ t ∈ Ico s b, HasDerivWithinAt z (v t) (Ici t) t)
    (h : ∀ t ∈ Ioo s b, ‖v t‖ ≤ C * ‖z t‖ ^ a) :
    ‖z b‖ ≤ (C * (b-s)) ^ (1 / (1-a)) := by
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.le) hc.norm
  have H : ∀ t ∈ Ico s b, ‖v t‖ ≤ C * ‖z r‖ ^ a := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · rw [← e,hv,norm_zero]
      positivity
    exact (h t ⟨e,ht.2⟩).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hm (show t ∈ Icc s b from ⟨ht.1,ht.2.le⟩)) ha.le) hC.le)
  have L := norm_image_sub_le_of_norm_deriv_right_le_segment hc hd H r hr
  rw [hz,sub_zero] at L
  have ht := sub_pos.mpr hs
  refine le_trans (show ‖z b‖ ≤ ‖z r‖ from hm (right_mem_Icc.mpr hs.le)) ?_
  rcases (norm_nonneg (z r)).eq_or_lt with e | e
  · rw [← e]
    positivity
  have hh : ‖z r‖ ^ (1-a) ≤ C * (b-s) := by
    rw [Real.rpow_sub e,Real.rpow_one,div_le_iff₀ (by positivity)]
    rw [mul_right_comm C (b-s)]
    exact L.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) (by positivity))
  have hp := sub_pos.mpr ha'
  have W := Real.rpow_le_rpow (by positivity) hh (show 0 ≤ 1 / (1-a) by positivity)
  rwa [← Real.rpow_mul e.le, mul_one_div_cancel hp.ne', Real.rpow_one] at W

private lemma comparePower {q M u : ℝ} (hk : 0 < k) (hq : k < q) (hM : 0 < M)
    (hu : s < u) (hub : u ≤ b) (hc : ContinuousOn z (Icc s b))
    (hd : ∀ t ∈ Ico s b, HasDerivWithinAt z (v t) (Ici t) t)
    (h : ∀ t ∈ Ioo s b, ‖v t‖ ≤ k * ‖z t‖ / (t-s))
    (hi : ‖z u‖ ≤ M * (u-s)^q) : ‖z b‖ ≤ M * (b-s)^q := by
  have hq' := hk.trans hq
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
    (hc.mono (Icc_subset_Icc_left hu.le))
    (f' := v) (fun t ht => hd t ⟨hu.le.trans ht.1,ht.2⟩)
    (B := fun t => M * (t-s)^q) (B' := fun t => M * (1*q*(t-s)^(q-1))) hi
    (continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
      fun _ => .inr hq'.le)).continuousOn ?_ ?_ (right_mem_Icc.mpr hub)
  · intro t ht
    exact ((((hasDerivAt_id' t).sub_const s).rpow_const
      (.inl (sub_pos.mpr (hu.trans_le ht.1)).ne')).const_mul M).hasDerivWithinAt
  intro t ht he
  have ht' := hu.trans_le ht.1
  have ht0 := sub_pos.mpr ht'
  refine (h t ⟨ht',ht.2⟩).trans_lt ?_
  rw [he,Real.rpow_sub_one ht0.ne']
  field_simp
  exact hq

theorem uniqueness : Types.uniqueness := by
  intro E _ _ _ U f s a C k ha ha' hC hk hka H I J x y ξ hx hy b hb
  have hsb : s ≤ b := hb.2
  rcases hsb.eq_or_lt with he | hs
  · rw [← he,hx.2.2,hy.2.2]
  have hI := hx.1.1.1.out hx.2.1 hb.1.1
  have hJ := hy.1.1.1.out hy.2.1 hb.1.2
  let z := fun t => x t - y t
  let v := fun t => f t (x t) - f t (y t)
  have hz : z s = 0 := by simp [z,hx.2.2,hy.2.2]
  have hv : v s = 0 := by simp [v,hx.2.2,hy.2.2]
  have hc : ContinuousOn z (Icc s b) :=
    (hx.1.2.2.1.mono hI).sub (hy.1.2.2.1.mono hJ)
  have hd : ∀ t ∈ Ico s b, HasDerivWithinAt z (v t) (Ici t) t := by
    intro t ht
    have htb : t ∈ Icc s b := ⟨ht.1,ht.2.le⟩
    have hn : Icc s b ∈ 𝓝[≥] t :=
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
    exact (((hx.1.2.2.2.2 t (hI htb)).mono hI).sub
      ((hy.1.2.2.2.2 t (hJ htb)).mono hJ)).mono_of_mem_nhdsWithin hn
  have h : ∀ t ∈ Ioo s b, ‖v t‖ ≤ min (C * ‖z t‖ ^ a) (k * ‖z t‖ / (t-s)) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    exact H t ht.1 _ _ (hx.1.2.1 t (hI ht')) (hy.1.2.1 t (hJ ht'))
  let p := 1 / (1-a)
  have hkp : k < p := (lt_div_iff₀ (sub_pos.mpr ha')).mpr hka
  obtain ⟨q,hq,hqp⟩ := exists_between hkp
  have hdq := sub_pos.mpr hqp
  have L : Continuous (fun u : ℝ => C^p * (u-s)^(p-q) * (b-s)^q) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
      fun _ => .inr hdq.le)).mul continuous_const
  have L' := L.continuousWithinAt (s := Ioi s) (x := s)
  unfold ContinuousWithinAt at L'
  simp only [sub_self,Real.zero_rpow hdq.ne',mul_zero,zero_mul] at L'
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  change ‖z b‖ ≤ 0
  apply ge_of_tendsto L'
  filter_upwards [Ioo_mem_nhdsGT hs] with u hu
  have hu0 := sub_pos.mpr hu.1
  refine comparePower hk hq (by positivity) hu.1 hu.2.le hc hd
    (fun t ht => (le_min_iff.mp (h t ht)).2) ?_
  have G := growth ha ha' hC hu.1 hz hv (hc.mono (Icc_subset_Icc_right hu.2.le))
    (fun t ht => hd t ⟨ht.1,ht.2.trans hu.2⟩)
    (fun t ht => (le_min_iff.mp (h t ⟨ht.1,ht.2.trans hu.2⟩)).1)
  rw [mul_assoc,← Real.rpow_add hu0,sub_add_cancel,← Real.mul_rpow hC.le hu0.le]
  exact G

end FourVolumes.EQ02.Mixed
