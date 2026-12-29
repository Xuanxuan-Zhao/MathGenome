import Mathlib.Topology.Algebra.Module.Cardinality
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CantorPath
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Barrier
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.C06
universe u

private def Q (f : ℝ → ℝ) (x h : ℝ) := (f (x+h) - f x) / h

private theorem crossing {a z : ℝ} {w : ℝ → ℝ} {N : Set ℝ}
    (haz : a ≤ z) (hw : ContinuousOn w (Icc a z)) (hn : N.Countable)
    (drop : w z < w a) (F : Filter ℝ) (side : F = 𝓝[>] 0 ∨ F = 𝓝[<] 0) :
    ∃ x ∈ Ioo a z, x ∉ N ∧ ∀ᶠ h in F, Q w x h ≤ 0 := by
  obtain ⟨r, hr, hz, ha⟩ := ((hn.image w).dense_compl ℝ).exists_between drop
  let S := Icc a z ∩ w ⁻¹' {r}
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc' haz hw (show r ∈ Icc (w z) (w a) from ⟨hz.le, ha.le⟩)
  have ne : S.Nonempty := ⟨p,hp,he⟩
  have aux (x : ℝ) (hx : x ∈ S) : x ∈ Ioo a z ∧ x ∉ N ∧ w x = r := by
    have e : w x = r := hx.2
    exact ⟨⟨hx.1.1.lt_of_ne (by rintro rfl; exact ha.ne e.symm),
      hx.1.2.lt_of_ne (by rintro rfl; exact hz.ne e)⟩, fun h => hr ⟨x,h,e⟩,e⟩
  rcases side with rfl | rfl
  · obtain ⟨x,hx⟩ := hc.exists_isGreatest ne
    obtain ⟨hi, hN, e⟩ := aux x hx.1
    refine ⟨x,hi,hN,?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hi.2))] with h hh ht
    change 0 < h at hh
    change h < z - x at ht
    apply div_nonpos_of_nonpos_of_nonneg _ hh.le
    rw [sub_nonpos,e]
    by_contra! bad
    have sub : Icc (x+h) z ⊆ Icc a z := Icc_subset_Icc (by linarith [hi.1]) le_rfl
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' (by linarith : x+h ≤ z)
      (hw.mono sub) (show r ∈ Icc (w z) (w (x+h)) from ⟨hz.le,bad.le⟩)
    exact (show x < y by linarith [hy.1]).not_ge (hx.2 (show y ∈ S from ⟨sub hy,ey⟩))
  · obtain ⟨x,hx⟩ := hc.exists_isLeast ne
    obtain ⟨hi, hN, e⟩ := aux x hx.1
    refine ⟨x,hi,hN,?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (sub_neg.mpr hi.1))] with h hh ht
    change h < 0 at hh
    change a - x < h at ht
    apply div_nonpos_of_nonneg_of_nonpos _ hh.le
    rw [sub_nonneg,e]
    by_contra! bad
    have sub : Icc a (x+h) ⊆ Icc a z := Icc_subset_Icc le_rfl (by linarith [hi.2])
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' (by linarith : a ≤ x+h)
      (hw.mono sub) (show r ∈ Icc (w (x+h)) (w a) from ⟨bad.le,ha.le⟩)
    exact (show y < x by linarith [hy.2]).not_ge (hx.2 (show y ∈ S from ⟨sub hy,ey⟩))

private def Test (F : Filter ℝ) (f b : ℝ → ℝ) (I N : Set ℝ) : Prop :=
  ∀ x ∈ interior I, x ∉ N → ∀ c : ℝ, c < b x → ¬ ∀ᶠ h in F, Q f x h ≤ c

private theorem integralTest {F : Filter ℝ} (side : F = 𝓝[>] 0 ∨ F = 𝓝[<] 0)
    {I N : Set ℝ} {f b : ℝ → ℝ} (hi : I.OrdConnected) (hn : N.Countable)
    (hf : ContinuousOn f I) (hb : ContinuousOn b I) (test : Test F f b I N)
    (a : ℝ) (ha : a ∈ I) (z : ℝ) (hz : z ∈ I) (haz : a ≤ z) :
    (∫ x in a..z, b x) ≤ f z - f a := by
  let v := fun y => ∫ x in a..y, b x
  have va : v a = 0 := by simp [v]
  have sub := hi.out ha hz
  have bc := hb.mono sub
  have vc : ContinuousOn v (Icc a z) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn b (uIcc a z) volume by
        rw [uIcc_of_le haz]
        exact bc.integrableOn_Icc)
    rwa [uIcc_of_le haz] at h
  by_contra! bad
  change f z - f a < v z at bad
  obtain ⟨ε,hε,hd⟩ : ∃ ε : ℝ, 0 < ε ∧ f z - (v z - ε*z) < f a - (v a - ε*a) := by
    have h : Continuous (fun e : ℝ => f z - (v z - e*z) - (f a - (v a - e*a))) := by fun_prop
    have he := (h.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (show f z - (v z - 0*z) - (f a - (v a - 0*a)) < 0 by linarith))
    obtain ⟨e, ep, ed⟩ := (eventually_mem_nhdsWithin.and he).exists
    exact ⟨e,ep,sub_neg.mp ed⟩
  let p := fun y => v y - ε*y
  obtain ⟨x,hx,hN,he⟩ := crossing haz
    ((hf.mono sub).sub (show ContinuousOn p (Icc a z) from
      vc.sub (continuousOn_const.mul continuousOn_id))) hn hd F side
  have hxi := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (Ioo_subset_Icc_self.trans sub))
  have hv : HasDerivAt v (b x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1.le]
      exact hb.mono (hi.out ha (interior_subset hxi))
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_interior (hb.mono interior_subset) x hxi
    · exact hb.continuousAt (mem_interior_iff_mem_nhds.mp hxi)
  have hp : HasDerivAt p (b x - ε) x := by
    simpa only [mul_one, id_eq] using! hv.sub ((hasDerivAt_id' x).const_mul ε)
  have hF : F ≤ 𝓝[≠] (0 : ℝ) := side.elim (fun e => e ▸ nhdsGT_le_nhdsNE _)
    (fun e => e ▸ nhdsLT_le_nhdsNE _)
  obtain ⟨c,hc,cb⟩ := exists_between (sub_lt_self (b x) hε)
  apply test x hxi hN c cb
  filter_upwards [he, (hp.tendsto_slope_zero.mono_left hF).eventually (gt_mem_nhds hc)]
    with h hh ht
  change Q (fun y => f y - p y) x h ≤ 0 at hh
  rw [show Q (fun y => f y - p y) x h = Q f x h - Q p x h by unfold Q; ring] at hh
  exact (sub_nonpos.mp hh).trans (by simpa [Q, div_eq_inv_mul] using ht.le)

private theorem bounds (D : (ℝ → ℝ) → ℝ → EReal)
    (d : D = diniUpperRight ∨ D = diniLowerRight ∨ D = diniUpperLeft ∨ D = diniLowerLeft) :
    ∃ F : Filter ℝ, (F = 𝓝[>] 0 ∨ F = 𝓝[<] 0) ∧ ∀ f x,
      liminf (fun h => (Q f x h : EReal)) F ≤ D f x ∧
      D f x ≤ limsup (fun h => (Q f x h : EReal)) F := by
  rcases d with rfl | rfl | rfl | rfl
  · exact ⟨_, Or.inl rfl, fun _ _ => ⟨liminf_le_limsup, le_rfl⟩⟩
  · exact ⟨_, Or.inl rfl, fun _ _ => ⟨le_rfl, liminf_le_limsup⟩⟩
  · exact ⟨_, Or.inr rfl, fun _ _ => ⟨liminf_le_limsup, le_rfl⟩⟩
  · exact ⟨_, Or.inr rfl, fun _ _ => ⟨le_rfl, liminf_le_limsup⟩⟩

theorem lowerIntegral : Specs.FourVolumes.EQ02.C06.lowerIntegral := by
  intro D d I N f b hi hn hf hb h
  obtain ⟨F,side,bd⟩ := bounds D d
  apply integralTest side hi hn hf hb
  intro x hx hN c hc he
  apply hc.not_ge
  apply EReal.coe_le_coe_iff.mp
  refine (h x hx hN).trans ((bd f x).2.trans ?_)
  exact limsup_le_of_le (h := he.mono fun _ hh => EReal.coe_le_coe_iff.mpr hh)

theorem upperIntegral : Specs.FourVolumes.EQ02.C06.upperIntegral := by
  intro D d I N f b hi hn hf hb h a ha z hz haz
  obtain ⟨F,side,bd⟩ := bounds D d
  have t : Test F (fun y => -f y) (fun y => -b y) I N := by
    intro x hx hN c hc he
    have hc' : b x < -c := by change c < -b x at hc; linarith
    apply hc'.not_ge
    apply EReal.coe_le_coe_iff.mp
    refine le_trans ?_ ((bd f x).1.trans (h x hx hN))
    refine le_liminf_of_le (h := ?_)
    filter_upwards [he] with k hk
    apply EReal.coe_le_coe_iff.mpr
    rw [show Q (fun y => -f y) x k = -Q f x k by unfold Q; ring] at hk
    exact neg_le.mp hk
  have ht := integralTest side hi hn hf.neg hb.neg t a ha z hz haz
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at ht
  linarith

theorem monotone : Specs.FourVolumes.EQ02.C06.monotone := by
  intro D d I N f hi hn hf h a ha z hz haz
  have ht := lowerIntegral D d I N f (fun _ => 0) hi hn hf continuousOn_const
    (by simpa using h) a ha z hz haz
  simpa using ht

theorem antitone : Specs.FourVolumes.EQ02.C06.antitone := by
  intro D d I N f hi hn hf h a ha z hz haz
  have ht := upperIntegral D d I N f (fun _ => 0) hi hn hf continuousOn_const
    (by simpa using h) a ha z hz haz
  simpa using ht

theorem normBound : Specs.FourVolumes.EQ02.C06.normBound.{u} := by
  intro E _ _ g v t h0 hd
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp
    (hd.mono Ioi_subset_Ici_self)
  have ht : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := t)).add
        (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      exact lt_add_of_pos_right t hh
  apply le_of_eq
  apply Tendsto.limsup_eq
  apply EReal.tendsto_coe.mpr
  apply (hs.comp ht).norm.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  simp [slope_def_module, h0, norm_smul, Real.norm_eq_abs,
    abs_of_pos hh, div_eq_inv_mul]

theorem cantorFailure : Specs.FourVolumes.EQ02.C06.cantorFailure := by
  obtain ⟨hc,_,_,h0,h1⟩ := FourVolumes.AN01.cantorPath_properties
  let f := fun x => -FourVolumes.AN01.cantorPath x
  refine ⟨hc.neg, ?_, ?_⟩
  · intro hm
    have h : f 0 ≤ f 1 := hm (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp [f,h0,h1] at h
    exact one_pos.not_ge h
  · filter_upwards [FourVolumes.AN01.cantorPath_derivative_zero] with x hx
    have h : HasDerivAt f 0 x := by simpa using! hx.neg
    have ht : Tendsto (fun k => (Q f x k : EReal)) (𝓝[≠] 0) (𝓝 0) := by
      rw [← EReal.coe_zero]
      apply EReal.tendsto_coe.mpr
      unfold Q
      simpa [div_eq_inv_mul] using! h.tendsto_slope_zero
    have hr := ht.mono_left (nhdsGT_le_nhdsNE _)
    have hl := ht.mono_left (nhdsLT_le_nhdsNE _)
    exact ⟨hr.limsup_eq,hr.liminf_eq,hl.limsup_eq,hl.liminf_eq⟩

end FourVolumes.EQ02.C06
