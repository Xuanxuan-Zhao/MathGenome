import Mathlib.Topology.MetricSpace.UniformConvergence
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BelowDistance
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.BoundedStrip
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.DiagonalCurves
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace FourVolumes.EQ02
universe u

namespace Below
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w v : ℝ → E} {b R a : ℝ} {ψ : ℝ → ℝ → ℝ}

private def trunc (ψ : ℝ → ℝ → ℝ) (R t r : ℝ) := ψ t (min R (max r 0))

private lemma strip (hp : ContinuousOn (Function.uncurry ψ) (Ioi 0 ×ˢ Ici 0))
    (ha : 0 < a) (hr : 0 ≤ R) (b : ℝ) :
    ContinuousOn (Function.uncurry (trunc ψ R)) (Icc a b ×ˢ univ) ∧
    ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ r, ‖trunc ψ R t r‖ ≤ M := by
  have h := hp.mono (show Icc a b ×ˢ Icc 0 R ⊆ Ioi 0 ×ˢ Ici 0 from fun _ ht => ⟨ha.trans_le ht.1.1, ht.2.1⟩)
  have hm (t : ℝ) (ht : t ∈ Icc a b) (r : ℝ) :
      (t, min R (max r 0)) ∈ Icc a b ×ˢ Icc 0 R :=
    ⟨ht, le_min hr (le_max_right _ _), min_le_left _ _⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  exact ⟨h.comp (f := fun p : ℝ × ℝ => (p.1, min R (max p.2 0)))
    (by fun_prop) (fun p ht => hm _ ht.1 _), M, fun t ht r => hM _ (hm t ht r)⟩

private lemma backward (hb : 0 < b)
    (dw : ∀ t ∈ Icc 0 b, HasDerivWithinAt w (v t) (Icc 0 b) t)
    (hp : ContinuousOn (Function.uncurry ψ) (Ioi 0 ×ˢ Ici 0))
    (hz : ∀ t > 0, ψ t 0 = 0)
    (hv : ∀ t ∈ Ioc 0 b, ‖v t‖ ≤ ψ t ‖w t‖)
    (hend : 0 < ‖w b‖) (hr : ∀ t ∈ Icc 0 b, ‖w t‖ < R)
    (ha : a ∈ Ioo 0 b) :
    ∃ z, ClassicalIVP (Icc a b ×ˢ univ) (fun t r => trunc ψ R t r + a)
      (Icc a b) z b (‖w b‖ / 2) ∧ ∀ t ∈ Icc a b, -a*b ≤ z t ∧ z t < ‖w t‖ := by
  have hR := hend.trans (hr b (right_mem_Icc.mpr hb.le))
  obtain ⟨hc,M,hM⟩ := strip hp ha.1 hR.le b
  obtain ⟨z, h⟩ := bounded_strip (ξ := ‖w b‖ / 2) (f := fun t r => trunc ψ R t r + a)
    (M := M + ‖a‖) ha.2 (right_mem_Icc.mpr ha.2.le) (hc.add continuousOn_const)
    (fun p ht => (norm_add_le _ _).trans (add_le_add_left (hM _ ht.1 _) _))
  refine ⟨z,h,fun t ht => ?_⟩
  have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have sub0 : Icc t b ⊆ Icc 0 b := Icc_subset_Icc_left (ha.1.le.trans ht.1)
  have dz (r : ℝ) (h₁ : r ∈ Ico t b) :
      HasDerivWithinAt z (trunc ψ R r (z r) + a) (Ici r) r :=
    (h.1.2.2.2.2 r (sub (Ico_subset_Icc_self h₁))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1.trans h₁.1,h₁.2⟩)
  have eb := h.2.2
  have he : b ∈ Icc t b := right_mem_Icc.mpr ht.2
  have cz := h.1.2.2.1.mono sub
  constructor
  · by_contra! hl
    have ht0 := ha.1.trans_le ht.1
    let δ := a*t/b
    have hd : 0 < δ := div_pos (mul_pos ha.1 ht0) hb
    have hd' : δ*b = a*t := div_mul_cancel₀ _ hb.ne'
    have ini : z t ≤ (a+δ)*(t-b) := by nlinarith [mul_pos hd ht0]
    have e := image_le_of_deriv_right_lt_deriv_boundary (B := fun r => (a+δ)*(r-b))
      (B' := fun _ => a+δ) cz dz ini (fun r => by
        simpa using (((hasDerivAt_id' r).sub_const b).const_mul (a+δ))) (by
          intro r h₁ eq
          have hn : z r ≤ 0 := eq.le.trans (mul_nonpos_of_nonneg_of_nonpos
            (add_pos ha.1 hd).le (sub_nonpos.mpr h₁.2.le))
          simp only [trunc, max_eq_right hn, min_eq_right hR.le, hz r (ht0.trans_le h₁.1)]
          linarith) he
    rw [eb, sub_self, mul_zero] at e
    linarith
  · by_contra! hu
    have cw : ContinuousOn w (Icc t b) := fun r h₁ =>
      ((dw r (sub0 h₁)).mono sub0).continuousWithinAt
    have e := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f' := v)
      cw (fun r h₁ => ((dw r (sub0 (Ico_subset_Icc_self h₁))).mono sub0).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem h₁)) hu cz dz (by
          intro r h₁ eq
          have hm := sub0 (Ico_subset_Icc_self h₁)
          simp only [trunc, ← eq, max_eq_left (norm_nonneg _), min_eq_right (hr r hm).le]
          exact lt_add_of_le_of_pos (hv r ⟨ha.1.trans_le (sub (Ico_subset_Icc_self h₁)).1,hm.2⟩) ha.1) he
    linarith

private lemma limitIVP {g : ℝ → ℝ → ℝ} {z : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    {η : ℕ → ℝ} {M c : ℝ} (hab : a < b)
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ))
    (hm : ∀ t ∈ Icc a b, ∀ r, ‖g t r‖ ≤ M)
    (he : Tendsto η atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, ClassicalIVP (Icc a b ×ˢ univ)
      (fun t r => g t r + η n) (Icc a b) (z n) b c)
    (hq : ContinuousOn q (Icc a b))
    (ht : ∀ t ∈ Icc a b, Tendsto (fun n => z n t) atTop (𝓝 (q t))) :
    ClassicalIVP (Icc a b ×ˢ univ) g (Icc a b) q b c := by
  have hi : SolutionInterval (Icc a b) :=
    ⟨ordConnected_Icc,a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩
  have hb := right_mem_Icc.mpr hab.le
  apply (ivp_iff_integral (U := Icc a b ×ˢ univ) (f := g) (x := q) (ξ := c) hi hb (fun _ h => ⟨h,mem_univ _⟩) hq hg).mpr
  intro t h
  have sub := uIoc_subset_uIcc.trans (hi.1.uIcc_subset hb h)
  have hint : Tendsto (fun n => ∫ r in b..t, g r (z n r) + η n)
      atTop (𝓝 (∫ r in b..t, g r (q r))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun n r => g r (z n r) + η n) (fun _ => M+1)
    · filter_upwards [hz] with n hn
      exact (hn.1.2.2.2.1.mono sub).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [he.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1))] with n hn
      exact Eventually.of_forall fun r hr =>
        (norm_add_le _ _).trans (add_le_add (hm r (sub hr) _) (le_of_lt hn))
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun r hr => ?_
      have hh : Tendsto (fun n => (r,z n r)) atTop (𝓝[Icc a b ×ˢ (univ : Set ℝ)] (r,q r)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds (ht r (sub hr)),
          Eventually.of_forall fun _ => ⟨sub hr,mem_univ _⟩⟩
      simpa only [Function.comp_def,Function.uncurry,add_zero] using
        (((hg (r,q r) ⟨sub hr,mem_univ _⟩).tendsto.comp hh).add he)
  apply tendsto_nhds_unique (ht t h)
  apply (tendsto_const_nhds.add hint).congr'
  filter_upwards [hz] with n hn
  exact ((ivp_iff_integral_along hi hb hn.1.2.1 hn.1.2.2.1 hn.1.2.2.2.1).mp hn t h).symm

private lemma extract (hb : 0 < b)
    (hp : ContinuousOn (Function.uncurry ψ) (Ioi 0 ×ˢ Ici 0))
    (hr : ∀ t ∈ Icc 0 b, ‖w t‖ < R)
    (sol : ∀ a ∈ Ioo 0 b, ∃ z, ClassicalIVP (Icc a b ×ˢ univ)
      (fun t r => trunc ψ R t r + a) (Icc a b) z b (‖w b‖ / 2) ∧
      ∀ t ∈ Icc a b, -a*b ≤ z t ∧ z t < ‖w t‖) :
    ∃ q : ℝ → ℝ, q b = ‖w b‖ / 2 ∧ ∀ t ∈ Ioc 0 b,
      0 ≤ q t ∧ q t ≤ ‖w t‖ ∧ HasDerivWithinAt q (ψ t (q t)) (Icc 0 b) t := by
  let η (n : ℕ) := min (b/2) (1/((n:ℝ)+1))
  have heta (n : ℕ) : η n ∈ Ioo 0 b :=
    ⟨lt_min (half_pos hb) (by positivity), (min_le_left _ _).trans_lt (half_lt_self hb)⟩
  have he : Tendsto η atTop (𝓝 0) := by
    simpa only [min_eq_right (half_pos hb).le] using
      (tendsto_const_nhds (x := b/2)).min
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have anti : Antitone η := by
    intro i j hij
    exact min_le_min le_rfl (one_div_le_one_div_of_le (by positivity) (by gcongr))
  let K (m : ℕ) := Icc (η m) b
  have km : Monotone K := fun _ _ hij => Icc_subset_Icc_left (anti hij)
  have kb (m : ℕ) : b ∈ K m := right_mem_Icc.mpr (heta m).2.le
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr b (right_mem_Icc.mpr hb.le)).le
  choose z hz bd using fun n => sol (η n) (heta n)
  have hi (m : ℕ) : SolutionInterval (K m) :=
    ⟨ordConnected_Icc,η m,left_mem_Icc.mpr (heta m).2.le,b,kb m,(heta m).2.ne⟩
  have rest (m n : ℕ) (hn : m ≤ n) :
      ClassicalIVP (K m ×ˢ univ) (fun t r => trunc ψ R t r + η n)
        (K m) (z n) b (‖w b‖ / 2) := by
    obtain ⟨h,_,hc,hf,hd⟩ := (hz n).1.restrict (hi m) (km hn)
    exact ⟨⟨h,fun _ ht => ⟨ht,mem_univ _⟩,hc,hf,hd⟩,kb m,(hz n).2.2⟩
  obtain ⟨φ,q,hφ,hq⟩ := diagonalCurves K km (fun _ => isCompact_Icc) z (by
    intro m
    obtain ⟨_,M,hM⟩ := strip hp (heta m).1 hR b
    refine ⟨m,max (b*b) R,?_,?_⟩
    · intro n hn t ht
      obtain ⟨lo,up⟩ := bd n t (km hn ht)
      rw [Real.norm_eq_abs,abs_le]
      constructor
      · apply le_trans (neg_le_neg (le_max_left _ _))
        rw [neg_mul] at lo
        exact (neg_le_neg (mul_le_mul_of_nonneg_right (heta n).2.le hb.le)).trans lo
      · exact (up.trans (hr t ⟨(heta m).1.le.trans ht.1,ht.2⟩)).le.trans (le_max_right _ _)
    · let C := (M+b).toNNReal
      apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ C
      intro n
      have lip : LipschitzOnWith C (z n) (K m) := by
        apply (convex_Icc (η m) b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
          (rest m n n.property).1.2.2.2.2
        intro t ht
        change ‖trunc ψ R t (z n t) + η n‖ ≤ (C : ℝ)
        apply (norm_add_le _ _).trans
        rw [Real.norm_eq_abs (η n),abs_of_pos (heta n).1]
        exact (add_le_add (hM t ht _) (heta n).2.le).trans (Real.le_coe_toNNReal _)
      exact fun x y => lip x.property y.property)
  have he' := he.comp hφ.tendsto_atTop
  have lim (m : ℕ) : ClassicalIVP (K m ×ˢ univ) (trunc ψ R)
      (K m) q b (‖w b‖ / 2) := by
    obtain ⟨hc,M,hM⟩ := strip hp (heta m).1 hR b
    exact limitIVP (z := z ∘ φ) (heta m).2 hc hM he'
      ((hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).mono fun n hn => rest m _ hn)
      (hq m).1 (fun _ ht => (hq m).2.tendsto_at ht)
  refine ⟨q,(lim 0).2.2,fun t ht => ?_⟩
  obtain ⟨m,hm⟩ := (he.eventually (gt_mem_nhds ht.1)).exists
  change η m < t at hm
  have ht' : t ∈ K m := ⟨hm.le,ht.2⟩
  have hqt := (hq m).2.tendsto_at ht'
  have ev := hφ.tendsto_atTop.eventually (eventually_ge_atTop m)
  have lo : 0 ≤ q t := by
    have h := le_of_tendsto_of_tendsto (he'.neg.mul_const b) hqt
      (ev.mono fun n hn => (bd (φ n) t (km hn ht')).1)
    simpa using h
  have up : q t ≤ ‖w t‖ := le_of_tendsto hqt
    (ev.mono fun n hn => (bd (φ n) t (km hn ht')).2.le)
  refine ⟨lo,up,?_⟩
  have hd := (lim m).1.2.2.2.2 t ht'
  rw [trunc,max_eq_left lo,min_eq_right (up.trans (hr t ⟨ht.1.le,ht.2⟩).le)] at hd
  apply hd.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm)]
    with r hr h₁ using ⟨le_of_lt h₁,hr.2⟩

private lemma extend (hb : 0 < b) (hw : w 0 = 0)
    (hd : HasDerivWithinAt w 0 (Icc 0 b) 0)
    {q : ℝ → ℝ} (he : q b = ‖w b‖ / 2)
    (hq : ∀ t ∈ Ioc 0 b, 0 ≤ q t ∧ q t ≤ ‖w t‖ ∧
      HasDerivWithinAt q (ψ t (q t)) (Icc 0 b) t) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 b) ∧ ρ 0 = 0 ∧
      HasDerivWithinAt ρ 0 (Ici 0) 0 ∧ ρ b = ‖w b‖ / 2 ∧
      (∀ t ∈ Icc 0 b, 0 ≤ ρ t ∧ ρ t ≤ ‖w t‖) ∧
      ∀ t ∈ Ioc 0 b, HasDerivWithinAt ρ (ψ t (ρ t)) (Icc 0 b) t := by
  let ρ (t : ℝ) := if t = 0 then 0 else q t
  have e0 : ρ 0 = 0 := by simp [ρ]
  have eq (t : ℝ) (ht : 0 < t) : ρ t = q t := if_neg ht.ne'
  have bd (t : ℝ) (ht : t ∈ Icc 0 b) : 0 ≤ ρ t ∧ ρ t ≤ ‖w t‖ := by
    rcases ht.1.eq_or_lt with rfl | h
    · exact ⟨e0.ge,e0.le.trans (norm_nonneg _)⟩
    rw [eq t h]
    exact ⟨(hq t ⟨h,ht.2⟩).1,(hq t ⟨h,ht.2⟩).2.1⟩
  have dz : HasDerivWithinAt ρ 0 (Icc 0 b) 0 := by
    rw [hasDerivWithinAt_iff_isLittleO] at hd ⊢
    simp only [hw,e0,smul_zero,sub_zero] at hd ⊢
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [hd.bound hc,self_mem_nhdsWithin] with t ht hm
    rw [Real.norm_eq_abs,abs_of_nonneg (bd t hm).1]
    exact (bd t hm).2.trans ht
  have dp (t : ℝ) (ht : t ∈ Ioc 0 b) :
      HasDerivWithinAt ρ (ψ t (ρ t)) (Icc 0 b) t := by
    rw [eq t ht.1]
    apply (hq t ht).2.2.congr_of_eventuallyEq _ (eq t ht.1)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with r hr using eq r hr
  refine ⟨ρ,?_,e0,dz.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨le_rfl,hb⟩),
    (eq b hb).trans he,bd,dp⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h
  · exact dz.continuousWithinAt
  exact (dp t ⟨h,ht.2⟩).continuousWithinAt

end Below

theorem belowDistance : DistanceTypes.belowDistance := by
  intro E _ _ _ U f I J x y s b σ ψ hb hσ hx hy hm he hp _hn hz hf d hend
  let T (t : ℝ) := s + σ*t
  let w (t : ℝ) := x (T t) - y (T t)
  let v (t : ℝ) := σ • f (T t) (x (T t)) - σ • f (T t) (y (T t))
  have dw (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivWithinAt w (v t) (Icc 0 b) t := by
    have dt : HasDerivWithinAt T σ (Icc 0 b) t := by
      simpa only [mul_one,T] using
        (((hasDerivAt_id' t).const_mul σ).const_add s).hasDerivWithinAt (s := Icc 0 b)
    exact ((hx.2.2.2.2 (T t) (hm ht).1).scomp t dt (fun _ h => (hm h).1)).sub
      ((hy.2.2.2.2 (T t) (hm ht).2).scomp t dt (fun _ h => (hm h).2))
  have hv (t : ℝ) (ht : t ∈ Ioc 0 b) : ‖v t‖ ≤ ψ t ‖w t‖ := by
    have h := hf t ht
    rw [add_sub_cancel_left,abs_mul,hσ,one_mul,abs_of_pos ht.1] at h
    unfold v
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,hσ,one_mul]
    exact h
  have sol := fun R hr a ha => Below.backward hb dw hp hz hv hend (R := R) hr (a := a) ha
  refine ⟨sol,?_⟩
  have cw : ContinuousOn w (Icc 0 b) := fun t ht => (dw t ht).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cw
  have hr (t : ℝ) (ht : t ∈ Icc 0 b) : ‖w t‖ < M+1 :=
    (hM t ht).trans_lt (lt_add_one M)
  obtain ⟨q,eq,hq⟩ := Below.extract hb hp hr (sol _ hr)
  have hw : w 0 = 0 := by simp [w,T,he]
  have h0 : v 0 = 0 := by simp [v,T,he]
  exact Below.extend hb hw ((dw 0 (left_mem_Icc.mpr hb.le)).congr_deriv h0) eq hq

end FourVolumes.EQ02
