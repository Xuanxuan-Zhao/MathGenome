import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_03
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Set Topology
namespace FourVolumes.EQ01.D03_03
open Spec

private theorem sameJets {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {j : ℕ} {V W : ℕ → ℝ → Y → E}
    (hT : 0 < T) (v : Tower T j V) (w : Tower T j W)
    (eq : ∀ t ∈ Ioo 0 T, ∀ y, V 0 t y = W 0 t y) :
    V j 0 = W j 0 := by
  have step : ∀ k ≤ j, ∀ t ∈ Ioo 0 T, ∀ y, V k t y = W k t y := by
    intro k
    induction k with
    | zero => exact fun _ => eq
    | succ k ih =>
      intro hk t ht y
      apply HasDerivAt.unique _ (w.1 k hk t ht y)
      apply (v.1 k hk t ht y).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using
        (ih (by omega) r hr y).symm
  funext y
  apply tendsto_nhds_unique _ (w.2 j le_rfl y)
  apply (v.2 j le_rfl y).congr'
  filter_upwards [Ioo_mem_nhdsGT hT] with r hr using step j le_rfl r hr y

theorem interior : Interior := by
  intro X Y E _ _ T hT d j _ i L U F u f l eq y
  let V := fun k t y => U (k+d) t (i y) + L (U k t) y
  have v : Tower T j V := by
    constructor
    · intro k hk t ht z
      unfold V
      rw [show k+1+d = k+d+1 by omega]
      exact (u.1 (k+d) (by omega) t ht (i z)).add (l.1 k hk t ht z)
    · intro k hk z
      exact (u.2 (k+d) (by omega) (i z)).add (l.2 k hk z)
  apply eq_sub_iff_add_eq.mpr
  exact congrFun (sameJets hT v f (by simpa [V] using eq)) y

theorem boundary : Boundary := by
  intro X Y E G _ _ _ _ T hT j B U H _ h b eq
  exact sameJets hT b h fun t ht => congrFun (eq t ht)

private theorem secondMVT (f g h : ℝ → ℝ) {a m b : ℝ} (am : a < m) (mb : m < b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Icc a b, HasDerivAt g (h x) x) :
    ∃ x ∈ Ioo a b, h x =
      2 * (((f b - f m)/(b-m) - (f m - f a)/(m-a))/(b-a)) := by
  let c := ((f b - f m)/(b-m) - (f m - f a)/(m-a))/(b-a)
  let F := fun x => f x - c*(x*x)
  let G := fun x => g x - c*(x+x)
  have dF : ∀ x ∈ Icc a b, HasDerivAt F (G x) x := by
    intro x hx
    have dx := hasDerivAt_id' x
    simpa [F,G, Pi.sub_def] using! (df x hx).sub (((dx.mul dx).const_mul c))
  have dG : ∀ x ∈ Icc a b, HasDerivAt G (h x - c*(1+1)) x := by
    intro x hx
    have dx := hasDerivAt_id' x
    exact (dg x hx).sub ((dx.add dx).const_mul c)
  have cont : ContinuousOn F (Icc a b) :=
    fun x hx => (dF x hx).continuousAt.continuousWithinAt
  obtain ⟨p,hp,ep⟩ := exists_hasDerivAt_eq_slope F G am
    (cont.mono (Icc_subset_Icc le_rfl mb.le)) fun x hx =>
      dF x ⟨hx.1.le,(hx.2.trans mb).le⟩
  obtain ⟨q,hq,eq⟩ := exists_hasDerivAt_eq_slope F G mb
    (cont.mono (Icc_subset_Icc am.le le_rfl)) fun x hx =>
      dF x ⟨(am.trans hx.1).le,hx.2.le⟩
  have pq : G p = G q := by
    rw [ep,eq]
    have ha := sub_pos.mpr am
    have hb := sub_pos.mpr mb
    have hc := sub_pos.mpr (am.trans mb)
    unfold F c
    field_simp
    ring
  have sub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1.le hq.2.le
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_zero (f' := fun x => h x - c*(1+1))
    (hp.2.trans hq.1) (fun z hz => (dG z (sub hz)).continuousAt.continuousWithinAt)
    pq fun z hz => dG z (sub (Ioo_subset_Icc_self hz))
  refine ⟨x,⟨hp.1.trans hx.1,hx.2.trans hq.2⟩,?_⟩
  change h x = 2*c
  linarith

private theorem segment {D : Set ℝ} (op : IsOpen D) {e : ℝ}
    [ne : (𝓝[D] e).NeBot] {P : ℝ → Prop} (hp : ∀ᶠ s in 𝓝[D] e, P s) :
    ∃ a b, a < b ∧ ∀ x ∈ Icc a b, x ∈ D ∧ P x := by
  obtain ⟨U,hU,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨l,r,he,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem
    (show Ioo l r ∩ D ∈ 𝓝[D] e from inter_mem
      (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds he)) self_mem_nhdsWithin)
  obtain ⟨u,v,huv,hsub⟩ := (isOpen_Ioo.inter op).exists_Ioo_subset ⟨x,hx⟩
  obtain ⟨a,ua,av⟩ := exists_between huv
  obtain ⟨b,ab,bv⟩ := exists_between av
  refine ⟨a,b,ab,fun z hz => ?_⟩
  have hz' := hsub (show z ∈ Ioo u v from ⟨ua.trans_le hz.1,hz.2.trans_lt bv⟩)
  exact ⟨hz'.2,sub ⟨hr hz'.1,hz'.2⟩⟩

theorem heat : Heat := by
  intro T hT u ut us uss deriv bottom e he side A C hA hC
  have ne : (𝓝[Ioo 0 1] e).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    rcases he with rfl|rfl <;> simp
  have ac : A = C := by
    apply tendsto_nhds_unique _ hC
    apply hA.congr'
    exact eventually_prod_iff.mpr ⟨_,self_mem_nhdsWithin,_,Ioo_mem_nhdsGT hT,
      fun {s} hs {t} ht => (deriv s hs t ht).2.2.2⟩
  have az : A = 0 := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨P,hP,Q,hQ,bd⟩ := eventually_prod_iff.mp
      (hA.eventually (Metric.ball_mem_nhds A hε))
    obtain ⟨a,b,ab,seg⟩ := segment isOpen_Ioi
      (hQ.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 T from Ioo_mem_nhdsGT hT))
    have lim := ((side b (seg b (right_mem_Icc.mpr ab.le)).2.2).sub
      (side a (seg a (left_mem_Icc.mpr ab.le)).2.2)).div_const (b-a)
    rw [sub_self,zero_div] at lim
    rw [dist_comm]
    apply le_of_tendsto (lim.dist (tendsto_const_nhds (x := A)))
    filter_upwards [hP,self_mem_nhdsWithin] with s ps hs
    have d : ∀ t ∈ Icc a b, HasDerivAt (u s) (ut s t) t :=
      fun t ht => (deriv s hs t (seg t ht).2.2).1
    obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope (u s) (ut s) ab
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      fun t ht => d t (Ioo_subset_Icc_self ht)
    change dist ((u s b - u s a)/(b-a)) A ≤ ε
    rw [← et]
    exact (Metric.mem_ball.mp (bd ps (seg t (Ioo_subset_Icc_self ht)).2.1)).le
  have cz : C = -2 := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨P,hP,Q,hQ,bd⟩ := eventually_prod_iff.mp
      (hC.eventually (Metric.ball_mem_nhds C hε))
    obtain ⟨a,b,ab,seg⟩ := segment isOpen_Ioo hP
    obtain ⟨m,am,mb⟩ := exists_between ab
    have la := bottom a (seg a (left_mem_Icc.mpr ab.le)).1
    have lb := bottom b (seg b (right_mem_Icc.mpr ab.le)).1
    have lm := bottom m (seg m ⟨am.le,mb.le⟩).1
    have lim := (tendsto_const_nhds (x := (2:ℝ))).mul
      ((((lb.sub lm).div_const (b-m)).sub ((lm.sub la).div_const (m-a))).div_const (b-a))
    have val : 2 * (((b*(1-b)-m*(1-m))/(b-m) - (m*(1-m)-a*(1-a))/(m-a))/(b-a)) = -2 := by
      have ha := sub_pos.mpr am
      have hb := sub_pos.mpr mb
      have hc := sub_pos.mpr ab
      field_simp
      ring
    rw [val] at lim
    rw [dist_comm]
    apply le_of_tendsto (lim.dist (tendsto_const_nhds (x := C)))
    filter_upwards [hQ,Ioo_mem_nhdsGT hT] with t qt ht
    obtain ⟨s,hs,es⟩ := secondMVT (fun x => u x t) (fun x => us x t) (fun x => uss x t)
      am mb (fun x hx => (deriv x (seg x hx).1 t ht).2.1)
      (fun x hx => (deriv x (seg x hx).1 t ht).2.2.1)
    rw [← es]
    exact (Metric.mem_ball.mp (bd (seg s (Ioo_subset_Icc_self hs)).2 qt)).le
  linarith

end FourVolumes.EQ01.D03_03
