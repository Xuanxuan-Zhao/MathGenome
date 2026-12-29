import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MixedGerm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.UniformRadius
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Filter Topology Metric FourVolumes.EQ01.Series.Spec
namespace FourVolumes.EQ01.D01_06
open Spec
variable {d N : ℕ}

theorem linear : linearType := UniformRadius.uniform

private lemma partialCongr {f g : Point d → ℝ} {x : Point d}
    (h : f =ᶠ[𝓝 x] g) (i : Option (Fin d)) :
    partialAt i f =ᶠ[𝓝 x] partialAt i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact DFunLike.congr_fun hy _

private lemma timeCongr {u v : Point d → Fin N → ℝ} {x : Point d}
    (h : u =ᶠ[𝓝 x] v) (i : Fin N) (n : ℕ) :
    (partialAt none)^[n] (fun w => u w i) =ᶠ[𝓝 x]
      (partialAt none)^[n] (fun w => v w i) := by
  induction n with
  | zero => exact h.mono fun _ e => congrFun e i
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialCongr ih none

private lemma transfer {q : Fin N → ℕ} {F : MixedRhs d q ℝ}
    {u v : Point d → Fin N → ℝ} {x : Point d}
    (h : u =ᶠ[𝓝 x] v) (e : equation q F u x) : equation q F v x := by
  intro i
  rw [← (timeCongr h i (q i)).eq_of_nhds, e i]
  have he (j : Fin N) (l : List (Option (Fin d))) :
      l.foldr partialAt (fun w => u w j) =ᶠ[𝓝 x]
        l.foldr partialAt (fun w => v w j) := by
    induction l with
    | nil => exact h.mono fun _ a => congrFun a j
    | cons k l ih => exact partialCongr ih k
  have hj : (fun r : MixedJet d q => mixedPartial (jetIndex r) (fun w => u w r.1) x) =
      (fun r => mixedPartial (jetIndex r) (fun w => v w r.1) x) :=
    funext fun r => (he r.1 (jetIndex r).toMultiset.toList).eq_of_nhds
  rw [hj]

private lemma width {U : Set (Point d)} (ho : IsOpen U)
    {K : Set (Space d)} (hk : IsCompact K) (h : ∀ x ∈ K, place 0 x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ t : ℝ, |t| < δ → place t x ∈ U := by
  have hc : Continuous (fun p : ℝ × Space d => place p.1 p.2) := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  obtain ⟨A,B,hA,_,ha,hb,hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hk (ho.preimage hc)
    (by rintro ⟨t,x⟩ ⟨ht,hx⟩; change t = 0 at ht; subst t; exact h x hx)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (ha (Set.mem_singleton 0)))
  exact ⟨δ,hδ,fun x hx t ht => hab (a := (t,x))
    ⟨hd (by simpa [mem_ball, Real.dist_eq] using ht),hb hx⟩⟩

theorem glue : glueType := by
  classical
  intro d N q F g S hs ha
  let proj : Point d → Space d := fun y i => y (some i)
  have cp : Continuous proj := continuous_pi fun i => continuous_apply (some i)
  choose u sol uniq using fun x : S => MixedGerm.mixedGerm q x.val F g (ha _ x.property)
  have localBall (x : S) : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball (place 0 x.val) r,
      AnalyticAt ℝ (u x) y ∧ equation q F (u x) y ∧ proj y ∈ S ∧
        ∀ᶠ z in 𝓝 (proj y), traceData q g (u x) z := by
    obtain ⟨a,b,c⟩ := sol x
    have hp : Tendsto proj (𝓝 (place 0 x.val)) (𝓝 x.val) := cp.continuousAt
    apply Metric.mem_nhds_iff.mp
    exact a.eventually_analyticAt.and (c.and ((hp.eventually (hs.eventually_mem x.property)).and
      (hp.eventually (eventually_eventually_nhds.mpr b))))
  choose r hr good using localBall
  let B (x : S) := ball (place 0 x.val) (r x)
  have atProj (x : S) (y : Point d) (hy : y ∈ B x) :
      place 0 (proj y) ∈ B x := by
    apply (dist_pi_lt_iff (hr x)).mpr
    rintro (_|i)
    · simpa [place] using hr x
    · exact (dist_pi_lt_iff (hr x)).mp (mem_ball.mp hy) (some i)
  have projected (x : S) (y : Point d) (hy : y ∈ B x) :
      MixedSolution q (proj y) F g (u x) := by
    have h := atProj x y hy
    exact ⟨(good x _ h).1,(good x _ hy).2.2.2,
      (isOpen_ball.eventually_mem h).mono fun z hz => (good x z hz).2.1⟩
  have agree (x z : S) (y : Point d) (hx : y ∈ B x) (hz : y ∈ B z) : u x y = u z y := by
    let p : S := ⟨proj y,(good x y hx).2.2.1⟩
    have e := (uniq p _ (projected x y hx)).trans (uniq p _ (projected z y hz)).symm
    have an (w : S) : AnalyticOnNhd ℝ (u w) (B w) := fun b hb => (good w b hb).1
    exact ((an x).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((an z).mono Set.inter_subset_right)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (show place 0 (proj y) ∈ B x ∩ B z from ⟨atProj x y hx,atProj z y hz⟩) e ⟨hx,hz⟩
  let U := ⋃ x : S, B x
  let v := fun y => if h : ∃ x : S, y ∈ B x then u h.choose y else 0
  have hv (x : S) (y : Point d) (h : y ∈ B x) : u x =ᶠ[𝓝 y] v := by
    filter_upwards [isOpen_ball.eventually_mem h] with z hz
    have ex : ∃ w : S, z ∈ B w := ⟨x,hz⟩
    dsimp only [v]
    rw [dite_eq_left ex]
    exact agree x _ z hz ex.choose_spec
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have center (x : S) : place 0 x.val ∈ B x := mem_ball_self (hr x)
  have inc (x : Space d) (hx : x ∈ S) : place 0 x ∈ U :=
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩,center _⟩
  refine ⟨U,v,ho,?_,?_,?_,fun K hK hk => width ho hk fun x hx => inc x (hK hx)⟩
  · intro y hy
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hy
    exact (good x y hx).1.congr (hv x y hx)
  · intro y hy
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hy
    exact transfer (hv x y hx) (good x y hx).2.1
  · intro x hx
    let z : S := ⟨x,hx⟩
    have he := hv z _ (center z)
    refine ⟨inc x hx,?_,fun w hw => (uniq z w hw).trans he⟩
    intro j l
    exact (timeCongr he j l.val).eq_of_nhds.symm.trans ((sol z).2.1.self_of_nhds j l)

private lemma excludesPole {δ : ℝ} (hd : 0 < δ) (w : ℝ → ℝ)
    (hw : w 0 ≠ 0) (ha : AnalyticOnNhd ℝ w (ball 0 δ))
    (he : ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt w (w t ^ 2) t) :
    (w 0)⁻¹ ∉ ball (0 : ℝ) δ := by
  have h0 : (0 : ℝ) ∈ ball 0 δ := mem_ball_self hd
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.eventually_mem h0).and ((ha 0 h0).continuousAt.eventually_ne hw))
  let f := fun t => (w t)⁻¹ + t
  have df (t) (ht : t ∈ ball (0 : ℝ) r) : HasDerivAt f 0 t := by
    obtain ⟨ht',hn⟩ := hb ht
    have e := ((he t ht').inv hn).add (hasDerivAt_id' t)
    simp only [neg_div, div_self (pow_ne_zero 2 hn), neg_add_cancel] at e
    exact e
  have ident : (fun t => ((w 0)⁻¹ - t) * w t) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t ht
    have e := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) r).isPreconnected
      (f := f) (fun s hs => (df s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (df s hs).deriv) ht (mem_ball_self hr)
    change (w t)⁻¹ + t = (w 0)⁻¹ + 0 at e
    rw [add_zero] at e
    rw [← eq_sub_of_add_eq e, inv_mul_cancel₀ (hb ht).2]
  have a : AnalyticOnNhd ℝ (fun t => ((w 0)⁻¹ - t) * w t) (ball 0 δ) :=
    fun t ht => (analyticAt_const.sub analyticAt_id).mul (ha t ht)
  intro hp
  have bad := a.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_ball _ _).isPreconnected h0 ident hp
  simp at bad

theorem movingPole : movingPoleType := by
  have pos (x) : 0 < datum x := by unfold datum; positivity
  have lim : Tendsto pole atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp (f := datum)
    exact tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  refine ⟨fun x => by simp [profile],?_,?_,lim,?_⟩
  · intro t x ht
    have hn : 1 - t * datum x ≠ 0 := by
      intro e
      exact ht ((eq_div_iff (pos x).ne').mpr (sub_eq_zero.mp e).symm |>.trans (one_div _))
    constructor
    · have a : AnalyticAt ℝ (fun p : ℝ × ℝ => datum p.2) (t,x) :=
        analyticAt_const.add (analyticAt_snd.pow 2)
      exact a.div (analyticAt_const.sub (analyticAt_fst.mul a)) hn
    · have h := (hasDerivAt_const t (datum x)).fun_div
        (((hasDerivAt_id' t).mul_const (datum x)).const_sub 1) hn
      simp only [zero_mul, one_mul, mul_neg, zero_sub, neg_neg, ← sq, ← div_pow] at h
      exact h
  · intro x
    exact ⟨inv_pos.mpr (pos x),by simp [pole, (pos x).ne'],(pos x).ne'⟩
  · rintro δ hd ⟨v,hv,e⟩
    obtain ⟨x,hx⟩ := (lim.eventually (isOpen_ball.eventually_mem (mem_ball_self hd))).exists
    apply excludesPole hd (fun t => v t x) (by rw [hv]; exact (pos x).ne') (e x).1 (e x).2
    rw [hv]
    exact hx

end FourVolumes.EQ01.D01_06
