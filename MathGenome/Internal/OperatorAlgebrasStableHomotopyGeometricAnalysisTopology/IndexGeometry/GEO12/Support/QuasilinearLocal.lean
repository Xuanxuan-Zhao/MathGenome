import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.QuasilinearLocal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.QuasiChartTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.QuasiDirectional

noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.Parabolic.QuasilinearLocal
open Sobolev hiding Holder holderNorm
open Systems IndexGeometry.GEO12.Localization Flat
open Charts hiding zero_mul
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {α T B : ℝ} {w : Path E} {I : Set ℝ}

abbrev region (G : Background E) (j : Fin G.atlas.count) :=
  domain E (G.atlas.center j) univ

def cutPath (G : Background E) (w : Path E) (j : Fin G.atlas.count) (i : Fin E.rank) :
    Fn M K := fun p => component G.atlas (w p.2) j i p.1

/-- Zero extension across the chart boundary preserves the gradient bound
since the spatial support is compactly contained in the chart. -/
lemma space_bound {j : Fin G.atlas.count} {i : Fin E.rank}
    (hB : 0 ≤ B) (h : controlled (M := M) (region G j) I 2 α B (cutPath G w j i))
    {t : ℝ} (ht : t ∈ I) {x y : X M} (hx : x ∈ region G j) (hy : y ∈ region G j) :
    ‖cutPath G w j i (x,t) - cutPath G w j i (y,t)‖ ≤ B * dist x y := by
  classical
  let D := region G j
  let f := fun z => iteratedFDerivWithin ℝ 0 (fun s => cutPath G w j i (z,s)) I t
  let g := D.indicator f
  have ho : IsOpen D := domain_open G.closed _
  have hg (z : X M) : DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ B := by
    by_cases hz : z ∈ D
    · have he : g =ᶠ[𝓝 z] f := by
        filter_upwards [ho.mem_nhds hz] with a ha using indicator_of_mem ha _
      have hf : DifferentiableAt ℝ f z :=
        (((h.1 0 (by decide)).2.1 t ht).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
      refine ⟨hf.congr_of_eventuallyEq he,?_⟩
      rw [he.fderiv_eq, ← norm_iteratedFDeriv_one, ← iteratedFDerivWithin_of_isOpen _ ho hz]
      apply (ENNReal.ofReal_le_ofReal_iff hB).mp
      refine le_trans ?_ ((jet_le (r := 1) (s := 0) (by decide)).trans h.2)
      refine le_trans ?_ (le_self_add.trans le_self_add)
      exact le_iSup_of_le (z,t) (le_iSup_of_le ⟨hz,ht⟩ le_rfl)
    have hn : z ∉ core G.atlas j := by
      rintro ⟨u,hu,rfl⟩
      exact hz ⟨u,⟨G.atlas.subordinate j hu,trivial⟩,rfl⟩
    have he : g =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(core_compact G j).isClosed.isOpen_compl.mem_nhds hn] with a ha
      by_cases ha' : a ∈ D
      · rw [show g a = f a from indicator_of_mem ha' _]
        simp only [f,iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,cutPath,
          component_off_core G j ha' ha,map_zero]
      exact indicator_of_notMem ha' _
    refine ⟨(differentiableAt_const _).congr_of_eventuallyEq he,?_⟩
    rw [he.fderiv_eq,fderiv_const_apply]
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro v
    simp only [zero_apply,norm_zero]
    exact mul_nonneg hB (norm_nonneg _)
  have hb := (convex_univ : Convex ℝ (univ : Set (X M))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hg z).1) (fun z _ => (hg z).2) (mem_univ y) (mem_univ x)
  rw [dist_eq_norm]
  rw [show g x = f x from indicator_of_mem hx _, show g y = f y from indicator_of_mem hy _] at hb
  simpa only [f,iteratedFDerivWithin_zero_eq_comp,
    Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map] using hb

lemma time_bound {D : Set (X M)} {v : Fn M K} (ht : 0 < T)
    (hB : 0 ≤ B) (h : controlled (M := M) D (Icc 0 T) 2 α B v)
    {x : X M} (hx : x ∈ D) {s u : ℝ} (hs : s ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    ‖v (x,s) - v (x,u)‖ ≤ B * |s-u| := by
  let f := fun r => v (x,r)
  have hd : DifferentiableOn ℝ f (Icc 0 T) :=
    ((h.1 1 (by decide)).1 x hx).differentiableOn (by simp)
  apply (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hd r hr).hasDerivWithinAt) _ hu hs
  intro r hr
  have hb : ‖mixed (M := M) D (Icc 0 T) 0 1 v (x,r)‖ ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    refine le_trans ?_ ((jet_le (r := 0) (s := 1) (by decide)).trans h.2)
    refine le_trans ?_ (le_self_add.trans le_self_add)
    exact le_iSup_of_le (x,r) (le_iSup_of_le ⟨hx,hr⟩ le_rfl)
  rw [mixed,norm_iteratedFDerivWithin_zero,norm_iteratedFDerivWithin_one _
    (uniqueDiffOn_Icc ht r hr)] at hb
  rwa [norm_derivWithin_eq_norm_fderivWithin]

lemma component_interpolation {j : Fin G.atlas.count} {i : Fin E.rank}
    (ht : T ∈ Ioc (0:ℝ) 1) (ha : 0 < α) (ha' : α < 1) (hB : 0 ≤ B)
    (h : controlled (M := M) (region G j) (Icc 0 T) 2 α B (cutPath G w j i))
    (hz : w 0 = 0) :
    HB M (region G j) (Icc 0 T) α (2 * B * T^(1-α)) (cutPath G w j i) := by
  let v := cutPath G w j i
  have ht0 := ht.1
  have hs (p) (hp : p ∈ region G j ×ˢ Icc 0 T) : ‖v p‖ ≤ B*T := by
    have h0 : v (p.1,0) = 0 := by simp [v,cutPath,component,hz]
    have hb := time_bound ht0 hB h hp.1 hp.2 (left_mem_Icc.mpr ht0.le)
    change ‖v p - v (p.1,0)‖ ≤ B * |p.2-0| at hb
    rw [h0,sub_zero,sub_zero,abs_of_nonneg hp.2.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hp.2.2 hB)
  refine ⟨by positivity,?_,?_⟩
  · intro p hp
    have he : T ≤ T^(1-α) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht.2
        (show 1-α ≤ 1 by linarith)
    exact (hs p hp).trans (mul_le_mul (by linarith) he ht0.le (by positivity))
  intro p hp q hq
  let d := distance (M := M) p q
  have hd : 0 ≤ d := by unfold d distance; positivity
  change ‖v p - v q‖ ≤ 2 * B * T^(1-α) * d^α
  rcases le_total d T with hdt | hdt
  · have hr : |p.2-q.2| ≤ Real.sqrt |p.2-q.2| := by
      have he : Real.sqrt |p.2-q.2| ≤ 1 :=
        (le_add_of_nonneg_left dist_nonneg).trans (hdt.trans ht.2)
      nlinarith [Real.sq_sqrt (abs_nonneg (p.2-q.2)), Real.sqrt_nonneg |p.2-q.2|]
    have lip : ‖v p - v q‖ ≤ B*d := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ (v (q.1,p.2)) _).trans
      unfold d distance
      rw [mul_add]
      exact add_le_add (space_bound hB h hp.2 hp.1 hq.1)
        ((time_bound ht0 hB h hq.1 hp.2 hq.2).trans (mul_le_mul_of_nonneg_left hr hB))
    have he : d^(1-α)*d^α = d := by
      rw [← Real.rpow_add_of_nonneg hd (sub_nonneg.mpr ha'.le) ha.le,sub_add_cancel,Real.rpow_one]
    apply lip.trans
    calc
      B*d = B*d^(1-α)*d^α := by rw [mul_assoc,he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
        (Real.rpow_le_rpow hd hdt (by linarith)) (by positivity) (by positivity)) (by positivity)
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hs p hp) (hs q hq)).trans
  calc
    B*T+B*T = 2*B*T^(1-α)*T^α := by
      rw [mul_assoc (2*B),← Real.rpow_add ht0,sub_add_cancel,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le hdt ha.le) (by positivity)

theorem zero_trace_interpolation : interpolation := by
  intro N V inst F g a ha ha'
  refine ⟨4,1-a,by norm_num,by linarith,?_⟩
  intro t ht u hu hz
  let J := Icc 0 t
  let b := fun j i => localNorm (M := N) (region g j) J 2 a (cutPath g u j i)
  have hb (j i) : b j i < ⊤ := by
    refine lt_of_le_of_lt ?_ hu.2.2.2.1
    unfold holderNorm
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
  have hc (j i) := component_interpolation (G := g) (j := j) (i := i) ht ha ha'
    (ENNReal.toReal_nonneg (a := b j i))
    ⟨hu.2.2.2.2 j i,(ENNReal.ofReal_toReal (hb j i).ne).ge⟩ hz
  have ht0 := ht.1
  have he : holderNorm g.atlas J 0 a u ≤
      ENNReal.ofReal (4 * t^(1-a)) * holderNorm g.atlas J 2 a u := by
    unfold holderNorm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_zero_eq]
    apply (add_le_add (hc j i).sup (hc j i).semi).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show 2 * (b j i).toReal * t^(1-a) + 2 * (b j i).toReal * t^(1-a) =
        4 * t^(1-a) * (b j i).toReal by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hb j i).ne]
    exact le_rfl
  have hn := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2.2.2.1.ne
    (a := ENNReal.ofReal (4 * t^(1-a)))
  refine ⟨⟨g.closed,ha,ha',he.trans_lt (lt_top_iff_ne_top.mpr hn),
    fun j i => regular_zero_iff.mpr ((hc j i).cont ha)⟩,?_⟩
  have h := ENNReal.toReal_mono hn he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  exact h

variable (G : Background E) (Q : QuasilinearData E) (F : Slice E) (z : Field E)

@[simp] lemma predictor_trace : predictor G Q F z 0 = z := by simp [predictor]

lemma predictor_velocity (ht : 0 < T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    timeDerivative (Icc 0 T) (predictor G Q F z) s =
      evolution G Q F (fun _ => z) 0 := by
  funext x
  let y := evolution G Q F (fun _ => z) 0 x
  have hd : HasDerivAt (fun r : ℝ => E.coord x x (predictor G Q F z r x))
      (E.coord x x y) s := by
    have h := ((hasDerivAt_id' s).smul_const (E.coord x x y)).const_add (E.coord x x (z x))
    have e (r : ℝ) (v : Vec E) : r • v = (r : K) • v := by
      funext i
      exact RCLike.real_smul_eq_coe_mul _ _
    simpa only [RCLike.ofReal_one,one_smul,predictor,Pi.add_apply,Pi.smul_apply,map_add,map_smul,
      e,y] using h
  unfold timeDerivative
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht s hs)]
  exact (E.coord x x).symm_apply_apply _

lemma residual_trace (ht : 0 < T) :
    residual G Q F (Icc 0 T) (predictor G Q F z) 0 = 0 := by
  rw [residual,Pi.sub_apply,predictor_velocity G Q F z ht (left_mem_Icc.mpr ht.le)]
  apply sub_eq_zero.mpr
  funext x
  simp only [evolution,predictor_trace]

variable {G Q F z}

lemma small_power {θ : ℝ} (hθ : 0 < θ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ, D * t^θ < ε := by
  have hc : Continuous (fun t : ℝ => D * t^θ) :=
    continuous_const.mul (Real.continuous_rpow_const hθ.le)
  have h := (Metric.continuousAt_iff.mp (hc.continuousAt (x := 0))) ε hε
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r/2,by positivity,?_⟩
  intro t ht
  have he := h (x := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; linarith [ht.2])
  simp only [Real.zero_rpow hθ.ne',mul_zero,Real.dist_eq,sub_zero] at he
  exact (le_abs_self _).trans_lt he

/-- On any uniform scale-two neighborhood from ScaleSmooth, the order-zero
differential on zero-trace variations has arbitrarily small operator norm. -/
lemma slice_small {J : Tower E} (ha : 0 < α) (ha' : α < 1)
    (hJ : ScaleSmooth G Q J α) {b : ℝ} (hb : 0 < b)
    {v : Path E} (hv : v ∈ Holder G.atlas (Icc 0 b) 2 α)
    (had : ∀ t ∈ Icc 0 b, admissible G Q t (v t)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Ioc 0 δ, ∀ u ∈ Holder G.atlas (Icc 0 t) 2 α,
      scaleNorm G.atlas (Icc 0 t) 2 α (u-v) < r →
      ∀ w ∈ Holder G.atlas (Icc 0 t) 2 α, w 0 = 0 →
      liftTower J 0 u [w] ∈ Holder G.atlas (Icc 0 t) 0 α ∧
      scaleNorm G.atlas (Icc 0 t) 0 α (liftTower J 0 u [w]) ≤
        ε * scaleNorm G.atlas (Icc 0 t) 2 α w := by
  obtain ⟨r,C,hr,hC,h⟩ := hJ 0 0 0 b hb v hv had
  obtain ⟨A,θ,_,hθ,hi⟩ := zero_trace_interpolation G α ha ha'
  refine ⟨r,hr,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := small_power hθ (C*A) hε
  refine ⟨min δ (min b 1),by positivity,?_⟩
  intro t ht u hu hn w hw hz
  obtain ⟨htδ,htb,ht1⟩ := (and_congr_right fun _ => le_min_iff).mp (le_min_iff.mp ht.2)
  obtain ⟨hw',he⟩ := hi t ⟨ht.1,ht1⟩ w hw hz
  obtain ⟨hm,hb'⟩ := (h 0 t le_rfl ht.1 htb u hu hn).2.1 w hw'
  refine ⟨hm,hb'.trans ((mul_le_mul_of_nonneg_left he hC.le).trans ?_)⟩
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs t ⟨ht.1,htδ⟩).le ENNReal.toReal_nonneg

lemma residual_small_of_bound {b D : ℝ} (hb : 0 < b) (ha : 0 < α) (ha' : α < 1)
    (h : ∀ T ∈ Ioc 0 b, let I := Icc 0 T
      let v := residual G Q F I (predictor G Q F z)
      v ∈ Holder G.atlas I 2 α ∧ scaleNorm G.atlas I 2 α v ≤ D) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ Ioc 0 δ,
      holderNorm G.atlas (Icc 0 T) 0 α
        (residual G Q F (Icc 0 T) (predictor G Q F z)) < ENNReal.ofReal ε := by
  obtain ⟨C,θ,hC,hθ,hi⟩ := zero_trace_interpolation G α ha ha'
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := small_power hθ (C*D) hε
  refine ⟨min δ (min b 1),by positivity,?_⟩
  intro t ht
  have ht0 := ht.1
  obtain ⟨htδ,htb,ht1⟩ := (and_congr_right fun _ => le_min_iff).mp (le_min_iff.mp ht.2)
  obtain ⟨hm,hn⟩ := h t ⟨ht0,htb⟩
  obtain ⟨hy,he⟩ := hi t ⟨ht0,ht1⟩ _ hm (residual_trace G Q F z ht0)
  apply (ENNReal.toReal_lt_toReal hy.2.2.2.1.ne ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hε.le]
  apply (he.trans (mul_le_mul_of_nonneg_left hn (by positivity))).trans_lt
  rw [mul_right_comm]
  exact hs t ⟨ht0,htδ⟩

lemma admissible_interval (hq : QuasilinearSystem G Q)
    (hv : ∀ t, E.SectionOn univ (w t)) (hz : admissible G Q 0 (w 0))
    (hc : ∀ a, ContinuousOn (fun p : M × ℝ => jet G.conn a p.2 (w p.2) p.1)
      (patch E a ×ˢ univ)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Icc 0 τ, admissible G Q t (w t) := by
  let S : Set (M × ℝ) := {p | jet G.conn p.1 p.2 (w p.2) p.1 ∈ Q.allowed p.1}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨x,t⟩ h
    have hx : (x,t) ∈ patch E x ×ˢ (univ : Set ℝ) :=
      ⟨⟨mem_extChartAt_source x,E.covers x⟩,trivial⟩
    have hn := ((Bundle.patch_open E x).prod (isOpen_univ (X := ℝ))).mem_nhds hx
    have he := ((hc x).continuousAt hn).preimage_mem_nhds ((hq.1 x).1.mem_nhds h)
    filter_upwards [hn,he] with p hp he'
    exact (hq.2 x p.1 hp.1 p.2 (w p.2) univ isOpen_univ trivial (hv p.2)).1.mp he'
  let := G.closed.1
  obtain ⟨U,V,_,hV,hU,h0,hsub⟩ := generalized_tube_lemma
    (isCompact_univ (X := M)) (isCompact_singleton (x := (0:ℝ))) ho
    (by rintro ⟨x,t⟩ ⟨_,ht⟩; change t = 0 at ht; subst t; exact hz x)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hV 0 (h0 rfl)
  refine ⟨r/2,by positivity,fun t ht x => hsub (a := (x,t)) ⟨hU trivial,hs ?_⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  linarith [ht.2]

/-- Rank zero and empty bases have no coordinate entries. The allowed
time interval still has to be found from openness of the jet domain. -/
lemma degenerate {N : Manifold} {V : Type} [RCLike V] {B : SmoothBundle N V}
    (g : Background B) (q : QuasilinearData B) (f : Slice B) (α : ℝ)
    (hq : QuasilinearSystem g q) (hf : SliceHypotheses g q α f)
    (z : Field B) (hz : B.SectionOn univ z) (had : admissible g q 0 z)
    (empty : IsEmpty N ∨ B.rank = 0) :
    let p := predictor g q f z
    ∃ C r τ : ℝ, 0 < C ∧ 0 < r ∧ 0 < τ ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ Ioc 0 δ,
      holderNorm g.atlas (Icc 0 T) 0 α (residual g q f (Icc 0 T) p) < ENNReal.ofReal ε) ∧
    ∀ T ∈ Ioc 0 τ,
      let I := Icc 0 T
      let H := Holder g.atlas I 2 α
      let Y := Holder g.atlas I 0 α
      let L := differential g q f I p
      let R := residual g q f I
      let ball := {u ∈ H | u 0 = z ∧ holderNorm g.atlas I 2 α (u-p) ≤ ENNReal.ofReal r}
      p ∈ ball ∧ (∀ u ∈ ball, (∀ t ∈ I, admissible g q t (u t)) ∧ R u ∈ Y) ∧
      (∀ w ∈ H, w 0 = 0 → L w ∈ Y ∧ ∀ t ∈ I, ∀ x,
        HasDerivAt (fun s : ℝ => B.coord x x (R (p + (s : V) • w) t x))
          (B.coord x x (L w t x)) 0) ∧
      (∀ h ∈ Y, ∃ w ∈ H, w 0 = 0 ∧ EqOn (L w) h I ∧
        holderNorm g.atlas I 2 α w ≤ ENNReal.ofReal C * holderNorm g.atlas I 0 α h ∧
        ∀ u ∈ H, u 0 = 0 → EqOn (L u) h I → EqOn u w I) ∧
      (∃ u ∈ ball, EqOn (R u) 0 I ∧ ∀ v ∈ ball, EqOn (R v) 0 I → EqOn v u I) := by
  have elim (x : N) (i : Fin B.rank) : False := by
    rcases empty with h|h
    · exact h.false x
    · have := i.isLt
      omega
  have eq (u v : Field B) : u = v := by
    funext x
    apply (B.coord x x).injective
    funext i
    exact (elim x i).elim
  have hc (a : N) : ContinuousOn (fun p : N × ℝ => jet g.conn a p.2 z p.1)
      (patch B a ×ˢ univ) := by
    have h : ContinuousOn (fun p : N × ℝ => chart a p.1) (patch B a ×ˢ univ) :=
      (continuousOn_extChartAt _).comp continuous_fst.continuousOn (fun _ hp => hp.1.1)
    apply (h.prodMk (continuous_snd.continuousOn.prodMk
      (continuousOn_const (c := ((0 : Vec B),(0 : Ix N → Vec B)))))).congr
    intro p _
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    exact Prod.ext (funext fun i => (elim a i).elim)
      (funext fun _ => funext fun i => (elim a i).elim)
  obtain ⟨τ,hτ,ht⟩ := admissible_interval (w := fun _ => z) hq (fun _ => hz) had hc
  have hn (I : Set ℝ) (k : ℕ) (v : Path B) : holderNorm g.atlas I k α v = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => (elim (g.atlas.center j) i).elim
  have hm (I : Set ℝ) (k : ℕ) (v : Path B) : v ∈ Holder g.atlas I k α :=
    ⟨g.closed,hf.1,hf.2.1,by rw [hn]; exact ENNReal.zero_lt_top,
      fun j i => (elim (g.atlas.center j) i).elim⟩
  have same (v u : Path B) (I : Set ℝ) : EqOn v u I := fun _ _ => eq _ _
  intro p
  refine ⟨1,1,τ,one_pos,one_pos,hτ,?_,?_⟩
  · intro ε hε
    refine ⟨1,one_pos,fun t _ => ?_⟩
    rw [hn]
    exact ENNReal.ofReal_pos.mpr hε
  intro t h I H Y L R ball
  have hp : p ∈ ball := ⟨hm _ _ _,eq _ _,by rw [hn]; exact zero_le⟩
  refine ⟨hp,?_,?_,?_,p,hp,same _ _ _,fun _ _ _ => same _ _ _⟩
  · intro u _
    refine ⟨fun s hs => ?_,hm _ _ _⟩
    rw [eq (u s) z]
    exact ht s ⟨hs.1,hs.2.trans h.2⟩
  · intro u _ _
    refine ⟨hm _ _ _,fun s _ x => ?_⟩
    have e (v : Field B) : B.coord x x (v x) = 0 := funext fun i => (elim x i).elim
    simp only [e]
    exact hasDerivAt_const _ _
  intro u _
  exact ⟨p,hm _ _ _,eq _ _,same _ _ _,by rw [hn]; exact zero_le,fun _ _ _ _ => same _ _ _⟩

open C06_04 C06_04.Continuation

lemma forcing_add {u v : Path E} {a b : ℝ}
    (hu : ForcingBound G I α a u) (hv : ForcingBound G I α b v) :
    ForcingBound G I α (a+b) (u+v) := by
  intro j i
  have he : entry G (u+v) j i = entry G u j i + entry G v j i := by
    funext p
    simp only [entry,component,Pi.add_apply,map_add,mul_add]
  rw [he]
  have h := hu j i
  have k := hv j i
  refine ⟨add_nonneg h.pos k.pos, fun p hp =>
    (norm_add_le _ _).trans (add_le_add (h.size p hp) (k.size p hp)),?_⟩
  intro p hp q hq
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.diff p hp q hq) (k.diff p hp q hq))

lemma forcing_zero {u : Path E} (hu : ForcingBound G I α 0 u) : EqOn u 0 I := by
  intro t ht
  funext x
  obtain ⟨j,hj,hx⟩ := active G x
  apply (E.coord (G.atlas.center j) x).injective
  funext i
  have h := norm_le_zero_iff.mp ((hu j i).size (chart (G.atlas.center j) x,t)
    ⟨⟨x,⟨hx,trivial⟩,rfl⟩,ht⟩)
  rw [entry_at G u j i hx] at h
  simpa only [Pi.zero_apply,map_zero] using
    (mul_eq_zero.mp h).resolve_left (RCLike.ofReal_ne_zero.mpr hj.ne')

lemma forcing_transport {u v : Path E} {R : ℝ} (h : ForcingBound G I α R u)
    (he : EqOn v u I) : ForcingBound G I α R v := by
  intro j i
  apply (h j i).restrict_eq (Subset.refl _)
  intro p hp
  simp only [entry,he hp.2]

variable {A : LinearData E} {l L : ℝ}

/-- Solve on the forcing space. The local inverse is measured against
componentwise forcing bounds, so no completeness of the space of total
paths with its degenerate slab norm is required. -/
lemma perturb_inverse (ht : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    {C ε : ℝ} (_hc : 0 < C) (hε : 0 < ε) (hs : ε*C ≤ 1/2)
    (solve : ∀ f ∈ Holder G.atlas (Icc 0 T) 0 α,
      ∃ w, Solution G (Icc 0 T) α A f 0 w)
    (est : ∀ (f w : Path E) (R : ℝ), 0 ≤ R → ForcingBound G (Icc 0 T) α R f →
      Solution G (Icc 0 T) α A f 0 w → scaleNorm G.atlas (Icc 0 T) 2 α w ≤ C*R)
    (D : Path E → Path E)
    (hd : ∀ w ∈ Holder G.atlas (Icc 0 T) 2 α, w 0 = 0 →
      ForcingBound G (Icc 0 T) α (ε * scaleNorm G.atlas (Icc 0 T) 2 α w) (D w))
    (hsub : ∀ u ∈ Holder G.atlas (Icc 0 T) 2 α, ∀ v ∈ Holder G.atlas (Icc 0 T) 2 α, EqOn (D u - D v) (D (u-v)) (Icc 0 T)) :
    ∀ f ∈ Holder G.atlas (Icc 0 T) 0 α,
      ∃ w, Solution G (Icc 0 T) α A (f + D w) 0 w ∧
        scaleNorm G.atlas (Icc 0 T) 2 α w ≤ 2*C*scaleNorm G.atlas (Icc 0 T) 0 α f ∧
        ∀ v, Solution G (Icc 0 T) α A (f + D v) 0 v → EqOn v w (Icc 0 T) := by
  intro f hf
  let I := Icc 0 T
  let Y := Holder G.atlas I 0 α
  choose u hu using fun g : ↥Y => solve g.val g.property
  have hF := bound_of_holder hf
  let Φ : ↥Y → ↥Y := fun g =>
    ⟨f + D (u g),(forcing_add hF (hd _ (hu g).1 (hu g).2.1)).holder ha.1 ha.2.1⟩
  have con (g k : ↥Y) (R : ℝ) (hR : 0 ≤ R) (hr : ForcingBound G I α R (g.val-k.val)) :
      ForcingBound G I α (R*(1/2)) ((Φ g).val-(Φ k).val) := by
    have h := solution_difference ht ha (hu g) (hu k)
    have hb := est _ _ R hR hr h
    have he : (Φ g).val-(Φ k).val = D (u g)-D (u k) := add_sub_add_left_eq_sub _ _ _
    rw [he]
    intro j i
    apply (forcing_transport (hd _ h.1 h.2.1) (hsub _ (hu g).1 _ (hu k).1) j i).mono
    linarith [mul_le_mul_of_nonneg_left hb hε.le,mul_le_mul_of_nonneg_right hs hR]
  obtain ⟨g,hg⟩ := forcing_fixed_point (uniqueDiffOn_Icc ht) ha.1 ha.2.1 Φ con
  have hw : Solution G I α A (f + D (u g)) 0 (u g) :=
    ⟨(hu g).1,(hu g).2.1,fun s h => ((hu g).2.2 s h).trans (hg h).symm⟩
  have hn (w : Path E) : 0 ≤ scaleNorm G.atlas I 2 α w := ENNReal.toReal_nonneg
  refine ⟨u g,hw,?_,?_⟩
  · have he := est _ _ _ (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hε.le (hn _)))
      (forcing_add hF (hd _ hw.1 hw.2.1)) hw
    unfold I at *
    unfold scaleNorm at *
    linarith [mul_le_mul_of_nonneg_right hs (hn (u g))]
  intro v hv
  have he := solution_difference ht ha hv hw
  have hb := hd _ he.1 he.2.1
  have eq : f + D v - (f + D (u g)) = D v - D (u g) := add_sub_add_left_eq_sub _ _ _
  rw [eq] at he
  have hle := est _ _ _ (mul_nonneg hε.le (hn _)) (forcing_transport hb (hsub _ hv.1 _ hw.1)) he
  have hzero : scaleNorm G.atlas I 2 α (v-u g) = 0 := by
    unfold I at *
    linarith [mul_le_mul_of_nonneg_right hs (hn (v-u g)),hn (v-u g)]
  rw [hzero,mul_zero] at hb
  have heq := forcing_zero (forcing_transport hb (hsub _ hv.1 _ hw.1))
  apply uniqueness ht ha _ hw
  refine ⟨hv.1,hv.2.1,?_⟩
  intro s h
  have e := heq h
  simp only [Pi.sub_apply,Pi.zero_apply,sub_eq_zero] at e
  rw [hv.2.2 s h,Pi.add_apply,Pi.add_apply,e]

lemma slice_sub {J : Tower E} (hJ : Multilinear G J Q) {p : Path E}
    (hp : ∀ t ∈ I, admissible G Q t (p t)) (v w : Path E) :
    EqOn (liftTower J 0 p [v] - liftTower J 0 p [w]) (liftTower J 0 p [v-w]) I := by
  intro t ht
  have h := hJ 0 t (p t) (hp t ht) [] [] (v t) (w t) (-1)
  simpa [liftTower,sub_eq_add_neg] using h.symm

/-- The local linear differential may be any scalar-principal system
with the indicated bounds. The time cut-off is independent of this choice. -/
theorem uniform_slice_inverse {J : Tower E} (ha : 0 < α) (ha' : α < 1)
    (hJ : ScaleSmooth G Q J α) (hm : Multilinear G J Q)
    {b H : ℝ} (hb : 0 < b) (hH : 0 ≤ H) (hl : 0 < l) (hlL : l ≤ L)
    {p : Path E} (hp : p ∈ Holder G.atlas (Icc 0 b) 2 α)
    (had : ∀ t ∈ Icc 0 b, admissible G Q t (p t)) :
    ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧ ∀ t ∈ Ioc 0 τ,
      let I := Icc 0 t
      let D := fun w => liftTower J 0 p [w]
      ∀ A : LinearData E, LinearSystem G I α l L A →
      coefficientNorm G.atlas I α A ≤ ENNReal.ofReal H →
      ∀ f ∈ Holder G.atlas I 0 α,
        ∃ w, Solution G I α A (f + D w) 0 w ∧
          holderNorm G.atlas I 2 α w ≤ ENNReal.ofReal C * holderNorm G.atlas I 0 α f ∧
          ∀ v, Solution G I α A (f + D v) 0 v → EqOn v w I := by
  obtain ⟨B,hB,est⟩ := a_priori G α l L H b hH hb
  obtain ⟨_,_,solve⟩ := parabolic_estimate G α l L H b ha ha' hl hlL hH hb
  have hf : 0 ≤ costFactor G := by unfold costFactor; positivity
  let C := B * costFactor G + 1
  have hc : 0 < C := by unfold C; positivity
  let ε := 1/2/C
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨r,hr,hsmall⟩ := slice_small ha ha' hJ hb hp had
  obtain ⟨δ,hδ,hs⟩ := hsmall ε hε
  refine ⟨2*C,min δ b,by positivity,by positivity,?_⟩
  intro t ht I D A hA hnorm f hfo
  obtain ⟨hd,htb⟩ := le_min_iff.mp ht.2
  have hi : t ∈ Ioc 0 b := ⟨ht.1,htb⟩
  have sub : I ⊆ Icc 0 b := Icc_subset_Icc_right htb
  have hp' := (restrict_holder (uniqueDiffOn_Icc hb) (uniqueDiffOn_Icc ht.1) sub hp).1
  obtain ⟨hz,ez⟩ := zero_holder G I 2 ha ha'
  have hnear : scaleNorm G.atlas I 2 α (p-p) < r := by
    rw [scaleNorm,sub_self,ez,ENNReal.toReal_zero]
    exact hr
  have ds (w) (hw : w ∈ Holder G.atlas I 2 α) (hw0 : w 0 = 0) :
      ForcingBound G I α (ε * scaleNorm G.atlas I 2 α w) (D w) := by
    obtain ⟨hy,he⟩ := hs t ⟨ht.1,hd⟩ p hp' hnear w hw hw0
    exact fun j i => (bound_of_holder hy j i).mono he
  have solv (g) (hg : g ∈ Holder G.atlas I 0 α) : ∃ w, Solution G I α A g 0 w := by
    obtain ⟨w,hw,_⟩ := solve t hi A hA hnorm g hg 0 hz
    exact ⟨w,hw⟩
  have apr (g w : Path E) (R : ℝ) (hR : 0 ≤ R) (hg : ForcingBound G I α R g)
      (hw : Solution G I α A g 0 w) : scaleNorm G.atlas I 2 α w ≤ C * R := by
    have e := est t hi A hA hnorm g (hg.holder ha ha') 0 hz w hw
    change holderNorm G.atlas I 2 α w ≤ ENNReal.ofReal B *
      (holderNorm G.atlas I 0 α g + holderNorm G.atlas I 2 α 0) at e
    rw [ez,add_zero] at e
    have en := e.trans (mul_le_mul_right (hg.norm_le ha) _)
    rw [← ENNReal.ofReal_mul hB.le] at en
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top en
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    apply hh.trans
    unfold C
    linarith
  have he : ε*C ≤ 1/2 := (div_mul_cancel₀ _ hc.ne').le
  obtain ⟨w,hw,hn,hu⟩ := perturb_inverse ht.1 hA hc hε he solv apr D ds
    (fun u _ v _ => slice_sub hm (fun s h => had s (sub h)) u v) f hfo
  refine ⟨w,hw,?_,hu⟩
  have hh := ENNReal.ofReal_le_ofReal hn
  rwa [scaleNorm,scaleNorm,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hw.1.2.2.2.1.ne,ENNReal.ofReal_toReal hfo.2.2.2.1.ne] at hh


/-- Completeness on a closed componentwise forcing ball. -/
lemma forcing_ball_fixed_point {R : ℝ} (hR : 0 ≤ R)
    (Φ : Path E → Path E)
    (maps : ∀ u, ForcingBound G I α R u → ForcingBound G I α R (Φ u))
    (con : ∀ u, ForcingBound G I α R u → ∀ v, ForcingBound G I α R v →
      ∀ r : ℝ, 0 ≤ r → ForcingBound G I α r (u-v) →
        ForcingBound G I α (r*(1/2)) (Φ u-Φ v)) :
    ∃ g, ForcingBound G I α R g ∧ EqOn (Φ g) g I := by
  let u := fun n : ℕ => Φ^[n] 0
  have step (n : ℕ) : u (n+1) = Φ (u n) := Function.iterate_succ_apply' Φ n _
  have zero (j i p) : entry G (0 : Path E) j i p = 0 := by simp [entry,component]
  have mem (n : ℕ) : ForcingBound G I α R (u n) := by
    induction n with
    | zero =>
      change ForcingBound G I α R 0
      intro j i
      refine ⟨hR,fun p _ => ?_,fun p _ q _ => ?_⟩
      · simpa only [zero,norm_zero] using hR
      rw [zero,zero,sub_self,norm_zero]
      exact mul_nonneg hR (Real.rpow_nonneg (distance_nonneg _ _) _)
    | succ n ih => exact (step n).symm ▸ maps _ ih
  have diff (n : ℕ) : ForcingBound G I α (R*(1/2)^n) (u n - u (n+1)) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      intro j i
      have h := mem 1 j i
      change HB _ _ _ _ _ (entry G (0 - u 1) j i)
      refine ⟨hR,fun p hp => ?_,fun p hp q hq => ?_⟩
      · rw [entry_sub,zero,zero_sub,norm_neg]
        exact h.size p hp
      rw [entry_sub,entry_sub,zero,zero,zero_sub,zero_sub,← neg_sub',norm_neg]
      exact h.diff p hp q hq
    | succ n ih =>
      have h := con _ (mem n) _ (mem (n+1)) _ (by positivity) ih
      rwa [← step,← step,mul_assoc,← pow_succ] at h
  obtain ⟨g,lim,hg⟩ := geometric_limit hR diff
  have mg : ForcingBound G I α R g := by
    intro j i
    refine ⟨hR,fun p hp => ?_,fun p hp q hq => ?_⟩
    · exact le_of_tendsto (lim j i p hp).norm (Eventually.of_forall fun n => (mem n j i).size p hp)
    exact le_of_tendsto ((lim j i p hp).sub (lim j i q hq)).norm
      (Eventually.of_forall fun n => (mem n j i).diff p hp q hq)
  have bound (n : ℕ) : ForcingBound G I α (2*R*(1/2)^n*(1/2) + 2*R*(1/2)^(n+1))
      (g - Φ g) := by
    have h := con _ (mem n) _ mg _ (by positivity) (hg n)
    rw [← step] at h
    intro j i
    have eq : entry G (g - Φ g) j i =
        entry G (u (n+1) - Φ g) j i - entry G (u (n+1) - g) j i := by
      funext p
      simp only [Pi.sub_apply,entry_sub]
      abel
    rw [eq]
    exact bound_sub (h j i) (hg _ j i)
  have hl : Tendsto (fun n : ℕ => 2*R*(1/2)^n*(1/2) + 2*R*(1/2)^(n+1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul (2*R)
    simpa using (h.mul_const (1/2:ℝ)).add (h.comp (tendsto_add_atTop_nat 1))
  have eq : ForcingBound G I α 0 (g - Φ g) := by
    intro j i
    refine ⟨le_rfl,fun p hp => ?_,fun p hp q hq => ?_⟩
    · exact ge_of_tendsto hl (Eventually.of_forall fun n => (bound n j i).size p hp)
    exact ge_of_tendsto (hl.mul_const _) (Eventually.of_forall fun n => (bound n j i).diff p hp q hq)
  refine ⟨g,mg,fun t ht => ?_⟩
  exact (sub_eq_zero.mp (show g t - Φ g t = 0 from forcing_zero eq ht)).symm


/-- A local right inverse S parameterizes the corrections by their linear
forcing. On a ball of forcing radius b, the Taylor error must lose at
most half the input difference.
-/
lemma solve_by_correction {b r : ℝ} (hb : 0 ≤ b) (_hr : 0 ≤ r)
    (p : Path E) (z : Field E) (R S : Path E → Path E)
    (hp : p ∈ Holder G.atlas I 2 α) (hz : p 0 = z)
    (hsmall : ForcingBound G I α (b/2) (0 - R p))
    (hS : ∀ f, ForcingBound G I α b f →
      p + S f ∈ Holder G.atlas I 2 α ∧ S f 0 = 0 ∧
      holderNorm G.atlas I 2 α (p + S f - p) ≤ ENNReal.ofReal r)
    (hzero : S 0 = 0)
    (htaylor : ∀ f, ForcingBound G I α b f → ∀ g, ForcingBound G I α b g →
      ∀ d : ℝ, 0 ≤ d → ForcingBound G I α d (f-g) →
      ForcingBound G I α (d*(1/2)) ((f-g) - (R (p + S f) - R (p + S g)))) :
    ∃ u ∈ Holder G.atlas I 2 α, u 0 = z ∧
      holderNorm G.atlas I 2 α (u-p) ≤ ENNReal.ofReal r ∧ EqOn (R u) 0 I := by
  let Φ := fun f => f - R (p + S f)
  have con (f) (hf : ForcingBound G I α b f) (g) (hg : ForcingBound G I α b g)
      (d : ℝ) (hd : 0 ≤ d) (hfg : ForcingBound G I α d (f-g)) :
      ForcingBound G I α (d*(1/2)) (Φ f-Φ g) := by
    unfold Φ
    rw [sub_sub_sub_comm]
    exact htaylor f hf g hg d hd hfg
  have h0 : ForcingBound G I α b 0 := by
    have h := bound_of_holder (zero_holder G I 0 hp.2.1 hp.2.2.1).1
    rw [scaleNorm,(zero_holder G I 0 hp.2.1 hp.2.2.1).2,ENNReal.toReal_zero] at h
    exact fun j i => (h j i).mono hb
  have maps (f) (hf : ForcingBound G I α b f) : ForcingBound G I α b (Φ f) := by
    have h := con f hf 0 h0 b hb (by rwa [sub_zero])
    have hbase : ForcingBound G I α (b/2) (Φ 0) := by
      unfold Φ
      rwa [hzero,add_zero]
    have he := forcing_add h hbase
    rwa [sub_add_cancel,show b*(1/2)+b/2=b by ring] at he
  obtain ⟨f,hf,he⟩ := forcing_ball_fixed_point hb Φ maps con
  obtain ⟨hm,hz',hn⟩ := hS f hf
  refine ⟨_,hm,by rw [Pi.add_apply,hz',add_zero,hz],hn,?_⟩
  intro t ht
  have h : f t - R (p + S f) t = f t := he ht
  exact sub_eq_self.mp h

lemma uniqueness_by_correction {u v : Path E} (R L : Path E → Path E)
    (hu : EqOn (R u) 0 I) (hv : EqOn (R v) 0 I)
    (hmem : L (u-v) ∈ Holder G.atlas I 0 α)
    (hinj : EqOn (L (u-v)) 0 I → EqOn u v I)
    (htaylor : ∀ d : ℝ, 0 ≤ d → ForcingBound G I α d (L (u-v)) →
      ForcingBound G I α (d*(1/2)) (L (u-v) - (R u - R v))) :
    EqOn u v I := by
  let b := scaleNorm G.atlas I 0 α (L (u-v))
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have bound (n : ℕ) : ForcingBound G I α (b*(1/2)^n) (L (u-v)) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact bound_of_holder hmem
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      apply forcing_transport (htaylor _ (by positivity) ih)
      intro t ht
      simp only [Pi.sub_apply,hu ht,hv ht,sub_self,sub_zero]
  have hl : Tendsto (fun n : ℕ => b*(1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul b
  apply hinj
  apply forcing_zero (G := G) (α := α)
  intro j i
  refine ⟨le_rfl,fun p hp => ?_,fun p hp q hq => ?_⟩
  · exact ge_of_tendsto hl (Eventually.of_forall fun n => (bound n j i).size p hp)
  exact ge_of_tendsto (hl.mul_const _) (Eventually.of_forall fun n => (bound n j i).diff p hp q hq)

open scoped ContDiff

lemma spatial_smooth {D : Set (X M)} (ho : IsOpen D) (hi : UniqueDiffOn ℝ I)
    {f : X M × ℝ → K} (hf : ContDiffOn ℝ ∞ f (D ×ˢ I)) (e : X M) :
    ContDiffOn ℝ ∞ (fun p : X M × ℝ => fderiv ℝ (fun x => f (x,p.2)) p.1 e) (D ×ˢ I) := by
  apply ((hf.fderivWithin (ho.uniqueDiffOn.prod hi) (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply
    (contDiffOn_const (c := (e,(0:ℝ))))).congr
  intro p hp
  have h := (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have he := h.comp_hasFDerivAt p.1 ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk
    (hasFDerivAt_const p.2 p.1)) (by
      filter_upwards [ho.mem_nhds hp.1] with x hx using ⟨hx,hp.2⟩)
  exact DFunLike.congr_fun he.fderiv e

lemma smooth_const (hz : E.SectionOn univ z) (I : Set ℝ) :
    SmoothPath I (fun _ => z) := by
  intro a
  apply contDiffOn_pi.mpr
  intro i
  have hd : ∀ y ∈ domain E a univ, y ∈ (chart a).target ∧ (chart a).symm y ∈ E.patch a := by
    rintro _ ⟨x,hx,rfl⟩
    rw [(chart a).left_inv hx.1.1]
    exact ⟨(chart a).map_source hx.1.1,hx.1.2⟩
  have he := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
    (fun y (hy : y ∈ domain E a univ) => (hd y hy).1)
  exact ((hz a i).comp he (fun y hy => ⟨trivial,(hd y hy).2⟩)).contDiffOn.comp
    contDiffOn_fst (fun _ hp => hp.1)

lemma smooth_affine {y : Field E} (hz : E.SectionOn univ z) (hy : E.SectionOn univ y)
    (I : Set ℝ) : SmoothPath I (fun t => z + (t : K) • y) := by
  intro a
  have ht : ContDiffOn ℝ ∞ (fun p : X M × ℝ => (p.2 : K)) (domain E a univ ×ˢ I) :=
    (RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn contDiffOn_snd
  apply ((smooth_const hz I a).add (ht.smul (smooth_const hy I a))).congr
  intro p _
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  rfl

lemma smooth_slice (hw : SmoothPath I w) {t : ℝ} (ht : t ∈ I) :
    E.SectionOn univ (w t) := by
  intro b i x hx
  let U := patch E x ∩ E.patch b
  have ho : IsOpen U := by
    unfold U patch chart
    rw [extChartAt_source]
    exact ((chartAt _ x).open_source.inter (E.opened x)).inter (E.opened b)
  have hn : x ∈ U := ⟨⟨mem_extChartAt_source x,E.covers x⟩,hx.2⟩
  have hc : ContMDiffOn M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart x) U := by
    apply ContMDiffOn.mono _ (show U ⊆ (chart x).source from fun _ hy => hy.1.1)
    rw [show (chart x).source = _ from extChartAt_source (I := M.model) x]
    exact contMDiffOn_extChartAt
  have h (k : Fin E.rank) : ScalarOn M U (fun y =>
      E.coord b y ((E.coord x y).symm (Pi.single k 1)) i * E.coord x y (w t y) k) := by
    have hs := (contDiffOn_pi.mp (hw x) k).comp
      ((contDiffOn_id (s := domain E x univ)).prodMk (contDiffOn_const (c := t)))
      (fun _ hy => ⟨hy,ht⟩)
    have hy : ScalarOn M U (fun y => E.coord x y (w t y) k) := by
      refine (hs.contMDiffOn.comp hc (fun y hy => ⟨y,⟨hy.1,trivial⟩,rfl⟩)).congr ?_
      intro y hy
      exact congrArg (fun a => E.coord x a (w t a) k) ((chart x).left_inv hy.1.1).symm
    exact (show ContDiff ℝ ∞ (fun p : K × K => p.1 * p.2) by fun_prop).contMDiff.comp_contMDiffOn
      (((E.transition b x (Pi.single k 1) i).mono
        (show U ⊆ _ from fun _ hy => ⟨hy.2,hy.1.2⟩)).prodMk_space hy)
  have he : ScalarOn M U (fun y => E.coord b y (w t y) i) :=
    (contMDiffOn_finsetSum (t := Finset.univ) (fun k _ => h k)).congr
      (fun y _ => frame_expansion b x y _ i)
  exact (he.contMDiffAt (ho.mem_nhds hn)).contMDiffWithinAt

open Bundle
open QuasiChartTransfer (chartJet chartSecond frozen lin frozen_at raw_regular localError)

lemma smooth_jets (G : Background E) (hi : UniqueDiffOn ℝ I) (hw : SmoothPath I w) (a : M) :
    ContDiffOn ℝ ∞ (chartJet G a w) (domain E a univ ×ˢ I) ∧
    ∀ i j u, ContDiffOn ℝ ∞ (chartSecond G a w i j u) (domain E a univ ×ˢ I) := by
  let D := domain E a univ
  let S := D ×ˢ I
  have ho : IsOpen D := domain_open G.closed _
  obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law G a
  let W := correction (connMatrix G a) Γ
  have hW : ChartFormula G a W := formula_of_laws (frame_law G a) hΓ
  have hf (u) : ContDiffOn ℝ ∞ (fun p : X M × ℝ => localField a (w p.2) u p.1) S :=
    contDiffOn_pi.mp (hw a) u
  have h1 (i u) : ContDiffOn ℝ ∞
      (fun p : X M × ℝ => spatialPartial a (w p.2) p.1 i u) S :=
    spatial_smooth ho hi (hf u) _
  have h2 (i j u) : ContDiffOn ℝ ∞
      (fun p : X M × ℝ => d2 (M := M) (localField a (w p.2) u) p.1 i j) S :=
    spatial_smooth ho hi (h1 j u) _
  have he (p : X M × ℝ) (hp : p ∈ S) : Expansion a W (w p.2) p.1 G := by
    apply hW.2 _ hp.1
    intro i
    have h := (hf i).comp ((contDiffOn_id (s := D)).prodMk (contDiffOn_const (c := p.2)))
      (fun _ hy => ⟨hy,hp.2⟩)
    exact (h.contDiffAt (ho.mem_nhds hp.1)).of_le (by simp)
  have pull {g : X M → K} (h : ContDiffOn ℝ ∞ g D) :
      ContDiffOn ℝ ∞ (fun p : X M × ℝ => g p.1) S :=
    h.comp contDiffOn_fst (fun _ hp => hp.1)
  constructor
  · have hs : ContDiffOn ℝ ∞ (fun p : X M × ℝ => chart a ((chart a).symm p.1)) S :=
      contDiffOn_fst.congr (fun p hp => (chart a).right_inv (domain_target hp.1).1)
    refine hs.prodMk (contDiffOn_snd.prodMk ((hw a).prodMk (contDiffOn_pi.mpr ?_)))
    intro i
    apply contDiffOn_pi.mpr
    intro u
    exact ((h1 i u).add (ContDiffOn.sum (fun k _ =>
      (pull (hW.1.1 i u k)).mul (hf k)))).congr (fun p hp => (he p hp).1 i u)
  intro i j u
  exact (((h2 i j u).add (ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ =>
    (pull (hW.1.2.1 i j k u l)).mul (h1 k l))))).add
      (ContDiffOn.sum (fun l _ => (pull (hW.1.2.2 i j u l)).mul (hf l)))).congr
        (fun p hp => (he p hp).2 i j u)


lemma short_admissible (hq : QuasilinearSystem G Q) (hw : SmoothPath univ w)
    (had : admissible G Q 0 (w 0)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Icc 0 τ, admissible G Q t (w t) := by
  apply admissible_interval hq (fun t => smooth_slice hw (mem_univ t)) had
  intro a
  have h := (smooth_jets G uniqueDiffOn_univ hw a).1.continuousOn
  have he : ContinuousOn (fun p : M × ℝ => (chart a p.1,p.2)) (patch E a ×ˢ univ) :=
    ((continuousOn_extChartAt _).comp continuous_fst.continuousOn
      (fun _ hp => hp.1.1)).prodMk continuous_snd.continuousOn
  apply (h.comp he (fun p hp => ⟨⟨p.1,⟨hp.1,trivial⟩,rfl⟩,trivial⟩)).congr
  intro p hp
  exact congrArg (jet G.conn a p.2 (w p.2)) ((chart a).left_inv hp.1.1).symm

lemma smooth_evolution (hq : QuasilinearSystem G Q) (hf : SliceHypotheses G Q α F)
    (ht : 0 < T) (hw : SmoothPath (Icc 0 T) w)
    (had : ∀ t ∈ Icc 0 T, admissible G Q t (w t)) :
    SmoothPath (Icc 0 T) (evolution G Q F w) := by
  obtain ⟨_,_,J,hF,_,_,hJ⟩ := hf
  have hslice : SmoothPath (Icc 0 T) (fun t => F t (w t)) := by
    rw [show (fun t => F t (w t)) = liftTower J 0 w [] from funext fun t => (hF t (w t)).symm]
    exact (hJ 0 T ht w hw had 0 [] (by simp)).1
  intro a
  let S := domain E a univ ×ˢ Icc 0 T
  have law (p : X M × ℝ) (hp : p ∈ S) :=
    hq.2 a ((chart a).symm p.1) (domain_target hp.1).2 p.2 (w p.2)
      univ isOpen_univ trivial (smooth_slice hw hp.2)
  have hm : MapsTo (chartJet G a w) S (Q.allowed a) :=
    fun p hp => (law p hp).1.mpr (had p.2 hp.2 _)
  obtain ⟨hj,hs⟩ := smooth_jets G (uniqueDiffOn_Icc ht) hw a
  have hA := (hq.1 a).2.2.1.comp hj hm
  have hB := (hq.1 a).2.2.2.comp hj hm
  have h (i j : Ix M) : ContDiffOn ℝ ∞
      (fun p => (Q.A a (chartJet G a w p) i j : K)) S :=
    (RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn
      (contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j)
  apply contDiffOn_pi.mpr
  intro u
  refine (((ContDiffOn.sum (s := Finset.univ) (fun i _ => ContDiffOn.sum (s := Finset.univ) (fun j _ =>
    (h i j).mul (hs i j u)))).add (contDiffOn_pi.mp hB u)).add
      (contDiffOn_pi.mp (hslice a) u)).congr ?_
  intro p hp
  unfold evolution
  rw [← (law p hp).2 (hm hp)]
  simp only [quasiAt,Systems.principal,map_add,map_sum,map_smul,LinearEquiv.apply_symm_apply,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,chartSecond,chartJet,Function.comp_apply]

lemma smooth_initial_speed (hq : QuasilinearSystem G Q) (hf : SliceHypotheses G Q α F)
    (hz : E.SectionOn univ z) (had : admissible G Q 0 z) :
    E.SectionOn univ (evolution G Q F (fun _ => z) 0) := by
  obtain ⟨t,ht,h⟩ := short_admissible hq (smooth_const hz univ) had
  exact smooth_slice (smooth_evolution hq hf ht (smooth_const hz _) h) (left_mem_Icc.mpr ht.le)

lemma smooth_predictor (hq : QuasilinearSystem G Q) (hf : SliceHypotheses G Q α F)
    (hz : E.SectionOn univ z) (had : admissible G Q 0 z) :
    ∃ t : ℝ, 0 < t ∧
      (∀ s ∈ Icc 0 t, admissible G Q s (predictor G Q F z s)) ∧
      SmoothPath (Icc 0 t) (predictor G Q F z) ∧
      SmoothPath (Icc 0 t) ((fun _ => evolution G Q F (fun _ => z) 0) -
        evolution G Q F (predictor G Q F z)) := by
  have hy := smooth_initial_speed hq hf hz had
  have hp (I : Set ℝ) : SmoothPath I (predictor G Q F z) := smooth_affine hz hy I
  obtain ⟨t,ht,h⟩ := short_admissible hq (hp univ) (by simpa [predictor] using had)
  refine ⟨t,ht,h,hp _,?_⟩
  intro a
  apply ((smooth_const hy _ a).sub (smooth_evolution hq hf ht (hp _) h a)).congr
  intro p _
  simp only [Pi.sub_apply,map_sub]


lemma smooth_cut_lipschitz (G : Background E) (ht : 0 < T)
    (hw : SmoothPath (Icc 0 T) w) (j : Fin G.atlas.count) (i : Fin E.rank) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ region G j ×ˢ Icc 0 T, ∀ q ∈ region G j ×ˢ Icc 0 T,
      ‖cutPath G w j i p - cutPath G w j i q‖ ≤ C * dist p q := by
  classical
  let a := G.atlas.center j
  let D := region G j
  let S := (univ : Set (X M)) ×ˢ Icc 0 T
  let f := cutPath G w j i
  let g := fun p : X M × ℝ => D.indicator (fun x => f (x,p.2)) p.1
  have ho : IsOpen D := domain_open G.closed _
  have he : ContDiffOn ℝ ∞ f (D ×ˢ Icc 0 T) := by
    have hs := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
      (fun y (hy : y ∈ D) => (domain_target hy).1)
    have hc := ((G.atlas.smooth j).comp hs (mapsTo_univ _ _)).contDiffOn
    exact ((RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn
      (hc.comp contDiffOn_fst (fun _ hp => hp.1))).mul (contDiffOn_pi.mp (hw a) i)
  have eq (p : X M × ℝ) (hp : p.1 ∈ D) : g p = f p := indicator_of_mem hp _
  have outside (p : X M × ℝ) (hp : p.1 ∉ core G.atlas j) : g =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [((core_compact G j).isClosed.isOpen_compl.preimage
      (continuous_fst (Y := ℝ))).mem_nhds hp] with q hq
    by_cases h : q.1 ∈ D
    · exact (eq q h).trans (component_off_core G j h hq _ _)
    exact indicator_of_notMem h _
  have hg : ContDiffOn ℝ ∞ g S := by
    intro p hp
    by_cases h : p.1 ∈ D
    · have hn : D ×ˢ Icc 0 T ∈ 𝓝[S] p :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨_,(ho.preimage continuous_fst).mem_nhds h,fun _ hx => ⟨hx.1,hx.2.2⟩⟩
      apply ((he p ⟨h,hp.2⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq _ (eq p h)
      filter_upwards [hn] with q hq using eq q hq.1
    have hn : p.1 ∉ core G.atlas j := by
      rintro ⟨x,hx,heq⟩
      exact h ⟨x,⟨G.atlas.subordinate j hx,trivial⟩,heq⟩
    exact contDiffWithinAt_const.congr_of_eventuallyEq
      ((outside p hn).filter_mono nhdsWithin_le_nhds) (outside p hn).eq_of_nhds
  have hd := (hg.fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc ht))
    (by simp : (0 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuousOn
  obtain ⟨B,hB⟩ := ((core_compact G j).prod isCompact_Icc).exists_bound_of_continuousOn
    (hd.mono (prod_mono (subset_univ _) (Subset.refl _)))
  have hb (p) (hp : p ∈ S) : ‖fderivWithin ℝ g S p‖ ≤ |B|+1 := by
    by_cases h : p.1 ∈ core G.atlas j
    · exact (hB p ⟨h,hp.2⟩).trans (by linarith [le_abs_self B])
    rw [((outside p h).filter_mono (nhdsWithin_le_nhds (s := S))).fderivWithin_eq
      (outside p h).eq_of_nhds,fderivWithin_const_apply]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    simp only [zero_apply,norm_zero]
    positivity
  refine ⟨|B|+1,by positivity,?_⟩
  intro p hp q hq
  have H := (convex_univ.prod (convex_Icc (0:ℝ) T)).norm_image_sub_le_of_norm_fderivWithin_le
    (hg.differentiableOn (by simp)) hb (show q ∈ S from ⟨trivial,hq.2⟩)
      (show p ∈ S from ⟨trivial,hp.2⟩)
  rw [dist_eq_norm]
  rwa [eq p hp.1,eq q hq.1] at H

lemma parabolic_dist_control {p q : X M × ℝ} (hd : distance (M := M) p q ≤ 1) :
    dist p q ≤ distance (M := M) p q := by
  rw [Prod.dist_eq,Real.dist_eq]
  have h : Real.sqrt |p.2-q.2| ≤ distance (M := M) p q := le_add_of_nonneg_left dist_nonneg
  exact max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    (le_trans (by nlinarith [h.trans hd,Real.sq_sqrt (abs_nonneg (p.2-q.2)),
      Real.sqrt_nonneg |p.2-q.2|] : |p.2-q.2| ≤ Real.sqrt |p.2-q.2|) h)

lemma compact_parabolic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (X M)} (hc : IsCompact D) (hi : IsCompact I)
    {f : X M × ℝ → V} (hf : ∀ p ∈ D ×ˢ I, ContDiffAt ℝ ∞ f p)
    (ha : 0 < α) (ha' : α < 1) : ∃ C, HB M D I α C f := by
  have hl : LocallyLipschitzOn (D ×ˢ I) f := by
    intro p hp
    obtain ⟨L,t,ht,h⟩ := ((hf p hp).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact (hc.prod hi)
  obtain ⟨B,hB⟩ := (hc.prod hi).exists_bound_of_continuousOn
    (show ContinuousOn f (D ×ˢ I) from fun p hp => (hf p hp).continuousAt.continuousWithinAt)
  refine ⟨2*|B|+L,by positivity,fun p hp => (hB p hp).trans
    (by linarith [L.coe_nonneg,abs_nonneg B,le_abs_self B]),?_⟩
  intro p hp q hq
  by_cases hd : distance (M := M) p q ≤ 1
  · rw [← dist_eq_norm]
    refine (hL.dist_le_mul p hp q hq).trans (mul_le_mul
      (le_add_of_nonneg_left (by positivity)) ((parabolic_dist_control hd).trans ?_)
        dist_nonneg (by positivity))
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge'
      (distance_nonneg _ _) hd ha.le ha'.le)
  exact (norm_sub_le _ _).trans ((add_le_add (hB p hp) (hB q hq)).trans
    ((by linarith [le_abs_self B,L.coe_nonneg] : B + B ≤ 2*|B|+L).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge hd) ha.le))))

lemma frozen_smooth (hq : QuasilinearSystem G Q) (hw : SmoothPath univ w)
    (had : ∀ t ∈ I, admissible G Q t (w t))
    (a : M) (p : X M × ℝ) (hp : p ∈ domain E a univ ×ˢ I) :
    Positive (M := M) ((frozen G Q w).A a p) ∧
    ContDiffAt ℝ ∞ ((frozen G Q w).A a) p := by
  have hm : chartJet G a w p ∈ Q.allowed a :=
    (hq.2 a _ (domain_target hp.1).2 _ _ univ isOpen_univ trivial
      (smooth_slice hw (mem_univ p.2))).1.mpr (had _ hp.2 _)
  exact ⟨((hq.1 a).2.1 _ hm).2,((hq.1 a).2.2.1.contDiffAt
    ((hq.1 a).1.mem_nhds hm)).comp p ((smooth_jets G uniqueDiffOn_univ hw a).1.contDiffAt
      (((domain_open G.closed a).prod isOpen_univ).mem_nhds ⟨hp.1,trivial⟩))⟩

lemma frozen_cost (hq : QuasilinearSystem G Q) (hw : SmoothPath univ w)
    (had : ∀ t ∈ I, admissible G Q t (w t)) (hi : IsCompact I)
    (ha : 0 < α) (ha' : α < 1) :
    coefficientNorm G.atlas I α (frozen G Q w) < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro j _
  have H {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X M × ℝ → V}
      (hf : ∀ p ∈ core G.atlas j ×ˢ I, ContDiffAt ℝ ∞ f p) :
      supCost (M := M) (core G.atlas j ×ˢ I) f < ⊤ ∧
      seminorm (M := M) (core G.atlas j ×ˢ I) α f < ⊤ := by
    obtain ⟨C,hC⟩ := compact_parabolic (core_compact G j) hi hf ha ha'
    exact ⟨hC.sup.trans_lt ENNReal.ofReal_lt_top,hC.semi.trans_lt ENNReal.ofReal_lt_top⟩
  have hA := H (f := (frozen G Q w).A (G.atlas.center j))
    (fun p hp => (frozen_smooth hq hw had _ p ⟨Reference.core_sub G j hp.1,hp.2⟩).2)
  have hB := H (f := (frozen G Q w).B (G.atlas.center j)) (fun _ _ => contDiffAt_const)
  have hC := H (f := (frozen G Q w).C (G.atlas.center j)) (fun _ _ => contDiffAt_const)
  simp only [ENNReal.add_lt_top]
  exact ⟨⟨⟨⟨hA,hB.1⟩,hB.2⟩,hC.1⟩,hC.2⟩

lemma frozen_elliptic (hq : QuasilinearSystem G Q) (hw : SmoothPath univ w)
    (had : ∀ t ∈ I, admissible G Q t (w t)) (hi : IsCompact I) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ j, ∀ p ∈ core G.atlas j ×ˢ I,
      let A := (frozen G Q w).A (G.atlas.center j) p
      Positive A ∧ ∀ ξ : X M, l * (∑ i, ξ i ^ 2) ≤ quad A ξ ∧
        quad A ξ ≤ L * (∑ i, ξ i ^ 2) := by
  let A := fun j => (frozen G Q w).A (G.atlas.center j)
  let S := ⋃ j, A j '' (core G.atlas j ×ˢ I)
  have hs j p (hp : p ∈ core G.atlas j ×ˢ I) :=
    frozen_smooth hq hw had (G.atlas.center j) p ⟨Reference.core_sub G j hp.1,hp.2⟩
  have hc : IsCompact S := isCompact_iUnion fun j =>
    ((core_compact G j).prod hi).image_of_continuousOn
      (fun p hp => (hs j p hp).2.continuousAt.continuousWithinAt)
  have hpos : ∀ B ∈ S, Positive (M := M) B := by
    intro B h
    obtain ⟨j,p,hp,rfl⟩ := mem_iUnion.mp h
    exact (hs j p hp).1
  obtain ⟨l,L,hl,hL,h⟩ := Reference.elliptic_compact hc hpos
  exact ⟨l,L,hl,hL,fun j p hp => ⟨(hs j p hp).1,h _ (mem_iUnion.mpr ⟨j,p,hp,rfl⟩)⟩⟩

/-- Joint smoothness on one closed slab gives a power bound in the
forcing norm after restriction, provided the initial value vanishes. -/
lemma smooth_forcing_decay (G : Background E) (ht : 0 < T)
    (hw : SmoothPath (Icc 0 T) w) (hz : w 0 = 0) (ha : 0 < α) (ha' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 (min T 1),
      ForcingBound G (Icc 0 t) α (C * t ^ (1-α)) w := by
  obtain ⟨C,hC,h⟩ := uniform_finite fun k : Fin G.atlas.count × Fin E.rank =>
    smooth_cut_lipschitz G ht hw k.1 k.2
  refine ⟨2*C,by positivity,?_⟩
  intro t ht' j i
  obtain ⟨b,hb,hbi⟩ := h (j,i)
  let D := region G j
  let S := D ×ˢ Icc 0 t
  let f := cutPath G w j i
  have hsub : S ⊆ D ×ˢ Icc 0 T :=
    prod_mono (Subset.refl _) (Icc_subset_Icc_right (le_min_iff.mp ht'.2).1)
  have lip (p) (hp : p ∈ S) (q) (hq : q ∈ S) : ‖f p - f q‖ ≤ C * dist p q :=
    (hbi p (hsub hp) q (hsub hq)).trans (mul_le_mul_of_nonneg_right hb dist_nonneg)
  have hs (p) (hp : p ∈ S) : ‖f p‖ ≤ C*t + 2*0/t := by
    have he : f (p.1,0) = 0 := by simp [f,cutPath,component,hz]
    have H := lip p hp (p.1,0) ⟨hp.1,left_mem_Icc.mpr ht'.1.le⟩
    rw [he,sub_zero,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hp.2.1,
      max_eq_right hp.2.1] at H
    simpa only [mul_zero,zero_div,add_zero] using
      H.trans (mul_le_mul_of_nonneg_left hp.2.2 hC.le)
  have hh := interpolate_on (M := M) ha.le ha'.le
    (show t ∈ Ioc (0:ℝ) 1 from ⟨ht'.1,(le_min_iff.mp ht'.2).2⟩) hC.le le_rfl hs
    (fun p hp q hq hd => (lip p hp q hq).trans
      (mul_le_mul_of_nonneg_left (parabolic_dist_control hd) hC.le))
  simp only [mul_zero,zero_div,add_zero] at hh
  exact ⟨hh.pos,hh.norm,hh.diff⟩

theorem predictor_residual_decay (hq : QuasilinearSystem G Q) (hf : SliceHypotheses G Q α F)
    (hz : E.SectionOn univ z) (had : admissible G Q 0 z) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ,
      holderNorm G.atlas (Icc 0 t) 0 α
        (residual G Q F (Icc 0 t) (predictor G Q F z)) < ENNReal.ofReal ε := by
  obtain ⟨T,hT,_,_,hw⟩ := smooth_predictor hq hf hz had
  let p := predictor G Q F z
  let v : Path E := (fun _ => evolution G Q F (fun _ => z) 0) - evolution G Q F p
  have he (t : ℝ) (ht : 0 < t) : EqOn (residual G Q F (Icc 0 t) p) v (Icc 0 t) := by
    intro s hs
    exact congrArg (· - evolution G Q F p s) (predictor_velocity G Q F z ht hs)
  have hv : v 0 = 0 :=
    (he T hT (left_mem_Icc.mpr hT.le)).symm.trans (residual_trace G Q F z hT)
  obtain ⟨C,_,hc⟩ := smooth_forcing_decay G hT hw hv hf.1 hf.2.1
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := small_power (sub_pos.mpr hf.2.1) (costFactor G*C) hε
  refine ⟨min δ (min T 1),by positivity,?_⟩
  intro t ht
  obtain ⟨htδ,htT⟩ := le_min_iff.mp ht.2
  apply ((forcing_transport (hc t ⟨ht.1,htT⟩) (he t ht.1)).norm_le hf.1).trans_lt
  rw [← mul_assoc]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (hs t ⟨ht.1,htδ⟩)

lemma predictor_holder (hq : QuasilinearSystem G Q) (hf : SliceHypotheses G Q α F)
    (hz : E.SectionOn univ z) (had : admissible G Q 0 z) (ht : 0 < T) :
    predictor G Q F z ∈ Holder G.atlas (Icc 0 T) 2 α := by
  have hy := smooth_initial_speed hq hf hz had
  obtain ⟨_,h0⟩ := Smoothing.time_factor M K (LipschitzWith.const (0:ℝ)) ht hf.1 hf.2.1
  obtain ⟨_,h1⟩ := Smoothing.time_factor M K (LipschitzWith.const (1:ℝ)) ht hf.1 hf.2.1
  obtain ⟨_,hi⟩ := Smoothing.time_factor M K LipschitzWith.id ht hf.1 hf.2.1
  have hc : (fun _ => z) ∈ Holder G.atlas (Icc 0 T) 2 α := by
    have h := Modes.product_holder G ht hf.1 hf.2.1 hz
      (fun t _ => by simpa using ((hasDerivAt_const (t : ℝ) (1:K)).hasDerivWithinAt (s := Icc 0 T))) h1 h0
    simpa using h
  have h := Modes.product_holder G ht hf.1 hf.2.1 hy
    (fun t _ => by
      simpa using ((RCLike.ofRealCLM (K := K)).hasDerivAt (x := t)).hasDerivWithinAt
        (s := Icc 0 T)) hi h1
  have hu := uniqueDiffOn_Icc ht
  have hsum := holder_sub hu hc (holder_sub hu (zero_holder G _ 2 hf.1 hf.2.1).1 h)
  rw [zero_sub,sub_neg_eq_add] at hsum
  exact hsum

open Bundle MetricFormula
variable {a x : M} {U : Set M} {s : Field E}

lemma quadratic_jet (y : X M) (b : Ix M → Ix M → K) :
    ∃ f : X M → K, ContDiff ℝ ∞ f ∧ f y = 0 ∧ fderiv ℝ f y = 0 ∧
      ∀ i j, d2 (M := M) f y i j = b i j + b j i := by
  let A : X M →L[ℝ] X M →L[ℝ] K :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight
      (∑ j, (ContinuousLinearMap.proj j).smulRight (b i j))
  let f := fun z => A (z-y) (z-y)
  have ev (i j : Ix M) : A (Pi.single i 1) (Pi.single j 1) = b i j := by
    simp [A,Pi.single_apply,ite_smul]
  have df (z) : fderiv ℝ f z = A.flip (z-y) + A (z-y) := by
    have hd : HasFDerivAt (fun w => w-y) (ContinuousLinearMap.id ℝ (X M)) z :=
      (hasFDerivAt_id z).sub_const y
    have h := ((A.hasFDerivAt.comp z hd).clm_apply hd).fderiv
    exact h.trans (by ext; simp [add_comm])
  refine ⟨f,by unfold f; fun_prop,by simp [f],by simp [df],?_⟩
  intro i j
  let D := A.flip + A
  have h : (fun z => fderiv ℝ f z (Pi.single j 1)) = fun z => D.flip (Pi.single j 1) (z-y) := by
    funext z
    rw [df]
    rfl
  have he := ((D.flip (Pi.single j 1)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)).fderiv
  rw [d2,h]
  change fderiv ℝ ((D.flip (Pi.single j 1)) ∘ (fun z => id z-y)) y (Pi.single i 1) = _
  rw [he]
  change A (Pi.single j 1) (Pi.single i 1) + A (Pi.single i 1) (Pi.single j 1) = _
  rw [ev,ev,add_comm]

lemma test_section (G : Background E) (hx : x ∈ patch E a)
    {u : Field E} (hu : E.SectionOn univ u) (v : Field E) :
    ∃ w : Field E, E.SectionOn (patch E a) w ∧ w x = u x ∧
    (∀ V, first G.conn w x V = first G.conn u x V) ∧
    ∀ i j, second G.metric G.conn a w x i j - second G.metric G.conn a u x i j =
      second G.metric G.conn a v x i j + second G.metric G.conn a v x j i := by
  let y := chart a x
  let b := fun k i j => E.coord a x (second G.metric G.conn a v x i j) k
  choose f hf h0 h1 h2 using fun k => quadratic_jet y (b k)
  let d : Field E := fun z => (E.coord a z).symm (fun k => f k (chart a z))
  let w := u+d
  have hw : E.SectionOn (patch E a) w := section_add
    (fun c i => (hu c i).mono (fun _ h => ⟨trivial,h.2⟩)) (section_from_components a f hf)
  have hn := Reference.target_nhds G hx
  have he (k) : localField a w k - localField a u k =ᶠ[𝓝 y] f k := by
    filter_upwards [hn] with z hz
    simp only [w,d,localField,Pi.sub_apply,Pi.add_apply,map_add,LinearEquiv.apply_symm_apply,
      (chart a).right_inv hz,add_sub_cancel_left]
  have hw2 (k) : ContDiffAt ℝ 2 (localField a w k) y :=
    (Reference.local_smooth G hx (patch_open E a) hx hw k).of_le (by simp)
  have hu2 (k) : ContDiffAt ℝ 2 (localField a u k) y :=
    (Reference.local_smooth G hx isOpen_univ trivial hu k).of_le (by simp)
  have hv (k) : localField a w k y = localField a u k y :=
    sub_eq_zero.mp ((he k).eq_of_nhds.trans (h0 k))
  have hd (k) : fderiv ℝ (localField a w k) y = fderiv ℝ (localField a u k) y := by
    apply sub_eq_zero.mp
    rw [← fderiv_sub ((hw2 k).differentiableAt (by simp))
      ((hu2 k).differentiableAt (by simp)),(he k).fderiv_eq,h1]
  have h2' (k i j) : d2 (M := M) (localField a w k) y i j -
      d2 (M := M) (localField a u k) y i j = b k i j + b k j i := by
    rw [← C06_04.d2_sub (hw2 k) (hu2 k),← h2]
    unfold d2
    exact DFunLike.congr_fun (EventuallyEq.fderiv_eq
      (show (fun z => fderiv ℝ (localField a w k - localField a u k) z (Pi.single j 1))
      =ᶠ[𝓝 y] (fun z => fderiv ℝ (f k) z (Pi.single j 1)) from
        ((he k).fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h _)) _
  obtain ⟨W,hW⟩ := Reference.formulas G
  have hy : y ∈ domain E a univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  have hwa := (hW a).2 y hy w hw2
  have hua := (hW a).2 y hy u hu2
  have ey : (chart a).symm y = x := (chart a).left_inv hx.1
  unfold Expansion at hwa hua
  simp only [spatialPartial,hv,hd] at hwa hua
  rw [ey] at hwa hua
  refine ⟨w,hw,?_,?_,?_⟩
  · apply (E.coord a x).injective
    funext k
    have e := hv k
    unfold localField at e
    rwa [ey] at e
  · intro V
    apply (E.coord a x).injective
    funext k
    rw [← lift_components hx.1 V]
    unfold lift
    rw [first_linear,first_linear]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ((hwa.1 i k).trans (hua.1 i k).symm)
  intro i j
  apply (E.coord a x).injective
  funext k
  rw [map_sub,map_add,Pi.sub_apply,Pi.add_apply,hwa.2,hua.2,add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub,h2']

open Geometry

lemma transform_second (G : Background E) (hx : x ∈ patch E a) (ho : IsOpen U)
    (hu : x ∈ U) (hs : E.SectionOn U s) (i j : Ix M) :
    second G.metric G.conn x s x i j =
      ∑ k, ∑ r, ((components a x (axis x x i) k * components a x (axis x x j) r : ℝ) : K) •
        second G.metric G.conn a s x k r := by
  let W := U ∩ patch E a ∩ (chart x).source
  have hW : IsOpen W := (ho.inter (patch_open E a)).inter (isOpen_extChartAt_source x)
  have h : x ∈ W := ⟨⟨hu,hx⟩,mem_extChartAt_source x⟩
  have hs' : E.SectionOn W s := fun b k => (hs b k).mono fun _ z => ⟨z.1.1.1,z.2⟩
  have hy : VectorFieldOn M W (coordField x j) := (axis_smooth x j).mono inter_subset_right
  unfold second axis
  rw [Reference.cov_second G hW h hs' hy,Reference.first_cov G hW h hs']
  exact Reference.hessian G hW h (fun _ z => z.1.2) hs' hy _

lemma transform_test (G : Background E) (hx : x ∈ patch E a)
    {u w v : Field E} (hu : E.SectionOn univ u) (hw : E.SectionOn (patch E a) w)
    (ho : IsOpen U) (hxU : x ∈ U) (hv : E.SectionOn U v)
    (he : ∀ i j, second G.metric G.conn a w x i j - second G.metric G.conn a u x i j =
      second G.metric G.conn a v x i j + second G.metric G.conn a v x j i) (i j : Ix M) :
    second G.metric G.conn x w x i j - second G.metric G.conn x u x i j =
      second G.metric G.conn x v x i j + second G.metric G.conn x v x j i := by
  rw [transform_second G hx (patch_open E a) hx hw,transform_second G hx isOpen_univ trivial hu,
    transform_second G hx ho hxU hv i j,transform_second G hx ho hxU hv j i]
  simp only [← Finset.sum_sub_distrib,← smul_sub,he,smul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by rw [mul_comm]

lemma test_principal (G : Background E) (a x : M) {A : Mat M} (ha : Positive A)
    {u w v : Field E}
    (he : ∀ i j, second G.metric G.conn a w x i j - second G.metric G.conn a u x i j =
      second G.metric G.conn a v x i j + second G.metric G.conn a v x j i) :
    Systems.principal G.metric G.conn a A w x - Systems.principal G.metric G.conn a A u x =
    (2 : K) • Systems.principal G.metric G.conn a A v x := by
  unfold Systems.principal
  simp only [← Finset.sum_sub_distrib,← smul_sub,he,smul_add,Finset.sum_add_distrib,two_smul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by rw [ha.1 k r]

lemma principal_descent {Q : QuasilinearData E} (hq : QuasilinearSystem G Q)
    {u : Field E} (hu : E.SectionOn univ u) {t : ℝ} (had : admissible G Q t u)
    (hx : x ∈ patch E a) (ho : IsOpen U) (hxU : x ∈ U) (hv : E.SectionOn U s) :
    Systems.principal G.metric G.conn a (Q.A a (jet G.conn a t u x)) s x =
    Systems.principal G.metric G.conn x (Q.A x (jet G.conn x t u x)) s x := by
  obtain ⟨w,hw,h0,h1,h2⟩ := test_section G hx hu s
  have he (b : M) : jet G.conn b t w x = jet G.conn b t u x := by
    simp only [jet,h0,h1]
  have hl := hq.2 a x hx t u univ isOpen_univ trivial hu
  have ha := hl.1.mpr (had x)
  have hw' := (hq.2 a x hx t w _ (patch_open E a) hx hw).2 ((he a).symm ▸ ha)
  have h := congrArg₂ (· - ·) hw' (hl.2 ha)
  simp only [quasiAt,he,add_sub_add_right_eq_sub] at h
  rw [test_principal G a x ((hq.1 a).2.1 _ ha).2 h2,
    test_principal G x x ((hq.1 x).2.1 _ (had x)).2
      (transform_test G hx hu hw ho hxU hv h2)] at h
  exact smul_right_injective (E.fiber x) (by norm_num : (2:K) ≠ 0) h

theorem frozen_system (hq : QuasilinearSystem G Q) (hw : SmoothPath univ w)
    (had : ∀ t ∈ I, admissible G Q t (w t)) (hi : IsCompact I)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ l L : ℝ, LinearSystem G I α l L (frozen G Q w) := by
  obtain ⟨l,L,hl,hL,h⟩ := frozen_elliptic hq hw had hi
  refine ⟨l,L,ha,ha',hl,hL,frozen_cost hq hw had hi ha ha',h,?_⟩
  intro b y hy t ht v V ho hv hs
  rw [frozen_at G Q w hy,frozen_at G Q w (show y ∈ patch E y from
    ⟨mem_extChartAt_source y,E.covers y⟩)]
  exact principal_descent hq (smooth_slice hw (mem_univ t)) (had t ht) hy ho hv hs

/-- The frozen principal part with the nonlocal linear term admits a
uniform inverse. The local first-jet terms are treated separately. -/
theorem predictor_frozen_inverse (hq : QuasilinearSystem G Q)
    (hf : SliceHypotheses G Q α F) (hz : E.SectionOn univ z) (had : admissible G Q 0 z) :
    let p := predictor G Q F z
    ∃ (J : Tower E) (C τ : ℝ), (∀ t v, J 0 t v [] = F t v) ∧
      Multilinear G J Q ∧ ScaleSmooth G Q J α ∧ TimeCompatible G Q J ∧
      0 < C ∧ 0 < τ ∧ ∀ t ∈ Ioc 0 τ,
      let I := Icc 0 t
      let D := fun w => liftTower J 0 p [w]
      let A := frozen G Q p
      (∃ l L, LinearSystem G I α l L A) ∧
      ∀ f ∈ Holder G.atlas I 0 α,
        ∃ w, Solution G I α A (f + D w) 0 w ∧
          holderNorm G.atlas I 2 α w ≤ ENNReal.ofReal C * holderNorm G.atlas I 0 α f ∧
          ∀ v, Solution G I α A (f + D v) 0 v → EqOn v w I := by
  intro p
  have hp : SmoothPath univ p := smooth_affine hz (smooth_initial_speed hq hf hz had) _
  obtain ⟨b,hb,ha⟩ := short_admissible hq hp (by simpa [p] using had)
  obtain ⟨l,L,hs⟩ := frozen_system hq hp ha isCompact_Icc hf.1 hf.2.1
  obtain ⟨J,hJ,hm,hd,ht⟩ := hf.2.2
  have hn := hs.2.2.2.2.1.ne
  obtain ⟨C,τ,hC,hτ,h⟩ := uniform_slice_inverse hf.1 hf.2.1 hd hm hb
    (ENNReal.toReal_nonneg (a := coefficientNorm G.atlas (Icc 0 b) α (frozen G Q p)))
    hs.2.2.1 hs.2.2.2.1 (predictor_holder hq hf hz had hb) ha
  refine ⟨J,C,min τ b,hJ,hm,hd,ht,hC,by positivity,?_⟩
  intro t hT I D A
  have hsub : I ⊆ Icc 0 b := Icc_subset_Icc_right (le_min_iff.mp hT.2).2
  obtain ⟨hs',hn'⟩ := restrict_linear hsub hs
  exact ⟨⟨l,L,hs'⟩,h t ⟨hT.1,(le_min_iff.mp hT.2).1⟩ A hs'
    (hn'.trans (ENNReal.ofReal_toReal hn).ge)⟩

variable {J : Tower E} {k : ℕ} {u v : Path E}

lemma scale_sub (hi : UniqueDiffOn ℝ I) (hu : u ∈ Holder G.atlas I k α)
    (hv : v ∈ Holder G.atlas I k α) :
    scaleNorm G.atlas I k α (u-v) ≤ scaleNorm G.atlas I k α u + scaleNorm G.atlas I k α v := by
  unfold scaleNorm
  rw [← ENNReal.toReal_add hu.2.2.2.1.ne hv.2.2.2.1.ne]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.2.2.2.1.ne,hv.2.2.2.1.ne⟩)
  unfold holderNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he : entry G (u-v) j i = entry G u j i - entry G v j i := funext (entry_sub _ _ _ _ _)
  change localNorm (M := M) _ _ _ _ (entry G (u-v) j i) ≤ _
  rw [he]
  exact local_sub (domain_open G.closed _).uniqueDiffOn hi (hu.2.2.2.2 j i) (hv.2.2.2.2 j i)

lemma scale_triangle (hi : UniqueDiffOn ℝ I) (hu : u ∈ Holder G.atlas I k α)
    (hv : v ∈ Holder G.atlas I k α) :
    scaleNorm G.atlas I k α (u+v) ≤ scaleNorm G.atlas I k α u + scaleNorm G.atlas I k α v := by
  obtain ⟨hz,he⟩ := zero_holder G I k hu.2.1 hu.2.2.1
  have h := (scale_sub hi hu (holder_sub hi hz hv)).trans
    (add_le_add le_rfl (scale_sub hi hz hv))
  simpa only [zero_sub,sub_neg_eq_add,scaleNorm,he,ENNReal.toReal_zero,zero_add] using h

lemma scale_dist (hi : UniqueDiffOn ℝ I) (hu : u ∈ Holder G.atlas I k α)
    (hv : v ∈ Holder G.atlas I k α) (hw : w ∈ Holder G.atlas I k α) :
    scaleNorm G.atlas I k α (u-v) ≤ scaleNorm G.atlas I k α (u-w) +
      scaleNorm G.atlas I k α (v-w) := by
  simpa only [sub_sub_sub_cancel_right] using
    scale_sub hi (holder_sub hi hu hw) (holder_sub hi hv hw)

/-- A radius independent of the slab length suffices to make the nonlinear
slice map as Lipschitz-small as desired on the affine trace space. -/
lemma slice_lipschitz (hJ : ScaleSmooth G Q J α) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) {p : Path E} (hp : p ∈ Holder G.atlas (Icc 0 b) 2 α)
    (had : ∀ t ∈ Icc 0 b, admissible G Q t (p t)) :
    ∃ r τ : ℝ, 0 < r ∧ 0 < τ ∧ ∀ t ∈ Ioc 0 τ,
      let I := Icc 0 t
      let H := Holder G.atlas I 2 α
      let N := scaleNorm G.atlas I 2 α
      let Y := Holder G.atlas I 0 α
      let R := scaleNorm G.atlas I 0 α
      let ball := {u ∈ H | N (u-p) ≤ r}
      (∀ u ∈ ball, (∀ s ∈ I, admissible G Q s (u s)) ∧ liftTower J 0 u [] ∈ Y) ∧
      (∀ u ∈ ball, ∀ v ∈ ball, u 0 = v 0 →
        R (liftTower J 0 u [] - liftTower J 0 v []) ≤ ε * N (u-v)) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := hJ 0 0 0 b hb p hp had
  obtain ⟨d,hd,hsmall⟩ := slice_small hp.2.1 hp.2.2.1 hJ hb hp had
  obtain ⟨T,hT,hs⟩ := hsmall (ε/2) (by positivity)
  let r := min (min (δ/2) (d/2)) (ε/(4*C))
  have hr : 0 < r := by unfold r; positivity
  have hrδ : r < δ := (min_le_left _ _).trans_lt
    ((min_le_left _ _).trans_lt (by linarith : δ/2 < δ))
  have hrd : r < d := (min_le_left _ _).trans_lt
    ((min_le_right _ _).trans_lt (by linarith : d/2 < d))
  have hrc := (le_div_iff₀ (by positivity : 0 < 4*C)).mp
    (show r ≤ ε/(4*C) from min_le_right _ _)
  refine ⟨r,min b T,hr,by positivity,?_⟩
  intro t ht I H N Y R ball
  have hi := uniqueDiffOn_Icc ht.1
  obtain ⟨htb,htT⟩ := le_min_iff.mp ht.2
  have hp' := (restrict_holder (uniqueDiffOn_Icc hb) hi (Icc_subset_Icc_right htb) hp).1
  have base (u) (hu : u ∈ ball) := h 0 t le_rfl ht.1 htb u hu.1 (hu.2.trans_lt hrδ)
  have val (u) (hu : u ∈ ball) := (base u hu).2.2 [] rfl (by simp)
  refine ⟨fun u hu => ⟨(base u hu).1,(val u hu).1⟩,?_⟩
  intro u hu v hv he
  have hw := holder_sub hi hu.1 hv.1
  have hn : N (u-v) ≤ r+r := (scale_dist hi hu.1 hv.1 hp').trans (add_le_add hu.2 hv.2)
  have h0 : (u-v) 0 = 0 := by simp [he]
  obtain ⟨hm,hder⟩ := hs t ⟨ht.1,htT⟩ v hv.1 (hv.2.trans_lt hrd) _ hw h0
  have hrem := (val v hv).2.2 (u-v) hw (by rw [add_sub_cancel]; exact hu.2.trans_lt hrδ)
  simp only [add_sub_cancel,List.map_nil,List.prod_nil,mul_one] at hrem
  have hadd := scale_triangle hi (holder_sub hi
    (holder_sub hi (val u hu).1 (val v hv).1) hm) hm
  rw [sub_add_cancel] at hadd
  apply (hadd.trans (add_le_add hrem hder)).trans
  have hle : C * N (u-v) ≤ ε/2 := by linarith [mul_le_mul_of_nonneg_left hn hC.le]
  change C * N (u-v)^2 + ε/2 * N (u-v) ≤ ε * N (u-v)
  linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ N (u-v) from ENNReal.toReal_nonneg)]

lemma local_scale {D : Set (X M)} (hd : UniqueDiffOn ℝ D) (hi : UniqueDiffOn ℝ I)
    {f : Fn M K} (hf : Regular (M := M) D I k f) (c : ℝ) :
    Regular (M := M) D I k (c • f) ∧
    localNorm (M := M) D I k α (c • f) ≤ ENNReal.ofReal ‖c‖ * localNorm (M := M) D I k α f := by
  have he (s : ℕ) (hs : 2*s ≤ k) (t : ℝ) (ht : t ∈ I) :
      EqOn (fun x => iteratedFDerivWithin ℝ s (fun a => (c • f) (x,a)) I t)
        (c • (fun x => iteratedFDerivWithin ℝ s (fun a => f (x,a)) I t)) D :=
    fun x hx => iteratedFDerivWithin_const_smul_apply ((hf s hs).1 x hx t ht) hi ht
  have hm (r s : ℕ) (h : r + 2*s ≤ k) :
      EqOn (mixed (M := M) D I r s (c • f)) (c • mixed (M := M) D I r s f) (D ×ˢ I) := by
    intro p hp
    have hs : 2*s ≤ k := by omega
    have hr : (r : ℕ∞ω) ≤ ↑(k-2*s : ℕ) := by exact_mod_cast (show r ≤ k-2*s by omega)
    exact (iteratedFDerivWithin_congr (he s hs p.2 hp.2) hp.1 r).trans
      (iteratedFDerivWithin_const_smul_apply (((hf s hs).2.1 _ hp.2 _ hp.1).of_le hr) hd hp.1)
  constructor
  · intro s hs
    exact ⟨fun x hx => ((hf s hs).1 x hx).const_smul c,
      fun t ht => (((hf s hs).2.1 t ht).const_smul c).congr (he s hs t ht),
      fun r hr => (continuousOn_const.smul ((hf s hs).2.2 r hr)).congr (hm r s hr)⟩
  unfold localNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have H := hm r s (by simp only [Finset.mem_range] at hs hr; omega)
  dsimp only
  rw [mul_add,mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · apply iSup_le
    intro p
    apply iSup_le
    intro hp
    rw [H hp,Pi.smul_apply,norm_smul,ENNReal.ofReal_mul (norm_nonneg _)]
    refine mul_le_mul_right ?_ _
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  · split
    · refine iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq =>
        iSup_le fun hn => ?_
      rw [H hp,H hq,Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_div_assoc,
        ENNReal.ofReal_mul (norm_nonneg _)]
      refine mul_le_mul_right ?_ _
      exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q
        (le_iSup_of_le hq (le_iSup_of_le hn le_rfl))))
    exact zero_le
  split
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun u => iSup_le fun hu => iSup_le fun hn => ?_
    rw [H (show (x,t) ∈ D ×ˢ I from ⟨hx,ht⟩),H (show (x,u) ∈ D ×ˢ I from ⟨hx,hu⟩),
      Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_div_assoc,
      ENNReal.ofReal_mul (norm_nonneg _)]
    refine mul_le_mul_right ?_ _
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le t
      (le_iSup_of_le ht (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hn le_rfl))))))
  exact zero_le

lemma path_scale (hi : UniqueDiffOn ℝ I) (hw : w ∈ Holder G.atlas I k α) (c : ℝ) :
    (c : K) • w ∈ Holder G.atlas I k α ∧
    scaleNorm G.atlas I k α ((c : K) • w) ≤ ‖c‖ * scaleNorm G.atlas I k α w := by
  have aux (j i) := local_scale (α := α) (domain_open G.closed _).uniqueDiffOn hi
    (hw.2.2.2.2 j i) c
  have eq (j i) : entry G ((c : K) • w) j i = c • entry G w j i := by
    funext p
    rw [entry_smul,Pi.smul_apply,RCLike.real_smul_eq_coe_mul,smul_eq_mul]
  have hn : holderNorm G.atlas I k α ((c : K) • w) ≤
      ENNReal.ofReal ‖c‖ * holderNorm G.atlas I k α w := by
    unfold holderNorm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change localNorm (M := M) _ _ _ _ (entry G ((c : K) • w) j i) ≤ _
    rw [eq]
    exact (aux j i).2
  have hf := ENNReal.mul_ne_top (a := ENNReal.ofReal ‖c‖) ENNReal.ofReal_ne_top hw.2.2.2.1.ne
  refine ⟨⟨G.closed,hw.2.1,hw.2.2.1,hn.trans_lt (lt_top_iff_ne_top.mpr hf),?_⟩,?_⟩
  · intro j i
    change Regular (M := M) _ _ _ (entry G ((c : K) • w) j i)
    rw [eq]
    exact (aux j i).1
  have h := ENNReal.toReal_mono hf hn
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)] at h
  exact h

lemma evaluation_bound (G : Background E) (x : M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : Path E, ∀ t ∈ I, ∀ R : ℝ, 0 ≤ R →
      ForcingBound G I α R w → ‖E.coord x x (w t x)‖ ≤ A * R := by
  obtain ⟨j,hj,hx⟩ := active G x
  let a := G.atlas.center j
  let e := ((E.coord a x).symm.trans (E.coord x x)).toContinuousLinearEquiv
  refine ⟨‖e.toContinuousLinearMap‖ / G.atlas.cut j x,by positivity,?_⟩
  intro w t ht R hR h
  have hb : ‖E.coord a x (w t x)‖ ≤ R / G.atlas.cut j x := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have he := (h j i).size (chart a x,t) ⟨⟨x,⟨hx,trivial⟩,rfl⟩,ht⟩
    rw [entry_at G w j i hx,norm_mul,RCLike.norm_ofReal,abs_of_pos hj,mul_comm] at he
    exact (le_div_iff₀ hj).mpr he
  have he : E.coord x x (w t x) = e.toContinuousLinearMap (E.coord a x (w t x)) :=
    congrArg (E.coord x x) ((E.coord a x).symm_apply_apply _).symm
  rw [he,div_mul_eq_mul_div,mul_div_assoc]
  exact (e.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

lemma path_derivative {f : ℝ → Path E} {d : Path E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ s : ℝ in 𝓝 0, ForcingBound G I α (C * ‖s‖^2)
      (f s - f 0 - (s : K) • d)) {t : ℝ} (ht : t ∈ I) (x : M) :
    HasDerivAt (fun s => E.coord x x (f s t x)) (E.coord x x (d t x)) 0 := by
  obtain ⟨A,hA,hx⟩ := evaluation_bound (α := α) (I := I) G x
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hl : ∀ᶠ s : ℝ in 𝓝 0, A * C * ‖s‖ < ε :=
    (show Continuous (fun s : ℝ => A * C * ‖s‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [h,hl] with s hs he
  have H := hx _ t ht _ (by positivity) hs
  have e (v : Vec E) : s • v = (s : K) • v := by
    funext i
    exact RCLike.real_smul_eq_coe_mul _ _
  simp only [Pi.sub_apply,Pi.smul_apply,map_sub,map_smul] at H
  simp only [sub_zero,e]
  exact H.trans (by linarith [mul_le_mul_of_nonneg_right he.le (norm_nonneg s)])

lemma holder_add (hi : UniqueDiffOn ℝ I) (hu : u ∈ Holder G.atlas I k α)
    (hv : v ∈ Holder G.atlas I k α) : u+v ∈ Holder G.atlas I k α := by
  simpa only [zero_sub,sub_neg_eq_add] using
    holder_sub hi hu (holder_sub hi (zero_holder G I k hu.2.1 hu.2.2.1).1 hv)

lemma slice_derivative (hJ : ScaleSmooth G Q J α) (hm : Multilinear G J Q)
    (ht : 0 < T) {p : Path E} (hp : p ∈ Holder G.atlas (Icc 0 T) 2 α)
    (had : ∀ t ∈ Icc 0 T, admissible G Q t (p t))
    (hw : w ∈ Holder G.atlas (Icc 0 T) 2 α) :
    liftTower J 0 p [w] ∈ Holder G.atlas (Icc 0 T) 0 α ∧
      ∀ t ∈ Icc 0 T, ∀ x,
        HasDerivAt (fun s : ℝ => E.coord x x (J 0 t ((p + (s : K) • w) t) [] x))
          (E.coord x x (J 0 t (p t) [w t] x)) 0 := by
  let I := Icc 0 T
  let N := scaleNorm G.atlas I 2 α
  have hi := uniqueDiffOn_Icc ht
  have h0 : N (p-p) = 0 := by
    unfold N scaleNorm
    rw [sub_self,(zero_holder G I 2 hp.2.1 hp.2.2.1).2,ENNReal.toReal_zero]
  obtain ⟨δ,C,hδ,hC,h⟩ := hJ 0 0 0 T ht p hp had
  have H := h 0 T le_rfl ht le_rfl p hp (h0.trans_lt hδ)
  obtain ⟨r,_,hr,_,h'⟩ := hJ 0 1 0 T ht p hp had
  have hd := ((h' 0 T le_rfl ht le_rfl p hp (h0.trans_lt hr)).2.2 [w] rfl
    (by simpa using hw)).1
  refine ⟨hd,?_⟩
  let f := fun s : ℝ => liftTower J 0 (p + (s : K) • w) []
  have he : f 0 = liftTower J 0 p [] := by simp [f]
  have small : ∀ᶠ s : ℝ in 𝓝 0, ‖s‖ * N w < δ :=
    (show Continuous (fun s : ℝ => ‖s‖ * N w) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  have hb : ∀ᶠ s : ℝ in 𝓝 0, ForcingBound G I α (C * (N w)^2 * ‖s‖^2)
      (f s - f 0 - (s : K) • liftTower J 0 p [w]) := by
    filter_upwards [small] with s hs
    obtain ⟨hsm,hsc⟩ := path_scale hi hw s
    have hn : N (p + (s : K) • w - p) < δ := by
      rw [add_sub_cancel_left]
      exact hsc.trans_lt hs
    have hv := ((h 0 T le_rfl ht le_rfl _ (holder_add hi hp hsm) hn).2.2 [] rfl (by simp)).1
    have hbase := H.2.2 [] rfl (by simp)
    have hd' := ((h' 0 T le_rfl ht le_rfl p hp (h0.trans_lt hr)).2.2 [(s : K) • w] rfl
      (by simpa using hsm)).1
    have hdEq : EqOn ((s : K) • liftTower J 0 p [w]) (liftTower J 0 p [(s : K) • w]) I := by
      intro t hti
      have hz := hm 0 t (p t) (had t hti) [] [] 0 0 1
      simp only [List.nil_append,smul_zero,add_zero,RCLike.ofReal_one,one_smul] at hz
      have hz' : J 0 t (p t) [0] = 0 := (add_left_cancel (hz.symm.trans (add_zero _).symm))
      simpa only [List.nil_append,zero_add,hz',liftTower,List.map_cons,List.map_nil,
        Pi.smul_apply] using (hm 0 t (p t) (had t hti) [] [] 0 (w t) s).symm
    rw [he]
    have rem := hbase.2.2 _ hsm hn
    simp only [List.map_nil,List.prod_nil,mul_one] at rem
    have hmul : C * N ((s : K) • w)^2 ≤ C * N w^2 * ‖s‖^2 := by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hsc 2) hC.le).trans
      unfold N
      exact le_of_eq (by ring)
    apply forcing_transport (u := f s - liftTower J 0 p [] - liftTower J 0 p [(s : K) • w])
    · exact fun j i => (bound_of_holder (holder_sub hi (holder_sub hi hv hbase.1) hd') j i).mono
        (rem.trans hmul)
    intro t hti
    rw [Pi.sub_apply,Pi.sub_apply,hdEq hti]
    rfl
  intro t hti x
  exact path_derivative (by positivity) hb hti x

lemma velocity_bound (hi : UniqueDiffOn ℝ I) (hu : u ∈ Holder G.atlas I 2 α) :
    ForcingBound G I α (scaleNorm G.atlas I 2 α u) (timeDerivative I u) := by
  intro j i
  have h (k) := input_data (domain_open G.closed _) hi ENNReal.toReal_nonneg
    (component_control (G := G) hu (ENNReal.ofReal_toReal hu.2.2.2.1.ne).ge j k)
  apply (h i).vel.restrict_eq (Subset.refl _)
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  let a := G.atlas.center j
  let x := (chart a).symm y
  let c := (G.atlas.cut j x : K)
  change c * E.coord a x (timeDerivative I u t x) i =
    derivWithin (fun s => c * E.coord a x (u s x) i) I t
  by_cases he : c = 0
  · simp [he]
  have hd (k) : DifferentiableWithinAt ℝ (fun s => E.coord a x (u s x) k) I t := by
    have h' : DifferentiableWithinAt ℝ (fun s => c * E.coord a x (u s x) k) I t :=
      ((h k).time y hy).differentiableOn (by simp) _ ht
    simpa only [inv_mul_cancel_left₀ he] using h'.const_mul c⁻¹
  rw [derivWithin_const_mul c (hd i),time_chart a x u (hi _ ht) hd]

lemma lin_holder (ht : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (hu : u ∈ Holder G.atlas (Icc 0 T) 2 α) : lin G A (Icc 0 T) u ∈ Holder G.atlas (Icc 0 T) 0 α := by
  obtain ⟨_,_,hop⟩ := operator_bound ht ha
  have hi := uniqueDiffOn_Icc ht
  exact holder_sub hi ((velocity_bound hi hu).holder ha.1 ha.2.1)
    ((hop _ hu _ ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hu.2.2.2.1.ne).ge).holder ha.1 ha.2.1)

lemma lin_sub (ht : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (hu : u ∈ Holder G.atlas (Icc 0 T) 2 α) (hv : v ∈ Holder G.atlas (Icc 0 T) 2 α) :
    EqOn (lin G A (Icc 0 T) (u-v)) (lin G A (Icc 0 T) u - lin G A (Icc 0 T) v) (Icc 0 T) := by
  intro t h
  funext x
  obtain ⟨h1,h2⟩ := operators_sub ht ha hu hv t h x
  simp only [lin,Pi.sub_apply,h1,h2,sub_sub_sub_comm]

lemma lin_zero (G : Background E) (A : LinearData E) (I : Set ℝ) : lin G A I 0 = 0 := by
  rw [lin,operator_zero,sub_zero]
  funext t x
  simp [timeDerivative]

def InverseBound (G : Background E) (A : LinearData E) (I : Set ℝ) (α C : ℝ) :=
  (∀ f ∈ Holder G.atlas I 0 α, ∃ w, Solution G I α A f 0 w) ∧
  ∀ (f w : Path E) (R : ℝ), 0 ≤ R → ForcingBound G I α R f →
    Solution G I α A f 0 w → scaleNorm G.atlas I 2 α w ≤ C*R

lemma inverse_bounds {b : ℝ} (hb : 0 < b) (hs : LinearSystem G (Icc 0 b) α l L A) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Ioc 0 b, InverseBound G A (Icc 0 T) α C := by
  let H := (coefficientNorm G.atlas (Icc 0 b) α A).toReal
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  obtain ⟨B,hB,est⟩ := a_priori G α l L H b hH hb
  obtain ⟨_,_,solve⟩ := parabolic_estimate G α l L H b hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hH hb
  have hF : 0 ≤ costFactor G := by unfold costFactor; positivity
  refine ⟨B * costFactor G + 1,by positivity,?_⟩
  intro t ht
  obtain ⟨ha,he⟩ := restrict_linear (Icc_subset_Icc_right ht.2) hs
  have hcost := he.trans (ENNReal.ofReal_toReal hs.2.2.2.2.1.ne).ge
  obtain ⟨hz,ez⟩ := zero_holder G (Icc 0 t) 2 hs.1 hs.2.1
  constructor
  · intro f hf
    obtain ⟨w,hw,_⟩ := solve t ht A ha hcost f hf 0 hz
    exact ⟨w,hw⟩
  intro f w R hR hf hw
  have h := est t ht A ha hcost f (hf.holder hs.1 hs.2.1) 0 hz w hw
  change holderNorm G.atlas (Icc 0 t) 2 α w ≤ ENNReal.ofReal B *
      (holderNorm G.atlas (Icc 0 t) 0 α f + holderNorm G.atlas (Icc 0 t) 2 α 0) at h
  rw [ez,add_zero] at h
  have hn := h.trans (mul_le_mul_right (hf.norm_le hs.1) _)
  rw [← ENNReal.ofReal_mul hB.le] at hn
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rw [ENNReal.toReal_ofReal (by positivity)] at h'
  exact h'.trans (by linarith)

def traceBall (G : Background E) (I : Set ℝ) (α r : ℝ) (p : Path E) :=
  {u ∈ Holder G.atlas I 2 α | u 0 = p 0 ∧ holderNorm G.atlas I 2 α (u-p) ≤ ENNReal.ofReal r}

lemma force_neg {b : ℝ} (h : ForcingBound G I α b u) :
    ForcingBound G I α b (0-u) := by
  intro j i
  have he (p) : entry G (0-u) j i p = - entry G u j i p := by
    rw [entry_sub]
    simp [entry,component]
  refine ⟨(h j i).pos,fun p hp => ?_,fun p hp q hq => ?_⟩
  · rw [he,norm_neg]
    exact (h j i).size p hp
  rw [he,he,← neg_sub',norm_neg]
  exact (h j i).diff p hp q hq

lemma slab_contraction {C r ε : ℝ} (ht : 0 < T) (ha : LinearSystem G (Icc 0 T) α l L A)
    (hc : 0 < C) (hr : 0 < r) (hε : 0 < ε) (hs : ε*C ≤ 1/2)
    (hinv : InverseBound G A (Icc 0 T) α C)
    (p : Path E) (hp : p ∈ Holder G.atlas (Icc 0 T) 2 α) (R : Path E → Path E)
    (hsmall : ForcingBound G (Icc 0 T) α (r/C/2) (R p))
    (hd : ∀ u ∈ traceBall G (Icc 0 T) α r p, ∀ v ∈ traceBall G (Icc 0 T) α r p,
      ForcingBound G (Icc 0 T) α (ε * scaleNorm G.atlas (Icc 0 T) 2 α (u-v))
        (lin G A (Icc 0 T) (u-v) - (R u - R v))) :
    ∃ u ∈ traceBall G (Icc 0 T) α r p, EqOn (R u) 0 (Icc 0 T) ∧
      ∀ v ∈ traceBall G (Icc 0 T) α r p, EqOn (R v) 0 (Icc 0 T) → EqOn v u (Icc 0 T) := by
  classical
  let I := Icc 0 T
  let Y := Holder G.atlas I 0 α
  have hi := uniqueDiffOn_Icc ht
  have sel (f : Path E) : ∃ w, (f ∈ Y → Solution G I α A f 0 w) ∧ (f = 0 → w = 0) := by
    by_cases hf : f = 0
    · subst f
      exact ⟨0,fun _ => ⟨(zero_holder G I 2 ha.1 ha.2.1).1,rfl,
        fun t _ => congrFun (lin_zero G A I) t⟩,fun _ => rfl⟩
    by_cases h : f ∈ Y
    · obtain ⟨w,hw⟩ := hinv.1 f h
      exact ⟨w,fun _ => hw,fun e => (hf e).elim⟩
    exact ⟨0,fun e => (h e).elim,fun _ => rfl⟩
  choose S hS using sel
  have sol f (hf : ForcingBound G I α (r/C) f) := (hS f).1 (hf.holder ha.1 ha.2.1)
  have mem f (hf : ForcingBound G I α (r/C) f) : p + S f ∈ traceBall G I α r p := by
    have hw := sol f hf
    refine ⟨holder_add hi hp hw.1,by rw [Pi.add_apply,hw.2.1,add_zero],?_⟩
    have hn := hinv.2 _ _ _ (by positivity) hf hw
    rw [mul_div_cancel₀ _ hc.ne'] at hn
    rw [add_sub_cancel_left]
    exact (ENNReal.ofReal_toReal hw.1.2.2.2.1.ne).ge.trans (ENNReal.ofReal_le_ofReal hn)
  have cmp (u) (hu : u ∈ traceBall G I α r p) (v) (hv : v ∈ traceBall G I α r p)
      (f : Path E) (he : EqOn (lin G A I (u-v)) f I) (d : ℝ) (hd' : 0 ≤ d)
      (hf : ForcingBound G I α d f) : ForcingBound G I α (d*(1/2)) (f - (R u-R v)) := by
    have hsol : Solution G I α A f 0 (u-v) :=
      ⟨holder_sub hi hu.1 hv.1,by simp [hu.2.1,hv.2.1],fun _ h => he h⟩
    have hn := hinv.2 _ _ _ hd' hf hsol
    apply forcing_transport (u := lin G A I (u-v) - (R u - R v))
    · intro j i
      apply (hd u hu v hv j i).mono
      linarith [mul_le_mul_of_nonneg_left hn hε.le,mul_le_mul_of_nonneg_right hs hd']
    intro t h
    simp only [Pi.sub_apply,he h]
  have con f (hf : ForcingBound G I α (r/C) f) g (hg : ForcingBound G I α (r/C) g) :=
    cmp _ (mem f hf) _ (mem g hg) (f-g) (by
      rw [add_sub_add_left_eq_sub]
      exact fun t h => (solution_difference ht ha (sol f hf) (sol g hg)).2.2 t h)
  obtain ⟨u,hu,hu0,hn,he⟩ := solve_by_correction (by positivity : 0 ≤ r/C) hr.le p (p 0)
    R S hp rfl (force_neg hsmall) (fun f hf => ⟨(mem f hf).1,(sol f hf).2.1,(mem f hf).2.2⟩)
    ((hS 0).2 rfl) con
  have hub : u ∈ traceBall G I α r p := ⟨hu,hu0,hn⟩
  refine ⟨u,hub,he,?_⟩
  intro v hv hev
  apply uniqueness_by_correction R (lin G A I) hev he (lin_holder ht ha (holder_sub hi hv.1 hu))
    _ (cmp _ hv _ hub _ (fun _ _ => rfl))
  intro h
  have hh : Solution G I α A 0 0 (v-u) :=
    ⟨holder_sub hi hv.1 hu,by simp [hv.2.1,hu0],fun _ ht' => h ht'⟩
  have hz : Solution G I α A 0 0 0 := ⟨(zero_holder G I 2 ha.1 ha.2.1).1,rfl,
    fun t _ => congrFun (lin_zero G A I) t⟩
  intro t hti
  exact sub_eq_zero.mp (show v t-u t = 0 from uniqueness ht ha hh hz hti)

/-- The remaining analytic estimates are on the difference from the
frozen operator. No inverse or nonlinear solution occurs here. -/
def SmallError (G : Background E) (I : Set ℝ) (α r ε : ℝ)
    (p : Path E) (A : LinearData E) (R : Path E → Path E) : Prop :=
  (∀ u ∈ traceBall G I α r p, ∀ v ∈ traceBall G I α r p,
    ForcingBound G I α (ε * scaleNorm G.atlas I 2 α (u-v)) (lin G A I (u-v) - (R u-R v))) ∧
  ∃ D : Path E → Path E,
    (∀ u ∈ Holder G.atlas I 2 α, ∀ v ∈ Holder G.atlas I 2 α, EqOn (D u - D v) (D (u-v)) I) ∧
    ∀ w ∈ Holder G.atlas I 2 α, w 0 = 0 →
      ForcingBound G I α (ε * scaleNorm G.atlas I 2 α w) (D w) ∧
      ∀ t ∈ I, ∀ x, HasDerivAt (fun s : ℝ => E.coord x x (R (p + (s : K) • w) t x))
        (E.coord x x ((lin G A I w - D w) t x)) 0

lemma ball_mono {r r' : ℝ} {p : Path E} (h : r ≤ r') :
    traceBall G I α r p ⊆ traceBall G I α r' p :=
  fun _ hu => ⟨hu.1,hu.2.1,hu.2.2.trans (ENNReal.ofReal_le_ofReal h)⟩

lemma ball_norm {r : ℝ} (hr : 0 < r) {p : Path E} (hu : u ∈ traceBall G I α r p) :
    scaleNorm G.atlas I 2 α (u-p) ≤ r := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu.2.2
  rwa [ENNReal.toReal_ofReal hr.le] at h

def JetEstimate : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {B : SmoothBundle N V}
    (g : Background B) (q : QuasilinearData B) (a b : ℝ),
    0 < a → a < 1 → 0 < b → QuasilinearSystem g q →
    ∀ p : Path B, SmoothPath univ p → p ∈ Holder g.atlas (Icc 0 b) 2 a →
    (∀ t ∈ Icc 0 b, admissible g q t (p t)) →
    ∀ ε : ℝ, 0 < ε → ∃ r τ : ℝ, 0 < r ∧ 0 < τ ∧ ∀ t ∈ Ioc 0 τ,
      SmallError g (Icc 0 t) a r ε p (frozen g q p) (residual g q 0 (Icc 0 t))

lemma add_slice {b : ℝ} (hb : 0 < b) (hf : SliceHypotheses G Q α F)
    {p : Path E} (hp : p ∈ Holder G.atlas (Icc 0 b) 2 α)
    (had : ∀ t ∈ Icc 0 b, admissible G Q t (p t))
    {ε r τ : ℝ} (hε : 0 < ε) (hr : 0 < r) (hτ : 0 < τ)
    (h : ∀ t ∈ Ioc 0 τ, SmallError G (Icc 0 t) α r (ε/2) p A
      (residual G Q 0 (Icc 0 t))) :
    ∃ r' τ' : ℝ, 0 < r' ∧ 0 < τ' ∧ ∀ t ∈ Ioc 0 τ',
      SmallError G (Icc 0 t) α r' ε p A (residual G Q F (Icc 0 t)) ∧
      ∀ u ∈ traceBall G (Icc 0 t) α r' p, ∀ s ∈ Icc 0 t, admissible G Q s (u s) := by
  obtain ⟨ha,ha',J,hf,hm,hs,_⟩ := hf
  obtain ⟨d,t₁,hd,ht₁,hl⟩ := slice_lipschitz hs hb (half_pos hε) hp had
  obtain ⟨r₂,hr₂,h₂⟩ := slice_small ha ha' hs hb hp had
  obtain ⟨t₂,ht₂,hs₂⟩ := h₂ _ (half_pos hε)
  let R := min r d
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R,min (min τ b) (min t₁ t₂),hR,by positivity,?_⟩
  intro t ht
  have htb := ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right htb
  have hi := uniqueDiffOn_Icc ht.1
  have hp' := (restrict_holder (uniqueDiffOn_Icc hb) hi hsub hp).1
  have had' s (h : s ∈ Icc 0 t) := had s (hsub h)
  obtain ⟨hdiff,D,hD,hder⟩ := h t ⟨ht.1,ht.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨huv,hli⟩ := hl t ⟨ht.1,ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have ball (u) (hu : u ∈ traceBall G (Icc 0 t) α R p) :
      u ∈ Holder G.atlas (Icc 0 t) 2 α ∧ scaleNorm G.atlas (Icc 0 t) 2 α (u-p) ≤ d :=
    ⟨hu.1,(ball_norm hR hu).trans (min_le_right _ _)⟩
  have half (w : Path E) : ε/2 * scaleNorm G.atlas (Icc 0 t) 2 α w +
      ε/2 * scaleNorm G.atlas (Icc 0 t) 2 α w = ε * scaleNorm G.atlas (Icc 0 t) 2 α w := by ring
  have eq (u : Path E) : residual G Q F (Icc 0 t) u =
      residual G Q 0 (Icc 0 t) u - liftTower J 0 u [] := by
    funext s x
    simp [residual,evolution,liftTower,hf,sub_add_eq_sub_sub]
  refine ⟨⟨?_,fun w => D w + liftTower J 0 p [w],?_,?_⟩,fun u hu => (huv u (ball u hu)).1⟩
  · intro u hu v hv
    have h1 := hdiff _ (ball_mono (min_le_left _ _) hu) _ (ball_mono (min_le_left _ _) hv)
    have h2 := hli u (ball u hu) v (ball v hv) (hu.2.1.trans hv.2.1.symm)
    have h3 := bound_of_holder (holder_sub hi (huv u (ball u hu)).2 (huv v (ball v hv)).2)
    have e := forcing_add h1 (fun j i => (h3 j i).mono h2)
    rw [half] at e
    rw [eq,eq]
    convert e using 1
    abel
  · intro u hu v hv s hst
    have e := congrArg₂ (· + ·) (hD u hu v hv hst) (slice_sub hm had' u v hst)
    simp only [Pi.add_apply,Pi.sub_apply,add_sub_add_comm]
    exact e
  intro w hw hz
  obtain ⟨h1,h2⟩ := hder w hw hz
  have hnear : scaleNorm G.atlas (Icc 0 t) 2 α (p-p) < r₂ := by
    rw [scaleNorm,sub_self,(zero_holder G _ 2 ha ha').2,ENNReal.toReal_zero]
    exact hr₂
  obtain ⟨hy,he⟩ := hs₂ t ⟨ht.1,ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    p hp' hnear w hw hz
  have hsum := forcing_add h1 (fun j i => (bound_of_holder hy j i).mono he)
  rw [half] at hsum
  refine ⟨hsum,?_⟩
  intro s hst x
  have H := (h2 s hst x).sub ((slice_derivative hs hm ht.1 hp' had' hw).2 s hst x)
  simp only [eq,Pi.sub_apply,Pi.add_apply,map_sub,sub_add_eq_sub_sub] at H ⊢
  exact H

theorem short_time_of_jet_estimate (jets : JetEstimate) : localResult := by
  intro N V inst B g q f a hq hf z hz had p
  have hp : SmoothPath univ p := smooth_affine hz (smooth_initial_speed hq hf hz had) _
  have ep : p 0 = z := predictor_trace g q f z
  obtain ⟨b,hb,ha⟩ := short_admissible hq hp (by rwa [ep])
  let A := frozen g q p
  obtain ⟨l,L,hs⟩ := frozen_system hq hp ha isCompact_Icc hf.1 hf.2.1
  obtain ⟨C,hC,hbound⟩ := inverse_bounds hb hs
  let ε := 1/2/C
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε*C ≤ 1/2 := (div_mul_cancel₀ _ hC.ne').le
  obtain ⟨r₀,τ₀,hr₀,hτ₀,hlocal⟩ := jets g q a b hf.1 hf.2.1 hb hq p hp
    (predictor_holder hq hf hz had hb) ha _ (half_pos hε)
  obtain ⟨r,τ,hr,hτ,hfull⟩ := add_slice hb hf (predictor_holder hq hf hz had hb) ha
    hε hr₀ hτ₀ hlocal
  have decay := predictor_residual_decay hq hf hz had
  obtain ⟨δ,hδ,hsmall⟩ := decay (r/C/2) (by positivity)
  refine ⟨2*C,r,min b (min τ δ),by positivity,hr,by positivity,decay,?_⟩
  intro t ht I H Y Lp R ball
  have ht0 := ht.1
  obtain ⟨htb,ht'⟩ := le_min_iff.mp ht.2
  obtain ⟨htτ,htδ⟩ := le_min_iff.mp ht'
  have hi := uniqueDiffOn_Icc ht0
  have hA : LinearSystem g I a l L A := (restrict_linear (Icc_subset_Icc_right htb) hs).1
  have hinv := hbound t ⟨ht0,htb⟩
  obtain ⟨⟨hdiff,D,hD,hder⟩,had'⟩ := hfull t ⟨ht0,htτ⟩
  have hpt : p ∈ H := predictor_holder hq hf hz had ht0
  have eball : ball = traceBall g I a r p := by unfold ball traceBall; rw [ep]
  have hpb : p ∈ traceBall g I a r p :=
    ⟨hpt,rfl,by rw [sub_self,(zero_holder g I 2 hf.1 hf.2.1).2]; exact zero_le⟩
  have hrp : holderNorm g.atlas I 0 a (R p) < ENNReal.ofReal (r/C/2) := hsmall t ⟨ht0,htδ⟩
  have hmem : R p ∈ Y := by
    have h' : SmoothPath I (evolution g q f p) :=
      smooth_evolution hq hf ht0 (fun x => (hp x).mono (prod_mono (Subset.refl _) (subset_univ _)))
        (fun s h => ha s ⟨h.1,h.2.trans htb⟩)
    have hvel := smooth_const (smooth_initial_speed hq hf hz had) I
    refine ⟨g.closed,hf.1,hf.2.1,hrp.trans ENNReal.ofReal_lt_top,?_⟩
    intro j i
    let b' := g.atlas.center j
    let U := domain B b' univ
    have hu := (contMDiffOn_extChartAt_symm (I := N.model) (n := ∞) b').mono
      (fun y (hy : y ∈ U) => (domain_target hy).1)
    have hc := ((g.atlas.smooth j).comp hu (mapsTo_univ _ _)).contDiffOn
    apply regular_zero_iff.mpr
    apply (((RCLike.ofRealCLM (K := V)).contDiff.comp_contDiffOn
      (hc.comp contDiffOn_fst (fun _ h => h.1))).mul
        ((contDiffOn_pi.mp (hvel b') i).sub (contDiffOn_pi.mp (h' b') i))).continuousOn.congr
    intro y hy
    change component g.atlas (residual g q f (Icc 0 t) (predictor g q f z) y.2) j i y.1 = _
    rw [residual,Pi.sub_apply,predictor_velocity g q f z ht0 hy.2]
    simp only [component,map_sub,Pi.sub_apply,Function.comp_apply]
    rfl
  have hsmall' : ForcingBound g I a (r/C/2) (R p) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrp.le
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact fun j i => (bound_of_holder hmem j i).mono h
  have eq (w) (hw : w ∈ H) (hz' : w 0 = 0) : EqOn (Lp w) (lin g A I w - D w) I := by
    intro s h
    funext x
    exact (congrArg (B.coord x x).symm ((hder w hw hz').2 s h x).deriv).trans
      ((B.coord x x).symm_apply_apply _)
  rw [eball]
  refine ⟨hpb,?_,?_,?_,slab_contraction ht0 hA hC hr hε he hinv p hpt R hsmall' hdiff⟩
  · intro u hu
    have h1 := lin_holder ht0 hA (holder_sub hi hu.1 hpt)
    have h2 := (hdiff u hu p hpb).holder hf.1 hf.2.1
    have h3 := holder_add hi (holder_sub hi h1 h2) hmem
    rw [sub_sub_cancel,sub_add_cancel] at h3
    exact ⟨had' _ hu,h3⟩
  · intro w hw hw0
    obtain ⟨h1,h2⟩ := hder w hw hw0
    have h3 := holder_sub hi (lin_holder ht0 hA hw) (h1.holder hf.1 hf.2.1)
    refine ⟨(forcing_transport (bound_of_holder h3) (eq w hw hw0)).holder hf.1 hf.2.1,?_⟩
    intro s h x
    rw [eq w hw hw0 h]
    exact h2 s h x
  intro y hy
  obtain ⟨w,hw,hn,hu⟩ := perturb_inverse ht0 hA hC hε he hinv.1 hinv.2 D
    (fun w hw hw0 => (hder w hw hw0).1) hD y hy
  refine ⟨w,hw.1,hw.2.1,?_,?_,?_⟩
  · intro s h
    rw [eq _ hw.1 hw.2.1 h,Pi.sub_apply,lin,Pi.sub_apply,hw.2.2 s h,Pi.add_apply,add_sub_cancel_right]
  · have hh := ENNReal.ofReal_le_ofReal hn
    rwa [scaleNorm,scaleNorm,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hw.1.2.2.2.1.ne,ENNReal.ofReal_toReal hy.2.2.2.1.ne] at hh
  intro v hv hv0 hvy
  refine hu v ⟨hv,hv0,?_⟩
  intro s h
  exact sub_eq_iff_eq_add.mp (((eq v hv hv0 h).symm).trans (hvy h))
section Substitution
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Substitution into a smooth coefficient on an open jet domain. Both
paths are compared to the same reference jet at each point. The domain
itself need not be convex. -/
lemma substitution_bound {U S : Set V} {φ : V → W} (ho : IsOpen U)
    (hc : IsCompact S) (hs : S ⊆ U) (hf : ContDiffOn ℝ ∞ φ U)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Metric.cthickening δ S ⊆ U ∧
      ∀ (D : Set (X M)) (I : Set ℝ) (α R : ℝ) (f g : Fn M V),
      (∀ p ∈ D ×ˢ I, ∃ z ∈ S, dist (f p) z ≤ δ ∧ dist (g p) z ≤ δ) →
      HB M D I α H f → HB M D I α H g → HB M D I α R (f-g) →
      HB M D I α (C*R) (φ ∘ f - φ ∘ g) := by
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_cthickening_subset_open ho hs
  let K' := Metric.cthickening δ S
  have hd : ContDiffOn ℝ 1 (fderiv ℝ φ) U :=
    hf.fderiv_of_isOpen ho (by simp)
  have hl : LocallyLipschitzOn K' (fderiv ℝ φ) := by
    intro z hz
    obtain ⟨L,t,ht,h⟩ := (hd.contDiffAt (ho.mem_nhds (hsub hz))).exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  have hk : IsCompact K' := hc.cthickening
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (hd.continuousOn.mono hsub)
  let C := |A| + L * (3*H) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨δ,C,hδ,hC,hsub,?_⟩
  intro D I α R f g hz hF hG hR
  let d := f-g
  let u := fun (p : X M × ℝ) (s : ℝ) => g p + s • d p
  let v := fun (p : X M × ℝ) (s : ℝ) => fderiv ℝ φ (u p s) (d p)
  let J := Icc (0:ℝ) 1
  have mem (p) (hp : p ∈ D ×ˢ I) (s) (ht : s ∈ J) : u p s ∈ K' := by
    obtain ⟨z,hz',h1,h2⟩ := hz p hp
    exact Metric.closedBall_subset_cthickening hz' δ
      ((convex_closedBall z δ).add_smul_sub_mem h2 h1 ht)
  have der (p) (hp : p ∈ D ×ˢ I) (s) (ht : s ∈ J) :
      HasDerivWithinAt (φ ∘ u p) (v p s) J s := by
    have he : HasDerivAt (u p) (d p) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (d p)).const_add (g p)
    exact (((hf.contDiffAt (ho.mem_nhds (hsub (mem p hp s ht)))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s he).hasDerivWithinAt
  have ends (p) : (φ ∘ u p) 1 - (φ ∘ u p) 0 = (φ ∘ f - φ ∘ g) p := by
    simp [u,d]
  have hR0 := hR.pos
  have op (p) (hp : p ∈ D ×ˢ I) (s) (ht : s ∈ J) :
      ‖fderiv ℝ φ (u p s)‖ ≤ |A| := (hA _ (mem p hp s ht)).trans (le_abs_self _)
  refine ⟨mul_nonneg hC.le hR0,?_,?_⟩
  · intro p hp
    rw [← ends]
    have hv s (ht : s ∈ J) : ‖v p s‖ ≤ C*R :=
      ((fderiv ℝ φ (u p s)).le_opNorm _).trans (mul_le_mul
        ((op p hp s ht).trans (by unfold C; linarith [show 0 ≤ (L:ℝ)*(3*H) by positivity]))
        (hR.size _ hp) (norm_nonneg _) hC.le)
    simpa using (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (der p hp) hv (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro p hp q hq
  let e := distance (M := M) p q ^ α
  have he : 0 ≤ e := Real.rpow_nonneg (distance_nonneg _ _) _
  have hv (s) (ht : s ∈ J) : ‖v p s - v q s‖ ≤ C*R*e := by
    have hx : ‖u p s - u q s‖ ≤ 3*H*e := by
      unfold u
      rw [add_sub_add_comm,← smul_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      have hh : ‖d p - d q‖ ≤ H*e + H*e := by
        unfold d
        rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
        exact (norm_sub_le _ _).trans (add_le_add (hF.diff p hp q hq) (hG.diff p hp q hq))
      apply (add_le_add (hG.diff p hp q hq)
        ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh)).trans
      unfold e
      linarith
    let P := fderiv ℝ φ (u p s)
    let Q := fderiv ℝ φ (u q s)
    have hPQ : ‖P-Q‖ ≤ L*(3*H*e) := by
      rw [← dist_eq_norm]
      apply (hL.dist_le_mul _ (mem p hp s ht) _ (mem q hq s ht)).trans
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hx L.coe_nonneg
    have eq : v p s - v q s = P (d p-d q) + (P-Q) (d q) := by
      rw [map_sub,_root_.sub_apply]
      change P (d p) - Q (d q) = _
      abel
    rw [eq]
    apply (norm_add_le _ _).trans
    have h1 : ‖P (d p-d q)‖ ≤ |A| *(R*e) :=
      (P.le_opNorm _).trans (mul_le_mul (op p hp s ht) (hR.diff p hp q hq)
        (norm_nonneg _) (abs_nonneg _))
    have h2 : ‖(P-Q) (d q)‖ ≤ L*(3*H*e)*R :=
      ((P-Q).le_opNorm _).trans (mul_le_mul hPQ (hR.size _ hq) (norm_nonneg _) (by positivity))
    unfold C
    linarith [mul_nonneg hR0 he]
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => v p s - v q s) (fun s ht => (der p hp s ht).sub (der q hq s ht)) hv
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [← ends,← ends,sub_sub_sub_comm]
  simpa only [Pi.sub_apply,sub_zero,norm_one,mul_one] using h

end Substitution

lemma first_jet_decay {D : Set (X M)} {f : Fn M K} (ho : IsOpen D) (hc : Convex ℝ D)
    (ha : 0 < α) (ha' : α < 1) (ht : T ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B)
    (hf : controlled (M := M) D (Icc 0 T) 2 α B f) (hz : ∀ x, f (x,0) = 0) :
    let R := 2 * B * T ^ (((1+α)/2) * (1-α))
    HB M D (Icc 0 T) α R f ∧ ∀ i, HB M D (Icc 0 T) α R (Charts.dx M i f) := by
  let r := T^((1+α)/2)
  let S := D ×ˢ Icc 0 T
  have ht0 := ht.1
  have hr : r ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos ht0 _, Real.rpow_le_one ht0.le ht.2 (by positivity)⟩
  have htr : T ≤ r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht.2
      (show (1+α)/2 ≤ 1 by linarith)
  intro R
  have aux (g : Fn M K) (hs : ∀ p ∈ S, ‖g p‖ ≤ B*r)
      (hd : ∀ p ∈ S, ∀ q ∈ S, distance (M := M) p q ≤ 1 →
        ‖g p - g q‖ ≤ B * distance (M := M) p q) : HB M D (Icc 0 T) α R g := by
    have he := interpolate_on (M := M) (Q := S) (g := g) (S := 0)
      ha.le ha'.le hr hB le_rfl (by simpa using hs) hd
    simp only [mul_zero,zero_div,add_zero,r,← Real.rpow_mul ht0.le] at he
    exact ⟨he.pos,he.norm,he.diff⟩
  have h0 := left_mem_Icc.mpr ht0.le
  constructor
  · apply aux _ _ (fun _ hp _ hq h => (lower_increments ho hc hB ha.le ht0 hf hp hq h).1)
    intro p hp
    have h := time_increment ht0 hB hf hp.2 h0 hp.1
    rw [hz,sub_zero,sub_zero,abs_of_nonneg hp.2.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hp.2.2.trans htr) hB)
  intro i
  apply aux _ _ (fun _ hp _ hq h => (lower_increments ho hc hB ha.le ht0 hf hp hq h).2 i)
  intro p hp
  have h := first_time_increment ho hB hf.2 hp.2 h0 hp.1 i
  have he : firstEntry M f i (p.1,0) = 0 := by simp [firstEntry,hz]
  rw [he,sub_zero,sub_zero,abs_of_nonneg hp.2.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp.2.1 hp.2.2 (by positivity)) hB)

lemma raw_first_jet_decay (P : SchauderCover G) (ha : 0 < α) (ha' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ w ∈ Holder G.atlas (Icc 0 t) 2 α, w 0 = 0 →
    ∀ j i, let f := rawComponents P w j i
           let R := scaleNorm G.atlas (Icc 0 t) 2 α w
           let B := C * t ^ (((1+α)/2)*(1-α)) * R
           HB M (outer P j) (Icc 0 t) α B f ∧
           (∀ k, HB M (outer P j) (Icc 0 t) α B (Charts.dx M k f)) ∧
           ∀ k l, HB M (outer P j) (Icc 0 t) α (C*R) (Charts.dx M k (Charts.dx M l f)) := by
  obtain ⟨C,hC,h⟩ := chart_control P α 1 ha ha' one_pos
  refine ⟨2*C,by positivity,?_⟩
  intro t ht w hw hz j i f R B
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hf := h 0 t ht.1 (by simpa using ht.2) 2 (.inr rfl) w hw R hR
    (ENNReal.ofReal_toReal hw.2.2.2.1.ne).ge j i
  have he := first_jet_decay Metric.isOpen_ball (convex_ball _ _) ha ha' ht
    (mul_nonneg hC.le hR) hf (by simp [rawComponents,hz])
  have eq : 2*(C*R)*t^(((1+α)/2)*(1-α)) = B := by unfold B; ring
  dsimp only at he
  rw [eq] at he
  refine ⟨he.1,he.2,fun k l => ?_⟩
  exact ((input_data Metric.isOpen_ball (uniqueDiffOn_Icc ht.1) (mul_nonneg hC.le hR)
    hf).hess k l).mono (mul_le_mul_of_nonneg_right (by linarith) hR)

lemma hb_pi {ι V : Type} [Fintype ι] [NormedAddCommGroup V] {D : Set (X M)}
    {f : Fn M (ι → V)} (hB : 0 ≤ B)
    (h : ∀ i, HB M D I α B (fun p => f p i)) : HB M D I α B f :=
  ⟨hB,fun p hp => (pi_norm_le_iff_of_nonneg hB).mpr (fun i => (h i).size p hp),
    fun p hp q hq => (pi_norm_le_iff_of_nonneg
      (mul_nonneg hB (Real.rpow_nonneg (distance_nonneg _ _) _))).mpr
      (fun i => (h i).diff p hp q hq)⟩

lemma hb_pair {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W] {D : Set (X M)}
    {f : Fn M (V × W)} (h : HB M D I α B (fun p => (f p).1))
    (k : HB M D I α B (fun p => (f p).2)) : HB M D I α B f := by
  refine ⟨h.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
  · rw [Prod.norm_def]
    exact max_le (h.size p hp) (k.size p hp)
  rw [Prod.norm_def]
  exact max_le (h.diff p hp q hq) (k.diff p hp q hq)

lemma hb_zero {V : Type} [NormedAddCommGroup V] {D : Set (X M)} {f : Fn M V}
    (hB : 0 ≤ B) (h : ∀ p, f p = 0) : HB M D I α B f := by
  refine ⟨hB,fun p _ => by simpa only [h,norm_zero] using hB,fun p _ q _ => ?_⟩
  rw [h,h,sub_self,norm_zero]
  exact mul_nonneg hB (Real.rpow_nonneg (distance_nonneg _ _) _)

lemma raw_expansion (P : SchauderCover G) (ht : 0 < T)
    (hw : w ∈ Holder G.atlas (Icc 0 T) 2 α) (j : Fin P.count) {W : Correction E}
    (hW : ChartFormula G (frame P j) W)
    (p : X M × ℝ) (hp : p ∈ outer P j ×ˢ Icc 0 T) :
    Expansion (frame P j) W (w p.2) p.1 G :=
  hW.2 _ (P.inside j (Metric.ball_subset_closedBall hp.1)) _ (raw_regular P ht hw.2.1 hw.2.2.1 hw j p hp)

lemma jet_sub_coordinates (P : SchauderCover G) (ht : 0 < T)
    (hu : u ∈ Holder G.atlas (Icc 0 T) 2 α) (hv : v ∈ Holder G.atlas (Icc 0 T) 2 α)
    (j : Fin P.count) {W : Correction E} (hW : ChartFormula G (frame P j) W)
    (p : X M × ℝ) (hp : p ∈ outer P j ×ˢ Icc 0 T) :
    let a := frame P j
    let f := rawComponents P (u-v) j
    (∀ k i, (chartJet G a u p).2.2.2 k i - (chartJet G a v p).2.2.2 k i =
      Charts.dx M k (f i) p + ∑ l, W.firstOrder k i l p.1 * f l p) ∧
    ∀ k l i, chartSecond G a u k l i p - chartSecond G a v k l i p =
      Charts.dx M k (Charts.dx M l (f i)) p +
      (∑ r, ∑ m, W.gradient k l r i m p.1 * Charts.dx M r (f m) p) +
      ∑ m, W.value k l i m p.1 * f m p := by
  intro a f
  have h1 := raw_expansion P ht hu j hW p hp
  have h2 := raw_expansion P ht hv j hW p hp
  have h (i) : localField a ((u-v) p.2) i =
      localField a (u p.2) i - localField a (v p.2) i := by
    funext y
    simp only [localField,Pi.sub_apply,map_sub]
  have hval (i) : f i p = localField a (u p.2) i p.1 - localField a (v p.2) i p.1 :=
    congrFun (h i) p.1
  have hdx (k i) : Charts.dx M k (f i) p =
      spatialPartial a (u p.2) p.1 k i - spatialPartial a (v p.2) p.1 k i := by
    change fderiv ℝ (localField a ((u-v) p.2) i) p.1 (Pi.single k 1) = _
    rw [h,fderiv_sub ((raw_regular P ht hu.2.1 hu.2.2.1 hu j p hp i).differentiableAt (by simp))
      ((raw_regular P ht hv.2.1 hv.2.2.1 hv j p hp i).differentiableAt (by simp))]
    rfl
  have hxx (k l i) : Charts.dx M k (Charts.dx M l (f i)) p =
      d2 (M := M) (localField a (u p.2) i) p.1 k l -
      d2 (M := M) (localField a (v p.2) i) p.1 k l := by
    change d2 (M := M) (localField a ((u-v) p.2) i) p.1 k l = _
    rw [h,C06_04.d2_sub (raw_regular P ht hu.2.1 hu.2.2.1 hu j p hp i) (raw_regular P ht hv.2.1 hv.2.2.1 hv j p hp i)]
  constructor
  · intro k i
    change E.coord _ _ (first _ _ _ _) i - E.coord _ _ (first _ _ _ _) i = _
    rw [h1.1,h2.1,hdx]
    simp only [hval,mul_sub,Finset.sum_sub_distrib,a]
    abel
  intro k l i
  unfold chartSecond
  rw [h1.2,h2.2,hxx]
  simp only [hval,hdx,mul_sub,Finset.sum_sub_distrib,a]
  abel

set_option maxHeartbeats 800000 in
lemma chart_jet_bounds (P : SchauderCover G) (j : Fin P.count) (ha : 0 < α) (ha' : α < 1) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ t ∈ Ioc (0:ℝ) 1,
    ∀ u ∈ Holder G.atlas (Icc 0 t) 2 α, ∀ v ∈ Holder G.atlas (Icc 0 t) 2 α, u 0 = v 0 →
    let R := scaleNorm G.atlas (Icc 0 t) 2 α (u-v)
    let a := frame P j
    HB M (outer P j) (Icc 0 t) α (C * t ^ (((1+α)/2)*(1-α)) * R)
      (chartJet G a u - chartJet G a v) ∧
    ∀ k l i, HB M (outer P j) (Icc 0 t) α (H*R)
      (chartSecond G a u k l i - chartSecond G a v k l i) := by
  obtain ⟨W',hW⟩ := Reference.formulas G
  let W := W' (frame P j)
  have hw := (hW (frame P j)).1
  obtain ⟨U,hU,hu⟩ := uniform_smooth ha ha'
    (fun t : Ix M × Fin E.rank × Fin E.rank => W.firstOrder t.1 t.2.1 t.2.2)
    (fun _ => (hw.1 _ _ _).mono (P.inside j))
  obtain ⟨V,hV,hv⟩ := uniform_smooth ha ha'
    (fun t : Ix M × Ix M × Ix M × Fin E.rank × Fin E.rank =>
      W.gradient t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (fun _ => (hw.2.1 _ _ _ _ _).mono (P.inside j))
  obtain ⟨Z,hZ,hz⟩ := uniform_smooth ha ha'
    (fun t : Ix M × Ix M × Fin E.rank × Fin E.rank =>
      W.value t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun _ => (hw.2.2 _ _ _ _).mono (P.inside j))
  obtain ⟨B,hB,h⟩ := raw_first_jet_decay P ha ha'
  let d : ℝ := Fintype.card (Ix M)
  let m : ℝ := Fintype.card (Fin E.rank)
  have hd : 0 ≤ d := by unfold d; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  let C := B + m * (2*U*B)
  let H := B + d * (m * (2*V*B)) + m * (2*Z*B)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,H,hC,by unfold H; positivity,?_⟩
  intro t ht u h1 v h2 he R a
  have hh := h t ht (u-v) (holder_sub (uniqueDiffOn_Icc ht.1) h1 h2)
    (by simp [he]) j
  have eq := jet_sub_coordinates P ht.1 h1 h2 j (hW (frame P j))
  let s := t ^ (((1+α)/2)*(1-α))
  have hs : 0 ≤ s := Real.rpow_nonneg ht.1.le _
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hn : 0 ≤ C*s*R := by positivity
  have hb : B*s*R ≤ C*s*R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hs) hR
  constructor
  · refine hb_pair (hb_zero hn (fun p => sub_self _)) (hb_pair (hb_zero hn
      (fun p => sub_self _)) (hb_pair (hb_pi hn ?_) (hb_pi hn fun k => hb_pi hn ?_)))
    · intro i
      apply ((hh i).1.mono hb).restrict_eq (Subset.refl _)
      intro p _
      simp [chartJet,jet,rawComponents,a]
    intro i
    have hg := hb_add ((hh i).2.1 k) (hb_sum (show 0 ≤ 2*U*(B*s*R) by positivity)
      fun l => hb_mul (hu (k,i,l) _) (hh l).1)
    apply (hg.mono (show B*s*R + m*(2*U*(B*s*R)) ≤ C*s*R by unfold C; exact le_of_eq (by ring))).restrict_eq
      (Subset.refl _)
    exact fun p hp => (eq p hp).1 k i
  intro k l i
  have hs1 : B*s*R ≤ B*R := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hB.le (Real.rpow_le_one ht.1.le ht.2
      (mul_nonneg (by positivity) (sub_nonneg.mpr ha'.le)))) hR
  have hg := hb_add (hb_add ((hh i).2.2 k l)
    (hb_sum (show 0 ≤ m*(2*V*(B*R)) by positivity) fun r =>
      hb_sum (show 0 ≤ 2*V*(B*R) by positivity) fun n =>
        hb_mul (hv (k,l,r,i,n) _) (((hh n).2.1 r).mono hs1)))
    (hb_sum (show 0 ≤ 2*Z*(B*R) by positivity) fun n =>
      hb_mul (hz (k,l,i,n) _) ((hh n).1.mono hs1))
  apply (hg.mono (show B*R + d*(m*(2*V*(B*R))) + m*(2*Z*(B*R)) ≤ H*R by
    unfold H; exact le_of_eq (by ring))).restrict_eq (Subset.refl _)
  exact fun p hp => (eq p hp).2 k l i

lemma hb_translate {V : Type} [NormedAddCommGroup V] {D : Set (X M)}
    {f g : Fn M V} {H : ℝ} (h : HB M D I α B (f-g)) (k : HB M D I α H g) :
    HB M D I α (B+H) f := by
  refine ⟨add_nonneg h.pos k.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
  · simpa using (norm_add_le ((f-g) p) (g p)).trans (add_le_add (h.size p hp) (k.size p hp))
  rw [add_mul]
  have e := (norm_add_le ((f-g) p - (f-g) q) (g p - g q)).trans
    (add_le_add (h.diff p hp q hq) (k.diff p hp q hq))
  simp only [Pi.sub_apply,sub_sub_sub_comm (f p) (g p),sub_add_cancel] at e
  exact e

set_option maxHeartbeats 900000 in
lemma chart_coefficients (P : SchauderCover G) (j : Fin P.count)
    (hq : QuasilinearSystem G Q) {b : ℝ} (hb : 0 < b) {p : Path E}
    (hp : SmoothPath univ p) (hr : p ∈ Holder G.atlas (Icc 0 b) 2 α)
    (had : ∀ t ∈ Icc 0 b, admissible G Q t (p t)) :
    let a := frame P j
    let φ := fun z => (Q.A a z,Q.B a z)
    ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧ ∀ t ∈ Ioc 0 τ,
    ∀ u ∈ traceBall G (Icc 0 t) α 1 p,
      (∀ y ∈ outer P j ×ˢ Icc 0 t, chartJet G a u y ∈ Q.allowed a) ∧
      ∀ v ∈ traceBall G (Icc 0 t) α 1 p,
      HB M (outer P j) (Icc 0 t) α
        (C * t ^ (((1+α)/2)*(1-α)) * scaleNorm G.atlas (Icc 0 t) 2 α (u-v))
        (φ ∘ chartJet G a u - φ ∘ chartJet G a v) := by
  intro a φ
  have ha := hr.2.1
  have ha' := hr.2.2.1
  let D := Metric.closedBall (P.center j) (P.R j)
  let S := chartJet G a p '' (D ×ˢ Icc 0 b)
  have hd : IsCompact D := isCompact_closedBall _ _
  have hj : ∀ y ∈ D ×ˢ Icc 0 b, ContDiffAt ℝ ∞ (chartJet G a p) y :=
    fun y hy => (smooth_jets G uniqueDiffOn_univ hp a).1.contDiffAt
      (((domain_open G.closed a).prod isOpen_univ).mem_nhds ⟨P.inside j hy.1,trivial⟩)
  have hs : IsCompact S := (hd.prod isCompact_Icc).image_of_continuousOn
    (fun y hy => (hj y hy).continuousAt.continuousWithinAt)
  have hsub : S ⊆ Q.allowed a := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hq.2 a _ (domain_target (P.inside j hy.1)).2 _ _ univ isOpen_univ trivial
      (smooth_slice hp (mem_univ y.2))).1.mpr (had _ hy.2 _)
  obtain ⟨H,hH⟩ := compact_parabolic hd isCompact_Icc hj ha ha'
  obtain ⟨δ,L,hδ,hL,hin,hl⟩ := substitution_bound (M := M) (φ := φ) (hq.1 a).1 hs hsub
    ((hq.1 a).2.2.1.prodMk (hq.1 a).2.2.2) (1+H) (add_nonneg zero_le_one hH.pos)
  obtain ⟨C,_,hC,_,hc⟩ := chart_jet_bounds P j ha ha'
  let θ := ((1+α)/2)*(1-α)
  have hθ : 0 < θ := mul_pos (by positivity) (sub_pos.mpr ha')
  obtain ⟨τ,hτ,hsmall⟩ := small_power hθ C (lt_min hδ one_pos)
  refine ⟨min τ (min b 1),L*C,by positivity,by positivity,?_⟩
  intro t ht
  obtain ⟨htτ,htb,ht1⟩ := (and_congr_right fun _ => le_min_iff).mp (le_min_iff.mp ht.2)
  have hi : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl htb
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht1⟩
  have hpt := (restrict_holder (uniqueDiffOn_Icc hb) (uniqueDiffOn_Icc ht.1) hi hr).1
  have sub : outer P j ×ˢ Icc 0 t ⊆ D ×ˢ Icc 0 b := Set.prod_mono Metric.ball_subset_closedBall hi
  have Ht : HB M (outer P j) (Icc 0 t) α H (chartJet G a p) :=
    ⟨hH.pos,fun y hy => hH.size y (sub hy), fun y hy z hz => hH.diff y (sub hy) z (sub hz)⟩
  have aux (u) (hu : u ∈ traceBall G (Icc 0 t) α 1 p) :
      HB M (outer P j) (Icc 0 t) α (1+H) (chartJet G a u) ∧
      ∀ y ∈ outer P j ×ˢ Icc 0 t, dist (chartJet G a u y) (chartJet G a p y) ≤ δ := by
    have hh := (hc t ht' u hu.1 p hpt hu.2.1).1
    have h0 := ht.1
    have hle := (mul_le_of_le_one_right (show 0 ≤ C*t^θ by positivity)
      (ball_norm one_pos hu)).trans (hsmall t ⟨ht.1,htτ⟩).le
    have hle1 := hle.trans (min_le_right _ _)
    refine ⟨hb_translate ⟨zero_le_one,fun y hy => (hh.size y hy).trans hle1,
      fun y hy z hz => (hh.diff y hy z hz).trans (mul_le_mul_of_nonneg_right hle1
        (Real.rpow_nonneg (distance_nonneg _ _) _))⟩ Ht,fun y hy => ?_⟩
    rw [dist_eq_norm]
    exact (hh.size y hy).trans (hle.trans (min_le_left _ _))
  intro u hu
  constructor
  · intro y hy
    exact hin (Metric.mem_cthickening_of_dist_le _ _ δ S (Set.mem_image_of_mem _ (sub hy))
      ((aux u hu).2 y hy))
  intro v hv
  simp only [mul_assoc]
  have hh := hl _ _ _ _ _ _ (fun y hy => ⟨_,Set.mem_image_of_mem _ (sub hy),
    (aux u hu).2 y hy,(aux v hv).2 y hy⟩) (aux u hu).1 (aux v hv).1
    (hc t ht' u hu.1 v hv.1 (hu.2.1.trans hv.2.1.symm)).1
  simpa only [mul_assoc] using hh

private lemma hb_fst {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {D : Set (X M)} {f : Fn M (V × W)} (h : HB M D I α B f) :
    HB M D I α B (fun p => (f p).1) :=
  ⟨h.pos,fun p hp => (norm_fst_le (f p)).trans (h.size p hp),
    fun p hp q hq => (norm_fst_le (f p - f q)).trans (h.diff p hp q hq)⟩

private lemma hb_snd {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {D : Set (X M)} {f : Fn M (V × W)} (h : HB M D I α B f) :
    HB M D I α B (fun p => (f p).2) :=
  ⟨h.pos,fun p hp => (norm_snd_le (f p)).trans (h.size p hp),
    fun p hp q hq => (norm_snd_le (f p - f q)).trans (h.diff p hp q hq)⟩

/-- A single bound for all Hessian entries of the reference path in a
fixed chart, valid also on all shorter slabs. -/
lemma reference_second_bound (P : SchauderCover G) (j : Fin P.count)
    (ha : 0 < α) (ha' : α < 1) {p : Path E} (hp : SmoothPath univ p) (b : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ t ≤ b, ∀ k m i,
      HB M (outer P j) (Icc 0 t) α H (chartSecond G (frame P j) p k m i) := by
  let D := Metric.closedBall (P.center j) (P.R j)
  let a := frame P j
  have aux (r : Ix M × Ix M × Fin E.rank) :
      ∃ C : ℝ, 0 < C ∧ HB M D (Icc 0 b) α C (chartSecond G a p r.1 r.2.1 r.2.2) := by
    have hs := (smooth_jets G uniqueDiffOn_univ hp a).2 r.1 r.2.1 r.2.2
    have hd : IsCompact D := isCompact_closedBall _ _
    obtain ⟨C,hC⟩ := compact_parabolic hd (show IsCompact (Icc 0 b) from isCompact_Icc)
      (fun y hy => hs.contDiffAt (((domain_open G.closed a).prod isOpen_univ).mem_nhds
        ⟨P.inside j hy.1,trivial⟩)) ha ha'
    exact ⟨C+1,add_pos_of_nonneg_of_pos hC.pos one_pos,hC.mono (le_add_of_nonneg_right zero_le_one)⟩
  obtain ⟨H,hH,h⟩ := uniform_finite aux
  refine ⟨H,hH,?_⟩
  intro t ht k m i
  obtain ⟨C,hC,h'⟩ := h (k,m,i)
  have sub : outer P j ×ˢ Icc 0 t ⊆ D ×ˢ Icc 0 b :=
    Set.prod_mono Metric.ball_subset_closedBall (Icc_subset_Icc le_rfl ht)
  have h'' := h'.mono hC
  exact ⟨hH.le,fun y hy => h''.size y (sub hy),
    fun y hy z hz => h''.diff y (sub hy) z (sub hz)⟩

/- In each product the small factor comes from first jets with common trace.
Only a uniform bound is needed on the Hessian of a path in the unit ball. -/
set_option maxHeartbeats 1200000 in
lemma chart_error_small (P : SchauderCover G) (j : Fin P.count)
    (hq : QuasilinearSystem G Q) {b : ℝ} (hb : 0 < b) {p : Path E}
    (hp : SmoothPath univ p) (hr : p ∈ Holder G.atlas (Icc 0 b) 2 α)
    (had : ∀ t ∈ Icc 0 b, admissible G Q t (p t))
    (hA : LinearSystem G (Icc 0 b) α l L (frozen G Q p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Ioc 0 τ,
      ∀ u ∈ traceBall G (Icc 0 t) α 1 p, ∀ v ∈ traceBall G (Icc 0 t) α 1 p, ∀ i,
      HB M (outer P j) (Icc 0 t) α (ε * scaleNorm G.atlas (Icc 0 t) 2 α (u-v))
        (rawComponents P (localError G Q p (Icc 0 t) u v) j i) := by
  have ha := hr.2.1
  have ha' := hr.2.2.1
  obtain ⟨τ,C,hτ,hC,hc⟩ := chart_coefficients P j hq hb hp hr had
  obtain ⟨_,H,_,hH,hj⟩ := chart_jet_bounds P j ha ha'
  obtain ⟨Y,hY,hy⟩ := reference_second_bound P j ha ha' hp b
  let d : ℝ := Fintype.card (Ix M)
  let θ := ((1+α)/2)*(1-α)
  have hθ : 0 < θ := mul_pos (by positivity) (sub_pos.mpr ha')
  let D := d * (d * (2*C*H + 2*C*(H+Y))) + C
  obtain ⟨δ,hδ,hsmall⟩ := small_power hθ D hε
  refine ⟨min (min τ δ) (min b 1),by positivity,?_⟩
  intro t ht u hu v hv i
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp ht.2
  obtain ⟨htτ,htδ⟩ := le_min_iff.mp ht₁
  obtain ⟨htb,ht1⟩ := le_min_iff.mp ht₂
  have ht0 := ht.1
  have hi : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl htb
  have hs := (restrict_linear hi hA).1
  have hpt := (restrict_holder (uniqueDiffOn_Icc hb) (uniqueDiffOn_Icc ht0) hi hr).1
  have hpb : p ∈ traceBall G (Icc 0 t) α 1 p :=
    ⟨hpt,rfl,by rw [sub_self,(zero_holder G _ 2 ha ha').2]; exact zero_le⟩
  have hu' := hc t ⟨ht0,htτ⟩ u hu
  have hv' := hc t ⟨ht0,htτ⟩ v hv
  have hup := hu'.2 p hpb
  have huv := hu'.2 v hv
  let N := scaleNorm G.atlas (Icc 0 t) 2 α (u-v)
  let s := t ^ θ
  have hn : 0 ≤ N := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ s := Real.rpow_nonneg ht0.le _
  have hd : 0 ≤ d := by unfold d; positivity
  have he := hj t ⟨ht0,ht1⟩
  have hdif := (he u hu.1 v hv.1 (hu.2.1.trans hv.2.1.symm)).2
  have hbase (k m) := hb_translate (((he v hv.1 p hpt hv.2.1).2 k m i).mono
    (mul_le_of_le_one_right hH.le (ball_norm one_pos hv))) (hy t htb k m i)
  have hm (k m) := hb_add
    (hb_mul ((hb_cast (K := K) (hb_apply (hb_apply (hb_fst hup) k) m)).mono
      (mul_le_of_le_one_right (show 0 ≤ C*s by positivity) (ball_norm one_pos hu)))
      (hdif k m i))
    (hb_mul (hb_cast (K := K) (hb_apply (hb_apply (hb_fst huv) k) m)) (hbase k m))
  let Z := 2*(C*s)*(H*N) + 2*(C*s*N)*(H+Y)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have total := hb_add (hb_sum (mul_nonneg hd hZ) fun k => hb_sum hZ (hm k))
    (hb_apply (hb_snd huv) i)
  have bound : d*(d*Z) + C*s*N ≤ ε*N := by
    calc
      _ = D*s*N := by unfold D Z; ring
      _ ≤ ε*N := mul_le_mul_of_nonneg_right (hsmall t ⟨ht0,htδ⟩).le hn
  apply (total.mono bound).restrict_eq (Subset.refl _)
  intro y hy'
  exact QuasiChartTransfer.error_formula P j hq hs ht0 hu.1 hv.1 y hy'
    (hu'.1 y hy') (hv'.1 y hy') i

private lemma common_interval {ι : Type} [Fintype ι] {P : ι → ℝ → Prop}
    (h : ∀ j, ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Ioc 0 τ, P j t) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Ioc 0 τ, ∀ j, P j t := by
  classical
  have aux (s : Finset ι) : ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Ioc 0 τ, ∀ j ∈ s, P j t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨b,hb,h₁⟩ := ih
      obtain ⟨a,ha,h₂⟩ := h i
      refine ⟨min a b,lt_min ha hb,?_⟩
      intro t ht j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h₂ t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
      exact h₁ t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩ j hj
  simpa using aux Finset.univ

lemma local_error_small (hq : QuasilinearSystem G Q) {b : ℝ} (hb : 0 < b) {p : Path E}
    (hp : SmoothPath univ p) (hr : p ∈ Holder G.atlas (Icc 0 b) 2 α)
    (had : ∀ t ∈ Icc 0 b, admissible G Q t (p t))
    (hA : LinearSystem G (Icc 0 b) α l L (frozen G Q p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Ioc 0 τ,
      ∀ u ∈ traceBall G (Icc 0 t) α 1 p, ∀ v ∈ traceBall G (Icc 0 t) α 1 p,
      ForcingBound G (Icc 0 t) α (ε * scaleNorm G.atlas (Icc 0 t) 2 α (u-v))
        (localError G Q p (Icc 0 t) u v) := by
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨C,hC,h⟩ := QuasiChartTransfer.raw_forcing P hr.2.1 hr.2.2.1
  obtain ⟨τ,hτ,hτ'⟩ := common_interval fun j =>
    chart_error_small P j hq hb hp hr had hA (div_pos hε hC)
  refine ⟨τ,hτ,?_⟩
  intro t ht u hu v hv
  have he := h (Icc 0 t) (ε/C * scaleNorm G.atlas (Icc 0 t) 2 α (u-v))
    (localError G Q p (Icc 0 t) u v)
    (mul_nonneg (div_pos hε hC).le ENNReal.toReal_nonneg)
    (fun j i => hτ' t ht j u hu v hv i)
  rwa [← mul_assoc,mul_div_cancel₀ _ hC.ne'] at he

/-- Control the local residual and its real directional derivative on the
same slab. The latter bound follows by taking componentwise limits. -/
theorem jet_estimate : JetEstimate := by
  intro N V inst E g q a b ha ha' hb hq p hp hr had ε hε
  obtain ⟨l,L,hA⟩ := frozen_system hq hp had isCompact_Icc ha ha'
  obtain ⟨τ,hτ,h⟩ := local_error_small hq hb hp hr had hA hε
  refine ⟨1,min b τ,one_pos,lt_min hb hτ,?_⟩
  intro t ht
  obtain ⟨htb,htτ⟩ := le_min_iff.mp ht.2
  have hi := uniqueDiffOn_Icc ht.1
  have hs : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl htb
  have hpt := (restrict_holder (uniqueDiffOn_Icc hb) hi hs hr).1
  have hdiff := h t ⟨ht.1,htτ⟩
  refine ⟨hdiff,?_⟩
  have hd := QuasiDirectional.directional g q a t l L ε 1 p hq ha ha' ht.1 hε one_pos
    hp (fun s hst => had s (hs hst)) hpt (restrict_linear hs hA).1
    (fun _ hu _ hv => holder_add hi hu hv)
    (fun _ hw s => path_scale hi hw s)
    (fun u hu v hv j i =>
      let h' := hdiff u hu v hv j i
      ⟨h'.pos,h'.size,h'.diff⟩)
  obtain ⟨D,hD,hder⟩ := hd
  refine ⟨D,hD,?_⟩
  intro w hw hz
  obtain ⟨hB,he⟩ := hder w hw hz
  refine ⟨?_,he⟩
  intro j i
  exact ⟨(hB j i).1,(hB j i).2.1,(hB j i).2.2⟩

theorem short_time : localResult := short_time_of_jet_estimate jet_estimate

end IndexGeometry.GEO12.Parabolic.QuasilinearLocal
