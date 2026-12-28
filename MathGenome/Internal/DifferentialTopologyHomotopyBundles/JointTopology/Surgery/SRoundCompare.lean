import Mathlib.Analysis.Calculus.Deriv.Prod
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRoundCompare
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace JointTopology.RoundCompare
open scoped ContDiff Topology
open Set Filter
variable {Z : Type*} [TopologicalSpace Z]

private def Good (a : Factor Z) (m w s : ℝ) (z : Z) : Prop :=
  m < a.val z w s ∧ DifferentiableAt ℝ (a.val z w) s ∧
  0 < a.val z w s + (s+w)*deriv (a.val z w) s ∧
  0 < a.val z w s + (s-w)*deriv (a.val z w) s

private lemma goodNear (a : Factor Z) (z : Z) :
    ∀ᶠ p : Z × ℝ × ℝ × ℝ in 𝓝 (z,0,0,0), Good a p.2.2.2 p.2.1 p.2.2.1 p.1 := by
  let f := fun p : Z × ℝ × ℝ × ℝ => (p.1,p.2.1,p.2.2.1)
  have hf : ContinuousAt f (z,0,0,0) := by unfold f; fun_prop
  have hc := (a.cont z).comp (f := f) hf
  have hd := (a.dc z).comp (f := f) hf
  have hw : ContinuousAt (fun p : Z × ℝ × ℝ × ℝ => p.2.1) (z,0,0,0) := by fun_prop
  have hs : ContinuousAt (fun p : Z × ℝ × ℝ × ℝ => p.2.2.1) (z,0,0,0) := by fun_prop
  have hm : ContinuousAt (fun p : Z × ℝ × ℝ × ℝ => p.2.2.2) (z,0,0,0) := by fun_prop
  exact (hm.eventually_lt hc (a.pos z)).and ((hf.eventually (a.diff z)).and
    ((continuousAt_const.eventually_lt (hc.add ((hs.add hw).mul hd))
      (by simpa [f] using a.pos z)).and
    (continuousAt_const.eventually_lt (hc.add ((hs.sub hw).mul hd))
      (by simpa [f] using a.pos z))))

private lemma uniform [CompactSpace Z] (A B : Faces Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ z w s, box r w s →
      Good A.a r w s z ∧ Good A.b r w s z ∧ Good B.a r w s z ∧ Good B.b r w s z := by
  let S : Set (Z × ℝ × ℝ × ℝ) := {p | Good A.a p.2.2.2 p.2.1 p.2.2.1 p.1 ∧
    Good A.b p.2.2.2 p.2.1 p.2.2.1 p.1 ∧ Good B.a p.2.2.2 p.2.1 p.2.2.1 p.1 ∧
    Good B.b p.2.2.2 p.2.1 p.2.2.1 p.1}
  have hs : (univ : Set Z) ×ˢ {(0,0,0)} ⊆ interior S := by
    rintro ⟨z,p⟩ ⟨_,hp⟩
    obtain rfl : p = (0,0,0) := hp
    exact mem_interior_iff_mem_nhds.mpr ((goodNear A.a z).and ((goodNear A.b z).and
      ((goodNear B.a z).and (goodNear B.b z))))
  obtain ⟨U,V,_,ho,hu,hv,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior hs
  obtain ⟨d,hd,hdv⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hv (mem_singleton _)))
  obtain ⟨r,hr,hrd⟩ := exists_between (lt_min hd hδ)
  refine ⟨r,hr,(lt_min_iff.mp hrd).2,fun z w s hws =>
    @interior_subset _ _ S (z,w,s,r) (h ⟨hu (mem_univ _),hdv ?_⟩)⟩
  simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
  have h' := (lt_min_iff.mp hrd).1
  exact ⟨hws.1.trans h', hws.2.trans h', by rwa [abs_of_pos hr]⟩

variable {r e σ t w s c : ℝ} {A B : Faces Z} {P Q : Profile e}

private lemma mix_lt {x y a : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : a < x) (hy : a < y) :
    a < mix t x y := by
  unfold mix
  rcases ht.2.eq_or_lt with h|h
  · rw [h]; simpa
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hx),
    mul_nonneg ht.1 (sub_nonneg.mpr hy.le)]

private lemma mix_abs {x y : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |mix t x y| ≤ 1 := by
  unfold mix
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (abs_le.mp hy).1 ht.1]
  · nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (abs_le.mp hy).2 ht.1]

private def OK (A B : Faces Z) (r : ℝ) :=
  ∀ z w s, box r w s →
      Good A.a r w s z ∧ Good A.b r w s z ∧ Good B.a r w s z ∧ Good B.b r w s z

private lemma regular (H : OK A B r) (ht : t ∈ Icc (0:ℝ) 1) (hσ : |σ| = 1)
    (P Q : Profile e) (z : Z) (h : box r w s) :
    0 < deriv (level σ A B P Q t z w) s := by
  obtain ⟨a,b,d,f⟩ := H z w s h
  have dm (X Y : Factor Z) (hx : Good X r w s z) (hy : Good Y r w s z) :=
    (hx.2.1.hasDerivAt.const_mul (1-t)).add (hy.2.1.hasDerivAt.const_mul t)
  have du := ((hasDerivAt_id' s).add_const w).mul (dm _ _ a d)
  have dv := ((hasDerivAt_id' s).sub_const w).mul (dm _ _ b f)
  have chain (R : Profile e) := (R.smooth.differentiable (by simp)
    ((s+w)*mix t (A.a.val z w s) (B.a.val z w s) -
      (s-w)*mix t (A.b.val z w s) (B.b.val z w s))).hasDerivAt.comp s (du.sub dv)
  have ds := (du.add dv).sub ((((chain P).const_mul (1-t)).add
    ((chain Q).const_mul t)).const_mul σ)
  rw [show deriv (level σ A B P Q t z w) s = _ from ds.deriv]
  have aux (u v x y : ℝ) (hu : 0 < u) (hv : 0 < v) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
      0 < u + v - σ * ((1-t)*(x*(u-v)) + t*(y*(u-v))) := by
    have hh : |σ * mix t x y * (u-v)| ≤ |u-v| := by
      rw [abs_mul, abs_mul, hσ, one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (mix_abs ht hx hy)
    have hh' : |u-v| < u+v := abs_lt.mpr ⟨by linarith,by linarith⟩
    unfold mix at hh
    linarith only [lt_of_le_of_lt (le_abs_self _) (hh.trans_lt hh')]
  apply aux _ _ _ _ _ _ (P.slope _) (Q.slope _)
  · have hh := mix_lt ht a.2.2.1 d.2.2.1
    unfold mix at hh
    dsimp
    linarith only [hh]
  · have hh := mix_lt ht b.2.2.2 f.2.2.2
    unfold mix at hh
    dsimp
    linarith only [hh]

private lemma rootSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} {L : E × ℝ → ℝ} {x : E} {U : Set ℝ}
    (ho : IsOpen U) (hg : g x ∈ U) (hz : L (x,g x) = 0)
    (hs : ContDiffAt ℝ ∞ L (x,g x)) (hd : 0 < deriv (fun y => L (x,y)) (g x))
    (hu : ∀ᶠ p in 𝓝 x, ∀ y ∈ U, L (p,y) = 0 → g p = y) :
    ContDiffAt ℝ ∞ g x := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : ((fderiv ℝ L (x,g x)).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    have he := ((hs.differentiableAt hn).hasFDerivAt.comp_hasDerivAt (g x)
      ((hasDerivAt_const (g x) x).prodMk (hasDerivAt_id' (g x)))).deriv
    let a := deriv (fun y => L (x,y)) (g x)
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 a hd.ne'), ContinuousLinearMap.ext_ring ?_⟩
    change a * 1 = fderiv ℝ L (x,g x) (0,1)
    rw [mul_one]
    exact he
  have hc := hs.contDiffAt_implicitFunction hn hi
  apply hc.congr_of_eventuallyEq
  have hv := hc.continuousAt.eventually (ho.eventually_mem (show
    hs.implicitFunction hn hi (x,g x).1 ∈ U by rw [hs.implicitFunction_apply_self]; exact hg))
  filter_upwards [hu,hv,hs.eventually_apply_implicitFunction hn hi] with p hp h1 h2
  exact hp _ h1 (h2.trans hz)

private def endLevel (σ : ℝ) (A : Faces Z) (P : Profile e) (z : Z) (w s : ℝ) :=
  let u := (s+w)*A.a.val z w s
  let v := (s-w)*A.b.val z w s
  u+v-σ*P.f (u-v)

private lemma diffOfPos {f : ℝ → ℝ} {x : ℝ} (h : 0 < deriv f x) : DifferentiableAt ℝ f x :=
  by_contra fun hn => h.ne' (deriv_zero_of_not_differentiableAt hn)

private lemma mono {f : ℝ → ℝ} (h : ∀ x, |x| < r → 0 < deriv f x) :
    StrictMonoOn f (Ioo (-r) r) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (diffOfPos (h x (abs_lt.mpr hx))).continuousAt.continuousWithinAt)
    fun x hx => h x (abs_lt.mpr (show x ∈ Ioo (-r) r from interior_subset hx))

private lemma farRoot (hr : 0 < r) (hc : 0 < c) (he : e < c*r)
    (hσ : |σ| = 1) (P : Profile e) {a b : ℝ} (ha : r < a) (hb : r < b)
    (hw : c ≤ |w|) :
    let s := σ * |w|
    let u := (s+w)*a
    let v := (s-w)*b
    u+v-σ*P.f (u-v) = 0 := by
  have h1 := mul_le_mul_of_nonneg_right hw hr.le
  have h2 := mul_le_mul_of_nonneg_left ha.le (abs_nonneg w)
  have h3 := mul_le_mul_of_nonneg_left hb.le (abs_nonneg w)
  have h4 := mul_pos hc hr
  dsimp
  rcases eq_or_eq_neg_of_abs_eq hσ with h|h <;> rw [h] <;>
    rcases le_total 0 w with hw'|hw' <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hw'] at * <;>
    rw [P.tail _ (by apply le_abs.mpr; first | left; linarith | right; linarith)] <;>
    first | rw [abs_of_nonneg (by linarith)]; ring | rw [abs_of_nonpos (by linarith)]; ring

private lemma signBound (P : Profile e) (hσ : |σ| = 1) (u v : ℝ) :
    |σ * P.f (u-v)| ≤ |u-v| + e := by
  rw [abs_mul, hσ, one_mul, abs_of_nonneg ((abs_nonneg _).trans (P.bounds _).1)]
  exact (P.bounds _).2

private lemma roots (hr : 0 < r) (hc : 0 < c) (hcr : 2*c < r) (he : e < c*r)
    (hσ : |σ| = 1) (P : Profile e)
    (ha : ∀ z w s, box r w s → r < A.a.val z w s ∧ r < A.b.val z w s)
    (hd : ∀ z w s, box r w s → 0 < deriv (endLevel σ A P z w) s)
    (z : Z) (w : ℝ) :
    ∃ y : ℝ, (|w| < r → |y| < r ∧ endLevel σ A P z w y = 0) ∧
      (c ≤ |w| → y = σ * |w|) ∧ (|w| < c → |y| ≤ 2*c) := by
  rcases le_or_gt c |w| with hw|hw
  · refine ⟨σ * |w|,fun h => ?_,fun _ => rfl,fun h => (hw.not_gt h).elim⟩
    have hy : abs (σ * |w|) < r := by rwa [abs_mul,hσ,one_mul,abs_abs]
    have hh := ha z w _ ⟨h,hy⟩
    exact ⟨hy,farRoot hr hc he hσ P hh.1 hh.2 hw⟩
  have hwr : |w| < r := by linarith
  have hb (s : ℝ) (hs : s ∈ Icc (-(2*c)) (2*c)) : box r w s :=
    ⟨hwr, (abs_le.mpr hs).trans_lt hcr⟩
  have cont : ContinuousOn (endLevel σ A P z w) (Icc (-(2*c)) (2*c)) :=
    fun x hx => (diffOfPos (hd z w x (hb x hx))).continuousAt.continuousWithinAt
  have hl : -(2*c) ≤ 2*c := by linarith
  have h0 := mul_pos hc hr
  obtain ⟨hw1,hw2⟩ := abs_lt.mp hw
  have hneg : endLevel σ A P z w (-(2*c)) ≤ 0 := by
    obtain ⟨a,b⟩ := ha z w _ (hb _ (left_mem_Icc.mpr hl))
    have u := mul_lt_mul_of_pos_right (show c < -(-(2*c)+w) by linarith) (hr.trans a)
    have v := mul_lt_mul_of_pos_right (show c < -(-(2*c)-w) by linarith) (hr.trans b)
    have aux (x y : ℝ) (hx : x < -(c*r)) (hy : y < -(c*r)) :
        x+y-σ*P.f (x-y) ≤ 0 := by
      have hh := (abs_le.mp (signBound P hσ x y)).1
      cases le_total x y with
      | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh; linarith
      | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh; linarith
    exact aux _ _ (by nlinarith [mul_lt_mul_of_pos_left a hc]) (by nlinarith [mul_lt_mul_of_pos_left b hc])
  have hpos : 0 ≤ endLevel σ A P z w (2*c) := by
    obtain ⟨a,b⟩ := ha z w _ (hb _ (right_mem_Icc.mpr hl))
    have u := mul_lt_mul_of_pos_right (show c < 2*c+w by linarith) (hr.trans a)
    have v := mul_lt_mul_of_pos_right (show c < 2*c-w by linarith) (hr.trans b)
    have aux (x y : ℝ) (hx : c*r < x) (hy : c*r < y) :
        0 ≤ x+y-σ*P.f (x-y) := by
      have hh := (abs_le.mp (signBound P hσ x y)).2
      cases le_total x y with
      | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh; linarith
      | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh; linarith
    exact aux _ _ ((mul_lt_mul_of_pos_left a hc).trans u) ((mul_lt_mul_of_pos_left b hc).trans v)
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hl cont (show (0:ℝ) ∈ _ from ⟨hneg,hpos⟩)
  exact ⟨y,fun _ => ⟨(hb _ hy).2,hy'⟩,fun h => (hw.not_ge h).elim,fun _ => abs_le.mpr hy⟩

private structure Graph (A : Faces Z) (P : Profile e) (σ r c : ℝ) where
  g : Z → ℝ → ℝ
  root : ∀ z w, |w| < r → |g z w| < r ∧ endLevel σ A P z w (g z w) = 0
  far : ∀ z w, c ≤ |w| → g z w = σ * |w|
  small : ∀ z w, |w| < c → |g z w| ≤ 2*c
  pos : ∀ z w s, box r w s → 0 < deriv (endLevel σ A P z w) s

private lemma graphExists (hr : 0 < r) (hc : 0 < c) (hcr : 2*c < r) (he : e < c*r)
    (hσ : |σ| = 1) (P : Profile e)
    (ha : ∀ z w s, box r w s → r < A.a.val z w s ∧ r < A.b.val z w s)
    (hd : ∀ z w s, box r w s → 0 < deriv (endLevel σ A P z w) s) :
    Nonempty (Graph A P σ r c) := by
  choose g hg using roots hr hc hcr he hσ P ha hd
  exact ⟨g,fun z w => (hg z w).1,fun z w => (hg z w).2.1,fun z w => (hg z w).2.2,hd⟩

variable (D : Graph A P σ r c) (J : Graph B Q σ r c)

private lemma Graph.sign (D : Graph A P σ r c) (z : Z) (hw : |w| < r) (hs : |s| < r) :
    0 ≤ endLevel σ A P z w s ↔ D.g z w ≤ s := by
  obtain ⟨hy,hz⟩ := D.root z w hw
  rw [← hz]
  exact (mono (fun y h => D.pos z w y ⟨hw,h⟩)).le_iff_le (abs_lt.mp hy) (abs_lt.mp hs)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private def Test (z : E → Z) (x : E) (r : ℝ) (C : Factor Z) :=
  ∀ w s, box r w s →
    ContDiffAt ℝ ∞ (fun p : E × ℝ × ℝ => C.val (z p.1) p.2.1 p.2.2) (x,w,s)

private lemma Graph.smooth (D : Graph A P σ r c) {z : E → Z} {x : E}
    (ha : Test z x r A.a) (hb : Test z x r A.b) (hw : |w| < r) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => D.g (z p.1) p.2) (x,w) := by
  obtain ⟨hy,hz⟩ := D.root (z x) w hw
  let L := fun p : (E × ℝ) × ℝ => endLevel σ A P (z p.1.1) p.1.2 p.2
  apply rootSmooth (L := L) (isOpen_Ioo (a := -r) (b := r)) (abs_lt.mp hy) hz _
    (D.pos (z x) _ _ ⟨hw,hy⟩)
  · have hn : ∀ᶠ p : E × ℝ in 𝓝 (x,w), |p.2| < r :=
      (continuous_snd.abs.continuousAt.eventually_lt continuousAt_const hw)
    filter_upwards [hn] with p hp
    intro y h h0
    obtain ⟨h1,h2⟩ := D.root (z p.1) p.2 hp
    exact (mono (fun s hs => D.pos (z p.1) p.2 s ⟨hp,hs⟩)).injOn
      (abs_lt.mp h1) h (h2.trans h0.symm)
  · let k := fun p : (E × ℝ) × ℝ => (p.1.1,p.1.2,p.2)
    have hk : ContDiffAt ℝ ∞ k ((x,w),D.g (z x) w) := by unfold k; fun_prop
    have du := (contDiffAt_snd.add (contDiffAt_snd.comp _ contDiffAt_fst)).mul
      ((ha w _ ⟨hw,hy⟩).comp (f := k) _ hk)
    have dv := (contDiffAt_snd.sub (contDiffAt_snd.comp _ contDiffAt_fst)).mul
      ((hb w _ ⟨hw,hy⟩).comp (f := k) _ hk)
    exact (du.add dv).sub (contDiffAt_const.mul (P.smooth.contDiffAt.comp _ (du.sub dv)))

private def shift (z : Z) (w : ℝ) := J.g z w - D.g z w

private lemma shiftSmooth (hcr : c < r) {z : E → Z} {x : E}
    (h : ∀ C ∈ [A.a,A.b,B.a,B.b], Test z x r C) (w : ℝ) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => shift D J (z p.1) p.2) (x,w) := by
  by_cases hw : |w| < r
  · exact (J.smooth (h _ (by simp)) (h _ (by simp)) hw).sub
      (D.smooth (h _ (by simp)) (h _ (by simp)) hw)
  have hn : ∀ᶠ p : E × ℝ in 𝓝 (x,w), c < |p.2| :=
    continuousAt_const.eventually_lt continuous_snd.abs.continuousAt (hcr.trans_le (le_of_not_gt hw))
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [hn] with p hp
  simp [shift, D.far _ _ hp.le,J.far _ _ hp.le]

private structure Cut (r c : ℝ) where
  η : ℝ → ℝ
  smooth : ContDiff ℝ ∞ η
  off : ∀ s, r ≤ |s| → η s = 0
  onCore : ∀ s, |s| ≤ 2*c → η s = 1
  bound : ∀ s, 8*c*|deriv η s| < 1
  pos : 0 < c
  lt : 2*c < r

private lemma cutExists (hr : 0 < r) : ∃ c, Nonempty (Cut r c) := by
  let η : ContDiffBump (0:ℝ) := ⟨r/2,r,by linarith,by linarith⟩
  have hs : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
  obtain ⟨M,hM⟩ := η.hasCompactSupport.deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  have hn : ∀ᶠ x : ℝ in 𝓝 0, 8*x*M < 1 :=
    (show ContinuousAt (fun x : ℝ => 8*x*M) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  obtain ⟨c,hc,hm⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (r/4) from Ioo_mem_nhdsGT (show 0 < r/4 by linarith)).and
    (hn.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hc0,hc1⟩ := hc
  refine ⟨c,⟨η,hs,fun s h => η.zero_of_le_dist ?_,fun s h =>
    η.one_of_mem_closedBall ?_,fun s => ?_,hc0,by linarith⟩⟩
  · simpa [Real.dist_eq,η]
  · rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    change |s| ≤ r/2
    linarith
  · have hh := hM s
    rw [Real.norm_eq_abs] at hh
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity)) hm

variable (K : Cut r c)

private def motion (t : ℝ) (z : Z) (w s : ℝ) := s + t * shift D J z w * K.η s

private lemma motionPos (ht : |t| < 2) (z : Z) (w s : ℝ) :
    0 < deriv (motion D J K t z w) s := by
  have hb : |shift D J z w| ≤ 4*c := by
    rcases le_or_gt c |w| with hw|hw
    · simp only [shift,D.far _ _ hw,J.far _ _ hw,sub_self,abs_zero]
      linarith [K.pos]
    exact (abs_sub _ _).trans (by linarith [D.small z w hw,J.small z w hw])
  have hd := (K.smooth.differentiable (by simp) s).hasDerivAt
  rw [show deriv (motion D J K t z w) s = _ from
    ((hasDerivAt_id' s).add (hd.const_mul (t * shift D J z w))).deriv]
  have ht' : |t * shift D J z w| ≤ 8*c := by
    rw [abs_mul]
    exact (mul_le_mul ht.le hb (abs_nonneg _) (by norm_num)).trans (by linarith)
  have h : |t * shift D J z w * deriv K.η s| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans_lt (K.bound s)
  linarith [(abs_lt.mp h).1]

private lemma motionOff (z : Z) (h : ¬ box r w s) : motion D J K t z w s = s := by
  by_cases hs : |s| < r
  · have hw : c ≤ |w| := by
      have := le_of_not_gt (show ¬ |w| < r from fun hh => h ⟨hh,hs⟩)
      linarith [K.pos,K.lt]
    simp [motion,shift,D.far _ _ hw,J.far _ _ hw]
  simp [motion,K.off s (le_of_not_gt hs)]

private lemma motionOnto (ht : |t| < 2) (z : Z) (w : ℝ) :
    Function.Surjective (motion D J K t z w) := by
  intro y
  by_cases h : |y| < r
  · have hr : 0 < r := (abs_nonneg _).trans_lt h
    have h1 : motion D J K t z w (-r) = -r :=
      motionOff D J K z (fun hh => by simpa [abs_of_pos hr] using hh.2)
    have h2 : motion D J K t z w r = r :=
      motionOff D J K z (fun hh => by simpa [abs_of_pos hr] using hh.2)
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -r ≤ r by linarith)
      (show ContinuousOn (motion D J K t z w) _ from fun x _ =>
        (diffOfPos (motionPos D J K ht z w x)).continuousAt.continuousWithinAt)
      (show y ∈ _ by rw [h1,h2]; exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩)
    exact ⟨x,hx⟩
  exact ⟨y,motionOff D J K z (fun hh => h hh.2)⟩

private lemma motionSmooth {z : E → Z} {x : E}
    (h : ∀ C ∈ [A.a,A.b,B.a,B.b], Test z x r C) (t w s : ℝ) :
    ContDiffAt ℝ ∞
      (fun p : (E × ℝ × ℝ) × ℝ => motion D J K p.1.2.1 (z p.1.1) p.1.2.2 p.2) ((x,t,w),s) := by
  let k := fun p : (E × ℝ × ℝ) × ℝ => (p.1.1,p.1.2.2)
  have hk : ContDiffAt ℝ ∞ k ((x,t,w),s) := by unfold k; fun_prop
  have ht : ContDiffAt ℝ ∞ (fun p : (E × ℝ × ℝ) × ℝ => p.1.2.1) ((x,t,w),s) := by fun_prop
  have hs := shiftSmooth (z := z) (x := x) D J (by linarith [K.pos,K.lt]) h w
  have hd := hs.comp (f := k) ((x,t,w),s) hk
  exact contDiffAt_snd.add ((ht.mul hd).mul (K.smooth.contDiffAt.comp _ contDiffAt_snd))

private lemma timeBound (ht : t ∈ Icc (0:ℝ) 1) : |t| < 2 := by
  rw [abs_of_nonneg ht.1]; linarith [ht.2]

private lemma inverseSmooth :
    SmoothFamily A B r (fun t z w => Function.invFun (motion D J K t z w)) := by
  intro E _ _ _ z x h t ht w s
  let F := fun p : (E × ℝ × ℝ) × ℝ => motion D J K p.1.2.1 (z p.1.1) p.1.2.2 p.2
  let L := fun q : ((E × ℝ × ℝ) × ℝ) × ℝ => F (q.1.1,q.2) - q.1.2
  let y := Function.invFun (motion D J K t (z x) w) s
  have hy : motion D J K t (z x) w y = s :=
    Function.rightInverse_invFun (motionOnto D J K (timeBound ht) _ _) s
  refine rootSmooth (L := L) isOpen_univ (mem_univ _) (sub_eq_zero.mpr hy) ?_ ?_ ?_
  · let k := fun q : ((E × ℝ × ℝ) × ℝ) × ℝ => (q.1.1,q.2)
    have hk : ContDiffAt ℝ ∞ k (((x,t,w),s),y) := by unfold k; fun_prop
    exact ((motionSmooth D J K h t w y).comp (f := k) _ hk).sub
      (contDiffAt_snd.comp _ contDiffAt_fst)
  · have hd := motionPos D J K (timeBound ht) (z x) w y
    exact (show 0 < deriv (fun a => motion D J K t (z x) w a - s) y by
      rw [((diffOfPos hd).hasDerivAt.sub_const s).deriv]; exact hd)
  · have hn : ∀ᶠ p : (E × ℝ × ℝ) × ℝ in 𝓝 ((x,t,w),s), |p.1.2.1| < 2 :=
      (show ContinuousAt (fun p : (E × ℝ × ℝ) × ℝ => |p.1.2.1|) ((x,t,w),s)
        by fun_prop).eventually_lt continuousAt_const (timeBound ht)
    filter_upwards [hn] with p hp
    intro a _ ha
    have eq : motion D J K p.1.2.1 (z p.1.1) p.1.2.2 a = p.2 := sub_eq_zero.mp ha
    exact (strictMono_of_deriv_pos (motionPos D J K hp (z p.1.1) p.1.2.2)).injective
      ((Function.rightInverse_invFun (motionOnto D J K hp _ _) p.2).trans eq.symm)

private lemma onGraph (z : Z) (w t : ℝ) :
    motion D J K t z w (D.g z w) = D.g z w + t * (J.g z w - D.g z w) := by
  rcases le_or_gt c |w| with hw|hw
  · simp [motion,shift,D.far _ _ hw,J.far _ _ hw]
  simp [motion,shift,K.onCore _ (D.small _ _ hw)]

private lemma atZero : level σ A B P Q 0 = endLevel σ A P := by
  funext z w s
  simp [level,endLevel,mix]

private lemma atOne : level σ A B P Q 1 = endLevel σ B Q := by
  funext z w s
  simp [level,endLevel,mix]

private lemma Graph.boundary (D : Graph A P σ r c) :
    BoundaryGraph A r (endLevel σ A P) D.g := by
  refine ⟨D.root,?_⟩
  intro E _ _ _ z x h w hw
  exact D.smooth (z := z) (x := x) (h _ (by simp)) (h _ (by simp)) hw

include D J K in
private lemma transport {δ : ℝ} (hδ : r < δ) :
    Transport A B r δ (level σ A B P Q) := by
  refine ⟨D.g,J.g,motion D J K,fun t z w => Function.invFun (motion D J K t z w),
    ?_,?_,?_,inverseSmooth D J K,?_,?_⟩
  · rw [atZero]; exact D.boundary
  · rw [atOne]; exact J.boundary
  · intro E _ _ _ z x h t _ w s
    exact motionSmooth D J K (z := z) (x := x) h t w s
  · intro z w s
    simp [motion]
  intro t ht z w
  have hm := strictMono_of_deriv_pos (motionPos D J K (timeBound ht) z w)
  refine ⟨hm,Function.leftInverse_invFun hm.injective,
    Function.rightInverse_invFun (motionOnto D J K (timeBound ht) z w),
    fun s h => motionOff D J K z (fun hh => h ⟨hh.1.trans hδ,hh.2.trans hδ⟩),
    fun s => motionOff D J K z,fun hw => ?_⟩
  refine ⟨by rw [onGraph]; unfold mix; ring,?_,?_⟩
  · simp_rw [onGraph]
    simpa using (((hasDerivAt_id' t).mul_const (J.g z w - D.g z w)).const_add (D.g z w))
  intro s hs
  rw [atZero,atOne]
  have h1 := strictMono_of_deriv_pos (motionPos D J K (show |(1:ℝ)| < 2 by norm_num) z w)
  have hl : motion D J K 1 z w (-r) = -r :=
    motionOff D J K z (fun hh => by
      have hr := (abs_nonneg w).trans_lt hw
      simpa [abs_of_pos hr] using hh.2)
  have hu : motion D J K 1 z w r = r :=
    motionOff D J K z (fun hh => by
      have hr := (abs_nonneg w).trans_lt hw
      simpa [abs_of_pos hr] using hh.2)
  have hs' : |motion D J K 1 z w s| < r := abs_lt.mpr
    ⟨hl.symm.trans_lt (h1 (abs_lt.mp hs).1),(h1 (abs_lt.mp hs).2).trans_eq hu⟩
  have eq : motion D J K 1 z w (D.g z w) = J.g z w := by rw [onGraph]; ring
  refine ⟨D.sign z hw hs,J.sign z hw hs,?_⟩
  rw [D.sign z hw hs,J.sign z hw hs',← eq,h1.le_iff_le]

/-- Both rounded graphs are measured on the same diagonal lines. Move the
first to the second by integrating the constant graph velocity with a
spatial cutoff. This never differentiates a sharp corner. -/
theorem compareRoundings : comparison := by
  intro Z _ _ A B δ hδ
  obtain ⟨r,hr,hδr,h⟩ := uniform A B hδ
  obtain ⟨c,⟨K⟩⟩ := cutExists hr
  refine ⟨r,c*r,hr,hδr,mul_pos K.pos hr,?_⟩
  intro e _ he P Q σ hσ
  have H : OK A B r := h
  refine ⟨fun t ht z w s hs => regular H ht hσ P Q z hs,?_⟩
  have hd : ∀ z w s, box r w s → 0 < deriv (endLevel σ A P z w) s := by
    rw [← atZero (B := B) (Q := Q)]
    exact fun z w s hs => regular H (left_mem_Icc.mpr zero_le_one) hσ P Q z hs
  have hj : ∀ z w s, box r w s → 0 < deriv (endLevel σ B Q z w) s := by
    rw [← atOne (A := A) (P := P)]
    exact fun z w s hs => regular H (right_mem_Icc.mpr zero_le_one) hσ P Q z hs
  obtain ⟨D⟩ := graphExists hr K.pos K.lt he hσ P
    (fun z w s hs => ⟨(h z w s hs).1.1,(h z w s hs).2.1.1⟩) hd
  obtain ⟨J⟩ := graphExists hr K.pos K.lt he hσ Q
    (fun z w s hs => ⟨(h z w s hs).2.2.1.1,(h z w s hs).2.2.2.1⟩) hj
  exact transport D J K hδr

end JointTopology.RoundCompare
