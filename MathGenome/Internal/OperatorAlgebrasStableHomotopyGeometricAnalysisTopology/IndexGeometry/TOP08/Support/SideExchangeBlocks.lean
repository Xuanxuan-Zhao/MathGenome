import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideExchangeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideExchangeBlocks
noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
open scoped ContDiff
open JointTopology.TraceMorse.Shell
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

/-- Normalized scalar change on an extended quadratic chart. -/
structure Scale where
  e : ℝ ≃o ℝ
  smooth : ContDiff ℝ ∞ e
  inverse : ContDiff ℝ ∞ e.symm
  near : ∀ᶠ t in 𝓝 (0 : ℝ), e t = t

namespace Scale
variable (A : Scale)

def reverse : Scale where
  e := A.e.symm
  smooth := A.inverse
  inverse := A.smooth
  near := A.near.mono fun t ht => A.e.injective ((A.e.apply_symm_apply t).trans ht.symm)

theorem zero : A.e 0 = 0 := A.near.self_of_nhds

theorem sign (s : ℝ) : compatible s (A.e s) := by
  rcases lt_trichotomy s 0 with h|h|h
  · exact .inr ⟨false,h,(A.e.strictMono h).trans_eq A.zero⟩
  · exact .inl (by rw [h,A.zero])
  exact .inr ⟨true,h,A.zero.symm.trans_lt (A.e.strictMono h)⟩

def lift (z : Plane k q) := resize z (A.e (f z))

theorem height (z : Plane k q) : f (A.lift z) = A.e (f z) :=
  (resized (A.sign (f z))).1

theorem radius (z : Plane k q) : r (A.lift z) = r z :=
  (resized (A.sign (f z))).2.1

theorem cancel (z : Plane k q) : A.reverse.lift (A.lift z) = z := by
  change resize (A.lift z) (A.e.symm (f (A.lift z))) = _
  rw [A.height,A.e.symm_apply_apply]
  exact (resized (A.sign (f z))).2.2

theorem rim {β : ℝ} (h : 0 < β) (w : Rim k q) (s) :
    A.lift (recover (dirs w,s,β)) = recover (dirs w,A.e s,β) := by
  have hs : f (recover (dirs w,s,β)) = s :=
    congrArg (fun p => p.2.1) (Quadratic.coords_recover w s β h)
  unfold lift
  rw [hs,resizeRim w h]

theorem smoothLift : ContDiff ℝ ∞ (A.lift (k := k) (q := q)) := by
  have hf : ContDiff ℝ ∞ (@f k q) := (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h : f z = 0
  · apply contDiffAt_id.congr_of_eventuallyEq
    have h' := A.near
    rw [← h] at h'
    filter_upwards [hf.continuous.continuousAt.eventually h'] with y hy
    exact (show resize y (A.e (f y)) = y by rw [hy,resizeSame])
  have m : (z,A.e (f z)) ∈ domain k q := by
    rcases A.sign (f z) with e|p
    · exact (accessible (z := z) (by intro ez; simp [ez,f] at h)).imp_right
        (by rintro ⟨u,hu,_⟩; exact ⟨u,hu,e ▸ hu⟩)
    exact .inr p
  have sm : ContDiff ℝ ∞ (fun y : Plane k q => (y,A.e (f y))) :=
    contDiff_id.prodMk (A.smooth.comp hf)
  apply ((shift_smooth.contDiffAt (domain_open.mem_nhds m)).comp z sm.contDiffAt).congr_of_eventuallyEq
  filter_upwards [sm.continuous.continuousAt.eventually (domain_open.eventually_mem m)] with y hy
  exact resizeEq hy

def homeo (k q : ℕ) : Plane k q ≃ₜ Plane k q where
  toFun := A.lift
  invFun := A.reverse.lift
  left_inv := A.cancel
  right_inv := A.reverse.cancel
  continuous_toFun := A.smoothLift.continuous
  continuous_invFun := A.reverse.smoothLift.continuous

/-- Coordinates in the extended old model belonging to the new closed block. -/
def region (k q : ℕ) (β : ℝ) : Set (Plane k q) :=
  {z | A.e (f z) ∈ Time ∧ r z ≤ β}

def chart (k q : ℕ) (β : ℝ) : A.region k q β ≃ₜ block k q β :=
  (A.homeo k q).subtype (by
    intro z
    change _ ↔ f (A.lift z) ∈ Time ∧ r (A.lift z) ≤ β
    rw [A.height,A.radius]
    rfl)

theorem chartPlot (β : ℝ) (z) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (A.chart k q β) z := by
  intro n s g x _
  constructor
  · intro hg
    exact (show Germ (fun y => (g y).val) x from hg).map A.smoothLift
  intro hg
  have h := (show Germ (fun y => A.lift (g y).val) x from hg).map A.reverse.smoothLift
  exact h.congr (h := fun y => (g y).val) (Eventually.of_forall fun _ => A.cancel _)

theorem chartCenter {β} (z : block k q β) (hz : z.val = 0) :
    ((A.chart k q β).symm z).val = 0 := by
  change A.reverse.lift z.val = 0
  rw [hz,lift,show f (0 : Plane k q) = 0 by simp [f],A.reverse.zero]
  simp [resize,f]

end Scale

def intervalIso (a b : ℝ) (h : a < b) : ℝ ≃o ℝ where
  toFun := absoluteTime a b
  invFun := relativeTime a b
  left_inv := relative_absolute h
  right_inv := absolute_relative h
  map_rel_iff' := by
    have hm : StrictMono (absoluteTime a b) := by
      intro x y xy
      unfold absoluteTime
      exact add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr h)) _
    intro _ _
    exact hm.le_iff_le

namespace Clock
variable {l m x y v w : ℝ}

def asIso (F : Clock v w x y) : ℝ ≃o ℝ :=
  F.increasing.orderIsoOfSurjective F.map (by
    intro t
    obtain ⟨s,e⟩ := F.onto F (1,0) t
    exact ⟨s,by simpa [mix] using e⟩)

theorem asIsoInv (F : Clock v w x y) : ContDiff ℝ ∞ F.asIso.symm := by
  exact F.asIso.toHomeomorph.contDiff_symm_deriv (f' := deriv F.map)
    (fun t => (F.pos t).ne') (fun t => (F.smooth.differentiable (by simp) t).hasDerivAt)
    F.smooth

def scale (F : Clock v w ((a+b)/2) ((l+m)/2)) (ab : a < b) (lm : l < m)
    (len : m-l = b-a) : Scale where
  e := (intervalIso a b ab).trans (F.asIso.trans (intervalIso l m lm).symm)
  smooth := by
    change ContDiff ℝ ∞ (fun s => relativeTime l m (F.map (absoluteTime a b s)))
    have := F.smooth
    unfold relativeTime absoluteTime
    fun_prop
  inverse := by
    change ContDiff ℝ ∞ (fun s => relativeTime a b (F.asIso.symm (absoluteTime l m s)))
    have := F.asIsoInv
    unfold relativeTime absoluteTime
    fun_prop
  near := by
    have h : Continuous (absoluteTime a b) := by unfold absoluteTime; fun_prop
    have g := F.shift
    have lim : Tendsto (absoluteTime a b) (𝓝 0) (𝓝 ((a+b)/2)) := by
      rw [← show absoluteTime a b 0 = (a+b)/2 by unfold absoluteTime; ring]
      exact h.continuousAt
    filter_upwards [lim.eventually g] with s hs
    change relativeTime l m (F.map (absoluteTime a b s)) = s
    have e : F.map (absoluteTime a b s) = absoluteTime l m s := by
      rw [hs]
      unfold absoluteTime
      rw [len]
      linarith
    rw [e,relative_absolute lm]

theorem scaleTime (F : Clock v w ((a+b)/2) ((l+m)/2)) (ab : a < b) (lm : l < m)
    (len : m-l = b-a) (s : ℝ) :
    absoluteTime l m ((F.scale ab lm len).e s) = F.map (absoluteTime a b s) :=
  absolute_relative lm _

theorem scaleRegion (F : Clock v w ((a+b)/2) ((l+m)/2)) (ab : a < b) (lm : l < m)
    (len : m-l = b-a) {s t : ℝ} (hs : F.map s = l) (ht : F.map t = m)
    {β : ℝ} (z : Plane k q) :
    z ∈ (F.scale ab lm len).region k q β ↔ absoluteTime a b (f z) ∈ Icc s t ∧ r z ≤ β := by
  change (relativeTime l m (F.map (absoluteTime a b (f z))) ∈ Time ∧ _) ↔ _
  refine and_congr ?_ Iff.rfl
  have h : ∀ u, relativeTime l m u ∈ Time ↔ u ∈ Icc l m := by
    intro u
    refine ⟨fun e => ?_,rel_mem lm⟩
    have eq := absolute_relative lm u
    unfold absoluteTime at eq
    constructor
    · nlinarith [e.1]
    · nlinarith [e.2]
  rw [h,mem_Icc,mem_Icc]
  have eq : ∀ u, F.map s ≤ F.map u ∧ F.map u ≤ F.map t ↔ s ≤ u ∧ u ≤ t :=
    fun _ => and_congr F.increasing.le_iff_le F.increasing.le_iff_le
  simpa only [hs,ht] using eq (absoluteTime a b (f z))

end Clock

namespace Schedule
variable {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q)

def laterScale : Scale :=
  S.later.scale P.interval.2.1 (cutBounds P Q).2 (by unfold cut; ring)

def earlierScale : Scale :=
  S.earlier.scale Q.interval.2.1 (cutBounds P Q).1 (by unfold cut; ring)

theorem laterRegion {s} (hs : S.later.map s = cut a b c) (z : Plane k q) :
    z ∈ S.laterScale.region k q P.size ↔ absoluteTime a b (f z) ∈ Icc s c ∧ r z ≤ P.size :=
  S.later.scaleRegion P.interval.2.1 (cutBounds P Q).2 (by unfold cut; ring)
    hs (S.later.fixed c (by simp)).self_of_nhds z

theorem earlierRegion {t} (ht : S.earlier.map t = cut a b c) (z : Plane i j) :
    z ∈ S.earlierScale.region i j Q.size ↔ absoluteTime b c (f z) ∈ Icc a t ∧ r z ≤ Q.size :=
  S.earlier.scaleRegion Q.interval.2.1 (cutBounds P Q).1 (by unfold cut; ring)
    (S.earlier.fixed a (by simp)).self_of_nhds ht z

end Schedule
end IndexGeometry.TOP08.SideMorse.Exchange

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
open scoped ContDiff
open JointTopology.TraceMorse.Shell
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c l m : ℝ}

/-- A product carrying its own reference slice. -/
structure Tube (C : Region.{u} d) where
  U : Set C.W.X
  I : Set ℝ
  ref : I
  run : U × I → C.W.X
  emb : IsEmbedding run
  plots : ∀ z, matchesAt (pair (plotsOn C U) (ambient Subtype.val)) (charts C.W.smooth) run z

def exteriorTube (B : Piece H l m i j) (n : Icc l m) : Tube C :=
  ⟨_,_,n,B.outer,B.exterior.1,B.exterior.2⟩

def bandTube (D : Fold H) (t : Icc D.l D.m) : Tube C :=
  ⟨level H.h t.val,Icc D.l D.m,t,fun p => H.flow.move p.1.val p.2.val,
   ((H.flow.travel _ _ D.lo D.hi D.reg).2 _ t.property).1,
   ((H.flow.travel _ _ D.lo D.hi D.reg).2 _ t.property).2.2⟩

def modelTime (a b : ℝ) (z : Plane k q) := absoluteTime a b (f z)

theorem modelSmooth : ContDiff ℝ ∞ (modelTime a b (k := k) (q := q)) := by
  have hf : ContDiff ℝ ∞ (@f k q) := (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  unfold modelTime absoluteTime
  fun_prop

/-- The two descriptions needed in a neighborhood of an extended face. -/
def Tube.rep (T : Tube C) (P : Piece H a b k q) (v : ℝ) (z : Plane k q) (y : C.W.X) :=
  Can (r z) (f z) v ∧
  ∃ (w : block k q P.size) (p : T.U × T.I),
    w.val = resize z v ∧ P.inner w = T.run (p.1,T.ref) ∧
    p.2.val = modelTime a b z ∧ y = T.run p

theorem chooseNear {X Y : Type*} [TopologicalSpace X] {x : X} {p : X → Y → Prop}
    (h : ∀ᶠ y in 𝓝 x, ∃ z, p y z) : ∃ g : X → Y, ∀ᶠ y in 𝓝 x, p y (g y) := by
  classical
  obtain ⟨z,_⟩ := h.self_of_nhds
  refine ⟨fun y => if e : ∃ w, p y w then e.choose else z,?_⟩
  filter_upwards [h] with y hy
  rw [dite_eq_left hy]
  exact hy.choose_spec

namespace Tube
variable {P : Piece H a b k q} {T : Tube C} {v : ℝ}

theorem continuous {X : Type*} [TopologicalSpace X] {z : X → Plane k q} {y : X → C.W.X}
    {x : X} (e : ∀ᶠ t in 𝓝 x, T.rep P v (z t) (y t)) (cz : ContinuousAt z x) :
    ContinuousAt y x := by
  obtain ⟨w,hw⟩ := chooseNear (e.mono fun _ h => h.2)
  obtain ⟨p,hp⟩ := chooseNear hw
  have m : (z x,v) ∈ domain k q := e.self_of_nhds.1
  have cp := cz.prodMk_nhds (continuousAt_const (y := v))
  have cw : ContinuousAt w x := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply ((shift_smooth.continuousOn.continuousAt (domain_open.mem_nhds m)).comp (f := fun t => (z t,v)) cp).congr
    filter_upwards [hp, cp.eventually (domain_open.eventually_mem m)] with t ht hm
    exact ((ht.1.trans (resizeEq hm))).symm
  have c : ContinuousAt (fun t => ((p t).1,T.ref)) x := by
    apply T.emb.isInducing.continuousAt_iff.mpr
    exact (P.emb.continuous.continuousAt.comp cw).congr (hp.mono fun _ h => h.2.1)
  have ct : ContinuousAt (fun t => (p t).2) x := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (modelSmooth.continuous.continuousAt.comp cz).congr (hp.mono fun _ h => h.2.2.1.symm)
  exact (T.emb.continuous.continuousAt.comp (c.fst.prodMk_nhds ct)).congr
    (hp.mono fun _ h => h.2.2.2.symm)

theorem recoverGerm {n} {s : Set (Euclidean n)} {x : s} {z w : s → Plane k q}
    (e : ∀ᶠ t in 𝓝 x, Can (r (z t)) (f (z t)) v)
    (ew : w =ᶠ[𝓝 x] fun t => resize (z t) v)
    (gw : Germ w x) (gf : Germ (fun t => f (z t)) x) : Germ z x := by
  have h := e.self_of_nhds
  have hc : Can (r (w x)) (f (w x)) (f (z x)) := by
    rw [ew.eq_of_nhds,resizeEq h,(shift_eq h).1,(shift_eq h).2.1]
    exact h.imp_right (by rintro ⟨u,hu,hu'⟩; exact ⟨u,hu',hu⟩)
  apply (resizePlot (.inr hc) gw gf).congr
  filter_upwards [ew,e] with t ht he
  have h := he
  have inv : Can (r (w t)) (f (w t)) (f (z t)) := by
    rw [ht,resizeEq h,(shift_eq h).1,(shift_eq h).2.1]
    exact h.imp_right (by rintro ⟨u,hu,hu'⟩; exact ⟨u,hu',hu⟩)
  rw [resizeEq inv,ht,resizeEq h,(shift_eq h).2.2,shift_self h]

set_option maxHeartbeats 500000 in
theorem matchRep {n} {s : Set (Euclidean n)} {x : s} {z : s → Plane k q} {y : s → C.W.X}
    (e : ∀ᶠ t in 𝓝 x, T.rep P v (z t) (y t)) :
    Germ z x ↔ charts C.W.smooth s y x := by
  obtain ⟨w,hw⟩ := chooseNear (e.mono fun _ h => h.2)
  obtain ⟨p,hp⟩ := chooseNear hw
  have ew : (fun t => (w t).val) =ᶠ[𝓝 x] fun t => resize (z t) v := hp.mono fun _ h => h.1
  have et : (fun t => (p t).2.val) =ᶠ[𝓝 x] modelTime a b ∘ z := hp.mono fun _ h => h.2.2.1
  have eq : P.inner ∘ w =ᶠ[𝓝 x] T.run ∘ (fun t => ((p t).1,T.ref)) := hp.mono fun _ h => h.2.1
  have ey : y =ᶠ[𝓝 x] T.run ∘ p := hp.mono fun _ h => h.2.2.2
  have ref := T.plots _ n s (fun t => ((p t).1,T.ref)) x rfl
  refine Iff.trans ?_ ((T.plots _ n s p x rfl).trans (DGlue.chartsCongr _ ey).symm)
  have h := e.self_of_nhds.1
  constructor
  · intro hz
    have gw : Germ (fun t => (w t).val) x := (resizePlot (t := fun _ => v) (.inr h) hz (Quadratic.germ_const v)).congr ew.symm
    have g := (P.smooth _ n s w x rfl).mp gw
    exact ⟨(ref.mpr ((DGlue.chartsCongr _ eq).mp g)).1,(hz.map modelSmooth).congr et.symm⟩
  rintro ⟨gp,gt⟩
  have g := ref.mp ⟨gp,Quadratic.germ_const T.ref.val⟩
  have gw : Germ (fun t => (w t).val) x :=
    (P.smooth _ n s w x rfl).mpr ((DGlue.chartsCongr _ eq).mpr g)
  have gs : Germ (modelTime a b ∘ z) x :=
    (show Germ (fun t => (p t).2.val) x from gt).congr et
  have gf : Germ (fun t => f (z t)) x :=
    (gs.map (Adjustment.relativeSmooth a b)).congr
      (Eventually.of_forall fun _ => relative_absolute P.interval.2.1 _)
  exact recoverGerm (e.mono fun _ h => h.1) ew gw gf

end Tube
end IndexGeometry.TOP08.SideMorse.Exchange

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
open scoped ContDiff
open JointTopology.TraceMorse.Shell
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c l m : ℝ}

structure Splice (P : Piece H a b k q) (B : Piece H l m i j) where
  edge : Icc a b
  other : Icc l m
  same : other.val = edge.val
  unique : ∀ t ∈ Icc a b, t ∈ Icc l m → t = edge.val
  sign : ∀ t ∈ Icc l m, ∃ up, Quadratic.regular up (relativeTime a b t) ∧
    Quadratic.regular up (relativeTime a b edge.val)
  hit : ∀ w, H.h (P.inner w) = edge.val → ∃ p, B.outer (p,other) = P.inner w
  core : Straight P edge
  ext : Follows B other
  band : Fold H
  near : edge.val ∈ Ioo band.l band.m

namespace Splice
variable {P : Piece H a b k q} {B : Piece H l m i j} (J : Splice P B)

def region (P : Piece H a b k q) (l m : ℝ) : Set (Plane k q) :=
  {z | modelTime a b z ∈ Icc a b ∪ Icc l m ∧ r z ≤ P.size}

abbrev Domain (P : Piece H a b k q) (l m : ℝ) := ↥(region P l m)

def time (z : Domain P l m) := modelTime a b z.val

theorem norm (z : Domain P l m) : relativeTime a b (time z) = f z.val :=
  relative_absolute P.interval.2.1 _

def raw (z : Domain P l m) (h : time z ∈ Icc a b) : block k q P.size :=
  ⟨z.val,by rw [← norm z]; exact rel_mem P.interval.2.1 h,z.property.2⟩

def v := relativeTime a b J.edge.val

theorem regular (z : Domain P l m) (h : time z ∈ Icc l m) :
    ∃ up, Quadratic.regular up (f z.val) ∧ Quadratic.regular up J.v := by
  rw [← norm z]
  exact J.sign _ h

def face (z : Domain P l m) (h : time z ∈ Icc l m) : block k q P.size :=
  ⟨resize z.val J.v,by
    obtain ⟨e,g,_⟩ := resized (z := z.val) (.inr (J.regular z h))
    change f (resize z.val J.v) ∈ Time ∧ r (resize z.val J.v) ≤ P.size
    rw [e,g]
    exact ⟨rel_mem P.interval.2.1 J.edge.property,z.property.2⟩⟩

theorem faceTime (z : Domain P l m) (h : time z ∈ Icc l m) :
    H.h (P.inner (J.face z h)) = J.edge.val := by
  rw [P.time]
  change absoluteTime a b (f (resize z.val J.v)) = _
  rw [(resized (.inr (J.regular z h))).1]
  exact absolute_relative P.interval.2.1 _

def base (z : Domain P l m) (h : time z ∈ Icc l m) : Base B :=
  (J.hit _ (J.faceTime z h)).choose

theorem baseEq (z : Domain P l m) (h : time z ∈ Icc l m) :
    B.outer (J.base z h,J.other) = P.inner (J.face z h) :=
  (J.hit _ (J.faceTime z h)).choose_spec

def join (z : Domain P l m) : C.W.X :=
  if h : time z ∈ Icc a b then P.inner (raw z h)
  else B.outer (J.base z (z.property.1.resolve_left h),⟨time z,z.property.1.resolve_left h⟩)

theorem inside (z : Domain P l m) (h : time z ∈ Icc a b) :
    J.join z = P.inner (raw z h) := dite_eq_left h

theorem outside (z : Domain P l m) (h : time z ∈ Icc l m) :
    J.join z = B.outer (J.base z h,⟨time z,h⟩) := by
  by_cases h' : time z ∈ Icc a b
  · have e := J.unique _ h' h
    rw [J.inside z h',show (⟨time z,h⟩ : Icc l m) = J.other from Subtype.ext (e.trans J.same.symm),
      J.baseEq]
    apply congrArg P.inner
    apply Subtype.ext
    change z.val = resize z.val (relativeTime a b J.edge.val)
    rw [← e,norm,resizeSame]
  exact dite_eq_right h'

theorem height (z : Domain P l m) : H.h (J.join z) = time z := by
  rcases z.property.1 with h|h
  · rw [J.inside z h]
    exact P.time _
  rw [J.outside z h]
  exact B.height _

theorem injective : Function.Injective J.join := by
  intro z w e
  have eq : time z = time w := by rw [← J.height,← J.height,e]
  rcases show time z ∈ Icc a b ∪ Icc l m from z.property.1 with h|h
  · rw [J.inside z h,J.inside w (eq ▸ h)] at e
    exact Subtype.ext (congrArg (fun u : block k q P.size => u.val) (P.emb.injective e))
  have hw : time w ∈ Icc l m := eq ▸ h
  rw [J.outside z h,J.outside w hw] at e
  have eb : J.base z h = J.base w hw := congrArg Prod.fst (B.exterior.1.injective e)
  have ef : J.face z h = J.face w hw := P.emb.injective (by rw [← J.baseEq,← J.baseEq,eb])
  have undo (y : Domain P l m) (hy : time y ∈ Icc l m) :
      resize (J.face y hy).val (relativeTime a b (time y)) = y.val := by
    rw [norm]
    exact (resized (.inr (J.regular y hy))).2.2
  exact Subtype.ext ((undo z h).symm.trans (by rw [ef,eq,undo]))

theorem timeCont : Continuous (time (P := P) (l := l) (m := m)) :=
  modelSmooth.continuous.comp continuous_subtype_val

set_option maxHeartbeats 500000 in
theorem localForm (z : Domain P l m) :
    (∀ᶠ y in 𝓝 z, ∃ w, w.val = y.val ∧ J.join y = P.inner w) ∨
    ∃ T : Tube C, ∀ᶠ y in 𝓝 z, T.rep P J.v y.val (J.join y) := by
  by_cases h : time z ∈ Icc l m
  case neg =>
    left
    filter_upwards [timeCont.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem h)]
      with y hy
    have m := y.property.1.resolve_right hy
    exact ⟨raw y m,rfl,J.inside y m⟩
  right
  by_cases a' : time z ∈ Icc a b
  case neg =>
    refine ⟨exteriorTube B J.other,?_⟩
    filter_upwards [timeCont.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem a')]
      with y hy
    have m := y.property.1.resolve_left hy
    exact ⟨.inr (J.regular y m),J.face y m,(J.base y m,⟨time y,m⟩),rfl,
      (J.baseEq y m).symm,rfl,J.outside y m⟩
  have e := J.unique _ a' h
  have ct : Tendsto time (𝓝 z) (𝓝 J.edge.val) := e ▸ timeCont.continuousAt
  have ct' : Tendsto time (𝓝 z) (𝓝 J.other.val) := by rw [J.same]; exact ct
  have cm : Continuous (fun y : Domain P l m => (y.val,J.v)) :=
    continuous_subtype_val.prodMk continuous_const
  have dm : (z.val,J.v) ∈ domain k q := Or.inr (J.regular z h)
  let t : Icc J.band.l J.band.m := ⟨_,Ioo_subset_Icc_self J.near⟩
  refine ⟨bandTube J.band t,?_⟩
  filter_upwards [ct.eventually J.core.2,ct'.eventually J.ext,
    ct.eventually (isOpen_Ioo.eventually_mem J.near),
    cm.continuousAt.eventually (domain_open.eventually_mem dm)] with y core ext hy can
  have d : ∃ w, w.val = resize y.val J.v ∧ H.h (P.inner w) = J.edge.val ∧
      J.join y = H.flow.move (P.inner w) (time y) := by
    rcases show time y ∈ Icc a b ∪ Icc l m from y.property.1 with h|h
    · rw [J.inside y h]
      exact core (raw y h) (P.time (raw y h))
    refine ⟨J.face y h,rfl,J.faceTime y h,?_⟩
    rw [J.outside y h,← J.baseEq y h]
    exact ext ⟨time y,h⟩ rfl (J.base y h)
  obtain ⟨w,hw,hm,he⟩ := d
  refine ⟨can,w,(⟨P.inner w,hm⟩,⟨time y,Ioo_subset_Icc_self hy⟩),hw,?_,rfl,he⟩
  change P.inner w = H.flow.move (P.inner w) J.edge.val
  rw [← hm,H.flow.stay]

theorem continuous : Continuous J.join := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases J.localForm z with h|⟨T,e⟩
  · obtain ⟨w,hw⟩ := chooseNear h
    have cw : ContinuousAt w z := IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuous_subtype_val.continuousAt.congr (hw.mono fun _ h => h.1.symm))
    exact (P.emb.continuous.continuousAt.comp cw).congr (hw.mono fun _ h => h.2.symm)
  exact Tube.continuous (z := Subtype.val) e continuous_subtype_val.continuousAt

theorem plotOfContinuous {n} {s : Set (Euclidean n)} {g : s → Domain P l m} {x : s}
    (ct : ContinuousAt g x) :
    Germ (fun y => (g y).val) x ↔ charts C.W.smooth s (J.join ∘ g) x := by
    rcases J.localForm (g x) with h|⟨T,e⟩
    · obtain ⟨w,hw⟩ := chooseNear (ct.eventually h)
      have eq : J.join ∘ g =ᶠ[𝓝 x] P.inner ∘ w := hw.mono fun _ h => h.2
      refine Iff.trans ?_ ((P.smooth _ n s w x rfl).trans (DGlue.chartsCongr _ eq).symm)
      have e : (fun y => (w y).val) =ᶠ[𝓝 x] (fun y => (g y).val) := hw.mono fun _ h => h.1
      exact ⟨fun h => h.congr e.symm, fun h => (show Germ (fun y => (w y).val) x from h).congr e⟩
    exact Tube.matchRep (z := fun y => (g y).val) (ct.eventually e)
end Splice
end IndexGeometry.TOP08.SideMorse.Exchange

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
open scoped ContDiff
open JointTopology.TraceMorse.Shell
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c l m : ℝ}

namespace Splice
variable {P : Piece H a b k q} {B : Piece H l m i j} (J : Splice P B)
variable (A : Scale) (sub : A.region k q P.size ⊆ region P l m)

def coord (z : block k q P.size) : Domain P l m :=
  ⟨((A.chart k q P.size).symm z).val,sub ((A.chart k q P.size).symm z).property⟩

theorem coordCont : Continuous (coord A sub) :=
  (continuous_subtype_val.comp (A.chart k q P.size).symm.continuous).subtype_mk _

def inner := J.join ∘ coord A sub

theorem emb : IsEmbedding (J.inner A sub) := by
  let := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q P.size)
  let := C.W.smooth.topologicalManifold.hausdorff
  refine ((J.continuous.comp (coordCont A sub)).isClosedEmbedding ?_).toIsEmbedding
  intro z w e
  apply (A.chart k q P.size).symm.injective
  exact Subtype.ext (congrArg (fun u : Domain P l m => u.val) (J.injective e))

theorem smooth (z) : matchesAt (ambient Subtype.val) (charts C.W.smooth) (J.inner A sub) z := by
  intro n s g x _
  have go (h : ContinuousAt g x) :
      Germ (fun t => (g t).val) x ↔ charts C.W.smooth s (J.inner A sub ∘ g) x := by
    have hg := J.plotOfContinuous ((coordCont A sub).continuousAt.comp h)
    refine Iff.trans ?_ hg
    constructor
    · intro hg
      exact hg.map A.reverse.smoothLift
    intro hg
    have h := hg.map A.smoothLift
    exact h.congr (Eventually.of_forall fun t => A.reverse.cancel (g t).val)
  constructor
  · intro h
    exact (go (IsInducing.subtypeVal.continuousAt_iff.mpr
      (show Germ (fun y => (g y).val) x from h).cont)).mp h
  intro h
  exact (go ((J.emb A sub).isInducing.continuousAt_iff.mpr h.1)).mpr h

theorem label {X : Type*} {W : C.W.X → X} {w : X}
    (h : ∀ z, W (P.inner z) = w) (e : Along B W) (z : Domain P l m) :
    W (J.join z) = w := by
  rcases show time z ∈ Icc a b ∪ Icc l m from z.property.1 with m|m
  · rw [J.inside z m,h]
  rw [J.outside z m,e _ _ J.other,J.baseEq,h]

set_option maxHeartbeats 450000 in
theorem rangeJoin :
    range J.join = range P.inner ∪ {x | ∃ p : Base B, B.outer (p,J.other) ∈ range P.inner ∧
      ∃ t, B.outer (p,t) = x} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rcases show time z ∈ Icc a b ∪ Icc l m from z.property.1 with h|h
    · exact .inl ⟨_,(J.inside z h).symm⟩
    exact .inr ⟨J.base z h,⟨J.face z h,(J.baseEq z h).symm⟩,⟨time z,h⟩,(J.outside z h).symm⟩
  rintro (⟨w,rfl⟩|⟨p,⟨w,hw⟩,t,rfl⟩)
  · have h : modelTime a b w.val ∈ Icc a b := by
      rw [modelTime,← Adjustment.stampEq]
      exact Adjustment.stampMem _ _
    let z : Domain P l m := ⟨w.val,Or.inl h,w.property.2⟩
    exact ⟨z,(J.inside z h).trans (congrArg P.inner (Subtype.ext rfl))⟩
  have hf : f w.val = J.v := by
    rw [← Adjustment.normStamp P w]
    unfold Adjustment.stamp v
    rw [hw,B.height]
    exact congrArg _ J.same
  have hc : compatible (f w.val) (relativeTime a b t.val) := by
    rw [hf]
    exact compatible.symm (.inr (J.sign _ t.property))
  obtain ⟨f',r',e⟩ := resized hc
  have ht : modelTime a b (resize w.val (relativeTime a b t.val)) = t.val := by
    rw [modelTime,f',absolute_relative P.interval.2.1]
  let z : Domain P l m := ⟨resize w.val (relativeTime a b t.val),
    Or.inr (by rw [ht]; exact t.property),r'.trans_le w.property.2⟩
  have h : time z = t.val := ht
  have m : time z ∈ Icc l m := h.symm ▸ t.property
  have ew : J.face z m = w := by
    apply Subtype.ext
    change resize z.val J.v = w.val
    rw [← hf]
    exact e
  have eb : J.base z m = p := congrArg Prod.fst (B.exterior.1.injective
    ((J.baseEq z m).trans ((congrArg P.inner ew).trans hw)))
  exact ⟨z,(J.outside z m).trans (congrArg B.outer (Prod.ext eb (Subtype.ext h)))⟩

end Splice
end IndexGeometry.TOP08.SideMorse.Exchange

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
open scoped ContDiff
open JointTopology.TraceMorse.Shell
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c l m : ℝ}

namespace Prepared
variable {P : Piece H a b k q} {Q : Piece H b c i j} {S : Schedule P Q} (p : Prepared P Q S)
include p

theorem splices :
    ∃ (J : Splice P Q) (K : Splice Q P),
      J.edge = last P ∧ J.other = firstTime Q ∧ K.edge = firstTime Q ∧ K.other = last P := by
  obtain ⟨l,hl,lb⟩ := exists_between (show (a+b)/2 < b by linarith [P.interval.2.1])
  obtain ⟨m,bm,hm⟩ := exists_between (show b < (b+c)/2 by linarith [Q.interval.2.1])
  let D : Fold H := ⟨l,m,by linarith [P.interval.1,P.interval.2.1],
    by linarith [Q.interval.2.1,Q.interval.2.2],regularGap P Q hl hm,id,contDiff_id,
    ∅,isOpen_empty,fun _ _ => EventuallyEq.rfl,by simp⟩
  refine ⟨⟨last P,firstTime Q,rfl,fun _ h g => le_antisymm h.2 g.1,?_,?_,
    p.lower,p.upper.1,D,⟨lb,bm⟩⟩,⟨firstTime Q,last P,rfl,fun _ h g => le_antisymm g.2 h.1,?_,?_,
    p.upper,p.lower.1,D,⟨lb,bm⟩⟩,rfl,rfl,rfl,rfl⟩
  · intro t ht
    have pos : 0 < b-a := sub_pos.mpr P.interval.2.1
    have h (s) (hs : b ≤ s) : 0 < relativeTime a b s := by
      unfold relativeTime
      exact sub_pos.mpr ((lt_div_iff₀ pos).mpr (by linarith))
    exact ⟨true,h t ht.1,h b le_rfl⟩
  · intro w hw
    have out := Set.disjoint_left.mp (S.apartBlocks) (mem_range_self w)
    have n : P.inner w ∉ range Q.foot := by
      rintro ⟨u,hu⟩
      obtain ⟨z,_,hz⟩ := Q.low u
      exact out ⟨z,hz.trans hu⟩
    let x : Base Q := ⟨_,hw,fun e => n (image_subset_range _ _ e)⟩
    exact ⟨x,Q.start (x,firstTime Q) rfl⟩
  · intro t ht
    have h (s) (hs : s ≤ b) : relativeTime b c s < 0 := by
      unfold relativeTime
      exact sub_neg.mpr ((div_lt_iff₀ (sub_pos.mpr Q.interval.2.1)).mpr
        (by linarith [Q.interval.2.1]))
    exact ⟨false,h t ht.2,h b le_rfl⟩
  intro w hw
  have n : Q.inner w ∉ range P.free := by
    rintro ⟨u,hu⟩
    obtain ⟨z,_,hz⟩ := P.high u
    exact Set.disjoint_left.mp S.apartBlocks ⟨z,hz.trans hu⟩ (mem_range_self w)
  obtain ⟨x,_,hx⟩ := liftTop P hw n
  exact ⟨x,hx⟩

theorem laterSub : S.laterScale.region k q P.size ⊆ Splice.region P b c := by
  obtain ⟨s,hs,es,_⟩ := p.bottom
  intro z hz
  obtain ⟨h,r⟩ := (S.laterRegion es z).mp hz
  refine ⟨?_,r⟩
  rcases le_total (modelTime a b z) b with g|g
  · exact .inl ⟨hs.1.le.trans h.1,g⟩
  exact .inr ⟨g,h.2⟩

theorem earlierSub : S.earlierScale.region i j Q.size ⊆ Splice.region Q a b := by
  obtain ⟨t,ht,et,_⟩ := p.top
  intro z hz
  obtain ⟨h,r⟩ := (S.earlierRegion et z).mp hz
  refine ⟨?_,r⟩
  rcases le_total (modelTime b c z) b with g|g
  · exact .inr ⟨h.1,g⟩
  exact .inl ⟨g,h.2.trans ht.2.le⟩

end Prepared
end IndexGeometry.TOP08.SideMorse.Exchange
noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open JointTopology.TraceMorse.Shell
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c l m x y : ℝ}
variable {P : Piece H a b k q} {B : Piece H l m i j}

namespace Splice
variable {J : Splice P B} {A : Scale} {sub : A.region k q P.size ⊆ region P l m}
  {g : C.W.X → ℝ} {F : ℝ → ℝ}

structure Normal (J : Splice P B) (A : Scale) (_sub : A.region k q P.size ⊆ region P l m)
    (g : C.W.X → ℝ) (F : ℝ → ℝ) (x y : ℝ) : Prop where
  lt : x < y
  inj : Function.Injective F
  read : ∀ z, g (J.join z) = F (time z)
  clock : ∀ s, absoluteTime x y (A.e s) = F (absoluteTime a b s)

namespace Normal
variable (N : Normal J A sub g F x y)
include N

theorem stamp (z : block k q P.size) :
    F (time (coord A sub z)) = absoluteTime x y (f z.val) := by
  change F (absoluteTime a b (f (A.reverse.lift z.val))) = _
  rw [← N.clock,A.reverse.height]
  exact congrArg (absoluteTime x y) (A.e.apply_symm_apply _)

theorem height (z : block k q P.size) :
    g (J.inner A sub z) = absoluteTime x y (f z.val) :=
  (N.read _).trans (N.stamp z)

theorem image :
    range (J.inner A sub) = range J.join ∩ slab g x y := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨⟨coord A sub z,rfl⟩,?_⟩
    change g (J.inner A sub z) ∈ Icc x y
    rw [N.height]
    unfold absoluteTime
    constructor <;> nlinarith [N.lt,show -1 ≤ f z.val from z.property.1.1,
      show f z.val ≤ 1 from z.property.1.2]
  rintro ⟨⟨z,rfl⟩,h⟩
  change g (J.join z) ∈ Icc x y at h
  rw [N.read,show F (time z) = _ from (N.clock (f z.val)).symm] at h
  have m := rel_mem N.lt h
  rw [relative_absolute N.lt] at m
  let w : A.region k q P.size := ⟨z.val,m,z.property.2⟩
  refine ⟨A.chart k q P.size w,congrArg J.join (Subtype.ext ?_)⟩
  exact congrArg (fun u : A.region k q P.size => u.val) ((A.chart k q P.size).symm_apply_apply w)

omit N in
theorem center (z : block k q P.size) (hz : z.val = 0) :
    J.inner A sub z = P.inner z := by
  have e : (coord A sub z).val = z.val := (A.chartCenter z hz).trans hz.symm
  have h : time (coord A sub z) ∈ Icc a b := by
    unfold time modelTime
    rw [e,hz]
    simp [absoluteTime,f,mem_Icc]
    constructor <;> linarith [P.interval.2.1]
  exact (J.inside _ h).trans (congrArg P.inner (Subtype.ext e))

omit N in
theorem undo (z : block k q P.size) {t} (ht : relativeTime a b t = f z.val) :
    resize (coord A sub z).val (relativeTime a b t) = z.val := by
  rw [ht]
  change resize (A.reverse.lift z.val) _ = _
  exact (resized (z := z.val) (A.reverse.sign _)).2.2

theorem cylinder (z : block k q P.size) (t : Icc l m)
    (ht : F t.val = absoluteTime x y (f z.val)) (he : J.v = f z.val)
    (p : Base B) (hp : B.outer (p,J.other) = P.inner z) :
    J.inner A sub z = B.outer (p,t) := by
  let w := coord A sub z
  have e : time w = t.val := N.inj ((N.stamp z).trans ht.symm)
  have h : time w ∈ Icc l m := e.symm ▸ t.property
  have ef : J.face w h = z := Subtype.ext (undo (sub := sub) z (t := J.edge.val) he)
  have eb := congrArg Prod.fst (B.exterior.1.injective
    ((J.baseEq w h).trans ((congrArg P.inner ef).trans hp.symm)))
  exact (J.outside w h).trans (congrArg B.outer (Prod.ext eb (Subtype.ext e)))

theorem transport (z : block k q P.size) (t : Icc a b) (s : ℝ)
    (hs : s ∈ Icc a b) (ht : F s = absoluteTime x y (f z.val))
    (he : relativeTime a b t.val = f z.val) {I} (hi : s ∈ I) (st : StraightOn P t I) :
    J.inner A sub z = H.flow.move (P.inner z) s := by
  let w := coord A sub z
  have e : time w = s := N.inj ((N.stamp z).trans ht.symm)
  have h : time w ∈ Icc a b := e.symm ▸ hs
  have eh : H.h (P.inner (raw w h)) = s := (P.time _).trans e
  obtain ⟨u,hu,_,eu⟩ := st.2 (raw w h) (eh.symm ▸ hi)
  have eq : u = z := Subtype.ext (hu.trans (undo (sub := sub) z he))
  rw [eh,eq] at eu
  exact (J.inside w h).trans eu

end Normal
end Splice

namespace Splice
variable {J : Splice P B} {A : Scale} {sub : A.region k q P.size ⊆ region P l m}
  {g : C.W.X → ℝ} {F : ℝ → ℝ}

theorem alongTrack (J : Splice P B) {n o} (T : Track B n o)
    (link : ∀ p, B.outer (T.base p,J.other) ∈ range P.inner)
    (full : ∀ p, B.outer (p,J.other) ∈ range P.inner → p ∈ range T.base) :
    range J.join = range P.inner ∪ range T.run := by
  rw [J.rangeJoin]
  congr 1
  ext w
  constructor
  · rintro ⟨p,h,t,rfl⟩
    obtain ⟨r,rfl⟩ := full p h
    exact ⟨(r,t),rfl⟩
  rintro ⟨⟨r,t⟩,rfl⟩
  exact ⟨_,link r,t,rfl⟩

namespace Normal
variable (N : Normal J A sub g F x y)
include N

theorem border (w : Rim k q) (t : Icc x y) (p : Base B)
    (link : ∃ u, u.val = recover (dirs w,J.v,P.size) ∧ B.outer (p,J.other) = P.inner u) :
    ∃ v z, F v = t.val ∧ z.val = recover (dirs w,relativeTime x y t.val,P.size) ∧
    (v ∈ Icc a b → ∃ u, u.val = recover (dirs w,relativeTime a b v,P.size) ∧
      J.inner A sub z = P.inner u) ∧
    ∀ h : v ∈ Icc l m, J.inner A sub z = B.outer (p,⟨v,h⟩) := by
  let s := relativeTime x y t.val
  have h := Quadratic.coords_recover w s P.size P.pos
  have fz : f (recover (dirs w,s,P.size)) = s := congrArg (fun u => u.2.1) h
  have rz : r (recover (dirs w,s,P.size)) = P.size := congrArg (fun u => u.2.2) h
  let z : block k q P.size := ⟨recover (dirs w,s,P.size),fz.symm ▸ rel_mem N.lt t.property,rz.le⟩
  let d := coord A sub z
  have ed : d.val = recover (dirs w,A.reverse.e s,P.size) := A.reverse.rim P.pos w s
  have et : relativeTime a b (time d) = A.reverse.e s := by
    rw [norm]
    exact (A.reverse.height z.val).trans (congrArg _ fz)
  refine ⟨time d,z,(N.stamp z).trans ?_,rfl,fun hi => ⟨raw d hi,?_,J.inside d hi⟩,?_⟩
  · rw [show f z.val = s from fz]
    exact absolute_relative N.lt _
  · rw [et]; exact ed
  intro ho
  obtain ⟨u,hu,hp⟩ := link
  have ef : J.face d ho = u := by
    apply Subtype.ext
    change resize d.val J.v = _
    rw [ed,resizeRim w P.pos,hu]
  have eb := congrArg Prod.fst (B.exterior.1.injective
    ((J.baseEq d ho).trans ((congrArg P.inner ef).trans hp.symm)))
  exact (J.outside d ho).trans (congrArg B.outer (Prod.ext eb rfl))

theorem wall {n o} (old new : Wall n o → C.W.X)
    (emb : IsEmbedding old) (sm : ∀ z, matchesAt (wallPlots n o) (charts C.W.smooth) old z)
    (t : ℝ) (h : ∀ p, ∃ z, P.inner z = old p ∧ J.inner A sub z = new p ∧
      absoluteTime x y (f z.val) = t) :
    IsEmbedding new ∧ range new ⊆ level g t ∧
    ∀ z, matchesAt (wallPlots n o) (charts C.W.smooth) new z := by
  choose v hv he ht using h
  have e : P.inner ∘ v = old := funext hv
  have e' : J.inner A sub ∘ v = new := funext he
  have cv := P.emb.isInducing.continuous_iff.mpr
    (show Continuous (P.inner ∘ v) by rw [e]; exact emb.continuous)
  rw [← e']
  refine ⟨(J.emb A sub).comp (IsEmbedding.of_comp cv P.emb.continuous (e.symm ▸ emb)),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (N.height _).trans (ht p)
  intro z n s l x hx
  have hg := sm z n s l x hx
  rw [← e] at hg
  exact hg.trans ((P.smooth _ n s (v ∘ l) x rfl).symm.trans
    (J.smooth A sub _ n s (v ∘ l) x rfl))

end Normal
end Splice

namespace Splice.Normal
variable {J : Splice P B} {A : Scale} {sub : A.region k q P.size ⊆ Splice.region P l m}
  {g : C.W.X → ℝ} {F : ℝ → ℝ}

theorem build (N : Normal J A sub g F x y) (hx : 0 ≤ x) (hy : y ≤ 1)
    (foot : Wall k q → C.W.X) (free : Wall q k → C.W.X)
    (low : ∀ p z, P.inner z = P.foot p → f z.val = -1 → J.inner A sub z = foot p)
    (high : ∀ p z, P.inner z = P.free p → f z.val = 1 → J.inner A sub z = free p)
    (z : block k q P.size) (hz : z.val = 0) (ind : HasIndex C.W.smooth g (P.inner z) k)
    (crit : ∀ w ∈ slab g x y, IsCritical C.W.smooth g w ↔ w = P.inner z) :
    ∃ R : InnerBlock C g x y k q P.size, R.inner = J.inner A sub ∧ R.foot = foot ∧ R.free = free := by
  have lo (p) : ∃ u, u.val = bottom P.size p ∧ P.inner u = P.foot p ∧
      J.inner A sub u = foot p ∧ absoluteTime x y (f u.val) = x := by
    obtain ⟨u,h,e⟩ := P.low p
    have m : u.val ∈ range (@bottom k q P.size) := ⟨p,h.symm⟩
    rw [Quadratic.bottom_range P.pos] at m
    exact ⟨u,h,e,low p u e m.2,by rw [m.2]; unfold absoluteTime; ring⟩
  have hi (p) : ∃ u, u.val = (bottom P.size p).swap ∧ P.inner u = P.free p ∧
      J.inner A sub u = free p ∧ absoluteTime x y (f u.val) = y := by
    obtain ⟨u,h,e⟩ := P.high p
    have m : u.val ∈ range (fun w : Wall q k => (bottom P.size w).swap) := ⟨p,h.symm⟩
    rw [Quadratic.top_range P.pos] at m
    exact ⟨u,h,e,high p u e m.2,by rw [m.2]; unfold absoluteTime; ring⟩
  refine ⟨⟨P.dim,⟨hx,N.lt,hy⟩,P.pos,_,J.emb A sub,J.smooth A sub,N.height,foot,free,
    ?_,?_,N.wall _ _ P.left.1 P.left.2.2 x ?_,N.wall _ _ P.right.1 P.right.2.2 y ?_,
    z,hz,?_⟩,rfl,rfl,rfl⟩
  · intro p
    obtain ⟨u,h,_,e,_⟩ := lo p
    exact ⟨u,h,e⟩
  · intro p
    obtain ⟨u,h,_,e,_⟩ := hi p
    exact ⟨u,h,e⟩
  · intro p
    obtain ⟨u,_,h⟩ := lo p
    exact ⟨u,h⟩
  · intro p
    obtain ⟨u,_,h⟩ := hi p
    exact ⟨u,h⟩
  rw [center (J := J) (sub := sub) z hz]
  exact ⟨ind,crit⟩
end Splice.Normal

theorem relLow (a b : ℝ) : relativeTime a b a = -1 := by simp [relativeTime]
theorem relHigh (h : a < b) : relativeTime a b b = 1 := by
  unfold relativeTime
  have := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem lowRim (P : Piece H a b k q) (w : Rim k q) :
    ∃ z, z.val = recover (dirs w,relativeTime a b a,P.size) ∧ P.foot (rim w) = P.inner z := by
  obtain ⟨z,h,e⟩ := P.low (rim w)
  exact ⟨z,by rw [h,relLow,Quadratic.rim_bottom P.pos],e.symm⟩

theorem highRim (P : Piece H a b k q) (w : Rim k q) :
    ∃ z, z.val = recover (dirs w,relativeTime a b b,P.size) ∧ P.free (rim w.swap) = P.inner z := by
  obtain ⟨z,h,e⟩ := P.high (rim w.swap)
  refine ⟨z,?_,e.symm⟩
  rw [h,relHigh P.interval.2.1,Quadratic.rim_bottom P.pos]
  simp [recover,dirs]

set_option maxHeartbeats 1200000 in
theorem markedBlocks {Q : Piece H b c i j} {S : Schedule P Q}
    (apart : Disjoint (range P.free) (range Q.foot)) (p : Prepared P Q S) :
    Nonempty (MarkedBlocks P Q S) := by
  obtain ⟨L,D,hl,hd,gl,gd,sep,esc⟩ := disjointExtensions apart
  obtain ⟨J,K,je,jo,ke,ko⟩ := p.splices
  obtain ⟨s,hs,es,st⟩ := p.bottom
  obtain ⟨u,hu,eu,ut⟩ := p.top
  obtain ⟨z,w,hz,hw,iz,iw,cw,cz⟩ := S.splitCritical p.left p.right
  obtain ⟨lo,hi⟩ := Schedule.cutBounds P Q
  have late : Splice.Normal J S.laterScale p.laterSub S.read S.later.map (cut a b c) c := by
    refine ⟨hi,S.later.increasing.injective,?_,S.later.scaleTime P.interval.2.1 hi (by unfold cut; ring)⟩
    intro v
    simp [Schedule.read,Clock.mix,J.label S.first p.right v,J.height]
  have early : Splice.Normal K S.earlierScale p.earlierSub S.read S.earlier.map a (cut a b c) := by
    refine ⟨lo,S.earlier.increasing.injective,?_,S.earlier.scaleTime Q.interval.2.1 lo (by unfold cut; ring)⟩
    intro v
    simp [Schedule.read,Clock.mix,K.label S.second p.left v,K.height]
  have linkL (r) : P.outer (L.base r,K.other) = Q.foot r := by
    rw [ko]; exact congrFun hl r
  have linkD (r) : Q.outer (D.base r,J.other) = P.free r := by
    rw [jo,Q.start _ rfl]; exact congrFun hd r
  have imgL : range K.join = range L.run ∪ range Q.inner := by
    rw [union_comm]
    apply K.alongTrack L
    · intro r
      rw [linkL]
      obtain ⟨v,_,h⟩ := Q.low r
      exact ⟨v,h⟩
    intro r hr
    have h : H.h (P.outer (r,K.other)) = b := (P.height _).trans (by rw [ko]; rfl)
    obtain ⟨v,hv⟩ := bottomFace Q h hr
    exact ⟨v,congrArg Prod.fst (P.exterior.1.injective ((linkL v).trans hv))⟩
  have imgD : range J.join = range P.inner ∪ range D.run := by
    apply J.alongTrack D
    · intro r
      rw [linkD]
      obtain ⟨v,_,h⟩ := P.high r
      exact ⟨v,h⟩
    intro r hr
    have h : H.h (Q.outer (r,J.other)) = b := (Q.height _).trans (by rw [jo]; rfl)
    obtain ⟨v,hv⟩ := topFace P h hr
    exact ⟨v,congrArg Prod.fst (Q.exterior.1.injective ((linkD v).trans hv))⟩
  have kv : K.v = -1 := by rw [Splice.v,ke]; exact relLow b c
  have jv : J.v = 1 := by rw [Splice.v,je]; exact relHigh P.interval.2.1
  have lowL (r v) (e : Q.inner v = Q.foot r) (f' : f v.val = -1) :
      K.inner S.earlierScale p.earlierSub v = L.low r := by
    refine (early.cylinder v (firstTime P) ?_ (kv.trans f'.symm) _
      ((linkL r).trans e.symm)).trans (P.start _ rfl)
    rw [f',show (firstTime P).val = a from rfl,(S.earlier.fixed a (by simp)).self_of_nhds]
    simp [absoluteTime]
  have highD (r v) (e : P.inner v = P.free r) (f' : f v.val = 1) :
      J.inner S.laterScale p.laterSub v = D.high r := by
    refine late.cylinder v (last Q) ?_ (jv.trans f'.symm) _ ((linkD r).trans e.symm)
    rw [f',show (last Q).val = c from rfl,(S.later.fixed c (by simp)).self_of_nhds]
    simp [absoluteTime]
  have lowD (r v) (e : P.inner v = P.foot r) (f' : f v.val = -1) :
      J.inner S.laterScale p.laterSub v = H.flow.move (P.foot r) s := by
    rw [← e]
    refine late.transport (I := Icc a s) v (firstTime P) s ⟨hs.1.le,by linarith [P.interval.2.1,hs.2]⟩ ?_
      ((relLow a b).trans f'.symm) ⟨hs.1.le,le_rfl⟩ st
    rw [es,f']; unfold absoluteTime; ring
  have highL (r v) (e : Q.inner v = Q.free r) (f' : f v.val = 1) :
      K.inner S.earlierScale p.earlierSub v = H.flow.move (Q.free r) u := by
    rw [← e]
    refine early.transport (I := Icc u c) v (last Q) u ⟨by linarith [Q.interval.2.1,hu.1],hu.2.le⟩ ?_
      ((relHigh Q.interval.2.1).trans f'.symm) ⟨le_rfl,hu.2.le⟩ ut
    rw [eu,f']; unfold absoluteTime; ring
  obtain ⟨E,ei,ef,eg⟩ := early.build P.interval.1 (hi.le.trans Q.interval.2.2) L.low
    (fun r => H.flow.move (Q.free r) u) lowL highL w hw iw cw
  obtain ⟨R,ri,rf,rg⟩ := late.build (P.interval.1.trans lo.le) Q.interval.2.2
    (fun r => H.flow.move (P.foot r) s) D.high lowD highD z hz iz cz
  refine ⟨⟨L,D,hl,hd,gl,gd,sep,esc,E,R,?_,?_,ef,rg,
    ⟨s,hs,es,st,congrFun rf⟩,⟨u,hu,eu,ut,congrFun eg⟩,?_,?_⟩⟩
  · rw [ei,early.image,imgL]
  · rw [ri,late.image,imgD]
  · intro r t
    rw [ei]
    apply early.border r t (L.base (rim r))
    rw [linkL,Splice.v,ke]
    exact lowRim Q r
  intro r t
  rw [ri]
  apply late.border r t (D.base (rim r.swap))
  rw [linkD,Splice.v,je]
  exact highRim P r

end IndexGeometry.TOP08.SideMorse.Exchange
