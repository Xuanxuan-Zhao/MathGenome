import Mathlib.Analysis.Normed.Module.HahnBanach
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripReduction
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff Manifold
open JointTopology.CollarComparison Transport
namespace Arc
abbrev Circle := AddCircle (1:ℝ)
def wrap (x : ℝ) : Circle := x
variable {K : Set Plane} {h g : Plane → ℝ}
def Contracts (K : Set Plane) : Prop :=
  ∃ (q : K) (H : C(unitInterval × K,K)), (∀ y, H (0,y) = q) ∧ ∀ y, H (1,y) = y

/-- Lift along the contraction. Correct a Tietze extension by a local inverse of
the quotient near zero to retain the representative up to an ambient additive constant. -/
lemma lift (hk : Contracts K) (c : IsClosed K) (f : Plane → Circle)
    (hf : ContinuousOn f K) :
    ∃ G : Plane → ℝ, ∀ x ∈ K, ∀ (r : Plane → ℝ), ContinuousAt r x →
      f =ᶠ[𝓝 x] wrap ∘ r → ∃ a : ℝ, G =ᶠ[𝓝 x] fun y => r y + a := by
  obtain ⟨q,H,z,e⟩ := hk
  let F : C(unitInterval × K,Circle) := ⟨fun w => f (H w).val,
    (continuousOn_iff_continuous_domRestrict.mp hf).comp H.continuous⟩
  obtain ⟨s,hs⟩ : ∃ s, wrap s = f q.val := QuotientAddGroup.mk_surjective _
  have hz (y : K) : F (0,y) = wrap s := by
    change f (H (0,y)).val = _
    rw [z,hs]
  have cov : IsCoveringMap wrap := AddCircle.isCoveringMap_coe _
  let L := cov.liftHomotopy F (ContinuousMap.const K s) hz
  let B : C(K,ℝ) := ⟨fun y => L (1,y),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨b,hb⟩ := B.exists_restrict_eq c
  have eq (x) (m : x ∈ K) : wrap (b x) = f x := by
    have a : b x = B ⟨x,m⟩ := DFunLike.congr_fun hb ⟨x,m⟩
    rw [a]
    have l : wrap (B ⟨x,m⟩) = f (H (1,⟨x,m⟩)).val :=
      congr_fun (cov.liftHomotopy_lifts F (ContinuousMap.const K s) hz) (1,⟨x,m⟩)
    rwa [e] at l
  obtain ⟨i,m,hi⟩ := cov.isLocalHomeomorph 0
  refine ⟨fun y => b y + i.symm (f y - wrap (b y)),?_⟩
  intro x hx r cr er
  let a := b x - r x
  have za : wrap a = 0 := by
    change wrap (b x - r x) = 0
    rw [show wrap (b x - r x) = wrap (b x) - wrap (r x) from AddCircle.coe_sub _ _ _,
      eq x hx,er.self_of_nhds]
    exact sub_self _
  have t : Tendsto (fun y => r y + a - b y) (𝓝 x) (𝓝 0) := by
    have l := ((cr.add (show ContinuousAt (fun _ : Plane => a) x from continuousAt_const)).sub b.continuous.continuousAt).tendsto
    simpa [a] using! l
  refine ⟨a,?_⟩
  filter_upwards [er,t.eventually (i.open_source.eventually_mem m)] with y hy my
  have w : f y - wrap (b y) = i (r y + a - b y) := by
    rw [← hi,hy,Function.comp_apply]
    rw [show wrap (r y + a - b y) = wrap (r y + a) - wrap (b y) from AddCircle.coe_sub _ _ _,
      show wrap (r y + a) = wrap (r y) + wrap a from AddCircle.coe_add _ _ _,za,add_zero]
  rw [w,i.left_inv my]
  ring


variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
variable {C : BandChart U d v} (A : BandMap f C u)
open BandMap

/-- Contract by straight segments in band coordinates, then project the entire
compact family to height zero in one regular slab. -/
lemma contraction (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (hu : u < v)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (free : ∀ x : Core d u, x ∉ A.critical)
    (q : fiber A.level (imageCore f d u) 0) :
    Contracts (fiber A.level (imageCore f d u) 0) := by
  let K := fiber A.level (imageCore f d u) 0
  let j := Subtype.val ∘ f
  have hj := range_open hU hf
  choose p hp ep using (fun x : K => x.property.1)
  have cp : Continuous p := hj.isEmbedding.continuous_iff.mpr
    (show Continuous (j ∘ p) by rw [show j ∘ p = Subtype.val from funext ep]; exact continuous_subtype_val)
  let z := fun x : K => C.toBand (p x).val
  have cz : Continuous z := C.to_smooth.continuousOn.comp_continuous
    (continuous_subtype_val.comp cp) (fun x => (p x).property)
  let W := unitInterval × K
  let L := fun w : W => (1-w.1.val) • z q + w.1.val • z w.2
  have cl : Continuous L := by unfold L W; fun_prop
  have bound (w : W) : |(L w).1| ≤ u := by
    have cv : Convex ℝ {t : Plane | t.1 ∈ Icc (-u) u} :=
      (convex_Icc _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
    have m (x : K) : (z x).1 ∈ Icc (-u) u := abs_le.mp (by unfold z; rw [C.width]; exact hp x)
    exact abs_le.mpr (cv (x := z q) (y := z w.2) (m q) (m w.2)
      (sub_nonneg.mpr w.1.property.2) w.1.property.1 (sub_add_cancel _ _))
  let k : W → U := fun w => ⟨C.fromBand (L w),C.inside _ ((bound w).trans_lt hu)⟩
  let J := j ∘ k
  have cj : Continuous J := hj.continuous.comp ((C.from_smooth.continuous.comp cl).subtype_mk _)
  have sub (w : W) : J w ∈ imageCore f d u := by
    refine ⟨k w,show d (k w) ≤ u from ?_,rfl⟩
    rw [← C.width]
    change |(C.toBand (C.fromBand (L w))).1| ≤ u
    rw [C.right]
    exact bound w
  have endpt (w : W) (x : K) (e : L w = z x) : J w = x.val := by
    apply Eq.trans _ (ep x)
    apply congrArg j
    exact Subtype.ext ((congrArg C.fromBand e).trans (C.left (p x)))
  have dh (w : W) : Nice A.level (J w) :=
    ⟨_,hj.isOpen_range,image_subset_range _ _ (sub w),A.smooth.snd⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (A.compact_fiber hf 0)
  have cc := isCompact_range (show Continuous (A.level ∘ J) from
    continuous_iff_continuousAt.mpr fun w => (dh w).diff.continuousAt.comp cj.continuousAt)
  obtain ⟨a,ha⟩ := cc.bddBelow
  obtain ⟨b,hb⟩ := cc.bddAbove
  have m (w : W) : J w ∈ full A.level (imageCore f d u) a b :=
    ⟨sub w,ha (mem_range_self w),hb (mem_range_self w)⟩
  have e0 (y : K) : J (0,y) = q.val := endpt _ _ (by simp [L])
  have e1 (y : K) : J (1,y) = y.val := endpt _ _ (by simp [L])
  have mt : (0 : ℝ) ∈ Icc a b := by
    have t := (m (0,q)).2
    rw [e0] at t
    rwa [← show A.level q.val = 0 from q.property.2]
  obtain ⟨P⟩ := A.regular_passage hU hf hd reg (a := a) (b := b) (fun x _ => free x)
  have fix (w : W) (y : K) (e : J w = y.val) : P.project 0 (J w) = y.val := by
    rw [Passage.project,show A.level (J w) = 0 by rw [e]; exact y.property.2,sub_self]
    exact (P.zero _ (m w)).self_of_nhds.trans e
  have ct : Continuous (P.project 0 ∘ J) := continuous_iff_continuousAt.mpr fun w =>
    (P.germs mt (m w) (dh w)).1.diff.continuousAt.comp cj.continuousAt
  exact ⟨q,⟨fun w => ⟨_,P.lands mt (m w)⟩,ct.subtype_mk _⟩,
    fun y => Subtype.ext (fix _ _ (e0 y)),fun y => Subtype.ext (fix _ _ (e1 y))⟩

variable {x : Plane} {r : Plane → ℝ}

lemma niceEq (a : Nice g x) (e : r =ᶠ[𝓝 x] g) : Nice r x := by
  obtain ⟨V,o,k,d⟩ := a
  obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp e
  exact ⟨V ∩ W,o.inter op,⟨k,mem⟩,(d.mono inter_subset_left).congr (fun _ hw => sub hw.2)⟩

lemma niceAdd (a : Nice g x) (b : Nice r x) : Nice (fun y => g y + r y) x := by
  obtain ⟨V,o,k,d⟩ := a
  obtain ⟨W,p,l,e⟩ := b
  exact ⟨_,o.inter p,⟨k,l⟩,(d.mono inter_subset_left).add (e.mono inter_subset_right)⟩

lemma coeffAdd (h) (a : Nice g x) (b : Nice r x) :
    coeff h (fun y => g y + r y) x = coeff h g x + coeff h r x := by
  unfold coeff
  change fderiv ℝ (g + r) x _ = _
  rw [(a.diff.hasFDerivAt.add b.diff.hasFDerivAt).fderiv]
  rfl

lemma niceConst (c : ℝ) : Nice (fun _ : Plane => c) x := Nice.of_global contDiff_const

lemma coeffCont (a : Nice h x) (b : Nice g x) : ContinuousAt (coeff h g) x := by
  obtain ⟨V,o,k,d⟩ := a
  obtain ⟨W,p,l,e⟩ := b
  exact (smooth_data (o.inter p) (d.mono inter_subset_left) (e.mono inter_subset_right)
    (contDiff_const (c := (0:ℝ)))).2.continuousOn.continuousAt ((o.inter p).mem_nhds ⟨k,l⟩)

lemma chart (a : Nice h x) (b : Nice g x) (reg : fderiv ℝ h x ≠ 0)
    (rank : coeff h g x ≠ 0) :
    ∃ i : OpenPartialHomeomorph Plane Plane, x ∈ i.source ∧ ⇑i = fun y => (g y,h y) := by
  obtain ⟨L,d⟩ := regular_pair a b reg rank
  obtain ⟨_,o,m,c⟩ := b.pair a
  have s := c.contDiffAt (o.mem_nhds m)
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨s.toOpenPartialHomeomorph _ d n,s.mem_toOpenPartialHomeomorph_source d n,rfl⟩

open Real
lemma ramp (t δ : ℝ) (hd : 0 < δ) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ Monotone R ∧ 0 < deriv R t ∧
      ∀ s, δ ≤ |s-t| → ∀ᶠ y in 𝓝 s, wrap (R y) = 0 := by
  have sm : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨c,mc,dc⟩ := exists_deriv_eq_slope smoothTransition zero_lt_one
    sm.continuous.continuousOn (sm.differentiable (by simp)).differentiableOn
  let p := fun s => (s-t)/δ + c
  have cp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  refine ⟨smoothTransition ∘ p,sm.comp cp,smoothTransition.monotone.comp
    (fun a b e => add_le_add_left (div_le_div_of_nonneg_right (sub_le_sub_right e _) hd.le) _),?_,?_⟩
  · have dp : HasDerivAt p (1/δ) t :=
      (((hasDerivAt_id' t).sub_const t).div_const δ).add_const c
    rw [(((sm.differentiable (by simp) (p t)).hasDerivAt).comp t dp).deriv]
    simp [p,dc,smoothTransition.one,smoothTransition.zero,hd]
  intro s hs
  rcases le_abs.mp hs with a | a
  · have m : 1 < p s := by
      have := (le_div_iff₀ hd).mpr (show 1 * δ ≤ s - t by simpa)
      unfold p
      linarith [mc.1]
    filter_upwards [cp.continuous.continuousAt.eventually (Ioi_mem_nhds m)] with y hy
    exact (congrArg wrap (smoothTransition.one_of_one_le (show 1 < p y from hy).le)).trans
      (AddCircle.coe_period _)
  · have m : p s < 0 := by
      have := (div_le_iff₀ hd).mpr (show s - t ≤ -1 * δ by linarith)
      unfold p
      linarith [mc.2]
    filter_upwards [cp.continuous.continuousAt.eventually (Iio_mem_nhds m)] with y hy
    exact (congrArg wrap (smoothTransition.zero_of_nonpos (show p y < 0 from hy).le)).trans
      (map_zero (QuotientAddGroup.mk' _))

variable {S : Set Plane}
def Flat (S : Set Plane) (g : Plane → ℝ) := ∀ x ∈ S, ∀ᶠ y in 𝓝 x, g y = g x

def Rising (h : Plane → ℝ) (K S T : Set Plane) :=
  ∃ g : Plane → ℝ, Flat S g ∧ (∀ x ∈ K, Nice g x ∧ 0 ≤ coeff h g x) ∧
    ∀ x ∈ T, 0 < coeff h g x

/-- In a local (linear coordinate, height) chart, the linear coordinate separates
the center from the fiber on the boundary sphere. A transition modulo one thus
glues to zero there and its lift has nonnegative oriented derivative. -/
lemma localRise (c : IsCompact K) (con : Contracts K) (cs : IsClosed S)
    (hx : x ∈ K) (off : x ∉ S) (a : Nice h x) (reg : fderiv ℝ h x ≠ 0)
    (lev : ∀ y ∈ K, h y = 0) (sub : S ⊆ K) :
    ∃ T ∈ 𝓝 x, Rising h K S T := by
  obtain ⟨l,_,e⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr (tangent_ne reg))
  have b : Nice l x := Nice.of_global l.contDiff
  have pos : 0 < coeff h l x := by
    unfold coeff
    rw [l.hasFDerivAt.fderiv,e]
    exact norm_pos_iff.mpr (tangent_ne reg)
  obtain ⟨i,mi,ei⟩ := chart a b reg pos.ne'
  obtain ⟨ε,he,be⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (i.open_source.mem_nhds mi) (inter_mem (cs.isOpen_compl.mem_nhds off)
      ((coeffCont a b).eventually (Ioi_mem_nhds pos))))
  let D := Metric.ball x (ε/2)
  have mx : x ∈ D := Metric.mem_ball_self (by positivity)
  have bd : closure D ⊆ Metric.ball x ε :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have gap (y) (m : y ∈ K ∩ frontier D) : 0 < |l y - l x| := by
    apply abs_pos.mpr
    intro bad
    have eq := i.injOn (be (bd m.2.1)).1 mi (by simp only [ei,sub_eq_zero.mp bad,lev y m.1,lev x hx])
    exact m.2.2 (mem_interior_iff_mem_nhds.mpr (Metric.isOpen_ball.mem_nhds (eq.symm ▸ mx : y ∈ D)))
  obtain ⟨δ,hd,sep⟩ := (c.inter_right isClosed_frontier).exists_forall_le'
    (f := fun y => |l y - l x|) (by fun_prop) gap
  obtain ⟨R,sR,mR,pR,zR⟩ := ramp _ _ hd
  let w := R ∘ l
  have sw : ContDiff ℝ ∞ w := sR.comp l.contDiff
  have dw (y) : coeff h w y = deriv R (l y) * coeff h l y := by
    unfold coeff w
    rw [(((sR.differentiable (by simp) (l y)).hasDerivAt).comp_hasFDerivAt y
      l.hasFDerivAt).fderiv,l.hasFDerivAt.fderiv]
    rfl
  let F := fun y => if y ∈ D then wrap (w y) else 0
  have inside (y) (m : y ∈ D) : F =ᶠ[𝓝 y] wrap ∘ w :=
    (Metric.isOpen_ball.eventually_mem m).mono fun _ h => if_pos h
  have outside (y) (m : y ∈ K) (n : y ∉ D) : F =ᶠ[𝓝 y] wrap ∘ (fun _ => 0) := by
    have z : wrap 0 = 0 := map_zero (QuotientAddGroup.mk' _)
    by_cases cl : y ∈ closure D
    · have fr : y ∈ frontier D := ⟨cl,fun h => n (interior_subset h)⟩
      filter_upwards [l.continuous.continuousAt.eventually (zR _ (sep y ⟨m,fr⟩))] with t ht
      simp [F,Function.comp,w,z,show wrap (R (l t)) = 0 from ht]
    · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem cl] with t ht
      exact (if_neg (fun h => ht (subset_closure h))).trans z.symm
  have cf : ContinuousOn F K := by
    intro y m
    have cw : Continuous wrap := AddCircle.continuous_mk' _
    by_cases n : y ∈ D
    · exact ((cw.comp sw.continuous).continuousAt.congr (inside y n).symm).continuousWithinAt
    · exact ((cw.comp continuous_const).continuousAt.congr (outside y m n).symm).continuousWithinAt
  obtain ⟨G,H⟩ := lift con c.isClosed F cf
  have out (y) (m : y ∈ K) (n : y ∉ D) : ∀ᶠ t in 𝓝 y, G t = G y := by
    obtain ⟨k,hk⟩ := H y m _ continuousAt_const (outside y m n)
    exact hk.mono fun _ h => h.trans hk.self_of_nhds.symm
  have inn (y) (m : y ∈ K) (n : y ∈ D) : Nice G y ∧ coeff h G y = coeff h w y := by
    obtain ⟨k,hk⟩ := H y m _ sw.continuous.continuousAt (inside y n)
    refine ⟨niceEq (Nice.of_global (sw.add contDiff_const)) hk,?_⟩
    unfold coeff
    rw [hk.fderiv_eq,((sw.differentiable (by simp) y).hasFDerivAt.add_const k).fderiv]
  obtain ⟨ng,eg⟩ := inn x hx mx
  have px : 0 < coeff h G x := by rw [eg,dw]; exact mul_pos pR pos
  refine ⟨_,(coeffCont a ng).eventually (Ioi_mem_nhds px),G,
    fun y m => out y (sub m) (fun n => (be (bd (subset_closure n))).2.1 m),?_,fun _ m => m⟩
  intro y m
  by_cases n : y ∈ D
  · obtain ⟨ng,eg⟩ := inn y m n
    refine ⟨ng,?_⟩
    rw [eg,dw]
    exact mul_nonneg mR.deriv_nonneg (le_of_lt (be (bd (subset_closure n))).2.2)
  · have eq : G =ᶠ[𝓝 y] fun _ => G y := out y m n
    refine ⟨niceEq (niceConst _) eq,?_⟩
    simp [coeff,eq.fderiv_eq]

lemma rises (c : IsCompact K) (con : Contracts K) (cs : IsClosed S)
    (a : ∀ x ∈ K, Nice h x) (reg : ∀ x ∈ K, fderiv ℝ h x ≠ 0)
    (lev : ∀ y ∈ K, h y = 0) (sub : S ⊆ K)
    {T : Set Plane} (ct : IsCompact T) (st : T ⊆ K) (off : ∀ x ∈ T, x ∉ S) :
    Rising h K S T := by
  suffices Rising h K S (K ∩ T) by rwa [inter_eq_self_of_subset_right st] at this
  apply ct.induction_on (p := fun V => Rising h K S (K ∩ V))
  · exact ⟨fun _ => 0,fun _ _ => Eventually.of_forall (fun _ => rfl),
      fun _ _ => ⟨niceConst _,by simp [coeff]⟩,by simp⟩
  · rintro _ _ inc ⟨g,b,l,p⟩
    exact ⟨g,b,l,fun y m => p y ⟨m.1,inc m.2⟩⟩
  · rintro V W ⟨g,b,l,p⟩ ⟨r,d,m,q⟩
    refine ⟨fun y => g y + r y,fun y hy => ?_,?_,?_⟩
    · filter_upwards [b y hy,d y hy] with z e f
      rw [e,f]
    · intro y hy
      obtain ⟨a1,a2⟩ := l y hy
      obtain ⟨b1,b2⟩ := m y hy
      exact ⟨niceAdd a1 b1,by rw [coeffAdd h a1 b1]; exact add_nonneg a2 b2⟩
    · intro y hy
      obtain ⟨a1,a2⟩ := l y hy.1
      obtain ⟨b1,b2⟩ := m y hy.1
      rw [coeffAdd h a1 b1]
      exact hy.2.elim (fun n => add_pos_of_pos_of_nonneg (p y ⟨hy.1,n⟩) b2)
        (fun n => add_pos_of_nonneg_of_pos a2 (q y ⟨hy.1,n⟩))
  · intro y m
    obtain ⟨V,v,g,b,l,p⟩ := localRise c con cs (st m) (off y m) (a _ (st m)) (reg _ (st m)) lev sub
    exact ⟨V,mem_nhdsWithin_of_mem_nhds v,g,b,l,fun z n => p z n.2⟩

lemma niceScale (t : ℝ) (a : Nice g x) : Nice (fun y => t * g y) x := by
  obtain ⟨V,o,k,d⟩ := a
  exact ⟨V,o,k,contDiffOn_const.mul d⟩

lemma coeffScale (h) (t : ℝ) (a : Nice g x) :
    coeff h (fun y => t * g y) x = t * coeff h g x := by
  unfold coeff
  rw [(a.diff.hasFDerivAt.const_mul t).fderiv]
  rfl

variable {l b : Plane}
structure Curve (K : Set Plane) (h : Plane → ℝ) (l b : Plane) : Prop where
  compact : IsCompact K
  left : l ∈ K
  right : b ∈ K
  smooth : ∀ x ∈ K, Nice h x
  reg : ∀ x ∈ K, fderiv ℝ h x ≠ 0
  level : ∀ x ∈ K, h x = 0
  localLevel : ∀ x ∈ K, x ≠ l → x ≠ b → ∀ᶠ y in 𝓝 x, h y = 0 → y ∈ K

def FullRank (K : Set Plane) (h g : Plane → ℝ) :=
  ∀ x ∈ K, Nice g x ∧ coeff h g x ≠ 0

namespace Curve
variable (D : Curve K h l b)
include D

lemma vary (m : x ∈ K) (a : x ≠ l) (d : x ≠ b) (s : Nice g x) (p : coeff h g x ≠ 0) :
    (∃ y ∈ K, g y < g x) ∧ ∃ y ∈ K, g x < g y := by
  obtain ⟨i,mi,e⟩ := chart (D.smooth x m) s (D.reg x m) p
  have nb := i.image_mem_nhds mi (D.localLevel x m a d)
  rw [e] at nb
  have t : Tendsto (fun z : ℝ => (z,h x)) (𝓝 (g x)) (𝓝 (g x,h x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have n : ∀ᶠ z in 𝓝 (g x), ∃ y ∈ K, g y = z := by
    filter_upwards [t.eventually nb] with z mz
    obtain ⟨y,my,eq⟩ := mz
    exact ⟨y,my ((congrArg Prod.snd eq).trans (D.level x m)),congrArg Prod.fst eq⟩
  obtain ⟨z,⟨y,my,ey⟩,hz⟩ := (n.filter_mono (nhdsWithin_le_nhds (s := Iio (g x))) |>.and
    self_mem_nhdsWithin).exists
  obtain ⟨w,⟨v,mv,ev⟩,hw⟩ := (n.filter_mono (nhdsWithin_le_nhds (s := Ioi (g x))) |>.and
    self_mem_nhdsWithin).exists
  exact ⟨⟨y,my,ey.trans_lt hz⟩,v,mv,ev.symm ▸ (show g x < w from hw)⟩

/-- An interior extremum would contradict openness of the regular coordinate pair. -/
lemma bounds (p : FullRank K h g) (m : x ∈ K) (a : x ≠ l) (d : x ≠ b) :
    min (g l) (g b) < g x ∧ g x < max (g l) (g b) := by
  have c : ContinuousOn g K := fun y my => (p y my).1.diff.continuousAt.continuousWithinAt
  obtain ⟨i,mi,lo⟩ := D.compact.exists_isMinOn ⟨x,m⟩ c
  obtain ⟨j,mj,hi⟩ := D.compact.exists_isMaxOn ⟨x,m⟩ c
  obtain ⟨⟨y,my,ly⟩,z,mz,lz⟩ := D.vary m a d (p x m).1 (p x m).2
  constructor
  · apply lt_of_le_of_lt _ ((lo my).trans_lt ly)
    by_cases e : i = l
    · rw [e]; exact min_le_left _ _
    by_cases f : i = b
    · rw [f]; exact min_le_right _ _
    obtain ⟨w,mw,lw⟩ := (D.vary mi e f (p i mi).1 (p i mi).2).1
    exact False.elim (lw.not_ge (lo mw))
  · apply lt_of_lt_of_le (lz.trans_le (hi mz))
    by_cases e : j = l
    · rw [e]; exact le_max_left _ _
    by_cases f : j = b
    · rw [f]; exact le_max_right _ _
    obtain ⟨w,mw,lw⟩ := (D.vary mj e f (p j mj).1 (p j mj).2).2
    exact False.elim (lw.not_ge (hi mw))

end Curve

def Positive (K : Set Plane) (h g : Plane → ℝ) :=
  ∀ x ∈ K, Nice g x ∧ 0 < coeff h g x
def Weak (K : Set Plane) (h g : Plane → ℝ) :=
  ∀ x ∈ K, Nice g x ∧ 0 ≤ coeff h g x

lemma Positive.rank (p : Positive K h g) : FullRank K h g :=
  fun y m => ⟨(p y m).1,(p y m).2.ne'⟩

lemma Positive.plus (p : Positive K h g) (q : Weak K h r) {t : ℝ} (ht : 0 ≤ t) :
    Positive K h (fun y => g y + t * r y) := by
  intro y m
  obtain ⟨a,b⟩ := p y m
  obtain ⟨d,e⟩ := q y m
  refine ⟨niceAdd a (niceScale _ d),?_⟩
  rw [coeffAdd _ a (niceScale _ d),coeffScale _ _ d]
  exact add_pos_of_pos_of_nonneg b (mul_nonneg ht e)

namespace Curve
variable (D : Curve K h l b)
include D

lemma sep (p : Positive K h g) (m : x ∈ K) (a : x ≠ l) (d : x ≠ b) :
    g b - g l ≠ 0 := by
  intro e
  have := D.bounds p.rank m a d
  rw [sub_eq_zero.mp e,min_self,max_self] at this
  exact lt_asymm this.1 this.2

/-- If the two endpoint differences had opposite signs, a positive combination
would still be regular and would have equal endpoint values. -/
lemma align (p : Positive K h g) (q : Weak K h r)
    (m : x ∈ K) (a : x ≠ l) (d : x ≠ b) (ne : r b - r l ≠ 0) :
    0 < (g b - g l) * (r b - r l) := by
  by_contra! e
  have en : 0 ≤ -(g b - g l) / (r b - r l) := by
    rw [div_nonneg_iff]
    rcases lt_or_gt_of_ne ne with h1|h1
    · exact Or.inr ⟨neg_nonpos.mpr (nonneg_of_mul_nonpos_left e h1),h1.le⟩
    · exact Or.inl ⟨neg_nonneg.mpr (nonpos_of_mul_nonpos_left e h1),h1.le⟩
  apply D.sep (p.plus q en) m a d
  linear_combination div_mul_cancel₀ (-(g b - g l)) ne

/-- If the endpoints agree, adding arbitrary positive multiples to a strictly
increasing coordinate bounds every interior value and forces constancy. -/
lemma weakSep (p : Positive K h g) (q : Weak K h r)
    (m : x ∈ K) (a : x ≠ l) (d : x ≠ b) (pos : 0 < coeff h r x) :
    r b - r l ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  have same (y) (my : y ∈ K) : r y = r l := by
    by_cases yl : y = l
    · rw [yl]
    by_cases yb : y = b
    · rw [yb,eq]
    have bd (t : ℝ) (ht : 0 ≤ t) := D.bounds (p.plus q ht).rank my yl yb
    simp only [eq,min_add_add_right,max_add_add_right] at bd
    rcases lt_trichotomy (r y) (r l) with lt|ee|gt
    · obtain ⟨t,ht⟩ := exists_gt (max 0 ((g y - min (g l) (g b))/(r l-r y)))
      have h1 := (div_lt_iff₀ (sub_pos.mpr lt)).mp (max_lt_iff.mp ht).2
      linarith [(bd t (max_lt_iff.mp ht).1.le).1]
    · exact ee
    · obtain ⟨t,ht⟩ := exists_gt (max 0 ((max (g l) (g b) - g y)/(r y-r l)))
      have h1 := (div_lt_iff₀ (sub_pos.mpr gt)).mp (max_lt_iff.mp ht).2
      linarith [(bd t (max_lt_iff.mp ht).1.le).2]
  obtain ⟨y,my,lt⟩ := (D.vary m a d (q x m).1 pos.ne').1
  rw [same y my,same x m] at lt
  exact lt_irrefl _ lt
end Curve

/-- A nondecreasing cutoff with slope one near the upper endpoint. -/
lemma tipFunction (c u : ℝ) (hc : u/2 ≤ c) (lt : c < u) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ Monotone R ∧ (∀ t ≤ c, R t = 0) ∧
      ∀ᶠ t in 𝓝 u, R t = t - u/2 := by
  let δ := (u-c)/2
  have hd : 0 < δ := by unfold δ; linarith
  let p := fun t => (t-c)/δ
  have cp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  let R := fun t => (t-u/2) * smoothTransition (p t)
  have z (t) (m : t ≤ c) : R t = 0 := by
    unfold R
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr m) hd.le),mul_zero]
  refine ⟨R,(contDiff_id.sub contDiff_const).mul
    ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).comp cp),?_,z,?_⟩
  · intro a b ab
    by_cases e : b ≤ c
    · rw [z _ e,z _ (ab.trans e)]
    have mb := sub_nonneg.mpr (hc.trans (le_of_not_ge e))
    by_cases d : a ≤ c
    · rw [z _ d]
      exact mul_nonneg mb (smoothTransition.nonneg _)
    exact mul_le_mul (sub_le_sub_right ab _) (smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right ab _) hd.le))
      (smoothTransition.nonneg _) mb
  · have m : 1 < p u := (lt_div_iff₀ hd).mpr (by unfold δ; linarith)
    filter_upwards [cp.continuous.continuousAt.eventually (Ioi_mem_nhds m)] with t ht
    unfold R
    rw [smoothTransition.one_of_one_le (show 1 < p t from ht).le,mul_one]

structure Tip (K : Set Plane) (h r : Plane → ℝ) (u : ℝ) (b : Plane)
    (E : Plane → ℝ) : Prop where
  nice : ∀ x ∈ K, Nice E x
  weak : ∀ x ∈ K, 0 ≤ coeff h r b * coeff h E x
  strict : 0 < coeff h r b * coeff h E b
  germ : ∀ᶠ y in 𝓝 b, E y = r y - u/2
  zero : ∀ x ∈ K, r x ≤ 0 → ∀ᶠ y in 𝓝 x, E y = 0

lemma tip (c : IsCompact K) (hb : b ∈ K) (hu : 0 < u) (dh : Nice h b)
    (dr : ∀ x ∈ K, Nice r x) (e : r b = u) (uniq : ∀ y ∈ K, y ≠ b → r y < u)
    (rank : coeff h r b ≠ 0) : ∃ E, Tip K h r u b E := by
  let V := {x | 0 < coeff h r b * coeff h r x}
  have vc : ContinuousAt (fun y => coeff h r b * coeff h r y) b :=
    continuousAt_const.mul (coeffCont dh (dr _ hb))
  have vb : b ∈ interior V := mem_interior_iff_mem_nhds.mpr
    (vc.eventually (Ioi_mem_nhds (mul_self_pos.mpr rank)))
  have cc := c.inter_right (isOpen_interior (s := V)).isClosed_compl
  obtain ⟨a,ha,ba⟩ := cc.exists_forall_le' (f := fun x => -r x)
    (fun x m => (dr x m.1).diff.continuousAt.neg.continuousWithinAt)
    (a := -u) (fun x m => neg_lt_neg (uniq _ m.1 (fun eq => m.2 (eq.symm ▸ vb))))
  let w := max ((-a+u)/2) (u/2)
  have hw : w < u := max_lt (by linarith) (by linarith)
  obtain ⟨R,s,m,z,germ⟩ := tipFunction w u (le_max_right _ _) hw
  have germ' : ∀ᶠ y in 𝓝 b, R (r y) = r y - u/2 :=
    (dr b hb).diff.continuousAt.eventually (by rwa [e])
  have zero (x) (mx : x ∈ K) (lt : r x < w) : R ∘ r =ᶠ[𝓝 x] fun _ => 0 :=
    ((dr x mx).diff.continuousAt.eventually (Iio_mem_nhds lt)).mono
      fun y hy => z _ (show r y < w from hy).le
  refine ⟨R ∘ r,fun x mx => (Nice.of_global s).comp (dr x mx),?_,?_,germ',
    fun x mx le => zero x mx (lt_of_le_of_lt le (lt_of_lt_of_le (by linarith : 0 < u/2)
      (le_max_right _ _)))⟩
  · intro x mx
    by_cases lt : r x < w
    · simp [coeff,(zero x mx lt).fderiv_eq]
    have pos : 0 < coeff h r b * coeff h r x := by
      by_contra bad
      have out : x ∉ interior V := fun i => bad (show x ∈ V from interior_subset i)
      have low := ba x ⟨mx,out⟩
      have lower : (-a+u)/2 ≤ w := le_max_left _ _
      linarith
    unfold coeff
    rw [(((s.differentiable (by simp) (r x)).hasDerivAt).comp_hasFDerivAt x
      (dr x mx).diff.hasFDerivAt).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_left_comm]
    exact mul_nonneg m.deriv_nonneg pos.le
  · have ev : R ∘ r =ᶠ[𝓝 b] fun y => r y - u/2 := germ'
    unfold coeff
    rw [ev.fderiv_eq,((dr b hb).diff.hasFDerivAt.sub_const _).fderiv]
    exact mul_self_pos.mpr rank

lemma Tip.weighted {E : Plane → ℝ} (t : Tip K h r u b E) (hb : b ∈ K) :
    Weak K h (fun y => coeff h r b * E y) ∧
    0 < coeff h (fun y => coeff h r b * E y) b := by
  constructor
  · intro x mx
    exact ⟨niceScale _ (t.nice x mx),by rw [coeffScale _ _ (t.nice x mx)]; exact t.weak x mx⟩
  · have n : Nice E b := by
      exact t.nice b hb
    rw [coeffScale _ _ n]
    exact t.strict

lemma buildMiddle (D : Curve K h l b) (con : Contracts K)
    {L R : Plane → ℝ} (wl : Weak K h L) (wr : Weak K h R)
    (pl : 0 < coeff h L l) (pr : 0 < coeff h R b)
    (m : x ∈ K) (a : x ≠ l) (d : x ≠ b) :
    ∃ G : Plane → ℝ, Flat {l,b} G ∧ Weak K h G ∧ 0 < coeff h G x ∧
      Positive K h (fun y => G y + L y + R y) := by
  let V := {y | 0 < coeff h L y + coeff h R y}
  have near (y) (my : y ∈ K) (pos : 0 < coeff h L y + coeff h R y) : y ∈ interior V :=
    mem_interior_iff_mem_nhds.mpr (((coeffCont (D.smooth _ my) (wl _ my).1).add
      (coeffCont (D.smooth _ my) (wr _ my).1)).eventually (Ioi_mem_nhds pos))
  let T := insert x (K ∩ (interior V)ᶜ)
  have ct : IsCompact T := (D.compact.inter_right isOpen_interior.isClosed_compl).insert x
  have sub : T ⊆ K := insert_subset m inter_subset_left
  have ss : ({l,b} : Set Plane) ⊆ K := insert_subset D.left (singleton_subset_iff.mpr D.right)
  have off (y) (my : y ∈ T) : y ∉ ({l,b} : Set Plane) := by
    rcases my with e|n
    · subst y
      simp [a,d]
    rintro (rfl|e)
    · exact n.2 (near _ D.left (add_pos_of_pos_of_nonneg pl (wr _ D.left).2))
    · rw [mem_singleton_iff] at e
      subst y
      exact n.2 (near _ D.right (add_pos_of_nonneg_of_pos (wl _ D.right).2 pr))
  obtain ⟨G,f,w,p⟩ := rises D.compact con (show IsClosed ({l,b} : Set Plane) from (Set.finite_singleton b |>.insert l).isClosed) D.smooth
    D.reg D.level ss ct sub off
  refine ⟨G,f,w,p x (mem_insert _ _),?_⟩
  intro y my
  obtain ⟨s1,h1⟩ := w y my
  obtain ⟨s2,h2⟩ := wl y my
  obtain ⟨s3,h3⟩ := wr y my
  refine ⟨niceAdd (niceAdd s1 s2) s3,?_⟩
  rw [coeffAdd _ (niceAdd s1 s2) s3,coeffAdd _ s1 s2,add_assoc]
  by_cases n : y ∈ interior V
  · exact add_pos_of_nonneg_of_pos h1 (show y ∈ V from interior_subset n)
  exact add_pos_of_pos_of_nonneg (p y (Or.inr ⟨my,n⟩)) (add_nonneg h2 h3)

lemma positiveSum {i j k a b c t : ℝ} (pi : 0 ≤ i) (pj : 0 ≤ j) (pk : 0 ≤ k)
    (pos : 0 < i+j+k) (ha : 0 < t*a) (hb : 0 < t*b) (hc : 0 < t*c) :
    a*i+b*j+c*k ≠ 0 := by
  have hp : 0 < t*(a*i+b*j+c*k) := by
    rw [mul_add,mul_add,← mul_assoc t a,← mul_assoc t b,← mul_assoc t c]
    rcases pi.eq_or_lt with e|e
    · rw [← e,mul_zero,zero_add]
      rcases pj.eq_or_lt with f|f
      · rw [← f,mul_zero,zero_add]
        exact mul_pos hc (by linarith)
      exact add_pos_of_pos_of_nonneg (mul_pos hb f) (mul_nonneg hc.le pk)
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos ha e) (mul_nonneg hb.le pj)) (mul_nonneg hc.le pk)
  exact right_ne_zero_of_mul hp.ne'

/-- Normalize each summand by its endpoint increment. Alignment ensures that
all three normalized derivatives have the same weak sign with at least one strict. -/
lemma normalized (D : Curve K h l b) {G L R : Plane → ℝ}
    (wg : Weak K h G) (wl : Weak K h L) (wr : Weak K h R)
    (p : Positive K h (fun y => G y + L y + R y))
    (m : x ∈ K) (a : x ≠ l) (d : x ≠ b)
    (ng : G b - G l ≠ 0) (nl : L b - L l ≠ 0) (nr : R b - R l ≠ 0) (hu : 0 < u) :
    FullRank K h (fun y => u/(G b - G l)*G y + (u/2)/(L b - L l)*L y +
      (u/2)/(R b - R l)*R y) := by
  let H := fun y => G y + L y + R y
  have sp (F : Plane → ℝ) (w : Weak K h F) (n : F b - F l ≠ 0)
      (v : ℝ) (hv : 0 < v) : 0 < (H b - H l) * (v / (F b - F l)) := by
    have z : 0 < (H b - H l) * (F b - F l) := D.align p w m a d n
    rw [← mul_div_assoc,div_pos_iff]
    rcases mul_pos_iff.mp z with ⟨j,k⟩|⟨j,k⟩
    · exact Or.inl ⟨mul_pos j hv,k⟩
    exact Or.inr ⟨mul_neg_of_neg_of_pos j hv,k⟩
  intro y my
  obtain ⟨s1,h1⟩ := wg y my
  obtain ⟨s2,h2⟩ := wl y my
  obtain ⟨s3,h3⟩ := wr y my
  have pos := (p y my).2
  rw [coeffAdd _ (niceAdd s1 s2) s3,coeffAdd _ s1 s2] at pos
  refine ⟨niceAdd (niceAdd (niceScale _ s1) (niceScale _ s2)) (niceScale _ s3),?_⟩
  rw [coeffAdd _ (niceAdd (niceScale _ s1) (niceScale _ s2)) (niceScale _ s3),
    coeffAdd _ (niceScale _ s1) (niceScale _ s2),coeffScale _ _ s1,coeffScale _ _ s2,
    coeffScale _ _ s3]
  exact positiveSum h1 h2 h3 pos (sp G wg ng u hu) (sp L wl nl _ (half_pos hu))
    (sp R wr nr _ (half_pos hu))

lemma coordinate (D : Curve K h l b) (con : Contracts K) (hu : 0 < u)
    (dr : ∀ x ∈ K, Nice r x) (el : r l = -u) (eb : r b = u)
    (ul : ∀ y ∈ K, y ≠ l → -u < r y) (ub : ∀ y ∈ K, y ≠ b → r y < u)
    (rl : coeff h r l ≠ 0) (rb : coeff h r b ≠ 0)
    (m : x ∈ K) (a : x ≠ l) (d : x ≠ b) :
    ∃ g : Plane → ℝ, FullRank K h g ∧ g =ᶠ[𝓝 l] r ∧ g =ᶠ[𝓝 b] r := by
  let n := fun y => -1 * r y
  have dn (y) (my : y ∈ K) : Nice n y := niceScale _ (dr _ my)
  have en : n l = u := by simp [n,el]
  have un (y) (my : y ∈ K) (e : y ≠ l) : n y < u := by
    unfold n
    linarith [ul y my e]
  have rn : coeff h n l ≠ 0 := by
    unfold n
    rw [coeffScale _ _ (dr _ D.left)]
    exact mul_ne_zero (by norm_num) rl
  obtain ⟨P,p⟩ := tip D.compact D.left hu (D.smooth _ D.left) dn en un rn
  obtain ⟨Q,q⟩ := tip D.compact D.right hu (D.smooth _ D.right) dr eb ub rb
  let L := fun y => coeff h n l * P y
  let R := fun y => coeff h r b * Q y
  have ⟨wl,pl⟩ := p.weighted D.left
  have ⟨wr,pr⟩ := q.weighted D.right
  obtain ⟨G,flat,wg,pg,pos⟩ := buildMiddle D con (L := L) (R := R) wl wr pl pr m a d
  have ng := D.weakSep pos wg m a d pg
  have zl := p.zero b D.right (by unfold n; rw [eb]; linarith)
  have zr := q.zero l D.left (by rw [el]; linarith)
  have ll : L l = coeff h n l * (u/2) := by
    unfold L
    rw [p.germ.self_of_nhds,en]
    ring
  have lr : L b = 0 := by unfold L; rw [zl.self_of_nhds,mul_zero]
  have rr : R b = coeff h r b * (u/2) := by
    unfold R
    rw [q.germ.self_of_nhds,eb]
    ring
  have ra : R l = 0 := by unfold R; rw [zr.self_of_nhds,mul_zero]
  have nl : L b - L l ≠ 0 := by
    rw [lr,ll,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero rn (half_pos hu).ne')
  have nr : R b - R l ≠ 0 := by
    rw [rr,ra,sub_zero]
    exact mul_ne_zero rb (half_pos hu).ne'
  have rank := normalized D (L := L) (R := R) wg wl wr pos m a d ng nl nr hu
  let i := u/(G b-G l)
  let j := (u/2)/(L b-L l)
  let k := (u/2)/(R b-R l)
  have ig : i*(G b-G l) = u := div_mul_cancel₀ _ ng
  have jp : j * coeff h n l = -1 := by
    apply mul_right_cancel₀ (half_pos hu).ne'
    rw [mul_assoc,← ll]
    have hj : j * (L b-L l) = u/2 := div_mul_cancel₀ _ nl
    rw [lr,zero_sub,mul_neg] at hj
    linarith
  have kq : k * coeff h r b = 1 := by
    apply mul_right_cancel₀ (half_pos hu).ne'
    rw [mul_assoc,← rr,one_mul]
    have hk : k * (R b-R l) = u/2 := div_mul_cancel₀ _ nr
    rwa [ra,sub_zero] at hk
  let c := -(u/2) - i*G l
  refine ⟨fun y => i*G y + j*L y + k*R y + c,?_,?_,?_⟩
  · intro y my
    obtain ⟨s,t⟩ := rank y my
    refine ⟨niceAdd s (niceConst _),?_⟩
    rw [coeffAdd _ s (niceConst _)]
    simpa [coeff] using t
  · filter_upwards [flat l (by simp),p.germ,zr] with y e f z
    change i*G y + j*(coeff h n l * P y) + k*(coeff h r b * Q y) + c = r y
    rw [e,f,z,← mul_assoc j,jp]
    unfold n c
    ring
  · filter_upwards [flat b (by simp),q.germ,zl] with y e f z
    change i*G y + j*(coeff h n l * P y) + k*(coeff h r b * Q y) + c = r y
    rw [e,f,z,← mul_assoc k,kq]
    unfold c
    linarith

end Arc
open Arc BandMap

theorem strip_fiber_coordinate {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
    {C : BandChart U d v} (A : BandMap f C u)
    (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (hu : 0 < u) (hv : u < v)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (free : ∀ x : Core d u, x ∉ A.critical) :
    ∃ g : Plane → ℝ, ∀ x ∈ Transport.fiber A.level (BandMap.imageCore f d u) 0,
      Transport.Good A.level A.horizontal (BandMap.sides f d u) u g x := by
  let K := fiber A.level (imageCore f d u) 0
  let S := sides f d u
  have hj := range_open hU hf
  have dh : ∀ y ∈ K, Nice A.level y := fun _ m =>
    ⟨_,hj.isOpen_range,image_subset_range _ _ m.1,A.smooth.snd⟩
  have dr : ∀ y ∈ K, Nice A.horizontal y := fun _ m =>
    ⟨_,hj.isOpen_range,image_subset_range _ _ m.1,A.smooth.fst⟩
  have nz : ∀ y ∈ K, fderiv ℝ A.level y ≠ 0 := by
    rintro _ ⟨⟨x,m,rfl⟩,_⟩
    exact free ⟨x,m⟩
  obtain ⟨l,⟨ml,sl,el⟩,il⟩ := A.fiber_edge hv 0 (-u) (by rw [abs_neg,abs_of_pos hu])
  obtain ⟨b,⟨mb,sb,eb⟩,ib⟩ := A.fiber_edge hv 0 u (abs_of_pos hu)
  have region := A.image_region hU hf hd
  have bound (y) (m : y ∈ K) : |A.horizontal y| ≤ u := by
    obtain ⟨x,hx,e⟩ := m.1
    rcases lt_or_eq_of_le (show d x ≤ u from hx) with lt|eq
    · rw [← e]
      exact (A.inside x lt).le
    exact ((region.closed _ m.1).mp ⟨x,eq,e⟩).le
  have edge (y) (m : y ∈ K) (s : y ∈ S) : y = l ∨ y = b := by
    have e := (region.closed _ m.1).mp s
    rcases le_abs.mp e.ge with t|t
    · exact Or.inr (ib y ⟨m,s,le_antisymm (abs_le.mp (bound y m)).2 t⟩)
    · exact Or.inl (il y ⟨m,s,le_antisymm (by linarith) (abs_le.mp (bound y m)).1⟩)
  have D : Curve K A.level l b := by
    refine ⟨A.compact_fiber hf 0,ml,mb,dh,nz,fun _ m => m.2,?_⟩
    intro y m a c
    have n : y ∉ S := fun s => (edge y m s).elim a c
    filter_upwards [region.interior y m.1 n] with z mz
    exact fun e => ⟨mz,e⟩
  have ul (y) (m : y ∈ K) (a : y ≠ l) : -u < A.horizontal y := by
    apply lt_of_le_of_ne (abs_le.mp (bound y m)).1
    intro eq
    exact a (il y ⟨m,(region.closed _ m.1).mpr (by rw [← eq,abs_neg,abs_of_pos hu]),eq.symm⟩)
  have ub (y) (m : y ∈ K) (a : y ≠ b) : A.horizontal y < u := by
    apply lt_of_le_of_ne (abs_le.mp (bound y m)).2
    intro eq
    exact a (ib y ⟨m,(region.closed _ m.1).mpr (by rw [eq,abs_of_pos hu]),eq⟩)
  have pc := A.fiber_preconnected hU hf hd hv reg free 0
  have cr : ContinuousOn A.horizontal K := fun y my =>
    (dr y my).diff.continuousAt.continuousWithinAt
  obtain ⟨x,mx,ex⟩ := pc.intermediate_value ml mb cr (show (0 : ℝ) ∈
    Icc (A.horizontal l) (A.horizontal b) by rw [el,eb]; exact ⟨by linarith,hu.le⟩)
  have xl : x ≠ l := fun e => by rw [e,el] at ex; linarith
  have xb : x ≠ b := fun e => by rw [e,eb] at ex; linarith
  have con := contraction A hU hf hd hv reg free ⟨l,ml⟩
  obtain ⟨g,rank,gl,gb⟩ := Arc.coordinate D con hu dr el eb ul ub
    (A.edge_coeff hU hf reg _ sl) (A.edge_coeff hU hf reg _ sb) mx xl xb
  refine ⟨g,?_⟩
  intro y my
  refine ⟨(rank y my).1,(rank y my).2,?_,?_⟩
  · intro s
    rcases edge y my s with rfl|rfl
    · exact gl
    · exact gb
  · intro n
    have v := D.bounds rank my (fun e => n (e.symm ▸ sl)) (fun e => n (e.symm ▸ sb))
    rw [gl.self_of_nhds,gb.self_of_nhds,el,eb,min_eq_left (by linarith : -u ≤ u),
      max_eq_right (by linarith : -u ≤ u)] at v
    exact abs_lt.mpr v

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
