import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibrePositiveModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibrePositiveLocalization

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative DiskCoordinates
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Localization
open MeasureTheory Topology Metric
abbrev Plane (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}
lemma regular_value (f : Plane n → Plane n) (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ ball (0 : Plane n) ε, ∀ K : Set (Plane n), IsCompact K →
      (K ∩ f ⁻¹' {y}).Finite := by
  let S := {x | (fderiv ℝ f x).det = 0}
  have h : volume (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ f) (fun x _ => ((hf.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => hx)
  have hn : ¬ ball (0 : Plane n) ε ⊆ f '' S := by
    intro hs
    exact (ne_of_gt (measure_ball_pos volume (0 : Plane n) hε))
      (measure_mono_null hs h)
  obtain ⟨y,hy,ho⟩ := Set.not_subset.mp hn
  refine ⟨y,hy,fun K hK => (hK.inter_right (isClosed_singleton.preimage hf.continuous)).finite ?_⟩
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro x ⟨hx,hxy⟩
  change f x = y at hxy
  have hd : (fderiv ℝ f x).det ≠ 0 := fun he => ho ⟨x,he,hxy⟩
  let e := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hd
  have hd' : HasStrictFDerivAt f (e : Plane n →L[ℝ] Plane n) x :=
    hf.contDiffAt.hasStrictFDerivAt one_ne_zero
  let a := hd'.toOpenPartialHomeomorph f
  have ha : x ∈ a.source := hd'.mem_toOpenPartialHomeomorph_source
  refine ⟨a.source,a.open_source,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨ha,hx,hxy⟩)⟩
  rintro z ⟨hz,_,hzy⟩
  exact a.injOn hz ha ((show f z = y from hzy).trans hxy.symm)

lemma finite_zero {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (e : C(K,Plane n)) (he : Function.Injective e) (f : C(K,Plane n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(K,Plane n), (∀ x, dist (g x) (f x) < ε) ∧ {x | g x = 0}.Finite := by
  let : TietzeExtension.{0,0} (Plane n) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  obtain ⟨F,hF⟩ := f.exists_extension (e.continuous.isClosedEmbedding he)
  obtain ⟨G,hG,ha,_⟩ := F.continuous.exists_contDiff_approx 1 continuous_const
    (fun _ => half_pos hε)
  obtain ⟨y,hy,hK⟩ := regular_value G hG (half_pos hε)
  let g : C(K,Plane n) := ⟨fun x => G (e x) - y,(hG.continuous.comp e.continuous).sub continuous_const⟩
  refine ⟨g,?_,?_⟩
  · intro x
    have hx : F (e x) = f x := DFunLike.congr_fun hF x
    have he' := ha (e x)
    rw [hx] at he'
    have hy' : ‖y‖ < ε/2 := by simpa [mem_ball] using hy
    refine (dist_triangle _ (G (e x)) _).trans_lt ?_
    change dist (G (e x)-y) (G (e x)) + _ < _
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith
  · apply Set.Finite.of_finite_image (f := e) _ he.injOn
    refine (hK (Set.range e) (isCompact_range e.continuous)).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,sub_eq_zero.mp hx⟩

lemma rim_finite_zero {K : Set (rim.{u} (n+1))} (hK : IsCompact K)
    {b : rim.{u} (n+1)} (hb : b ∉ K) (f : C(K,Plane n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(K,Plane n), (∀ x, dist (g x) (f x) < ε) ∧ {x | g x = 0}.Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Fact (Module.finrank ℝ (Plane (n+1)) = n+1) := ⟨by simp [Plane]⟩
  let a : rim.{u} (n+1) ≃ₜ sphere (0 : Plane (n+1)) 1 :=
    ((rimChart (n+1)).trans
      (P202.Homology.CellularDegrees.ConnectingBridge.referenceBoundarySphereHomeomorph n)).trans
        Homeomorph.ulift
  let s := stereographic' n (a b)
  have hs (x : K) : a x.val ∈ s.source := by
    rw [show s.source = _ from stereographic'_source (n := n) (a b)]
    exact fun h => hb ((a.injective (show a x.val = a b from h)) ▸ x.property)
  let e : C(K,Plane n) := ⟨fun x => s (a x.val),s.continuousOn.comp_continuous
    (a.continuous.comp continuous_subtype_val) hs⟩
  exact finite_zero e (fun x y h => Subtype.ext (a.injective (s.injOn (hs x) (hs y) h))) f hε


/-- Once the zeros have been isolated, an entire small closed ball has preimage
inside any chosen neighborhood of them. -/
lemma shrink {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (g : C(K,Plane n)) {V : Set K} (hV : IsOpen V) (hz : ∀ x, g x = 0 → x ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖g x‖ ≤ δ → x ∈ V := by
  have h : (0 : Plane n) ∈ (g '' Vᶜ)ᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (hz x he)
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp
    (((hV.isClosed_compl.isCompact.image g.continuous).isClosed.isOpen_compl).mem_nhds h)
  refine ⟨δ/2,half_pos hd,fun x hx => ?_⟩
  by_contra ho
  have hball : g x ∈ ball 0 δ := by
    rw [mem_ball,dist_zero_right]
    exact hx.trans_lt (half_lt_self hd)
  exact hs hball ⟨x,ho,rfl⟩

end Localization

namespace Localization
open Topology Metric DiskModel FaceBoundary
variable {n : ℕ}

def clip (v : Plane n) : disk.{u} n :=
  ULift.up ⟨(max 1 ‖v‖)⁻¹ • v,by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_max_right _ _⟩

lemma clip_cont : Continuous (@clip.{u} n) := by
  apply continuous_uliftUp.comp
  apply Continuous.subtype_mk
  exact ((continuous_const.max continuous_id.norm).inv₀ (fun x => by
    change max (1 : ℝ) ‖x‖ ≠ 0
    positivity)).smul continuous_id

lemma clip_id (v : Plane n) (h : ‖v‖ ≤ 1) : vec (clip.{u} v) = v := by
  change (max 1 ‖v‖)⁻¹ • v = v
  rw [max_eq_left h,inv_one,one_smul]

lemma clip_edge (v : Plane n) (h : 1 ≤ ‖v‖) : clip.{u} v ∈ rim n := by
  rw [rim_iff]
  change ‖(max 1 ‖v‖)⁻¹ • v‖ = 1
  rw [max_eq_right h,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (by linarith)]

variable {H : Type u} [TopologicalSpace H] [CompactSpace H] [T2Space H]

lemma bounded_extension {K : Set H} (hk : IsClosed K) (e : C(K,Plane n))
    (r : ℝ) (hr : 0 < r) (he : ∀ x, ‖e x‖ ≤ r) :
    ∃ E : C(H,Plane n), (∀ x : K, E x.val = e x) ∧ ∀ x, ‖E x‖ ≤ r := by
  let : TietzeExtension.{u,0} (Plane n) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  obtain ⟨g,hg⟩ := e.exists_extension hk.isClosedEmbedding_subtypeVal
  let E : C(H,Plane n) := ⟨fun x => r • vec (clip.{u} (r⁻¹ • g x)),
    (continuous_const (y := r)).smul ((continuous_uliftDown.comp
      (clip_cont.{u}.comp ((continuous_const (y := r⁻¹)).smul g.continuous))).subtype_val)⟩
  refine ⟨E,fun x => ?_,fun x => ?_⟩
  · have eq : g x.val = e x := DFunLike.congr_fun hg x
    change r • vec (clip.{u} (r⁻¹ • g x.val)) = _
    rw [eq,clip_id,smul_inv_smul₀ hr.ne']
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact he x
  · change ‖r • vec (clip.{u} (r⁻¹ • g x))‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (small _)

lemma perturb (d : C(H,Plane n)) (e : C(H,rim.{u} (n+1)))
    (hi : Set.InjOn e {x | ‖d x‖ < 1}) (b : rim.{u} (n+1))
    (c : Plane n) (hc : ‖c‖ < 1/4) (hb : ∀ x, d x = c → e x ≠ b) :
    ∃ f : C(H,Plane n), (∀ x, ‖f x - d x‖ ≤ 1/2) ∧ {x | f x = 0}.Finite := by
  let V := {x | ‖d x‖ < 1} ∩ (e ⁻¹' {b})ᶜ
  have hv : IsOpen V := (isOpen_lt d.continuous.norm continuous_const).inter
    (isClosed_singleton.preimage e.continuous).isOpen_compl
  let a : C(H,Plane n) := d - .const _ c
  obtain ⟨δ,hδ,hs⟩ := shrink a hv (by
    intro x hx
    have h : d x = c := sub_eq_zero.mp hx
    exact ⟨show ‖d x‖ < 1 by rw [h]; linarith,hb x h⟩)
  let r := min δ (1/4)
  have hr : 0 < r := by unfold r; positivity
  let K := {x | ‖a x‖ ≤ r}
  have hk : IsClosed K := isClosed_le a.continuous.norm continuous_const
  have kv (x : K) : x.val ∈ V := hs _ (le_trans x.property (min_le_left _ _))
  let E : C(K,rim.{u} (n+1)) := e.restrict K
  have inj : Function.Injective E := fun x y h => Subtype.ext (hi (kv x).1 (kv y).1 h)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  let J := Set.range E
  have hj : IsCompact J := isCompact_range E.continuous
  let R : K ≃ₜ J := (E.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph
  have bj : b ∉ J := by
    rintro ⟨x,rfl⟩
    exact (kv x).2 rfl
  obtain ⟨g,hg,hz⟩ := rim_finite_zero hj bj ((a.restrict K).comp ⟨R.symm,R.symm.continuous⟩) hr
  let w : C(K,Plane n) := g.comp ⟨R,R.continuous⟩ - a.restrict K
  obtain ⟨W,hW,hw⟩ := bounded_extension hk w r hr (by
    intro x
    have h := hg (R x)
    simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      Homeomorph.symm_apply_apply,dist_eq_norm] at h
    exact h.le)
  refine ⟨a + W,fun x => ?_,?_⟩
  · change ‖d x - c + W x - d x‖ ≤ _
    rw [show d x - c + W x - d x = W x - c by abel]
    exact (norm_sub_le _ _).trans (by linarith [hw x,show r ≤ 1/4 from min_le_right _ _])
  · apply (hz.image (fun y => (R.symm y).val)).subset
    intro x hx
    change a x + W x = 0 at hx
    have h : x ∈ K := by
      change ‖a x‖ ≤ r
      rw [eq_neg_of_add_eq_zero_left hx,norm_neg]
      exact hw x
    let y : K := ⟨x,h⟩
    refine ⟨R y,?_,congrArg Subtype.val (R.symm_apply_apply y)⟩
    have hy : W x = g (R y) - a x := hW y
    rw [hy,add_sub_cancel] at hx
    exact hx

lemma deform (d : C(H,disk.{u} n)) (f : C(H,Plane n))
    (hf : ∀ x, ‖f x - vec (d x)‖ ≤ 1/2) {δ : ℝ} (hd : 0 < δ) :
    ∃ D : C(I × H,disk.{u} n), (∀ x, D (0,x) = d x) ∧
      (∀ t x, d x ∈ rim n → D (t,x) ∈ rim n) ∧
      ∀ x, δ ≤ ‖f x‖ → D (1,x) ∈ rim n := by
  let a : C(H,Plane n) := ⟨fun x => vec (d x),
    (continuous_uliftDown.comp d.continuous).subtype_val⟩
  let v (t : I) (x : H) := a x + (t:ℝ) • (f x - a x)
  let r (t : I) := 1 + (t:ℝ) * (2 + δ⁻¹)
  let D : C(I × H,disk.{u} n) := ⟨fun w => clip (r w.1 • v w.1 w.2),
    clip_cont.comp (((continuous_const.add (continuous_fst.subtype_val.mul continuous_const))).smul ((a.continuous.comp continuous_snd).add (continuous_fst.subtype_val.smul ((f.continuous.comp continuous_snd).sub (a.continuous.comp continuous_snd)))))⟩
  refine ⟨D,fun x => vec_inj ?_,fun t x hx => clip_edge _ ?_,fun x hx => clip_edge _ ?_⟩
  · change vec (clip.{u} (r 0 • v 0 x)) = _
    simp only [r,v,show ((0 : I) : ℝ) = 0 from rfl,zero_mul,add_zero,zero_smul,one_smul]
    exact clip_id _ (small (d x))
  · have h : ‖a x‖ = 1 := (rim_iff n _).mp hx
    have ht := t.2.1
    have ht' := t.2.2
    have hl : 1 - (t:ℝ)/2 ≤ ‖v t x‖ := by
      have ha := norm_sub_le (v t x) ((t:ℝ) • (f x - a x))
      rw [show v t x - (t:ℝ) • (f x - a x) = a x from add_sub_cancel_right _ _,
        h,norm_smul,Real.norm_of_nonneg ht] at ha
      linarith [mul_le_mul_of_nonneg_left (show ‖f x - a x‖ ≤ 1/2 from hf x) ht]
    have hr : 1 + 2*(t:ℝ) ≤ r t := by unfold r; nlinarith [inv_pos.mpr hd]
    rw [norm_smul,Real.norm_of_nonneg (by unfold r; positivity)]
    exact le_trans (by nlinarith : 1 ≤ (1 + 2*(t:ℝ)) * (1 - (t:ℝ)/2))
      (mul_le_mul hr hl (by linarith) (by linarith))
  · have he : v 1 x = f x := by unfold v; rw [show ((1 : I) : ℝ) = 1 from rfl,one_smul]; abel
    rw [he,norm_smul,Real.norm_of_nonneg (by unfold r; change 0 ≤ 1 + (1:ℝ) * (2 + δ⁻¹); positivity)]
    have hr : δ⁻¹ ≤ r 1 := by unfold r; rw [show ((1 : I) : ℝ) = 1 from rfl]; linarith
    exact (inv_mul_cancel₀ hd.ne').symm.le.trans (mul_le_mul hr hx hd.le (le_trans (inv_pos.mpr hd).le hr))

variable {X : TopCat.{u}} [CWStructure X] (i : CellAt X n) (j : CellAt X (n+1))

instance compactHit : CompactSpace (Hit n i j) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq ((chart n i).continuous.comp continuous_fst)
    ((chart (n+1) j).continuous.comp continuous_snd.subtype_val)).isCompact

def lower : C(Hit n i j,disk.{u} n) := ⟨fun h => h.val.1,continuous_subtype_val.fst⟩
def upper : C(Hit n i j,rim.{u} (n+1)) := ⟨fun h => h.val.2,continuous_subtype_val.snd⟩

lemma uniqueInterior : Set.InjOn (upper i j) {x | ‖vec (lower i j x)‖ < 1} := by
  intro x hx y hy h
  let a : OpenDisk n := ⟨vec x.val.1,mem_ball_zero_iff.mpr hx⟩
  let b : OpenDisk n := ⟨vec y.val.1,mem_ball_zero_iff.mpr hy⟩
  have eq : interiorMap X n i.val a = interiorMap X n i.val b :=
    x.property.trans ((congrArg (fun z : rim.{u} (n+1) => chart (n+1) j z.val) h).trans
      y.property.symm)
  exact Subtype.ext (Prod.ext (vec_inj (congrArg (fun z : OpenDisk n => z.val)
    ((CWStructure.interior_embedding n i.val).injective eq))) h)

lemma hitPerturb (hn : 0 < n) :
    ∃ f : C(Hit n i j,Plane n), (∀ x, ‖f x - vec (lower i j x)‖ ≤ 1/2) ∧
      {x | f x = 0}.Finite := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨v,hv⟩ := exists_norm_eq (Plane (n+1)) (show (0:ℝ) ≤ 1 by norm_num)
  let b : rim.{u} (n+1) := ⟨clip v,clip_edge v hv.ge⟩
  let d : C(Hit n i j,Plane n) := ⟨fun x => vec (lower i j x),
    (continuous_uliftDown.comp (lower i j).continuous).subtype_val⟩
  by_cases h : ∀ x, d x = 0 → upper i j x ≠ b
  · exact perturb d (upper i j) (uniqueInterior i j) b 0 (by norm_num) h
  push Not at h
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨c,hc⟩ := exists_norm_eq (Plane n) (show (0:ℝ) ≤ 1/8 by norm_num)
  refine perturb d (upper i j) (uniqueInterior i j) b c (by linarith) ?_
  intro y hy ey
  have eq : x = y := uniqueInterior i j
    (show ‖d x‖ < 1 by rw [hx,norm_zero]; norm_num)
    (show ‖d y‖ < 1 by rw [hy]; linarith) (ex.trans ey.symm)
  rw [← hy,← eq,hx,norm_zero] at hc
  norm_num at hc

section StableTracks
open FibreStableCone Filter
open FibreSectionModel.Layer (trJoin)
variable {Y : TopCat.{u}} {A B : Sectioned Y}

def later (x : Rep A B ∅) (m : ℕ) (h : x.1 ≤ m) :
    Maps (stage A m) (stage B m) :=
  Nat.leRecOn (C := fun k => Maps (stage A k) (stage B k)) h (fun {_} f => up f) x.2

lemma later_self (x : Rep A B ∅) : later x x.1 le_rfl = x.2 :=
  Nat.leRecOn_self _

lemma later_next (x : Rep A B ∅) (m : ℕ) (h : x.1 ≤ m) :
    later x (m+1) (Nat.le_succ_of_le h) = up (later x m h) :=
  Nat.leRecOn_succ h _

lemma stationary (f : Maps A B) : Track f f :=
  ⟨f.map.comp ContinuousMap.snd,fun _ => rfl,fun _ => rfl,fun _ => f.over,
    fun _ => f.based,fun _ => f.vanishes⟩

def Agree (x y : Rep A B ∅) : Prop :=
  ∀ᶠ m in atTop, ∀ (h : x.1 ≤ m) (k : y.1 ≤ m), Track (later x m h) (later y m k)

lemma agree_of_track (x y : Rep A B ∅) (m : ℕ) (h : x.1 ≤ m) (k : y.1 ≤ m)
    (t : Track (later x m h) (later y m k)) : Agree x y := by
  refine eventually_atTop.2 ⟨m,fun l hl => ?_⟩
  induction l, hl using Nat.le_induction with
  | base => exact fun _ _ => t
  | succ l hl ih =>
    intro a b
    rw [later_next x l (h.trans hl),later_next y l (k.trans hl)]
    exact track_up (ih _ _) (up_lat _) (up_lat _)

lemma agree_of_eq {x y : Rep A B ∅}
    (h : Quot.mk (Move A B ∅) x = Quot.mk _ y) : Agree x y := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | refl x => exact Eventually.of_forall fun _ _ _ => stationary _
  | symm x y _ ih => exact Filter.Eventually.mono ih fun _ t a b => Vanishing.backwards (t b a)
  | trans x y z _ _ ih jh =>
    unfold Agree at *
    filter_upwards [ih,jh,eventually_ge_atTop y.1] with m t s hy a b
    exact trJoin (t a hy) (s hy b)
  | rel x y hxy =>
    cases hxy with
    | @track m f g t =>
      apply agree_of_track _ _ m le_rfl le_rfl
      rw [later_self,later_self]
      exact t
    | @raise m f g r =>
      apply agree_of_track _ _ (m+1) (Nat.le_succ m) le_rfl
      rw [later_next _ m le_rfl,later_self,later_self]
      have e : g = up f := extLat fun s z => (r s z).trans (up_lat _ s z).symm
      subst g
      exact stationary _

lemma later_class (x : Rep A B ∅) (m : ℕ) (h : x.1 ≤ m) :
    cls (D := A) (E := B) m (later x m h) = Quot.mk (Move A B ∅) x := by
  induction m, h using Nat.le_induction with
  | base => rw [later_self]; rfl
  | succ m h ih =>
    rw [later_next x m h]
    exact (Quot.sound (Move.raise (n := m) (up_lat _))).symm.trans ih

end StableTracks

section Interior
open P202Specs.CellularDegrees P202Specs.CellularChains
open P202Specs.GoodPairQuotient CubeDegree

def radiusQ (n : ℕ) : C(Q.{u} n,ℝ) :=
  ⟨Quotient.lift (fun x : disk.{u} n => ‖vec x‖) (by
    intro x y h
    rcases h with rfl|⟨hx,hy⟩
    · rfl
    · exact Eq.trans (show ‖vec x‖ = 1 from hx) (Eq.symm hy)),
    continuous_quot_lift _ continuous_uliftDown.subtype_val.norm⟩

variable (c : skeletalPair X n ⟶ quotientPair (DP n))
    (base : (DP.{u} n).sub) (hc : SelectedCellCollapse X n i.val base c)

def region : Set (rim.{u} (n+1)) := {x | chart (n+1) j x.val ∈ openCell X n i.val}

def liftHit (x : region i j) : Hit n i j :=
  ⟨(ULift.up (interiorInclusion n ((cellHomeomorph (X := X) n i.val).symm
    ⟨chart (n+1) j x.val.val,x.property⟩)),x.val),
    congrArg Subtype.val ((cellHomeomorph (X := X) n i.val).apply_symm_apply _)⟩

lemma liftHit_cont : Continuous (liftHit i j) := by
  have h : Continuous (fun x : region i j =>
      (cellHomeomorph (X := X) n i.val).symm ⟨chart (n+1) j x.val.val,x.property⟩) :=
    (cellHomeomorph (X := X) n i.val).symm.continuous.comp
      (((chart (n+1) j).continuous.comp continuous_subtype_val.subtype_val).subtype_mk _)
  exact ((continuous_uliftUp.comp (h.subtype_val.subtype_mk _)).prodMk
    continuous_subtype_val).subtype_mk _

lemma liftHit_small (x : region i j) : ‖vec (lower i j (liftHit i j x))‖ < 1 :=
  mem_ball_zero_iff.mp ((cellHomeomorph (X := X) n i.val).symm
    ⟨chart (n+1) j x.val.val,x.property⟩).property

include hc in
lemma region_open : IsOpen (region i j) := by
  let r := (radiusQ n).comp (attachingCollapse c j)
  have h : region i j = {x | r x < 1} := by
    ext x
    constructor
    · intro hx
      let y := liftHit i j ⟨x,hx⟩
      have he := attachingCollapse_on c j i base hc x i y.val.1 y.property.symm
      rw [ite_eq_left rfl] at he
      change radiusQ n (attachingCollapse c j x) < 1
      rw [he]
      exact liftHit_small i j ⟨x,hx⟩
    · intro hx
      by_contra ho
      change radiusQ n (attachingCollapse c j x) < 1 at hx
      rw [attachingCollapse_off c j i base hc x ho] at hx
      exact (lt_irrefl (1:ℝ)) ((show radiusQ n (quotientProjection (DP n) base.val) = 1
        from base.property) ▸ hx)
  rw [h]
  exact isOpen_lt r.continuous continuous_const

end Interior

lemma contractRim {S : Set (rim.{u} (n+1))} (hs : IsOpen S) {x : rim.{u} (n+1)} (hx : x ∈ S) :
    ∃ U : Set (rim.{u} (n+1)), x ∈ U ∧ IsOpen U ∧ ∃ K : C(I × U,S),
      (∀ y, (K (0,y)).val = y.val) ∧ ∀ y, (K (1,y)).val = x := by
  have : Fact (Module.finrank ℝ (Plane (n+1)) = n+1) := ⟨by simp [Plane]⟩
  let a : rim.{u} (n+1) ≃ₜ sphere (0 : Plane (n+1)) 1 :=
    ((rimChart (n+1)).trans
      (P202.Homology.CellularDegrees.ConnectingBridge.referenceBoundarySphereHomeomorph n)).trans
        Homeomorph.ulift
  let e := chartAt (Plane n) (a x)
  have h : a x ∈ e.source := mem_chart_source _ _
  have ho := e.isOpen_inter_preimage_symm (hs.preimage a.symm.continuous)
  have hm : e (a x) ∈ e.target ∩ e.symm ⁻¹' (a.symm ⁻¹' S) :=
    ⟨e.map_source h,by simpa only [Set.mem_preimage,e.left_inv h,a.symm_apply_apply] using hx⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ho _ hm
  let U := a ⁻¹' (e.source ∩ e ⁻¹' ball (e (a x)) r)
  refine ⟨U,⟨h,mem_ball_self hr⟩,(e.isOpen_inter_preimage isOpen_ball).preimage a.continuous,?_⟩
  let F : C(U,Plane n) := ⟨fun y => e (a y.val),e.continuousOn.comp_continuous
    (a.continuous.comp continuous_subtype_val) (fun y => y.property.1)⟩
  let g : C(I × U,Plane n) := ⟨fun p => (1-(p.1:ℝ)) • F p.2 + (p.1:ℝ) • e (a x),
    ((continuous_const.sub continuous_fst.subtype_val).smul (F.continuous.comp continuous_snd)).add
      (continuous_fst.subtype_val.smul continuous_const)⟩
  have hg (p : I × U) : g p ∈ ball (e (a x)) r :=
    convex_ball _ _ (show F p.2 ∈ ball (e (a x)) r from p.2.property.2)
      (mem_ball_self hr) (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)
  refine ⟨⟨fun p => ⟨a.symm (e.symm (g p)),(sub (hg p)).2⟩,
    (a.symm.continuous.comp (e.symm.continuousOn.comp_continuous g.continuous
      (fun p => (sub (hg p)).1))).subtype_mk _⟩,fun y => ?_,fun y => ?_⟩
  · change a.symm (e.symm ((1-(0:ℝ)) • e (a y.val) + (0:ℝ) • e (a x))) = _
    rw [sub_zero,one_smul,zero_smul,add_zero,e.left_inv y.property.1,a.symm_apply_apply]
  · change a.symm (e.symm ((1-(1:ℝ)) • F y + (1:ℝ) • e (a x))) = _
    rw [sub_self,zero_smul,one_smul,zero_add,e.left_inv h,a.symm_apply_apply]

def Contracts (U : Set H) (x : H) : Prop :=
  ∃ K : C(I × U,H), (∀ y, K (0,y) = y.val) ∧ ∀ y, K (1,y) = x

lemma contractHit (ho : IsOpen (region i j)) (x : Hit n i j) (hx : ‖vec (lower i j x)‖ < 1) :
    ∃ V : Set (Hit n i j), x ∈ V ∧ IsOpen V ∧ Contracts V x := by
  let S := {y | ‖vec (lower i j y)‖ < 1}
  have hs : IsOpen S := isOpen_lt
    (continuous_uliftDown.comp (lower i j).continuous).subtype_val.norm continuous_const
  have hm : upper i j x ∈ region i j :=
    ⟨⟨vec x.val.1,mem_ball_zero_iff.mpr hx⟩,x.property⟩
  obtain ⟨U,hu,hou,K,h₀,h₁⟩ := contractRim ho hm
  let V := S ∩ upper i j ⁻¹' U
  let p : C(V,U) := ⟨fun y => ⟨upper i j y.val,y.property.2⟩,
    ((upper i j).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let L : C(I × V,Hit n i j) := ⟨fun w => liftHit i j (K (w.1,p w.2)),
    (liftHit_cont i j).comp (K.continuous.comp
      (continuous_fst.prodMk (p.continuous.comp continuous_snd)))⟩
  exact ⟨V,⟨hx,hu⟩,hs.inter (hou.preimage (upper i j).continuous),L,
    fun y => uniqueInterior i j (liftHit_small i j (K (0,p y))) y.property.1 (h₀ (p y)),
    fun y => uniqueInterior i j (liftHit_small i j (K (1,p y))) hx (h₁ (p y))⟩

lemma Contracts.restrict {V U : Set H} {x : H} (h : Contracts V x) (hu : U ⊆ V) :
    Contracts U x := by
  obtain ⟨K,h₀,h₁⟩ := h
  exact ⟨⟨fun w => K (w.1,Set.inclusion hu w.2),K.continuous.comp
    (continuous_fst.prodMk ((continuous_inclusion hu).comp continuous_snd))⟩,
    fun _ => h₀ _,fun _ => h₁ _⟩

theorem localize (hn : 0 < n) (ho : IsOpen (region i j)) :
    ∃ (Z : Set (Hit n i j)) (U : Hit n i j → Set (Hit n i j))
      (D : C(I × Hit n i j,disk.{u} n)),
      Z.Finite ∧ Z.PairwiseDisjoint U ∧ (∀ x ∈ Z, x ∈ U x ∧ IsOpen (U x) ∧ Contracts (U x) x) ∧
      (∀ x, D (0,x) = lower i j x) ∧
      (∀ t x, lower i j x ∈ rim n → D (t,x) ∈ rim n) ∧
      ∀ x, x ∉ ⋃ z ∈ Z, U z → ∀ᶠ y in 𝓝 x, D (1,y) ∈ rim n := by
  obtain ⟨f,hf,hz⟩ := hitPerturb i j hn
  let Z := {x | f x = 0}
  have h (x) (hx : x ∈ Z) : ∃ V : Set (Hit n i j), x ∈ V ∧ IsOpen V ∧ Contracts V x := by
    apply contractHit i j ho
    have a := hf x
    rw [show f x = 0 from hx,zero_sub,norm_neg] at a
    linarith
  choose! V hv hv' hv'' using h
  obtain ⟨W,hw,dis⟩ := hz.t2_separation
  let U := fun z => V z ∩ W z
  have ou (x) (hx : x ∈ Z) : IsOpen (U x) := (hv' x hx).inter (hw x).2
  have mem (x) (hx : x ∈ Z) : x ∈ U x := ⟨hv x hx,(hw x).1⟩
  obtain ⟨δ,hd,small⟩ := shrink f (isOpen_biUnion ou)
    (fun x hx => Set.mem_biUnion hx (mem x hx))
  obtain ⟨D,d₀,dr,d₁⟩ := deform (lower i j) f hf hd
  refine ⟨Z,U,D,hz,?_,fun x hx => ⟨mem x hx,ou x hx,
    (hv'' x hx).restrict Set.inter_subset_left⟩,d₀,dr,fun x hx =>
      (isOpen_lt continuous_const f.continuous.norm).eventually_mem (show δ < ‖f x‖ from lt_of_not_ge fun he => hx (small x he)) |>.mono fun y hy => d₁ y (le_of_lt hy)⟩
  exact fun x hx y hy ne => (dis hx hy ne).mono Set.inter_subset_right Set.inter_subset_right

open FibreSectionModel.Layer (word_axis lat_ind obj_ind)
open FibreStableCone (axis lat0 lat1 up_lat)
section Families
variable {Y : TopCat.{u}} {A : Sectioned Y} {B : DiskModel.Pointed.{u}}
  {Z : Type u} [TopologicalSpace Z] [LocallyCompactSpace Z]

structure Family (Z : Type u) [TopologicalSpace Z] {Y : TopCat.{u}} (A : Sectioned Y)
    (B : DiskModel.Pointed.{u}) where
  eval : C(Z × A.total,B.total)
  axis : ∀ z y, eval (z,A.sec y) = base B

def Family.up (f : Family Z A B) : Family Z A.suspend B.suspend := by
  let g : C(Z × (Y ⊕ I × A.total),B.suspend.total) :=
    ⟨fun w => w.2.elim (fun _ => base B.suspend)
      (fun v => B.latitude (v.1,f.eval (w.1,v.2))),
      ((continuous_sumElim.2 ⟨continuous_const,B.latitude.continuous.comp
        (continuous_snd.fst.prodMk (f.eval.continuous.comp
          (continuous_fst.prodMk continuous_snd.snd)))⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|z⟩ <;> rfl)⟩
  let k := (g.comp (⟨Prod.swap,continuous_swap⟩ : C((Y ⊕ I × A.total) × Z,Z × _))).curry
  let v : C(A.suspend.total,C(Z,B.suspend.total)) := ⟨Quot.lift k (by
    intro _ _ h
    apply ContinuousMap.ext
    intro z
    cases h with
    | left a => exact lat0 (f.eval (z,a))
    | right a => exact lat1 (f.eval (z,a))
    | axis t y => exact (congrArg (fun b => B.latitude (t,b)) (f.axis z y)).trans (FibreStableCone.axis B t _) ),continuous_quot_lift _ k.continuous⟩
  exact ⟨v.uncurry.comp ⟨Prod.swap,continuous_swap⟩,fun _ _ => rfl⟩

def Family.iter (f : Family Z A B) : ∀ m, Family Z (stage A m) (stage B m)
  | 0 => f
  | m+1 => (f.iter m).up

lemma Family.word (f : Family Z A B) (m : ℕ) (z : Z) (w : Word m) (y : A.total) :
    (f.iter m).eval (z,atWord A m w y) = atWord B m w (f.eval (z,y)) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun b => (stage B m).latitude (w.1,b)) (ih w.2)

lemma later_cont {D : DiskModel.Pointed.{u}} (m : ℕ)
    (a : Z → Maps (stage D m) (stage B m))
    (ha : Continuous (fun w : Z × (stage D m).total => (a w.1).map w.2))
    (l : ℕ) (h : m ≤ l) :
    Continuous (fun w : Z × (stage D l).total =>
      (later (A := D) (B := B) ⟨m,a w.1⟩ l h).map w.2) := by
  induction l,h using Nat.le_induction with
  | base =>
    simp only [later,Nat.leRecOn_self]
    exact ha
  | succ l h ih =>
    let f : Family Z (stage D l) (stage B l) :=
      ⟨⟨_,ih⟩,fun z y => (later (A := D) (B := B) ⟨m,a z⟩ l h).based y⟩
    apply f.up.eval.continuous.congr
    rintro ⟨z,y⟩
    rw [later_next _ l h]
    revert y
    exact lat_ind _ (fun x => (f.up.axis z x).trans ((FibreStableCone.up _).based x).symm)
      (fun t y => (up_lat _ t y).symm)

open CubeDegree
variable {S : Sectioned (disk.{u} (n+1))} {D : DiskModel.Pointed.{u}}

def argument (C : Charts.{u}) (s : C(S.total,D.total)) (hs : ∀ x, s (S.sec x) = base D) :
    Family (disk.{u} n) (obj S (rim (n+1))) (stage D (n+1)) := by
  let L := stage D n
  let g : C(I × part S (rim (n+1)), C(disk.{u} n,L.suspend.total)) :=
    ContinuousMap.curry ⟨fun w => L.latitude (w.1.1,(smash D n).pair
      (diskBox C n w.2,s w.1.2.val)),L.latitude.continuous.comp
        (continuous_fst.fst.prodMk ((smash D n).pair.continuous.comp
          (((diskBox C n).continuous.comp continuous_snd).prodMk
            (s.continuous.comp continuous_fst.snd.subtype_val))))⟩
  let b := ContinuousMap.const S.total (ContinuousMap.const (disk.{u} n) (base L.suspend))
  let v : C((obj S (rim (n+1))).total,C(disk.{u} n,L.suspend.total)) :=
    ⟨Quot.lift (Sum.elim b g) (by
      intro _ _ h
      apply ContinuousMap.ext
      intro x
      cases h with
      | bottom z => exact lat0 ((smash D n).pair (diskBox C n x,s z.val))
      | top z => exact lat1 ((smash D n).pair (diskBox C n x,s z.val))
      | axis t y =>
        change L.latitude (t,(smash D n).pair (diskBox C n x,s (S.sec y.val))) = base L.suspend
        rw [hs,(smash D n).right]
        exact axis L t _),continuous_quot_lift _ (b.continuous.sumElim g.continuous)⟩
  exact ⟨v.uncurry.comp ⟨Prod.swap,continuous_swap⟩,fun _ _ => rfl⟩

end Families

section Labels
variable {D E : DiskModel.Pointed.{u}} {A : Type u} [TopologicalSpace A]

omit [CompactSpace H] [T2Space H] in
lemma freeze (a : H → Maps D E)
    (ha : Continuous (fun w : H × D.total => (a w.1).map w.2))
    (b : Maps D E) {x : H} {U : Set H} (hc : Contracts U x) (ht : Track (a x) b) :
    ∃ K : C(I × U × D.total,E.total), (∀ y v, K (0,y,v) = (a y.val).map v) ∧
      (∀ y v, K (1,y,v) = b.map v) ∧ ∀ t y, K (t,y,base D) = base E := by
  obtain ⟨c,c₀,c₁⟩ := hc
  obtain ⟨T,t₀,t₁,_,ts,_⟩ := ht
  let f : C(U × D.total,E.total) := ⟨fun w => (a w.1.val).map w.2,
    ha.comp (continuous_fst.subtype_val.prodMk continuous_snd)⟩
  let g := (a x).map.comp (ContinuousMap.snd : C(U × D.total,D.total))
  let h := b.map.comp (ContinuousMap.snd : C(U × D.total,D.total))
  let S : Set (U × D.total) := {w | w.2 = base D}
  let L : f.HomotopyRel g S :=
    { toFun := fun w => (a (c (w.1,w.2.1))).map w.2.2
      continuous_toFun := ha.comp ((c.continuous.comp
        (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
      map_zero_left := fun w => by rw [c₀]; rfl
      map_one_left := fun w => by rw [c₁]; rfl
      prop' := by
        rintro t ⟨y,v⟩ (hv : v = base D)
        subst v
        exact ((a (c (t,y))).based _).trans ((a y.val).based _).symm }
  let R : g.HomotopyRel h S :=
    { toFun := fun w => T (w.1,w.2.2)
      continuous_toFun := T.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
      map_zero_left := fun w => t₀ _
      map_one_left := fun w => t₁ _
      prop' := by
        rintro t ⟨y,v⟩ (hv : v = base D)
        subst v
        exact (ts t _).trans ((a x).based _).symm }
  let K := ContinuousMap.HomotopyRel.trans L R
  exact ⟨⟨K,K.continuous⟩,fun y v => K.apply_zero (y,v),fun y v => K.apply_one (y,v),
    fun t y => (ContinuousMap.HomotopyRel.eq_fst K t (x := (y,base D)) rfl).trans
      ((a y.val).based _)⟩

omit [CompactSpace H] [T2Space H] in
lemma paste (a : H → Maps D E)
    (ha : Continuous (fun w : H × D.total => (a w.1).map w.2))
    (b : Maps D E) (Z : Set H) (U : H → Set H)
    (dis : Z.PairwiseDisjoint U)
    (hu : ∀ x ∈ Z, x ∈ U x ∧ IsOpen (U x) ∧ Contracts (U x) x)
    (ht : ∀ x ∈ Z, Track (a x) b)
    (v : C(H × A,D.total))
    (hv : ∀ x, x ∉ ⋃ z ∈ Z, U z → ∀ᶠ y in 𝓝 x, ∀ w, v (y,w) = base D) :
    ∃ K : C(I × H × A,E.total), (∀ x w, K (0,x,w) = (a x).map (v (x,w))) ∧
      (∀ x w, K (1,x,w) = b.map (v (x,w))) ∧
      ∀ t x w, v (x,w) = base D → K (t,x,w) = base E := by
  choose L l₀ l₁ ls using fun z : Z => freeze a ha b (hu z z.property).2.2 (ht z z.property)
  let P (x : H) := ∃ z : Z, x ∈ U z
  let F (w : I × H × A) := if h : P w.2.1 then
    L h.choose (w.1,⟨w.2.1,h.choose_spec⟩,v w.2) else base E
  have onU (z : Z) (w : I × H × A) (hw : w.2.1 ∈ U z) :
      F w = L z (w.1,⟨w.2.1,hw⟩,v w.2) := by
    have h : P w.2.1 := ⟨z,hw⟩
    unfold F
    rw [dif_pos h]
    have eq : z = h.choose := Subtype.ext (by
      by_contra ne
      exact Set.disjoint_left.mp (dis z.property h.choose.property ne) hw h.choose_spec)
    subst z
    rfl
  have off (t : I) (x : H) (w : A) (h : v (x,w) = base D) : F (t,x,w) = base E := by
    by_cases p : P x
    · rw [onU p.choose _ p.choose_spec]
      exact (congrArg (fun d => L p.choose (t,⟨x,p.choose_spec⟩,d)) h).trans (ls _ _ _)
    · exact dif_neg p
  have out (x : H) (p : ¬ P x) := hv x (by
    intro h
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp h
    exact p ⟨⟨z,hz⟩,hx⟩)
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,x,w⟩
    by_cases p : P x
    · obtain ⟨z,hz⟩ := p
      let V : Set (I × H × A) := {w | w.2.1 ∈ U z}
      have ho : IsOpen V := (hu z z.property).2.1.preimage continuous_snd.fst
      apply ContinuousOn.continuousAt (s := V) _ (ho.mem_nhds hz)
      rw [continuousOn_iff_continuous_restrict]
      apply ((L z).continuous.comp (show Continuous (fun y : V =>
        (y.val.1,(⟨y.val.2.1,y.property⟩ : U z),v y.val.2)) from
          continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.fst.subtype_mk _
            |>.prodMk (v.continuous.comp continuous_subtype_val.snd)))).congr
      exact fun y => (onU z y.val y.property).symm
    · apply (continuousAt_const (y := base E)).congr
      filter_upwards [(continuous_snd.fst.continuousAt (x := (t,x,w))).eventually (out x p)]
        with y hy
      exact (off _ _ _ (hy y.2.2)).symm
  refine ⟨⟨F,cf⟩,fun x w => ?_,fun x w => ?_,off⟩
  · by_cases p : P x
    · exact (onU p.choose (0,x,w) p.choose_spec).trans (l₀ _ _ _)
    · have e := (out x p).self_of_nhds w
      exact (off 0 x w e).trans ((congrArg (a x).map e).trans ((a x).based _)).symm
  · by_cases p : P x
    · exact (onU p.choose (1,x,w) p.choose_spec).trans (l₁ _ _ _)
    · have e := (out x p).self_of_nhds w
      exact (off 1 x w e).trans ((congrArg b.map e).trans (b.based _)).symm

omit [CompactSpace H] [T2Space H] in
lemma replaceLabels (a : H → Maps D E)
    (ha : Continuous (fun w : H × D.total => (a w.1).map w.2))
    (b : Maps D E) (Z : Set H) (U : H → Set H)
    (dis : Z.PairwiseDisjoint U)
    (hu : ∀ x ∈ Z, x ∈ U x ∧ IsOpen (U x) ∧ Contracts (U x) x)
    (ht : ∀ x ∈ Z, Track (a x) b)
    (v : C(I × H × A,D.total))
    (hv : ∀ x, x ∉ ⋃ z ∈ Z, U z → ∀ᶠ y in 𝓝 x, ∀ w, v (1,y,w) = base D) :
    ∃ K : C(I × H × A,E.total), (∀ x w, K (0,x,w) = (a x).map (v (0,x,w))) ∧
      (∀ x w, K (1,x,w) = b.map (v (0,x,w))) ∧
      ∀ x w, (∀ t, v (t,x,w) = base D) → ∀ t, K (t,x,w) = base E := by
  let S : Set (H × A) := {w | ∀ t, v (t,w) = base D}
  let arg (t : I) := v.comp ((ContinuousMap.const (H × A) t).prodMk (.id _))
  obtain ⟨L,l₀,l₁,ls⟩ := paste a ha b Z U dis hu ht (arg 1) hv
  let f (t : I) : C(H × A,E.total) := ⟨fun w => (a w.1).map (v (t,w)),
    ha.comp (continuous_fst.prodMk (arg t).continuous)⟩
  let g (t : I) := b.map.comp (arg t)
  let p : (f 0).HomotopyRel (f 1) S :=
    { toFun := fun w => (a w.2.1).map (v w)
      continuous_toFun := ha.comp (continuous_snd.fst.prodMk v.continuous)
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun t w h => congrArg (a w.1).map ((h t).trans (h 0).symm) }
  let q : (f 1).HomotopyRel (g 1) S :=
    { toFun := L
      continuous_toFun := L.continuous
      map_zero_left := fun _ => l₀ _ _
      map_one_left := fun _ => l₁ _ _
      prop' := fun t w h => (ls t w.1 w.2 (h 1)).trans
        ((congrArg (a w.1).map (h 1)).trans ((a w.1).based _)).symm }
  let r : (g 0).HomotopyRel (g 1) S :=
    { toFun := fun w => b.map (v w)
      continuous_toFun := b.map.continuous.comp v.continuous
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun t w h => congrArg b.map ((h t).trans (h 0).symm) }
  let K := ContinuousMap.HomotopyRel.trans (ContinuousMap.HomotopyRel.trans p q)
    (ContinuousMap.HomotopyRel.symm r)
  exact ⟨⟨K,K.continuous⟩,fun x w => K.apply_zero (x,w),fun x w => K.apply_one (x,w),
    fun x w h t => (ContinuousMap.HomotopyRel.eq_fst K t (x := (x,w)) h).trans
      ((congrArg (a x).map (h 0)).trans ((a x).based _))⟩

end Labels

section Projection
variable {W R : Type u} [TopologicalSpace W] [TopologicalSpace R]

/-- The projection of the radial graph is a closed cover, including over the origin. -/
def radial (e : rim.{u} (n+1)) (x : disk.{u} (n+1)) :=
  vec x = ‖vec x‖ • vec e.val

lemma radial_surj (x : disk.{u} (n+1)) : ∃ e, radial e x := by
  by_cases h : vec x = 0
  · obtain ⟨v,hv⟩ := exists_norm_eq (Plane (n+1)) (show (0:ℝ) ≤ 1 by norm_num)
    refine ⟨⟨clip v,clip_edge v hv.ge⟩,?_⟩
    unfold radial
    rw [h,norm_zero,zero_smul]
  · let v := ‖vec x‖⁻¹ • vec x
    have hv : ‖v‖ = 1 := norm_smul_inv_norm h
    refine ⟨⟨clip v,clip_edge v hv.ge⟩,?_⟩
    change vec x = ‖vec x‖ • vec (clip.{u} v)
    rw [clip_id v hv.le]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm

lemma radial_closed (p : C(W,disk.{u} (n+1))) {T : Type u} [TopologicalSpace T]
    (e : C(T,rim.{u} (n+1))) :
    IsClosed {w : T × W | radial (e w.1) (p w.2)} := by
  have cp := (continuous_uliftDown.comp (p.continuous.comp
    (continuous_snd : Continuous (Prod.snd : T × W → W)))).subtype_val
  exact isClosed_eq cp (cp.norm.smul
    (continuous_uliftDown.comp (e.continuous.comp continuous_fst).subtype_val).subtype_val)

lemma descendHits (ho : IsOpen (region i j)) (p : C(W,disk.{u} (n+1)))
    (bd : ∀ h, lower i j h ∈ rim n → upper i j h ∉ region i j)
    (K : C(Hit n i j × W,R)) (b : R)
    (hz : ∀ h w, p w ∉ rim (n+1) → K (h,w) = b)
    (hr : ∀ h w, lower i j h ∈ rim n → K (h,w) = b) :
    ∃ F : C(W,R), (∀ w, p w ∉ rim (n+1) → F w = b) ∧
      (∀ e : rim.{u} (n+1), ∀ w, p w = e.val → e ∉ region i j → F w = b) ∧
      ∀ h w, p w = (upper i j h).val → ‖vec (lower i j h)‖ < 1 → F w = K (h,w) := by
  let P (w : W) := ∃ e : region i j, p w = e.val.val
  let F (w : W) := if hw : P w then K (liftHit i j hw.choose,w) else b
  have off (w : W) (hw : p w ∉ rim (n+1)) : F w = b :=
    dif_neg (fun h : P w => hw (by rw [h.choose_spec]; exact h.choose.val.property))
  have miss (e : rim.{u} (n+1)) (w : W) (he : p w = e.val) (hm : e ∉ region i j) : F w = b := by
    refine dif_neg (fun h => hm ?_)
    have eq : e = h.choose.val := Subtype.ext (he.symm.trans h.choose_spec)
    exact eq.symm ▸ h.choose.property
  have hit (h : Hit n i j) (w : W) (he : p w = (upper i j h).val)
      (hs : ‖vec (lower i j h)‖ < 1) : F w = K (h,w) := by
    have hm : upper i j h ∈ region i j :=
      ⟨⟨vec h.val.1,mem_ball_zero_iff.mpr hs⟩,h.property⟩
    have hw : P w := ⟨⟨_,hm⟩,he⟩
    unfold F
    rw [dif_pos hw,uniqueInterior i j (liftHit_small i j hw.choose) hs
      (Subtype.ext (hw.choose_spec.symm.trans he))]
  refine ⟨⟨F,continuous_iff_isClosed.mpr ?_⟩,off,miss,hit⟩
  intro s hs
  let A := {w : Hit n i j × W | radial (upper i j w.1) (p w.2)}
  let B := {w : rim.{u} (n+1) × W | radial w.1 (p w.2)}
  let C := {w : rim.{u} (n+1) × W | w.1 ∉ region i j ∧ b ∈ s}
  have cb : IsClosed C := (ho.isClosed_compl.preimage continuous_fst).inter
    (hs.preimage (continuous_const (y := b)))
  have eq (e : rim.{u} (n+1)) (w : W) (he : radial e (p w)) (hw : p w ∈ rim (n+1)) :
      p w = e.val := by
    unfold radial at he
    rw [show ‖vec (p w)‖ = 1 from (rim_iff _ _).mp hw,one_smul] at he
    exact vec_inj he
  have iden : F ⁻¹' s = Prod.snd '' (A ∩ K ⁻¹' s) ∪ Prod.snd '' (B ∩ C) := by
    ext w
    constructor
    · intro hw
      obtain ⟨e,he⟩ := radial_surj (p w)
      change F w ∈ s at hw
      by_cases hm : e ∈ region i j
      · left
        let h := liftHit i j ⟨e,hm⟩
        have a : F w = K (h,w) := by
          by_cases hp : p w ∈ rim (n+1)
          · exact hit h w (eq e w he hp) (liftHit_small _ _ _)
          · exact (off w hp).trans (hz h w hp).symm
        exact ⟨(h,w),⟨he,show K (h,w) ∈ s from a ▸ hw⟩,rfl⟩
      · have a : F w = b := by
          by_cases hp : p w ∈ rim (n+1)
          · exact miss e w (eq e w he hp) hm
          · exact off w hp
        exact .inr ⟨(e,w),⟨he,hm,a ▸ hw⟩,rfl⟩
    · rintro (⟨⟨h,w⟩,⟨he,hk⟩,rfl⟩|⟨⟨e,w⟩,⟨he,hm,hb⟩,rfl⟩)
      · change F w ∈ s
        change K (h,w) ∈ s at hk
        by_cases hp : p w ∈ rim (n+1)
        · have ep := eq _ w he hp
          rcases (small (lower i j h)).lt_or_eq with hl|hl
          · rwa [hit h w ep hl]
          · rw [hr h w ((rim_iff _ _).mpr hl)] at hk
            by_cases hm : upper i j h ∈ region i j
            · exact (bd h ((rim_iff _ _).mpr hl) hm).elim
            · rwa [miss _ w ep hm]
        · rwa [off w hp,← hz h w hp]
      · change F w ∈ s
        by_cases hp : p w ∈ rim (n+1)
        · rwa [miss e w (eq e w he hp) hm]
        · rwa [off w hp]
  rw [iden]
  exact (isClosedMap_snd_of_compactSpace _ ((radial_closed p (upper i j)).inter
    (hs.preimage K.continuous))).union (isClosedMap_snd_of_compactSpace _
      ((radial_closed p (.id _)).inter cb))

end Projection

section Reading
open FixedReading FibreStableCone
variable {A B : Sectioned (disk.{u} (n+1))} {D E : DiskModel.Pointed.{u}}

def Reads (T : Triv B E) (v : Family (disk.{u} n) A D)
    (g : Maps A B) (a : Hit n i j → Maps D E) : Prop :=
  (∀ w, A.proj w ∉ rim (n+1) → T.read (g.map w) = base E) ∧
  (∀ e : rim.{u} (n+1), ∀ w, A.proj w = e.val → e ∉ region i j →
    T.read (g.map w) = base E) ∧
  ∀ h w, A.proj w = (upper i j h).val →
    T.read (g.map w) = (a h).map (v.eval (lower i j h,w))

lemma Reads.upward (T : Triv B E) (v : Family (disk.{u} n) A D)
    (g : Maps A B) (a : Hit n i j → Maps D E) (r : Reads i j T v g a) :
    Reads i j T.up v.up (up g) (fun h => up (a h)) := by
  have el (t : I) (w : A.total) :
      T.up.read ((up g).map (A.latitude (t,w))) = E.latitude (t,T.read (g.map w)) := by
    rw [up_lat]; rfl
  have ea (x) : T.up.read ((up g).map (A.suspend.sec x)) = base E.suspend :=
    (congrArg T.up.read ((up g).based x)).trans (T.up.sec x)
  refine ⟨lat_ind A (fun x _ => ea x) ?_,fun e => lat_ind A (fun x _ _ => ea x) ?_,
    fun h => lat_ind A ?_ ?_⟩
  · intro t w hw
    exact (el t w).trans ((congrArg (fun z => E.latitude (t,z)) (r.1 w hw)).trans
      (FibreStableCone.axis E t _))
  · intro t w hw he
    exact (el t w).trans ((congrArg (fun z => E.latitude (t,z)) (r.2.1 e w hw he)).trans
      (FibreStableCone.axis E t _))
  · intro x _
    rw [ea,v.up.axis]
    exact ((up (a h)).based _).symm
  · intro t w hw
    exact (el t w).trans ((congrArg (fun z => E.latitude (t,z)) (r.2.2 h w hw)).trans
      (up_lat (a h) t _).symm)

lemma Reads.stabilize (T : Triv B E) (v : Family (disk.{u} n) A D)
    (m : ℕ) (g : Maps (stage A m) (stage B m))
    (a : Hit n i j → Maps (stage D m) (stage E m))
    (r : Reads i j (T.iterate m) (v.iter m) g a) (l : ℕ) (h : m ≤ l) :
    Reads i j (T.iterate l) (v.iter l) (later (A := A) (B := B) ⟨m,g⟩ l h)
      (fun y => later (A := D) (B := E) ⟨m,a y⟩ l h) := by
  induction l,h using Nat.le_induction with
  | base =>
    simp only [later,Nat.leRecOn_self]
    exact r
  | succ l h ih =>
    simp only [later,Nat.leRecOn_succ h]
    exact Reads.upward i j _ _ _ _ ih

def Supported (v : Family (disk.{u} n) A D) : Prop :=
  (∀ d w, A.proj w ∉ rim (n+1) → v.eval (d,w) = base D) ∧
  ∀ d w, d ∈ rim n → v.eval (d,w) = base D

lemma Supported.iter {v : Family (disk.{u} n) A D} (hv : Supported v) (m : ℕ) :
    Supported (v.iter m) := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    constructor
    · intro d
      refine lat_ind (stage A m) (fun x _ => (v.iter (m+1)).axis d x) ?_
      intro t w h
      exact (congrArg (fun z => (stage D m).latitude (t,z)) (ih.1 d w h)).trans
        (FibreStableCone.axis _ t _)
    · intro d
      refine lat_ind (stage A m) (fun x _ => (v.iter (m+1)).axis d x) ?_
      intro t w h
      exact (congrArg (fun z => (stage D m).latitude (t,z)) (ih.2 d w h)).trans
        (FibreStableCone.axis _ t _)

lemma constantTrack (ho : IsOpen (region i j))
    (bd : ∀ h, lower i j h ∈ rim n → upper i j h ∉ region i j)
    (T : Triv B E) (v : Family (disk.{u} n) A D) (hv : Supported v)
    (g : Maps A B) (a : Hit n i j → Maps D E) (r : Reads i j T v g a)
    (ha : Continuous (fun w : Hit n i j × D.total => (a w.1).map w.2))
    (b : Maps D E) (Z : Set (Hit n i j)) (U : Hit n i j → Set (Hit n i j))
    (dis : Z.PairwiseDisjoint U)
    (hu : ∀ x ∈ Z, x ∈ U x ∧ IsOpen (U x) ∧ Contracts (U x) x)
    (ht : ∀ x ∈ Z, Track (a x) b)
    (d : C(I × Hit n i j,disk.{u} n)) (d₀ : ∀ x, d (0,x) = lower i j x)
    (dr : ∀ t x, lower i j x ∈ rim n → d (t,x) ∈ rim n)
    (de : ∀ x, x ∉ ⋃ z ∈ Z, U z → ∀ᶠ y in 𝓝 x, d (1,y) ∈ rim n) :
    ∃ g' : Maps A B, Track g g' ∧ Reads i j T v g' (fun _ => b) ∧
      ∀ w, (∀ x, v.eval (x,w) = base D) → T.read (g'.map w) = base E := by
  let V : C(I × Hit n i j × A.total,D.total) := ⟨fun w => v.eval (d (w.1,w.2.1),w.2.2),
    v.eval.continuous.comp ((d.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd)⟩
  obtain ⟨K,k₀,k₁,ks⟩ := replaceLabels a ha b Z U dis hu ht V
    (fun x hx => (de x hx).mono fun y hy w => hv.2 _ w hy)
  let J : C(Hit n i j × I × A.total,E.total) := ⟨fun w => K (w.2.1,w.1,w.2.2),
    K.continuous.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))⟩
  obtain ⟨F,fo,fm,fh⟩ := descendHits i j ho (A.proj.comp ContinuousMap.snd) bd J (base E)
    (fun h w hw => ks h w.2 (fun _ => hv.1 _ _ hw) w.1)
    (fun h w hh => ks h w.2 (fun t => hv.2 _ _ (dr t h hh)) w.1)
  have casesF (w : A.total) (P : I → E.total → Prop)
      (off : ∀ t, A.proj w ∉ rim (n+1) → P t (base E))
      (miss : ∀ t (e : rim.{u} (n+1)), A.proj w = e.val → e ∉ region i j → P t (base E))
      (hit : ∀ t h, A.proj w = (upper i j h).val → P t (K (t,h,w))) :
      ∀ t, P t (F (t,w)) := by
    intro t
    by_cases hw : A.proj w ∈ rim (n+1)
    · let e : rim.{u} (n+1) := ⟨_,hw⟩
      by_cases hm : e ∈ region i j
      · let h := liftHit i j ⟨e,hm⟩
        rw [fh h (t,w) rfl (liftHit_small i j ⟨e,hm⟩)]
        exact hit t h rfl
      · rw [fm e (t,w) rfl hm]
        exact miss t e rfl hm
    · rw [fo (t,w) hw]
      exact off t hw
  have zero (w : A.total) (hw : ∀ x, v.eval (x,w) = base D) (t : I) : F (t,w) = base E :=
    casesF w (fun _ z => z = base E) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun t h _ => ks h w (fun _ => hw _) t) t
  have fs (t y) : F (t,A.sec y) = base E := zero _ (fun x => v.axis x y) t
  let g' : Maps A B :=
    { map := ⟨fun w => T.write (A.proj w,F (1,w)),T.write.continuous.comp
        (A.proj.continuous.prodMk (F.continuous.comp (continuous_const.prodMk continuous_id)))⟩
      «over» := fun _ => T.proj _ _
      based := fun x => by change T.write (A.proj (A.sec x),F (1,A.sec x)) = _; rw [A.law,fs,T.axis]
      vanishes := fun _ h => h.elim }
  have read (w) : T.read (g'.map w) = F (1,w) := T.rw' _ _
  refine ⟨g',FixedReading.track T g g' F ?_ (fun w => (read w).symm) fs,
    ⟨fun w hw => (read w).trans (fo (1,w) hw),
      fun e w he hm => (read w).trans (fm e (1,w) he hm),?_⟩,
    fun w hw => (read w).trans (zero w hw 1)⟩
  · intro w
    refine casesF w (fun t y => t = 0 → y = T.read (g.map w))
      (fun _ hw _ => (r.1 w hw).symm) (fun _ e he hm _ => (r.2.1 e w he hm).symm)
      ?_ 0 rfl
    rintro _ h he rfl
    refine (k₀ h w).trans ?_
    change (a h).map (v.eval (d (0,h),w)) = _
    rw [d₀,r.2.2 h w he]
  · intro h w he
    rw [read]
    rcases (small (lower i j h)).lt_or_eq with hl|hl
    · refine (fh h (1,w) he hl).trans ((k₁ h w).trans ?_)
      change b.map (v.eval (d (0,h),w)) = _
      rw [d₀]
    · have hh := (rim_iff _ _).mpr hl
      rw [fm _ (1,w) he (bd h hh),hv.2 _ _ hh]
      exact (b.based _).symm

open Filter
theorem constantReading (hn : 0 < n) (ho : IsOpen (region i j))
    (bd : ∀ h, lower i j h ∈ rim n → upper i j h ∉ region i j)
    (T : Triv B E) (v : Family (disk.{u} n) A D) (hv : Supported v)
    (m : ℕ) (g : Maps (stage A m) (stage B m))
    (a : Hit n i j → Maps (stage D m) (stage E m))
    (r : Reads i j (T.iterate m) (v.iter m) g a)
    (ha : Continuous (fun w : Hit n i j × (stage D m).total => (a w.1).map w.2))
    (z : Stable D E ∅) (hz : ∀ h, cls (D := D) (E := E) m (a h) = z) :
    ∃ (l : ℕ) (g' : Maps (stage A l) (stage B l)) (b : Maps (stage D l) (stage E l)),
      cls (D := A) (E := B) m g = cls (D := A) (E := B) l g' ∧
      cls (D := D) (E := E) l b = z ∧
      Reads i j (T.iterate l) (v.iter l) g' (fun _ => b) ∧
      ∀ w, (∀ x, (v.iter l).eval (x,w) = base (stage D l)) →
        (T.iterate l).read (g'.map w) = base (stage E l) := by
  obtain ⟨Z,U,d,hz',dis,hu,d₀,dr,de⟩ := localize i j hn ho
  obtain ⟨y,hy⟩ : ∃ y : Rep D E ∅, Quot.mk (Move D E ∅) y = z := Quot.exists_rep z
  have ht : ∀ᶠ l in atTop, ∀ x ∈ Z, ∀ (h : m ≤ l) (k : y.1 ≤ l),
      Track (later (A := D) (B := E) ⟨m,a x⟩ l h) (later y l k) :=
    hz'.eventually_all.mpr fun x _ => agree_of_eq ((hz x).trans hy.symm)
  obtain ⟨l,t,h,k⟩ := (ht.and ((eventually_ge_atTop m).and (eventually_ge_atTop y.1))).exists
  obtain ⟨g',tg,rg,ng⟩ := constantTrack i j ho bd _ _ (hv.iter l) _ _
    (Reads.stabilize i j T v m g a r l h) (later_cont m a ha l h)
    (later y l k) Z U dis hu (fun x hx => t x hx h k) d d₀ dr de
  exact ⟨l,g',later y l k,(later_class (A := A) (B := B) ⟨m,g⟩ l h).symm.trans
    (Quot.sound (Move.track (n := l) tg)),(later_class y l k).trans hy,rg,ng⟩

end Reading

open CubeDegree P202Specs.CellularDegrees P202Specs.CellularChains
open P202Specs.GoodPairQuotient

lemma boundary_misses (c : skeletalPair X n ⟶ quotientPair (DP n))
    (y : (DP.{u} n).sub) (hc : SelectedCellCollapse X n i.val y c)
    (h : Hit n i j) (hh : lower i j h ∈ rim n) : upper i j h ∉ region i j := by
  intro hm
  let x : region i j := ⟨upper i j h,hm⟩
  let t := liftHit i j x
  have e := attachingCollapse_on c j i y hc (upper i j h) i h.val.1 h.property.symm
  have f := attachingCollapse_on c j i y hc (upper i j h) i t.val.1 t.property.symm
  rw [ite_eq_left rfl] at e f
  have eq : ‖vec (lower i j h)‖ = ‖vec (lower i j t)‖ :=
    congrArg (radiusQ n) (e.symm.trans f)
  exact (liftHit_small i j x).ne (eq.symm.trans ((rim_iff _ _).mp hh))

lemma projWord {Y : TopCat.{u}} (A : Sectioned Y) (m : ℕ) (u : Word m) (w : A.total) :
    (stage A m).proj (atWord A m u w) = A.proj w := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih u.2

section Arguments
variable {S : Sectioned (disk.{u} (n+1))} {D : DiskModel.Pointed.{u}}
  (C : Charts.{u}) (s : C(S.total,D.total)) (hs : ∀ x, s (S.sec x) = base D)

lemma argument_base (x : disk.{u} n) (y : S.total) :
    (argument (S := S) (D := D) C s hs).eval (x,(includeBase S (rim (n+1))).map y) =
      base (stage D (n+1)) := rfl

lemma argument_side (x : disk.{u} n) (t : I) (y : part S (rim (n+1))) :
    (argument (S := S) (D := D) C s hs).eval (x,cylinder S (rim (n+1)) (t,y)) =
      (stage D n).latitude (t,atWord D n (C.word n x) (s y.val)) :=
  congrArg (fun z => (stage D n).latitude (t,z)) (smash_word C n x (s y.val))

lemma argument_support (hn : 0 < n) :
    Supported (argument (S := S) (D := D) C s hs) := by
  constructor
  · exact fun x => obj_ind S _ (fun _ _ => rfl) (fun _ y h => (h y.property).elim)
  · intro x
    refine obj_ind S _ (fun _ _ => rfl) ?_
    intro t y hx
    change (argument (S := S) (D := D) C s hs).eval (x,cylinder S _ (t,y)) = _
    rw [argument_side,← readQuot_proj C D hn x,
      readQuot_base C D hn ⟨x,(rim_iff _ _).mp hx⟩]
    exact axis _ _ _

variable {B : Sectioned (disk.{u} (n+1))} {E : DiskModel.Pointed.{u}}
    (r m : ℕ)
    (T : Triv B E)
    (g : Maps (stage (stage (obj S (rim (n+1))) r) m) B)
    (a : Hit n i j → Maps (stage (stage (stage D (n+1)) r) m) E)

lemma reads_of_words
    (hp : ∀ u v y, T.read (g.map (atWord (stage (obj S (rim (n+1))) r) m u
      (atWord (obj S (rim (n+1))) r v ((includeBase S (rim (n+1))).map y)))) = base E)
    (he : ∀ u v t (y : part S (rim (n+1))),
      let e : rim.{u} (n+1) := ⟨S.proj y.val,y.property⟩
      let out := T.read (g.map (atWord (stage (obj S (rim (n+1))) r) m u
        (atWord (obj S (rim (n+1))) r v (cylinder S (rim (n+1)) (t,y)))))
      (e ∉ region i j → out = base E) ∧
      ∀ h : Hit n i j, upper i j h = e → out =
        (a h).map (atWord (stage (stage D (n+1)) r) m u (atWord (stage D (n+1)) r v
            ((stage D n).latitude (t,atWord D n (C.word n (lower i j h)) (s y.val)))))) :
    Reads i j T (((argument (S := S) (D := D) C s hs).iter r).iter m) g a := by
  let A := obj S (rim (n+1))
  let W (u : Word m) (v : Word r) (w : A.total) := atWord (stage A r) m u (atWord A r v w)
  have pr (u v w) : (stage (stage A r) m).proj (W u v w) = A.proj w :=
    (projWord _ _ _ _).trans (projWord _ _ _ _)
  have casesW (P : (stage (stage A r) m).total → Prop)
      (p : ∀ u v y, P (W u v ((includeBase S (rim (n+1))).map y)))
      (q : ∀ u v t y, P (W u v (cylinder S (rim (n+1)) (t,y)))) : ∀ w, P w := by
    intro w
    obtain ⟨u,w,rfl⟩ := BareFace.word_cases _ m w
    obtain ⟨v,w,rfl⟩ := BareFace.word_cases _ r w
    revert w
    exact obj_ind S _ (p u v) (q u v)
  refine ⟨casesW _ (fun u v y _ => hp u v y) ?_,
    fun e => casesW _ (fun u v y _ _ => hp u v y) ?_,fun h => casesW _ ?_ ?_⟩
  · intro u v t y h
    exact (h ((pr u v _).symm ▸ y.property)).elim
  · intro u v t y h hm
    apply (he u v t y).1
    have eq : (⟨S.proj y.val,y.property⟩ : rim.{u} (n+1)) = e :=
      Subtype.ext ((pr u v _).symm.trans h)
    rwa [eq]
  · intro u v y _
    unfold W A
    rw [hp,Family.word,Family.word,argument_base]
    unfold base
    rw [word_axis,word_axis]
    exact ((a h).based _).symm
  · intro u v t y h'
    have eq : upper i j h = ⟨S.proj y.val,y.property⟩ :=
      Subtype.ext (h'.symm.trans (pr u v _))
    unfold W A
    rw [Family.word,Family.word,argument_side]
    exact (he u v t y).2 h eq

end Arguments

end Localization

open Localization FaceModel FixedReading DiskModel
open FibreSectionModel.Layer (word_axis)

theorem prove_positiveLocalization : positiveLocalization.{u} := by
  intro O P L X U V cw fin p q k l hp hq op oq ω B hB b T M tr G n hn i j z Y h
  obtain ⟨_,y,sel⟩ := framedIncidence G ω B hB n hn
  obtain ⟨c,hc,_⟩ := sel i
  obtain ⟨m,g,read,a,hg,hr,ha,hz,hp',he⟩ := h
  let x := point (n+1) j
  let R := (G.diskAction (n+1) j).reduction
  let S := DiskCoordinates.flat p x (n+1) l
  let A := domain p x (n+1) l
  let D := stage (F p x) l
  let E := stage (F q x) k
  let r := neg (n+1) b
  let s := pos (n+1) b
  let J := ((chartTriv R.right).iterate k).iterate s
  have er := read_unique R.right k s m read hr
  subst read
  have hs (d) : R.src (S.sec d) = base D := by
    let Q := fibreCone (fixed p x (n+1))
    obtain ⟨w,_,_⟩ := BareFace.word_cases (tensor Q unitParam) l (S.sec d)
    have e := R.src_pair w (Q.sec d)
    rw [tensorSec,word_axis,R.left.axis,word_axis] at e
    exact e
  let v := argument (S := S) (D := D) G.charts R.src hs
  have hv : Supported v := argument_support (S := S) (D := D) G.charts R.src hs hn
  have rg : Reads i j (J.iterate m) ((v.iter r).iter m) g a :=
    reads_of_words i j (S := S) (D := D) G.charts R.src hs r m (J.iterate m) g a hp' he
  let e := frame G (n+1) j
  have eq (h) : cls (D := src p l b (n+1) j) (E := dst q k b (n+1) j) m (a h) =
      e.symm z := e.eq_symm_apply.mpr (hz h)
  obtain ⟨m',g',a',eg,ea,rg',ng⟩ := constantReading i j hn (region_open i j c y hc)
    (boundary_misses i j c y hc) J (v.iter r) (hv.iter r) m g a rg ha (e.symm z) eq
  refine ⟨m',g',(J.iterate m').read,a',hg.trans eg,?_,e.eq_symm_apply.mp ea,?_,?_⟩
  · intro u v w y
    unfold J
    erw [readWord,readWord,readWord]
    rfl
  · intro u w y
    apply ng
    intro d
    unfold v
    rw [Family.word,Family.word,argument_base]
    unfold base
    rw [word_axis,word_axis]
  · intro u w t y
    let d : rim.{u} (n+1) := ⟨S.proj y.val,y.property⟩
    let W := atWord (stage A r) m' u (atWord A r w (cylinder S (rim (n+1)) (t,y)))
    have pw : (stage (stage A r) m').proj W = d.val :=
      (projWord _ _ _ _).trans (projWord A r w _)
    refine ⟨rg'.2.1 d W pw,fun h hh => ?_⟩
    have eqw := rg'.2.2 h W (pw.trans (congrArg Subtype.val hh.symm))
    refine eqw.trans ?_
    unfold W v
    rw [Family.word,Family.word,argument_side]
    rfl

end IndexGeometry.TOP08.CellPages.SectionIncidence
