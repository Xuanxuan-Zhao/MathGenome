import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ClaspTube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ClaspThickening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section
open scoped Manifold ContDiff Topology
open Filter IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec Set
namespace IndexGeometry.TOP08.ClaspTube
open ClaspSpec ClaspThickeningSpec ClaspOrientationSpec ClaspTubeSpec
set_option maxHeartbeats 1600000
variable {L : Level} {A : Config L} {r : Request L}
theorem uniform_near_zero {X Y : Type} [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] {K : Set Y} (compact : IsCompact K) (P : X × Y → Prop)
    (h : ∀ y ∈ K, ∀ᶠ p in 𝓝 ((0 : X),y), P p) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ y ∈ K, P (x,y) := by
  have sub : ({0} : Set X) ×ˢ K ⊆ interior {p | P p} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = 0 at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U,V,ho,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton compact isOpen_interior sub
  filter_upwards [ho.mem_nhds (hu (mem_singleton 0))] with x hx y hy
  exact interior_subset (hsub (show (x,y) ∈ U ×ˢ V from ⟨hx,hv hy⟩))

abbrev slab := Icc (-1 : ℝ) 1

/-- At a meeting with the incoming configuration, only the moving
patch at its original height and the stationary centre are allowed. -/
def clearance (A : Config L) (r : Request L) (e : Block L × ℝ → L.M)
    (x : Block L × ℝ × Point L) : Prop :=
  e (x.1,x.2.1) = A.f x.2.2 →
    x.2.1 = 1 ∨ (x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2 = r.first)

theorem shrink_strip (A : Config L) (r : Request L)
    (e : Block L × ℝ → L.M) (he : Continuous e)
    (axis : Set.InjOn (fun z => e (0,z)) slab)
    (loc : ∀ z ∈ slab, ∃ U ∈ 𝓝 ((0 : Block L),z), Set.InjOn e U)
    (hits : ∀ z ∈ slab, ∀ p, e (0,z) = A.f p →
      (z = 1 ∧ p = r.second) ∨ (z = 0 ∧ p = r.first))
    (start : ∀ᶠ x in 𝓝 ((0 : Block L),(1 : ℝ),r.second), clearance A r e x)
    (finish : ∀ᶠ x in 𝓝 ((0 : Block L),(0 : ℝ),r.first), clearance A r e x) :
    ∃ ρ : ℝ, 0 < ρ ∧ Set.InjOn e (Metric.ball 0 ρ ×ˢ slab) ∧
      ∀ v ∈ Metric.ball (0 : Block L) ρ, ∀ z ∈ slab, ∀ p, clearance A r e (v,z,p) := by
  let : CompactSpace L.S := L.closed.1
  have cA : Continuous A.f :=
    continuous_prod_of_discrete_left.mpr fun i => (A.smooth i).1.continuous
  have c : IsCompact slab := isCompact_Icc
  have inj : Set.InjOn e (({0} : Set (Block L)) ×ˢ slab) := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩ ⟨y,w⟩ ⟨hy,hw⟩ eq
    change x = 0 at hx
    change y = 0 at hy
    subst x y
    exact congrArg (fun t : ℝ => ((0 : Block L),t)) (axis hz hw eq)
  obtain ⟨U,ho,hu,hi⟩ := inj.exists_isOpen_superset (isCompact_singleton.prod c)
    (fun _ _ => he.continuousAt) (by
      rintro ⟨x,z⟩ ⟨hx,hz⟩
      change x = 0 at hx
      subst x
      exact loc _ hz)
  have h₁ := uniform_near_zero c (fun x : Block L × ℝ => x ∈ U)
    (fun z hz => ho.eventually_mem (hu ⟨mem_singleton 0,hz⟩))
  have h₂ : ∀ᶠ v in 𝓝 (0 : Block L), ∀ p ∈ slab ×ˢ (univ : Set (Point L)),
      clearance A r e (v,p) := by
    apply uniform_near_zero (c.prod isCompact_univ) (clearance A r e)
    rintro ⟨z,p⟩ ⟨hz,_⟩
    by_cases eq : e (0,z) = A.f p
    · rcases hits z hz p eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact start
      · exact finish
    · have hc : Continuous (fun x : Block L × ℝ × Point L => e (x.1,x.2.1)) := by fun_prop
      have hd : Continuous (fun x : Block L × ℝ × Point L => A.f x.2.2) :=
        cA.comp continuous_snd.snd
      filter_upwards [(hc.continuousAt.ne_iff_eventually_ne hd.continuousAt).mp eq] with x hx
      exact fun h => (hx h).elim
  obtain ⟨ρ,hρ,hsub⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  refine ⟨ρ,hρ,hi.mono ?_,?_⟩
  · rintro ⟨v,z⟩ ⟨hv,hz⟩
    exact (hsub hv).1 z hz
  · exact fun v hv z hz p => (hsub hv).2 (z,p) ⟨hz,mem_univ _⟩

/-- How the two local straightening charts give the germs needed by
shrink_strip. At the moving end it suffices to recover the height.
At the stationary end both the height and the moving block vanish. -/
theorem clearance_germs (A : Config L) (r : Request L) (e : Block L × ℝ → L.M)
    (initial : ∀ᶠ x : Block L × ℝ × Point L in 𝓝 (0,1,r.second),
      ∃ h : L.M → ℝ, h (e (x.1,x.2.1)) = x.2.1 ∧ h (A.f x.2.2) = 1)
    (terminal : ∀ᶠ x : Block L × ℝ × Point L in 𝓝 (0,0,r.first),
      ∃ k : L.M → Block L × ℝ, k (e (x.1,x.2.1)) = (x.1,x.2.1) ∧ k (A.f x.2.2) = (0,0))
    (zero : e (0,0) = A.f r.first) :
    (∀ᶠ x in 𝓝 ((0 : Block L),(1 : ℝ),r.second), clearance A r e x) ∧
    (∀ᶠ x in 𝓝 ((0 : Block L),(0 : ℝ),r.first), clearance A r e x) := by
  constructor
  · filter_upwards [initial] with x hx
    obtain ⟨h,he,ha⟩ := hx
    exact fun eq => .inl (he.symm.trans ((congrArg h eq).trans ha))
  · filter_upwards [terminal] with x hx
    obtain ⟨k,he,ha⟩ := hx
    intro eq
    have h := he.symm.trans ((congrArg k eq).trans ha)
    refine .inr ⟨congrArg Prod.fst h,congrArg Prod.snd h,A.disjoint ?_⟩
    exact eq.symm.trans ((congrArg e h).trans zero)

/-- Convert the strip conditions to the two incidence fields of Tube.
The original moving footprint needs no separate exclusion estimate at
height one, by injectivity of the initial configuration. -/
theorem strip_incidence (A : Config L) (r : Request L)
    (e : Block L × ℝ → L.M) (ρ : ℝ)
    (hi : Set.InjOn e (Metric.ball 0 ρ ×ˢ slab))
    (hc : ∀ v ∈ Metric.ball (0 : Block L) ρ, ∀ z ∈ slab, ∀ p, clearance A r e (v,z,p))
    (he : e (0,0) = A.f r.first)
    (U : Set (Point L)) (v : Point L → Block L) (h0 : v r.second = 0)
    (hU : r.second ∈ U) (hv : Set.InjOn v U)
    (small : ∀ p ∈ U, v p ∈ Metric.ball 0 ρ)
    (hA : ∀ p ∈ U, e (v p,1) = A.f p) :
    (∀ p ∈ U, ∀ q ∈ U, ∀ z w : ℝ, |z| ≤ 1 → |w| ≤ 1 →
      e (v p,z) = e (v q,w) → v p = v q) ∧
    ∀ p ∈ U, ∀ q ∉ U, ∀ z : ℝ, |z| ≤ 1 →
      (e (v p,z) = A.f q ↔ p = r.second ∧ q = r.first ∧ z = 0) := by
  constructor
  · intro p hp q hq z w hz hw eq
    exact congrArg Prod.fst (hi (show (v p,z) ∈ _ from ⟨small p hp,abs_le.mp hz⟩)
      (show (v q,w) ∈ _ from ⟨small q hq,abs_le.mp hw⟩) eq)
  · intro p hp q hq z hz
    constructor
    · intro eq
      rcases hc _ (small p hp) z (abs_le.mp hz) q eq with h|⟨h,k,l⟩
      · change z = 1 at h
        subst z
        have en := A.disjoint ((hA p hp).symm.trans eq)
        exact (hq (en ▸ hp)).elim
      · exact ⟨hv hp hU (h.trans h0.symm),l,k⟩
    · rintro ⟨rfl,rfl,rfl⟩
      rw [h0,he]

variable (T : LocalData A r)

include T in
theorem inverse (z : ℝ) (hz : z ∈ slab) :
    ∃ g : L.M → Box L, ∀ᶠ x in 𝓝 (axis L z),
      g (T.e x) = x ∧ ContMDiffAt L.M.model 𝓘(ℝ,Box L) ∞ g (T.e x) := by
  obtain ⟨U,ho,hu,hb⟩ := T.regular
  have h : Germ (L := L) (T.e ∘ axis L) T.e z :=
    ⟨(ho.eventually_mem (hu hz)).mono fun x hx => ⟨T.smooth x,hb x hx⟩, .rfl⟩
  obtain ⟨hs,hd⟩ := ClaspThickening.encode h
  let c := extChartAt L.M.model (T.e (axis L z))
  let f := c ∘ T.e
  let d (x) := fderiv ℝ f x
  have sm : ContDiffAt ℝ ∞ f (axis L z) := hs.self_of_nhds.1
  let E := (LinearEquiv.ofBijective (d (axis L z)).toLinearMap hd).toContinuousLinearEquiv
  have der : HasFDerivAt f (E : Box L →L[ℝ] V L) (axis L z) :=
    (sm.differentiableAt (by simp)).hasFDerivAt
  let b := sm.toOpenPartialHomeomorph _ der (by simp)
  have src : axis L z ∈ b.source := sm.mem_toOpenPartialHomeomorph_source der (by simp)
  refine ⟨b.symm ∘ c,?_⟩
  filter_upwards [b.open_source.mem_nhds src, hs,
    (sm.continuousAt_fderiv (by simp)).eventually (ClaspThickening.invertible_near hd)]
    with x hx k j
  refine ⟨b.left_inv hx,?_⟩
  have i : ContDiffAt ℝ ∞ b.symm (b x) := by
    let D := (LinearEquiv.ofBijective (d x).toLinearMap j).toContinuousLinearEquiv
    apply b.contDiffAt_symm (f₀' := D) (b.map_source hx)
    · rw [b.left_inv hx]
      exact (k.1.differentiableAt (by simp)).hasFDerivAt
    · rw [b.left_inv hx]; exact k.1
  have hc := contMDiffOn_extChartAt (I := L.M.model) (n := ∞) (x := T.e (axis L z))
  rw [← extChartAt_source (I := L.M.model)] at hc
  change ContDiffAt ℝ ∞ b.symm (c (T.e x)) at i
  exact i.contMDiffAt.comp (T.e x) ((hc _ k.2).contMDiffAt (extChartAt_source_mem_nhds' k.2))

theorem lift_axis (cov : IsCoveringMap (projection L)) :
    ∃ G : C(ℝ,Total L.base), (∀ z, projection L (G z) = T.e (axis L z)) ∧
      G 1 = A.lift r.second ∧ G 0 = prepend r.label⁻¹ (A.lift r.first) := by
  let f : C(ℝ,L.M) := ⟨_,T.smooth.continuous.comp (ClaspThickening.axis_ct L)⟩
  have h : EqOn f (projection L ∘ T.g) slab := fun _ hz => T.along _ hz
  have h1 : (1 : ℝ) ∈ slab := by norm_num [slab]
  obtain ⟨G,⟨hg,hf⟩,_⟩ := cov.existsUnique_continuousMap_lifts f 1 (T.g 1) (h h1).symm
  have eq := cov.eqOn_of_comp_eqOn isPreconnected_Icc G.continuous.continuousOn
    T.g.continuous.continuousOn (hf.symm ▸ h : EqOn (projection L ∘ G) (projection L ∘ T.g) slab) h1 hg
  exact ⟨G,congrFun hf,hg.trans T.marked.depart,(eq (by norm_num [slab] : (0 : ℝ) ∈ slab)).trans T.marked.arrive⟩

theorem on_component {p : Point L} {P : Point L → Prop}
    (h : ∀ᶠ x in 𝓝 p.2, P (p.1,x)) : ∀ᶠ q in 𝓝 p, P q := by
  filter_upwards [continuous_snd.continuousAt.eventually h,
    continuous_fst.continuousAt.preimage_mem_nhds ((isOpen_discrete ({p.1} : Set (Fin L.count))).mem_nhds
      (mem_singleton p.1))] with q he hq
  change q.1 = p.1 at hq
  exact (show (p.1,q.2) = q by rw [← hq]) ▸ he

def strip (x : Block L × ℝ) := T.e (0,x)

theorem recover (z : ℝ) (hz : z ∈ slab) (p : Point L) (b : L.S → Box L)
    (hb : ContinuousAt b p.2) (h0 : b p.2 = axis L z)
    (ha : ∀ᶠ x in 𝓝 p.2, A.f (p.1,x) = T.e (b x)) :
    ∀ᶠ x : Block L × ℝ × Point L in 𝓝 (0,z,p),
      ∃ g : L.M → Box L, g (strip T (x.1,x.2.1)) = (0,x.1,x.2.1) ∧
        g (A.f x.2.2) = b x.2.2.2 := by
  obtain ⟨g,hg⟩ := inverse T z hz
  have h : ∀ᶠ q in 𝓝 p, g (A.f q) = b q.2 := by
    apply on_component
    rw [← h0] at hg
    filter_upwards [ha,hb.eventually hg] with x hx he
    rw [hx]; exact he.1
  have ct : Continuous (fun x : Block L × ℝ × Point L => ((0 : Block L),x.1,x.2.1)) := by fun_prop
  filter_upwards [(ct.continuousAt (x := (0,z,p))).eventually hg,
    continuous_snd.snd.continuousAt.eventually h] with x he hq
  exact ⟨g,he.1,hq⟩

theorem zero : strip T (0,0) = A.f r.first := by
  have h := T.stationary.self_of_nhds
  rw [T.first.origin] at h
  exact h.symm

theorem thin :
    ∃ ρ : ℝ, 0 < ρ ∧ Set.InjOn (strip T) (Metric.ball 0 ρ ×ˢ slab) ∧
      (∀ v ∈ Metric.ball (0 : Block L) ρ, ∀ z ∈ slab, ∀ p, clearance A r (strip T) (v,z,p)) ∧
      ∀ v ∈ Metric.ball (0 : Block L) ρ, ∀ z ∈ slab,
        strip T (v,z) ∈ L.M.model.interior L.M ∧ Function.Bijective (tubeD L T.e (0,v,z)) := by
  have h1 : (1 : ℝ) ∈ slab := by norm_num [slab]
  have h0 : (0 : ℝ) ∈ slab := by norm_num [slab]
  obtain ⟨s,t⟩ := clearance_germs A r (strip T) (by
    filter_upwards [recover T 1 h1 r.second (fun x => (0,T.v x,1))
      (continuousAt_const.prodMk (T.second.smooth.self_of_nhds.continuousAt.prodMk continuousAt_const))
      (by simp [axis,T.second.origin]) T.moving] with x hx
    obtain ⟨g,a,b⟩ := hx
    exact ⟨fun y => (g y).2.2,congrArg (fun u => u.2.2) a,congrArg (fun u => u.2.2) b⟩)
    (by
      filter_upwards [recover T 0 h0 r.first (fun x => (T.u x,0,0))
        (T.first.smooth.self_of_nhds.continuousAt.prodMk continuousAt_const)
        (by simp [axis,T.first.origin]) T.stationary] with x hx
      obtain ⟨g,a,b⟩ := hx
      exact ⟨fun y => (g y).2,congrArg Prod.snd a,congrArg Prod.snd b⟩) (zero T)
  have ct : Continuous (fun x : Block L × ℝ => ((0 : Block L),x)) := by fun_prop
  obtain ⟨ρ,hρ,hi,hc⟩ := shrink_strip A r (strip T) (T.smooth.continuous.comp ct)
    (by
      intro z hz w hw eq
      exact T.marked.inj hz hw ((T.along z hz).symm.trans (eq.trans (T.along w hw))))
    (by
      intro z hz
      obtain ⟨g,hg⟩ := inverse T z hz
      refine ⟨{x | g (strip T x) = (0,x)}, (ct.continuousAt (x := (0,z))).eventually
        (hg.mono fun _ h => h.1),?_⟩
      intro x hx y hy eq
      change g (strip T x) = (0,x) at hx
      exact congrArg Prod.snd (hx.symm.trans ((congrArg g eq).trans hy)))
    (fun z hz p eq => T.marked.hits z hz p ((T.along z hz).symm.trans eq)) s t
  obtain ⟨U,ho,hu,hb⟩ := T.regular
  have k := uniform_near_zero (K := slab) isCompact_Icc (fun x : Block L × ℝ =>
    strip T x ∈ L.M.model.interior L.M ∧ Function.Bijective (tubeD L T.e (0,x))) (by
      intro z hz
      have a : T.e (axis L z) ∈ L.M.model.interior L.M := T.along z hz ▸ T.marked.inside z
      have o : IsOpen (L.M.model.interior L.M) := ModelWithCorners.isOpen_interior (n := ∞) (by simp)
      refine (ct.continuousAt (x := (0,z))).eventually (show ∀ᶠ x in 𝓝 (axis L z), T.e x ∈ L.M.model.interior L.M ∧ Function.Bijective (tubeD L T.e x) from ?_)
      filter_upwards [ho.mem_nhds (hu hz), T.smooth.continuous.continuousAt.eventually
        (o.eventually_mem a)] with x hx hy using ⟨hy,hb x hx⟩)
  have ball : ∀ᶠ v : Block L in 𝓝 0, v ∈ Metric.ball 0 ρ := Metric.ball_mem_nhds _ hρ
  obtain ⟨δ,hδ,sub⟩ := Metric.eventually_nhds_iff.mp (ball.and k)
  exact ⟨δ,hδ,hi.mono (Set.prod_mono (fun _ hx => (sub hx).1) (Set.Subset.refl _)),fun v hv => hc v (sub hv).1,
    fun v hv => (sub hv).2⟩

def pull (A : Config L) (g : L.M → Box L) (p : Point L) : N L →ₗ[ℝ] Box L :=
  (mfderiv L.M.model 𝓘(ℝ,Box L) g (A.f p)).toLinearMap.comp (A.frame p)

theorem pull_smooth (g : L.M → Box L) (i : Fin L.count) (x : L.S)
    (h : ContMDiffAt L.M.model 𝓘(ℝ,Box L) ∞ g (A.f (i,x))) (w : N L) :
    ContMDiffAt L.S.model 𝓘(ℝ,Box L) ∞ (fun y => pull A g (i,y) w) x := by
  let F := fun y => (⟨A.f (i,y),A.frame (i,y) w⟩ : TangentBundle L.M.model L.M)
  have s := (h.contMDiffAt_tangentMap (X := F x) (m := ∞) (by simp)).comp x (A.framed i w x)
  have k := (Bundle.contMDiffAt_totalSpace.mp s).2
  simp only [Function.comp_apply,tangentMap,trivializationAt_model_space_apply] at k
  exact k

theorem pulled :
    ∃ c : L.S → N L →ₗ[ℝ] Box L, ∀ᶠ x in 𝓝 r.second.2,
      (∀ w, ContMDiffAt L.S.model 𝓘(ℝ,Box L) ∞ (fun y => c y w) x) ∧
      (tubeD L T.e (0,T.v x,1)).comp (c x) = A.frame (r.second.1,x) := by
  obtain ⟨g,hg⟩ := inverse T 1 (by norm_num [slab])
  have ct : ContinuousAt (fun x => ((0 : Block L),T.v x,(1 : ℝ))) r.second.2 :=
    continuousAt_const.prodMk (T.second.smooth.self_of_nhds.continuousAt.prodMk continuousAt_const)
  obtain ⟨U,ho,hu,hb⟩ := T.regular
  have ev : ∀ᶠ y in 𝓝 (axis L 1), (g ∘ T.e =ᶠ[𝓝 y] id) ∧
      ContMDiffAt L.M.model 𝓘(ℝ,Box L) ∞ g (T.e y) ∧ Function.Bijective (tubeD L T.e y) :=
    ((eventually_eventually_nhds.mpr hg).and (ho.eventually_mem (hu (by norm_num)))).mono fun y h =>
      ⟨h.1.mono fun _ k => k.1,h.1.self_of_nhds.2,hb y h.2⟩
  have at1 : ((0 : Block L),T.v r.second.2,(1 : ℝ)) = axis L 1 := by rw [T.second.origin]; rfl
  rw [← at1] at ev
  refine ⟨fun x => pull A g (r.second.1,x),?_⟩
  filter_upwards [ct.eventually ev,T.moving] with x hx hm
  refine ⟨pull_smooth g _ _ (hm.symm ▸ hx.2.1),?_⟩
  let y : Box L := (0,T.v x,1)
  have left (u : Box L) : mfderiv L.M.model 𝓘(ℝ,Box L) g (T.e y) (tubeD L T.e y u) = u := by
    have e := mfderiv_comp_apply y (hx.2.1.mdifferentiableAt (by simp))
      (T.smooth.mdifferentiable (by simp) y) u
    rw [hx.1.mfderiv_eq,mfderiv_id] at e
    exact e.symm
  apply LinearMap.ext
  intro w
  change tubeD L T.e y (mfderiv L.M.model 𝓘(ℝ,Box L) g (A.f (r.second.1,x))
    (A.frame (r.second.1,x) w)) = _
  rw [hm]
  obtain ⟨u,hu⟩ := hx.2.2.2 (A.frame (r.second.1,x) w)
  rw [← hu,left]

structure Patch (T : LocalData A r) (ρ : ℝ) where
  U : Set (Point L)
  opened : IsOpen U
  small : U ⊆ r.patch
  center : r.second ∈ U
  v : L.S → Block L
  smooth : ContMDiff L.S.model 𝓘(ℝ,Block L) ∞ v
  germ : v =ᶠ[𝓝 r.second.2] T.v
  inj : Set.InjOn (fun p : Point L => v p.2) (closure U)
  size : ∀ p ∈ U, v p.2 ∈ Metric.ball 0 ρ
  initial : ∀ p ∈ U, T.e (0,v p.2,1) = A.f p
  c : L.S → N L →ₗ[ℝ] Box L
  coeff : ∀ w, ContMDiff L.S.model 𝓘(ℝ,Box L) ∞ (fun y => c y w)
  normal : ∀ p ∈ U, (tubeD L T.e (0,v p.2,1)).comp (c p.2) = A.frame p

theorem patch (ρ : ℝ) (hρ : 0 < ρ) : Nonempty (Patch T ρ) := by
  let : CompactSpace L.S := L.closed.1
  obtain ⟨c,hc⟩ := pulled T
  obtain ⟨b,_,sub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := L.S.model)
    (c := r.second.2)).mem_iff.mp (T.second.smooth.and hc)
  let v := fun x => b x • T.v x
  let d := fun x => b x • c x
  have sv : ContMDiff L.S.model 𝓘(ℝ,Block L) ∞ v :=
    contMDiff_of_tsupport fun x hx => b.contMDiffAt.smul
      (sub (tsupport_smul_subset_left _ _ hx)).1
  have sd (w) : ContMDiff L.S.model 𝓘(ℝ,Box L) ∞ (fun x => d x w) := by
    change ContMDiff _ _ _ (fun x => b x • c x w)
    refine contMDiff_of_tsupport fun x hx => b.contMDiffAt.smul ?_
    exact (sub (tsupport_smul_subset_left _ _ hx)).2.1 w
  have germ : v =ᶠ[𝓝 r.second.2] T.v := by
    filter_upwards [b.eventuallyEq_one] with x hx using show b x • T.v x = T.v x by rw [hx]; exact one_smul _ _
  obtain ⟨W,hw,hi⟩ := T.second.inj
  have ev : ∀ᶠ p in 𝓝 r.second, p.1 = r.second.1 ∧ p.2 ∈ W ∧ v p.2 = T.v p.2 ∧
      v p.2 ∈ Metric.ball 0 ρ ∧ T.e (0,v p.2,1) = A.f p ∧
      (tubeD L T.e (0,v p.2,1)).comp (d p.2) = A.frame p := by
    apply on_component
    have origin := germ.eq_of_nhds.trans T.second.origin
    have size := (sv.continuous.continuousAt (x := r.second.2)).eventually
      (Metric.isOpen_ball.eventually_mem (show v r.second.2 ∈ Metric.ball 0 ρ by rw [origin]; exact Metric.mem_ball_self hρ))
    filter_upwards [hw,germ,size,T.moving,hc,b.eventuallyEq_one] with x hx e m a j k
    refine ⟨rfl,hx,e,m,?_,?_⟩
    · rw [e,a]
    · change (tubeD L T.e (0,v x,1)).comp (b x • c x) = _
      rw [e,show b x = 1 from k,one_smul]; exact j.2
  obtain ⟨U,⟨hu,ho⟩,h⟩ := (nhds_basis_opens r.second).nhds_closure.mem_iff.mp
    ((r.opened.eventually_mem r.moving).and ev)
  have k := fun p (hp : p ∈ U) => h (subset_closure hp)
  refine ⟨⟨U,ho,fun p hp => (k p hp).1,hu,v,sv,germ,?_,fun p hp => (k p hp).2.2.2.2.1,
    fun p hp => (k p hp).2.2.2.2.2.1,d,sd,fun p hp => (k p hp).2.2.2.2.2.2⟩⟩
  intro p hp q hq eq
  obtain ⟨_,a,m,e,_⟩ := h hp
  obtain ⟨_,a',m',e',_⟩ := h hq
  exact Prod.ext (a.trans a'.symm) (hi m m' (e.symm.trans (eq.trans e')))

variable {T} {ρ : ℝ}

theorem Patch.origin (P : Patch T ρ) : P.v r.second.2 = 0 :=
  P.germ.eq_of_nhds.trans T.second.origin

theorem Patch.expand (P : Patch T ρ) :
    ∃ E : Block L ≃L[ℝ] Block L, ∀ p ∉ P.U, ∀ᶠ q : Point L in 𝓝 p,
      q ∈ P.U → 1 < ∑ i, (E (P.v q.2) i)^2 := by
  let : CompactSpace L.S := L.closed.1
  let s := fun p : Point L => ∑ i, (P.v p.2 i)^2
  have cs : Continuous s := by
    have h := P.smooth.continuous
    unfold s
    fun_prop
  have pos (p : Point L) (hp : p ∈ closure P.U ∩ P.Uᶜ) : 0 < s p := by
    have ne : P.v p.2 ≠ 0 := by
      intro he
      have e := P.inj hp.1 (subset_closure P.center) (he.trans P.origin.symm)
      exact hp.2 (e.symm ▸ P.center)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  obtain ⟨δ,hδ,lower⟩ := (isClosed_closure.inter P.opened.isClosed_compl).isCompact.exists_forall_le'
    cs.continuousOn pos
  let a := Real.sqrt (2/δ)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  let E := (LinearEquiv.smulOfNeZero ℝ (Block L) a ha.ne').toContinuousLinearEquiv
  refine ⟨E,fun p hp => ?_⟩
  by_cases h : p ∈ closure P.U
  · have gt : 1 < a^2 * s p := by
      calc
        (1 : ℝ) < 2 := by norm_num
        _ = a^2 * δ := by rw [show a^2 = 2/δ from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hδ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (lower p ⟨h,hp⟩) (sq_nonneg _)
    filter_upwards [((continuous_const.mul cs).continuousAt (x := p)).eventually
      (lt_mem_nhds gt)] with q hq _
    change 1 < ∑ i, (a * P.v q.2 i)^2
    simp only [mul_pow,← Finset.mul_sum]
    exact hq
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with q hq hu
    exact (hq (subset_closure hu)).elim

def back (E : Block L ≃L[ℝ] Block L) : Box L ≃L[ℝ] Box L :=
  (ContinuousLinearEquiv.refl ℝ (Block L)).prodCongr
    (E.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

theorem back_apply (E : Block L ≃L[ℝ] Block L) (v : Block L) (z : ℝ) :
    back (L := L) E (0,E v,z) = (0,v,z) := by
  change ((0 : Block L),E.symm (E v),z) = _
  rw [E.symm_apply_apply]

theorem derivative (T : LocalData A r) (B : Box L ≃L[ℝ] Box L) (x u : Box L) :
    tubeD L (T.e ∘ B) x u = tubeD L T.e (B x) (B u) := by
  unfold tubeD
  rw [mfderiv_comp _ (T.smooth.mdifferentiable (by simp) _)
    (B.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _),
    mfderiv_eq_fderiv,B.hasFDerivAt.fderiv]
  rfl

theorem sign (P : Patch T ρ) (E : Block L ≃L[ℝ] Block L) :
    orientationTest r (A.f r.first) (spatial A r.first) 0
      (plane L (T.e ∘ back (L := L) E) (E ∘ P.v) r.second.2)
      (de L (T.e ∘ back (L := L) E) (0,0,-4)) := by
  let B := back (L := L) E
  have vel : de L (T.e ∘ B) (0,0,-4) = de L T.e (0,0,-4) := by
    change tubeD L (T.e ∘ B) 0 _ = _
    rw [derivative,map_zero,show B (0,0,-4) = (0,0,-4) by
      change ((0 : Block L),E.symm 0,(-4 : ℝ)) = _
      rw [map_zero]]
    rfl
  have pl : plane L (T.e ∘ B) (E ∘ P.v) r.second.2 = plane L T.e T.v r.second.2 := by
    apply LinearMap.ext
    intro u
    change tubeD L (T.e ∘ B) 0 (0,mfderiv L.S.model 𝓘(ℝ,Block L) (E ∘ P.v) r.second.2 u,0) = _
    rw [derivative,map_zero,mfderiv_comp_apply _
      (E.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _)
      (P.smooth.mdifferentiable (by simp) _),mfderiv_eq_fderiv,E.hasFDerivAt.fderiv]
    change tubeD L T.e 0 (back (L := L) E (0,E (mfderiv L.S.model 𝓘(ℝ,Block L) P.v r.second.2 u),0)) = _
    rw [back_apply (L := L) E (mfderiv L.S.model 𝓘(ℝ,Block L) P.v r.second.2 u) 0,P.germ.mfderiv_eq]
    rfl
  rw [pl,vel]
  exact T.sign

theorem normalize : ClaspTubeSpec.normalize := by
  intro L A r cov T
  obtain ⟨ρ,hρ,hi,hc,hr⟩ := thin T
  obtain ⟨P⟩ := patch T ρ hρ
  obtain ⟨E,edge⟩ := P.expand
  obtain ⟨G,hg,depart,arrive⟩ := lift_axis T cov
  let B := back (L := L) E
  let v := fun p : Point L => P.v p.2
  have inj : InjOn v P.U := P.inj.mono subset_closure
  obtain ⟨sep,clear⟩ := strip_incidence A r (strip T) ρ hi hc (zero T)
    P.U v P.origin P.center inj P.size P.initial
  let e := T.e ∘ B
  have eval (p : Point L) (z : ℝ) : e (0,E (v p),z) = strip T (v p,z) :=
    congrArg T.e (back_apply (L := L) E (v p) z)
  have der (p : Point L) (z : ℝ) (u : Box L) :
      tubeD L e (0,E (v p),z) u = tubeD L T.e (0,v p,z) (B u) := by
    rw [show e = T.e ∘ B from rfl, derivative,
      show B (0,E (v p),z) = (0,v p,z) from back_apply (L := L) E (v p) z]
  refine ⟨{
    U := P.U
    opened := P.opened
    small := P.small
    center := P.center
    v := E ∘ v
    origin := (congrArg E P.origin).trans (map_zero E)
    inj := fun _ hp _ hq eq => inj hp hq (E.injective eq)
    coord := fun _ => E.contDiff.contMDiff.comp P.smooth
    edge := edge
    e := e
    smooth := T.smooth.comp B.contDiff.contMDiff
    initial := fun p hp => (eval p 1).trans (P.initial p hp)
    interior := fun p hp z hz => (eval p z).symm ▸ (hr _ (P.size p hp) z (abs_le.mp hz)).1
    regular := ?_
    separate := ?_
    clear := ?_
    c := fun p => B.symm.toLinearEquiv.toLinearMap.comp (P.c p.2)
    coeff := fun _ w => B.symm.contDiff.contMDiff.comp (P.coeff w)
    normal := ?_
    axis := G
    axis_proj := ?_
    depart := depart
    arrive := arrive
    sign := sign P E }⟩
  · intro p hp z hz
    change Function.Bijective (tubeD L e (0,E (v p),z))
    rw [funext (der p z)]
    exact (hr _ (P.size p hp) z (abs_le.mp hz)).2.comp B.bijective
  · intro p hp q hq z w hz hw eq
    exact congrArg E (sep p hp q hq z w hz hw
      ((eval p z).symm.trans (eq.trans (eval q w))))
  · intro p hp q hq z hz
    change e (0,E (v p),z) = A.f q ↔ _
    rw [eval,clear p hp q hq z hz]
  · intro p hp
    apply LinearMap.ext
    intro w
    change tubeD L e (0,E (v p),1) (B.symm (P.c p.2 w)) = _
    rw [der,B.apply_symm_apply]
    exact LinearMap.congr_fun (P.normal p hp) w
  · intro z
    have fix : B (0,0,z) = axis L z := by
      change ((0 : Block L),E.symm 0,z) = (0,0,z)
      rw [map_zero]
    exact (hg z).trans (congrArg T.e fix.symm)

end IndexGeometry.TOP08.ClaspTube
