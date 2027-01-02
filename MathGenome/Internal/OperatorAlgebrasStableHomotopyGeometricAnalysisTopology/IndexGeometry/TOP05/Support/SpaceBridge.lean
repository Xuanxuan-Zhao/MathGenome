import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
import Mathlib.Analysis.Convex.GaugeRescale
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs Topology P202.Cellular P202Specs.Topology
open JointTopology.Homotopy
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05
open Spaces SpaceBridge
open private pullCube pull_surjective pull_homotopy from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
open private continuous_kprod_lift_left continuous_to_kification continuous_from_kification_id compactlyGenerated_interval_prod compactlyGenerated_prod_compact compactlyGenerated_kification continuous_kprod_test continuous_kprod_swap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem cubicalComparison_conditional : SpaceBridge.cubicalComparison.{u} := by
  intro X
  refine ⟨⟨HomotopyGroup.pi0EquivZerothHomotopy, ?_⟩, ?_⟩
  · intro a
    exact congrArg (fun t => ZerothHomotopy.mk (a t)) (Subsingleton.elim _ _)
  intro n
  refine ⟨MulEquiv.refl _, fun a => rfl, fun i a b => ?_⟩
  exact ⟨(C1_1.operations.1 n X X.point).1 i a b, (HomotopyGroup.mul_spec (i := i)).symm⟩

open scoped RealInnerProductSpace
private theorem rotatePole {m : ℕ} (p b : Sphere m) :
    ∃ e : Sphere m ≃ₜ Sphere m, e p = b := by
  let L := (ℝ ∙ (p.val - b.val))ᗮ.reflection
  let e : Sphere m ≃ₜ Sphere m := L.toHomeomorph.subtype (by
    intro x
    change x ∈ Metric.sphere _ _ ↔ L x ∈ Metric.sphere _ _
    simp)
  exact ⟨e, Subtype.ext (Submodule.reflection_sub
    ((mem_sphere_zero_iff_norm.mp p.property).trans
      (mem_sphere_zero_iff_norm.mp b.property).symm))⟩

theorem sphereComparison_conditional : SpaceBridge.sphereComparison.{u} := by
  intro n
  obtain ⟨p,q,hq,hb,hf,_⟩ := C1_1.spheres.{0} n
  obtain ⟨e,he⟩ := rotatePole p (sphere (n+1)).point
  let Q : C(UnitCube (n+1), Sphere (n+1+1)) := ⟨e ∘ q, e.continuous.comp q.continuous⟩
  have hQ : IsQuotientMap Q := e.isQuotientMap.comp hq
  have hB (t) : Q t = (sphere (n+1)).point ↔ t ∈ CubeBoundary (n+1) := by
    change e (q t) = _ ↔ _
    rw [← he, e.injective.eq_iff, hb]
  have hF (s t) (h : Q s = Q t) : s = t ∨ Q s = (sphere (n+1)).point :=
    (hf s t (e.injective h)).imp_right fun k => (congrArg e k).trans he
  refine ⟨Q,hQ,hB,hF,?_⟩
  intro X
  refine ⟨fun f => Quotient.mk _ (pullCube hB f), fun f => ⟨_,rfl,rfl⟩, ?_, ?_⟩
  · intro a
    obtain ⟨b,rfl⟩ := Quotient.exists_rep a
    obtain ⟨f,rfl⟩ := pull_surjective hQ hB hF b
    exact ⟨f,rfl⟩
  · intro f g
    exact Quotient.eq.trans (pull_homotopy hQ hB hF f g)

open TopologicalSpace
private theorem intoK {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [UCompactlyGeneratedSpace.{u} A] {f : A → B} (hf : Continuous f) :
    Continuous[inferInstance, compactlyGenerated.{u} B] f := by
  refine @continuous_from_uCompactlyGeneratedSpace.{u} A B _ (compactlyGenerated.{u} B) _ f ?_
  intro K g
  exact continuous_to_kification (K := K) ⟨_, hf.comp g.continuous⟩

private theorem expLaw {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} A] [UCompactlyGeneratedSpace.{u} X]
    (f : A → C(X,Y)) :
    Continuous f ↔ Continuous[compactlyGenerated.{u} (A × X), inferInstance]
      (fun p : A × X => f p.1 p.2) := by
  constructor
  · intro h
    apply continuous_from_compactlyGenerated
    intro K g
    let b : C(K,X) := ⟨_,continuous_snd.comp g.continuous⟩
    exact ((ContinuousMap.continuous_precomp (Z := Y) b).comp
      (h.comp (continuous_fst.comp g.continuous))).eval continuous_id
  · intro h
    apply continuous_from_uCompactlyGeneratedSpace
    intro K g
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hs : Continuous[compactlyGenerated.{u} (X × A), inferInstance]
        (fun p : X × A => f p.2 p.1) := @Continuous.comp (X × A) (A × X) Y (compactlyGenerated.{u} _) (compactlyGenerated.{u} _) _ Prod.swap _ h continuous_kprod_swap
    exact Continuous.comp (continuous_kprod_test (A := X) (B := A) (f := fun p => f p.2 p.1) hs K g) continuous_swap

theorem exponentialLaw_conditional : SpaceBridge.exponentialLaw.{u} := by
  intro A X Y ha hx _ f
  let := ha.1
  let := hx.1
  exact ⟨fun h => (expLaw f).mp (@Continuous.comp A C(X,Y) C(X,Y) _ (compactlyGenerated.{u} C(X,Y)) _ f id continuous_from_kification_id h),
    fun h => intoK ((expLaw f).mpr h)⟩

private theorem mapLaw {A : Type u} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X] (f : A → BasedMap X Y) :
    Continuous (Y := mappingSpace X Y) f ↔
    Continuous[compactlyGenerated.{u} (X × A), inferInstance] (fun p : X × A => f p.2 p.1) := by
  let t := induced (@BasedMap.hom X Y) (inferInstance : TopologicalSpace C(X,Y))
  have h : Continuous (Y := mappingSpace X Y) f ↔ Continuous (fun a => (f a).hom) := by
    constructor
    · intro hf
      exact continuous_induced_rng.mp (@Continuous.comp A (BasedMap X Y) (BasedMap X Y)
        _ (@compactlyGenerated.{u} _ t) t f id (@continuous_from_kification_id.{u} _ t) hf)
    · intro hf
      exact @intoK.{u} A (BasedMap X Y) _ t _ f (continuous_induced_rng.mpr hf)
  rw [h, expLaw]
  exact ⟨fun hf => @Continuous.comp (X × A) (A × X) Y (compactlyGenerated.{u} _)
      (compactlyGenerated.{u} _) _ Prod.swap _ hf continuous_kprod_swap,
    fun hf => @Continuous.comp (A × X) (X × A) Y (compactlyGenerated.{u} _)
      (compactlyGenerated.{u} _) _ Prod.swap _ hf continuous_kprod_swap⟩

private theorem mappingCG {X Y : BasedSpace.{u}} (hy : IsCGWH Y) : IsCGWH (mappingSpace X Y) := by
  let t := induced (@BasedMap.hom X Y) (inferInstance : TopologicalSpace C(X,Y))
  refine ⟨@compactlyGenerated_kification.{u} _ t, ?_⟩
  intro K a b
  have ev (c : C(K,mappingSpace X Y)) (x : X) :
      Continuous (fun k => (show BasedMap X Y from c k) x) := by
    have hc : Continuous (fun k => (show BasedMap X Y from c k).hom) :=
      continuous_induced_rng.mp (@Continuous.comp K (BasedMap X Y) (BasedMap X Y)
        _ (@compactlyGenerated.{u} _ t) t c id (@continuous_from_kification_id.{u} _ t) c.continuous)
    exact hc.eval_const x
  convert isClosed_iInter (fun x : X => hy.2 K ⟨_,ev a x⟩ ⟨_,ev b x⟩) using 1
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  exact ⟨fun h x => congrArg (fun f : BasedMap X Y => f x) h, fun h => BasedMap.ext h⟩


private theorem smashQ (X A : BasedSpace.{u}) :
    IsQuotientMap (X := product X A) (Y := smash X A)
      (fun p => smashPoint X A p.1 p.2) :=
  @isQuotientMap_quot_mk (X × A) (compactlyGenerated.{u} _) _

private theorem smashBase {X A : BasedSpace.{u}} {x : X} {a : A}
    (h : x = X.point ∨ a = A.point) : smashPoint X A x a = (smash X A).point :=
  Quot.sound ⟨h, .inl rfl⟩

private def adj {X A Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} A]
    [UCompactlyGeneratedSpace.{u} X] :
    BasedMap (smash X A) Y ≃ BasedMap A (mappingSpace X Y) := by
  let F (f : BasedMap (smash X A) Y) (a : A) : BasedMap X Y :=
    ⟨⟨fun x => f (smashPoint X A x a),
      f.hom.continuous.comp ((smashQ X A).continuous.comp
        (@intoK.{u} X (X × A) _ instTopologicalSpaceProd _ (fun x => (x,a)) (continuous_id.prodMk (continuous_const (y := a)))))⟩,
      (congrArg f (smashBase (.inl rfl))).trans f.point_eq⟩
  let G (f : BasedMap (smash X A) Y) : BasedMap A (mappingSpace X Y) :=
    ⟨⟨F f, (mapLaw (F f)).mpr (@Continuous.comp (product X A) (smash X A) Y _ _ _ _ _ f.hom.continuous (smashQ X A).continuous)⟩,
      BasedMap.ext fun x => (congrArg f (smashBase (.inr rfl))).trans f.point_eq⟩
  let B (g : BasedMap A (mappingSpace X Y)) (p : X × A) :=
    (show BasedMap X Y from g p.2) p.1
  have hb (g : BasedMap A (mappingSpace X Y)) (p : X × A)
      (h : p.1 = X.point ∨ p.2 = A.point) : B g p = Y.point := by
    rcases p with ⟨x,a⟩
    rcases h with h|h
    · change x = X.point at h
      subst x
      exact (show BasedMap X Y from g a).point_eq
    · change a = A.point at h
      subst a
      exact congrArg (fun f : BasedMap X Y => f x) g.point_eq
  let L (g : BasedMap A (mappingSpace X Y)) : BasedMap (smash X A) Y :=
    ⟨⟨Quot.lift (B g) (fun p q h => (hb g p h.1).trans (hb g q h.2).symm),
      @continuous_quot_lift (X × A) Y (compactlyGenerated.{u} _) _ _ (B g) _
        ((mapLaw (X := X) (Y := Y) g).mp g.hom.continuous)⟩, hb g _ (.inl rfl)⟩
  refine ⟨G,L,fun f => BasedMap.ext fun z => ?_,fun g => BasedMap.ext fun a => BasedMap.ext fun x => rfl⟩
  obtain ⟨p,rfl⟩ := (smashQ X A).surjective z
  rfl


private theorem fromK {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) :
    Continuous[compactlyGenerated.{u} A, inferInstance] f :=
  continuous_from_compactlyGenerated _ fun _ g => hf.comp g.continuous

private theorem uncurryTime {X A Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} A]
    [UCompactlyGeneratedSpace.{u} X] (H : I → BasedMap (smash X A) Y) :
    Continuous (fun p : I × smash X A => H p.1 p.2) ↔
    Continuous (Y := mappingSpace X Y) (fun p : I × A => adj (H p.1) p.2) := by
  let := compactlyGenerated_interval_prod.{u} (A := A)
  let := @compactlyGenerated_kification.{u} (X × A) instTopologicalSpaceProd
  let : UCompactlyGeneratedSpace.{u} (product X A) := ‹@UCompactlyGeneratedSpace.{u} (X × A) (compactlyGenerated.{u} _)›
  let : UCompactlyGeneratedSpace.{u} (I × product X A) := compactlyGenerated_interval_prod
  let f (p : I × A) : BasedMap X Y := adj (H p.1) p.2
  refine Iff.trans ?_ (mapLaw f).symm
  constructor
  · intro h
    apply continuous_from_compactlyGenerated
    intro K g
    have hp : Continuous (Y := product X A) (fun k => ((g k).1,(g k).2.2)) :=
      @continuous_to_kification.{u} (X × A) _ K
        ⟨_, (continuous_fst.comp g.continuous).prodMk (continuous_snd.comp (continuous_snd.comp g.continuous))⟩
    exact h.comp ((continuous_fst.comp (continuous_snd.comp g.continuous)).prodMk
      ((smashQ X A).continuous.comp hp))
  · intro h
    apply (smashQ X A).continuous_lift_prod_right
    have hp : Continuous (X := product X A) (Y := X × A) id :=
      @continuous_from_kification_id.{u} (X × A) _
    have h' : Continuous (fun p : I × product X A => (p.2.1,p.1,p.2.2)) :=
      (continuous_fst.comp (hp.comp continuous_snd)).prodMk
        (continuous_fst.prodMk (continuous_snd.comp (hp.comp continuous_snd)))
    exact @Continuous.comp (I × product X A) (X × I × A) Y _ (compactlyGenerated.{u} _) _
      _ _ h (intoK h')

private theorem family {X Y : BasedSpace.{u}} (a b : BasedMap X Y) :
    a.hom.HomotopicRel b.hom {X.point} ↔
      ∃ H : I → BasedMap X Y, H 0 = a ∧ H 1 = b ∧ Continuous (fun p : I × X => H p.1 p.2) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨fun t => ⟨⟨fun x => H (t,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (H.eq_fst t rfl).trans a.point_eq⟩, BasedMap.ext H.apply_zero, BasedMap.ext H.apply_one,
      H.continuous⟩
  · rintro ⟨H,h,k,c⟩
    subst a b
    refine ⟨{ toFun := fun p => H p.1 p.2
              continuous_toFun := c
              map_zero_left := fun _ => rfl
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    rintro t x (rfl : x = X.point)
    exact (H t).point_eq.trans (H 0).point_eq.symm

theorem smashAdjunction_conditional : SpaceBridge.smashAdjunction.{u} := by
  intro A X Y ha hx hy
  let := ha.1
  let := hx.1
  let e : BasedMap (smash X A) Y ≃ BasedMap A (mappingSpace X Y) := adj
  have he (a b : BasedMap (smash X A) Y) :
      a.hom.HomotopicRel b.hom {(smash X A).point} ↔
      (e a).hom.HomotopicRel (e b).hom {A.point} := by
    rw [family, family]
    constructor
    · rintro ⟨H,h,k,c⟩
      exact ⟨e ∘ H, congrArg e h, congrArg e k, (uncurryTime H).mp c⟩
    · rintro ⟨H,h,k,c⟩
      refine ⟨e.symm ∘ H, (congrArg e.symm h).trans (e.symm_apply_apply a),
        (congrArg e.symm k).trans (e.symm_apply_apply b), (uncurryTime _).mpr ?_⟩
      change Continuous (Y := mappingSpace X Y) (fun p : I × A => e (e.symm (H p.1)) p.2)
      simpa only [Equiv.apply_symm_apply] using c
  exact ⟨mappingCG hy,e,fun _ _ _ => rfl,uncurryTime,Quotient.congr e he,fun _ => rfl⟩

private theorem circleQuot :
    ∃ q : C(I,circle.{u}), IsQuotientMap q ∧ (∀ t, q t = circle.point ↔ t = 0 ∨ t = 1) ∧
    (∀ s t, q s = q t → s = t ∨ q s = circle.point) := by
  obtain ⟨q,hq,hb,hf,_⟩ := sphereComparison_conditional.{0} 0
  let e := (Homeomorph.funUnique (Fin 1) I).symm
  let v : sphere 1 ≃ₜ circle.{u} := Homeomorph.ulift.symm
  refine ⟨⟨v ∘ q ∘ e, v.continuous.comp (q.continuous.comp e.continuous)⟩,
    v.isQuotientMap.comp (hq.comp e.isQuotientMap), ?_, ?_⟩
  · intro t
    change v (q (e t)) = v (sphere 1).point ↔ _
    rw [v.injective.eq_iff,hb]
    change (∃ _ : Fin 1, t = 0 ∨ t = 1) ↔ _
    simp
  · intro s t h
    exact (hf (e s) (e t) (v.injective h)).imp (fun k => e.injective k) (congrArg v)


theorem suspensionComparison_conditional : SpaceBridge.suspensionComparison.{u} := by
  obtain ⟨q,hq,hb,hf⟩ := circleQuot.{u}
  refine ⟨q,hq,hb,hf,?_⟩
  intro X hx
  let := hx.1
  let := compactlyGenerated_interval_prod.{u} (A := X)
  have hc : Continuous (Y := product circle X) (fun p : I × X => (q p.1,p.2)) :=
    @intoK.{u} (I × X) (circle × X) _ instTopologicalSpaceProd _ _
      ((q.continuous.comp continuous_fst).prodMk continuous_snd)
  let F : BasedMap (suspension X) (smash circle X) :=
    suspDesc ⟨_,(smashQ circle X).continuous.comp hc⟩ (by
      rintro ⟨t,x⟩ h
      exact smashBase ((or_assoc.mpr h).imp_left (hb t).mpr))
  let s := Function.surjInv hq.surjective
  have hs (z) : q (s z) = z := Function.surjInv_eq hq.surjective z
  let G (p : circle.{u} × X) := suspMk X (s p.1) p.2
  have hg (p : circle.{u} × X) (h : p.1 = circle.point ∨ p.2 = X.point) :
      G p = (suspension X).point := by
    apply suspMk_eq_point
    rcases h with h|h
    · exact or_assoc.mp (Or.inl ((hb _).mp ((hs _).trans h)))
    · exact .inr (.inr h)
  have gq (t : I) (x : X) : G (q t,x) = suspMk X t x := by
    rcases hf _ _ (hs (q t)) with h|h
    · exact congrArg (fun r => suspMk X r x) h
    · have k := (hs (q t)).symm.trans h
      exact (hg _ (.inl k)).trans (suspMk_eq_point (or_assoc.mp (.inl ((hb t).mp k)))).symm
  have hi : UCompactlyGeneratedSpace.{u} I := by
    let e : ULift.{u} I ≃ₜ I := Homeomorph.ulift
    exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  have cg : Continuous (X := product circle X) G := by
    refine continuous_kprod_lift_left (B := X) (f := G) hq ?_
    exact fromK ((continuous_suspMk X).congr fun p => (gq p.1 p.2).symm)
  let L : smash circle X → suspension X :=
    Quot.lift G (fun p r h => (hg p h.1).trans (hg r h.2).symm)
  have cl : Continuous L := (smashQ circle X).continuous_iff.mpr cg
  have l : Function.LeftInverse L F := by
    intro z
    induction z using Quot.inductionOn with
    | h p => exact gq p.1 p.2
  have r : Function.RightInverse L F := by
    intro z
    obtain ⟨⟨a,x⟩,rfl⟩ := (smashQ circle X).surjective z
    exact congrArg (fun b => smashPoint circle X b x) (hs a)
  exact ⟨⟨⟨F,L,l,r⟩,F.hom.continuous,cl⟩,F.point_eq,fun _ _ => rfl⟩

open Set
private theorem diskChange (n : ℕ) :
    ∃ e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n),
      e '' Metric.ball 0 1 = OpenDisk n ∧ e '' Metric.closedBall 0 1 = Disk n ∧
      e '' Metric.sphere 0 1 = Sphere n := by
  let L := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let g := L.toHomeomorph
  let s := Metric.ball (0 : Fin n → ℝ) 1
  have hc : Convex ℝ (g '' s) := (convex_ball _ _).linear_image L.toLinearMap
  have ho : IsOpen s := Metric.isOpen_ball
  have hn : (interior (g '' s)).Nonempty := by
    rw [← g.image_interior,ho.interior_eq]
    exact (show s.Nonempty from ⟨0,Metric.mem_ball_self one_pos⟩).image _
  have hb : Bornology.IsBounded (g '' s) :=
    ((isCompact_closedBall (0 : Fin n → ℝ) 1).image g.continuous).isBounded.subset
      (image_mono Metric.ball_subset_closedBall)
  obtain ⟨h,a,b,c⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hb
  rw [← g.image_interior,ho.interior_eq] at a
  rw [← g.image_closure, show closure s = Metric.closedBall 0 1 from closure_ball _ one_ne_zero] at b
  rw [← g.image_frontier, show frontier s = Metric.sphere 0 1 from frontier_ball _ one_ne_zero] at c
  exact ⟨g.trans h, (image_image h g _).symm.trans a, (image_image h g _).symm.trans b,
    (image_image h g _).symm.trans c⟩

private theorem cellChart {X : Type u} [TopologicalSpace X] [CWStructure X]
    (n : ℕ) (i : Cell X n) :
    ∃ p : PartialEquiv (Fin n → ℝ) X,
      p.source = Metric.ball 0 1 ∧ ContinuousOn p (Metric.closedBall 0 1) ∧
      ContinuousOn p.symm p.target ∧ p '' Metric.ball 0 1 = openCell X n i ∧
      p '' Metric.closedBall 0 1 = closedCell X n i ∧
      MapsTo p (Metric.sphere 0 1) (skeletonLT X n) := by
  classical
  obtain ⟨e,ho,hc,hs⟩ := diskChange n
  let c := characteristic X n i
  let f (x : Fin n → ℝ) := if h : e x ∈ Disk n then c ⟨e x,h⟩ else c ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let g (x : X) := if h : x ∈ openCell X n i then
    e.symm ((cellHomeomorph (X := X) n i).symm ⟨x,h⟩).val else 0
  have fo (x) (hx : e x ∈ OpenDisk n) : f x = interiorMap X n i ⟨e x,hx⟩ := by
    unfold f
    rw [dite_eq_left (Metric.ball_subset_closedBall hx)]
    rfl
  have left (x) (hx : x ∈ Metric.ball (0 : Fin n → ℝ) 1) : g (f x) = x := by
    have h : e x ∈ OpenDisk n := ho ▸ mem_image_of_mem e hx
    have k : f x ∈ openCell X n i := ⟨_,(fo x h).symm⟩
    have m : (⟨f x,k⟩ : openCell X n i) = cellHomeomorph (X := X) n i ⟨e x,h⟩ := Subtype.ext (fo x h)
    unfold g
    rw [dite_eq_left k,m,Homeomorph.symm_apply_apply]
    exact e.symm_apply_apply x
  have im : f '' Metric.ball 0 1 = openCell X n i := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,(fo x (ho ▸ mem_image_of_mem e hx)).symm⟩
    · rintro ⟨⟨z,hz⟩,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (show z ∈ e '' Metric.ball 0 1 by rw [ho]; exact hz)
      exact ⟨x,hx,fo x hz⟩
  let p : PartialEquiv (Fin n → ℝ) X := {
    toFun := f
    invFun := g
    source := Metric.ball 0 1
    target := openCell X n i
    map_source' := fun x hx => im ▸ mem_image_of_mem f hx
    map_target' := by
      intro y hy
      rw [← im] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rwa [left x hx]
    left_inv' := left
    right_inv' := by
      intro y hy
      rw [← im] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rw [left x hx] }
  refine ⟨p,rfl,?_,?_,im,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have k (x : ↥(Metric.closedBall (0 : Fin n → ℝ) 1)) : e x ∈ Disk n :=
      hc ▸ mem_image_of_mem e x.property
    exact (c.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk k)).congr
      fun x => by change _ = f x; unfold f; rw [dite_eq_left (k x)]; rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (e.symm.continuous.comp (continuous_subtype_val.comp
      (cellHomeomorph (X := X) n i).symm.continuous)).congr fun x => by change _ = g x; unfold g; rw [dite_eq_left x.property]; rfl
  · change f '' _ = range c
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have k : e x ∈ Disk n := hc ▸ mem_image_of_mem e hx
      exact ⟨⟨_,k⟩,by unfold f; rw [dite_eq_left k]⟩
    · rintro ⟨⟨z,hz⟩,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (show z ∈ e '' Metric.closedBall 0 1 by rw [hc]; exact hz)
      exact ⟨x,hx,dite_eq_left hz⟩
  · intro x hx
    have k : e x ∈ Sphere n := hs ▸ mem_image_of_mem e hx
    change f x ∈ _
    unfold f
    rw [dite_eq_left (Metric.sphere_subset_closedBall k)]
    exact CWStructure.boundary_lands n i (mem_univ ⟨_,k⟩)

private theorem openSub {X : Type u} [TopologicalSpace X] [CWStructure X]
    (n : ℕ) (i : Cell X n) : openCell X n i ⊆ closedCell X n i := by
  rw [← P202.Topology.closureOpenCell]
  exact subset_closure

private theorem finiteBoundary {X : Type u} [TopologicalSpace X] [CWStructure X]
    (n : ℕ) (i : Cell X n) :
    ∃ F : ∀ m, Finset (Cell X m), closedCell X n i ∩ skeletonLT X n ⊆
      ⋃ (m : ℕ) (_ : m < n) (j ∈ F m), closedCell X m j := by
  classical
  obtain ⟨S,hS⟩ := CWStructure.closure_finite n i
  let F (m : ℕ) := S.preimage (Function.Embedding.sigmaMk (β := Cell X) m)
    (Function.Embedding.sigmaMk m).injective.injOn
  refine ⟨F,?_⟩
  rintro x ⟨hx,hk⟩
  obtain ⟨m,hk⟩ := mem_iUnion.mp hk
  obtain ⟨hm,hk⟩ := mem_iUnion.mp hk
  obtain ⟨j,hj⟩ := mem_iUnion.mp hk
  obtain ⟨d,hd⟩ := mem_iUnion.mp (hS hx)
  obtain ⟨hd,hxd⟩ := mem_iUnion.mp hd
  have he : d = ⟨m,j⟩ := by
    by_contra h
    exact Set.disjoint_left.mp (CWStructure.disjoint_interiors (mem_univ d)
      (mem_univ ⟨m,j⟩) h) hxd hj
  subst d
  have hjF : j ∈ F m := Finset.mem_preimage.mpr hd
  exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr ⟨j,
    mem_iUnion.mpr ⟨hjF,openSub m j hj⟩⟩⟩⟩

theorem cwComparison_conditional : SpaceBridge.cwComparison.{u} := by
  classical
  intro X C
  let : CWStructure X := C.val
  choose p hs hc hi ho hcl hm using (cellChart (X := X))
  let D : CWComplex (univ : Set X) := by
    refine Topology.CWComplex.mk (Cell X) p hs hc hi ?_ ?_ ?_ ?_
    · simp_rw [ho]
      exact CWStructure.disjoint_interiors
    · intro n i
      obtain ⟨F,hF⟩ := finiteBoundary n i
      refine ⟨F,?_⟩
      simp_rw [hcl]
      intro x hx
      apply hF
      exact ⟨by rw [← hcl]; exact mem_image_of_mem _ (Metric.sphere_subset_closedBall hx),
        hm n i hx⟩
    · intro A _ h
      simp_rw [hcl] at h
      apply (CWStructure.weak_topology A).mpr
      intro n i
      have he : characteristic X n i ⁻¹' A =
          characteristic X n i ⁻¹' (A ∩ closedCell X n i) := by
        ext x
        exact ⟨fun hx => ⟨hx,⟨x,rfl⟩⟩, fun hx => hx.1⟩
      rw [he]
      exact (h n i).preimage (characteristic X n i).continuous
    · simp_rw [hcl]
      refine univ_subset_iff.mp ?_
      rw [← CWStructure.cover (X := X)]
      exact iUnion_mono fun n => iUnion_mono fun i => openSub n i
  have op (n : ℕ) (i : Cell X n) :
      RelCWComplex.openCell (C := (univ : Set X)) n i = openCell X n i := ho n i
  refine ⟨D,?_,⟨fun n => Equiv.refl _,fun n i => ⟨ho n i,hcl n i⟩⟩,?_,?_⟩
  · refine ⟨?_,rfl⟩
    obtain ⟨i,h⟩ := C.property
    exact ⟨i, (op 0 i).symm ▸ h⟩
  · intro n
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
    simp only [Nat.cast_lt, op, skeletonLT]
    rfl
  · intro A
    refine ⟨⟨A.val.carrier,A.val.cells,P202.Topology.subcomplexClosed A.val,?_⟩,rfl,A.property⟩
    rw [empty_union]
    exact iUnion_congr fun n => iUnion_congr fun j => op n j.val

end IndexGeometry.TOP05

universe v8_closure_fcef5759afe87695_u0
theorem _root_.«IndexGeometry».«TOP05».«cubicalComparison» : _root_.«IndexGeometry».«TOP05».«SpaceBridge».«cubicalComparison».{v8_closure_fcef5759afe87695_u0} :=
  @_root_.«IndexGeometry».«TOP05».«cubicalComparison_conditional».{v8_closure_fcef5759afe87695_u0}
theorem _root_.«IndexGeometry».«TOP05».«cwComparison» : _root_.«IndexGeometry».«TOP05».«SpaceBridge».«cwComparison».{v8_closure_fcef5759afe87695_u0} :=
  @_root_.«IndexGeometry».«TOP05».«cwComparison_conditional».{v8_closure_fcef5759afe87695_u0}
theorem _root_.«IndexGeometry».«TOP05».«exponentialLaw» : _root_.«IndexGeometry».«TOP05».«SpaceBridge».«exponentialLaw».{v8_closure_fcef5759afe87695_u0} :=
  @_root_.«IndexGeometry».«TOP05».«exponentialLaw_conditional».{v8_closure_fcef5759afe87695_u0}
theorem _root_.«IndexGeometry».«TOP05».«smashAdjunction» : _root_.«IndexGeometry».«TOP05».«SpaceBridge».«smashAdjunction».{v8_closure_fcef5759afe87695_u0} :=
  @_root_.«IndexGeometry».«TOP05».«smashAdjunction_conditional».{v8_closure_fcef5759afe87695_u0}
theorem _root_.«IndexGeometry».«TOP05».«sphereComparison» : _root_.«IndexGeometry».«TOP05».«SpaceBridge».«sphereComparison».{v8_closure_fcef5759afe87695_u0} :=
  @_root_.«IndexGeometry».«TOP05».«sphereComparison_conditional».{v8_closure_fcef5759afe87695_u0}
theorem _root_.«IndexGeometry».«TOP05».«suspensionComparison» : _root_.«IndexGeometry».«TOP05».«SpaceBridge».«suspensionComparison».{v8_closure_fcef5759afe87695_u0} :=
  @_root_.«IndexGeometry».«TOP05».«suspensionComparison_conditional».{v8_closure_fcef5759afe87695_u0}
