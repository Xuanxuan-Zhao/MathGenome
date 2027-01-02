import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs Topology
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05
open Spaces SpaceBridge SuspLoop
open private family from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private compactlyGenerated_interval_prod from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem suspensionAdjunction : SuspLoop.adjunction.{u} := by
  intro X Y hx hy
  have hc : IsCGWH circle.{u} := by
    change IsCGWH (based (ULift.{u} (sphere 1)) _)
    unfold sphere
    exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{u} (ULift.{u} (P202.Cellular.Sphere 2))),
      weakHausdorff_of_t2 (A := ULift.{u} (P202.Cellular.Sphere 2))⟩
  obtain ⟨hm,e,he,_,hE⟩ := smashAdjunction X circle Y hx hc hy
  exact ⟨smash_isCGWH _ _ hc hx,hm,e,he,hE⟩

theorem suspensionHom : SuspLoop.suspensionHom.{u} := by
  intro X n
  let k : pi (n+1) X → pi (n+2) (suspension X) :=
    Quotient.map suspendLoop (fun _ _ h => suspendLoop_homotopic h)
  refine ⟨⟨⟨k,?_⟩,?_⟩,fun _ => rfl⟩
  · rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro v
    exact suspMk_eq_point (Or.inr (Or.inr rfl))
  · intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    let i : Fin (n+1) := 0
    exact (congrArg k (HomotopyGroup.mul_spec (i := i) (p := a) (q := b))).trans
      ((congrArg Quotient.mk' (suspendLoop_transAt i b a)).trans
        (HomotopyGroup.mul_spec (i := i.castSucc) (p := suspendLoop a) (q := suspendLoop b)).symm)

namespace Square
variable {X Y : BasedSpace.{u}}

private def target (X Y : BasedSpace.{u}) : BasedSpace.{u} :=
  letI : TopologicalSpace (BasedMap X Y) :=
    TopologicalSpace.induced BasedMap.hom (inferInstance : TopologicalSpace C(X,Y))
  based (BasedMap X Y) (BasedMap.const X Y)

private abbrev Sq := Fin 2 → I
private abbrev Loop (X Y : BasedSpace.{u}) := CubicalLoop 2 (target X Y)

private def pt (v : Sq) (x : X) : double X := suspMk _ (v 0) (suspMk X (v 1) x)

private theorem ptBase (v : Sq) (x : X) (h : v ∈ Cube.boundary (Fin 2) ∨ x = X.point) :
    pt v x = (double X).point := by
  rcases h with ⟨i,hi⟩|h
  · fin_cases i
    · exact suspMk_eq_point (hi.imp_right Or.inl)
    · exact suspMk_eq_point (.inr (.inr (suspMk_eq_point (hi.imp_right Or.inl))))
  · exact suspMk_eq_point (.inr (.inr (suspMk_eq_point (.inr (.inr h)))))

private theorem ptCont : Continuous (fun p : Sq × X => pt p.1 p.2) :=
  by
    have h (i : Fin 2) : Continuous (fun p : Sq × X => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have k : Continuous (fun p : Sq × X => suspMk X (p.1 1) p.2) :=
      (continuous_suspMk X).comp ((h 1).prodMk continuous_snd)
    exact (continuous_suspMk (suspension X)).comp ((h 0).prodMk k)

private def toCube (f : Maps (double X) Y) : Loop X Y := by
  let a (v : Sq) : BasedMap X Y := ⟨⟨fun x => f (pt v x),
    f.hom.continuous.comp (ptCont.comp (continuous_const.prodMk continuous_id))⟩,
    (congrArg f (ptBase v _ (.inr rfl))).trans f.point_eq⟩
  refine ⟨⟨a,continuous_induced_rng.mpr ?_⟩,fun v hv => BasedMap.ext fun x =>
    (congrArg f (ptBase v x (.inl hv))).trans f.point_eq⟩
  exact ContinuousMap.continuous_of_continuous_uncurry (f := fun v => (a v).hom)
    (f.hom.continuous.comp ptCont)

private def vec (s t : I) : Sq := ![s,t]

private theorem vecCont {A : Type*} [TopologicalSpace A] {s t : A → I}
    (hs : Continuous s) (ht : Continuous t) : Continuous (fun x => vec (s x) (t x)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hs
  · exact ht

private def ev (a : Loop X Y) (v : Sq) : BasedMap X Y := a v

private theorem edge (a : Loop X Y) (v : Sq) (h : v ∈ Cube.boundary (Fin 2)) (x : X) :
    ev a v x = Y.point :=
  congrArg (fun b : BasedMap X Y => b x) (GenLoop.boundary a v h)

-- Evaluate compact-open families by testing on compact Hausdorff probes.
private theorem evalCont {A : Type u} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {b : A → target X Y} {x : A → X} (hb : Continuous b) (hx : Continuous x) :
    Continuous fun p => (show BasedMap X Y from b p) (x p) := by
  have hc : Continuous (fun p => (show BasedMap X Y from b p).hom) :=
    continuous_induced_rng.mp hb
  apply continuous_from_uCompactlyGeneratedSpace
  intro K g
  let w : C(K,X) := ⟨_,hx.comp g.continuous⟩
  exact ((ContinuousMap.continuous_precomp (Z := Y) w).comp
    (hc.comp g.continuous)).eval continuous_id

private theorem sqQuot (X : BasedSpace.{u}) :
    IsQuotientMap (fun p : I × X => suspMk X p.1 p.2) := isQuotientMap_quot_mk

private def fromCube (hx : IsCGWH X) (a : Loop X Y) : Maps (double X) Y := by
  let := hx.1
  let : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
  let : UCompactlyGeneratedSpace.{u} (I × I × X) := compactlyGenerated_interval_prod
  have c : Continuous (fun p : I × I × X => ev a (vec p.1 p.2.1) p.2.2) :=
    evalCont (a.val.continuous.comp (vecCont continuous_fst continuous_snd.fst)) continuous_snd.snd
  let m (s : I) : BasedMap (suspension X) Y :=
    suspDesc ⟨fun p => ev a (vec s p.1) p.2,
      c.comp (continuous_const.prodMk continuous_id)⟩ (by
        rintro ⟨t,x⟩ h
        change t = 0 ∨ t = 1 ∨ x = X.point at h
        rcases or_assoc.mpr h with ht|rfl
        · exact edge a (vec s t) ⟨1,ht⟩ x
        · exact (ev a (vec s t)).point_eq)
  refine suspDesc ⟨fun p => m p.1 p.2, (sqQuot X).continuous_lift_prod_right c⟩ ?_
  rintro ⟨s,z⟩ h
  change s = 0 ∨ s = 1 ∨ z = (suspension X).point at h
  rcases or_assoc.mpr h with hs|rfl
  · obtain ⟨⟨t,x⟩,rfl⟩ := (sqQuot X).surjective z
    exact edge a (vec s t) ⟨0,hs⟩ x
  · exact (m s).point_eq

private theorem readBack (hx : IsCGWH X) (a : Loop X Y) (v : Sq) (x : X) :
    fromCube hx a (pt v x) = ev a v x := by
  have h : vec (v 0) (v 1) = v := by funext i; fin_cases i <;> rfl
  exact congrArg (fun w => ev a w x) h

private def equiv (hx : IsCGWH X) : Maps (double X) Y ≃ Loop X Y where
  toFun := toCube
  invFun := fromCube hx
  left_inv f := by
    apply BasedMap.ext
    intro z
    obtain ⟨⟨s,w⟩,rfl⟩ := (sqQuot (suspension X)).surjective z
    obtain ⟨⟨t,x⟩,rfl⟩ := (sqQuot X).surjective w
    rfl
  right_inv a := by
    apply GenLoop.ext
    intro v
    apply BasedMap.ext
    exact readBack hx a v

set_option maxHeartbeats 800000 in
private theorem hom (hx : IsCGWH X) (f g : Maps (double X) Y) :
    f.hom.HomotopicRel g.hom {(double X).point} ↔ GenLoop.Homotopic (toCube f) (toCube g) := by
  rw [family]
  constructor
  · rintro ⟨H,rfl,rfl,c⟩
    refine ⟨{ toFun := fun p => toCube (H p.1) p.2
              continuous_toFun := ?_
              map_zero_left := fun _ => rfl
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    · apply continuous_induced_rng.mpr
      apply ContinuousMap.continuous_of_continuous_uncurry
      have d : Continuous (fun p : (I × Sq) × X => pt p.1.2 p.2) :=
        ptCont.comp (continuous_fst.snd.prodMk continuous_snd)
      exact c.comp (continuous_fst.fst.prodMk d)
    · intro t v hv
      exact (GenLoop.boundary (toCube (H t)) v hv).trans
        (GenLoop.boundary (toCube (H 0)) v hv).symm
  · rintro ⟨H⟩
    let a (r : I) : Loop X Y := ⟨H.toHomotopy.curry r,fun v hv =>
      (H.eq_fst r hv).trans (GenLoop.boundary (toCube f) v hv)⟩
    have h0 : a 0 = toCube f := by
      apply GenLoop.ext
      exact H.apply_zero
    have h1 : a 1 = toCube g := by
      apply GenLoop.ext
      exact H.apply_one
    refine ⟨fun r => fromCube hx (a r), (congrArg (fromCube hx) h0).trans
      ((equiv hx).left_inv f), (congrArg (fromCube hx) h1).trans ((equiv hx).left_inv g), ?_⟩
    apply (sqQuot (suspension X)).continuous_lift_prod_right
    let := hx.1
    let : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
    let : UCompactlyGeneratedSpace.{u} (I × I × X) := compactlyGenerated_interval_prod
    let : UCompactlyGeneratedSpace.{u} (I × I × I × X) := compactlyGenerated_interval_prod
    have d : Continuous (fun p : I × I × I × X =>
        ev (a p.1) (vec p.2.1 p.2.2.1) p.2.2.2) :=
      evalCont (H.continuous.comp (continuous_fst.prodMk
        (vecCont continuous_snd.fst continuous_snd.snd.fst))) continuous_snd.snd.snd
    have k : Continuous (fun p : (I × I) × suspension X =>
        fromCube hx (a p.1.1) (suspMk _ p.1.2 p.2)) := by
      apply (sqQuot X).continuous_lift_prod_right
      exact d.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    have w : Continuous (fun p : I × I × suspension X => ((p.1,p.2.1),p.2.2)) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    exact k.comp w

private def classes (hx : IsCGWH X) :
    Classes (double X) Y ≃ pi 2 (target X Y) :=
  Quotient.congr (equiv hx) (hom hx)

end Square
open Square

theorem doubleSuspensionGroup : SuspLoop.pinchGroup.{u} := by
  intro X Y hx _
  let e : Classes (double X) Y ≃ pi 2 (target X Y) := classes hx
  refine ⟨e.commGroup,?_⟩
  intro f g
  let a := GenLoop.transAt 0 (toCube f) (toCube g)
  refine ⟨fromCube hx a,?_,?_⟩
  · apply e.injective
    change e (e.symm (rawClass (toCube f) * rawClass (toCube g))) =
      rawClass (toCube (fromCube hx a))
    have h : toCube (fromCube hx a) = a := (equiv hx).right_inv a
    rw [e.apply_symm_apply,h,mul_comm]
    exact HomotopyGroup.mul_spec
  · intro t z
    obtain ⟨⟨s,x⟩,rfl⟩ := (sqQuot X).surjective z
    change fromCube hx a (pt (vec t s) x) = _
    rw [readBack]
    let evaluate (b : target X Y) := (show BasedMap X Y from b) x
    let l := toCube f (Function.update (vec t s) 0 (Set.projIcc 0 1 zero_le_one (2 * t)))
    let r := toCube g (Function.update (vec t s) 0 (Set.projIcc 0 1 zero_le_one (2 * t - 1)))
    change evaluate (if (t : ℝ) ≤ 1 / 2 then l else r) =
      if (t : ℝ) ≤ 1 / 2 then evaluate l else evaluate r
    exact apply_ite evaluate _ _ _

end IndexGeometry.TOP05
