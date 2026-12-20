import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TwistingSmoothTorsor
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MarkedLift
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.MinimalAxioms

set_option autoImplicit false

noncomputable section
namespace Geo0702.Spin.TwistingSmoothTorsor

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.Twisting
open Specs.Geo0702.Spin.TwistingSmoothTorsor
open Geo0702.Spin.TwistingSmoothCoherence
open _root_.SmoothManifolds (ModelKind manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData

open private smoothComp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MarkedLift

universe u

variable {K Y E F : Type u} [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace F]
  {n k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}

private def principalRefl (B : SmoothPrincipalBundle S LK KK E) : SmoothPrincipalIso B B where
  toPrincipalIso := ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩
  smooth_toFun := manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1
  smooth_invFun := manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1

private abbrev bundleIsomorphic (B D : SmoothBundleObject S LK KK) : Prop :=
  letI := B.topology
  letI := D.topology
  Nonempty (SmoothPrincipalIso B.bundle D.bundle)

private theorem bundleIsomorphic_equivalence :
    Equivalence (bundleIsomorphic (S := S) (KK := KK)) := by
  constructor
  · intro B
    let := B.topology
    exact ⟨principalRefl B.bundle⟩
  · rintro B D ⟨e⟩
    let := B.topology
    let := D.topology
    refine ⟨⟨⟨e.toHomeomorph.symm, ?_, ?_⟩, e.smooth_invFun, e.smooth_toFun⟩⟩
    · intro x
      rw [← e.over_base (e.toHomeomorph.symm x), e.toHomeomorph.apply_symm_apply]
    · intro x g
      apply e.toHomeomorph.injective
      rw [e.toHomeomorph.apply_symm_apply, e.equivariant, e.toHomeomorph.apply_symm_apply]
  · rintro B D Fₛ ⟨e⟩ ⟨f⟩
    let := B.topology
    let := D.topology
    let := Fₛ.topology
    refine ⟨⟨⟨e.toHomeomorph.trans f.toHomeomorph, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro x
      exact (f.over_base _).trans (e.over_base x)
    · intro x g
      change f.toHomeomorph (e.toHomeomorph (B.bundle.action.act x g)) =
        Fₛ.bundle.action.act (f.toHomeomorph (e.toHomeomorph x)) g
      rw [e.equivariant, f.equivariant]
    · exact smoothComp (f := e.toHomeomorph) (g := f.toHomeomorph) e.smooth_toFun f.smooth_toFun
    · exact smoothComp (f := f.toHomeomorph.symm) (g := e.toHomeomorph.symm)
        f.smooth_invFun e.smooth_invFun

private theorem bundleClass_eq_iff (B : SmoothPrincipalBundle S LK KK E)
    (D : SmoothPrincipalBundle S LK KK F) :
    smoothBundleClass B = smoothBundleClass D ↔ Nonempty (SmoothPrincipalIso B D) :=
  ⟨fun eq => bundleIsomorphic_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact eq), fun iso => Quot.sound iso⟩

section KernelGroup

variable (contract : smoothContractBundleType.{u})

private def tensorBundle (B : SmoothPrincipalBundle S LK KK E)
    (D : SmoothPrincipalBundle S LK KK F) :
    SmoothPrincipalBundle S LK KK (ContractTotal (MonoidHom.id K) B.toPrincipalBundle D.toPrincipalBundle) :=
  (contract (MonoidHom.id K) mul_comm (manifoldContDiff_id _ _ LK.smoothStructure.property.1) B D).choose

private theorem tensorBundle_spec (B : SmoothPrincipalBundle S LK KK E)
    (D : SmoothPrincipalBundle S LK KK F) :
    IsSmoothContract (MonoidHom.id K) B D (tensorBundle contract B D) :=
  (contract (MonoidHom.id K) mul_comm
    (manifoldContDiff_id _ _ LK.smoothStructure.property.1) B D).choose_spec

private def tensor : SmoothBundleClass S LK KK → SmoothBundleClass S LK KK → SmoothBundleClass S LK KK := by
  refine Quot.lift₂ (r := bundleIsomorphic) (s := bundleIsomorphic)
    (fun (B D : SmoothBundleObject S LK KK) =>
      letI := B.topology
      letI := D.topology
      smoothBundleClass (tensorBundle contract B.bundle D.bundle)) ?_ ?_
  · rintro B D D' ⟨e⟩
    let := B.topology
    let := D.topology
    let := D'.topology
    exact Quot.sound (smoothContractCongr (MonoidHom.id K) B.bundle D.bundle B.bundle D'.bundle
      _ _ (principalRefl B.bundle) e (tensorBundle_spec contract _ _) (tensorBundle_spec contract _ _))
  · rintro B B' D ⟨e⟩
    let := B.topology
    let := B'.topology
    let := D.topology
    exact Quot.sound (smoothContractCongr (MonoidHom.id K) B.bundle D.bundle B'.bundle D.bundle
      _ _ e (principalRefl D.bundle) (tensorBundle_spec contract _ _) (tensorBundle_spec contract _ _))

private theorem tensor_eq (B : SmoothPrincipalBundle S LK KK E)
    (D : SmoothPrincipalBundle S LK KK F)
    (A : SmoothPrincipalBundle S LK KK (ContractTotal (MonoidHom.id K) B.toPrincipalBundle D.toPrincipalBundle))
    (hA : IsSmoothContract (MonoidHom.id K) B D A) :
    tensor contract (smoothBundleClass B) (smoothBundleClass D) = smoothBundleClass A := by
  obtain ⟨e, _⟩ := smoothContractCompare (MonoidHom.id K) B D _ A (tensorBundle_spec contract B D) hA
  exact Quot.sound ⟨e⟩

private theorem tensor_assoc (x y z : SmoothBundleClass S LK KK) :
    tensor contract (tensor contract x y) z = tensor contract x (tensor contract y z) := by
  induction x, y, z using Quot.induction_on₃ with
  | _ B D Fₛ =>
    let := B.topology
    let := D.topology
    let := Fₛ.topology
    exact Quot.sound (smoothContractAssoc (MonoidHom.id K) B.bundle D.bundle Fₛ.bundle _ _ _ _
      (tensorBundle_spec contract _ _) (tensorBundle_spec contract _ _)
      (tensorBundle_spec contract _ _) (tensorBundle_spec contract _ _))

private theorem tensor_comm (x y : SmoothBundleClass S LK KK) :
    tensor contract x y = tensor contract y x := by
  induction x, y using Quot.induction_on₂ with
  | _ B D =>
    let := B.topology
    let := D.topology
    exact Quot.sound (smoothContractComm B.bundle D.bundle _ _
      (tensorBundle_spec contract _ _) (tensorBundle_spec contract _ _))

private def dual : SmoothBundleClass S LK KK → SmoothBundleClass S LK KK :=
  Quot.lift (r := bundleIsomorphic) (fun B =>
    letI := B.topology
    smoothBundleClass (smoothDualBundle B.bundle)) (by
      rintro B D ⟨e⟩
      let := B.topology
      let := D.topology
      obtain ⟨f, _⟩ := smoothDualCongr B.bundle D.bundle _ _ e
        (smoothDualBundle_spec B.bundle) (smoothDualBundle_spec D.bundle)
      exact Quot.sound ⟨f⟩)

@[instance_reducible] private def kernelClassGroup : CommGroup (SmoothBundleClass S LK KK) := by
  let unit := smoothUnitBundle S KK
  letI : Mul (SmoothBundleClass S LK KK) := ⟨tensor contract⟩
  letI : One (SmoothBundleClass S LK KK) := ⟨smoothBundleClass unit⟩
  letI : Inv (SmoothBundleClass S LK KK) := ⟨dual⟩
  have oneLaw (x : SmoothBundleClass S LK KK) : 1 * x = x := by
    change tensor contract (smoothBundleClass unit) x = x
    rw [tensor_comm]
    induction x using Quot.ind with
    | _ B =>
      let := B.topology
      exact Quot.sound (smoothContractUnit (MonoidHom.id K) B.bundle unit _
        (smoothUnitBundle_spec S KK) (tensorBundle_spec contract _ _))
  have invLaw (x : SmoothBundleClass S LK KK) : x⁻¹ * x = 1 := by
    induction x using Quot.ind with
    | _ B =>
      let := B.topology
      exact Quot.sound (smoothContractDual B.bundle (smoothDualBundle B.bundle) unit _
        (smoothDualBundle_spec B.bundle) (smoothUnitBundle_spec S KK) (tensorBundle_spec contract _ _))
  exact { Group.ofLeftAxioms (tensor_assoc contract) oneLaw invLaw with mul_comm := tensor_comm contract }

end KernelGroup

section ClassAction

variable {G H P Q R : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {d r : ℕ} {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  (twist : smoothTwistBundleType.{u}) (ι : K →* G) (h : SmoothCentralKernel ι κ LK LG)

private theorem liftClass_eq_iff (L : SmoothMarkedLift κ Pₛ LG GG Q)
    (L' : SmoothMarkedLift κ Pₛ LG GG R) :
    smoothLiftClass L = smoothLiftClass L' ↔ Nonempty (SmoothMarkedIso L L') :=
  Geo0702.SmoothLiftObject.isoClass_eq_iff ⟨Q, inferInstance, L⟩ ⟨R, inferInstance, L'⟩

private def twistLift (L : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E) :
    SmoothMarkedLift κ Pₛ LG GG (ContractTotal ι L.bundle.toPrincipalBundle D.toPrincipalBundle) :=
  (twist ι h L D).choose

private theorem twistLift_spec (L : SmoothMarkedLift κ Pₛ LG GG Q)
    (D : SmoothPrincipalBundle S LK KK E) : IsSmoothTwist ι D L (twistLift twist ι h L D) :=
  (twist ι h L D).choose_spec

private def classTwist :
    SmoothBundleClass S LK KK → SmoothMarkedIsoClass κ Pₛ LG GG → SmoothMarkedIsoClass κ Pₛ LG GG := by
  refine Quot.lift₂ (r := bundleIsomorphic) (s := Geo0702.SmoothLiftObject.Isomorphic)
    (fun (D : SmoothBundleObject S LK KK) (L : SmoothLiftObject κ Pₛ LG GG) =>
      letI := D.topology
      letI := L.topology
      smoothLiftClass (twistLift twist ι h L.lift D.bundle)) ?_ ?_
  · rintro D L L' ⟨e⟩
    let := D.topology
    let := L.topology
    let := L'.topology
    exact Quot.sound (smoothTwistCongr ι L.lift D.bundle L'.lift D.bundle _ _ e (principalRefl D.bundle)
      (twistLift_spec twist ι h _ _) (twistLift_spec twist ι h _ _))
  · rintro D D' L ⟨e⟩
    let := D.topology
    let := D'.topology
    let := L.topology
    exact Quot.sound (smoothTwistCongr ι L.lift D.bundle L.lift D'.bundle _ _
      (Geo0702.SmoothMarkedIso.refl L.lift) e
      (twistLift_spec twist ι h _ _) (twistLift_spec twist ι h _ _))

private theorem classTwist_eq (L : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
    (A : SmoothMarkedLift κ Pₛ LG GG (ContractTotal ι L.bundle.toPrincipalBundle D.toPrincipalBundle))
    (hA : IsSmoothTwist ι D L A) :
    classTwist twist ι h (smoothBundleClass D) (smoothLiftClass L) = smoothLiftClass A := by
  obtain ⟨e, _⟩ := smoothTwistCompare ι L D _ A (twistLift_spec twist ι h L D) hA
  exact Quot.sound ⟨e⟩

private theorem classTwist_assoc (contract : smoothContractBundleType.{u})
    (x y : SmoothBundleClass S LK KK) (z : SmoothMarkedIsoClass κ Pₛ LG GG) :
    classTwist twist ι h (tensor contract x y) z =
      classTwist twist ι h x (classTwist twist ι h y z) := by
  -- The inner twist contributes its kernel factor first to the contracted product.
  rw [tensor_comm]
  induction x, y, z using Quot.induction_on₃ with
  | _ D Fₛ L =>
    let := D.topology
    let := Fₛ.topology
    let := L.topology
    symm
    exact Quot.sound (smoothTwistAssoc ι L.lift Fₛ.bundle D.bundle _ _ _ _
      (twistLift_spec twist ι h _ _) (tensorBundle_spec contract _ _)
      (twistLift_spec twist ι h _ _) (twistLift_spec twist ι h _ _))

private theorem classTwist_unit (z : SmoothMarkedIsoClass κ Pₛ LG GG) :
    classTwist twist ι h (smoothBundleClass (smoothUnitBundle S KK)) z = z := by
  induction z using Quot.ind with
  | _ L =>
    let := L.topology
    exact Quot.sound (smoothTwistUnit ι L.lift _ _ (smoothUnitBundle_spec S KK)
      (twistLift_spec twist ι h L.lift (smoothUnitBundle S KK)))

private theorem classTwist_difference (inverse : smoothTwistDifferenceType.{u})
    (split : SmoothLocallySplit κ LG LH)
    (L : SmoothMarkedLift κ Pₛ LG GG Q) (L' : SmoothMarkedLift κ Pₛ LG GG R)
    (C : SmoothPrincipalBundle S LK KK (DifferenceTotal (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L)
      (Specs.Geo0702.Spin.Lifts.SmoothMarkedLift.toMarkedLift L')))
    (hC : IsSmoothDifference ι L L' h.toCentralKernel C) (x : SmoothBundleClass S LK KK) :
    classTwist twist ι h x (smoothLiftClass L) = smoothLiftClass L' ↔ x = smoothBundleClass C := by
  induction x using Quot.ind with
  | _ D =>
    let := D.topology
    let A := twistLift twist ι h L D.bundle
    change smoothLiftClass A = smoothLiftClass L' ↔ smoothBundleClass D.bundle = smoothBundleClass C
    rw [liftClass_eq_iff, bundleClass_eq_iff]
    exact inverse ι h split L L' D.bundle A C (twistLift_spec twist ι h L D.bundle) hC

end ClassAction

/-- Smooth kernel-bundle classes act freely and transitively on marked lifts whenever lifts exist. -/
theorem smoothTorsorOfConstructions : smoothTorsorOfConstructionsType.{u} := by
  intro contract twist difference inverse G H K Y P _ _ _ _ _ _ _ _ n d r k a S LG LH LK GG HH KK Pₛ κ ι h split
  let g := kernelClassGroup (S := S) (KK := KK) contract
  let act : @MulAction (SmoothBundleClass S LK KK) (SmoothMarkedIsoClass κ Pₛ LG GG) g.toMonoid :=
    { smul := classTwist twist ι h
      one_smul := classTwist_unit twist ι h
      mul_smul := classTwist_assoc twist ι h contract }
  refine ⟨g, act, ?_, ?_, ?_, ?_⟩
  · intro E F _ _ D₁ D₂ D₃ hD
    exact (tensor_eq contract D₁ D₂ D₃ hD).symm
  · intro Q E _ _ L D A hA
    exact (classTwist_eq twist ι h L D A hA).symm
  · intro Q R _ _ L L' C hC x
    exact classTwist_difference twist ι h inverse split L L' C hC x
  · intro x y
    induction x, y using Quot.induction_on₂ with
    | _ L L' =>
      let := L.topology
      let := L'.topology
      obtain ⟨C, hC⟩ := difference ι h split L.lift L'.lift
      have key := classTwist_difference twist ι h inverse split L.lift L'.lift C hC
      exact ⟨smoothBundleClass C, (key _).2 rfl, fun D hD => (key D).1 hD⟩

end Geo0702.Spin.TwistingSmoothTorsor
