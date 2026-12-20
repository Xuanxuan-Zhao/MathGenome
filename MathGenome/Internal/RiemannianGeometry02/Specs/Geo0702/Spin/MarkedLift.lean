import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

/-! Lifts of a principal right bundle through a homomorphism of structure groups. -/

set_option autoImplicit false

noncomputable section
namespace Specs.Geo0702.Spin.Lifts

open Specs.Geo0702.Core.Principal
open _root_.SmoothManifolds (ModelKind manifoldContDiff_comp)
open _root_.SmoothManifolds.ProductData (productKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData _root_.SmoothManifolds.LieBracketData

universe u

variable {G H Y P Q R N : Type u}
  [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  [TopologicalSpace N]

/-- This is a marking over the identity of the base. Its extension of structure
group is the canonical map induced by `(q,h) ↦ j(q)h`. -/
structure MarkedLift (κ : G →* H) (P₀ : PrincipalBundle H Y P) (Q : Type u)
    [TopologicalSpace Q] where
  bundle : PrincipalBundle G Y Q
  continuous_hom : Continuous κ
  mark : Q → P
  continuous_mark : Continuous mark
  over_base : ∀ q, P₀.proj (mark q) = bundle.proj q
  equivariant : ∀ q g, mark (bundle.action.act q g) = P₀.action.act (mark q) (κ g)

variable {κ : G →* H} {P₀ : PrincipalBundle H Y P}

/-- Left multiplication through the indicated homomorphism. -/
def extensionAction (κ : G →* H) : G →* Equiv.Perm H where
  toFun g := Equiv.mulLeft (κ g)
  map_one' := by ext h; change κ 1 * h = h; rw [map_one, one_mul]
  map_mul' g k := by
    ext h
    change κ (g * k) * h = κ g * (κ k * h)
    rw [map_mul, mul_assoc]

def extensionRepresentation (L : MarkedLift κ P₀ Q) : ContinuousRepresentation G H where
  rep := extensionAction κ
  continuous_apply := by
    let := P₀.group_topology
    exact (L.continuous_hom.comp continuous_fst).mul continuous_snd

def extensionMap (L : MarkedLift κ P₀ Q) :
    AssociatedTotal L.bundle (extensionAction κ) → P :=
  Quotient.lift (fun z : Q × H => P₀.action.act (L.mark z.1) z.2) (by
    rintro x y ⟨g, hp, hh⟩
    change y.2 = κ g⁻¹ * x.2 at hh
    rw [hp, hh, L.equivariant, P₀.action.act_mul, ← mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, one_mul])

def extensionHomeomorphType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {κ : G →* H} {P₀ : PrincipalBundle H Y P}
    (L : MarkedLift κ P₀ Q),
    ∃ e : AssociatedTotal L.bundle (extensionAction κ) ≃ₜ P,
      (∀ q h, e (associatedMk L.bundle (extensionAction κ) q h) =
        P₀.action.act (L.mark q) h) ∧
      (∀ z, P₀.proj (e z) = associatedProj L.bundle (extensionAction κ) z) ∧
      (∀ q h k, e (associatedMk L.bundle (extensionAction κ) q (h * k)) =
        P₀.action.act (e (associatedMk L.bundle (extensionAction κ) q h)) k)

/-- The underlying isomorphism is equivariant, covers the identity, and commutes
with the maps to the fixed marked target. -/
structure MarkedIso (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
    extends PrincipalIso L.bundle L'.bundle where
  preserves_mark : ∀ q, L'.mark (toHomeomorph q) = L.mark q

def pullbackLift (L : MarkedLift κ P₀ Q) (f : N → Y) (hf : Continuous f) :
    MarkedLift κ (pullback P₀ f hf) (PullbackTotal L.bundle f) where
  bundle := pullback L.bundle f hf
  continuous_hom := L.continuous_hom
  mark z := ⟨(z.val.1, L.mark z.val.2), z.property.trans (L.over_base _).symm⟩
  continuous_mark :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (L.continuous_mark.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  over_base _ := rfl
  equivariant _ g := Subtype.ext (Prod.ext rfl (L.equivariant _ g))

def changeMarking {P' : PrincipalBundle H Y R}
    (L : MarkedLift κ P₀ Q) (e : PrincipalIso P₀ P') : MarkedLift κ P' Q where
  bundle := L.bundle
  continuous_hom := L.continuous_hom
  mark := e.toHomeomorph ∘ L.mark
  continuous_mark := e.toHomeomorph.continuous.comp L.continuous_mark
  over_base q := (e.over_base _).trans (L.over_base q)
  equivariant q g := (congrArg e.toHomeomorph (L.equivariant q g)).trans (e.equivariant _ _)

variable {K D : Type u} [Group K] [TopologicalSpace K] [TopologicalSpace D]

/-- When the target is the joint frame and determinant bundle, the homomorphism
uses both characters. The frame marking alone uses only `κ`. -/
abbrev JointMarkedLift (κ : G →* H) (χ : G →* K)
    (pairedTarget : PrincipalBundle (H × K) Y D) (Q : Type u) [TopologicalSpace Q] :=
  MarkedLift (κ.prod χ) pairedTarget Q

variable {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {Pₛ : SmoothPrincipalBundle S LH HH P}

/-- A lift in the smooth category uses the specified Lie-group and bundle atlases. -/
structure SmoothMarkedLift (κ : G →* H) (Pₛ : SmoothPrincipalBundle S LH HH P)
    (LG : SmoothManifold d .euclidean G) (GG : LieGroupStructure LG)
    (Q : Type u) [TopologicalSpace Q] where
  bundle : SmoothPrincipalBundle S LG GG Q
  smooth_hom : IsSmoothMap LG LH κ
  mark : Q → P
  continuous_mark : Continuous mark
  smooth_mark : IsSmoothMap bundle.totalManifold Pₛ.totalManifold mark
  over_base : ∀ q, Pₛ.proj (mark q) = bundle.proj q
  equivariant : ∀ q g, mark (bundle.action.act q g) = Pₛ.action.act (mark q) (κ g)

def SmoothMarkedLift.toMarkedLift (L : SmoothMarkedLift κ Pₛ LG GG Q) :
    MarkedLift κ Pₛ.toPrincipalBundle Q :=
  ⟨L.bundle.toPrincipalBundle, continuous_iff_continuousAt.mpr fun x => (L.smooth_hom x).1,
    L.mark, L.continuous_mark, L.over_base, L.equivariant⟩

structure SmoothMarkedIso (L : SmoothMarkedLift κ Pₛ LG GG Q)
    (L' : SmoothMarkedLift κ Pₛ LG GG R)
    extends MarkedIso L.toMarkedLift L'.toMarkedLift where
  smooth_toFun : IsSmoothMap L.bundle.totalManifold L'.bundle.totalManifold toHomeomorph
  smooth_invFun : IsSmoothMap L'.bundle.totalManifold L.bundle.totalManifold toHomeomorph.symm

/-- The frame isomorphism changes the marking by postcomposition in the smooth category. -/
def smoothChangeMarking {P' : SmoothPrincipalBundle S LH HH R}
    (L : SmoothMarkedLift κ Pₛ LG GG Q) (e : SmoothPrincipalIso Pₛ P') :
    SmoothMarkedLift κ P' LG GG Q where
  bundle := L.bundle
  smooth_hom := L.smooth_hom
  mark := e.toHomeomorph ∘ L.mark
  continuous_mark := e.toHomeomorph.continuous.comp L.continuous_mark
  over_base q := (e.over_base _).trans (L.over_base q)
  equivariant q g := (congrArg e.toHomeomorph (L.equivariant q g)).trans (e.equivariant _ _)
  smooth_mark := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    Pₛ.totalManifold.smoothStructure.property.1.1 _ _ L.smooth_mark e.smooth_toFun

/-- A smooth pullback uses the actual fibre products and the canonical marking
on their total spaces. -/
structure SmoothMarkedPullback {m : ℕ} {b : ModelKind} {T : SmoothManifold m b N}
    (L : SmoothMarkedLift κ Pₛ LG GG Q) (f : N → Y) (hf : Continuous f)
    (p : SmoothPrincipalPullback Pₛ T f hf) where
  q : SmoothPrincipalPullback L.bundle T f hf
  smooth_mark : IsSmoothMap q.bundle.totalManifold p.bundle.totalManifold
    (pullbackLift L.toMarkedLift f hf).mark

/-- The smooth lift on fibre products associated to the specified smooth pullback. -/
def SmoothMarkedPullback.lift {m : ℕ} {b : ModelKind} {T : SmoothManifold m b N}
    {L : SmoothMarkedLift κ Pₛ LG GG Q} {f : N → Y} {hf : Continuous f}
    {p : SmoothPrincipalPullback Pₛ T f hf}
    (F : SmoothMarkedPullback L f hf p) :
    SmoothMarkedLift κ p.bundle LG GG (PullbackTotal L.bundle.toPrincipalBundle f) where
  bundle := F.q.bundle
  smooth_hom := L.smooth_hom
  mark := (pullbackLift L.toMarkedLift f hf).mark
  continuous_mark := (pullbackLift L.toMarkedLift f hf).continuous_mark
  smooth_mark := F.smooth_mark
  over_base := by
    change ∀ z, p.bundle.toPrincipalBundle.proj _ = F.q.bundle.toPrincipalBundle.proj z
    rw [p.underlying, F.q.underlying]
    exact (pullbackLift L.toMarkedLift f hf).over_base
  equivariant := by
    change ∀ z g, (pullbackLift L.toMarkedLift f hf).mark (F.q.bundle.toPrincipalBundle.action.act z g) =
      p.bundle.toPrincipalBundle.action.act ((pullbackLift L.toMarkedLift f hf).mark z) (κ g)
    rw [p.underlying, F.q.underlying]
    exact (pullbackLift L.toMarkedLift f hf).equivariant

/-- Joint marking in the smooth category, with the paired target already
equipped with its principal product-group structure. -/
abbrev SmoothJointMarkedLift {k : ℕ}
    {LHK : SmoothManifold k .euclidean (H × K)} {HK : LieGroupStructure LHK}
    (κ : G →* H) (χ : G →* K) (pairedTarget : SmoothPrincipalBundle S LHK HK D)
    (LG : SmoothManifold d .euclidean G) (GG : LieGroupStructure LG)
    (Q : Type u) [TopologicalSpace Q] :=
  SmoothMarkedLift (κ.prod χ) pairedTarget LG GG Q

def smoothPullbackMarkProp {m : ℕ} {b : ModelKind} {T : SmoothManifold m b N}
    (L : SmoothMarkedLift κ Pₛ LG GG Q) (f : N → Y) (hf : Continuous f)
    (p : SmoothPrincipalPullback Pₛ T f hf) (q : SmoothPrincipalPullback L.bundle T f hf) : Prop :=
  IsSmoothMap q.bundle.totalManifold p.bundle.totalManifold
    (pullbackLift L.toMarkedLift f hf).mark

/-- The smooth structure on the extension quotient makes the quotient map
smooth with smooth local sections. These properties characterize smooth descent. -/
def smoothExtensionProp (L : SmoothMarkedLift κ Pₛ LG GG Q)
    (Z : PrincipalProduct (c := productKind (n + d) (productKind n a d .euclidean) r .euclidean)
      L.bundle.totalManifold LH) : Prop :=
  let B := L.bundle.toPrincipalBundle
  let A := Pₛ.toPrincipalBundle
  let X := AssociatedTotal B (extensionAction κ)
  let mk : Q × H → X := fun z => associatedMk B (extensionAction κ) z.1 z.2
  ∃ T : SmoothManifold (n + r) (productKind n a r .euclidean) X,
    ∃ e : X ≃ₜ P,
      (∀ z, e z = extensionMap L.toMarkedLift z) ∧
      (∀ z, A.proj (e z) = associatedProj B (extensionAction κ) z) ∧
      (∀ q h k, e (associatedMk B (extensionAction κ) q (h * k)) =
        A.action.act (e (associatedMk B (extensionAction κ) q h)) k) ∧
      IsSmoothMap T Pₛ.totalManifold e ∧
      IsSmoothMap Pₛ.totalManifold T e.symm ∧
      IsSmoothMap Z.manifold T mk ∧
      ∀ z : X, ∃ (U : Set X) (hU : IsOpen U), z ∈ U ∧
        ∃ s : U → Q × H, IsSmoothMap (openManifold T U hU) Z.manifold s ∧
          ∀ w, mk (s w) = w.val

def smoothPullbackMarkType : Prop :=
  ∀ {G H Y P Q N : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace N]
    {n d r m : ℕ} {a b : ModelKind} {S : SmoothManifold n a Y} {T : SmoothManifold m b N}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
    (L : SmoothMarkedLift κ Pₛ LG GG Q) (f : N → Y) (hf : Continuous f)
    (p : SmoothPrincipalPullback Pₛ T f hf) (q : SmoothPrincipalPullback L.bundle T f hf),
    smoothPullbackMarkProp L f hf p q

def smoothExtensionType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
    (L : SmoothMarkedLift κ Pₛ LG GG Q)
    (Z : PrincipalProduct (c := productKind (n + d) (productKind n a d .euclidean) r .euclidean)
      L.bundle.totalManifold LH),
    smoothExtensionProp L Z

/-- All total spaces in the fixed universe are allowed in the class of a lift. -/
structure LiftObject (κ : G →* H) (P₀ : PrincipalBundle H Y P) where
  Total : Type u
  topology : TopologicalSpace Total
  lift : @MarkedLift G H Y P _ _ _ _ _ _ κ P₀ Total topology

def MarkedIsoClass (κ : G →* H) (P₀ : PrincipalBundle H Y P) :=
  Quot (fun (L L' : LiftObject κ P₀) =>
    letI := L.topology
    letI := L'.topology
    Nonempty (MarkedIso L.lift L'.lift))

structure SmoothLiftObject (κ : G →* H) (Pₛ : SmoothPrincipalBundle S LH HH P)
    (LG : SmoothManifold d .euclidean G) (GG : LieGroupStructure LG) where
  Total : Type u
  topology : TopologicalSpace Total
  lift : @SmoothMarkedLift G H Y P _ _ _ _ _ _ n d r a S LH HH κ Pₛ LG GG Total topology

def SmoothMarkedIsoClass (κ : G →* H) (Pₛ : SmoothPrincipalBundle S LH HH P)
    (LG : SmoothManifold d .euclidean G) (GG : LieGroupStructure LG) :=
  Quot (fun (L L' : SmoothLiftObject κ Pₛ LG GG) =>
    letI := L.topology
    letI := L'.topology
    Nonempty (SmoothMarkedIso L.lift L'.lift))

abbrev MarkedLiftType := type_of% @MarkedLift
abbrev MarkedLiftValue : MarkedLiftType := @MarkedLift
abbrev extensionActionType := type_of% @extensionAction
abbrev extensionActionValue : extensionActionType := @extensionAction
abbrev extensionRepresentationType := type_of% @extensionRepresentation
abbrev extensionRepresentationValue : extensionRepresentationType := @extensionRepresentation
abbrev extensionMapType := type_of% @extensionMap
abbrev extensionMapValue : extensionMapType := @extensionMap
abbrev MarkedIsoType := type_of% @MarkedIso
abbrev MarkedIsoValue : MarkedIsoType := @MarkedIso
abbrev pullbackLiftType := type_of% @pullbackLift
abbrev pullbackLiftValue : pullbackLiftType := @pullbackLift
abbrev changeMarkingType := type_of% @changeMarking
abbrev changeMarkingValue : changeMarkingType := @changeMarking
abbrev JointMarkedLiftType := type_of% @JointMarkedLift
abbrev JointMarkedLiftValue : JointMarkedLiftType := @JointMarkedLift
abbrev SmoothMarkedLiftType := type_of% @SmoothMarkedLift
abbrev SmoothMarkedLiftValue : SmoothMarkedLiftType := @SmoothMarkedLift
abbrev SmoothMarkedLift_toMarkedLiftType := type_of% @SmoothMarkedLift.toMarkedLift
abbrev SmoothMarkedLift_toMarkedLiftValue : SmoothMarkedLift_toMarkedLiftType := @SmoothMarkedLift.toMarkedLift
abbrev SmoothJointMarkedLiftType := type_of% @SmoothJointMarkedLift
abbrev SmoothJointMarkedLiftValue : SmoothJointMarkedLiftType := @SmoothJointMarkedLift
abbrev SmoothMarkedIsoType := type_of% @SmoothMarkedIso
abbrev SmoothMarkedIsoValue : SmoothMarkedIsoType := @SmoothMarkedIso
abbrev smoothChangeMarkingType := type_of% @smoothChangeMarking
abbrev smoothChangeMarkingValue : smoothChangeMarkingType := @smoothChangeMarking
abbrev SmoothMarkedPullbackType := type_of% @SmoothMarkedPullback
abbrev SmoothMarkedPullbackValue : SmoothMarkedPullbackType := @SmoothMarkedPullback
abbrev SmoothMarkedPullback_liftType := type_of% @SmoothMarkedPullback.lift
abbrev SmoothMarkedPullback_liftValue : SmoothMarkedPullback_liftType := @SmoothMarkedPullback.lift
abbrev LiftObjectType := type_of% @LiftObject
abbrev LiftObjectValue : LiftObjectType := @LiftObject
abbrev MarkedIsoClassType := type_of% @MarkedIsoClass
abbrev MarkedIsoClassValue : MarkedIsoClassType := @MarkedIsoClass
abbrev SmoothLiftObjectType := type_of% @SmoothLiftObject
abbrev SmoothLiftObjectValue : SmoothLiftObjectType := @SmoothLiftObject
abbrev SmoothMarkedIsoClassType := type_of% @SmoothMarkedIsoClass
abbrev SmoothMarkedIsoClassValue : SmoothMarkedIsoClassType := @SmoothMarkedIsoClass

end Specs.Geo0702.Spin.Lifts
