import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverLift

set_option autoImplicit false

namespace Specs.Geo0702.Spin.SmoothCoverLift

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.CoverLift
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData

universe u

variable {G H Y P Q R : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {κ : G →* H} {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {Pₛ : SmoothPrincipalBundle S LH HH P}

def forgetObject (A : SmoothLiftObject κ Pₛ LG GG) :
    LiftObject κ Pₛ.toPrincipalBundle :=
  letI := A.topology
  ⟨A.Total, A.topology, A.lift.toMarkedLift⟩

/-- Forget the smooth atlases while retaining the map to the fixed target. -/
def forget :
    SmoothMarkedIsoClass κ Pₛ LG GG → MarkedIsoClass κ Pₛ.toPrincipalBundle :=
  Quot.map forgetObject (fun A B ⟨e⟩ => by
    letI := A.topology
    letI := B.topology
    exact ⟨e.toMarkedIso⟩)

abbrev ForgetType := type_of% @forget
abbrev ForgetValue : ForgetType := @forget

def SmoothModel : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q]
    {κ : G →* H} {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P},
  IsSmoothMap LG LH κ → SmoothLocalInverse LG LH κ →
    (∀ h : H, IsEvenlyCovered κ h (Fin 2)) →
    ∀ L : MarkedLift κ Pₛ.toPrincipalBundle Q,
      ∃ (R : Type u) (t : TopologicalSpace R),
        letI := t
        ∃ D : SmoothMarkedLift κ Pₛ LG GG R,
          Nonempty (MarkedIso L D.toMarkedLift)

def MarkedIsoSmooth : Prop :=
  ∀ {G H Y P Q R : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    {κ : G →* H} {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P},
  SmoothLocalInverse LG LH κ →
    ∀ (L : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothMarkedLift κ Pₛ LG GG R)
      (e : MarkedIso L.toMarkedLift D.toMarkedLift),
      IsSmoothMap L.bundle.totalManifold D.bundle.totalManifold e.toHomeomorph ∧
      IsSmoothMap D.bundle.totalManifold L.bundle.totalManifold e.toHomeomorph.symm

def ForgetBijective : Prop :=
  ∀ {G H Y P : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P]
    {κ : G →* H} {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P},
  IsSmoothMap LG LH κ → SmoothLocalInverse LG LH κ →
    (∀ h : H, IsEvenlyCovered κ h (Fin 2)) →
    Function.Bijective (forget (κ := κ) (Pₛ := Pₛ) (GG := GG))

end Specs.Geo0702.Spin.SmoothCoverLift
