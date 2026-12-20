import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Twisting

set_option autoImplicit false

namespace Specs.Geo0702.Spin.TwistingSmoothCoherence

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.Twisting
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData

universe u

variable {Y G H K P Q R E F : Type u}
  [TopologicalSpace Y] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [CommGroup K] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace R] [TopologicalSpace E] [TopologicalSpace F]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}

def IsSmoothUnit (T : SmoothPrincipalBundle S LK KK (Y × K)) : Prop :=
  (∀ p, T.proj p = p.1) ∧ (∀ p g, T.action.act p g = (p.1, p.2 * g)) ∧
    IsSmoothMap S T.totalManifold (fun y => (y, 1))

def IsSmoothDual (D D' : SmoothPrincipalBundle S LK KK E) : Prop :=
  (∀ p, D'.proj p = D.proj p) ∧ (∀ p g, D'.action.act p g = D.action.act p g⁻¹) ∧
    D'.totalManifold = D.totalManifold

def smoothUnitStatement : Prop :=
  ∀ {Y K : Type u}
    [TopologicalSpace Y] [CommGroup K] [TopologicalSpace K]
    {n k : ℕ} {a : ModelKind}
    (S : SmoothManifold n a Y)
    {LK : SmoothManifold k .euclidean K} (KK : LieGroupStructure LK),
    ∃ T : SmoothPrincipalBundle S LK KK (Y × K), IsSmoothUnit T

def smoothDualStatement : Prop :=
  ∀ {Y K E : Type u}
    [TopologicalSpace Y] [CommGroup K] [TopologicalSpace K] [TopologicalSpace E]
    {n k : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    (D : SmoothPrincipalBundle S LK KK E),
    ∃ D' : SmoothPrincipalBundle S LK KK E, IsSmoothDual D D'

def smoothDualCongrStatement : Prop :=
  ∀ {Y K E F : Type u}
    [TopologicalSpace Y] [CommGroup K] [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace F]
    {n k : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    (D : SmoothPrincipalBundle S LK KK E)
    (Fₛ : SmoothPrincipalBundle S LK KK F)
    (D' : SmoothPrincipalBundle S LK KK E) (F' : SmoothPrincipalBundle S LK KK F)
    (e : SmoothPrincipalIso D Fₛ),
    IsSmoothDual D D' → IsSmoothDual Fₛ F' →
    ∃ e' : SmoothPrincipalIso D' F', ∀ x, e'.toHomeomorph x = e.toHomeomorph x

abbrev SmoothContractTotal (ι : K →* G)
    (B : SmoothPrincipalBundle S LG GG Q) (D : SmoothPrincipalBundle S LK KK E) :=
  ContractTotal ι B.toPrincipalBundle D.toPrincipalBundle

def smoothContractCongrStatement : Prop :=
  ∀ {Y G K Q R E : Type u}
    [TopologicalSpace Y] [Group G] [TopologicalSpace G] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
    {n k d : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    {E' : Type u} [TopologicalSpace E']
    (ι : K →* G) (B : SmoothPrincipalBundle S LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
    (B' : SmoothPrincipalBundle S LG GG R) (D' : SmoothPrincipalBundle S LK KK E')
    (A : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι B D))
    (A' : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι B' D')),
    SmoothPrincipalIso B B' → SmoothPrincipalIso D D' →
    IsSmoothContract ι B D A → IsSmoothContract ι B' D' A' → Nonempty (SmoothPrincipalIso A A')

def smoothContractCompareStatement : Prop :=
  ∀ {Y G K Q E : Type u}
    [TopologicalSpace Y] [Group G] [TopologicalSpace G] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Q] [TopologicalSpace E]
    {n k d : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    (ι : K →* G)
    (B : SmoothPrincipalBundle S LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
    (A A' : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι B D)),
    IsSmoothContract ι B D A → IsSmoothContract ι B D A' →
    ∃ e : SmoothPrincipalIso A A', ∀ x, e.toHomeomorph x = x

def smoothContractAssocStatement : Prop :=
  ∀ {Y G K Q E F : Type u}
    [TopologicalSpace Y] [Group G] [TopologicalSpace G] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace F]
    {n k d : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    (ι : K →* G)
    (B : SmoothPrincipalBundle S LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
    (Fₛ : SmoothPrincipalBundle S LK KK F)
    (A : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι B D))
    (C : SmoothPrincipalBundle S LK KK (SmoothContractTotal (MonoidHom.id K) D Fₛ))
    (L : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι A Fₛ))
    (Rₛ : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι B C)),
    IsSmoothContract ι B D A → IsSmoothContract (MonoidHom.id K) D Fₛ C →
    IsSmoothContract ι A Fₛ L → IsSmoothContract ι B C Rₛ → Nonempty (SmoothPrincipalIso L Rₛ)

def smoothContractCommStatement : Prop :=
  ∀ {Y K E F : Type u}
    [TopologicalSpace Y] [CommGroup K] [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace F]
    {n k : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    (D : SmoothPrincipalBundle S LK KK E)
    (Fₛ : SmoothPrincipalBundle S LK KK F)
    (A : SmoothPrincipalBundle S LK KK (SmoothContractTotal (MonoidHom.id K) D Fₛ))
    (A' : SmoothPrincipalBundle S LK KK (SmoothContractTotal (MonoidHom.id K) Fₛ D)),
    IsSmoothContract (MonoidHom.id K) D Fₛ A →
    IsSmoothContract (MonoidHom.id K) Fₛ D A' → Nonempty (SmoothPrincipalIso A A')

def smoothContractUnitStatement : Prop :=
  ∀ {Y G K Q : Type u}
    [TopologicalSpace Y] [Group G] [TopologicalSpace G] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Q]
    {n k d : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    (ι : K →* G) (B : SmoothPrincipalBundle S LG GG Q)
    (T : SmoothPrincipalBundle S LK KK (Y × K))
    (A : SmoothPrincipalBundle S LG GG (SmoothContractTotal ι B T)),
    IsSmoothUnit T → IsSmoothContract ι B T A → Nonempty (SmoothPrincipalIso A B)

def smoothContractDualStatement : Prop :=
  ∀ {Y K E : Type u}
    [TopologicalSpace Y] [CommGroup K] [TopologicalSpace K] [TopologicalSpace E]
    {n k : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    (D D' : SmoothPrincipalBundle S LK KK E)
    (T : SmoothPrincipalBundle S LK KK (Y × K))
    (A : SmoothPrincipalBundle S LK KK (SmoothContractTotal (MonoidHom.id K) D' D)),
    IsSmoothDual D D' → IsSmoothUnit T →
    IsSmoothContract (MonoidHom.id K) D' D A → Nonempty (SmoothPrincipalIso A T)

def smoothTwistCongrStatement : Prop :=
  ∀ {Y G H K P Q R E : Type u}
    [TopologicalSpace Y] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
    {n k d r : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    {LH : SmoothManifold r .euclidean H} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
    {E' : Type u} [TopologicalSpace E']
    (ι : K →* G) (B : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
    (B' : SmoothMarkedLift κ Pₛ LG GG R) (D' : SmoothPrincipalBundle S LK KK E')
    (A : SmoothMarkedLift κ Pₛ LG GG (SmoothContractTotal ι B.bundle D))
    (A' : SmoothMarkedLift κ Pₛ LG GG (SmoothContractTotal ι B'.bundle D')),
    SmoothMarkedIso B B' → SmoothPrincipalIso D D' →
    IsSmoothTwist ι D B A → IsSmoothTwist ι D' B' A' → Nonempty (SmoothMarkedIso A A')

def smoothTwistCompareStatement : Prop :=
  ∀ {Y G H K P Q E : Type u}
    [TopologicalSpace Y] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E]
    {n k d r : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    {LH : SmoothManifold r .euclidean H} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
    (ι : K →* G)
    (B : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
    (A A' : SmoothMarkedLift κ Pₛ LG GG (SmoothContractTotal ι B.bundle D)),
    IsSmoothTwist ι D B A → IsSmoothTwist ι D B A' →
    ∃ e : SmoothMarkedIso A A', ∀ x, e.toHomeomorph x = x

def smoothTwistAssocStatement : Prop :=
  ∀ {Y G H K P Q E F : Type u}
    [TopologicalSpace Y] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace F]
    {n k d r : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    {LH : SmoothManifold r .euclidean H} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
    (ι : K →* G)
    (B : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
    (Fₛ : SmoothPrincipalBundle S LK KK F)
    (A : SmoothMarkedLift κ Pₛ LG GG (SmoothContractTotal ι B.bundle D))
    (C : SmoothPrincipalBundle S LK KK (SmoothContractTotal (MonoidHom.id K) D Fₛ))
    (L : SmoothMarkedLift κ Pₛ LG GG (SmoothContractTotal ι A.bundle Fₛ))
    (Rₛ : SmoothMarkedLift κ Pₛ LG GG (SmoothContractTotal ι B.bundle C)),
    IsSmoothTwist ι D B A → IsSmoothContract (MonoidHom.id K) D Fₛ C →
    IsSmoothTwist ι Fₛ A L → IsSmoothTwist ι C B Rₛ → Nonempty (SmoothMarkedIso L Rₛ)

def smoothTwistUnitStatement : Prop :=
  ∀ {Y G H K P Q : Type u}
    [TopologicalSpace Y] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Q]
    {n k d r : ℕ} {a : ModelKind}
    {S : SmoothManifold n a Y}
    {LK : SmoothManifold k .euclidean K} {KK : LieGroupStructure LK}
    {LG : SmoothManifold d .euclidean G} {GG : LieGroupStructure LG}
    {LH : SmoothManifold r .euclidean H} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
    (ι : K →* G) (B : SmoothMarkedLift κ Pₛ LG GG Q)
    (T : SmoothPrincipalBundle S LK KK (Y × K))
    (A : SmoothMarkedLift κ Pₛ LG GG (SmoothContractTotal ι B.bundle T)),
    IsSmoothUnit T → IsSmoothTwist ι T B A → Nonempty (SmoothMarkedIso A B)

end Specs.Geo0702.Spin.TwistingSmoothCoherence
