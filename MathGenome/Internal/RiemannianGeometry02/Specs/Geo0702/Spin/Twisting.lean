import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.MarkedLift

/-! Twisting and difference of marked lifts through a locally split central extension. -/

set_option autoImplicit false

noncomputable section
namespace Specs.Geo0702.Spin.Twisting

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData

universe u

variable {G H K Y P Q R E F N : Type u}
  [Group G] [Group H] [CommGroup K] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace R] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace N]

def Central (ι : K →* G) : Prop := ∀ k g, ι k * g = g * ι k

/-- An exact central extension with its kernel given the subspace topology. -/
structure CentralKernel (ι : K →* G) (κ : G →* H) : Prop where
  group_topology : IsTopologicalGroup G
  central : Central ι
  embedded : Topology.IsEmbedding ι
  exactness : ∀ g, κ g = 1 ↔ ∃ k, ι k = g

def LocallySplit (κ : G →* H) : Prop :=
  ∀ h : H, ∃ (U : Set H), IsOpen U ∧ h ∈ U ∧
    ∃ s : U → G, Continuous s ∧ ∀ x, κ (s x) = x.val

/-- The fibre product carries the subspace topology. -/
abbrev FibrePairs {A B X : Type u} (p : A → X) (q : B → X) :=
  {z : A × B // p z.1 = q z.2}

section Orbit

variable {J X : Type u} [Group J]

def orbitSetoid (A : RightAction J X) : Setoid X where
  r x y := ∃ g, A.act x g = y
  iseqv := {
    refl x := ⟨1, A.act_one x⟩
    symm := by
      rintro x y ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [A.act_mul, mul_inv_cancel, A.act_one]⟩
    trans := by
      rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨g * h, (A.act_mul x g h).symm⟩ }

end Orbit

variable {κ : G →* H} {P₀ : PrincipalBundle H Y P}

/-- Anti-diagonal kernel action on pairs over the same base point. -/
def contractAction (ι : K →* G)
    (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E) :
    RightAction K (FibrePairs B.proj D.proj) where
  act z k := ⟨(B.action.act z.val.1 (ι k), D.action.act z.val.2 k⁻¹),
    (B.proj_act _ _).trans (z.property.trans (D.proj_act _ _).symm)⟩
  act_one z := Subtype.ext (Prod.ext
    (by change B.action.act z.val.1 (ι 1) = z.val.1; rw [map_one, B.action.act_one])
    (by change D.action.act z.val.2 (1 : K)⁻¹ = z.val.2; rw [inv_one, D.action.act_one]))
  act_mul z k l := Subtype.ext (Prod.ext
    (by
      change B.action.act (B.action.act z.val.1 (ι k)) (ι l) = B.action.act z.val.1 (ι (k * l))
      rw [B.action.act_mul, map_mul])
    (by
      change D.action.act (D.action.act z.val.2 k⁻¹) l⁻¹ = D.action.act z.val.2 (k * l)⁻¹
      rw [D.action.act_mul, mul_inv_rev, mul_comm k⁻¹ l⁻¹]))

/-- Contracted product. The right action on its classes comes from the first
coordinate. -/
abbrev ContractTotal (ι : K →* G)
    (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E) :=
  Quotient (orbitSetoid (contractAction ι B D))

def diagAction (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R) :
    RightAction G (FibrePairs L.mark L'.mark) where
  act z g := ⟨(L.bundle.action.act z.val.1 g, L'.bundle.action.act z.val.2 g), by
    change L.mark (L.bundle.action.act z.val.1 g) =
      L'.mark (L'.bundle.action.act z.val.2 g)
    rw [L.equivariant, L'.equivariant, z.property]⟩
  act_one z := Subtype.ext (Prod.ext (L.bundle.action.act_one _) (L'.bundle.action.act_one _))
  act_mul z g h := Subtype.ext (Prod.ext (L.bundle.action.act_mul _ _ _)
    (L'.bundle.action.act_mul _ _ _))

/-- Actual diagonal orbit space of the fibre product over the marked bundle. -/
abbrev DifferenceTotal (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R) :=
  Quotient (orbitSetoid (diagAction L L'))

variable (ι : K →* G)
variable (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E)

def contractMk (z : FibrePairs B.proj D.proj) : ContractTotal ι B D :=
  Quotient.mk _ z

/-- Equations on representatives fix the projection and the residual action. -/
def IsContract (A : PrincipalBundle G Y (ContractTotal ι B D)) : Prop :=
  (∀ z, A.proj (contractMk ι B D z) = B.proj z.val.1) ∧
  (∀ z g, A.action.act (contractMk ι B D z) g =
    contractMk ι B D ⟨(B.action.act z.val.1 g, z.val.2),
      (B.proj_act _ _).trans z.property⟩)

variable (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)

def differenceMk (z : FibrePairs L.mark L'.mark) : DifferenceTotal L L' :=
  Quotient.mk _ z

theorem kernel_maps_one (h : CentralKernel ι κ) (k : K) : κ (ι k) = 1 :=
  (h.exactness _).mpr ⟨k, rfl⟩

def IsDifference (h : CentralKernel ι κ)
    (A : PrincipalBundle K Y (DifferenceTotal L L')) : Prop :=
  (∀ z, A.proj (differenceMk L L' z) = L.bundle.proj z.val.1) ∧
  (∀ z k, A.action.act (differenceMk L L' z) k =
    differenceMk L L' ⟨(z.val.1, L'.bundle.action.act z.val.2 (ι k)), by
      change L.mark z.val.1 = L'.mark (L'.bundle.action.act z.val.2 (ι k))
      rw [L'.equivariant, kernel_maps_one ι h, P₀.action.act_one, z.property]⟩)

def IsTwist (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D)) : Prop :=
  IsContract ι L.bundle D A.bundle ∧ ∀ z, A.mark (contractMk ι L.bundle D z) = L.mark z.val.1

/-- For a fixed starting lift, the bundle-class relation given by twisting
has the difference bundle as its inverse. -/
def topologicalInverseProp (h : CentralKernel ι κ) (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D))
    (C : PrincipalBundle K Y (DifferenceTotal L L')) : Prop :=
  IsTwist ι D L A → IsDifference ι L L' h C →
    (Nonempty (MarkedIso A L') ↔ Nonempty (PrincipalIso D C))

structure BundleObject (K Y : Type u) [Group K] [TopologicalSpace K] [TopologicalSpace Y] where
  Total : Type u
  topology : TopologicalSpace Total
  bundle : @PrincipalBundle K Y Total _ _ _ topology

def BundleClass (K Y : Type u) [Group K] [TopologicalSpace K] [TopologicalSpace Y] :=
  Quot (fun (A B : BundleObject K Y) =>
    letI := A.topology
    letI := B.topology
    Nonempty (PrincipalIso A.bundle B.bundle))

def bundleClass (B : PrincipalBundle K Y E) : BundleClass K Y :=
  Quot.mk _ ⟨E, inferInstance, B⟩

def liftClass (L : MarkedLift κ P₀ Q) : MarkedIsoClass κ P₀ :=
  Quot.mk _ ⟨Q, inferInstance, L⟩

section Smooth

variable {n d r k m : ℕ} {a b : ModelKind} {S : SmoothManifold n a Y} {T : SmoothManifold m b N}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P}

/-- The kernel atlas is the embedded Lie subgroup atlas. The factorization
field is the smooth mapping property of that atlas. -/
structure SmoothCentralKernel (ι : K →* G) (κ : G →* H)
    (LK : SmoothManifold k .euclidean K) (LG : SmoothManifold d .euclidean G) : Prop
    extends CentralKernel ι κ where
  smooth_inclusion : IsSmoothMap LK LG ι
  smooth_factor : ∀ {X : Type u} [TopologicalSpace X] {j : ℕ} {c : ModelKind}
    {V : SmoothManifold j c X} {f : X → K}, IsSmoothMap V LG (ι ∘ f) → IsSmoothMap V LK f

def SmoothLocallySplit (κ : G →* H) (LG : SmoothManifold d .euclidean G)
    (LH : SmoothManifold r .euclidean H) : Prop :=
  ∀ h : H, ∃ (U : Set H) (hU : IsOpen U), h ∈ U ∧
    ∃ s : U → G, IsSmoothMap (openManifold LH U hU) LG s ∧ ∀ x, κ (s x) = x.val

variable (Bₛ : SmoothPrincipalBundle S LG GG Q) (Dₛ : SmoothPrincipalBundle S LK KK E)
  (Lₛ : SmoothMarkedLift κ Pₛ LG GG Q) (L'ₛ : SmoothMarkedLift κ Pₛ LG GG R)

/-- Smoothness of the residual bundle is specified using the local sections
of the contracted product induced by local sections of both factors. -/
def IsSmoothContract
    (A : SmoothPrincipalBundle S LG GG (ContractTotal ι Bₛ.toPrincipalBundle Dₛ.toPrincipalBundle)) :
    Prop :=
  IsContract ι Bₛ.toPrincipalBundle Dₛ.toPrincipalBundle A.toPrincipalBundle ∧
  ∀ (U : Set Y) (hU : IsOpen U) (q : U → Q) (e : U → E)
    (hq : ∀ x, Bₛ.proj (q x) = x.val) (he : ∀ x, Dₛ.proj (e x) = x.val),
    IsSmoothMap (openManifold S U hU) Bₛ.totalManifold q →
    IsSmoothMap (openManifold S U hU) Dₛ.totalManifold e →
    IsSmoothMap (openManifold S U hU) A.totalManifold
      (fun x => contractMk ι Bₛ.toPrincipalBundle Dₛ.toPrincipalBundle
        ⟨(q x, e x), (hq x).trans (he x).symm⟩)

def IsSmoothDifference (h : CentralKernel ι κ)
    (A : SmoothPrincipalBundle S LK KK (DifferenceTotal Lₛ.toMarkedLift L'ₛ.toMarkedLift)) : Prop :=
  IsDifference ι Lₛ.toMarkedLift L'ₛ.toMarkedLift h A.toPrincipalBundle ∧
  ∀ (U : Set Y) (hU : IsOpen U) (q : U → Q) (q' : U → R)
    (_hq : ∀ x, Lₛ.bundle.proj (q x) = x.val)
    (_hq' : ∀ x, L'ₛ.bundle.proj (q' x) = x.val)
    (hm : ∀ x, Lₛ.mark (q x) = L'ₛ.mark (q' x)),
    IsSmoothMap (openManifold S U hU) Lₛ.bundle.totalManifold q →
    IsSmoothMap (openManifold S U hU) L'ₛ.bundle.totalManifold q' →
    IsSmoothMap (openManifold S U hU) A.totalManifold
      (fun x => differenceMk Lₛ.toMarkedLift L'ₛ.toMarkedLift ⟨(q x, q' x), hm x⟩)

def IsSmoothTwist
    (A : SmoothMarkedLift κ Pₛ LG GG
      (ContractTotal ι Lₛ.bundle.toPrincipalBundle Dₛ.toPrincipalBundle)) : Prop :=
  IsSmoothContract ι Lₛ.bundle Dₛ A.bundle ∧
  ∀ z, A.mark (contractMk ι Lₛ.bundle.toPrincipalBundle Dₛ.toPrincipalBundle z) = Lₛ.mark z.val.1

def smoothInverseProp (h : CentralKernel ι κ)
    (A : SmoothMarkedLift κ Pₛ LG GG
      (ContractTotal ι Lₛ.bundle.toPrincipalBundle Dₛ.toPrincipalBundle))
    (C : SmoothPrincipalBundle S LK KK (DifferenceTotal Lₛ.toMarkedLift L'ₛ.toMarkedLift)) : Prop :=
  IsSmoothTwist ι Dₛ Lₛ A → IsSmoothDifference ι Lₛ L'ₛ h C →
    (Nonempty (SmoothMarkedIso A L'ₛ) ↔ Nonempty (SmoothPrincipalIso Dₛ C))

structure SmoothBundleObject (S : SmoothManifold n a Y) (LK : SmoothManifold k .euclidean K)
    (KK : LieGroupStructure LK) where
  Total : Type u
  topology : TopologicalSpace Total
  bundle : letI := topology; SmoothPrincipalBundle S LK KK Total

def SmoothBundleClass (S : SmoothManifold n a Y) (LK : SmoothManifold k .euclidean K)
    (KK : LieGroupStructure LK) :=
  Quot (fun (A B : SmoothBundleObject S LK KK) =>
    letI := A.topology
    letI := B.topology
    Nonempty (SmoothPrincipalIso A.bundle B.bundle))

def smoothBundleClass (B : SmoothPrincipalBundle S LK KK E) : SmoothBundleClass S LK KK :=
  Quot.mk _ ⟨E, inferInstance, B⟩

def smoothLiftClass (L : SmoothMarkedLift κ Pₛ LG GG Q) : SmoothMarkedIsoClass κ Pₛ LG GG :=
  Quot.mk _ ⟨Q, inferInstance, L⟩

end Smooth

def contractBundleType : Prop :=
  ∀ {G K Y Q E : Type u} [Group G] [TopologicalSpace G] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace E]
  (ι : K →* G), Central ι → Continuous ι →
  ∀ (B : PrincipalBundle G Y Q) (D : PrincipalBundle K Y E),
    ∃ A : PrincipalBundle G Y (ContractTotal ι B D), IsContract ι B D A

def twistBundleType : Prop :=
  ∀ {G H K Y P Q E : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (h : CentralKernel ι κ)
  (L : MarkedLift κ P₀ Q) (D : PrincipalBundle K Y E),
    ∃ A : MarkedLift κ P₀ (ContractTotal ι L.bundle D), IsTwist ι D L A

def differenceBundleType : Prop :=
  ∀ {G H K Y P Q R : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (h : CentralKernel ι κ) (split : LocallySplit κ)
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R),
    ∃ A : PrincipalBundle K Y (DifferenceTotal L L'), IsDifference ι L L' h A

def twistDifferenceType : Prop :=
  ∀ {G H K Y P Q R E : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (h : CentralKernel ι κ)
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
  (D : PrincipalBundle K Y E)
  (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D))
  (C : PrincipalBundle K Y (DifferenceTotal L L')),
    topologicalInverseProp ι D L L' h A C

def smoothContractBundleType : Prop :=
  ∀ {G K Y Q E : Type u} [Group G] [TopologicalSpace G] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace E]
  {n d k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LK : SmoothManifold k .euclidean K}
  {GG : LieGroupStructure LG} {KK : LieGroupStructure LK}
  (ι : K →* G), Central ι → IsSmoothMap LK LG ι →
  ∀ (B : SmoothPrincipalBundle S LG GG Q) (D : SmoothPrincipalBundle S LK KK E),
    ∃ A : SmoothPrincipalBundle S LG GG (ContractTotal ι B.toPrincipalBundle D.toPrincipalBundle),
      IsSmoothContract ι B D A

def smoothTwistBundleType : Prop :=
  ∀ {G H K Y P Q E : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  (ι : K →* G) (h : SmoothCentralKernel ι κ LK LG)
  (L : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E),
    ∃ A : SmoothMarkedLift κ Pₛ LG GG (ContractTotal ι L.bundle.toPrincipalBundle D.toPrincipalBundle),
      IsSmoothTwist ι D L A

def smoothDifferenceBundleType : Prop :=
  ∀ {G H K Y P Q R : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  (ι : K →* G) (h : SmoothCentralKernel ι κ LK LG) (split : SmoothLocallySplit κ LG LH)
  (L : SmoothMarkedLift κ Pₛ LG GG Q) (L' : SmoothMarkedLift κ Pₛ LG GG R),
    ∃ A : SmoothPrincipalBundle S LK KK (DifferenceTotal L.toMarkedLift L'.toMarkedLift),
      IsSmoothDifference ι L L' h.toCentralKernel A

def smoothTwistDifferenceType : Prop :=
  ∀ {G H K Y P Q R E : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace E]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  (ι : K →* G) (h : SmoothCentralKernel ι κ LK LG) (split : SmoothLocallySplit κ LG LH)
  (L : SmoothMarkedLift κ Pₛ LG GG Q) (L' : SmoothMarkedLift κ Pₛ LG GG R)
  (D : SmoothPrincipalBundle S LK KK E)
  (A : SmoothMarkedLift κ Pₛ LG GG (ContractTotal ι L.bundle.toPrincipalBundle D.toPrincipalBundle))
  (C : SmoothPrincipalBundle S LK KK (DifferenceTotal L.toMarkedLift L'.toMarkedLift)),
    smoothInverseProp ι D L L' h.toCentralKernel A C

def twistPullbackType : Prop :=
  ∀ {G H K Y P Q E N : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace N]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (h : CentralKernel ι κ)
  (L : MarkedLift κ P₀ Q) (D : PrincipalBundle K Y E)
  (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D)),
  IsTwist ι D L A →
  ∀ (f : N → Y) (hf : Continuous f)
    (A' : MarkedLift κ (pullback P₀ f hf)
      (ContractTotal ι (pullbackLift L f hf).bundle (pullback D f hf))),
    IsTwist ι (pullback D f hf) (pullbackLift L f hf) A' →
    Nonempty (MarkedIso A' (pullbackLift A f hf))

def differencePullbackType : Prop :=
  ∀ {G H K Y P Q R N : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace N]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (h : CentralKernel ι κ)
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
  (C : PrincipalBundle K Y (DifferenceTotal L L')),
  IsDifference ι L L' h C →
  ∀ (f : N → Y) (hf : Continuous f)
    (C' : PrincipalBundle K N (DifferenceTotal (pullbackLift L f hf) (pullbackLift L' f hf))),
    IsDifference ι (pullbackLift L f hf) (pullbackLift L' f hf) h C' →
    Nonempty (PrincipalIso C' (pullback C f hf))

def twistChangeMarkingType : Prop :=
  ∀ {G H K Y P Q E F : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace F]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (L : MarkedLift κ P₀ Q) (D : PrincipalBundle K Y E)
  {P' : PrincipalBundle H Y F} (e : PrincipalIso P₀ P')
  (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D))
  (A' : MarkedLift κ P' (ContractTotal ι (changeMarking L e).bundle D)),
  IsTwist ι D L A → IsTwist ι D (changeMarking L e) A' →
    Nonempty (MarkedIso A' (changeMarking A e))

def differenceChangeMarkingType : Prop :=
  ∀ {G H K Y P Q R F : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace F]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (h : CentralKernel ι κ)
  (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
  {P' : PrincipalBundle H Y F} (e : PrincipalIso P₀ P')
  (C : PrincipalBundle K Y (DifferenceTotal L L'))
  (C' : PrincipalBundle K Y (DifferenceTotal (changeMarking L e) (changeMarking L' e))),
  IsDifference ι L L' h C → IsDifference ι (changeMarking L e) (changeMarking L' e) h C' →
    Nonempty (PrincipalIso C' C)

def smoothTwistPullbackType : Prop :=
  ∀ {G H K Y P Q E N : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace N]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  {m : ℕ} {b : ModelKind} {T : SmoothManifold m b N}
  (ι : K →* G)
  (L : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
  (A : SmoothMarkedLift κ Pₛ LG GG (ContractTotal ι L.bundle.toPrincipalBundle D.toPrincipalBundle)),
  IsSmoothTwist ι D L A →
  ∀ (f : N → Y) (hf : Continuous f) (p : SmoothPrincipalPullback Pₛ T f hf)
    (q : SmoothMarkedPullback L f hf p) (d' : SmoothPrincipalPullback D T f hf)
    (t : SmoothMarkedPullback A f hf p)
    (A' : SmoothMarkedLift κ p.bundle LG GG
      (ContractTotal ι q.lift.bundle.toPrincipalBundle d'.bundle.toPrincipalBundle)),
    IsSmoothTwist ι d'.bundle q.lift A' → Nonempty (SmoothMarkedIso A' t.lift)

def smoothDifferencePullbackType : Prop :=
  ∀ {G H K Y P Q R N : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace N]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  {m : ℕ} {b : ModelKind} {T : SmoothManifold m b N}
  (ι : K →* G) (h : SmoothCentralKernel ι κ LK LG) (split : SmoothLocallySplit κ LG LH)
  (L : SmoothMarkedLift κ Pₛ LG GG Q) (L' : SmoothMarkedLift κ Pₛ LG GG R)
  (C : SmoothPrincipalBundle S LK KK (DifferenceTotal L.toMarkedLift L'.toMarkedLift)),
  IsSmoothDifference ι L L' h.toCentralKernel C →
  ∀ (f : N → Y) (hf : Continuous f) (p : SmoothPrincipalPullback Pₛ T f hf)
    (q : SmoothMarkedPullback L f hf p) (q' : SmoothMarkedPullback L' f hf p)
    (c : SmoothPrincipalPullback C T f hf)
    (C' : SmoothPrincipalBundle T LK KK (DifferenceTotal q.lift.toMarkedLift q'.lift.toMarkedLift)),
    IsSmoothDifference ι q.lift q'.lift h.toCentralKernel C' → Nonempty (SmoothPrincipalIso C' c.bundle)

def smoothTwistChangeMarkingType : Prop :=
  ∀ {G H K Y P Q E F : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace F]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  (ι : K →* G)
  (L : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
  {P' : SmoothPrincipalBundle S LH HH F} (e : SmoothPrincipalIso Pₛ P')
  (A : SmoothMarkedLift κ Pₛ LG GG (ContractTotal ι L.bundle.toPrincipalBundle D.toPrincipalBundle))
  (A' : SmoothMarkedLift κ P' LG GG
    (ContractTotal ι (smoothChangeMarking L e).bundle.toPrincipalBundle D.toPrincipalBundle)),
  IsSmoothTwist ι D L A → IsSmoothTwist ι D (smoothChangeMarking L e) A' →
    Nonempty (SmoothMarkedIso A' (smoothChangeMarking A e))

def smoothDifferenceChangeMarkingType : Prop :=
  ∀ {G H K Y P Q R F : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace F]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  (ι : K →* G) (h : SmoothCentralKernel ι κ LK LG) (split : SmoothLocallySplit κ LG LH)
  (L : SmoothMarkedLift κ Pₛ LG GG Q) (L' : SmoothMarkedLift κ Pₛ LG GG R)
  {P' : SmoothPrincipalBundle S LH HH F} (e : SmoothPrincipalIso Pₛ P')
  (C : SmoothPrincipalBundle S LK KK (DifferenceTotal L.toMarkedLift L'.toMarkedLift))
  (C' : SmoothPrincipalBundle S LK KK
    (DifferenceTotal (smoothChangeMarking L e).toMarkedLift (smoothChangeMarking L' e).toMarkedLift)),
  IsSmoothDifference ι L L' h.toCentralKernel C →
  IsSmoothDifference ι (smoothChangeMarking L e) (smoothChangeMarking L' e) h.toCentralKernel C' →
    Nonempty (SmoothPrincipalIso C' C)

def twistingTorsorType : Prop :=
  ∀ {G H K Y P : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P]
  {κ : G →* H} {P₀ : PrincipalBundle H Y P}
  (ι : K →* G) (h : CentralKernel ι κ) (split : LocallySplit κ),
  ∃ (g : CommGroup (BundleClass K Y)) (act : @MulAction (BundleClass K Y) (MarkedIsoClass κ P₀) g.toMonoid),
    (∀ {E F : Type u} [TopologicalSpace E] [TopologicalSpace F]
      (D₁ : PrincipalBundle K Y E) (D₂ : PrincipalBundle K Y F)
      (D₃ : PrincipalBundle K Y (ContractTotal (MonoidHom.id K) D₁ D₂)),
      IsContract (MonoidHom.id K) D₁ D₂ D₃ →
        bundleClass D₃ = g.mul (bundleClass D₁) (bundleClass D₂)) ∧
    (∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
      (L : MarkedLift κ P₀ Q) (D : PrincipalBundle K Y E)
      (A : MarkedLift κ P₀ (ContractTotal ι L.bundle D)),
      IsTwist ι D L A → liftClass A = act.smul (bundleClass D) (liftClass L)) ∧
    (∀ {Q R : Type u} [TopologicalSpace Q] [TopologicalSpace R]
      (L : MarkedLift κ P₀ Q) (L' : MarkedLift κ P₀ R)
      (C : PrincipalBundle K Y (DifferenceTotal L L')),
      IsDifference ι L L' h C →
        ∀ x, act.smul x (liftClass L) = liftClass L' ↔ x = bundleClass C) ∧
    ∀ a b, ∃! x, act.smul x a = b

def smoothTwistingTorsorType : Prop :=
  ∀ {G H K Y P : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace P]
  {n d r k : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {LK : SmoothManifold k .euclidean K} {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {KK : LieGroupStructure LK} {Pₛ : SmoothPrincipalBundle S LH HH P} {κ : G →* H}
  (ι : K →* G) (h : SmoothCentralKernel ι κ LK LG) (split : SmoothLocallySplit κ LG LH),
  ∃ (g : CommGroup (SmoothBundleClass S LK KK))
    (act : @MulAction (SmoothBundleClass S LK KK) (SmoothMarkedIsoClass κ Pₛ LG GG) g.toMonoid),
    (∀ {E F : Type u} [TopologicalSpace E] [TopologicalSpace F]
      (D₁ : SmoothPrincipalBundle S LK KK E) (D₂ : SmoothPrincipalBundle S LK KK F)
      (D₃ : SmoothPrincipalBundle S LK KK
        (ContractTotal (MonoidHom.id K) D₁.toPrincipalBundle D₂.toPrincipalBundle)),
      IsSmoothContract (MonoidHom.id K) D₁ D₂ D₃ →
        smoothBundleClass D₃ = g.mul (smoothBundleClass D₁) (smoothBundleClass D₂)) ∧
    (∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
      (L : SmoothMarkedLift κ Pₛ LG GG Q) (D : SmoothPrincipalBundle S LK KK E)
      (A : SmoothMarkedLift κ Pₛ LG GG (ContractTotal ι L.bundle.toPrincipalBundle D.toPrincipalBundle)),
      IsSmoothTwist ι D L A → smoothLiftClass A = act.smul (smoothBundleClass D) (smoothLiftClass L)) ∧
    (∀ {Q R : Type u} [TopologicalSpace Q] [TopologicalSpace R]
      (L : SmoothMarkedLift κ Pₛ LG GG Q) (L' : SmoothMarkedLift κ Pₛ LG GG R)
      (C : SmoothPrincipalBundle S LK KK (DifferenceTotal L.toMarkedLift L'.toMarkedLift)),
      IsSmoothDifference ι L L' h.toCentralKernel C →
        ∀ x, act.smul x (smoothLiftClass L) = smoothLiftClass L' ↔ x = smoothBundleClass C) ∧
    ∀ a b, ∃! x, act.smul x a = b

abbrev CentralKernelType := type_of% @CentralKernel
abbrev CentralKernelValue : CentralKernelType := @CentralKernel

abbrev LocallySplitType := type_of% @LocallySplit
abbrev LocallySplitValue : LocallySplitType := @LocallySplit

abbrev contractActionType := type_of% @contractAction
abbrev contractActionValue : contractActionType := @contractAction

abbrev ContractTotalType := type_of% @ContractTotal
abbrev ContractTotalValue : ContractTotalType := @ContractTotal

abbrev contractMkType := type_of% @contractMk
abbrev contractMkValue : contractMkType := @contractMk

abbrev DifferenceTotalType := type_of% @DifferenceTotal
abbrev DifferenceTotalValue : DifferenceTotalType := @DifferenceTotal

abbrev differenceMkType := type_of% @differenceMk
abbrev differenceMkValue : differenceMkType := @differenceMk

abbrev IsContractType := type_of% @IsContract
abbrev IsContractValue : IsContractType := @IsContract

abbrev IsTwistType := type_of% @IsTwist
abbrev IsTwistValue : IsTwistType := @IsTwist

abbrev IsDifferenceType := type_of% @IsDifference
abbrev IsDifferenceValue : IsDifferenceType := @IsDifference

abbrev BundleClassType := type_of% @BundleClass
abbrev BundleClassValue : BundleClassType := @BundleClass

abbrev SmoothCentralKernelType := type_of% @SmoothCentralKernel
abbrev SmoothCentralKernelValue : SmoothCentralKernelType := @SmoothCentralKernel

abbrev SmoothLocallySplitType := type_of% @SmoothLocallySplit
abbrev SmoothLocallySplitValue : SmoothLocallySplitType := @SmoothLocallySplit

abbrev IsSmoothContractType := type_of% @IsSmoothContract
abbrev IsSmoothContractValue : IsSmoothContractType := @IsSmoothContract

abbrev IsSmoothDifferenceType := type_of% @IsSmoothDifference
abbrev IsSmoothDifferenceValue : IsSmoothDifferenceType := @IsSmoothDifference

abbrev IsSmoothTwistType := type_of% @IsSmoothTwist
abbrev IsSmoothTwistValue : IsSmoothTwistType := @IsSmoothTwist

abbrev SmoothBundleClassType := type_of% @SmoothBundleClass
abbrev SmoothBundleClassValue : SmoothBundleClassType := @SmoothBundleClass

end Specs.Geo0702.Spin.Twisting
