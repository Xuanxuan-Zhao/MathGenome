import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.MarkedLift
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible

set_option autoImplicit false

namespace Specs.Geo0702.Spin.CoverLift

open Set
open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.LieBracketData

universe u

/-- Open inverse branches, with smoothness in the specified maximal atlases. -/
def SmoothLocalInverse {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    {n m : ℕ} {a b : ModelKind} (S : SmoothManifold n a X) (T : SmoothManifold m b Z)
    (f : X → Z) : Prop :=
  ∀ x, ∃ e : OpenPartialHomeomorph X Z, x ∈ e.source ∧ EqOn e f e.source ∧
    ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val e.symm e.target

variable {G H Y P Q : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
  {P₀ : PrincipalBundle H Y P}

/-- The right-equivariant product coordinates, including their base projection. -/
def CoordinateLaws {K E : Type u} [Group K] [TopologicalSpace K] [TopologicalSpace E]
    (B : PrincipalBundle K Y E) (U : Set Y) (e : (B.proj ⁻¹' U) ≃ₜ U × K) : Prop :=
  (∀ p, (e p).1.val = B.proj p.val) ∧
  (∀ (p : B.proj ⁻¹' U) (g : K),
    (e ⟨B.action.act p.val g, by
      change B.proj (B.action.act p.val g) ∈ U
      rw [B.proj_act]
      exact p.property⟩).2 = (e p).2 * g)

def markInCoordinates (L : MarkedLift κ P₀ Q) (U : Set Y) :
    (L.bundle.proj ⁻¹' U) → (P₀.proj ⁻¹' U) :=
  fun q => ⟨L.mark q.val, by
    change P₀.proj (L.mark q.val) ∈ U
    rw [L.over_base]
    exact q.property⟩

def localProductType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
    {P₀ : PrincipalBundle H Y P},
  ∀ (L : MarkedLift κ P₀ Q) (y : Y),
    ∃ (U : Set Y) (_ : IsOpen U) (_ : y ∈ U)
      (e : (L.bundle.proj ⁻¹' U) ≃ₜ U × G) (f : (P₀.proj ⁻¹' U) ≃ₜ U × H),
      CoordinateLaws L.bundle U e ∧ CoordinateLaws P₀ U f ∧
      ∀ q, f (markInCoordinates L U q) = ((e q).1, κ (e q).2)

/-- A degree-two covering has evenly covered neighborhoods with two sheets. -/
def doubleCoverType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
    {P₀ : PrincipalBundle H Y P},
  ∀ (L : MarkedLift κ P₀ Q),
    (∀ h : H, IsEvenlyCovered κ h (Fin 2)) →
    Function.Surjective L.mark ∧ ∀ p : P, IsEvenlyCovered L.mark p (Fin 2)

def localSectionLiftType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
    {P₀ : PrincipalBundle H Y P},
  ∀ (L : MarkedLift κ P₀ Q),
    (∀ h : H, IsEvenlyCovered κ h (Fin 2)) →
    ∀ (U : Set Y), IsOpen U →
      ∀ (s : C(U, P)), (∀ x, P₀.proj (s x) = x.val) →
        ∀ (x : U) (q : Q), L.mark q = s x →
          ∃ (V : Set Y) (_ : IsOpen V) (hx : x.val ∈ V) (h : V ⊆ U)
            (t : C(V, Q)), t ⟨x.val, hx⟩ = q ∧
              ∀ v : V, L.mark (t v) = s (inclusion h v) ∧ L.bundle.proj (t v) = v.val

def contractibleSectionLiftType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
    {P₀ : PrincipalBundle H Y P},
  ∀ (L : MarkedLift κ P₀ Q),
    (∀ h : H, IsEvenlyCovered κ h (Fin 2)) →
    ∀ (U : Set Y), IsOpen U → ∀ [ContractibleSpace U] [LocallyPathConnectedSpace U],
      ∀ (s : C(U, P)), (∀ x, P₀.proj (s x) = x.val) →
        ∀ (x : U) (q : Q), L.mark q = s x →
          ∃! t : C(U, Q), t x = q ∧
            (∀ v : U, L.mark (t v) = s v ∧ L.bundle.proj (t v) = v.val)

def smoothLocalProductType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
    {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P},
  ∀ (L : SmoothMarkedLift κ Pₛ LG GG Q) (y : Y),
    ∃ (U : Set Y) (hU : IsOpen U) (_ : y ∈ U)
      (e : (L.bundle.proj ⁻¹' U) ≃ₜ U × G) (f : (Pₛ.proj ⁻¹' U) ≃ₜ U × H)
      (A : PrincipalProduct (c := productKind n a d .euclidean) (openManifold S U hU) LG)
      (B : PrincipalProduct (c := productKind n a r .euclidean) (openManifold S U hU) LH),
      let Q' := openManifold L.bundle.totalManifold _ (hU.preimage L.bundle.continuous_proj)
      let P' := openManifold Pₛ.totalManifold _ (hU.preimage Pₛ.continuous_proj)
      CoordinateLaws L.bundle.toPrincipalBundle U e ∧
      CoordinateLaws Pₛ.toPrincipalBundle U f ∧
      IsSmoothMap Q' A.manifold e ∧ IsSmoothMap A.manifold Q' e.symm ∧
      IsSmoothMap P' B.manifold f ∧ IsSmoothMap B.manifold P' f.symm ∧
      ∀ q, f (markInCoordinates L.toMarkedLift U q) = ((e q).1, κ (e q).2)

def smoothLocalInverseType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
    {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P},
  ∀ (L : SmoothMarkedLift κ Pₛ LG GG Q), SmoothLocalInverse LG LH κ →
    SmoothLocalInverse L.bundle.totalManifold Pₛ.totalManifold L.mark

def smoothLocalSectionLiftType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
    {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P},
  ∀ (L : SmoothMarkedLift κ Pₛ LG GG Q), SmoothLocalInverse LG LH κ →
    (∀ h : H, IsEvenlyCovered κ h (Fin 2)) →
    ∀ (U : Set Y) (hU : IsOpen U) (s : C(U, P)),
      IsSmoothMap (openManifold S U hU) Pₛ.totalManifold s →
      (∀ x, Pₛ.proj (s x) = x.val) →
      ∀ (x : U) (q : Q), L.mark q = s x →
        ∃ (V : Set Y) (hV : IsOpen V) (hx : x.val ∈ V) (h : V ⊆ U)
          (t : C(V, Q)), t ⟨x.val, hx⟩ = q ∧
            IsSmoothMap (openManifold S V hV) L.bundle.totalManifold t ∧
            ∀ v : V, L.mark (t v) = s (inclusion h v) ∧ L.bundle.proj (t v) = v.val

def smoothContractibleSectionLiftType : Prop :=
  ∀ {G H Y P Q : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
    {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
    {Pₛ : SmoothPrincipalBundle S LH HH P},
  ∀ (L : SmoothMarkedLift κ Pₛ LG GG Q), SmoothLocalInverse LG LH κ →
    (∀ h : H, IsEvenlyCovered κ h (Fin 2)) →
    ∀ (U : Set Y) (hU : IsOpen U) [ContractibleSpace U] [LocallyPathConnectedSpace U]
      (s : C(U, P)), IsSmoothMap (openManifold S U hU) Pₛ.totalManifold s →
      (∀ x, Pₛ.proj (s x) = x.val) →
      ∀ (x : U) (q : Q), L.mark q = s x →
        ∃! t : C(U, Q), t x = q ∧
          IsSmoothMap (openManifold S U hU) L.bundle.totalManifold t ∧
          (∀ v : U, L.mark (t v) = s v ∧ L.bundle.proj (t v) = v.val)

end Specs.Geo0702.Spin.CoverLift
