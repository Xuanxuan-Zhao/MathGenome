import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Functor.Const

/-! # Integral local systems (Definition 2.1) -/

open CategoryTheory

universe u v

noncomputable section

-- The type aliases expose the space and coefficient universes independently.
set_option linter.checkUnivs false

namespace Top03Specs

abbrev LocalSystemType :=
  (X : Type u) → [TopologicalSpace X] → Type (max u (v + 1))

/-- A covariant functor on the groupoid of endpoint-fixed path classes. -/
abbrev LocalSystem : LocalSystemType.{u, v} :=
  fun X => FundamentalGroupoid X ⥤ ModuleCat.{v} ℤ

namespace LocalSystem

abbrev FiberType :=
  {X : Type u} → [TopologicalSpace X] → LocalSystem.{u, v} X → X → ModuleCat.{v} ℤ

/-- The module at the point `x`. -/
abbrev fiber : FiberType.{u, v} :=
  fun L x => L.obj (FundamentalGroupoid.mk x)

abbrev TransportType :=
  {X : Type u} → [TopologicalSpace X] → (L : LocalSystem.{u, v} X) →
    {x y : X} → Path.Homotopic.Quotient x y → (fiber L x ≃ₗ[ℤ] fiber L y)

/-- Transport maps the path class and its reversal to mutually inverse module maps. -/
def transport : TransportType.{u, v} :=
  fun {_} [_] L {x y} γ =>
    (L.mapIso ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
      (FundamentalGroupoid.mk y)).symm (FundamentalGroupoid.fromPath γ))).toLinearEquiv

abbrev HomAppType :=
  {X : Type u} → [TopologicalSpace X] → {L K : LocalSystem.{u, v} X} →
    (L ⟶ K) → (x : X) → (fiber L x →ₗ[ℤ] fiber K x)

/-- The linear map on a fiber of a natural transformation. -/
abbrev homApp : HomAppType.{u, v} :=
  fun η x => (η.app (FundamentalGroupoid.mk x)).hom

abbrev ConstantType := (X : Type u) → [TopologicalSpace X] → LocalSystem.{u, 0} X

/-- The constant system with fiber the integers. -/
abbrev constant : ConstantType.{u} :=
  fun X => (Functor.const (FundamentalGroupoid X)).obj (ModuleCat.of ℤ ℤ)

abbrev ConstantLiftType := (X : Type u) → [TopologicalSpace X] → LocalSystem.{u, v} X

/-- The constant integer system in the coefficient universe `v`.
Its fiber is canonically identified with the integers by `ULift.down`. -/
abbrev constantLift : ConstantLiftType.{u, v} :=
  fun X => (Functor.const (FundamentalGroupoid X)).obj (ModuleCat.of ℤ (ULift.{v} ℤ))

def transportRefl : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v} X) (x : X),
    transport L (Path.Homotopic.Quotient.refl x) = LinearEquiv.refl ℤ (fiber L x)

def transportTrans : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v} X) {x y z : X}
    (α : Path.Homotopic.Quotient x y) (β : Path.Homotopic.Quotient y z),
    transport L (α.trans β) = (transport L α).trans (transport L β)

def transportSymm : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v} X) {x y : X} (γ : Path.Homotopic.Quotient x y),
    transport L γ.symm = (transport L γ).symm

def homNaturality : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {L K : LocalSystem.{u, v} X} (η : L ⟶ K)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (a : fiber L x),
    homApp η y (transport L γ a) = transport K γ (homApp η x a)

def constantTransport : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path.Homotopic.Quotient x y),
    transport (constant X) γ = LinearEquiv.refl ℤ ℤ

def constantLiftTransport : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path.Homotopic.Quotient x y),
    transport (constantLift.{u, v} X) γ = LinearEquiv.refl ℤ (ULift.{v} ℤ)

end LocalSystem

end Top03Specs
