import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSystems

/-! # Integral local systems -/

open CategoryTheory

universe u v

noncomputable section

namespace Top03

/-- An integral local system on an arbitrary topological space. -/
abbrev LocalSystem (X : Type u) [TopologicalSpace X] :=
  Top03Specs.LocalSystem.{u, v} X

namespace LocalSystem

variable {X : Type u} [TopologicalSpace X]

/-- The module at the point `x`. -/
abbrev fiber (L : LocalSystem.{u, v} X) (x : X) : ModuleCat.{v} ℤ :=
  Top03Specs.LocalSystem.fiber L x

/-- The linear equivalence defined by a path homotopy class. -/
abbrev transport (L : LocalSystem.{u, v} X) {x y : X} (γ : Path.Homotopic.Quotient x y) :
    L.fiber x ≃ₗ[ℤ] L.fiber y :=
  Top03Specs.LocalSystem.transport L γ

/-- The linear map on the fiber at `x` of a morphism of local systems. -/
abbrev homApp {L K : LocalSystem.{u, v} X} (η : L ⟶ K) (x : X) :
    L.fiber x →ₗ[ℤ] K.fiber x :=
  Top03Specs.LocalSystem.homApp η x

/-- The constant local system with fiber the integers. -/
abbrev constant (X : Type u) [TopologicalSpace X] : LocalSystem.{u, 0} X :=
  Top03Specs.LocalSystem.constant X

/-- The constant integer system for local systems with coefficient universe `v`. -/
abbrev constantLift (X : Type u) [TopologicalSpace X] : LocalSystem.{u, v} X :=
  Top03Specs.LocalSystem.constantLift X

@[simp]
theorem transport_refl (L : LocalSystem.{u, v} X) (x : X) :
    L.transport (Path.Homotopic.Quotient.refl x) = LinearEquiv.refl ℤ (L.fiber x) := by
  ext a
  change (L.map (𝟙 (FundamentalGroupoid.mk x))) a = a
  rw [L.map_id]
  rfl

theorem transport_trans (L : LocalSystem.{u, v} X) {x y z : X}
    (α : Path.Homotopic.Quotient x y) (β : Path.Homotopic.Quotient y z) :
    L.transport (α.trans β) = (L.transport α).trans (L.transport β) := by
  ext a
  change (L.map (FundamentalGroupoid.fromPath α ≫ FundamentalGroupoid.fromPath β)) a =
    (L.map (FundamentalGroupoid.fromPath β)) ((L.map (FundamentalGroupoid.fromPath α)) a)
  rw [L.map_comp]
  rfl

@[simp]
theorem transport_symm (L : LocalSystem.{u, v} X) {x y : X} (γ : Path.Homotopic.Quotient x y) :
    L.transport γ.symm = (L.transport γ).symm := by
  ext a
  rfl

theorem hom_naturality {L K : LocalSystem.{u, v} X} (η : L ⟶ K)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (a : L.fiber x) :
    homApp η y (L.transport γ a) = K.transport γ (homApp η x a) :=
  congrArg (fun f : L.fiber x ⟶ K.fiber y => f a)
    (η.naturality (FundamentalGroupoid.fromPath γ))

@[simp]
theorem constant_transport {x y : X} (γ : Path.Homotopic.Quotient x y) :
    (constant X).transport γ = LinearEquiv.refl ℤ ℤ := by
  ext a
  rfl

@[simp]
theorem constantLift_transport {x y : X} (γ : Path.Homotopic.Quotient x y) :
    (constantLift.{u, v} X).transport γ = LinearEquiv.refl ℤ (ULift.{v} ℤ) := by
  ext a
  rfl

end LocalSystem

end Top03
