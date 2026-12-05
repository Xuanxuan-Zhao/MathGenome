import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.PontryaginDual

namespace FourierAN06.LCA.QuotientDualSpec

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The subgroup of circle-valued characters that are trivial on `H`. -/
def annihilator (H : Subgroup G) : Subgroup (PontryaginDual G) where
  carrier := {χ | ∀ x ∈ H, χ x = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' {χ ψ} hχ hψ := by
    intro x hx
    change χ x * ψ x = 1
    rw [hχ x hx, hψ x hx, mul_one]
  inv_mem' {χ} hχ := by
    intro x hx
    change (χ x)⁻¹ = 1
    rw [hχ x hx, inv_one]

/-- The canonical quotient homomorphism with its continuity. -/
def quotientProjection (H : Subgroup G) : G →ₜ* (G ⧸ H) where
  toMonoidHom := QuotientGroup.mk' H
  continuous_toFun := QuotientGroup.continuous_mk

def AnnihilatorType :=
  ∀ {G : Type*} [CommGroup G] [TopologicalSpace G],
    Subgroup G → Subgroup (PontryaginDual G)

def QuotientProjectionType :=
  ∀ {G : Type*} [CommGroup G] [TopologicalSpace G], (H : Subgroup G) → G →ₜ* (G ⧸ H)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

def AnnihilatorClosed : Prop :=
  ∀ {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (H : Subgroup G),
    IsClosed (H : Set G) → IsClosed (annihilator H : Set (PontryaginDual G))

def QuotientProperties : Prop :=
  ∀ {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (H : Subgroup G),
    IsClosed (H : Set G) →
      T2Space (G ⧸ H) ∧ LocallyCompactSpace (G ⧸ H) ∧
        Continuous (quotientProjection H) ∧ IsOpenMap (quotientProjection H)

def QuotientCompactLift : Prop :=
  ∀ {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (H : Subgroup G),
    IsClosed (H : Set G) → ∀ K : Set (G ⧸ H), IsCompact K →
      ∃ L : Set G, IsCompact L ∧ quotientProjection H '' L = K

def QuotientDuality : Prop :=
  ∀ {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (H : Subgroup G),
    IsClosed (H : Set G) →
      ∃ e : PontryaginDual (G ⧸ H) ≃ₜ* annihilator H,
        ∀ χ, (e χ : PontryaginDual G) = PontryaginDual.map (quotientProjection H) χ

end FourierAN06.LCA.QuotientDualSpec
