import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClasses

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RelativeDifferentialSheaf

namespace SchemeFoundations.DifferentialChernClassInterface

universe u

/-- Logarithmic differentiation on the units of the structure sheaf. -/
noncomputable def dlog {X S : Scheme.{u}} (p : X ⟶ S) (U : X.Opens) (g : Γ(X, U)ˣ) :
    Γ(relativeDifferentials p, U) :=
  Specs.SchemeFoundations.DifferentialChernClasses.dlog p U g

open Specs.SchemeFoundations.DifferentialChernClasses (DlogRules)

theorem dlogRules : DlogRules.{u} := by
  intro X S p
  have product (U : X.Opens) (a b : Γ(X, U)ˣ) :
      dlog p U (a * b) = dlog p U a + dlog p U b := by
    let d : Γ(X, U) →+ Γ(relativeDifferentials p, U) := (relativeDifferential p).d
    have hd : d ((a : Γ(X, U)) * (b : Γ(X, U))) =
        (a : Γ(X, U)) • d b + (b : Γ(X, U)) • d a :=
      (relativeDifferential p).d_mul (X := op U) _ _
    change (↑((a * b)⁻¹) : Γ(X, U)) • d (a * b) =
      (↑a⁻¹ : Γ(X, U)) • d a + (↑b⁻¹ : Γ(X, U)) • d b
    simp only [mul_inv_rev, Units.val_mul, hd, smul_add, smul_smul, mul_assoc,
      mul_left_comm (↑b⁻¹ : Γ(X, U)) (↑a⁻¹ : Γ(X, U)) (↑b : Γ(X, U)),
      Units.inv_mul, mul_one]
    exact add_comm _ _
  have unit (U : X.Opens) : dlog p U 1 = 0 := by
    let d : Γ(X, U) →+ Γ(relativeDifferentials p, U) := (relativeDifferential p).d
    have hd : d 1 = 0 := (relativeDifferential p).d_one (op U)
    change (↑((1 : Γ(X, U)ˣ)⁻¹) : Γ(X, U)) • d 1 = 0
    rw [hd, smul_zero]
  refine ⟨product, unit, ?_, ?_⟩
  · intro U a
    change dlog p U a⁻¹ = -dlog p U a
    apply add_eq_zero_iff_eq_neg.mp
    rw [← product U a⁻¹ a, inv_mul_cancel, unit]
  · intro U V h a
    let i : V ⟶ U := homOfLE h
    let dU : Γ(X, U) →+ Γ(relativeDifferentials p, U) := (relativeDifferential p).d
    let dV : Γ(X, V) →+ Γ(relativeDifferentials p, V) := (relativeDifferential p).d
    change (relativeDifferentials p).presheaf.map i.op ((↑a⁻¹ : Γ(X, U)) • dU a) =
      X.presheaf.map i.op (↑a⁻¹ : Γ(X, U)) • dV (X.presheaf.map i.op (a : Γ(X, U)))
    rw [Scheme.Modules.map_smul]
    exact congrArg (fun η : Γ(relativeDifferentials p, V) =>
      X.presheaf.map i.op (↑a⁻¹ : Γ(X, U)) • η) ((relativeDifferential p).d_map i.op _).symm

end SchemeFoundations.DifferentialChernClassInterface
