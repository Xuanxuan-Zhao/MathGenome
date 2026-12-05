import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-! The real vector-space statements in GEO-06 C04.01. -/

set_option autoImplicit false

noncomputable section

open Module Set

universe u

namespace Geo06.ExteriorAlgebra

/-- Degree-`k` covariant exterior forms on a real vector space. -/
abbrev Fiber (V : Type u) [AddCommGroup V] [Module ℝ V] (k : ℕ) : Type u :=
  ⋀[ℝ]^k (Module.Dual ℝ V)

/-- A `k`-element subset is read in the order inherited from `Fin n`. -/
abbrev Index (n k : ℕ) := Set.powersetCard (Fin n) k

end Geo06.ExteriorAlgebra

namespace Specs.Geo06.ExteriorAlgebra

open _root_.Geo06.ExteriorAlgebra

def evaluateType :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (k : ℕ),
    Fiber V k →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin k)

/-- Evaluation pairs a covariant exterior vector with the exterior product of
the supplied vectors. -/
def evaluateValue : evaluateType.{u} :=
  fun V _ _ k =>
    (exteriorPower.alternatingMapLinearEquiv.symm :
      Module.Dual ℝ (⋀[ℝ]^k V) ≃ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin k)).toLinearMap.comp
      (exteriorPower.pairingDual ℝ V k)

def wedgeType :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {k l : ℕ},
    Fiber V k →ₗ[ℝ] Fiber V l →ₗ[ℝ] Fiber V (k + l)

def wedgeValue : wedgeType.{u} :=
  fun {V} _ _ {k l} => exteriorPower.wedge ℝ (Module.Dual ℝ V) k l

def increasingBasisType :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (_b : Basis (Fin n) ℝ (Module.Dual ℝ V)) (k : ℕ),
    Basis (Index n k) ℝ (Fiber V k)

def increasingBasisValue : increasingBasisType.{u} :=
  fun {_} _ _ {_} b k => b.exteriorPower k

def degreeZeroType :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V], Fiber V 0 ≃ₗ[ℝ] ℝ

def degreeZeroValue : degreeZeroType.{u} :=
  fun V _ _ => exteriorPower.zeroEquiv ℝ (Module.Dual ℝ V)

def alternatingInterpretationType : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (k : ℕ),
    Function.Bijective (@evaluateValue V _ _ k)

def determinantNormalizationType : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (k : ℕ)
    (α : Fin k → Module.Dual ℝ V) (v : Fin k → V),
    evaluateValue V k (exteriorPower.ιMulti ℝ k α) v =
      (Matrix.of (fun i j => α i (v j))).det

def increasingBasisApplyType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Basis (Fin n) ℝ (Module.Dual ℝ V)) (k : ℕ) (I : Index n k),
    increasingBasisValue b k I =
      exteriorPower.ιMulti ℝ k (fun j => b (Set.powersetCard.ofFinEmbEquiv.symm I j))

def wedgeDecomposableType : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (k l : ℕ)
    (α : Fin k → Module.Dual ℝ V) (β : Fin l → Module.Dual ℝ V),
    wedgeValue (exteriorPower.ιMulti ℝ k α) (exteriorPower.ιMulti ℝ l β) =
      exteriorPower.ιMulti ℝ (k + l) (Fin.append α β)

def wedgeAssocType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {k l m : ℕ}
    (α : Fiber V k) (β : Fiber V l) (γ : Fiber V m),
    wedgeValue (wedgeValue α β) γ =
      cast (congrArg (Fiber V) (Nat.add_assoc k l m).symm)
        (wedgeValue α (wedgeValue β γ))

def wedgeCommType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {k l : ℕ}
    (α : Fiber V k) (β : Fiber V l),
    wedgeValue α β =
      (-1 : ℝ) ^ (k * l) • cast (congrArg (Fiber V) (Nat.add_comm l k)) (wedgeValue β α)

def degreeZeroEvaluationType : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (α : Fiber V 0) (v : Fin 0 → V),
    evaluateValue V 0 α v = degreeZeroValue V α

def aboveDimensionType : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (k : ℕ),
    Module.finrank ℝ V < k → ∀ α : Fiber V k, α = 0

end Specs.Geo06.ExteriorAlgebra
