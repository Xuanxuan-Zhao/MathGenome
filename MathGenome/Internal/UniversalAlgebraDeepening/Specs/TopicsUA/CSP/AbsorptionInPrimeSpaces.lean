import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Restrictions.CenterAbsorption

/-! The affine space and absorption arguments used in V212 and V214. -/

namespace TopicsUA.CSP.AbsorptionInPrimeSpacesSpec

open UniversalAlgebra
open scoped BigOperators

universe u

def preservesEqualDifferencesType :=
  ∀ {V : Type u} [Sub V] {m : ℕ}, ((Fin m → V) → V) → Prop

/-- Coordinatewise preservation of the quaternary relation `a - b = c - d`. -/
def preservesEqualDifferences : preservesEqualDifferencesType.{u} :=
  fun {_} _ {_} w =>
    ∀ a b c d, (∀ i, a i - b i = c i - d i) → w a - w b = w c - w d

def weightedSum : Prop :=
  ∀ {p m : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    (w : (Fin m → V) → V), OperationIdentitiesSpec.wnu w → preservesEqualDifferences w →
    (Nontrivial V → (m : ZMod p) ≠ 0) ∧
      ∀ a, w a = (m : ZMod p)⁻¹ • ∑ i, a i

def specialSum : Prop :=
  ∀ {p m : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    (w : (Fin m → V) → V), OperationIdentitiesSpec.specialWNU w →
    preservesEqualDifferences w →
    (Nontrivial V → (m : ZMod p) = 1) ∧ ∀ a, w a = ∑ i, a i

def sumPreservesEqualDifferences : Prop :=
  ∀ {m : ℕ} {V : Type u} [AddCommGroup V],
    preservesEqualDifferences (fun a : Fin m → V => ∑ i, a i)

def closedIsAffine : Prop :=
  ∀ {p m : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (w : (Fin m → V) → V), OperationIdentitiesSpec.wnu w → preservesEqualDifferences w →
    ∀ (U : Set V), IsSubuniverse (OperationIdentitiesSpec.algebra w) U →
      ∀ b ∈ U, ∃ D : Submodule (ZMod p) V, U = {x | x - b ∈ D}

def closedSubsingleton : Prop :=
  ∀ {V : Type u} [Subsingleton V] {U : Set V}, U.Nonempty → U = Set.univ

def termEvalAffine : Prop :=
  ∀ {p m n : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    (w : (Fin m → V) → V), OperationIdentitiesSpec.wnu w → preservesEqualDifferences w →
    ∀ {U : Set V} (hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) U),
      ∀ (t : Term (OperationIdentitiesSpec.signature m) (Fin n)),
        ∃ c : Fin n → ZMod p, (∑ i, c i) = 1 ∧
          ∀ a : Fin n → U, ((t.eval hU.algebra a : U) : V) = ∑ i, c i • (a i : V)

def noProperAbsorber : Prop :=
  ∀ {p m : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (w : (Fin m → V) → V), OperationIdentitiesSpec.wnu w → preservesEqualDifferences w →
    ∀ {U : Set V} (hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) U),
      ∀ C : Set U, AbsorptionSpec.absorbs hU.algebra C → C = Set.univ

def noProperCenter : Prop :=
  ∀ {p m : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (w : (Fin m → V) → V), OperationIdentitiesSpec.specialWNU w →
    preservesEqualDifferences w →
    ∀ {U : Set V} (hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) U),
      CentersSpec.noProperCenter hU.algebra ()

end TopicsUA.CSP.AbsorptionInPrimeSpacesSpec
