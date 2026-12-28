import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.Torsion

universe u
namespace JointTopology.Homotopy.HPadic.Spec
open HLocalData.Spec

def ringType : Prop :=
  ∀ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩
                    Nonempty (padicIntegers p ≃+* PadicInt p.val)

def structureType : Prop :=
  ∀ (p : Nat.Primes) (A : Type u) [AddCommGroup A],
    (Module.Finite ℤ A ∨ ∃ _ : Module (atPrime p) A, Module.Finite (atPrime p) A) →
    Finite (AddCommGroup.primaryComponent A p.val) ∧
    (∃ r : ℕ, Nonempty (completion p A ≃+
      (Fin r → padicIntegers p) × AddCommGroup.primaryComponent A p.val)) ∧
    (∀ a : A, completionMap p A a = 0 ↔ ∃ n : ℕ, p.val.Coprime n ∧ n • a = 0) ∧
    Function.Bijective (fun x : completion p A ⧸ LinearMap.range (completionMap p A) =>
      p.val • x)

end JointTopology.Homotopy.HPadic.Spec
