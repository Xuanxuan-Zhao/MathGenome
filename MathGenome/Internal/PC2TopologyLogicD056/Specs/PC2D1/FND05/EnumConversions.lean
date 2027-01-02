import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration
import Mathlib.Computability.RE
import Mathlib.Data.Fin.VecNotation

namespace PC2D1.FND05.EnumConversions
open Enumeration Register FND04 PairData
noncomputable section

def domainToTest : Prop :=
  ∃ t : ℕ → ℕ, Computable t ∧ ∀ e, ∃ r : PRScheme 2,
    t e = r.code ∧ (∀ x u, r.eval ![x,u] = BoundedRun.H e x u) ∧
    (∀ x u, r.eval ![x,u] = 0 ∨ r.eval ![x,u] = 1) ∧
    W e = {x | ∃ u, r.eval ![x,u] = 1}

def compileTest : Prop :=
  ∃ c : ℕ → ℕ, Computable c ∧ ∀ (r : PRScheme 2) x u,
    phi (c r.code) (pairT x u) = Part.some (r.eval ![x,u])

def searchTest : Prop :=
  ∃ t : ℕ → ℕ, Computable t ∧ ∀ e (b : ℕ → ℕ → ℕ),
    (∀ x u, phi e (pairT x u) = Part.some (b x u)) →
    (∀ x y, y ∈ phi (t e) x ↔ y = x ∧ ∃ u, b x u = 1) ∧
    W (t e) = {x | ∃ u, b x u = 1} ∧
    {y | ∃ x, y ∈ phi (t e) x} = {x | ∃ u, b x u = 1}

def rangeToStream : Prop :=
  ∃ t : ℕ → ℕ, Computable t ∧ ∀ e, ∃ f,
    (∀ s, phi (t e) s = Part.some (f s)) ∧
    Enumerates f {y | ∃ x, y ∈ phi e x}

def streamToDomain : Prop :=
  ∃ t : ℕ → ℕ, Computable t ∧ ∀ e (f : ℕ → ℕ),
    (∀ s, phi e s = Part.some (f s)) → W (t e) = entries f

def stages : Prop :=
  PrimrecPred (fun a : ℕ × ℕ × ℕ => a.2.2 ∈ WStage a.1 a.2.1) ∧
  ∀ e, (∀ s, (WStage e s).Finite) ∧ Monotone (WStage e) ∧
    (⋃ s, WStage e s) = W e

def ceBridge : Prop := ∀ A : Set ℕ, CE A ↔ REPred (fun x => x ∈ A)
def decisionBridge : Prop := ∀ A : Set ℕ, DecidableSet A ↔ ComputablePred (fun x => x ∈ A)

end
end PC2D1.FND05.EnumConversions
