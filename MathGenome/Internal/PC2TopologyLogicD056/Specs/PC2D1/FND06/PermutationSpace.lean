import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.GroupTheory.GroupAction.Defs

namespace PC2D1.FND06.PermutationSpace
open PC2D1.FND05.SequenceTrees Topology
universe u

abbrev SInf := Equiv.Perm ℕ

scoped instance pointwise : TopologicalSpace SInf :=
  TopologicalSpace.induced (fun g : SInf => (g : Baire)) inferInstance

def code (g : SInf) : Baire × Baire := (g, (g⁻¹ : SInf))

variable {L : Type u}

/-- L indexes relation symbols, with arity given by a. -/
abbrev Str (a : L → ℕ) := (r : L) → (Fin (a r) → ℕ) → Bool

def relabel {a : L → ℕ} (g : SInf) (M : Str a) : Str a :=
  fun r t => M r ((g⁻¹ : SInf) ∘ t)

scoped instance action (a : L → ℕ) : MulAction SInf (Str a) where
  smul := relabel
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def IsIso {a : L → ℕ} (g : SInf) (M N : Str a) : Prop :=
  ∀ r t, M r t = N r (g ∘ t)

namespace Expected
def SInfType := Type
def pointwiseType := TopologicalSpace SInf
def codeType := SInf → Baire × Baire
def StrType := {L : Type u} → (L → ℕ) → Type u
def relabelType := {L : Type u} → {a : L → ℕ} → SInf → Str a → Str a
def actionType := {L : Type u} → (a : L → ℕ) → MulAction SInf (Str a)
def IsIsoType := {L : Type u} → {a : L → ℕ} → SInf → Str a → Str a → Prop
def closed_code : Prop := IsClosedEmbedding code
def polish_group : Prop := PolishSpace SInf ∧ IsTopologicalGroup SInf
def polish_str : Prop := ∀ {L : Type u} [Countable L] (a : L → ℕ), PolishSpace (Str a)
def continuous_action : Prop := ∀ {L : Type u} (a : L → ℕ), ContinuousSMul SInf (Str a)
def smul_eq_iff : Prop :=
  ∀ {L : Type u} {a : L → ℕ} (g : SInf) (M N : Str a), g • M = N ↔ IsIso g M N
def orbit_iff : Prop :=
  ∀ {L : Type u} {a : L → ℕ} (M N : Str a),
    N ∈ MulAction.orbit SInf M ↔ ∃ g : SInf, IsIso g M N
end Expected
end PC2D1.FND06.PermutationSpace
