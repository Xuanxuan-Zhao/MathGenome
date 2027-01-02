import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetTrees

universe u
namespace PC2D1.FND04.C04_05
open SetFamilies SetTrees
noncomputable section

abbrev Constructor := ∀ {A : ZFSet.{u}} (B : Family A), Polynomial B ↥(W B) ≃ ↥(W B)

variable (S : Constructor.{u})

def Initial {A : ZFSet.{u}} (B : Family A) : Prop :=
  ∀ (X : ZFSet.{u}) (k : Polynomial B ↥X → ↥X),
    ∃! v : W B → X, ∀ p, v (S B p) = k ⟨p.1, v ∘ p.2⟩

structure TreeData where
  A : ZFSet.{u}
  B : Family A
  D : Family (W B)
  step : (p : Polynomial B ↥(W B)) → ((b : B p.1) → ↥(D (p.2 b))) → ↥(D (S B p))

variable {S}
def Solves (d : TreeData S) (v : Term d.D) : Prop :=
  ∀ p, v (S d.B p) = d.step p (fun b => v (p.2 b))

abbrev N := ZFSet.omega.{u}
def zero : N.{u} := ⟨∅, ZFSet.omega_zero⟩
def succ (n : N.{u}) : N.{u} := ⟨insert n.val n.val, ZFSet.omega_succ n.property⟩

structure NatData where
  D : Family N.{u}
  base : D zero
  step : (n : N) → ↥(D n) → ↥(D (succ n))

def NatSolves (d : NatData.{u}) (v : Term d.D) : Prop :=
  v zero = d.base ∧ ∀ n, v (succ n) = d.step n (v n)

/-- Literal substitution for the family of carriers, constructors and eliminators. -/
def Stable (S : Constructor.{u}) (I : (d : TreeData S) → Term d.D)
    (J : (d : NatData.{u}) → Term d.D) : Prop :=
  ∀ {G H : ZFSet.{u}} (r : H → G),
    (∀ d : G → TreeData S,
    (fun h : H => W ((d ∘ r) h).B) = reindex (fun g => W (d g).B) r ∧
    (fun h : H => S ((d ∘ r) h).B) = (fun h => S (d (r h)).B) ∧
    (fun h : H => I ((d ∘ r) h)) = (fun h => I (d (r h)))) ∧
    ∀ n : G → NatData.{u},
    (fun h : H => J ((n ∘ r) h)) = (fun h => J (n (r h)))

def Expected.inductionLaws : Prop :=
  ∃ S : Constructor.{u},
    (∀ {A : ZFSet.{u}} (B : Family A),
      (∀ (p : Polynomial B (Tree B)) (t : Tree B), Grafts B p t →
        S B ⟨p.1, encode B ∘ p.2⟩ = encode B t) ∧ Initial S B) ∧
    ∃ (I : (d : TreeData S) → Term d.D) (J : (d : NatData.{u}) → Term d.D),
      (∀ d, Solves d (I d) ∧ ∀ v, Solves d v → v = I d) ∧
      (∀ d, NatSolves d (J d) ∧ ∀ v, NatSolves d v → v = J d) ∧
      Stable S I J
end
end PC2D1.FND04.C04_05
