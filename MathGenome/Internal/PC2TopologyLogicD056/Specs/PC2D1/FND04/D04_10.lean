import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Paths

namespace PC2D1.FND04.D04_10

open Modal Paths
universe u v

def pos {AP : Type v} [Finite AP] (s : Trace AP) (A : LTL AP) : Set ℕ :=
  {i | Holds s i A}

def shift (S : Set ℕ) : Set ℕ := {i | i + 1 ∈ S}

def fork : Frame where
  W := Option Bool
  inhabitedWorlds := ⟨none⟩
  R x y := match x with
    | none => y ≠ none
    | some b => y = some b

def mark {AP : Type v} (p : AP) (x : fork.W) : Set AP :=
  {q | x = some true ∧ q = p}

namespace Expected

def suffix : Prop :=
  ∀ {AP : Type v} [Finite AP] (s : Trace AP) (A : LTL AP) (i : ℕ),
    Holds s i A ↔ Holds (fun n => s (i + n)) 0 A

def untilLeast : Prop :=
  ∀ {AP : Type v} [Finite AP] (s : Trace AP) (A B : LTL AP),
    pos s (.until A B) = pos s B ∪ (pos s A ∩ shift (pos s (.until A B))) ∧
    ∀ S : Set ℕ, pos s B ∪ (pos s A ∩ shift S) ⊆ S → pos s (.until A B) ⊆ S

def alwaysGreatest : Prop :=
  ∀ {AP : Type v} [Finite AP] (s : Trace AP) (A : LTL AP),
    pos s A.always = pos s A ∩ shift (pos s A.always) ∧
    ∀ S : Set ℕ, S ⊆ pos s A ∩ shift S → S ⊆ pos s A.always

def inclusion : Prop :=
  ∀ {AP : Type v} [Finite AP] (F : Frame.{u}) (label : F.W → Set AP)
    (I : Set F.W) (A : LTL AP),
    Universal F label I A ↔ InitialTraces F label I ⊆ Language A

def branching : Prop :=
  ∀ {AP : Type v} [Finite AP] (p : AP),
    Universal fork (mark p) {none} (.disj (.next (.atom p)) (.next (.neg (.atom p)))) ∧
    ¬ Universal fork (mark p) {none} (.next (.atom p)) ∧
    ¬ Universal fork (mark p) {none} (.next (.neg (.atom p)))

end Expected
end PC2D1.FND04.D04_10
