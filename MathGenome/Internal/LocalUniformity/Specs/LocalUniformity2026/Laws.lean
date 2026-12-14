import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Loglaw
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order.Compact

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.LawsSpec

noncomputable section

abbrev Prime := {p : ℕ // p.Prime}
instance (p : Prime) : NeZero p.val := ⟨p.property.ne_zero⟩

/-- The sign coordinate at index s records the value at the positive offset s+1.
True records +1 and false records -1. -/
abbrev Pattern (S : Finset ℕ) (P : Finset Prime) :=
  (S → Bool) × ((p : P) → ZMod p.val.val)

abbrev Family := (S : Finset ℕ) → (P : Finset Prime) → Pattern S P → ℝ

def sample (A : ℕ) (S : Finset ℕ) (P : Finset Prime) (n : ℕ) : Pattern S P := by
  classical
  exact (fun s => if liouville (A * n + (s.val + 1)) = 1 then true else false,
    fun _ => n)

def atomMass (A : ℕ) (X ω : ℝ) (S : Finset ℕ) (P : Finset Prime)
    (a : Pattern S P) : ℝ := by
  classical
  exact ∑ n ∈ logWindow X ω,
    if sample A S P n = a then (n : ℝ)⁻¹ / LoglawSpec.harmonicMass X ω else 0

def restrict {S T : Finset ℕ} {P Q : Finset Prime} (hS : S ⊆ T) (hP : P ⊆ Q)
    (a : Pattern T Q) : Pattern S P :=
  (fun s => a.1 ⟨s, hS s.property⟩, fun p => a.2 ⟨p, hP p.property⟩)

def addOffset (d : ℕ) : ℕ ↪ ℕ :=
  ⟨fun s => s + d, fun _ _ h => Nat.add_right_cancel h⟩

/-- The atom whose event is that the shifted coordinates have pattern a. -/
def shiftPattern {S : Finset ℕ} {P : Finset Prime} (A j : ℕ) (a : Pattern S P) :
    Pattern (S.map (addOffset (A * j))) P :=
  (fun s => a.1 ((Finset.equivMap (f := addOffset (A * j)) (s := S)).symm s),
    fun p => a.2 p - (j : ZMod p.val.val))

def sampleSignStatement : Prop :=
  ∀ (A : ℕ) (S : Finset ℕ) (P : Finset Prime) (n : ℕ) (s : S),
    (if (sample A S P n).1 s then (1 : ℂ) else -1) =
      liouville (A * n + (s.val + 1))

def probability (μ : Family) : Prop :=
  ∀ S P, ∀ a : Pattern S P, 0 ≤ μ S P a

def normalized (μ : Family) : Prop := by
  classical
  exact ∀ S P, ∑ a : Pattern S P, μ S P a = 1

def consistent (μ : Family) : Prop := by
  classical
  exact ∀ {S T P Q} (hS : S ⊆ T) (hP : P ⊆ Q) (a : Pattern S P),
    ∑ b : Pattern T Q, (if restrict hS hP b = a then μ T Q b else 0) = μ S P a

def shiftInvariant (A : ℕ) (μ : Family) : Prop :=
  ∀ j S P (a : Pattern S P), μ (S.map (addOffset (A * j))) P (shiftPattern A j a) = μ S P a

def uniformResidues (μ : Family) : Prop :=
  ∀ P (a : Pattern ∅ P), μ ∅ P a = ∏ p : P, (p.val.val : ℝ)⁻¹

def subsequenceStatement : Prop :=
  ∀ (A : ℕ) (X ω : ℕ → ℝ), 0 < A →
    (∀ k, LogAdmissible (X k) (ω k)) → Tendsto ω atTop atTop →
    ∃ (φ : ℕ → ℕ) (μ : Family), StrictMono φ ∧
      (∀ S P a, Tendsto (fun k => atomMass A (X (φ k)) (ω (φ k)) S P a) atTop (𝓝 (μ S P a))) ∧
      probability μ ∧ normalized μ ∧ consistent μ ∧ shiftInvariant A μ ∧ uniformResidues μ

end
end LocalUniformity.LawsSpec

namespace LocalUniformity.LawsSpec
def sampleType := ℕ → (S : Finset ℕ) → (P : Finset Prime) → ℕ → Pattern S P
def atomMassType := ℕ → ℝ → ℝ → (S : Finset ℕ) → (P : Finset Prime) → Pattern S P → ℝ
end LocalUniformity.LawsSpec
