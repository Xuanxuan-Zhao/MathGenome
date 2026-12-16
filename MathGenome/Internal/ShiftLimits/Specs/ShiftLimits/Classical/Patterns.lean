import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignPatterns

open OrdinaryV89 OrdinaryV89.SignPatternsSpec
open scoped BigOperators

namespace ShiftLimits.Classical.Patterns.Spec

noncomputable section

open _root_.Classical

/-- The factor at a prime counts distinct shift residues modulo its square. -/
def primeSquareFactor {k : ℕ} (h : Fin k → ℤ) (I : Finset (Fin k)) (p : ℕ) : ℝ :=
  if p.Prime then
    1 - ((I.image (fun i => (h i : ZMod (p ^ 2)))).card : ℝ) / (p : ℝ) ^ 2
  else 1

def liouvilleFrequency : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ), Function.Injective h → ∀ σ : Fin k → Bool,
    HasMean (fun n => if ∀ i, zeroExtend liouville ((n : ℤ) + h i) = sign (σ i)
      then 1 else 0) ((2 : ℂ)⁻¹ ^ k)

def moebiusFrequency : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ), Function.Injective h →
    ∀ (A : Finset (Fin k)) (σ : Fin k → Bool),
    HasMean (fun n => if ∀ i, zeroExtend moebius ((n : ℤ) + h i) =
        (if i ∈ A then sign (σ i) else 0) then 1 else 0)
      ((2 : ℂ)⁻¹ ^ A.card *
        ∑ I ∈ Finset.univ.powerset.filter (fun I => A ⊆ I),
          (-1 : ℂ) ^ (I.card - A.card) * ((∏' p, primeSquareFactor h I p) : ℝ))

/-- The product is convergent, including empty sets of shifts and vanishing factors. -/
def shiftEulerProduct : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ) (I : Finset (Fin k)),
    HasProd (primeSquareFactor h I) (∏' p, primeSquareFactor h I p) ∧
      (I = ∅ → (∏' p, primeSquareFactor h I p) = 1) ∧
      ((∃ p, primeSquareFactor h I p = 0) → (∏' p, primeSquareFactor h I p) = 0)

def adjacentFourDisjoint : Prop := ∀ n : ℤ, ¬ ((4 : ℤ) ∣ n ∧ (4 : ℤ) ∣ n + 1)

def translatedFourCoincide : Prop := ∀ n : ℤ, (4 : ℤ) ∣ n ↔ (4 : ℤ) ∣ n + 4

end
end ShiftLimits.Classical.Patterns.Spec
