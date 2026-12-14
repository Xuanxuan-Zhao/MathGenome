import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Responses
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Net
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LocalUniformity.SampleUniformSpec

open ResponsesSpec Classical

noncomputable section

/-- The independent uniform residue law, in measure form. -/
def residueMeasure (primes : Finset ℕ) : Measure (Residues primes) :=
  Measure.pi fun p : Label primes => uniformOn (Set.univ : Set (Fin p.val))

abbrev Outside {primes : Finset ℕ} {m : ℕ} (s : Sample primes m) :=
  {q : Label primes // absent s q}

abbrev Inside {primes : Finset ℕ} {m : ℕ} (s : Sample primes m) :=
  {q : Label primes // ¬ absent s q}

abbrev OutsideResidues {primes : Finset ℕ} {m : ℕ} (s : Sample primes m) :=
  (q : Outside s) → Fin q.val.val

abbrev InsideResidues {primes : Finset ℕ} {m : ℕ} (s : Sample primes m) :=
  (q : Inside s) → Fin q.val.val

/-- The conditional law of all unsampled coordinates with the sampled coordinates fixed. -/
def outsideMeasure {primes : Finset ℕ} {m : ℕ} (s : Sample primes m) :
    Measure (OutsideResidues s) :=
  Measure.pi fun q : Outside s => uniformOn (Set.univ : Set (Fin q.val.val))

def joinResidues {primes : Finset ℕ} {m : ℕ} {s : Sample primes m}
    (x : InsideResidues s) (y : OutsideResidues s) : Residues primes :=
  fun q => if h : absent s q then y ⟨q, h⟩ else x ⟨q, h⟩

/-- Group the ordered sample by label. Averaging within a repeated label lets
the empirical response also represent a separate net choice on each draw. -/
def netRows {primes : Finset ℕ} {m K : ℕ} (s : Sample primes m)
    (center : Fin K → IntegerSequence) (choice : Fin m → Fin K) : Rows primes :=
  fun p i =>
    let J := Finset.univ.filter fun j => s j = p
    ((J.card : ℝ)⁻¹ : ℝ) • ∑ j ∈ J, center (choice j) i

def discrepancy {primes : Finset ℕ} {m : ℕ} (N : ℕ) (ν : ℕ → ℝ)
    (s : Sample primes m) (ρ : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes)
    (D₀ D₁ : ℝ) (tests : (q : Label primes) → Fin q.val → Set IntegerSequence) : ℝ :=
  ∑ q : Outside s,
    let Z := fun r => clippedResponse N s ρ Wc a D₀ D₁ q.val r (tests q.val r)
    ν q.val.val * (Z (ρ q.val) - (q.val.val : ℝ)⁻¹ * ∑ r, Z r)

def tail (M D₀ D₁ ξ : ℝ) : ℝ :=
  2 * Real.exp (-(M * ξ ^ 2 / (2048 * (D₀ * D₁) ^ 2)))

def mesh (D₀ D₁ ξ : ℝ) : ℝ := ξ / (100 * massConstant * D₀ * D₁)

def conditionalStatement : Prop :=
  ∀ (primes : Finset ℕ) (P : ℝ) (ν : ℕ → ℝ),
    QuantSpec.PrimeBandLaw P primes ν →
    ∀ (m N : ℕ) (s : Sample primes m) (Wc : ℕ → ℝ) (a : Rows primes)
      (D₀ D₁ ξ : ℝ), 1 ≤ D₀ → 1 ≤ D₁ → 0 < ξ → ξ ≤ 1 →
      ∀ (tests : (q : Label primes) → Fin q.val → Set IntegerSequence) (x : InsideResidues s),
        (outsideMeasure s).real
            {y | ξ < |discrepancy N ν s (joinResidues x y) Wc a D₀ D₁ tests|} ≤
          tail primes.card D₀ D₁ ξ

/-- The exceptional event for all ordered lists and net indices, over all positive
integer window lengths up to L. Wc and the virtual families are prescribed. -/
def exceptional {primes : Finset ℕ} (m L : ℕ) {K : ℕ} (ν : ℕ → ℝ)
    (Wc : Fin L → ℕ → ℝ)
    (tests : Fin L → (q : Label primes) → Fin q.val → Set IntegerSequence)
    (center : Fin K → IntegerSequence) (D₀ D₁ ξ : ℝ) : Set (Residues primes) :=
  {ρ | ∃ (n : Fin L) (s : Sample primes m) (j : Fin m → Fin K),
    ξ < |discrepancy (n.val + 1) ν s ρ (Wc n) (netRows s center j) D₀ D₁ (tests n)|}

def unionStatement : Prop :=
  ∀ (primes : Finset ℕ) (P : ℝ) (ν : ℕ → ℝ),
    QuantSpec.PrimeBandLaw P primes ν →
    ∀ (m L K : ℕ) (center : Fin K → IntegerSequence) (Wc : Fin L → ℕ → ℝ)
      (tests : Fin L → (q : Label primes) → Fin q.val → Set IntegerSequence)
      (D₀ D₁ ξ : ℝ), 1 ≤ D₀ → 1 ≤ D₁ → 0 < ξ → ξ ≤ 1 →
      (residueMeasure primes).real (exceptional m L ν Wc tests center D₀ D₁ ξ) ≤
        (L : ℝ) * (primes.card : ℝ) ^ m * (K : ℝ) ^ m * tail primes.card D₀ D₁ ξ

/-- A single net in consecutive progression coordinates covers all shorter
progressions. The bound holds for every fixed choice of the old weight at
each window length and the entire virtual family on each residue class. -/
def uniformStatement.{u} : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P X : ι → ℝ) (primes : ι → Finset ℕ)
    (ν : ι → ℕ → ℝ), QuantSpec.LocalScale l t h P X primes ν →
    ∀ (A factor C : ℝ), 0 < A → 1 ≤ factor → 0 < C →
    ∀ (D₀ D₁ : ι → ℝ), (∀ᶠ i in l, CutoffBounds (D₀ i) (D₁ i) (Real.exp (t i ^ C))) →
    ∀ (k factors B : ℕ) (L : ι → ℕ) (S : ι → Set IntegerSequence),
      (∀ᶠ i in l, (L i : ℝ) ≤ P i ^ B) →
      (∀ᶠ i in l, ControlledFamilyAt k factors (t i) C (S i)) →
      let ξ := fun i => Real.exp (-(t i ^ A)) / (1000 * factor)
      ∃ (K : ι → ℕ) (center : (i : ι) → Fin (K i) → IntegerSequence)
        (entropy : ℝ), 0 < entropy ∧
        (∀ᶠ i in l, NetSpec.IsInternalNet (S i) (-1) (L i) (mesh (D₀ i) (D₁ i) (ξ i))
          (center i) ∧ Real.log (K i : ℝ) ≤ Real.exp (t i ^ entropy)) ∧
        ∀ E : ℝ, 0 < E → ∀ᶠ i in l,
          ∀ (Wc : Fin (L i) → ℕ → ℝ)
            (tests : Fin (L i) → (q : Label (primes i)) → Fin q.val → Set IntegerSequence),
            (residueMeasure (primes i)).real
                (exceptional (sampleSize (P i) (h i)) (L i) (ν i) Wc tests (center i)
                  (D₀ i) (D₁ i) (ξ i)) ≤ Real.exp (-(t i ^ E))

end
end LocalUniformity.SampleUniformSpec
