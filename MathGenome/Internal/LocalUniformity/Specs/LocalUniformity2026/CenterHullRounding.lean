import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bern
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms

open scoped BigOperators

namespace LocalUniformity.CenterHullRoundingSpec

noncomputable section

open PairingSpec

/-- The closed real convex hull of the actual samples on a grid. -/
def SampleHull (S : Set IntegerSequence) (I : ShortInterval) : Set (IntervalSample I) :=
  closure (convexHull ℝ (sampleOn I '' S))

def InGridDifference (S : Set IntegerSequence) (I : ShortInterval) (s : Finset ℕ)
    (x : GridArray) : Prop :=
  ∀ p ∈ s, ∃ a ∈ SampleHull S (I.divide p), ∃ b ∈ SampleHull S (I.divide p),
    sampleOn (I.divide p) (x p) = a - b

def signedFamily (S : Set IntegerSequence) : Set IntegerSequence :=
  S ∪ (fun f : IntegerSequence => -f) '' S

def GridUnit (I : ShortInterval) (s : Finset ℕ) (x : GridArray) : Prop :=
  ∀ p ∈ s, ∀ n ∈ (I.divide p).integers, ‖x p n‖ ≤ 1

def oneGridMass (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) : ℝ :=
  (oneGrid I s ν W (fun _ _ => 1) (fun _ => 1)).re

/-- A row probe includes its label mass. -/
def oneGridRow (I : ShortInterval) (ν : ℕ → ℝ) (W : ℤ → ℝ) (p : ℕ)
    (f G : IntegerSequence) : ℂ :=
  ν p • (I.divide p).average (fun n => f n * conjugate (G ((p : ℤ) * n))) W

def probeWeight (W : ℤ → ℝ) (weighted : Bool) : ℤ → ℝ :=
  if weighted then W else fun _ => 1

/-- Round the half-difference while preserving a cross pairing and controlling
the discrepancies on the tests covered by the supplied net in both weights. -/
def roundingStatement : Prop :=
  ∀ (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (S : Set IntegerSequence) (x y : GridArray) (q : ℕ) (net : Fin q → IntegerSequence)
    (r u ζ D B : ℝ),
    0 < I.length → (∀ p ∈ s, p.Prime) → (∀ p ∈ s, 0 ≤ ν p) →
    (∀ n, 0 ≤ W n) → (∀ p ∈ s, ∀ n : ℤ, W ((p : ℤ) * n) = W n) →
    (∀ f ∈ S, OneBoundedOnIntegers f) →
    InGridDifference S I s x → GridUnit I s y →
    (∀ j n, n ∈ I.integers → ‖net j n‖ ≤ 1) →
    0 < r → 0 < u → 0 ≤ ζ → 0 ≤ D → 0 ≤ B →
    r ≤ ‖twoGrid I s ν W x y‖ →
    (∀ p ∈ s, ∀ f ∈ signedFamily S, ∀ (b : Bool) (j : Fin q),
      ‖oneGridRow I ν (probeWeight W b) p f (net j)‖ ≤ D) →
    (∀ z, GridUnit I s z → ‖twoGrid I s ν W z y‖ ≤ B) →
    B * ((2 * (q : ℝ)) *
      BernSpec.tailBound 4 (1 / 32) (2 * D) ((s.card : ℝ) * (2 * D)^2) u) < r / 8 →
    ∃ z : GridArray,
      (∀ p ∈ s, ∃ f ∈ signedFamily S,
        sampleOn (I.divide p) (z p) = sampleOn (I.divide p) f) ∧
      r / 8 ≤ ‖twoGrid I s ν W z y‖ ∧
      ∀ (b : Bool) (G : IntegerSequence),
        (∀ n ∈ I.integers, ‖G n‖ ≤ 1) →
        (∃ j, ∀ n ∈ I.integers, ‖G n - net j n‖ ≤ ζ) →
        ‖oneGrid I s ν (probeWeight W b) z G -
          oneGrid I s ν (probeWeight W b) ((1 / 2 : ℝ) • x) G‖ ≤
          2 * u + 2 * ζ * oneGridMass I s ν (probeWeight W b)

end
end LocalUniformity.CenterHullRoundingSpec
