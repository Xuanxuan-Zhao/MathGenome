import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Congruences
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LocalUniformity.WeightMomSpec

noncomputable section

open QuantSpec

/-- The independent uniform law on the full product of residue rings. -/
def residueMean {I : Type*} [Fintype I] (d : I → ℕ) [∀ i, NeZero (d i)]
    (F : (∀ i, ZMod (d i)) → ℝ) : ℝ := by
  classical
  exact (∑ x, F x) / (∏ i, (d i : ℝ))

def residueAt {I : Type*} (d : I → ℕ) (n : ℤ) : ∀ i, ZMod (d i) :=
  fun _i => n

def crtEstimateStatement : Prop :=
  ∀ {I : Type*} [Fintype I] (d : I → ℕ) [∀ i, NeZero (d i)],
    Pairwise (fun i j => Nat.Coprime (d i) (d j)) →
    ∀ (J : ShortInterval) (F : (∀ i, ZMod (d i)) → ℝ) (B : ℝ),
      0 < J.length → (∀ r, |F r| ≤ B) →
      |(∑ n ∈ J.integers, F (residueAt d n)) - J.length * residueMean d F| ≤
        B * ∏ i, (d i : ℝ)

/-- Integer window size on the slice where the fractional part is u. A positive
rescaling of the window is handled by taking z in the rescaled coordinate. -/
def windowSize (V : ℝ → ℝ) (u : ℝ) (k : ℤ) : ℕ :=
  ⌊u + V ((k : ℝ) + u)⌋.toNat

def fractionalCRTStatement : Prop :=
  ∀ {I : Type*} [Fintype I] (d : I → ℕ) [∀ i, NeZero (d i)],
    Pairwise (fun i j => Nat.Coprime (d i) (d j)) →
    ∀ (a b : ℤ) (K : ℕ) (V : ℝ → ℝ) (u B : ℝ)
      (F : ℕ → (∀ i, ZMod (d i)) → ℝ),
      0 ≤ u → u < 1 → Monotone V →
      (∀ k ∈ Finset.Icc a b, 0 ≤ V ((k : ℝ) + u) ∧ windowSize V u k ≤ K) →
      (∀ N ≤ K, ∀ r, |F N r| ≤ B) →
      |∑ k ∈ Finset.Icc a b,
        (F (windowSize V u k) (residueAt d k) - residueMean d (F (windowSize V u k)))| ≤
      (K + 1 : ℝ) * B * ∏ i, (d i : ℝ)

def realLocationCRTStatement : Prop :=
  ∀ {I : Type*} [Fintype I] (d : I → ℕ) [∀ i, NeZero (d i)],
    Pairwise (fun i j => Nat.Coprime (d i) (d j)) →
    ∀ (a b : ℝ) (K : ℕ) (V : ℝ → ℝ) (B : ℝ)
      (F : ℝ → ℕ → (∀ i, ZMod (d i)) → ℝ),
      a < b → Monotone V →
      (∀ z ∈ Set.Ioc a b, 0 ≤ V z ∧ (ShortInterval.mk z (V z)).integers.card ≤ K) →
      (∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ N ≤ K, ∀ r, |F u N r| ≤ B) →
      (∀ N r, Measurable (fun u => F u N r)) →
      |(∫ z in Set.Ioc a b, F (Int.fract z) (ShortInterval.mk z (V z)).integers.card
          (residueAt d ⌊z⌋)) -
        (∫ z in Set.Ioc a b, residueMean d (F (Int.fract z)
          (ShortInterval.mk z (V z)).integers.card))| ≤
      (K + 1 : ℝ) * B * ∏ i, (d i : ℝ)

def logarithmicUpperBoundStatement : Prop :=
  ∀ (E : Set ℝ) (g : ℝ → ℝ) (a Z δ : ℝ), 0 < a → 0 < Z → 0 < δ →
    E ⊆ Set.Ici (a * Z) → MeasurableSet E → Measurable g →
    (∀ z ∈ E, 0 ≤ g z) → IntegrableOn g E →
    (∫ z in E, g z ∂locationMeasure) ≤ (a * Z)⁻¹ * (∫ z in E, g z) ∧
    (∫ z in (fun z : ℝ => z / δ) '' E, g (δ * z) ∂locationMeasure) =
      (∫ z in E, g z ∂locationMeasure)

/-- The complete squared-prime period over both bands. -/
def squarePeriod (primes old : Finset ℕ) : ℕ :=
  ∏ p ∈ primes ∪ old, p ^ 2

def InverseScaleError {I : Type*} (l : Filter I) (X e : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |e i| ≤ X i ^ (-1 + ε)

def periodEstimateStatement : Prop :=
  ∀ {I : Type*} (l : Filter I) (t h P X R : I → ℝ)
    (primes old : I → Finset ℕ) (ν μ : I → ℕ → ℝ),
    LocalScale l t h P X primes ν →
    ((∀ᶠ i in l, old i = ∅) ∨ PreviousPrimeBand l t h R old μ) →
    ∀ C B : ℝ, InverseScaleError l X (fun i =>
      P i ^ C * (squarePeriod (primes i) (old i) : ℝ) /
        (X i * Real.log (X i) ^ (-B)))

/-- Prime-square residue coordinates, finite even outside the eventual prime bands. -/
def squaredPrimeModulus (s : Finset ℕ) (p : s) : ℕ := (max 1 p.val) ^ 2

instance (s : Finset ℕ) (p : s) : NeZero (squaredPrimeModulus s p) :=
  ⟨by simp [squaredPrimeModulus]⟩

def normalizedCRTStatement : Prop :=
  ∀ {I : Type*} (l : Filter I) (t h P X R : I → ℝ)
    (primes old : I → Finset ℕ) (ν μ : I → ℕ → ℝ),
    LocalScale l t h P X primes ν →
    ((∀ᶠ i in l, old i = ∅) ∨ PreviousPrimeBand l t h R old μ) →
    ∀ (B C : ℝ) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
      ∀ (J : ShortInterval), X i * Real.log (X i) ^ (-B) ≤ J.length →
      ∀ (F : (∀ p : (primes i ∪ old i : Finset ℕ),
        ZMod (squaredPrimeModulus (primes i ∪ old i) p)) → ℝ),
      (∀ r, |F r| ≤ P i ^ C) →
      |(∑ n ∈ J.integers, F (residueAt _ n)) / J.length -
        residueMean _ F| ≤ X i ^ (-1 + ε)

/-- The quantitative location comparison uses the same endpoints in the
length and averaging hypotheses. The bound covers qualifying rescaled
windows in their own coordinate. -/
def normalizedLocationCRTStatement : Prop :=
  ∀ {I : Type*} (l : Filter I) (t h P X R Z : I → ℝ)
    (primes old : I → Finset ℕ) (ν μ : I → ℕ → ℝ),
    LocalScale l t h P X primes ν →
    ((∀ᶠ i in l, old i = ∅) ∨ PreviousPrimeBand l t h R old μ) →
    ∀ (a b B C : ℝ), 0 < a → a < b →
    (∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      ∀ (K : ℕ) (V : ℝ → ℝ),
      (∀ z ∈ locationRange (Z i) a b, 0 ≤ V z ∧
        (ShortInterval.mk z (V z)).integers.card ≤ K) →
      ((∃ v : ℝ, 0 ≤ v ∧ ∀ z ∈ locationRange (Z i) a b, V z = v) ∨
       (∃ θ : ℝ, 0 ≤ θ ∧ ∀ z ∈ locationRange (Z i) a b, V z = θ * z)) →
      ∀ (M : ℝ), 0 ≤ M → (K + 1 : ℝ) * M ≤ P i ^ C →
      ∀ (F : ℝ → ℕ → (∀ p : (primes i ∪ old i : Finset ℕ),
        ZMod (squaredPrimeModulus (primes i ∪ old i) p)) → ℝ),
      (∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ N ≤ K, ∀ r, |F u N r| ≤ M) →
      (∀ N r, Measurable (fun u => F u N r)) →
      let E := Set.Ioc (a * Z i) (b * Z i)
      let N := fun z => (ShortInterval.mk z (V z)).integers.card
      |(∫ z in E, F (Int.fract z) (N z) (residueAt _ ⌊z⌋)) -
        (∫ z in E, residueMean _ (F (Int.fract z) (N z)))| /
        ((b - a) * Z i) ≤ X i ^ (-1 + ε)

/-- A uniform polynomial length bound gives a polynomial number of
integer lengths for the fractional-part decomposition. -/
def integerWindowBoundStatement : Prop :=
  ∀ (V : ℝ → ℝ) (E : Set ℝ) (M : ℝ), 0 ≤ M →
    (∀ z ∈ E, 0 ≤ V z ∧ V z ≤ M) →
    ∃ K : ℕ, (K : ℝ) ≤ M + 2 ∧
      ∀ z ∈ E, 0 ≤ V z ∧ (ShortInterval.mk z (V z)).integers.card ≤ K

def intervalRegimeLocationInputsStatement : Prop :=
  ∀ {I : Type*} (l : Filter I) (t h P X Z : I → ℝ) (a b : ℝ)
    (J : ℕ) (V : I → ℕ → ℝ → ℝ),
    GrowthRegime l t h P → IntervalRegime l h P X Z a b J V →
    ∃ B C : ℝ, (∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i) ∧
      ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → j ≤ J →
        ∃ K : ℕ, (K + 1 : ℝ) ≤ P i ^ C ∧
          (∀ z ∈ locationRange (Z i) a b, 0 ≤ V i j z ∧
            (ShortInterval.mk z (V i j z)).integers.card ≤ K) ∧
          ((∃ v : ℝ, 0 ≤ v ∧ ∀ z ∈ locationRange (Z i) a b, V i j z = v) ∨
           (∃ θ : ℝ, 0 ≤ θ ∧ ∀ z ∈ locationRange (Z i) a b, V i j z = θ * z))

def rescaledLocationWindowStatement : Prop :=
  ∀ (Z a b δ : ℝ) (V : ℝ → ℝ), 0 < δ →
    (∀ z, z ∈ locationRange (Z / δ) a b ↔ δ * z ∈ locationRange Z a b) ∧
    (∀ z, ShortInterval.mk z (V (δ * z) / δ) = (ShortInterval.mk (δ * z) (V (δ * z))).divide δ) ∧
    (((∃ v : ℝ, 0 ≤ v ∧ ∀ z ∈ locationRange Z a b, V z = v) ∨
      (∃ θ : ℝ, 0 ≤ θ ∧ ∀ z ∈ locationRange Z a b, V z = θ * z)) →
     ((∃ v : ℝ, 0 ≤ v ∧ ∀ z ∈ locationRange (Z / δ) a b, V (δ * z) / δ = v) ∨
      (∃ θ : ℝ, 0 ≤ θ ∧ ∀ z ∈ locationRange (Z / δ) a b, V (δ * z) / δ = θ * z)))

def rescaledLocationScaleStatement : Prop :=
  ∀ {I : Type*} (l : Filter I) (t h P X Z : I → ℝ)
    (s : I → Finset ℕ) (ν : I → ℕ → ℝ) (B C : ℝ), 0 ≤ B → 0 ≤ C →
    LocalScale l t h P X s ν →
    (∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧
      Z i ≤ X i * Real.log (X i) ^ B) →
    ∀ᶠ i in l, ∀ δ : ℝ, 1 ≤ δ → δ ≤ P i ^ C →
      X i * Real.log (X i) ^ (-(B + C)) ≤ Z i / δ ∧
      Z i / δ ≤ X i * Real.log (X i) ^ (B + C)

/-- Averages over the independent draws of divisors at the vertices. -/
def jointDensityStatement : Prop := by
  classical
  exact
    ∀ {I : Type*} [Fintype I] (labels : I → Finset ℕ) (ν : I → ℕ → ℝ)
      (b : I → ℤ) (J : ShortInterval),
      (∀ i, IsProbabilityWeight (labels i) (ν i)) →
      (∀ i d, d ∈ labels i → 0 < d) → 0 < J.length →
      let S := Fintype.piFinset labels
      let prob := fun d : I → ℕ => ∏ i, ν i (d i)
      let D := fun d : I → ℕ => ∏ i, (d i : ℝ)
      |(∑ n ∈ J.integers, ∏ i, ∑ d ∈ labels i, ν i d *
          (if (d : ℤ) ∣ n + b i then (d : ℝ) else 0)) / J.length -
        ∑ d ∈ S, prob d * (if CongruenceSpec.Compatible Finset.univ d b then
          D d / ((Finset.univ.lcm d : ℕ) : ℝ) else 0)| ≤
        (∑ d ∈ S, prob d * D d) / J.length

/-- Number of successes in a finite independent residue experiment. -/
def successCount {I : Type*} [Fintype I] (d : I → ℕ)
    (A : ∀ i, Finset (ZMod (d i))) (x : ∀ i, ZMod (d i)) : ℕ :=
  (Finset.univ.filter fun i => x i ∈ A i).card

def factorialMomentStatement : Prop :=
  ∀ {I : Type*} [Fintype I] (d : I → ℕ) [∀ i, NeZero (d i)]
    (A : ∀ i, Finset (ZMod (d i))) (m : ℕ),
    residueMean d (fun x => ((successCount d A x).choose m : ℝ)) ≤
      (∑ i, (A i).card / (d i : ℝ)) ^ m / (m.factorial : ℝ)

inductive WeightKind
  | current | previous | product

def localWeight (kind : WeightKind) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (old : Option (Finset ℕ × (ℕ → ℝ))) (n : ℕ) : ℝ :=
  match kind with
  | .current => currentWeight primes ν n
  | .previous => previousWeight old n
  | .product => previousWeight old n * currentWeight primes ν n

def longMean (J : ShortInterval) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ J.integers, f n.toNat) / J.length

/-- Long intervals with positive sampling locations and lengths within
fixed powers of log X of X. The fixed constants are uniform in J. -/
def LongIntervals {I : Type*} (l : Filter I) (X : I → ℝ) (J : I → ShortInterval) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in l, 0 ≤ (J i).v ∧
    X i * Real.log (X i) ^ (-B) ≤ (J i).length ∧
    (J i).length ≤ X i * Real.log (X i) ^ B

def oldLaw {I : Type*} (useOld : Bool) (old : I → Finset ℕ) (μ : I → ℕ → ℝ)
    (i : I) : Option (Finset ℕ × (ℕ → ℝ)) :=
  if useOld then some (old i, μ i) else none

def longWeightMomentsStatement : Prop :=
  ∀ {I : Type*} (l : Filter I) (t h P X R : I → ℝ)
    (primes old : I → Finset ℕ) (ν μ : I → ℕ → ℝ) (useOld : Bool),
    LocalScale l t h P X primes ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    ∀ kind : WeightKind,
    let D := fun i => localWeight kind (primes i) (ν i) (oldLaw useOld old μ i)
    (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, 0 ≤ B → ∀ᶠ i in l, ∀ J : ShortInterval, 0 ≤ J.v →
        X i * Real.log (X i) ^ (-B) ≤ J.length →
        |longMean J (fun n => D i n ^ m)| ≤ Real.exp (t i ^ C)) ∧
    (∀ J : I → ShortInterval, LongIntervals l X J →
      InverseScaleError l X (fun i => longMean (J i) (D i) - 1)) ∧
    (∀ A : ℝ, 0 < A → ∃ K : I → ℝ, QBound l t K ∧
      ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in l, ∀ J : ShortInterval, 0 ≤ J.v →
        X i * Real.log (X i) ^ (-B) ≤ J.length →
        |longMean J (fun n => if K i < D i n then D i n ^ m else 0)| ≤
          c * Real.exp (-(t i ^ A)))

/-- The harmless max makes the ambient residue rings finite even at indices
outside the eventual prime-band regime. -/
def currentModulus (s : Finset ℕ) (p : s) : ℕ := max 1 p.val

instance (s : Finset ℕ) (p : s) : NeZero (currentModulus s p) :=
  ⟨by simp [currentModulus]⟩

def gridWeight (s : Finset ℕ) (ν : ℕ → ℝ)
    (r : ∀ p : s, ZMod (currentModulus s p)) (i : ℤ) : ℝ :=
  ∑ p : s, if (i : ZMod (currentModulus s p)) = r p then ν p.val * p.val else 0

def independentMaximumStatement : Prop :=
  ∀ {I : Type*} (l : Filter I) (t h P X : I → ℝ)
    (primes : I → Finset ℕ) (ν : I → ℕ → ℝ),
    LocalScale l t h P X primes ν → ∀ J : ℕ,
    ∃ K : I → ℝ, QBound l t K ∧
      ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ a : ℤ,
        ∀ N : ℕ, (N : ℝ) ≤ P i ^ (J + 3) →
        residueMean (currentModulus (primes i)) (fun r =>
          if ∃ n ∈ Finset.Ioc a (a + (N : ℤ)), K i < gridWeight (primes i) (ν i) r n
          then 1 else 0) ≤ c * Real.exp (-(t i ^ A))

end

end LocalUniformity.WeightMomSpec
