import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Instances.ZMod

open scoped ENNReal Topology
open Filter MeasureTheory Set TopologicalSpace

namespace LocalUniformity.Compatible

noncomputable section

variable (p : ℕ) [Fact p.Prime]
instance (priority := 100) : MeasurableSpace ℤ_[p] := borel _
instance : BorelSpace ℤ_[p] := ⟨rfl⟩

/-- The coordinates of the compatible residue model, including the trivial level zero. -/
def residue (a : ℕ) : ℤ_[p] →+* ZMod (p ^ a) := PadicInt.toZModPow a

/-- Normalized additive Haar probability on the compact ring of p-adic integers. -/
def haar : Measure ℤ_[p] := Measure.addHaarMeasure (⊤ : PositiveCompacts ℤ_[p])

/-- The additive valuation, with value infinity at zero. -/
def valuation (x : ℤ_[p]) : WithTop ℤ := Padic.addValuation (x : ℚ_[p])

/-- The normalized law of a finite family of prime coordinates. -/
def primeLaw (S : Finset {q : ℕ // q.Prime}) :
    Measure ((q : S) → @PadicInt q.val.val ⟨q.val.property⟩) :=
  Measure.pi (fun q : S => @haar q.val.val ⟨q.val.property⟩)

def haarPower (d : ℕ) : Measure (Fin d → ℤ_[p]) :=
  Measure.pi (fun _ : Fin d => haar p)

def polynomialZeros (d : ℕ) (P : MvPolynomial (Fin d) ℤ) : Set (Fin d → ℤ_[p]) :=
  {x | P.eval₂ (Int.castRingHom ℤ_[p]) x = 0}

def residueZeros (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (a : ℕ) :
    Set (Fin d → ZMod (p ^ a)) :=
  {x | P.eval₂ (Int.castRingHom (ZMod (p ^ a))) x = 0}

def rootProportion (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (a : ℕ) : ℝ≥0∞ :=
  (Nat.card (residueZeros p d P a) : ℝ≥0∞) / (p : ℝ≥0∞) ^ (a * d)

def residueType := ∀ (p : ℕ) [Fact p.Prime] (a : ℕ), ℤ_[p] →+* ZMod (p ^ a)
def haarType := ∀ (p : ℕ) [Fact p.Prime], Measure ℤ_[p]
def valuationType := ∀ (p : ℕ) [Fact p.Prime], ℤ_[p] → WithTop ℤ
def primeLawType := ∀ (S : Finset {q : ℕ // q.Prime}),
  Measure ((q : S) → @PadicInt q.val.val ⟨q.val.property⟩)
def haarPowerType := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), Measure (Fin d → ℤ_[p])
def polynomialZerosType := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ),
  MvPolynomial (Fin d) ℤ → Set (Fin d → ℤ_[p])
def residueZerosType := ∀ (p : ℕ) (d : ℕ), MvPolynomial (Fin d) ℤ →
  (a : ℕ) → Set (Fin d → ZMod (p ^ a))
def rootProportionType := ℕ → (d : ℕ) → MvPolynomial (Fin d) ℤ → ℕ → ℝ≥0∞

def residueCompatibleStatement : Prop :=
  ∀ (m n : ℕ), m ≤ n → ∀ x : ℤ_[p],
    ZMod.cast (residue p n x) = residue p m x

def residueExistsUniqueStatement : Prop :=
  ∀ r : (n : ℕ) → ZMod (p ^ n),
    (∀ m n : ℕ, m ≤ n → ZMod.cast (r n) = r m) →
    ∃! x : ℤ_[p], ∀ n, residue p n x = r n

def residueSurjectiveStatement : Prop :=
  ∀ a : ℕ, Function.Surjective (residue p a)

def haarProbabilityStatement : Prop := IsProbabilityMeasure (haar p)

def haarTranslationStatement : Prop :=
  ∀ t : ℤ_[p], Measure.map (fun x : ℤ_[p] => t + x) (haar p) = haar p

def cylinderMassStatement : Prop :=
  ∀ (a : ℕ) (r : ZMod (p ^ a)),
    haar p ((residue p a) ⁻¹' {r}) = ((p : ℝ≥0∞) ^ a)⁻¹

def cylinderSets (p : ℕ) [Fact p.Prime] : Set (Set ℤ_[p]) :=
  {U | ∃ (a : ℕ) (r : ZMod (p ^ a)), U = (residue p a) ⁻¹' {r}}

def cylinderSetsType := ∀ (p : ℕ) [Fact p.Prime], Set (Set ℤ_[p])

def cylindersGenerateStatement : Prop :=
  borel ℤ_[p] = MeasurableSpace.generateFrom (cylinderSets p)

def haarUniqueStatement : Prop :=
  ∀ μ : Measure ℤ_[p],
    (∀ (a : ℕ) (r : ZMod (p ^ a)),
      μ ((residue p a) ⁻¹' {r}) = ((p : ℝ≥0∞) ^ a)⁻¹) →
    μ = haar p

def primeCylindersStatement : Prop :=
  ∀ (S : Finset {q : ℕ // q.Prime}) (a : S → ℕ)
    (r : (q : S) → ZMod (q.val.val ^ a q)),
    primeLaw S {x | ∀ q : S, @residue q.val.val ⟨q.val.property⟩ (a q) (x q) = r q} =
      ∏ q : S, ((q.val.val : ℝ≥0∞) ^ a q)⁻¹

def singletonNullStatement : Prop := ∀ x : ℤ_[p], haar p {x} = 0

def integerEmbeddingStatement : Prop := Function.Injective (Int.castRingHom ℤ_[p])

def domainStatement : Prop := IsDomain ℤ_[p]

def valuationZeroStatement : Prop := valuation p 0 = ⊤

def valuationMulStatement : Prop :=
  ∀ x y : ℤ_[p], valuation p (x * y) = valuation p x + valuation p y

def unitDecompositionStatement : Prop :=
  ∀ x : ℤ_[p], x ≠ 0 →
    ∃ (n : ℕ) (u : ℤ_[p]ˣ), valuation p x = (n : ℤ) ∧ x = (p : ℤ_[p]) ^ n * u

/-- The valuation counts the initial zero digits, including all digits at zero. -/
def valuationResidueStatement : Prop :=
  ∀ (x : ℤ_[p]) (a : ℕ), (a : WithTop ℤ) ≤ valuation p x ↔ residue p a x = 0

def fractionValuationStatement : Prop :=
  IsFractionRing ℤ_[p] ℚ_[p] ∧
    ∀ (x y : ℤ_[p]), y ≠ 0 →
      Padic.addValuation ((x : ℚ_[p]) / (y : ℚ_[p])) =
        valuation p x - valuation p y

def rootProportionMeasureStatement : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (a : ℕ),
    haarPower p d {x | (fun i => residue p a (x i)) ∈ residueZeros p d P a} =
      rootProportion p d P a

def polynomialNullStatement : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℤ), P ≠ 0 →
    haarPower p d (polynomialZeros p d P) = 0

def rootProportionLimitStatement : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℤ), P ≠ 0 →
    Tendsto (rootProportion p d P) atTop (𝓝 0)

def rootProportionRealLimitStatement : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℤ), P ≠ 0 →
    Tendsto (fun a => (rootProportion p d P a).toReal) atTop (𝓝 0)

end

namespace Expected

def residueCompatibleStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.residueCompatibleStatement p

def residueExistsUniqueStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.residueExistsUniqueStatement p

def residueSurjectiveStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.residueSurjectiveStatement p

def haarProbabilityStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.haarProbabilityStatement p

def haarTranslationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.haarTranslationStatement p

def cylinderMassStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.cylinderMassStatement p

def singletonNullStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.singletonNullStatement p

def integerEmbeddingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.integerEmbeddingStatement p

def domainStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.domainStatement p

def valuationZeroStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.valuationZeroStatement p

def valuationMulStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.valuationMulStatement p

def unitDecompositionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.unitDecompositionStatement p

def valuationResidueStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.valuationResidueStatement p

def fractionValuationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.fractionValuationStatement p

def rootProportionMeasureStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.rootProportionMeasureStatement p

def polynomialNullStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.polynomialNullStatement p

def rootProportionLimitStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.rootProportionLimitStatement p

def cylindersGenerateStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.cylindersGenerateStatement p

def haarUniqueStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.haarUniqueStatement p

def rootProportionRealLimitStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Compatible.rootProportionRealLimitStatement p

end Expected

end LocalUniformity.Compatible
