import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ValuationLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitLog
import Mathlib.Algebra.MvPolynomial.Degrees

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.LocalLabelsSpec

open CoreSpec

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The label retained in the unit-valued component. -/
noncomputable def unitLabel (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A) (p k : ℕ) : A :=
  if χ (G (p ^ k)) = 0 then 1 else G (p ^ k)

/-- The label removed from the unit-valued component. -/
noncomputable def removedLabel (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A) (p k : ℕ) : A :=
  if χ (G (p ^ k)) = 0 then G (p ^ k) else 1

noncomputable def unitPart (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A) : ℕ → A :=
  PrimePartsSpec.primePowerProduct ∅ (unitLabel χ G)

noncomputable def removedPart (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A) : ℕ → A :=
  PrimePartsSpec.primePowerProduct ∅ (removedLabel χ G)

abbrev unitPartType := type_of% @unitPart
abbrev removedPartType := type_of% @removedPart

noncomputable def zeroPrimeWeight (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A) (p : ℕ) : ℝ :=
  if p.Prime ∧ χ (G p) = 0 then (p : ℝ)⁻¹ else 0

noncomputable def primeSquareWeight (p : ℕ) : ℝ :=
  if p.Prime then ((p : ℝ) ^ 2)⁻¹ else 0

def vanishesStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (b : ℕ), 0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∀ (G : ℕ → A), IsMultiplicative G → ¬ Summable (zeroPrimeWeight χ G) →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N),
      Tendsto (fun j => (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real {n | G n = 0})
        atTop (𝓝 1)

def splitStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (b : ℕ), 0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∀ (G : ℕ → A), IsMultiplicative G →
    IsMultiplicative (unitPart χ G) ∧ IsMultiplicative (removedPart χ G) ∧
    (∀ n : ℕ, 0 < n → IsUnit (unitPart χ G n) ∧
      G n = removedPart χ G n * unitPart χ G n) ∧
    (∀ p k : ℕ, p.Prime → 0 < k →
      unitPart χ G (p ^ k) = unitLabel χ G p k ∧
      removedPart χ G (p ^ k) = removedLabel χ G p k)

def removedAbove (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A) (y : ℕ) : Set ℕ :=
  {n | ∃ p ∈ n.primeFactors, y < p ∧ χ (G (p ^ primeExponent p n)) = 0}

def tailBoundStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A) (N : ℕ) (hN : 0 < N) (y : ℕ),
    (uniformPrefix N hN : Measure ℕ) (removedAbove χ G y) ≤
      (∑' p : ℕ, if y < p then ENNReal.ofReal (zeroPrimeWeight χ G p) else 0) +
      (∑' p : ℕ, if y < p then ENNReal.ofReal (primeSquareWeight p) else 0)

def finiteTableStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A), Summable (zeroPrimeWeight χ G) →
    ∀ ε : ℝ, 0 < ε → ∃ (Q : Finset ℕ) (_ : IsPrimeSet Q)
      (K : ℕ) (table : (Q → Fin (K + 1)) → A),
      ∀ (N : ℕ) (hN : 0 < N),
        (uniformPrefix N hN : Measure ℕ)
          {n | ¬ ∃ a : Q → Fin (K + 1),
            (∀ p : Q, primeExponent p n = (a p : ℕ)) ∧ removedPart χ G n = table a} <
          ENNReal.ofReal ε

def coordinatesStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (b : ℕ), 0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∀ (G : ℕ → A),
      ∃ (v : Phase) (σ : ℕ → ℝ) (a : ℕ → RingHom.ker χ.toRingHom),
        IsMultiplicative v ∧ IsAdditive σ ∧ IsAdditive a ∧
        ∀ n : ℕ, 0 < n →
          unitPart χ G n = ((v n : ℂ) * (Real.exp (σ n) : ℂ)) • UnitLog.exp b (a n : A)

def observationsStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (b : ℕ), 0 < b →
    ∃ (d : ℕ) (B : Module.Basis (Fin d) ℝ (RingHom.ker χ.toRingHom)),
      ∀ (r : A) (L : ℕ → A →ₗ[ℂ] ℂ),
        ∃ P : ℕ → MvPolynomial (Fin d) ℂ, (∀ j, (P j).totalDegree ≤ b - 1) ∧
          ∀ j (x : RingHom.ker χ.toRingHom),
            L j (r * UnitLog.exp b (x : A)) =
              MvPolynomial.eval (fun i => ((B.repr x i : ℝ) : ℂ)) (P j)

/-- One choice of coordinates works for every fixed table entry and every row of
linear forms. The equality holds on all positive inputs of that extended entry. -/
def observationFactorizationStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (b : ℕ), 0 < b → (RingHom.ker χ.toRingHom) ^ b = ⊥ →
    ∀ (G : ℕ → A),
      ∃ (v : Phase) (σ : ℕ → ℝ) (a : ℕ → RingHom.ker χ.toRingHom)
        (d : ℕ) (B : Module.Basis (Fin d) ℝ (RingHom.ker χ.toRingHom)),
        IsMultiplicative v ∧ IsAdditive σ ∧ IsAdditive a ∧
        ∀ (r : A) (L : ℕ → A →ₗ[ℂ] ℂ),
          ∃ P : ℕ → MvPolynomial (Fin d) ℂ, (∀ j, (P j).totalDegree ≤ b - 1) ∧
            ∀ j n : ℕ, 0 < n →
              L j (r * unitPart χ G n) =
                ((v n : ℂ) * (Real.exp (σ n) : ℂ)) *
                  MvPolynomial.eval (fun i => ((B.repr (a n) i : ℝ) : ℂ)) (P j)

end ArithmeticShiftLaws.LocalLabelsSpec
