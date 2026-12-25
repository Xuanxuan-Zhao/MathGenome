import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_05_Prime
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_05_Recombine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_02

namespace Specs.GEO02.RationalFactorization

open Polynomial

abbrev IntegerCode := List ℤ
abbrev RationalCode := List ℚ

def rationalPolynomial (l : RationalCode) : Polynomial ℚ :=
  Polynomial.ofFn l.length fun i => l.getD i 0

noncomputable abbrev integerPolynomial := Recombine.ofCoefficients

noncomputable abbrev rationalImage (f : Polynomial ℤ) : Polynomial ℚ :=
  f.map (Int.castRingHom ℚ)

noncomputable def monicImage (f : Polynomial ℤ) : Polynomial ℚ :=
  C ((f.leadingCoeff : ℚ)⁻¹) * rationalImage f

def Part (f : IntegerCode) : Prop :=
  let F := integerPolynomial f
  F.IsPrimitive ∧ 0 < F.leadingCoeff ∧ 0 < F.natDegree ∧ Squarefree (rationalImage F)

abbrev Parts := List (IntegerCode × ℕ)

/-- Each part is primitive with positive leading coefficient. Normalize it to be
monic over the rationals before restoring its recorded multiplicity. -/
def PartsCorrect (f : Polynomial ℚ) (parts : Parts) : Prop :=
  (∀ x ∈ parts, Part x.1 ∧ 0 < x.2) ∧
  (parts.map Prod.snd).Nodup ∧
  parts.Pairwise (fun x y =>
    IsCoprime (rationalImage (integerPolynomial x.1)) (rationalImage (integerPolynomial y.1))) ∧
  f = C f.leadingCoeff *
    (parts.map fun (g, m) => monicImage (integerPolynomial g) ^ m).prod

abbrev Split := Option (IntegerCode × IntegerCode)

/-- The two branches of the finite recombination test. Each accepted result
comes from a subset and divisor in the enumeration and passes exact division.
An exhausted search rejects every enumerated candidate. -/
def RecombinationResult (f : IntegerCode) {p k n : ℕ}
    (G : Fin n → Polynomial (Hensel.Coeff p k)) (result : Split) : Prop :=
  let F := integerPolynomial f
  match result with
  | none => ∀ s b, (s, b) ∈ Recombine.recombinationIndices n F.leadingCoeff.natAbs →
      ¬ Recombine.candidate G s b ∣ F
  | some (g, q) => ∃ s b, (s, b) ∈ Recombine.recombinationIndices n F.leadingCoeff.natAbs ∧
      integerPolynomial g = Recombine.candidate G s b ∧
      F = integerPolynomial g * integerPolynomial q

/-- One modular split at the precision prescribed by the coefficient bound. -/
def ModularSplit (f : IntegerCode) (result : Split) : Prop :=
  let F := integerPolynomial f
  ∃ (p k n : ℕ), GoodPrime.Good F p ∧ 2 * Recombine.bound F < p ^ (k + 1) ∧
    ∃ (g : Fin n → Polynomial (ZMod p)) (G : Fin n → Polynomial (Hensel.Coeff p k)),
      Recombine.GoodFactors F g ∧
      Hensel.IsFactorization (Recombine.normalized (p ^ (k + 1)) F) g G ∧
      RecombinationResult f G result

abbrev Output := ℚ × List (RationalCode × ℕ)

def Correct (f : Polynomial ℚ) (output : Output) : Prop :=
  let factors := output.2.map fun (g, m) => (rationalPolynomial g, m)
  output.1 = f.leadingCoeff ∧
  (∀ x ∈ factors, x.1.Monic ∧ Irreducible x.1 ∧ 0 < x.2 ∧ x.2 = multiplicity x.1 f) ∧
  (factors.map Prod.fst).Nodup ∧
  f = C output.1 * (factors.map fun (g, m) => g ^ m).prod

/-- Relates the returned rational factors to the actual recursive modular calls. -/
abbrev SplitAlgorithm := (f : IntegerCode) → Part f → Split

inductive SplitTree (split : SplitAlgorithm)
    : IntegerCode → List IntegerCode → Prop where
  | leaf {f} (h : Part f) : split f h = none → SplitTree split f [f]
  | branch {f g q l r} (h : Part f) : split f h = some (g, q) →
      SplitTree split g l → SplitTree split q r → SplitTree split f (l ++ r)

def ExactVia (parts : Parts) (split : SplitAlgorithm)
    (f : RationalCode) (output : Output) : Prop :=
  Correct (rationalPolynomial f) output ∧
  ∃ leaves : List (List IntegerCode × ℕ),
    List.Forall₂ (fun x y => SplitTree split x.1 y.1 ∧ x.2 = y.2) parts leaves ∧
    output.2.map (fun (g, m) => (rationalPolynomial g, m)) =
      leaves.flatMap (fun (fs, m) => fs.map fun g => (monicImage (integerPolynomial g), m))

/-- Total finite-data preprocessing and modular splitting, and a fuel-bounded
evaluation whose fuel suffices on each nonzero input. -/
def exactFactorization : Prop :=
  ∃ (prep : (f : RationalCode) → rationalPolynomial f ≠ 0 → Parts) (split : SplitAlgorithm)
    (run : ℕ → (f : RationalCode) → rationalPolynomial f ≠ 0 → Option Output),
    (∀ f hf, PartsCorrect (rationalPolynomial f) (prep f hf)) ∧
    (∀ f hf, ModularSplit f (split f hf)) ∧
    ∀ f hf,
      ∃ fuel out, run fuel f hf = some out ∧ ExactVia (prep f hf) split f out ∧
        ((rationalPolynomial f).natDegree = 0 → out.2 = [])

end Specs.GEO02.RationalFactorization
