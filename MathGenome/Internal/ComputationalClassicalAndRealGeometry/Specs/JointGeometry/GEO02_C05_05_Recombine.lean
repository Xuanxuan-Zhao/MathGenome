import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_04
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace Specs.GEO02.Recombine

open Polynomial Hensel

noncomputable def bound (f : Polynomial ℤ) : ℕ :=
  f.leadingCoeff.natAbs *
    (1 + (1 + (Finset.range f.natDegree).sup (fun i => (f.coeff i).natAbs))) ^ f.natDegree

noncomputable def normalized (N : ℕ) (f : Polynomial ℤ) : Polynomial (ZMod N) :=
  C ((f.leadingCoeff : ZMod N)⁻¹) * f.map (Int.castRingHom (ZMod N))

noncomputable def centered {N : ℕ} (A : Polynomial (ZMod N)) : Polynomial ℤ :=
  ∑ i ∈ A.support, monomial i (A.coeff i).valMinAbs

noncomputable def candidate {p k n : ℕ} (G : Fin n → Polynomial (Coeff p k))
    (s : Finset (Fin n)) (b : ℤ) : Polynomial ℤ :=
  centered (C (b : Coeff p k) * ∏ i ∈ s, G i)

def Admissible {n : ℕ} (f : Polynomial ℤ) (s : Finset (Fin n)) (b : ℤ) : Prop :=
  s.Nonempty ∧ s ≠ Finset.univ ∧ 0 < b ∧ b ∣ f.leadingCoeff

/-- A good prime preserves the leading coefficient and has square-free reduction.
The supplied distinct irreducible factors give the latter condition via their product. -/
def GoodFactors {p n : ℕ} (f : Polynomial ℤ) (g : Fin n → Polynomial (ZMod p)) : Prop :=
  (f.leadingCoeff : ZMod p) ≠ 0 ∧
  (∀ i, (g i).Monic ∧ Irreducible (g i)) ∧ Function.Injective g ∧
  (∏ i, g i) = normalized p f

def liftExists : Prop :=
  ∀ {p k n : ℕ} [Fact p.Prime] (f : Polynomial ℤ) (g : Fin n → Polynomial (ZMod p)),
    GoodFactors f g → ∃! G, IsFactorization (normalized (p ^ (k + 1)) f) g G

def candidateShape : Prop :=
  ∀ {p k n : ℕ} [Fact p.Prime] (f : Polynomial ℤ) (g : Fin n → Polynomial (ZMod p))
    (G : Fin n → Polynomial (Coeff p k)),
    0 < f.natDegree → 0 < f.leadingCoeff → 2 * bound f < p ^ (k + 1) →
    GoodFactors f g → IsFactorization (normalized (p ^ (k + 1)) f) g G →
    ∀ s b, Admissible f s b →
      (candidate G s b).leadingCoeff = b ∧
      (candidate G s b).natDegree = (∏ i ∈ s, G i).natDegree ∧
      0 < (candidate G s b).natDegree ∧ (candidate G s b).natDegree < f.natDegree

def candidateComplete : Prop :=
  ∀ {p k n : ℕ} [Fact p.Prime] (f : Polynomial ℤ) (g : Fin n → Polynomial (ZMod p))
    (G : Fin n → Polynomial (Coeff p k)),
    0 < f.natDegree → 0 < f.leadingCoeff → 2 * bound f < p ^ (k + 1) →
    GoodFactors f g → IsFactorization (normalized (p ^ (k + 1)) f) g G →
    ∀ h : Polynomial ℤ, h ∣ f → 0 < h.natDegree → h.natDegree < f.natDegree →
      0 < h.leadingCoeff →
      ∃ s, Admissible f s h.leadingCoeff ∧ candidate G s h.leadingCoeff = h

/-- Increasing coefficient indices, with trailing zeros allowed. -/
noncomputable def ofCoefficients (l : List ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range l.length, monomial i (l[i]?.getD 0)

/-- Given the pseudo-quotient and remainder as finite coefficient lists,
test zero remainder and exact scalar divisibility, returning the divided list. -/
def divideCoefficients (d : ℤ) (q r : List ℤ) : Option (List ℤ) :=
  if r.all (· == 0) && q.all (fun a => a % d == 0) then
    some (q.map (· / d))
  else none

def exactTest : Prop :=
  ∀ (f g : Polynomial ℤ) (q r : List ℤ), g ≠ 0 →
    PseudoDivision.Exact f g (ofCoefficients q, ofCoefficients r) →
    let d := g.leadingCoeff ^ PseudoDivision.exponent f g
    (g ∣ f ↔ (divideCoefficients d q r).isSome = true) ∧
    ∀ l, divideCoefficients d q r = some l → f = g * ofCoefficients l

def irreducibleOfExhaustion : Prop :=
  ∀ {p k n : ℕ} [Fact p.Prime] (f : Polynomial ℤ) (g : Fin n → Polynomial (ZMod p))
    (G : Fin n → Polynomial (Coeff p k)),
    f.IsPrimitive → 0 < f.natDegree → 0 < f.leadingCoeff → 2 * bound f < p ^ (k + 1) →
    GoodFactors f g → IsFactorization (normalized (p ^ (k + 1)) f) g G →
    (∀ s b, Admissible f s b → ¬ candidate G s b ∣ f) →
    Irreducible (f.map (Int.castRingHom ℚ))

/-- Enumerate the finite parameter set using a powerset and a bounded divisor search. -/
def recombinationIndices (n a : ℕ) : Finset (Finset (Fin n) × ℕ) :=
  ((Finset.univ : Finset (Fin n)).powerset ×ˢ Finset.range (a + 1)).filter
    (fun x => x.1.Nonempty ∧ x.1 ≠ Finset.univ ∧ 0 < x.2 ∧ x.2 ∣ a)

def indexType := ∀ n a : ℕ, Finset (Finset (Fin n) × ℕ)

def indexCorrect : Prop :=
  ∀ {n : ℕ} {f : Polynomial ℤ}, 0 < f.leadingCoeff →
    ∀ (s : Finset (Fin n)) (b : ℕ),
      (s, b) ∈ recombinationIndices n f.leadingCoeff.natAbs ↔ Admissible f s b

abbrev StoredCheck :=
  ∀ (E : JointGeometry.EffectiveRing ℤ) (order : JointGeometry.StorageOrder 1),
    PseudoDivision.Stored E order → PseudoDivision.Stored E order → Option (List ℤ)

def storedCheckCorrect (check : StoredCheck) : Prop :=
  ∀ (E : JointGeometry.EffectiveRing ℤ) (order : JointGeometry.StorageOrder 1)
    (f g : PseudoDivision.Stored E order),
    let F := f.val.denoteUnivariate E.toScalarCoding
    let G := g.val.denoteUnivariate E.toScalarCoding
    G ≠ 0 →
      (G ∣ F ↔ (check E order f g).isSome = true) ∧
        ∀ q, check E order f g = some q → F = G * ofCoefficients q

def effectiveExactTest : Prop := ∃ check : StoredCheck, storedCheckCorrect check

/-- Dividends, divisors and returned quotients use finite lists of ordinary signed
integers in increasing degree order. The all-zero divisor is rejected. -/
def signedCheckType := List ℤ → List ℤ → Option (List ℤ)

/-- Exact divisibility and verification of the returned product on signed inputs. -/
def signedCheckCorrect (check : signedCheckType) : Prop :=
  ∀ f g : List ℤ,
    (ofCoefficients g = 0 → check f g = none) ∧
    (ofCoefficients g ≠ 0 →
      (ofCoefficients g ∣ ofCoefficients f ↔ (check f g).isSome = true) ∧
      ∀ q, check f g = some q → ofCoefficients f = ofCoefficients g * ofCoefficients q)

def effectiveSignedExactTest : Prop := ∃ check : signedCheckType, signedCheckCorrect check

end Specs.GEO02.Recombine
