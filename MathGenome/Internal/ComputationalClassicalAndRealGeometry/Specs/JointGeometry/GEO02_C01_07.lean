import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_07_Cofactors

namespace JointGeometry.SubresultantSpec

open Polynomial
open scoped Classical

universe u v

/-- The first nonzero subresultant, or the last input if all minors vanish,
gives the monic gcd after extension to the fraction field and normalization. -/
def gcdDetection : Prop :=
  ∀ {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (f g : R[X]) (_hf : f ≠ 0) (_hg : g ≠ 0)
    (hm : g.natDegree ≤ f.natDegree) (_hn : 0 < g.natDegree),
    let φ := algebraMap R K
    let h := normalize (EuclideanDomain.gcd (f.map φ) (g.map φ))
    let d := h.natDegree
    (∃ hd : d < g.natDegree,
      (∀ (j : ℕ) (hj : j < d), subresultantPolynomial f g hm (hj.trans hd) = 0) ∧
      subresultantPolynomial f g hm hd ≠ 0 ∧
      (∃ c : Kˣ, (subresultantPolynomial f g hm hd).map φ = C (c : K) * h) ∧
      normalize ((subresultantPolynomial f g hm hd).map φ) = h) ∨
    (d = g.natDegree ∧
      (∀ (j : ℕ) (hj : j < g.natDegree), subresultantPolynomial f g hm hj = 0) ∧
      h = normalize (g.map φ))

/-- The constant second input has monic gcd one. -/
def gcdConstantRight : Prop :=
  ∀ {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (f g : R[X]), g ≠ 0 → g.natDegree = 0 →
    normalize (EuclideanDomain.gcd (f.map (algebraMap R K)) (g.map (algebraMap R K))) = 1

open Specs.GEO02.Arithmetic

variable {R : Type u} [CommRing R]

abbrev ScalarCode (E : EffectiveRing R) := {c // E.toScalarCoding.Valid c}

private def zeroCode (E : EffectiveRing R) : ScalarCode E :=
  ⟨E.zeroCode, ⟨0, E.zero_correct⟩⟩

private def oneCode (E : EffectiveRing R) : ScalarCode E :=
  ⟨E.oneCode, ⟨1, E.one_correct⟩⟩

private def sumCodes (E : EffectiveRing R) : (k : ℕ) → (Fin k → ScalarCode E) → ScalarCode E
  | 0, _ => zeroCode E
  | k + 1, entries => addCode E (entries 0) (sumCodes E k (fun i => entries i.succ))

private def signCode (E : EffectiveRing R) : ℕ → ScalarCode E
  | 0 => oneCode E
  | k + 1 => negCode E (signCode E k)

/-- Evaluate by expansion along the first row using certified scalar operations.
The recursive calls reduce the matrix dimension. -/
def determinantCode (E : EffectiveRing R) :
    (k : ℕ) → Matrix (Fin k) (Fin k) (ScalarCode E) → ScalarCode E
  | 0, _ => oneCode E
  | k + 1, A => sumCodes E (k + 1) fun i =>
      mulCode E (mulCode E (signCode E i.val) (A 0 i))
        (determinantCode E k (A.submatrix Fin.succ i.succAbove))

/-- Use coefficient tables for the two inputs. A shift inserts zeros below
its shift degree. The columns are read in the order of the specified minor. -/
def minorCode (E : EffectiveRing R) (f g : ℕ → ScalarCode E)
    (m n j : ℕ) (i : Fin (j + 1)) : ScalarCode E :=
  let shift (p : ℕ → ScalarCode E) (k d : ℕ) :=
    if k ≤ d then p (d - k) else zeroCode E
  determinantCode E (rowCount m n j) (Matrix.of fun r c =>
    let d := if c.val + 1 < rowCount m n j then columnCount m n j - 1 - c.val else i.val
    Fin.addCases (fun k : Fin (n - j) => shift f k.val d)
      (fun k : Fin (m - j) => shift g k.val d) r)

/-- Every computed code gives the corresponding coefficient of D_j. -/
def effectiveCoefficient : Prop :=
  ∀ {R : Type u} [CommRing R] (E : EffectiveRing R)
    (f g : R[X]) (F G : ℕ → ScalarCode E)
    (_hF : ∀ k, E.toScalarCoding.value (F k).val = f.coeff k)
    (_hG : ∀ k, E.toScalarCoding.value (G k).val = g.coeff k)
    {m n j : ℕ} (hm : n ≤ m) (hj : j < n) (i : Fin (j + 1)),
    E.toScalarCoding.value (minorCode E F G m n j i).val =
      (subresultantPolynomial f g hm hj).coeff i.val

/-- At the first nonzero subresultant the principal coefficient is
nonzero, so testing only principal coefficients suffices for the search. -/
def firstPrincipalIndex (E : EffectiveRing R) (F G : ℕ → ScalarCode E) (m n : ℕ) :
    Option ℕ :=
  (List.range n).find? fun j => !isZero E (minorCode E F G m n j (Fin.last j))

/-- The output is a numerator coefficient accessor and one common denominator.
For a constant second input the scan is empty and this represents one. -/
def gcdFractionCodes (E : EffectiveRing R) (F G : ℕ → ScalarCode E) (m n : ℕ) :
    (ℕ → ScalarCode E) × ScalarCode E :=
  match firstPrincipalIndex E F G m n with
  | none => (G, G n)
  | some j =>
    (fun k => if hk : k < j + 1 then minorCode E F G m n j ⟨k, hk⟩ else zeroCode E,
      minorCode E F G m n j (Fin.last j))

/-- A scan and coefficient evaluation over R give exact fraction codes for
the monic gcd. The input code accessors may use any valid representation. -/
def effectiveGcd : Prop :=
  ∀ {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (E : EffectiveRing R)
    (f g : R[X]) (_hf : f ≠ 0) (_hg : g ≠ 0) (_hm : g.natDegree ≤ f.natDegree)
    (F G : ℕ → ScalarCode E)
    (_hF : ∀ k, E.toScalarCoding.value (F k).val = f.coeff k)
    (_hG : ∀ k, E.toScalarCoding.value (G k).val = g.coeff k),
    let φ := algebraMap R K
    let h := normalize (EuclideanDomain.gcd (f.map φ) (g.map φ))
    let m := f.natDegree
    let n := g.natDegree
    let out := gcdFractionCodes E F G m n
    firstPrincipalIndex E F G m n = (if h.natDegree < n then some h.natDegree else none) ∧
    E.toScalarCoding.value out.2.val ≠ 0 ∧
    ∀ k, φ (E.toScalarCoding.value (out.1 k).val) /
      φ (E.toScalarCoding.value out.2.val) = h.coeff k

end JointGeometry.SubresultantSpec
