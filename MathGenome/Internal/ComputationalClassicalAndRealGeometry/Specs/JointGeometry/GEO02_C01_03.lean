import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01

namespace Specs.GEO02.UnitDivision

open JointGeometry Specs.GEO02.Arithmetic
open Polynomial

universe u

variable {R : Type u} [CommRing R]

/-- Internal entries carry scalar code validity, which lets the loop use the effective
ring operations after every cancellation. -/
abbrev Entries (E : EffectiveRing R) := List (Entry E 1)

def storage {E : EffectiveRing R} (xs : Entries E) : SparseStorage 1 :=
  xs.map Entry.raw

def lookup (E : EffectiveRing R) (a : Exponent 1) :
    Entries E → {c // E.toScalarCoding.Valid c}
  | [] => ⟨E.zeroCode, ⟨0, E.zero_correct⟩⟩
  | e :: es => if a = e.1 then e.2 else lookup E a es

def addEntries (E : EffectiveRing R) (order : StorageOrder 1) (xs ys : Entries E) :
    Entries E :=
  (xs.merge ys (storageLE order)).foldr (normalizeStep E) []

def mulEntries (E : EffectiveRing R) (order : StorageOrder 1) (xs ys : Entries E) :
    Entries E :=
  let products := xs.flatMap fun a => ys.map fun b =>
    (a.1 + b.1, mulCode E a.2 b.2)
  (products.mergeSort (storageLE order)).foldr (normalizeStep E) []

def negEntries (E : EffectiveRing R) (xs : Entries E) : Entries E :=
  xs.map fun a => (a.1, negCode E a.2)

def cancellationTerm (E : EffectiveRing R) (inverse : {c // E.toScalarCoding.Valid c})
    (n : ℕ) (r : Entries E) : Entries E :=
  let d := natDegree (storage r)
  [(fun _ => d - n, mulCode E inverse (lookup E (fun _ => d) r))]

/-- If the remainder has degree at least that of the divisor, cancel one leading
term and recursively divide what is left. The initial fuel bounds all cancellations. -/
def divideLoop (E : EffectiveRing R) (order : StorageOrder 1)
    (inverse : {c // E.toScalarCoding.Valid c}) (g : Entries E) (n : ℕ) :
    ℕ → Entries E → Entries E × Entries E
  | 0, r => ([], r)
  | fuel + 1, r =>
      if degree (storage r) < (n : WithBot ℕ) then ([], r)
      else
        let v := cancellationTerm E inverse n r
        let r' := addEntries E order r (negEntries E (mulEntries E order v g))
        let qr := divideLoop E order inverse g n fuel r'
        (addEntries E order v qr.1, qr.2)

def divide (E : EffectiveRing R) (order : StorageOrder 1)
    (inverse : {c // E.toScalarCoding.Valid c}) (f g : SparseStorage 1)
    (hf : f.Valid E.toScalarCoding order) (hg : g.Valid E.toScalarCoding order) :
    SparseStorage 1 × SparseStorage 1 :=
  let qr := divideLoop E order inverse (coded E g (fun e he => (hg.2 e he).1))
    (natDegree g) (natDegree f + 1) (coded E f (fun e he => (hf.2 e he).1))
  (storage qr.1, storage qr.2)

def divideType :=
  ∀ {R : Type u} [CommRing R] (E : EffectiveRing R) (order : StorageOrder 1),
    {c // E.toScalarCoding.Valid c} → (f g : SparseStorage 1) →
    f.Valid E.toScalarCoding order → g.Valid E.toScalarCoding order →
    SparseStorage 1 × SparseStorage 1

/-- The equation and strict remainder bound for a divisor of degree `n`. -/
def IsDivision (f g : Polynomial R) (n : ℕ) (q r : Polynomial R) : Prop :=
  f = q * g + r ∧ (r = 0 ∨ r.degree < (n : WithBot ℕ))

def divideExact : Prop :=
  ∀ {R : Type u} [CommRing R] (E : EffectiveRing R) (order : StorageOrder 1)
    (inverse : {c // E.toScalarCoding.Valid c}) (f g : SparseStorage 1)
    (hf : f.Valid E.toScalarCoding order) (hg : g.Valid E.toScalarCoding order)
    (n : ℕ),
    let F := f.denoteUnivariate E.toScalarCoding
    let G := g.denoteUnivariate E.toScalarCoding
    G.degree = (n : WithBot ℕ) →
    E.toScalarCoding.value inverse.val * G.leadingCoeff = 1 →
    let qr := divide E order inverse f g hf hg
    qr.1.Valid E.toScalarCoding order ∧ qr.2.Valid E.toScalarCoding order ∧
      IsDivision F G n (qr.1.denoteUnivariate E.toScalarCoding)
        (qr.2.denoteUnivariate E.toScalarCoding)

/-- Uniqueness ranges over all polynomial quotients and remainders. -/
def divisionUnique : Prop :=
  ∀ {R : Type u} [CommRing R] (f g : Polynomial R) (n : ℕ) (inverse : R),
    g.degree = (n : WithBot ℕ) → inverse * g.leadingCoeff = 1 →
    ∀ (q r q' r' : Polynomial R), IsDivision f g n q r → IsDivision f g n q' r' →
      q = q' ∧ r = r'

/-- Every semantic dividend and divisor in the effective ring are covered by the
coded algorithm, and determine a unique semantic pair. -/
def existsUniqueDivision : Prop :=
  ∀ {R : Type u} [CommRing R] (_E : EffectiveRing R) (f g : Polynomial R) (n : ℕ)
    (inverse : R),
    g.degree = (n : WithBot ℕ) → inverse * g.leadingCoeff = 1 →
    ∃! qr : Polynomial R × Polynomial R, IsDivision f g n qr.1 qr.2

end Specs.GEO02.UnitDivision
