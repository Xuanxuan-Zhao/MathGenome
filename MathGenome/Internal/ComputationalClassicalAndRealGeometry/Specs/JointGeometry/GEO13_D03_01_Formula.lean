import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_Templates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_Gram
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.Logic.Equiv.Finset
import Mathlib.Logic.Encodable.Pi

namespace JointGeometry.BoundedCertificate

open OrderedRing MvPolynomial
open Specs.JointGeometry.GEO02
open Specs.JointGeometry.GEO13_D03_Templates (HasBoundedCertificate SizeLE)
open Encodable (sortedUniv fintypeEquivFin)

/-- A parameter layout specifies an exponent and a free coefficient coordinate
for each displayed input monomial. An empty list denotes zero. -/
structure Layout (n ng nh nu nf p : ℕ) where
  weak : Fin ng → List ((Fin n → ℕ) × Fin p)
  strict : Fin nh → List ((Fin n → ℕ) × Fin p)
  nonzero : Fin nu → List ((Fin n → ℕ) × Fin p)
  equalities : Fin nf → List ((Fin n → ℕ) × Fin p)

abbrev Exponents (nh nu B : ℕ) := (Fin nh → Fin (B + 1)) × (Fin nu → Fin (B + 1))

abbrev SquareIndex (n B : ℕ) := Fin (Nat.choose (n + B) n)

abbrev WitnessSlot (n ng nh nf B : ℕ) :=
  ((Finset (Fin (ng + nh)) × SquareIndex n B) ⊕ Fin nf) × BoundedGram.Index n B

abbrev witnessCount (n ng nh nf B : ℕ) := Fintype.card (WitnessSlot n ng nh nf B)

abbrev Sparse (n a : ℕ) := List ((Fin n → ℕ) × Term ℚ a)

namespace Sparse

def one : Sparse n a := [(0, .const 1)]

def mul (s t : Sparse n a) : Sparse n a :=
  s.flatMap fun (e, c) => t.map fun (f, d) => (e + f, .mul c d)

def pow (s : Sparse n a) : ℕ → Sparse n a
  | 0 => one
  | b + 1 => mul (pow s b) s

def sum {ι : Type} (l : List ι) (f : ι → Sparse n a) : Sparse n a :=
  l.flatMap f

def prod {ι : Type} (l : List ι) (f : ι → Sparse n a) : Sparse n a :=
  l.foldr (fun i t => mul (f i) t) one

def coefficient (s : Sparse n a) (e : Fin n → ℕ) : Term ℚ a :=
  s.foldr (fun (f, c) t => if f = e then .add c t else t) (.const 0)

def zeroTest (s : Sparse n a) : Formula ℚ a :=
  s.foldr (fun (e, _) t => .conj (.atom .zero (coefficient s e)) t) .verum

noncomputable def polynomial {R : Type*} [CommRing R] (c : ℚ →+* R)
    (x : Fin a → R) (s : Sparse n a) : MvPolynomial (Fin n) R :=
  (s.map fun (e, t) => monomial (Finsupp.equivFunOnFinite.symm e) (t.eval c x)).sum

end Sparse

def inputTerms (k : ℕ) (s : List ((Fin n → ℕ) × Fin p)) : Sparse n (p + k) :=
  s.map fun (e, j) => (e, .var (Fin.castAdd k j))

noncomputable def Layout.system {R : Type*} [Field R] [CharZero R]
    (L : Layout n ng nh nu nf p) (x : Fin p → R) : SignSystem R n ng nh nu nf where
  weak i := (inputTerms 0 (L.weak i)).polynomial (Rat.castHom R) x
  strict i := (inputTerms 0 (L.strict i)).polynomial (Rat.castHom R) x
  nonzero i := (inputTerms 0 (L.nonzero i)).polynomial (Rat.castHom R) x
  equalities i := (inputTerms 0 (L.equalities i)).polynomial (Rat.castHom R) x

def witnessTerms (n ng nh nf B p : ℕ)
    (j : (Finset (Fin (ng + nh)) × SquareIndex n B) ⊕ Fin nf) :
    Sparse n (p + witnessCount n ng nh nf B) :=
  (sortedUniv (BoundedGram.Index n B)).map fun e =>
    (e.val, .var (Fin.natAdd p (fintypeEquivFin ((j, e) : WitnessSlot n ng nh nf B))))

noncomputable def decode {R : Type*} [Field R] [CharZero R]
    (n ng nh nu nf B p : ℕ) (b : Exponents nh nu B)
    (y : Fin (p + witnessCount n ng nh nf B) → R) : SignCertificateData R n ng nh nu nf where
  strictExponent j := b.1 j
  nonzeroExponent j := b.2 j
  squareCount _ := Nat.choose (n + B) n
  square s t := (witnessTerms n ng nh nf B p (.inl (s, t))).polynomial (Rat.castHom R) y
  multiplier l := (witnessTerms n ng nh nf B p (.inr l)).polynomial (Rat.castHom R) y

def certificateTerms (L : Layout n ng nh nu nf p) (B : ℕ) (b : Exponents nh nu B) :
    Sparse n (p + witnessCount n ng nh nf B) :=
  let k := witnessCount n ng nh nf B
  let w := Fin.append (inputTerms k ∘ L.weak) (inputTerms k ∘ L.strict)
  let first := Sparse.mul
    (Sparse.prod (sortedUniv (Fin nh)) fun j =>
      (inputTerms k (L.strict j)).pow (2 * (b.1 j : ℕ)))
    (Sparse.prod (sortedUniv (Fin nu)) fun j =>
      (inputTerms k (L.nonzero j)).pow (2 * (b.2 j : ℕ)))
  let second := Sparse.sum (sortedUniv (Finset (Fin (ng + nh)))) fun s =>
    Sparse.mul (Sparse.sum (sortedUniv (SquareIndex n B)) fun t =>
      (witnessTerms n ng nh nf B p (.inl (s, t))).pow 2)
      (Sparse.prod (s.sort (· ≤ ·)) w)
  let third := Sparse.sum (sortedUniv (Fin nf)) fun l =>
    Sparse.mul (witnessTerms n ng nh nf B p (.inr l)) (inputTerms k (L.equalities l))
  first ++ second ++ third

def matrix (L : Layout n ng nh nu nf p) (B : ℕ) (b : Exponents nh nu B) :
    Formula ℚ (p + witnessCount n ng nh nf B) :=
  (certificateTerms L B b).zeroTest

/-- Bind the consecutive witness coordinates, in their coordinate order. -/
def bindWitnesses {p : ℕ} : (k : ℕ) → Formula ℚ (p + k) → Formula ℚ p
  | 0, f => f
  | k + 1, f => bindWitnesses k (.ex f)

/-- Uniform rational ordered-ring test. -/
def test (L : Layout n ng nh nu nf p) (B : ℕ) : Formula ℚ p :=
  (sortedUniv (Exponents nh nu B)).foldr
    (fun b t => .disj (bindWitnesses _ (matrix L B b)) t) .falsum

def TestType := ∀ {n ng nh nu nf p : ℕ}, Layout n ng nh nu nf p → ℕ → Formula ℚ p
def testValue : TestType := @test

def MatrixType := ∀ {n ng nh nu nf p : ℕ}, Layout n ng nh nu nf p → (B : ℕ) →
  Exponents nh nu B → Formula ℚ (p + witnessCount n ng nh nf B)
def matrixValue : MatrixType := @matrix

universe u

/-- Every finite sign system can use its own coefficients as the parameters. -/
def LayoutRepresents : Prop :=
  ∀ {R : Type u} [Field R] [CharZero R] {n ng nh nu nf : ℕ}
    (S : SignSystem R n ng nh nu nf),
    ∃ (p : ℕ) (L : Layout n ng nh nu nf p) (x : Fin p → R), L.system x = S

def MatrixIsQF : Prop :=
  ∀ {n ng nh nu nf p B : ℕ} (L : Layout n ng nh nu nf p)
    (b : Exponents nh nu B), (matrix L B b).IsQF

def MatrixCorrect : Prop :=
  ∀ {R : Type u} [Field R] [CharZero R] [LT R] {n ng nh nu nf p B : ℕ}
    (L : Layout n ng nh nu nf p) (b : Exponents nh nu B)
    (y : Fin (p + witnessCount n ng nh nf B) → R),
    let x := fun i : Fin p => y (Fin.castAdd (witnessCount n ng nh nf B) i)
    (matrix L B b).realize (Rat.castHom R) y ↔
      (decode n ng nh nu nf B p b y).IsCertificate (L.system x) (RingHom.id R)

def DecodedBound : Prop :=
  ∀ {R : Type u} [Field R] [CharZero R] {n ng nh nu nf p B : ℕ}
    (b : Exponents nh nu B) (y : Fin (p + witnessCount n ng nh nf B) → R),
    SizeLE (decode n ng nh nu nf B p b y) B

def TestWitnesses : Prop :=
  ∀ {R : Type u} [Field R] [CharZero R] [LT R] {n ng nh nu nf p B : ℕ}
    (L : Layout n ng nh nu nf p) (x : Fin p → R),
    (test L B).realize (Rat.castHom R) x ↔
      ∃ (b : Exponents nh nu B) (y : Fin (p + witnessCount n ng nh nf B) → R),
        (∀ i, y (Fin.castAdd (witnessCount n ng nh nf B) i) = x i) ∧
        (matrix L B b).realize (Rat.castHom R) y

def TestCorrect : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n ng nh nu nf p B : ℕ} (L : Layout n ng nh nu nf p) (x : Fin p → R),
    (test L B).realize (Rat.castHom R) x ↔
      HasBoundedCertificate (L.system x) (RingHom.id R) B

def CertificateSound : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n ng nh nu nf : ℕ} (S : SignSystem R n ng nh nu nf)
    (c : SignCertificateData R n ng nh nu nf),
    c.IsCertificate S (RingHom.id R) → ¬ S.Feasible (RingHom.id R)

def TestMonotone : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n ng nh nu nf p B D : ℕ} (L : Layout n ng nh nu nf p) (x : Fin p → R),
    B ≤ D → (test L B).realize (Rat.castHom R) x → (test L D).realize (Rat.castHom R) x

end JointGeometry.BoundedCertificate
