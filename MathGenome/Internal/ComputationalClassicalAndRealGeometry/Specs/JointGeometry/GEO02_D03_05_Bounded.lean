import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01_Formula

namespace JointGeometry.TermDegreeCertificate

open OrderedRing MvPolynomial BoundedCertificate
open Specs.JointGeometry.GEO02
open Encodable (sortedUniv)

def allTests (l : List (Formula ℚ a)) : Formula ℚ a :=
  l.foldr Formula.conj Formula.verum

def anyTests (l : List (Formula ℚ a)) : Formula ℚ a :=
  l.foldr Formula.disj Formula.falsum

/-- Compare the coefficients of all possible high-degree monomials with zero. -/
def degreeTest (B : ℕ) (s : Sparse n a) : Formula ℚ a :=
  Sparse.zeroTest (s.filter (fun r => B < ∑ i, r.1 i))

abbrev ZeroIndex (nh nu : ℕ) := Fin nh ⊕ Fin nu

def zeroMatrix (L : Layout n ng nh nu nf p) (j : ZeroIndex nh nu) : Formula ℚ p :=
  (inputTerms 0 (Sum.elim L.strict L.nonzero j)).zeroTest

/-- Select a single generator in the first product and set every other term to zero. -/
noncomputable def zeroData {R : Type*} [CommRing R] {n ng nh nu nf : ℕ}
    (j : ZeroIndex nh nu) : SignCertificateData R n ng nh nu nf where
  strictExponent i := if j = .inl i then 1 else 0
  nonzeroExponent i := if j = .inr i then 1 else 0
  squareCount _ := 0
  square _ := Fin.elim0
  multiplier _ := 0

def termMatrix (L : Layout n ng nh nu nf p) (B : ℕ) (b : Exponents nh nu B) :
    Formula ℚ (p + witnessCount n ng nh nf B) :=
  let k := witnessCount n ng nh nf B
  let w := Fin.append (inputTerms k ∘ L.weak) (inputTerms k ∘ L.strict)
  let first := Sparse.mul
    (Sparse.prod (sortedUniv (Fin nh)) fun j =>
      (inputTerms k (L.strict j)).pow (2 * (b.1 j : ℕ)))
    (Sparse.prod (sortedUniv (Fin nu)) fun j =>
      (inputTerms k (L.nonzero j)).pow (2 * (b.2 j : ℕ)))
  let squares := (sortedUniv (Finset (Fin (ng + nh)) × SquareIndex n B)).map fun (s, t) =>
    degreeTest B (Sparse.mul ((witnessTerms n ng nh nf B p (.inl (s, t))).pow 2)
      (Sparse.prod (s.sort (· ≤ ·)) w))
  let multipliers := (sortedUniv (Fin nf)).map fun l =>
    degreeTest B (Sparse.mul (witnessTerms n ng nh nf B p (.inr l))
      (inputTerms k (L.equalities l)))
  allTests (matrix L B b :: degreeTest B first :: squares ++ multipliers)

/-- The zero-generator disjunct requires no witness coefficients. The other
disjuncts enumerate the finite monoid exponents and bind the coefficient slots. -/
def termTest (L : Layout n ng nh nu nf p) (B : ℕ) : Formula ℚ p :=
  (anyTests ((sortedUniv (ZeroIndex nh nu)).map (zeroMatrix L))).disj
    (anyTests ((sortedUniv (Exponents nh nu B)).map
      (fun b => bindWitnesses _ (termMatrix L B b))))

universe u

def TermTestType := ∀ {n ng nh nu nf p : ℕ}, Layout n ng nh nu nf p → ℕ → Formula ℚ p
def termTestValue : TermTestType := @termTest

def TermMatrixType := ∀ {n ng nh nu nf p : ℕ}, Layout n ng nh nu nf p → (B : ℕ) →
  Exponents nh nu B → Formula ℚ (p + witnessCount n ng nh nf B)
def termMatrixValue : TermMatrixType := @termMatrix

def ZeroMatrixType := ∀ {n ng nh nu nf p : ℕ},
  Layout n ng nh nu nf p → ZeroIndex nh nu → Formula ℚ p
def zeroMatrixValue : ZeroMatrixType := @zeroMatrix

def ZeroDataType := ∀ {R : Type u} [CommRing R] {n ng nh nu nf : ℕ},
  ZeroIndex nh nu → SignCertificateData R n ng nh nu nf
noncomputable def zeroDataValue : ZeroDataType := @zeroData

def HasTermCertificate {R : Type*} [CommRing R] {n ng nh nu nf : ℕ}
    (S : SignSystem R n ng nh nu nf) (B : ℕ) : Prop :=
  ∃ c : SignCertificateData R n ng nh nu nf,
    c.IsCertificate S (RingHom.id R) ∧ c.TermDegreesLE S (RingHom.id R) B

def TermTestCorrect : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n ng nh nu nf p B : ℕ} (L : Layout n ng nh nu nf p) (x : Fin p → R),
    (termTest L B).realize (Rat.castHom R) x ↔ HasTermCertificate (L.system x) B

def TermMatrixCorrect : Prop :=
  ∀ {R : Type u} [Field R] [CharZero R] [LT R] {n ng nh nu nf p B : ℕ}
    (L : Layout n ng nh nu nf p) (b : Exponents nh nu B)
    (y : Fin (p + witnessCount n ng nh nf B) → R),
    let S := L.system (y ∘ Fin.castAdd (witnessCount n ng nh nf B))
    let c := decode n ng nh nu nf B p b y
    (termMatrix L B b).realize (Rat.castHom R) y ↔
      c.IsCertificate S (RingHom.id R) ∧ c.TermDegreesLE S (RingHom.id R) B

def ZeroMatrixCorrect : Prop :=
  ∀ {R : Type u} [Field R] [CharZero R] [LT R] {n ng nh nu nf p : ℕ}
    (L : Layout n ng nh nu nf p) (j : ZeroIndex nh nu) (x : Fin p → R),
    (zeroMatrix L j).realize (Rat.castHom R) x ↔
      Sum.elim (L.system x).strict (L.system x).nonzero j = 0

def ZeroCertificate : Prop :=
  ∀ {R : Type u} [Field R] {n ng nh nu nf : ℕ} (S : SignSystem R n ng nh nu nf)
    (j : ZeroIndex nh nu), Sum.elim S.strict S.nonzero j = 0 →
    (zeroData j).IsCertificate S (RingHom.id R) ∧
      (zeroData j).TermDegreesLE S (RingHom.id R) 0

def TermTestWitnesses : Prop :=
  ∀ {R : Type u} [Field R] [CharZero R] [LT R] {n ng nh nu nf p B : ℕ}
    (L : Layout n ng nh nu nf p) (x : Fin p → R),
    (termTest L B).realize (Rat.castHom R) x ↔
      (∃ j, (zeroMatrix L j).realize (Rat.castHom R) x) ∨
      ∃ (b : Exponents nh nu B) (y : Fin (p + witnessCount n ng nh nf B) → R),
        (∀ i, y (Fin.castAdd (witnessCount n ng nh nf B) i) = x i) ∧
        (termMatrix L B b).realize (Rat.castHom R) y

end JointGeometry.TermDegreeCertificate
