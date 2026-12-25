import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_06_FiniteTest
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_05
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Infinite

open scoped WeierstrassCurve.Affine

namespace Specs.JointGeometry.ShortWeierstrass.PointCount

open FiniteTest

universe u

/-- The integer trace and the geometric Frobenius test for one representative. -/
noncomputable def trace {k : Type u} [Field k] (E : Data k) (q : ℕ) : ℤ :=
  (q : ℤ) + 1 - Nat.card (Point E k)

attribute [local instance] Classical.decEq in
def Passes {k : Type u} [Field k] [Fintype k] (E : Data k) (ℓ : ℕ) (r : ℤ) : Prop :=
  let K := AlgebraicClosure k
  let π := frobenius E K
  ∀ P : torsion E ℓ, π (π P.val) + Fintype.card k • P.val = r • π P.val

def UniqueResidue : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ (E : Data k) (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → ℓ ≠ ringChar k →
      ∀ r : ℤ, Passes E ℓ r ↔ (ℓ : ℤ) ∣ r - trace E (Fintype.card k)

/-- Coefficient-preserving power map derived from the tables alone. -/
def tableBase {q n : ℕ} {s : Tables q} (hs : s.Valid) (t : Extension q n)
    (ht : t.Valid s) :
    letI := s.field hs
    letI := t.tables.field ht.1
    Code q →+* Code n :=
  letI := s.field hs
  letI := t.tables.field ht.1
  { toFun := t.base
    map_zero' := ht.2.1
    map_one' := ht.2.2.1
    map_add' := ht.2.2.2.1
    map_mul' := ht.2.2.2.2 }

theorem card_code (q : ℕ) : Fintype.card (Code q) = q := by
  rw [← Fintype.card_congr (codeEquiv q), Fintype.card_fin]

def powerPoint {q n : ℕ} {s : Tables q} (hs : s.Valid) (t : Extension q n)
    (ht : t.Valid s) (a b : Code q) :
    letI := t.tables.field ht.1
    (curve t ht a b).Point → (curve t ht a b).Point := by
  letI := s.field hs
  letI := t.tables.field ht.1
  letI := (tableBase hs t ht).toAlgebra
  let W := curve t ht a b
  let f := FiniteField.frobeniusAlgHom (Code q) (Code n)
  have hfix (x : Code q) : f (t.base x) = t.base x := f.commutes x
  have hmap : W.map f.toRingHom = W := by
    ext <;> simp [W, weierstrass, WeierstrassCurve.Affine.map,
      WeierstrassCurve.map, hfix]
  intro P
  cases P with
  | zero => exact .zero
  | some x y h =>
    refine .some (x ^ q) (y ^ q) ?_
    have h' := (W.map_nonsingular (f := f.toRingHom) f.injective x y).mpr h
    rw [hmap] at h'
    simpa [f, FiniteField.frobeniusAlgHom_apply, card_code] using h'

/-- Test a candidate on every point in the enumerated finite extension kernel. -/
def test {q n : ℕ} {s : Tables q} (hs : s.Valid) (t : Extension q n)
    (ht : t.Valid s) (a b : Code q) (ℓ r : ℕ) : Bool :=
  letI := t.tables.field ht.1
  let π := powerPoint hs t ht a b
  (torsionList t ht a b ℓ).all fun P => decide (π (π P) + q • P = r • π P)

def findResidue {q n : ℕ} {s : Tables q} (hs : s.Valid) (t : Extension q n)
    (ht : t.Valid s) (a b : Code q) (ℓ : ℕ) : Option ℕ :=
  ((List.range ℓ).filter (test hs t ht a b ℓ)).head?

def FiniteResidueExact : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} {q n : ℕ} (C : Labeling E q) (t : Extension q n)
      (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → ℓ ≠ ringChar k →
      ∀ h : t.Valid C.tables, (torsionList t h C.a C.b ℓ).length = ℓ ^ 2 →
        (∀ r, test C.valid t h C.a C.b ℓ r = true ↔ Passes E ℓ r) ∧
        findResidue C.valid t h C.a C.b ℓ = some ((trace E q % ℓ).toNat)

def PrimeList {s : ℕ} (p : ℕ) (m : Fin s → ℕ) : Prop :=
  Function.Injective m ∧ ∀ i, (m i).Prime ∧ m i ≠ 2 ∧ m i ≠ p

def modulus {s : ℕ} (m : Fin s → ℕ) : ℕ := ∏ i, m i

def InHasseInterval (q : ℕ) (x : ℤ) : Prop :=
  |(x : ℝ)| ≤ 2 * Real.sqrt q

def centerBound (q : ℕ) : ℕ := Nat.sqrt (4 * q)

def liftTrace {s : ℕ} (q : ℕ) (m : Fin s → ℕ) (a : Fin s → ℤ) : Option ℤ :=
  let mi := fun i => (m i : ℤ)
  let r := Specs.GEO02.CRT.intReconstruct mi a
  if Specs.GEO02.CRT.intVerify mi a r then
    let b := centerBound q
    ((List.range (2 * b + 1)).map fun (n : ℕ) => (n : ℤ) - b).find?
      fun x => decide ((x - r) % (modulus m : ℤ) = 0)
  else none

def ReconstructionExact : Prop :=
  ∀ {s q p : ℕ} (m : Fin s → ℕ) (a : Fin s → ℤ), 0 < q → PrimeList p m →
    4 * Real.sqrt q < (modulus m : ℝ) →
    ∀ t : ℤ, InHasseInterval q t →
      Specs.GEO02.CRT.Satisfies (fun i => (m i : ℤ)) a t →
      (∀ x : ℤ, InHasseInterval q x →
        Specs.GEO02.CRT.Satisfies (fun i => (m i : ℤ)) a x → x = t) ∧
      liftTrace q m a = some t

def eligiblePrimes (p n : ℕ) : List ℕ :=
  (List.range n).filter fun ℓ => decide (ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ p)

def PrimeSearchTerminates : Prop :=
  ∀ p q : ℕ, ∃ n, 16 * q < (eligiblePrimes p n).prod ^ 2

/-- Run stages in increasing order and return all eligible primes at the first success. -/
def selectPrimes (p q : ℕ) (halt : ∃ n, 16 * q < (eligiblePrimes p n).prod ^ 2) :
    List ℕ := eligiblePrimes p (Nat.find halt)

/-- A point count uses one finite torsion search per prime followed by a checked trace lift. -/
def countResult {s : ℕ} (q : ℕ) (m : Fin s → ℕ) (a : Fin s → Option ℕ) : Option ℤ := do
  if (List.finRange s).all (fun i => (a i).isSome) then
    let t ← liftTrace q m (fun i => ((a i).getD 0 : ℤ))
    pure ((q : ℤ) + 1 - t)
  else none

def residueForPrime {k : Type u} [Field k] [Finite k] {E : Data k} {q : ℕ}
    (C : Labeling E q) (ℓ : ℕ)
    (halt : ∃ n, (stage C.tables C.a C.b ℓ n).isSome) : Option ℕ :=
  let found := search C.tables C.a C.b ℓ halt
  let t := found.2.val
  if h : t.Valid C.tables then findResidue C.valid t h C.a C.b ℓ else none

def countForPrimes {k : Type u} [Field k] [Finite k] {E : Data k} {q s : ℕ}
    (C : Labeling E q) (m : Fin s → ℕ)
    (halt : ∀ i, ∃ n, (stage C.tables C.a C.b (m i) n).isSome) : Option ℤ :=
  countResult q m fun i => residueForPrime C (m i) (halt i)

def CountForPrimesCorrect : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} {q s : ℕ} (C : Labeling E q) (m : Fin s → ℕ),
      PrimeList (ringChar k) m → 4 * Real.sqrt q < (modulus m : ℝ) →
      ∀ halt, countForPrimes C m halt = some (Nat.card (Point E k) : ℤ)

def AutomaticCountCorrect : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} {q : ℕ} (C : Labeling E q) (p : ℕ), p = ringChar k →
      ∀ halt : ∃ n, 16 * q < (eligiblePrimes p n).prod ^ 2,
        let ps := selectPrimes p q halt
        let m := ps.get
        ∃ reads : ∀ i, ∃ n, (stage C.tables C.a C.b (m i) n).isSome,
          countForPrimes C m reads = some (Nat.card (Point E k) : ℤ)

end Specs.JointGeometry.ShortWeierstrass.PointCount
