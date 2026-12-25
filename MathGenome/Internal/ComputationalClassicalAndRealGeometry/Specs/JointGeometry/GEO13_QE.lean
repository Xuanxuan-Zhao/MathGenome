import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C01_04
import Mathlib.Data.Rat.Cast.Order

namespace Specs.JointGeometry.GEO13_QE

open _root_.JointGeometry.OrderedRing
open _root_.JointGeometry.SignMatrix.Specs (SignVector)
open Specs.JointGeometry.GEO13_C01_04
open Specs.JointGeometry.GEO13_BranchArithmetic (PolyExpr PolynomialTree)
open Specs.JointGeometry.GEO13_RootCounts (coefficientIndex)

universe u v w
variable {A : Type u} {n : ℕ}

/-- Expand only in the last coordinate. Coefficients are still terms in the
other coordinates, and repeated powers are allowed in this list. -/
def lastMonomials [One A] : Term A (n + 1) → List (ℕ × Term A n)
  | .const a => [(0, .const a)]
  | .var i => Fin.lastCases [(1, .const 1)] (fun j => [(0, .var j)]) i
  | .add p q => lastMonomials p ++ lastMonomials q
  | .mul p q => (lastMonomials p).flatMap fun a =>
      (lastMonomials q).map fun b => (a.1 + b.1, .mul a.2 b.2)
  | .neg p => (lastMonomials p).map fun a => (a.1, .neg a.2)

def lastBound (l : List (ℕ × Term A n)) : ℕ :=
  l.foldr (fun a d => max a.1 d) 0

def lastCoefficient [Zero A] (k : ℕ) : List (ℕ × Term A n) → Term A n
  | [] => .const 0
  | a :: l =>
      if a.1 = k then .add a.2 (lastCoefficient k l) else lastCoefficient k l

def signNumber : Sign → Fin 3
  | .negative => 0
  | .zero => 1
  | .positive => 2

structure BooleanTest (A : Type u) (n : ℕ) where
  terms : List (Term A n)
  accepts : SignVector terms.length → Bool

def BooleanTest.combine (f : Bool → Bool → Bool) (p q : BooleanTest A n) :
    BooleanTest A n :=
  ⟨p.terms ++ q.terms, fun s =>
    let t := s ∘ Fin.cast List.length_append.symm
    f (p.accepts (t ∘ Fin.castAdd q.terms.length))
      (q.accepts (t ∘ Fin.natAdd p.terms.length))⟩

/-- Collect the finite list of tested terms and factor the Boolean
combination through the list of their signs. -/
def booleanTest : Formula A n → BooleanTest A n
  | .atom s p => ⟨[p], fun v => decide (v 0 = signNumber s)⟩
  | .falsum => ⟨[], fun _ => false⟩
  | .verum => ⟨[], fun _ => true⟩
  | .neg p => ⟨(booleanTest p).terms, fun v => !(booleanTest p).accepts v⟩
  | .conj p q => (booleanTest p).combine (· && ·) (booleanTest q)
  | .disj p q => (booleanTest p).combine (· || ·) (booleanTest q)
  | .ex _ | .all _ => ⟨[], fun _ => false⟩

def substituteTest [IntCast A] {m : ℕ} (args : Fin m → Term A n) :
    PolyExpr m → Term A n
  | .input i => args i
  | .int a => .const a
  | .add p q => .add (substituteTest args p) (substituteTest args q)
  | .sub p q => .add (substituteTest args p) (.neg (substituteTest args q))
  | .mul p q => .mul (substituteTest args p) (substituteTest args q)

/-- The Boolean union of the paths leading to accepting leaves. -/
def acceptingPaths [IntCast A] {m : ℕ} {L : Type v}
    (args : Fin m → Term A n) (accept : L → Bool) :
    PolynomialTree m L → Formula A n
  | .leaf l => if accept l then .verum else .falsum
  | .test e l z r =>
      let p := substituteTest args e
      .disj (.conj (.atom .negative p) (acceptingPaths args accept l))
        (.disj (.conj (.atom .zero p) (acceptingPaths args accept z))
               (.conj (.atom .positive p) (acceptingPaths args accept r)))

variable [CommRing A]

def degreeBounds (l : List (Term A (n + 1))) : List ℕ :=
  l.map (lastBound ∘ lastMonomials)

def coefficientTerms (l : List (Term A (n + 1))) :
    Fin (signInputCount (degreeBounds l)) → Term A n :=
  fun i => ((coefficientIndex 0 (degreeBounds l).get).symm i).elim Fin.elim0
    (fun jk => lastCoefficient jk.2 (lastMonomials (l.get (jk.1.cast (by
      simp [degreeBounds])))))

def leafAccepts (b : BooleanTest A (n + 1))
    (out : Finset (SignVector (degreeBounds b.terms).length)) : Bool :=
  decide (∃ s ∈ out, b.accepts (s ∘ Fin.cast (by simp [degreeBounds])) = true)

def eliminateExistsUsing (generate : SignTreeGenerator) {A : Type u} [CommRing A]
    {n : ℕ} (φ : Formula A (n + 1)) :
    Formula A n :=
  let b := booleanTest φ
  acceptingPaths (coefficientTerms b.terms) (leafAccepts b) (generate (degreeBounds b.terms))

/-- Eliminate binders from the inside out, using negated existence for universals. -/
def eliminateUsing (generate : SignTreeGenerator) {A : Type u} [CommRing A] :
    {n : ℕ} → Formula A n → Formula A n
  | _, .atom s p => .atom s p
  | _, .falsum => .falsum
  | _, .verum => .verum
  | _, .neg p => .neg (eliminateUsing generate p)
  | _, .conj p q => .conj (eliminateUsing generate p) (eliminateUsing generate q)
  | _, .disj p q => .disj (eliminateUsing generate p) (eliminateUsing generate q)
  | _, .ex p => eliminateExistsUsing generate (eliminateUsing generate p)
  | _, .all p => .neg (eliminateExistsUsing generate (.neg (eliminateUsing generate p)))

/-- Exact evaluation of quantifier-free formulas over a decidably ordered ring. -/
def evaluateQF {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (c : A → R) (x : Fin n → R) : Formula A n → Bool
  | .atom .negative p => decide (p.eval c x < 0)
  | .atom .zero p => decide (p.eval c x = 0)
  | .atom .positive p => decide (0 < p.eval c x)
  | .falsum => false
  | .verum => true
  | .neg p => !(evaluateQF c x p)
  | .conj p q => evaluateQF c x p && evaluateQF c x q
  | .disj p q => evaluateQF c x p || evaluateQF c x q
  | .ex _ | .all _ => false

def decideUsing (generate : SignTreeGenerator) (φ : Formula ℚ 0) : Bool :=
  evaluateQF id Fin.elim0 (eliminateUsing generate φ)

def eliminateExistsUsingType :=
  SignTreeGenerator → ∀ {A : Type u} [CommRing A] {n : ℕ}, Formula A (n + 1) → Formula A n

def eliminateUsingType :=
  SignTreeGenerator → ∀ {A : Type u} [CommRing A] {n : ℕ}, Formula A n → Formula A n

def decideUsingType := SignTreeGenerator → Formula ℚ 0 → Bool

def EliminateExistsCorrect : Prop :=
  ∀ (generate : SignTreeGenerator), signTreeGeneratorCorrect.{v} generate →
  ∀ {A : Type u} [CommRing A] {R : Type v} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ}
    (φ : Formula A (n + 1)), φ.IsQF →
    (eliminateExistsUsing generate φ).IsQF ∧
      ∀ (ι : A →+* R) (x : Fin n → R),
        (eliminateExistsUsing generate φ).realize ι x ↔ (Formula.ex φ).realize ι x

def EliminateCorrect : Prop :=
  ∀ (generate : SignTreeGenerator), signTreeGeneratorCorrect.{v} generate →
  ∀ {A : Type u} [CommRing A] {R : Type v} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (φ : Formula A n),
    (eliminateUsing generate φ).IsQF ∧
      ∀ (ι : A →+* R) (x : Fin n → R),
        (eliminateUsing generate φ).realize ι x ↔ φ.realize ι x

def UniformElimination : Prop :=
  ∃ generate : SignTreeGenerator, signTreeGeneratorCorrect.{v} generate ∧
    ∀ {A : Type u} [CommRing A] {n : ℕ} (φ : Formula A n),
      (eliminateUsing generate φ).IsQF ∧
        ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
          (ι : A →+* R) (x : Fin n → R),
          (eliminateUsing generate φ).realize ι x ↔ φ.realize ι x

def ParameterElimination : Prop :=
  ∃ generate : SignTreeGenerator, signTreeGeneratorCorrect.{v} generate ∧
    ∀ {A : Type u} [CommRing A] {k n : ℕ} (φ : Formula (A ⊕ Fin k) n),
      (eliminateUsing generate φ.withParameters).IsQF ∧
        ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
          (ι : A →+* R) (a : Fin k → R) (x : Fin n → R),
          (eliminateUsing generate φ.withParameters).realize ι (Fin.append a x) ↔
            φ.interpret (Sum.elim ι a) x

/-- Projection onto any specified subset of coordinates, in its specified order. -/
def Projection : Prop :=
  ∀ {A : Type u} [CommRing A] {R : Type v} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n m : ℕ}
    (ι : A →+* R) (S : Set (Fin n → R)) (r : Fin m ↪ Fin n),
    IsSemialgebraicOver ι S → IsSemialgebraicOver ι ((fun x => x ∘ r) '' S)

def Elementary : Prop :=
  ∀ {A : Type u} [CommRing A] {R : Type v} {S : Type w}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S]
    (e : R →+* S), StrictMono e → ∀ (ι : A →+* R) {n : ℕ}
      (φ : Formula A n) (x : Fin n → R),
      φ.realize ι x ↔ φ.realize (e.comp ι) (e ∘ x)

def SharedParameterTransfer : Prop :=
  ∀ {F : Type u} {R : Type v} {S : Type w}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S]
    (i : F →+* R) (j : F →+* S), StrictMono i → StrictMono j →
      ∀ {n : ℕ} (φ : Formula F n) (x : Fin n → F),
        φ.realize i (i ∘ x) ↔ φ.realize j (j ∘ x)

def DecideCorrect : Prop :=
  ∀ (generate : SignTreeGenerator), signTreeGeneratorCorrect.{v} generate →
  ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (φ : Formula ℚ 0), decideUsing generate φ = true ↔
      φ.realize (Rat.castHom R) Fin.elim0

def EffectiveDecision : Prop :=
  ∃ generate : SignTreeGenerator, signTreeGeneratorCorrect.{v} generate ∧
    ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (φ : Formula ℚ 0), decideUsing generate φ = true ↔
        φ.realize (Rat.castHom R) Fin.elim0

end Specs.JointGeometry.GEO13_QE
