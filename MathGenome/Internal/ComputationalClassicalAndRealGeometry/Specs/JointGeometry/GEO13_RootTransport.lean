import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Finset.Max

namespace Specs.JointGeometry.GEO13_RootTransport

open _root_.JointGeometry.OrderedRing
open Polynomial IntermediateField
open Specs.JointGeometry.GEO13_RCF (IsRealClosure)

universe u v w

def variablePower {A : Type u} [One A] : ℕ → Term A 1
  | 0 => .const 1
  | n + 1 => .mul (variablePower n) (.var 0)

def coefficientSum {A : Type u} [CommRing A] (p : A[X]) : ℕ → Term A 1
  | 0 => .const 0
  | n + 1 => .add (coefficientSum p n) (.mul (.const (p.coeff n)) (variablePower n))

def polynomialTerm {A : Type u} [CommRing A] (p : A[X]) : Term A 1 :=
  coefficientSum p (p.natDegree + 1)

/-- A chain of at least `k` strictly decreasing roots below the free variable. -/
def atLeastBelow {A : Type u} (t : Term A 1) : ℕ → Formula A 1
  | 0 => .verum
  | k + 1 =>
    .ex (.conj (.atom .negative (.add (.var 1) (.neg (.var 0))))
      (.conj (.atom .zero (t.rename (fun _ => 1)))
        ((atLeastBelow t k).rename (fun _ => 1))))

/-- The free variable is the root with exactly `k` distinct smaller roots. -/
def orderedRootFormula {A : Type u} [CommRing A] (p : A[X]) (k : ℕ) : Formula A 1 :=
  .conj (.atom .zero (polynomialTerm p))
    (.conj (atLeastBelow (polynomialTerm p) k)
      (.neg (atLeastBelow (polynomialTerm p) (k + 1))))

noncomputable def lowerRoots {A : Type u} {R : Type v}
    [Field A] [Field R] [LinearOrder R] (i : A →+* R) (p : A[X]) (a : R) : Finset R :=
  ((p.map i).roots.toFinset).filter (· < a)

/-- Root index starts at zero and counts distinct roots only. -/
def IsRootAt {A : Type u} {R : Type v}
    [Field A] [Field R] [LinearOrder R] (i : A →+* R) (p : A[X]) (k : ℕ) (a : R) : Prop :=
  p.eval₂ i a = 0 ∧ (lowerRoots i p a).card = k

def OrderedRootFormulaType :=
  ∀ {A : Type u} [CommRing A], A[X] → ℕ → Formula A 1

set_option linter.checkUnivs false in
def OrderedRootFormulaCorrect : Prop :=
  ∀ {A : Type u} {R : Type v} [Field A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : A →+* R) (p : A[X]), p ≠ 0 → ∀ (k : ℕ) (a : R),
    (orderedRootFormula p k).realize i (fun _ => a) ↔ IsRootAt i p k a

set_option linter.checkUnivs false in
def OrderedRootUnique : Prop :=
  ∀ {A : Type u} {R : Type v} [Field A] [Field R] [LinearOrder R]
    (i : A →+* R) (p : A[X]), p ≠ 0 → ∀ (k : ℕ) {a b : R},
    IsRootAt i p k a → IsRootAt i p k b → a = b

def TransportRoot : Prop :=
  ∀ {A : Type u} {R : Type v} {S : Type w} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S]
    (i : A →+* R) (j : A →+* S), StrictMono i → StrictMono j →
    ∀ (p : A[X]), p ≠ 0 → ∀ (k : ℕ) (a : R), IsRootAt i p k a →
      ∃ b : S, IsRootAt j p k b ∧
        (∀ c : S, IsRootAt j p k c → c = b) ∧
        ∀ (q : A[X]) (s : Sign), s.holds (q.eval₂ i a) ↔ s.holds (q.eval₂ j b)

/-- The extension is over `F` and sends the adjoined generator to the corresponding
ordered root. Its value on any quotient of polynomial expressions is explicit. -/
def ExtendRealClosures : Prop :=
  ∀ {F : Type u} {R : Type v} {S : Type w}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R]
    [Field S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra F S],
    IsRealClosure F R → IsRealClosure F S →
    ∀ (E : IntermediateField F R) (e : E →ₐ[F] S), StrictMono e → ∀ a : R,
      let g := AdjoinSimple.gen E a
      let p := minpoly E a
      let k := (lowerRoots (algebraMap E R) p a).card
      ∃ (b : S) (ext : E⟮a⟯ →+* S),
        IsRootAt (algebraMap E R) p k a ∧ IsRootAt e.toRingHom p k b ∧
        (∀ c : S, IsRootAt e.toRingHom p k c → c = b) ∧
        (∀ (q : E[X]) (s : Sign),
          s.holds (q.eval₂ (algebraMap E R) a) ↔ s.holds (q.eval₂ e.toRingHom b)) ∧
        StrictMono ext ∧ (∀ x : E, ext (algebraMap E E⟮a⟯ x) = e x) ∧
        ext g = b ∧
        ∀ q r : E[X], ext (aeval g q / aeval g r) = q.eval₂ e.toRingHom b / r.eval₂ e.toRingHom b

end Specs.JointGeometry.GEO13_RootTransport
