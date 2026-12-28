import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.Ring

namespace JointFoundations.FND07.PositiveFractions

universe u v

abbrev Pair (R : Type u) [CommRing R] [LinearOrder R] := R × {b : R // 0 < b}

variable (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]

def balance : Setoid (Pair R) where
  r p q := p.1 * q.2.val = q.1 * p.2.val
  iseqv := by
    refine ⟨fun _ => rfl, fun h => h.symm, ?_⟩
    intro p q t hp ht
    apply mul_left_cancel₀ q.2.property.ne'
    calc
      _ = (p.1 * q.2.val) * t.2.val := by ring
      _ = (q.1 * p.2.val) * t.2.val := by rw [hp]
      _ = (q.1 * t.2.val) * p.2.val := by ring
      _ = (t.1 * q.2.val) * p.2.val := by rw [ht]
      _ = _ := by ring

variable {R} (K : Type v) [Field K] [Algebra R K]

noncomputable def evalPair (p : Pair R) : K :=
  algebraMap R K p.1 / algebraMap R K p.2.val

end JointFoundations.FND07.PositiveFractions

namespace Specs.JointFoundations.FND07.PositiveFractions
open _root_.JointFoundations.FND07.PositiveFractions
universe u v

def unit_pos : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R] (_prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b),
    0 < (1 : R)

def positive_rep : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K],
    Function.Surjective (evalPair (R := R) K)

def eval_eq_iff : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p q : Pair R),
    evalPair K p = evalPair K q ↔ p.1 * q.2.val = q.1 * p.2.val

def quotient_equiv : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K],
    ∃ e : Quotient (balance R) ≃ K, ∀ p : Pair R, e (Quotient.mk (balance R) p) = evalPair K p

def eval_add : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b) (p q : Pair R),
    evalPair K p + evalPair K q =
      evalPair K ((p.1 * q.2.val + q.1 * p.2.val, ⟨p.2.val * q.2.val, prod _ _ p.2.property q.2.property⟩) : Pair R)

def eval_mul : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b) (p q : Pair R),
    evalPair K p * evalPair K q =
      evalPair K ((p.1 * q.1, ⟨p.2.val * q.2.val, prod _ _ p.2.property q.2.property⟩) : Pair R)

def eval_neg : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : Pair R),
    -evalPair K p = evalPair K (-p.1, p.2)

def eval_inv_pos : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : Pair R) (ha : 0 < p.1),
    (evalPair K p)⁻¹ = evalPair K ((p.2.val, ⟨p.1, ha⟩) : Pair R)

def eval_inv_neg : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : Pair R) (ha : p.1 < 0),
    (evalPair K p)⁻¹ = evalPair K ((-p.2.val, ⟨-p.1, neg_pos.mpr ha⟩) : Pair R)

def eval_base : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (h : 0 < (1 : R)) (a : R),
    evalPair K ((a, ⟨1, h⟩) : Pair R) = algebraMap R K a

end Specs.JointFoundations.FND07.PositiveFractions
