import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped BigOperators

noncomputable section

namespace YeChenII.HomogeneousSpec

open RatdefsSpec
open Polynomial

abbrev dehomogenize_type := {d : ℕ} → BinaryForm d → Polynomial ℂ

def dehomogenize : dehomogenize_type := fun {d} A =>
  ∑ i : Fin (d + 1), monomial (i : ℕ) (A i)

abbrev homogenize_type := (d : ℕ) → Polynomial ℂ → BinaryForm d

def homogenize : homogenize_type := fun _ P i => P.coeff i

def dehomogenize_homogenize_type : Prop :=
  ∀ (d : ℕ) (P : Polynomial ℂ), P.natDegree ≤ d → dehomogenize (homogenize d P) = P

def eval_dehomogenize_type : Prop :=
  ∀ {d : ℕ} (A : BinaryForm d) (z : ℂ), (dehomogenize A).eval z = evalBinaryForm A z 1

def admissible_iff_dehomogenize_type : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ M : HomogeneousPair d,
    IsAdmissible M ↔
      dehomogenize M.2 ≠ 0 ∧ IsCoprime (dehomogenize M.1) (dehomogenize M.2) ∧
        max (dehomogenize M.1).natDegree (dehomogenize M.2).natDegree = d

def evalHomogeneousPair_eq_extension_type : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ M : AdmissiblePair d,
    evalHomogeneousPair M =
      D12Complex.RationalInfinity.extension (dehomogenize M.val.1) (dehomogenize M.val.2)

def admissiblePair_unique_type : Prop :=
  ∀ {d e : ℕ}, 1 ≤ d → 1 ≤ e → ∀ (M : AdmissiblePair d) (N : AdmissiblePair e),
    evalHomogeneousPair M = evalHomogeneousPair N →
      ∃ h : d = e, ScalarEquivalent M (h.symm ▸ N)

abbrev substituteBinaryForm_type :=
  {d e : ℕ} → BinaryForm d → HomogeneousPair e → BinaryForm (d * e)

def substituteBinaryForm : substituteBinaryForm_type := fun {d e} A M =>
  homogenize (d * e) (∑ i : Fin (d + 1),
    C (A i) * (dehomogenize M.1 ^ (i : ℕ) * dehomogenize M.2 ^ (d - (i : ℕ))))

def eval_substituteBinaryForm_type : Prop :=
  ∀ {d e : ℕ} (A : BinaryForm d) (M : HomogeneousPair e) (X Y : ℂ),
    evalBinaryForm (substituteBinaryForm A M) X Y =
      evalBinaryForm A (evalBinaryForm M.1 X Y) (evalBinaryForm M.2 X Y)

def admissiblePair_comp_type : Prop :=
  ∀ {d e : ℕ} (M : AdmissiblePair d) (N : AdmissiblePair e),
    ∃ K : AdmissiblePair (d * e),
      K.val = (substituteBinaryForm M.val.1 N.val, substituteBinaryForm M.val.2 N.val) ∧
      evalHomogeneousPair K = evalHomogeneousPair M ∘ evalHomogeneousPair N

end YeChenII.HomogeneousSpec
