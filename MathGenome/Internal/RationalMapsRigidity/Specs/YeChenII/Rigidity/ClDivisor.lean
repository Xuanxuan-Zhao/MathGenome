import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClProjective
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ram

noncomputable section

namespace YeChenII.ClDivisorSpec

open DiskSpec RatdefsSpec HomogeneousSpec DegreeDefsSpec RamSpec ClResultantSpec ClParamdefsSpec
open Polynomial D12Complex

abbrev homogeneousIterate_type := {d : ℕ} → HomogeneousPair d → (n : ℕ) → HomogeneousPair (d ^ n)

/-- Homogeneous iterate with the initial pair (X,Y), before projectivizing. -/
def homogeneousIterate : homogeneousIterate_type
  | _, _, 0 => (homogenize 1 X, homogenize 1 1)
  | d, M, n + 1 =>
    let N := homogeneousIterate M n
    (pow_succ' d n).symm ▸ (substituteBinaryForm M.1 N, substituteBinaryForm M.2 N)

abbrev fixedPointForm_type := {m : ℕ} → HomogeneousPair m → BinaryForm (m + 1)

/-- The form A(X,Y)Y − B(X,Y)X in degree m+1. -/
def fixedPointForm : fixedPointForm_type := fun {m} M =>
  homogenize (m + 1) (dehomogenize M.1 - X * dehomogenize M.2)

abbrev fixedPointMultiplier_type := (DiskSpec.S → DiskSpec.S) → DiskSpec.S → ℂ

/-- At a fixed point, differentiate in the same coordinate in source and target. -/
def fixedPointMultiplier : fixedPointMultiplier_type := fun f p =>
  let c := sphereCoordinate (degreeCoordinate p)
  deriv (fun z => c (f (c.symm z))) (c p)

abbrev projectiveDiscriminant_type := {m : ℕ} → 2 ≤ m → BinaryForm m → ℂ

def projectiveDiscriminant : projectiveDiscriminant_type := fun {m} hm P =>
  binaryDiscriminant (n := m - 2) (fun i => P (Fin.cast (by omega) i))

abbrev powerMapPair_type := (d : ℕ) → HomogeneousPair d

/-- The pair (X^d,Y^d). -/
def powerMapPair : powerMapPair_type := fun d => (homogenize d (X ^ d), homogenize d 1)

def homogeneousIterate_represents_type : Prop :=
  ∀ {d : ℕ} (M : AdmissiblePair d) (n : ℕ), ∃ h : IsAdmissible (homogeneousIterate M.val n),
    evalHomogeneousPair ⟨homogeneousIterate M.val n, h⟩ = (evalHomogeneousPair M)^[n]

def fixedPointForm_equation_type : Prop :=
  ∀ {m : ℕ} (M : HomogeneousPair m) (x y : ℂ),
    evalBinaryForm (fixedPointForm M) x y =
      evalBinaryForm M.1 x y * y - evalBinaryForm M.2 x y * x

def fixedPointForm_ne_zero_type : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → ∀ M : AdmissiblePair m, fixedPointForm M.val ≠ 0

def fixedPointForm_divisor_type : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → ∀ (M : AdmissiblePair m) (p : DiskSpec.S),
    (0 < binaryRootMultiplicity (fixedPointForm M.val) p ↔ evalHomogeneousPair M p = p) ∧
    (1 < binaryRootMultiplicity (fixedPointForm M.val) p ↔
      evalHomogeneousPair M p = p ∧ fixedPointMultiplier (evalHomogeneousPair M) p = 1)

def projectiveDiscriminant_roots_type : Prop :=
  ∀ {m : ℕ} (hm : 2 ≤ m) (P : BinaryForm m), P ≠ 0 →
    (projectiveDiscriminant hm P = 0 ↔ ∃ p, 1 < binaryRootMultiplicity P p)

def criticalDiscriminant_simple_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (M : AdmissiblePair d),
    projectiveDiscriminant (by omega : 2 ≤ 2 * d - 2) (binaryJacobian M.val) ≠ 0 ↔
      ∀ p, p ∈ criticalSet Set.univ (evalHomogeneousPair M) →
        localDegree (evalHomogeneousPair M) p = 2

def fixedPointDiscriminant_multiplier_type : Prop :=
  ∀ {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (M : AdmissiblePair d),
    projectiveDiscriminant (by
      have := Nat.one_le_pow n d (by omega)
      omega : 2 ≤ d ^ n + 1) (fixedPointForm (homogeneousIterate M.val n)) = 0 ↔
      ∃ p, (evalHomogeneousPair M)^[n] p = p ∧
        fixedPointMultiplier ((evalHomogeneousPair M)^[n]) p = 1

def criticalDivisor_polynomial_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ j : Fin ((2 * d - 2) + 1),
    ∃ F : MvPolynomial (CoefficientIndex d) ℂ, F.IsHomogeneous 2 ∧
      ∀ M : HomogeneousPair d, MvPolynomial.eval (pairCoefficients d M) F = binaryJacobian M j

def fixedPointDivisor_polynomial_type : Prop :=
  ∀ {d : ℕ} (n : ℕ) (j : Fin ((d ^ n + 1) + 1)),
    ∃ F : MvPolynomial (CoefficientIndex d) ℂ,
      F.IsHomogeneous (∑ k ∈ Finset.range n, d ^ k) ∧
      ∀ M : HomogeneousPair d,
        MvPolynomial.eval (pairCoefficients d M) F = fixedPointForm (homogeneousIterate M n) j

def criticalDiscriminant_polynomial_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d), ∃ F : MvPolynomial (CoefficientIndex d) ℂ,
    (∃ m, F.IsHomogeneous m) ∧ ∀ M : HomogeneousPair d,
      MvPolynomial.eval (pairCoefficients d M) F =
        projectiveDiscriminant (by omega : 2 ≤ 2 * d - 2) (binaryJacobian M)

def fixedPointDiscriminant_polynomial_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (hn : 1 ≤ n), ∃ F : MvPolynomial (CoefficientIndex d) ℂ,
    (∃ m, F.IsHomogeneous m) ∧ ∀ M : HomogeneousPair d,
      MvPolynomial.eval (pairCoefficients d M) F =
        projectiveDiscriminant (by
          have := Nat.one_le_pow n d (by omega)
          omega : 2 ≤ d ^ n + 1) (fixedPointForm (homogeneousIterate M n))

def powerMapPair_admissible_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → IsAdmissible (powerMapPair d)

def powerMap_iterate_multipliers_type : Prop := by
  classical
  exact
    ∀ {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (h : IsAdmissible (powerMapPair d))
      (p : DiskSpec.S), let g := (evalHomogeneousPair ⟨powerMapPair d, h⟩)^[n]
      g p = p → fixedPointMultiplier g p =
      if p = DiskSpec.sphereFinite 0 ∨ p = DiskSpec.sphereInfty then 0 else (d ^ n : ℕ)

def fixedPointDiscriminant_proper_type : Prop :=
  ∀ {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (h : IsAdmissible (powerMapPair d)),
    projectiveDiscriminant (by
      have := Nat.one_le_pow n d (by omega)
      omega : 2 ≤ d ^ n + 1) (fixedPointForm (homogeneousIterate (powerMapPair d) n)) ≠ 0

end YeChenII.ClDivisorSpec
