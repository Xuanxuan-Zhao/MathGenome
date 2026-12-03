import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DeterminantAndSKOne
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DeterminantReductionPivots
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DeterminantCalculations
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Ring.Int.Units

/-! The determinant is an isomorphism when elementary diagonal reduction is available. -/

universe u

namespace KTheoryFoundations.DeterminantCalculations

open ElementaryBlockFactorization (blockDiagonal)
open Specs.DeterminantReductionPivots (HasElementaryDiagonalReduction)

variable {R : Type u} [CommRing R]

/-- A diagonal of units is invertible with the entrywise inverse diagonal. -/
private def diagonalGL {n : ℕ} (d : Fin n → Rˣ) : FiniteGL R n where
  val := Matrix.diagonal fun i => (d i : R)
  inv := Matrix.diagonal fun i => (↑(d i)⁻¹ : R)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

private theorem det_blockDiagonal {n m : ℕ} (A : FiniteGL R n) (B : FiniteGL R m) :
    FiniteGL.det (n + m) (blockDiagonal A B) = FiniteGL.det n A * FiniteGL.det m B := by
  apply Units.ext
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A.val 0 0 B.val)).det = A.val.det * B.val.det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- By block additivity, a diagonal matrix has the class of the section of its determinant. -/
theorem diagonalClass :
    ∀ {n : ℕ} (A : FiniteGL R n) (d : Fin n → Rˣ),
      A.val = Matrix.diagonal (fun i => (d i : R)) →
      KOne.of (StableGL.ofFinite n A) = KOne.unitSection R (FiniteGL.det n A) := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    have hA : A = 1 := Units.ext (Subsingleton.elim _ _)
    simp [hA]
  | succ n ih =>
    intro A d hA
    let d₀ (i : Fin n) := d (Fin.castSucc i)
    let B := diagonalGL d₀
    let C := FiniteGL.unitDiagonal (n := 1) le_rfl (d (Fin.last n))
    have hC : C.val = Matrix.diagonal (fun _ : Fin 1 => (d (Fin.last n) : R)) := by
      rw [FiniteGL.unitDiagonal_val]
      congr 1
      funext i
      fin_cases i
      rfl
    have hblock : A = blockDiagonal B C := by
      apply Units.ext
      rw [hA]
      change Matrix.diagonal (fun i => (d i : R)) =
        (Matrix.fromBlocks (Matrix.diagonal (fun i => (d₀ i : R))) 0 0 C.val).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm
      rw [hC, Matrix.fromBlocks_diagonal, Matrix.submatrix_diagonal_equiv]
      congr 1
      funext i
      obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := n) (n := 1)).surjective i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases i with i | i
      · rfl
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    have hCdet : FiniteGL.det 1 C = d (Fin.last n) := by
      change KOne.det R (KOne.of (StableGL.ofFinite 1 C)) = _
      rw [← KOne.unitSection_of_diagonal le_rfl, KOne.det_unitSection]
    have hclass := congrArg Additive.toMul (KOne.addClass_blockDiagonal B C)
    change KOne.of (StableGL.ofFinite (n + 1) (blockDiagonal B C)) =
      KOne.of (StableGL.ofFinite n B) * KOne.of (StableGL.ofFinite 1 C) at hclass
    rw [hblock, hclass, ih B d₀ rfl, ← KOne.unitSection_of_diagonal le_rfl,
      det_blockDiagonal, hCdet, map_mul]

private theorem class_eq_one_of_mem_elementary {x : StableGL R}
    (hx : x ∈ ElementarySubgroup R) : KOne.of x = 1 := by
  rw [elementarySubgroup_eq_commutator, ← Abelianization.ker_of] at hx
  exact hx

/-- Left and right elementary operations do not change the stable class. -/
theorem finiteClassOfDiagonalReduction (reduce : HasElementaryDiagonalReduction R)
    {n : ℕ} (A : FiniteGL R n) :
    KOne.of (StableGL.ofFinite n A) = KOne.unitSection R (FiniteGL.det n A) := by
  obtain ⟨L, C, d, hL, hC, hdiag⟩ := reduce n A
  have class_one (M : FiniteGL R n) (hM : M ∈ FiniteElementarySubgroup R n) :
      KOne.of (StableGL.ofFinite n M) = 1 :=
    class_eq_one_of_mem_elementary (mem_elementarySubgroup.mpr ⟨n, M, hM, rfl⟩)
  have hclass : KOne.of (StableGL.ofFinite n (L * A * C)) =
      KOne.of (StableGL.ofFinite n A) := by
    simp only [map_mul, class_one L hL, class_one C hC, one_mul, mul_one]
  have hdet : FiniteGL.det n (L * A * C) = FiniteGL.det n A :=
    congrArg (KOne.det R) hclass
  simpa only [hclass, hdet] using diagonalClass (L * A * C) d hdiag

/-- The unit section is a left inverse of the determinant by reduction of a finite representative. -/
theorem unitSection_det_of_diagonalReduction (reduce : HasElementaryDiagonalReduction R)
    (x : KOne R) : KOne.unitSection R (KOne.det R x) = x := by
  obtain ⟨g, rfl⟩ : ∃ g : StableGL R, KOne.of g = x := QuotientGroup.mk_surjective x
  obtain ⟨n, A, rfl⟩ := StableGL.exists_ofFinite g
  exact (finiteClassOfDiagonalReduction reduce A).symm

/-- The determinant equivalence with inverse given by the unit section. -/
noncomputable def equivUnitsOfDiagonalReduction (reduce : HasElementaryDiagonalReduction R) :
    KOne R ≃* Rˣ where
  toFun := KOne.det R
  invFun := KOne.unitSection R
  left_inv := unitSection_det_of_diagonalReduction reduce
  right_inv := KOne.det_unitSection
  map_mul' := map_mul (KOne.det R)

theorem determinantEquivalenceOfDiagonalReduction (reduce : HasElementaryDiagonalReduction R) :
    Specs.DeterminantCalculations.DeterminantEquivalence R :=
  ⟨equivUnitsOfDiagonalReduction reduce, fun _ => rfl, fun _ => rfl⟩

theorem elementaryEqStableSLOfDiagonalReduction (reduce : HasElementaryDiagonalReduction R) :
    ElementarySubgroup R = StableSLSubgroup R := by
  apply le_antisymm (elementarySubgroup_le_stableSLSubgroup R)
  intro g hg
  have hdet : KOne.det R (KOne.of g) = 1 := hg
  have hclass : KOne.of g = 1 := by
    rw [← unitSection_det_of_diagonalReduction reduce (KOne.of g), hdet, map_one]
  rw [elementarySubgroup_eq_commutator, ← Abelianization.ker_of]
  exact hclass

theorem fieldDeterminantEquivalence (F : Type u) [Field F] :
    Specs.DeterminantCalculations.DeterminantEquivalence F :=
  determinantEquivalenceOfDiagonalReduction (DeterminantReductionPivots.fieldDiagonalReduction F)

theorem euclideanDeterminantEquivalence (R : Type u) [EuclideanDomain R] :
    Specs.DeterminantCalculations.DeterminantEquivalence R :=
  determinantEquivalenceOfDiagonalReduction (DeterminantReductionPivots.euclideanDiagonalReduction R)

theorem semilocalDeterminantEquivalence (R : Type u) [CommRing R] [Finite (MaximalSpectrum R)] :
    Specs.DeterminantCalculations.DeterminantEquivalence R :=
  determinantEquivalenceOfDiagonalReduction (DeterminantReductionPivots.semilocalDiagonalReduction R)

theorem fieldElementaryEqStableSL (F : Type u) [Field F] :
    ElementarySubgroup F = StableSLSubgroup F :=
  elementaryEqStableSLOfDiagonalReduction (DeterminantReductionPivots.fieldDiagonalReduction F)

theorem euclideanElementaryEqStableSL (R : Type u) [EuclideanDomain R] :
    ElementarySubgroup R = StableSLSubgroup R :=
  elementaryEqStableSLOfDiagonalReduction (DeterminantReductionPivots.euclideanDiagonalReduction R)

theorem semilocalElementaryEqStableSL (R : Type u) [CommRing R] [Finite (MaximalSpectrum R)] :
    ElementarySubgroup R = StableSLSubgroup R :=
  elementaryEqStableSLOfDiagonalReduction (DeterminantReductionPivots.semilocalDiagonalReduction R)

theorem intCalculation : Specs.DeterminantCalculations.IntCalculation := by
  refine ⟨euclideanDeterminantEquivalence ℤ, ?_, ?_⟩
  · intro x
    rw [← unitSection_det_of_diagonalReduction
      (DeterminantReductionPivots.euclideanDiagonalReduction ℤ) x]
    rcases Int.units_eq_one_or (KOne.det ℤ x) with h | h
    · exact Or.inl (by rw [h, map_one])
    · exact Or.inr (congrArg (KOne.unitSection ℤ) h)
  · intro h
    have heq : (-1 : ℤˣ) = 1 := by
      simpa only [KOne.det_unitSection, map_one] using congrArg (KOne.det ℤ) h
    exact (by decide : (-1 : ℤ) ≠ 1) (congrArg Units.val heq)

theorem finiteFieldCalculation : Specs.DeterminantCalculations.FiniteFieldCalculation := by
  intro F _ _
  have ⟨e, _, _⟩ := fieldDeterminantEquivalence F
  exact ⟨fieldDeterminantEquivalence F, (Nat.card_congr e.toEquiv).trans (Nat.card_units F)⟩

theorem twoElementFieldCalculation : Specs.DeterminantCalculations.TwoElementFieldCalculation := by
  intro F _ hF
  let : Finite F := Nat.finite_of_card_ne_zero (hF.symm ▸ (by decide : 2 ≠ 0))
  have hcard := (finiteFieldCalculation F).2
  rw [hF] at hcard
  exact (Nat.card_eq_one_iff_unique.mp hcard).1

end KTheoryFoundations.DeterminantCalculations
