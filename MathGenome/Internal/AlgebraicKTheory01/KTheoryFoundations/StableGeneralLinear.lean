import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteProjective
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableGeneralLinear

/-! The stable general linear group of an associative unital ring. -/

noncomputable section

universe u v w

namespace KTheoryFoundations

open MulOpposite
open scoped Matrix
open ALG02GroupTheory.Extensions

/-- Invertible matrices over `R` at a fixed finite size. -/
abbrev FiniteGL := Specs.StableLinear.FiniteGL

/-- The directed union of the finite general linear groups by identity padding. -/
abbrev StableGL := Specs.StableLinear.StableGL

variable {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]

/-- Stabilize a finite invertible matrix by appending an identity block. -/
abbrev blockGL {n m : ℕ} (h : n ≤ m) : FiniteGL R n →* FiniteGL R m :=
  Specs.StableLinear.blockGL h

theorem blockGL_apply {n m : ℕ} (h : n ≤ m) (A : FiniteGL R n) (i j : Fin m) :
    (blockGL h A).val i j =
      if hi : (i : ℕ) < n then
        if hj : (j : ℕ) < n then A.val ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (j : ℕ) < n then 0 else (1 : Matrix (Fin m) (Fin m) R) i j :=
  StableSteinberg.blockGL_apply h A i j

theorem blockGL_injective {n m : ℕ} (h : n ≤ m) :
    Function.Injective (blockGL (R := R) h) :=
  StableSteinberg.blockGL_injective h

namespace FiniteGL

/-- The automorphisms of the free right module of columns, with composition as multiplication. -/
abbrev columnEquiv (R : Type u) [Ring R] (n : ℕ) :
    FiniteGL R n ≃* ((FiniteProjective.freeColumns R n).obj ≃ₗ[Rᵐᵒᵖ]
      (FiniteProjective.freeColumns R n).obj) := Specs.StableLinear.columnEquiv R n

@[simp]
theorem columnEquiv_apply (R : Type u) [Ring R] (n : ℕ)
    (A : FiniteGL R n) (x : Fin n → R) : columnEquiv R n A x = A.val *ᵥ x :=
  FiniteProjective.matrixToEnd_apply R n A.val x

/-- Entrywise application of a ring map on the finite general linear groups. -/
abbrev map (f : R →+* S) (n : ℕ) : FiniteGL R n →* FiniteGL S n :=
  Specs.StableLinear.finiteMap f n

@[simp]
theorem map_apply (f : R →+* S) {n : ℕ} (A : FiniteGL R n) (i j : Fin n) :
    (map f n A).val i j = f (A.val i j) := rfl

@[simp]
theorem map_blockGL (f : R →+* S) {n m : ℕ} (h : n ≤ m) (A : FiniteGL R n) :
    map f m (blockGL h A) = blockGL h (map f n A) :=
  Specs.StableLinear.finiteMap_blockGL f h A

/-- Put a unit in the first diagonal entry and ones in the remaining diagonal entries. -/
abbrev unitDiagonal {n : ℕ} (h : 1 ≤ n) : Rˣ →* FiniteGL R n :=
  Specs.StableLinear.unitDiagonal h

theorem unitDiagonal_val {n : ℕ} (h : 1 ≤ n) (a : Rˣ) :
    (unitDiagonal h a).val = Matrix.diagonal (fun i : Fin n => if (i : ℕ) = 0 then a.val else 1) := by
  ext i j
  change (blockGL h (Units.map
    (Matrix.uniqueRingEquiv (m := Fin 1) (A := R)).symm.toMonoidHom a)).val i j = _
  rw [blockGL_apply]
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Nat.lt_one_iff]
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
  · have hij : i = j := Fin.ext (hi.trans hj.symm)
    simp [hj, hij]
    rfl
  · have hij : i ≠ j := fun e => hj (e ▸ hi)
    simp [hi, hj, hij]
  · have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp [hi, hj, hij]
  · simp [hi, hj]

end FiniteGL

namespace StableGL

/-- The canonical map from a finite general linear group into the stable group. -/
abbrev ofFinite (n : ℕ) : FiniteGL R n →* StableGL R := Specs.StableLinear.ofFinite n

theorem ofFinite_injective (n : ℕ) : Function.Injective (ofFinite (R := R) n) :=
  StableSteinberg.ofFinite_injective n

@[simp]
theorem ofFinite_blockGL {n m : ℕ} (h : n ≤ m) (A : FiniteGL R n) :
    ofFinite m (blockGL h A) = ofFinite n A := StableSteinberg.ofFinite_blockGL h A

theorem exists_ofFinite (x : StableGL R) : ∃ (n : ℕ) (A : FiniteGL R n), x = ofFinite n A :=
  StableSteinberg.exists_ofFinite x

/-- Two representatives are equal precisely when their identity paddings agree at a common size. -/
theorem ofFinite_eq_iff {n m : ℕ} (A : FiniteGL R n) (B : FiniteGL R m) :
    ofFinite n A = ofFinite m B ↔
      ∃ (k : ℕ) (hn : n ≤ k) (hm : m ≤ k), blockGL hn A = blockGL hm B := by
  constructor
  · intro e
    refine ⟨max n m, le_max_left _ _, le_max_right _ _, ofFinite_injective _ ?_⟩
    simpa only [ofFinite_blockGL] using e
  · rintro ⟨k, hn, hm, e⟩
    simpa only [ofFinite_blockGL] using congrArg (ofFinite k) e

/-- Multiply representatives after padding both to any common finite size. -/
theorem ofFinite_mul {n m k : ℕ} (hn : n ≤ k) (hm : m ≤ k)
    (A : FiniteGL R n) (B : FiniteGL R m) :
    ofFinite n A * ofFinite m B = ofFinite k (blockGL hn A * blockGL hm B) := by
  rw [map_mul, ofFinite_blockGL, ofFinite_blockGL]

/-- The universal map from the stable group for a compatible family of finite-stage maps. -/
abbrev lift {G : Type v} [Monoid G] (f : ∀ n, FiniteGL R n →* G)
    (compat : ∀ {n m} (h : n ≤ m) (A : FiniteGL R n), f m (blockGL h A) = f n A) :
    StableGL R →* G := Specs.StableLinear.lift f compat

@[simp]
theorem lift_ofFinite {G : Type v} [Monoid G] (f : ∀ n, FiniteGL R n →* G)
    (compat : ∀ {n m} (h : n ≤ m) (A : FiniteGL R n), f m (blockGL h A) = f n A)
    (n : ℕ) (A : FiniteGL R n) : lift f compat (ofFinite n A) = f n A := rfl

@[ext]
theorem hom_ext {G : Type v} [Monoid G] {f g : StableGL R →* G}
    (h : ∀ n (A : FiniteGL R n), f (ofFinite n A) = g (ofFinite n A)) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨n, A, rfl⟩ := exists_ofFinite x
  exact h n A

/-- The class of the diagonal matrix with the supplied unit in its first entry. -/
abbrev ofUnit (R : Type u) [Ring R] : Rˣ →* StableGL R := Specs.StableLinear.ofUnit R

@[simp]
theorem ofFinite_unitDiagonal {n : ℕ} (h : 1 ≤ n) (a : Rˣ) :
    ofFinite n (FiniteGL.unitDiagonal h a) = ofUnit R a := by
  change ofFinite n (blockGL h _) = ofFinite 1 (blockGL le_rfl _)
  rw [ofFinite_blockGL, ofFinite_blockGL]

/-- A unital ring map acts entrywise on the stable general linear group. -/
abbrev map (f : R →+* S) : StableGL R →* StableGL S := Specs.StableLinear.map f

@[simp]
theorem map_ofFinite (f : R →+* S) {n : ℕ} (A : FiniteGL R n) :
    map f (ofFinite n A) = ofFinite n (FiniteGL.map f n A) := rfl

@[simp]
theorem map_id (R : Type u) [Ring R] : map (RingHom.id R) = MonoidHom.id (StableGL R) := by
  apply hom_ext
  intro n A
  rw [map_ofFinite]
  rfl

@[simp]
theorem map_comp (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext
  intro n A
  simp only [MonoidHom.comp_apply, map_ofFinite]
  rfl

end StableGL

end KTheoryFoundations
