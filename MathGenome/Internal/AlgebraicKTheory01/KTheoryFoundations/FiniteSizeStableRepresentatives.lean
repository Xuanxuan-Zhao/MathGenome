import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.AbsoluteKOne
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.BassStableRange
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryGroups
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteSizeStableRepresentatives

/-! Finite-size representatives for rings of bounded Bass stable rank. -/

noncomputable section

open scoped Pointwise commutatorElement

namespace KTheoryFoundations

variable {R : Type*} [Ring R]

/-- A sum of matrix units with disjoint source and target indices gives an
elementary shear. The cross terms vanish in the product of the transvections. -/
private theorem exists_elementary_shear {m n : ℕ} (row col : Fin m → Fin n)
    (disjoint : ∀ i j, col i ≠ row j) (t : Fin m → R) :
    ∃ e ∈ FiniteElementarySubgroup R n, e.val = 1 + ∑ i, Matrix.single (row i) (col i) (t i) := by
  classical
  have aux (s : Finset (Fin m)) :
      ∃ e ∈ FiniteElementarySubgroup R n,
        e.val = 1 + ∑ i ∈ s, Matrix.single (row i) (col i) (t i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, (FiniteElementarySubgroup R n).one_mem, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨e, he, heval⟩ := ih
      let X := Matrix.single (row i) (col i) (t i)
      let Y := ∑ j ∈ s, Matrix.single (row j) (col j) (t j)
      have hXY : X * Y = 0 := by
        simp [X, Y, Matrix.mul_sum, disjoint]
      let f := finiteTransvection (row i) (col i) (disjoint i i).symm (t i)
      refine ⟨f * e, (FiniteElementarySubgroup R n).mul_mem (finiteTransvection_mem _ _ _ _) he, ?_⟩
      rw [Finset.sum_insert hi, Units.val_mul, heval]
      change (1 + X) * (1 + Y) = 1 + (X + Y)
      simp [add_mul, mul_add, hXY, add_assoc, add_comm, add_left_comm]
  exact aux Finset.univ

private theorem exists_last_row_shear {m : ℕ} (t : Fin m → R) :
    ∃ e ∈ FiniteElementarySubgroup R (m + 1), ∀ (g : FiniteGL R (m + 1)) (i : Fin (m + 1)),
      (g * e).val i (Fin.last m) = g.val i (Fin.last m) ∧
      ∀ j : Fin m, (g * e).val i j.castSucc =
        g.val i j.castSucc + g.val i (Fin.last m) * t j := by
  obtain ⟨e, he, hval⟩ := exists_elementary_shear (fun _ => Fin.last m) Fin.castSucc
    (fun i _ => ne_of_lt i.castSucc_lt_last) t
  refine ⟨e, he, fun g i => ⟨?_, fun j => ?_⟩⟩
  · simp [Units.val_mul, hval, Matrix.mul_add, Matrix.mul_sum, Matrix.sum_apply,
      Matrix.mul_single_apply_of_ne, fun k : Fin m => (ne_of_lt k.castSucc_lt_last).symm]
  · simp only [Units.val_mul, hval, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum,
      Matrix.add_apply, Matrix.sum_apply]
    congr 1
    rw [Finset.sum_eq_single j]
    · exact Matrix.mul_single_apply_same _ _ _ _ _
    · intro k _ hkj
      have hne : j.castSucc ≠ k.castSucc := fun h => hkj (Fin.castSucc_inj.mp h.symm)
      exact Matrix.mul_single_apply_of_ne _ _ _ _ _ hne _
    · simp

private theorem exists_last_column_shear {m : ℕ} (t : Fin m → R) :
    ∃ e ∈ FiniteElementarySubgroup R (m + 1), ∀ (g : FiniteGL R (m + 1)) (i : Fin (m + 1)),
      (g * e).val i (Fin.last m) = g.val i (Fin.last m) + ∑ j, g.val i j.castSucc * t j ∧
      ∀ j : Fin m, (g * e).val i j.castSucc = g.val i j.castSucc := by
  obtain ⟨e, he, hval⟩ := exists_elementary_shear Fin.castSucc (fun _ => Fin.last m)
    (fun _ j => (ne_of_lt j.castSucc_lt_last).symm) t
  refine ⟨e, he, fun g i => ⟨?_, fun j => ?_⟩⟩
  · simp only [Units.val_mul, hval, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum,
      Matrix.add_apply, Matrix.sum_apply, Matrix.mul_single_apply_same]
  · simp [Units.val_mul, hval, Matrix.mul_add, Matrix.mul_sum, Matrix.sum_apply,
      Matrix.mul_single_apply_of_ne, ne_of_lt j.castSucc_lt_last]

/-- If the last row and column are those of the identity, restrict both the
matrix and its inverse to the leading block to get a unit of the smaller size. -/
private theorem exists_blockGL_of_last_row_column {m : ℕ} (g : FiniteGL R (m + 1))
    (hrow : ∀ j : Fin m, g.val (Fin.last m) j.castSucc = 0)
    (hcol : ∀ i, g.val i (Fin.last m) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i (Fin.last m)) :
    ∃ A : FiniteGL R m, blockGL (Nat.le_succ m) A = g := by
  have hz (i : Fin m) : g.val i.castSucc (Fin.last m) = 0 := by
    rw [hcol, Matrix.one_apply_ne i.castSucc_ne_last]
  let A : FiniteGL R m :=
    { val := g.val.submatrix Fin.castSucc Fin.castSucc
      inv := g.inv.submatrix Fin.castSucc Fin.castSucc
      val_inv := by
        ext i j
        have h := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) R =>
          M i.castSucc j.castSucc) g.val_inv
        simpa only [Matrix.mul_apply, Fin.sum_univ_castSucc, hz, zero_mul, add_zero,
          Matrix.submatrix_apply, Matrix.one_apply, Fin.castSucc_inj] using h
      inv_val := by
        ext i j
        have h := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) R =>
          M i.castSucc j.castSucc) g.inv_val
        simpa only [Matrix.mul_apply, Fin.sum_univ_castSucc, hrow, mul_zero, add_zero,
          Matrix.submatrix_apply, Matrix.one_apply, Fin.castSucc_inj] using h }
  refine ⟨A, ?_⟩
  apply Units.ext
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [blockGL_apply, hcol]
    · simp [blockGL_apply, j.isLt, hrow]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [blockGL_apply, i.isLt, hz]
    · simp [blockGL_apply, i.isLt, j.isLt, A]

/-- A single Bass shortening step, implemented entirely by column operations. -/
private theorem finiteGL_factor_succ {m : ℕ} (hm : BassStableRange R m)
    (g : FiniteGL R (m + 1)) :
    ∃ (A : FiniteGL R m) (e : FiniteGL R (m + 1)),
      e ∈ FiniteElementarySubgroup R (m + 1) ∧ g = blockGL (Nat.le_succ m) A * e := by
  let l := Fin.last m
  have hg : (g.val * g.inv) l l = 1 := by rw [g.val_inv, Matrix.one_apply_eq]
  have hrow : RightUnimodular (Fin.snoc (fun j : Fin m => g.val l j.castSucc) (g.val l l)) :=
    rightUnimodular_snoc_iff.mpr
      ⟨fun j => g.inv j.castSucc l, g.inv l l, by simpa only [Matrix.mul_apply,
        Fin.sum_univ_castSucc, l] using hg⟩
  obtain ⟨t, u, hu⟩ := hm _ _ hrow
  obtain ⟨e₁, he₁, h₁⟩ := exists_last_row_shear t
  let g₁ := g * e₁
  have hu₁ : ∑ j : Fin m, g₁.val l j.castSucc * u j = 1 := by
    simpa only [g₁, (h₁ g l).2] using hu
  -- Add a combination of the earlier columns to make the last entry one.
  obtain ⟨e₂, he₂, h₂⟩ := exists_last_column_shear (fun j => u j * (1 - g₁.val l l))
  let g₂ := g₁ * e₂
  have hpivot : g₂.val l l = 1 := by
    rw [(h₂ g₁ l).1]
    simp only [← mul_assoc, ← Finset.sum_mul, hu₁, one_mul]
    change g₁.val l l + (1 - g₁.val l l) = 1
    rw [add_comm, sub_add_cancel]
  obtain ⟨e₃, he₃, h₃⟩ := exists_last_row_shear (fun j => -g₂.val l j.castSucc)
  let g₃ := g₂ * e₃
  have h₃last : g₃.val l l = 1 := (h₃ g₂ l).1.trans hpivot
  have h₃zero (j : Fin m) : g₃.val l j.castSucc = 0 := by
    rw [(h₃ g₂ l).2 j, hpivot, one_mul, add_neg_cancel]
  -- Use the last column of the inverse to clear the top right block.
  have hentry (i : Fin (m + 1)) :
      (∑ j : Fin m, g₃.val i j.castSucc * g₃.inv j.castSucc l) +
        g₃.val i l * g₃.inv l l = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i l := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_castSucc] using
      congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) R => M i l) g₃.val_inv
  have hinv : g₃.inv l l = 1 := by
    simpa only [h₃zero, zero_mul, Finset.sum_const_zero, zero_add, h₃last, one_mul,
      Matrix.one_apply_eq] using hentry l
  obtain ⟨e₄, he₄, h₄⟩ := exists_last_column_shear (fun j : Fin m => g₃.inv j.castSucc l)
  have h₄last (i : Fin (m + 1)) :
      (g₃ * e₄).val i l = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i l := by
    rw [(h₄ g₃ i).1, add_comm]
    simpa only [hinv, mul_one] using hentry i
  obtain ⟨A, hA⟩ := exists_blockGL_of_last_row_column (g₃ * e₄)
    (fun j => ((h₄ g₃ l).2 j).trans (h₃zero j)) h₄last
  let E := FiniteElementarySubgroup R (m + 1)
  refine ⟨A, (e₁ * e₂ * e₃ * e₄)⁻¹, E.inv_mem (E.mul_mem (E.mul_mem (E.mul_mem he₁ he₂) he₃) he₄),
    (eq_mul_inv_iff_mul_eq).2 ?_⟩
  simpa only [g₃, g₂, g₁, mul_assoc] using hA.symm

private theorem finiteGL_factor {s n : ℕ} (hs : BassStableRange R s) (hsn : s ≤ n)
    (g : FiniteGL R n) :
    ∃ (A : FiniteGL R s) (e : FiniteGL R n),
      e ∈ FiniteElementarySubgroup R n ∧ g = blockGL hsn A * e := by
  induction hsn with
  | refl =>
    refine ⟨g, 1, (FiniteElementarySubgroup R s).one_mem, ?_⟩
    rw [mul_one]
    exact StableGL.ofFinite_injective s (StableGL.ofFinite_blockGL le_rfl g).symm
  | @step m hsm ih =>
    obtain ⟨B, e, he, hg⟩ := finiteGL_factor_succ (bassStableRange_mono hsm hs) g
    obtain ⟨A, f, hf, hB⟩ := ih B
    let h := Nat.le_succ m
    have hfe : blockGL h f ∈ FiniteElementarySubgroup R (m + 1) :=
      blockGL_finiteElementary h (Subgroup.mem_map_of_mem (blockGL h) hf)
    have hblock : blockGL h (blockGL hsm A) = blockGL (le_trans hsm h) A :=
      StableGL.ofFinite_injective (m + 1) (by simp only [StableGL.ofFinite_blockGL])
    refine ⟨A, blockGL h f * e, (FiniteElementarySubgroup R (m + 1)).mul_mem hfe he, ?_⟩
    rw [hg, hB, map_mul, hblock, mul_assoc]

/-- Above the Bass bound, a finite invertible matrix is a padded size-`s`
matrix times an elementary matrix of the original size. -/
theorem finiteGL_eq_blockGL_mul_elementary {s n : ℕ} (_hs : 1 ≤ s)
    (hr : bassStableRank R ≤ (s : ℕ∞)) (h : s < n) :
    Set.range (blockGL (R := R) h.le) * (FiniteElementarySubgroup R n : Set (FiniteGL R n)) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨A, e, he, hg⟩ := finiteGL_factor (bassStableRank_le_iff.mp hr) h.le g
  exact Set.mem_mul.mpr ⟨_, ⟨A, rfl⟩, e, he, hg.symm⟩

/-- The stable class of a finite elementary matrix vanishes. Each generator
becomes a commutator using a fresh coordinate beyond the finite stage. -/
private theorem of_elementary_eq_one {n : ℕ} {e : FiniteGL R n}
    (he : e ∈ FiniteElementarySubgroup R n) : KOne.of (StableGL.ofFinite n e) = 1 := by
  let f := (KOne.of (R := R)).comp (StableGL.ofFinite n)
  have hker : FiniteElementarySubgroup R n ≤ f.ker := by
    change Subgroup.closure _ ≤ f.ker
    rw [Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, rfl⟩
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    have hc :=
      (ALG02GroupTheory.Extensions.StableSteinberg.Spec.transvection_satisfiesRelations
        (R := R)).2.2 i n j i.isLt.ne j.isLt.ne.symm hij' a 1
    rw [mul_one] at hc
    have ht : transvection (⟨i, j, hij', a⟩ : ElementaryGenerator R) =
        StableGL.ofFinite n (finiteTransvection i j hij a) :=
      transvection_eq_ofFinite _ i.isLt j.isLt
    change KOne.of (StableGL.ofFinite n (finiteTransvection i j hij a)) = 1
    rw [← hc.trans ht, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  exact hker he

/-- Every stable `K₁` class has an invertible representative of size `s`. -/
theorem KOne.ofFinite_surjective_of_bassStableRank_le {s : ℕ} (_hs : 1 ≤ s)
    (hr : bassStableRank R ≤ (s : ℕ∞)) :
    Function.Surjective ((KOne.of (R := R)).comp (StableGL.ofFinite s)) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator (StableGL R)) x
  obtain ⟨n, G, rfl⟩ := StableGL.exists_ofFinite g
  let m := max n s
  have hnm : n ≤ m := le_max_left _ _
  have hsm : s ≤ m := le_max_right _ _
  obtain ⟨A, e, he, hA⟩ :=
    finiteGL_factor (bassStableRank_le_iff.mp hr) hsm (blockGL hnm G)
  refine ⟨A, ?_⟩
  change KOne.of (StableGL.ofFinite s A) = KOne.of (StableGL.ofFinite n G)
  rw [← StableGL.ofFinite_blockGL hnm G, hA, map_mul, map_mul,
    StableGL.ofFinite_blockGL, of_elementary_eq_one he, mul_one]

end KTheoryFoundations
