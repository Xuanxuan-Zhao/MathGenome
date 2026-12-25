import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SignTests
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Inertia
import Mathlib.LinearAlgebra.Transvection.Basic

namespace JointGeometry.GEO13

open QuadraticForm QuadraticMap

universe u v w z

noncomputable section

section Inertia
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {V : Type v} [AddCommGroup V] [Module R V] [FiniteDimensional R V]
variable {ι : Type w} [Fintype ι]

private theorem ncard_setOf {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    {i | p i}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

omit [FiniteDimensional R V] in
private theorem inertia_counts (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    (b : Module.Basis ι R V) (hb : B.IsOrthoᵢ b) :
    sigPos B.toQuadraticMap = (Finset.univ.filter fun i => 0 < B (b i) (b i)).card ∧
    sigNeg B.toQuadraticMap = (Finset.univ.filter fun i => B (b i) (b i) < 0).card := by
  let := invertibleOfNonzero (two_ne_zero : (2 : R) ≠ 0)
  have h : associated (R := R) B.toQuadraticMap = B :=
    associated_left_inverse (S := R) hB.eq
  have eqv : B.toQuadraticMap.Equivalent (weightedSumSquares R (fun i => B (b i) (b i))) := by
    have eq : B.toQuadraticMap.basisRepr b = weightedSumSquares R (fun i => B (b i) (b i)) :=
      basisRepr_eq_of_iIsOrtho _ _ (h.symm ▸ hb)
    rw [← eq]
    exact ⟨B.toQuadraticMap.isometryEquivBasisRepr b⟩
  exact ⟨(sigPos_of_equiv_weightedSumSquares eqv).trans (ncard_setOf _),
    (sigNeg_of_equiv_weightedSumSquares eqv).trans (ncard_setOf _)⟩

theorem inertia_of_orthogonal_basis (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    (b : Module.Basis ι R V) (hb : B.IsOrthoᵢ b) :
    (IsGreatest {d | ∃ U : Submodule R V, Module.finrank R U = d ∧
        (B.toQuadraticMap.restrict U).PosDef}
      (Finset.univ.filter fun i => 0 < B (b i) (b i)).card) ∧
    (IsGreatest {d | ∃ U : Submodule R V, Module.finrank R U = d ∧
        ((-B.toQuadraticMap).restrict U).PosDef}
      (Finset.univ.filter fun i => B (b i) (b i) < 0).card) := by
  obtain ⟨hp, hn⟩ := inertia_counts B hB b hb
  rw [← hp, ← hn]
  exact ⟨sigPos_isGreatest _, sigNeg_isGreatest _⟩

theorem signature_of_orthogonal_basis (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    (b : Module.Basis ι R V) (hb : B.IsOrthoᵢ b) :
    signature B hB = diagonalSignature (fun i => B (b i) (b i)) := by
  obtain ⟨c, hc, hs⟩ := signature_diagonalization B hB
  rw [hs]
  obtain ⟨hp, hn⟩ := inertia_counts B hB b hb
  obtain ⟨hp', hn'⟩ := inertia_counts B hB c hc
  unfold diagonalSignature Specs.JointGeometry.GEO13_SignTests.diagonalSignature
  rw [← hp, ← hn, ← hp', ← hn']

/-- The upstream signature is the difference of the two intrinsic counts. -/
theorem signature_eq_inertia (B : LinearMap.BilinForm R V) (hB : B.IsSymm) :
    signature B hB = (sigPos B.toQuadraticMap : ℤ) - (sigNeg B.toQuadraticMap : ℤ) := by
  obtain ⟨b, hb, hs⟩ := signature_diagonalization B hB
  obtain ⟨hp, hn⟩ := inertia_counts B hB b hb
  rw [hs, hp, hn]
  rfl

private theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred (Sum.elim p q)] :
    (Finset.univ.filter (Sum.elim p q)).card =
      (Finset.univ.filter p).card + (Finset.univ.filter q).card := by
  have h : Finset.univ.filter (Sum.elim p q) =
      (Finset.univ.filter p).disjSum (Finset.univ.filter q) := by
    ext i
    cases i <;> simp
  rw [h, Finset.card_disjSum]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem prod_weightedSumSquares {α β : Type*} [Fintype α] [Fintype β]
    (a : α → R) (b : β → R) :
    ((weightedSumSquares R a).prod (weightedSumSquares R b)).Equivalent
      (weightedSumSquares R (Sum.elim a b)) := by
  refine ⟨⟨(LinearEquiv.sumArrowLequivProdArrow α β R R).symm, ?_⟩⟩
  intro x
  rw [weightedSumSquares_apply, Fintype.sum_sum_type]
  simp [QuadraticMap.prod, LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]

theorem inertia_prod {W : Type z} [AddCommGroup W] [Module R W] [FiniteDimensional R W]
    (Q : QuadraticForm R V) (S : QuadraticForm R W) :
    sigPos (Q.prod S) = sigPos Q + sigPos S ∧
    sigNeg (Q.prod S) = sigNeg Q + sigNeg S := by
  let := invertibleOfNonzero (two_ne_zero : (2 : R) ≠ 0)
  obtain ⟨a, ha⟩ := equivalent_weightedSumSquares Q
  obtain ⟨b, hb⟩ := equivalent_weightedSumSquares S
  classical
  have e := (ha.prod hb).trans (prod_weightedSumSquares a b)
  constructor
  · rw [sigPos_of_equiv_weightedSumSquares e, sigPos_of_equiv_weightedSumSquares ha,
      sigPos_of_equiv_weightedSumSquares hb, ncard_setOf _, ncard_setOf _, ncard_setOf _]
    convert card_filter_sum (fun i => 0 < a i) (fun j => 0 < b j) using 2
    ext i
    cases i <;> simp
  · rw [sigNeg_of_equiv_weightedSumSquares e, sigNeg_of_equiv_weightedSumSquares ha,
      sigNeg_of_equiv_weightedSumSquares hb, ncard_setOf _, ncard_setOf _, ncard_setOf _]
    convert card_filter_sum (fun i => a i < 0) (fun j => b j < 0) using 2
    ext i
    cases i <;> simp
end Inertia

section Elimination
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {V : Type v} [AddCommGroup V] [Module R V]
variable {n : ℕ}

private def headTail :
    (Fin (n + 1) → R) ≃ₗ[R] (Fin 1 → R) × (Fin n → R) where
  toFun x := (fun _ => x 0, fun i => x i.succ)
  invFun x := Fin.cons (x.1 0) x.2
  left_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv x := by
    apply Prod.ext
    · funext i
      rw [Subsingleton.elim i 0]
      rfl
    · funext i
      rfl
  map_add' x y := rfl
  map_smul' a x := rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem block_equivalent (B : LinearMap.BilinForm R V)
    (b : Module.Basis (Fin (n + 1)) R V)
    (h₁ : ∀ j : Fin n, B (b 0) (b j.succ) = 0)
    (h₂ : ∀ i : Fin n, B (b i.succ) (b 0) = 0) :
    B.toQuadraticMap.Equivalent
      ((weightedSumSquares R (fun _ : Fin 1 => B (b 0) (b 0))).prod
        (Matrix.toBilin' (Matrix.of fun i j : Fin n => B (b i.succ) (b j.succ))).toQuadraticMap) := by
  refine ⟨⟨b.equivFun.trans headTail, fun x => ?_⟩⟩
  simp only [QuadraticMap.prod_apply, weightedSumSquares_apply, smul_eq_mul,
    LinearMap.BilinMap.toQuadraticMap_apply]
  change (∑ _ : Fin 1, B (b 0) (b 0) * (b.repr x 0 * b.repr x 0)) +
    Matrix.toBilin' (Matrix.of fun i j : Fin n => B (b i.succ) (b j.succ))
      (fun i => b.repr x i.succ) (fun i => b.repr x i.succ) = B x x
  conv_rhs => rw [← Matrix.toBilin_toMatrix b B, Matrix.toBilin_apply]
  rw [Matrix.toBilin'_apply]
  simp only [LinearMap.BilinForm.toMatrix_apply, Fintype.sum_unique]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := n)]
  simp [h₁, h₂, mul_assoc, mul_left_comm, mul_comm]

/-- A congruence clearing the leading pivot without division in the
remaining matrix entries. The new tail vectors are a * eᵢ - B(e₀,eᵢ) * e₀. -/
private def clearedBasis (B : LinearMap.BilinForm R V) (b : Module.Basis (Fin (n + 1)) R V)
    (ha : B (b 0) (b 0) ≠ 0) : Module.Basis (Fin (n + 1)) R V :=
  let a := B (b 0) (b 0)
  let f := (-a⁻¹) • (B (b 0) - a • b.coord 0)
  let e := LinearEquiv.transvection (f := f) (v := b 0) (by simp [f, a])
  (b.map e).unitsSMul (Fin.cons 1 (fun _ => Units.mk0 a ha))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem clearedBasis_zero (B : LinearMap.BilinForm R V)
    (b : Module.Basis (Fin (n + 1)) R V) (ha : B (b 0) (b 0) ≠ 0) :
    clearedBasis B b ha 0 = b 0 := by
  simp [clearedBasis, Module.Basis.unitsSMul_apply, LinearMap.transvection.apply]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem clearedBasis_succ (B : LinearMap.BilinForm R V)
    (b : Module.Basis (Fin (n + 1)) R V) (ha : B (b 0) (b 0) ≠ 0) (i : Fin n) :
    clearedBasis B b ha i.succ =
      B (b 0) (b 0) • b i.succ - B (b 0) (b i.succ) • b 0 := by
  simp [clearedBasis, Module.Basis.unitsSMul_apply, LinearMap.transvection.apply,
    Units.smul_def, Fin.succ_ne_zero, smul_add, smul_smul, ha, sub_eq_add_neg]

private def residual {S : Type*} [Ring S]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) S) : Matrix (Fin n) (Fin n) S :=
  fun i j => A 0 0 ^ 2 * A i.succ j.succ - A 0 0 * A 0 i.succ * A 0 j.succ

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem pivot_equivalent (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    (b : Module.Basis (Fin (n + 1)) R V) (ha : B (b 0) (b 0) ≠ 0) :
    B.toQuadraticMap.Equivalent
      ((weightedSumSquares R (fun _ : Fin 1 => B (b 0) (b 0))).prod
        (residual (B.toMatrix b)).toBilin'.toQuadraticMap) := by
  let c := clearedBasis B b ha
  have hc : ∀ j : Fin n, B (c 0) (c j.succ) = 0 := by
    intro j
    dsimp only [c]
    rw [clearedBasis_zero, clearedBasis_succ, map_sub, map_smul, map_smul]
    simp [mul_comm]
  have e := block_equivalent B c hc (fun i => (hB.eq _ _).trans (hc i))
  have hd : (fun i j : Fin n => B (c i.succ) (c j.succ)) = residual (B.toMatrix b) := by
    funext i j
    dsimp only [c]
    simp only [clearedBasis_succ, residual, LinearMap.BilinForm.toMatrix_apply,
      map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hB.eq (b i.succ) (b 0)]
    ring
  rw [show c 0 = b 0 from clearedBasis_zero B b ha, hd] at e
  exact e

/-- Swap the candidate pivot into the first position and optionally add
one other basis vector to its direction. -/
private def pivotMatrix {S : Type*} [Add S]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (p : Fin (n + 1) × Option (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  let M := fun i j => A (Equiv.swap 0 p.1 i) (Equiv.swap 0 p.1 j)
  match p.2 with
  | none => M
  | some k => Fin.cases
      (Fin.cases (M 0 0 + M 0 k.succ + M k.succ 0 + M k.succ k.succ)
        (fun j => M 0 j.succ + M k.succ j.succ))
      (fun i => Fin.cases (M i.succ 0 + M i.succ k.succ) (fun j => M i.succ j.succ))

private def pivotBasis (b : Module.Basis (Fin (n + 1)) R V)
    (p : Fin (n + 1) × Option (Fin n)) : Module.Basis (Fin (n + 1)) R V :=
  let c := b.reindex (Equiv.swap 0 p.1)
  match p.2 with
  | none => c
  | some k => c.map (LinearEquiv.transvection
      (f := c.coord 0) (v := c k.succ) (by simp [Fin.succ_ne_zero]))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem toMatrix_pivotBasis (B : LinearMap.BilinForm R V)
    (b : Module.Basis (Fin (n + 1)) R V) (p : Fin (n + 1) × Option (Fin n)) :
    B.toMatrix (pivotBasis b p) = pivotMatrix (B.toMatrix b) p := by
  rcases p with ⟨i, _ | k⟩
  · ext x y
    simp [pivotBasis, pivotMatrix, Module.Basis.reindex_apply]
  · ext x y
    refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y <;>
      simp [pivotBasis, pivotMatrix, Module.Basis.reindex_apply, LinearMap.transvection.apply,
        map_add, LinearMap.add_apply]; abel

private def pivotCandidates (n : ℕ) : List (Fin (n + 1) × Option (Fin n)) :=
  ((List.finRange (n + 1)).map (·, none)) ++
    (List.finRange (n + 1)).flatMap (fun i => (List.finRange n).map (i, some ·))

private theorem mem_pivotCandidates (p : Fin (n + 1) × Option (Fin n)) :
    p ∈ pivotCandidates n := by
  rcases p with ⟨i, _ | j⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, by simp, by simp⟩)

private theorem eq_zero_of_no_pivot (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hA : A.IsSymm) (h : ∀ p, pivotMatrix A p 0 0 = 0) : A = 0 := by
  have diag (i : Fin (n + 1)) : A i i = 0 := by
    simpa [pivotMatrix] using h (i, none)
  ext i j
  by_cases hij : i = j
  · subst j
    exact diag i
  have hj : Equiv.swap 0 i j ≠ 0 := by
    intro hh
    apply hij
    have hh' := (Equiv.swap 0 i).injective (show Equiv.swap 0 i j = Equiv.swap 0 i i by
      simpa using hh)
    exact hh'.symm
  let k := (Equiv.swap 0 i j).pred hj
  have hk : Equiv.swap 0 i k.succ = j := by
    dsimp [k]
    simp
  have he := h (i, some k)
  change A (Equiv.swap 0 i 0) (Equiv.swap 0 i 0) +
    A (Equiv.swap 0 i 0) (Equiv.swap 0 i k.succ) +
    A (Equiv.swap 0 i k.succ) (Equiv.swap 0 i 0) +
    A (Equiv.swap 0 i k.succ) (Equiv.swap 0 i k.succ) = 0 at he
  rw [Equiv.swap_apply_left, hk, diag, diag, hA.apply i j] at he
  change A i j = 0
  linarith

private theorem zero_inertia {m : ℕ} :
    sigPos (Matrix.toBilin' (0 : Matrix (Fin m) (Fin m) R)).toQuadraticMap = 0 ∧
    sigNeg (Matrix.toBilin' (0 : Matrix (Fin m) (Fin m) R)).toQuadraticMap = 0 := by
  have h : (Matrix.toBilin' (0 : Matrix (Fin m) (Fin m) R)).toQuadraticMap =
      weightedSumSquares R (fun _ : Fin m => (0 : R)) := by
    ext x
    simp
  rw [h, sigPos_weightedSumSquares, sigNeg_weightedSumSquares]
  simp

private theorem weight_inertia (a : R) :
    sigPos (weightedSumSquares R (fun _ : Fin 1 => a)) = (if 0 < a then 1 else 0) ∧
    sigNeg (weightedSumSquares R (fun _ : Fin 1 => a)) = (if a < 0 then 1 else 0) := by
  rw [sigPos_weightedSumSquares, sigNeg_weightedSumSquares, ncard_setOf _, ncard_setOf _]
  constructor <;> split <;> simp_all

private theorem pivot_counts (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hA : A.IsSymm)
    (p : Fin (n + 1) × Option (Fin n)) (ha : pivotMatrix A p 0 0 ≠ 0) :
    let a := pivotMatrix A p 0 0
    let C := residual (pivotMatrix A p)
    (sigPos A.toBilin'.toQuadraticMap =
      (if 0 < a then 1 else 0) + sigPos C.toBilin'.toQuadraticMap) ∧
    (sigNeg A.toBilin'.toQuadraticMap =
      (if a < 0 then 1 else 0) + sigNeg C.toBilin'.toQuadraticMap) := by
  let B := A.toBilin'
  have hB : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hA
  let b := Pi.basisFun R (Fin (n + 1))
  have hM : B.toMatrix (pivotBasis b p) = pivotMatrix A p := by
    rw [toMatrix_pivotBasis, LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']
  have hp : B (pivotBasis b p 0) (pivotBasis b p 0) = pivotMatrix A p 0 0 :=
    by simpa only [LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hM 0) 0
  have e := pivot_equivalent B hB (pivotBasis b p) (hp ▸ ha)
  rw [hp, hM] at e
  obtain ⟨hs, ht⟩ := inertia_prod (weightedSumSquares R (fun _ : Fin 1 => pivotMatrix A p 0 0))
    (residual (pivotMatrix A p)).toBilin'.toQuadraticMap
  obtain ⟨hs', ht'⟩ := weight_inertia (pivotMatrix A p 0 0)
  exact ⟨e.sigPos_eq.trans (hs.trans (by rw [hs'])),
    e.sigNeg_eq.trans (ht.trans (by rw [ht']))⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem residual_pivot_symm (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hA : A.IsSymm) (p : Fin (n + 1) × Option (Fin n)) :
    (residual (pivotMatrix A p)).IsSymm := by
  have h : (pivotMatrix A p).IsSymm := by
    rw [← LinearMap.BilinForm.toMatrix'_toBilin' A, ← LinearMap.BilinForm.toMatrix_basisFun,
      ← toMatrix_pivotBasis, LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm]
    exact Matrix.isSymm_toBilin'_iff_isSymm.mpr hA
  ext i j
  change residual (pivotMatrix A p) j i = residual (pivotMatrix A p) i j
  simp only [residual]
  rw [h.apply j.succ i.succ]
  ring

private abbrev TestPolynomial (k : ℕ) := MvPolynomial (Fin k) ℤ

private def evaluateMatrix {k m : ℕ} (x : Fin k → R)
    (A : Matrix (Fin m) (Fin m) (TestPolynomial k)) : Matrix (Fin m) (Fin m) R :=
  fun i j => MvPolynomial.eval₂Hom (Int.castRingHom R) x (A i j)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem evaluateMatrix_pivot {k : ℕ} (x : Fin k → R)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (TestPolynomial k))
    (p : Fin (n + 1) × Option (Fin n)) :
    evaluateMatrix x (pivotMatrix A p) = pivotMatrix (evaluateMatrix x A) p := by
  rcases p with ⟨i, _ | j⟩
  · rfl
  · ext a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
      simp [evaluateMatrix, pivotMatrix]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem evaluateMatrix_residual {k : ℕ} (x : Fin k → R)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (TestPolynomial k)) :
    evaluateMatrix x (residual A) = residual (evaluateMatrix x A) := by
  ext i j
  simp only [evaluateMatrix, residual, map_sub, map_mul, map_pow]

/-- The entries remain integer polynomials throughout. The accumulator
records the signs of the pivots removed since the root. -/
private def eliminationTree {k : ℕ} :
    (m : ℕ) → Matrix (Fin m) (Fin m) (TestPolynomial k) → ℕ × ℕ →
      SignTestTree k (ℕ × ℕ)
  | 0, _, counts => .leaf counts
  | n + 1, A, counts => (pivotCandidates n).foldr (fun p rest =>
      let M := pivotMatrix A p
      .test (M 0 0)
        (eliminationTree n (residual M) (counts.1, counts.2 + 1))
        rest
        (eliminationTree n (residual M) (counts.1 + 1, counts.2))) (.leaf counts)

private theorem eliminationTree_correct {k : ℕ} (x : Fin k → R) (m : ℕ)
    (A : Matrix (Fin m) (Fin m) (TestPolynomial k)) (counts : ℕ × ℕ)
    (hA : (evaluateMatrix x A).IsSymm) :
    SignTestTree.eval x (eliminationTree m A counts) =
      (counts.1 + sigPos (evaluateMatrix x A).toBilin'.toQuadraticMap,
        counts.2 + sigNeg (evaluateMatrix x A).toBilin'.toQuadraticMap) := by
  induction m generalizing counts with
  | zero =>
    have hz : evaluateMatrix x A = 0 := by ext i; exact i.elim0
    rw [hz, zero_inertia.1, zero_inertia.2]
    simp [eliminationTree, SignTestTree.eval, Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval]
  | succ n ih =>
    rw [eliminationTree]
    have loop (ps : List (Fin (n + 1) × Option (Fin n)))
        (hskip : ∀ p ∉ ps, pivotMatrix (evaluateMatrix x A) p 0 0 = 0) :
        SignTestTree.eval x (ps.foldr (fun p rest =>
          let M := pivotMatrix A p
          .test (M 0 0)
            (eliminationTree n (residual M) (counts.1, counts.2 + 1))
            rest
            (eliminationTree n (residual M) (counts.1 + 1, counts.2))) (.leaf counts)) =
          (counts.1 + sigPos (evaluateMatrix x A).toBilin'.toQuadraticMap,
            counts.2 + sigNeg (evaluateMatrix x A).toBilin'.toQuadraticMap) := by
      induction ps with
      | nil =>
        have hz := eq_zero_of_no_pivot _ hA (fun p => hskip p (by simp))
        rw [hz, zero_inertia.1, zero_inertia.2]
        simp [SignTestTree.eval, Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval]
      | cons p ps recurse =>
        let M := pivotMatrix A p
        let a := pivotMatrix (evaluateMatrix x A) p 0 0
        have he : MvPolynomial.eval₂ (Int.castRingHom R) x (M 0 0) = a :=
          congrFun (congrFun (evaluateMatrix_pivot x A p) 0) 0
        have hr : evaluateMatrix x (residual M) =
            residual (pivotMatrix (evaluateMatrix x A) p) := by
          rw [evaluateMatrix_residual, evaluateMatrix_pivot]
        have hs : (evaluateMatrix x (residual M)).IsSymm :=
          hr.symm ▸ residual_pivot_symm _ hA p
        simp only [List.foldr_cons, SignTestTree.eval, Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval]
        change (match SignType.sign (MvPolynomial.eval₂ (Int.castRingHom R) x (M 0 0)) with
          | .neg => SignTestTree.eval x (eliminationTree n (residual M) (counts.1, counts.2 + 1))
          | .zero => SignTestTree.eval x _
          | .pos => SignTestTree.eval x (eliminationTree n (residual M) (counts.1 + 1, counts.2))) = _
        rw [he]
        rcases lt_trichotomy a 0 with hneg | hzero | hpos
        · rw [sign_neg hneg]
          change SignTestTree.eval x _ = _
          rw [ih _ _ hs, hr]
          obtain ⟨hp, hn⟩ := pivot_counts _ hA p (ne_of_lt hneg)
          rw [hp, hn]
          change pivotMatrix (evaluateMatrix x A) p 0 0 < 0 at hneg
          simp [hneg, hneg.le, Nat.add_assoc]
        · rw [hzero, sign_zero]
          apply recurse
          intro q hq
          by_cases hqp : q = p
          · subst q
            exact hzero
          · exact hskip q (by simp [hqp, hq])
        · rw [sign_pos hpos]
          change SignTestTree.eval x _ = _
          rw [ih _ _ hs, hr]
          obtain ⟨hp, hn⟩ := pivot_counts _ hA p (ne_of_gt hpos)
          rw [hp, hn]
          change 0 < pivotMatrix (evaluateMatrix x A) p 0 0 at hpos
          simp [hpos, hpos.le, Nat.add_assoc]
    exact loop _ (fun p hp => (hp (mem_pivotCandidates p)).elim)

end Elimination

theorem inertia_sign_test :
    ∀ m : ℕ, ∃ tree : SignTestTree (m * m) (ℕ × ℕ),
      ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        (A : Matrix (Fin m) (Fin m) R), A.IsSymm →
        SignTestTree.eval (fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) tree =
          (sigPos A.toBilin'.toQuadraticMap, sigNeg A.toBilin'.toQuadraticMap) := by
  intro m
  let P : Matrix (Fin m) (Fin m) (TestPolynomial (m * m)) :=
    fun i j => MvPolynomial.X (finProdFinEquiv (i, j))
  refine ⟨eliminationTree m P (0, 0), ?_⟩
  intro R _ _ _ _ A hA
  let x : Fin (m * m) → R :=
    fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have h : evaluateMatrix x P = A := by
    ext i j
    change MvPolynomial.eval₂ (Int.castRingHom R) x (MvPolynomial.X (finProdFinEquiv (i, j))) = A i j
    rw [MvPolynomial.eval₂_X]
    exact congrArg (fun q : Fin m × Fin m => A q.1 q.2) (finProdFinEquiv.symm_apply_apply (i, j))
  simpa only [h, Nat.zero_add] using eliminationTree_correct x m P (0, 0) (h.symm ▸ hA)

end
end JointGeometry.GEO13
