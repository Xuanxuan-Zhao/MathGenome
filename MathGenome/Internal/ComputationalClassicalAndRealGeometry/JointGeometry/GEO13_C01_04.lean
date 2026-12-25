import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RootCounts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SignSamples
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BranchArithmetic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C01_04
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Polynomial SignType
open QuadraticMap
open scoped BigOperators
open Specs.JointGeometry.GEO13_C01_04
open Specs.JointGeometry.GEO13_RootCounts
open Specs.JointGeometry.GEO13_SignSamples
open Specs.JointGeometry.GEO13_BranchArithmetic
open JointGeometry.SignMatrix.Specs (SignVector ExponentVector recover)

open private safe_bind safe_mono safe_result degree_safe fold_add_rep divide_rep derivative_rep
  coeff_asPolynomial fromList_rep degree_asPolynomial discard_safe filtered_product_degree
  squarefree_part_properties from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BranchArithmetic
open private pivotMatrix pivotCandidates mem_pivotCandidates residual
  eq_zero_of_no_pivot zero_inertia pivot_counts residual_pivot_symm from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Inertia
open private quadraticForm_matrix_equivalent weight_degree_le from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RootCounts

universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {k : ℕ}

private instance exprAdd : Add (Expr k) := ⟨Expr.add⟩

private def evalEntries {n : ℕ} (x : Fin k → R) (A : Matrix (Fin n) (Fin n) (Expr k)) :
    Matrix (Fin n) (Fin n) R := fun i j => (A i j).eval x

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem evalEntries_pivot {n : ℕ} (x : Fin k → R)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Expr k)) (p : Fin (n + 1) × Option (Fin n)) :
    evalEntries x (pivotMatrix A p) = pivotMatrix (evalEntries x A) p := by
  rcases p with ⟨i, _ | j⟩
  · rfl
  · ext a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem pivot_safe {n : ℕ} (x : Fin k → R)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Expr k)) (p : Fin (n + 1) × Option (Fin n))
    (hA : ∀ i j, (A i j).Safe x) : ∀ i j, (pivotMatrix A p i j).Safe x := by
  rcases p with ⟨i, _ | j⟩
  · exact fun a b => hA _ _
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
      simp only [pivotMatrix, Fin.cases_zero, Fin.cases_succ] <;>
      repeat' first | exact hA _ _ | constructor

private def residualExpressions {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Expr k)) :
    Matrix (Fin n) (Fin n) (Expr k) :=
  fun i j => (((A 0 0).mul (A 0 0)).mul (A i.succ j.succ)).sub
    (((A 0 0).mul (A 0 i.succ)).mul (A 0 j.succ))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem evalEntries_residual {n : ℕ} (x : Fin k → R)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Expr k)) :
    evalEntries x (residualExpressions A) = residual (evalEntries x A) := by
  ext i j
  simp [evalEntries, residualExpressions, residual, Expr.eval, pow_two]

/-- The integer output is the difference between the numbers of positive and
negative pivots. Residual matrices use a square scaling to preserve inertia. -/
private def signatureProgram :
    (n : ℕ) → Matrix (Fin n) (Fin n) (Expr k) → ℤ → Program k ℤ
  | 0, _, acc => .leaf acc
  | n + 1, A, acc => (pivotCandidates n).foldr (fun p rest =>
      let M := pivotMatrix A p
      let C := residualExpressions M
      .test (M 0 0) (signatureProgram n C (acc - 1)) rest (signatureProgram n C (acc + 1)))
      (.leaf acc)

private theorem signatureProgram_safe (x : Fin k → R) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Expr k)) (acc : ℤ)
    (hA : ∀ i j, (A i j).Safe x) (hs : (evalEntries x A).IsSymm) :
    (signatureProgram n A acc).Safe x (fun out =>
      out = acc + (sigPos (evalEntries x A).toBilin'.toQuadraticMap : ℤ) -
        (sigNeg (evalEntries x A).toBilin'.toQuadraticMap : ℤ)) := by
  induction n generalizing acc with
  | zero =>
    have hz : evalEntries x A = 0 := by ext i; exact i.elim0
    rw [signatureProgram, Program.Safe, hz, (zero_inertia (R := R)).1,
      (zero_inertia (R := R)).2]
    simp
  | succ n ih =>
    rw [signatureProgram]
    suffices ∀ ps : List (Fin (n + 1) × Option (Fin n)),
        (∀ p ∉ ps, pivotMatrix (evalEntries x A) p 0 0 = 0) →
        (ps.foldr (fun p rest =>
          let M := pivotMatrix A p
          let C := residualExpressions M
          Program.test (M 0 0) (signatureProgram n C (acc - 1)) rest
            (signatureProgram n C (acc + 1))) (.leaf acc)).Safe x (fun out =>
              out = acc + (sigPos (evalEntries x A).toBilin'.toQuadraticMap : ℤ) -
                (sigNeg (evalEntries x A).toBilin'.toQuadraticMap : ℤ)) by
      exact this _ (fun p hp => (hp (mem_pivotCandidates p)).elim)
    intro ps
    induction ps with
    | nil =>
      intro hskip
      have hz := eq_zero_of_no_pivot _ hs (fun p => hskip p (by simp))
      rw [List.foldr_nil, Program.Safe, hz, (zero_inertia (R := R)).1,
        (zero_inertia (R := R)).2]
      simp
    | cons p ps hps =>
      intro hskip
      let M := pivotMatrix A p
      let C := residualExpressions M
      let a := pivotMatrix (evalEntries x A) p 0 0
      have he : (M 0 0).eval x = a :=
        congrFun (congrFun (evalEntries_pivot x A p) 0) 0
      have hM := pivot_safe x A p hA
      have hC : ∀ i j, (C i j).Safe x := fun i j =>
        ⟨⟨⟨hM _ _, hM _ _⟩, hM _ _⟩, ⟨⟨hM _ _, hM _ _⟩, hM _ _⟩⟩
      have hr : evalEntries x C = residual (pivotMatrix (evalEntries x A) p) := by
        change evalEntries x (residualExpressions M) = _
        rw [evalEntries_residual, show M = pivotMatrix A p from rfl, evalEntries_pivot]
      have hCs : (evalEntries x C).IsSymm := hr.symm ▸ residual_pivot_symm _ hs p
      simp only [List.foldr_cons, Program.Safe]
      refine ⟨hM _ _, ?_⟩
      change (match sign ((M 0 0).eval x) with
        | .neg => (signatureProgram n C (acc - 1)).Safe x _
        | .zero => _
        | .pos => (signatureProgram n C (acc + 1)).Safe x _)
      rw [he]
      rcases lt_trichotomy a 0 with hn | hz | hp
      · rw [sign_neg hn]
        apply safe_mono _ (ih C (acc - 1) hC hCs)
        intro out hout
        obtain ⟨h₁, h₂⟩ := pivot_counts _ hs p (ne_of_lt hn)
        change pivotMatrix (evalEntries x A) p 0 0 < 0 at hn
        rw [hout, hr, h₁, h₂]
        simp [hn, not_lt_of_ge hn.le]
        ring
      · rw [hz, sign_zero]
        apply hps
        intro q hq
        by_cases h : q = p
        · simpa [h, a] using hz
        · exact hskip q (by simp [h, hq])
      · rw [sign_pos hp]
        apply safe_mono _ (ih C (acc + 1) hC hCs)
        intro out hout
        obtain ⟨h₁, h₂⟩ := pivot_counts _ hs p (ne_of_gt hp)
        change 0 < pivotMatrix (evalEntries x A) p 0 0 at hp
        rw [hout, hr, h₁, h₂]
        simp [hp, not_lt_of_ge hp.le]
        ring

private def shifted (a : Coefficients k) (d : ℕ) : Coefficients k :=
  fun i => if d ≤ i then a (i - d) else .int 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem shifted_rep (x : Fin k → R) {a : Coefficients k} {H : R[X]}
    (ha : a.Rep x H) (d : ℕ) : (shifted a d).Rep x (H * X ^ d) := by
  intro i
  rw [coeff_mul_X_pow']
  by_cases hi : d ≤ i
  · simpa [shifted, hi] using ha (i - d)
  · simp [shifted, hi, Expr.Safe, Expr.eval]

/-- Express the power-basis trace by summing the diagonal coefficients of
multiplication by the indicated weight. All reductions use bounded division. -/
private def traceEntries (n m : ℕ) (a w : Coefficients k) :
    Matrix (Fin n) (Fin n) (Expr k) :=
  fun i j => ((List.finRange n).map fun l =>
    (divide (shifted w (i.val + j.val + l.val)) a (m + 3 * n) n).2 l.val).foldr
      Expr.add (.int 0)

private theorem traceEntries_spec [DecidableEq R] (x : Fin k → R) (S H : R[X])
    (a w : Coefficients k) (ha : a.Rep x S) (hw : w.Rep x H) (hS : S.Monic)
    (m : ℕ) (hm : H.natDegree ≤ m) :
    let A := traceEntries S.natDegree m a w
    (∀ i j, (A i j).Safe x) ∧
    evalEntries x A = (weightedTraceForm S H).toMatrix (AdjoinRoot.powerBasis' hS).basis := by
  dsimp
  have hrem (i j l : Fin S.natDegree) :
      let d := i.val + j.val + l.val
      let r := (divide (shifted w d) a (m + 3 * S.natDegree) S.natDegree).2
      r.Rep x ((H * X ^ d) %ₘ S) := by
    dsimp
    rw [modByMonic_eq_mod _ hS]
    apply (divide_rep x _ a _ _ _ S (shifted_rep x hw _) ha ?_ (degree_eq_natDegree hS.ne_zero)).2
    apply natDegree_le_iff_degree_le.mp
    have hh : (H * X ^ (i.val + j.val + l.val)).natDegree ≤
        H.natDegree + (i.val + j.val + l.val) := by
      simpa using (natDegree_mul_le (p := H) (q := X ^ (i.val + j.val + l.val)))
    have := i.isLt
    have := j.isLt
    have := l.isLt
    omega
  have hs (i j : Fin S.natDegree) := fold_add_rep x
    ((List.finRange S.natDegree).map fun l =>
      (divide (shifted w (i.val + j.val + l.val)) a (m + 3 * S.natDegree) S.natDegree).2 l.val)
    (fun e he => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp he
      exact (hrem i j l l.val).1)
  refine ⟨fun i j => (hs i j).1, ?_⟩
  ext i j
  rw [weightedTraceForm_powerBasis_entry]
  change (traceEntries S.natDegree m a w i j).eval x = _
  refine (hs i j).2.trans ?_
  rw [List.map_map]
  have he (l : Fin S.natDegree) : ((divide (shifted w (i.val + j.val + l.val))
      a (m + 3 * S.natDegree) S.natDegree).2 l.val).eval x =
        ((H * X ^ (i.val + j.val + l.val)) %ₘ S).coeff l.val := (hrem i j l l.val).2
  refine (congrArg List.sum (List.map_congr_left (fun l _ => he l))).trans ?_
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private def allExponents : (s : ℕ) → List (ExponentVector s)
  | 0 => [Fin.elim0]
  | s + 1 => (List.finRange 3).flatMap fun i => (allExponents s).map (Fin.cons i)

private theorem mem_allExponents {s : ℕ} (e : ExponentVector s) : e ∈ allExponents s := by
  induction s with
  | zero => exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ s ih =>
    apply List.mem_flatMap.mpr
    exact ⟨e 0, by simp, List.mem_map.mpr ⟨fun i => e i.succ, ih _, Fin.cons_self_tail e⟩⟩

private def collectPrograms {ι β : Type} [DecidableEq ι] (f : ι → Program k β) (default : β) :
    List ι → Program k (ι → β)
  | [] => .leaf fun _ => default
  | i :: is => (f i).bind fun value =>
      (collectPrograms f default is).bind fun tail => .leaf (Function.update tail i value)

omit [IsStrictOrderedRing R] in
private theorem collectPrograms_safe {ι β : Type} [DecidableEq ι] (x : Fin k → R)
    (f : ι → Program k β) (default : β) (is : List ι) (values : ι → β)
    (h : ∀ i ∈ is, (f i).Safe x (· = values i)) :
    (collectPrograms f default is).Safe x (fun out => ∀ i ∈ is, out i = values i) := by
  induction is with
  | nil => simp [collectPrograms, Program.Safe]
  | cons i is ih =>
    rw [collectPrograms]
    apply safe_bind x _ _ _ _ (h i (by simp))
    intro value hv
    apply safe_bind x _ _ _ _ (ih (fun j hj => h j (by simp [hj])))
    intro tail ht j hj
    by_cases hij : j = i
    · simp [hij, hv]
    · rw [Function.update_of_ne hij]
      exact ht j ((List.mem_cons.mp hj).resolve_left hij)

private def weightCoefficients {s : ℕ} (a : Fin s → Coefficients k)
    (e : ExponentVector s) : Coefficients k :=
  productCoefficients ((List.ofFn fun j => List.replicate (e j : ℕ) (a j)).flatten)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem weightCoefficients_rep (x : Fin k → R) {s : ℕ}
    (a : Fin s → Coefficients k) (p : Fin s → R[X]) (e : ExponentVector s)
    (h : ∀ j, (a j).Rep x (p j)) : (weightCoefficients a e).Rep x (rootWeight p e) := by
  let factors := (List.ofFn fun j => List.replicate (e j : ℕ) (a j, p j)).flatten
  have hf : ∀ z ∈ factors, z.1.Rep x z.2 := by
    intro z hz
    obtain ⟨l, hl, hz⟩ := List.mem_flatten.mp hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact (List.eq_of_mem_replicate hz) ▸ h j
  have h₁ : factors.map Prod.fst = (List.ofFn fun j => List.replicate (e j : ℕ) (a j)).flatten := by
    simp [factors, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_replicate]
  have h₂ : (factors.map Prod.snd).prod = rootWeight p e := by
    simp [factors, rootWeight, List.map_flatten, List.map_ofFn, List.prod_flatten, List.prod_ofFn]
  have hh := BranchArithmetic.productCoefficients_correct x factors hf
  rwa [h₁, h₂] at hh

private def rootProgram {s : ℕ} (a : Fin s → Coefficients k) (m n : ℕ)
    (b : Coefficients k) : Program k (Finset (SignVector s)) :=
  if n = 0 then .leaf ∅
  else
    let queries (e : ExponentVector s) :=
      signatureProgram n (traceEntries n m b (weightCoefficients a e)) 0
    (collectPrograms queries 0 (allExponents s)).bind fun T =>
      .leaf (Finset.univ.filter fun σ => 0 < recover T σ)

private theorem rootProgram_safe [IsRealClosed R] [DecidableEq R] (x : Fin k → R) {s : ℕ}
    (a : Fin s → Coefficients k) (p : Fin s → R[X]) (bounds : Fin s → ℕ)
    (ha : ∀ j, (a j).Rep x (p j)) (hp : ∀ j, (p j).natDegree ≤ bounds j)
    (b : Coefficients k) (S : R[X]) (hb : b.Rep x S) (hS : S.Monic) (hs : Squarefree S) :
    (rootProgram a (∑ j, 2 * bounds j) S.natDegree b).Safe x (fun out =>
      ∀ σ, σ ∈ out ↔ ∃ t : R, S.IsRoot t ∧ jointSign p t = σ) := by
  let m := ∑ j, 2 * bounds j
  have hm (e : ExponentVector s) := weight_degree_le bounds p hp e
  unfold rootProgram
  split_ifs with hn
  · have hz : S = 1 := hS.natDegree_eq_zero.mp hn
    simp [Program.Safe, hz, IsRoot]
  · let queries (e : ExponentVector s) :=
      signatureProgram S.natDegree (traceEntries S.natDegree m b (weightCoefficients a e)) 0
    have hqueries (e : ExponentVector s) :
        (queries e).Safe x (· = rootTraceQueries S p hS e) := by
      obtain ⟨hSafe, hEval⟩ :=
        traceEntries_spec x S (rootWeight p e) b (weightCoefficients a e) hb
          (weightCoefficients_rep x a p e ha) hS m (hm e)
      let B := weightedTraceForm S (rootWeight p e)
      let basis : Module.Basis (Fin S.natDegree) R (AdjoinRoot S) :=
        (AdjoinRoot.powerBasis' hS).basis
      have hSymm : B.IsSymm := weightedTraceForm_isSymm _ _
      have hMat : (evalEntries x (traceEntries S.natDegree m b (weightCoefficients a e))).IsSymm := by
        rw [hEval]
        exact (B.isSymm_toMatrix_iff_isSymm basis).mpr hSymm
      apply safe_mono _ (signatureProgram_safe x _ _ 0 hSafe hMat)
      intro out hout
      rw [hout, hEval, Int.zero_add]
      let := hS.finite_adjoinRoot
      have hEq := quadraticForm_matrix_equivalent basis B
      change (sigPos (B.toMatrix basis).toBilin'.toQuadraticMap : ℤ) -
        (sigNeg (B.toMatrix basis).toBilin'.toQuadraticMap : ℤ) = _
      rw [hEq.sigPos_eq, hEq.sigNeg_eq]
      exact (signature_eq_inertia B hSymm).symm
    apply safe_bind x _ _ _ _ (collectPrograms_safe x queries 0 (allExponents s)
      (rootTraceQueries S p hS) (fun e _ => hqueries e))
    intro T hT
    have ht : T = rootTraceQueries S p hS := funext fun e => hT e (mem_allExponents e)
    intro σ
    rw [Finset.mem_filter, ht]
    simp only [Finset.mem_univ, true_and,
      rootSignCount_trace_recovery S p hS hs (Nat.pos_of_ne_zero hn) σ]
    simp [rootSignCount, Finset.card_pos, Finset.Nonempty, mem_roots hS.ne_zero]

private def signProgram (e : Expr k) : Program k (Fin 3) :=
  .test e (.leaf 0) (.leaf 1) (.leaf 2)

omit [IsStrictOrderedRing R] in
private theorem signProgram_safe (x : Fin k → R) (e : Expr k) (h : e.Safe x) :
    (signProgram e).Safe x (· = signCode (sign (e.eval x))) := by
  refine ⟨h, ?_⟩
  cases sign (e.eval x) <;> rfl

private def endsProgram (a : Coefficients k) (D : ℕ) : Program k (Fin 3 × Fin 3) :=
  (degreeProgram a D).bind fun
    | none => .leaf (1, 1)
    | some d =>
      (signProgram (a d)).bind fun pos =>
        (signProgram ((Expr.int ((-1 : ℤ) ^ d)).mul (a d))).bind fun neg =>
          .leaf (pos, neg)

omit [IsStrictOrderedRing R] in
private theorem endsProgram_safe (x : Fin k → R) (a : Coefficients k) (p : R[X]) (D : ℕ)
    (ha : a.Rep x p) (hd : p.natDegree ≤ D) :
    (endsProgram a D).Safe x
      (· = (signCode (positiveEndSign p), signCode (negativeEndSign p))) := by
  unfold endsProgram
  apply safe_bind x _ _ _ _ (degree_safe x a D p ha (natDegree_le_iff_degree_le.mp hd))
  intro d he
  cases d with
  | bot =>
    have hp : p = 0 := degree_eq_bot.mp he.symm
    simp [hp, Program.Safe, positiveEndSign, negativeEndSign, signCode]
  | coe d =>
    have hn := natDegree_eq_of_degree_eq_some he.symm
    have hc : (a d).eval x = p.leadingCoeff := by rw [(ha d).2, leadingCoeff, hn]
    apply safe_bind x _ _ _ _ (signProgram_safe x (a d) (ha d).1)
    intro pos hpos
    apply safe_bind x _ _ _ _ (signProgram_safe x
      ((Expr.int ((-1 : ℤ) ^ d)).mul (a d)) ⟨trivial, (ha d).1⟩)
    intro neg hneg
    simp [Program.Safe, hpos, hneg, positiveEndSign, negativeEndSign, Expr.eval, hc, hn]

private def coefficientBlock (bounds : List ℕ) (j : Fin bounds.length) :
    List (Expr (signInputCount bounds)) :=
  List.ofFn fun i : Fin (bounds.get j + 1) => .input (coefficientIndex 0 bounds.get (.inr ⟨j, i⟩))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem coefficientBlock_spec (bounds : List ℕ) (p : Fin bounds.length → R[X])
    (hp : ∀ j, (p j).natDegree ≤ bounds.get j) (j : Fin bounds.length) :
    let x := rootCountCoefficients 0 bounds.get 0 p
    (∀ e ∈ coefficientBlock bounds j, e.Safe x) ∧
      asPolynomial x (coefficientBlock bounds j) = p j := by
  dsimp
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    trivial
  · ext i
    rw [coeff_asPolynomial]
    by_cases hi : i < bounds.get j + 1
    · have hget : (coefficientBlock bounds j)[i]? =
          some (.input (coefficientIndex 0 bounds.get (.inr ⟨j, ⟨i, hi⟩⟩))) := by
        simp only [coefficientBlock, List.getElem?_ofFn, dite_eq_left hi]
      simp [fromList, hget, Expr.eval, rootCountCoefficients]
    · have hget : (coefficientBlock bounds j)[i]? = none :=
        List.getElem?_eq_none (by simpa [coefficientBlock] using Nat.le_of_not_gt hi)
      simp [fromList, hget, Expr.eval, coeff_eq_zero_of_natDegree_lt
        (show (p j).natDegree < i by have := hp j; omega)]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem product_filter_ne_zero [DecidableEq R] (l : List R[X]) :
    (l.filter (· ≠ 0)).prod = (l.map fun q => if q = 0 then 1 else q).prod := by
  induction l with
  | nil => rfl
  | cons q l ih => by_cases h : q = 0 <;> simp [h] <;> simpa using ih

/-- The normalized gcd quotient agrees with the monic radical. To identify
these polynomials, compare their simple roots after passing to an algebraic closure. -/
private theorem squarefreePart_eq_sample [DecidableEq R] {s : ℕ} (p : Fin s → R[X]) :
    monicSquarefreePart (nonzeroProduct p) = samplePolynomial p := by
  let f := algebraMap R (AlgebraicClosure R)
  let : DecidableEq (AlgebraicClosure R) := Classical.decEq _
  let g := nonzeroProduct p
  let S := samplePolynomial p
  obtain ⟨hg, hS, hsS, hdvd, m, hpow⟩ := samplePolynomial_spec p
  have hmap : (monicSquarefreePart g).map f = monicSquarefreePart (g.map f) := by
    simp only [monicSquarefreePart, Polynomial.map_mul, map_C, map_inv₀,
      ← leadingCoeff_map_of_injective (RingHom.injective f),
      Polynomial.map_div, derivative_map, gcd_map]
  let A := monicSquarefreePart (g.map f)
  let B := S.map f
  obtain ⟨ha, hsa, hr⟩ := squarefree_part_properties (g.map f) (map_ne_zero hg)
  have hb : B.Monic := hS.map f
  have hsep : B.Separable := ((PerfectField.separable_iff_squarefree).mpr hsS).map
  have hroots : A.roots = B.roots := by
    apply (nodup_roots (PerfectField.separable_iff_squarefree.mpr hsa)).ext (nodup_roots hsep) |>.mpr
    intro t
    rw [mem_roots ha.ne_zero, mem_roots hb.ne_zero, hr t]
    constructor
    · intro ht
      have hz := eval_eq_zero_of_dvd_of_eval_eq_zero
        (by simpa only [Polynomial.map_pow] using Polynomial.map_dvd f hpow) ht
      exact eq_zero_of_pow_eq_zero (by simpa only [eval_pow] using hz)
    · exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd f hdvd)
  apply Polynomial.map_injective f (RingHom.injective f)
  rw [hmap]
  change A = B
  rw [(IsAlgClosed.splits A).eq_prod_roots_of_monic ha,
    (IsAlgClosed.splits B).eq_prod_roots_of_monic hb, hroots]

private def sampleProgram (bounds : List ℕ) :
    Program (signInputCount bounds) (List (Expr (signInputCount bounds))) :=
  let D := ∑ j : Fin bounds.length, bounds.get j
  (nonzeroProductProgram D (List.ofFn (coefficientBlock bounds))).bind fun fs =>
    squarefreeProgram (productCoefficients fs) D

private theorem sampleProgram_safe [DecidableEq R] (bounds : List ℕ)
    (p : Fin bounds.length → R[X]) (hp : ∀ j, (p j).natDegree ≤ bounds.get j) :
    let x := rootCountCoefficients 0 bounds.get 0 p
    (sampleProgram bounds).Safe x (fun out =>
      (∀ e ∈ out, e.Safe x) ∧ asPolynomial x out = samplePolynomial p) := by
  classical
  let x := rootCountCoefficients 0 bounds.get 0 p
  let D := ∑ j : Fin bounds.length, bounds.get j
  let ls := List.ofFn (coefficientBlock bounds)
  have hl : ls.map (asPolynomial x) = List.ofFn p := by
    simp only [ls, List.map_ofFn, Function.comp_def]
    congr 1
    funext j
    exact (coefficientBlock_spec bounds p hp j).2
  have hlD : (ls.map fun a => a.length - 1).sum = D := by
    simp [ls, List.map_ofFn, Function.comp_def, coefficientBlock, D,]
  have hlsSafe : ∀ a ∈ ls, ∀ e ∈ a, e.Safe x := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (coefficientBlock_spec bounds p hp j).1
  have hlsD : ∀ a ∈ ls, (asPolynomial x a).degree ≤ D := by
    intro a ha
    have hh : a.length - 1 ≤ D := hlD ▸ List.le_sum_of_mem (List.mem_map_of_mem ha)
    exact (degree_asPolynomial x a).trans (WithBot.coe_le_coe.mpr hh)
  let prod := ((ls.map (asPolynomial x)).filter (· ≠ 0)).prod
  have hprod : prod = nonzeroProduct p := by
    change ((ls.map (asPolynomial x)).filter (· ≠ 0)).prod = _
    rw [hl, product_filter_ne_zero, List.map_ofFn, List.prod_ofFn]
    simp [nonzeroProduct, Finset.prod_filter]
  obtain ⟨hne, hD⟩ := filtered_product_degree x ls
  change prod ≠ 0 at hne
  have hpD : prod.degree ≤ D := natDegree_le_iff_degree_le.mp (hlD ▸ hD)
  unfold sampleProgram
  apply safe_bind x _ _ _ _ (discard_safe x D ls hlsSafe hlsD)
  intro fs hf
  let chosen := ls.filter (asPolynomial x · ≠ 0)
  change fs = chosen.map fromList at hf
  subst fs
  let pairs := chosen.map fun a => (fromList a, asPolynomial x a)
  have hpair : ∀ z ∈ pairs, z.1.Rep x z.2 := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact fromList_rep x a (hlsSafe a (List.mem_of_mem_filter ha))
  have hrep := BranchArithmetic.productCoefficients_correct x pairs hpair
  have hfst : pairs.map Prod.fst = chosen.map fromList := by simp [pairs, List.map_map]
  have hsnd : (pairs.map Prod.snd).prod = prod := by
    simp only [pairs, List.map_map, List.filter_map, chosen, prod]
    rfl
  rw [hfst, hsnd] at hrep
  apply safe_mono _ (BranchArithmetic.squarefreeProgram_correct x _ D prod hrep hpD).1
  rintro out ⟨hout, _, hresult⟩
  exact ⟨hout, (hresult hne).1.trans (hprod ▸ squarefreePart_eq_sample p)⟩

private def listRootProgram {s : ℕ} (a : Fin s → Coefficients k) (m : ℕ)
    (l : List (Expr k)) : Program k (Finset (SignVector s)) :=
  (degreeProgram (fromList l) (l.length - 1)).bind fun d =>
    rootProgram a m (d.getD 0) (fromList l)

private theorem listRootProgram_safe [IsRealClosed R] [DecidableEq R] (x : Fin k → R)
    {s : ℕ} (a : Fin s → Coefficients k) (p : Fin s → R[X]) (bounds : Fin s → ℕ)
    (ha : ∀ j, (a j).Rep x (p j)) (hp : ∀ j, (p j).natDegree ≤ bounds j)
    (l : List (Expr k)) (hl : ∀ e ∈ l, e.Safe x)
    (hS : (asPolynomial x l).Monic) (hs : Squarefree (asPolynomial x l)) :
    (listRootProgram a (∑ j, 2 * bounds j) l).Safe x (fun out =>
      ∀ σ, σ ∈ out ↔ ∃ t : R, (asPolynomial x l).IsRoot t ∧ jointSign p t = σ) := by
  unfold listRootProgram
  have hr := fromList_rep x l hl
  apply safe_bind x _ _ _ _ (degree_safe x _ _ _ hr (degree_asPolynomial x l))
  intro d hd
  have he : d = some (asPolynomial x l).natDegree :=
    hd.trans (degree_eq_natDegree hS.ne_zero)
  rw [he]
  exact rootProgram_safe x a p bounds ha hp _ _ hr hS hs

private def derivativeRootProgram {s : ℕ} (a : Fin s → Coefficients k) (m : ℕ)
    (l : List (Expr k)) : Program k (Finset (SignVector s)) :=
  (squarefreeProgram (derivativeCoefficients (fromList l)) (l.length - 1)).bind fun ds =>
    if ds.isEmpty then .leaf ∅ else listRootProgram a m ds

private theorem derivativeRootProgram_safe [IsRealClosed R] [DecidableEq R] (x : Fin k → R)
    {s : ℕ} (a : Fin s → Coefficients k) (p : Fin s → R[X]) (bounds : Fin s → ℕ)
    (ha : ∀ j, (a j).Rep x (p j)) (hp : ∀ j, (p j).natDegree ≤ bounds j)
    (l : List (Expr k)) (hl : ∀ e ∈ l, e.Safe x) :
    (derivativeRootProgram a (∑ j, 2 * bounds j) l).Safe x (fun out =>
      ∀ σ, σ ∈ out ↔ 0 < (asPolynomial x l).derivative.natDegree ∧
        ∃ t : R, (asPolynomial x l).derivative.IsRoot t ∧ jointSign p t = σ) := by
  let d := (asPolynomial x l).derivative
  unfold derivativeRootProgram
  apply safe_bind x _ _ _ _ (BranchArithmetic.squarefreeProgram_correct x _ _ d
    (derivative_rep x (fromList_rep x l hl)) (degree_derivative_le.trans (degree_asPolynomial x l))).1
  rintro ds ⟨hds, hz, hn⟩
  by_cases h : d = 0
  · rw [hz h]
    change (asPolynomial x l).derivative = 0 at h
    simp [Program.Safe, h]
  · obtain ⟨_, hm, hs, hr⟩ := hn h
    have hds0 : ds.isEmpty = false := by
      cases ds with
      | nil => simp [asPolynomial] at hm
      | cons => rfl
    simp only [hds0, Bool.false_eq_true, ite_false]
    apply safe_mono _ (listRootProgram_safe x a p bounds ha hp ds hds hm hs)
    intro out hout σ
    rw [hout σ]
    simp only [hr]
    constructor
    · rintro ⟨t, ht, hsign⟩
      refine ⟨?_, t, ht, hsign⟩
      change 0 < d.natDegree
      by_contra! hd
      have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
      have h0 := ht
      change d.eval t = 0 at h0
      rw [hc, eval_C] at h0
      exact h (by rw [hc, h0, map_zero])
    · exact And.right

private def signProgramForBounds (bounds : List ℕ) :
    Program (signInputCount bounds) (Finset (SignVector bounds.length)) :=
  let a := fun j => fromList (coefficientBlock bounds j)
  let m := ∑ j, 2 * bounds.get j
  (sampleProgram bounds).bind fun l =>
    (listRootProgram a m l).bind fun roots =>
      (derivativeRootProgram a m l).bind fun critical =>
        (collectPrograms (fun j => endsProgram (a j) (bounds.get j)) (1, 1)
          (List.finRange bounds.length)).bind fun ends =>
            .leaf (insert (fun j => (ends j).1) (insert (fun j => (ends j).2) (roots ∪ critical)))

/-- A terminating generator of integer-coefficient polynomial sign tests
from univariate degree bounds. The selected leaf gives exactly the realized signs. -/
def finiteSignTestSyntax : SignTreeGenerator :=
  fun bounds => (signProgramForBounds bounds).compileSyntax

private def decodeSign (i : Fin 3) : SignType :=
  if i = 0 then .neg else if i = 1 then .zero else .pos

private theorem signCode_decodeSign : ∀ i, signCode (decodeSign i) = i := by decide

private theorem signCode_injective : Function.Injective signCode := by
  intro a b hab
  cases a <;> cases b <;> first | rfl | contradiction

private theorem encode_eq_iff {s : ℕ} (v : Fin s → SignType) (σ : SignVector s) :
    (fun j => signCode (v j)) = σ ↔ ∀ j, v j = decodeSign (σ j) := by
  constructor
  · intro h j
    apply signCode_injective
    exact (congrFun h j).trans (signCode_decodeSign _).symm
  · intro h
    exact funext fun j => (congrArg signCode (h j)).trans (signCode_decodeSign _)

private theorem samples_union_correct [IsRealClosed R] {s : ℕ}
    (p : Fin s → R[X]) (roots critical : Finset (SignVector s))
    (hroots : ∀ σ, σ ∈ roots ↔ ∃ t : R, (samplePolynomial p).IsRoot t ∧ jointSign p t = σ)
    (hcritical : ∀ σ, σ ∈ critical ↔ 0 < (samplePolynomial p).derivative.natDegree ∧
      ∃ t : R, (samplePolynomial p).derivative.IsRoot t ∧ jointSign p t = σ)
    (σ : SignVector s) :
    σ ∈ insert (fun j => signCode (positiveEndSign (p j)))
        (insert (fun j => signCode (negativeEndSign (p j))) (roots ∪ critical)) ↔
      ∃ t : R, jointSign p t = σ := by
  have hj (t : R) : jointSign p t = σ ↔ ∀ j, sign ((p j).eval t) = decodeSign (σ j) :=
    encode_eq_iff (fun j => sign ((p j).eval t)) σ
  simp only [Finset.mem_insert, Finset.mem_union, eq_comm (a := σ), hroots, hcritical,
    hj, encode_eq_iff]
  rw [sign_samples p (fun j => decodeSign (σ j))]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem finiteSignTestSyntax_correct : signTreeGeneratorCorrect.{u} finiteSignTestSyntax := by
  intro bounds R _ _ _ _ p hp
  let : DecidableEq R := Classical.decEq _
  let x := rootCountCoefficients 0 bounds.get 0 p
  let a := fun j => fromList (coefficientBlock bounds j)
  have ha (j) : (a j).Rep x (p j) := by
    obtain ⟨hs, he⟩ := coefficientBlock_spec bounds p hp j
    exact he ▸ fromList_rep x (coefficientBlock bounds j) hs
  let prog := signProgramForBounds bounds
  let Q (out : Finset (SignVector bounds.length)) :=
    ∀ σ, σ ∈ out ↔ ∃ t : R, jointSign p t = σ
  have hs : prog.Safe x Q := by
    unfold prog signProgramForBounds
    apply safe_bind x _ _ _ _ (sampleProgram_safe bounds p hp)
    rintro l ⟨hl, he⟩
    change asPolynomial x l = samplePolynomial p at he
    obtain ⟨_, hm, hf, _, _⟩ := samplePolynomial_spec p
    apply safe_bind x _ _ _ _ (listRootProgram_safe x a p bounds.get ha hp l hl (he ▸ hm) (he ▸ hf))
    intro roots hroots
    apply safe_bind x _ _ _ _ (derivativeRootProgram_safe x a p bounds.get ha hp l hl)
    intro critical hcritical
    apply safe_bind x _ _ _ _ (collectPrograms_safe x _ (1, 1) _
      (fun j => (signCode (positiveEndSign (p j)), signCode (negativeEndSign (p j))))
      (fun j _ => endsProgram_safe x (a j) (p j) (bounds.get j) (ha j) (hp j)))
    intro ends hends
    have hend (j) := hends j (List.mem_finRange _)
    intro σ
    have hpos : (fun j => (ends j).1) = fun j => signCode (positiveEndSign (p j)) :=
      funext fun j => congrArg Prod.fst (hend j)
    have hneg : (fun j => (ends j).2) = fun j => signCode (negativeEndSign (p j)) :=
      funext fun j => congrArg Prod.snd (hend j)
    rw [hpos, hneg]
    apply samples_union_correct p roots critical
    · intro τ
      simpa only [he] using hroots τ
    · intro τ
      simpa only [he] using hcritical τ
  have hc := BranchArithmetic.compile_correct x prog (safe_mono prog hs (fun _ _ => trivial))
  change Q (prog.compile.eval x)
  rw [hc]
  exact safe_result prog hs

theorem finiteSignTests : finiteSignTestsStatement.{u} :=
  ⟨finiteSignTestSyntax, finiteSignTestSyntax_correct⟩

end JointGeometry.GEO13
