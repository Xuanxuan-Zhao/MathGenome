import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SignMatrix
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RootCounts
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Basic.Sign.Basic

namespace JointGeometry.GEO13

open Polynomial QuadraticForm
open Specs.JointGeometry.GEO13_RootCounts
open JointGeometry.SignMatrix (SignVector ExponentVector signValue powerSums recover)

universe u

private theorem signValue_signCode (t : SignType) : signValue (signCode t) = (t : ℤ) := by
  cases t <;> rfl

private theorem sign_rootWeight {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : ℕ} (p : Fin s → R[X]) (e : ExponentVector s) (a : R) :
    (SignType.sign ((rootWeight p e).eval a) : ℤ) =
      ∏ j, signValue (jointSign p a j) ^ (e j : ℕ) := by
  rw [rootWeight, eval_prod]
  simp only [eval_pow, jointSign, signValue_signCode]
  have hs : SignType.sign (∏ j, (p j).eval a ^ (e j : ℕ)) =
      ∏ j, SignType.sign ((p j).eval a) ^ (e j : ℕ) :=
    (map_prod (signHom : R →*₀ SignType) _ _).trans (Finset.prod_congr rfl fun j _ => sign_pow _ _)
  rw [hs]
  exact (map_prod (SignType.castHom : SignType →*₀ ℤ) _ _).trans
    (Finset.prod_congr rfl fun j _ => SignType.coe_pow _ _)

/-- The trace signatures recover the exact multiplicity of each joint sign. -/
theorem rootSignCount_trace_recovery : traceRecoveryStatement.{u} := by
  intro R _ _ _ _ s S p hS hsf hn σ
  classical
  let m := S.roots.toFinset.val.map (jointSign p)
  have ht : rootTraceQueries S p hS = powerSums m := by
    funext e
    unfold rootTraceQueries
    rw [weightedTraceForm_signature S (rootWeight p e) hS hsf hn]
    simp only [sign_rootWeight, powerSums, SignMatrix.Specs.powerSums, m, Multiset.map_map]
    rfl
  rw [ht]
  change recover (powerSums m) σ = _
  rw [SignMatrix.recover_multiplicities]
  congr 1
  rw [Multiset.count_map]
  simp only [rootSignCount, Finset.card, Finset.filter_val, eq_comm]

section Trees

open Specs.JointGeometry.GEO13_SignTests (SignTestTree)

private def bindTree {n : ℕ} {α β : Type} (k : α → SignTestTree n β) :
    SignTestTree n α → SignTestTree n β
  | .leaf a => k a
  | .test p l z r => .test p (bindTree k l) (bindTree k z) (bindTree k r)

private theorem eval_bindTree {R : Type u} [CommRing R] [LinearOrder R]
    {n : ℕ} {α β : Type} (x : Fin n → R) (k : α → SignTestTree n β)
    (t : SignTestTree n α) : (bindTree k t).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf => rfl
  | test p l z r hl hz hr =>
    simp only [bindTree, SignTestTree.eval, Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval]
    cases SignType.sign (p.eval₂ (Int.castRingHom R) x) <;> assumption

private noncomputable def substituteTree {n m : ℕ} {α : Type}
    (f : Fin m → MvPolynomial (Fin n) ℤ) : SignTestTree m α → SignTestTree n α
  | .leaf a => .leaf a
  | .test p l z r =>
    .test (MvPolynomial.bind₁ f p) (substituteTree f l) (substituteTree f z) (substituteTree f r)

private theorem eval_substituteTree {R : Type u} [CommRing R] [LinearOrder R]
    {n m : ℕ} {α : Type} (x : Fin n → R) (f : Fin m → MvPolynomial (Fin n) ℤ)
    (t : SignTestTree m α) :
    (substituteTree f t).eval x = t.eval (fun j => (f j).eval₂ (Int.castRingHom R) x) := by
  induction t with
  | leaf => rfl
  | test p l z r hl hz hr =>
    simp only [substituteTree, SignTestTree.eval, Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval]
    rw [show (MvPolynomial.bind₁ f p).eval₂ (Int.castRingHom R) x =
        p.eval₂ (Int.castRingHom R) (fun j => (f j).eval₂ (Int.castRingHom R) x) from
      MvPolynomial.eval₂Hom_bind₁ _ _ _ _]
    cases SignType.sign (p.eval₂ (Int.castRingHom R) (fun j => (f j).eval₂ (Int.castRingHom R) x)) <;>
      assumption

private def collectTrees {n : ℕ} {ι : Type} [DecidableEq ι]
    (trees : ι → SignTestTree n ℤ) : List ι → SignTestTree n (ι → ℤ)
  | [] => .leaf (fun _ => 0)
  | i :: is => bindTree (fun a =>
      bindTree (fun f => .leaf (Function.update f i a)) (collectTrees trees is)) (trees i)

private theorem eval_collectTrees {R : Type u} [CommRing R] [LinearOrder R]
    {n : ℕ} {ι : Type} [DecidableEq ι]
    (x : Fin n → R) (trees : ι → SignTestTree n ℤ) (is : List ι)
    (i : ι) (hi : i ∈ is) :
    (collectTrees trees is).eval x i = (trees i).eval x := by
  induction is with
  | nil => simp at hi
  | cons j js ih =>
    simp only [collectTrees, eval_bindTree, SignTestTree.eval, Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval]
    by_cases h : i = j
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne h]
      exact ih ((List.mem_cons.mp hi).resolve_left h)

private theorem quadraticForm_matrix_equivalent {R : Type u} [Field R]
    {V : Type u} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (B : LinearMap.BilinForm R V) :
    (B.toMatrix b).toBilin'.toQuadraticMap.Equivalent B.toQuadraticMap := by
  refine ⟨{ toLinearEquiv := b.equivFun.symm, map_app' := ?_ }⟩
  intro v
  change B (b.equivFun.symm v) (b.equivFun.symm v) = (B.toMatrix b).toBilin' v v
  rw [Matrix.toBilin'_apply', LinearMap.BilinForm.dotProduct_toMatrix_mulVec]

private theorem weight_degree_le {R : Type u} [Field R] {s : ℕ}
    (bounds : Fin s → ℕ) (p : Fin s → R[X]) (hp : ∀ j, (p j).natDegree ≤ bounds j)
    (e : ExponentVector s) :
    (rootWeight p e).natDegree ≤ ∑ j, 2 * bounds j := by
  apply (natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  exact natDegree_pow_le.trans (Nat.mul_le_mul (by have := (e j).isLt; omega) (hp j))

private noncomputable def symbolicFactor {s : ℕ} (n : ℕ) (bounds : Fin s → ℕ) (j : Fin s) :
    Polynomial (MvPolynomial (Fin (coefficientCount n bounds)) ℤ) :=
  ∑ k : Fin (bounds j + 1), C (MvPolynomial.X (coefficientIndex n bounds (.inr ⟨j, k⟩))) * X ^ (k : ℕ)

private theorem symbolicFactor_map {R : Type u} [Field R] {s : ℕ} (n : ℕ) (bounds : Fin s → ℕ)
    (S : R[X]) (p : Fin s → R[X]) (hp : ∀ j, (p j).natDegree ≤ bounds j) (j : Fin s) :
    (symbolicFactor n bounds j).map
      (MvPolynomial.eval₂Hom (Int.castRingHom R) (rootCountCoefficients n bounds S p)) = p j := by
  simp only [symbolicFactor, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, MvPolynomial.eval₂Hom_X', rootCountCoefficients, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => C ((p j).coeff k) * X ^ k)]
  exact ((p j).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hp j))).symm

/-- A single finite coefficient sign tree returns all joint sign counts. -/
theorem rootSignCount_sign_test : rootCountTreeStatement.{u} := by
  intro s n bounds hn
  let m := ∑ j, 2 * bounds j
  obtain ⟨entries, hentries⟩ := weightedTraceForm_matrix_polynomial.{u} n m hn
  obtain ⟨inertiaTree, hinertia⟩ := inertia_sign_test.{u} n
  let N := coefficientCount n bounds
  let symbolicWeight (e : ExponentVector s) : Polynomial (MvPolynomial (Fin N) ℤ) :=
    ∏ j, symbolicFactor n bounds j ^ (e j : ℕ)
  let substitution (e : ExponentVector s) :
      Fin n ⊕ Fin (m + 1) → MvPolynomial (Fin N) ℤ :=
    Sum.elim (fun i => MvPolynomial.X (coefficientIndex n bounds (.inl i)))
      (fun k => (symbolicWeight e).coeff k)
  let testEntries (e : ExponentVector s) (k : Fin (n * n)) : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.bind₁ (substitution e)
      (entries (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  let queries (e : ExponentVector s) : SignTestTree N ℤ :=
    bindTree (fun counts : ℕ × ℕ => .leaf ((counts.1 : ℤ) - (counts.2 : ℤ)))
      (substituteTree (testEntries e) inertiaTree)
  let combined := collectTrees queries (Finset.univ : Finset (ExponentVector s)).toList
  refine ⟨bindTree (fun T => .leaf (fun σ => (recover T σ).num.toNat)) combined, ?_⟩
  intro R _ _ _ _ S p hS hsf hSn hp
  subst n
  let x := rootCountCoefficients S.natDegree bounds S p
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have hweight (e) : (symbolicWeight e).map f = rootWeight p e := by
    simp only [symbolicWeight, rootWeight, Polynomial.map_prod, Polynomial.map_pow]
    exact Finset.prod_congr rfl fun j _ => congrArg (fun q : R[X] => q ^ (e j : ℕ))
      (symbolicFactor_map _ _ S p hp j)
  have hsubst (e) : (fun i => f (substitution e i)) =
      Sum.elim (fun i : Fin S.natDegree => S.coeff i)
        (fun k : Fin (m + 1) => (rootWeight p e).coeff k) := by
    funext i
    cases i with
    | inl i =>
      simp [substitution, f, x, rootCountCoefficients]
    | inr k =>
      exact (coeff_map f (k : ℕ)).symm.trans
        (congrArg (fun q : R[X] => q.coeff k) (hweight e))
  have hqueries (e) : (queries e).eval x = rootTraceQueries S p hS e := by
    let B := weightedTraceForm S (rootWeight p e)
    let b : Module.Basis (Fin S.natDegree) R (AdjoinRoot S) := (AdjoinRoot.powerBasis' hS).basis
    let A := B.toMatrix b
    have hs : B.IsSymm := weightedTraceForm_isSymm _ _
    have hA : A.IsSymm := (B.isSymm_toMatrix_iff_isSymm b).mpr hs
    have heval (k : Fin (S.natDegree * S.natDegree)) :
        f (testEntries e k) = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
      change f (MvPolynomial.bind₁ (substitution e) _) = _
      rw [MvPolynomial.eval₂Hom_bind₁, hsubst]
      exact (hentries S (rootWeight p e) hS rfl hsf (weight_degree_le bounds p hp e)
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).symm
    have hinputs : (fun k => f (testEntries e k)) =
        fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := funext heval
    simp only [queries, eval_bindTree, eval_substituteTree, SignTestTree.eval, Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval]
    change ((inertiaTree.eval (fun k => f (testEntries e k))).1 : ℤ) -
      ((inertiaTree.eval (fun k => f (testEntries e k))).2 : ℤ) = _
    rw [hinputs, hinertia A hA]
    let : FiniteDimensional R (AdjoinRoot S) := hS.finite_adjoinRoot
    have hequiv := quadraticForm_matrix_equivalent b B
    exact (congrArg₂ (fun a b : ℕ => (a : ℤ) - (b : ℤ))
      hequiv.sigPos_eq hequiv.sigNeg_eq).trans (signature_eq_inertia B hs).symm
  have hall : combined.eval x = rootTraceQueries S p hS := by
    funext e
    exact (eval_collectTrees x queries _ e (by simp)).trans (hqueries e)
  change (bindTree _ combined).eval x = _
  rw [eval_bindTree]
  change (fun σ => (recover (combined.eval x) σ).num.toNat) = _
  rw [hall]
  funext σ
  change (SignMatrix.Specs.recover (rootTraceQueries S p hS) σ).num.toNat = _
  rw [rootSignCount_trace_recovery S p hS hsf hn σ]
  simp

end Trees

end JointGeometry.GEO13
