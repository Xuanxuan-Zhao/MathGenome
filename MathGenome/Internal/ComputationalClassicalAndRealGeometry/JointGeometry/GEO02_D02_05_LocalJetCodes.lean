import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_LocalJetCodes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Jets
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open AlgebraicGeometry
open scoped AlgebraicGeometry

namespace JointGeometry.GEO02_D02_05_LocalJetCodes

open Specs.JointGeometry.PlaneCurve
open Specs.JointGeometry.PlaneCurveRiemannRoch
open Specs.JointGeometry.PlaneCurveLines
open Specs.JointGeometry.PlaneCurveCharts (Indices equation)
open Specs.JointGeometry.PlaneCurveJets (formEvaluation)
open Specs.JointGeometry.GEO02_D02_05_LocalJetCodes

attribute [local instance] MvPolynomial.gradedAlgebra

def rationalChart (w : Fin 3 → ℚ) : Fin 3 :=
  if w 0 ≠ 0 then 0 else if w 1 ≠ 0 then 1 else 2

private theorem rationalChart_nonzero (w : Fin 3 → ℚ) (hw : w ≠ 0) :
    w (rationalChart w) ≠ 0 := by
  unfold rationalChart
  split
  · assumption
  · split
    · assumption
    · intro hz
      apply hw
      funext j
      fin_cases j <;> simp_all

def supportChart : SupportChart
  | .inl (L, none) => L.order 1
  | .inl (L, some _) => L.order 0
  | .inr w => rationalChart w

noncomputable def supportVector : SupportVector
  | .inl (L, p) => pointCoordinates L p
  | .inr w => fun j => (w (rationalChart w))⁻¹ * w j

theorem support_presentation : SupportPresentation supportChart supportVector := by
  intro C a P ha
  rcases a with ⟨L,p⟩ | w
  · obtain ⟨hir, hp⟩ := ha
    refine ⟨?_, hp⟩
    cases p <;> simp [supportChart, supportVector, pointCoordinates, Line.param,
      L.order.injective.eq_iff] <;> rfl
  · obtain ⟨v, rfl, hP⟩ := ha
    have hn := rationalChart_nonzero v.coordinates v.nonzero
    refine ⟨inv_mul_cancel₀ hn, ?_⟩
    · intro d f hf
      change _ ↔ MvPolynomial.aeval
        (fun j => (v.coordinates (rationalChart v.coordinates))⁻¹ * v.coordinates j) f = 0
      rw [hP d f hf, MvPolynomial.aeval_eq_eval]
      have heq : (fun j => (v.coordinates (rationalChart v.coordinates))⁻¹ * v.coordinates j) =
          (v.coordinates (rationalChart v.coordinates))⁻¹ • v.coordinates := rfl
      rw [heq, SchemeFoundations.ClassicalProjectiveSets.eval_smul hf, mul_eq_zero,
        or_iff_right (pow_ne_zero _ (inv_ne_zero hn))]

open private cancelLeading cancelLeading_eq cancelLeading_degree from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines

private def zeroPolynomial : Polynomial ℚ := Polynomial.ofFn 0 Fin.elim0

private theorem zeroPolynomial_eq : zeroPolynomial = 0 := by
  simp [zeroPolynomial, Polynomial.ofFn_eq_sum_monomial]

private def remainderLoop (g : Polynomial ℚ) : ℕ → Polynomial ℚ → Polynomial ℚ
  | 0, _ => zeroPolynomial
  | fuel + 1, p =>
    if p = zeroPolynomial then zeroPolynomial
    else if p.natDegree < g.natDegree then p
    else remainderLoop g fuel (cancelLeading p g)

def residueRemainder (g p : Polynomial ℚ) : Polynomial ℚ :=
  remainderLoop g (p.natDegree + 1) p

private theorem remainderLoop_correct (g : Polynomial ℚ) (hg : g.Monic) (fuel : ℕ)
    (p : Polynomial ℚ) (hp : p = 0 ∨ p.natDegree < fuel) :
    remainderLoop g fuel p = p %ₘ g := by
  induction fuel generalizing p with
  | zero =>
    have he : p = 0 := hp.resolve_right (Nat.not_lt_zero _)
    simp [remainderLoop, zeroPolynomial_eq, he]
  | succ fuel ih =>
    simp only [remainderLoop, zeroPolynomial_eq]
    split_ifs with hz hd
    · simp [hz]
    · apply ((Polynomial.modByMonic_eq_self_iff hg).mpr _).symm
      rw [Polynomial.degree_eq_natDegree hz, Polynomial.degree_eq_natDegree hg.ne_zero]
      exact_mod_cast hd
    · have hdeg := hp.resolve_left hz
      rw [ih _ (by
        rcases cancelLeading_degree p g hz hg (le_of_not_gt hd) with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))]
      apply Polynomial.modByMonic_eq_of_dvd_sub hg
      rw [cancelLeading_eq]
      have he : p - Polynomial.monomial (p.natDegree - g.natDegree) p.leadingCoeff * g - p =
          -(Polynomial.monomial (p.natDegree - g.natDegree) p.leadingCoeff * g) := by ring
      rw [he, dvd_neg]
      exact dvd_mul_left _ _

theorem flatten_jet_correct : FlattenJetCorrect := by
  intro K _ _ r b N
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro p hp
  change AdjoinRoot (Polynomial.X ^ N : Polynomial K) at p
  change p = (0 : AdjoinRoot (Polynomial.X ^ N : Polynomial K))
  apply (AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow N)).injective
  rw [map_zero]
  let h := Polynomial.monic_X_pow (R := K) N
  let g := AdjoinRoot.modByMonicHom h p
  change g = 0
  have hcoeff (i : Fin N) : g.coeff i = 0 := by
    apply b.repr.injective
    ext j
    have he := congrFun (LinearMap.mem_ker.mp hp) (i,j)
    change b.coord j (g.coeff i) = 0 at he
    simpa [Module.Basis.coord_apply] using he
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i < N
  · exact hcoeff ⟨i, hi⟩
  · have hdeg : g.degree < N := by
      obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective p
      dsimp only [g]
      rw [← hp, AdjoinRoot.modByMonicHom_mk]
      simpa using Polynomial.degree_modByMonic_lt p h
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact hdeg.trans_le (by exact_mod_cast Nat.le_of_not_gt hi)
section ResidueInverse

open Polynomial Matrix

def multiplicationMatrix (rem mul : Polynomial ℚ → Polynomial ℚ → Polynomial ℚ)
    (g p : Polynomial ℚ) : Matrix (Fin g.natDegree) (Fin g.natDegree) ℚ :=
  fun i j => (rem g (mul p (Polynomial.ofFn (j.val + 1)
    (fun k => if k.val = j.val then 1 else 0)))).coeff i

def inverseCoefficients (rem mul : Polynomial ℚ → Polynomial ℚ → Polynomial ℚ)
    (g p : Polynomial ℚ) : Polynomial ℚ :=
  if rem g p = Polynomial.ofFn 0 Fin.elim0 then Polynomial.ofFn 0 Fin.elim0 else
    let A := multiplicationMatrix rem mul g p
    let b : Fin g.natDegree → ℚ := fun i =>
      (rem g (Polynomial.ofFn 1 (fun _ => 1))).coeff i
    Polynomial.ofFn g.natDegree (fun i => (A.cramer b i) / A.det)

private theorem code_X_pow (j : ℕ) :
    Polynomial.ofFn (j + 1) (fun i : Fin (j+1) => if i.val = j then (1:ℚ) else 0) =
      Polynomial.X ^ j := by
  rw [← Polynomial.monomial_one_right_eq_X_pow]
  ext i
  by_cases hi : i < j + 1
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hi, Polynomial.coeff_monomial]
    simp [eq_comm]
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi),
      Polynomial.coeff_monomial, ite_eq_right (by omega)]

theorem inverseCoefficients_correct (rem mul : Polynomial ℚ → Polynomial ℚ → Polynomial ℚ)
    (g : Polynomial ℚ) [Fact (Irreducible g)] (hg : g.Monic)
    (hrem : ∀ p, rem g p = p %ₘ g) (hmul : ∀ p q, mul p q = p * q)
    (p : Polynomial ℚ) :
    AdjoinRoot.mk g (inverseCoefficients rem mul g p) = (AdjoinRoot.mk g p)⁻¹ := by
  let b : Module.Basis (Fin g.natDegree) ℚ (AdjoinRoot g) := AdjoinRoot.powerBasisAux' hg
  let A := multiplicationMatrix rem mul g p
  let y : Fin g.natDegree → ℚ := fun i => (rem g (Polynomial.ofFn 1 (fun _ => 1))).coeff i
  let a := AdjoinRoot.mk g p
  have hrepr (q : Polynomial ℚ) (i : Fin g.natDegree) :
      b.repr (AdjoinRoot.mk g q) i = (rem g q).coeff i := by
    rw [hrem, ← AdjoinRoot.modByMonicHom_mk hg]
    exact AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ i
  have hbpow (j : Fin g.natDegree) : b j = AdjoinRoot.root g ^ j.val :=
    (AdjoinRoot.powerBasis' hg).basis_eq_pow (show Fin (AdjoinRoot.powerBasis' hg).dim from j)
  have hA : A = Algebra.leftMulMatrix b a := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    rw [hbpow, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, hrepr]
    simp [A, multiplicationMatrix, hmul, code_X_pow]
  have hy : y = ⇑(b.repr 1) := by
    funext i
    have hone : (Polynomial.ofFn 1 (fun _ => (1 : ℚ))) = 1 := by
      simpa using code_X_pow 0
    rw [← (AdjoinRoot.mk g).map_one, hrepr]
    exact congrArg (fun q => (rem g q).coeff i) hone
  have hz0 : Polynomial.ofFn 0 (Fin.elim0 : Fin 0 → ℚ) = 0 := by
    simp [Polynomial.ofFn_eq_sum_monomial]
  rw [inverseCoefficients, hz0]
  by_cases hz : rem g p = 0
  · have hzero : a = 0 := AdjoinRoot.mk_eq_zero.mpr
      ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp ((hrem p).symm.trans hz))
    change (AdjoinRoot.mk g) (if rem g p = 0 then 0 else _) = a⁻¹
    simp [hz, hzero]
  · have ha : a ≠ 0 := by
      intro h
      apply hz
      rw [hrem, Polynomial.modByMonic_eq_zero_iff_dvd hg, ← AdjoinRoot.mk_eq_zero]
      exact h
    have hdet : A.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
        (hA ▸ (isUnit_iff_ne_zero.mpr ha).map (Algebra.leftMulMatrix b)))
    let c : Fin g.natDegree → ℚ := fun i => (A.cramer y i) / A.det
    have hc : A.mulVec c = y := by
      have he : c = A.det⁻¹ • A.cramer y := by
        funext i
        simp [c, div_eq_mul_inv, mul_comm]
      rw [he, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hbasis : AdjoinRoot.mk g (Polynomial.ofFn g.natDegree c) = b.equivFun.symm c := by
      rw [Polynomial.ofFn_eq_sum_monomial, map_sum, Module.Basis.equivFun_symm_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, hbpow]
      rw [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    have hvec : ⇑(b.repr (b.equivFun.symm c)) = c := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hmulone : a * b.equivFun.symm c = 1 := by
      apply b.repr.injective
      exact DFunLike.coe_injective (by
        rw [← Algebra.leftMulMatrix_mulVec_repr b, hvec, ← hA, hc, hy])
    rw [ite_eq_right hz]
    change AdjoinRoot.mk g (Polynomial.ofFn g.natDegree c) = a⁻¹
    rw [hbasis]
    exact (inv_eq_of_mul_eq_one_right hmulone).symm

end ResidueInverse
open Specs.JointGeometry.PlaneCurveJets (Expression)
open private expression_derivative_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Jets

namespace ResidueJets

private def sum {R : Type} (A : ResidueOperations R) (f : ℕ → R) : ℕ → R
  | 0 => A.constant 0
  | n + 1 => A.add (sum A f n) (f n)

private theorem value_sum {R K : Type} [Field K] [Algebra ℚ K]
    {A : ResidueOperations R} {value : R → K} (h : A.Realizes value) (f : ℕ → R) (n : ℕ) :
    value (sum A f n) = ∑ i ∈ Finset.range n, value (f i) := by
  induction n with
  | zero => simp [sum, h.constant]
  | succ n ih => simp only [sum, h.add, ih, Finset.sum_range_succ]

private def coefficient {R σ : Type} (A : ResidueOperations R) (y : σ → ℕ → R) :
    Expression ℚ σ → ℕ → R
  | .scalar q, n => if n = 0 then A.constant q else A.constant 0
  | .var j, n => y j n
  | .add f g, n => A.add (coefficient A y f n) (coefficient A y g n)
  | .mul f g, n => sum A (fun i => A.mul (coefficient A y f i) (coefficient A y g (n - i))) (n + 1)

private theorem coefficient_correct {R K σ : Type} [Field K] [Algebra ℚ K]
    {A : ResidueOperations R} {value : R → K} (h : A.Realizes value)
    (y : σ → ℕ → R) (f : Expression ℚ σ) (n : ℕ) :
    value (coefficient A y f n) = f.coefficient (fun j i => value (y j i)) n := by
  induction f generalizing n with
  | scalar q => by_cases hn : n = 0 <;> simp [coefficient, Expression.coefficient, hn, h.constant]
  | var j => rfl
  | add f g hf hg => simp only [coefficient, Expression.coefficient, h.add, hf, hg]
  | mul f g hf hg =>
    simp only [coefficient, Expression.coefficient, value_sum h, h.mul, hf, hg]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij : ℕ × ℕ => f.coefficient (fun j i => value (y j i)) ij.1 *
        g.coefficient (fun j i => value (y j i)) ij.2) n).symm

private def chart {R σ : Type} [DecidableEq σ] (A : ResidueOperations R)
    (x : σ → R) (v : σ) (s : ℕ → R) (j : σ) (n : ℕ) : R :=
  if j = v then s n else
    if n = 0 then x j else if n = 1 then A.constant 1 else A.constant 0

private theorem chart_correct {R K σ : Type} [Field K] [Algebra ℚ K] [DecidableEq σ]
    {A : ResidueOperations R} {value : R → K} (h : A.Realizes value)
    (x : σ → R) (v : σ) (s : ℕ → R) :
    (fun j n => value (chart A x v s j n)) =
      Expression.chartCoefficients (value ∘ x) v (value ∘ s) := by
  funext j n
  by_cases hj : j = v <;> by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;>
    simp [chart, Expression.chartCoefficients, hj, h0, h1, h.constant]

private def derivative {R σ : Type} [DecidableEq σ] (A : ResidueOperations R)
    (F : Expression ℚ σ) (x : σ → R) (v : σ) : R :=
  coefficient A (fun j n => if n = 0 then x j else A.constant 0) (F.differentiate v) 0

private theorem derivative_correct {R K σ : Type} [Field K] [Algebra ℚ K] [DecidableEq σ]
    {A : ResidueOperations R} {value : R → K} (h : A.Realizes value)
    (F : Expression ℚ σ) (x : σ → R) (v : σ) :
    value (derivative A F x v) =
      Expression.coefficient (fun j n => if n = 0 then (value ∘ x) j else 0)
        (F.differentiate v) 0 := by
  rw [derivative, coefficient_correct h]
  congr 1
  funext j n
  by_cases hn : n = 0 <;> simp [hn, h.constant]

private def coefficients {R σ : Type} [DecidableEq σ] (A : ResidueOperations R)
    (F : Expression ℚ σ) (x : σ → R) (v : σ) : ℕ → ℕ → R
  | 0 => fun _ => A.constant 0
  | 1 => fun j => if j = 0 then x v else A.constant 0
  | n + 2 =>
    let prev := coefficients A F x v (n + 1)
    fun j => if j = n + 1 then A.sub (prev j)
      (A.div (coefficient A (chart A x v prev) F (n + 1)) (derivative A F x v))
      else prev j

private theorem coefficients_correct {R K σ : Type} [Field K] [Algebra ℚ K] [DecidableEq σ]
    {A : ResidueOperations R} {value : R → K} (h : A.Realizes value)
    (F : Expression ℚ σ) (x : σ → R) (v : σ) (N : ℕ) :
    (value ∘ coefficients A F x v N) = Expression.solutionCoefficients F (value ∘ x) v N := by
  match N with
  | 0 => funext j; simp [coefficients, Expression.solutionCoefficients, h.constant]
  | 1 => funext j; by_cases hj : j = 0 <;>
      simp [coefficients, Expression.solutionCoefficients, h.constant, hj]
  | n + 2 =>
    have ih := coefficients_correct h F x v (n + 1)
    funext j
    by_cases hj : j = n + 1
    · simp only [Function.comp_apply, coefficients, Expression.solutionCoefficients,
        ite_eq_left hj, h.sub, h.div, coefficient_correct h, chart_correct h,
        derivative_correct h, ih]
      have he : value (coefficients A F x v (n + 1) j) =
          Expression.solutionCoefficients F (value ∘ x) v (n + 1) j := congrFun ih j
      rw [he]
    · exact (by
        simpa only [Function.comp_apply, coefficients, Expression.solutionCoefficients,
          ite_eq_right hj] using congrFun ih j)

def compute : ResidueJetAlgorithm where
  derivative := derivative
  coefficient := fun A F f x v N j =>
    coefficient A (chart A x v (coefficients A F x v N)) f j

end ResidueJets

theorem residue_jet_valid :
    ∀ {R K σ : Type} [Field K] [Algebra ℚ K] [DecidableEq σ]
      (A : ResidueOperations R) (value : R → K) (_ : A.Realizes value)
      (F : Expression ℚ σ) (x : σ → R) (v : σ),
      value (ResidueJets.compute.derivative A F x v) =
        MvPolynomial.aeval (value ∘ x) (MvPolynomial.pderiv v F.polynomial) ∧
      ∀ (f : Expression ℚ σ) (N j : ℕ),
        value (ResidueJets.compute.coefficient A F f x v N j) =
          (Specs.JointGeometry.PlaneCurveJets.substitute (value ∘ x) v
            (Specs.JointGeometry.PlaneCurveJets.solution F.polynomial (value ∘ x) v N)
            f.polynomial).coeff j := by
  intro R K σ _ _ _ A value h F x v
  constructor
  · exact (ResidueJets.derivative_correct h F x v).trans
      (expression_derivative_value F (value ∘ x) v)
  · intro f N j
    change value (ResidueJets.coefficient A
      (ResidueJets.chart A x v (ResidueJets.coefficients A F x v N)) f j) = _
    rw [ResidueJets.coefficient_correct h, ResidueJets.chart_correct h,
      ResidueJets.coefficients_correct h]
    exact (JointGeometry.PlaneCurveJets.exactArithmetic.{0, 0}).2 F f
      (value ∘ x) v N j

open private polyAdd polyAdd_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines
open private coefficientConstant coefficientConstant_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05
open private coefficientMul coefficientMul_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_03

theorem residueRemainder_eq (g p : Polynomial ℚ) (hg : g.Monic) :
    residueRemainder g p = p %ₘ g :=
  remainderLoop_correct g hg _ p (Or.inr (Nat.lt_succ_self _))

private theorem mk_residueRemainder (g p : Polynomial ℚ) (hg : g.Monic) :
    AdjoinRoot.mk g (residueRemainder g p) = AdjoinRoot.mk g p := by
  rw [residueRemainder_eq _ _ hg, ← AdjoinRoot.modByMonicHom_mk hg]
  exact AdjoinRoot.mk_leftInverse hg _

def residueOperations (g : Polynomial ℚ) : ResidueOperations (Polynomial ℚ) where
  constant := coefficientConstant
  add p q := residueRemainder g (polyAdd p q)
  mul p q := residueRemainder g (coefficientMul p q)
  sub p q := residueRemainder g (polyAdd p (coefficientMul (coefficientConstant (-1)) q))
  div p q := residueRemainder g (coefficientMul p (inverseCoefficients residueRemainder coefficientMul g q))

theorem residue_operations_correct (g : Polynomial ℚ) [Fact (Irreducible g)] (hg : g.Monic) :
    (residueOperations g).Realizes (AdjoinRoot.mk g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change AdjoinRoot.mk g (coefficientConstant q) = _
    rw [coefficientConstant_eq, AdjoinRoot.mk_C]
    rfl
  · intro p q
    change AdjoinRoot.mk g (residueRemainder g (polyAdd p q)) = _
    rw [mk_residueRemainder _ _ hg, polyAdd_eq, map_add]
  · intro p q
    change AdjoinRoot.mk g (residueRemainder g (coefficientMul p q)) = _
    rw [mk_residueRemainder _ _ hg, coefficientMul_eq, map_mul]
  · intro p q
    change AdjoinRoot.mk g (residueRemainder g (polyAdd p (coefficientMul (coefficientConstant (-1)) q))) = _
    rw [mk_residueRemainder _ _ hg, polyAdd_eq, coefficientMul_eq, coefficientConstant_eq, map_add, map_mul,
      AdjoinRoot.mk_C, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  · intro p q
    dsimp only [residueOperations]
    rw [mk_residueRemainder _ _ hg, coefficientMul_eq, map_mul,
      inverseCoefficients_correct residueRemainder coefficientMul g hg
        (fun p => residueRemainder_eq g p hg) coefficientMul_eq,
      div_eq_mul_inv]

def residueJetRows (g : Polynomial ℚ) {σ : Type} [DecidableEq σ] (F f : Expression ℚ σ)
    (x : σ → Polynomial ℚ) (v : σ) (N : ℕ) (j : Fin N) (k : Fin g.natDegree) : ℚ :=
  (residueRemainder g (ResidueJets.compute.coefficient (residueOperations g) F f x v N j)).coeff k

open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate dehomogenize)

private def expressionPow {σ : Type} (x : Expression ℚ σ) : ℕ → Expression ℚ σ
  | 0 => .scalar 1
  | n + 1 => .mul (expressionPow x n) x

private theorem expressionPow_correct {σ : Type} (x : Expression ℚ σ) (n : ℕ) :
    (expressionPow x n).polynomial = x.polynomial ^ n := by
  induction n with
  | zero => simp [expressionPow, Expression.polynomial]
  | succ n ih => simp [expressionPow, Expression.polynomial, ih, pow_succ]

private def chartVariable (i j : Fin 3) : Expression ℚ (Indices i) :=
  if h : j = i then .scalar 1 else .var ⟨j,h⟩

private theorem chartVariable_correct (i j : Fin 3) :
    (chartVariable i j).polynomial = coordinate ℚ i j := by
  by_cases h : j = i <;> simp [chartVariable, coordinate, h, Expression.polynomial]

/-- Dehomogenization on finite expression data. -/
def chartExpression (i : Fin 3) : FormCode → Expression ℚ (Indices i)
  | [] => .scalar 0
  | (e,c) :: p => .add
    (.mul (.scalar c)
      (.mul (.mul (expressionPow (chartVariable i 0) (e 0))
        (expressionPow (chartVariable i 1) (e 1))) (expressionPow (chartVariable i 2) (e 2))))
    (chartExpression i p)

theorem chartExpression_correct (i : Fin 3) (p : FormCode) :
    (chartExpression i p).polynomial = dehomogenize ℚ i p.value := by
  induction p with
  | nil => simp [chartExpression, Expression.polynomial, FormCode.value]
  | cons x xs ih =>
    obtain ⟨e,c⟩ := x
    simp only [chartExpression, Expression.polynomial, expressionPow_correct, chartVariable_correct,
      ih, FormCode.value, List.map_cons, List.sum_cons, map_add]
    congr 1
    rw [dehomogenize, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    rfl

private def affineIndices (i : Fin 3) : List (Indices i) :=
  (List.finRange 3).filterMap fun j => if h : j = i then none else some ⟨j,h⟩

private theorem mem_affineIndices (i : Fin 3) (j : Indices i) : j ∈ affineIndices i := by
  exact List.mem_filterMap.mpr ⟨j.val, List.mem_finRange _, by simp [j.property]⟩

def chooseDirection (g : Polynomial ℚ) (i : Fin 3) (F : Expression ℚ (Indices i))
    (x : Indices i → Polynomial ℚ) : Option (Indices i) :=
  (affineIndices i).find? fun v => decide
    (residueRemainder g (ResidueJets.compute.derivative (residueOperations g) F x v) ≠
      coefficientConstant 0)

theorem chooseDirection_correct (g : Polynomial ℚ) [Fact (Irreducible g)] (hg : g.Monic)
    (i : Fin 3) (F : Expression ℚ (Indices i)) (x : Indices i → Polynomial ℚ) :
    let a := AdjoinRoot.mk g ∘ x
    (∀ v, chooseDirection g i F x = some v →
      MvPolynomial.aeval a (MvPolynomial.pderiv v F.polynomial) ≠ 0) ∧
    ((∃ v, MvPolynomial.aeval a (MvPolynomial.pderiv v F.polynomial) ≠ 0) →
      (chooseDirection g i F x).isSome) := by
  have he (v : Indices i) :
      (residueRemainder g (ResidueJets.compute.derivative (residueOperations g) F x v) ≠
        coefficientConstant 0) ↔
        MvPolynomial.aeval (AdjoinRoot.mk g ∘ x) (MvPolynomial.pderiv v F.polynomial) ≠ 0 := by
    rw [residueRemainder_eq _ _ hg, coefficientConstant_eq, Polynomial.C_0,
      ne_eq, Polynomial.modByMonic_eq_zero_iff_dvd hg, ← AdjoinRoot.mk_eq_zero]
    rw [(residue_jet_valid (residueOperations g) (AdjoinRoot.mk g)
      (residue_operations_correct g hg) F x v).1]
  constructor
  · intro v hv
    unfold chooseDirection at hv
    have hs := List.find?_some hv
    exact (he v).mp (decide_eq_true_eq.mp hs)
  rintro ⟨v, hv⟩
  exact List.find?_isSome.mpr
    ⟨v, mem_affineIndices i v, decide_eq_true_eq.mpr ((he v).mpr hv)⟩

open private encodeCoordinates encodeCoordinates_correct from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines

private def variableCode : Polynomial ℚ :=
  Polynomial.ofFn 2 fun i => if i.val = 1 then 1 else 0

private theorem variableCode_eq : variableCode = Polynomial.X := by
  simpa only [variableCode, pow_one] using code_X_pow 1

/-- Finite support points use their irreducible factor. A rational point uses the
same residue arithmetic with the linear modulus X. -/
def supportModulus : SupportCode → Polynomial ℚ
  | .inl (_, some f) => Specs.GEO02.RationalFactorization.rationalPolynomial f
  | _ => variableCode

def supportCoordinates : SupportCode → Fin 3 → Polynomial ℚ
  | .inl (L,p) => encodeCoordinates L p
  | .inr v => fun j => coefficientConstant ((v (rationalChart v))⁻¹ * v j)

private theorem mk_variableCode (p : Polynomial ℚ) :
    AdjoinRoot.mk variableCode p =
      algebraMap ℚ (AdjoinRoot variableCode) (Polynomial.eval 0 p) := by
  have hr : AdjoinRoot.root variableCode = 0 := by
    rw [← AdjoinRoot.mk_X, ← variableCode_eq, AdjoinRoot.mk_self]
  rw [← AdjoinRoot.aeval_eq, hr, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
    Polynomial.coeff_zero_eq_eval_zero]

theorem support_modulus_correct (C : Data ℚ) (a : SupportCode) (P : ClosedPoint C)
    (ha : representsSupport C a P) :
    (supportModulus a).Monic ∧ Irreducible (supportModulus a) := by
  rcases a with ⟨L, _ | f⟩ | v
  · simpa only [supportModulus, variableCode_eq] using
      (show (Polynomial.X : Polynomial ℚ).Monic ∧ Irreducible (Polynomial.X : Polynomial ℚ) from
        ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩)
  · exact ha.1
  · simpa only [supportModulus, variableCode_eq] using
      (show (Polynomial.X : Polynomial ℚ).Monic ∧ Irreducible (Polynomial.X : Polynomial ℚ) from
        ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩)

private theorem support_coordinates_rational (C : Data ℚ) (P : ClosedPoint C)
    (a : SupportCode) (w : Fin 3 → ℚ)
    (hmod : supportModulus a = variableCode)
    (hw : w (supportChart a) = 1)
    (hrep : ∀ d f, MvPolynomial.IsHomogeneous f d →
      (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔ MvPolynomial.eval w f = 0))
    (hcode : ∀ j, Polynomial.eval 0 (supportCoordinates a j) = w j) :
    (AdjoinRoot.mk (supportModulus a) (supportCoordinates a (supportChart a))) = 1 ∧
    (∀ d f, MvPolynomial.IsHomogeneous f d →
      (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔
        MvPolynomial.aeval (AdjoinRoot.mk (supportModulus a) ∘ supportCoordinates a) f = 0)) := by
  rw [hmod]
  have hcoords : AdjoinRoot.mk variableCode ∘ supportCoordinates a =
      fun j => algebraMap ℚ (AdjoinRoot variableCode) (w j) := by
    funext j
    simp only [Function.comp_apply, mk_variableCode, hcode]
  constructor
  · rw [mk_variableCode, hcode, hw, map_one]
  · intro d f hf
    rw [hrep d f hf, hcoords]
    have hi : Function.Injective (algebraMap ℚ (AdjoinRoot variableCode)) := by
      rw [AdjoinRoot.algebraMap_eq]
      exact AdjoinRoot.of.injective_of_monic_of_degree_pos
        (by rw [variableCode_eq]; exact Polynomial.monic_X)
        (by rw [variableCode_eq, Polynomial.degree_X]; simp)
    have he := MvPolynomial.comp_aeval_apply w (Algebra.ofId ℚ (AdjoinRoot variableCode)) f
    change (algebraMap ℚ (AdjoinRoot variableCode)) (MvPolynomial.eval w f) =
      MvPolynomial.aeval (fun j => algebraMap ℚ (AdjoinRoot variableCode) (w j)) f at he
    rw [← he, map_eq_zero_iff _ hi]

theorem coded_support_presentation (C : Data ℚ) (a : SupportCode) (P : ClosedPoint C)
    (ha : representsSupport C a P) :
    (AdjoinRoot.mk (supportModulus a) (supportCoordinates a (supportChart a))) = 1 ∧
    (∀ d f, MvPolynomial.IsHomogeneous f d →
      (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔
        MvPolynomial.aeval (AdjoinRoot.mk (supportModulus a) ∘ supportCoordinates a) f = 0)) := by
  have hp := support_presentation C a P ha
  rcases a with ⟨L, _ | g⟩ | w
  · apply support_coordinates_rational C P _ (supportVector (.inl (L,none))) rfl hp.1
    · intro d f hf
      exact hp.2 d f hf
    · intro j
      exact encodeCoordinates_correct L none j
  · have he : AdjoinRoot.mk (supportModulus (.inl (L,some g))) ∘
        supportCoordinates (.inl (L,some g)) = supportVector (.inl (L,some g)) := by
      funext j
      exact (AdjoinRoot.aeval_eq _).symm.trans (encodeCoordinates_correct L (some g) j)
    refine ⟨congrFun he (supportChart (.inl (L,some g))) |>.trans hp.1, ?_⟩
    rw [he]
    exact hp.2
  · apply support_coordinates_rational C P _ (supportVector (.inr w)) rfl hp.1
    · intro d f hf
      exact hp.2 d f hf
    · intro j
      simp [supportCoordinates, coefficientConstant_eq, supportVector]


def presentation (a : SupportCode) : Presentation :=
  ⟨supportChart a, supportModulus a, supportCoordinates a⟩

theorem presentation_correct (C : Data ℚ) (a : SupportCode) (P : ClosedPoint C)
    (ha : representsSupport C a P) : PresentsSupport (presentation a) C P := by
  obtain ⟨hm, hi⟩ := support_modulus_correct C a P ha
  obtain ⟨hn, hP⟩ := coded_support_presentation C a P ha
  exact ⟨hm, hi, hn, hP⟩

private def affineCodes (p : Presentation) (j : Indices p.chart) : Polynomial ℚ :=
  p.coordinates j.val

/-- Compute a local block, failing exactly when every chart partial tests zero
on a represented input. -/
def computeBlock (input : InputCode) (a : SupportCode) (N : ℕ) :
    Option (Block (presentation a) N) :=
  let p := presentation a
  let F := chartExpression p.chart input.equation
  (chooseDirection p.modulus p.chart F (affineCodes p)).map fun v =>
    ⟨v, fun f jk => residueJetRows p.modulus F (chartExpression p.chart f)
      (affineCodes p) v N jk.1 jk.2⟩

def localJetAlgorithm : Algorithm := ⟨presentation, computeBlock⟩

private theorem rows_eq (C : Data ℚ) (p : Presentation) [Fact (Irreducible p.modulus)]
    (hm : p.modulus.Monic) (equationCode : FormCode) (he : equationCode.value = C.equation.val)
    (v : Indices p.chart) (N : ℕ) (f : FormCode) (j : Fin N) (k : Fin p.modulus.natDegree) :
    residueJetRows p.modulus (chartExpression p.chart equationCode)
      (chartExpression p.chart f) (affineCodes p) v N j k =
      flattenJet (AdjoinRoot.powerBasisAux' hm) N
        (formEvaluation C p.chart p.affinePoint v N f.value) (j, k) := by
  let g := p.modulus
  let F := chartExpression p.chart equationCode
  have hF : F.polynomial = equation C p.chart := by
    rw [show F = chartExpression p.chart equationCode from rfl, chartExpression_correct, he]
    rfl
  let S := Specs.JointGeometry.PlaneCurveJets.substitute p.affinePoint v
    (Specs.JointGeometry.PlaneCurveJets.solution (equation C p.chart) p.affinePoint v N)
    (dehomogenize ℚ p.chart f.value)
  have hcoeff := (residue_jet_valid (residueOperations g) (AdjoinRoot.mk g)
    (residue_operations_correct g hm) F (affineCodes p) v).2 (chartExpression p.chart f) N j
  change AdjoinRoot.mk g _ =
    (Specs.JointGeometry.PlaneCurveJets.substitute p.affinePoint v
      (Specs.JointGeometry.PlaneCurveJets.solution F.polynomial p.affinePoint v N)
      (chartExpression p.chart f).polynomial).coeff j at hcoeff
  rw [hF, chartExpression_correct] at hcoeff
  change (residueRemainder g _).coeff k =
    (AdjoinRoot.powerBasisAux' hm).repr
      ((AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow N)
        (AdjoinRoot.mk (Polynomial.X ^ N) S)).coeff j) k
  rw [residueRemainder_eq _ _ hm, ← AdjoinRoot.modByMonicHom_mk hm, hcoeff,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]
  have htruncate : (S %ₘ Polynomial.X ^ N).coeff j = S.coeff j := by
    simpa only [Polynomial.coeff_sub, sub_eq_zero] using
      (Polynomial.X_pow_dvd_iff.mp (Polynomial.dvd_modByMonic_sub S (Polynomial.X ^ N))) j j.isLt
  rw [htruncate]

theorem computeBlock_correct (input : InputCode) (C : Data ℚ)
    (a : SupportCode) [Fact (Irreducible (presentation a).modulus)]
    (hm : (presentation a).modulus.Monic) (he : input.equation.value = C.equation.val) (N : ℕ) :
    ((∃ v, NonzeroPartial C (presentation a) v) → (computeBlock input a N).isSome) ∧
    ∀ b, computeBlock input a N = some b → CorrectBlock C (presentation a) hm N b := by
  let p := presentation a
  let F := chartExpression p.chart input.equation
  have hF : F.polynomial = equation C p.chart := by
    rw [show F = chartExpression p.chart input.equation from rfl, chartExpression_correct, he]
    rfl
  let direction := chooseDirection p.modulus p.chart F (affineCodes p)
  have hd := chooseDirection_correct p.modulus hm p.chart F (affineCodes p)
  change (∀ v, direction = some v →
    MvPolynomial.aeval p.affinePoint (MvPolynomial.pderiv v F.polynomial) ≠ 0) ∧
    ((∃ v, MvPolynomial.aeval p.affinePoint (MvPolynomial.pderiv v F.polynomial) ≠ 0) →
      direction.isSome) at hd
  rw [hF] at hd
  constructor
  · intro h
    change (direction.map _).isSome
    rw [Option.isSome_map]
    exact hd.2 h
  · intro b hb
    change direction.map _ = some b at hb
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hb
    refine ⟨hd.1 v hv, fun f => ?_⟩
    dsimp only
    have hr := funext fun jk : Fin N × Fin p.modulus.natDegree =>
      rows_eq C p hm input.equation he v N f jk.1 jk.2
    refine ⟨hr, ?_⟩
    rw [hr, ← map_zero (flattenJet (AdjoinRoot.powerBasisAux' hm) N)]
    exact (flatten_jet_correct (AdjoinRoot.powerBasisAux' hm) N).eq_iff

theorem localJetAlgorithm_correct : CorrectAlgorithm localJetAlgorithm := by
  refine ⟨presentation_correct, ?_⟩
  intro input C D h a P ha hI hm N
  exact @computeBlock_correct input C a hI hm h.2.1 N

theorem computes_local_jet_blocks : ComputesLocalJetBlocks :=
  ⟨localJetAlgorithm, localJetAlgorithm_correct⟩

end JointGeometry.GEO02_D02_05_LocalJetCodes
