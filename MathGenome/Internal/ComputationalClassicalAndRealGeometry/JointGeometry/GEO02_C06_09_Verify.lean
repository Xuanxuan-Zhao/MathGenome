import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09_Verify
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Lift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Truth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_02
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.List.Forall2


namespace JointGeometry.CAD.Verify

open JointGeometry.Specs (RealAlgebraic)
open JointGeometry.Specs.CADLift (activeMembers)
open Specs.CAD Specs.CAD.Verify Specs.CADProjection Specs.VariableBlocks
open OrderedRing Polynomial
open scoped BigOperators

open private denote_cons denote_append denote_constant denote_mul denote_normalize normalize_eq
  lastVariable_monomial denote_product denote_injOn from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Projection
abbrev verify : VerifierType := verifier

private theorem denote_neg {n : ℕ} (p : Code n) :
    Code.denote (p.map fun (a, q) => (a, -q)) = -p.denote := by
  induction p with
  | nil => simp [Code.denote]
  | cons e p ih =>
    obtain ⟨a, q⟩ := e
    simp only [List.map_cons, denote_cons, ih, neg_add_rev, map_neg]
    abel

private theorem termCode_exact {n : ℕ} (t : Term ℚ n) : (termCode t).denote = t.toPolynomial := by
  induction t with
  | const q => exact denote_constant q
  | var i =>
    let e : Exponent n := fun j => if j = i then 1 else 0
    have he : Exponent.toFinsupp e = Finsupp.single i 1 := by
      ext j
      simp [e, Exponent.toFinsupp, Finsupp.single_apply, eq_comm]
    change Code.denote [(e, 1)] = MvPolynomial.X i
    rw [denote_cons, he, MvPolynomial.X]
    simp [Code.denote]
  | add p q hp hq => simp only [termCode, denote_append, hp, hq, Term.toPolynomial, Term.eval]
  | mul p q hp hq => simp only [termCode, denote_mul, hp, hq, Term.toPolynomial, Term.eval]
  | neg p hp => simp only [termCode, denote_neg, hp, Term.toPolynomial, Term.eval]

private theorem matrixCodes_exact {n : ℕ} (m : Formula ℚ n) :
    Code.family (matrixCodes m) = Specs.CAD.Truth.matrixPolynomials m := by
  classical
  induction m <;>
    simp_all [Code.family, matrixCodes, Specs.CAD.Truth.matrixPolynomials, Finset.image_union,
      denote_normalize, termCode_exact]

private theorem codeFamily_exact {n : ℕ} (s : Schedule n) :
    Code.family (codeFamily s) = s.family := by
  induction s with
  | done m => exact matrixCodes_exact m
  | step q rest ih =>
    rw [codeFamily, Schedule.family, (Projection.compute_exact (codeFamily rest)).2, ih]

open Specs.CAD.Verify
open Polynomial
open _root_.Specs.JointGeometry.GEO02_IndexDefs
open scoped Classical

private theorem opsEqual {α : Type} {A : ScalarOps α} {v : α → ℝ} (h : A.Exact v)
    (a b : α) : A.equal a b = true ↔ v a = v b := by
  simp [ScalarOps.equal, h.compareEq]

private theorem opsLess {α : Type} {A : ScalarOps α} {v : α → ℝ} (h : A.Exact v)
    (a b : α) : A.less a b = true ↔ v a < v b := by
  simp [ScalarOps.less, h.compareLt]

private theorem opsSign {α : Type} {A : ScalarOps α} {v : α → ℝ} (h : A.Exact v)
    (a : α) : A.sign a = SignType.sign (v a) := by
  rcases lt_trichotomy (v a) 0 with hn | hz | hp
  · rw [ScalarOps.sign, (h.compareLt _ _).2 (by simpa [h.rat] using hn)]
    exact (sign_eq_neg_one_iff.mpr hn).symm
  · rw [ScalarOps.sign, (h.compareEq _ _).2 (by simpa [h.rat] using hz), hz]
    simp
  · have hc : A.compare a (A.rat 0) = .gt := by
      cases e : A.compare a (A.rat 0)
      · exact False.elim (not_lt_of_ge hp.le (by simpa [h.rat] using (h.compareLt _ _).mp e))
      · exact False.elim (ne_of_gt hp (by simpa [h.rat] using (h.compareEq _ _).mp e))
      · rfl
    rw [ScalarOps.sign, hc]
    exact (sign_eq_one_iff.mpr hp).symm

namespace FiberProof

variable {α : Type} {A : ScalarOps α} {v : α → ℝ} (h : A.Exact v)

private noncomputable def denote (v : α → ℝ) (p : Fiber.Terms α) : ℝ[X] :=
  (p.map fun (i, a) => monomial i (v a)).sum

private theorem denote_cons (p : Fiber.Terms α) (i : ℕ) (a : α) :
    denote v ((i,a)::p) = monomial i (v a) + denote v p := rfl

include h in
private theorem coeff_exact (p : Fiber.Terms α) (i : ℕ) :
    v (Fiber.coeff A p i) = (denote v p).coeff i := by
  induction p with
  | nil => simp [Fiber.coeff, denote, h.rat]
  | cons a p ih =>
    obtain ⟨j, a⟩ := a
    by_cases he : i = j
    · subst j
      change v (if i = i then A.add a (Fiber.coeff A p i) else _) = _
      simp [h.add, ih, denote_cons]
    · change v (if i = j then A.add a (Fiber.coeff A p i) else Fiber.coeff A p i) = _
      simp [he, ih, denote_cons, coeff_monomial, Ne.symm he]

private theorem coeff_ge_bound (p : Fiber.Terms α) (i : ℕ) (hi : Fiber.bound p ≤ i) :
    (denote v p).coeff i = 0 := by
  induction p with
  | nil => simp [denote]
  | cons a p ih =>
    obtain ⟨j, a⟩ := a
    change max (j + 1) (Fiber.bound p) ≤ i at hi
    have hj : j ≠ i := by have := (max_le_iff.mp hi).1; omega
    simp [denote_cons, coeff_monomial, hj, ih (max_le_iff.mp hi).2]

include h in
private theorem degreeBelow_spec (p : Fiber.Terms α) (n : ℕ) :
    match Fiber.degreeBelow A p n with
    | none => ∀ i < n, (denote v p).coeff i = 0
    | some d => d < n ∧ (denote v p).coeff d ≠ 0 ∧
        ∀ i, d < i → i < n → (denote v p).coeff i = 0 := by
  induction n with
  | zero => simp [Fiber.degreeBelow]
  | succ n ih =>
    rw [Fiber.degreeBelow]
    by_cases hn : A.equal (Fiber.coeff A p n) (A.rat 0) = true
    · rw [ite_eq_left hn]
      have hz := (opsEqual h _ _).mp hn
      rw [coeff_exact h, h.rat] at hz
      push_cast at hz
      cases he : Fiber.degreeBelow A p n <;> rw [he] at ih
      · exact fun i hi => if hlt : i < n then ih i hlt else (show i = n by omega) ▸ hz
      · exact ⟨by omega, ih.2.1, fun i hdi hin =>
          if hlt : i < n then ih.2.2 i hdi hlt else (show i = n by omega) ▸ hz⟩
    · rw [ite_eq_right hn]
      refine ⟨by omega, ?_, fun i hi hj => by omega⟩
      intro hz
      apply hn
      exact (opsEqual h _ _).mpr (by rw [coeff_exact h, h.rat, hz]; norm_num)

include h in
private theorem degree_none (p : Fiber.Terms α) :
    Fiber.degree A p = none ↔ denote v p = 0 := by
  constructor
  · intro he
    have hd := degreeBelow_spec h p (Fiber.bound p)
    change Fiber.degreeBelow A p (Fiber.bound p) = none at he
    rw [he] at hd
    ext i
    rw [coeff_zero]
    exact if hi : i < Fiber.bound p then hd i hi else coeff_ge_bound p i (Nat.le_of_not_gt hi)
  · intro hz
    cases he : Fiber.degree A p with
    | none => rfl
    | some d =>
      have hd := degreeBelow_spec h p (Fiber.bound p)
      change Fiber.degreeBelow A p (Fiber.bound p) = some d at he
      rw [he] at hd
      exact (hd.2.1 (by rw [hz, coeff_zero])).elim

include h in
private theorem degree_some (p : Fiber.Terms α) (d : ℕ) :
    Fiber.degree A p = some d ↔ (denote v p).degree = (d : WithBot ℕ) := by
  have forward (j : ℕ) (hj : Fiber.degree A p = some j) :
      (denote v p).degree = (j : WithBot ℕ) := by
    have hd := degreeBelow_spec h p (Fiber.bound p)
    change Fiber.degreeBelow A p (Fiber.bound p) = some j at hj
    rw [hj] at hd
    apply le_antisymm
    · apply (degree_le_iff_coeff_zero _ _).mpr
      intro i hi
      by_cases hb : i < Fiber.bound p
      · exact hd.2.2 i (Nat.cast_lt.mp hi) hb
      · exact coeff_ge_bound p i (Nat.le_of_not_gt hb)
    · exact le_degree_of_ne_zero hd.2.1
  refine ⟨forward d, fun hp => ?_⟩
  cases he : Fiber.degree A p with
  | none => have hz := (degree_none h p).mp he; simp [hz] at hp
  | some j => simpa using (forward j he).symm.trans hp

private theorem degree_bound (p : Fiber.Terms α) :
    (denote v p).degree < (Fiber.bound p : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).mpr (coeff_ge_bound p)

include h in
private theorem leading_exact (p : Fiber.Terms α) {i : ℕ} (hi : Fiber.degree A p = some i) :
    v (Fiber.coeff A p i) = (denote v p).leadingCoeff := by
  have hd := (degree_some h p i).mp hi
  have hn : (denote v p).natDegree = i := by
    simpa [Polynomial.natDegree] using congrArg (fun x : WithBot ℕ => x.unbotD 0) hd
  rw [coeff_exact h, leadingCoeff, hn]

private theorem append_exact (p q : Fiber.Terms α) : denote v (p ++ q) = denote v p + denote v q := by
  simp [denote, List.sum_append]

include h in
private theorem shift_exact (p : Fiber.Terms α) (s : ℕ) (c : α) :
    denote v (p.map (fun (i, a) => (i + s, A.mul c a))) =
      monomial s (v c) * denote v p := by
  induction p with
  | nil => simp [denote]
  | cons a p ih =>
    obtain ⟨i,a⟩ := a
    simp only [List.map_cons, denote_cons, h.mul, ih, mul_add, monomial_mul_monomial]
    rw [Nat.add_comm i s]

include h in
private theorem cancel_exact (p q : Fiber.Terms α) (i j : ℕ) :
    denote v (Fiber.cancel A p q i j) =
      denote v p - monomial (i - j) (v (Fiber.coeff A p i) / v (Fiber.coeff A q j)) * denote v q := by
  simp [Fiber.cancel, append_exact, shift_exact h, h.neg, h.mul, h.inv, div_eq_mul_inv, sub_eq_add_neg]

include h in
private theorem cancel_degree (p q : Fiber.Terms α) {i j : ℕ}
    (hi : Fiber.degree A p = some i) (hj : Fiber.degree A q = some j) (hle : j ≤ i) :
    (denote v (Fiber.cancel A p q i j)).degree < (denote v p).degree := by
  have hp := (degree_some h p i).mp hi
  have hq := (degree_some h q j).mp hj
  have hp0 : denote v p ≠ 0 := by intro hz; simp [hz] at hp
  have hq0 : denote v q ≠ 0 := by intro hz; simp [hz] at hq
  have hlp := leadingCoeff_ne_zero.mpr hp0
  have hlq := leadingCoeff_ne_zero.mpr hq0
  rw [cancel_exact h, leading_exact h p hi, leading_exact h q hj]
  apply degree_sub_lt_left _ hp0
  · rw [leadingCoeff_mul, leadingCoeff_monomial, div_mul_cancel₀ _ hlq]
  · rw [degree_mul, hp, hq, degree_monomial _ (div_ne_zero hlp hlq), ← Nat.cast_add, Nat.sub_add_cancel hle]

include h in
private theorem remainderLoop_exact (q : Fiber.Terms α) (j fuel : ℕ) (p : Fiber.Terms α)
    (hq : Fiber.degree A q = some j) (hf : (denote v p).degree < (fuel : WithBot ℕ)) :
    denote v (Fiber.remainderLoop A q j fuel p) = denote v p % denote v q := by
  have hqd := (degree_some h q j).mp hq
  have hq0 : denote v q ≠ 0 := by intro hz; simp [hz] at hqd
  induction fuel generalizing p with
  | zero =>
    rw [Fiber.remainderLoop]
    exact ((mod_eq_self_iff hq0).mpr (hf.trans_le (hqd.symm ▸ Nat.cast_nonneg j))).symm
  | succ fuel ih =>
    rw [Fiber.remainderLoop]
    cases hp : Fiber.degree A p with
    | none => simp [(degree_none h p).mp hp]
    | some i =>
      have hpd := (degree_some h p i).mp hp
      by_cases hij : i < j
      · simp only [ite_eq_left hij]
        exact ((mod_eq_self_iff hq0).mpr (by rw [hpd,hqd]; exact_mod_cast hij)).symm
      · simp only [ite_eq_right hij]
        rw [ih]
        · apply mod_eq_of_dvd_sub
          rw [cancel_exact h, sub_sub_cancel_left]
          exact dvd_neg.mpr (dvd_mul_left _ _)
        · have hc := cancel_degree h p q hp hq (Nat.le_of_not_gt hij)
          have hil : i ≤ fuel := by rw [hpd] at hf; exact Nat.le_of_lt_succ (Nat.cast_lt.mp hf)
          exact hc.trans_le (hpd.symm ▸ Nat.cast_le.mpr hil)

include h in
private theorem remainder_exact (p q : Fiber.Terms α) :
    denote v (Fiber.remainder A p q) = denote v p % denote v q := by
  rw [Fiber.remainder]
  cases hq : Fiber.degree A q with
  | none => simp [(degree_none h q).mp hq]
  | some j => exact remainderLoop_exact h q j _ p hq (degree_bound p)

include h in
private theorem neg_exact (p : Fiber.Terms α) : denote v (Fiber.neg A p) = - denote v p := by
  induction p with
  | nil => simp [Fiber.neg, denote]
  | cons a p ih =>
    obtain ⟨i,a⟩ := a
    change denote v ((i,A.neg a)::Fiber.neg A p) = _
    simp only [denote_cons, ih, h.neg, map_neg, neg_add]

include h in
private theorem derivative_exact (p : Fiber.Terms α) :
    denote v (Fiber.derivative A p) = (denote v p).derivative := by
  induction p with
  | nil => simp [Fiber.derivative, denote]
  | cons a p ih =>
    obtain ⟨i,a⟩ := a
    change denote v ((i-1,A.mul (A.rat i) a)::Fiber.derivative A p) = _
    simp [denote_cons, ih, h.mul, h.rat, derivative_add, derivative_monomial, mul_comm]

include h in
private theorem chainLoop_exact (p q : Fiber.Terms α) (fuel : ℕ)
    (hf : (denote v q).degree + 1 < (fuel : WithBot ℕ))
    (hpos : 0 < fuel) :
    (Fiber.chainLoop A fuel p q).map (denote v) = sturmSeq (denote v p) (denote v q) := by
  induction fuel generalizing p q with
  | zero => omega
  | succ fuel ih =>
    rw [Fiber.chainLoop]
    cases hp : Fiber.degree A p with
    | none => simp [(degree_none h p).mp hp]
    | some i =>
      have hp0 : denote v p ≠ 0 := by
        intro hz
        have hd := (degree_some h p i).mp hp
        simp [hz] at hd
      rw [List.map_cons, sturmSeq_cons hp0]
      by_cases hq0 : denote v q = 0
      · cases fuel <;> simp [Fiber.chainLoop, (degree_none h q).mpr hq0, hq0]
      · have hq := degree_eq_natDegree hq0
        have hn : (denote v q).natDegree + 1 < fuel + 1 := by
          rw [hq, ← Nat.cast_one, ← Nat.cast_add] at hf
          exact Nat.cast_lt.mp hf
        have hfuel : 0 < fuel := by omega
        have hd : (denote v (Fiber.neg A (Fiber.remainder A p q))).degree < (denote v q).degree := by
          rw [neg_exact h, remainder_exact h, degree_neg]
          exact degree_mod_lt _ hq0
        have hf' : (denote v (Fiber.neg A (Fiber.remainder A p q))).degree + 1 <
            (fuel : WithBot ℕ) := by
          rw [hq] at hd
          by_cases hz : denote v (Fiber.neg A (Fiber.remainder A p q)) = 0
          · simp [hz]
          · rw [degree_eq_natDegree hz] at hd ⊢
            rw [← Nat.cast_one, ← Nat.cast_add]
            exact Nat.cast_lt.mpr (by have := Nat.cast_lt.mp hd; omega)
        rw [ih q _ hf' hfuel, neg_exact h, remainder_exact h, neg_mod]

include h in
private theorem chain_exact (p : Fiber.Terms α) (hp : denote v p ≠ 0) :
    (Fiber.chain A p).map (denote v) = signedRemainders (denote v p).derivative (denote v p) := by
  unfold Fiber.chain signedRemainders
  rw [chainLoop_exact h, remainder_exact h, derivative_exact h]
  · have hdeg := degree_mod_lt (denote v (Fiber.derivative A p)) hp
    rw [remainder_exact h]
    by_cases hzero : denote v (Fiber.derivative A p) % denote v p = 0
    · rw [hzero, degree_zero, WithBot.bot_add]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hzero, ← Nat.cast_one, ← Nat.cast_add]
      have hb := degree_bound (v := v) p
      rw [degree_eq_natDegree hp] at hdeg hb
      rw [degree_eq_natDegree hzero] at hdeg
      exact Nat.cast_lt.mpr (by have := Nat.cast_lt.mp hdeg; have := Nat.cast_lt.mp hb; omega)
  · omega

include h in
private theorem infinity_exact (p : Fiber.Terms α) (hp : denote v p ≠ 0) (negative : Bool) :
    Fiber.signAtInfinity A negative p =
      eventualSign (denote v p) (endpointFilter false (if negative then ⊥ else ⊤)) := by
  have hd := (degree_some h p _).mpr (degree_eq_natDegree hp)
  unfold Fiber.signAtInfinity
  rw [hd]
  dsimp only
  rw [opsSign h, leading_exact h p hd]
  have hs := GEO02_C06_01_Sides.infinite_signs (denote v p) hp
  cases negative
  · simp only [Bool.false_eq_true, ite_false, mul_one]
    exact (GEO02_C06_01_Sides.eventualSign_of_eventually_sign _ _ _ hs.1).symm
  · simp only [ite_true]
    have hn : SignType.sign (-1 : ℝ) = -1 := sign_eq_neg_one_iff.mpr (by norm_num)
    rw [← hn, ← sign_pow, ← sign_mul]
    exact (GEO02_C06_01_Sides.eventualSign_of_eventually_sign _ _ _ hs.2).symm

include h in
private theorem count_exact (p : Fiber.Terms α) (hp : denote v p ≠ 0) :
    Fiber.count A p = ((denote v p).roots.toFinset.card : ℤ) := by
  let P := denote v p
  have ha : (⊥ : EReal) < ⊤ := bot_lt_top
  have hv := GEO02_C06_02.variationFormula P 1 ⊥ ⊤ hp ha
  have hr := GEO02_C06_02.openRootCount P ⊥ ⊤ hp ha
  simp only [one_mul] at hv
  rw [hr] at hv
  have he := chain_exact h p hp
  have hn (q : Fiber.Terms α) (hq : q ∈ Fiber.chain A p) : denote v q ≠ 0 := by
    have hm := List.mem_map_of_mem (f := denote v) hq
    rw [he] at hm
    exact fun hzero => Polynomial.zero_notMem_sturmSeq _ _ (hzero ▸ hm)
  have hi (b : Bool) :
      (Fiber.chain A p).map (Fiber.signAtInfinity A b) =
      (signedRemainders P.derivative P).map (fun q => eventualSign q
        (endpointFilter false (if b then ⊥ else ⊤))) := by
    rw [← he, List.map_map]
    apply List.map_congr_left
    intro q hq
    exact infinity_exact h q (hn q hq) b
  rw [Fiber.count, hi true, hi false]
  simpa [oneSidedVariation, interiorRoots, endpointFilter] using hv.symm

end FiberProof

private noncomputable abbrev AK : Subfield ℝ := (algebraicClosure ℚ ℝ).toSubfield

private abbrev realValue {B : Backend} (hB : B.Exact) (x : B.Code) : ℝ := hB.value x

private theorem realAdd {B : Backend} (hB : B.Exact) (x y : B.Code) :
    realValue hB (B.ops.add x y) = realValue hB x + realValue hB y := hB.ops.add x y

private theorem realMul {B : Backend} (hB : B.Exact) (x y : B.Code) :
    realValue hB (B.ops.mul x y) = realValue hB x * realValue hB y := hB.ops.mul x y

private theorem realRat {B : Backend} (hB : B.Exact) (q : ℚ) :
    realValue hB (B.ops.rat q) = (q : ℝ) := hB.ops.rat q

private theorem scalarPow_exact (B : Backend) (hB : B.Exact)
    (x : B.Code) (j : ℕ) : (realValue hB) (scalarPow B x j) = (realValue hB) x ^ j := by
  induction j with
  | zero => simp [scalarPow, hB.ops.rat]
  | succ j ih => rw [scalarPow, realMul hB, ih, pow_succ]

private theorem evalMonomial_exact (B : Backend) (hB : B.Exact)
    {n : ℕ} (x : Fin n → B.Code) (a : Exponent n) (q : ℚ) :
    (realValue hB) (evalMonomial B x a q) =
      MvPolynomial.aeval (fun i => (realValue hB) (x i))
        (MvPolynomial.monomial (Exponent.toFinsupp a) q) := by
  let f := fun i => (realValue hB) (x i) ^ a i
  have fold (l : List (Fin n)) :
      (realValue hB) (l.foldr
        (fun i acc => B.ops.mul (scalarPow B (x i) (a i)) acc)
        (B.ops.rat q)) = (l.map f).prod * (q : ℝ) := by
    induction l with
    | nil => simpa using hB.ops.rat q
    | cons i l ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc]
      rw [realMul hB, scalarPow_exact B hB, ih]
  unfold evalMonomial
  rw [fold, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rw [← List.ofFn_eq_map, List.prod_ofFn]
  simp [f, Exponent.toFinsupp, mul_comm]

private theorem evalCode_exact (B : Backend) (hB : B.Exact)
    {n : ℕ} (x : Fin n → B.Code) (p : Code n) :
    (realValue hB) (evalCode B x p) = MvPolynomial.aeval (fun i => (realValue hB) (x i)) p.denote := by
  induction p with
  | nil => simp [evalCode, Code.denote, hB.ops.rat]
  | cons head p ih =>
    obtain ⟨a, q⟩ := head
    change (realValue hB) (B.ops.add (evalMonomial B x a q) (evalCode B x p)) = _
    rw [realAdd hB, evalMonomial_exact B hB, ih, denote_cons, map_add]

private theorem specialize_real_exact (B : Backend) (hB : B.Exact) {n : ℕ}
    (x : Fin n → B.Code) (p : Code (n + 1)) :
    FiberProof.denote (realValue hB) (specialize B x p) =
      specializeLastValue (fun i => (realValue hB) (x i)) p.denote := by
  induction p with
  | nil => simp [specialize, FiberProof.denote, Code.denote, specializeLastValue]
  | cons e p ih =>
    obtain ⟨a, q⟩ := e
    change FiberProof.denote (realValue hB)
      ((a (Fin.last n), evalMonomial B x (Fin.init a) q) :: specialize B x p) = _
    rw [FiberProof.denote_cons, ih, evalMonomial_exact B hB, denote_cons]
    unfold specializeLastValue
    rw [map_add, Polynomial.map_add, lastVariable_monomial, Polynomial.map_monomial]
    rfl

private theorem equal_exact (B : Backend) (hB : B.Exact) (x y : B.Code) :
    equal B x y = true ↔ hB.value x = hB.value y :=
  (opsEqual hB.ops _ _).trans Subtype.val_injective.eq_iff

private theorem less_exact (B : Backend) (hB : B.Exact) (x y : B.Code) :
    less B x y = true ↔ hB.value x < hB.value y :=
  opsLess hB.ops _ _

private theorem evalFiber_exact (B : Backend) (hB : B.Exact) (p : Fiber.Terms B.Code) (x : B.Code) :
    (realValue hB) (Fiber.eval B.ops (scalarPow B) p x) =
      (FiberProof.denote (realValue hB) p).eval ((realValue hB) x) := by
  induction p with
  | nil => simp [Fiber.eval, FiberProof.denote, hB.ops.rat]
  | cons e p ih =>
    obtain ⟨i, a⟩ := e
    change (realValue hB) (B.ops.add (B.ops.mul a (scalarPow B x i)) (Fiber.eval B.ops (scalarPow B) p x)) =
      (FiberProof.denote (realValue hB) ((i,a)::p)).eval _
    rw [realAdd hB, realMul hB, scalarPow_exact B hB, ih, FiberProof.denote_cons, eval_add, eval_monomial]

private theorem fiber_nonzero (B : Backend) (hB : B.Exact) (p : Fiber.Terms B.Code) :
    (Fiber.degree B.ops p).isSome = true ↔ FiberProof.denote (realValue hB) p ≠ 0 := by
  have h := FiberProof.degree_none hB.ops p
  change _ ↔ FiberProof.denote (realValue hB) p = 0 at h
  change _ ↔ ¬ (FiberProof.denote (realValue hB) p = 0)
  rw [← h]
  cases Fiber.degree B.ops p <;> simp


private theorem Schedule.wellFormed_exact {n : ℕ} (s : Schedule n) (free : Bool) :
    s.wellFormed free = true ↔ s.WellFormed free := by
  induction s generalizing free with
  | done _ => rfl
  | step q rest ih =>
    cases q <;> simp [Schedule.wellFormed, Schedule.WellFormed, ih]



open _root_.Specs.JointGeometry.GEO13_Cylinders (stackCell sectionCell bandCell)

open private activeMember_ne_zero mem_activeMembers from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Lift

private theorem classify_active (B : Backend) (hB : B.Exact) {n : ℕ}
    (x : Fin n → B.Code) (ps : Finset (Code (n + 1)))
    (cell : Cell n) (hx : (fun i => realValue hB (x i)) ∈ cell.carrier)
    (h : SignInvariantOn (project (Code.family ps)) cell.carrier) :
    Code.family ((Code.project ps).1.filter fun p => (Fiber.degree B.ops (specialize B x p)).isSome) =
      activeMembers (Code.family ps) cell := by
  classical
  ext q
  rw [mem_activeMembers]
  change _ ↔ q ∈ Specs.CAD.derivativeClosure (Code.family ps) ∧ _
  rw [← (Projection.compute_exact ps).1]
  simp only [Code.family, Finset.mem_image, Finset.mem_filter]
  have hzero (p : Code (n + 1)) :
      (Fiber.degree B.ops (specialize B x p)).isSome = true ↔
        specializeLastValue (fun i => realValue hB (x i)) p.denote ≠ 0 := by
    rw [← specialize_real_exact B hB]
    exact fiber_nonzero B hB _
  constructor
  · rintro ⟨p, ⟨hp, ha⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, ⟨⟨_, hx⟩, (hzero p).mp ha⟩⟩
  · rintro ⟨⟨p, hp, rfl⟩, hactive⟩
    have ha : p.denote ∈ activeMembers (Code.family ps) cell :=
      mem_activeMembers.mpr ⟨by
        change p.denote ∈ Specs.CAD.derivativeClosure (Code.family ps)
        rw [← (Projection.compute_exact ps).1]
        exact Finset.mem_image_of_mem _ hp, hactive⟩
    exact ⟨p, ⟨hp, (hzero p).mpr (activeMember_ne_zero h ha ⟨_, hx⟩)⟩, rfl⟩

private theorem specialize_active_product (B : Backend) (hB : B.Exact) {n : ℕ}
    (x : Fin n → B.Code) (ps : Finset (Code (n + 1)))
    (cell : Cell n) (hx : (fun i => realValue hB (x i)) ∈ cell.carrier)
    (h : SignInvariantOn (project (Code.family ps)) cell.carrier) :
    let xs := (Code.project ps).1.filter fun p => (Fiber.degree B.ops (specialize B x p)).isSome
    FiberProof.denote (realValue hB) (specialize B x (Code.product xs)) =
      specializeLastValue (fun i => realValue hB (x i))
        (∏ f ∈ activeMembers (Code.family ps) cell, f) := by
  intro xs
  have hinj : Set.InjOn Code.denote (xs : Set (Code (n + 1))) :=
    (denote_injOn ps).mono (Finset.filter_subset _ _)
  rw [specialize_real_exact B hB, denote_product xs hinj]
  have he : Code.family xs = activeMembers (Code.family ps) cell :=
    classify_active B hB x ps cell hx h
  rw [he]

/-- If an increasing list has as many elements as the independent count and
each entry is a root, its entries coincide with the cuts at the sample. -/
theorem sampledCuts_eq_of_count {n r : ℕ} {cell : Cell n} (stack : Stack cell)
    (a : cell.carrier) (p : ℝ[X]) (hp : p ≠ 0) (roots : Fin r → ℝ)
    (hr : StrictMono roots) (hzeros : ∀ i, p.eval (roots i) = 0)
    (hcount : p.roots.toFinset.card = r)
    (hcuts : Set.range (fun i => stack.cut i a) = p.rootSet ℝ) :
    ∃ h : stack.count = r, ∀ i : Fin stack.count, stack.cut i a = roots (i.cast h) := by
  classical
  let R := p.roots.toFinset
  have hR : (R : Set ℝ) = p.rootSet ℝ := by
    ext z
    simp [R, Polynomial.mem_roots hp, Polynomial.mem_rootSet_of_ne hp, Polynomial.IsRoot]
  have hRcuts : Finset.univ.image (fun i => stack.cut i a) = R := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hcuts, hR]
  have hc : stack.count = r := by
    change R.card = r at hcount
    rw [← hcount, ← hRcuts, Finset.card_image_of_injective _ (stack.strictMono_cut a).injective,
      Finset.card_univ, Fintype.card_fin]
  have hcut : (fun i => stack.cut i a) = R.orderEmbOfFin (hcount.trans hc.symm) := by
    apply Finset.orderEmbOfFin_unique _ _ (stack.strictMono_cut a)
    intro i
    rw [← hRcuts]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hroot : (fun i : Fin stack.count => roots (i.cast hc)) =
      R.orderEmbOfFin (hcount.trans hc.symm) := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      simpa [R, Polynomial.mem_roots hp, Polynomial.IsRoot] using hzeros (i.cast hc)
    · exact hr.comp (fun _ _ h => h)
  refine ⟨hc, fun i => ?_⟩
  exact congrFun (hcut.trans hroot.symm) i



private theorem splitIndexed {α : Type} {count : ℕ} (points : List (StackIndex × α))
    (h : points.map Prod.fst = indices count) :
    ∃ sections : Fin count → α, ∃ band : Fin (count + 1) → α,
      points = List.ofFn (fun i : Fin count => (Sum.inl i.val, sections i)) ++
        List.ofFn (fun j : Fin (count + 1) => (Sum.inr j.val, band j)) := by
  have hc : points.length = count + (count + 1) := by
    simpa [indices] using congrArg List.length h
  let sections (i : Fin count) := (points[i.val]'(by omega)).2
  let band (j : Fin (count + 1)) := (points[count + j.val]'(by omega)).2
  refine ⟨sections, band, List.ext_getElem (by simpa using hc) ?_⟩
  intro k hk hk'
  have ht : points[k].1 = (indices count)[k]'(by simpa [indices, hc] using hk) := by
    have e (i : ℕ) := congrArg (fun l : List StackIndex => l[i]?) h
    have he := e k
    rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      List.getElem?_eq_getElem (by simpa [indices, hc] using hk)] at he
    exact Option.some.inj he
  by_cases hlt : k < count
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
    refine Prod.ext ?_ rfl
    simpa [indices, List.getElem_append_left (as := (List.range count).map Sum.inl) (bs := (List.range (count + 1)).map Sum.inr)
      (by simpa using hlt)] using ht
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hlt), List.getElem_ofFn]
    simp only [List.length_ofFn]
    refine Prod.ext ?_ ?_
    · simpa [indices, List.getElem_append_right (as := (List.range count).map Sum.inl) (bs := (List.range (count + 1)).map Sum.inr)
        (by simpa using Nat.le_of_not_gt hlt)] using ht
    · unfold band
      have he : count + (k - count) = k := Nat.add_sub_of_le (Nat.le_of_not_gt hlt)
      simp [he]

open _root_.Specs.JointGeometry.GEO13_Cylinders (stackCell sectionCell bandCell)
open Specs.CAD.Truth (realPoint)

private theorem sameSampleCuts {n : ℕ} {cell : Cell n}
    {p : ℝ[X]} (hp : p ≠ 0) (a : cell.carrier) (s t : Stack cell)
    (hs : Set.range (s.cut · a) = p.rootSet ℝ) (ht : Set.range (t.cut · a) = p.rootSet ℝ) :
    ∃ h : s.count = t.count, ∀ i : Fin s.count, s.cut i a = t.cut (i.cast h) a := by
  classical
  have he : (p.roots.toFinset : Set ℝ) = p.rootSet ℝ := by
    ext z
    simp [Polynomial.mem_roots hp, Polynomial.mem_rootSet_of_ne hp, Polynomial.IsRoot]
  have hfin : Finset.univ.image (t.cut · a) = p.roots.toFinset := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ht, he]
  have hcount : p.roots.toFinset.card = t.count := by
    rw [← hfin, Finset.card_image_of_injective _ (t.strictMono_cut a).injective,
      Finset.card_univ, Fintype.card_fin]
  exact sampledCuts_eq_of_count s a p hp (t.cut · a) (t.strictMono_cut a)
    (fun i => by simpa [Polynomial.mem_rootSet_of_ne hp] using ht.subset ⟨i, rfl⟩)
    hcount hs

private theorem evalCode_real_exact (B : Backend) (hB : B.Exact) {n : ℕ}
    (x : Fin n → B.Code) (p : Code n) :
    B.ops.sign (evalCode B x p) =
      Specs.CAD.polynomialSign p.denote (realPoint (fun i => hB.value (x i))) := by
  rw [opsSign hB.ops]
  change SignType.sign (realValue hB (evalCode B x p)) = _
  rw [evalCode_exact B hB]
  rfl

private theorem signsMatch_exact (B : Backend) (hB : B.Exact) {n : ℕ}
    (x : Fin n → B.Code) (labels : Finset (Code n)) (s : RawSample n) :
    signsMatch B x labels s = true ↔
      (∀ p ∈ Code.family labels, ∃ sign, ∃ entry ∈ s.signs, entry.1.denote = p ∧ entry.2 = sign) ∧
      ∀ entry ∈ s.signs, entry.2 =
        Specs.CAD.polynomialSign entry.1.denote (realPoint (fun i => hB.value (x i))) := by
  classical
  have he (p q : Code n) : p.normalize = q.normalize ↔ p.denote = q.denote := by
    refine ⟨fun h => ?_, normalize_eq⟩
    simpa only [denote_normalize] using congrArg Code.denote h
  simp only [signsMatch, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq,
    he, List.all_eq_true, Code.family, Finset.mem_image]
  constructor
  · rintro ⟨hcover, hsign⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨e, hmem, heq⟩ := hcover p hp
      exact ⟨e.2, e, hmem, heq, rfl⟩
    · rintro ⟨p, q⟩ hmem
      simpa [evalCode_real_exact B hB, eq_comm] using hsign (p, q) hmem
  · rintro ⟨hcover, hsign⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨_, e, hm, heq, _⟩ := hcover p.denote ⟨p, hp, rfl⟩
      exact ⟨e, hm, heq⟩
    · rintro ⟨p, q⟩ hmem
      simpa [evalCode_real_exact B hB, eq_comm] using hsign (p, q) hmem



private theorem optionMapM_exact {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ List.Forall₂ (fun a b => f a = some b) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a xs ih =>
    cases ys with
    | nil =>
      cases ha : f a <;> cases ht : xs.mapM f <;> simp [List.mapM_cons, ha, ht]
    | cons b ys =>
      rw [List.forall₂_cons, ← ih]
      cases ha : f a <;> cases ht : xs.mapM f <;>
        simp [List.mapM_cons, Option.bind_eq_bind, ha, ht]

private theorem readPoint_exact (B : Backend) (hB : B.Exact) {n : ℕ}
    (s : RawSample n) (a : Fin n → RealAlgebraic) :
    (∃ x, readPoint B s = some x ∧ (fun i => hB.value (x i)) = a) ↔
      ∃ h, (s.denote h).Denotes a := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold readPoint at hx
    cases hys : s.coordinates.mapM B.read with
    | none => simp [hys] at hx
    | some ys =>
      have hf := (optionMapM_exact B.read s.coordinates ys).mp hys
      simp only [hys, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hx
      split at hx
      · rename_i hl
        have hx' := Option.some.inj hx
        subst x
        refine ⟨hf.length_eq.trans hl, fun i => ?_⟩
        apply (hB.read _ _).mpr
        exact ⟨_, hf.get (i := i.val) _ _, rfl⟩
      · contradiction
  · rintro ⟨hl, ha⟩
    have hread (i : Fin n) := (hB.read _ _).mp (ha i)
    choose x hx hval using hread
    let ys := List.ofFn x
    have hm : s.coordinates.mapM B.read = some ys := by
      apply (optionMapM_exact B.read s.coordinates ys).mpr
      apply List.forall₂_of_length_eq_of_get (by simp [ys, hl])
      intro i hi hj
      have hin : i < n := hl ▸ hi
      simpa [ys] using hx ⟨i, hin⟩
    refine ⟨x, ?_, funext hval⟩
    simp only [readPoint, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    split
    · rename_i hl'
      congr 1
      funext i
      simp [ys, List.get_eq_getElem]
    · simp [ys] at *

private def indexed {α : Type} {count : ℕ} (sections : Fin count → α)
    (bands : Fin (count + 1) → α) : List (StackIndex × α) :=
  List.ofFn (fun i => (Sum.inl i.val, sections i)) ++
    List.ofFn (fun j => (Sum.inr j.val, bands j))

private theorem checkStack_conditions (B : Backend) (hB : B.Exact) {n count : ℕ}
    (x : Fin n → B.Code) (family : Finset (Code (n + 1)))
    (sections : Fin count → Fin (n + 1) → B.Code)
    (bands : Fin (count + 1) → Fin (n + 1) → B.Code) :
    let c := specialize B x (Code.product (family.filter fun p => (Fiber.degree B.ops (specialize B x p)).isSome))
    let p := FiberProof.denote (realValue hB) c
    let root := fun i => realValue hB (sections i (Fin.last n))
    let y := fun j => realValue hB (bands j (Fin.last n))
    checkStack B x family count (indexed sections bands) = true ↔
      p ≠ 0 ∧ p.roots.toFinset.card = count ∧ StrictMono root ∧
      (∀ i, p.eval (root i) = 0) ∧
      (∀ i k, hB.value (Fin.init (sections i) k) = hB.value (x k)) ∧
      (∀ j, (∀ k, hB.value (Fin.init (bands j) k) = hB.value (x k)) ∧
        ∀ i : Fin count, if i.val < j.val then root i < y j else y j < root i) := by
  classical
  dsimp only
  let f := fun (p : StackIndex × (Fin (n + 1) → B.Code)) =>
    match p.1 with | .inl _ => some (p.2 (Fin.last n)) | .inr _ => none
  have hf : List.filterMap f (indexed sections bands) =
      List.ofFn (fun i => sections i (Fin.last n)) := by
    unfold indexed
    rw [List.filterMap_append]
    have hf₁ : List.filterMap f (List.ofFn (fun i : Fin count => (Sum.inl i.val, sections i))) =
        List.ofFn (fun i => sections i (Fin.last n)) := by
      simp only [List.ofFn_eq_map, List.filterMap_map, f, Function.comp_def,
        List.filterMap_eq_map']
    have hf₂ : List.filterMap f (List.ofFn (fun j : Fin (count + 1) => (Sum.inr j.val, bands j))) =
        [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      rfl
    rw [hf₁, hf₂, List.append_nil]
  let c := specialize B x (Code.product (family.filter fun p => (Fiber.degree B.ops (specialize B x p)).isSome))
  let p := FiberProof.denote (realValue hB) c
  have hn : (Fiber.degree B.ops c).isSome = true ↔ p ≠ 0 := fiber_nonzero B hB c
  have hcount (hp : p ≠ 0) := FiberProof.count_exact hB.ops c hp
  have hroots : (List.ofFn (fun i => sections i (Fin.last n))).Pairwise
      (fun a b => less B a b = true) ↔
      StrictMono (fun i => realValue hB (sections i (Fin.last n))) := by
    rw [List.pairwise_iff_get]
    have hs (i : Fin (List.ofFn (fun i => sections i (Fin.last n))).length) :
        (List.ofFn (fun i => sections i (Fin.last n))).get i =
          sections (i.cast List.length_ofFn) (Fin.last n) := by
      simp [List.get_eq_getElem]
      rfl
    simp only [hs, less_exact B hB]
    constructor
    · intro h i j hij
      exact h (i.cast List.length_ofFn.symm) (j.cast List.length_ofFn.symm) hij
    · intro h i j hij
      exact h (show i.cast List.length_ofFn < j.cast List.length_ofFn from hij)
  have hs (u : B.Code) :
      B.ops.equal (Fiber.eval B.ops (scalarPow B) c u) (B.ops.rat 0) = true ↔
        p.eval ((realValue hB) ( u)) = 0 := by
    rw [opsEqual hB.ops]
    change realValue hB (Fiber.eval B.ops (scalarPow B) c u) = realValue hB (B.ops.rat 0) ↔ _
    rw [evalFiber_exact B hB, realRat hB]
    norm_num
    rfl
  let condition (roots : List B.Code) :=
    (Fiber.degree B.ops c).isSome &&
    decide (Fiber.count B.ops c = (count : ℤ)) &&
    decide (roots.Pairwise fun a b => less B a b = true) &&
    roots.all (fun r => B.ops.equal (Fiber.eval B.ops (scalarPow B) c r) (B.ops.rat 0)) &&
    (indexed sections bands).all (fun (j, y) =>
      decide (∀ i : Fin n, equal B (Fin.init y i) (x i) = true) &&
      match j with
      | .inl _ => true
      | .inr sector =>
        decide (∀ i : Fin roots.length,
          if i.val < sector then less B roots[i.val] (y (Fin.last n)) = true
          else less B (y (Fin.last n)) roots[i.val] = true))
  change condition (List.filterMap f (indexed sections bands)) = true ↔ _
  rw [hf]
  dsimp only [condition]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hn, hroots, hs,
    indexed, List.mem_append, List.mem_ofFn]
  constructor
  · rintro ⟨⟨⟨⟨hp, hc⟩, hm⟩, hz⟩, hpoints⟩
    rw [hcount hp] at hc
    have hsec (i : Fin count) := hpoints (Sum.inl i.val, sections i) (Or.inl ⟨i, rfl⟩)
    have hband (j : Fin (count + 1)) := hpoints (Sum.inr j.val, bands j) (Or.inr ⟨j, rfl⟩)
    refine ⟨hp, Int.ofNat_inj.mp hc, hm, fun i => hz _ ⟨i, rfl⟩, ?_, ?_⟩
    · intro i
      have hi := hsec i
      simp only [equal_exact B hB] at hi
      exact hi.1
    · intro j
      have hj := hband j
      simp only [decide_eq_true_eq, equal_exact B hB] at hj
      obtain ⟨hl, hr⟩ := hj
      refine ⟨hl, ?_⟩
      intro i
      have hb := hr (i.cast List.length_ofFn.symm)
      by_cases hlt : i.val < j.val
      · simp [hlt, List.getElem_ofFn, less_exact B hB, Fin.cast] at hb
        rw [ite_eq_left hlt]
        exact hb
      · simp [hlt, List.getElem_ofFn, less_exact B hB, Fin.cast] at hb
        rw [ite_eq_right hlt]
        exact hb
  · rintro ⟨hp, hc, hm, hz, hsec, hband⟩
    refine ⟨⟨⟨⟨hp, by rw [hcount hp, hc]⟩, hm⟩, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hz i
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · simpa [equal_exact B hB] using hsec i
      · simp only [decide_eq_true_eq, equal_exact B hB]
        refine ⟨(hband j).1, ?_⟩
        intro i
        let i' : Fin count := i.cast List.length_ofFn
        have hj := (hband j).2 i'
        change (if i.val < j.val then _ else _) at hj
        by_cases hlt : i.val < j.val
        · simp [hlt, List.getElem_ofFn, less_exact B hB]
          rw [ite_eq_left hlt] at hj
          exact hj
        · simp [hlt, List.getElem_ofFn, less_exact B hB]
          rw [ite_eq_right hlt] at hj
          exact hj

private theorem checkStack_geometric (B : Backend) (hB : B.Exact) {n count : ℕ}
    (x : Fin n → B.Code) (ps : Finset (Code (n + 1)))
    (sections : Fin count → Fin (n + 1) → B.Code)
    (bands : Fin (count + 1) → Fin (n + 1) → B.Code)
    {cell : Cell n} (hx : realPoint (fun i => hB.value (x i)) ∈ cell.carrier)
    (hp : SignInvariantOn (project (Code.family ps)) cell.carrier)
    (stack : Stack cell) (hs : StackCorrect (Code.family ps) stack) :
    checkStack B x (Code.project ps).1 count (indexed sections bands) = true ↔
      ∃ h : stack.count = count,
        (∀ i : Fin stack.count,
          (∀ k, hB.value (Fin.init (sections (i.cast h)) k) = hB.value (x k)) ∧
          realPoint (fun j => hB.value (sections (i.cast h) j)) ∈ (sectionCell stack i).carrier) ∧
        (∀ i : Fin (stack.count + 1),
          (∀ k, hB.value (Fin.init (bands (i.cast (congrArg Nat.succ h))) k) =
            hB.value (x k)) ∧
          realPoint (fun j => hB.value (bands (i.cast (congrArg Nat.succ h)) j)) ∈
            (bandCell stack i).carrier) := by
  have hconditions := checkStack_conditions B hB x (Code.project ps).1 sections bands
  dsimp only at hconditions
  rw [hconditions]
  rw [specialize_active_product B hB x ps cell hx hp]
  let a : cell.carrier := ⟨_, hx⟩
  let p := specializeLastValue a.val (∏ f ∈ activeMembers (Code.family ps) cell, f)
  have hactive := Lift.activeProduct (Code.family ps) cell hp
  obtain ⟨_, _, hactive⟩ := hactive
  have hpn : p ≠ 0 := (hactive a).1
  have hcuts : Set.range (fun i => stack.cut i a) = p.rootSet ℝ := hs a
  constructor
  · rintro ⟨_, hc, hm, hz, hparentSec, hparentBand⟩
    obtain ⟨he, hroot⟩ := sampledCuts_eq_of_count stack a p hpn _ hm hz hc hcuts
    clear hc hconditions
    subst count
    refine ⟨rfl, ?_, ?_⟩
    all_goals simp only [Fin.cast_eq_self]
    simp only [Fin.cast_eq_self] at hroot
    · intro i
      refine ⟨hparentSec i, ?_⟩
      have hparent : Fin.init (realPoint (fun j => hB.value (sections i j))) = a.val :=
        funext fun j => congrArg AK.subtype (hparentSec i j)
      change ∃ h : Fin.init (realPoint (fun j => hB.value (sections i j))) ∈ cell.carrier, _ = _
      refine ⟨hparent.symm ▸ hx, ?_⟩
      have ha : (⟨Fin.init (realPoint (fun j => hB.value (sections i j))),
          hparent.symm ▸ hx⟩ : cell.carrier) = a := Subtype.ext hparent
      rw [ha]
      exact (hroot i).symm
    · intro j
      refine ⟨(hparentBand j).1, ?_⟩
      have hparent : Fin.init (realPoint (fun i => hB.value (bands j i))) = a.val :=
        funext fun i => congrArg AK.subtype ((hparentBand j).1 i)
      change ∃ h : Fin.init (realPoint (fun i => hB.value (bands j i))) ∈ cell.carrier, _ ∧ _
      refine ⟨hparent.symm ▸ hx, ?_, ?_⟩
      all_goals
        have ha : (⟨Fin.init (realPoint (fun i => hB.value (bands j i))),
            hparent.symm ▸ hx⟩ : cell.carrier) = a := Subtype.ext hparent
        rw [ha]
        intro i hi
        rw [hroot i]
      · have h := (hparentBand j).2 i
        rw [ite_eq_left hi] at h
        exact h
      · have h := (hparentBand j).2 i
        rw [ite_eq_right (Nat.not_lt.mpr hi)] at h
        exact h
  · rintro ⟨he, hsec, hband⟩
    subst count
    simp only [Fin.cast_eq_self] at hsec hband
    have hr (i : Fin stack.count) :
        realValue hB (sections i (Fin.last n)) = stack.cut i a := by
      obtain ⟨hparent, hm⟩ := hsec i
      change ∃ h : Fin.init (realPoint (fun j => hB.value (sections i j))) ∈ cell.carrier, _ = _ at hm
      obtain ⟨h, hv⟩ := hm
      have ha : (⟨_, h⟩ : cell.carrier) = a :=
        Subtype.ext (funext fun j => congrArg AK.subtype (hparent j))
      rw [ha] at hv
      exact hv
    have hcount : p.roots.toFinset.card = stack.count := by
      classical
      have hf : Finset.univ.image (stack.cut · a) = p.roots.toFinset := by
        apply Finset.coe_injective
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hcuts]
        ext z
        simp [Polynomial.mem_roots hpn, Polynomial.mem_rootSet_of_ne hpn, Polynomial.IsRoot]
      rw [← hf, Finset.card_image_of_injective _ (stack.strictMono_cut a).injective,
        Finset.card_univ, Fintype.card_fin]
    refine ⟨hpn, hcount, ?_, ?_, fun i => (hsec i).1, ?_⟩
    · intro i j hij
      dsimp only
      rw [hr, hr]
      exact stack.strictMono_cut a hij
    · intro i
      rw [hr]
      have hmem : stack.cut i a ∈ p.rootSet ℝ := hcuts.subset ⟨i, rfl⟩
      change p.eval (stack.cut i a) = 0
      simpa [Polynomial.mem_rootSet_of_ne hpn] using hmem
    · intro j
      obtain ⟨hparent, hm⟩ := hband j
      refine ⟨hparent, ?_⟩
      change ∃ h : Fin.init (realPoint (fun i => hB.value (bands j i))) ∈ cell.carrier, _ ∧ _ at hm
      obtain ⟨h, hleft, hright⟩ := hm
      have ha : (⟨_, h⟩ : cell.carrier) = a :=
        Subtype.ext (funext fun i => congrArg AK.subtype (hparent i))
      rw [ha] at hleft hright
      intro i
      rw [hr]
      split
      · exact hleft i ‹_›
      · exact hright i (Nat.le_of_not_gt ‹_›)

open Specs.CAD.Truth (Quantifier)
open private matrixTruth_correct stack_fiber_nonempty stack_fiber_cover
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Truth

private theorem quantifiedFormula_present {n : ℕ} (s : Schedule n) (h : s.WellFormed false) :
    ∃ f, s.formula = some f := by
  induction s with
  | done matrix => exact ⟨matrix, rfl⟩
  | step q rest ih =>
    cases q with
    | none => exact (Bool.false_ne_true h.1).elim
    | some q =>
      obtain ⟨f, hf⟩ := ih h
      cases q
      · exact ⟨.ex f, by simp [Schedule.formula, hf]⟩
      · exact ⟨.all f, by simp [Schedule.formula, hf]⟩

private theorem leafTruth_exact (B : Backend) (hB : B.Exact) {n : ℕ}
    (x : Fin n → B.Code) (m : Formula ℚ n) (hq : m.IsQF)
    {cell : Cell n} (ha : realPoint (fun i => hB.value (x i)) ∈ cell.carrier)
    (hinv : SignInvariantOn (Specs.CAD.Truth.matrixPolynomials m) cell.carrier) :
    let b := Specs.CAD.Truth.matrixTruth (fun t => B.ops.sign (evalCode B x (termCode t))) m
    ∀ z ∈ cell.carrier, b = true ↔ m.realize (algebraMap ℚ ℝ) z := by
  intro b z hz
  apply matrixTruth_correct m _ z hq
  intro t ht
  rw [evalCode_real_exact B hB, termCode_exact]
  exact hinv _ ht _ ha _ hz

private theorem quantifierTruth_exact {n : ℕ} {cell : Cell n} (stack : Stack cell)
    (q : Quantifier) (f : Formula ℚ (n + 1))
    (values : List (Option Bool))
    (result : Fin stack.count ⊕ Fin (stack.count + 1) → Bool)
    (hvals : ∀ b, b ∈ values ↔ ∃ i, b = some (result i))
    (hc : ∀ i, ∀ y ∈ (stackCell stack i).carrier,
        result i = true ↔ f.realize (algebraMap ℚ ℝ) y)
    (z : Fin n → ℝ) (hz : z ∈ cell.carrier) :
    let b := match q with
      | .ex => values.any (fun v => v.getD false)
      | .all => values.all (fun v => v.getD false)
    b = true ↔
      (match q with | .ex => Formula.ex f | .all => Formula.all f).realize (algebraMap ℚ ℝ) z := by
  cases q with
  | ex =>
    simp only [List.any_eq_true, Formula.realize, Formula.interpret]
    constructor
    · rintro ⟨b, hb, htrue⟩
      obtain ⟨i, rfl⟩ := (hvals b).mp hb
      obtain ⟨t, ht⟩ := stack_fiber_nonempty stack i hz
      exact ⟨t, (hc i _ ht).mp htrue⟩
    · rintro ⟨t, ht⟩
      obtain ⟨i, hi⟩ := stack_fiber_cover stack hz t
      exact ⟨some (result i), (hvals _).mpr ⟨i, rfl⟩, (hc i _ hi).mpr ht⟩
  | all =>
    simp only [List.all_eq_true, Formula.realize, Formula.interpret]
    constructor
    · intro h t
      obtain ⟨i, hi⟩ := stack_fiber_cover stack hz t
      exact (hc i _ hi).mp (h _ ((hvals _).mpr ⟨i, rfl⟩))
    · intro h b hb
      obtain ⟨i, rfl⟩ := (hvals b).mp hb
      obtain ⟨t, ht⟩ := stack_fiber_nonempty stack i hz
      exact (hc i _ ht).mpr (h t)


open _root_.Specs.JointGeometry.GEO02_C05_06_Compare
  (RationalContext RawCode rationalSubfield rationalPolynomial CodeValid Represents acceptsCode)
open private encodeEntries encodeEntries_rational encodeEntries_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06
open private rational_map from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06_Compare

/-- Convert an input polynomial to the rational sparse storage used by the
algebraic-code validator. The raw endpoints are retained. -/
def encodeCoordinate {K : Type} [Field K] [LinearOrder K]
    (C : RationalContext K) (c : RawCoordinate) : RawCode C :=
  ⟨encodeEntries C c.coefficients, (c.lower, c.upper)⟩

/-- Recheck rational storage, squarefreeness, positive degree and the isolator
using the input coefficients and endpoints. -/
def acceptsCoordinate {K : Type} [Field K] [LinearOrder K]
    (C : RationalContext K) (c : RawCoordinate) : Bool :=
  acceptsCode C (encodeCoordinate C c)

theorem acceptsCoordinate_exact (C : RationalContext rationalSubfield) (c : RawCoordinate) :
    acceptsCoordinate C c = true ↔ ∃ x : RealAlgebraic, c.denote.Denotes x := by
  have hr : rationalPolynomial C (encodeCoordinate C c).entries = c.denote.polynomial :=
    encodeEntries_rational C c.coefficients
  rw [acceptsCoordinate, GEO02_C05_06_Compare.validationExact]
  constructor
  · intro h
    obtain ⟨ac, hp, hbounds, _⟩ := GEO02_C05_06_Compare.toAlgebraicCode C _ h
    obtain ⟨x, hx, _⟩ := AlgebraicCode.existsUnique_denotes ac
    exact ⟨x, ac, hp.trans hr, congrArg Prod.fst hbounds, congrArg Prod.snd hbounds, hx⟩
  · rintro ⟨_, ac, hp, hl, hu, _⟩
    refine ⟨(encodeEntries_spec C c.coefficients).1, ?_, ?_, ?_⟩
    · rw [hr, ← hp]
      exact ac.squarefree
    · rw [hr, ← hp]
      exact ac.positive_degree
    · rw [← rational_map, hr, ← hp]
      change ac.lower = c.lower at hl
      change ac.upper = c.upper at hu
      change IsolatesRoot _ c.lower c.upper
      rw [← hl, ← hu]
      exact ac.isolates


private theorem leafCheck_exact (B : Backend) (hB : B.Exact) {n : ℕ}
    (m : Formula ℚ n) (hq : m.IsQF) (labels : Finset (Code n))
    (s : RawSample n) (cell : Cell n) (a : Fin n → RealAlgebraic)
    (ha : realPoint a ∈ cell.carrier)
    (hi : SignInvariantOn (Specs.CAD.Truth.matrixPolynomials m) cell.carrier)
    (hd : ∃ x, readPoint B s = some x ∧ (fun i => hB.value (x i)) = a) :
    (check B (.done m) labels (.leaf s)).isSome = true ↔
      SampleCorrect s (Code.family labels) (some m) cell a := by
  obtain ⟨x, hx, rfl⟩ := hd
  let b := Specs.CAD.Truth.matrixTruth
    (fun t => B.ops.sign (evalCode B x (termCode t))) m
  have hv := leafTruth_exact B hB x m hq ha hi
  have hcoords := (readPoint_exact B hB s (fun i => hB.value (x i))).mp ⟨x, hx, rfl⟩
  have hq' : m.isQF = true := hq
  simp only [check, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hq', Bool.true_and]
  constructor
  · intro h
    split at h
    · rename_i hpass
      simp only [Bool.and_eq_true, beq_iff_eq] at hpass
      have hlabels := (signsMatch_exact B hB x labels s).mp hpass.1
      exact ⟨hcoords, ha, hlabels.1, hlabels.2, b, hpass.2, hv⟩
    · contradiction
  · rintro ⟨_, _, hl, hs, v, ht, hv'⟩
    have hs' := (signsMatch_exact B hB x labels s).mpr ⟨hl, hs⟩
    have heq : v = b := by
      apply Bool.eq_iff_iff.mpr
      exact (hv' _ ha).trans (hv _ ha).symm
    simp [hs', ht, heq, b]


private def combineTruth (binder : Option Quantifier) (values : List (Option Bool)) : Option Bool :=
  match binder with
  | none => none
  | some .ex => some (values.any (fun v => v.getD false))
  | some .all => some (values.all (fun v => v.getD false))

private theorem checkBranch_result (B : Backend) {n : ℕ}
    (q : Option Quantifier) (rest : Schedule (n + 1)) (labels : Finset (Code n)) (s : RawSample n)
    (count : ℕ) (children : RawChildren (n + 1)) (v : Option Bool) :
    let family := (Code.project (codeFamily rest)).1
    let es := children.entries
    check B (.step q rest) labels (.branch s count children) = some v ↔
      ∃ x, readPoint B s = some x ∧ signsMatch B x labels s = true ∧
        es.map Prod.fst = indices count ∧
        ∃ points, es.mapM (fun (j,t) => (readPoint B t.sample).map (j, ·)) = some points ∧
          checkStack B x family count points = true ∧
          ∃ values, es.mapM (fun (_, t) => check B rest family t) = some values ∧
            s.truth = combineTruth q values ∧ combineTruth q values = v := by
  simp [check, Option.bind_eq_bind, Option.bind_eq_some_iff, combineTruth, and_assoc]
  rfl

private theorem check_value (B : Backend) {n : ℕ}
    (sch : Schedule n) (labels : Finset (Code n)) (tree : RawTree n) (v : Option Bool)
    (h : check B sch labels tree = some v) : v = tree.sample.truth := by
  cases sch with
  | done m =>
    cases tree with
    | branch s k cs => simp [check] at h
    | leaf s =>
      simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Bool.and_eq_true, beq_iff_eq, Option.pure_def, Option.some.injEq] at h
      simp only [RawTree.sample]
      aesop
  | step q rest =>
    cases tree with
    | leaf s => simp [check] at h
    | branch s count children =>
      have he := (checkBranch_result B q rest labels s count children v).mp h
      obtain ⟨_, _, _, _, _, _, _, _, _, ht, hv⟩ := he
      exact hv.symm.trans ht.symm

private theorem optionMapM_map {α β : Type} (f : α → Option β) (g : α → β)
    (xs : List α) :
    xs.mapM f = some (xs.map g) ↔ ∀ a ∈ xs, f a = some (g a) := by
  rw [optionMapM_exact, List.forall₂_iff_get]
  simp only [List.length_map, List.get_eq_getElem, List.getElem_map, true_and, List.forall_mem_iff_getElem]
  exact ⟨fun h i hi => h i hi (by simpa using hi), fun h i hi _ => h i hi⟩

private theorem optionMapM_success {α β : Type} (f : α → Option β) (d : β)
    {xs : List α} {ys : List β} (h : xs.mapM f = some ys) :
    ys = xs.map (fun z => (f z).getD d) ∧
      ∀ a ∈ xs, f a = some ((f a).getD d) := by
  have hf := (optionMapM_exact f xs ys).mp h
  have hs : ∀ a ∈ xs, f a = some ((f a).getD d) := by
    rintro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hj : i < ys.length := hf.length_eq ▸ hi
    have h := hf.get (i := i) hi hj
    change f xs[i] = some ys[i] at h
    simp [h]
  exact ⟨Option.some.inj (h.symm.trans ((optionMapM_map f _ xs).mpr hs)), hs⟩

private theorem optionMapM_indexed {α β : Type} {count : ℕ}
    (s : Fin count → α) (b : Fin (count + 1) → α)
    (f : α → Option β) (g : α → β)
    (hs : ∀ i, f (s i) = some (g (s i))) (hb : ∀ i, f (b i) = some (g (b i))) :
    (indexed s b).mapM (fun (k,t) => (f t).map (k, ·)) =
      some (indexed (g ∘ s) (g ∘ b)) := by
  have hmap : (indexed s b).map (fun (k,t) => (k,g t)) = indexed (g ∘ s) (g ∘ b) := by
    simp [indexed, List.map_append, List.map_ofFn, Function.comp_def]
  rw [← hmap, optionMapM_map]
  simp only [indexed, List.mem_append, List.mem_ofFn]
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · simp [hs]
  · simp [hb]

private theorem indexed_mem {α : Type} {count : ℕ}
    (s : Fin count → α) (b : Fin (count + 1) → α) (e : StackIndex × α) :
    e ∈ indexed s b ↔ ∃ i : Fin count ⊕ Fin (count + 1), e =
      (Specs.CAD.Truth.stackIndex i, Sum.elim s b i) := by
  simp only [indexed, List.mem_append, List.mem_ofFn]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr j, rfl⟩
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩


private def TruthLabelCorrect {n : ℕ} (v : Option Bool) (c : Cell n)
    (f : Option (Formula ℚ n)) : Prop :=
  match f with
  | none => v = none
  | some g => ∃ b, v = some b ∧
      ∀ z ∈ c.carrier, b = true ↔ g.realize (algebraMap ℚ ℝ) z

private theorem branchTruth_labels {n : ℕ} {cell : Cell n} (stack : Stack cell)
    (q : Option Quantifier) (rest : Schedule (n + 1)) (free : Bool)
    (hf : (Schedule.step q rest).WellFormed free)
    (v : Option Bool) (values : List (Option Bool))
    (value : Fin stack.count ⊕ Fin (stack.count + 1) → Option Bool)
    (hvalues : ∀ v, v ∈ values ↔ ∃ i, v = value i)
    (hlabel : ∀ i, TruthLabelCorrect (value i) (stackCell stack i) rest.formula)
    (hne : cell.carrier.Nonempty) :
    v = combineTruth q values ↔ TruthLabelCorrect v cell (Schedule.step q rest).formula := by
  unfold TruthLabelCorrect at hlabel ⊢
  cases q with
  | none => rfl
  | some q =>
    have hrest : rest.WellFormed false := hf
    obtain ⟨f, hform⟩ := quantifiedFormula_present rest hrest
    rw [Schedule.formula, hform]
    simp only [Option.map_some]
    simp only [hform] at hlabel
    choose b hb hreal using hlabel
    have hvals (r : Option Bool) : r ∈ values ↔ ∃ i, r = some (b i) := by
      simpa only [hb] using hvalues r
    let result := match q with
      | .ex => values.any (fun v => v.getD false)
      | .all => values.all (fun v => v.getD false)
    have hresult : combineTruth (some q) values = some result := by cases q <;> rfl
    have hv := quantifierTruth_exact stack q f values b hvals hreal
    rw [hresult]
    constructor
    · intro h
      refine ⟨result, h, ?_⟩
      cases q <;> exact hv
    · rintro ⟨u, rfl, hu⟩
      obtain ⟨z, hz⟩ := hne
      congr 1
      cases q <;> exact Bool.eq_iff_iff.mpr ((hu z hz).trans (hv z hz).symm)

private theorem interpreted_sample {n : ℕ} {s : Schedule n} {t : RawTree n}
    {labels : Finset (RationalPolynomial n)} {cell : Cell n} {a : Fin n → RealAlgebraic}
    (h : Interprets s t labels cell a) : SampleCorrect t.sample labels s.formula cell a := by
  cases s <;> cases t <;> simp only [Interprets] at h
  all_goals exact h.1

private theorem sample_truth {n : ℕ} {s : RawSample n} {labels : Finset (RationalPolynomial n)}
    {f : Option (Formula ℚ n)} {c : Cell n} {a : Fin n → RealAlgebraic}
    (h : SampleCorrect s labels f c a) : TruthLabelCorrect s.truth c f :=
  h.2.2.2.2

private theorem indexed_tags {α : Type} {count : ℕ}
    (s : Fin count → α) (b : Fin (count + 1) → α) :
    (indexed s b).map Prod.fst = indices count := by
  have h (m : ℕ) (f : ℕ → StackIndex) :
      List.ofFn (fun i : Fin m => f i.val) = (List.range m).map f := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  simp only [indexed, indices, List.map_append, List.map_ofFn, Function.comp_def, h]

private theorem stackIndex_injective {count : ℕ} :
    Function.Injective (@Specs.CAD.Truth.stackIndex count) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Fin.ext (Sum.inr.inj h))


private theorem restrict_invariance {n : ℕ} {a b : Finset (RationalPolynomial n)}
    {cell : Cell n} (hs : a ⊆ b) (hi : SignInvariantOn b cell.carrier) :
    SignInvariantOn a cell.carrier :=
  fun p hp => hi p (hs hp)

private theorem child_family_subset {n : ℕ} (rest : Schedule (n + 1)) :
    rest.family ⊆ Code.family (Code.project (codeFamily rest)).1 := by
  rw [(Projection.compute_exact (codeFamily rest)).1, codeFamily_exact]
  exact Finset.subset_union_left

private theorem checked_children {n count : ℕ} (B : Backend)
    (rest : Schedule n) (labels : Finset (Code n))
    (sections : Fin count → RawTree n) (bands : Fin (count + 1) → RawTree n)
    {values : List (Option Bool)}
    (hv : (indexed sections bands).mapM (fun (_, t) => check B rest labels t) = some values) :
    let child := Sum.elim sections bands
    (∀ i, check B rest labels (child i) = some (child i).sample.truth) ∧
    (∀ v, v ∈ values ↔ ∃ i, v = (child i).sample.truth) := by
  dsimp only
  let f := fun pair : StackIndex × RawTree n => check B rest labels pair.2
  obtain ⟨hmap, hsuccess⟩ := optionMapM_success f none hv
  have hlabel (e : StackIndex × RawTree n) (he : e ∈ indexed sections bands) :
      (f e).getD none = e.2.sample.truth := check_value B rest labels e.2 _ (hsuccess e he)
  refine ⟨?_, ?_⟩
  · intro i
    let e := (Specs.CAD.Truth.stackIndex i, Sum.elim sections bands i)
    have he : e ∈ indexed sections bands := (indexed_mem _ _ _).mpr ⟨i, rfl⟩
    simpa only [hlabel e he] using hsuccess e he
  · intro v
    rw [hmap, List.mem_map]
    constructor
    · rintro ⟨e, he, hev⟩
      obtain ⟨i, rfl⟩ := (indexed_mem _ _ _).mp he
      exact ⟨i, hev.symm.trans (hlabel _ he)⟩
    · rintro ⟨i, rfl⟩
      let e := (Specs.CAD.Truth.stackIndex i, Sum.elim sections bands i)
      have he : e ∈ indexed sections bands := (indexed_mem _ _ _).mpr ⟨i, rfl⟩
      exact ⟨e, he, hlabel e he⟩

private theorem read_indexed_children {n count : ℕ} (B : Backend)
    (sections : Fin count → RawTree n) (bands : Fin (count + 1) → RawTree n)
    {points : List (StackIndex × (Fin n → B.Code))}
    (hp : (indexed sections bands).mapM (fun (j,t) => (readPoint B t.sample).map (j, ·)) =
      some points) :
    ∃ point : (Fin count ⊕ Fin (count + 1)) → Fin n → B.Code,
      points = indexed (point ∘ Sum.inl) (point ∘ Sum.inr) ∧
      ∀ i, readPoint B (Sum.elim sections bands i).sample = some (point i) := by
  let g := fun t : RawTree n => (readPoint B t.sample).getD (fun _ => B.ops.rat 0)
  let f := fun (e : StackIndex × RawTree n) => (readPoint B e.2.sample).map (e.1, ·)
  obtain ⟨_, he⟩ := optionMapM_success f (Sum.inl 0, fun _ => B.ops.rat 0) hp
  have h (i : Fin count ⊕ Fin (count + 1)) :
      readPoint B (Sum.elim sections bands i).sample = some (g (Sum.elim sections bands i)) := by
    let t := Sum.elim sections bands i
    let e := (Specs.CAD.Truth.stackIndex i, t)
    have hm := he e ((indexed_mem _ _ _).mpr ⟨i, rfl⟩)
    change f e = _ at hm
    change (readPoint B t.sample).map (e.1, ·) = _ at hm
    change readPoint B t.sample = some ((readPoint B t.sample).getD _)
    cases hr : readPoint B t.sample <;> simp [hr] at hm ⊢
  refine ⟨g ∘ Sum.elim sections bands, ?_, h⟩
  have hl := optionMapM_indexed sections bands (fun t => readPoint B t.sample) g
    (fun i => h (.inl i)) (fun i => h (.inr i))
  exact Option.some.inj (hp.symm.trans hl)

private theorem check_sound (B : Backend) (hB : B.Exact)
    {n : ℕ} (sch : Schedule n) (free : Bool) (hf : sch.WellFormed free)
    (labels : Finset (Code n)) (hcover : sch.family ⊆ Code.family labels)
    (tree : RawTree n) (cell : Cell n) (x : Fin n → B.Code)
    (hx : readPoint B tree.sample = some x)
    (ha : realPoint (fun i => hB.value (x i)) ∈ cell.carrier)
    (hc : IsConnected cell.carrier)
    (hi : SignInvariantOn (Code.family labels) cell.carrier)
    (hcheck : (check B sch labels tree).isSome = true) :
    Interprets sch tree (Code.family labels) cell (fun i => hB.value (x i)) := by
  induction sch generalizing free with
  | done matrix =>
    cases tree with
    | branch s k cs => simp [check] at hcheck
    | leaf s =>
      exact ⟨(leafCheck_exact B hB matrix hf labels s cell _ ha
        (restrict_invariance hcover hi) ⟨x, hx, rfl⟩).mp hcheck, hc, hi⟩
  | @step n q rest ih =>
    cases tree with
    | leaf s => simp [check] at hcheck
    | branch s count children =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcheck
      obtain ⟨y, hy, hsigns, htags, points, hpoints, hstk, values, hvalues, ht, _⟩ :=
        (checkBranch_result B q rest labels s count children v).mp hv
      have hyx : y = x := Option.some.inj (hy.symm.trans hx)
      subst y
      obtain ⟨sections, bands, hindex⟩ := splitIndexed children.entries htags
      change children.entries = indexed sections bands at hindex
      rw [hindex] at hpoints hvalues
      obtain ⟨point, rfl, hpoint⟩ := read_indexed_children B sections bands hpoints
      obtain ⟨hchildcheck, hvalues⟩ := checked_children B rest _ sections bands hvalues
      have hproj : SignInvariantOn (project (Code.family (codeFamily rest))) cell.carrier := by
        rw [codeFamily_exact]
        exact restrict_invariance hcover hi
      obtain ⟨stack, hstack, _, hstackinv⟩ := Lift.liftStack (Code.family (codeFamily rest)) cell hc hproj
      obtain ⟨hcount, hsec, hband⟩ := (checkStack_geometric B hB x _ _ _ ha hproj stack hstack).mp hstk
      subst count
      simp only [Fin.cast_eq_self, Function.comp_apply] at hsec hband
      have hsubinv : ∀ i, SignInvariantOn (Code.family (Code.project (codeFamily rest)).1)
          (stackCell stack i).carrier := by
        rw [(Projection.compute_exact (codeFamily rest)).1]
        exact hstackinv
      let child := Sum.elim sections bands
      have hw : rest.WellFormed (q.isNone) := by
        cases q with
        | none => exact hf.2
        | some _ => exact hf
      have hinterp (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
          Fin.init (fun j => hB.value (point i j)) = (fun j => hB.value (x j)) ∧
          Interprets rest (child i) (Code.family (Code.project (codeFamily rest)).1)
            (stackCell stack i) (fun j => hB.value (point i j)) := by
        have hmem : (realPoint fun j => hB.value (point i j)) ∈ (stackCell stack i).carrier := by
          cases i with
          | inl j => exact (hsec j).2
          | inr j => exact (hband j).2
        have hinit : Fin.init (fun j => hB.value (point i j)) = (fun j => hB.value (x j)) := by
          cases i with
          | inl j => exact funext (hsec j).1
          | inr j => exact funext (hband j).1
        have hchildconn := ((stackPartition stack hc).2 i).2
        exact ⟨hinit, ih q.isNone hw _ (child_family_subset rest) (child i) _ (point i)
          (hpoint i) hmem hchildconn (hsubinv i) (by rw [hchildcheck i]; rfl)⟩
      have hlabels := (signsMatch_exact B hB x labels s).mp hsigns
      have hcoords := (readPoint_exact B hB s _).mp ⟨x, hx, rfl⟩
      have htruth := (branchTruth_labels stack q rest free hf s.truth values
        (fun i => (child i).sample.truth) hvalues
        (fun i => sample_truth (interpreted_sample (hinterp i).2)) hc.nonempty).mp ht
      unfold TruthLabelCorrect at htruth
      refine ⟨⟨hcoords, ha, hlabels.1, hlabels.2, htruth⟩, hc, hi,
        stack, child, ?_, rfl, htags, ?_, ?_⟩
      · simpa only [codeFamily_exact, StackCorrect] using hstack
      · intro e
        rw [hindex]
        exact indexed_mem sections bands e
      · intro i
        refine ⟨_, (hinterp i).1, ?_⟩
        simpa only [(Projection.compute_exact (codeFamily rest)).1, codeFamily_exact] using (hinterp i).2


private theorem check_complete (B : Backend) (hB : B.Exact) {n : ℕ}
    (sch : Schedule n) (free : Bool) (hf : sch.WellFormed free)
    (labels : Finset (Code n)) (hcover : sch.family ⊆ Code.family labels)
    (tree : RawTree n) (cell : Cell n) (a : Fin n → RealAlgebraic)
    (h : Interprets sch tree (Code.family labels) cell a) :
    (check B sch labels tree).isSome = true := by
  induction sch generalizing free with
  | done m =>
    cases tree with
    | branch s k cs => exact (show False from h).elim
    | leaf s =>
      obtain ⟨hs, _, hi⟩ := h
      exact (leafCheck_exact B hB m hf labels s cell a hs.2.1
        (restrict_invariance hcover hi) ((readPoint_exact B hB s a).mpr hs.1)).mpr hs
  | @step n q rest ih =>
    cases tree with
    | leaf s => exact (show False from h).elim
    | branch s count children =>
      obtain ⟨hs, hc, hi, stack, child, hcut, hcount, htags, hentries, hchildren⟩ := h
      subst count
      obtain ⟨sections, bands, hindex⟩ := splitIndexed children.entries htags
      change children.entries = indexed sections bands at hindex
      have hchild (i : Fin stack.count ⊕ Fin (stack.count + 1)) : Sum.elim sections bands i = child i := by
        let e := (Specs.CAD.Truth.stackIndex i, Sum.elim sections bands i)
        have hm : e ∈ children.entries := hindex ▸ (indexed_mem _ _ _).mpr ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := (hentries e).mp hm
        have hij := stackIndex_injective (congrArg Prod.fst hj)
        subst j
        exact congrArg Prod.snd hj
      let ps := codeFamily rest
      let family := (Code.project ps).1
      have hfamily : Code.family family = derivativeClosure rest.family := by
        rw [show Code.family family = _ from (Projection.compute_exact ps).1, codeFamily_exact]
      have hw : rest.WellFormed q.isNone := by
        cases q with
        | none => exact hf.2
        | some _ => exact hf
      choose b hb hsem using hchildren
      have hsemCode (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
          Interprets rest (child i) (Code.family family) (stackCell stack i) (b i) := by
        rw [hfamily]
        exact hsem i
      have hchildcheck (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
          check B rest family (child i) = some (child i).sample.truth := by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
          (ih q.isNone hw family (child_family_subset rest) (child i) _ (b i) (hsemCode i))
        rwa [← check_value B rest family (child i) v hv]
      let getPoint := fun t : RawTree (n + 1) =>
        (readPoint B t.sample).getD (fun _ => B.ops.rat 0)
      have hread (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
          readPoint B (child i).sample = some (getPoint (child i)) ∧
          (fun j => hB.value (getPoint (child i) j)) = b i := by
        obtain ⟨p, hr, hval⟩ := (readPoint_exact B hB (child i).sample (b i)).mpr
          (interpreted_sample (hsem i)).1
        simpa [getPoint, hr] using hval
      obtain ⟨x, hx, rfl⟩ := (readPoint_exact B hB s a).mpr hs.1
      have hsigns := (signsMatch_exact B hB x labels s).mpr ⟨hs.2.2.1, hs.2.2.2.1⟩
      have hproj : SignInvariantOn (project (Code.family ps)) cell.carrier := by
        rw [show Code.family ps = _ from codeFamily_exact rest]
        exact restrict_invariance hcover hi
      have hstack : StackCorrect (Code.family ps) stack := by simpa only [ps, codeFamily_exact] using hcut
      have hstk := (checkStack_geometric B hB x ps (getPoint ∘ sections)
        (getPoint ∘ bands) hs.2.1 hproj stack hstack).mpr ?_
      rotate_left
      · refine ⟨rfl, ?_, ?_⟩
        · intro i
          have hchildi := hchild (.inl i)
          change sections i = child (.inl i) at hchildi
          simp only [Fin.cast_eq_self, Function.comp_apply, hchildi]
          refine ⟨?_, ?_⟩
          · intro k
            have hv := congrFun (hread (.inl i)).2 (Fin.castSucc k)
            exact hv.trans (congrFun (hb (.inl i)) k)
          · rw [(hread (.inl i)).2]
            exact (interpreted_sample (hsem (.inl i))).2.1
        · intro i
          have hchildi := hchild (.inr i)
          change bands i = child (.inr i) at hchildi
          simp only [Fin.cast_eq_self, Function.comp_apply, hchildi]
          refine ⟨?_, ?_⟩
          · intro k
            have hv := congrFun (hread (.inr i)).2 (Fin.castSucc k)
            exact hv.trans (congrFun (hb (.inr i)) k)
          · rw [(hread (.inr i)).2]
            exact (interpreted_sample (hsem (.inr i))).2.1
      let values := children.entries.map (fun e => e.2.sample.truth)
      have hv (v : Option Bool) : v ∈ values ↔ ∃ i, v = (child i).sample.truth := by
        simp only [values, List.mem_map]
        constructor
        · rintro ⟨e, he, rfl⟩
          obtain ⟨i, rfl⟩ := (hentries e).mp he
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨_, (hentries _).mpr ⟨i, rfl⟩, rfl⟩
      have ht := (branchTruth_labels stack q rest free hf s.truth values
        (fun i => (child i).sample.truth) hv
        (fun i => sample_truth (interpreted_sample (hsem i)))
        hc.nonempty).mpr (sample_truth hs)
      apply Option.isSome_iff_exists.mpr
      refine ⟨s.truth, (checkBranch_result B q rest labels s stack.count children s.truth).mpr
        ⟨x, hx, hsigns, htags, _, ?_, hstk, values, ?_, ht, ht.symm⟩⟩
      · rw [hindex]
        apply optionMapM_indexed sections bands (fun t => readPoint B t.sample) getPoint
        · intro i
          have he := hchild (.inl i)
          change sections i = child (.inl i) at he
          rw [he]
          exact (hread (.inl i)).1
        · intro i
          have he := hchild (.inr i)
          change bands i = child (.inr i) at he
          rw [he]
          exact (hread (.inr i)).1
      · apply (optionMapM_map _ _ _).mpr
        intro e he
        obtain ⟨i, rfl⟩ := (hentries e).mp he
        exact hchildcheck i



private theorem check_readPoint (B : Backend) {n : ℕ} (s : Schedule n)
    (labels : Finset (Code n)) (t : RawTree n) (h : (check B s labels t).isSome = true) :
    ∃ x, readPoint B t.sample = some x := by
  cases hread : readPoint B t.sample with
  | some x => exact ⟨x, rfl⟩
  | none =>
    cases s <;> cases t <;> simp_all [check, RawTree.sample, Option.bind_eq_bind]

/-- The finite tests are sound and complete relative to exact scalar code operations.
The quantified correctness includes all real points of a reconstructed cell. -/
theorem verification : VerificationStatement := by
  intro B hB s t
  unfold verifier
  rw [Bool.and_eq_true, Schedule.wellFormed_exact]
  have hcover : s.family ⊆ Code.family (codeFamily s) := by rw [codeFamily_exact]
  constructor
  · rintro ⟨hf, ht⟩
    obtain ⟨x, hx⟩ := check_readPoint B s (codeFamily s) t ht
    let cell := _root_.Specs.JointGeometry.GEO13_Cylinders.pointCell ℝ
    have ha : realPoint (fun i => hB.value (x i)) ∈ cell.carrier := Set.mem_univ _
    have hc : IsConnected cell.carrier := by
      have he : cell.carrier = {realPoint (Fin.elim0 : Fin 0 → RealAlgebraic)} := by
        ext z
        simp [cell, _root_.Specs.JointGeometry.GEO13_Cylinders.pointCell,
          Subsingleton.elim z (realPoint (Fin.elim0 : Fin 0 → RealAlgebraic))]
      rw [he]
      exact isConnected_singleton
    have hi : SignInvariantOn (Code.family (codeFamily s)) cell.carrier :=
      fun _ _ z _ w _ => congrArg _ (Subsingleton.elim z w)
    have hp := check_sound B hB s true hf _ hcover t cell x hx ha hc hi ht
    have he : (fun i => hB.value (x i)) = (Fin.elim0 : Fin 0 → RealAlgebraic) := Subsingleton.elim _ _
    rw [he, codeFamily_exact] at hp
    exact ⟨hf, hp⟩
  · rintro ⟨hf, ht⟩
    refine ⟨hf, check_complete B hB s true hf _ hcover t
      (_root_.Specs.JointGeometry.GEO13_Cylinders.pointCell ℝ) Fin.elim0 ?_⟩
    simpa only [codeFamily_exact] using ht


open _root_.Specs.JointGeometry.GEO02_C05_06 (Algorithms InDomain result)
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare (rationalConstant)
open _root_.Specs.JointGeometry.GEO02_C05_06_Enclosures (Operation)
open private represents_exists from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06

private theorem coordinate_represents (C : RationalContext rationalSubfield)
    (c : RawCoordinate) (hc : CodeValid C (encodeCoordinate C c)) (x : RealAlgebraic) :
    Represents C (encodeCoordinate C c) x ↔ c.denote.Denotes x := by
  have hr : rationalPolynomial C (encodeCoordinate C c).entries = c.denote.polynomial :=
    encodeEntries_rational C c.coefficients
  obtain ⟨a, hpoly, hI, ha⟩ := GEO02_C05_06_Compare.toAlgebraicCode C _ hc
  have hl : a.lower = c.lower := congrArg Prod.fst hI
  have hu : a.upper = c.upper := congrArg Prod.snd hI
  refine ⟨fun hx => ⟨a, hpoly.trans hr, hl, hu, (ha x).mpr hx⟩, ?_⟩
  rintro ⟨b, hb, hbl, hbu, hx⟩
  apply (ha x).mp
  have he : a.polynomial = b.polynomial := (hpoly.trans hr).trans hb.symm
  unfold JointGeometry.Specs.Denotes at hx ⊢
  rw [he, hl, hu]
  change b.lower = c.lower at hbl
  change b.upper = c.upper at hbu
  simpa only [hbl, hbu] using hx

private abbrev ValidIsolator (C : RationalContext rationalSubfield) :=
  {c : RawCode C // CodeValid C c}

private noncomputable def isolatorValue (C : RationalContext rationalSubfield)
    (c : ValidIsolator C) : RealAlgebraic :=
  Classical.choose (represents_exists C c.val c.property)

private theorem isolatorValue_represents (C : RationalContext rationalSubfield) (c : ValidIsolator C) :
    Represents C c.val (isolatorValue C c) :=
  Classical.choose_spec (represents_exists C c.val c.property)

private theorem isolatorValue_unique (C : RationalContext rationalSubfield)
    (c : ValidIsolator C) {x : RealAlgebraic} (hx : Represents C c.val x) :
    isolatorValue C c = x := by
  obtain ⟨a, _, _, ha⟩ := GEO02_C05_06_Compare.toAlgebraicCode C c.val c.property
  obtain ⟨r, _, hu⟩ := AlgebraicCode.existsUnique_denotes a
  exact (hu _ ((ha _).mpr (isolatorValue_represents C c))).trans (hu _ ((ha _).mpr hx)).symm

private noncomputable def constantIsolator (C : RationalContext rationalSubfield) (q : ℚ) :
    ValidIsolator C :=
  ⟨rationalConstant C q, (GEO02_C05_06_Compare.constantsExact C q).1⟩

private theorem constantIsolator_exact (C : RationalContext rationalSubfield) (q : ℚ) :
    (isolatorValue C (constantIsolator C q) : ℝ) = (q : ℝ) :=
  (GEO02_C05_06_Compare.constantsExact C q).2 _ |>.mp
    (isolatorValue_represents C (constantIsolator C q))

private def scalarOpsFromProcedures {α : Type} (rat : ℚ → α) (cmp : α → α → Ordering)
    (add mul : α → α → α) (neg inv : α → α) : ScalarOps α where
  rat := rat
  compare := cmp
  add := add
  mul := mul
  neg := neg
  inv := inv

private def compareIsolators (C : RationalContext rationalSubfield) (A : Algorithms C)
    (a b : ValidIsolator C) := A.compare a.val b.val a.property b.property

private theorem compareIsolators_exact (C : RationalContext rationalSubfield) (A : Algorithms C)
    (a b : ValidIsolator C) :
    ((compareIsolators C A a b).val = .lt ↔ (isolatorValue C a : ℝ) < (isolatorValue C b : ℝ)) ∧
    ((compareIsolators C A a b).val = .eq ↔ isolatorValue C a = isolatorValue C b) ∧
    ((compareIsolators C A a b).val = .gt ↔ (isolatorValue C b : ℝ) < (isolatorValue C a : ℝ)) :=
  (compareIsolators C A a b).property (isolatorValue C a) (isolatorValue C b)
    (isolatorValue_represents C _) (isolatorValue_represents C _)

private def operateIsolators (C : RationalContext rationalSubfield) (A : Algorithms C)
    (op : Operation) (a b : ValidIsolator C) (h : InDomain op a.val) : ValidIsolator C :=
  let r := A.operate op a.val b.val a.property b.property h
  ⟨r.val, r.property.1⟩

private theorem operateIsolators_exact (C : RationalContext rationalSubfield) (A : Algorithms C)
    (op : Operation) (a b : ValidIsolator C) (h : InDomain op a.val) :
    isolatorValue C (operateIsolators C A op a b h) = result op (isolatorValue C a) (isolatorValue C b) :=
  isolatorValue_unique C _ ((A.operate op a.val b.val a.property b.property h).property.2
    _ _ (isolatorValue_represents C _) (isolatorValue_represents C _))

/-- Implement inversion on a valid scalar code with an explicit zero test. -/
private def inverseWithTest {α : Type} (z : α) (cmp : α → α → Ordering)
    (invert : (a : α) → cmp a z ≠ .eq → α) (a : α) : α :=
  if h : cmp a z = .eq then z else invert a h

private theorem isolatorInverse_domain (C : RationalContext rationalSubfield) (A : Algorithms C)
    (a : ValidIsolator C) (h : (compareIsolators C A a (constantIsolator C 0)).val ≠ .eq) :
    InDomain .inv a.val := by
  intro _ x hx hz
  apply h ((compareIsolators_exact C A a (constantIsolator C 0)).2.1.mpr ?_)
  apply Subtype.ext
  rw [isolatorValue_unique C a hx, hz, constantIsolator_exact]
  simp

private noncomputable def isolatorInverse (C : RationalContext rationalSubfield) (A : Algorithms C)
    (a : ValidIsolator C) : ValidIsolator C :=
  inverseWithTest (constantIsolator C 0) (fun a b => (compareIsolators C A a b).val)
    (fun x h => operateIsolators C A .inv x x (isolatorInverse_domain C A x h)) a

private noncomputable def isolatorOps (C : RationalContext rationalSubfield) (A : Algorithms C) :
    ScalarOps (ValidIsolator C) :=
  scalarOpsFromProcedures (constantIsolator C) (fun a b => (compareIsolators C A a b).val)
    (fun x y => operateIsolators C A .add x y (fun h => by cases h))
    (fun x y => operateIsolators C A .mul x y (fun h => by cases h))
    (fun x => operateIsolators C A .neg x x (fun h => by cases h))
    (isolatorInverse C A)

private theorem isolatorOps_exact (C : RationalContext rationalSubfield) (A : Algorithms C) :
    (isolatorOps C A).Exact (fun c => (isolatorValue C c : ℝ)) := by
  constructor
  · exact constantIsolator_exact C
  · intro a b
    change (isolatorValue C (operateIsolators C A .add a b _) : ℝ) = _
    exact congrArg Subtype.val (operateIsolators_exact C A .add a b _)
  · intro a b
    change (isolatorValue C (operateIsolators C A .mul a b _) : ℝ) = _
    exact congrArg Subtype.val (operateIsolators_exact C A .mul a b _)
  · intro a
    change (isolatorValue C (operateIsolators C A .neg a a _) : ℝ) = _
    exact congrArg Subtype.val (operateIsolators_exact C A .neg a a _)
  · intro a
    change (isolatorValue C (isolatorInverse C A a) : ℝ) = _
    unfold isolatorInverse inverseWithTest
    split
    · rename_i hz
      change (compareIsolators C A a (constantIsolator C 0)).val = .eq at hz
      have he := (compareIsolators_exact C A a (constantIsolator C 0)).2.1.mp hz
      rw [he, constantIsolator_exact]
      simp
    · exact congrArg Subtype.val (operateIsolators_exact C A .inv a a _)
  · intro a b
    exact (compareIsolators_exact C A a b).1
  · intro a b
    exact (compareIsolators_exact C A a b).2.1.trans Subtype.val_injective.eq_iff.symm

/-- A coordinate is supplied to the sample verifier only after the rational
isolator checks succeed. -/
private def validatedReader {K : Type} [Field K] [LinearOrder K]
    (C : RationalContext K) (valid : RawCode C → Prop)
    (sound : ∀ c, acceptsCoordinate C c = true → valid (encodeCoordinate C c)) :
    RawCoordinate → Option {c // valid c} :=
  fun c => if h : acceptsCoordinate C c = true
    then some ⟨encodeCoordinate C c, sound c h⟩ else none

/-- Assemble the verifier's finite operations from the rational isolator
arithmetic supplied by C05-06. -/
noncomputable def algebraicBackend (C : RationalContext rationalSubfield) (A : Algorithms C) :
    Backend where
  Code := ValidIsolator C
  ops := isolatorOps C A
  read := validatedReader C (CodeValid C)
    (fun c h => (GEO02_C05_06_Compare.validationExact C (encodeCoordinate C c)).mp h)

noncomputable def algebraicBackend_exact (C : RationalContext rationalSubfield) (A : Algorithms C) :
    (algebraicBackend C A).Exact where
  value := isolatorValue C
  ops := isolatorOps_exact C A
  read := by
    intro c x
    change _ ↔ ∃ k : ValidIsolator C, validatedReader C (CodeValid C) _ c = some k ∧ _
    unfold validatedReader
    by_cases hc : acceptsCoordinate C c = true
    · rw [dite_eq_left hc]
      have hv := (GEO02_C05_06_Compare.validationExact C (encodeCoordinate C c)).mp hc
      simp only [Option.some.injEq, exists_eq_left']
      rw [← coordinate_represents C c hv x]
      exact ⟨isolatorValue_unique C ⟨_, hv⟩, fun h =>
        h ▸ isolatorValue_represents C ⟨encodeCoordinate C c, hv⟩⟩
    · simp only [dite_eq_right hc, reduceCtorEq, false_and, exists_false]
      exact ⟨fun h => hc ((acceptsCoordinate_exact C c).mpr ⟨x, h⟩), False.elim⟩

theorem backendExists : BackendExists := by
  obtain ⟨C, ⟨A⟩, _⟩ := GEO02_C05_06.exactArithmetic
  exact ⟨algebraicBackend C A, ⟨algebraicBackend_exact C A⟩⟩


/-- Conversion from the shared prenex interface preserves the quantified suffix. -/
theorem schedule_ofPrefix_formula {m n : ℕ} (matrix : Formula ℚ m)
    (pre : Specs.CAD.Truth.Prefix m n) :
    (Schedule.ofPrefix matrix pre).formula = some (pre.formula matrix) := by
  induction pre with
  | done => rfl
  | step q rest ih => cases q <;> simp [Schedule.ofPrefix, Schedule.formula, Specs.CAD.Truth.Prefix.formula, ih]

private theorem schedule_ofPrefix_wellFormed {m n : ℕ} (matrix : Formula ℚ m)
    (h : matrix.IsQF) (pre : Specs.CAD.Truth.Prefix m n) (free : Bool) :
    (Schedule.ofPrefix matrix pre).WellFormed free := by
  induction pre generalizing free with
  | done => exact h
  | step q rest ih => exact ih false

private theorem addFreeLevels_wellFormed (n : ℕ) (schedule : Schedule n)
    (h : schedule.WellFormed true) :
    (Schedule.addFreeLevels n schedule).WellFormed true := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.step none schedule) ⟨rfl, h⟩

/-- Check a proposed tree for a prenex formula using the matrix arity and
quantifier prefix to determine all the projection levels, starting at dimension zero. -/
def verifyPrenex {m n : ℕ}
    (B : Backend) (pre : Specs.CAD.Truth.Prefix m n)
    (matrix : Formula ℚ m) (tree : RawTree 0) : Bool :=
  verify B (Schedule.addFreeLevels n (Schedule.ofPrefix matrix pre)) tree

theorem verifyPrenex_exact {m n : ℕ} (B : Backend) (hB : B.Exact)
    (pre : Specs.CAD.Truth.Prefix m n) (matrix : Formula ℚ m) (hm : matrix.IsQF)
    (tree : RawTree 0) :
    let s := Schedule.addFreeLevels n (Schedule.ofPrefix matrix pre)
    verifyPrenex B pre matrix tree = true ↔
      Interprets s tree s.family (_root_.Specs.JointGeometry.GEO13_Cylinders.pointCell ℝ) Fin.elim0 := by
  intro s
  exact (verification B hB s tree).trans
    (and_iff_right (addFreeLevels_wellFormed n _ (schedule_ofPrefix_wellFormed matrix hm pre true)))


end JointGeometry.CAD.Verify
