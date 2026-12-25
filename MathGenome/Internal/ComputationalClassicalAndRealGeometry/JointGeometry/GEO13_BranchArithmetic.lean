import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BranchArithmetic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SignTests
import Mathlib.Basic.Sign.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13.BranchArithmetic

open Specs.JointGeometry.GEO13_BranchArithmetic
open Polynomial
open scoped BigOperators

universe u v

abbrev compileSyntax : compileSyntaxType.{u} := @Program.compileSyntax
abbrev degreeProgram : degreeProgramType := @Specs.JointGeometry.GEO13_BranchArithmetic.degreeProgram
abbrev productCoefficients : productCoefficientsType := @Specs.JointGeometry.GEO13_BranchArithmetic.productCoefficients
abbrev squarefreeProgram : squarefreeProgramType := @Specs.JointGeometry.GEO13_BranchArithmetic.squarefreeProgram
abbrev preprocessingSyntax : preprocessingSyntaxType := Specs.JointGeometry.GEO13_BranchArithmetic.preprocessingSyntax

private theorem fraction_correct {n : ℕ} {F : Type v} [Field F]
    (x : Fin n → F) (e : Expr n) (he : e.Safe x) :
    let E := MvPolynomial.eval₂Hom (Int.castRingHom F) x
    E e.fraction.2.denote ≠ 0 ∧ e.eval x = E e.fraction.1.denote / E e.fraction.2.denote := by
  induction e with
  | input i => simp [Expr.eval, Expr.fraction, PolyExpr.denote]
  | int a => simp [Expr.eval, Expr.fraction, PolyExpr.denote]
  | add a b ha hb =>
      obtain ⟨ha₀, ha₁⟩ := ha he.1
      obtain ⟨hb₀, hb₁⟩ := hb he.2
      simp only [Expr.fraction, PolyExpr.denote, map_mul, map_add, Expr.eval]
      exact ⟨mul_ne_zero ha₀ hb₀, by rw [ha₁, hb₁]; field_simp⟩
  | sub a b ha hb =>
      obtain ⟨ha₀, ha₁⟩ := ha he.1
      obtain ⟨hb₀, hb₁⟩ := hb he.2
      simp only [Expr.fraction, PolyExpr.denote, map_mul, map_sub, Expr.eval]
      exact ⟨mul_ne_zero ha₀ hb₀, by rw [ha₁, hb₁]; field_simp⟩
  | mul a b ha hb =>
      obtain ⟨ha₀, ha₁⟩ := ha he.1
      obtain ⟨hb₀, hb₁⟩ := hb he.2
      simp only [Expr.fraction, PolyExpr.denote, map_mul, Expr.eval]
      exact ⟨mul_ne_zero ha₀ hb₀, by rw [ha₁, hb₁, div_mul_div_comm]⟩
  | div a b ha hb =>
      obtain ⟨ha₀, ha₁⟩ := ha he.1
      obtain ⟨hb₀, hb₁⟩ := hb he.2.1
      have hnum : MvPolynomial.eval₂Hom (Int.castRingHom F) x b.fraction.1.denote ≠ 0 :=
        fun h => he.2.2 (by simp [hb₁, h])
      simp only [Expr.fraction, PolyExpr.denote, map_mul, Expr.eval]
      exact ⟨mul_ne_zero ha₀ hnum, by rw [ha₁, hb₁]; field_simp⟩

private theorem sign_div_eq_sign_mul {F : Type v} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (a b : F) (hb : b ≠ 0) :
    SignType.sign (a / b) = SignType.sign (a * b) := by
  have hp : 0 < b * b := mul_self_pos.mpr hb
  have h : (a / b) * (b * b) = a * b := by rw [← mul_assoc, div_mul_cancel₀ _ hb]
  rw [← h, sign_mul, sign_pos hp, mul_one]

theorem compile_correct : compileCorrectStatement.{u,v} := by
  intro n α F _ _ _ x t
  induction t with
  | leaf a => intro _; rfl
  | test e l z r hl hz hr =>
      intro h
      have hf := fraction_correct x e h.1
      let E := MvPolynomial.eval₂Hom (Int.castRingHom F) x
      change E e.fraction.2.denote ≠ 0 ∧ e.eval x =
        E e.fraction.1.denote / E e.fraction.2.denote at hf
      have hs : SignType.sign (E (e.fraction.1.denote * e.fraction.2.denote)) =
          SignType.sign (e.eval x) := by
        rw [map_mul, hf.2, sign_div_eq_sign_mul _ _ hf.1]
      simp only [Program.compile, Program.compileSyntax, PolynomialTree.denote, PolyExpr.denote,
        Specs.JointGeometry.GEO13_SignTests.SignTestTree.eval]
      change (match SignType.sign (E (e.fraction.1.denote * e.fraction.2.denote)) with
        | .neg => (l.compile).eval x
        | .zero => (z.compile).eval x
        | .pos => (r.compile).eval x) = _
      rw [hs]
      simp only [Program.eval, Program.Safe] at h ⊢
      cases hs : SignType.sign (e.eval x) <;> simp only [hs] at h ⊢ <;>
        first | exact hl h.2 | exact hz h.2 | exact hr h.2

private theorem safe_bind {n : ℕ} {α : Type u} {β : Type v}
    {F : Type*} [Field F] [LinearOrder F] (x : Fin n → F)
    (t : Program n α) (f : α → Program n β) (P : α → Prop) (Q : β → Prop)
    (ht : t.Safe x P) (hf : ∀ a, P a → (f a).Safe x Q) :
    (t.bind f).Safe x Q := by
  induction t with
  | leaf a => exact hf a ht
  | test e l z r hl hz hr =>
      simp only [Program.bind, Program.Safe] at ht ⊢
      refine ⟨ht.1, ?_⟩
      cases hs : SignType.sign (e.eval x) <;> simp only [hs] at * <;> first | exact hl ht.2 | exact hz ht.2 | exact hr ht.2

private theorem safe_result {n : ℕ} {α : Type u} {F : Type v}
    [Field F] [LinearOrder F] {x : Fin n → F} {P : α → Prop}
    (t : Program n α) (h : t.Safe x P) : P (t.eval x) := by
  induction t with
  | leaf a => exact h
  | test e l z r hl hz hr =>
      simp only [Program.eval, Program.Safe] at h ⊢
      cases hs : SignType.sign (e.eval x) <;> simp only [hs] at * <;> first | exact hl h.2 | exact hz h.2 | exact hr h.2

private theorem safe_mono {n : ℕ} {α : Type u} {F : Type v}
    [Field F] [LinearOrder F] {x : Fin n → F} {P Q : α → Prop}
    (t : Program n α) (h : t.Safe x P) (hPQ : ∀ a, P a → Q a) : t.Safe x Q := by
  induction t with
  | leaf a => exact hPQ a h
  | test e l z r hl hz hr =>
      simp only [Program.Safe] at h ⊢
      refine ⟨h.1, ?_⟩
      cases hs : SignType.sign (e.eval x) <;> simp only [hs] at * <;> first | exact hl h.2 | exact hz h.2 | exact hr h.2

private theorem depth_bind {n : ℕ} {α : Type u} {β : Type v}
    (t : Program n α) (f : α → Program n β) (B : ℕ)
    (h : ∀ a, (f a).depth ≤ B) : (t.bind f).depth ≤ t.depth + B := by
  induction t with
  | leaf a => simpa [Program.bind, Program.depth] using h a
  | test e l z r hl hz hr =>
      simp only [Program.bind, Program.depth]
      omega

private theorem degree_safe {n : ℕ} {F : Type v} [Field F] [LinearOrder F]
    (x : Fin n → F) (a : Coefficients n) (D : ℕ) (p : F[X])
    (ha : a.Rep x p) (hp : p.degree ≤ D) :
    (degreeProgram a D).Safe x (fun d => (d : WithBot ℕ) = p.degree) := by
  induction D with
  | zero =>
      change (Specs.JointGeometry.GEO13_BranchArithmetic.degreeProgram a 0).Safe x _
      simp only [Specs.JointGeometry.GEO13_BranchArithmetic.degreeProgram, Program.Safe]
      refine ⟨(ha 0).1, ?_⟩
      rw [(ha 0).2]
      have hnonzero (h : p.coeff 0 ≠ 0) : (some 0 : WithBot ℕ) = p.degree :=
        (degree_eq_of_le_of_coeff_ne_zero hp h).symm
      cases hs : SignType.sign (p.coeff 0) with
      | neg => exact hnonzero (sign_ne_zero.mp (by rw [hs]; decide))
      | pos => exact hnonzero (sign_ne_zero.mp (by rw [hs]; decide))
      | zero =>
          change (⊥ : WithBot ℕ) = p.degree
          symm
          rw [degree_eq_bot]
          ext i
          obtain rfl | h := Nat.eq_zero_or_pos i
          · simpa using (sign_eq_zero_iff.mp (show SignType.sign (p.coeff 0) = 0 by exact hs))
          · simpa using (degree_le_iff_coeff_zero p 0).mp hp i (by exact_mod_cast h)
  | succ d ih =>
      change (Specs.JointGeometry.GEO13_BranchArithmetic.degreeProgram a (d + 1)).Safe x _
      simp only [Specs.JointGeometry.GEO13_BranchArithmetic.degreeProgram, Program.Safe]
      refine ⟨(ha (d + 1)).1, ?_⟩
      rw [(ha (d + 1)).2]
      have hnonzero (h : p.coeff (d + 1) ≠ 0) : (some (d + 1) : WithBot ℕ) = p.degree :=
        (degree_eq_of_le_of_coeff_ne_zero hp h).symm
      cases hs : SignType.sign (p.coeff (d + 1)) with
      | neg => exact hnonzero (sign_ne_zero.mp (by rw [hs]; decide))
      | pos => exact hnonzero (sign_ne_zero.mp (by rw [hs]; decide))
      | zero =>
          apply ih
          apply (degree_le_iff_coeff_zero p d).mpr
          intro i hi
          have hi' : d < i := WithBot.coe_lt_coe.mp hi
          by_cases h : i = d + 1
          · subst i; exact sign_eq_zero_iff.mp (by rw [hs]; rfl)
          · exact (degree_le_iff_coeff_zero p (↑(d + 1))).mp hp i
              (WithBot.coe_lt_coe.mpr (show d + 1 < i by omega))

private theorem degree_depth {n : ℕ} (a : Coefficients n) (D : ℕ) :
    (degreeProgram a D).depth ≤ D + 1 := by
  induction D with
  | zero => rfl
  | succ d ih =>
      change 1 + max 0 (max (degreeProgram a d).depth 0) ≤ d + 1 + 1
      omega

theorem degreeProgram_correct : degreeProgramStatement.{v} := by
  intro n F _ _ x a D p ha hp
  exact ⟨degree_safe x a D p ha hp, degree_depth a D⟩

private theorem fold_add_rep {n : ℕ} {F : Type v} [Field F] (x : Fin n → F)
    (l : List (Expr n)) (h : ∀ e ∈ l, e.Safe x) :
    (l.foldr Expr.add (.int 0)).Safe x ∧
      (l.foldr Expr.add (.int 0)).eval x = (l.map (Expr.eval x)).sum := by
  induction l with
  | nil => simp [Expr.eval, Expr.Safe]
  | cons e l ih =>
      obtain ⟨h₁, h₂⟩ := ih fun z hz => h z (by simp [hz])
      simp [Expr.eval, Expr.Safe, h e (by simp), h₁, h₂]

theorem productCoefficients_correct : productCoefficientsStatement.{v} := by
  intro n F _ x factors h
  induction factors with
  | nil =>
      intro i
      simp [Specs.JointGeometry.GEO13_BranchArithmetic.productCoefficients,
        Expr.eval, Expr.Safe, coeff_one]
  | cons f fs ih =>
      have hf := h f (by simp)
      have hr := ih fun z hz => h z (by simp [hz])
      intro i
      simp only [List.map_cons, List.prod_cons,
        Specs.JointGeometry.GEO13_BranchArithmetic.productCoefficients]
      obtain ⟨h₁, h₂⟩ := fold_add_rep x
        ((List.range (i + 1)).map fun j => (f.1 j).mul
          (Specs.JointGeometry.GEO13_BranchArithmetic.productCoefficients (fs.map Prod.fst) (i - j))) (fun e he => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
        exact ⟨(hf j).1, (hr (i - j)).1⟩)
      refine ⟨h₁, h₂.trans ?_⟩
      simp only [List.map_map]
      have hh (j : ℕ) :
          ((f.1 j).mul (Specs.JointGeometry.GEO13_BranchArithmetic.productCoefficients
            (fs.map Prod.fst) (i - j))).eval x = f.2.coeff j * (fs.map Prod.snd).prod.coeff (i - j) :=
        congrArg₂ (· * ·) (hf j).2 (hr (i - j)).2
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
      congr 1
      apply List.map_congr_left
      intro j _
      exact hh j

private theorem coeff_mul_monomial_at {F : Type v} [Field F] (b : F[X]) (i k : ℕ) (c : F) :
    (b * monomial k c).coeff i = if k ≤ i then b.coeff (i - k) * c else 0 := by
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow']
  split <;> simp [coeff_mul_C]

private theorem divide_loop_rep {n : ℕ} {F : Type v} [Field F]
    (x : Fin n → F) (b : Coefficients n) (d : ℕ) (q : F[X]) (hb : b.Rep x q)
    (hd : q.degree = d) (k : ℕ) (a : Coefficients n) (p : F[X]) (ha : a.Rep x p)
    (hp : p.degree < ↑(d + k)) :
    let out := divideLoop b d k a
    ∃ s r : F[X], out.1.Rep x s ∧ out.2.Rep x r ∧ q * s + r = p ∧ r.degree < q.degree := by
  have hn : q ≠ 0 := fun h => by simp [h] at hd
  have hl : q.coeff d ≠ 0 := by
    have hnd : q.natDegree = d := natDegree_eq_of_degree_eq_some hd
    rw [← hnd, ← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hn
  induction k generalizing a p with
  | zero =>
      exact ⟨0, p, fun i => by simp [divideLoop, Expr.Safe, Expr.eval], ha,
        by simp, by simpa [hd] using hp⟩
  | succ k ih =>
      let c := p.coeff (d + k) / q.coeff d
      let m : F[X] := monomial k c
      let h : Expr n := (a (d + k)).div (b d)
      let reduced : Coefficients n := fun i =>
        (a i).sub (if k ≤ i then (b (i - k)).mul h else .int 0)
      have hs : h.Safe x := ⟨(ha _).1, (hb _).1, by rw [(hb _).2]; exact hl⟩
      have he : h.eval x = c := by simp [h, c, Expr.eval, (ha _).2, (hb _).2]
      have hrep : reduced.Rep x (p - q * m) := by
        intro i
        simp only [reduced, Expr.Safe, Expr.eval, (ha i).2, coeff_sub, m, coeff_mul_monomial_at]
        split_ifs <;> simp [Expr.Safe, Expr.eval, (ha i).1, (hb _).1, (hb _).2, hs, he]
      have hp' : (p - q * m).degree < ↑(d + k) := by
        rw [degree_lt_iff_coeff_zero]
        intro i hi
        dsimp only [m]
        rw [coeff_sub, coeff_mul_monomial_at, ite_eq_left (by omega)]
        by_cases htop : i = d + k
        · subst i
          simp [c, show d + k - k = d by omega, mul_div_cancel₀ _ hl]
        · have hpi : p.coeff i = 0 :=
            (degree_lt_iff_coeff_zero p (d + (k + 1))).mp hp i (by omega)
          have hqi : q.coeff (i - k) = 0 :=
            (degree_le_iff_coeff_zero q d).mp hd.le _ (WithBot.coe_lt_coe.mpr (show d < i - k by omega))
          rw [hpi, hqi, zero_mul, sub_zero]
      obtain ⟨s, r, hsr, hrr, heq, hlt⟩ := ih reduced (p - q * m) hrep hp'
      refine ⟨s + m, r, ?_, hrr, ?_, hlt⟩
      · intro i
        change (Expr.add ((divideLoop b d k reduced).1 i)
          (if i = k then h else .int 0)).Safe x ∧
          (Expr.add ((divideLoop b d k reduced).1 i)
          (if i = k then h else .int 0)).eval x = (s + m).coeff i
        simp only [Expr.Safe, Expr.eval, (hsr i).1, (hsr i).2, coeff_add, m, coeff_monomial]
        by_cases hi : i = k
        · subst i; simp [hs, he]
        · simp [hi, Ne.symm hi, Expr.Safe, Expr.eval]
      · rw [mul_add, add_right_comm, heq, sub_add_cancel]

private theorem div_mod_unique {F : Type v} [Field F] {p q s r : F[X]}
    (hq : q ≠ 0) (he : q * s + r = p) (hr : r.degree < q.degree) :
    s = p / q ∧ r = p % q := by
  have he' := EuclideanDomain.quotient_mul_add_remainder_eq p q
  change q * (p / q) + p % q = p at he'
  have h : q * (s - p / q) = p % q - r := by
    apply eq_of_sub_eq_zero
    calc
      _ = (q * s + r) - (q * (p / q) + p % q) := by ring
      _ = 0 := by rw [he, he', sub_self]
  have hzero : s - p / q = 0 := by
    by_contra hn
    have hle : q.degree ≤ (q * (s - p / q)).degree := degree_le_mul_left _ hn
    have hlt : (p % q - r).degree < q.degree :=
      (degree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨degree_mod_lt p hq, hr⟩)
    exact (not_lt_of_ge (h ▸ hle)) hlt
  have hs := sub_eq_zero.mp hzero
  refine ⟨hs, ?_⟩
  exact add_left_cancel ((congrArg (fun z => q * z + r) hs).symm.trans (he.trans he'.symm))

private theorem divide_rep {n : ℕ} {F : Type v} [Field F]
    (x : Fin n → F) (a b : Coefficients n) (D d : ℕ) (p q : F[X])
    (ha : a.Rep x p) (hb : b.Rep x q) (hp : p.degree ≤ D) (hd : q.degree = d) :
    (divide a b D d).1.Rep x (p / q) ∧ (divide a b D d).2.Rep x (p % q) := by
  have htop : D < d + (D + 1 - d) := by omega
  obtain ⟨s, r, hs, hr, he, hlt⟩ := divide_loop_rep x b d q hb hd _ a p ha
    (hp.trans_lt (WithBot.coe_lt_coe.mpr htop))
  have hq : q ≠ 0 := fun he => by simp [he] at hd
  obtain ⟨rfl, rfl⟩ := div_mod_unique hq he hlt
  exact ⟨hs, hr⟩

private theorem derivative_rep {n : ℕ} {F : Type v} [Field F] (x : Fin n → F)
    {a : Coefficients n} {p : F[X]} (h : a.Rep x p) :
    (derivativeCoefficients a).Rep x p.derivative := by
  intro i
  exact ⟨⟨(h _).1, trivial⟩, by simp [derivativeCoefficients, Expr.eval, coeff_derivative, (h _).2]⟩

private theorem gcd_safe {n : ℕ} {F : Type v} [Field F] [LinearOrder F] [DecidableEq F]
    (x : Fin n → F) (D k : ℕ) (a b : Coefficients n) (p q : F[X])
    (ha : a.Rep x p) (hb : b.Rep x q)
    (hp : p.degree ≤ D) (hq : q.degree ≤ D) (hk : q.degree < (k : WithBot ℕ)) :
    (gcdProgram D k a b).Safe x (fun g => g.Rep x (EuclideanDomain.gcd q p)) := by
  induction k generalizing a b p q with
  | zero =>
      have hz : q = 0 := by
        ext i
        simpa using (degree_lt_iff_coeff_zero q 0).mp hk i (Nat.zero_le i)
      simpa [gcdProgram, Program.Safe, hz] using ha
  | succ k ih =>
      simp only [gcdProgram]
      apply safe_bind x _ _ _ _ (degree_safe x b D q hb hq)
      intro d hd
      cases d with
      | bot =>
          have hz : q = 0 := degree_eq_bot.mp hd.symm
          simpa [Program.Safe, hz] using ha
      | coe d =>
          have hd' : q.degree = (d : WithBot ℕ) := hd.symm
          clear hd
          have hn : q ≠ 0 := fun h => by simp [h] at hd'
          have hr := (divide_rep x a b D d p q ha hb hp hd').2
          have hlt := degree_mod_lt p hn
          have hdk : d ≤ k :=
            Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp (by rwa [hd'] at hk))
          rw [EuclideanDomain.gcd_val q p]
          exact ih b _ q _ hb hr hq (hlt.le.trans hq)
            (hlt.trans_le (hd'.symm ▸ WithBot.coe_le_coe.mpr hdk))

private theorem gcd_depth {n : ℕ} (D k : ℕ) (a b : Coefficients n) :
    (gcdProgram D k a b).depth ≤ k * (D + 1) := by
  induction k generalizing a b with
  | zero => simp [gcdProgram, Program.depth]
  | succ k ih =>
      simp only [gcdProgram]
      apply (depth_bind _ _ (k * (D + 1)) ?_).trans
      · rw [Nat.succ_mul, Nat.add_comm (k * (D + 1))]
        exact Nat.add_le_add_right (degree_depth b D) _
      · intro d
        cases d with
        | none => exact Nat.zero_le _
        | some d => exact ih _ _

private theorem squarefree_quotient_over_closed {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [DecidableEq K] (p : K[X]) (hp : p ≠ 0) :
    (p / EuclideanDomain.gcd p.derivative p).Separable := by
  let g := EuclideanDomain.gcd p.derivative p
  let q := p / g
  have hg : g ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right p.derivative p))
  have he : g * q = p := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right _ _)
  have hq : q ≠ 0 := fun h => hp (by rw [h, mul_zero] at he; exact he.symm)
  change q.Separable
  rw [← nodup_roots_iff_of_splits hq (IsAlgClosed.splits q), Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  have hmul : p.rootMultiplicity a = g.rootMultiplicity a + q.rootMultiplicity a := by
    rw [← he, rootMultiplicity_mul (he.symm ▸ hp)]
  by_cases ha : p.IsRoot a
  · have hp' : p.derivative ≠ 0 := by
      intro hh
      have heq := eq_C_of_derivative_eq_zero hh
      have hc : p.coeff 0 ≠ 0 := fun h => hp (by simpa [h] using heq)
      exact not_isRoot_C _ _ hc (heq ▸ ha)
    have hder := derivative_rootMultiplicity_of_root ha
    have hdiv : (X - C a) ^ (p.rootMultiplicity a - 1) ∣ g := by
      apply EuclideanDomain.dvd_gcd
      · exact (le_rootMultiplicity_iff hp').mp hder.ge
      · exact (le_rootMultiplicity_iff hp).mp (Nat.sub_le ..)
    have hle := (le_rootMultiplicity_iff hg).mpr hdiv
    omega
  · have hz := rootMultiplicity_eq_zero ha
    omega

private theorem squarefree_part_properties {F : Type v} [Field F] [CharZero F] [DecidableEq F]
    (p : F[X]) (hp : p ≠ 0) :
    (monicSquarefreePart p).Monic ∧ Squarefree (monicSquarefreePart p) ∧
      ∀ t : F, (monicSquarefreePart p).IsRoot t ↔ p.IsRoot t := by
  let g := EuclideanDomain.gcd p.derivative p
  let q := p / g
  have hg : g ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right p.derivative p))
  have he : g * q = p := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right _ _)
  have hq : q ≠ 0 := fun h => hp (by rw [h, mul_zero] at he; exact he.symm)
  have hl : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hs : Squarefree q := by
    let f := algebraMap F (AlgebraicClosure F)
    let : DecidableEq (AlgebraicClosure F) := Classical.decEq _
    apply Separable.squarefree
    apply (separable_map f).mp
    have hmap : q.map f = p.map f /
        EuclideanDomain.gcd (p.map f).derivative (p.map f) := by
      simp only [q, g, Polynomial.map_div, derivative_map, gcd_map]
    rw [hmap]
    exact squarefree_quotient_over_closed _ (map_ne_zero hp)
  change (q * C q.leadingCoeff⁻¹).Monic ∧ Squarefree (q * C q.leadingCoeff⁻¹) ∧ _
  refine ⟨monic_mul_C_of_leadingCoeff_mul_eq_one (mul_inv_cancel₀ hl), ?_, ?_⟩
  · exact (associated_mul_unit_right q _ (isUnit_C.mpr (inv_ne_zero hl).isUnit)).squarefree_iff.mp hs
  · intro t
    change (q * C q.leadingCoeff⁻¹).eval t = 0 ↔ p.eval t = 0
    rw [eval_mul, eval_C, mul_eq_zero]
    simp only [inv_ne_zero hl, or_false]
    constructor
    · intro h
      rw [← he, eval_mul, h, mul_zero]
    · intro h
      apply isRoot_of_isRoot_of_dvd_derivative_mul hp _ (a := t) h
      obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left p.derivative p
      refine ⟨r, ?_⟩
      change p.derivative = g * r at hr
      rw [hr, ← he]
      ring

private theorem coeff_asPolynomial {n : ℕ} {F : Type v} [Field F]
    (x : Fin n → F) (a : List (Expr n)) (i : ℕ) :
    (asPolynomial x a).coeff i = (fromList a i).eval x := by
  simp only [asPolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · have hz : a[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
    simp [fromList, hz, Expr.eval]

private theorem fromList_rep {n : ℕ} {F : Type v} [Field F]
    (x : Fin n → F) (a : List (Expr n)) (ha : ∀ e ∈ a, e.Safe x) :
    (fromList a).Rep x (asPolynomial x a) := by
  intro i
  refine ⟨?_, (coeff_asPolynomial x a i).symm⟩
  unfold fromList
  cases h : a[i]? with
  | none => trivial
  | some e => exact ha e (List.mem_of_getElem? h)

private theorem normalized_list {n : ℕ} {F : Type v} [Field F]
    (x : Fin n → F) (a : Coefficients n) (q : F[X]) (e : ℕ)
    (ha : a.Rep x q) (hq : q.degree = e) :
    let out := (List.range (e + 1)).map fun i => (a i).div (a e)
    (∀ z ∈ out, z.Safe x) ∧ asPolynomial x out = q * C q.leadingCoeff⁻¹ := by
  have hn : q ≠ 0 := fun h => by simp [h] at hq
  have hd : q.natDegree = e := natDegree_eq_of_degree_eq_some hq
  have hl : q.coeff e = q.leadingCoeff := by rw [← hd, leadingCoeff]
  have hd0 : (a e).eval x ≠ 0 := by rw [(ha _).2, hl]; exact leadingCoeff_ne_zero.mpr hn
  dsimp
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨(ha _).1, (ha _).1, hd0⟩
  · ext i
    rw [coeff_asPolynomial, coeff_mul_C]
    unfold fromList
    rw [List.getElem?_map]
    by_cases hi : i < e + 1
    · rw [List.getElem?_range hi]
      simp [Expr.eval, (ha _).2, hl, div_eq_mul_inv]
    · have hzero : q.coeff i = 0 :=
        (degree_le_iff_coeff_zero q e).mp hq.le _ (WithBot.coe_lt_coe.mpr (show e < i by omega))
      have hget : (List.range (e + 1))[i]? = none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
      rw [hget]
      simp [Expr.eval, hzero]

private theorem squarefree_depth {n : ℕ} (a : Coefficients n) (D : ℕ) :
    (squarefreeProgram a D).depth ≤ (D + 3) * (D + 1) := by
  change (Specs.JointGeometry.GEO13_BranchArithmetic.squarefreeProgram a D).depth ≤ _
  unfold Specs.JointGeometry.GEO13_BranchArithmetic.squarefreeProgram
  apply (depth_bind _ _ (2 * (D + 1)) ?_).trans
  · rw [show D + 3 = D + 1 + 2 by omega, Nat.add_mul]
    exact Nat.add_le_add_right (gcd_depth _ _ _ _) _
  · intro g
    apply (depth_bind _ _ (D + 1) ?_).trans
    · simpa [two_mul] using Nat.add_le_add_right (degree_depth g D) (D + 1)
    · intro d
      rcases d with _ | d
      · exact Nat.zero_le _
      · apply (depth_bind _ _ 0 (fun e => by cases e <;> rfl)).trans
        simpa using degree_depth (divide a g D d).1 D

theorem squarefreeProgram_correct : squarefreeProgramStatement.{v} := by
  intro n F _ _ _ _ x a D p ha hp
  refine ⟨?_, squarefree_depth a D⟩
  let G := EuclideanDomain.gcd p.derivative p
  have hgD : G.degree ≤ D := by
    by_cases hz : p = 0
    · simp [G, hz]
    · exact (degree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _) hz).trans hp
  unfold Specs.JointGeometry.GEO13_BranchArithmetic.squarefreeProgram
  apply safe_bind x _ _ _ _ (gcd_safe x D (D + 1) a (derivativeCoefficients a) p p.derivative
    ha (derivative_rep x ha) hp (degree_derivative_le.trans hp)
    (degree_derivative_le.trans_lt (hp.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self D)))))
  intro g hg
  apply safe_bind x _ _ _ _ (degree_safe x g D G hg hgD)
  intro d hd
  cases d with
  | bot =>
      have hG : G = 0 := degree_eq_bot.mp hd.symm
      have hP : p = 0 := zero_dvd_iff.mp (hG ▸ (EuclideanDomain.gcd_dvd_right p.derivative p : G ∣ p))
      simp [Program.Safe, hP]
  | coe d =>
      have hGd : G.degree = (d : WithBot ℕ) := hd.symm
      have hG : G ≠ 0 := fun h => by simp [h] at hGd
      have hP : p ≠ 0 := fun h => hG (by simp [G, h])
      let Q := p / G
      let q := (divide a g D d).1
      have hq : q.Rep x Q := (divide_rep x a g D d p G ha hg hp hGd).1
      have hQ : Q ≠ 0 := by
        have he : G * Q = p := EuclideanDomain.mul_div_cancel' hG (EuclideanDomain.gcd_dvd_right _ _)
        intro h
        exact hP (by rw [h, mul_zero] at he; exact he.symm)
      apply safe_bind x _ _ _ _ (degree_safe x q D Q hq ((degree_div_le _ _).trans hp))
      intro e he
      cases e with
      | bot => exact (hQ (degree_eq_bot.mp he.symm)).elim
      | coe e =>
          obtain ⟨hs, heq⟩ := normalized_list x q Q e hq he.symm
          refine ⟨hs, fun h => (hP h).elim, fun _ => ⟨heq, ?_⟩⟩
          rw [heq]
          exact squarefree_part_properties p hP

private theorem degree_asPolynomial {n : ℕ} {F : Type v} [Field F]
    (x : Fin n → F) (a : List (Expr n)) :
    (asPolynomial x a).degree ≤ (a.length - 1 : ℕ) := by
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro i hi
  have hi' : a.length - 1 < i := WithBot.coe_lt_coe.mp hi
  have hz : a[i]? = none := List.getElem?_eq_none (by omega)
  simp [coeff_asPolynomial, fromList, hz, Expr.eval]

private theorem inputBlocks_lengths (bounds : List ℕ) :
    (inputBlocks bounds).map List.length = bounds.map (· + 1) := by
  suffices h : ∀ (offset : ℕ) (ds : List ℕ),
      (inputBlocks.go bounds offset ds).map List.length = ds.map (· + 1) by
    exact h 0 bounds
  intro offset ds
  induction ds generalizing offset with
  | nil => rfl
  | cons d ds ih => simp [inputBlocks.go, ih]

private theorem inputBlocks_safe {F : Type v} [Field F] (bounds : List ℕ)
    (x : Fin (inputCount bounds) → F) :
    ∀ a ∈ inputBlocks bounds, ∀ e ∈ a, e.Safe x := by
  suffices h : ∀ (offset : ℕ) (ds : List ℕ),
      ∀ a ∈ inputBlocks.go bounds offset ds, ∀ e ∈ a, e.Safe x by
    exact h 0 bounds
  intro offset ds
  induction ds generalizing offset with
  | nil => simp [inputBlocks.go]
  | cons d ds ih =>
      intro a ha e he
      simp only [inputBlocks.go, List.mem_cons] at ha
      rcases ha with rfl | ha
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
        split <;> trivial
      · exact ih _ a ha e he

private theorem discard_safe {n : ℕ} {F : Type v}
    [Field F] [LinearOrder F] [DecidableEq F] (x : Fin n → F) (D : ℕ)
    (ls : List (List (Expr n)))
    (hs : ∀ a ∈ ls, ∀ e ∈ a, e.Safe x)
    (hd : ∀ a ∈ ls, (asPolynomial x a).degree ≤ D) :
    (nonzeroProductProgram D ls).Safe x
      (fun factors => factors = ((ls.filter (asPolynomial x · ≠ 0)).map fromList)) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
      simp only [nonzeroProductProgram]
      apply safe_bind x _ _ _ _ (degree_safe x (fromList a) D (asPolynomial x a)
        (fromList_rep x a (hs a (List.mem_cons_self ..))) (hd a (List.mem_cons_self ..)))
      intro d hed
      apply safe_bind x _ _ _ _ (ih
        (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun z hz => hd z (List.mem_cons_of_mem _ hz)))
      intro tail ht
      cases d with
      | bot =>
          have hzero := degree_eq_bot.mp hed.symm
          have hb : (⊥ : WithBot ℕ).isSome = false := rfl
          simp [Program.Safe, hzero, ht, hb]
      | coe d =>
          have hne : asPolynomial x a ≠ 0 := fun h => by simp [h] at hed
          simp [Program.Safe, hne, ht]
          rfl

private theorem filtered_product_degree {n : ℕ} {F : Type v} [Field F] [DecidableEq F]
    (x : Fin n → F) (ls : List (List (Expr n))) :
    let polys := (ls.map (asPolynomial x)).filter (· ≠ 0)
    polys.prod ≠ 0 ∧ polys.prod.natDegree ≤ (ls.map (fun a => a.length - 1)).sum := by
  induction ls with
  | nil => simp
  | cons a as ih =>
      have ha : (asPolynomial x a).natDegree ≤ a.length - 1 :=
        natDegree_le_iff_degree_le.mpr (degree_asPolynomial x a)
      by_cases h : asPolynomial x a = 0
      · have hh : ¬(decide (asPolynomial x a ≠ 0) : Bool) := by simp [h]
        simp only [List.map_cons, List.filter_cons_of_neg (p := fun z : F[X] => decide (z ≠ 0)) hh, List.sum_cons]
        exact ⟨ih.1, ih.2.trans (Nat.le_add_left ..)⟩
      · have hh : (decide (asPolynomial x a ≠ 0) : Bool) := decide_eq_true h
        simp only [List.map_cons, List.filter_cons_of_pos (p := fun z : F[X] => decide (z ≠ 0)) hh, List.prod_cons, List.sum_cons]
        refine ⟨mul_ne_zero h ih.1, ?_⟩
        exact natDegree_mul_le_of_le ha ih.2

private theorem root_filtered_product {F : Type v} [Field F] [DecidableEq F]
    (ps : List F[X]) (t : F) :
    (ps.filter (· ≠ 0)).prod.IsRoot t ↔ ∃ q ∈ ps, q ≠ 0 ∧ q.IsRoot t := by
  induction ps with
  | nil => simp [IsRoot]
  | cons p ps ih =>
      by_cases hp : p = 0
      · have hh : ¬(decide (p ≠ 0) : Bool) := by simp [hp]
        rw [List.filter_cons_of_neg (p := fun z : F[X] => decide (z ≠ 0)) hh, ih]
        simp [List.mem_cons, hp, or_and_right, exists_or]
      · have hh : (decide (p ≠ 0) : Bool) := decide_eq_true hp
        rw [List.filter_cons_of_pos (p := fun z : F[X] => decide (z ≠ 0)) hh, List.prod_cons]
        change eval t (p * (ps.filter (· ≠ 0)).prod) = 0 ↔ _
        rw [eval_mul, mul_eq_zero]
        change (p.IsRoot t ∨ (ps.filter (· ≠ 0)).prod.IsRoot t) ↔ _
        rw [ih]
        simp [List.mem_cons, hp, or_and_right, exists_or]

theorem preprocessing_correct : preprocessingStatement.{v} := by
  intro F _ _ _ _ bounds x
  let ls := inputBlocks bounds
  let D := bounds.sum
  let p := ((ls.map (asPolynomial x)).filter (· ≠ 0)).prod
  let selected := ls.filter (asPolynomial x · ≠ 0)
  let prog := (nonzeroProductProgram D ls).bind fun factors =>
    Specs.JointGeometry.GEO13_BranchArithmetic.squarefreeProgram (productCoefficients factors) D
  have hS : (ls.map (fun a => a.length - 1)).sum = D := by
    have hh := congrArg (fun l : List ℕ => (l.map (· - 1)).sum) (inputBlocks_lengths bounds)
    simpa [List.map_map, Function.comp_def, D, ls] using hh
  have hdeg : ∀ a ∈ ls, (asPolynomial x a).degree ≤ D := by
    intro a ha
    have hh : a.length - 1 ≤ (ls.map (fun a => a.length - 1)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem ha)
    exact (degree_asPolynomial x a).trans (WithBot.coe_le_coe.mpr (hS ▸ hh))
  have hprod := filtered_product_degree x ls
  have hpD : p.degree ≤ D := natDegree_le_iff_degree_le.mp (hS ▸ hprod.2)
  have hpn : p ≠ 0 := hprod.1
  have hsafe := discard_safe x D ls (inputBlocks_safe bounds x) hdeg
  let Q (out : List (Expr (inputCount bounds))) :=
    (∀ e ∈ out, e.Safe x) ∧
    let S := asPolynomial x out
    S = monicSquarefreePart p ∧ S.Monic ∧ Squarefree S ∧
      ∀ t : F, S.IsRoot t ↔ ∃ q ∈ ls.map (asPolynomial x), q ≠ 0 ∧ q.IsRoot t
  have hProg : prog.Safe x Q := by
    apply safe_bind x _ _ _ _ hsafe
    intro factors hf
    change factors = selected.map fromList at hf
    subst factors
    let pairs := selected.map fun a => (fromList a, asPolynomial x a)
    have hpair : ∀ z ∈ pairs, z.1.Rep x z.2 := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact fromList_rep x a (inputBlocks_safe bounds x a (List.mem_of_mem_filter ha))
    have hrep := productCoefficients_correct x pairs hpair
    change Coefficients.Rep x (productCoefficients (pairs.map Prod.fst)) _ at hrep
    have hfst : pairs.map Prod.fst = selected.map fromList := by simp [pairs, List.map_map]
    have hsnd : pairs.map Prod.snd = (ls.map (asPolynomial x)).filter (· ≠ 0) := by
      simp only [pairs, List.map_map, List.filter_map, selected]
      rfl
    rw [hfst, hsnd] at hrep
    apply safe_mono _ (squarefreeProgram_correct x _ D p hrep hpD).1
    rintro out ⟨hout, _, hresult⟩
    obtain ⟨heq, hm, hsq, hr⟩ := hresult hpn
    exact ⟨hout, heq, hm, hsq, fun t => (hr t).trans (root_filtered_product _ t)⟩
  have hc := compile_correct x prog (safe_mono prog hProg (fun _ _ => trivial))
  change Q (prog.compile.eval x)
  rw [hc]
  exact safe_result prog hProg

theorem inputLayout_correct : inputLayoutStatement := by
  intro bounds
  refine ⟨inputBlocks_lengths bounds, ?_⟩
  let get : ℕ → Expr (inputCount bounds) :=
    fun i => if h : i < inputCount bounds then .input ⟨i, h⟩ else .int 0
  have hr (offset : ℕ) (ds : List ℕ) :
      (inputBlocks.go bounds offset ds).flatten = (List.range' offset (inputCount ds)).map get := by
    induction ds generalizing offset with
    | nil => rfl
    | cons d ds ih =>
        change ((List.range (d + 1)).map (get ∘ (offset + ·))) ++
          (inputBlocks.go bounds (offset + (d + 1)) ds).flatten =
            (List.range' offset (d + 1 + inputCount ds)).map get
        rw [ih, ← List.map_map, ← List.range'_eq_map_range, ← List.map_append, List.range'_append_1]
  rw [show inputBlocks bounds = inputBlocks.go bounds 0 bounds from rfl, hr, ← List.range_eq_range']
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hid : i < inputCount bounds := by simpa using hi
    simp [get, hid]

abbrev preprocessingStepBound : preprocessingStepBoundType :=
  Specs.JointGeometry.GEO13_BranchArithmetic.preprocessingStepBound

theorem preprocessingBound_correct : preprocessingBoundStatement.{v} := by
  intro F _ _ bounds x
  let cost := fun out : List (Expr (inputCount bounds)) => (out.map Expr.steps).sum
  change (preprocessingSyntax bounds).stepsAt x cost ≤
    (preprocessingSyntax bounds).stepBound cost
  generalize preprocessingSyntax bounds = t
  induction t with
  | leaf a => rfl
  | test e l z r hl hz hr =>
      simp only [PolynomialTree.stepsAt, PolynomialTree.stepBound]
      split <;> omega

end JointGeometry.GEO13.BranchArithmetic
