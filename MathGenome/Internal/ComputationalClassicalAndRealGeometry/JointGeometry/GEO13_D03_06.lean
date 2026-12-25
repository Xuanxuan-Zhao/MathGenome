import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_06_Existence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Samples
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_D03_06

open _root_.Specs.JointGeometry.GEO13_D03_06
open _root_.Specs.JointGeometry.GEO13_D03_06_Formula (Variable Realizes decodedSquare)
open BoundedGram MonomialCount OrderedRing MvPolynomial GEO13
open _root_.JointGeometry.Specs (RealAlgebraic)
open Specs.CertificateSamples

open private realizes_inclusion from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_06_Existence

section Semantics

variable {n m : ℕ} {R : Type*} [Field R]

section

variable [CharZero R]

private def interpretCoeff (R : Type*) [Field R] [CharZero R] : Coeff → R :=
  Sum.elim (Rat.castHom R) Fin.elim0

private theorem eval_rat (x : Fin m → R) (q : ℚ) :
    (rat q).eval (interpretCoeff R) x = (q : R) := rfl

private noncomputable def denote (x : Fin m → R) (p : Sparse n m) :
    MvPolynomial (Fin n) R :=
  (p.map fun (a, c) => monomial (Exponent.toFinsupp a) (c.eval (interpretCoeff R) x)).sum

@[simp] private theorem denote_nil (x : Fin m → R) : denote x ([] : Sparse n m) = 0 := rfl

@[simp] private theorem denote_cons (x : Fin m → R) (a : Fin n → ℕ) (c : Expr m)
    (p : Sparse n m) :
    denote x ((a, c) :: p) =
      monomial (Exponent.toFinsupp a) (c.eval (interpretCoeff R) x) + denote x p := rfl

private theorem denote_append (x : Fin m → R) (p q : Sparse n m) :
    denote x (p ++ q) = denote x p + denote x q := by
  simp [denote, List.sum_append]

private theorem denote_flatMap {α : Type*} (x : Fin m → R) (l : List α)
    (p : α → Sparse n m) : denote x (l.flatMap p) = (l.map (denote x ∘ p)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, denote_append, ih]

private theorem toFinsupp_add (a b : Fin n → ℕ) :
    Exponent.toFinsupp (a + b) = Exponent.toFinsupp a + Exponent.toFinsupp b := by
  ext i
  simp [Exponent.toFinsupp]

private theorem denote_neg (x : Fin m → R) (p : Sparse n m) :
    denote x (sparseNeg p) = -denote x p := by
  induction p with
  | nil => simp [sparseNeg]
  | cons e p ih =>
    obtain ⟨a, c⟩ := e
    change denote x ((a, Term.neg c) :: sparseNeg p) = _
    simp only [denote_cons, ih, Term.eval, map_neg]
    abel

private theorem denote_mul (x : Fin m → R) (p q : Sparse n m) :
    denote x (sparseMul p q) = denote x p * denote x q := by
  have h (a : Fin n → ℕ) (c : Expr m) (q : Sparse n m) :
      denote x (q.map fun (b, d) => (a + b, Term.mul c d)) =
        monomial (Exponent.toFinsupp a) (c.eval (interpretCoeff R) x) * denote x q := by
    induction q with
    | nil => simp
    | cons e q ih =>
      obtain ⟨b, d⟩ := e
      simp [ih, Term.eval, mul_add, toFinsupp_add, monomial_mul_monomial]
  rw [sparseMul, denote_flatMap]
  induction p with
  | nil => simp
  | cons e p ih =>
    obtain ⟨a, c⟩ := e
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, denote_cons] at *
    rw [h, ih, add_mul]

private theorem denote_expand (x : Fin m → R) (f : Input n) :
    denote x (expand f) = MvPolynomial.map (Rat.castHom R) f.toPolynomial := by
  induction f with
  | const q =>
    have h : Exponent.toFinsupp (0 : Fin n → ℕ) = 0 := by
      ext i
      simp [Exponent.toFinsupp]
    simp [expand, h, eval_rat, Term.toPolynomial, Term.eval, ← C_apply]
  | var i =>
    have h : Exponent.toFinsupp (fun (j : Fin n) => if j = i then 1 else 0) =
        Finsupp.single i 1 := by
      ext j
      simp [Exponent.toFinsupp, Finsupp.single_apply, eq_comm]
    simp [expand, h, eval_rat, Term.toPolynomial, Term.eval, X]
  | add p q hp hq => simp [expand, denote_append, hp, hq, Term.toPolynomial, Term.eval]
  | mul p q hp hq => simp [expand, denote_mul, hp, hq, Term.toPolynomial, Term.eval]
  | neg p hp => simp [expand, denote_neg, hp, Term.toPolynomial, Term.eval]

private theorem sum_finRange {A : Type*} [AddCommMonoid A] {d : ℕ} (f : Fin d → A) :
    ((List.finRange d).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private theorem denote_squareTerms {n k B : ℕ} (x : Fin (dimension n k B) → R)
    (b : Option (Fin k)) (j : Fin (Nat.choose (n + B) n)) :
    denote x (squareTerms b j) = decodedSquare (x ∘ coordinateEquiv n k B) b j := by
  unfold squareTerms denote decodedSquare ofCoefficients
  simp only [List.map_map]
  rw [sum_finRange]
  exact (indexEquiv n B).sum_comp (fun i =>
    monomial (exponent i) (x (coordinateEquiv n k B (.inl ((b, j), i)))))

private theorem denote_squareSum {n k B : ℕ} (x : Fin (dimension n k B) → R)
    (b : Option (Fin k)) :
    denote x (squareSum b) = ∑ j, (decodedSquare (x ∘ coordinateEquiv n k B) b j) ^ 2 := by
  rw [squareSum, denote_flatMap, sum_finRange]
  simp only [Function.comp_apply, denote_mul, denote_squareTerms, pow_two]

private theorem denote_residual {n k : ℕ} (B : ℕ) (x : Fin (dimension n k B) → R)
    (f : Input n) (g : Fin k → Input n) (l : ℚ) :
    denote x (residualTerms B f g l) =
      (MvPolynomial.map (Rat.castHom R) f.toPolynomial - C (l : R)) -
        ((∑ j, decodedSquare (x ∘ coordinateEquiv n k B) none j ^ 2) +
          ∑ i, (∑ j, decodedSquare (x ∘ coordinateEquiv n k B) (some i) j ^ 2) *
            MvPolynomial.map (Rat.castHom R) (g i).toPolynomial) := by
  have h : Exponent.toFinsupp (0 : Fin n → ℕ) = 0 := by
    ext i
    simp [Exponent.toFinsupp]
  simp [residualTerms, denote_append, denote_neg, denote_expand, denote_flatMap, sum_finRange,
    denote_mul, denote_squareSum, h, eval_rat, ← C_apply, sub_eq_add_neg]
  abel

private theorem eval_coefficientTerm (x : Fin m → R) (p : Sparse n m) (e : Fin n → ℕ) :
    (coefficientTerm p e).eval (interpretCoeff R) x = (denote x p).coeff (Exponent.toFinsupp e) := by
  induction p with
  | nil => simp [coefficientTerm, eval_rat]
  | cons a p ih =>
    obtain ⟨b, c⟩ := a
    rw [denote_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
    change (if b = e then Term.add c (coefficientTerm p e) else coefficientTerm p e).eval _ _ = _
    by_cases he : b = e
    · subst b
      simp [Term.eval, ih]
    · have hne : Exponent.toFinsupp e ≠ Exponent.toFinsupp b :=
        fun h => he (Exponent.toFinsupp.injective h).symm
      simp [he, Ne.symm hne, ih]

private theorem coefficientTerm_zero_of_absent (x : Fin m → R) (p : Sparse n m)
    (e : Fin n → ℕ) (h : e ∉ p.map Prod.fst) :
    (coefficientTerm p e).eval (interpretCoeff R) x = 0 := by
  induction p with
  | nil => simp [coefficientTerm, eval_rat]
  | cons a p ih =>
    obtain ⟨b, c⟩ := a
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simpa [coefficientTerm, Ne.symm h.1] using ih h.2

private theorem denote_eq_zero_iff (x : Fin m → R) (p : Sparse n m) :
    denote x p = 0 ↔ ∀ a ∈ p, (coefficientTerm p a.1).eval (interpretCoeff R) x = 0 := by
  constructor
  · intro h a _
    simp [eval_coefficientTerm, h]
  · intro h
    apply MvPolynomial.eq_zero_iff.mpr
    intro d
    obtain ⟨e, rfl⟩ := Exponent.toFinsupp.surjective d
    rw [← eval_coefficientTerm]
    by_cases he : e ∈ p.map Prod.fst
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact h a ha
    · exact coefficientTerm_zero_of_absent x p e he

end

variable [LinearOrder R] [IsStrictOrderedRing R]

private theorem interpret_conjoin (x : Fin m → R) (fs : List (Formula Coeff m)) :
    (conjoin fs).interpret (interpretCoeff R) x ↔
      ∀ φ ∈ fs, φ.interpret (interpretCoeff R) x := by
  induction fs with
  | nil => simp [conjoin, Formula.interpret]
  | cons φ fs ih =>
    change (_ ∧ (conjoin fs).interpret _ x) ↔ _
    rw [ih]
    simp

private theorem qf_conjoin (fs : List (Formula Coeff m)) (h : ∀ φ ∈ fs, φ.IsQF) :
    (conjoin fs).IsQF := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    change (φ.isQF && (conjoin fs).isQF) = true
    exact Bool.and_eq_true_iff.mpr ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

private theorem test_qf {k : ℕ} (B : ℕ) (f : Input n) (g : Fin k → Input n) (l ε : ℚ) :
    (test B f g l ε).IsQF := by
  have heq : (conjoin ((residualTerms B f g l).map fun e =>
      Formula.atom .zero (coefficientTerm (residualTerms B f g l) e.1))).IsQF := by
    apply qf_conjoin
    intro φ hφ
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hφ
    rfl
  have hge : (conjoin ((List.finRange k).map fun i => Formula.neg
      (.atom .negative ((g i).replace rat (.var ∘ fun j =>
        coordinateEquiv n k B (.inr j)))))).IsQF := by
    apply qf_conjoin
    simp [Formula.IsQF, Formula.isQF]
  exact Bool.and_eq_true_iff.mpr ⟨heq, Bool.and_eq_true_iff.mpr ⟨hge, rfl⟩⟩

private theorem eval_pointTerm {n k B : ℕ} (x : Fin (dimension n k B) → R) (f : Input n) :
    (f.replace rat (.var ∘ fun j => coordinateEquiv n k B (.inr j))).eval
        (interpretCoeff R) x =
      eval (fun j => x (coordinateEquiv n k B (.inr j)))
        (MvPolynomial.map (Rat.castHom R) f.toPolynomial) := by
  rw [Term.eval_replace, eval_map, Term.eval_toPolynomial]
  rfl

private theorem test_exact {k : ℕ} (B : ℕ) (f : Input n) (g : Fin k → Input n) (l ε : ℚ)
    (x : Fin (dimension n k B) → R) :
    (test B f g l ε).interpret (interpretCoeff R) x ↔
      Realizes B f.toPolynomial (fun i => (g i).toPolynomial) l ε
        (x ∘ coordinateEquiv n k B) := by
  have hdecode := GEO13_D03_06_Formula.realizes_iff_decoded
    f.toPolynomial (fun i => (g i).toPolynomial) l ε (x ∘ coordinateEquiv n k B)
  dsimp only at hdecode
  rw [hdecode]
  have hd : ∀ b j, (decodedSquare (x ∘ coordinateEquiv n k B) b j).totalDegree ≤ B := by
    intro b j
    exact BoundedGram.coefficientDegree _
  simp only [hd, implies_true, true_and]
  simp only [test, Formula.interpret, interpret_conjoin, List.forall_mem_map, List.mem_finRange,
    Sign.holds, ← denote_eq_zero_iff, denote_residual, sub_eq_zero, not_lt, Term.eval,
    eval_rat, eval_pointTerm, Rat.cast_add, ← sub_eq_add_neg, sub_pos, true_implies]
  rfl

end Semantics

abbrev search : SearchType := _root_.Specs.JointGeometry.GEO13_D03_06.search

theorem inputsRepresentable : InputsRepresentable := by
  intro n k f g
  obtain ⟨F, hF⟩ := Term.toPolynomial_surjective f
  choose G hG using fun i => Term.toPolynomial_surjective (g i)
  exact ⟨F, G, hF, hG⟩

private theorem trial_exact (s : Solver) (hs : s.Exact) {n k : ℕ}
    (f : Input n) (g : Fin k → Input n) (ε l : ℚ) (B : ℕ) :
    ((trial s f g ε l B).isSome = true ↔
      ∃ z : Variable n k B → ℝ,
        Realizes B f.toPolynomial (fun i => (g i).toPolynomial) l ε z) ∧
    ∀ w, trial s f g ε l B = some w →
      ∃ x : Fin (dimension n k B) → RealAlgebraic, Encodes w x ∧
        Realizes B f.toPolynomial (fun i => (g i).toPolynomial) l ε (x ∘ coordinateEquiv n k B) := by
  obtain ⟨⟨hb⟩, hr⟩ := hs
  have hcodes : Encodes (Fin.elim0 : Codes 0) (Fin.elim0 : Fin 0 → RealAlgebraic) :=
    fun i => i.elim0
  obtain ⟨hreal, _, hout⟩ := CertificateSamples.solveExact s.backend hb s.run hr
    Fin.elim0 (test B f g l ε) Fin.elim0 hcodes (test_qf B f g l ε)
  have hR : Sum.elim (algebraMap ℚ ℝ) (_root_.JointGeometry.Specs.CAD.Truth.realPoint (Fin.elim0 : Fin 0 → RealAlgebraic)) =
      interpretCoeff ℝ := by
    funext x
    cases x with
    | inl q => rfl
    | inr i => exact i.elim0
  have hA : Sum.elim (algebraMap ℚ RealAlgebraic) (Fin.elim0 : Fin 0 → RealAlgebraic) =
      interpretCoeff RealAlgebraic := by
    funext x
    cases x with
    | inl q => rfl
    | inr i => exact i.elim0
  rw [hR] at hreal
  refine ⟨hreal.trans ?_, ?_⟩
  · constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, (test_exact B f g l ε x).mp hx⟩
    · rintro ⟨z, hz⟩
      let e := coordinateEquiv n k B
      refine ⟨z ∘ e.symm, (test_exact B f g l ε _).mpr ?_⟩
      change Realizes B f.toPolynomial (fun i => (g i).toPolynomial) l ε ((z ∘ e.symm) ∘ e)
      simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hz
  · intro w hw
    obtain ⟨_, x, hcode, hx⟩ := hout w hw
    rw [hA] at hx
    exact ⟨x, hcode, (test_exact B f g l ε x).mp hx⟩

theorem terminates : Terminates := by
  intro s hs n k f g ε h
  obtain ⟨x, l, B, z, _, _, _, _, hz⟩ :=
    GEO13_D03_06_Existence.exists_real_certificate f.toPolynomial
      (fun i => (g i).toPolynomial) ε h.1 h.2.1 h.2.2
  have ht := (trial_exact s hs f g ε l B).1.mpr ⟨z, hz⟩
  let r := max (Encodable.encode l) B
  refine ⟨r, ?_⟩
  unfold stage
  apply List.findSome?_isSome_iff.mpr
  refine ⟨l, List.mem_filterMap.mpr ⟨Encodable.encode l, ?_, Encodable.encodek l⟩, ?_⟩
  · exact List.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
  · apply List.findSome?_isSome_iff.mpr
    exact ⟨B, List.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)), by simpa using ht⟩

theorem stageSound : StageSound := by
  intro s hs n k f g ε r out h
  unfold stage at h
  obtain ⟨l, _, hl⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨B, _, hB⟩ := List.exists_of_findSome?_eq_some hl
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hB
  obtain ⟨x, henc, hx⟩ := (trial_exact s hs f g ε l B).2 w hw
  let z := x ∘ coordinateEquiv n k B
  obtain ⟨_, hId, _, _⟩ := (GEO13_D03_06_Formula.realizes_iff_decoded
    f.toPolynomial (fun i => (g i).toPolynomial) l ε z).mp hx
  have hzℝ := realizes_inclusion f.toPolynomial (fun i => (g i).toPolynomial) l ε z hx
  obtain ⟨_, _, hmem, hgap⟩ := (GEO13_D03_06_Formula.realizes_iff_decoded
    f.toPolynomial (fun i => (g i).toPolynomial) l ε _).mp hzℝ
  have hlo := GEO13_D03_06_Formula.realized_lower_bound
    f.toPolynomial (fun i => (g i).toPolynomial) l ε _ hzℝ
  exact ⟨x, henc, hId, hlo, hmem, sub_nonneg.mpr (hlo _ hmem), sub_lt_iff_lt_add'.mpr hgap⟩

theorem certifiedSearch : CertifiedSearch := by
  obtain ⟨C⟩ := JointGeometry.GEO02_C05_06_Compare.rationalContextExists
  let s := JointGeometry.CertificateSamples.concreteSolver C
  have hs : s.Exact := JointGeometry.CertificateSamples.concreteSolver_exact C
  refine ⟨s, hs, fun f g ε ha => ?_⟩
  let h := terminates s hs f g ε ha
  exact ⟨h, stageSound s hs f g ε (Nat.find h) _ (Option.some_get (Nat.find_spec h)).symm⟩

theorem certifiedPolynomialMinimum : PolynomialMinimum := by
  obtain ⟨s, hs, hsearch⟩ := certifiedSearch
  refine ⟨s, hs, ?_⟩
  intro n k f g ε gℝ hK hball hε
  obtain ⟨F, G, hF, hG⟩ := inputsRepresentable f g
  have hgℝ : realPolynomial ∘ G = gℝ := by
    funext i
    simp only [Function.comp_apply, realPolynomial, hG, gℝ]
  exact ⟨F, G, hF, hG, hsearch F G ε ⟨hgℝ ▸ hK, hgℝ ▸ hball, hε⟩⟩

end JointGeometry.GEO13_D03_06
