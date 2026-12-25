import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_06_Existence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_06_Formula
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_AlgebraicRCF
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_D03_06_Existence

open MvPolynomial GEO13 GEO13_D03_06_Formula OrderedRing
open Specs.JointGeometry.GEO13_D03_06_Formula (RationalPolynomial TestPolynomial)

open private basicClosedSet_subset_ball_box from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_06

theorem compact_feasible_set :
    Specs.JointGeometry.GEO13_D03_06_Existence.compact_feasible_set := by
  intro n k g h
  obtain ⟨N, hN⟩ := h
  have hclosed : IsClosed (basicClosedSet g) := by
    change IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ eval x (g i)}
    rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ eval x (g i)} =
      ⋂ i, {x : Fin n → ℝ | 0 ≤ eval x (g i)} by ext x; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (g i).continuous_eval
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hclosed
    (basicClosedSet_subset_ball_box g hN)

private theorem positive_ball_certificate {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ)
    (h : ∃ N : ℝ, C N - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule g) :
    ∃ N : ℝ, 0 < N ∧ C N - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule g := by
  obtain ⟨N, hN⟩ := h
  let d := max 1 (1 - N)
  have hd : 0 ≤ d := zero_le_one.trans (le_max_left _ _)
  have hpos : 0 < N + d := by
    have hle : 1 - N ≤ d := le_max_right _ _
    linarith
  have hdM : C d ∈ generatedQuadraticModule g := by
    apply sumOfSquares_subset_generatedQuadraticModule g
    rw [← Real.sq_sqrt hd, map_pow]
    exact sq_mem_sumOfSquares _
  refine ⟨N + d, hpos, ?_⟩
  rw [map_add, add_sub_right_comm]
  exact (generatedQuadraticModule_isLeast g).1.1.2.1 hN hdM

theorem exists_real_certificate :
    Specs.JointGeometry.GEO13_D03_06_Existence.exists_real_certificate := by
  intro n k f g ε fℝ gℝ K hK hball hε
  obtain ⟨x, hx, hmin⟩ := (compact_feasible_set gℝ hball).exists_isMinOn hK
    fℝ.continuous_eval.continuousOn
  have hε' : 0 < (ε : ℝ) := Rat.cast_pos.mpr hε
  obtain ⟨l, hl₁, hl₂⟩ := exists_rat_btwn (sub_lt_self (eval x fℝ) hε')
  have hcert : fℝ - C (l : ℝ) ∈ generatedQuadraticModule gℝ := by
    apply putinar gℝ _ (positive_ball_certificate gℝ hball)
    intro y hy
    rw [map_sub, eval_C, sub_pos]
    exact hl₂.trans_le (hmin hy)
  obtain ⟨B, hB⟩ := (boundedIdentity_iff_exists _ _).mp hcert
  have hgap : eval x fℝ < (l : ℝ) + (ε : ℝ) := by linarith
  obtain ⟨z, hz⟩ := (exists_realizes_iff (R := ℝ) f g l ε).mpr ⟨hB, x, hx, hgap⟩
  exact ⟨x, l, B, z, hx, fun _ hy => hmin hy, hl₁, hl₂, hz⟩

noncomputable section

private def polynomialTerm {m : ℕ} (p : MvPolynomial (Fin m) ℚ) : Term ℚ m :=
  Classical.choose (Term.toPolynomial_surjective p)

private theorem eval_polynomialTerm {m : ℕ} {R : Type*} [Field R] [CharZero R]
    (x : Fin m → R) (p : MvPolynomial (Fin m) ℚ) :
    (polynomialTerm p).eval (Rat.castHom R) x = p.eval₂ (Rat.castHom R) x := by
  rw [← Term.eval_toPolynomial (Rat.castHom R) x, polynomialTerm,
    Classical.choose_spec (Term.toPolynomial_surjective p)]

private def conjoin {m : ℕ} (forms : List (Formula ℚ m)) : Formula ℚ m :=
  forms.foldr Formula.conj Formula.verum

private theorem realize_conjoin {m : ℕ} {R : Type*} [Field R] [CharZero R] [LT R]
    (forms : List (Formula ℚ m)) (x : Fin m → R) :
    (conjoin forms).realize (Rat.castHom R) x ↔
      ∀ φ ∈ forms, φ.realize (Rat.castHom R) x := by
  induction forms with
  | nil => simp [conjoin, Formula.realize, Formula.interpret]
  | cons φ rest ih =>
    change (φ.realize _ x ∧ (conjoin rest).realize _ x) ↔ _
    rw [ih]
    simp

private def existentialClosure : {m : ℕ} → Formula ℚ m → Formula ℚ 0
  | 0, φ => φ
  | _ + 1, φ => existentialClosure (.ex φ)

private theorem realize_existentialClosure {R : Type*} [Field R] [CharZero R] [LT R] {m : ℕ}
    (φ : Formula ℚ m) :
    (existentialClosure φ).realize (Rat.castHom R) Fin.elim0 ↔
      ∃ x : Fin m → R, φ.realize (Rat.castHom R) x := by
  induction m with
  | zero =>
    refine ⟨fun h => ⟨Fin.elim0, h⟩, ?_⟩
    rintro ⟨x, hx⟩
    simpa only [existentialClosure, Subsingleton.elim x (Fin.elim0 : Fin 0 → R)] using hx
  | succ m ih =>
    change (existentialClosure (.ex φ)).realize _ Fin.elim0 ↔ _
    rw [ih]
    change (∃ x : Fin m → R, ∃ t : R, φ.realize _ (Fin.snoc x t)) ↔ _
    refine ⟨fun ⟨x, t, h⟩ => ⟨Fin.snoc x t, h⟩, ?_⟩
    rintro ⟨x, hx⟩
    exact ⟨Fin.init x, x (Fin.last m), by rwa [Fin.snoc_init_self]⟩

private theorem exists_formula {n k B : ℕ} (f : RationalPolynomial n)
    (g : Fin k → RationalPolynomial n) (l ε : ℚ) :
    ∃ φ : Formula ℚ (Fintype.card (Variable n k B)),
      ∀ {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
        (x : Fin (Fintype.card (Variable n k B)) → R), φ.realize (Rat.castHom R) x ↔
          Realizes B f g l ε (x ∘ Fintype.equivFin (Variable n k B)) := by
  let m := Fintype.card (Variable n k B)
  let e : Variable n k B ≃ Fin m := Fintype.equivFin _
  let t := fun p => polynomialTerm (rename e p)
  let eqForm := fun p => Formula.atom .zero (t p)
  let geForm := fun i => Formula.neg (Formula.atom .negative (t (nonnegativeTest B g i)))
  let gtForm := Formula.atom .positive (t (positiveTest k B f l ε))
  refine ⟨.conj (conjoin ((equations B f g l).toList.map eqForm))
    (.conj (conjoin ((List.finRange k).map geForm)) gtForm), ?_⟩
  intro R _ _ _ x
  change ((conjoin _).realize _ x ∧ (conjoin _).realize _ x ∧ gtForm.realize _ x) ↔ _
  simp only [realize_conjoin, List.forall_mem_map, Multiset.mem_toList, List.mem_finRange,
    forall_const]
  simp only [eqForm, geForm, gtForm, Formula.realize, Formula.interpret,
    Sign.holds, not_lt, t, eval_polynomialTerm, eval₂_rename]
  rfl

private theorem exists_sentence {n k B : ℕ} (f : RationalPolynomial n)
    (g : Fin k → RationalPolynomial n) (l ε : ℚ) :
    ∃ φ : Formula ℚ 0, ∀ {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R],
      φ.realize (Rat.castHom R) Fin.elim0 ↔
        ∃ z : Variable n k B → R, Realizes B f g l ε z := by
  obtain ⟨φ, hφ⟩ := exists_formula (B := B) f g l ε
  refine ⟨existentialClosure φ, ?_⟩
  intro R _ _ _
  rw [realize_existentialClosure]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (hφ x).mp hx⟩
  · rintro ⟨z, hz⟩
    let e := Fintype.equivFin (Variable n k B)
    refine ⟨z ∘ e.symm, (hφ _).mpr ?_⟩
    change Realizes B f g l ε ((z ∘ e.symm) ∘ e)
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hz

theorem transfer_certificate :
    Specs.JointGeometry.GEO13_D03_06_Existence.transfer_certificate := by
  intro n k B f g l ε
  obtain ⟨φ, hφ⟩ := exists_sentence (B := B) f g l ε
  rw [← hφ, ← hφ]
  exact (GEO13_QE.decideSentence_correct (R := RealAlgebraic) φ).symm.trans
    (GEO13_QE.decideSentence_correct (R := ℝ) φ)

private theorem realizes_inclusion {n k B : ℕ} (f : RationalPolynomial n)
    (g : Fin k → RationalPolynomial n) (l ε : ℚ) (z : Variable n k B → RealAlgebraic)
    (hz : Realizes B f g l ε z) :
    Realizes B f g l ε (algebraMap RealAlgebraic ℝ ∘ z) := by
  let ι := algebraMap RealAlgebraic ℝ
  have hι : ι.comp (Rat.castHom RealAlgebraic) = Rat.castHom ℝ := Subsingleton.elim _ _
  have he := RealAlgebraic.strictMono_algebraMap
  have heval (p : TestPolynomial n k B) :
      eval₂Hom (Rat.castHom ℝ) (ι ∘ z) p = ι (eval₂Hom (Rat.castHom RealAlgebraic) z p) := by
    simpa only [coe_eval₂Hom, hι] using
      (eval₂_comp_left ι (Rat.castHom RealAlgebraic) z p).symm
  obtain ⟨heq, hge, hgt⟩ := hz
  change (∀ p ∈ _, eval₂Hom _ (ι ∘ z) p = 0) ∧
    (∀ i, 0 ≤ eval₂Hom _ (ι ∘ z) (nonnegativeTest B g i)) ∧
    0 < eval₂Hom _ (ι ∘ z) (positiveTest k B f l ε)
  simp only [heval]
  refine ⟨fun p hp => ?_, fun i => ?_, ?_⟩
  · rw [heq p hp, map_zero]
  · simpa only [map_zero] using he.monotone (hge i)
  · simpa only [map_zero] using he hgt

theorem exists_algebraic_certificate :
    Specs.JointGeometry.GEO13_D03_06_Existence.exists_algebraic_certificate := by
  intro n k f g ε fℝ gℝ K hK hball hε
  obtain ⟨x, l, B, w, _, _, _, _, hw⟩ := exists_real_certificate f g ε hK hball hε
  obtain ⟨z, hz⟩ := (transfer_certificate f g l ε).mpr ⟨w, hw⟩
  obtain ⟨_, hId, _, _⟩ := (realizes_iff_decoded f g l ε z).mp hz
  have hzℝ := realizes_inclusion f g l ε z hz
  obtain ⟨_, _, ha, hgap⟩ := (realizes_iff_decoded f g l ε _).mp hzℝ
  have hlo := realized_lower_bound f g l ε _ hzℝ _ ha
  exact ⟨l, B, z, hz, hId, ha, sub_nonneg.mpr hlo, sub_lt_iff_lt_add'.mpr hgap⟩

end

end JointGeometry.GEO13_D03_06_Existence
