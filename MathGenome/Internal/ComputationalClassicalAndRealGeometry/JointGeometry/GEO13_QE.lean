import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_QE
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_04
import Mathlib.Algebra.BigOperators.Ring.List

namespace JointGeometry.GEO13_QE

open JointGeometry.OrderedRing
open JointGeometry.SignMatrix.Specs (SignVector)
open Polynomial
open Specs.JointGeometry.GEO13_QE
open Specs.JointGeometry.GEO13_C01_04
open Specs.JointGeometry.GEO13_BranchArithmetic (PolyExpr PolynomialTree)
open Specs.JointGeometry.GEO13_RootCounts
open Specs.JointGeometry.GEO13_SignTests (SignTestTree)

universe u v w

abbrev eliminateExistsUsing := @Specs.JointGeometry.GEO13_QE.eliminateExistsUsing
abbrev eliminateUsing := @Specs.JointGeometry.GEO13_QE.eliminateUsing
abbrev decideUsing := Specs.JointGeometry.GEO13_QE.decideUsing

section Coefficients

variable {A : Type u} {R : Type v} [CommRing A] [CommRing R] {n : ℕ}
variable (ι : A →+* R) (x : Fin n → R)

private noncomputable def assembled (l : List (ℕ × Term A n)) : R[X] :=
  (l.map fun a => monomial a.1 (a.2.eval ι x)).sum

private theorem assembled_mul (l r : List (ℕ × Term A n)) :
    assembled ι x (l.flatMap fun a => r.map fun b => (a.1 + b.1, Term.mul a.2 b.2)) =
      assembled ι x l * assembled ι x r := by
  induction l with
  | nil => simp [assembled]
  | cons a l ih =>
    have h :
        assembled ι x (r.map fun b => (a.1 + b.1, Term.mul a.2 b.2)) =
          monomial a.1 (a.2.eval ι x) * assembled ι x r := by
      simp only [assembled, List.map_map, Function.comp_def, Term.eval, ← monomial_mul_monomial]
      exact List.sum_map_mul_left _ _ _
    simp only [List.flatMap_cons, assembled, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, add_mul] at ih h ⊢
    rw [ih, h]

private theorem assembled_neg (l : List (ℕ × Term A n)) :
    assembled ι x (l.map fun a => (a.1, Term.neg a.2)) = -assembled ι x l := by
  induction l with
  | nil => simp [assembled]
  | cons a l ih =>
    simp only [List.map_cons, assembled, List.sum_cons, Term.eval, monomial_neg, neg_add_rev]
      at ih ⊢
    rw [ih, add_comm]

private theorem assembled_coeff (k : ℕ) (l : List (ℕ × Term A n)) :
    (assembled ι x l).coeff k = (lastCoefficient k l).eval ι x := by
  induction l with
  | nil => simp [assembled, lastCoefficient, Term.eval]
  | cons a l ih =>
    simp only [assembled, List.map_cons, List.sum_cons, coeff_add, coeff_monomial,
      lastCoefficient] at ih ⊢
    split_ifs <;> simp [Term.eval, ih]

private theorem assembled_degree (l : List (ℕ × Term A n)) :
    (assembled ι x l).natDegree ≤ lastBound l := by
  induction l with
  | nil => simp [assembled, lastBound]
  | cons a l ih =>
    change (monomial a.1 (a.2.eval ι x) + assembled ι x l).natDegree ≤ max a.1 (lastBound l)
    exact (natDegree_add_le _ _).trans (max_le_max (natDegree_monomial_le _) ih)

private theorem assembled_eval (p : Term A (n + 1)) (t : R) :
    (assembled ι x (lastMonomials p)).eval t = p.eval ι (Fin.snoc x t) := by
  induction p with
  | const a => simp [lastMonomials, assembled, Term.eval]
  | var i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [lastMonomials, assembled, Term.eval, eval_monomial]
    · simp [lastMonomials, assembled, Term.eval]
  | add p q hp hq =>
    rw [lastMonomials, show assembled ι x (lastMonomials p ++ lastMonomials q) =
      assembled ι x (lastMonomials p) + assembled ι x (lastMonomials q) by simp [assembled]]
    simp [Term.eval, hp, hq]
  | mul p q hp hq => rw [lastMonomials, assembled_mul, eval_mul, hp, hq, Term.eval]
  | neg p hp => rw [lastMonomials, assembled_neg, eval_neg, hp, Term.eval]

end Coefficients

section Signs

variable {A : Type u} {R : Type v} [CommRing A] [Field R] [LinearOrder R]
variable {n : ℕ} (ι : A →+* R)

private theorem signNumber_iff (s : Sign) (a : R) :
    signCode (SignType.sign a) = signNumber s ↔ s.holds a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · cases s <;> simp [sign_neg h, Sign.holds, signNumber, signCode, h, h.ne, h.asymm]
  · cases s <;> simp [Sign.holds, signNumber, signCode]
  · cases s <;> simp [sign_pos h, Sign.holds, signNumber, signCode, h, h.ne', h.asymm]

private def termSigns (l : List (Term A n)) (x : Fin n → R) : SignVector l.length :=
  fun i => signCode (SignType.sign ((l.get i).eval ι x))

private theorem termSigns_append_left (l r : List (Term A n)) (x : Fin n → R)
    (i : Fin l.length) :
    termSigns ι (l ++ r) x (Fin.cast List.length_append.symm (Fin.castAdd r.length i)) =
      termSigns ι l x i := by
  unfold termSigns
  congr 2
  simp

private theorem termSigns_append_right (l r : List (Term A n)) (x : Fin n → R)
    (i : Fin r.length) :
    termSigns ι (l ++ r) x (Fin.cast List.length_append.symm (Fin.natAdd l.length i)) =
      termSigns ι r x i := by
  unfold termSigns
  congr 2
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right]
  · simp
  · simp

private theorem combine_correct (f : Bool → Bool → Bool) (p q : BooleanTest A n)
    (x : Fin n → R) :
    (p.combine f q).accepts (termSigns ι _ x) =
      f (p.accepts (termSigns ι p.terms x)) (q.accepts (termSigns ι q.terms x)) := by
  dsimp only [BooleanTest.combine]
  rw [show (termSigns ι (p.terms ++ q.terms) x ∘ Fin.cast List.length_append.symm) ∘
      Fin.castAdd q.terms.length = termSigns ι p.terms x from
    _root_.funext (termSigns_append_left ι p.terms q.terms x)]
  rw [show (termSigns ι (p.terms ++ q.terms) x ∘ Fin.cast List.length_append.symm) ∘
      Fin.natAdd p.terms.length = termSigns ι q.terms x from
    _root_.funext (termSigns_append_right ι p.terms q.terms x)]

private theorem booleanTest_correct (φ : Formula A n) (h : φ.IsQF) (x : Fin n → R) :
    (booleanTest φ).accepts (termSigns ι _ x) = true ↔ φ.realize ι x := by
  induction φ with
  | atom s p => simpa [booleanTest, termSigns, Formula.realize, Formula.interpret] using
      signNumber_iff s (p.eval ι x)
  | falsum => simp [booleanTest, Formula.realize, Formula.interpret]
  | verum => simp [booleanTest, Formula.realize, Formula.interpret]
  | neg p ih =>
    simp only [booleanTest, Bool.not_eq_true', Formula.realize, Formula.interpret]
    rw [← show _ ↔ p.interpret ι x from ih h x]
    simp
  | conj p q hp hq =>
    have h' := Bool.and_eq_true_iff.mp (show (p.isQF && q.isQF) = true from h)
    simp only [booleanTest, combine_correct, Bool.and_eq_true, Formula.realize, Formula.interpret]
    exact and_congr (hp h'.1 x) (hq h'.2 x)
  | disj p q hp hq =>
    have h' := Bool.and_eq_true_iff.mp (show (p.isQF && q.isQF) = true from h)
    simp only [booleanTest, combine_correct, Bool.or_eq_true, Formula.realize, Formula.interpret]
    exact or_congr (hp h'.1 x) (hq h'.2 x)
  | ex p | all p => contradiction

omit [LinearOrder R] in
private theorem substituteTest_eval {m : ℕ} (args : Fin m → Term A n) (x : Fin n → R)
    (e : PolyExpr m) :
    (substituteTest args e).eval ι x =
      e.denote.eval₂ (Int.castRingHom R) (fun i => (args i).eval ι x) := by
  induction e <;> simp_all [substituteTest, Term.eval, PolyExpr.denote, sub_eq_add_neg]
  exact (map_intCast (MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun i => (args i).eval ι x)) _).symm

private theorem acceptingPaths_qf {m : ℕ} {L : Type w}
    (args : Fin m → Term A n) (accept : L → Bool) (tree : PolynomialTree m L) :
    (acceptingPaths args accept tree).IsQF := by
  induction tree with
  | leaf a => cases h : accept a <;> simp [acceptingPaths, h, Formula.IsQF, Formula.isQF]
  | test e l z r hl hz hr =>
    simpa [acceptingPaths, Formula.IsQF, Formula.isQF] using And.intro hl (And.intro hz hr)

private theorem acceptingPaths_correct {m : ℕ} {L : Type w}
    (args : Fin m → Term A n) (accept : L → Bool) (tree : PolynomialTree m L)
    (x : Fin n → R) :
    (acceptingPaths args accept tree).realize ι x ↔
      accept (tree.denote.eval (fun i => (args i).eval ι x)) = true := by
  induction tree with
  | leaf a =>
    cases h : accept a <;>
      simp [acceptingPaths, h, Formula.realize, Formula.interpret, PolynomialTree.denote,
        SignTestTree.eval]
  | test e l z r hl hz hr =>
    simp only [acceptingPaths, Formula.realize, Formula.interpret, PolynomialTree.denote,
      SignTestTree.eval, substituteTest_eval, Sign.holds]
    simp only [Formula.realize] at hl hz hr
    rw [hl, hz, hr]
    generalize e.denote.eval₂ (Int.castRingHom R) (fun i => (args i).eval ι x) = a
    rcases lt_trichotomy a 0 with h | rfl | h
    · simp [h, h.ne, h.asymm, sign_neg h]
    · simp
    · simp [h, h.ne', h.asymm, sign_pos h]

end Signs

section Elimination

variable {A : Type u} {R : Type v} [CommRing A] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ}

private theorem get_degreeBounds (l : List (Term A (n + 1))) (j : Fin (degreeBounds l).length) :
    (degreeBounds l).get j = lastBound (lastMonomials (l.get (j.cast (by simp [degreeBounds])))) := by
  rw [show (degreeBounds l).get j = (degreeBounds l)[j.val] from rfl]
  exact List.getElem_map _

theorem eliminateExistsCorrect : EliminateExistsCorrect.{v, u} := by
  intro generate hg A _ R _ _ _ _ n φ hφ
  refine ⟨acceptingPaths_qf _ _ _, ?_⟩
  intro ι x
  let b := booleanTest φ
  let bounds := degreeBounds b.terms
  let p : Fin bounds.length → R[X] := fun j =>
    assembled ι x (lastMonomials (b.terms.get (j.cast (by simp [bounds, degreeBounds]))))
  have hp (j : Fin bounds.length) : (p j).natDegree ≤ bounds.get j := by
    rw [get_degreeBounds]
    exact assembled_degree ι x _
  have hargs :
      (fun i => ((coefficientTerms b.terms) i).eval ι x) =
        rootCountCoefficients 0 bounds.get 0 p := by
    funext i
    simp only [coefficientTerms, rootCountCoefficients, Function.comp_apply]
    generalize (coefficientIndex 0 bounds.get).symm i = j
    rcases j with j | ⟨j,k⟩
    · exact Fin.elim0 j
    · exact (assembled_coeff ι x k _).symm
  have hsign (t : R) :
      jointSign p t ∘ Fin.cast (by simp [bounds, degreeBounds]) =
        termSigns ι b.terms (Fin.snoc x t) := by
    funext j
    simp [jointSign, p, assembled_eval, termSigns]
  change (acceptingPaths (coefficientTerms b.terms) (leafAccepts b)
    (generate bounds)).realize ι x ↔ ∃ t, φ.realize ι (Fin.snoc x t)
  rw [acceptingPaths_correct, hargs]
  simp only [leafAccepts, decide_eq_true_eq, hg bounds p hp]
  constructor
  · rintro ⟨σ, ⟨t, rfl⟩, h⟩
    rw [hsign t] at h
    exact ⟨t, (booleanTest_correct ι φ hφ _).mp h⟩
  · rintro ⟨t, ht⟩
    refine ⟨jointSign p t, ⟨t, rfl⟩, ?_⟩
    rw [hsign t]
    exact (booleanTest_correct ι φ hφ _).mpr ht

theorem eliminateCorrect : EliminateCorrect.{v, u} := by
  intro generate hg A _ R _ _ _ _ n φ
  induction φ with
  | atom s p => exact ⟨rfl, fun _ _ => Iff.rfl⟩
  | falsum => exact ⟨rfl, fun _ _ => Iff.rfl⟩
  | verum => exact ⟨rfl, fun _ _ => Iff.rfl⟩
  | neg p ih =>
    exact ⟨ih.1, fun ι x => not_congr (ih.2 ι x)⟩
  | conj p q hp hq =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hp.1, hq.1⟩, fun ι x => and_congr (hp.2 ι x) (hq.2 ι x)⟩
  | disj p q hp hq =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hp.1, hq.1⟩, fun ι x => or_congr (hp.2 ι x) (hq.2 ι x)⟩
  | ex p ih =>
    obtain ⟨hq, hc⟩ := eliminateExistsCorrect generate hg (R := R) _ ih.1
    exact ⟨hq, fun ι x => (hc ι x).trans (exists_congr fun t => ih.2 ι (Fin.snoc x t))⟩
  | all p ih =>
    obtain ⟨hq, hc⟩ := eliminateExistsCorrect generate hg (R := R) (Formula.neg (eliminateUsing generate p)) (by exact ih.1)
    refine ⟨hq, fun ι x => (not_congr (hc ι x)).trans ?_⟩
    change (¬ ∃ t : R, ¬ (eliminateUsing generate p).realize ι (Fin.snoc x t)) ↔
      ∀ t : R, p.realize ι (Fin.snoc x t)
    classical
    simp only [not_exists, not_not, ih.2]

/-- The concrete elimination procedure uses the accepted coefficient sign tests. -/
abbrev eliminate (φ : Formula A n) : Formula A n :=
  eliminateUsing JointGeometry.GEO13.finiteSignTestSyntax φ

/-- Eliminate one last existential variable from a quantifier-free matrix. -/
abbrev eliminateExists (φ : Formula A (n + 1)) : Formula A n :=
  eliminateExistsUsing JointGeometry.GEO13.finiteSignTestSyntax φ

theorem eliminateExists_realize (φ : Formula A (n + 1)) (hφ : φ.IsQF)
    (ι : A →+* R) (x : Fin n → R) :
    (eliminateExists φ).realize ι x ↔ ∃ t, φ.realize ι (Fin.snoc x t) :=
  (eliminateExistsCorrect _ JointGeometry.GEO13.finiteSignTestSyntax_correct φ hφ).2 ι x

theorem eliminate_realize (φ : Formula A n) (ι : A →+* R) (x : Fin n → R) :
    (eliminate φ).realize ι x ↔ φ.realize ι x :=
  (eliminateCorrect _ JointGeometry.GEO13.finiteSignTestSyntax_correct φ).2 ι x

theorem eliminateUsing_qf (generate : SignTreeGenerator) {A : Type u} [CommRing A]
    {n : ℕ} (φ : Formula A n) : (eliminateUsing generate φ).IsQF := by
  induction φ with
  | atom | falsum | verum => rfl
  | neg p hp => exact hp
  | conj p q hp hq | disj p q hp hq => exact Bool.and_eq_true_iff.mpr ⟨hp, hq⟩
  | ex p hp | all p hp => exact acceptingPaths_qf _ _ _

theorem eliminate_isQF (φ : Formula A n) : (eliminate φ).IsQF :=
  eliminateUsing_qf _ φ

theorem uniformElimination : UniformElimination.{v, u} := by
  refine ⟨JointGeometry.GEO13.finiteSignTestSyntax, JointGeometry.GEO13.finiteSignTestSyntax_correct,
    ?_⟩
  intro A _ n φ
  exact ⟨eliminateUsing_qf _ φ, fun {_} _ _ _ _ ι x =>
    (eliminateCorrect _ JointGeometry.GEO13.finiteSignTestSyntax_correct φ).2 ι x⟩

theorem parameterElimination : ParameterElimination.{v, u} := by
  obtain ⟨generate, hg, hc⟩ := uniformElimination
  refine ⟨generate, hg, ?_⟩
  intro A _ k n φ
  obtain ⟨hq, hc⟩ := hc φ.withParameters
  exact ⟨hq, fun {_} _ _ _ _ ι a x =>
    (hc ι (Fin.append a x)).trans (Formula.realize_withParameters φ ι a x)⟩

end Elimination

section Transfer

variable {A : Type u} {R : Type v} {S : Type w} [CommRing A] [CommRing R] [CommRing S]
  [LinearOrder R] [LinearOrder S] (e : R →+* S) (ι : A →+* R)

omit [LinearOrder R] [LinearOrder S] in
private theorem term_eval_map {n : ℕ} (φ : Term A n) (x : Fin n → R) :
    φ.eval (e.comp ι) (e ∘ x) = e (φ.eval ι x) := by
  induction φ <;> simp_all [Term.eval]

theorem qf_realize_map (he : StrictMono e) {n : ℕ} (φ : Formula A n) (h : φ.IsQF)
    (x : Fin n → R) : φ.realize ι x ↔ φ.realize (e.comp ι) (e ∘ x) := by
  induction φ with
  | atom s p =>
    simp only [Formula.realize, Formula.interpret, term_eval_map]
    cases s <;> simp only [Sign.holds, ← map_zero e, he.lt_iff_lt, he.injective.eq_iff]
  | falsum | verum => rfl
  | neg p hp => exact not_congr (hp h x)
  | conj p q hp hq | disj p q hp hq =>
    have h' := Bool.and_eq_true_iff.mp (show (p.isQF && q.isQF) = true from h)
    first
    | exact and_congr (hp h'.1 x) (hq h'.2 x)
    | exact or_congr (hp h'.1 x) (hq h'.2 x)
  | ex p | all p => contradiction

end Transfer

theorem elementary : Elementary.{u,v,w} := by
  intro A _ R S _ _ _ _ _ _ _ _ e he ι n φ x
  let generate := JointGeometry.GEO13.finiteSignTestSyntax
  have hR := eliminateCorrect generate JointGeometry.GEO13.finiteSignTestSyntax_correct (R := R) φ
  have hS := eliminateCorrect generate JointGeometry.GEO13.finiteSignTestSyntax_correct (R := S) φ
  exact (hR.2 ι x).symm.trans
    ((qf_realize_map e ι he (eliminateUsing generate φ) hR.1 x).trans
      (hS.2 (e.comp ι) (e ∘ x)))

theorem sharedParameterTransfer : SharedParameterTransfer.{u,v,w} := by
  intro F R S _ _ _ _ _ _ _ _ _ _ _ i j hi hj n φ x
  let generate := JointGeometry.GEO13.finiteSignTestSyntax
  have hR := eliminateCorrect generate JointGeometry.GEO13.finiteSignTestSyntax_correct (R := R) φ
  have hS := eliminateCorrect generate JointGeometry.GEO13.finiteSignTestSyntax_correct (R := S) φ
  let ψ := eliminateUsing generate φ
  exact (hR.2 i (i ∘ x)).symm.trans
    ((qf_realize_map i (RingHom.id F) hi ψ hR.1 x).symm.trans
      ((qf_realize_map j (RingHom.id F) hj ψ hS.1 x).trans (hS.2 j (j ∘ x))))

section Projections

variable {A : Type u} [CommRing A] {R : Type v} [Field R] [LinearOrder R]

private def quantifyBlock {m : ℕ} : (k : ℕ) → Formula A (m + k) → Formula A m
  | 0, φ => φ
  | k + 1, φ => quantifyBlock k (.ex φ)

private theorem realize_quantifyBlock {m : ℕ} (k : ℕ) (φ : Formula A (m + k))
    (ι : A →+* R) (x : Fin m → R) :
    (quantifyBlock k φ).realize ι x ↔ ∃ y : Fin k → R, φ.realize ι (Fin.append x y) := by
  induction k with
  | zero =>
    have happ (y : Fin 0 → R) : Fin.append x y = x := by
      funext i
      exact Fin.append_left x y i
    simp only [quantifyBlock, happ]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ih =>
    rw [quantifyBlock, ih]
    change (∃ (y : Fin k → R) (t : R), φ.realize ι (Fin.snoc (Fin.append x y) t)) ↔ _
    simp only [← Fin.append_snoc]
    exact ⟨fun ⟨y,t,h⟩ => ⟨Fin.snoc y t,h⟩,
      fun ⟨y,h⟩ => ⟨Fin.init y, y (Fin.last k), by simpa only [Fin.snoc_init_self] using h⟩⟩

private def conjoin {m : ℕ} : List (Formula A m) → Formula A m
  | [] => .verum
  | p :: ps => .conj p (conjoin ps)

private theorem realize_conjoin {m : ℕ} (l : List (Formula A m))
    (ι : A →+* R) (x : Fin m → R) :
    (conjoin l).realize ι x ↔ ∀ p ∈ l, p.realize ι x := by
  induction l with
  | nil => simp [conjoin, Formula.realize, Formula.interpret]
  | cons p l ih =>
    change (p.realize ι x ∧ (conjoin l).realize ι x) ↔ _
    simp [ih]

end Projections

theorem projection : Projection.{u,v} := by
  intro A _ R _ _ _ _ n m ι S r hS
  obtain ⟨φ, _, hφ⟩ := hS
  let equalAt (i : Fin m) : Formula A (m + n) :=
    .atom .zero (.add (.var (Fin.natAdd m (r i))) (.neg (.var (Fin.castAdd n i))))
  let ψ := (φ.rename (Fin.natAdd m)).conj (conjoin ((List.finRange m).map equalAt))
  let η := quantifyBlock n ψ
  obtain ⟨hq, hc⟩ := eliminateCorrect _ JointGeometry.GEO13.finiteSignTestSyntax_correct (R := R) η
  refine ⟨_, hq, fun x => (Iff.trans ?_ (hc ι x).symm)⟩
  have heq (y : Fin n → R) :
      (conjoin ((List.finRange m).map equalAt)).realize ι (Fin.append x y) ↔ y ∘ r = x := by
    rw [realize_conjoin]
    simp only [List.forall_mem_map, List.mem_finRange, forall_true_left, equalAt,
      Formula.realize, Formula.interpret, Sign.holds, Term.eval, Fin.append_left,
      Fin.append_right, ← sub_eq_add_neg, sub_eq_zero]
    exact ⟨fun h => _root_.funext h, fun h => congrFun h⟩
  change x ∈ ((fun x => x ∘ r) '' S) ↔ (quantifyBlock n ψ).realize ι x
  rw [realize_quantifyBlock]
  change (∃ y ∈ S, y ∘ r = x) ↔ ∃ y, (φ.rename (Fin.natAdd m)).realize ι (Fin.append x y) ∧
    (conjoin ((List.finRange m).map equalAt)).realize ι (Fin.append x y)
  have hrename (y : Fin n → R) :
      (φ.rename (Fin.natAdd m)).realize ι (Fin.append x y) ↔ φ.realize ι y := by
    simpa only [Function.comp_def, Fin.append_right] using
      (Formula.realize_rename φ (Fin.natAdd m) ι (Fin.append x y))
  simp only [heq, hrename, hφ]

private theorem evaluateQF_correct {A : Type u} {R : Type v} [CommRing A] [CommRing R]
    [LinearOrder R] (ι : A →+* R) {n : ℕ} (φ : Formula A n) (h : φ.IsQF)
    (x : Fin n → R) : evaluateQF ι x φ = true ↔ φ.realize ι x := by
  induction φ with
  | atom s p => cases s <;> simp [evaluateQF, Formula.realize, Formula.interpret, Sign.holds]
  | falsum | verum => simp [evaluateQF, Formula.realize, Formula.interpret]
  | neg p hp =>
    change (!evaluateQF ι x p) = true ↔ ¬ p.realize ι x
    simp [← hp h x]
  | conj p q hp hq =>
    have h' := Bool.and_eq_true_iff.mp (show (p.isQF && q.isQF) = true from h)
    change (evaluateQF ι x p && evaluateQF ι x q) = true ↔ p.realize ι x ∧ q.realize ι x
    rw [Bool.and_eq_true_iff, hp h'.1 x, hq h'.2 x]
  | disj p q hp hq =>
    have h' := Bool.and_eq_true_iff.mp (show (p.isQF && q.isQF) = true from h)
    change (evaluateQF ι x p || evaluateQF ι x q) = true ↔ p.realize ι x ∨ q.realize ι x
    rw [Bool.or_eq_true_iff, hp h'.1 x, hq h'.2 x]
  | ex p | all p => contradiction

theorem decideCorrect : DecideCorrect.{v} := by
  intro generate hg R _ _ _ _ φ
  let ψ := eliminateUsing generate φ
  obtain ⟨hq, hc⟩ := eliminateCorrect generate hg (R := R) φ
  change evaluateQF (RingHom.id ℚ) Fin.elim0 ψ = true ↔ _
  have hm := qf_realize_map (Rat.castHom R) (RingHom.id ℚ) Rat.cast_strictMono ψ hq Fin.elim0
  have hx : (Rat.castHom R) ∘ (Fin.elim0 : Fin 0 → ℚ) = Fin.elim0 :=
    _root_.funext fun i => i.elim0
  rw [hx] at hm
  exact (evaluateQF_correct (RingHom.id ℚ) ψ hq Fin.elim0).trans
    (hm.trans (hc (Rat.castHom R) Fin.elim0))

/-- Decide closed rational sentences by exact rational arithmetic after elimination. -/
abbrev decideSentence := decideUsing JointGeometry.GEO13.finiteSignTestSyntax

theorem decideSentence_correct {R : Type v} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (φ : Formula ℚ 0) :
    decideSentence φ = true ↔ φ.realize (Rat.castHom R) Fin.elim0 :=
  decideCorrect _ JointGeometry.GEO13.finiteSignTestSyntax_correct φ

theorem effectiveDecision : EffectiveDecision.{v} := by
  exact ⟨JointGeometry.GEO13.finiteSignTestSyntax, JointGeometry.GEO13.finiteSignTestSyntax_correct,
    decideCorrect _ JointGeometry.GEO13.finiteSignTestSyntax_correct⟩

end JointGeometry.GEO13_QE
