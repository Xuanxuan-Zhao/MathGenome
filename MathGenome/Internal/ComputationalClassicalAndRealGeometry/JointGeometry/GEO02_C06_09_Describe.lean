import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09_Describe
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Lift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Syntax

namespace JointGeometry.CAD.Describe

open JointGeometry.Specs.CADDescribe JointGeometry.Specs.CADProjection
open JointGeometry.Specs.CADLift JointGeometry.Specs.VariableBlocks
open JointGeometry.OrderedRing
open _root_.Specs.JointGeometry.GEO13_Cylinders (stackCell)
open Set Polynomial
open scoped BigOperators

abbrev extendFormula : extendFormulaType := Specs.CADDescribe.extendFormula
abbrev describe : describeType := Specs.CADDescribe.describe

private theorem eval_powerTerm {n : ℕ} (x : Fin n → ℝ) (t : Term ℚ n) (k : ℕ) :
    (powerTerm t k).eval (algebraMap ℚ ℝ) x =
      t.eval (algebraMap ℚ ℝ) x ^ k := by
  induction k with
  | zero => simp [powerTerm, Term.eval]
  | succ k ih => simp [powerTerm, Term.eval, ih, pow_succ']

private theorem eval_monomialTerm {n : ℕ} (x : Fin n → ℝ)
    (a : Exponent n) (indices : List (Fin n)) :
    (indices.foldr (fun i t => Term.mul (powerTerm (.var i) (a i)) t)
        (.const 1)).eval (algebraMap ℚ ℝ) x =
      (indices.map fun i => x i ^ a i).prod := by
  induction indices with
  | nil => simp [Term.eval]
  | cons i indices ih => simp [Term.eval, eval_powerTerm, ih]

private theorem eval_polynomialTerm {n : ℕ} (x : Fin n → ℝ) (p : Code n) :
    (polynomialTerm p).eval (algebraMap ℚ ℝ) x = MvPolynomial.aeval x (Code.denote p) := by
  induction p with
  | nil => simp [polynomialTerm, Term.eval, Code.denote]
  | cons entry rest ih =>
    obtain ⟨a, c⟩ := entry
    change (algebraMap ℚ ℝ) c * _ + (polynomialTerm rest).eval (algebraMap ℚ ℝ) x = _
    rw [ih, eval_monomialTerm]
    have hprod : ((List.finRange n).map fun i => x i ^ a i).prod =
        (Exponent.toFinsupp a).prod fun i e => x i ^ e := by
      rw [← List.prod_toFinset _ (List.nodup_finRange n), List.toFinset_finRange,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    change _ = MvPolynomial.aeval x
      (MvPolynomial.monomial (Exponent.toFinsupp a) c + Code.denote rest)
    simp only [map_add, MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial, hprod]

private theorem signTest_iff (s : SignType) (v : ℝ) :
    (signTest s).holds v ↔ SignType.sign v = s := by
  cases s with
  | zero => exact sign_eq_zero_iff.symm
  | neg => exact sign_eq_neg_one_iff.symm
  | pos => exact sign_eq_one_iff.symm

private theorem signFormula_exact {n : ℕ} (labels : SignedFamily n) (z : Fin n → ℝ) :
    (signFormula labels).realize (algebraMap ℚ ℝ) z ↔
      ∀ entry ∈ labels, polynomialSign (Code.denote entry.1) z = entry.2 := by
  induction labels with
  | nil => simp [signFormula, Formula.realize, Formula.interpret]
  | cons entry rest ih =>
    change ((signTest entry.2).holds ((polynomialTerm entry.1).eval (algebraMap ℚ ℝ) z) ∧
      (signFormula rest).realize (algebraMap ℚ ℝ) z) ↔ _
    rw [eval_polynomialTerm, signTest_iff, ih]
    rw [List.forall_mem_cons]
    rfl

private theorem signFormula_qf {n : ℕ} (labels : SignedFamily n) :
    (signFormula labels).IsQF := by
  induction labels with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem lastDerivative_mem {n : ℕ} {fs : Finset (RationalPolynomial (n + 1))}
    {p : RationalPolynomial (n + 1)} (hp : p ∈ derivativeClosure fs)
    (x : Fin n → ℝ) (hn : (specializeLastValue x p).derivative ≠ 0) :
    ∃ q ∈ derivativeClosure fs, specializeLastValue x q =
      (specializeLastValue x p).derivative := by
  let e := lastVariableValue ℚ n
  let q := e.symm (e p).derivative
  have hq : specializeLastValue x q = (specializeLastValue x p).derivative :=
    Projection.specialize_derivative x p 1
  have hqne : q ≠ 0 := by
    intro he
    apply hn
    rw [← hq, he]
    simp [specializeLastValue]
  refine ⟨q, (mem_derivativeClosure fs q).mpr (Or.inr ⟨hqne, ?_⟩), hq⟩
  rcases (mem_derivativeClosure fs p).mp hp with hf | ⟨_, f, hf, j, hj⟩
  · exact ⟨p, hf, 1, e.apply_symm_apply _⟩
  · refine ⟨f, hf, j + 1, ?_⟩
    change e (e.symm (e p).derivative) = _
    rw [e.apply_symm_apply, Function.iterate_succ_apply', ← hj]

private def fiberFamily {n : ℕ} (fs : Finset (RationalPolynomial (n + 1))) (x : Fin n → ℝ) :
    Set (Polynomial ℝ) :=
  (specializeLastValue x) '' (↑(derivativeClosure fs) : Set (RationalPolynomial (n + 1)))

private theorem fiberFamily_closed {n : ℕ} (fs : Finset (RationalPolynomial (n + 1)))
    (x : Fin n → ℝ) :
    ∀ p ∈ fiberFamily fs x, p.derivative ≠ 0 → p.derivative ∈ fiberFamily fs x := by
  rintro _ ⟨p, hp, rfl⟩ hn
  exact lastDerivative_mem hp x hn

private theorem fiberCuts {n : ℕ} (fs : Finset (RationalPolynomial (n + 1))) {base : Cell n}
    (s : Stack base) (hproj : SignInvariantOn (Specs.CAD.project fs) base.carrier)
    (hcuts : HasLiftCuts fs s) (x : base.carrier) :
    GEO02_C06_05.rootCuts (fiberFamily fs x.val) = Set.range (fun i => s.cut i x) := by
  classical
  obtain ⟨d, m, hn⟩ := Lift.activeProduct fs base hproj
  rw [hcuts x]
  ext t
  rw [Polynomial.mem_rootSet_of_ne (hn x).1]
  change (∃ p ∈ fiberFamily fs x.val, p ≠ 0 ∧ p.eval t = 0) ↔
    (specializeLastValue x.val (∏ p ∈ activeMembers fs base, p)).eval t = 0
  rw [Projection.specialize_product, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpne, heval⟩
    refine ⟨p, ?_, heval⟩
    exact Finset.mem_filter.mpr ⟨hp, x, hpne⟩
  · rintro ⟨p, hp, heval⟩
    have hp' := Finset.mem_filter.mp hp
    have hpne : specializeLastValue x.val p ≠ 0 := by
      rcases Lift.memberDegrees fs base hproj p hp'.1 with hz | ⟨j, hj⟩
      · obtain ⟨y, hy⟩ := hp'.2
        exact (hy (hz y)).elim
      · intro he
        exact (hj x).2 (by simp [he])
    exact ⟨_, ⟨p, hp'.1, rfl⟩, hpne, heval⟩

private theorem eval_fiber {n : ℕ} (z : Fin (n + 1) → ℝ)
    (p : RationalPolynomial (n + 1)) :
    (specializeLastValue (Fin.init z) p).eval (z (Fin.last n)) = MvPolynomial.aeval z p := by
  have h := JointGeometry.VariableBlocks.evalSpecializeLast (Fin.init z) (z (Fin.last n)) p
  change (specializeLastValue (Fin.init z) p).eval (z (Fin.last n)) =
    MvPolynomial.aeval (Fin.snoc (Fin.init z) (z (Fin.last n))) p at h
  simpa only [Fin.snoc_init_self] using h

private theorem cell_of_same_signs {n : ℕ} (fs : Finset (RationalPolynomial (n + 1)))
    {base : Cell n} (s : Stack base) (i : Fin s.count ⊕ Fin (s.count + 1))
    (hproj : SignInvariantOn (Specs.CAD.project fs) base.carrier) (hcuts : HasLiftCuts fs s)
    {w z : Fin (n + 1) → ℝ} (hw : w ∈ (stackCell s i).carrier)
    (hx : Fin.init z = Fin.init w) (hz : Fin.init z ∈ base.carrier)
    (hs : ∀ p ∈ derivativeClosure fs, polynomialSign p z = polynomialSign p w) :
    z ∈ (stackCell s i).carrier := by
  classical
  let x : base.carrier := ⟨Fin.init z, hz⟩
  have hr : GEO02_C06_05.rootCuts (fiberFamily fs (Fin.init z)) =
      Set.range (fun i => s.cut i x) := fiberCuts fs s hproj hcuts x
  have hv : GEO02_C06_05.signVector (fiberFamily fs (Fin.init z)) (z (Fin.last n)) =
      GEO02_C06_05.signVector (fiberFamily fs (Fin.init z)) (w (Fin.last n)) := by
    funext q
    obtain ⟨p, hp, he⟩ := q.property
    change SignType.sign (q.val.eval _) = SignType.sign (q.val.eval _)
    rw [← he, eval_fiber]
    have he' := eval_fiber w p
    rw [← hx] at he'
    rw [he']
    exact hs p hp
  have hm := congrArg (fun S : Set ℝ => z (Fin.last n) ∈ S)
    (GEO02_C06_05.signCell_of_derivativeClosed (fiberFamily_closed fs (Fin.init z))
      (w (Fin.last n)))
  have hc : z (Fin.last n) ∈ GEO02_C06_05.rootCell
      (Set.range fun i => s.cut i x) (w (Fin.last n)) := by
    rw [← hr]
    exact hm.mp hv
  cases i with
  | inl j =>
    obtain ⟨hwbase, hwlast⟩ := hw
    have hsub : (⟨Fin.init w, hwbase⟩ : base.carrier) = x := Subtype.ext hx.symm
    rw [hsub] at hwlast
    have hroot : w (Fin.last n) ∈ Set.range (fun i => s.cut i x) := ⟨j, hwlast.symm⟩
    rw [GEO02_C06_05.rootCell, ite_eq_left hroot, Set.mem_singleton_iff] at hc
    exact ⟨hz, hc.trans hwlast⟩
  | inr j =>
    obtain ⟨hwbase, hlo, hhi⟩ := hw
    have hsub : (⟨Fin.init w, hwbase⟩ : base.carrier) = x := Subtype.ext hx.symm
    rw [hsub] at hlo hhi
    have hroot : w (Fin.last n) ∉ Set.range (fun i => s.cut i x) := by
      rintro ⟨k, hk⟩
      rcases lt_or_ge k.val j.val with h | h
      · exact (hlo k h).ne hk
      · exact (hhi k h).ne hk.symm
    rw [GEO02_C06_05.rootCell, ite_eq_right hroot] at hc
    change Disjoint (uIcc (w (Fin.last n)) (z (Fin.last n))) _ at hc
    refine ⟨hz, ?_, ?_⟩
    · intro k hk
      by_contra! h
      exact Set.disjoint_left.mp hc (Set.mem_uIcc_of_ge h (hlo k hk).le) ⟨k, rfl⟩
    · intro k hk
      by_contra! h
      exact Set.disjoint_left.mp hc (Set.mem_uIcc_of_le (hhi k hk).le h) ⟨k, rfl⟩

/-- Labeling every code from executable projection supplies the full derivative
family required by the description theorem. -/
theorem recordsSigns_projected {n : ℕ} (ps : Finset (Code (n + 1)))
    (labels : SignedFamily (n + 1)) (sample : Fin (n + 1) → ℝ)
    (hfamily : (labels.map Prod.fst).toFinset = (Code.project ps).1)
    (hsigns : ∀ entry ∈ labels, polynomialSign (Code.denote entry.1) sample = entry.2) :
    RecordsSigns labels (derivativeClosure (Code.family ps)) sample := by
  refine ⟨fun p => ?_, hsigns⟩
  change p ∈ Specs.CAD.derivativeClosure (Code.family ps) ↔ _
  rw [← (Projection.compute_exact ps).1]
  simp only [Code.family, Finset.mem_image, ← hfamily, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨entry, he, rfl⟩, hp⟩
    exact ⟨entry, he, hp⟩
  · rintro ⟨entry, he, hp⟩
    exact ⟨entry.1, ⟨entry, he, rfl⟩, hp⟩

theorem extend_exact : extendExact := by
  intro n fs base s i hproj hcuts hinv sample hsample labels hlabels parent hqf hparent
  have hrename : (parent.rename Fin.castSucc).IsQF :=
    (Formula.isQF_replace parent Term.const (Term.var ∘ Fin.castSucc)).mpr hqf
  refine ⟨?_, fun z => ?_⟩
  · change ((parent.rename Fin.castSucc).isQF && (signFormula labels).isQF) = true
    exact Bool.and_eq_true_iff.mpr ⟨hrename, signFormula_qf labels⟩
  change ((parent.rename Fin.castSucc).realize (algebraMap ℚ ℝ) z ∧
    (signFormula labels).realize (algebraMap ℚ ℝ) z) ↔ z ∈ (stackCell s i).carrier
  rw [Formula.realize_rename, show z ∘ Fin.castSucc = Fin.init z from rfl,
    hparent, signFormula_exact]
  constructor
  · rintro ⟨hz, hsigns⟩
    have himage : Fin.init z ∈ Fin.init '' (stackCell s i).carrier := by
      rw [JointGeometry.GEO13.stackCellProject s i]
      exact hz
    obtain ⟨w, hw, hx⟩ := himage
    refine cell_of_same_signs fs s i hproj hcuts hw hx.symm hz fun p hp => ?_
    obtain ⟨entry, he, rfl⟩ := (hlabels.1 p).mp hp
    exact (hsigns entry he).trans ((hinv _ hp w hw sample hsample).trans (hlabels.2 entry he)).symm
  · intro hz
    refine ⟨?_, fun entry he => ?_⟩
    · rw [← JointGeometry.GEO13.stackCellProject s i]
      exact ⟨z, hz, rfl⟩
    · have hp := (hlabels.1 (Code.denote entry.1)).mpr ⟨entry, he, rfl⟩
      exact (hinv _ hp z hz sample hsample).trans (hlabels.2 entry he)

theorem describe_exact : describeExact := by
  intro n path fs cell h
  induction h with
  | zero fs => exact ⟨rfl, fun _ => Iff.rfl⟩
  | step s i _ hproj hcuts hinv hsample hlabels ih =>
    exact extend_exact _ s i hproj hcuts hinv _ hsample _ hlabels _ ih.1 ih.2

end JointGeometry.CAD.Describe
