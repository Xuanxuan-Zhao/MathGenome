import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09_Truth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_CADDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.CAD.Truth

open JointGeometry.OrderedRing
open JointGeometry.Specs (RealAlgebraic)
open JointGeometry.Specs.CAD.Truth
open _root_.Specs.JointGeometry.GEO13_Cylinders (stackCell)
open private exists_stackCell from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders

private theorem sign_comparison (s : Sign) (r : ℝ) :
    SignType.sign r = comparisonSign s ↔ s.holds r := by
  cases s
  · exact sign_eq_neg_one_iff
  · exact sign_eq_zero_iff
  · exact sign_eq_one_iff

private theorem matrixTruth_correct {n : ℕ} (matrix : Formula ℚ n)
    (signOf : Term ℚ n → SignType) (x : Fin n → ℝ) (hq : matrix.IsQF)
    (hs : ∀ t, t.toPolynomial ∈ matrixPolynomials matrix →
      signOf t = polynomialSign t.toPolynomial x) :
    matrixTruth signOf matrix = true ↔ matrix.realize (algebraMap ℚ ℝ) x := by
  induction matrix with
  | atom s t =>
      have ht := hs t (by simp [matrixPolynomials])
      have he := t.eval_toPolynomial (algebraMap ℚ ℝ) x
      simpa only [matrixTruth, decide_eq_true_eq, ht, polynomialSign, Specs.CAD.polynomialSign,
        MvPolynomial.aeval_def, he, Formula.realize, Formula.interpret] using
        sign_comparison s (t.eval (algebraMap ℚ ℝ) x)
  | falsum => simp [matrixTruth, Formula.realize, Formula.interpret]
  | verum => simp [matrixTruth, Formula.realize, Formula.interpret]
  | neg f ih =>
      have hf := ih signOf x hq hs
      change (!matrixTruth signOf f) = true ↔ ¬f.realize (algebraMap ℚ ℝ) x
      simpa only [Bool.not_eq_true', Bool.eq_false_iff] using not_congr hf
  | conj f g ihf ihg =>
      have hfg : f.IsQF ∧ g.IsQF := by
        simpa only [Formula.IsQF, Formula.isQF, Bool.and_eq_true] using hq
      have hf := ihf signOf x hfg.1 (fun t ht => hs t (Finset.mem_union_left _ ht))
      have hg := ihg signOf x hfg.2 (fun t ht => hs t (Finset.mem_union_right _ ht))
      simp only [matrixTruth, Bool.and_eq_true, hf, hg, Formula.realize, Formula.interpret]
  | disj f g ihf ihg =>
      have hfg : f.IsQF ∧ g.IsQF := by
        simpa only [Formula.IsQF, Formula.isQF, Bool.and_eq_true] using hq
      have hf := ihf signOf x hfg.1 (fun t ht => hs t (Finset.mem_union_left _ ht))
      have hg := ihg signOf x hfg.2 (fun t ht => hs t (Finset.mem_union_right _ ht))
      simp only [matrixTruth, Bool.or_eq_true, hf, hg, Formula.realize, Formula.interpret]
  | ex _ _ => simp [Formula.IsQF, Formula.isQF] at hq
  | all _ _ => simp [Formula.IsQF, Formula.isQF] at hq

private theorem stack_fiber_nonempty {n : ℕ} {cell : Cell n} (stack : Stack cell)
    (i : Fin stack.count ⊕ Fin (stack.count + 1)) {x : Fin n → ℝ}
    (hx : x ∈ cell.carrier) : ∃ t : ℝ, Fin.snoc x t ∈ (stackCell stack i).carrier := by
  have hp := JointGeometry.GEO13.stackCellProject stack i
  obtain ⟨z, hz, hinit⟩ := hp.symm.subset hx
  refine ⟨z (Fin.last n), ?_⟩
  rw [← hinit, Fin.snoc_init_self]
  exact hz

private theorem stack_fiber_cover {n : ℕ} {cell : Cell n} (stack : Stack cell)
    {x : Fin n → ℝ} (hx : x ∈ cell.carrier) (t : ℝ) :
    ∃ i, Fin.snoc x t ∈ (stackCell stack i).carrier :=
  exists_stackCell stack (by simpa only [Fin.init_snoc] using hx)

private theorem sample_of_interprets {n m : ℕ} {family : Finset (RationalPolynomial m)}
    {pre : Prefix m n} {tree : SampleTree n} {cell : Cell n} {a : Fin n → RealAlgebraic}
    (h : Interprets family pre tree cell a) :
    (sampleAtRoot tree).Denotes a ∧ realPoint a ∈ cell.carrier := by
  cases pre <;> cases tree <;> simp only [Interprets] at h
  all_goals exact ⟨h.1, h.2.1⟩

/-- The propagated Boolean decides the suffix at every point of its cell. -/
theorem truth_correct : TruthStatement := by
  intro n m pre matrix read tree cell a hq hread ht x hx
  induction pre with
  | done =>
      cases tree with
      | branch s count children => exact (show False from ht).elim
      | leaf s =>
          obtain ⟨ha, hac, hinv⟩ := ht
          apply matrixTruth_correct matrix (read s) x hq
          intro term hm
          exact (hread a ha term hm).trans (hinv _ hm _ hac _ hx)
  | @step n q rest ih =>
      cases tree with
      | leaf s => exact (show False from ht).elim
      | branch s count children =>
          obtain ⟨_, _, stack, childAt, _, _, hentries, hchildren⟩ := ht
          have hin (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
              (stackIndex i, childAt i) ∈ entries children :=
            (hentries _).2 ⟨i, rfl⟩
          have hchild (i : Fin stack.count ⊕ Fin (stack.count + 1)) (t : ℝ)
              (hz : Fin.snoc x t ∈ (stackCell stack i).carrier) :
              truth read matrix rest (childAt i) = true ↔
                (rest.formula matrix).realize (algebraMap ℚ ℝ) (Fin.snoc x t) := by
            obtain ⟨y, _, hy⟩ := hchildren i
            exact ih (childAt i) (stackCell stack i) y (hread _ (hin i)) hy (Fin.snoc x t) hz
          cases q with
          | ex =>
              change (entries children).any (fun pair => truth read matrix rest pair.2) =
                true ↔ ∃ t : ℝ, _
              rw [List.any_eq_true]
              constructor
              · rintro ⟨pair, hp, hb⟩
                obtain ⟨i, rfl⟩ := (hentries pair).1 hp
                obtain ⟨t, hz⟩ := stack_fiber_nonempty stack i hx
                exact ⟨t, (hchild i t hz).1 hb⟩
              · rintro ⟨t, ht⟩
                obtain ⟨i, hz⟩ := stack_fiber_cover stack hx t
                exact ⟨(stackIndex i, childAt i), hin i, (hchild i t hz).2 ht⟩
          | all =>
              change (entries children).all (fun pair => truth read matrix rest pair.2) =
                true ↔ ∀ t : ℝ, _
              rw [List.all_eq_true]
              constructor
              · intro hb t
                obtain ⟨i, hz⟩ := stack_fiber_cover stack hx t
                exact (hchild i t hz).1 (hb _ (hin i))
              · intro hall pair hp
                obtain ⟨i, rfl⟩ := (hentries pair).1 hp
                obtain ⟨t, hz⟩ := stack_fiber_nonempty stack i hx
                exact (hchild i t hz).2 (hall t)

private theorem selected_child {n m : ℕ} {rest : Prefix m (n + 1)}
    {matrix : Formula ℚ m} {read : SignReader m} {s : Sample n} {count : ℕ}
    {children : SampleChildren (n + 1)} {cell : Cell n} {a : Fin n → RealAlgebraic}
    {pair : StackIndex × SampleTree (n + 1)}
    (hq : matrix.IsQF)
    (hread : ExactSigns matrix read (.step .ex rest) (.branch s count children))
    (ht : Interprets (matrixPolynomials matrix) (.step .ex rest)
      (.branch s count children) cell a)
    (hp : firstTrueChild read matrix rest children = some pair) :
    pair ∈ entries children ∧ ∃ (childCell : Cell (n + 1)) (y : Fin (n + 1) → RealAlgebraic),
      Fin.init y = a ∧ Interprets (matrixPolynomials matrix) rest pair.2 childCell y ∧
      ExactSigns matrix read rest pair.2 ∧
        (rest.formula matrix).realize (algebraMap ℚ ℝ) (realPoint y) := by
  have hm := List.mem_of_find?_eq_some hp
  have hb := List.find?_some hp
  refine ⟨hm, ?_⟩
  obtain ⟨_, _, stack, childAt, _, _, hentries, hchildren⟩ := ht
  obtain ⟨i, rfl⟩ := (hentries pair).1 hm
  obtain ⟨y, hinit, hy⟩ := hchildren i
  have hreadChild := hread _ hm
  exact ⟨stackCell stack i, y, hinit, hy, hreadChild,
    (truth_correct rest matrix read (childAt i) (stackCell stack i) y hq hreadChild hy
      (realPoint y) (sample_of_interprets hy).2).mp hb⟩

/-- A selected child extends the parent sample and realizes the remaining suffix. -/
theorem firstTrueChild_correct : FirstTrueChildStatement := by
  intro n m rest matrix read s count children cell a hq hread ht
  constructor
  · have hc := truth_correct (.step .ex rest) matrix read (.branch s count children) cell a
      hq hread ht (realPoint a) (sample_of_interprets ht).2
    simpa only [firstTrueChild, List.isSome_find?, truth] using hc
  · intro pair hp
    obtain ⟨hm, childCell, y, hinit, hy, _, htrue⟩ := selected_child hq hread ht hp
    exact ⟨hm, y, (sample_of_interprets hy).1, hinit, htrue⟩

/-- Repeated existential selection produces an exact terminal witness extending
the initial sample. This includes a sentence at the zero-coordinate root. -/
theorem witness_correct : WitnessStatement := by
  intro n m pre matrix read tree cell a hq hread hex ht
  induction pre with
  | done =>
      cases tree with
      | branch s count children => exact (show False from ht).elim
      | leaf s =>
          obtain ⟨hd, hac⟩ := sample_of_interprets ht
          have hc := truth_correct Prefix.done matrix read (.leaf s) cell a
            hq hread ht (realPoint a) hac
          constructor
          · change matrixTruth (read s) matrix = true ↔ _ at hc
            change (if matrixTruth (read s) matrix then some s else none).isSome = true ↔ _
            by_cases hb : matrixTruth (read s) matrix = true <;> simpa [hb] using hc
          · intro sample hw
            change (if matrixTruth (read s) matrix then some s else none) = some sample at hw
            split at hw
            next hb =>
              cases hw
              exact ⟨a, hd, rfl, hc.mp hb⟩
            next => contradiction
  | @step n q rest ih =>
      cases q with
      | all => exact (show False from hex).elim
      | ex =>
          cases tree with
          | leaf s => exact (show False from ht).elim
          | branch s count children =>
              have hc := firstTrueChild_correct rest matrix read s count children cell a hq hread ht
              have hw : witness read matrix (.step .ex rest) (.branch s count children) =
                  (firstTrueChild read matrix rest children).bind
                    (fun pair => witness read matrix rest pair.2) := rfl
              rw [hw]
              cases hp : firstTrueChild read matrix rest children with
              | none =>
                  exact ⟨by simpa [hp] using hc.1, fun sample hs => by simp at hs⟩
              | some pair =>
                  obtain ⟨_, childCell, y, hinit, hy, hreadChild, htruth⟩ :=
                    selected_child hq hread ht hp
                  obtain ⟨hfound, hsound⟩ := ih pair.2 childCell y hreadChild hex hy
                  refine ⟨iff_of_true (hfound.mpr htruth) (hc.1.mp (by simp [hp])), ?_⟩
                  intro sample hs
                  obtain ⟨z, hd, hz, hmatrix⟩ := hsound sample hs
                  exact ⟨z, hd, congrArg Fin.init hz |>.trans hinit, hmatrix⟩

/-- At the boundary of an initial existential block, the selected recorded
subtree realizes the remaining suffix at its exact sample. -/
theorem blockWitness_correct : BlockWitnessStatement := by
  intro n m k block rest matrix read tree cell a hq hread hex ht
  induction block with
  | done =>
      have hac := (sample_of_interprets ht).2
      have hc := truth_correct rest matrix read tree cell a hq hread ht (realPoint a) hac
      constructor
      · change (if truth read matrix rest tree then some tree else none).isSome = true ↔ _
        by_cases hb : truth read matrix rest tree = true <;> simpa [hb, Prefix.append] using hc
      · intro subtree hw
        change (if truth read matrix rest tree then some tree else none) = some subtree at hw
        split at hw
        next hb =>
          cases hw
          exact ⟨cell, a, rfl, (sample_of_interprets ht).1, ht, hread, hc.mp hb⟩
        next => contradiction
  | @step n q block ih =>
      cases q with
      | all => exact (show False from hex).elim
      | ex =>
          cases tree with
          | leaf s => exact (show False from ht).elim
          | branch s count children =>
              have hc := firstTrueChild_correct (block.append rest) matrix read s count
                children cell a hq hread ht
              have hw : blockWitness read matrix rest (.step .ex block) (.branch s count children) =
                  (firstTrueChild read matrix (block.append rest) children).bind
                    (fun pair => blockWitness read matrix rest block pair.2) := rfl
              rw [hw]
              cases hp : firstTrueChild read matrix (block.append rest) children with
              | none =>
                  exact ⟨by simpa [hp, Prefix.append] using hc.1, fun subtree hs => by simp at hs⟩
              | some pair =>
                  obtain ⟨_, childCell, y, hinit, hy, hreadChild, htruth⟩ :=
                    selected_child hq hread ht hp
                  obtain ⟨hfound, hsound⟩ := ih pair.2 childCell y hreadChild hex hy
                  refine ⟨iff_of_true (hfound.mpr htruth) (hc.1.mp (by simp [hp])), ?_⟩
                  intro subtree hs
                  obtain ⟨endCell, b, hb, hd, hinterp, hsigns, hrest⟩ := hsound subtree hs
                  exact ⟨endCell, b, (congrArg Fin.init hb).trans hinit,
                    hd, hinterp, hsigns, hrest⟩

abbrev matrixTruth := @JointGeometry.Specs.CAD.Truth.matrixTruth
abbrev truth := @JointGeometry.Specs.CAD.Truth.truth
abbrev firstTrueChild := @JointGeometry.Specs.CAD.Truth.firstTrueChild
abbrev witness := @JointGeometry.Specs.CAD.Truth.witness
abbrev blockWitness := @JointGeometry.Specs.CAD.Truth.blockWitness

end JointGeometry.CAD.Truth
