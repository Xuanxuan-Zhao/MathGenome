import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Prenex
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Describe
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Verify
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.CAD.QE

open OrderedRing _root_.JointGeometry.Specs Specs.CAD Specs.CADQE Specs.CADDescribe
open Specs.CAD.Verify Specs.CADProjection Specs.CADLift Specs.VariableBlocks
open Specs.CAD.Truth (Prefix realPoint stackIndex Quantifier)
open _root_.Specs.JointGeometry.GEO13_Cylinders (pointCell stackCell)
open private readPoint_exact evalCode_real_exact codeFamily_exact interpreted_sample
  sample_truth child_family_subset schedule_ofPrefix_wellFormed
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Verify
open private stack_fiber_cover stack_fiber_nonempty from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Truth
open private exists_stackCell from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders

private theorem mem_sortedCodes {n : ℕ} (codes : Finset (Code n)) (p : Code n) :
    p ∈ sortedCodes codes ↔ p ∈ codes := by
  unfold sortedCodes Code.sortByKey
  exact Finset.mem_sort _

private theorem labelsAt_exact (B : Backend) (hB : B.Exact) {n : ℕ}
    (codes : Finset (Code n)) (sample : RawSample n) (a : Fin n → RealAlgebraic)
    (ha : ∃ h, (sample.denote h).Denotes a) :
    RecordsSigns (labelsAt B codes sample) (Code.family codes) (realPoint a) := by
  obtain ⟨x, hx, hxa⟩ := (readPoint_exact B hB sample a).mpr ha
  simp only [labelsAt, hx]
  constructor
  · intro p
    simp [Code.family, mem_sortedCodes]
  · intro entry he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    simpa only [hxa] using (evalCode_real_exact B hB x p).symm

private theorem disjoin_exact {n : ℕ} (fs : List (Formula ℚ n)) :
    (∀ f ∈ fs, Formula.IsQF f) →
    (disjoin fs).IsQF ∧ ∀ x : Fin n → ℝ,
      (disjoin fs).realize (algebraMap ℚ ℝ) x ↔
        ∃ f ∈ fs, f.realize (algebraMap ℚ ℝ) x := by
  induction fs with
  | nil =>
    simp [disjoin, falseFormula, Formula.IsQF, Formula.isQF, Formula.realize, Formula.interpret]
  | cons f fs ih =>
    intro h
    obtain ⟨hq, he⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    constructor
    · exact Bool.and_eq_true_iff.mpr ⟨h f (List.mem_cons_self), hq⟩
    · intro x
      change (f.realize (algebraMap ℚ ℝ) x ∨ (disjoin fs).realize (algebraMap ℚ ℝ) x) ↔ _
      rw [he]
      simp only [List.mem_cons, exists_eq_or_imp]

private theorem subtree_truth {n : ℕ} {schedule : Schedule n} {tree : RawTree n}
    {labels : Finset (RationalPolynomial n)} {cell : Cell n} {a : Fin n → RealAlgebraic}
    (h : Interprets schedule tree labels cell a) {f : Formula ℚ n}
    (hf : schedule.formula = some f) :
    ∀ x ∈ cell.carrier, tree.sample.truth = some true ↔ f.realize (algebraMap ℚ ℝ) x := by
  have ht := sample_truth (interpreted_sample h)
  rw [hf] at ht
  obtain ⟨b, hb, he⟩ := ht
  intro x hx
  simpa only [hb, Option.some.injEq] using he x hx

private theorem subtree_invariant {n : ℕ} {schedule : Schedule n} {tree : RawTree n}
    {labels : Finset (RationalPolynomial n)} {cell : Cell n} {a : Fin n → RealAlgebraic}
    (h : Interprets schedule tree labels cell a) :
    SignInvariantOn labels cell.carrier := by
  cases schedule <;> cases tree <;> simp only [Interprets] at h
  · exact h.2.2
  · exact h.2.2.1

private def FreeLevels.restrict {k : ℕ} {A : Type} :
    {n : ℕ} → FreeLevels k n → (Fin k → A) → (Fin n → A)
  | _, .done, x => x
  | _, .step rest, x => Fin.init (FreeLevels.restrict rest x)

private theorem trueCells_exact (B : Backend) (hB : B.Exact) {k : ℕ}
    (suffix : Schedule k) (f : Formula ℚ k) (hf : suffix.formula = some f)
    {n : ℕ} (levels : FreeLevels k n)
    {path : SignPath n} {t : RawTree n} {cell : Cell n} {a : Fin n → RealAlgebraic}
    {labels : Finset (RationalPolynomial n)}
    (hs : (levels.schedule suffix).family ⊆ labels)
    (hi : Interprets (levels.schedule suffix) t labels cell a)
    (hd : Describes path (levels.schedule suffix).family cell) :
    let out := disjoin (trueCells B suffix levels path t)
    out.IsQF ∧ ∀ x, out.realize (algebraMap ℚ ℝ) x ↔
      (FreeLevels.restrict levels x ∈ cell.carrier ∧ f.realize (algebraMap ℚ ℝ) x) := by
  induction levels with
  | done =>
    obtain ⟨hq, he⟩ := JointGeometry.CAD.Describe.describe_exact hd
    have ht := subtree_truth hi hf
    by_cases hb : t.sample.truth = some true
    · simp only [trueCells, hb, beq_self_eq_true, ite_true, FreeLevels.restrict]
      obtain ⟨hq', he'⟩ := disjoin_exact [describe path] (by simpa using hq)
      refine ⟨hq', fun x => ?_⟩
      rw [he']
      simp only [List.mem_singleton, exists_eq_left, he]
      exact ⟨fun hx => ⟨hx, (ht x hx).mp hb⟩, And.left⟩
    · simp only [trueCells, beq_iff_eq, ite_eq_right hb, FreeLevels.restrict]
      obtain ⟨hq, he⟩ := disjoin_exact ([] : List (Formula ℚ k)) (by simp)
      refine ⟨hq, fun x => ?_⟩
      rw [he]
      simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      exact fun hx h => hb ((ht x hx).mpr h)
  | step rest ih =>
    cases t with
    | leaf s => exact False.elim hi
    | branch s count children =>
      let sc := rest.schedule suffix
      let codes := (Code.project (codeFamily sc)).1
      obtain ⟨_, hinv, hsign, stack, child, hcuts, _, _, hentries, hchild⟩ := hi
      have hbase : SignInvariantOn (project sc.family) cell.carrier :=
        fun p hp => hsign p (hs hp)
      have hcodes : Code.family codes = derivativeClosure sc.family :=
        (Projection.compute_exact (codeFamily sc)).1.trans
          (congrArg derivativeClosure (codeFamily_exact sc))
      have each (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
          let out := trueCells B suffix rest (.step path (labelsAt B codes (child i).sample)) (child i)
          (disjoin out).IsQF ∧
            ∀ x, (disjoin out).realize (algebraMap ℚ ℝ) x ↔
              (FreeLevels.restrict rest x ∈ (stackCell stack i).carrier ∧
                f.realize (algebraMap ℚ ℝ) x) := by
        obtain ⟨b, _, hci⟩ := hchild i
        have hsample := interpreted_sample hci
        have hds := labelsAt_exact B hB codes (child i).sample b hsample.1
        rw [hcodes] at hds
        have hdi := Describes.step stack i hd hbase hcuts
          (subtree_invariant hci) hsample.2.1 hds
        exact ih (fun p hp => Finset.mem_union_left _ hp) hci hdi
      let pieces := fun (i : Fin stack.count ⊕ Fin (stack.count + 1)) =>
        trueCells B suffix rest (.step path (labelsAt B codes (child i).sample)) (child i)
      have hq {n : ℕ} (l : List (Formula ℚ n)) (h : (disjoin l).IsQF) :
          ∀ g ∈ l, Formula.IsQF g := by
        induction l with
        | nil => simp
        | cons g l ih =>
          intro v hv
          have hh : g.IsQF ∧ (disjoin l).IsQF := Bool.and_eq_true_iff.mp h
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hh.1
          · exact ih hh.2 _ hv
      have hex (i : Fin stack.count ⊕ Fin (stack.count + 1)) (x : Fin k → ℝ) :=
        ((disjoin_exact (pieces i) (hq _ (each i).1)).2 x).symm.trans ((each i).2 x)
      simp only [trueCells, FreeLevels.restrict]
      refine ⟨(disjoin_exact _ ?_).1, fun x => ?_⟩
      · intro g hg
        obtain ⟨pair, hp, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨i, rfl⟩ := (hentries pair).mp hp
        exact hq _ (each i).1 g hg
      · have hq' : ∀ g ∈ children.entries.flatMap (fun p =>
            trueCells B suffix rest (.step path (labelsAt B codes p.2.sample)) p.2), Formula.IsQF g := by
          intro g hg
          obtain ⟨pair, hp, hg⟩ := List.mem_flatMap.mp hg
          obtain ⟨i, rfl⟩ := (hentries pair).mp hp
          exact hq _ (each i).1 g hg
        rw [(disjoin_exact _ hq').2]
        constructor
        · rintro ⟨g, hg, hx⟩
          obtain ⟨pair, hp, hg⟩ := List.mem_flatMap.mp hg
          obtain ⟨i, rfl⟩ := (hentries pair).mp hp
          obtain ⟨hi, hf⟩ := (hex i x).mp ⟨g, hg, hx⟩
          exact ⟨(GEO13.stackCellProject stack i).subset ⟨_, hi, rfl⟩, hf⟩
        · rintro ⟨hx, hf⟩
          obtain ⟨i, hi⟩ := exists_stackCell stack hx
          obtain ⟨g, hg, hx⟩ := (hex i x).mpr ⟨hi, hf⟩
          exact ⟨g, List.mem_flatMap.mpr ⟨_, (hentries _).mpr ⟨i, rfl⟩, hg⟩, hx⟩

private theorem allFreeLevels_wellFormed {k : ℕ} (n : ℕ) (levels : FreeLevels k n)
    (s : Schedule k) (h : (levels.schedule s).WellFormed true) :
    ((allFreeLevels n levels).schedule s).WellFormed true := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.step levels) ⟨rfl, h⟩

private theorem data_wellFormed {n : ℕ} (d : PrenexData n) (hm : d.matrix.IsQF) :
    d.schedule.WellFormed true :=
  allFreeLevels_wellFormed n .done _ (schedule_ofPrefix_wellFormed _ hm _ true)

theorem verifiedElimination : VerifiedElimination := by
  intro B hB n d tree hm hv
  have hi := ((JointGeometry.CAD.Verify.verification B hB d.schedule tree).mp hv).2
  have he := trueCells_exact B hB _ d.formula
    (JointGeometry.CAD.Verify.schedule_ofPrefix_formula _ _) (allFreeLevels n .done)
    (Finset.Subset.refl _) hi (Describes.zero _)
  exact ⟨he.1, fun x => (he.2 x).trans (and_iff_right (Set.mem_univ _))⟩

theorem verifiedDecision : VerifiedDecision := by
  intro B hB d tree _ hv
  have hi := ((JointGeometry.CAD.Verify.verification B hB d.schedule tree).mp hv).2
  have ht := subtree_truth hi (JointGeometry.CAD.Verify.schedule_ofPrefix_formula d.matrix d.binders)
    Fin.elim0 (Set.mem_univ _)
  exact (by
    unfold decideFrom
    cases h : tree.sample.truth with
    | none => simp [h] at ht ⊢; exact ht
    | some b => simpa [h, PrenexData.formula] using ht)

private theorem append_formula {n k m : ℕ} (block : Prefix k n) (tail : Prefix m k)
    (matrix : Formula ℚ m) :
    (block.append tail).formula matrix = block.formula (tail.formula matrix) := by
  induction block with
  | done => rfl
  | step q rest ih => cases q <;> simp [Prefix.append, Prefix.formula, ih]

private theorem witness_exact {k m n : ℕ} (block : Prefix k n) (tail : Prefix m k)
    (matrix : Formula ℚ m) (he : block.existsOnly)
    {tree : RawTree n} {labels : Finset (RationalPolynomial n)} {cell : Cell n}
    {a : Fin n → RealAlgebraic}
    (hi : Interprets (Schedule.ofPrefix matrix (block.append tail)) tree labels cell a) :
    ((witnessFrom block tree).isSome = true ↔ tree.sample.truth = some true) ∧
    ∀ s, witnessFrom block tree = some s →
      ∃ (h : s.coordinates.length = k) (y : Fin k → RealAlgebraic),
        (s.denote h).Denotes y ∧ (tail.formula matrix).realize (algebraMap ℚ ℝ) (realPoint y) := by
  induction block with
  | done =>
    have hs := interpreted_sample hi
    have hsat := subtree_truth hi
      (JointGeometry.CAD.Verify.schedule_ofPrefix_formula matrix tail) _ hs.2.1
    by_cases h : tree.sample.truth = some true
    · refine ⟨by simp [witnessFrom, h], ?_⟩
      intro s hs'
      have e : tree.sample = s := by simpa [witnessFrom, h] using hs'
      subst s
      obtain ⟨hlen, ha⟩ := hs.1
      exact ⟨hlen, a, ha, hsat.mp h⟩
    · simp [witnessFrom, h]
  | @step j q rest ih =>
    cases q with
    | all => exact False.elim he
    | ex =>
      cases tree with
      | leaf s => exact False.elim hi
      | branch sample count children =>
        have hform := JointGeometry.CAD.Verify.schedule_ofPrefix_formula matrix
          ((Prefix.step .ex rest).append tail)
        have hparent := subtree_truth hi hform (realPoint a) (interpreted_sample hi).2.1
        obtain ⟨hs, _, _, stack, child, _, _, _, hentry, hc⟩ := hi
        have childrenTruth (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
            ∀ z ∈ (stackCell stack i).carrier,
              (child i).sample.truth = some true ↔
                ((rest.append tail).formula matrix).realize (algebraMap ℚ ℝ) z := by
          obtain ⟨b, _, hb⟩ := hc i
          exact subtree_truth hb (JointGeometry.CAD.Verify.schedule_ofPrefix_formula _ _)
        have hsome : (∃ p ∈ children.entries, p.2.sample.truth = some true) ↔
            sample.truth = some true := by
          rw [show sample.truth = some true ↔ _ from hparent]
          change (∃ p ∈ children.entries, p.2.sample.truth = some true) ↔
            ∃ t : ℝ, ((rest.append tail).formula matrix).realize (algebraMap ℚ ℝ)
              (Fin.snoc (realPoint a) t)
          constructor
          · rintro ⟨p, hp, ht⟩
            obtain ⟨i, rfl⟩ := (hentry p).mp hp
            obtain ⟨t, hmem⟩ := stack_fiber_nonempty stack i hs.2.1
            exact ⟨t, (childrenTruth i _ hmem).mp ht⟩
          · rintro ⟨t, ht⟩
            obtain ⟨i, hmem⟩ := stack_fiber_cover stack hs.2.1 t
            exact ⟨_, (hentry _).mpr ⟨i, rfl⟩, (childrenTruth i _ hmem).mpr ht⟩
        let pred := fun (p : StackIndex × RawTree (j + 1)) => p.2.sample.truth == some true
        -- Keep the specification of the selected sample alongside the existence test.
        simp only [witnessFrom]
        generalize hfind : children.entries.find? pred = selected
        cases selected with
        | none =>
          have hn : sample.truth ≠ some true := by
            intro ht
            obtain ⟨p, hm, hp⟩ := hsome.mpr ht
            have hnone := (List.find?_eq_none.mp hfind) p hm
            simp [pred, hp] at hnone
          simp [RawTree.sample, hn]
        | some p =>
          have hm := List.mem_of_find?_eq_some hfind
          have hp : p.2.sample.truth = some true := by
            simpa only [pred, beq_iff_eq] using List.find?_some hfind
          obtain ⟨i, rfl⟩ := (hentry p).mp hm
          obtain ⟨b, _, hb⟩ := hc i
          obtain ⟨hx, hy⟩ := ih he hb
          exact ⟨(hx.trans (iff_of_true hp (hsome.mp ⟨_, hm, hp⟩))), hy⟩

theorem verifiedWitness : VerifiedWitness := by
  intro B hB k block d tree he _ hv
  have hi := ((JointGeometry.CAD.Verify.verification B hB _ tree).mp hv).2
  obtain ⟨hex, hsample⟩ := witness_exact block d.binders d.matrix he hi
  have ht := subtree_truth hi (JointGeometry.CAD.Verify.schedule_ofPrefix_formula _ _)
    Fin.elim0 (Set.mem_univ _)
  rw [append_formula] at ht
  exact ⟨hex.trans ht, hsample⟩

private theorem splitPrefix_formula {n : ℕ} (f : Formula ℚ n) : (splitPrefix f).formula = f := by
  induction f <;> simp_all [splitPrefix, PrenexData.formula, Prefix.formula]

private theorem splitPrefix_qf {n : ℕ} {f : Formula ℚ n}
    (h : _root_.Specs.GEO13_Prenex.PrenexShape f) : (splitPrefix f).matrix.IsQF := by
  induction h with
  | @matrix n g h => cases g <;> simp_all [splitPrefix, Formula.IsQF, Formula.isQF]
  | ex h ih => exact ih
  | all h ih => exact ih

private theorem prenex_qf {n : ℕ} (f : Formula ℚ n) : (prenex f).matrix.IsQF :=
  splitPrefix_qf (Formula.toPrenex_isPrenex f)

private theorem prenex_realize {n : ℕ} (f : Formula ℚ n) (x : Fin n → ℝ) :
    (prenex f).formula.realize (algebraMap ℚ ℝ) x ↔ f.realize (algebraMap ℚ ℝ) x := by
  rw [prenex, splitPrefix_formula]
  exact Formula.realize_toPrenex f _ x

private theorem block_realize_congr {k n : ℕ} (block : Prefix k n) (f g : Formula ℚ k)
    (h : ∀ x : Fin k → ℝ, f.realize (algebraMap ℚ ℝ) x ↔ g.realize (algebraMap ℚ ℝ) x)
    (x : Fin n → ℝ) :
    (block.formula f).realize (algebraMap ℚ ℝ) x ↔
      (block.formula g).realize (algebraMap ℚ ℝ) x := by
  induction block with
  | done => exact h x
  | @step j q rest ih =>
    cases q
    · exact exists_congr (fun t : ℝ => ih (Fin.snoc x t))
    · exact forall_congr' (fun t : ℝ => ih (Fin.snoc x t))

theorem effectiveQE_of_computesTrees (B : Backend) (hB : B.Exact)
    (run : Schedule 0 → RawTree 0) (correct : ComputesTrees B run) : EffectiveQE := by
  refine ⟨B, run, ⟨hB⟩, correct, ?_, ?_, ?_⟩
  · intro n f
    let d := prenex f
    have hm := prenex_qf f
    obtain ⟨hq, he⟩ := verifiedElimination B hB d _ hm (correct _ (data_wellFormed d hm))
    exact ⟨hq, fun x => (he x).trans (prenex_realize f x)⟩
  · intro f
    let d := prenex f
    have hm := prenex_qf f
    exact (verifiedDecision B hB d _ hm (correct _ (data_wellFormed d hm))).trans
      (prenex_realize f Fin.elim0)
  · intro k block f hb
    let d := prenex f
    let schedule := Schedule.ofPrefix d.matrix (block.append d.binders)
    have hm := prenex_qf f
    have hw : schedule.WellFormed true := schedule_ofPrefix_wellFormed _ hm _ true
    obtain ⟨hex, hs⟩ := verifiedWitness B hB block d _ hb hm (correct _ hw)
    refine ⟨hex.trans (block_realize_congr block d.formula f (prenex_realize f) _), ?_⟩
    intro s h
    obtain ⟨hlen, y, hy, hreal⟩ := hs s h
    exact ⟨hlen, y, hy, (prenex_realize f _).mp hreal⟩


open Specs.CADAlgorithm (ExactCode FiberSamples reindex)
open _root_.Specs.JointGeometry.GEO02_C05_06 (Algorithms)
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare
open _root_.Specs.JointGeometry.GEO02_C06_04 (RootProcedure realPolynomial)
open _root_.Specs.JointGeometry.GEO02_RootIsolation (candidate firstAccepted)
open private rat value value_rat value_spec value_unique poly procedure
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_04
open private productCoefficients productCoefficients_exact fiberOfCoefficients
  fiberOfCoefficients_exact equal_ordered_enumerations sampleInStack heightValue
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08
open private firstAccepted_passes from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_RootIsolation
open private indexed indexed_tags indexed_mem combineTruth TruthLabelCorrect branchTruth_labels
  leafTruth_exact isolatorValue isolatorValue_represents from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Verify

variable {C : RationalContext rationalSubfield}

private def coordinateOfTriple (t : List ℚ × ℚ × ℚ) : RawCoordinate :=
  ⟨t.1, t.2.1, t.2.2⟩

private theorem coordinate_exists (c : ExactCode C) :
    ∃ t : List ℚ × ℚ × ℚ, (coordinateOfTriple t).denote.Denotes (value c) := by
  obtain ⟨a, _, hi, ha⟩ := GEO02_C05_06_Compare.toAlgebraicCode C c.val c.property
  refine ⟨(List.ofFn (fun i : Fin (a.polynomial.natDegree + 1) => a.polynomial.coeff i.val),
    a.lower, a.upper), a, ?_, rfl, rfl, (ha _).mpr (value_spec c)⟩
  exact (GEO02_C05_06_Candidates.decode_coefficients _).symm

private def matchesCoordinate (B : Backend) (x : B.Code) (t : List ℚ × ℚ × ℚ) : Bool :=
  match B.read (coordinateOfTriple t) with
  | none => false
  | some y => B.ops.equal y x

private theorem matchesCoordinate_exact (B : Backend) (hB : B.Exact) (x : B.Code)
    (t : List ℚ × ℚ × ℚ) :
    matchesCoordinate B x t = true ↔ (coordinateOfTriple t).denote.Denotes (hB.value x) := by
  rw [hB.read]
  unfold matchesCoordinate
  split
  · simp_all
  · rename_i y hy
    rw [hy]
    simp only [Option.some.injEq, exists_eq_left']
    rw [ScalarOps.equal, beq_iff_eq, hB.ops.compareEq]
    exact Subtype.val_injective.eq_iff

private def encodeSampleCoordinate (B : Backend) (x : B.Code)
    (h : ∃ n, (candidate (matchesCoordinate B x) n).isSome) : RawCoordinate :=
  coordinateOfTriple (firstAccepted (matchesCoordinate B x) h)

private theorem encode_terminates (B : Backend) (hB : B.Exact) (x : B.Code)
    (hn : ∃ t : List ℚ × ℚ × ℚ, (coordinateOfTriple t).denote.Denotes (hB.value x)) :
    ∃ n, (candidate (matchesCoordinate B x) n).isSome := by
  obtain ⟨t, ht⟩ := hn
  exact ⟨Encodable.encode t, by
    simp [candidate, Encodable.encodek, (matchesCoordinate_exact B hB x t).mpr ht]⟩

private theorem encodeSampleCoordinate_exact (B : Backend) (hB : B.Exact) (x : B.Code)
    (h : ∃ n, (candidate (matchesCoordinate B x) n).isSome) :
    (encodeSampleCoordinate B x h).denote.Denotes (hB.value x) := by
  apply (matchesCoordinate_exact B hB x _).mp
  exact firstAccepted_passes (matchesCoordinate B x) h

private def sampleOfCodes (B : Backend) (toBackend : ExactCode C → B.Code)
    (encode : ExactCode C → RawCoordinate) {n : ℕ} (x : Fin n → ExactCode C)
    (labels : Finset (Code n)) (truth : Option Bool) : RawSample n :=
  ⟨List.ofFn (encode ∘ x), (sortedCodes labels).map fun p =>
    (p, B.ops.sign (evalCode B (toBackend ∘ x) p)), truth⟩

private def branchChildren {n count : ℕ} (child : Fin count ⊕ Fin (count + 1) → RawTree n) :
    RawChildren n :=
  (indexed (child ∘ Sum.inl) (child ∘ Sum.inr)).foldr
    (fun (i, t) rest => .cons i t rest) .nil

private theorem branchChildren_entries {n count : ℕ}
    (child : Fin count ⊕ Fin (count + 1) → RawTree n) :
    (branchChildren child).entries = indexed (child ∘ Sum.inl) (child ∘ Sum.inr) := by
  unfold branchChildren
  induction indexed (child ∘ Sum.inl) (child ∘ Sum.inr) with
  | nil => rfl
  | cons h l ih => cases h; simp [RawChildren.entries, ih]

/-- Sample and label the stacks of a schedule using finite exact arithmetic.
The independent checker takes only the schedule and the resulting raw record. -/
def buildTree (B : Backend) (toBackend : ExactCode C → B.Code)
    (encode : ExactCode C → RawCoordinate) (rational : ℚ → ExactCode C)
    (h0 : value (rational 0) = 0) (A : Algorithms C) (I : RootProcedure C) :
    {n : ℕ} → Schedule n → Finset (Code n) → (Fin n → ExactCode C) → RawTree n
  | _, .done matrix, labels, x =>
    let b := Specs.CAD.Truth.matrixTruth
      (fun t => B.ops.sign (evalCode B (toBackend ∘ x) (termCode t))) matrix
    .leaf (sampleOfCodes B toBackend encode x labels (some b))
  | _, .step q rest, labels, x =>
    let codes := (Code.project (codeFamily rest)).1
    let fiber := fiberOfCoefficients rational h0 A I (productCoefficients rational A x codes)
    let child := fun i => buildTree B toBackend encode rational h0 A I rest codes
      (Fin.snoc (α := fun _ => ExactCode C) x (fiber.height i))
    let children := branchChildren child
    let b := combineTruth q (children.entries.map fun p => p.2.sample.truth)
    .branch (sampleOfCodes B toBackend encode x labels b) fiber.count children

private theorem sampleOfCodes_correct (B : Backend) (hB : B.Exact)
    (toBackend : ExactCode C → B.Code) (heq : ∀ c, hB.value (toBackend c) = value c)
    (encode : ExactCode C → RawCoordinate) (he : ∀ c, (encode c).denote.Denotes (value c))
    {n : ℕ} (x : Fin n → ExactCode C) (labels : Finset (Code n))
    (truth : Option Bool) (f : Option (Formula ℚ n)) (cell : Cell n)
    (hx : realPoint (value ∘ x) ∈ cell.carrier)
    (ht : TruthLabelCorrect truth cell f) :
    SampleCorrect (sampleOfCodes B toBackend encode x labels truth) (Code.family labels)
      f cell (value ∘ x) := by
  refine ⟨⟨by simp [sampleOfCodes], ?_⟩, hx, ?_, ?_, ht⟩
  · intro i
    change (CoordinateCode.Denotes _ (value (x i)))
    simp only [sampleOfCodes, RawSample.denote, List.get_eq_getElem, List.getElem_ofFn]
    exact he (x i)
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨_, _, List.mem_map.mpr ⟨r, (mem_sortedCodes _ _).mpr hr, rfl⟩, rfl, rfl⟩
  · intro entry hentry
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hentry
    have hfun : (fun i => hB.value ((toBackend ∘ x) i)) = value ∘ x := funext fun i => heq _
    simpa only [hfun] using evalCode_real_exact B hB (toBackend ∘ x) p


private theorem reindex_tag {m : ℕ} (fiber : FiberSamples C) (e : fiber.count = m)
    (i : fiber.Index) : stackIndex (reindex fiber e i) = stackIndex i := by
  subst m
  cases i <;> rfl

private theorem buildTree_interprets (B : Backend) (hB : B.Exact)
    (toBackend : ExactCode C → B.Code) (heq : ∀ c, hB.value (toBackend c) = value c)
    (encode : ExactCode C → RawCoordinate) (he : ∀ c, (encode c).denote.Denotes (value c))
    (A : Algorithms C) (I : RootProcedure C) {n : ℕ} (s : Schedule n)
    (free : Bool) (hw : s.WellFormed free)
    (labels : Finset (Code n)) (x : Fin n → ExactCode C) (cell : Cell n)
    (hx : realPoint (value ∘ x) ∈ cell.carrier) (hc : IsConnected cell.carrier)
    (hlabel : SignInvariantOn (Code.family labels) cell.carrier)
    (hcover : s.family ⊆ Code.family labels) :
    Interprets s (buildTree B toBackend encode rat (by simp [value_rat]) A I s labels x)
      (Code.family labels) cell (value ∘ x) := by
  classical
  induction s generalizing free with
  | done matrix =>
    have hfun : (fun i => hB.value ((toBackend ∘ x) i)) = value ∘ x := funext fun i => heq _
    refine ⟨sampleOfCodes_correct B hB toBackend heq encode he _ _ _ _ _ hx ?_, hc, hlabel⟩
    let b := Specs.CAD.Truth.matrixTruth
      (fun t => B.ops.sign (evalCode B (toBackend ∘ x) (termCode t))) matrix
    refine ⟨b, rfl, ?_⟩
    have hx' : realPoint (fun i => hB.value ((toBackend ∘ x) i)) ∈ cell.carrier := hfun.symm ▸ hx
    exact leafTruth_exact B hB (toBackend ∘ x) matrix hw hx'
      (fun p hp => hlabel p (hcover hp))
  | @step n q rest ih =>
    let codes := (Code.project (codeFamily rest)).1
    have hclosure : Code.family codes = derivativeClosure rest.family :=
      (Projection.compute_exact (codeFamily rest)).1.trans
        (congrArg derivativeClosure (codeFamily_exact rest))
    have hbase : SignInvariantOn (project rest.family) cell.carrier :=
      fun p hp => hlabel p (hcover hp)
    obtain ⟨stack, hcuts, hconn, hsign⟩ := Lift.liftStack rest.family cell hc hbase
    let basePoint : cell.carrier := ⟨_, hx⟩
    let coeffs := productCoefficients rat A x codes
    let fiber := fiberOfCoefficients rat (by simp [value_rat]) A I coeffs
    have hp := productCoefficients_exact A x (codeFamily rest) cell hx
      (by rwa [codeFamily_exact])
    change realPolynomial (poly coeffs) =
      specializeLastValue (realPoint (value ∘ x))
        (∏ p ∈ activeMembers (Code.family (codeFamily rest)) cell, p) at hp
    rw [codeFamily_exact] at hp
    obtain ⟨_, _, hprod⟩ := Lift.activeProduct rest.family cell hbase
    obtain ⟨hmono, hr, hl, hu⟩ :=
      fiberOfCoefficients_exact A I coeffs (hp.symm ▸ (hprod basePoint).1)
    have hrange : Set.range (fun i => heightValue fiber (.inl i)) =
        Set.range (fun i => stack.cut i basePoint) := hr.trans (hp.symm ▸ (hcuts basePoint).symm)
    obtain ⟨e, heqRoot⟩ := equal_ordered_enumerations hmono (stack.strictMono_cut basePoint) hrange
    let equiv := reindex fiber e
    let point := fun (i : fiber.Index) => Fin.snoc (α := fun _ => ExactCode C) x (fiber.height i)
    let child := fun (i : fiber.Index) =>
      buildTree B toBackend encode rat (by simp [value_rat]) A I rest codes (point i)
    let children := branchChildren child
    let geomChild := child ∘ equiv.symm
    have hrest : rest.WellFormed (match q with | none => true | some _ => false) := by
      cases q with
      | none => exact hw.2
      | some _ => exact hw
    have hsi (i : fiber.Index) :
        Interprets rest (child i) (Code.family codes) (stackCell stack (equiv i))
          (value ∘ point i) := by
      apply ih _ hrest
      · change (fun j => (value (point i j) : ℝ)) ∈ _
        rw [show (fun j => (value (point i j) : ℝ)) =
          Fin.snoc (realPoint (value ∘ x)) (heightValue fiber i) from
          Fin.comp_snoc (fun c : ExactCode C => (value c : ℝ)) _ _]
        exact sampleInStack stack basePoint fiber e heqRoot hl hu i
      · exact (stackPartition stack hc).2 (equiv i) |>.2
      · simpa only [hclosure] using hsign (equiv i)
      · exact child_family_subset rest
    have ht (i : Fin stack.count ⊕ Fin (stack.count + 1)) :
        Interprets rest (geomChild i) (derivativeClosure rest.family) (stackCell stack i)
          (value ∘ point (equiv.symm i)) := by
      simpa only [geomChild, Function.comp_apply, hclosure, Equiv.apply_symm_apply] using hsi (equiv.symm i)
    have hm (p : StackIndex × RawTree (n + 1)) :
        p ∈ children.entries ↔ ∃ i, p = (stackIndex i, geomChild i) := by
      rw [branchChildren_entries, indexed_mem]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨equiv i, ?_⟩
        cases i <;> simp [geomChild, equiv, reindex_tag]
      · rintro ⟨i, rfl⟩
        refine ⟨equiv.symm i, ?_⟩
        have htag := reindex_tag fiber e (equiv.symm i)
        change stackIndex (equiv (equiv.symm i)) = _ at htag
        rw [Equiv.apply_symm_apply] at htag
        rw [htag]
        simp only [geomChild, Function.comp_apply]
        generalize equiv.symm i = j
        cases j <;> rfl
    let vals := children.entries.map fun p => p.2.sample.truth
    have hvals (v : Option Bool) : v ∈ vals ↔ ∃ i, v = (geomChild i).sample.truth := by
      simp only [vals, List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨i, rfl⟩ := (hm p).mp hp
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨_, (hm _).mpr ⟨i, rfl⟩, rfl⟩
    have htruth : TruthLabelCorrect (combineTruth q vals) cell (Schedule.step q rest).formula :=
      (branchTruth_labels stack q rest free hw _ vals _ hvals
        (fun i => sample_truth (interpreted_sample (ht i))) ⟨_, hx⟩).mp rfl
    have hsample := sampleOfCodes_correct B hB toBackend heq encode he x labels _ _ cell hx htruth
    refine ⟨hsample, hc, hlabel, stack, geomChild, hcuts, e.symm, ?_, hm, ?_⟩
    · rw [branchChildren_entries]
      exact indexed_tags _ _
    · intro i
      refine ⟨_, ?_, ht i⟩
      change Fin.init (value ∘ Fin.snoc x (fiber.height (equiv.symm i))) = _
      rw [Fin.comp_snoc, Fin.init_snoc]

/-- The root of the labelled sample tree for the given schedule. -/
noncomputable def compute (C : RationalContext rationalSubfield) (A : Algorithms C)
    (s : Schedule 0) : RawTree 0 :=
  let B := JointGeometry.CAD.Verify.algebraicBackend C A
  let hB := JointGeometry.CAD.Verify.algebraicBackend_exact C A
  let encode : ExactCode C → RawCoordinate := fun c =>
    encodeSampleCoordinate B c (encode_terminates B hB c (by
      have h : hB.value c = value c := value_unique c (isolatorValue_represents C c) |>.symm
      rw [h]
      exact coordinate_exists c))
  buildTree B id encode rat (by simp [value_rat]) A (procedure A) s (codeFamily s) Fin.elim0

theorem compute_correct (C : RationalContext rationalSubfield) (A : Algorithms C) :
    ComputesTrees (JointGeometry.CAD.Verify.algebraicBackend C A) (compute C A) := by
  intro s hs
  let B := JointGeometry.CAD.Verify.algebraicBackend C A
  let hB := JointGeometry.CAD.Verify.algebraicBackend_exact C A
  apply (JointGeometry.CAD.Verify.verification B hB s _).mpr
  refine ⟨hs, ?_⟩
  unfold compute
  have heq (c : ExactCode C) : hB.value c = value c :=
    (value_unique c (isolatorValue_represents C c)).symm
  rw [← codeFamily_exact s, show (Fin.elim0 : Fin 0 → RealAlgebraic) =
    value ∘ (Fin.elim0 : Fin 0 → ExactCode C) from Subsingleton.elim _ _]
  refine buildTree_interprets B hB id heq _ ?_ A (procedure A) s true hs _ _
    (pointCell ℝ) (Set.mem_univ _) isConnected_univ ?_ ?_
  · intro c
    rw [← heq c]
    exact encodeSampleCoordinate_exact B hB c _
  · intro p hp x hx y hy
    rw [Subsingleton.elim x y]
  · rw [codeFamily_exact]

theorem effectiveQE : EffectiveQE := by
  obtain ⟨C⟩ := JointGeometry.GEO02_C05_06_Compare.rationalContextExists
  let A := JointGeometry.GEO02_C05_06.algorithms C
  exact effectiveQE_of_computesTrees _ (JointGeometry.CAD.Verify.algebraicBackend_exact C A)
    (compute C A) (compute_correct C A)

end JointGeometry.CAD.QE
