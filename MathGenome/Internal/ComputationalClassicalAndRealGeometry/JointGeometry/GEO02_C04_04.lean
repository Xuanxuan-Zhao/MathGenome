import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_04_Step
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_02
import Mathlib.Algebra.MvPolynomial.Equiv
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Sort

namespace JointGeometry.GEO02.GradedResolution

open Specs.JointGeometry.GEO02.ModuleDefs Specs.JointGeometry.GEO02.ModuleDivision
open Specs.JointGeometry.GEO02.StandardTerms Specs.JointGeometry.GEO02.Schreyer
open Specs.JointGeometry.GEO02.ResolutionDefs Specs.JointGeometry.GEO02.ResolutionStep
open Specs.JointGeometry.GEO02.ModuleBuchberger
open Specs.JointGeometry.GEO02.GradedResolution

noncomputable section

variable {k : Type*} [Field k] {n r s l : ℕ}

private theorem columns_mulVecLin (G : Fin s → FreeModule k n r) :
    (columns G).mulVecLin = relationMap G := by
  ext v i
  simp [columns, Matrix.mulVec, dotProduct, relationMap, mul_comm]

private theorem range_empty_matrix (A : Matrix (Fin r) (Fin 0) (Polynomial k n)) :
    LinearMap.range A.mulVecLin = ⊥ :=
  LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)

private theorem ker_empty_matrix (A : Matrix (Fin r) (Fin 0) (Polynomial k n)) :
    LinearMap.ker A.mulVecLin = ⊥ :=
  LinearMap.ker_eq_bot.mpr (fun _ _ _ => Subsingleton.elim _ _)

private def degreeZeroResolution {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (hom : isHomogeneousSubmodule target N)
    (shifts : Fin s → ℤ) (A : FreeModule k n s →ₗ[Polynomial k n] (FreeModule k n r ⧸ N))
    (graded : ∀ d, (freeDegreePiece shifts d).map (A.restrictScalars k) ≤
      quotientDegreePiece target N d) (bij : Function.Bijective A) :
    FiniteGradedFreeResolution target N where
  homogeneous := hom
  length := 0
  rank | 0 => s | _ + 1 => 0
  rank_eq_zero | 0, h => by omega | _ + 1, _ => rfl
  shifts | 0 => shifts | _ + 1 => Fin.elim0
  differential _ := 0
  differential_degree_zero
    | 0, i => Fin.elim0 i
    | _ + 1, i => Fin.elim0 i
  augmentation := A
  augmentation_degree_zero := graded
  augmentation_surjective := bij.2
  exact_augmentation := (range_empty_matrix _).trans (LinearMap.ker_eq_bot.mpr bij.1).symm
  exact_differential
    | 0 => (range_empty_matrix _).trans (ker_empty_matrix _).symm
    | _ + 1 => (range_empty_matrix _).trans (ker_empty_matrix _).symm

private theorem term_homogeneous (shifts : Fin r → ℤ) (i : Fin r) :
    isHomogeneous shifts (shifts i) (termVector (k := k) ((0 : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n), i)) := by
  classical
  intro ⟨a, j⟩ hj
  rw [mem_support] at hj
  change (if j = i then MvPolynomial.monomial 0 (1 : k) else 0).coeff a ≠ 0 at hj
  split at hj
  · rename_i h
    subst j
    rw [MvPolynomial.coeff_monomial] at hj
    split at hj
    · rename_i h
      subst a
      simp [termDegree]
    · exact (hj rfl).elim
  · exact (hj rfl).elim


end

section Coded

variable {k : Type*} [Field k] {n r s : ℕ}
  {E : EffectiveField k} {storage : StorageOrder n} {o : TermOrder n r}

open private headCode headCode_spec rawTerm finiteExponent inspectHead inspect_none inspect_some
  codedDifference codedDifference_denote from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide
open private unitRow evaluateRow_unit quotientRows zeroVector_denote addCodeVectors_denote
  criticalCombination criticalCombination_denote criticalCode criticalCode_denote
  inverseHeadCodeOfInspect inverseHeadCode_value scaleCode scaleCode_denote
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_02
open private keyOrder key_le divides_trans head_eq_of_divides_of_sum_le pairRight_omitsPrefix
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_04_Step
open private basisOfHeadCover leadingTerm_neg_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_03
open private weightWithPosition_injective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ModuleDefs
open private isZero_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01

set_option allowUnsafeReducibility true in
attribute [local reducible] CodedState.denote State.head

private def codedHead (B : CodedState E storage o) (i : Fin B.size) : Term n r :=
  rawTerm (headCode o (B.basis i) (B.nonzero i))

private theorem codedHead_correct (B : CodedState E storage o) : codedHead B = B.denote.head :=
  funext fun i => headCode_spec o (B.basis i) (B.nonzero i)

private def decideDivides (u v : Term n r) : Decidable (divides u v) := by
  unfold divides
  infer_instance

private def prune (B : CodedState E storage o) (key : Term n r → ℕ) :
    Pruning B key := by
  let H := codedHead B
  let d (i : Fin B.size) := ∑ a : Fin n, (H i).1 a
  let D := keyOrder d
  letI (u v : Term n r) := decideDivides u v
  let keep (i : Fin B.size) := ∀ j, divides (H j) (H i) → D.le i j
  letI (i : Fin B.size) : Decidable (keep i) := by
    unfold keep
    letI := D
    infer_instance
  let order := keyOrder (fun i => key (H i))
  let selected := Finset.univ.filter keep
  let e := @Finset.orderEmbOfFin _ order selected selected.card rfl
  have hmem (i) : keep (e i) := (Finset.mem_filter.mp (@Finset.orderEmbOfFin_mem _ order selected _ rfl i)).2
  have hH (i) : H i = B.denote.head i := congrFun (codedHead_correct B) i
  refine ⟨selected.card, e.toEmbedding, H ∘ e, fun j => hH (e j), ?_, ?_, ?_⟩
  · intro i
    let : LinearOrder (Fin B.size) := D
    let divisors := Finset.univ.filter (fun j => divides (H j) (H i))
    have nonempty : divisors.Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun _ => le_rfl⟩⟩
    let j := divisors.min' nonempty
    have hj : divides (H j) (H i) := (Finset.mem_filter.mp (divisors.min'_mem nonempty)).2
    have retain : keep j := by
      intro k hk
      exact divisors.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, divides_trans hk hj⟩)
    have hit : j ∈ Set.range e := by
      rw [@Finset.range_orderEmbOfFin _ order]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, retain⟩
    obtain ⟨a, ha⟩ := hit
    refine ⟨a, ?_⟩
    change divides (B.denote.head (e a)) (B.denote.head i)
    rw [← hH (e a), ← hH i, ha]
    exact hj
  · intro i j hij hd
    change divides (B.denote.head (e i)) (B.denote.head (e j)) at hd
    simp only [← hH] at hd
    have back := hmem j (e i) hd
    have eq := head_eq_of_divides_of_sum_le hd (key_le d back)
    have rev : divides (H (e j)) (H (e i)) := by
      rw [eq]
      exact ⟨rfl, fun _ => le_rfl⟩
    exact hij (e.injective (@le_antisymm _ D.toPartialOrder _ _ (hmem i (e j) rev) back))
  · intro i j hij
    change key (B.denote.head (e i)) ≤ key (B.denote.head (e j))
    simp only [← hH]
    exact key_le (fun i => key (H i)) (e.map_rel_iff.mpr hij)

private theorem Pruning.groebner {B : CodedState E storage o} {key : Term n r → ℕ}
    (P : Pruning B key) {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (basis : isGroebnerBasis o B.denote.basis N) :
    isGroebnerBasis o P.state.denote.basis N := by
  obtain ⟨_, gen, init⟩ := basis
  have belongs : ∀ i, P.state.denote.basis i ∈ N :=
    fun i => gen ▸ Submodule.subset_span (Set.mem_range_self (P.index i))
  have headCover (v : FreeModule k n r) (mem : v ∈ N) (hv : v ≠ 0) :
      ∃ i, divides (P.state.denote.head i) (leadingTerm o v hv) := by
    have ht : termVector (leadingTerm o v hv) ∈ initialSubmodule o N :=
      Submodule.subset_span ⟨v, mem, hv, rfl⟩
    rw [← init] at ht
    obtain ⟨i, hi⟩ := (JointGeometry.GEO02.StandardTerms.memHeadSpan (k := k) B.denote.head _).mp ht
    obtain ⟨j, hj⟩ := P.cover i
    exact ⟨j, divides_trans hj hi⟩
  obtain ⟨hg, hi⟩ := basisOfHeadCover o N P.state.denote.basis P.state.nonzero
    P.state.monic belongs headCover
  exact ⟨P.state.nonzero, hg, hi⟩

private def pairEnumeration (H : Fin s → Term n r) : Σ m, Fin m ≃ SamePositionPair H := by
  let pairs := (Finset.univ : Finset (Lex (Fin s × Fin s))).filter
    (fun p => (ofLex p).1 < (ofLex p).2 ∧ (H (ofLex p).1).2 = (H (ofLex p).2).2)
  let ix := pairs.orderIsoOfFin rfl
  refine ⟨pairs.card, ix.toEquiv.trans ?_⟩
  refine ⟨fun p => ⟨ofLex p.val, (Finset.mem_filter.mp p.property).2⟩,
    fun p => ⟨toLex p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩⟩,
    fun _ => rfl, fun _ => rfl⟩

private noncomputable def coordinateUnits (k : Type*) [Field k] (n s : ℕ) (i : Fin s) : FreeModule k n s :=
  termVector (0, i)

private theorem evaluate_units (v : FreeModule k n s) :
    evaluateRow (coordinateUnits k n s) v = v := by
  classical
  funext j
  simp [evaluateRow, coordinateUnits, termVector, Finset.sum_apply, Pi.smul_apply]

private theorem unitRow_correct (i : Fin s) :
    (unitRow (E := E) (storage := storage) i).denote = coordinateUnits k n s i := by
  rw [← evaluateRow_unit (E := E) (storage := storage) (coordinateUnits k n s) i, evaluate_units]

private theorem monomial_smul_unit (i : Fin s) (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) :
    MvPolynomial.monomial a (1 : k) • coordinateUnits k n s i = termVector (a, i) := by
  funext j
  by_cases h : j = i
  · simp [coordinateUnits, termVector, h]
  · simp [coordinateUnits, termVector, h]

private theorem quotientRows_correct (es : List (CodedEntry n r s))
    (hv : ∀ e ∈ es, e.Valid E.toScalarCoding) :
    (quotientRows (fun i => unitRow (E := E) (storage := storage) i) es hv).denote =
      quotients (es.map (CodedEntry.denote E.toScalarCoding)) := by
  induction es with
  | nil => exact zeroVector_denote
  | cons e es ih =>
    rcases e with ⟨i, a, c⟩ | ⟨i, a, c⟩
    · rw [quotientRows]
      split
      · rename_i hz
        rw [ih]
        funext j
        simp [CodedEntry.denote, quotients, (isZero_iff _).mp hz]
      · rw [addCodeVectors_denote, scaleCode_denote, unitRow_correct, ih]
        funext j
        by_cases h : j = i
        · simp [coordinateUnits, termVector, h, quotients, CodedEntry.denote, Pi.smul_apply]
        · simp [coordinateUnits, termVector, h, quotients, CodedEntry.denote, Pi.smul_apply]
    · exact ih _

private theorem criticalUnits_correct (B : CodedState E storage o) (i j : Fin B.size) :
    (criticalCombination B i j (unitRow (t := B.size) i) (unitRow j)).denote =
      termVector (pairLeft B.denote.head i j) - termVector (pairRight B.denote.head i j) := by
  rw [criticalCombination_denote, unitRow_correct, unitRow_correct, monomial_smul_unit,
    monomial_smul_unit]
  rfl

private theorem signed_lift_leading {o₁ o₂ : TermOrder n s} {u v : FreeModule k n s}
    (eq : o₁ = o₂) (huv : u = -v) (hu : u ≠ 0) (hv : v ≠ 0) :
    leadingTerm o₁ u hu = leadingTerm o₂ v hv ∧
      leadingCoefficient o₁ u hu = -leadingCoefficient o₂ v hv := by
  subst o₁
  subst u
  refine ⟨leadingTerm_neg_eq o₂ v hv, ?_⟩
  unfold leadingCoefficient
  rw [leadingTerm_neg_eq o₂ v hv]
  change (-(v _)).coeff _ = -(v _).coeff _
  simp

private def schreyerKey (H : Fin s → Term n r) (t : Term n s) : Term n r × Fin s :=
  ((finiteExponent (fun i => t.1 i + (H t.2).1 i), (H t.2).2), t.2)

private theorem schreyerKey_correct (H : Fin s → Term n r) (t : Term n s) :
    schreyerKey H t = (weightedTerm H t, t.2) := by
  refine Prod.ext (Prod.ext (Finsupp.ext fun i => ?_) rfl) rfl
  exact (Finsupp.add_apply _ _ _).symm

private abbrev schreyerLinearOrderFromKey (o : TermOrder n r)
    (key : Term n s → Term n r × Fin s) (inj : Function.Injective key) :
    LinearOrder (Term n s) :=
  letI := o.order
  LinearOrder.lift' (fun t => toLex (key t)) (fun _ _ h => inj (congrArg ofLex h))

private theorem schreyerKey_injective (H : Fin s → Term n r) :
    Function.Injective (schreyerKey H) := by
  intro u v eq
  apply weightWithPosition_injective H
  simpa only [schreyerKey_correct] using eq

private abbrev codeSchreyerLinearOrder (o : TermOrder n r) (H : Fin s → Term n r) :
    LinearOrder (Term n s) :=
  schreyerLinearOrderFromKey o (schreyerKey H) (schreyerKey_injective H)

private theorem codeSchreyerLinearOrder_correct (o : TermOrder n r) (H : Fin s → Term n r) :
    codeSchreyerLinearOrder o H = (schreyerOrder o H).order := by
  have congrKey (f g : Term n s → Term n r × Fin s) (hf : Function.Injective f)
      (hg : Function.Injective g) (eq : f = g) :
      schreyerLinearOrderFromKey o f hf = schreyerLinearOrderFromKey o g hg := by
    subst g
    rfl
  exact congrKey _ _ (schreyerKey_injective H) (weightWithPosition_injective H)
    (funext (schreyerKey_correct H))

private def codeSchreyerOrder (o : TermOrder n r) (H : Fin s → Term n r) :
    TermOrder n s where
  order := codeSchreyerLinearOrder o H
  wellFounded := by rw [codeSchreyerLinearOrder_correct]; exact (schreyerOrder o H).wellFounded
  multiply_lt := by rw [codeSchreyerLinearOrder_correct]; exact (schreyerOrder o H).multiply_lt
  zero_le := by rw [codeSchreyerLinearOrder_correct]; exact (schreyerOrder o H).zero_le

private theorem codeSchreyerOrder_correct (o : TermOrder n r) (H : Fin s → Term n r) :
    codeSchreyerOrder o H = schreyerOrder o H := by
  have ext (X Y : TermOrder n s) (h : X.order = Y.order) : X = Y := by
    cases X
    cases Y
    cases h
    rfl
  exact ext _ _ (codeSchreyerLinearOrder_correct o H)

private noncomputable def decodedTrace (es : List (CodedEntry n r s)) :
    List (Entry k n r s) :=
  es.map (CodedEntry.denote E.toScalarCoding)

private noncomputable def decodedLift (B : CodedState E storage o)
    (p : SamePositionPair B.denote.head) (es : List (CodedEntry n r B.size)) :
    FreeModule k n B.size :=
  liftVector B.denote.head p.val.1 p.val.2 (decodedTrace (E := E) es)

private def buildPairLifts (B : CodedState E storage o)
    (hgb : isGroebnerBasis o B.denote.basis (generated B.denote.basis)) : PairLifts B := by
  let H := codedHead B
  have he : H = B.denote.head := codedHead_correct B
  let enumeration := pairEnumeration H
  let e : Fin enumeration.1 ≃ SamePositionPair B.denote.head :=
    he ▸ enumeration.2
  let S := codeSchreyerOrder o H
  have hS : S = schreyerOrder o B.denote.head :=
    (codeSchreyerOrder_correct o H).trans (congrArg (schreyerOrder o) he)
  let run (p : SamePositionPair B.denote.head) :=
    JointGeometry.GEO02.ModuleDivision.divideCoded o B.basis B.nonzero B.monic
      (criticalCode B p.val.1 p.val.2)
  have checks (p : SamePositionPair B.denote.head) :
      Runs o B.denote.basis B.nonzero (B.denote.critical p.val.1 p.val.2 p.property.2)
        (decodedTrace (E := E) (run p).val) := by
    rw [← criticalCode_denote B p.val.1 p.val.2 p.property.2]
    exact (run p).property.2
  have cert := (JointGeometry.GEO02.Schreyer.schreyerBasis E o B.denote.basis
    B.nonzero B.monic hgb).2 (fun p => decodedTrace (E := E) (run p).val) checks
  have hL (p : SamePositionPair B.denote.head) : decodedLift B p (run p).val ≠ 0 := (cert.1 p).2.2.choose
  let C (i : Fin enumeration.1) :=
    let p := e i
    codedDifference
      (quotientRows (fun j => unitRow j) (run p).val (run p).property.1)
      (criticalCombination B p.val.1 p.val.2 (unitRow p.val.1) (unitRow p.val.2))
  have ident (i : Fin enumeration.1) : (C i).denote = -decodedLift B (e i) (run (e i)).val := by
    change (codedDifference _ _).denote = _
    rw [codedDifference_denote, quotientRows_correct,
      criticalUnits_correct B (e i).val.1 (e i).val.2]
    exact (neg_sub _ _).symm
  have nz (i : Fin enumeration.1) : (C i).denote ≠ 0 :=
    by
      rw [ident, neg_ne_zero]
      exact hL (e i)
  have leading (i : Fin enumeration.1) :
      leadingTerm S (C i).denote (nz i) = pairRight B.denote.head (e i).val.1 (e i).val.2 ∧
        leadingCoefficient S (C i).denote (nz i) = 1 := by
    have signed := signed_lift_leading hS (ident i) (nz i) (hL (e i))
    have hc := (cert.1 (e i)).2.2.choose_spec
    exact ⟨signed.1.trans hc.1, signed.2.trans (congrArg Neg.neg hc.2) |>.trans (neg_neg _)⟩
  let D : CodedState E storage S := ⟨enumeration.1, C, nz, fun i => (leading i).2, ∅⟩
  refine ⟨H, he, S, codeSchreyerOrder_correct o H, D, e, fun p => (run p).val, fun p => (run p).property.1, checks,
    fun p => (cert.1 p).1, ident, fun i => (leading i).1, ?_, ?_⟩
  · refine ⟨nz, ?_, ?_⟩
    · change generated (fun i => (C i).denote) = _
      simp_rw [ident]
      change Submodule.span (Polynomial k n) (Set.range ((fun p => -decodedLift B p (run p).val) ∘ e)) = _
      rw [e.surjective.range_comp]
      have negRange : Set.range (fun p => -decodedLift B p (run p).val) =
          -Set.range (fun p => decodedLift B p (run p).val) := by
        ext v
        constructor
        · rintro ⟨p, rfl⟩
          exact ⟨p, by simp⟩
        · rintro ⟨p, hp⟩
          exact ⟨p, by simp [hp]⟩
      rw [negRange, Submodule.span_neg]
      exact cert.2.1
    · change generated (fun i => termVector (k := k) (leadingTerm S (C i).denote (nz i))) = _
      simp_rw [fun i => (leading i).1]
      rw [hS]
      exact (congrArg (Submodule.span (Polynomial k n))
        (e.surjective.range_comp (fun p => termVector (k := k)
          (pairRight B.denote.head p.val.1 p.val.2)))).trans cert.2.2.1
  · intro target shifts hom i t ht
    apply (cert.2.2.2 target shifts hom (e i)).2 t
    change t ∈ support (decodedLift B (e i) (run (e i)).val)
    rw [mem_support] at ht ⊢
    change coefficient (C i).denote t ≠ 0 at ht
    rw [ident] at ht
    change (-((decodedLift B (e i) (run (e i)).val) t.2)).coeff t.1 ≠ 0 at ht
    rwa [MvPolynomial.coeff_neg, neg_ne_zero] at ht

private def buildChain (l : ℕ) :
    ∀ {r j : ℕ} {o : TermOrder n r} (B : CodedState E storage o),
      j + l + 1 = n →
      isGroebnerBasis o B.denote.basis (generated B.denote.basis) →
      (∀ i, OmitsPrefix j (B.denote.head i)) →
      SchreyerChain E storage B (l + 1) := by
  induction l with
  | zero =>
    intro r j o B hn hgb omits
    let P := prune B (fun _ => 0)
    let a : Fin n := ⟨j, by omega⟩
    have last := JointGeometry.GEO02.ResolutionStep.lastVariable o P.state.denote.basis
      P.state.nonzero P.state.monic a (by omega) (fun i => omits (P.index i)) P.incomparable
    exact .last P last.1 last.2
  | succ l ih =>
    intro r j o B hn hgb omits
    let a : Fin n := ⟨j, by omega⟩
    let P := prune B (fun t => t.1 a)
    have gbP := Pruning.groebner P hgb
    have self : isGroebnerBasis o P.state.denote.basis (generated P.state.denote.basis) := by
      rw [show generated P.state.denote.basis = generated B.denote.basis from gbP.choose_spec.1]
      exact gbP
    let L := buildPairLifts P.state self
    have gbL : isGroebnerBasis L.order L.next.denote.basis
        (generated L.next.denote.basis) := by
      rw [show generated L.next.denote.basis = _ from L.basis.choose_spec.1]
      exact L.basis
    have omL (i) : OmitsPrefix (j + 1) (L.next.denote.head i) := by
      rw [L.leading]
      exact pairRight_omitsPrefix P.state.denote.head a (L.pairs i)
        (fun i => omits (P.index i)) (P.ordered (L.pairs i).property.1.le)
    exact .next a P L (ih L.next (j := j + 1) (by omega) gbL omL)


private def normalizeCoded (G : Fin s → CodedVector E.toEffectiveRing storage r) :
    NormalizedInput G o := by
  let selected := Finset.univ.filter (fun i => (inspectHead o (G i)).isSome)
  let e := selected.orderEmbOfFin rfl
  have some (i : Fin selected.card) : (inspectHead o (G (e i))).isSome :=
    (Finset.mem_filter.mp (selected.orderEmbOfFin_mem rfl i)).2
  let h (i : Fin selected.card) := (inspectHead o (G (e i))).get (some i)
  have inspect (i) : inspectHead o (G (e i)) = Option.some (h i) := by
    exact (Option.some_get (some i)).symm
  have nonzero (i : Fin selected.card) : (G (e i)).denote ≠ 0 :=
    (inspect_some o (G (e i)) (inspect i)).1
  let gs (i : Fin selected.card) :=
    scaleCode (G (e i)) (fun _ => 0) (inverseHeadCodeOfInspect (G (e i)) (h i) (inspect i))
  have id (i) : (gs i).denote = State.normalized (o := o) (G (e i)).denote (nonzero i) := by
    change (scaleCode _ _ _).denote = _
    rw [scaleCode_denote, inverseHeadCode_value _ _ _ (nonzero i)]
    have h0 : _root_.JointGeometry.Exponent.toFinsupp (fun _ : Fin n => 0) = 0 := by
      ext a
      rfl
    rw [h0, ← MvPolynomial.C_apply, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    rfl
  have monic (i) : isMonic o (gs i).denote :=
    (id i).symm ▸ JointGeometry.GEO02.ModuleBuchberger.normalizeMonic o _ (nonzero i)
  let B : CodedState E storage o := ⟨selected.card, gs, fun i => (monic i).1,
    fun i => (monic i).2, ∅⟩
  refine ⟨B, e.toEmbedding, fun i => ⟨nonzero i, id i⟩, ?_⟩
  change generated (fun i => (gs i).denote) = generated (fun i => (G i).denote)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (gs i).denote ∈ generated (fun i => (G i).denote)
    rw [id]
    apply Submodule.smul_of_tower_mem
    exact Submodule.subset_span (Set.mem_range_self (e i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (G i).denote ∈ generated (fun i => (gs i).denote)
    cases hh : inspectHead o (G i) with
    | none =>
      rw [inspect_none o (G i) hh]
      exact Submodule.zero_mem _
    | some raw =>
      have hi : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hh]⟩
      obtain ⟨j, rfl⟩ := hi
      let c := leadingCoefficient o (G (e j)).denote (nonzero j)
      have hn : c ≠ 0 :=
        (mem_support _ _).mp (JointGeometry.GEO02.ModuleDefs.leadingTerm_spec o _ _).1
      have heq : c • (gs j).denote = (G (e j)).denote := by
        rw [id]
        change c • (c⁻¹ • (G (e j)).denote) = _
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      rw [← heq]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

private def constantComplement (B : CodedState E storage o) : ConstantComplement B := by
  let selected := Finset.univ.filter (fun j => ∀ i, (codedHead B i).2 ≠ j)
  let e := selected.orderEmbOfFin rfl
  refine ⟨selected.card, e.toEmbedding, ?_⟩
  intro j
  change j ∈ Set.range e ↔ _
  rw [Finset.range_orderEmbOfFin]
  simp [selected, codedHead_correct]

/-- Compute the graded-resolution trace directly from sparse input columns. -/
def compute : computeType := by
  intro k _ n r s E storage o G
  let A := normalizeCoded (o := o) G
  let B := JointGeometry.GEO02.ModuleBuchberger.completeCodedCertified E storage o
    A.state.basis A.state.nonzero A.state.monic
  refine ⟨A, B, ?_⟩
  if hn : n = 0 then
    exact .constant hn (constantComplement B.state)
  else
    have hgb : isGroebnerBasis o B.state.denote.basis (generated B.state.denote.basis) := by
      rw [show generated B.state.denote.basis = _ from B.groebner.choose_spec.1]
      exact B.groebner
    have len : n - 1 + 1 = n := by omega
    exact .positive (by omega) (Eq.mp (congrArg (SchreyerChain E storage B.state) len)
      (buildChain (n - 1) B.state (j := 0) (by omega) hgb
        (fun _ _ h => (Nat.not_lt_zero _ h).elim)))

private noncomputable def chainMatrix {l : ℕ} {B : CodedState E storage o}
    (C : SchreyerChain E storage B l) (i : ℕ) :
    Matrix (Fin (C.rank i)) (Fin (C.rank (i + 1))) (Polynomial k n) :=
  columns (fun j => (C.codedColumns i j).denote)

private structure GradedChain {l : ℕ} {B : CodedState E storage o}
    (C : SchreyerChain E storage B l) (target : Fin r → ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r)) : Prop where
  rank_zero : ∀ i, l < i → C.rank i = 0
  degree : ∀ i, isDegreeZeroMatrix (C.shifts target (i + 1)) (C.shifts target i) (chainMatrix C i)
  image : LinearMap.range (chainMatrix C 0).mulVecLin = N
  exactness : ∀ i, LinearMap.range (chainMatrix C (i + 1)).mulVecLin =
    LinearMap.ker (chainMatrix C i).mulVecLin

private theorem Pruning.homogeneous {B : CodedState E storage o} {key : Term n r → ℕ}
    (P : Pruning B key) (target : Fin r → ℤ) (d : Fin B.size → ℤ)
    (hom : ∀ i, isHomogeneous target (d i) (B.basis i).denote) (i : Fin P.size) :
    isHomogeneous target (codedDegree target (P.head i)) (P.state.basis i).denote := by
  have he := hom (P.index i) (B.denote.head (P.index i))
    (JointGeometry.GEO02.ModuleDefs.leadingTerm_spec o _ (B.nonzero (P.index i))).1
  rw [P.head_correct]
  change isHomogeneous target (termDegree target (B.denote.head (P.index i)))
    (B.basis (P.index i)).denote
  rw [he]
  exact hom (P.index i)

private theorem certifyChain {l : ℕ} {B : CodedState E storage o}
    (C : SchreyerChain E storage B l) :
    ∀ (target : Fin r → ℤ) (degrees : Fin B.size → ℤ)
      (_hom : ∀ i, isHomogeneous target (degrees i) (B.basis i).denote)
      {N : Submodule (Polynomial k n) (FreeModule k n r)},
      isGroebnerBasis o B.denote.basis N → GradedChain C target N := by
  induction C with
  | last P empty zero =>
    intro target d hom N gb
    have span := (Pruning.groebner P gb).choose_spec.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => omega
        | succ i => rfl
    · intro i
      cases i with
      | zero => exact Pruning.homogeneous P target d hom
      | succ i => exact fun j => Fin.elim0 j
    · change LinearMap.range (columns P.state.denote.basis).mulVecLin = N
      rw [Matrix.range_mulVecLin]
      exact span
    · intro i
      cases i with
      | zero =>
        change LinearMap.range (chainMatrix (.last P empty zero) 1).mulVecLin =
          LinearMap.ker (columns P.state.denote.basis).mulVecLin
        rw [columns_mulVecLin, zero]
        exact range_empty_matrix _
      | succ i => exact (range_empty_matrix _).trans (ker_empty_matrix _).symm
  | next a P L tail ih =>
    intro target d hom N gb
    let deg := fun j => codedDegree target (P.head j)
    let nextDegrees (i : Fin L.next.size) :=
      termDegree target (commonHead P.state.denote.head (L.pairs i).val.1 (L.pairs i).val.2)
    let T := ih deg nextDegrees (L.homogeneous target deg (Pruning.homogeneous P target d hom)) L.basis
    have span := (Pruning.groebner P gb).choose_spec.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => omega
        | succ i => exact T.rank_zero (i + 1) (by omega)
    · intro i
      cases i with
      | zero => exact Pruning.homogeneous P target d hom
      | succ i =>
        cases i with
        | zero => exact T.degree 0
        | succ i => exact T.degree (i + 1)
    · change LinearMap.range (columns P.state.denote.basis).mulVecLin = N
      rw [Matrix.range_mulVecLin]
      exact span
    · intro i
      cases i with
      | zero =>
        change LinearMap.range (chainMatrix tail 0).mulVecLin =
          LinearMap.ker (columns P.state.denote.basis).mulVecLin
        rw [columns_mulVecLin]
        exact T.image
      | succ i =>
        cases i with
        | zero => exact T.exactness 0
        | succ i => exact T.exactness (i + 1)

private noncomputable def GradedChain.resolution {l : ℕ} {B : CodedState E storage o}
    {C : SchreyerChain E storage B l} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (T : GradedChain C target N) (hN : isHomogeneousSubmodule target N) :
    FiniteGradedFreeResolution target N where
  homogeneous := hN
  length := l
  rank := C.rank
  rank_eq_zero := T.rank_zero
  shifts := C.shifts target
  differential := chainMatrix C
  differential_degree_zero := T.degree
  augmentation := N.mkQ
  augmentation_degree_zero _ := le_rfl
  augmentation_surjective := N.mkQ_surjective
  exact_augmentation := T.image.trans N.ker_mkQ.symm
  exact_differential := T.exactness

private theorem zeroComplement_correct
    {storage : StorageOrder 0} {o : TermOrder 0 r} (B : CodedState E storage o)
    (C : ConstantComplement B) (shifts : Fin r → ℤ)
    {N : Submodule (Polynomial k 0) (FreeModule k 0 r)}
    (basis : isGroebnerBasis o B.denote.basis N)
    (hN : isHomogeneousSubmodule shifts N) :
    ∃ R : FiniteGradedFreeResolution shifts N, R.length = 0 ∧ R.rank 0 = C.size ∧
      HEq (R.shifts 0) (shifts ∘ C.positions) ∧
      HEq R.augmentation (N.mkQ.comp (relationMap (fun i => termVector (0, C.positions i)))) := by
  classical
  let H := B.denote.head
  let I := StandardTerm H
  let U (i : Fin C.size) := termVector (k := k) (n := 0) (0, C.positions i)
  have onlyPos (i : Fin B.size) (t : Term 0 r) :
      divides (H i) t ↔ (H i).2 = t.2 :=
    ⟨fun h => h.1, fun h => ⟨h, fun a => Fin.elim0 a⟩⟩
  let f (i : Fin C.size) : I :=
    ⟨(0, C.positions i), fun j h => (C.describes _).mp ⟨i, rfl⟩ j ((onlyPos j _).mp h)⟩
  have bijf : Function.Bijective f := by
    constructor
    · intro i j h
      exact C.positions.injective (congrArg (fun t : I => t.val.2) h)
    · intro t
      obtain ⟨i, hi⟩ := (C.describes t.val.2).mpr
        (fun j h => t.property j ((onlyPos j t.val).mpr h))
      exact ⟨i, Subtype.ext (Prod.ext (Finsupp.ext (fun a => Fin.elim0 a)) hi)⟩
  let e := Equiv.ofBijective f bijf
  have hgen : generated B.denote.basis = N := basis.choose_spec.1
  have hinit : generated (fun i => termVector (k := k) (H i)) =
      initialSubmodule o (generated B.denote.basis) := hgen.symm ▸ basis.choose_spec.2
  obtain ⟨b, hb⟩ := JointGeometry.GEO02.StandardTerms.quotientBasis o B.denote.basis
    B.nonzero B.monic hinit
  let b' := b.reindex e.symm
  let a := (generated B.denote.basis).mkQ.comp (relationMap U)
  let sh := shifts ∘ C.positions
  let c := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
  have const (p : Polynomial k 0) : MvPolynomial.C (c p) = p := by
    rw [← MvPolynomial.isEmptyAlgEquiv_symm_apply]
    exact c.symm_apply_apply p
  have linear (v : FreeModule k 0 C.size) :
      a v = b'.equivFun.symm (fun i => c (v i)) := by
    rw [Module.Basis.equivFun_symm_apply]
    change (generated B.denote.basis).mkQ (∑ i, v i • U i) = ∑ i, c (v i) • b' i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, show b' i = (generated B.denote.basis).mkQ (U i) from by
      simpa [b', Module.Basis.reindex_apply, U, e, f] using hb (e i)]
    conv_lhs => rw [← const (v i)]
    exact algebraMap_smul (Polynomial k 0) _ _
  have bij : Function.Bijective a := by
    have eq : (a : _ → _) = b'.equivFun.symm ∘ (LinearEquiv.piCongrRight fun _ => c.toLinearEquiv) :=
      funext linear
    rw [eq]
    exact b'.equivFun.symm.bijective.comp (LinearEquiv.piCongrRight fun _ => c.toLinearEquiv).bijective
  have graded (d : ℤ) : (freeDegreePiece sh d).map (a.restrictScalars k) ≤
      quotientDegreePiece shifts (generated B.denote.basis) d := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨relationMap U v, ?_, rfl⟩
    change (∑ i, v i • U i) ∈ freeDegreePiece shifts d
    apply Submodule.sum_mem
    intro i _
    by_cases hi : sh i = d
    · rw [show v i • U i = c (v i) • U i from
        (congrArg (fun p : Polynomial k 0 => p • U i) (const (v i)).symm).trans
          (algebraMap_smul (Polynomial k 0) _ _)]
      apply Submodule.smul_mem
      rw [← hi]
      exact term_homogeneous shifts _
    · have hz : (v i).coeff 0 = 0 := by
        by_contra hc
        apply hi
        have hv' : isHomogeneous sh d v := hv
        simpa [termDegree] using hv' (0, i) ((mem_support _ _).mpr hc)
      have hzero : v i = 0 := by
        rw [← const (v i)]
        have hc : c (v i) = 0 := hz
        simp [hc]
      simp [hzero]
  have step : ∀ N' : Submodule (Polynomial k 0) (FreeModule k 0 r),
      generated B.denote.basis = N' → isHomogeneousSubmodule shifts N' →
      ∃ R : FiniteGradedFreeResolution shifts N', R.length = 0 ∧ R.rank 0 = C.size ∧
        HEq (R.shifts 0) (shifts ∘ C.positions) ∧
        HEq R.augmentation (N'.mkQ.comp (relationMap U)) := by
    intro N' eq hN'
    subst N'
    exact ⟨degreeZeroResolution hN' sh a graded bij, rfl, rfl, HEq.rfl, HEq.rfl⟩
  exact step N hgen hN

private theorem normalizedHomogeneous {G : Fin s → CodedVector E.toEffectiveRing storage r}
    (A : NormalizedInput G o) (shifts : Fin r → ℤ) (degrees : Fin s → ℤ)
    (hom : ∀ i, isHomogeneous shifts (degrees i) (G i).denote) :
    A.state.denote.Homogeneous shifts := by
  intro i
  obtain ⟨hn, hi⟩ := A.identity i
  refine ⟨degrees (A.index i), ?_⟩
  intro t ht
  apply hom (A.index i) t
  rw [mem_support] at ht ⊢
  change coefficient (A.state.basis i).denote t ≠ 0 at ht
  rw [hi] at ht
  intro hz
  apply ht
  change ((leadingCoefficient o (G (A.index i)).denote hn)⁻¹ •
    (G (A.index i)).denote t.2 : Polynomial k n).coeff t.1 = 0
  rw [MvPolynomial.coeff_smul]
  exact (smul_eq_zero_of_right _ hz)

open private support_shifted termDegree_shift
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide

private theorem coefficient_projection (shifts : Fin r → ℤ) (d : ℤ)
    (v : FreeModule k n r) (t : Term n r) :
    coefficient (degreeProjection shifts d v) t =
      if termDegree shifts t = d then coefficient v t else 0 :=
  JointGeometry.GEO02.ModuleDefs.coefficient_degreeProjection shifts d v t

private noncomputable def degreeProjectionAdd (shifts : Fin r → ℤ) (d : ℤ) :
    FreeModule k n r →+ FreeModule k n r where
  toFun := degreeProjection shifts d
  map_zero' := by
    classical
    funext i
    apply MvPolynomial.ext
    intro a
    change coefficient (degreeProjection shifts d 0) (a, i) = 0
    rw [coefficient_projection]
    split <;> rfl
  map_add' f g := by
    classical
    funext i
    apply MvPolynomial.ext
    intro a
    change coefficient (degreeProjection shifts d (f + g)) (a, i) =
      coefficient (degreeProjection shifts d f + degreeProjection shifts d g) (a, i)
    have addCoeff (v w : FreeModule k n r) :
        coefficient (v + w) (a, i) = coefficient v (a, i) + coefficient w (a, i) := by
      change ((v i + w i).coeff) a = (v i).coeff a + (w i).coeff a
      rw [AddMonoidAlgebra.coeff_add]
      rfl
    conv_rhs => rw [addCoeff]
    simp only [coefficient_projection]
    split
    · exact addCoeff _ _
    · simp

private theorem degreeProjection_of_homogeneous (shifts : Fin r → ℤ) {d e : ℤ}
    (v : FreeModule k n r) (hom : isHomogeneous shifts e v) :
    degreeProjectionAdd shifts d v = if d = e then v else 0 := by
  classical
  funext i
  apply MvPolynomial.ext
  intro a
  change coefficient (degreeProjection shifts d v) (a, i) =
    coefficient (if d = e then v else 0) (a, i)
  rw [coefficient_projection]
  by_cases h : d = e
  · subst e
    rw [ite_eq_left rfl]
    split
    · rfl
    · rename_i wrong
      by_contra hn
      exact wrong (hom _ ((mem_support _ _).mpr (Ne.symm hn)))
  · rw [ite_eq_right h]
    change (if termDegree shifts (a, i) = d then coefficient v (a, i) else 0) = 0
    split
    · rename_i hd
      by_contra hc
      exact h (hd.symm.trans (hom _ ((mem_support _ _).mpr hc)))
    · rfl

private theorem generated_homogeneous (shifts : Fin r → ℤ) (degrees : Fin s → ℤ)
    (G : Fin s → FreeModule k n r) (hom : ∀ i, isHomogeneous shifts (degrees i) (G i)) :
    isHomogeneousSubmodule shifts (generated G) := by
  classical
  intro d v hv
  obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial k n)).mp hv
  have expand (i : Fin s) : q i • G i = ∑ a ∈ (q i).support,
      MvPolynomial.monomial a ((q i).coeff a) • G i := by
    conv_lhs => rw [MvPolynomial.as_sum (q i)]
    rw [Finset.sum_smul]
  change degreeProjectionAdd shifts d (∑ i, q i • G i) ∈ generated G
  simp_rw [expand, map_sum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro a _
  have hm : isHomogeneous shifts ((∑ j, a j : ℕ) + degrees i)
      (MvPolynomial.monomial a ((q i).coeff a) • G i) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := support_shifted ht
    rw [termDegree_shift, hom i u hu]
  rw [degreeProjection_of_homogeneous shifts _ hm]
  split
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · exact Submodule.zero_mem _

theorem interpretation : interpretationType := by
  intro k _ n r s E storage o G shifts degrees hom A
  have hN : isHomogeneousSubmodule shifts (generated (fun i => (G i).denote)) :=
    generated_homogeneous shifts degrees _ hom
  let N := generated (fun i => (G i).denote)
  have hgen : generated A.normalization.state.denote.basis = N := A.normalization.span
  have gb : isGroebnerBasis o A.completion.state.denote.basis N := hgen ▸ A.completion.groebner
  have hB := A.completion.homogeneous shifts
    (normalizedHomogeneous A.normalization shifts degrees hom)
  change ∃ R : FiniteGradedFreeResolution shifts N, R.length ≤ n ∧ Interprets A shifts R
  cases h : A.trace with
  | constant hn C =>
    subst n
    obtain ⟨R, len, rank, hd, aug⟩ := zeroComplement_correct A.completion.state C shifts gb hN
    exact ⟨R, len.le, by simpa only [Interprets, h] using And.intro len (And.intro rank (And.intro hd aug))⟩
  | positive hn C =>
    obtain ⟨d, hd⟩ := Classical.skolem.mp hB
    let T := certifyChain C shifts d hd gb
    let R := GradedChain.resolution T hN
    refine ⟨R, le_rfl, ?_⟩
    simp only [Interprets, h]
    exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩

/-- The coded algorithm produces a certified graded resolution of length at most
the number of variables. -/
theorem resolution : resolutionType := by
  intro k _ n r s E storage o G shifts degrees hom
  let A := compute E storage o G
  obtain ⟨R, len, agrees⟩ := interpretation E storage o G shifts degrees hom A
  exact ⟨A, R, len, agrees⟩

end Coded

end JointGeometry.GEO02.GradedResolution

