import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_03_Relations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_03
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.InvariantPresentation

open Invariants ReynoldsProjection IncrementalLinear MvPolynomial VariableBlocks
open Specs.GEO02.InvariantPresentation Specs.GEO02.Division
open scoped MonomialOrder
open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage
open private expand coordinates_expand from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_01
open private support_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_02
open private value_add value_mul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear

universe u v
variable {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] {E : EffectiveField k}

private def less {r : ℕ} (a b : Exponent r) : Bool :=
  (List.finRange r).any fun i =>
    ((List.finRange r).all fun j => !(i < j) || a j == b j) && decide (a i < b i)

private theorem less_exact {r : ℕ} (a b : Exponent r) :
    less a b = true ↔ Exponent.toFinsupp a ≺[eliminationOrder r] Exponent.toFinsupp b := by
  simp only [less, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, true_implies,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    beq_iff_eq]
  change (∃ i : Fin r, (∀ j : Fin r, ¬ i < j ∨ a j = b j) ∧ a i < b i) ↔ _
  simp only [← imp_iff_not_or]
  change (∃ i : Fin r, (∀ j : Fin r, i < j → a j = b j) ∧ a i < b i) ↔
    ∃ i : Fin r, (∀ j : Fin r, i < j → Exponent.toFinsupp a j = Exponent.toFinsupp b j) ∧
      Exponent.toFinsupp a i < Exponent.toFinsupp b i
  simp only [exponent_apply]

private theorem computable_all {α : Type*} [Primcodable α] {β : Type*}
    (l : List β) (f : β → α → Bool) (h : ∀ b, Primrec (f b)) :
    Primrec fun a => l.all fun b => f b a := by
  induction l with
  | nil => exact Primrec.const _
  | cons b l ih => exact Primrec.and.comp (h b) ih

private theorem computable_any {α : Type*} [Primcodable α] {β : Type*}
    (l : List β) (f : β → α → Bool) (h : ∀ b, Primrec (f b)) :
    Primrec fun a => l.any fun b => f b a := by
  induction l with
  | nil => exact Primrec.const _
  | cons b l ih => exact Primrec.or.comp (h b) ih

private def comparison (r : ℕ) : Comparison (eliminationOrder r) where
  less := less
  computable := by
    apply Primrec.to_comp
    apply computable_any
    intro i
    apply Primrec.and.comp
    · apply computable_all
      intro j
      exact Primrec.or.comp (Primrec.const _) (Primrec.beq.comp
        (Primrec.fin_app.comp Primrec.fst (Primrec.const j))
        (Primrec.fin_app.comp Primrec.snd (Primrec.const j)))
    · exact Primrec.nat_lt.decide.comp
        (Primrec.fin_app.comp Primrec.fst (Primrec.const i))
        (Primrec.fin_app.comp Primrec.snd (Primrec.const i))
  irrefl a := Bool.eq_false_iff.mpr fun h => lt_irrefl _ ((less_exact a a).mp h)
  trans h₁ h₂ := (less_exact _ _).mpr (lt_trans ((less_exact _ _).mp h₁) ((less_exact _ _).mp h₂))
  total h := (lt_or_gt_of_ne ((eliminationOrder r).toSyn.injective.ne
    (Exponent.toFinsupp.injective.ne h))).imp ((less_exact _ _).mpr) ((less_exact _ _).mpr)
  exact_lt := less_exact

private theorem blockPriority {s n : ℕ} (a : Fin s →₀ ℕ) (b : Fin (s + n) →₀ ℕ)
    (hb : ∃ j : Fin n, 0 < b (addedIndex s n j)) :
    extendExponent n a ≺[eliminationOrder (s + n)] b := by
  classical
  let S := Finset.univ.filter fun j : Fin n => 0 < b (addedIndex s n j)
  obtain ⟨j, hj⟩ := hb
  let i := S.max' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hi : i ∈ S := Finset.max'_mem _ _
  change ∃ l : Fin (s + n), (∀ j, l < j → extendExponent n a j = b j) ∧
    extendExponent n a l < b l
  refine ⟨addedIndex s n i, ?_, ?_⟩
  · intro l
    refine Fin.addCases (fun t h => ?_) (fun t h => ?_) l
    · change s + i.val < t.val at h
      omega
    · change s + i.val < s + t.val at h
      rw [show Fin.natAdd s t = addedIndex s n t from rfl, extendExponent_added]
      by_contra! ht
      have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero (Ne.symm ht)⟩
      have hle : t ≤ i := Finset.le_max' S t htS
      exact (not_lt_of_ge hle) (by exact Nat.lt_of_add_lt_add_left h)
  · rw [extendExponent_added]
    exact (Finset.mem_filter.mp hi).2

private def computeBases (input : MatrixGroupInput k n G E) : BasisData input :=
  fun d => List.ofFn (invariantBasisCodes input (d.val + 1)).relations

private def sumCodes : List (Code E) → Code E
  | [] => IncrementalLinear.zero E
  | a :: as => (IncrementalLinear.add a (sumCodes as)).1

private theorem value_sumCodes (xs : List (Code E)) :
    value (sumCodes xs) = (xs.map value).sum := by
  induction xs with
  | nil => simp [sumCodes, IncrementalLinear.zero, value, ScalarCoding.value, E.zero_correct]
  | cons a as ih =>
    change value (IncrementalLinear.add a (sumCodes as)).1 = _
    rw [value_add, ih]
    rfl

private def checkFixed {D t : ℕ} (A : FieldLinear.CodedMatrix E D t)
    (x : Vector (Code E) t) : Bool :=
  (List.finRange D).all fun i =>
    (testZero (sumCodes (List.ofFn fun j : Fin t => (IncrementalLinear.mul (A j)[i] x[j]).1))).1.1

private theorem checkFixed_exact {D t : ℕ} (A : FieldLinear.CodedMatrix E D t)
    (x : Vector (Code E) t) :
    checkFixed A x = true ↔ (FieldLinear.matrix A).mulVecLin (vectorValue x) = 0 := by
  rw [checkFixed, List.all_eq_true]
  simp only [List.mem_finRange, true_implies]
  have h (i : Fin D) :
      value (sumCodes (List.ofFn fun j : Fin t => (IncrementalLinear.mul (A j)[i] x[j]).1)) =
        (FieldLinear.matrix A).mulVecLin (vectorValue x) i := by
    rw [value_sumCodes, List.map_ofFn, List.sum_ofFn]
    simp [value_mul,
      Matrix.mulVec, dotProduct, FieldLinear.matrix, vectorValue]
  rw [funext_iff]
  apply forall_congr'
  intro i
  exact (testZero _).1.property.trans (by rw [h, Pi.zero_apply])

private def checkBases (input : MatrixGroupInput k n G E) (B : BasisData input) : Bool :=
  (List.finRange input.codes.length).all fun d =>
    let A := codedStack input (d.val + 1)
    let C : FieldLinear.CodedMatrix E _ _ := (B d).get
    (B d).all (checkFixed A) &&
      ((FieldLinear.analyze C).rank == (B d).length) &&
      ((B d).length == (FieldLinear.analyze A).nullity)

private theorem analyze_nullity {D t : ℕ} (A : FieldLinear.CodedMatrix E D t) :
    (FieldLinear.analyze A).nullity = Module.finrank k (LinearMap.ker (FieldLinear.matrix A).mulVecLin) := by
  have h := FieldLinear.analyze_correct A
  change _ ∧ _ ∧ _ ∧ LinearIndependent k (vectorValue ∘ (FieldLinear.analyze A).relations) ∧
    Submodule.span k (Set.range (vectorValue ∘ (FieldLinear.analyze A).relations)) = _ ∧ _ at h
  rw [← h.2.2.2.2.1, finrank_span_eq_card h.2.2.2.1, Fintype.card_fin]

private theorem analyze_full_rank {D t : ℕ} (A : FieldLinear.CodedMatrix E D t) :
    (FieldLinear.analyze A).rank = t ↔ LinearIndependent k (vectorValue ∘ A) := by
  rw [(FieldLinear.analyze_correct A).1, Matrix.rank_eq_finrank_span_cols]
  change Module.finrank k (Submodule.span k (Set.range (vectorValue ∘ A))) = t ↔ _
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, eq_comm]

private theorem checkBases_exact (input : MatrixGroupInput k n G E) (B : BasisData input) :
    checkBases input B = true ↔ BasesCorrect input B := by
  simp only [checkBases, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    beq_iff_eq, checkFixed_exact, analyze_full_rank, analyze_nullity, BasesCorrect]
  apply forall_congr'
  intro d
  rw [and_assoc, codedStackCorrect input]
  simp only [List.mem_iff_get, forall_exists_index]
  constructor
  · rintro ⟨h, hli, hdim⟩
    exact ⟨fun i => h _ i rfl, hli, hdim⟩
  · rintro ⟨h, hli, hdim⟩
    exact ⟨fun _ i hi => hi ▸ h i, hli, hdim⟩

set_option maxHeartbeats 800000 in
private theorem computeBases_correct (input : MatrixGroupInput k n G E) :
    BasesCorrect input (computeBases input) := by
  intro d
  let A := codedStack input (d.val + 1)
  let R := FieldLinear.analyze A
  let cols := vectorValue ∘ R.relations
  obtain ⟨_, _, _, hli, hspan, _⟩ := FieldLinear.analyze_correct A
  change LinearIndependent k cols at hli
  change Submodule.span k (Set.range cols) = LinearMap.ker (FieldLinear.matrix A).mulVecLin at hspan
  rw [codedStackCorrect input] at hspan
  have hlen : ((computeBases input) d).length = R.nullity := List.length_ofFn
  have heq : (fun i : Fin ((computeBases input) d).length =>
      vectorValue (((computeBases input) d).get i)) = cols ∘ Fin.cast hlen := by
    funext i
    exact congrArg vectorValue (List.get_ofFn R.relations (show Fin (List.ofFn R.relations).length from i))
  rw [heq]
  refine ⟨fun i => LinearMap.mem_ker.mp ?_, hli.comp _ (Fin.cast_injective hlen), ?_⟩
  · rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  · rw [hlen, ← codedStackCorrect input]
    exact analyze_nullity A


open Groebner.CodedDivision in
private def generators (input : MatrixGroupInput k n G E) (B : BasisData input) :
    List (Stored E (comparison n).toStorageOrder) :=
  (List.finRange input.codes.length).flatMap fun d =>
    (B d).map fun x => sum E (comparison n) (List.ofFn fun i =>
      single E (comparison n) ((degreeExponents n (d.val + 1)).get i) x[i])

private theorem generators_correct (input : MatrixGroupInput k n G E) (B : BasisData input) :
    (generators input B).map denote = generatorValues input B := by
  simp [generators, generatorValues, List.map_flatMap, List.map_map, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]
  rfl

private abbrev StoredPoly (E : EffectiveField k) (r : ℕ) :=
  Stored E (comparison r).toStorageOrder

private def mapTerms {s : ℕ} (f : Exponent n → Exponent s) (P : StoredPoly E n) :
    StoredPoly E s :=
  Groebner.CodedDivision.sum E (comparison s) (P.val.attach.map fun e =>
    Groebner.CodedDivision.single E (comparison s) (f e.val.1) ⟨e.val.2, (P.property.2 _ e.2).1⟩)

private theorem denote_mapTerms {s : ℕ} (f : Exponent n → Exponent s) (P : StoredPoly E n) :
    denote (mapTerms f P) =
      (P.val.map fun e => monomial (Exponent.toFinsupp (f e.1)) (E.toScalarCoding.value e.2)).sum := by
  simp only [mapTerms, Groebner.CodedDivision.denote_sum, List.map_map]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val P.val, List.map_map]
  apply List.map_congr_left
  intro e _
  exact Groebner.CodedDivision.denote_single E (comparison s) _ _

private def graph (F : List (StoredPoly E n)) : List (StoredPoly E (F.length + n)) :=
  List.ofFn fun i =>
    Groebner.CodedDivision.sub E (comparison _)
      (Groebner.CodedDivision.single E (comparison _) (fun j => if j = Fin.castAdd n i then 1 else 0)
        (FieldLinear.one E))
      (mapTerms (fun a => Fin.append 0 a) (F.get i))

private theorem embed_eq_mapDomain {s r : ℕ} (a : Fin s →₀ ℕ) (f : Fin s ↪ Fin r) :
    a.mapDomain f = a.embDomain f :=
  (Finsupp.embDomain_eq_mapDomain f a).symm

private theorem graph_correct (F : List (StoredPoly E n)) :
    Ideal.span {p | p ∈ (graph F).map denote} =
      PolynomialRelations.graphIdeal (fun i => denote (F.get i)) := by
  have h (a : Exponent n) :
      Exponent.toFinsupp (Fin.append (0 : Exponent F.length) a) =
        (Exponent.toFinsupp a).mapDomain (addedIndex F.length n) := by
    rw [embed_eq_mapDomain]
    ext j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · rw [exponent_apply, Fin.append_left]
      exact (Finsupp.embDomain_of_notMem_range (addedIndex F.length n) _ _ (by
        rintro ⟨l, hl⟩
        have hv := congrArg Fin.val hl
        change F.length + l.val = t.val at hv
        omega)).symm
    · rw [exponent_apply, Fin.append_right]
      rw [show Fin.natAdd F.length t = addedIndex F.length n t from rfl,
        Finsupp.embDomain_apply_self, exponent_apply]
  have hmono (i : Fin F.length) :
      Exponent.toFinsupp (fun j => if j = Fin.castAdd n i then 1 else 0) =
        Finsupp.single (Fin.castAdd n i) 1 := by
    ext j
    simp [exponent_apply, Finsupp.single_apply, eq_comm]
  have hx (i : Fin F.length) :
      denote (Groebner.CodedDivision.single E (comparison (F.length + n))
       (fun j => if j = Fin.castAdd n i then 1 else 0) (FieldLinear.one E)) =
        (X (Fin.castAdd n i) : MvPolynomial (Fin (F.length + n)) k) := by
    rw [Groebner.CodedDivision.denote_single, hmono, X]
    change monomial _ (value (FieldLinear.one E)) = _
    simp [FieldLinear.one, value, ScalarCoding.value, E.one_correct]
  have hlift (P : StoredPoly E n) :
      denote (mapTerms (fun a => Fin.append (0 : Exponent F.length) a) P) =
        rename (addedIndex F.length n) (denote P) := by
    rw [denote_mapTerms]
    change _ = rename (addedIndex F.length n) ((P.val.map _).sum)
    rw [map_list_sum, List.map_map]
    simp [Function.comp_def, rename_monomial, h]
  unfold PolynomialRelations.graphIdeal JointGeometry.Specs.PolynomialRelations.graphIdealValue
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, graph, List.map_ofFn, List.mem_ofFn, Set.mem_range,
    Function.comp_def, Groebner.CodedDivision.denote_sub, hx, hlift]
  rfl

private def retainedOnly {s : ℕ} (P : StoredPoly E (s + n)) : Bool :=
  P.val.all fun e => (List.finRange n).all fun j => e.1 (Fin.natAdd s j) == 0

private theorem retainedOnly_exact {s : ℕ} (P : StoredPoly E (s + n)) :
    retainedOnly P = true ↔ denote P ∈ Set.range (inclusion k s n) := by
  rw [memRangeInclusion]
  simp only [retainedOnly, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro hp a ha
    obtain ⟨e, he, rfl⟩ := (support_iff E (comparison _) P a).mp ha
    intro j
    exact (exponent_apply _ _).trans (hp e he j)
  · intro hp e he j
    exact (exponent_apply _ _).symm.trans (hp _ ((support_iff E (comparison _) P _).mpr
      ⟨e, he, rfl⟩) j)

private def eliminate {s : ℕ} (H : List (StoredPoly E (s + n))) : List (StoredPoly E s) :=
  (H.filter retainedOnly).map (mapTerms (fun a i => a (Fin.castAdd n i)))

private theorem lift_project {s : ℕ} (P : StoredPoly E (s + n)) (hP : retainedOnly P = true) :
    inclusion k s n (denote (mapTerms (fun a i => a (Fin.castAdd n i)) P)) = denote P := by
  rw [denote_mapTerms]
  change rename (Fin.castAdd n) _ = (P.val.map _).sum
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [Function.comp_apply, rename_monomial]
  apply congrArg (fun a => monomial a (E.toScalarCoding.value e.2))
  rw [show Fin.castAdd n = (Fin.castAddEmb n : Fin s → Fin (s + n)) from rfl,
    embed_eq_mapDomain]
  apply Finsupp.ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [show Fin.castAdd n j = (Fin.castAddEmb n) j from rfl, Finsupp.embDomain_apply_self,
      exponent_apply, exponent_apply]
  · rw [show Fin.natAdd s j = addedIndex s n j from rfl]
    change extendExponent n _ _ = _
    rw [extendExponent_added, exponent_apply]
    symm
    exact beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hP) e he)) j (List.mem_finRange _))

private theorem eliminate_members {s : ℕ} (H : List (StoredPoly E (s + n)))
    (p : MvPolynomial (Fin s) k) :
    p ∈ (eliminate H).map denote ↔ inclusion k s n p ∈ H.map denote := by
  simp only [eliminate, List.map_map, List.mem_map, List.mem_filter, Function.comp_apply]
  constructor
  · rintro ⟨P, ⟨hP, hr⟩, rfl⟩
    exact ⟨P, hP, (lift_project P hr).symm⟩
  · rintro ⟨P, hP, he⟩
    have hr := (retainedOnly_exact P).mpr ⟨p, he.symm⟩
    exact ⟨P, ⟨hP, hr⟩, inclusionInjective k s n ((lift_project P hr).trans he)⟩

private theorem eliminate_correct (F : List (StoredPoly E n))
    (H : List (StoredPoly E (F.length + n)))
    (hH : Groebner.isGroebnerBasis (eliminationOrder _) (Ideal.span {p | p ∈ (graph F).map denote})
      (H.map denote)) :
    RingHom.ker (aeval (fun i : Fin F.length => denote (F.get i))).toRingHom =
      Ideal.span {p | p ∈ (eliminate H).map denote} := by
  classical
  let large := eliminationOrder (F.length + n)
  let small := restrictedOrder large
  have hfg : (Ideal.span {p | p ∈ (graph F).map denote} :
      Ideal (MvPolynomial (Fin (F.length + n)) k)).FG :=
    ⟨(List.map denote (graph F)).toFinset, by congr 1; ext x; exact List.mem_toFinset⟩
  obtain ⟨R, hR, hbasis⟩ := Groebner.groebnerBasisContraction small large
    (restrictedOrder_isRestriction large) blockPriority _ _ hfg hH
  rw [PolynomialRelations.ker_aeval_eq_contraction, ← graph_correct,
    ← Groebner.span_eq_of_isGroebnerBasis small _ _ hbasis]
  congr 1
  ext p
  exact (hR p).trans (eliminate_members H p).symm


private theorem generates (input : MatrixGroupInput k n G E) (B : BasisData input)
    (hB : BasesCorrect input B) {p : ℕ} [CharP k p] (hp : p = 0 ∨ input.codes.length < p)
    (R : Ideal (MvPolynomial (Fin (generators input B).length) k))
    (hR : RingHom.ker (aeval (fun i : Fin (generators input B).length =>
      denote ((generators input B).get i))).toRingHom = R) :
    IsPresentation input (fun i => denote ((generators input B).get i)) R := by
  classical
  let F := generators input B
  let f : Fin F.length → MvPolynomial (Fin n) k := fun i => denote (F.get i)
  let A := input.representation
  let _ : Fintype G := input.fintype
  have hcard : Fintype.card G = input.codes.length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr input.index
  let T := Algebra.adjoin k (Set.range f)
  have hmem (q : MvPolynomial (Fin n) k) : q ∈ Set.range f ↔ q ∈ generatorValues input B := by
    rw [← generators_correct input B, List.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.get_mem _ _, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      exact ⟨i, rfl⟩
  have hcoord (d : Fin input.codes.length) :
      Submodule.span k (Set.range fun i : Fin (B d).length => vectorValue ((B d).get i)) =
        LinearMap.ker (stackedMatrix input (d.val + 1)).mulVecLin := by
    obtain ⟨hzero, hli, hdim⟩ := hB d
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (hzero i)
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have hfixed (i : Fin F.length) : f i ∈ fixedSubalgebra A := by
    have hi := (hmem (f i)).mp (Set.mem_range_self i)
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hi
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hd
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
    let x := vectorValue ((B d).get j)
    have hx : x ∈ LinearMap.ker (stackedMatrix input (d.val + 1)).mulVecLin :=
      LinearMap.mem_ker.mpr ((hB d).1 j)
    rw [commonKernel] at hx
    obtain ⟨q, hq, hqx⟩ := Submodule.mem_map.mp hx
    have heq : expand x = q :=
      (monomialCoordinates k n (d.val + 1)).1 ((coordinates_expand x).trans hqx.symm)
    rw [← he]
    change (expand x).val ∈ fixedSubalgebra A
    rw [heq]
    exact hq
  have hT : T = fixedSubalgebra A := by
    refine le_antisymm (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hfixed i)) ?_
    rw [← adjoin_bounded_invariants A (hcard ▸ hp)]
    apply Algebra.adjoin_le
    rintro q ⟨hq, d, hd, hh⟩
    cases d with
    | zero =>
      have ha := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin n)).mpr hh)
      have hc := T.algebraMap_mem (q.coeff 0)
      change C (q.coeff 0) ∈ T at hc
      rwa [← ha] at hc
    | succ d =>
      let j : Fin input.codes.length := ⟨d, by omega⟩
      let L := LinearEquiv.ofBijective (coordinates (k := k) n (d + 1))
        (monomialCoordinates k n (d + 1))
      let U := degreePiece k n (d + 1)
      let D : (MonomialIndex n (d + 1) → k) →ₗ[k] MvPolynomial (Fin n) k :=
        U.subtype.comp L.symm.toLinearMap
      let q' : U := ⟨q, hh⟩
      have hx : L q' ∈ LinearMap.ker (stackedMatrix input (j.val + 1)).mulVecLin := by
        rw [commonKernel]
        exact Submodule.mem_map.mpr ⟨q', hq, rfl⟩
      rw [← hcoord j] at hx
      have hcol : Set.range (fun i : Fin (B j).length => vectorValue ((B j).get i)) ≤
          T.toSubmodule.comap D := by
        rintro _ ⟨i, rfl⟩
        change D (vectorValue ((B j).get i)) ∈ T
        apply Algebra.subset_adjoin
        apply (hmem _).mpr
        apply List.mem_flatMap.mpr
        refine ⟨j, List.mem_finRange _, List.mem_map.mpr ⟨(B j).get i, List.get_mem _ _, ?_⟩⟩
        change (expand (vectorValue ((B j).get i))).val = (L.symm (vectorValue ((B j).get i))).val
        congr 1
        apply L.injective
        change coordinates n (d + 1) (expand _) = L (L.symm _)
        rw [L.apply_symm_apply, coordinates_expand]
      have hm := Submodule.span_le.mpr hcol hx
      change (L.symm (L q')).val ∈ T at hm
      rwa [L.symm_apply_apply] at hm
  let φ : MvPolynomial (Fin F.length) k →ₐ[k] fixedSubalgebra A :=
    aeval (fun i => (⟨f i, hfixed i⟩ : fixedSubalgebra A))
  have hcomp : (fixedSubalgebra A).val.comp φ = aeval f := by
    apply algHom_ext
    intro i
    simp [φ]
  refine ⟨hfixed, ?_, ?_⟩
  · intro q
    have hq : q.val ∈ (aeval f : MvPolynomial (Fin F.length) k →ₐ[k] MvPolynomial (Fin n) k).range := by
      rw [aeval_range]
      change q.val ∈ T
      rw [hT]
      exact q.property
    obtain ⟨z, hz⟩ := hq
    refine ⟨z, Subtype.ext ?_⟩
    change ((fixedSubalgebra A).val.comp φ) z = q.val
    rw [hcomp]
    exact hz
  · rw [← hR]
    ext q
    change φ q = 0 ↔ aeval f q = 0
    rw [← hcomp, AlgHom.comp_apply]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      apply Subtype.ext
      change (fixedSubalgebra A).val (φ q) = (fixedSubalgebra A).val 0
      rwa [map_zero]

private def computeRelations (F : List (StoredPoly E n)) : List (StoredPoly E F.length) :=
  eliminate ((Groebner.CodedReduction.algorithms E (comparison _)).construct (graph F)).2

private theorem computeRelations_correct (F : List (StoredPoly E n)) :
    RingHom.ker (aeval (fun i : Fin F.length => denote (F.get i))).toRingHom =
      Ideal.span {p | p ∈ (computeRelations F).map denote} := by
  have h := (Groebner.CodedReduction.algorithms E (comparison _)).construct_correct (graph F)
  exact eliminate_correct F _ h.2.2.1.1

private def verifyRelations (F : List (StoredPoly E n))
    (H : List (StoredPoly E (F.length + n))) (C : Specs.GEO02.BasisCheck.Certificate (graph F) H) :
    Option (List (StoredPoly E F.length)) :=
  if (Groebner.BasisCheck.algorithms E (comparison _)).check (graph F) H C
  then some (eliminate H) else none

private theorem verifyRelations_exact (F : List (StoredPoly E n))
    (H : List (StoredPoly E (F.length + n))) (C : Specs.GEO02.BasisCheck.Certificate (graph F) H) :
    (verifyRelations F H C).isSome = true ↔ Specs.GEO02.BasisCheck.ValidCertificate (graph F) H C := by
  rw [← (Groebner.BasisCheck.algorithms E (comparison _)).check_exact]
  unfold verifyRelations
  split <;> simp_all

private theorem verifyRelations_correct (F : List (StoredPoly E n))
    (H : List (StoredPoly E (F.length + n))) (C : Specs.GEO02.BasisCheck.Certificate (graph F) H)
    (R : List (StoredPoly E F.length)) (h : verifyRelations F H C = some R) :
    RingHom.ker (aeval (fun i : Fin F.length => denote (F.get i))).toRingHom =
      Ideal.span {p | p ∈ R.map denote} := by
  unfold verifyRelations at h
  split at h
  · obtain rfl := Option.some.inj h
    exact eliminate_correct F H ((Groebner.BasisCheck.algorithms E (comparison _)).check_sound
      (graph F) H C ‹_›)
  · contradiction

/-- The finite presentation algorithm and verifier for a matrix group over an effective field. -/
def algorithms (input : MatrixGroupInput k n G E) {p : ℕ} [CharP k p]
    (hp : p = 0 ∨ input.codes.length < p) : Algorithms input where
  comparison := comparison
  bases := computeBases input
  checkBases := checkBases input
  checkBases_exact := checkBases_exact input
  bases_accepted := (checkBases_exact input _).mpr (computeBases_correct input)
  generators := generators input
  generators_correct := generators_correct input
  graph := graph
  graph_correct := graph_correct
  computeRelations := computeRelations
  computeRelations_correct := computeRelations_correct
  computeRelations_selected F := by
    let ops := Groebner.CodedReduction.algorithms E (comparison (F.length + n))
    let H := (ops.construct (graph F)).2
    have hc := ops.construct_correct (graph F)
    exact ⟨H.map denote, hc.2.2.1.1, eliminate_members H⟩
  verifyRelations := verifyRelations
  verifyRelations_exact := verifyRelations_exact
  verifyRelations_correct := verifyRelations_correct
  verifyRelations_selected F H C R h := by
    unfold verifyRelations at h
    split at h
    · obtain rfl := Option.some.inj h
      exact eliminate_members H
    · contradiction
  presentation_correct B h := generates input B ((checkBases_exact input B).mp h) hp _
    (computeRelations_correct _)
  certified_presentation B h H C R hR := generates input B ((checkBases_exact input B).mp h) hp _
    (verifyRelations_correct _ H C R hR)

theorem effectivePresentation : Specs.GEO02.InvariantPresentation.effectivePresentation.{u,v} := by
  intro k _ n G _ E input p _ hp
  exact ⟨algorithms input hp⟩

end JointGeometry.GEO02.InvariantPresentation
