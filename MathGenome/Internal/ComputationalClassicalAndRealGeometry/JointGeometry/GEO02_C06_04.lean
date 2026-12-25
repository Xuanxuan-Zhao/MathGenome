import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_04
import Mathlib.RingTheory.AdjoinRoot
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02_C06_04

open Polynomial
open JointGeometry.Specs (RealAlgebraic IsCompleteIsolation IsolatesRoot)
open _root_.Specs.JointGeometry.GEO02_C06_04
open _root_.Specs.JointGeometry.GEO02_C05_06 (Algorithms result)
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare
open _root_.Specs.JointGeometry.GEO02_RootIsolation (Interval candidate firstAccepted)
open GEO02_C05_06_Candidates.Specs (decode)

open private encodeEntries encodeEntries_spec encodeEntries_rational represents_exists isolate
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06
open private rational_map from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06_Compare
open private allZero allZero_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06_Candidates
open private firstAccepted_passes acceptedCandidate_exists from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_RootIsolation

variable {ctx : RationalContext rationalSubfield}

private abbrev Code (ctx : RationalContext rationalSubfield) :=
  {c : RawCode ctx // CodeValid ctx c}

private noncomputable def value (c : Code ctx) : RealAlgebraic :=
  (represents_exists ctx c.val c.property).choose

private theorem value_spec (c : Code ctx) : Represents ctx c.val (value c) :=
  (represents_exists ctx c.val c.property).choose_spec

private theorem value_unique (c : Code ctx) {x : RealAlgebraic} (hx : Represents ctx c.val x) :
    value c = x := by
  obtain ⟨_, _, _, r, hr, hu⟩ := c.property.2.2.2
  exact Subtype.ext ((hu _ (value_spec c)).trans (hu _ hx).symm)

private noncomputable def rat (q : ℚ) : Code ctx :=
  ⟨rationalConstant ctx q, (GEO02_C05_06_Compare.constantsExact ctx q).1⟩

private theorem value_rat (q : ℚ) : value (rat (ctx := ctx) q) = algebraMap ℚ RealAlgebraic q := by
  exact value_unique _ (((GEO02_C05_06_Compare.constantsExact ctx q).2 _).mpr (by simp))

private def add (A : Algorithms ctx) (c d : Code ctx) : Code ctx :=
  let e := A.operate .add c.val d.val c.property d.property (by simp [Specs.JointGeometry.GEO02_C05_06.InDomain])
  ⟨e.val, e.property.1⟩

private def mul (A : Algorithms ctx) (c d : Code ctx) : Code ctx :=
  let e := A.operate .mul c.val d.val c.property d.property (by simp [Specs.JointGeometry.GEO02_C05_06.InDomain])
  ⟨e.val, e.property.1⟩

private theorem value_add (A : Algorithms ctx) (c d : Code ctx) :
    value (add A c d) = value c + value d :=
  value_unique _ ((A.operate .add c.val d.val c.property d.property _).property.2 _ _
    (value_spec c) (value_spec d))

private theorem value_mul (A : Algorithms ctx) (c d : Code ctx) :
    value (mul A c d) = value c * value d :=
  value_unique _ ((A.operate .mul c.val d.val c.property d.property _).property.2 _ _
    (value_spec c) (value_spec d))

private def equal (A : Algorithms ctx) (c d : Code ctx) : Bool :=
  decide ((A.compare c.val d.val c.property d.property).val = .eq)

private theorem equal_iff (A : Algorithms ctx) (c d : Code ctx) :
    equal A c d = true ↔ value c = value d :=
  (iff_of_eq decide_eq_true_eq).trans
    ((A.compare c.val d.val c.property d.property).property _ _ (value_spec c) (value_spec d)).2.1

private noncomputable def evalCode (A : Algorithms ctx) (x : Code ctx) : List (Code ctx) → Code ctx
  | [] => rat 0
  | c :: cs => add A c (mul A x (evalCode A x cs))

private noncomputable def poly (cs : List (Code ctx)) : RealAlgebraic[X] :=
  fromCoefficients (cs.map value)

private theorem evalCode_exact (A : Algorithms ctx) (x : Code ctx) (cs : List (Code ctx)) :
    value (evalCode A x cs) = (poly cs).eval (value x) := by
  induction cs with
  | nil => simp [poly, fromCoefficients, evalCode, value_rat]
  | cons c cs ih =>
    change value (evalCode A x (c :: cs)) =
      (C (value c) + X * poly cs).eval (value x)
    simp [evalCode, value_add, value_mul, ih]

private theorem coeff_fromCoefficients {K : Type*} [CommSemiring K] (as : List K) (i : ℕ) :
    (fromCoefficients as).coeff i = as[i]?.getD 0 := by
  induction as generalizing i with
  | nil => simp [fromCoefficients]
  | cons a as ih =>
    cases i with
    | zero => simp [fromCoefficients]
    | succ i => simp [fromCoefficients, coeff_add, coeff_X_mul, ih]

private theorem fromCoefficients_ofFn {K : Type*} [CommSemiring K] (p : K[X]) :
    fromCoefficients (List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i.val)) = p := by
  ext i
  rw [coeff_fromCoefficients, List.getElem?_ofFn]
  split_ifs with hi
  · rfl
  · simpa using (coeff_eq_zero_of_natDegree_lt (p := p) (n := i) (by omega)).symm

private theorem degree_bound {K : Type*} [CommSemiring K] (as : List K) :
    (fromCoefficients as).natDegree ≤ as.length := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_fromCoefficients, List.getElem?_eq_none (by omega)]
  rfl

private theorem poly_rat (qs : List ℚ) :
    poly (ctx := ctx) (qs.map rat) = (decode qs).map (algebraMap ℚ RealAlgebraic) := by
  induction qs with
  | nil => simp [poly, fromCoefficients, decode]
  | cons q qs ih =>
    change C (value (rat (ctx := ctx) q)) + X * poly (qs.map rat) = _
    simp [decode, value_rat, ih]

/-- Exact agreement at more points than either degree certifies the identity.
The bound uses the lengths of the coefficient lists, including trailing zeros. -/
private noncomputable def identityTest (A : Algorithms ctx) (ps qs rs : List (Code ctx)) : Bool :=
  (List.range (max qs.length (ps.length + rs.length) + 1)).all fun n =>
    let x := rat (n : ℚ)
    equal A (evalCode A x qs) (mul A (evalCode A x ps) (evalCode A x rs))

private theorem identityTest_iff (A : Algorithms ctx) (ps qs rs : List (Code ctx)) :
    identityTest A ps qs rs = true ↔ poly qs = poly ps * poly rs := by
  simp only [identityTest, List.all_eq_true, List.mem_range, equal_iff, value_mul,
    evalCode_exact, value_rat, map_natCast, ← eval_mul]
  constructor
  · intro h
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : Fin (max qs.length (ps.length + rs.length) + 1) =>
        (i.val : RealAlgebraic)) (fun i j hij => Fin.ext (Nat.cast_injective hij))
    · exact fun i => h i.val i.isLt
    · have hq := degree_bound (qs.map value)
      have hp := degree_bound (ps.map value)
      have hr := degree_bound (rs.map value)
      have hm := natDegree_mul_le (p := poly ps) (q := poly rs)
      rw [List.length_map] at hq hp hr
      change (poly qs).natDegree ≤ qs.length at hq
      change (poly ps).natDegree ≤ ps.length at hp
      change (poly rs).natDegree ≤ rs.length at hr
      simp only [Fintype.card_fin]
      omega
  · intro h n _
    rw [h]

/-- The class of X in the quotient by a nonzero polynomial is integral
over the coefficient field, and therefore over ℚ. Its rational monic
equation gives a rational multiple of the input polynomial. -/
private theorem rational_multiple {p : RealAlgebraic[X]} (hp : p ≠ 0) :
    ∃ q : ℚ[X], q ≠ 0 ∧ p ∣ q.map (algebraMap ℚ RealAlgebraic) := by
  have hi : IsIntegral ℚ (AdjoinRoot.root p) :=
    isIntegral_trans (A := RealAlgebraic) _ (AdjoinRoot.isIntegral_root hp)
  obtain ⟨q, hq, hroot⟩ := hi
  change aeval (AdjoinRoot.root p) q = 0 at hroot
  rw [AdjoinRoot.aeval_eq_of_algebra] at hroot
  exact ⟨q, hq.ne_zero, AdjoinRoot.mk_eq_zero.mp hroot⟩

/-- Rational coefficients and endpoints are the enumerable form of a
candidate algebraic coefficient. -/
private abbrev Description := List ℚ × Interval

private noncomputable def readCode (ctx : RationalContext rationalSubfield) (d : Description) : Option (Code ctx) :=
  let c : RawCode ctx := ⟨encodeEntries ctx d.1, d.2⟩
  if h : acceptsCode ctx c = true then
    some ⟨c, (GEO02_C05_06_Compare.validationExact ctx c).mp h⟩
  else none

private theorem readCode_covers (ctx : RationalContext rationalSubfield) (x : RealAlgebraic) :
    ∃ d c, readCode ctx d = some c ∧ value c = x := by
  obtain ⟨a, ha, hx⟩ := GEO02_C05_06_Compare.coverage ctx x
  let p := rationalPolynomial ctx a.entries
  let qs := List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i.val
  let b : RawCode ctx := ⟨encodeEntries ctx qs, a.interval⟩
  have he : rationalPolynomial ctx b.entries = p :=
    (encodeEntries_rational ctx qs).trans (GEO02_C05_06_Candidates.decode_coefficients p)
  have hm : Specs.GEO02.EffectiveIndex.realPolynomial ctx.field b.entries =
      Specs.GEO02.EffectiveIndex.realPolynomial ctx.field a.entries := by
    rw [← rational_map, ← rational_map, he]
  have hb : CodeValid ctx b := by
    refine ⟨(encodeEntries_spec ctx qs).1, ?_, ?_, ?_⟩
    · exact he.symm ▸ ha.2.1
    · exact he.symm ▸ ha.2.2.1
    · simpa only [hm] using ha.2.2.2
  have hre : Represents ctx b x := ⟨hx.1, hx.2.1, hm.symm ▸ hx.2.2⟩
  refine ⟨(qs, a.interval), ⟨b, hb⟩, ?_, value_unique _ hre⟩
  unfold readCode
  change (if h : acceptsCode ctx b = true then some (⟨b, (GEO02_C05_06_Compare.validationExact ctx b).mp h⟩ : Code ctx) else none) =
    some (⟨b, hb⟩ : Code ctx)
  rw [dite_eq_left ((GEO02_C05_06_Compare.validationExact ctx b).mpr hb)]

private noncomputable def readCodes (ctx : RationalContext rationalSubfield) :
    List Description → Option (List (Code ctx))
  | [] => some []
  | d :: ds => do
    let c ← readCode ctx d
    let cs ← readCodes ctx ds
    pure (c :: cs)

private theorem readCodes_covers (ctx : RationalContext rationalSubfield) (as : List RealAlgebraic) :
    ∃ ds cs, readCodes ctx ds = some cs ∧ cs.map value = as := by
  induction as with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons a as ih =>
    obtain ⟨d, c, hc, hv⟩ := readCode_covers ctx a
    obtain ⟨ds, cs, hcs, hvs⟩ := ih
    exact ⟨d :: ds, c :: cs, by simp [readCodes, hc, hcs], by simp [hv, hvs]⟩

private noncomputable def multipleTest (A : Algorithms ctx) (ps : List (Code ctx))
    (trial : List ℚ × List Description) : Bool :=
  !allZero trial.1 &&
    match readCodes ctx trial.2 with
    | none => false
    | some rs => identityTest A ps (trial.1.map rat) rs

private theorem multipleTest_sound (A : Algorithms ctx) (ps : List (Code ctx))
    (trial : List ℚ × List Description) (h : multipleTest A ps trial = true) :
    decode trial.1 ≠ 0 ∧ poly ps ∣ (decode trial.1).map (algebraMap ℚ RealAlgebraic) := by
  unfold multipleTest at h
  rw [Bool.and_eq_true] at h
  have hn : allZero trial.1 = false := by simpa using h.1
  refine ⟨fun hz => Bool.false_ne_true (hn.symm.trans ((allZero_iff _).mpr hz)), ?_⟩
  have ht := h.2
  cases hr : readCodes ctx trial.2 with
  | none => simp [hr] at ht
  | some rs =>
    exact ⟨poly rs, (poly_rat trial.1).symm.trans
      ((identityTest_iff A ps (trial.1.map rat) rs).mp (by simpa [hr] using ht))⟩

private theorem multipleTest_terminates (A : Algorithms ctx) (ps : List (Code ctx))
    (hp : poly ps ≠ 0) : ∃ n, (candidate (multipleTest A ps) n).isSome := by
  obtain ⟨q, hq, r, he⟩ := rational_multiple hp
  let qs := List.ofFn fun i : Fin (q.natDegree + 1) => q.coeff i.val
  have hd : decode qs = q := GEO02_C05_06_Candidates.decode_coefficients q
  obtain ⟨ds, rs, hrs, hv⟩ := readCodes_covers ctx
    (List.ofFn fun i : Fin (r.natDegree + 1) => r.coeff i.val)
  apply acceptedCandidate_exists (a := (qs, ds))
  have hn : allZero qs = false := by
    cases ha : allZero qs
    · rfl
    · exact (hq (hd ▸ (allZero_iff qs).mp ha)).elim
  have hr : poly rs = r := by rw [poly, hv, fromCoefficients_ofFn]
  simpa [multipleTest, hn, hrs, identityTest_iff, poly_rat, hd, hr] using he

private theorem values_represent (cs : List (Code ctx)) :
    List.Forall₂ (Represents ctx) (cs.map Subtype.val) (cs.map value) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (value_spec c) ih

private theorem represents_poly (cs : List (Code ctx)) :
    RepresentsPolynomial ctx (cs.map Subtype.val) (poly cs) :=
  ⟨_, values_represent cs, rfl⟩

private theorem represented_eq (cs : List (Code ctx)) {p : RealAlgebraic[X]}
    (h : RepresentsPolynomial ctx (cs.map Subtype.val) p) : poly cs = p := by
  obtain ⟨as, ha, rfl⟩ := h
  suffices cs.map value = as by rw [poly, this]
  induction cs generalizing as with
  | nil => simpa using ha
  | cons c cs ih =>
    cases ha with
    | cons hh ht => exact congrArg₂ List.cons (value_unique c hh) (ih _ ht)

private theorem input_coverage (ctx : RationalContext rationalSubfield) (p : RealAlgebraic[X]) :
    ∃ input : List (RawCode ctx), (∀ c ∈ input, CodeValid ctx c) ∧
      RepresentsPolynomial ctx input p := by
  obtain ⟨_, cs, _, hv⟩ := readCodes_covers ctx
    (List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i.val)
  have he : poly cs = p := by rw [poly, hv, fromCoefficients_ofFn]
  refine ⟨cs.map Subtype.val, ?_, he ▸ represents_poly cs⟩
  intro c hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  exact d.property

private noncomputable def rootTest (A : Algorithms ctx) (ps : List (Code ctx)) (c : Code ctx) : Bool :=
  equal A (evalCode A c ps) (rat 0)

private theorem rootTest_iff (A : Algorithms ctx) (ps : List (Code ctx)) (c : Code ctx) :
    rootTest A ps c = true ↔ (realPolynomial (poly ps)).eval (value c : ℝ) = 0 := by
  simp only [rootTest, equal_iff, evalCode_exact, value_rat, map_zero, realPolynomial]
  change (poly ps).eval (value c) = 0 ↔
    ((poly ps).map (algebraicClosure ℚ ℝ).toSubfield.subtype).eval
      ((algebraicClosure ℚ ℝ).toSubfield.subtype (value c)) = 0
  rw [eval_map_apply, ← (algebraicClosure ℚ ℝ).toSubfield.subtype.map_zero,
    (algebraicClosure ℚ ℝ).toSubfield.subtype_injective.eq_iff]

private theorem coeffMap_real (q : ℚ[X]) :
    realPolynomial (q.map (algebraMap ℚ RealAlgebraic)) = q.map (algebraMap ℚ ℝ) := by
  rw [realPolynomial, map_map]
  rfl

private theorem eval_multiple {p : RealAlgebraic[X]} {q : ℚ[X]}
    (hdvd : p ∣ q.map (algebraMap ℚ RealAlgebraic)) {x : ℝ}
    (hx : (realPolynomial p).eval x = 0) : (q.map (algebraMap ℚ ℝ)).eval x = 0 := by
  obtain ⟨r, hr⟩ := hdvd
  rw [← coeffMap_real, hr, realPolynomial, Polynomial.map_mul, eval_mul]
  exact mul_eq_zero.mpr (Or.inl hx)

private def bounds (c : Code ctx) : Interval := c.val.interval

private noncomputable def root (c : Code ctx) : ℝ := value c

private theorem bounds_root (c : Code ctx) :
    ((bounds c).1 : ℝ) < root c ∧ root c < ((bounds c).2 : ℝ) :=
  ⟨(value_spec c).1, (value_spec c).2.1⟩

private theorem root_lt_root {c d : Code ctx} (h : (bounds c).2 ≤ (bounds d).1) :
    root c < root d :=
  (bounds_root c).2.trans_le (Rat.cast_le.mpr h) |>.trans (bounds_root d).1

private theorem sample_count (cs : List (Code ctx)) :
    (samples (cs.map Subtype.val)).length = cs.length + 1 := by
  cases cs <;> simp [samples, Nat.add_comm]

private theorem sample_after (cs : List (Code ctx)) (i : ℕ) (hi : i < cs.length) :
    (samples (cs.map Subtype.val))[i+1]! = (bounds cs[i]).2 := by
  cases cs with
  | nil => simp at hi
  | cons c cs =>
    have h : i + 1 < (samples ((c :: cs).map Subtype.val)).length := by
      rw [sample_count]; omega
    rw [getElem!_pos (samples ((c :: cs).map Subtype.val)) (i + 1) h]
    change (((c :: cs).map Subtype.val).map (fun d => d.interval.2))[i]'(by simpa using hi) = _
    rw [List.getElem_map, List.getElem_map]
    rfl

private theorem sectors (cs : List (Code ctx))
    (hs : cs.Pairwise (fun c d => (bounds c).2 ≤ (bounds d).1)) :
    SamplesSectors (cs.map root) (samples (cs.map Subtype.val)) := by
  refine ⟨by simpa using sample_count cs, ?_, ?_⟩
  · cases cs <;> simp [samples]
  · intro i hi
    have hc : i < cs.length := by simpa using hi
    simp only [List.getElem_map]
    refine ⟨?_, ?_⟩
    · cases i with
      | zero =>
        cases cs with
        | nil => simp at hc
        | cons c cs => simpa [samples, bounds] using (bounds_root c).1
      | succ i =>
        have hl : i < cs.length := by omega
        rw [sample_after cs i hl]
        apply lt_of_le_of_lt _ (bounds_root cs[i+1]).1
        exact Rat.cast_le.mpr (hs.rel_getElem_of_lt hl hc (by omega))
    · rw [sample_after cs i hc]
      exact (bounds_root cs[i]).2

private theorem filter_correct (A : Algorithms ctx) (ps : List (Code ctx))
    (hp : poly ps ≠ 0) (q : ℚ[X]) (hdvd : poly ps ∣ q.map (algebraMap ℚ RealAlgebraic))
    (cs : List (Code ctx)) (hcs : IsCompleteIsolation (q.map (algebraMap ℚ ℝ)) (cs.map bounds))
    (hroots : ∀ c ∈ cs, (q.map (algebraMap ℚ ℝ)).eval (root c) = 0) :
    let kept := cs.filter (rootTest A ps)
    IsCompleteIsolation (realPolynomial (poly ps)) (kept.map bounds) ∧
      (kept.map root).Pairwise (· < ·) ∧
      (∀ x : ℝ, (realPolynomial (poly ps)).eval x = 0 ↔ x ∈ kept.map root) ∧
      SamplesSectors (kept.map root) (samples (kept.map Subtype.val)) := by
  dsimp only
  let kept := cs.filter (rootTest A ps)
  have hsort : kept.Pairwise (fun c d => (bounds c).2 ≤ (bounds d).1) :=
    (List.pairwise_map.mp hcs.2.2.1).filter _
  have hkeep (c : Code ctx) (hc : c ∈ kept) :
      (realPolynomial (poly ps)).eval (root c) = 0 :=
    (rootTest_iff A ps c).mp (List.mem_filter.mp hc).2
  have hcover (x : ℝ) (hx : (realPolynomial (poly ps)).eval x = 0) :
      ∃ c ∈ kept, x = root c := by
    have hxq := eval_multiple hdvd hx
    obtain ⟨I, hI, hl, hu⟩ := hcs.2.2.2 x hxq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hI
    obtain ⟨_, _, _, r, _, huniq⟩ := hcs.2.1 (bounds c) (List.mem_map_of_mem hc)
    have he := (huniq x ⟨hl, hu, hxq⟩).trans
      (huniq (root c) ⟨(bounds_root c).1, (bounds_root c).2, hroots c hc⟩).symm
    refine ⟨c, List.mem_filter.mpr ⟨hc, (rootTest_iff A ps c).mpr ?_⟩, he⟩
    change (realPolynomial (poly ps)).eval (root c) = 0
    rwa [← he]
  refine ⟨⟨?_, ?_, List.pairwise_map.mpr hsort, ?_⟩,
    hsort.map _ (fun _ _ => root_lt_root), ?_, sectors _ hsort⟩
  · exact (Polynomial.map_ne_zero_iff (algebraicClosure ℚ ℝ).toSubfield.subtype_injective).mpr hp
  · intro I hI
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hI
    have hc' := (List.mem_filter.mp hc).1
    obtain ⟨hab, ha, hb, r, _, huniq⟩ := hcs.2.1 (bounds c) (List.mem_map_of_mem hc')
    refine ⟨hab, fun h => ha (eval_multiple hdvd h), fun h => hb (eval_multiple hdvd h),
      root c, ⟨(bounds_root c).1, (bounds_root c).2, hkeep c hc⟩, ?_⟩
    intro x hx
    exact (huniq x ⟨hx.1, hx.2.1, eval_multiple hdvd hx.2.2⟩).trans
      (huniq (root c) ⟨(bounds_root c).1, (bounds_root c).2, hroots c hc'⟩).symm
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := hcover x hx
    exact ⟨bounds c, List.mem_map_of_mem hc, bounds_root c⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨c, hc, rfl⟩ := hcover x hx
      exact List.mem_map_of_mem hc
    · intro hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hkeep c hc

private theorem isolate_sound (ctx : RationalContext rationalSubfield) (qs : List ℚ)
    (hq : decode qs ≠ 0) (c : RawCode ctx) (hc : c ∈ (isolate ctx qs hq).val)
    {x : RealAlgebraic} (hx : Represents ctx c x) :
    ((decode qs).map (algebraMap ℚ ℝ)).eval (x : ℝ) = 0 := by
  let P := encodeEntries ctx qs
  have hv := (encodeEntries_spec ctx qs).1
  have hn : Specs.GEO02.EffectiveIndex.polynomial ctx.field P ≠ 0 := by
    intro he
    apply hq
    rw [← encodeEntries_rational ctx qs]
    simp [rationalPolynomial, show Specs.GEO02.EffectiveIndex.polynomial ctx.field
      (encodeEntries ctx qs) = 0 from he]
  unfold isolate isolateCodes at hc
  obtain ⟨I, _, rfl⟩ := List.mem_map.mp hc
  have hz := (GEO02_C05_06_Compare.squareFreeExact ctx P hv hn).2.2 (x : ℝ) |>.mp hx.2.2
  rwa [← rational_map, encodeEntries_rational] at hz

/-- The searches enumerate finite syntax and terminate by the existence of
a rational multiple and of codes for the quotient coefficients. -/
private noncomputable def procedure (A : Algorithms ctx) : RootProcedure ctx where
  run input hvalid hnz :=
    let ps := input.attachWith (CodeValid ctx) hvalid
    have hps : ps.map Subtype.val = input := List.attachWith_map_subtype_val hvalid
    have hp : poly ps ≠ 0 := hnz _ (hps ▸ represents_poly ps)
    let test := multipleTest A ps
    let h := multipleTest_terminates A ps hp
    let trial := firstAccepted test h
    have ht := multipleTest_sound A ps trial (firstAccepted_passes test h)
    let candidates := isolate ctx trial.1 ht.1
    let cs := candidates.val.attachWith (CodeValid ctx) candidates.property.2
    have hcs : cs.map Subtype.val = candidates.val :=
      List.attachWith_map_subtype_val candidates.property.2
    have hb : cs.map bounds = candidates.val.map RawCode.interval := by
      rw [← hcs, List.map_map]
      rfl
    have hroots : ∀ c ∈ cs, ((decode trial.1).map (algebraMap ℚ ℝ)).eval (root c) = 0 := by
      intro c hc
      exact isolate_sound ctx trial.1 ht.1 c.val
        (hcs ▸ List.mem_map_of_mem hc) (value_spec c)
    let kept := cs.filter (rootTest A ps)
    ⟨kept.map Subtype.val, by
      refine ⟨?_, ?_⟩
      · intro c hc
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        exact d.property
      · intro p hp'
        have he := represented_eq ps (hps.symm ▸ hp')
        obtain ⟨isolated, sorted, covers, sample⟩ :=
          filter_correct A ps hp _ ht.2 cs (hb.symm ▸ candidates.property.1) hroots
        subst p
        refine ⟨?_, kept.map value, values_represent kept, ?_, ?_, ?_⟩
        · change IsCompleteIsolation _ ((kept.map Subtype.val).map RawCode.interval)
          rw [List.map_map]
          exact isolated
        · change ((kept.map value).map (fun x : RealAlgebraic => (x : ℝ))).Pairwise (· < ·)
          rw [List.map_map]
          exact sorted
        · change ∀ x, _ ↔ x ∈ (kept.map value).map (fun x : RealAlgebraic => (x : ℝ))
          rw [List.map_map]
          exact covers
        · change SamplesSectors ((kept.map value).map (fun x : RealAlgebraic => (x : ℝ))) _
          rw [List.map_map]
          exact sample⟩

theorem isolationAndSamples : IsolationAndSamples := by
  obtain ⟨ctx, hAlg, _, _, _⟩ := GEO02_C05_06.exactArithmetic
  obtain ⟨A⟩ := hAlg
  exact ⟨ctx, ⟨procedure A⟩, input_coverage ctx⟩

end JointGeometry.GEO02_C06_04
