import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06_Compare
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06_Candidates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06_Enclosures
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06

namespace JointGeometry.GEO02_C05_06

open Polynomial
open JointGeometry.Specs (RealAlgebraic Denotes IsCompleteIsolation)
open _root_.Specs.JointGeometry.GEO02_C05_06
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare
open _root_.Specs.JointGeometry.GEO02_C05_06_Enclosures
open _root_.Specs.JointGeometry.GEO02_RootIsolation
  (candidate firstAccepted rationalCode Interval)
open _root_.Specs.GEO02.EffectiveIndex (Valid polynomial realPolynomial monomialCode oneCode)
open _root_.Specs.GEO02.UnitDivision (addEntries mulEntries storage)
open GEO02_C05_06_Candidates.Specs (decode)


open private rational_map rational_degree from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06_Compare
open private firstAccepted_passes acceptedCandidate_exists from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_RootIsolation
open private add_spec mul_spec nil_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private monomial_exact scalar_one from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Effective

local notation "Q" => rationalSubfield

variable (C : RationalContext Q)

private def encodeEntries {K : Type} [Field K] [LinearOrder K]
    (C : RationalContext K) : List ℚ → Entries C
  | [] => []
  | q :: qs =>
    addEntries C.field.toEffectiveRing C.storageOrder
      (monomialCode C.field 0 (rationalCode C.field q))
      (mulEntries C.field.toEffectiveRing C.storageOrder
        (monomialCode C.field 1 (oneCode C.field)) (encodeEntries C qs))

private theorem encodeEntries_spec {K : Type} [Field K] [LinearOrder K] [CharZero K]
    (C : RationalContext K) (p : List ℚ) :
    Valid C.field C.storageOrder (encodeEntries C p) ∧
      polynomial C.field (encodeEntries C p) = (decode p).map (Rat.castHom K) := by
  induction p with
  | nil =>
    rw [encodeEntries, decode, Polynomial.map_zero]
    exact nil_spec (E := C.field.toEffectiveRing) (order := C.storageOrder)
  | cons q qs ih =>
    have hc := monomial_exact (E := C.field) (order := C.storageOrder) 0 (rationalCode C.field q)
    have hx := monomial_exact (E := C.field) (order := C.storageOrder) 1 (oneCode C.field)
    have hm := mul_spec hx.1 ih.1
    have ha := add_spec hc.1 hm.1
    obtain ⟨hav, hae⟩ := ha
    have ham : polynomial C.field _ = polynomial C.field _ + polynomial C.field _ := hae
    have hmm : polynomial C.field _ = polynomial C.field _ * polynomial C.field _ := hm.2
    rw [encodeEntries]
    refine ⟨hav, ?_⟩
    rw [ham, hc.2, hmm, hx.2, ih.2, monomial_zero_left,
      scalar_one, monomial_one_one_eq_X, GEO02_RootIsolation.rationalCode_exact]
    simp [decode]

private theorem encodeEntries_rational (p : List ℚ) :
    rationalPolynomial C (encodeEntries C p) = decode p := by
  have h := (encodeEntries_spec C p).2
  unfold rationalPolynomial
  rw [h, Polynomial.map_map]
  have hcomp : rationalEmbedding.rangeRestrictFieldEquiv.symm.toRingHom.comp
      (Rat.castHom Q) = RingHom.id ℚ := by
    apply RingHom.ext_rat
  rw [hcomp, Polynomial.map_id]

private theorem nonzero_of_rational {p : Entries C} (h : rationalPolynomial C p ≠ 0) :
    polynomial C.field p ≠ 0 := by
  intro hz
  exact h (by simp [rationalPolynomial, hz])

private def acceptsCoefficients {K : Type} [Field K] [LinearOrder K] [CharZero K]
    (C : RationalContext K) (p : Entries C) (hp : Valid C.field C.storageOrder p)
    (q : List ℚ) : Bool :=
  _root_.Specs.GEO02.Arithmetic.equal C.field.toEffectiveRing C.storageOrder
    (storage p) (storage (encodeEntries C q)) hp (encodeEntries_spec C q).1

private theorem acceptsCoefficients_iff (p : Entries C) (hp : Valid C.field C.storageOrder p)
    (q : List ℚ) : acceptsCoefficients C p hp q = true ↔ rationalPolynomial C p = decode q := by
  rw [← encodeEntries_rational C q]
  unfold acceptsCoefficients rationalPolynomial
  exact (GEO02.Arithmetic.equalExact _ _ _ _
      (show SparseStorage.Valid _ _ _ from hp)
      (show SparseStorage.Valid _ _ _ from (encodeEntries_spec C q).1)).trans
    (((MvPolynomial.uniqueAlgEquiv Q (Fin 1)).injective.eq_iff).symm.trans
      (Polynomial.map_injective _ rationalEmbedding.rangeRestrictFieldEquiv.symm.toRingHom.injective).eq_iff.symm)

private theorem coefficients_terminate (p : Entries C) (hp : Valid C.field C.storageOrder p) :
    ∃ n, (candidate (acceptsCoefficients C p hp) n).isSome := by
  apply acceptedCandidate_exists
  exact (acceptsCoefficients_iff C p hp _).mpr
    (GEO02_C05_06_Candidates.decode_coefficients (rationalPolynomial C p)).symm

/-- Retrieve a coefficient list using only exact tests on encoded coefficients. -/
private def searchCoefficients {K : Type} [Field K] [LinearOrder K] [CharZero K]
    (C : RationalContext K) (p : Entries C) (hp : Valid C.field C.storageOrder p)
    (h : ∃ n, (candidate (acceptsCoefficients C p hp) n).isSome) : List ℚ :=
  firstAccepted (acceptsCoefficients C p hp) h

private noncomputable def coefficients (p : Entries C) (hp : Valid C.field C.storageOrder p) : List ℚ :=
  searchCoefficients C p hp (coefficients_terminate C p hp)

private theorem coefficients_exact (p : Entries C) (hp : Valid C.field C.storageOrder p) :
    decode (coefficients C p hp) = rationalPolynomial C p :=
  ((acceptsCoefficients_iff C p hp _).mp
    (firstAccepted_passes _ (coefficients_terminate C p hp))).symm

private theorem isolation_terminates (p : Entries C) (hp : Valid C.field C.storageOrder p)
    (h0 : polynomial C.field p ≠ 0) : ∃ n, (candidate (isolateTest C p) n).isSome := by
  obtain ⟨h, _⟩ := GEO02_C05_06_Compare.isolationExact C p hp h0
  exact h

private noncomputable def isolate (p : List ℚ) (h0 : decode p ≠ 0) :
    {L : List (RawCode C) //
      IsCompleteIsolation ((decode p).map (algebraMap ℚ ℝ)) (L.map RawCode.interval) ∧
      ∀ c ∈ L, CodeValid C c} :=
  let P := encodeEntries C p
  have hp := (encodeEntries_spec C p).1
  have hP := nonzero_of_rational C (encodeEntries_rational C p ▸ h0)
  let h := isolation_terminates C P hp hP
  ⟨isolateCodes C P h, by
    obtain ⟨_, hL, hvalid⟩ := GEO02_C05_06_Compare.isolationExact C P hp hP
    have he : realPolynomial C.field P = (decode p).map (algebraMap ℚ ℝ) := by
      rw [← rational_map, encodeEntries_rational]
    exact ⟨he ▸ hL, hvalid⟩⟩

private noncomputable def compareValid (c d : RawCode C) (hc : CodeValid C c) (hd : CodeValid C d) :
    {o : Ordering // ∀ x y, Represents C c x → Represents C d y →
      (o = .lt ↔ (x : ℝ) < (y : ℝ)) ∧ (o = .eq ↔ x = y) ∧ (o = .gt ↔ (y : ℝ) < (x : ℝ))} :=
  have h : ∃ n, (candidate (isolateTest C (product C c d)) n).isSome := by
    obtain ⟨h, _, _, _⟩ := GEO02_C05_06_Compare.comparisonExact C c d hc hd
    exact h
  let L := firstAccepted (isolateTest C (product C c d)) h
  have h₁ : ∃ n, (candidate (locateTest C c L) n).isSome := by
    obtain ⟨_, h₁, _, _⟩ := GEO02_C05_06_Compare.comparisonExact C c d hc hd
    exact h₁
  have h₂ : ∃ n, (candidate (locateTest C d L) n).isSome := by
    obtain ⟨_, _, h₂, _⟩ := GEO02_C05_06_Compare.comparisonExact C c d hc hd
    exact h₂
  ⟨compareCodes C c d h h₁ h₂, by
    obtain ⟨_, _, _, hcorrect⟩ := GEO02_C05_06_Compare.comparisonExact C c d hc hd
    exact hcorrect⟩


private theorem represents_exists (c : RawCode C) (hc : CodeValid C c) :
    ∃ x, Represents C c x := by
  obtain ⟨a, _, _, ha⟩ := GEO02_C05_06_Compare.toAlgebraicCode C c hc
  obtain ⟨x, hx, _⟩ := AlgebraicCode.existsUnique_denotes a
  exact ⟨x, (ha x).mp hx⟩

private def candidateCoefficients (op : Operation) (p q : List ℚ) : List ℚ :=
  match op with
  | .add => GEO02_C05_06_Candidates.addCode p q
  | .mul => GEO02_C05_06_Candidates.mulCode p q
  | .neg => GEO02_C05_06_Candidates.negCode p
  | .inv => GEO02_C05_06_Candidates.invCode p

private def encodeCandidate {K : Type} [Field K] [LinearOrder K]
    (C : RationalContext K) (op : Operation) (p q : List ℚ) : Entries C :=
  encodeEntries C (candidateCoefficients op p q)

private noncomputable def resultEntries (op : Operation) (c d : RawCode C)
    (hc : CodeValid C c) (hd : CodeValid C d) : Entries C :=
  encodeCandidate C op (coefficients C c.entries hc.1) (coefficients C d.entries hd.1)

private theorem resultEntries_valid (op : Operation) (c d : RawCode C)
    (hc : CodeValid C c) (hd : CodeValid C d) :
    Valid C.field C.storageOrder (resultEntries C op c d hc hd) :=
  (encodeEntries_spec C _).1

private theorem resultEntries_correct (op : Operation) (c d : RawCode C)
    (hc : CodeValid C c) (hd : CodeValid C d) (hdom : InDomain op c)
    (x y : RealAlgebraic) (hx : Represents C c x) (hy : Represents C d y) :
    let p := resultEntries C op c d hc hd
    polynomial C.field p ≠ 0 ∧ (realPolynomial C.field p).eval (value op x y) = 0 := by
  obtain ⟨a, ha, _, hax⟩ := GEO02_C05_06_Compare.toAlgebraicCode C c hc
  obtain ⟨b, hb, _, hby⟩ := GEO02_C05_06_Compare.toAlgebraicCode C d hd
  have hax' := (hax x).mpr hx
  have hby' := (hby y).mpr hy
  dsimp only
  set p := resultEntries C op c d hc hd
  suffices h : rationalPolynomial C p ≠ 0 ∧
      (rationalPolynomial C p).eval₂ (algebraMap ℚ ℝ) (value op x y) = 0 by
    exact ⟨nonzero_of_rational C h.1, by rw [← rational_map, eval_map]; exact h.2⟩
  have he : rationalPolynomial C p = decode (candidateCoefficients op
      (coefficients C c.entries hc.1) (coefficients C d.entries hd.1)) :=
    encodeEntries_rational C _
  rw [he]
  cases op
  · rw [candidateCoefficients, GEO02_C05_06_Candidates.decode_addCode,
      coefficients_exact, coefficients_exact, ← ha, ← hb]
    exact GEO02_C05_06_Candidates.add_correct a b x y hax' hby'
  · rw [candidateCoefficients, GEO02_C05_06_Candidates.decode_mulCode,
      coefficients_exact, coefficients_exact, ← ha, ← hb]
    exact GEO02_C05_06_Candidates.mul_correct a b x y hax' hby'
  · rw [candidateCoefficients, GEO02_C05_06_Candidates.decode_negCode, coefficients_exact, ← ha]
    exact GEO02_C05_06_Candidates.neg_correct a x hax'
  · rw [candidateCoefficients, GEO02_C05_06_Candidates.decode_invCode, coefficients_exact, ← ha]
    exact GEO02_C05_06_Candidates.inv_correct a x hax' fun hz =>
      hdom rfl x hx (Subtype.ext hz)

private theorem result_coe (op : Operation) (x y : RealAlgebraic) :
    (result op x y : ℝ) = value op x y := by
  cases op <;> rfl

private def refinedSelection {K : Type} [Field K] [LinearOrder K]
    (C : RationalContext K) (op : Operation) (c d : RawCode C) (L : List Interval)
    (h : ∃ n, (candidate (acceptResult C.field C.order C.storageOrder op
      c.entries d.entries c.interval d.interval L) n).isSome) : Option Interval :=
  let B := firstAccepted (acceptResult C.field C.order C.storageOrder op
    c.entries d.entries c.interval d.interval L) h
  select L (enclose op B.1 B.2)

private def selectedCode {K : Type} [Field K] [LinearOrder K]
    (C : RationalContext K) (p : Entries C) (I : Option Interval) (h : I.isSome) : RawCode C :=
  ⟨squareFreePart C p, I.get h⟩

private noncomputable def operate (op : Operation) (c d : RawCode C)
    (hc : CodeValid C c) (hd : CodeValid C d) (hdom : InDomain op c) :
    {e : RawCode C // CodeValid C e ∧
      ∀ x y, Represents C c x → Represents C d y → Represents C e (result op x y)} :=
  let p := resultEntries C op c d hc hd
  have hp := resultEntries_valid C op c d hc hd
  have hcorrect := resultEntries_correct C op c d hc hd hdom
  have hp0 : polynomial C.field p ≠ 0 := by
    obtain ⟨x, hx⟩ := represents_exists C c hc
    obtain ⟨y, hy⟩ := represents_exists C d hd
    exact (hcorrect x y hx hy).1
  have hc0 : polynomial C.field c.entries ≠ 0 :=
    nonzero_of_rational C hc.2.1.ne_zero
  have hd0 : polynomial C.field d.entries ≠ 0 :=
    nonzero_of_rational C hd.2.1.ne_zero
  let h := isolation_terminates C p hp hp0
  let L := firstAccepted (isolateTest C p) h
  have hL : IsCompleteIsolation (realPolynomial C.field p) L := by
    obtain ⟨_, hL, _⟩ := GEO02_C05_06_Compare.isolationExact C p hp hp0
    simpa only [isolateCodes, List.map_map, Function.comp_def,
      show (fun x : Interval => x) = id from rfl, List.map_id] using hL
  let test := acceptResult C.field C.order C.storageOrder op c.entries d.entries
    c.interval d.interval L
  have hrefine (x y : RealAlgebraic) (hx : Represents C c x) (hy : Represents C d y) :=
    GEO02_C05_06_Enclosures.resultRefinement C.field C.order C.storageOrder op
      c.entries d.entries c.interval d.interval (x : ℝ) (y : ℝ)
      (realPolynomial C.field p) L hc.1 hc0 hd.1 hd0 hc.2.2.2 hx hd.2.2.2 hy
      (fun hinv hz => hdom hinv x hx (Subtype.ext hz)) hL (hcorrect x y hx hy).2
  have hs : ∃ n, (candidate test n).isSome := by
    obtain ⟨x, hx⟩ := represents_exists C c hc
    obtain ⟨y, hy⟩ := represents_exists C d hd
    obtain ⟨hs, _⟩ := hrefine x y hx hy
    exact hs
  let selected := refinedSelection C op c d L hs
  have hsome : selected.isSome := by
    obtain ⟨x, hx⟩ := represents_exists C c hc
    obtain ⟨y, hy⟩ := represents_exists C d hd
    obtain ⟨_, _, _, _, _, _, _, _, U, hU, _⟩ := hrefine x y hx hy
    change selected = some U at hU
    simp [hU]
  let U := selected.get hsome
  let output := selectedCode C p selected hsome
  have hselect : selected = some U := (Option.some_get hsome).symm
  by
  refine ⟨output, ?_, ?_⟩
  · have hU : U ∈ L := List.mem_of_find?_eq_some hselect
    have hm : output ∈ isolateCodes C p h := List.mem_map.mpr ⟨U, hU, rfl⟩
    obtain ⟨_, _, hall⟩ := GEO02_C05_06_Compare.isolationExact C p hp hp0
    exact hall output hm
  · intro x y hx hy
    obtain ⟨_, _, _, _, _, _, _, _, V, hV, _, _, _, hvRoot, _⟩ := hrefine x y hx hy
    change selected = some V at hV
    have he : V = U := Option.some.inj (hV.symm.trans hselect)
    obtain ⟨hl, hu, hr⟩ := hvRoot
    change (V.1 : ℝ) < value op x y at hl
    change value op x y < (V.2 : ℝ) at hu
    change (realPolynomial C.field p).eval (value op x y) = 0 at hr
    rw [he, ← result_coe] at hl hu
    rw [← result_coe] at hr
    exact ⟨hl, hu, (GEO02_C05_06_Compare.squareFreeExact C p hp hp0).2.2 _ |>.mpr hr⟩

/-- Verified code procedures specialized to the rational subfield of the reals.
The computational stages use the supplied effective operations and searches
over finite codes. This specialization uses the semantic real field instance
in its types and correctness proofs. -/
noncomputable def algorithms : Algorithms C where
  isolate := isolate C
  compare := compareValid C
  operate := operate C

theorem exactArithmetic : ExactArithmetic := by
  obtain ⟨C⟩ := GEO02_C05_06_Compare.rationalContextExists
  refine ⟨C, ⟨algorithms C⟩, ?_, GEO02_C05_06_Compare.fromAlgebraicCode C,
    GEO02_C05_06_Compare.constantsExact C⟩
  intro x
  obtain ⟨c, hc, hx⟩ := GEO02_C05_06_Compare.coverage C x
  obtain ⟨a, _, _, ha⟩ := GEO02_C05_06_Compare.toAlgebraicCode C c hc
  exact ⟨a, (ha x).mpr hx⟩

end JointGeometry.GEO02_C05_06
