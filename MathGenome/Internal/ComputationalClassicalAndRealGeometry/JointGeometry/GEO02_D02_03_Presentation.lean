import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_Presentation

namespace JointGeometry.GEO02.Normalization

abbrev polynomialCode : Specs.GEO02.D02_03.Presentation.polynomialCodeType := @Specs.GEO02.D02_03.Presentation.polynomialCodeValue
abbrev presentationCode : Specs.GEO02.D02_03.Presentation.presentationCodeType := @Specs.GEO02.D02_03.Presentation.presentationCodeValue
abbrev fractionCode : Specs.GEO02.D02_03.Presentation.fractionCodeType := @Specs.GEO02.D02_03.Presentation.fractionCodeValue
abbrev embeddedPresentation : Specs.GEO02.D02_03.Presentation.embeddedPresentationType := @Specs.GEO02.D02_03.Presentation.embeddedPresentationValue
abbrev polynomialValid : Specs.GEO02.D02_03.Presentation.polynomialValidType := @Specs.GEO02.D02_03.Presentation.polynomialValidValue
noncomputable abbrev polynomialDenote : Specs.GEO02.D02_03.Presentation.polynomialDenoteType := @Specs.GEO02.D02_03.Presentation.polynomialDenoteValue
abbrev presentationValid : Specs.GEO02.D02_03.Presentation.presentationValidType := @Specs.GEO02.D02_03.Presentation.presentationValidValue
noncomputable abbrev relations : Specs.GEO02.D02_03.Presentation.relationsType := @Specs.GEO02.D02_03.Presentation.relationsValue
abbrev basePresentation : Specs.GEO02.D02_03.Presentation.basePresentationType := @Specs.GEO02.D02_03.Presentation.basePresentationValue
noncomputable abbrev baseEvalCode : Specs.GEO02.D02_03.Presentation.baseEvalCodeType := @Specs.GEO02.D02_03.Presentation.baseEvalCodeValue
abbrev fractionValid : Specs.GEO02.D02_03.Presentation.fractionValidType := @Specs.GEO02.D02_03.Presentation.fractionValidValue
noncomputable abbrev fractionDenote : Specs.GEO02.D02_03.Presentation.fractionDenoteType := @Specs.GEO02.D02_03.Presentation.fractionDenoteValue
noncomputable abbrev embeddedEval : Specs.GEO02.D02_03.Presentation.embeddedEvalType := @Specs.GEO02.D02_03.Presentation.embeddedEvalValue
noncomputable abbrev image : Specs.GEO02.D02_03.Presentation.imageType := @Specs.GEO02.D02_03.Presentation.imageValue
abbrev embeddedValid : Specs.GEO02.D02_03.Presentation.embeddedValidType := @Specs.GEO02.D02_03.Presentation.embeddedValidValue
abbrev presents : Specs.GEO02.D02_03.Presentation.presentsType := @Specs.GEO02.D02_03.Presentation.presentsValue
abbrev intermediate : Specs.GEO02.D02_03.Presentation.intermediateType := @Specs.GEO02.D02_03.Presentation.intermediateValue
noncomputable abbrev embeddedEvalCode : Specs.GEO02.D02_03.Presentation.embeddedEvalCodeType := @Specs.GEO02.D02_03.Presentation.embeddedEvalCodeValue
abbrev radicalGenerators : Specs.GEO02.D02_03.Presentation.radicalGeneratorsType := @Specs.GEO02.D02_03.Presentation.radicalGeneratorsValue
abbrev radicalAlgorithm : Specs.GEO02.D02_03.Presentation.radicalAlgorithmType := @Specs.GEO02.D02_03.Presentation.radicalAlgorithmValue
abbrev initialCode : Specs.GEO02.D02_03.Presentation.initialCodeType := @Specs.GEO02.D02_03.Presentation.initialCodeValue

open JointGeometry.Normalization
open MvPolynomial

private theorem denote_term {k : Type*} [CommRing k] (C : ScalarCoding k)
    {n : ℕ} (e : Fin n → ℕ) (c : ℕ) :
    PolynomialCode.denote C n [(List.ofFn e, c)] =
      monomial (Exponent.toFinsupp e) (C.value c) := by
  simp [PolynomialCode.denote, SparseStorage.denote]

/-- Every polynomial has a finite code with valid coefficients and exponent vectors. -/
theorem polynomialRepresentable : Specs.GEO02.D02_03.Presentation.polynomialRepresentable := by
  intro k _ C n p
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
      obtain ⟨c, hc⟩ := C.covers a
      let e := (Exponent.toFinsupp (n := n)).symm d
      refine ⟨[(List.ofFn e, c)], ?_, ?_⟩
      · simp [PolynomialCode.Valid, ScalarCoding.Valid, hc]
      · rw [denote_term, Equiv.apply_symm_apply]
        simp [ScalarCoding.value, hc]
  | add p q hp hq =>
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨b, hb, rfl⟩ := hq
      refine ⟨a ++ b, ?_, by simp [PolynomialCode.denote, SparseStorage.denote]⟩
      intro t ht
      exact (List.mem_append.mp ht).elim (ha t) (hb t)

private theorem code_relations {k : Type*} [Field k] (C : ScalarCoding k)
    {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) :
    ∃ rs : List PolynomialCode, (PresentationCode.Valid C (n, rs)) ∧
      (PresentationCode.relations C (n, rs)) = I := by
  classical
  obtain ⟨S, hS, hspan⟩ := Submodule.fg_def.mp I.fg_of_isNoetherianRing
  let T := hS.toFinset
  have hcode (p : MvPolynomial (Fin n) k) :=
    polynomialRepresentable C n p
  choose r hr he using hcode
  refine ⟨T.toList.map r, ?_, ?_⟩
  · intro c hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact hr p
  · change Ideal.span {p : MvPolynomial (Fin n) k | ∃ c ∈ T.toList.map r,
        PolynomialCode.denote C n c = p} = I
    rw [← hspan]
    have hs : {p : MvPolynomial (Fin n) k | ∃ c ∈ T.toList.map r,
        PolynomialCode.denote C n c = p} = S := by
      ext p
      constructor
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        simpa [he, T] using hq
      · intro hp
        exact ⟨r p, List.mem_map.mpr ⟨p, by simpa [T] using hp, rfl⟩, he p⟩
    rw [hs]

/-- A finitely generated algebra can be identified with a quotient by finitely
many coded relations. -/
theorem baseRepresentable : Specs.GEO02.D02_03.Presentation.baseRepresentable := by
  intro k _ A _ _ C _
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  obtain ⟨rs, hvalid, hker⟩ := code_relations C (RingHom.ker f.toRingHom)
  exact ⟨⟨(n, rs), hvalid, f, hf, hker⟩⟩

private theorem quotient_of_relations {k R S : Type*} [Field k]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (hf : Function.Surjective f) {I : Ideal R}
    (hI : I = RingHom.ker f.toRingHom) :
    ∃ e : (R ⧸ I) ≃ₐ[k] S, ∀ p, e (Ideal.Quotient.mk _ p) = f p := by
  subst I
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective hf,
    Ideal.quotientKerAlgEquivOfSurjective_mk hf⟩

/-- The original presentation induces the indicated quotient isomorphism. -/
theorem baseQuotient : Specs.GEO02.D02_03.Presentation.baseQuotient := by
  intro k _ A _ _ C P
  exact quotient_of_relations P.eval P.surjective P.exactRelations

/-- The presented quotient identifies with the prescribed image in the fraction field,
and the identification agrees with polynomial evaluation. -/
theorem embeddedQuotient : Specs.GEO02.D02_03.Presentation.embeddedQuotient := by
  intro k _ A _ _ C K _ _ _ P Q B h
  rcases h with ⟨⟨_, _, _, hker⟩, rfl⟩
  let f := Q.eval K P
  obtain ⟨e, he⟩ := quotient_of_relations f.rangeRestrict f.rangeRestrict_surjective
    (hker.trans (AlgHom.ker_rangeRestrict f).symm)
  exact ⟨e, fun p => congrArg Subtype.val (he p)⟩

private theorem element_representable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {C : ScalarCoding k} (P : BasePresentation C A) (x : A) :
    ∃ c : PolynomialCode, c.Valid C P.code.1 ∧ P.evalCode c = x := by
  obtain ⟨p, rfl⟩ := P.surjective x
  obtain ⟨c, hc, rfl⟩ := polynomialRepresentable C P.code.1 p
  exact ⟨c, hc, rfl⟩

private theorem fraction_representable {k A K : Type*} [Field k] [CommRing A] [Algebra k A]
    [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    {C : ScalarCoding k} (P : BasePresentation C A) (z : K) :
    ∃ q : FractionCode, q.Valid P ∧ q.denote K P = z := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective A z
  obtain ⟨p, hp, rfl⟩ := element_representable P x
  obtain ⟨q, hq, rfl⟩ := element_representable P y
  exact ⟨(p, q), ⟨hp, hq, mem_nonZeroDivisors_iff_ne_zero.mp hy⟩, rfl⟩

/-- Every finitely generated subalgebra of the original fraction field has
a presentation by fractions and finitely many exact relations. -/
theorem embeddedRepresentable :
    Specs.GEO02.D02_03.Presentation.embeddedRepresentable := by
  intro k _ A _ _ C K _ _ _ _ _ P B hB
  let : Algebra.FiniteType k B := B.fg_iff_finiteType.mp hB
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k B)
  let g := B.val.comp f
  have hcode (i : Fin n) := fraction_representable P (g (X i))
  choose q hq he using hcode
  obtain ⟨rs, hrs, hker⟩ := code_relations C (RingHom.ker g.toRingHom)
  let Q : EmbeddedPresentation := ((n, rs), List.ofFn q)
  have heval : Q.eval K P = g := by
    ext i
    change aeval (fun j : Fin n => ((List.ofFn q)[j.val]?.map
      (FractionCode.denote K P)).getD 0) (X i) = g (X i)
    rw [aeval_X, List.getElem?_eq_getElem (by simp)]
    simpa using he i
  refine ⟨Q, ⟨hrs, List.length_ofFn, ?_, by rw [heval]; exact hker⟩, ?_⟩
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hq i
  · change (Q.eval K P).range = B
    rw [heval]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact (f p).property
    · intro hz
      obtain ⟨p, hp⟩ := hf ⟨z, hz⟩
      exact ⟨p, congrArg Subtype.val hp⟩

/-- The initial codes evaluate to the original generators in the fraction field. -/
theorem initialPresents : Specs.GEO02.D02_03.Presentation.initialPresents := by
  intro k _ A _ _ K _ _ _ _ _ _ E P
  let Q := P.initialCode E
  let one : PolynomialCode := [(List.ofFn (fun _ : Fin P.code.1 => 0), E.oneCode)]
  let num (i : Fin P.code.1) : PolynomialCode :=
    [(List.ofFn (fun j : Fin P.code.1 => if j = i then 1 else 0), E.oneCode)]
  have hOneValue : E.toScalarCoding.value E.oneCode = 1 := by
    simp [ScalarCoding.value, E.one_correct]
  have hOne : P.evalCode one = 1 := by
    unfold BasePresentation.evalCode one
    rw [denote_term, hOneValue]
    change P.eval (monomial (Exponent.toFinsupp (0 : Exponent P.code.1)) 1) = 1
    have hzero : Exponent.toFinsupp (0 : Exponent P.code.1) = 0 := by ext i; rfl
    rw [hzero, ← C_apply, map_one, map_one]
  have hNum (i : Fin P.code.1) : P.evalCode (num i) = P.eval (X i) := by
    unfold BasePresentation.evalCode num
    rw [denote_term, hOneValue]
    have he : Exponent.toFinsupp (fun j : Fin P.code.1 => if j = i then 1 else 0) =
        Finsupp.single i 1 := by
      ext j
      change (if j = i then 1 else 0) = Finsupp.single i 1 j
      simp [Finsupp.single_apply, eq_comm]
    rw [he]
    rfl
  let f := IsScalarTower.toAlgHom k A K
  have heval : Q.eval K P = f.comp P.eval := by
    ext i
    change Fin P.code.1 at i
    change aeval (fun j : Fin P.code.1 => ((List.ofFn
      (fun l => (num l, one)))[j.val]?.map (FractionCode.denote K P)).getD 0) (X i) =
        f (P.eval (X i))
    rw [aeval_X, List.getElem?_eq_getElem (by simp)]
    simp [FractionCode.denote, hOne, hNum, f]
  have hvalid (e : Fin P.code.1 → ℕ) :
      PolynomialCode.Valid E.toScalarCoding P.code.1 [(List.ofFn e, E.oneCode)] := by
    simp [PolynomialCode.Valid, ScalarCoding.Valid, E.one_correct]
  refine ⟨⟨P.valid, List.length_ofFn, ?_, ?_⟩, ?_⟩
  · intro r hr
    change r ∈ List.ofFn (fun i => (num i, one)) at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨hvalid _, hvalid _, hOne.trans_ne one_ne_zero⟩
  · change P.code.relations E.toScalarCoding = RingHom.ker (Q.eval K P).toRingHom
    rw [heval, P.exactRelations]
    exact (RingHom.ker_comp_of_injective P.eval.toRingHom
      (IsFractionRing.injective A K)).symm
  · change (Q.eval K P).range = f.range
    rw [heval]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨P.eval p, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨p, rfl⟩ := P.surjective x
      exact ⟨p, rfl⟩

end JointGeometry.GEO02.Normalization
