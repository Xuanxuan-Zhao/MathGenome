import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs

namespace JointGeometry

theorem mem_boxExponents {n : ℕ} (bound e : Exponent n) :
    e ∈ boxExponents bound ↔ ∀ i, e i ≤ bound i := by
  induction n with
  | zero =>
      have h : e = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [boxExponents, h]
  | succ n ih =>
      rw [boxExponents, List.mem_flatMap, Fin.forall_fin_succ]
      constructor
      · rintro ⟨a, ha, he⟩
        obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp he
        exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp ha),
          (ih (Fin.tail bound) tail).mp ht⟩
      · rintro ⟨hhead, htail⟩
        refine ⟨e 0, List.mem_range.mpr (Nat.lt_succ_iff.mpr hhead), ?_⟩
        exact List.mem_map.mpr ⟨Fin.tail e, (ih _ _).mpr htail, Fin.cons_self_tail e⟩

theorem boxExponents_pairwise_lex {n : ℕ} (bound : Exponent n) :
    (boxExponents bound).Pairwise fun a b => (toLex a : Lex (Exponent n)) < toLex b := by
  change (boxExponents bound).Pairwise (Pi.Lex (· < ·) @fun _ => (· < ·))
  induction n with
  | zero => exact List.pairwise_singleton _ _
  | succ n ih =>
      rw [boxExponents, List.pairwise_flatMap]
      constructor
      · intro a _
        rw [List.pairwise_map]
        simpa only [Fin.pi_lex_lt_cons_cons, lt_self_iff_false, false_or, true_and] using
          ih (Fin.tail bound)
      · refine List.pairwise_lt_range.imp ?_
        intro a b hab x hx y hy
        obtain ⟨x', _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
        rw [Fin.pi_lex_lt_cons_cons]
        exact Or.inl hab

theorem Realizer.of_partrec {A : Type*} {B : Type*} [Primcodable A] [Primcodable B]
    {pre : A → Prop} {post : A → B → Prop} {f : A →. B}
    (hf : Partrec f) (total : ∀ a, pre a → ∃ b, b ∈ f a)
    (sound : ∀ a, pre a → ∀ b ∈ f a, post a b) :
    Nonempty (Realizer A B pre post) := by
  obtain ⟨program, hprogram⟩ := Nat.Partrec.Code.exists_code.mp hf
  have eval_encode (a : A) : program.eval (Encodable.encode a) = (f a).map Encodable.encode := by
    rw [hprogram]
    simp
  refine ⟨⟨program, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨b, hb⟩ := total a ha
    have h : Encodable.encode b ∈ program.eval (Encodable.encode a) := by
      rw [eval_encode]
      exact Part.mem_map _ hb
    obtain ⟨fuel, hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp h
    exact ⟨fuel, b, by simp [runCodeAt, show program.evaln fuel (Encodable.encode a) =
      some (Encodable.encode b) from hfuel]⟩
  · intro a ha fuel b hb
    unfold runCodeAt at hb
    cases hr : program.evaln fuel (Encodable.encode a) with
    | none => simp [hr] at hb
    | some output =>
        have hout : output ∈ program.eval (Encodable.encode a) :=
          Nat.Partrec.Code.evaln_sound (show output ∈ program.evaln fuel (Encodable.encode a) by
            simp [hr])
        rw [eval_encode] at hout
        obtain ⟨result, hresult, rfl⟩ := (Part.mem_map_iff Encodable.encode).mp hout
        have heq : result = b := by simpa [hr] using hb
        exact heq ▸ sound a ha result hresult

end JointGeometry

/-! Public bindings of the shared definitions in the implementation module. -/

namespace JointGeometry.GEO02

abbrev runCodeAt : Specs.GEO02.PolynomialDefs.runCodeAtType :=
  @JointGeometry.runCodeAt

abbrev Realizer : Specs.GEO02.PolynomialDefs.realizerType :=
  @JointGeometry.Realizer

abbrev runRealizer : Specs.GEO02.PolynomialDefs.realizerRunType :=
  @JointGeometry.Realizer.run

abbrev ScalarCoding : Specs.GEO02.PolynomialDefs.scalarCodingType :=
  @JointGeometry.ScalarCoding

abbrev scalarValid : Specs.GEO02.PolynomialDefs.scalarValidType :=
  @JointGeometry.ScalarCoding.Valid

abbrev scalarValue : Specs.GEO02.PolynomialDefs.scalarValueType :=
  @JointGeometry.ScalarCoding.value

abbrev EffectiveRing : Specs.GEO02.PolynomialDefs.effectiveRingType :=
  @JointGeometry.EffectiveRing

abbrev EffectiveField : Specs.GEO02.PolynomialDefs.effectiveFieldType :=
  @JointGeometry.EffectiveField

abbrev EffectiveOrder : Specs.GEO02.PolynomialDefs.effectiveOrderType :=
  @JointGeometry.EffectiveOrder

abbrev EffectiveExactDivision : Specs.GEO02.PolynomialDefs.effectiveExactDivisionType :=
  @JointGeometry.EffectiveExactDivision

abbrev ScalarEnumeration : Specs.GEO02.PolynomialDefs.scalarEnumerationType :=
  @JointGeometry.ScalarEnumeration

abbrev Exponent : Specs.GEO02.PolynomialDefs.exponentType :=
  @JointGeometry.Exponent

noncomputable abbrev toFinsupp : Specs.GEO02.PolynomialDefs.toFinsuppType :=
  @JointGeometry.Exponent.toFinsupp

abbrev StorageOrder : Specs.GEO02.PolynomialDefs.storageOrderType :=
  @JointGeometry.StorageOrder

abbrev SparseStorage : Specs.GEO02.PolynomialDefs.sparseStorageType :=
  @JointGeometry.SparseStorage

abbrev sparseValid : Specs.GEO02.PolynomialDefs.sparseValidType :=
  @JointGeometry.SparseStorage.Valid

noncomputable abbrev sparseDenote : Specs.GEO02.PolynomialDefs.sparseDenoteType :=
  @JointGeometry.SparseStorage.denote

noncomputable abbrev sparseUnivariate : Specs.GEO02.PolynomialDefs.sparseUnivariateType :=
  @JointGeometry.SparseStorage.denoteUnivariate

abbrev sparseEquivalent : Specs.GEO02.PolynomialDefs.sparseEquivalentType :=
  @JointGeometry.SparseStorage.Equivalent

abbrev boxExponents : Specs.GEO02.PolynomialDefs.boxExponentsType :=
  @JointGeometry.boxExponents

abbrev DenseStorage : Specs.GEO02.PolynomialDefs.denseStorageType :=
  @JointGeometry.DenseStorage

abbrev denseValid : Specs.GEO02.PolynomialDefs.denseValidType :=
  @JointGeometry.DenseStorage.Valid

noncomputable abbrev denseDenote : Specs.GEO02.PolynomialDefs.denseDenoteType :=
  @JointGeometry.DenseStorage.denote

noncomputable abbrev denseUnivariate : Specs.GEO02.PolynomialDefs.denseUnivariateType :=
  @JointGeometry.DenseStorage.denoteUnivariate

abbrev denseEquivalent : Specs.GEO02.PolynomialDefs.denseEquivalentType :=
  @JointGeometry.DenseStorage.Equivalent

end JointGeometry.GEO02
