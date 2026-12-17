import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayDivision
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DiskEncoding

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ComplexShiftLimits.Companion.ArrayModel

open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.CodingModelSpec
open DiskCodesSpec (encode decode)
open ArrayModelSpec (Presentation)

noncomputable section

private theorem map_cond {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Ω}
    (hf : Measurable f) (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    (cond μ (f ⁻¹' s)).map f = cond (μ.map f) s := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable,
    Measure.restrict_map hf hs, Measure.map_apply hf hs]

private theorem reference_map {Ω : Type*} [MeasurableSpace Ω]
    (P Q : PrefixData Ω) {f : Ω → Ω} (hf : Measurable f)
    (h : ∀ t, (P.M t).map f = Q.M t) : P.reference.map f = Q.reference := by
  unfold PrefixData.reference
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext j
  rw [Measure.map_smul _ hf.aemeasurable, h]

private theorem invariant_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P Q : PrefixData Ω} {f : Ω → Ω}
    (hf : MeasurePreserving f P.reference Q.reference)
    (hS : ∀ y, f (P.S y) = Q.S (f y)) :
    Measurable[P.invariant, Q.invariant] f := by
  intro s hs
  change NullMeasurableSet s Q.reference ∧ (Q.S ⁻¹' s) =ᵐ[Q.reference] s at hs
  refine ⟨hs.1.preimage hf.quasiMeasurePreserving, ?_⟩
  have he : P.S ⁻¹' (f ⁻¹' s) = f ⁻¹' (Q.S ⁻¹' s) := Set.ext fun y => by
    change (f (P.S y) ∈ s) ↔ (Q.S (f y) ∈ s)
    rw [hS]
  rw [he]
  exact hf.quasiMeasurePreserving.preimage_ae_eq hs.2

private theorem information_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P Q : PrefixData Ω} {f : Ω → Ω}
    (hi : Measurable[P.invariant, Q.invariant] f) (hz : ∀ y, Q.z (f y) = P.z y)
    (R : ℝ) : Measurable[P.lowPrimeInformation R, Q.lowPrimeInformation R] f := by
  rw [measurable_iff_comap_le]
  unfold PrefixData.lowPrimeInformation
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le (hi.comap_le.trans le_sup_left) (iSup_le fun p => ?_)
  apply le_sup_of_le_right
  refine le_iSup_of_le p ?_
  rw [MeasurableSpace.comap_comp]
  exact le_of_eq (congrArg (fun g => MeasurableSpace.comap g inferInstance)
    (funext fun y => congrFun (hz y) p.val))

private theorem reference_null_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : PrefixData Ω) (s : Set Ω) : P.reference s = 0 ↔ ∀ t, P.M t s = 0 := by
  refine ⟨fun h t => OrdinaryV89.CodingModel.prefix_absolutelyContinuous P t h, ?_⟩
  intro h
  have hzero : ∀ j : ℕ, (((2 : ℝ≥0∞)⁻¹) ^ (j + 1) •
      P.M ⟨(j.succ : ℕ), Nat.cast_pos.mpr (Nat.succ_pos j)⟩) s = 0 := by
    intro j
    rw [Measure.smul_apply, h, smul_zero]
  exact Measure.sum_apply_eq_zero.mpr hzero

private theorem coded_model {k : ℕ} {w : Factors k} (e : K ≃ᵐ Circle)
    (P : PrefixModel (PositiveRecord k))
    (hcoord : ∀ y, P.u y = time y.val ∧ P.z y = y.val.2.1)
    (hshift : ∀ y, (P.S y).val = shift y.val)
    (hdilate : ∀ c y, (P.D c y).val = dilate w c y.val)
    (hreverse : ∀ c (y : P.phase c),
      ((P.dilationInverse c).R y).val = reverseDilation w c y.val.val)
    (hread : ∀ᵐ y ∂P.toPrefixData.reference, ∀ (j : Fin k) (a c : ℕ+) (b : ℤ),
      y.val.2.2.2 j (a * c) ((c : ℕ) * b) = y.val.2.2.2 j a b) :
    ∃ A : Model w, Presentation e P A := by
  let E := encode (k := k) e
  let F := decode (k := k) e
  have hE : Measurable E := DiskEncoding.measurableEncode e
  have hF : Measurable F := DiskEncoding.measurableDecode e
  have hFE : Function.LeftInverse F E := DiskEncoding.decodeEncode e
  let : StandardBorelSpace (PositiveRecord k) := OrdinaryV89.CodingModel.standardBorel P.toPrefixData
  have hemb : MeasurableEmbedding E := hE.measurableEmbedding hFE.injective
  have hEu (y) : P.u (E y) = P.u y := ((hcoord (E y)).1).trans (hcoord y).1.symm
  have hEz (y) : P.z (E y) = P.z y := ((hcoord (E y)).2).trans (hcoord y).2.symm
  have hFz (y) : P.z (F y) = P.z y := ((hcoord (F y)).2).trans (hcoord y).2.symm
  have hES (y) : E (P.S y) = P.S (E y) := by
    obtain ⟨hy, h, _⟩ := DiskEncoding.shiftCommutes e 1 y
    apply Subtype.ext
    exact (congrArg (fun z : PositiveRecord k => (E z).val)
      (Subtype.ext (hshift y))).trans (h.trans (hshift (E y)).symm)
  have hFS (y) : F (P.S y) = P.S (F y) := by
    obtain ⟨hy, _, h⟩ := DiskEncoding.shiftCommutes e 1 y
    apply Subtype.ext
    exact (congrArg (fun z : PositiveRecord k => (F z).val)
      (Subtype.ext (hshift y))).trans (h.trans (hshift (F y)).symm)
  have hED (c) (y) : E (P.D c y) = P.D c (E y) := by
    obtain ⟨hy, h, _⟩ := DiskEncoding.dilateCommutes e w c y
    apply Subtype.ext
    rw [hdilate c (E y), ← h]
    exact congrArg (fun z : PositiveRecord k => (E z).val) (Subtype.ext (hdilate c y))
  have hphase (c) : E ⁻¹' P.phase c = P.phase c := by
    ext y
    unfold PrefixData.phase
    change OrdinaryV89.ProfiniteInt.Divides c.val (P.z (E y)) ↔
      OrdinaryV89.ProfiniteInt.Divides c.val (P.z y)
    rw [hEz]
  have hER (c) (y : P.phase c) (hy : E y.val ∈ P.phase c) :
      E ((P.dilationInverse c).R y) = (P.dilationInverse c).R ⟨E y.val, hy⟩ := by
    obtain ⟨hy', h, _⟩ := DiskEncoding.reverseDilationCommutes e w c y.val
    apply Subtype.ext
    rw [hreverse c ⟨E y.val, hy⟩, ← h]
    exact congrArg (fun z : PositiveRecord k => (E z).val) (Subtype.ext (hreverse c y))
  let Q : PrefixData (PositiveRecord k) :=
    { P.toPrefixData with
      M := fun t => (P.M t).map E
      probability := fun t => by
        refine ⟨?_⟩
        rw [Measure.map_apply hE MeasurableSet.univ, Set.preimage_univ]
        exact (P.probability t).measure_univ
      joint_law := fun t => by
        rw [Measure.map_map (P.measurable_u.prodMk P.measurable_z) hE]
        refine (congrArg (fun f => (P.M t).map f) ?_).trans (P.joint_law t)
        exact funext fun y => Prod.ext (hEu y) (hEz y)
      consistency := fun s t hst => by
        have hs : MeasurableSet {x | P.u x ≤ s.val} :=
          measurableSet_le P.measurable_u measurable_const
        rw [← map_cond hE _ hs, show E ⁻¹' {x | P.u x ≤ s.val} =
          {x | P.u x ≤ s.val} from Set.ext fun y => by
            change P.u (E y) ≤ s.val ↔ P.u y ≤ s.val
            rw [hEu], P.consistency s t hst]
      shift_preserves := fun t => by
        refine ⟨P.S.measurable, ?_⟩
        rw [Measure.map_map P.S.measurable hE, show (P.S : PositiveRecord k → _) ∘ E =
          E ∘ P.S from funext fun y => (hES y).symm,
          ← Measure.map_map hE P.S.measurable, (P.shift_preserves t).map_eq] }
  have hQref : P.toPrefixData.reference.map E = Q.reference := reference_map _ _ hE fun _ => rfl
  have hdecode (μ : Measure (PositiveRecord k)) : (μ.map E).map F = μ := by
    rw [Measure.map_map hF hE, show F ∘ E = id from funext hFE, Measure.map_id]
  have hEP (t) : MeasurePreserving E (P.M t) (Q.M t) := ⟨hE, rfl⟩
  have hFP (t) : MeasurePreserving F (Q.M t) (P.M t) := ⟨hF, hdecode _⟩
  have hEQ : MeasurePreserving E P.toPrefixData.reference Q.reference := ⟨hE, hQref⟩
  have hFQ : MeasurePreserving F Q.reference P.toPrefixData.reference :=
    ⟨hF, hQref ▸ hdecode _⟩
  let I (c : ℕ+) : Q.DilationInverse c :=
    { R := (P.dilationInverse c).R
      measurable_R := (P.dilationInverse c).measurable_R
      left_inverse := by
        rw [← hQref, hemb.ae_map_iff]
        filter_upwards [(P.dilationInverse c).left_inverse] with y ⟨hy, hi⟩
        have hy' : E (P.D c y) ∈ P.phase c := by
          change P.D c y ∈ E ⁻¹' P.phase c
          rw [hphase]
          exact hy
        refine ⟨(hED c y) ▸ hy', ?_⟩
        change (P.dilationInverse c).R ⟨P.D c (E y), _⟩ = E y
        have hsub : (⟨P.D c (E y), (hED c y) ▸ hy'⟩ : P.phase c) = ⟨E (P.D c y), hy'⟩ :=
          Subtype.ext (hED c y).symm
        rw [hsub, ← hER c ⟨P.D c y, hy⟩ hy', hi]
      right_inverse := by
        change ∀ᵐ y ∂Q.reference.restrict (P.phase c),
          ∀ h : y ∈ P.phase c, P.D c ((P.dilationInverse c).R ⟨y, h⟩) = y
        rw [← hQref, Measure.restrict_map hE (OrdinaryV89.CodingModel.measurable_phase _ c),
          hphase, hemb.ae_map_iff]
        filter_upwards [(P.dilationInverse c).right_inverse] with y hi
        intro hy
        have hy' : y ∈ P.phase c := by
          change y ∈ E ⁻¹' P.phase c at hy
          rwa [hphase] at hy
        rw [← hER c ⟨y, hy'⟩ hy, ← hED, hi hy'] }
  let B : PrefixModel (PositiveRecord k) :=
    { toPrefixData := Q
      dilationInverse := I
      dilation_law := fun c t => by
        change ((P.M t).map E).map (P.D c) = cond ((P.M (scaleCutoff c t)).map E) (P.phase c)
        rw [Measure.map_map (P.measurable_D c) hE,
          show P.D c ∘ E = E ∘ P.D c from funext fun y => (hED c y).symm,
          ← Measure.map_map hE (P.measurable_D c), P.dilation_law,
          ← map_cond hE _ (OrdinaryV89.CodingModel.measurable_phase _ c), hphase c] }
  let A : Model w :=
    { prefixModel := B
      time_eq := fun y => (hcoord y).1
      residue_eq := fun y => (hcoord y).2
      shift_eq := hshift
      dilate_eq := hdilate
      readings_ae := by
        change ∀ᵐ y ∂Q.reference, _
        rw [← hQref, hemb.ae_map_iff]
        filter_upwards [hread] with y hy
        refine ⟨DiskEncoding.encodeUnit e y, fun j a c b => ?_⟩
        exact congrArg (DiskCodesSpec.encodeReading e) (hy j a c b) }
  have hei : Measurable[P.toPrefixData.invariant, Q.invariant] E :=
    invariant_measurable hEQ hES
  have hfi : Measurable[Q.invariant, P.toPrefixData.invariant] F :=
    invariant_measurable hFQ hFS
  refine ⟨A, {
    encode_prefix := hEP
    decode_prefix := hFP
    encode_reference := hEQ
    decode_reference := hFQ
    left_inverse := hFE
    right_inverse := ?_
    time_eq := hEu
    residue_eq := hEz
    phase_eq := fun _ => rfl
    shift_eq := fun y => (hES y).symm
    dilate_eq := fun c y => (hED c y).symm
    reverse_eq := ?_
    encode_completed := fun s hs => NullMeasurableSet.preimage hs hEQ.quasiMeasurePreserving
    decode_completed := fun s hs => NullMeasurableSet.preimage hs hFQ.quasiMeasurePreserving
    encode_invariant := hei
    decode_invariant := hfi
    encode_information := information_measurable hei hEz
    decode_information := information_measurable hfi hFz
    expectation_decode := ?_
    prefix_null_iff := reference_null_iff Q }⟩
  · change ∀ᵐ y ∂Q.reference, E (F y) = y
    rw [← hQref, hemb.ae_map_iff]
    exact Eventually.of_forall fun y => congrArg E (hFE y)
  · intro c y
    have hy : E y.val ∈ P.phase c := by
      change y.val ∈ E ⁻¹' P.phase c
      rw [hphase]
      exact y.property
    exact ⟨hy, (hER c y hy).symm⟩
  · intro G _ _ t f
    change (∫ y, f (F y) ∂(P.M t).map E) = ∫ y, f y ∂P.M t
    rw [hemb.integral_map]
    exact integral_congr_ae (Eventually.of_forall fun y => congrArg f (hFE y))

theorem model : ArrayModelSpec.modelStatement := by
  intro k hk α v N h M hlim
  obtain ⟨P, hM, hcoord, hshift, hdilate, hreverse, _, hread⟩ :=
    ArrayDivision.prefixModel hk α v N h M hlim
  obtain ⟨e⟩ := DiskEncoding.diskCircleEquiv
  obtain ⟨A, hA⟩ := coded_model e P hcoord (fun y => (hshift y).1)
    hdilate hreverse (hread.mono fun _ hy => hy.1)
  refine ⟨e, P, A, hA, hcoord, hshift, hdilate, hreverse, ?_⟩
  intro t
  rw [← Measure.map_map measurable_subtype_coe (hA.decode_prefix t).measurable,
    (hA.decode_prefix t).map_eq]
  exact hM t

end

end ComplexShiftLimits.Companion.ArrayModel
