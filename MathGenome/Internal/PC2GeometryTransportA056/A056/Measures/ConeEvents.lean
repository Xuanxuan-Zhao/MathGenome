import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ConeEvents
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Semicontinuity.Basic
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace A056.ConeEvents
variable {n d k : ℕ} {T : Type} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
private theorem mass_lsc (μ : Measure (E n)) [IsFiniteMeasure μ]
    (U : Set (T × E n)) (hU : IsOpen U) (b : ℝ≥0∞) (hb : b ≠ 0) (hf : b ≠ ∞) :
    LowerSemicontinuous (fun p : T => μ {z | (p,z) ∈ U} / b) := by
  intro p a ha
  have hdiv := ENNReal.lt_div_iff_mul_lt (a := μ {z | (p,z) ∈ U}) (c := a)
    (Or.inl hb) (Or.inl hf)
  have ho : IsOpen {z | (p,z) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨K, hK, hc, hm⟩ := ho.measurableSet.exists_lt_isCompact (hdiv.mp ha)
  have sub : ({p} : Set T) ×ˢ K ⊆ U := by
    rintro ⟨q,z⟩ ⟨hq,hz⟩
    change q = p at hq
    subst q
    exact hK hz
  obtain ⟨u,v,hu,_,hp,hv,hs⟩ := generalized_tube_lemma isCompact_singleton hc hU sub
  filter_upwards [hu.mem_nhds (hp (mem_singleton p))] with q hq
  apply (ENNReal.lt_div_iff_mul_lt (Or.inl hb) (Or.inl hf)).mpr
  exact hm.trans_le (measure_mono fun z hz => hs ⟨hq,hv hz⟩)

private theorem upper_measurable (m : ℕ) (μ : Measure (E n)) [IsFiniteMeasure μ]
    (δ : ℝ) (x : T → E n) (hx : Continuous x) (C : T → ℝ → Set (E n))
    (hC : ∀ s, IsOpen {p : T × E n | p.2 ∈ C p.1 s}) :
    Measurable fun p => coneUpper m μ δ (x p) (C p) := by
  have basis := (Metric.nhds_basis_ball_inv_nat_succ (x := (0 : ℝ))).inf_principal (Ioi 0)
  simp only [coneUpper, nhdsWithin, basis.limsup_eq_iInf_iSup]
  apply Measurable.iInf
  intro i
  apply Measurable.iInf
  intro _
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_biSup
  intro s hs
  apply lowerSemicontinuous_biSup
  intro r hr
  have hb : 0 < ENNReal.ofReal (r*s) := ENNReal.ofReal_pos.mpr (mul_pos hr.1 hs.2)
  have ho : IsOpen {p : T × E n | p.2 ∈ Metric.ball (x p.1) r} :=
    isOpen_lt (continuous_snd.dist (hx.comp continuous_fst)) continuous_const
  exact mass_lsc μ _ (ho.inter (hC s)) _ (pow_ne_zero _ hb.ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem plane_iff (V : G n d) (v : E n) :
    v ∈ planeSubspace V ↔ V.val v = v := by
  constructor
  · rintro ⟨y, rfl⟩
    have he : V.val * V.val = V.val := V.property.1.isIdempotentElem
    exact congrArg (fun f : E n →L[ℝ] E n => f y) he
  · exact fun h => ⟨v,h⟩

private theorem second_measurable {A : Set (E n)} (hA : IsCompact A)
    (δ : ℝ) {x : T → E n} (hx : Continuous x) {V : T → G n d} (hV : Continuous V) :
    MeasurableSet {p | secondPoint A δ (x p) (V p)} := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let v : T × A → E n := fun q => q.2.val - x q.1
  have hv : Continuous v :=
    (continuous_subtype_val.comp continuous_snd).sub (hx.comp continuous_fst)
  obtain ⟨F,hF,_,hU,_⟩ := (isOpen_Ioo (a := (0 : ℝ)) (b := δ)).exists_iUnion_isClosed
  let D (i : ℕ) := {q : T × A | ‖v q‖ ∈ F i ∧ (V q.1).val (v q) = v q}
  have hc (i : ℕ) : IsClosed (D i) :=
    ((hF i).preimage hv.norm).inter (isClosed_eq
      ((continuous_subtype_val.comp (hV.comp continuous_fst)).clm_apply hv) hv)
  have he : {p | secondPoint A δ (x p) (V p)} = ⋃ i, Prod.fst '' D i := by
    ext p
    constructor
    · rintro ⟨z,hz,hne,hr,hmem⟩
      have h : ‖z - x p‖ ∈ Ioo 0 δ := by
        rw [← dist_eq_norm]
        exact ⟨dist_pos.mpr hne,hr⟩
      rw [← hU, mem_iUnion] at h
      obtain ⟨i,hi⟩ := h
      exact mem_iUnion.mpr ⟨i,(p,⟨z,hz⟩),⟨hi,(plane_iff _ _).mp hmem⟩,rfl⟩
    · intro h
      obtain ⟨i,⟨q,z⟩,⟨hi,heq⟩,rfl⟩ := mem_iUnion.mp h
      have hd : dist z.val (x q) ∈ Ioo 0 δ := by
        rw [dist_eq_norm, ← hU]
        exact mem_iUnion.mpr ⟨i,hi⟩
      exact ⟨z.val,z.property,dist_pos.mp hd.1,hd.2,(plane_iff _ _).mpr heq⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => (isClosedMap_fst_of_compactSpace _ (hc i)).measurableSet

private theorem assemble {m : ℕ} {A : Set (E n)} (hA : IsCompact A) (hf : H m A < ∞)
    {δ : ℝ} {x : T → E n} (hx : Continuous x) {V : T → G n d} (hV : Continuous V)
    {C : T → ℝ → Set (E n)} (hC : ∀ s, IsOpen {p : T × E n | p.2 ∈ C p.1 s}) :
    eventsBorel (fun p => coneUpper m ((H m).restrict A) δ (x p) (C p))
      (fun p => secondPoint A δ (x p) (V p)) := by
  let : IsFiniteMeasure ((H m).restrict A) := isFiniteMeasure_restrict.mpr hf.ne
  have hu := upper_measurable m ((H m).restrict A) δ x hx C hC
  have hb := second_measurable hA δ hx hV
  exact ⟨hu,hb,(measurableSet_eq_fun hu (measurable_const (a := 0))).union
    ((measurableSet_eq_fun hu (measurable_const (a := ∞))).union hb)⟩

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
private theorem perp_cont {V : T → G n d} (hV : Continuous V) {v : T → E n}
    (hv : Continuous v) : Continuous fun t => ‖perpProj (V t) (v t)‖ :=
  ((continuous_const (y := (1 : E n →L[ℝ] E n))).sub
    (continuous_subtype_val.comp hV) |>.clm_apply hv).norm

theorem full : fullSpec := by
  intro n m _ _ A hA hf δ _
  apply assemble hA hf continuous_fst continuous_snd
    (C := fun p => X p.1 p.2)
  intro s
  have hx : Continuous (fun p : (E n × G n (n-m)) × E n => p.1.1) :=
    continuous_fst.fst
  have hv := continuous_snd.sub hx
  exact (isOpen_ne_fun continuous_snd hx).inter
    (isOpen_lt (perp_cont continuous_fst.snd hv) (continuous_const.mul hv.norm))

theorem projected : projectedSpec := by
  intro n m _ _ A hA hf δ _
  apply assemble hA hf continuous_fst continuous_snd.fst
    (C := fun p => projectedCone p.1 p.2.1 p.2.2)
  intro s
  have hx : Continuous (fun p : (E n × G n (n-m) × G n (n-m-1)) × E n => p.1.1) :=
    continuous_fst.fst
  have hv := continuous_snd.sub hx
  exact isOpen_lt (perp_cont continuous_fst.snd.fst hv)
    (continuous_const.mul (perp_cont continuous_fst.snd.snd hv))

end A056.ConeEvents
