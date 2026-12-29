import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableCycleWeight
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_PROJECTION_NULL
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_FIVE_BALLS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_RECTIFIABLE_STRUCTURE

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace A056.RectifiableCycleWeight

theorem fineBound : RectifiableCycleWeightSpec.fineBound := by
  intro N m _ μ _ b hb
  let a := ENNReal.ofReal (b / 2)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (half_pos hb)
  have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
  let K : ℝ≥0∞ := 10 ^ m * (μ univ / a)
  refine ⟨c m * K, ?_, fun S hs => ?_⟩
  · rw [c_natCast]
    unfold K
    have := ω_lt_top m
    finiteness
  suffices h : H m S ≤ c m * K by
    refine ⟨h, fun δ hδ => le_trans ?_ h⟩
    rw [H_eq_iSup_HContent]
    exact le_iSup₂_of_le δ hδ le_rfl
  rw [H, Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul_right
  simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric,
    OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  refine iSup_le fun δ => iSup_le fun hδ => ?_
  obtain ⟨e, -, he, hed⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have ep := ENNReal.ofReal_pos.mp he
  have fine (x : E N) (hx : x ∈ S) : ∃ r : ℝ, 0 < r ∧ r < e / 10 ∧
      a * ENNReal.ofReal r ^ m ≤ μ (ball x r) := by
    have h := (show a < ENNReal.ofReal b from
      (ENNReal.ofReal_lt_ofReal_iff hb).mpr (half_lt_self hb)).trans_le (hs x hx)
    rw [(nhdsGT_basis (0 : ℝ)).limsup_eq_iInf_iSup] at h
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp (h.trans_le (iInf₂_le (e / 10) (by positivity)))
    obtain ⟨⟨hr0,hre⟩, hrat⟩ := lt_iSup_iff.mp hr
    exact ⟨r, hr0, hre, (ENNReal.le_div_iff_mul_le
      (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr0).ne')) (.inl (by finiteness))).mp hrat.le⟩
  choose! r hr using fine
  obtain ⟨t,ht,hc,hd,hcov⟩ := fiveBalls S id r (e / 10)
    (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1.le)
  let B := fun x => ball x (5 * r x)
  have cov : S ⊆ ⋃ x ∈ t, B x := fun x hx =>
    hcov (mem_iUnion₂.mpr ⟨x,hx,mem_ball_self (hr x hx).1⟩)
  let P : OuterMeasure (E N) := OuterMeasure.mkMetric'.pre
    (fun A => ediam A ^ (m : ℝ)) δ
  have cost (x : t) : P (B x) ≤ 10 ^ m * ENNReal.ofReal (r x) ^ m := by
    obtain ⟨hp,hl,_⟩ := hr x (ht x.property)
    have d : ediam (B x) ≤ ENNReal.ofReal (10 * r x) := by
      apply ediam_le_of_forall_dist_le
      intro y hy z hz
      exact (dist_triangle_right y z x.val).trans (by
        linarith [mem_ball.mp hy, mem_ball.mp hz])
    have dd := d.trans ((ENNReal.ofReal_le_ofReal (show 10 * r x ≤ e by linarith)).trans hed.le)
    refine (OuterMeasure.mkMetric'.pre_le (m := fun A : Set (E N) => ediam A ^ (m : ℝ)) dd).trans ?_
    change ediam (B x) ^ (m : ℝ) ≤ _
    rw [ENNReal.rpow_natCast]
    convert pow_le_pow_left₀ bot_le d m using 1
    rw [ENNReal.ofReal_mul (by norm_num), mul_pow]
    norm_num
  have sum : (∑' x : t, ENNReal.ofReal (r x) ^ m) ≤ μ univ / a := by
    apply (ENNReal.le_div_iff_mul_le (.inl ha.ne') (.inl hat)).mpr
    rw [mul_comm, ← ENNReal.tsum_mul_left]
    apply le_trans _ (measure_mono (subset_univ (⋃ x ∈ t, ball (id x) (r x))))
    rw [measure_biUnion hc hd (fun _ _ => measurableSet_ball)]
    exact ENNReal.tsum_le_tsum fun x => (hr x (ht x.property)).2.2
  change P S ≤ _
  refine (measure_mono cov).trans ((measure_biUnion_le P hc B).trans ?_)
  exact (ENNReal.tsum_le_tsum cost).trans (by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right sum _)

variable {N m : ℕ} {μ : Measure (E N)}

private lemma rect_subset {D R : Set (E N)} (sub : D ⊆ R)
    (h : CountablyRectifiable m R) : CountablyRectifiable m D := by
  obtain ⟨A,f,hf,hz⟩ := h
  exact ⟨A,f,hf,measure_mono_null (sdiff_subset_sdiff_left sub) hz⟩

private lemma carrier (hm : 1 ≤ m) (hn : m ≤ N) (ac : μ ≪ H m)
    (pure : ∀ U : Set (E N), MeasurableSet U → PurelyUnrectifiable m U →
      SigmaFinite ((H m).restrict U) → μ U = 0)
    {S : Set (E N)} (hs : MeasurableSet S) (hf : H m S < ∞) (full : ∀ᵐ x ∂μ, x ∈ S) :
    ∃ D : Set (E N), MeasurableSet D ∧ CountablyRectifiable m D ∧
      H m D < ∞ ∧ ∀ᵐ x ∂μ, x ∈ D := by
  obtain ⟨R,U,hR,hU,_,eq,hr,hu⟩ :=
    RectifiableStructure.decomposition hm hn hs.nullMeasurableSet hf
  obtain ⟨D,sub,hd,he⟩ := hR.exists_measurable_subset_ae_eq
  obtain ⟨V,vs,hv,ve⟩ := hU.exists_measurable_subset_ae_eq
  rw [← eq] at hf full
  have vf := (measure_mono (vs.trans (subset_union_right (s := R)))).trans_lt hf
  have : IsFiniteMeasure ((H m).restrict V) := isFiniteMeasure_restrict.mpr vf.ne
  have vz := pure V hv (fun B hB =>
    measure_mono_null (inter_subset_inter vs (Subset.refl B)) (hu B hB)) inferInstance
  refine ⟨D, hd, rect_subset sub hr,
    (measure_mono (sub.trans subset_union_left)).trans_lt hf, ?_⟩
  filter_upwards [full, ac.ae_le he, ac.ae_le ve, measure_eq_zero_iff_ae_notMem.mp vz]
    with x hx hdx hvx hout
  rcases hx with hx | hx
  · exact (show x ∈ D ↔ x ∈ R from Iff.of_eq hdx).mpr hx
  · exact (hout ((show x ∈ V ↔ x ∈ U from Iff.of_eq hvx).mpr hx)).elim

private lemma density [IsFiniteMeasure μ] (ac : μ ≪ H m)
    {D : Set (E N)} (hd : MeasurableSet D) (hr : CountablyRectifiable m D)
    (hf : H m D < ∞) (full : ∀ᵐ x ∂μ, x ∈ D) :
    ∃ (M : Set (E N)) (h : E N → ℝ≥0∞), MeasurableSet M ∧ CountablyRectifiable m M ∧
      H m M < ∞ ∧ SigmaFinite ((H m).restrict M) ∧ Measurable h ∧
      (∀ᵐ x ∂(H m).restrict M, 0 < h x ∧ h x < ∞) ∧
      μ = ((H m).restrict M).withDensity h := by
  let ν := (H m).restrict D
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hf.ne
  have dec : μ.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have abs : μ ≪ ν := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hz
    unfold ν at hz
    rw [Measure.restrict_apply hA] at hz
    have h := congrArg (fun ρ : Measure (E N) => ρ A)
      (Measure.restrict_eq_self_of_ae_mem full)
    exact h.symm.trans ((Measure.restrict_apply hA).trans (ac hz))
  let f := μ.rnDeriv ν
  let M := {x ∈ D | 0 < f x}
  have hm : MeasurableSet M := hd.inter (measurableSet_lt measurable_const
    (Measure.measurable_rnDeriv μ ν))
  have sub : M ⊆ D := inter_subset_left
  have mf := (measure_mono sub).trans_lt hf
  have : IsFiniteMeasure ((H m).restrict M) := isFiniteMeasure_restrict.mpr mf.ne
  have eq : ν.restrict M = (H m).restrict M := by
    rw [show ν = (H m).restrict D from rfl, Measure.restrict_restrict hm,
      inter_eq_self_of_subset_left sub]
  refine ⟨M,f,hm,rect_subset sub hr,mf,inferInstance,Measure.measurable_rnDeriv μ ν,?_,?_⟩
  · rw [← eq]
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae (Measure.rnDeriv_lt_top μ ν)]
      with x hx ht using ⟨hx.2,ht⟩
  · have mem : ∀ᵐ x ∂μ, x ∈ M := full.and (Measure.rnDeriv_pos abs)
    rw [← eq, ← restrict_withDensity hm, show ν.withDensity f = μ from
      Measure.withDensity_rnDeriv_eq μ ν abs, Measure.restrict_eq_self_of_ae_mem mem]

theorem weight : RectifiableCycleWeightSpec.weight := by
  intro N m hm T ht hl b hb μ hlim
  have map (A : Set (E N)) : μ A = currentMeasure T hl (Subtype.val ⁻¹' A) :=
    (MeasurableEmbedding.subtype_coe (show MeasurableSet
      ((⊤ : TopologicalSpace.Opens (E N)) : Set (E N)) from MeasurableSet.univ)).map_apply _ _
  have : IsFiniteMeasure μ := by
    constructor
    rw [map]
    have h := ht.2.1
    rw [currentMass, (CurrentMeasure.representation T hl).2.2] at h
    exact h
  obtain ⟨_,hz,hp⟩ := ProjectionNull.mass_null hm T ht
  have ac : μ ≪ H m := fun {A} h => (map A).trans (hz A h)
  by_cases hn : m ≤ N
  · obtain ⟨C,hC,bd⟩ := fineBound hm μ b hb
    let S := {x | ENNReal.ofReal b ≤ limsup
      (fun r : ℝ => μ (ball x r) / ENNReal.ofReal r ^ m) (𝓝[>] 0)}
    obtain ⟨B,sub,hB,eq⟩ := H_borel_hull (Nat.cast_nonneg m) S
    have hf : H m B < ∞ := eq.trans_lt ((bd S (fun _ h => h)).1.trans_lt hC)
    obtain ⟨D,hd,hr,hf,full⟩ := carrier hm hn ac
      (fun U hu pu sf => (map U).trans (hp U hu pu sf)) hB hf (hlim.mono fun _ hx => sub hx)
    exact density ac hd hr hf full
  · have hz' : μ univ = 0 := by
      rw [map]
      apply ProjectionNull.null_of_rotation hm ht hl univ 1
      intro s
      exact (hn (by simpa [s.property] using s.val.card_le_univ)).elim
    apply density ac (D := ∅) MeasurableSet.empty
    · exact ⟨fun _ => ∅, fun _ => 0, fun _ => ⟨0, by intro x hx; simp at hx⟩, by simp⟩
    · simp
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz'] with x hx using (hx (mem_univ x)).elim

end A056.RectifiableCycleWeight
