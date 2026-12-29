import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GRID
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_FLAT_PROPERTIES
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FiniteGridNet

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_GRID
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace A056.Flat
open GridSweep

variable {N : ℕ} {m : ℤ} {K : Set (E N)}

private lemma enlarge (hK : IsChainBox K) {r : ℝ} (hr : 0 ≤ r) :
    ∃ L, IsChainBox L ∧ nearby r K ⊆ L := by
  obtain ⟨a,b,hab,rfl⟩ := hK
  let u : E N := WithLp.toLp 2 (fun i => a i - r)
  let w : E N := WithLp.toLp 2 (fun i => b i + r)
  refine ⟨{y | ∀ i, y i ∈ Icc (u i) (w i)}, ⟨u,w,?_,rfl⟩,?_⟩
  · intro i
    change a i - r ≤ b i + r
    linarith [hab i]
  · rintro y ⟨x,hx,hxy⟩ i
    have h := (PiLp.dist_apply_le y x i).trans hxy
    rw [Real.dist_eq, abs_le] at h
    change a i - r ≤ y i ∧ y i ≤ b i + r
    constructor <;> linarith [(hx i).1,(hx i).2]

private lemma joint_bound {μ : Measure (E N)} [IsProbabilityMeasure μ]
    (f g : E N → ℝ≥0∞) (hf : Measurable f)
    {u v R t : ℝ≥0∞} (ht : 0 < t) (ht' : t ≠ ∞)
    (hm : (∫⁻ x, f x ∂μ) ≤ u) (he : (∫⁻ x, g x ∂μ) ≤ t * v)
    (hR : u + v < R) :
    ∃ x, f x ≤ R ∧ g x < t * R := by
  have h : (∫⁻ x, t * f x + g x ∂μ) < t * R := by
    rw [lintegral_add_left (f := fun x => t * f x) (measurable_const.mul hf) g, lintegral_const_mul _ hf]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_right hm t) he) ?_
    rw [← mul_add]
    exact (ENNReal.mul_lt_mul_iff_right ht.ne' ht').mpr hR
  by_contra! hbad
  apply h.not_ge
  calc
    t * R = ∫⁻ _x, t * R ∂μ := by simp
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      by_cases hx : f x ≤ R
      · exact (hbad x hx).trans le_add_self
      · exact (mul_le_mul_right (le_of_not_ge hx) t).trans le_self_add

private lemma bounded_sublevel (gridHyp : Spec.grid) (hK : IsChainBox K)
    (b : ℝ) : TotallyBounded {A : Chain N m | A ∈ inSet K m ∧ normalMass A ≤ ENNReal.ofReal b} := by
  obtain ⟨_,_,h⟩ := gridHyp
  obtain ⟨c,d,_,hc,_,hd,hgrid⟩ := h N
  let B := ENNReal.ofReal b
  have hfin : d * B + c * B < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hd ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top⟩
  obtain ⟨R,hR,hRt⟩ := exists_between hfin
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt hε R.toReal
  obtain ⟨L,hL,hsub⟩ := enlarge hK (show 0 ≤ 2 * (N : ℝ) * δ by positivity)
  have finite := FiniteGridNet.finite (m := m) hL hδ (ENNReal.toReal_nonneg (a := R))
  refine ⟨_,finite.image embed,?_⟩
  obtain ⟨hμ,F,H,G,_,hG⟩ := hgrid hδ
  let _ : IsProbabilityMeasure (gridLaw N δ) := hμ
  obtain ⟨_,_,_,_,_,_,hQ⟩ := hG m
  rintro A ⟨hAK,hA⟩
  obtain ⟨Q,hmeas,hs,_,hm,he⟩ := hQ K hK A hAK
  have hm' : (∫⁻ x, polyhedralMass (Q x) ∂gridLaw N δ) ≤ d * B :=
    hm.trans (mul_le_mul_right (le_self_add.trans hA : mass A ≤ B) d)
  have he' : (∫⁻ x, norm (A - embed (Q x)) ∂gridLaw N δ) ≤ ENNReal.ofReal δ * (c * B) := by
    refine he.trans ((mul_le_mul_right hA _).trans ?_)
    rw [mul_comm c, mul_assoc]
  have meas : Measurable (fun x => polyhedralMass (Q x)) :=
    fun s _ => hmeas (polyhedralMass ⁻¹' s)
  obtain ⟨x,hx,herr⟩ := joint_bound _ _ meas (ENNReal.ofReal_pos.mpr hδ)
    ENNReal.ofReal_ne_top hm' he' hR
  apply mem_iUnion₂.mpr
  refine ⟨embed (Q x), ⟨Q x, ⟨(hs x).1,(hs x).2.trans hsub,?_⟩,rfl⟩,?_⟩
  · rwa [ENNReal.ofReal_toReal hRt.ne]
  · rw [Metric.mem_ball, dist_eq_norm]
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    refine herr.trans_le ?_
    rw [← ENNReal.ofReal_toReal hRt.ne, ← ENNReal.ofReal_mul hδ.le, mul_comm δ]
    exact ENNReal.ofReal_le_ofReal hsmall.le

theorem compactness_conditional (gridHyp : Spec.grid) : Spec.compactness := by
  refine ⟨metricLaws,boundaryClosed,fun N => ⟨toCurrent N, fun m => ⟨toCurrent_embed,?_,?_⟩⟩⟩
  · intro K hK b
    by_cases hb : 0 ≤ b
    · simp only [hb,true_and]
      have hclosed : IsClosed (inSet K m : Set (Chain N m)) := isClosed_closure
      have hl : LowerSemicontinuous (normalMass (N := N) (m := m)) :=
        mass_lsc.add (mass_lsc.comp boundary_lipschitz.continuous)
      exact isCompact_iff_totallyBounded_isComplete.mpr
        ⟨bounded_sublevel gridHyp hK b,
         (hclosed.inter (hl.isClosed_preimage (ENNReal.ofReal b))).isComplete⟩
    · simp [hb]
  · intro A B hA
    exact ⟨(boundary_lipschitz.continuous.tendsto B).comp hA,
      fun α => ((pairing_continuous α).tendsto B).comp hA⟩

end A056.Flat

theorem _root_.«A056».«Flat».«compactness» : _root_.«A056».«Flat».«Spec».«compactness» :=
  @_root_.«A056».«Flat».«compactness_conditional» (@_root_.«A056».«Flat».«grid»)
