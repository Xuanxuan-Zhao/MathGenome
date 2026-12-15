import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSmoothCutoffs
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Regular

open scoped BigOperators ContDiff ENNReal Topology Polynomial
open MeasureTheory Set Filter Function
open Specs.OrdinaryV89.ApBoxOuter

namespace OrdinaryV89.ApSmoothCutoffs

noncomputable abbrev flatExp := Specs.OrdinaryV89.ApSmoothCutoffs.flatExp
noncomputable abbrev transition := Specs.OrdinaryV89.ApSmoothCutoffs.transition
noncomputable abbrev boxCutoff := @Specs.OrdinaryV89.ApSmoothCutoffs.boxCutoff

private theorem flatExp_eq : flatExp = expNegInvGlue := by
  ext t
  by_cases h : 0 < t
  · simp [flatExp, Specs.OrdinaryV89.ApSmoothCutoffs.flatExp, expNegInvGlue,
      h, h.not_ge, neg_div, one_div]
  · simp [flatExp, Specs.OrdinaryV89.ApSmoothCutoffs.flatExp, expNegInvGlue, h, le_of_not_gt h]

private theorem transition_eq : transition = Real.smoothTransition := by
  unfold transition Specs.OrdinaryV89.ApSmoothCutoffs.transition Real.smoothTransition
  rw [show Specs.OrdinaryV89.ApSmoothCutoffs.flatExp = _ from flatExp_eq]

theorem flatExp_smooth_and_flat : Specs.OrdinaryV89.ApSmoothCutoffs.FlatExpSmoothAndFlat := by
  change ContDiff ℝ ∞ flatExp ∧ ∀ n : ℕ, iteratedDeriv n flatExp 0 = 0
  rw [flatExp_eq]
  refine ⟨expNegInvGlue.contDiff, fun n => ?_⟩
  suffices h : ∀ (p : ℝ[X]) (n : ℕ), ∃ q : ℝ[X],
      iteratedDeriv n (fun x : ℝ => p.eval x⁻¹ * expNegInvGlue x) =
        fun x => q.eval x⁻¹ * expNegInvGlue x by
    obtain ⟨q, hq⟩ := h 1 n
    simpa using congrFun hq 0
  intro p n
  induction n with
  | zero => exact ⟨p, iteratedDeriv_zero⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨Polynomial.X ^ 2 * (q - Polynomial.derivative q), ?_⟩
    rw [iteratedDeriv_succ, hq]
    exact funext fun x => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul q x).deriv

theorem transition_properties : Specs.OrdinaryV89.ApSmoothCutoffs.TransitionProperties := by
  unfold Specs.OrdinaryV89.ApSmoothCutoffs.TransitionProperties
  rw [show Specs.OrdinaryV89.ApSmoothCutoffs.transition = _ from transition_eq]
  exact ⟨Real.smoothTransition.contDiff,
    fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩,
    fun _ => Real.smoothTransition.zero_of_nonpos, fun _ => Real.smoothTransition.one_of_one_le⟩

private def expandedBox {d : ℕ} (B : Box d) (δ : ℝ) : Set (Coordinates d) :=
  Icc (fun i => B.1 i - δ) (fun i => B.2 i + δ)

private theorem box_subset_expanded {d : ℕ} (B : Box d) {δ : ℝ} (hδ : 0 ≤ δ) :
    boxSet B ⊆ expandedBox B δ := by
  intro x hx
  have hx' := Set.mem_pi.mp hx
  exact ⟨fun i => by linarith [(hx' i (mem_univ i)).1],
    fun i => by linarith [(hx' i (mem_univ i)).2]⟩

private theorem boxCutoff_eq_prod {d : ℕ} (B : Box d) (δ : ℝ) (x : Coordinates d) :
    boxCutoff B δ x =
      ∏ i, Real.smoothTransition (1 + (x i - B.1 i) / δ) *
        Real.smoothTransition (1 + (B.2 i - x i) / δ) := by
  simp only [boxCutoff, Specs.OrdinaryV89.ApSmoothCutoffs.boxCutoff, ← transition_eq]

private theorem boxCutoff_support {d : ℕ} (B : Box d) {δ : ℝ} (hδ : 0 < δ) :
    support (boxCutoff B δ) ⊆ expandedBox B δ := by
  intro x hx
  by_contra h
  rw [mem_support, boxCutoff_eq_prod] at hx
  apply hx
  change ¬ ((∀ i, B.1 i - δ ≤ x i) ∧ (∀ i, x i ≤ B.2 i + δ)) at h
  push Not at h
  by_cases hleft : ∀ i, B.1 i - δ ≤ x i
  · obtain ⟨i, hi⟩ := h hleft
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Real.smoothTransition.zero_of_nonpos (show 1 + (B.2 i - x i) / δ ≤ 0 by
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hδ]
      linarith), mul_zero]
  · push Not at hleft
    obtain ⟨i, hi⟩ := hleft
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Real.smoothTransition.zero_of_nonpos (show 1 + (x i - B.1 i) / δ ≤ 0 by
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hδ]
      linarith), zero_mul]

theorem boxCutoff_properties : Specs.OrdinaryV89.ApSmoothCutoffs.BoxCutoffProperties := by
  intro d B δ hδ
  change ContDiff ℝ ∞ (boxCutoff B δ) ∧ HasCompactSupport (boxCutoff B δ) ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [show boxCutoff B δ = _ from funext (boxCutoff_eq_prod B δ)]
    fun_prop
  · exact HasCompactSupport.intro isCompact_Icc fun x hx =>
      notMem_support.mp (fun h => hx (boxCutoff_support B hδ h))
  · intro x
    rw [show Specs.OrdinaryV89.ApSmoothCutoffs.boxCutoff B δ x = _ from boxCutoff_eq_prod B δ x]
    constructor
    · exact Finset.prod_nonneg fun i _ =>
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    · apply Finset.prod_le_one₀
      · intro i _
        exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      · intro i _
        exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _)).trans (by simpa using Real.smoothTransition.le_one _)
  · intro x hx
    rw [show Specs.OrdinaryV89.ApSmoothCutoffs.boxCutoff B δ x = _ from boxCutoff_eq_prod B δ x]
    apply Finset.prod_eq_one
    intro i _
    have hi := Set.mem_pi.mp hx i (mem_univ i)
    rw [Real.smoothTransition.one_of_one_le (by
      have := div_nonneg (sub_nonneg.mpr hi.1) hδ.le
      linarith), Real.smoothTransition.one_of_one_le (by
      have := div_nonneg (sub_nonneg.mpr hi.2.le) hδ.le
      linarith), mul_one]

private theorem measurableSet_box {d : ℕ} (B : Box d) : MeasurableSet (boxSet B) :=
  MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)

private theorem stronglyMeasurable_completion {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] {μ : Measure α} {f : α → E} (hf : StronglyMeasurable f) :
    @StronglyMeasurable (NullMeasurableSpace α μ) E _ _ f :=
  hf.mono fun _ hs => hs.nullMeasurableSet

private theorem expandedBox_tendsto {d : ℕ} (B : Box d) :
    Tendsto (fun δ => completedVolume d (expandedBox B δ \ boxSet B)) (𝓝[>] 0) (𝓝 0) := by
  have hvol (δ : ℝ) : completedVolume d (expandedBox B δ) =
      ∏ i, ENNReal.ofReal ((B.2 i + δ) - (B.1 i - δ)) := Real.volume_Icc_pi
  have hbox : completedVolume d (boxSet B) =
      ∏ i, ENNReal.ofReal (B.2 i - B.1 i) := Real.volume_pi_Ico
  have hcont : ContinuousAt (fun δ : ℝ => completedVolume d (expandedBox B δ)) 0 := by
    simp only [hvol]
    apply ENNReal.tendsto_finsetProd_of_ne_top
    · intro i _
      exact (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt
    · intro i _
      exact ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun δ : ℝ => completedVolume d (expandedBox B δ) -
      completedVolume d (boxSet B)) (𝓝[>] 0) (𝓝 0) := by
    have hzero : completedVolume d (expandedBox B 0) = completedVolume d (boxSet B) := by
      simp [hvol, hbox]
    have hc : ContinuousAt (fun δ : ℝ => completedVolume d (expandedBox B δ) -
        completedVolume d (boxSet B)) 0 := (ENNReal.continuous_sub_right _).continuousAt.comp hcont
    simpa only [hzero, tsub_self] using
      hc.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (measure_sdiff (box_subset_expanded B hδ.le)
    (measurableSet_box B).nullMeasurableSet (by change completedVolume d (boxSet B) ≠ ⊤; rw [hbox]; exact ENNReal.prod_ne_top fun _ _ =>
      ENNReal.ofReal_ne_top)).symm

private theorem boxCutoff_error_le {d : ℕ} (B : Box d) {δ : ℝ} (hδ : 0 < δ)
    (x : Coordinates d) :
    ‖boxCutoff B δ x - (boxSet B).indicator (fun _ => (1 : ℝ)) x‖ ≤
      ‖(expandedBox B δ \ boxSet B).indicator (fun _ => (1 : ℝ)) x‖ := by
  obtain ⟨_, _, hbounded, heq⟩ := boxCutoff_properties (d := d) B hδ
  by_cases hx : x ∈ boxSet B
  · have hval : boxCutoff B δ x = 1 := heq hx
    rw [hval, indicator_of_mem hx, sub_self, norm_zero]
    exact norm_nonneg _
  by_cases hX : x ∈ expandedBox B δ
  · rw [indicator_of_notMem hx, sub_zero, indicator_of_mem (show x ∈ expandedBox B δ \ boxSet B
      from ⟨hX, hx⟩), norm_one, Real.norm_eq_abs, abs_of_nonneg (hbounded x).1]
    exact (hbounded x).2
  · have hz : boxCutoff B δ x = 0 := notMem_support.mp (fun h => hX (boxCutoff_support B hδ h))
    rw [hz, indicator_of_notMem hx, sub_zero, norm_zero]
    exact norm_nonneg _

theorem boxCutoff_approximation : Specs.OrdinaryV89.ApSmoothCutoffs.BoxCutoffApproximation := by
  intro d B p hp hp_top ε hε
  obtain ⟨ε', hε', hlt⟩ := exists_between hε
  obtain ⟨η, hη, hsmall⟩ := exists_eLpNorm_indicator_le
    (μ := completedVolume d) hp_top (1 : ℝ) hε'.ne'
  have hη' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.mpr hη
  have hev := (ENNReal.tendsto_nhds_zero.mp (expandedBox_tendsto B)) _ hη'
  obtain ⟨δ, hμ, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, lt_of_le_of_lt ?_ hlt⟩
  · let A := expandedBox B δ \ boxSet B
    have hA : @MeasurableSet (NullMeasurableSpace (Coordinates d) (borelVolume d)) _ A :=
      ((isClosed_Icc.measurableSet : MeasurableSet (expandedBox B δ)).diff
        (measurableSet_box B)).nullMeasurableSet
    obtain ⟨hsmooth, _, hbounded, heq⟩ := boxCutoff_properties (d := d) B hδ
    let m := NullMeasurableSpace.instMeasurableSpace (μ := borelVolume d)
    have hm : AEStronglyMeasurable[m]
        (boxCutoff B δ - (boxSet B).indicator (fun _ => (1 : ℝ))) (completedVolume d) :=
      (stronglyMeasurable_completion
        (hsmooth.continuous.stronglyMeasurable.sub
          (stronglyMeasurable_const.indicator (measurableSet_box B)))).aestronglyMeasurable
    exact (eLpNorm_mono (μ := completedVolume d) (p := p) hm
      (g := A.indicator (fun _ => (1 : ℝ))) (boxCutoff_error_le B hδ)).trans
      (hsmall A hμ hA.nullMeasurableSet)

private theorem eLpNorm_indicator_sub_of_subset {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (ν : Measure α) (p : ℝ≥0∞) {K S : Set α} (hKS : K ⊆ S)
    (c : F) :
    eLpNorm (K.indicator (fun _ => c) - S.indicator (fun _ => c)) p ν =
      eLpNorm ((S \ K).indicator (fun _ => c)) p ν := by
  rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hKS]

theorem smooth_dense_on_open : Specs.OrdinaryV89.ApSmoothCutoffs.SmoothDenseOnOpen := by
  intro d F _ _ U hU p _ hp f hf ε hε
  let μ := borelVolume d
  let : μ.Regular := inferInstanceAs (volume : Measure (Coordinates d)).Regular
  let ν : Measure (NullMeasurableSpace (Coordinates d) μ) := μ.completion.restrict U
  have hUm : @MeasurableSet (NullMeasurableSpace (Coordinates d) μ) _ U :=
    hU.measurableSet.nullMeasurableSet
  obtain ⟨ε', hε', hlt⟩ := exists_between hε
  suffices h : ∃ g : Coordinates d → F, eLpNorm (f - g) p ν ≤ ε' ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U by
    obtain ⟨g, hg, hs, hk, hsub⟩ := h
    exact ⟨g, hs, hk, hsub, hg.trans_lt hlt⟩
  refine MemLp.induction_dense
    (α := NullMeasurableSpace (Coordinates d) μ) (μ := ν) hp
    (fun (g : Coordinates d → F) => ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U)
    ?_ ?_ hf hε'.ne'
  · intro c T hT hTfin tolerance htolerance
    let T₀ : Set (Coordinates d) := T
    let R := toMeasurable μ T₀
    let S := R ∩ U
    have hRm : MeasurableSet R := measurableSet_toMeasurable _ _
    have hSm : MeasurableSet S := hRm.inter hU.measurableSet
    have hRT : R =ᵐ[μ] T₀ :=
      NullMeasurableSet.toMeasurable_ae_eq (show NullMeasurableSet T₀ μ from hT)
    have hSfin : μ S ≠ ⊤ := by
      apply ne_of_lt
      calc
        μ S = μ (T₀ ∩ U) := measure_congr (hRT.inter Filter.EventuallyEq.rfl)
        _ = ν T := (Measure.restrict_apply (μ := completedVolume d) (s := U) hT).symm
        _ < ⊤ := hTfin
    have hST : S =ᵐ[ν] T := by
      apply (ae_restrict_iff' hUm).2
      filter_upwards [show R =ᵐ[completedVolume d] T from hRT] with x hx hxU
      change (x ∈ R) = (x ∈ T) at hx
      change ((x ∈ R) ∧ x ∈ U) = (x ∈ T)
      exact (propext ⟨And.left, fun hr => ⟨hr, hxU⟩⟩).trans hx
    have hind : S.indicator (fun _ => c) =ᵐ[ν] T.indicator (fun _ => c) :=
      indicator_ae_eq_of_ae_eq_set hST
    obtain ⟨τ, hτ, hadd⟩ := exists_Lp_half (μ := ν) (ε := F) p htolerance
    obtain ⟨η, hη, hsmall⟩ := exists_eLpNorm_indicator_le (μ := ν) hp c hτ.ne'
    have hη' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.mpr hη
    obtain ⟨K, hKS, hK, hKclosed, hSK⟩ :=
      hSm.exists_isCompact_isClosed_sdiff_lt hSfin hη'.ne'
    obtain ⟨O, hKO, hO, _, hOK⟩ :=
      hKclosed.measurableSet.exists_isOpen_sdiff_lt (μ := μ) hK.measure_lt_top.ne hη'.ne'
    obtain ⟨L, hL, hKL, hLU⟩ :=
      exists_compact_between hK hU (hKS.trans inter_subset_right)
    let V := O ∩ interior L
    have hV : IsOpen V := hO.inter isOpen_interior
    have hKV : K ⊆ V := subset_inter hKO hKL
    obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hKclosed hKV
    let g := fun x => χ x • c
    have hg : ContDiff ℝ ∞ g := hχ.smul contDiff_const
    have hgL : support g ⊆ L := by
      intro x hx
      have hxχ : x ∈ support χ := by
        contrapose hx
        simp [g, notMem_support.mp hx]
      rw [hχsupp] at hxχ
      exact interior_subset hxχ.2
    have hgK : tsupport g ⊆ L := closure_minimal hgL hL.isClosed
    have hνle (A : Set (Coordinates d)) : ν A ≤ μ A :=
      Measure.restrict_le_self (μ := completedVolume d) (s := U) A
    have hKν : @MeasurableSet (NullMeasurableSpace (Coordinates d) μ) _ K :=
      hKclosed.measurableSet.nullMeasurableSet
    have hI1 : eLpNorm (K.indicator (fun _ => c) - S.indicator (fun _ => c)) p ν ≤ τ := by
      exact (eLpNorm_indicator_sub_of_subset ν p hKS c).le.trans
        (hsmall _ ((hνle _).trans hSK.le)
          (hSm.diff hKclosed.measurableSet).nullMeasurableSet.nullMeasurableSet)
    let m := NullMeasurableSpace.instMeasurableSpace (μ := μ)
    have hgm : AEStronglyMeasurable[m] g ν :=
      (stronglyMeasurable_completion hg.continuous.stronglyMeasurable).aestronglyMeasurable
    have hI2 : eLpNorm (g - K.indicator (fun _ => c)) p ν ≤ τ := by
      refine (eLpNorm_mono (hgm.sub (aestronglyMeasurable_const.indicator hKν))
        (g := (V \ K).indicator (fun _ => c)) ?_).trans
        (hsmall _ ((hνle _).trans ((measure_mono (sdiff_subset_sdiff inter_subset_left
          Subset.rfl)).trans hOK.le))
          (hV.measurableSet.diff hKclosed.measurableSet).nullMeasurableSet.nullMeasurableSet)
      intro x
      change ‖g x - K.indicator (fun _ => c) x‖ ≤ ‖(V \ K).indicator (fun _ => c) x‖
      by_cases hxK : x ∈ K
      · simp [g, hxK, (hχone x).mp hxK]
      by_cases hxV : x ∈ V
      · have hb := hχrange (mem_range_self x)
        simpa [g, hxK, hxV, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1] using
          (mul_le_of_le_one_left (norm_nonneg c) hb.2)
      · have hz : χ x = 0 := notMem_support.mp (hχsupp.symm ▸ hxV)
        simp [g, hxK, hxV, hz]
    refine ⟨g, ?_, hg, hL.of_isClosed_subset isClosed_closure hgK, hgK.trans hLU⟩
    let g' : NullMeasurableSpace (Coordinates d) μ → F := g
    let k' : NullMeasurableSpace (Coordinates d) μ → F := K.indicator (fun _ => c)
    let s' : NullMeasurableSpace (Coordinates d) μ → F := S.indicator (fun _ => c)
    have hsum : (g' - k') + (k' - s') = g' - s' := sub_add_sub_cancel _ _ _
    have hb := hadd (g' - k') (k' - s') hI2 hI1
    rw [hsum] at hb
    exact (eLpNorm_congr_ae (p := p) ((Filter.EventuallyEq.rfl (f := g')).sub hind.symm)).le.trans
      hb.le
  · have hadd (g₁ g₂ : Coordinates d → F)
        (h₁ : ContDiff ℝ ∞ g₁ ∧ HasCompactSupport g₁ ∧ tsupport g₁ ⊆ U)
        (h₂ : ContDiff ℝ ∞ g₂ ∧ HasCompactSupport g₂ ∧ tsupport g₂ ⊆ U) :
        ContDiff ℝ ∞ (g₁ + g₂) ∧ HasCompactSupport (g₁ + g₂) ∧
          tsupport (g₁ + g₂) ⊆ U :=
      ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1,
        (tsupport_add g₁ g₂).trans (union_subset h₁.2.2 h₂.2.2)⟩
    exact hadd

end OrdinaryV89.ApSmoothCutoffs
