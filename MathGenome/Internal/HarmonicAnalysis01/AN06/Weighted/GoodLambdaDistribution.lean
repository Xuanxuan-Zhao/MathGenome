import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.DyadicStopping
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.DyadicSharpMaximal
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Muckenhoupt
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AN06.Weighted

open AN06.Geometry
open Specs.AN06.Geometry (Point)

open private dyadicBox_volume_ne_zero dyadicBox_volume_ne_top from MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.DyadicStopping

private theorem measurable_dyadicSharpMaximal_real {d : ℕ} (G : DyadicGrid d)
    (hG : IsDyadicGrid G) (g : Point d → ℝ) :
    Measurable (dyadicSharpMaximal G g) := by
  let _ := hG.countable
  apply measurable_of_Ioi
  intro s
  let osc q := dyadicAbsAverage (fun y => g y - dyadicAverage g (G.cube q)) (G.cube q)
  have hset : (dyadicSharpMaximal G g) ⁻¹' Ioi s =
      ⋃ q : {q : G.Index // s < osc q}, dyadicBox (G.cube q.1) := by
    ext x
    simp only [mem_preimage, mem_Ioi, dyadicSharpMaximal, lt_iSup_iff, mem_iUnion,
      Subtype.exists]
    constructor
    · rintro ⟨q, hx, hlt⟩
      exact ⟨q, hlt, hx⟩
    · rintro ⟨q, hlt, hx⟩
      exact ⟨q, hx, hlt⟩
  rw [hset]
  exact MeasurableSet.iUnion fun q => measurableSet_dyadicBox (G.cube q.1)

private theorem dyadicAbsAverage_le_oscillation_add {d : ℕ}
    (g : Point d → ℝ) (c : ℝ) (R : Cube d) :
    dyadicAbsAverage g R ≤ dyadicAbsAverage (fun x => g x - c) R + ‖c‖ₑ := by
  let B := dyadicBox R
  change (∫⁻ x in B, ‖g x‖ₑ) / volume B ≤
    (∫⁻ x in B, ‖g x - c‖ₑ) / volume B + ‖c‖ₑ
  have htri (x : Point d) : ‖g x‖ₑ ≤ ‖g x - c‖ₑ + ‖c‖ₑ := by
    simpa only [sub_add_cancel] using (enorm_add_le (g x - c) c)
  calc
    (∫⁻ x in B, ‖g x‖ₑ) / volume B ≤
        (∫⁻ x in B, ‖g x - c‖ₑ + ‖c‖ₑ) / volume B := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (lintegral_mono htri) _
    _ = _ := by
      rw [lintegral_add_right (fun x => ‖g x - c‖ₑ) measurable_const, lintegral_const,
        Measure.restrict_apply_univ]
      simp only [div_eq_mul_inv, add_mul, mul_assoc]
      rw [ENNReal.mul_inv_cancel (dyadicBox_volume_ne_zero R) (dyadicBox_volume_ne_top R),
        mul_one]

private theorem dyadicBox_subset_cubeSet {d : ℕ} (Q : Cube d) :
    dyadicBox Q ⊆ cubeSet Q := by
  intro x hx i
  obtain ⟨hlo, hhi⟩ := (mem_dyadicBox Q x).mp hx i
  change Q.1 i - (Q.2 : ℝ) / 2 ≤ x i at hlo
  change x i < Q.1 i - (Q.2 : ℝ) / 2 + (Q.2 : ℝ) at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem weighted_dyadic_subset_le {d : ℕ} {w : Point d → ℝ} (hw : IsWeight w)
    {C : ℝ≥0} {η : ℝ} (hη : 0 ≤ η) (Q : Cube d)
    (hsubset : ∀ E : Set (Point d), MeasurableSet E →
      E ⊆ cubeSet Q → 0 < volume E →
      weightMeasure w E / weightMeasure w (cubeSet Q) ≤
        (C : ℝ≥0∞) * (volume E / volume (cubeSet Q)) ^ η)
    {E : Set (Point d)} (hE : MeasurableSet E)
    (hEQ : E ⊆ dyadicBox Q) {γ : ℝ≥0∞} (hvolume : volume E ≤ γ * volume (dyadicBox Q)) :
    weightMeasure w E ≤ (C : ℝ≥0∞) * γ ^ η * weightMeasure w (dyadicBox Q) := by
  have hac : weightMeasure w ≪ (volume : Measure (Point d)) :=
    withDensity_absolutelyContinuous _ _
  rcases eq_or_ne (volume E) 0 with hzero | hpos
  · rw [hac hzero]
    exact zero_le
  have hcube := dyadicBox_ae_eq Q
  have hv := measure_congr hcube
  have hwQ := measure_congr (hac.ae_eq hcube)
  have hwpos : weightMeasure w (cubeSet Q) ≠ 0 := by
    have hac' : (volume : Measure (Point d)) ≪ weightMeasure w :=
      Measure.ae_le_iff_absolutelyContinuous.mp hw.ae_weightMeasure_eq.ge
    exact fun h => dyadicBox_volume_ne_zero Q (hv.trans (hac' h))
  have hwfinite : weightMeasure w (cubeSet Q) ≠ ⊤ := by
    rw [weightMeasure_apply]
    exact ((lintegral_ofReal_le_lintegral_enorm w).trans_lt
      (hw.2.1.integrableOn_isCompact (isCompact_cubeSet Q)).2).ne
  have hratio : volume E / volume (dyadicBox Q) ≤ γ :=
    (ENNReal.div_le_iff (dyadicBox_volume_ne_zero Q) (dyadicBox_volume_ne_top Q)).mpr hvolume
  have h := hsubset E hE (hEQ.trans (dyadicBox_subset_cubeSet Q)) (pos_iff_ne_zero.mpr hpos)
  rw [← hv] at h
  rw [hwQ]
  exact (ENNReal.div_le_iff hwpos hwfinite).mp
    (h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hratio hη) _))

/-- The weighted distribution inequality for the maximal and sharp maximal functions
in a fixed dyadic grid. The weight's subset estimate is needed only on that grid. -/
theorem goodLambdaDistribution {d : ℕ} (G : DyadicGrid d) (hG : IsDyadicGrid G)
    (g : Point d → ℝ) (hg : LocallyIntegrable g volume)
    (hn : 0 ≤ᵐ[(volume : Measure (Point d))] g)
    (hdecay : ∀ q : G.Index, Tendsto
      (fun n : ℕ => dyadicAverage g (G.cube (dyadicAncestor G q n))) atTop (𝓝 0))
    (w : Point d → ℝ) (hw : IsWeight w) (C : ℝ≥0) (η : ℝ) (hη : 0 ≤ η)
    (hsubset : ∀ (q : G.Index) (E : Set (Point d)), MeasurableSet E →
      E ⊆ cubeSet (G.cube q) → 0 < volume E →
      weightMeasure w E / weightMeasure w (cubeSet (G.cube q)) ≤
        (C : ℝ≥0∞) * (volume E / volume (cubeSet (G.cube q))) ^ η)
    (lam γ : ℝ≥0) (hlam : 0 < lam) (_hγ : 0 < γ) :
    weightMeasure w {x | ((2 : ℝ≥0∞) ^ d + 1) * (lam : ℝ≥0∞) <
        dyadicMaximal G g x ∧ dyadicSharpMaximal G g x ≤ (γ : ℝ≥0∞) * lam} ≤
      (C : ℝ≥0∞) * (γ : ℝ≥0∞) ^ η *
        weightMeasure w {x | (lam : ℝ≥0∞) < dyadicMaximal G g x} := by
  let B (q : G.Index) := dyadicBox (G.cube q)
  let A := {x | ((2 : ℝ≥0∞) ^ d + 1) * (lam : ℝ≥0∞) <
    dyadicMaximal G g x ∧ dyadicSharpMaximal G g x ≤ (γ : ℝ≥0∞) * lam}
  let L := {x | (lam : ℝ≥0∞) < dyadicMaximal G g x}
  let T := dyadicStoppingCubes G univ g lam
  let _ := hG.countable
  have hthreshold : (lam : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ d + 1) * (lam : ℝ≥0∞) := by
    rw [add_mul, one_mul]
    exact le_add_left le_rfl
  have hAL : A ⊆ L := fun _ hx => hthreshold.trans_lt hx.1
  have hmA : MeasurableSet A :=
    (measurableSet_lt measurable_const (measurable_dyadicMaximal G hG g)).inter
      (measurableSet_le (measurable_dyadicSharpMaximal_real G hG g) measurable_const)
  have hdecayAbs (q : G.Index) : Tendsto
      (fun n : ℕ => dyadicAbsAverage g (G.cube (dyadicAncestor G q n))) atTop (𝓝 0) := by
    simpa only [dyadicAbsAverage_of_nonneg g hg hn, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (hdecay q)
  obtain ⟨hpart, hbound⟩ := dyadicMaximal_stopping G hG g lam hlam hdecayAbs
  obtain ⟨_, hdisj, hunion, _⟩ := hpart
  have hvolume (q : T) : volume (A ∩ B q.1) ≤ (γ : ℝ≥0∞) * volume (B q.1) := by
    by_cases hempty : A ∩ B q.1 = ∅
    · simp [hempty]
    obtain ⟨x₀, hx₀, hx₀Q⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    let c := dyadicAverage g (G.cube q.1)
    let f : Point d → ℝ := fun x => g x - c
    have hc : 0 ≤ c := by
      change 0 ≤ (volume (B q.1)).toReal⁻¹ * ∫ x in B q.1, g x
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self hn))
    have hcBound : ‖c‖ₑ ≤ (2 : ℝ≥0∞) ^ d * lam := by
      rw [Real.enorm_eq_ofReal hc, ← dyadicAbsAverage_of_nonneg g hg hn (G.cube q.1)]
      exact hbound q.1 q.2
    have hoscBound : dyadicAbsAverage f (G.cube q.1) ≤ (γ : ℝ≥0∞) * lam := by
      refine le_trans ?_ hx₀.2
      unfold dyadicSharpMaximal
      apply le_iSup_of_le q.1
      exact le_iSup (fun _ : x₀ ∈ B q.1 => dyadicAbsAverage f (G.cube q.1)) hx₀Q
    have hlocal : A ∩ B q.1 ⊆
        {x | (lam : ℝ≥0∞) < dyadicMaximalOn G (dyadicDescendants G q.1) f x} := by
      intro x hx
      have hxhigh := hx.1.1
      change ((2 : ℝ≥0∞) ^ d + 1) * (lam : ℝ≥0∞) <
        ⨆ r : G.Index, ⨆ (_ : x ∈ B r), dyadicAbsAverage g (G.cube r) at hxhigh
      simp only [lt_iSup_iff] at hxhigh
      obtain ⟨r, hxR, hrhigh⟩ := hxhigh
      have hrdesc : r ∈ dyadicDescendants G q.1 := by
        by_cases hlevel : G.level r ≤ G.level q.1
        · exact ⟨_, dyadicAncestor_of_inter G hG r q.1 hlevel ⟨x, hxR, hx.2⟩⟩
        · have hlt := lt_of_not_ge hlevel
          let n := (G.level r - G.level q.1).toNat
          have heq : dyadicAncestor G q.1 n = r :=
            dyadicAncestor_of_inter G hG q.1 r hlt.le ⟨x, hx.2, hxR⟩
          have hnpos : 0 < n := by dsimp [n]; omega
          have hmax := q.2.2.2 n hnpos (mem_univ _)
          change dyadicAbsAverage g (G.cube (dyadicAncestor G q.1 n)) ≤ (lam : ℝ≥0∞) at hmax
          rw [heq] at hmax
          exact ((hthreshold.trans_lt hrhigh).not_ge hmax).elim
      apply (lt_dyadicMaximalOn_iff G _ f x _).mpr
      refine ⟨r, hrdesc, hxR, ?_⟩
      by_contra! hle
      apply hrhigh.not_ge
      calc
        dyadicAbsAverage g (G.cube r) ≤ dyadicAbsAverage f (G.cube r) + ‖c‖ₑ :=
          dyadicAbsAverage_le_oscillation_add g c _
        _ ≤ (lam : ℝ≥0∞) + (2 : ℝ≥0∞) ^ d * lam := add_le_add hle hcBound
        _ = _ := by rw [add_mul, one_mul, add_comm]
    obtain ⟨hlocalPart, _, hlocalSum⟩ :=
      dyadicMaximalOn_descendants_stopping G hG q.1 f lam hlam
    have hlocalMeasure := hlocalPart.2.2.2
    change _ = volume {x | (lam : ℝ≥0∞) <
      dyadicMaximalOn G (dyadicDescendants G q.1) f x} at hlocalMeasure
    have hoscIntegral : (∫⁻ x in B q.1, ‖f x‖ₑ) ≤
        (γ : ℝ≥0∞) * lam * volume (B q.1) :=
      (ENNReal.div_le_iff (dyadicBox_volume_ne_zero _) (dyadicBox_volume_ne_top _)).mp hoscBound
    calc
      volume (A ∩ B q.1) ≤ volume {x | (lam : ℝ≥0∞) <
          dyadicMaximalOn G (dyadicDescendants G q.1) f x} := measure_mono hlocal
      _ ≤ (lam : ℝ≥0∞)⁻¹ * ∫⁻ x in B q.1, ‖f x‖ₑ := hlocalMeasure.symm.trans_le hlocalSum
      _ ≤ (lam : ℝ≥0∞)⁻¹ * ((γ : ℝ≥0∞) * lam * volume (B q.1)) :=
        mul_le_mul_right hoscIntegral _
      _ = (γ : ℝ≥0∞) * volume (B q.1) := by
        rw [← mul_assoc, mul_comm (γ : ℝ≥0∞) (lam : ℝ≥0∞), ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.coe_pos.mpr hlam).ne' ENNReal.coe_ne_top, one_mul]
  change weightMeasure w A ≤ (C : ℝ≥0∞) * (γ : ℝ≥0∞) ^ η * weightMeasure w L
  have hcover : A ⊆ ⋃ q : T, A ∩ B q.1 := by
    intro x hx
    have hxL := hAL hx
    change (⋃ q : T, B q.1) = L at hunion
    rw [← hunion] at hxL
    obtain ⟨q, hq⟩ := mem_iUnion.mp hxL
    exact mem_iUnion.mpr ⟨q, hx, hq⟩
  calc
    weightMeasure w A ≤ ∑' q : T, weightMeasure w (A ∩ B q.1) :=
      (measure_mono hcover).trans (measure_iUnion_le _)
    _ ≤ ∑' q : T, (C : ℝ≥0∞) * (γ : ℝ≥0∞) ^ η * weightMeasure w (B q.1) :=
      ENNReal.tsum_le_tsum fun q => weighted_dyadic_subset_le hw hη (G.cube q.1)
        (hsubset q.1) (hmA.inter (measurableSet_dyadicBox _)) inter_subset_right (hvolume q)
    _ = (C : ℝ≥0∞) * (γ : ℝ≥0∞) ^ η * weightMeasure w L := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (f := fun q : T => B q.1)
        (fun i j hij => hdisj i.2 j.2 (Subtype.val_injective.ne hij))
        (fun q : T => measurableSet_dyadicBox (G.cube q.1)), hunion]

end AN06.Weighted
