import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.FiniteSliceDensity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_02

open MeasureTheory Set
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.D02_07

variable {X : Type u} [MeasurableSpace X] {μ ν : Measure X}

theorem integral_eq_sliceSup (hμ : D11.Ch20.PairingNormEndpoint.semifinite μ)
    {g : X → ℝ} (hg : Measurable g)
    (hs : ∀ E : Set X, MeasurableSet E → μ E < ∞ →
      ν E = ∫⁻ x in E, ENNReal.ofReal (g x) ∂μ)
    (A : Set X) (hA : MeasurableSet A) :
    (∫⁻ x in A, ENNReal.ofReal (g x) ∂μ) =
      ⨆ (E : Set X) (_ : E ⊆ A) (_ : MeasurableSet E) (_ : μ E < ∞), ν E := by
  let f := fun x => ENNReal.ofReal (g x)
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let B := fun n => A ∩ {x | t n < g x}
  have hm (n) : MeasurableSet (B n) := hA.inter (measurableSet_lt measurable_const hg)
  have hsub (n) : B n ⊆ A := inter_subset_left
  have hmono : Monotone B := by
    intro i j hij x hx
    exact ⟨hx.1, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)) hx.2⟩
  apply le_antisymm
  · by_cases hf : ∀ n, μ (B n) < ∞
    · have he : A.indicator f = (⋃ n, B n).indicator f := by
        funext x
        by_cases hx : x ∈ ⋃ n, B n
        · rw [indicator_of_mem hx, indicator_of_mem (iUnion_subset hsub hx)]
        rw [indicator_of_notMem hx]
        by_cases ha : x ∈ A
        · rw [indicator_of_mem ha]
          apply ENNReal.ofReal_eq_zero.mpr
          by_contra! hp
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
          exact hx (mem_iUnion.mpr ⟨n, ha, hn⟩)
        exact indicator_of_notMem ha _
      rw [← lintegral_indicator hA f, he, lintegral_indicator (MeasurableSet.iUnion hm),
        setLIntegral_iUnion_of_directed f hmono.directed_le]
      refine iSup_le fun n => le_iSup_of_le (B n) (le_iSup_of_le (hsub n)
        (le_iSup_of_le (hm n) (le_iSup_of_le (hf n) ?_)))
      exact (hs _ (hm n) (hf n)).ge
    · push Not at hf
      obtain ⟨n, hn⟩ := hf
      have hp : ENNReal.ofReal (t n) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by unfold t; positivity)).ne'
      refine le_top.trans ?_
      calc
        ∞ = ENNReal.ofReal (t n) * μ (B n) := by
          rw [top_unique hn, ENNReal.mul_top hp]
        _ ≤ _ := by
          rw [hμ _ (hm n)]
          simp only [ENNReal.mul_iSup]
          refine iSup_le fun E => iSup_le fun hE => iSup_le fun mE => iSup_le fun fE =>
            le_iSup_of_le E (le_iSup_of_le (hE.trans (hsub n))
              (le_iSup_of_le mE (le_iSup_of_le fE ?_)))
          rw [hs E mE fE, ← setLIntegral_const]
          exact setLIntegral_mono' mE fun x hx => ENNReal.ofReal_le_ofReal (hE hx).2.le
  · refine iSup_le fun E => iSup_le fun hE => iSup_le fun mE => iSup_le fun fE => ?_
    rw [hs E mE fE]
    exact lintegral_mono' (Measure.restrict_mono hE le_rfl) le_rfl

theorem sliceCondition_of_carrier (S : Set X) (hm : MeasurableSet S)
    (hn : ν Sᶜ = 0) [SigmaFinite (μ.restrict S)] :
    Specs.JointAnalysis.AN03.D02_07.sliceCondition μ ν := by
  intro A hA
  let T := spanningSets (μ.restrict S)
  let E := fun n => (A ∩ S) ∩ T n
  have mE (n) : MeasurableSet (E n) :=
    (hA.inter hm).inter (measurableSet_spanningSets _ n)
  have fE (n) : μ (E n) < ∞ := by
    have h := measure_spanningSets_lt_top (μ.restrict S) n
    rw [Measure.restrict_apply (measurableSet_spanningSets _ n)] at h
    have sub : E n ⊆ T n ∩ S := fun _ hx => ⟨hx.2, hx.1.2⟩
    exact (measure_mono sub).trans_lt h
  have mono : Monotone E := fun _ _ hij _ hx =>
    ⟨hx.1, monotone_spanningSets (μ.restrict S) hij hx.2⟩
  have cover : (⋃ n, E n) = A ∩ S := by
    unfold E T
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have eq : ν A = ν (A ∩ S) := by
    apply measure_congr
    apply ae_eq_set.mpr
    refine ⟨measure_mono_null (fun x hx hs => hx.2 ⟨hx.1, hs⟩) hn, ?_⟩
    simp [sdiff_eq_empty.mpr (inter_subset_left : A ∩ S ⊆ A)]
  refine le_antisymm (eq.le.trans ?_) (iSup_le fun F => iSup_le fun hF =>
    iSup_le fun _ => iSup_le fun _ => measure_mono hF)
  rw [← (C01_02.continuity_from_below ν E _ mE mono cover).2.1]
  exact iSup_le fun n => le_iSup_of_le (E n) (le_iSup_of_le
    (show E n ⊆ A from fun _ hx => hx.1.1) (le_iSup_of_le (mE n) (le_iSup_of_le (fE n) le_rfl)))

theorem boundedDensities : Specs.JointAnalysis.AN03.D02_07.boundedDensities.{u} := by
  intro X _ μ ν C hμ hC hd
  obtain ⟨g, hg, bg, hs, hu⟩ := FiniteSliceDensity.finiteSliceDensity μ ν C hμ hC hd
  refine ⟨g, hg, bg, hs, hu, ?_, fun S hm hn hsf => sliceCondition_of_carrier S hm hn⟩
  have he := integral_eq_sliceSup hμ.1 hg hs
  exact ⟨fun h A hA => (h A hA).trans (he A hA),
    fun h A hA => (h A hA).trans (he A hA).symm⟩

end JointAnalysis.AN03.D02_07
