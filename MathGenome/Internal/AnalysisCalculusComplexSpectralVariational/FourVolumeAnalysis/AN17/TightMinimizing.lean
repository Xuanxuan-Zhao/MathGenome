import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.TightMinimizing
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D03_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D03_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D03_04
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory VariationalNotes.Sobolev Filter Metric Topology
open Specs.FourVolumeAnalysis.AN17
namespace FourVolumeAnalysis.AN17.TightMinimizing
open AnnularPartition MassEnergy.Spec
open private square from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D03_03
open private norms power_eq from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.BindingBounds

variable {d : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def μ (u : Whole d) : Measure (Domain d) :=
  volume.withDensity fun x => ENNReal.ofReal (density u x)

private instance finite (u : Whole d) : IsFiniteMeasure (μ u) :=
  isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable (density_integrable u).1
      (Eventually.of_forall fun _ => sq_nonneg _)).mpr (density_integrable u))

private lemma mass_on (u : Whole d) (s : Set (Domain d)) :
    (μ u).real s = ∫ x in s, density u x := by
  rw [μ, withDensity_real_apply']
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (density_integrable u).integrableOn.1).symm

private lemma local_mass (u : Whole d) (R : ℝ) :
    LocalVanishing.mass R u = concentration (μ u) R := by
  unfold LocalVanishing.mass concentration
  apply iSup_congr
  intro y
  rw [mass_on]
  apply setIntegral_congr_ae measurableSet_ball
  filter_upwards [norms u] with x hx using fun _ => congrArg (fun t : ℝ => t ^ 2) hx

variable [NeZero d] {p m a : ℝ}

private lemma subcritical (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (hd : 3 ≤ d) :
    p < (WholeSobolev.critical d).toReal := by
  obtain ⟨q,hq,hq'⟩ := exists_between hp.2
  have h := (BindingBounds.admissible (d := d) (p := q) ⟨hp.1.trans hq,hq'⟩).2.2 hd
  exact hq.trans_le ((ENNReal.ofReal_le_iff_le_toReal (by simp [WholeSobolev.critical])).mp h)

private lemma no_vanishing (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (hm : 0 < m)
    (u : ℕ → Whole d) (hb : ∃ C : ℝ, ∀ j, ‖u j‖ ≤ C)
    (he : Tendsto (fun j => (EnergyValue p hp (u j) : EReal)) atTop (𝓝 (InfimumValue p hp m)))
    (hv : ∀ R : ℝ, 0 < R → Tendsto (fun j => concentration (μ (u j)) R) atTop (𝓝 0)) :
    False := by
  obtain ⟨_,R,_,hR,_,h⟩ := D03_02.vanishing d (Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨hmem,ht⟩ := h u hb (by simp_rw [local_mass]; exact hv R hR) p hp.1 (subcritical hp)
  have hpos : 0 < p := lt_trans (by norm_num) hp.1
  have hpot := (ht.rpow_const_nhds_zero hpos).div_const p
  rw [zero_div] at hpot
  have hn := (D03_04.negativity_and_binding p hp).1
  rw [D03_04.scaling_real hp hm, EReal.tendsto_coe] at he
  have hneg := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hm (D03_04.Spec.beta d p))
    (EReal.toReal_neg hn.2 hn.1.ne')
  apply hneg.not_ge
  rw [← add_zero (m ^ _ * _)]
  apply ge_of_tendsto (he.add hpot)
  filter_upwards with j
  simp only [EnergyValue, power_eq hpos (u j) (hmem j), sub_add_cancel]
  positivity

private lemma no_split (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (hm : 0 < m)
    (ha : 0 < a) (ham : a < m) (u : ℕ → Whole d) (hb : ∃ C : ℝ, ∀ j, ‖u j‖ ≤ C)
    (he : Tendsto (fun j => (EnergyValue p hp (u j) : EReal)) atTop (𝓝 (InfimumValue p hp m)))
    (hs : fullSplit (fun j => μ (u j)) m a) : False := by
  obtain ⟨y,r,R,hr,ht,hgap,hi,hmid,ho,_⟩ := hs
  simp only [mass_on] at hi hmid ho
  obtain ⟨v,w,hv,hw,herr⟩ := D03_03.cutting u m a hb ha ham y r R hr ht hgap hi hmid ho p hp
  obtain ⟨_,_,hbind,hcont⟩ := D03_04.negativity_and_binding p hp
  have hlim {t : ℝ} (ht : 0 < t) : ContinuousAt (InfimumValue p hp) t :=
    hcont.continuousAt (isOpen_Ioi.mem_nhds ht)
  have hf := (hbind a ha).1
  have hadd := EReal.continuousAt_add (p := (InfimumValue p hp a, InfimumValue p hp (m-a)))
    (.inl hf.2.ne) (.inl hf.1.ne')
  have hsum : Tendsto (fun j => InfimumValue p hp (MassValue (v j)) +
      InfimumValue p hp (MassValue (w j))) atTop
      (𝓝 (InfimumValue p hp a + InfimumValue p hp (m-a))) :=
    hadd.tendsto.comp (((hlim ha).tendsto.comp hv).prodMk_nhds
      ((hlim (sub_pos.mpr ham)).tendsto.comp hw))
  have henergy : Tendsto (fun j => ((EnergyValue p hp (v j) +
      EnergyValue p hp (w j) : ℝ) : EReal)) atTop (𝓝 (InfimumValue p hp m)) := by
    rw [D03_04.scaling_real hp hm, EReal.tendsto_coe] at he ⊢
    simpa only [sub_sub_cancel, sub_zero] using he.sub herr
  have hl (z : Whole d) : InfimumValue p hp (MassValue z) ≤ (EnergyValue p hp z : EReal) :=
    sInf_le ⟨z, rfl, rfl⟩
  apply ((hbind m hm).2.2 a ha ham).not_ge
  apply le_of_tendsto_of_tendsto hsum henergy
  filter_upwards with j
  rw [EReal.coe_add]
  exact add_le_add (hl _) (hl _)

theorem tight_minimizing : Statement := by
  intro d hd p hp m hm u hu he
  obtain ⟨C,hC⟩ := D03_04.bounded_minimizing_sequences p hp m hm u hu he
  have hmass (j : ℕ) : (μ (u j)).real Set.univ = m := by
    rw [mass_on, setIntegral_univ, ← hu j]
    exact (square (valFn (u j))).symm
  obtain ⟨φ,_,a,hφ,_,_,ha,ham,ht,hv,hs⟩ :=
    concentrationTrichotomy (fun j => μ (u j)) m hm hmass
  rcases ham.eq_or_lt with h | h
  · obtain ⟨y,hy⟩ := ht h
    refine ⟨φ,hφ,y,?_⟩
    simpa only [mass_on] using hy
  rcases ha.eq_or_lt with hz | hz
  · exact (no_vanishing hp hm (fun j => u (φ j)) ⟨C, fun j => hC _⟩
      (he.comp hφ.tendsto_atTop) (hv hz.symm)).elim
  obtain ⟨ψ,hψ,hsp⟩ := hs hz h
  exact (no_split hp hm hz h (fun j => u (φ (ψ j))) ⟨C, fun j => hC _⟩
    (he.comp (hφ.comp hψ).tendsto_atTop) hsp).elim

end FourVolumeAnalysis.AN17.TightMinimizing
