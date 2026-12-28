import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ExtractDefects
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DefectBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DefectIndicators
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Atomic

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Topology
namespace FourVolumeAnalysis.AN17
open DefectMeasures.Spec Extraction
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private theorem onCompact {d : ℕ} {K : Set (Domain d)} (hk : IsCompact K)
    (μ ν : Measure (Domain d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hn : ν Kᶜ = 0)
    {S q : ℝ} (hS : 0 < S) (hq : 2 < q)
    (h : ∀ F, MeasurableSet F → ν.real F ≤ S ^ (-(q / 2)) * μ.real F ^ (q / 2)) :
    ∃ A : Set K, A.Countable ∧
      (∀ x ∈ A, 0 < ν.real {x.val} ∧ S * ν.real {x.val} ^ (2 / q) ≤ μ.real {x.val}) ∧
      ν = Measure.sum (fun x : A => ν {x.val.val} • Measure.dirac x.val.val) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let i : K → Domain d := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hk.measurableSet
  obtain ⟨A,hA,ha,he⟩ := atomicDefect (μ.comap i) (ν.comap i) S q hS hq (by
    intro F hF
    simp only [Measure.real, hi.comap_apply, neg_div]
    exact h _ (hi.measurableSet_image' hF))
  refine ⟨A,hA,?_,?_⟩
  · intro x hx
    simpa only [Measure.real, hi.comap_apply, Set.image_singleton] using ha x hx
  · calc
      ν = (ν.comap i).map i := by
        rw [show i = Subtype.val from rfl, map_comap_subtype_coe hk.measurableSet,
          Measure.restrict_eq_self_of_ae_mem hn]
      _ = _ := by
        rw [he, Measure.map_sum hi.measurable.aemeasurable]
        apply congrArg Measure.sum
        funext x
        rw [Measure.map_smul _ hi.measurable.aemeasurable, Measure.map_dirac' hi.measurable,
          hi.comap_apply, Set.image_singleton]

private theorem massZero {d : ℕ} {S : ℝ} (h : Admissible d S)
    {K : Set (Domain d)} (hk : IsCompact K) (v : ℕ → W d)
    (hv : ∀ j, criticalDensity ⊤ (v j) Kᶜ = 0)
    (ht : WeakStar (fun j => criticalDensity ⊤ (v j)) 0) :
    Tendsto (fun j => eLpNorm (V d (v j)) (.ofReal (criticalExponent d)) volume)
      atTop (𝓝 0) := by
  have hp := zero_lt_one.trans (qpos h.1)
  have hm (j : ℕ) : IsFiniteMeasure (criticalDensity ⊤ (v j)) := finite hp (vm h _)
  have H := (DefectMeasures.weakStar_iff_continuous hk hv (by simp : (0 : Measure (Domain d)) Kᶜ = 0)).mp
    ht (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_zero] at H
  have t : Tendsto (fun j => criticalDensity ⊤ (v j) Set.univ) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun j => measure_ne_top (criticalDensity ⊤ (v j)) _)).mp H
  have t' := t.ennrpow_const (criticalExponent d)⁻¹
  rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] at t'
  refine t'.congr fun j => ?_
  change (dens (M d) (criticalExponent d) (V d (v j)) Set.univ) ^ _ = _
  rw [mass hp (vm h _), ENNReal.rpow_rpow_inv hp.ne', top_eq]

theorem criticalDefect : CriticalDefectSpec := by
  intro d S h Ω hΩ u z hu
  obtain ⟨σ,μ,ν,E,hs,he,_,pair,_,ht,_,hg,hv⟩ := extractDefects h Ω hΩ u z hu
  refine ⟨σ,μ,ν,hs,pair,?_⟩
  obtain ⟨hd,hm,hn,sm,sn,_⟩ := pair
  let K := closure (Ω : Set (Domain d))
  have hk : IsCompact K := hΩ.isCompact_closure
  have hq : 2 < criticalExponent d := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    unfold criticalExponent
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < d - 2)]
    linarith
  let v := fun j => E (u (σ j) - z)
  have test := DefectBound.localEstimate h v μ ν
    (tendsto_zero_iff_norm_tendsto_zero.mp ht) hg hv
  have bound := defectIndicators μ ν ⟨K,hk,sm,sn⟩ hq h.2.1 test
  obtain ⟨A,hA,ha,hsum⟩ := onCompact hk μ ν sn h.2.1 hq bound
  refine ⟨⟨A,hA,ha,hsum⟩,?_⟩
  intro hnull
  have hz : ν = 0 := by
    have : IsEmpty A := ⟨fun x => by
      obtain ⟨hx,hb⟩ := ha x.val x.property
      have hmzero : μ.real {x.val.val} = 0 := by rw [Measure.real, hnull, ENNReal.toReal_zero]
      rw [hmzero] at hb
      exact (not_lt_of_ge hb) (mul_pos h.2.1 (Real.rpow_pos_of_pos hx _))⟩
    rw [hsum]
    ext F hF
    simp
  rw [hz] at hv
  have supp (j : ℕ) : criticalDensity ⊤ (v j) Kᶜ = 0 := by
    change dens (M d) (criticalExponent d) (V d (E (u (σ j) - z))) Kᶜ = 0
    rw [show V d = value (⊤ : Opens (Domain d)) 1 Exponent.two from rfl, he,
      Extraction.extend Ω _ (zero_lt_one.trans (qpos hd))]
    exact Extraction.support Ω _
  simpa only [V, v, he] using massZero h hk v supp hv

end FourVolumeAnalysis.AN17
