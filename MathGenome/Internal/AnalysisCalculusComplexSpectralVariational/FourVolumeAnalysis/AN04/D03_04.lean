import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CharacteristicMeans
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Reciprocity

open Set Filter D12Complex D12Complex.LocalQuotientsArithmetic
namespace FourVolumeAnalysis.Nevanlinna

theorem firstMainRegularity : Expected.firstMainRegularity := characteristicRegularity

theorem firstMainTheorem : Expected.firstMainTheorem := by
  intro F hF a
  let g := fun z => scalarFinitePart F z - a
  have hf : Meromorphic (scalarFinitePart F) :=
    fun z => scalar_meromorphicAt univ F hF.1 z trivial
  have hg : Meromorphic g := fun z => (hf z).sub analyticAt_const.meromorphicAt
  have hm := scalarMeromorphicOn_fill univ isOpen_univ g hg.meromorphicOn
  have he : Expected.meromorphicSub F (fun _ => sphereFinite a) = fill g := by
    simp only [Expected.meromorphicSub, D12Complex.LocalQuotientsArithmetic.sub,
      Pi.sub_def, scalarFinitePart, finiteCoordinate_sphereFinite, g]
  refine ⟨|Real.log ‖meromorphicTrailingCoeffAt g 0‖| + (Real.posLog ‖a‖ + Real.log 2), ?_⟩
  intro r hr
  have hp := (CountingBridge.representatives (Expected.meromorphicInv (fill g)) g⁻¹
    (fun z => (CountingBridge.reciprocal (fill g) hm z).trans
      (Filter.EventuallyEq.inv (finitePart_fill_germ (hg z)))) r hr).2.1
  have hc := (CountingBridge.counts F hF.1 r hr).2.1 a
  rw [ValueDistribution.logCounting_coe_eq_logCounting_sub_const_zero] at hc
  change _ = ValueDistribution.logCounting g 0 r at hc
  rw [he, hp, hc, ← ValueDistribution.logCounting_inv]
  change |ValueDistribution.characteristic g⁻¹ ⊤ r - Expected.characteristic F r| ≤ _
  have hs := Reciprocity.shift F hF a r hr
  rw [he, (CountingBridge.counts (fill g) hm r hr).2.2,
    (CountingBridge.representatives (fill g) g (fun z => finitePart_fill_germ (hg z)) r hr).2.2] at hs
  refine (abs_sub_le _ (ValueDistribution.characteristic g ⊤ r) _).trans (add_le_add ?_ hs)
  rw [abs_sub_comm, ValueDistribution.characteristic_sub_characteristic_inv_of_ne_zero hg
    (show r ≠ 0 by linarith)]

private theorem continuousFilled {g : ℂ → ℂ} (hg : Meromorphic g) :
    ContinuousOn (Expected.characteristic (fill g)) (Ici 1) := by
  have hm := scalarMeromorphicOn_fill univ isOpen_univ g hg.meromorphicOn
  by_cases h : ∃ z w, fill g z ≠ fill g w
  · exact (characteristicRegularity (fill g) ⟨hm, h⟩).1
  push Not at h
  apply (continuousOn_const (c := Real.posLog ‖scalarFinitePart (fill g) 0‖)).congr
  intro r hr
  have he : scalarFinitePart (fill g) = fun _ => scalarFinitePart (fill g) 0 := by
    funext z
    simp only [scalarFinitePart, h z 0]
  rw [(CountingBridge.counts (fill g) hm r hr).2.2, he, ValueDistribution.characteristic_const]

theorem moebiusCharacteristic : Expected.moebiusCharacteristic := by
  intro F hF a b c d hΔ
  have hf : Meromorphic (scalarFinitePart F) :=
    fun z => scalar_meromorphicAt univ F hF.1 z trivial
  let g := fun z => (a * scalarFinitePart F z + b) / (c * scalarFinitePart F z + d)
  have hg : Meromorphic g := by unfold g; fun_prop
  have hm := scalarMeromorphicOn_fill univ isOpen_univ g hg.meromorphicOn
  obtain ⟨K, _, hK⟩ :=
    (ValueDistribution.isBigO_characteristic_sub_characteristic_moebius hf hΔ).exists_pos
  obtain ⟨R, hR⟩ := eventually_atTop.1 hK.bound
  let E := fun r => |Expected.characteristic (fill g) r - Expected.characteristic F r|
  have hc : ContinuousOn E (Icc 1 (max 1 R)) :=
    ((continuousFilled hg).sub (characteristicRegularity F hF).1).abs.mono
      (fun _ hx => hx.1)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_left _ _)) hc
  refine ⟨max (E x) K, ?_⟩
  intro r hr
  by_cases h : R ≤ r
  · apply le_max_of_le_right
    change |Expected.characteristic (fill g) r - _| ≤ K
    rw [(CountingBridge.counts (fill g) hm r hr).2.2,
      (CountingBridge.representatives (fill g) g (fun z => finitePart_fill_germ (hg z)) r hr).2.2,
      (CountingBridge.counts F hF.1 r hr).2.2, abs_sub_comm]
    simpa only [g, Pi.div_def, Pi.sub_apply, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] using hR r h
  · exact le_max_of_le_left (hx (show r ∈ Icc 1 (max 1 R) from
      ⟨hr, le_max_of_le_right (le_of_not_ge h)⟩))

end FourVolumeAnalysis.Nevanlinna
