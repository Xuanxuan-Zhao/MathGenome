import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Reciprocity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CountingBridge
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

open Set D12Complex D12Complex.LocalQuotientsArithmetic
namespace FourVolumeAnalysis.Nevanlinna.Reciprocity

private theorem fill_counts {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ} (hr : 1 ≤ r) :
    Expected.characteristic (fill f) r = ValueDistribution.characteristic f ⊤ r ∧
    Expected.counting (fill f) sphereInfty r = ValueDistribution.logCounting f ⊤ r := by
  have hm := scalarMeromorphicOn_fill univ isOpen_univ f hf.meromorphicOn
  obtain ⟨hp, _, ht⟩ := CountingBridge.counts (fill f) hm r hr
  obtain ⟨hc, _, he⟩ := CountingBridge.representatives (fill f) f
    (fun z => finitePart_fill_germ (hf z)) r hr
  rw [hc] at hp
  exact ⟨ht.trans he, hp⟩

theorem inversion : Expected.Reciprocity.inversion := by
  intro g r hr
  have hf : Meromorphic (scalarFinitePart g.val) :=
    fun z => scalar_meromorphicAt univ g.val g.property.1 z trivial
  have h := ValueDistribution.characteristic_sub_characteristic_inv_of_ne_zero hf
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hr))
  change Expected.characteristic (fill (scalarFinitePart g.val)⁻¹) r =
    Expected.characteristic g.val r - Real.log ‖meromorphicTrailingCoeffAt (scalarFinitePart g.val) 0‖
  rw [(fill_counts hf.inv hr).1, (CountingBridge.counts g.val g.property.1 r hr).2.2, ← h]
  abel

theorem proximityDifference : Expected.Reciprocity.proximityDifference := by
  intro g r hr
  have hf : Meromorphic (scalarFinitePart g.val) :=
    fun z => scalar_meromorphicAt univ g.val g.property.1 z trivial
  have hp : Expected.counting (Expected.meromorphicInv g.val) sphereInfty r =
      Expected.counting g.val (sphereFinite 0) r := by
    change Expected.counting (fill (scalarFinitePart g.val)⁻¹) sphereInfty r = _
    rw [(fill_counts hf.inv hr).2, ValueDistribution.logCounting_inv,
      (CountingBridge.counts g.val g.property.1 r hr).2.1 0]
    rfl
  have ht := inversion g r hr
  change Expected.proximity (Expected.meromorphicInv g.val) r +
      Expected.counting (Expected.meromorphicInv g.val) sphereInfty r =
    Expected.proximity g.val r + Expected.counting g.val sphereInfty r -
      Real.log ‖Expected.leading g‖ at ht
  rw [hp] at ht
  linarith only [ht]

theorem shift : Expected.Reciprocity.shift := by
  intro F hF a r hr
  have hf : Meromorphic (scalarFinitePart F) :=
    fun z => scalar_meromorphicAt univ F hF.1 z trivial
  have hs : Meromorphic (fun z => scalarFinitePart F z - a) :=
    fun z => (hf z).sub analyticAt_const.meromorphicAt
  have he : Expected.meromorphicSub F (fun _ => sphereFinite a) =
      fill (fun z => scalarFinitePart F z - a) := by
    simp only [Expected.meromorphicSub, D12Complex.LocalQuotientsArithmetic.sub,
      Pi.sub_def, scalarFinitePart, finiteCoordinate_sphereFinite]
  rw [he, abs_sub_comm, (CountingBridge.counts F hF.1 r hr).2.2, (fill_counts hs hr).1]
  exact
    ValueDistribution.abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r) hf

end FourVolumeAnalysis.Nevanlinna.Reciprocity
