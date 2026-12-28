import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03
noncomputable section
open Set D12Complex D12Complex.LocalQuotientsArithmetic
namespace FourVolumeAnalysis.Nevanlinna
def NonconstantMap : Expected.NonconstantMap_type := Expected.NonconstantMap
def NonzeroMap : Expected.NonzeroMap_type := Expected.NonzeroMap
def order : Expected.order_type := Expected.order
def multiplicity : Expected.multiplicity_type := Expected.multiplicity
def weight : Expected.weight_type := Expected.weight
def counting : Expected.counting_type := Expected.counting
def reducedCounting : Expected.reducedCounting_type := Expected.reducedCounting
def proximity : Expected.proximity_type := Expected.proximity
def characteristic : Expected.characteristic_type := Expected.characteristic
def leading : Expected.leading_type := Expected.leading
def derivative : Expected.derivative_type := Expected.derivative
def meromorphicAdd : Expected.meromorphicAdd_type := Expected.meromorphicAdd
def meromorphicSub : Expected.meromorphicSub_type := Expected.meromorphicSub
def meromorphicMul : Expected.meromorphicMul_type := Expected.meromorphicMul
def meromorphicDiv : Expected.meromorphicDiv_type := Expected.meromorphicDiv
def meromorphicInv : Expected.meromorphicInv_type := Expected.meromorphicInv
def meromorphicNeg : Expected.meromorphicNeg_type := Expected.meromorphicNeg

theorem finiteMultiplicity : Expected.finiteMultiplicity_type := by
  intro F hF a r
  let U := Metric.closedBall (0 : ℂ) r
  have hf : MeromorphicOn (scalarFinitePart F) U :=
    fun z _ => scalar_meromorphicAt univ F hF z (mem_univ _)
  have hg : MeromorphicOn (fun z => scalarFinitePart F z - finiteCoordinate a) U :=
    fun z hz => (hf z hz).sub (analyticAt_const.meromorphicAt)
  have hc : IsCompact U := isCompact_closedBall _ _
  apply (((MeromorphicOn.divisor _ U).finiteSupport hc :
    (MeromorphicOn.divisor (scalarFinitePart F) U).support.Finite).union
    ((MeromorphicOn.divisor (fun z => scalarFinitePart F z - finiteCoordinate a) U).finiteSupport hc)).subset
  rintro z ⟨hz, hn⟩
  have h : z ∈ U := by simpa [U, Metric.mem_closedBall] using hz
  by_contra hnot
  have h₁ : MeromorphicOn.divisor (scalarFinitePart F) U z = 0 :=
    Classical.byContradiction fun he => hnot (Or.inl he)
  have h₂ : MeromorphicOn.divisor (fun w => scalarFinitePart F w - finiteCoordinate a) U z = 0 :=
    Classical.byContradiction fun he => hnot (Or.inr he)
  rw [hf.divisor_apply h] at h₁
  rw [hg.divisor_apply h] at h₂
  apply hn
  simp [Expected.multiplicity, Expected.order, h₁, h₂]

theorem integrable : Expected.integrable_type := by
  intro F hF r
  have hf : MeromorphicOn (scalarFinitePart F) (Metric.sphere 0 |r|) :=
    fun z _ => scalar_meromorphicAt univ F hF z (mem_univ _)
  exact ⟨hf.circleIntegrable_log_norm, hf.circleIntegrable_posLog_norm⟩

theorem weight_boundary : Expected.weight_boundary_type := by
  intro r hr z hz
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hp : 0 < ‖z‖)
  simp [Expected.weight, hn, hz, hp.ne']

theorem weight_nonneg : Expected.weight_nonneg_type := by
  intro r hr z
  unfold Expected.weight
  split
  · exact Real.log_nonneg hr
  · rename_i hn
    split
    · rename_i h
      exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hn)).mpr h)
    · exact le_rfl

theorem leading_ne_zero : Expected.leading_ne_zero_type := by
  rintro ⟨F, hF, z, hz⟩
  apply (scalar_meromorphicAt univ F hF 0 (mem_univ _)).meromorphicTrailingCoeffAt_ne_zero
  intro ht
  have hf : MeromorphicOn (scalarFinitePart F) univ := scalar_meromorphicAt univ F hF
  have ht' := hf.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ 0) (mem_univ z) ht
  exact hz ((scalar_eq_fill univ F hF (mem_univ z)).trans (fill_of_order_top ht'))

theorem proximity_zero : Expected.proximity_zero_type := by
  intro r
  change Real.circleAverage (fun _ : ℂ => Real.posLog ‖(0 : ℂ)‖) 0 r = 0
  simp [Real.posLog, Real.circleAverage]

theorem derivative_meromorphic {F : Map} (hF : ScalarMeromorphicOn univ F) :
    ScalarMeromorphicOn univ (derivative F) := by
  have hf : MeromorphicOn (scalarFinitePart F) univ := scalar_meromorphicAt univ F hF
  exact scalarMeromorphicOn_fill univ isOpen_univ _ hf.deriv

open scoped Topology in
theorem derivative_germ {F : Map} (hF : ScalarMeromorphicOn univ F) (z : ℂ) :
    Filter.EventuallyEq (𝓝[≠] z) (scalarFinitePart (derivative F)) (deriv (scalarFinitePart F)) :=
  finitePart_fill_germ (scalar_meromorphicAt univ F hF z (mem_univ z)).deriv

end FourVolumeAnalysis.Nevanlinna
