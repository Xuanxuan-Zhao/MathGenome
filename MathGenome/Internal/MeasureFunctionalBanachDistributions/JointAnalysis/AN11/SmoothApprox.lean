import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothApprox
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_02
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Batteries.Tactic.OpenPrivate

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory
open scoped Topology ContDiff
namespace JointAnalysis.AN11
open private inside from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_02
variable {d : ℕ} {U : Opens (Space d)}

private lemma smoothExtension {K V : Set (Space d)} (hc : IsCompact K)
    (ho : IsOpen V) (hk : K ⊆ V) {g : Space d → ℂ} (hg : ContDiffOn ℝ ∞ g V) :
    ∃ f : Space d → ℂ, ContDiff ℝ ∞ f ∧ Set.EqOn f g K := by
  obtain ⟨a, ha, hs⟩ := hc.exists_cthickening_subset_open ho hk
  obtain ⟨χ, hχ, _, hsup, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) Metric.isOpen_thickening hc.isClosed (Metric.self_subset_thickening ha K)
  refine ⟨fun x => χ x • g x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ V
    · exact hχ.contDiffAt.smul (hg.contDiffAt (ho.mem_nhds hx))
    have ht : x ∉ tsupport χ := by
      rw [tsupport, hsup]
      exact fun h => hx (hs (Metric.closure_thickening_subset_cthickening a K h))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_tsupport χ |>.isOpen_compl |>.mem_nhds ht] with y hy
    exact (congrArg (· • g y) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_smul _ _)
  · intro x hx
    simp [(hone x).mp hx]

private lemma unitKernel (d : ℕ) : ∃ ρ : RealKernel d, (∀ x, 0 ≤ ρ x) ∧
    (∫ x, ρ x) = 1 ∧ tsupport ρ ⊆ Metric.closedBall 0 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let ρ : RealKernel d := {
    toFun := b.normed volume
    contDiff' := b.contDiff_normed
    hasCompactSupport' := b.hasCompactSupport_normed
    tsupport_subset' := Set.subset_univ _ }
  exact ⟨ρ, b.nonneg_normed, b.integral_normed, (b.tsupport_normed_eq (μ := volume)).subset⟩

theorem smoothApprox : Expected.smoothApprox := by
  intro d U u
  obtain ⟨ρ, hn, hi, hs⟩ := unitKernel d
  obtain ⟨hsmooth, hlimit, _⟩ := regularization U u ρ hn hi hs
  let : LocallyCompactSpace ↥U := U.isOpen.locallyCompactSpace
  let E := CompactExhaustion.choice ↥U
  let K (n : ℕ) := Subtype.val '' E n
  obtain ⟨r, hr, hpos, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have step (n : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε < r n ∧
      ∃ f : Space d → ℂ, ContDiff ℝ ∞ f ∧ Set.EqOn f (regularize u ρ ε) (K n) := by
    have hc : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
    have hk : K n ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
    obtain ⟨ε, he, hrn, hsub⟩ := (show ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε < r n ∧ K n ⊆ innerDomain U ε from
      (eventually_mem_nhdsWithin).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hpos n))).and
          (inside hc hk))).exists
    have ho : IsOpen (innerDomain U ε) := by
      rw [show innerDomain U ε = {x | ENNReal.ofReal ε <
        Metric.infEDist x (U : Set (Space d))ᶜ} from Set.ext (mem_innerDomain_iff he.le)]
      exact isOpen_lt continuous_const Metric.continuous_infEDist
    exact ⟨ε, he, hrn, smoothExtension hc ho hsub (hsmooth ε he).1⟩
  choose ε he hsmall f hf heq using step
  have ht : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim (fun n => (he n).le) (fun n => (hsmall n).le),
      Eventually.of_forall he⟩
  refine ⟨f, fun n => (hf n).contDiffOn, ?_⟩
  intro φ
  have hc : IsCompact ((Subtype.val : ↥U → Space d) ⁻¹' tsupport φ) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' φ.hasCompactSupport
      (by rw [Subtype.range_val]; exact φ.tsupport_subset)
  obtain ⟨N, hN⟩ := E.exists_superset_of_isCompact hc
  apply ((hlimit φ).comp ht).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [regular_pairing d ℂ U _ ((hf n).continuous.locallyIntegrable.locallyIntegrableOn U) φ,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · have hx' : x ∈ K n := ⟨⟨x, φ.tsupport_subset hx⟩, E.subset hn (hN hx), rfl⟩
      exact congrArg (· * φ x) (heq n hx').symm
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))]

end JointAnalysis.AN11
