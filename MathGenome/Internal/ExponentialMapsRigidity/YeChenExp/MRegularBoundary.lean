import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegularBoundary
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M143
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MBoundaryGerm
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MStarAccumulation
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MStarBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Real.Cardinality

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M143
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MBoundaryGerm
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MStarAccumulation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MStarBound
open Filter Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Limits MRegular MSingularSet Scales
open private continuousOn_chart holomorphic_rescaled from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw

private theorem zero_notMem_regularLocus
    (exclude : M143.no_scaled_continuous_limit_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    (hregime : MRegime.MRegime c μ) (hΓ : CPuzzleDef.PuzzleBoundary c Γ)
    (hr : IsScale U r) : (0 : ℂ) ∉ regularLocus U r μ := by
  rintro ⟨V, h0V, φ, ω, hchart⟩
  let ν := Field.pullback φ (fun _ => ω)
  have hV : V ∈ 𝓝 (0 : ℂ) := hchart.1.1.1.mem_nhds h0V
  have hν : ContinuousAt ν 0 := (continuousOn_chart hchart 0 h0V).continuousAt hV
  have hnorm := (regularField_properties U r μ).2.2 0 (⟨V, h0V, φ, ω, hchart⟩ :
    (0 : ℂ) ∈ regularLocus U r μ)
  rw [(regularField_properties U r μ).1 V φ ω hchart h0V] at hnorm
  have hν₀ : ν 0 ≠ 0 := by
    intro h
    change ‖ν 0‖ = 1 at hnorm
    simp [h] at hnorm
  let s : ℕ → ℂ := fun n => (r n : ℂ)
  have hs (n : ℕ) : s n ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
  have hs₀ : Tendsto s (freeFilter U) (𝓝 0) := by
    simpa [s, Function.comp_def] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr.2
  have heq (n : ℕ) : M143.scaledField μ (s n) = rescaledCoefficient μ r n := by
    funext z
    have hne : (r n : ℂ) ≠ 0 := hs n
    simp [M143.scaledField, s, Specs.YeChenExp.MRegular.rescaledCoefficient, hne]
  let : (freeFilter U).NeBot := U.1.neBot
  apply exclude c μ Γ hregime hΓ (freeFilter U) U.2 s hs hs₀ V ν hV hν hν₀
  intro K hK hKV
  obtain ⟨hint, hevent, hlim⟩ := hchart.2.2 hK hKV
  rw [show (fun n => M143.scaledField μ (s n)) = rescaledCoefficient μ r from funext heq]
  exact ⟨hint, hevent.mono (fun _ hn => ⟨hKV, hn.2⟩), hlim⟩

private theorem exists_small_disk_avoiding_sphere {S : Set ℂ} (hS : S.Countable)
    {w : ℂ} (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R < ε ∧ (0 : ℂ) ∉ closedBall w R ∧
      Disjoint (sphere w R) S := by
  have hd : 0 < dist (0 : ℂ) w := dist_pos.mpr hw.symm
  have hmin : 0 < min ε (dist (0 : ℂ) w) := lt_min hε hd
  have hcount := hS.image (fun z => dist z w)
  have hex : ∃ R ∈ Ioo 0 (min ε (dist (0 : ℂ) w)), R ∉ (fun z => dist z w) '' S := by
    by_contra! h
    exact (not_le.mpr hmin) (Cardinal.Real.Ioo_countable_iff.mp (hcount.mono h))
  obtain ⟨R, hR, hdisj⟩ := hex
  have hR₀ : R < dist (0 : ℂ) w := hR.2.trans_le (min_le_right _ _)
  refine ⟨R, hR.1, hR.2.trans_le (min_le_left _ _), not_le.mpr hR₀, ?_⟩
  rw [Set.disjoint_left]
  intro z hz hzs
  exact hdisj ⟨z, hzs, mem_sphere.mp hz⟩

private theorem accPt_image_of_univalent {S : Set ℂ} {ρ : ℝ} {H : ℂ → ℂ}
    (hρ : 0 < ρ) (hH : Base.UnivalentOn (ball 0 ρ) H)
    (hmap : MapsTo H (ball 0 ρ ∩ S) S) (hacc : AccPt (0 : ℂ) (𝓟 S)) :
    AccPt (H 0) (𝓟 S) := by
  have h0 : (0 : ℂ) ∈ ball 0 ρ := mem_ball_self hρ
  have hc : ContinuousAt H 0 := (hH.1.2 0 h0).continuousAt
  apply accPt_iff_nhds.mpr
  intro W hW
  obtain ⟨z, ⟨hz, hzS⟩, hne⟩ :=
    accPt_iff_nhds.mp hacc (ball 0 ρ ∩ H ⁻¹' W)
      (inter_mem (isOpen_ball.mem_nhds h0) (hc.preimage_mem_nhds hW))
  exact ⟨H z, ⟨hz.2, hmap ⟨hz.1, hzS⟩⟩, fun he => hne (hH.2 hz.1 h0 he)⟩

private theorem regularity_at_univalent_limit_center
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {j : ℕ → ℕ}
    {H : ℂ → ℂ} {ρ : ℝ}
    (hregime : MRegime.MRegime c μ) (hr : IsScale U r) (hρ : 0 < ρ)
    (hH : Base.UnivalentOn (ball 0 ρ) H)
    (hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => ball 0 ρ)
      (ball 0 ρ) (rescaledIterate c r j) H) :
    (0 : ℂ) ∈ regularLocus U r μ ↔ H 0 ∈ regularLocus U r μ := by
  have h0 : (0 : ℂ) ∈ ball 0 ρ := mem_ball_self hρ
  have hD : D12Complex.IsDomain (ball (0 : ℂ) ρ) :=
    ⟨⟨0, h0⟩, isOpen_ball, (convex_ball 0 ρ).isPreconnected⟩
  let y : ℂ := ((ρ / 2 : ℝ) : ℂ)
  have hy : y ∈ ball (0 : ℂ) ρ := by
    change dist ((ρ / 2 : ℝ) : ℂ) 0 < ρ
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
    exact half_lt_self hρ
  have hy₀ : (0 : ℂ) ≠ y := (Complex.ofReal_ne_zero.mpr (half_pos hρ).ne').symm
  have hnc : ∃ x ∈ ball (0 : ℂ) ρ, ∃ y ∈ ball (0 : ℂ) ρ, H x ≠ H y :=
    ⟨0, h0, y, hy, fun he => hy₀ (hH.2 h0 hy he)⟩
  have hconv' : HolomorphicConvergesOn (freeFilter U) (fun _ => univ)
      (ball 0 ρ) (rescaledIterate c r j) H := by
    refine ⟨hconv.1, Eventually.of_forall fun n => ?_, fun _ hK hsub => ?_⟩
    · exact holomorphic_rescaled c r j n
    · exact ⟨Eventually.of_forall fun _ => subset_univ _, (hconv.2.2 hK hsub).2⟩
  exact (rescaledIterate_preserves_regularField c U r j (Specs.YeChenExp.Julia.J c)
    (ball 0 ρ) μ H hregime.1.1 hr hregime.1.2.2.2 hD hnc hconv').2.1 0 h0

/-- Conditional proof of (17.1) using the continuous-limit exclusion, the
boundary-germ construction, and the countability and accumulation results. -/
theorem regularLocus_disjoint_closedSingularSet_conditional
    (exclude : M143.no_scaled_continuous_limit_type)
    (boundary : MBoundaryGerm.boundaryGerm_type)
    (accumulation : MStarAccumulation.singularCandidateSet_accumulation_type)
    (countable : MStarBound.singular_candidate_set_countable_and_cutoff_bound_type) :
    Specs.YeChenExp.MRegularBoundary.regularLocus_disjoint_closedSingularSet_type := by
  intro c μ Γ U r hregime hΓ hr
  let S := singularCandidateSet c U r
  let A := {z : ℂ | z ∉ regularLocus U r μ ∧ AccPt z (𝓟 S)}
  have hzero := zero_notMem_regularLocus exclude hregime hΓ hr
  obtain ⟨_, hunbounded, hacc⟩ := accumulation c μ U r hregime hr
  have hcount : S.Countable := (countable c μ hregime).1 U r hr
  have hS : S ⊆ closure A := by
    intro w hw
    by_cases hw₀ : w = 0
    · subst w
      exact subset_closure (show (0 : ℂ) ∈ A from ⟨hzero, hacc⟩)
    have hwunion : w ∈ ⋃ δ : PositiveRational, cutoffSingularSet c U r (δ.val : ℝ) :=
      (mem_insert_iff.mp hw).resolve_left hw₀
    obtain ⟨δ, hwδ⟩ := mem_iUnion.mp hwunion
    have hδS : cutoffSingularSet c U r (δ.val : ℝ) ⊆ S := fun z hz =>
      mem_insert_of_mem _ (mem_iUnion.mpr ⟨δ, hz⟩)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨R, hR, hRε, hR₀, hdisj⟩ := exists_small_disk_avoiding_sphere
      (hcount.mono hδS) hw₀ hε
    obtain ⟨j, p, hp, _, _, _, s, _, _, _, ρ, L, C, hρ, _, _, _, H, hH, hHp, hconv, hmap⟩ :=
      boundary c μ Γ 0 U r δ w R hregime hΓ hr hR hR₀
        ⟨w, mem_ball_self hR, hwδ⟩ hdisj
    have hpreg : p ∉ regularLocus U r μ := by
      rw [← hHp]
      exact fun hp' => hzero ((regularity_at_univalent_limit_center
        hregime hr hρ hH hconv).mpr hp')
    have hpacc : AccPt p (𝓟 S) := hHp ▸ accPt_image_of_univalent hρ hH hmap hacc
    exact ⟨p, ⟨hpreg, hpacc⟩, (mem_ball'.mp hp.1).trans hRε⟩
  have hB : closedSingularSet c U r ⊆ closure A := closure_minimal hS isClosed_closure
  have hreg : IsOpen (regularLocus U r μ) := isOpen_regularLocus U r μ
  have hcomp : closure A ⊆ (regularLocus U r μ)ᶜ :=
    closure_minimal (fun _ hz => hz.1) hreg.isClosed_compl
  refine ⟨Set.disjoint_left.mpr (fun z hz hzB => hcomp (hB hzB) hz),
    fun hb => hunbounded (hb.subset subset_closure), ?_⟩
  intro z hz
  apply accPt_iff_nhds.mpr
  intro W hW
  obtain ⟨p, hpW, hpA⟩ := mem_closure_iff_nhds.mp (hB hz) W hW
  by_cases hpz : p = z
  · subst p
    obtain ⟨q, hq, hne⟩ := accPt_iff_nhds.mp hpA.2 W hW
    exact ⟨q, ⟨hq.1, subset_closure hq.2⟩, hne⟩
  · exact ⟨p, ⟨hpW, mem_closure_iff_clusterPt.mpr hpA.2.clusterPt⟩, hpz⟩

end YeChenExp

theorem _root_.«YeChenExp».«regularLocus_disjoint_closedSingularSet» : _root_.«Specs».«YeChenExp».«MRegularBoundary».«regularLocus_disjoint_closedSingularSet_type» :=
  @_root_.«YeChenExp».«regularLocus_disjoint_closedSingularSet_conditional» (@_root_.«YeChenExp».«no_scaled_continuous_limit») (@_root_.«YeChenExp».«boundaryGerm») (@_root_.«YeChenExp».«singularCandidateSet_accumulation») (@_root_.«YeChenExp».«singular_candidate_set_countable_and_cutoff_bound»)
