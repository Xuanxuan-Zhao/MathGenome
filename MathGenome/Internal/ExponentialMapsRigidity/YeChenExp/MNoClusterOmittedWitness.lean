import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterOmittedWitness
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLimitSheets
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterEffectiveGerms
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLimitSheets
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoClusterEffectiveGerms
open Filter Set Metric
open scoped Topology
open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.Limits (HolomorphicConvergesOn)
open Specs.YeChenExp.MRegime (MRegime)

namespace YeChenExp

open private exists_orbit_tendsto_of_mem_singularSet mem_singularSet_of_orbit_tendsto
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet

private theorem orbit_tendsto_of_rescaledIterate_limit_at_zero
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {i : ℕ → ℕ} {D : Set ℂ} {G : ℂ → ℂ}
    (hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D
      (rescaledIterate c r i) G) (hzero : (0 : ℂ) ∈ D) :
    Tendsto (rescaledOrbit c r i) (freeFilter U) (𝓝 (G 0)) := by
  have hunif := (hconv.2.2 isCompact_singleton (singleton_subset_iff.mpr hzero)).2
  have hpoint := hunif.tendsto_at (mem_singleton (0 : ℂ))
  simpa only [rescaledIterate_zero] using hpoint

/-- The continuation covering at a cutoff cannot contain zero in its domain.
Convergence there would put the image of zero in the singular set at the cutoff. -/
private theorem zero_not_mem_limitCover
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {i : ℕ → ℕ} {δ : ℝ}
    {W : Set ℂ} {H : ℂ → ℂ}
    (hip : ∀ᶠ n in freeFilter U, 0 < i n)
    (hcut : ∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r δ n)
    (hH : PlaneHolomorphicCover W (insert 0 (cutoffSingularSet c U r δ))ᶜ H)
    (hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W
      (rescaledIterate c r i) H) : (0 : ℂ) ∉ W := by
  intro hzero
  have horbit := orbit_tendsto_of_rescaledIterate_limit_at_zero hconv hzero
  have hsing : H 0 ∈ cutoffSingularSet c U r δ :=
    mem_singularSet_of_orbit_tendsto (hip.and hcut) horbit
  exact (hH.2.2.1.1 hzero) (mem_insert_of_mem _ hsing)

/-- A positive effective iterate with a univalent limit near zero certifies
that zero and its image by that limit lie outside the regular locus.
If zero were regular, the covering supplied by continuation would omit
the very cutoff singular value attained there. -/
private theorem effective_limit_at_zero_nonregular
    (hcover : Specs.YeChenExp.MLimitSheets.rescaledIterate_limitCover_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {i : ℕ → ℕ} {ρ : ℝ} {G : ℂ → ℂ}
    (hc : MRegime c μ) (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r)
    (hi : i ∈ effectiveTimes c U r) (hip : ∀ᶠ n in freeFilter U, 0 < i n)
    (hρ : 0 < ρ) (hinj : InjOn G (ball 0 ρ))
    (hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => univ)
      (ball 0 ρ) (rescaledIterate c r i) G) :
    (0 : ℂ) ∉ regularLocus U r μ ∧ G 0 ∉ regularLocus U r μ := by
  have hnc {s : ℝ} (hs : 0 < s) (hsρ : s ≤ ρ) :
      ∃ x ∈ ball (0 : ℂ) s, ∃ y ∈ ball (0 : ℂ) s, G x ≠ G y := by
    have hy : (↑(s / 2) : ℂ) ∈ ball 0 s := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨0, mem_ball_self hs, (↑(s / 2) : ℂ), hy, fun he => ?_⟩
    have heq := hinj (mem_ball_self hρ) (ball_subset_ball hsρ hy) he
    have hreal := congrArg Complex.re heq
    simp at hreal
    linarith
  have hzero : (0 : ℂ) ∉ regularLocus U r μ := by
    intro hreg
    let A := connectedComponentIn (regularLocus U r μ) (0 : ℂ)
    have hA : IsOpen A := (isOpen_regularLocus U r μ).connectedComponentIn
    have h0A : (0 : ℂ) ∈ A := mem_connectedComponentIn hreg
    obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.mp hA 0 h0A
    let s := min ε ρ
    have hs : 0 < s := lt_min hε hρ
    have hsub : ball (0 : ℂ) s ⊆ ball 0 ρ := ball_subset_ball (min_le_right _ _)
    have hsA : ball (0 : ℂ) s ⊆ A := (ball_subset_ball (min_le_left _ _)).trans hεA
    have hconv' : HolomorphicConvergesOn (freeFilter U)
        (fun _ => univ) (ball 0 s) (rescaledIterate c r i) G :=
      ⟨⟨isOpen_ball, fun z hz => hconv.1.2 z (hsub hz)⟩, hconv.2.1,
        fun _ hK hKs => hconv.2.2 hK (hKs.trans hsub)⟩
    obtain ⟨δ, hcut, W, H, _, _, hDW, _, hH, hconvH, _⟩ :=
      hcover c μ Γ U r 0 i 0 s G hc hΓ hr hreg hi hip hs hsA
        (hnc hs (min_le_right _ _)) hconv'
    exact zero_not_mem_limitCover hip hcut hH hconvH (hDW (mem_ball_self hs))
  have hD : D12Complex.IsDomain (ball (0 : ℂ) ρ) :=
    ⟨⟨0, mem_ball_self hρ⟩, isOpen_ball, (convex_ball 0 ρ).isPreconnected⟩
  have hreg := rescaledIterate_preserves_regularField c U r i _ _ μ G
    hc.1.1 hr hc.1.2.2.2 hD (hnc hρ le_rfl) hconv
  exact ⟨hzero, fun h => hzero ((hreg.2.1 0 (mem_ball_self hρ)).mpr h)⟩

private theorem cutoffSingularSet_norm_ge (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (hr : IsScale U r) (hc : Recurs c) {δ : ℝ} (hδ : 0 < δ)
    {v : ℂ} (hv : v ∈ cutoffSingularSet c U r δ) : δ ≤ ‖v‖ := by
  have hv' : v ∈ singularSet c U r (cutoffTime c r δ) := hv
  obtain ⟨j, hj, ht⟩ := exists_orbit_tendsto_of_mem_singularSet hv'
  let : NeBot (freeFilter U) := U.1.neBot
  refine ge_of_tendsto ht.norm ?_
  filter_upwards [hj] with n hn
  have hb := (le_cutoffTime_iff c r δ n (cutoffTime c r δ n) hc (hr.1 n) hδ).mp le_rfl
  have hb' : ENNReal.ofReal (δ * r n) ≤ ENNReal.ofReal ‖a c (j n)‖ :=
    Finset.le_inf_iff.mp hb _ (Finset.mem_Icc.mpr hn)
  have hmul : δ * r n ≤ ‖a c (j n)‖ :=
    (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hb'
  change δ ≤ ‖a c (j n) / (r n : ℂ)‖
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, le_div_iff₀ (hr.1 n)]
  exact hmul

/-- The marked value of a small effective germ supplies the value used in
the boundary cluster argument for the continuation covering. -/
theorem exists_omitted_singular_value_conditional
    (hcover : Specs.YeChenExp.MLimitSheets.rescaledIterate_limitCover_type)
    (hgerms : Specs.YeChenExp.MNoClusterEffectiveGerms.exists_small_effective_germ_type) :
    Specs.YeChenExp.MNoClusterOmittedWitness.exists_omitted_singular_value_type := by
  intro c μ Γ U r hc hΓ hr δ hδ
  obtain ⟨i, ρ, G, hi, hip, hρ, hinj, hGpos, hGsmall, hconv⟩ :=
    hgerms c μ U r hc hr (δ / 2) (half_pos hδ)
  have horbit := orbit_tendsto_of_rescaledIterate_limit_at_zero hconv (mem_ball_self hρ)
  have hsing : G 0 ∈ singularCandidateSet c U r := by
    rw [singularCandidateSet_eq_effectiveLimits c U r hc.2 hr]
    exact mem_insert_of_mem _ ⟨i, hi, hip, horbit⟩
  have hreg := (effective_limit_at_zero_nonregular hcover hc hΓ hr hi hip hρ hinj hconv).2
  refine ⟨G 0, subset_closure hsing, hGpos, hGsmall, ?_, hreg⟩
  rw [mem_insert_iff, not_or]
  exact ⟨norm_pos_iff.mp hGpos,
    fun hcut => (not_le_of_gt (hGsmall.trans (half_lt_self hδ)))
      (cutoffSingularSet_norm_ge c U r hr hc.2 hδ hcut)⟩

end YeChenExp

theorem _root_.«YeChenExp».«exists_omitted_singular_value» : _root_.«Specs».«YeChenExp».«MNoClusterOmittedWitness».«exists_omitted_singular_value_type» :=
  @_root_.«YeChenExp».«exists_omitted_singular_value_conditional» (@_root_.«YeChenExp».«rescaledIterate_limitCover») (@_root_.«YeChenExp».«exists_small_effective_germ»)
