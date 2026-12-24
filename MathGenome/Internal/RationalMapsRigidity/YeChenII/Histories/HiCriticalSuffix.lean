import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiCriticalSuffix
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTargetMargin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWidthLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Batteries.Tactic.OpenPrivate

open Filter Set Function MeasureTheory
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open HiCriticalSuffixSpec

open private level_mem_family from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact

namespace CriticalSuffix

open HiFlightDataSpec HiLevelSequenceSpec
open LimitSpec AngularSpec MarkSpec DegreeDefsSpec HistorySpec TrDefWitnessSpec

local notation "S" => DiskSpec.S
local notation "disk" => DiskSpec.disk
local notation "A" => DiskSpec.A
local notation "Rat" => RatdefsSpec.Rat
local notation "R" => CoverdefsSpec.coveringRadius
local notation "iter" => RatdefsSpec.ratIterate

open private thicknessData from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private boundary_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

private theorem level_radius_pos {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (n i : ℕ) {x : S}
    (hx : x ∈ (data.history n).level i) : 0 < R ((data.history n).level i) x := by
  obtain ⟨_, _, hU⟩ := thicknessData data.uniform_thickness
  obtain ⟨hh, hc, _⟩ := hU _ (level_mem_family data n i)
  exact (boundary_pos hh.1 hc hx).trans_le (boundaryDistance_le_coveringRadius hh hc _ hx)

private theorem level_succ {d : ℕ} {f : Rat d} (h : LevelHistory f) (i : ℕ) :
    h.level (i + 1) = f.val ⁻¹' h.level i := by
  ext z
  change (f.val^[h.base + (i + 1)]) z ∉ h.seed ↔
    (f.val^[h.base + i]) (f.val z) ∉ h.seed
  rw [← Nat.add_assoc, Function.iterate_succ_apply]

private theorem flight_membership {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightSegment f u) :
    ∀ᶠ n in freeFilter u, a.p.val ∈ a.level n (a.length n) ∧
      a.criticalValue ∈ a.level n (a.length n - 1) := by
  filter_upwards [a.critical_source] with n hn
  have hpos := (a.levels.history n).length_pos
  have hp : a.p.val ∈ a.level n (a.length n) :=
    hn ▸ (a.levels.history n).source_mem_level
  refine ⟨hp, ?_⟩
  change a.p.val ∈ f.val ⁻¹' ((a.levels.history n).level (a.length n - 1))
  rw [← level_succ, Nat.sub_add_cancel (show 1 ≤ a.length n from hpos)]
  exact hp

private theorem flight_radii {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightSegment f u) :
    (∀ᶠ n in freeFilter u, 0 < a.sourceRadius n ∧ 0 < a.suffixRadius n) ∧
    Tendsto a.sourceRadius (freeFilter u) (𝓝 0) ∧
    Tendsto a.suffixRadius (freeFilter u) (𝓝 0) := by
  refine ⟨(flight_membership a).mono (fun n h =>
    ⟨level_radius_pos a.levels n _ h.1, level_radius_pos a.levels n _ h.2⟩), ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := a.levels.uniform_decay ε hε
    filter_upwards [a.levels.base_tendsto.eventually_ge_atTop k] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hk n ((a.levels.history n).base + a.length n) (by omega) _ a.p_julia
  · have hv : a.criticalValue ∈ DynSpec.juliaSet f := by
      change a.p.val ∈ f.val ⁻¹' DynSpec.juliaSet f
      rw [juliaSet_preimage f]
      exact a.p_julia
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := a.levels.uniform_decay ε hε
    filter_upwards [a.levels.base_tendsto.eventually_ge_atTop k] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hk n ((a.levels.history n).base + (a.length n - 1)) (by omega) _ hv

private theorem leb_value {μ : CoefficientSpec.SphereCoefficient univ} {x : S}
    (h : FlightUnitLebesguePoint μ x) :
    ∃ (c : SphereCoordinate) (ω : DiskSpec.UnitPhase),
      coefficientLebesgueValue c μ x ω := by
  obtain ⟨c, ω, hc, _, hlim⟩ := h
  refine ⟨c, ω, hc, ?_⟩
  intro ε hε
  have he : ∀ᶠ a in 𝓝[Set.Ioi 0] (0 : ℝ),
      (⨍ w in disk (sphereCoordinate c x) a,
        ‖CoefficientSpec.sphereCoefficientIn c μ w - (ω : ℂ)‖ ∂DiskSpec.planeArea) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨δ, hδ, fun r hr hrd => ?_⟩
  have hp : r ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) := by
    simp [Metric.mem_ball, abs_of_pos hr, hr, hrd]
  have hh := hnear hp
  change (⨍ w in disk (sphereCoordinate c x) r,
    ‖CoefficientSpec.sphereCoefficientIn c μ w - (ω : ℂ)‖ ∂DiskSpec.planeArea) < ε at hh
  rw [setAverage_eq, smul_eq_mul] at hh
  have hv : DiskSpec.planeArea.real (disk (sphereCoordinate c x) r) = Real.pi * r ^ 2 := by
    rw [Measure.real, show DiskSpec.planeArea = volume from rfl, DiskSpec.disk, Complex.volume_ball]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
    simp [mul_comm]
  rwa [hv, ← div_eq_inv_mul] at hh

end CriticalSuffix

open CriticalSuffix HiFlightDataSpec AngularSpec LimitSpec DegreeDefsSpec HistorySpec

theorem criticalFlightRegularSource : criticalFlightRegularSource_type := by
  intro d f u data a
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨hpos, hs, ht⟩ := flight_radii a
  refine ⟨hpos, hs, ht, ?_⟩
  have hcrit : 1 < localDegree f.val a.p.val := a.p.property.2
  have hcase := data.source_case
  split at hcase
  · obtain ⟨ω, hω⟩ := hcase
    have hreg : NormalizedRegularLimit (freeFilter u) data.pCoord data.pPhase
        a.p.val a.sourceRadius data.μ 1 := by
      refine ⟨data.p_in_chart, hpos.mono (fun _ h => h.1), zero_lt_one, ω, id, ?_, rfl, ?_, ?_⟩
      · exact ⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩, fun _ _ _ _ h => h⟩
      · exact deriv_id 0
      · have he : CoefficientSpec.planeBeltramiPull id (fun _ => (ω : ℂ)) =
            fun _ => (ω : ℂ) := by
          funext z
          simp [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue]
        rw [he]
        exact ⟨fun _ _ _ => Eventually.of_forall fun _ => subset_univ _, fun K hK _ => hω.2 K hK (subset_univ _)⟩
    exact ⟨(criticalRegularField_degree_two_even data.normalized hcrit hs hreg).1, 1, hreg⟩
  · rename_i b _
    obtain ⟨c, ω, hω⟩ := leb_value data.xStar_lebesgue
    obtain ⟨θ, _, hw⟩ := weakWitnessRegularLimit b.bound hcase.1
    obtain ⟨he, hr⟩ := hw f data.μ data.normalized u data.xStar a.p.val a.sourceRadius
      c data.pCoord data.pPhase ω hω ω.property data.p_in_chart hs
      (hcase.2.1.mono fun n hn => ⟨b.time n, b.inverse n, hn.1⟩)
    exact ⟨he, θ, hr⟩

namespace CriticalSuffix

open GermSpec
open private physical_squareForm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
open private physical_near_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private exists_rotation_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private half_le_arctan boundary_eq_infDist boundary_le_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

local notation "A" => DiskSpec.A
local notation "R" => CoverdefsSpec.coveringRadius
local notation "S" => DiskSpec.S
local notation "disk" => DiskSpec.disk
local notation "δ" => CoverdefsSpec.boundaryDistance
local notation "distS" => DiskSpec.sphericalDist

private theorem local_square_distance {d : ℕ} (f : RatdefsSpec.Rat d) (p : S)
    (he : localDegree f.val p = 2) :
    ∃ a b ε : ℝ, 0 < a ∧ 0 < b ∧ 0 < ε ∧
      (∀ x, distS p x < ε → distS (f.val p) (f.val x) ≤ b * distS p x ^ 2) ∧
      ∀ y, distS (f.val p) y < ε → ∃ x, f.val x = y ∧
        a * distS p x ^ 2 ≤ distS (f.val p) y := by
  obtain ⟨c, u, hc, _⟩ := exists_rotation_center p
  obtain ⟨k, v, hk, _⟩ := exists_rotation_center (f.val p)
  obtain ⟨W, φ, m, hW, hφ, hφ0, hm, hm0, hform⟩ :=
    physical_squareForm f u v hc hk he
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  have hlim : Tendsto (fun z : ℂ => ‖φ z / z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖m‖) := by
    simpa [hφ0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hm.tendsto_slope_zero.norm
  have hnear : ∀ᶠ z : ℂ in 𝓝 0,
      ‖m‖ / 2 * ‖z‖ ≤ ‖φ z‖ ∧ ‖φ z‖ ≤ (2 * ‖m‖) * ‖z‖ := by
    have ht := hlim.eventually (Ioo_mem_nhds (show ‖m‖ / 2 < ‖m‖ by linarith)
      (show ‖m‖ < 2 * ‖m‖ by linarith))
    filter_upwards [eventually_nhdsWithin_iff.mp ht] with z hz
    by_cases hz0 : z = 0
    · simp [hz0, hφ0]
    specialize hz (show z ∈ ({0} : Set ℂ)ᶜ from hz0)
    rw [norm_div] at hz
    exact ⟨((lt_div_iff₀ (norm_pos_iff.mpr hz0)).mp hz.1).le,
      ((div_lt_iff₀ (norm_pos_iff.mpr hz0)).mp hz.2).le⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hφ.1.mem_nhds hW) hnear)
  let r₀ := min r 1
  have hr₀ : 0 < r₀ := lt_min hr zero_lt_one
  have hsmall {z : ℂ} (hz : z ∈ disk 0 r₀) :
      z ∈ W ∧ ‖m‖ / 2 * ‖z‖ ≤ ‖φ z‖ ∧ ‖φ z‖ ≤ (2 * ‖m‖) * ‖z‖ :=
    hball (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hdφ : deriv φ 0 ≠ 0 := hm.deriv ▸ hm0
  obtain ⟨V, X, ψ, hV, hX, hVW, hp, _⟩ :=
    D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse W φ 0 hφ hW hdφ
  have hp0 : ψ 0 = 0 := by
    simpa [hφ0] using hp.2.2.2.2.1 hV
  have hw : ContinuousAt ψ 0 := by
    have hx : (0 : ℂ) ∈ X := hφ0 ▸ hX
    exact (hp.2.1.2 0 hx).continuousAt
  have hX0 : (0 : ℂ) ∈ X := hφ0 ▸ hX
  have hψ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ X ∧ ψ z ∈ disk 0 r₀ :=
    inter_mem (hp.2.1.1.mem_nhds hX0) (hw.eventually (by
      rw [hp0]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)))
  obtain ⟨s, hs, hsd⟩ := Metric.mem_nhds_iff.mp hψ
  let ε := min (r₀ / 2) (min 1 (s ^ 2) / 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨(‖m‖ / 2)^2 / 2, (2 * (2 * ‖m‖))^2, ε, by positivity, by positivity, hε, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, rfl, hz⟩ := physical_near_center (u := u) hc zero_lt_one hr₀
      (by simp [r₀])
      (hx.trans_le (by simp [ε]))
    have hz' : z ∈ disk 0 r₀ := by simpa [DiskSpec.disk, dist_zero_right] using hz
    obtain ⟨hzW, _, hnorm⟩ := hsmall hz'
    rw [show f.val (A c u p 1 z) = _ from hform hzW, physicalChart_dist k v _ hk 1 zero_lt_one,
      physicalChart_dist c u _ hc 1 zero_lt_one, one_mul, one_mul, norm_pow]
    have hlow := half_le_arctan (norm_nonneg z) (hz.le.trans (min_le_right _ _))
    have hhigh := Real.arctan_le_self (sq_nonneg ‖φ z‖)
    have hcmp : ‖φ z‖ ≤ (2 * (2 * ‖m‖)) * Real.arctan ‖z‖ := by
      calc
        ‖φ z‖ ≤ (2 * ‖m‖) * ‖z‖ := hnorm
        _ ≤ (2 * ‖m‖) * (2 * Real.arctan ‖z‖) := by gcongr; linarith
        _ = _ := by ring
    exact hhigh.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hcmp |>.trans_eq
      (by ring))
  · intro y hy
    let M := min 1 (s ^ 2)
    have hM : 0 < M := lt_min zero_lt_one (pow_pos hs _)
    obtain ⟨w, rfl, hw⟩ := physical_near_center (u := v) hk zero_lt_one hM
      (by simp [M])
      (hy.trans_le (by simp [ε, M]))
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w zero_lt_two
    have hzN : ‖z‖ < s := (sq_lt_sq₀ (norm_nonneg _) hs.le).mp (by
      rw [← norm_pow, hz]
      exact hw.trans_le (min_le_right _ _))
    obtain ⟨hzX, hzψ⟩ := hsd (by simpa [dist_zero_right] using hzN)
    obtain ⟨hzW, hlow, _⟩ := hsmall hzψ
    have hi := hp.2.2.2.2.2 hzX
    refine ⟨A c u p 1 (ψ z), ?_, ?_⟩
    · calc
        _ = A k v (f.val p) 1 (φ (ψ z) ^ 2) := hform hzW
        _ = _ := by rw [hi, hz]
    · rw [physicalChart_dist k v _ hk 1 zero_lt_one,
        physicalChart_dist c u _ hc 1 zero_lt_one, one_mul, one_mul, ← hz, norm_pow]
      have hh := half_le_arctan (sq_nonneg ‖z‖) (by
        rw [← norm_pow, hz]
        exact hw.le.trans (min_le_left _ _))
      have hle : ‖m‖ / 2 * Real.arctan ‖ψ z‖ ≤ ‖z‖ := by
        rw [hi] at hlow
        exact (mul_le_mul_of_nonneg_left (Real.arctan_le_self (norm_nonneg _)) (by positivity)).trans hlow
      have hsq := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hle
      calc
        _ = (‖m‖ / 2 * Real.arctan ‖ψ z‖)^2 / 2 := by ring
        _ ≤ ‖z‖ ^ 2 / 2 := div_le_div_of_nonneg_right hsq (by norm_num)
        _ ≤ _ := hh

/-- Distance to the complement on each side of the critical step. -/
private theorem square_boundary {f : S → S} {p : S} {U : Set S}
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) (hpre : IsOpen (f ⁻¹' U))
    (hne' : (f ⁻¹' U)ᶜ.Nonempty) {a b ε : ℝ}
    (h₁ : ∀ x, distS p x < ε → distS (f p) (f x) ≤ b * distS p x ^ 2)
    (h₂ : ∀ y, distS (f p) y < ε → ∃ x, f x = y ∧ a * distS p x ^ 2 ≤ distS (f p) y)
    (hs : δ (f ⁻¹' U) p < ε) (ht : δ U (f p) < ε) (ha : 0 ≤ a) :
    a * (δ (f ⁻¹' U) p)^2 ≤ δ U (f p) ∧ δ U (f p) ≤ b * (δ (f ⁻¹' U) p)^2 := by
  let _ := sphericalSpace
  obtain ⟨x, hx, hdx⟩ := hpre.isClosed_compl.isCompact.exists_infDist_eq_dist hne' p
  obtain ⟨y, hy, hdy⟩ := hU.isClosed_compl.isCompact.exists_infDist_eq_dist hne (f p)
  rw [← boundary_eq_infDist, sphericalSpace_dist] at hdx hdy
  change δ (f ⁻¹' U) p = distS p x at hdx
  change δ U (f p) = distS (f p) y at hdy
  obtain ⟨z, hz, hz'⟩ := h₂ y (by rw [← hdy]; exact ht)
  have hzx : z ∈ (f ⁻¹' U)ᶜ := by
    change f z ∉ U
    rwa [hz]
  have hle := boundary_le_dist hzx (x := p)
  have hn (x y : S) : 0 ≤ distS x y := by
    change 0 ≤ YeChenII.sphericalDist x y
    rw [← sphericalSpace_dist]
    exact dist_nonneg
  constructor
  · rw [hdy]
    exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by rw [hdx]; exact hn p x) (hn p z)).mpr hle) ha).trans hz'
  · have hb := h₁ x (by rw [← hdx]; exact hs)
    rw [hdx]
    have h := boundary_le_dist (U := U) (x := f p) (a := f x) hx
    exact h.trans hb

end CriticalSuffix

open private thicknessData from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick

open CriticalSuffix in
theorem criticalFlightSquareScales : criticalFlightSquareScales_type := by
  intro d f u data a
  obtain ⟨_, hs, ht, he, _⟩ := criticalFlightRegularSource data
  obtain ⟨l, b, ε, hl, hb, hε, hupper, hlower⟩ := local_square_distance f a.p.val he
  obtain ⟨c, hc, H⟩ := thicknessData a.levels.uniform_thickness
  refine ⟨l * c ^ 2, b / c, by positivity, by positivity, ?_⟩
  filter_upwards [flight_membership a, hs.eventually (gt_mem_nhds hε),
    ht.eventually (gt_mem_nhds hε)] with n hmem hsn htn
  let U := a.level n (a.length n - 1)
  let V := a.level n (a.length n)
  have hVU : V = f.val ⁻¹' U := by
    have hh := level_succ (a.levels.history n) (a.length n - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ a.length n from (a.levels.history n).length_pos)] at hh
    exact hh
  obtain ⟨hU, hnU, htlow⟩ := H U (level_mem_family a.levels n _)
  obtain ⟨hV, hnV, hslow⟩ := H V (level_mem_family a.levels n _)
  have hsupper := boundaryDistance_le_coveringRadius hV hnV _ hmem.1
  have htupper := boundaryDistance_le_coveringRadius hU hnU _ hmem.2
  have hpair := square_boundary hU.1 hnU (hVU ▸ hV.1) (hVU ▸ hnV)
    hupper hlower (hVU ▸ hsupper.trans_lt hsn) (htupper.trans_lt htn) hl.le
  rw [← hVU] at hpair
  have hle := hslow _ hmem.1
  have hsn0 := level_radius_pos a.levels n _ hmem.1
  have hsquad := (sq_le_sq₀ (mul_nonneg hc.le hsn0.le)
    ((mul_nonneg hc.le hsn0.le).trans hle)).mpr hle
  have hsquad' := (sq_le_sq₀ ((mul_nonneg hc.le hsn0.le).trans hle) hsn0.le).mpr hsupper
  change l * c ^ 2 * a.sourceRadius n ^ 2 ≤ a.suffixRadius n ∧
    a.suffixRadius n ≤ b / c * a.sourceRadius n ^ 2
  constructor
  · calc
      _ = l * (c * a.sourceRadius n)^2 := by ring
      _ ≤ l * (CoverdefsSpec.boundaryDistance V a.p.val)^2 :=
        mul_le_mul_of_nonneg_left hsquad hl.le
      _ ≤ _ := hpair.1.trans htupper
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm (a.suffixRadius n) c]
    exact (htlow _ hmem.2).trans (hpair.2.trans (mul_le_mul_of_nonneg_left hsquad' hb.le))

namespace CriticalSuffix

open GermSpec HiLiftsSpec
open private physical_holo physical_deriv physical_inj physical_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShrinkInverse
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private inverse_holomorphic componentwiseNonconstant_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private pull_eqOn_of_eqOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrWitness

local notation "A" => DiskSpec.A
local notation "S" => DiskSpec.S
local notation "disk" => DiskSpec.disk
local notation "distS" => DiskSpec.sphericalDist
local notation "sBall" => DiskSpec.sphericalDisk
local notation "iter" => RatdefsSpec.ratIterate

private theorem orbit_add {d : ℕ} (f : RatdefsSpec.Rat d) (i : ℕ) (p : S) :
    iter f i (f.val p) = iter f (i + 1) p := (Function.iterate_succ_apply _ _ _).symm

private def backwardSuffix {d : ℕ} {f : RatdefsSpec.Rat d} {u : FreeUltrafilter}
    (data : CriticalFlightData f u) (n : ℕ)
    (hs : (data.toCriticalFlightSegment.levels.history n).source = data.p.val) :
    BackwardHistory f (data.toCriticalFlightSegment.level n)
      (data.toCriticalFlightSegment.length n - 1) := by
  let a := data.toCriticalFlightSegment
  have hpos := (a.levels.history n).length_pos
  let N := data.length n - 1
  have hN : N + 1 = data.length n := Nat.sub_add_cancel hpos
  refine {
    degree_ge_two := data.degree_ge_two
    system := LevelHistorySequence.history_system a.levels n
    mark := fun i => iter f (N - i.val) a.criticalValue
    mem_level := ?_
    terminal_mem_julia := ?_
    step := ?_ }
  · intro i
    have hi : i.val < N + 1 := i.isLt
    let j : Fin ((a.levels.history n).length + 1) := ⟨i.val, by
      change i.val < data.length n + 1
      omega⟩
    have hm := LevelHistory.mark_mem_level (a.levels.history n) j
    change iter f (data.length n - i.val) (a.levels.history n).source ∈
      (a.levels.history n).level i.val at hm
    have hstep : data.length n - i.val = (N - i.val) + 1 := by omega
    have hsrc : (a.levels.history n).source = a.p.val := hs
    rw [hstep, ← orbit_add, hsrc] at hm
    exact hm
  · have hj : MapsTo f.val (DynSpec.juliaSet f) (DynSpec.juliaSet f) := by
      intro x hx
      change x ∈ f.val ⁻¹' DynSpec.juliaSet f
      rwa [juliaSet_preimage]
    exact (hj.iterate (N - 0)) (hj a.p_julia)
  · intro i
    change f.val ((f.val^[N - (i.val + 1)]) a.criticalValue) =
      (f.val^[N - i.val]) a.criticalValue
    rw [← Function.iterate_succ_apply' f.val, show (N - (i.val + 1)).succ = N - i.val by omega]

private theorem suffix_geometry {d : ℕ} {f : RatdefsSpec.Rat d} {u : FreeUltrafilter}
    (data : CriticalFlightData f u) :
    let a := data.toCriticalFlightSegment
    ∃ C κ B : ℝ, 0 < C ∧ 0 < κ ∧ 0 < B ∧ ∀ᶠ n in freeFilter u,
      0 < data.r n ∧ 0 < a.suffixWidth n ∧ a.suffixWidth n ≤ C * data.r n ∧
      let U := sBall a.criticalValue (κ * a.suffixRadius n)
      U ⊆ a.level n (a.length n - 1) ∧
      DiskSpec.SphereUnivalentOn U (iter f (a.length n - 1)) ∧
      MapsTo (iter f (a.length n - 1)) U (sBall (a.landing n) (B * a.suffixWidth n)) := by
  intro a
  obtain ⟨γ, hγ, hclear⟩ := data.intermediate_clearance
  obtain ⟨_, C, _, _, hC, _, htarget⟩ :=
    transferTargetMargin a.levels data.qCoord data.qPhase a.q.val data.r data.α₀
      data.cutoffs a.landing data.landingCoords data.varpi data.target data.early
      data.landing_eq data.landing_tendsto data.varpi_mem
  obtain ⟨η, hη, hcases⟩ :=
    transferTargetHistoryClearance a.levels data.qCoord data.qPhase a.q.val data.r data.α₀
      data.cutoffs data.units a.landing data.landingCoords data.varpi data.target data.late
      data.early data.landing_eq data.landing_tendsto data.varpi_mem γ hγ
  obtain ⟨_, κ, _, _, B, _, _, _, hκ, _, _, hB, _, _, hloc⟩ :=
    historyLocalEstimates f _ a.levels.uniform_thickness η γ hη hγ
  refine ⟨C, κ, B * κ, hC, hκ.1, mul_pos hB hκ.1, ?_⟩
  filter_upwards [a.critical_source, hclear, htarget, hcases] with n hn hcn htn hcases
  let N := data.length n - 1
  let h : HistorySpec.BackwardHistory f (a.levels.history n).level N := backwardSuffix data n hn
  have hN : N + 1 = data.length n := Nat.sub_add_cancel (a.levels.history n).length_pos
  have h0 : h.mark 0 = a.landing n := by
    change iter f N (f.val a.p.val) = iter f (data.length n) a.p.val
    rw [orbit_add, hN]
  have hlast : h.mark (Fin.last N) = a.criticalValue := by
    change iter f (N - N) a.criticalValue = _
    simp [RatdefsSpec.ratIterate]
  have hcl : ∀ i : Fin (N + 1), 1 ≤ i.val → ∀ c : HistoryCriticalPoint f,
      γ * (data.units n c).val ≤ distS (h.mark i) c.val := by
    intro i hi c
    change γ * (data.units n c).val ≤ distS (iter f (N - i.val) (f.val a.p.val)) c.val
    rw [orbit_add]
    exact hcn (N - i.val + 1) (by omega) (by omega) c
  obtain ⟨hclearance, hwpos, hwle⟩ := hcases h h0 hcl
  have hlevels : range (a.level n) ⊆ range (fun p : ℕ × ℕ =>
      LeveldefsSpec.levelDomain f (a.levels.history p.1).seed p.2) := by
    rintro _ ⟨i, rfl⟩
    exact level_mem_family a.levels n i
  obtain ⟨I, hI, _⟩ := (hloc h hlevels (data.cutoffs n) (data.units n) hclearance).2.2.2
  have hb := hI (Fin.last N) 0 (Fin.zero_le _)
  have hrad : HistorySpec.historyRadius h (Fin.last N) = a.suffixRadius n := by
    change CoverdefsSpec.coveringRadius ((a.levels.history n).level N)
      (h.mark (Fin.last N)) = _
    rw [hlast]
    rfl
  have hweq : HistorySpec.historyWidth h (Fin.last N) = a.suffixWidth n := by
    change HistorySpec.historyRadius h (Fin.last N) *
      DiskSpec.sphereSphericalDeriv (iter f N) (h.mark (Fin.last N)) = _
    rw [hrad, hlast]
    rfl
  rw [hweq] at hwpos hwle
  have hbb : (Fin.last N).val - (0 : Fin (N + 1)).val = N := by simp
  refine ⟨htn.1, hwpos, hwle.trans htn.2.2.2.1, ?_, ?_, ?_⟩
  · change _ ⊆ (a.levels.history n).level N
    simpa only [hrad, hlast, Fin.val_last] using hb.2.2.1
  · simpa only [hrad, hlast, hbb] using hb.2.2.2.1
  · intro z hz
    have hbd := hb.2.2.2.2.2.1.2.2
    simp only [hbb, hrad, hlast, h0] at hbd
    exact hbd ⟨z, hz, rfl⟩


private theorem coordinate_normalization {d : ℕ} (f : RatdefsSpec.Rat d)
    (N : ℕ) {U : Set S} (hU : IsOpen U) {x y : S}
    (hy : iter f N x = y) (hxU : x ∈ U)
    {c k : SphereCoordinate} {α β : DiskSpec.UnitPhase}
    (hx : x ∈ (sphereCoordinate c).source) (hk : y ∈ (sphereCoordinate k).source)
    {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hwidth : t * DiskSpec.sphereSphericalDeriv (iter f N) x = w) :
    let P := A c α x t
    let Q := A k β y w
    let D := P ⁻¹' U ∩ (iter f N ∘ P) ⁻¹' range Q
    let G := chartInverse univ Q ∘ iter f N ∘ P
    Holomorphic (M := .plane) (N := .plane) D G ∧
      G 0 = 0 ∧ ‖deriv G 0‖ = 1 ∧ EqOn (Q ∘ G) (iter f N ∘ P) D := by
  intro P Q D G
  have hP := physical_holo c α x t
  have hQ := physical_holo k β y w
  have hFi := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    hP (iterate_holomorphic f N) (mapsTo_univ _ _)
  have hinj : Injective Q := physical_inj k β y hw
  have hi : Holomorphic (M := .sphere) (N := .plane) (range Q) (chartInverse univ Q) := by
    rw [← image_univ]
    exact inverse_holomorphic hQ hinj.injOn
  have hD : IsOpen D :=
    (hU.preimage (continuous_iff_continuousAt.mpr fun z => ((Germs.holomorphic_iff _ _).mp hP).2 z trivial |>.1)).inter
     (hi.1.preimage (continuous_iff_continuousAt.mpr fun z => ((Germs.holomorphic_iff _ _).mp hFi).2 z trivial |>.1))
  have hG := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
    (holomorphic_restrict hFi hD (subset_univ _)) hi (fun z hz => hz.2)
  have heq : EqOn (Q ∘ G) (iter f N ∘ P) D := by
    intro z hz
    have hsurj : SurjOn Q univ (range Q) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨a, trivial, rfl⟩
    exact hsurj.rightInvOn_invFunOn hz.2
  have hP0 : P 0 = x := physical_zero c α x hx t
  have hQ0 : Q 0 = y := physical_zero k β y hk w
  have h0 : (0 : ℂ) ∈ D := ⟨by simpa [hP0] using hxU, ⟨0, by simpa [hP0] using hQ0.trans hy.symm⟩⟩
  have hG0 : G 0 = 0 := hinj ((heq h0).trans (by simpa [hP0] using hy.trans hQ0.symm))
  refine ⟨hG, hG0, ?_, heq⟩
  have hQG := Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
    hG hQ (mapsTo_univ _ _)
  have hn : derivativeNorm (M := .plane) (N := .sphere) (Q ∘ G) 0 =
      derivativeNorm (M := .plane) (N := .sphere) (iter f N ∘ P) 0 := by
    refine tendsto_nhds_unique (Germs.derivative_norm_distance_limit hQG h0) ?_
    apply (Germs.derivative_norm_distance_limit hFi (mem_univ 0)).congr'
    filter_upwards [nhdsWithin_le_nhds (hD.mem_nhds h0)] with z hz
    change distance .sphere ((iter f N ∘ P) z) ((iter f N ∘ P) 0) / distance .plane z 0 =
      distance .sphere ((Q ∘ G) z) ((Q ∘ G) 0) / distance .plane z 0
    rw [heq hz, heq h0]
  have h₁ := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
    hG hQ (mapsTo_univ _ _) h0
  have h₂ := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
    hP (iterate_holomorphic f N) (mapsTo_univ _ _) (mem_univ 0)
  change derivativeNorm (M := .plane) (N := .sphere) (Q ∘ G) 0 =
    DiskSpec.planeSphericalDeriv Q (G 0) * ‖deriv G 0‖ at h₁
  change derivativeNorm (M := .plane) (N := .sphere) (iter f N ∘ P) 0 =
    DiskSpec.sphereSphericalDeriv (iter f N) (P 0) * DiskSpec.planeSphericalDeriv P 0 at h₂
  have hQder : DiskSpec.planeSphericalDeriv Q 0 = w := physical_deriv k β y hw
  have hPder : DiskSpec.planeSphericalDeriv P 0 = t := physical_deriv c α x ht
  rw [hG0, hQder] at h₁
  rw [hP0, hPder] at h₂
  have hh : w * ‖deriv G 0‖ = w * 1 := by
    calc
      _ = derivativeNorm (M := .plane) (N := .sphere) (Q ∘ G) 0 := h₁.symm
      _ = derivativeNorm (M := .plane) (N := .sphere) (iter f N ∘ P) 0 := hn
      _ = _ := by rw [h₂, mul_comm, hwidth, mul_one]
  exact mul_left_cancel₀ hw.ne' hh

private theorem suffix_pullback {d : ℕ} {f : RatdefsSpec.Rat d} {hd : 2 ≤ d}
    {μ : CoefficientSpec.SphereCoefficient univ} (hμ : FieldsSpec.NormalizedJuliaField hd f μ)
    {N : ℕ} {D : Set ℂ} {P Q : ℂ → S} {G : ℂ → ℂ}
    (hP : Holomorphic (M := .plane) (N := .sphere) univ P) (hiP : Injective P)
    (hQ : Holomorphic (M := .plane) (N := .sphere) univ Q)
    (hG : Holomorphic (M := .plane) (N := .plane) D G) (hiG : InjOn G D)
    (heq : EqOn (Q ∘ G) (iter f N ∘ P) D) :
    CoefficientSpec.planeSphereBeltramiPull P μ =ᵐ[DiskSpec.planeArea.restrict D]
      CoefficientSpec.planeBeltramiPull G (CoefficientSpec.planeSphereBeltramiPull Q μ) := by
  have hPl := holomorphic_restrict hP hG.1 (subset_univ _)
  have hnP := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hG.1 hiP.injOn
  have hnG := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hG.1 hiG
  have hInv : CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere)
      (iter f N) μ =ᵐ[DiskSpec.sphericalArea.restrict univ] (μ : S → ℂ) := by
    rw [coefficientPull_coordinates.2.2]
    exact juliaField_iterate hd f μ hμ.1 N
  have h₁ := coefficientPull_comp (μ : S → ℂ) hPl hnP (iterate_holomorphic f N) (mapsTo_univ _ _)
  have h₂ := coefficientPull_ae hPl hnP isOpen_univ (mapsTo_univ _ _) hInv
  have h₃ := coefficientPull_comp (μ : S → ℂ) hG hnG hQ (mapsTo_univ _ _)
  have hac : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (Q ∘ G) μ
      =ᵐ[DiskSpec.planeArea.restrict D]
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (iter f N ∘ P) μ :=
    (ae_restrict_mem hG.1.measurableSet).mono fun _ hz =>
    pull_eqOn_of_eqOn hG.1 heq (μ : S → ℂ) hz
  have h := h₂.symm.trans (h₁.symm.trans (hac.symm.trans h₃))
  rwa [coefficientPull_coordinates.2.1 P, coefficientPull_coordinates.2.1 Q,
    coefficientPull_coordinates.1] at h

end CriticalSuffix

namespace CriticalSuffix

open GermSpec CompactConvergenceSpec
open CoefficientSpec
open private localL1_congr from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport
open private chart_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private physical_holo physical_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShrinkInverse

local notation "A" => DiskSpec.A
local notation "S" => DiskSpec.S
local notation "disk" => DiskSpec.disk
local notation "iter" => RatdefsSpec.ratIterate
local notation "area" => DiskSpec.planeArea

private theorem angular_congr {ι : Type*} {l : Filter ι} {v w : ι → ℂ → ℂ}
    (he : ∀ᶠ n in l, v n =ᵐ[area] w n)
    {z : ℂ} (h : AngularSingularity l (fun _ => univ) v z) :
    AngularSingularity l (fun _ => univ) w z := by
  obtain ⟨r, hr, τ, ν, hτ, hnorm, hreg, hν, hlim⟩ := h
  refine ⟨r, hr, τ, ν, hτ, hnorm, hreg, hν, ?_⟩
  exact localL1_congr hlim (fun _ _ _ => Eventually.of_forall fun _ => subset_univ _)
    Filter.EventuallyEq.rfl (fun K _ _ => he.mono fun _ hn => ae_mono Measure.restrict_le_self hn)

private theorem landing_in_chart {d : ℕ} {f : RatdefsSpec.Rat d} {u : FreeUltrafilter}
    (data : CriticalFlightData f u) :
    Tendsto data.r (freeFilter u) (𝓝 0) ∧
    ∀ᶠ n in freeFilter u, data.toCriticalFlightSegment.landing n ∈
      (sphereCoordinate data.qCoord).source := by
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨b, C, htarget⟩ := data.target
  have hbt : 0 < b := by
    obtain ⟨n, hn⟩ := htarget.exists
    exact hn.2.2.2.2.2.1
  have hrc : Tendsto data.r (freeFilter u) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let a := data.toCriticalFlightSegment
    obtain ⟨i, hi⟩ := a.levels.uniform_decay (b * ε) (mul_pos hbt he)
    filter_upwards [a.levels.base_tendsto.eventually_ge_atTop i, htarget] with n hn ht
    have hrpos := ht.2.2.2.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hrpos]
    have hsmall := (le_abs_self _).trans_lt (hi n _ hn _ a.q_julia)
    exact (mul_lt_mul_iff_right₀ hbt).mp (ht.2.2.2.2.2.2.2.1.trans_lt hsmall)
  refine ⟨hrc, ?_⟩
  have hq : data.q.val ∈ (sphereCoordinate data.qCoord).source := by
    obtain ⟨n, hn⟩ := htarget.exists
    exact hn.2.2.1
  let P := A data.qCoord data.qPhase data.q.val 1
  have hP : ContinuousAt P 0 := ((Germs.holomorphic_iff _ _).mp
    (physical_holo data.qCoord data.qPhase data.q.val 1)).2 0 trivial |>.1
  have hP0 : P 0 = data.q.val := physical_zero _ _ _ hq _
  have hrz : Tendsto (fun n => (data.r n : ℂ) * data.landingCoords n) (freeFilter u) (𝓝 0) := by
    have he := ((Complex.continuous_ofReal.tendsto 0).comp hrc).mul data.landing_tendsto
    rw [Complex.ofReal_zero, zero_mul] at he
    exact he
  have hy := (show Tendsto P (𝓝 (0 : ℂ)) (𝓝 (P 0)) from hP).comp hrz
  rw [hP0] at hy
  have hk : IsOpen (sphereCoordinate data.qCoord).source :=
    chart_open (M := .sphere) data.qCoord
  filter_upwards [hy.eventually (hk.mem_nhds hq), data.landing_eq] with n hn he
  rw [← he]
  have heq : P ((data.r n : ℂ) * data.landingCoords n) =
      A data.qCoord data.qPhase data.q.val (data.r n) (data.landingCoords n) := by
    simp [P, DiskSpec.A]
  change P ((data.r n : ℂ) * data.landingCoords n) ∈ (sphereCoordinate data.qCoord).source at hn
  rwa [heq] at hn

end CriticalSuffix

local notation "A" => DiskSpec.A
local notation "disk" => DiskSpec.disk
local notation "iter" => RatdefsSpec.ratIterate
local notation "area" => DiskSpec.planeArea

open private physical_holo physical_inj from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShrinkInverse
open private FinalWidthLimit.in_width_chart FinalWidthLimit.finite_ultralimit
  FinalWidthLimit.normalized_limit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWidthLimit
open private physical_field_aestronglyMeasurable physical_field_norm_le
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
open private degree_one_of_chart_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

open CriticalSuffix GermSpec CompactConvergenceSpec CoefficientSpec in
theorem criticalFlightSuffixLimit : criticalFlightSuffixLimit_type := by
  intro d f u data c p q a hv P Q F D Tn
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨hpos, hs, _, _, θ, hreg⟩ := criticalFlightRegularSource data
  obtain ⟨b, B, hb, _, hbt⟩ := criticalFlightSquareScales data
  have hcrit : 1 < DegreeDefsSpec.localDegree f.val a.p.val := a.p.property.2
  have hangular := trAngular_critical_value u.val (k := c) (v := p) (t := a.suffixRadius)
    data.normalized hcrit hs hreg hv ⟨b, B, hb, hbt⟩
  obtain ⟨C, κ, L, hC, hκ, hL, hgeo⟩ := suffix_geometry data
  obtain ⟨hr, hyc⟩ := landing_in_chart data
  have hw : ∀ᶠ n in freeFilter u, 0 < a.suffixWidth n := hgeo.mono fun _ h => h.2.1
  have hw0 : Tendsto a.suffixWidth (freeFilter u) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hcr : Tendsto (fun n => C * data.r n) (freeFilter u) (𝓝 0) := by
      simpa using hr.const_mul C
    filter_upwards [hgeo, hcr.eventually (gt_mem_nhds hε)] with n hn hsmall
    rw [Real.dist_eq, sub_zero, abs_of_pos hn.2.1]
    exact hn.2.2.1.trans_lt (by simpa using hsmall)
  have hA : ∀ᶠ n in freeFilter u, ∀ z ∈ disk 0 κ,
      P n z ∈ DiskSpec.sphericalDisk a.criticalValue (κ * a.suffixRadius n) := by
    filter_upwards [hpos] with n hn z hz
    change DiskSpec.sphericalDist a.criticalValue (P n z) < _
    rw [show P n z = A c p a.criticalValue (a.suffixRadius n) z from rfl,
      physicalChart_dist c p _ hv _ hn.2]
    have hz' : ‖z‖ < κ := by simpa [DiskSpec.disk, dist_zero_right] using hz
    exact (Real.arctan_le_self (mul_nonneg hn.2.le (norm_nonneg _))).trans_lt
      (by rw [mul_comm κ]; exact mul_lt_mul_of_pos_left hz' hn.2)
  have hbound : ∀ᶠ n in freeFilter u, ∀ z ∈ P n '' disk 0 κ,
      DiskSpec.sphericalDist (a.landing n) (F n z) ≤ L * a.suffixWidth n := by
    filter_upwards [hA, hgeo] with n ha hg z hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact (hg.2.2.2.2.2 (ha v hv)).le
  obtain ⟨H, hH, hlarge⟩ := FinalWidthLimit.in_width_chart (c := fun _ => data.qCoord) (p := fun _ => q)
    (fun n => P n '' disk 0 κ) F hL hw0 hw hyc hbound
  have hbounded : ∀ᶠ n in freeFilter u, disk 0 κ ⊆ D n ∧ MapsTo (Tn n) (disk 0 κ) (disk 0 H) := by
    filter_upwards [hA, hgeo, hlarge] with n hn hg hb
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨v, _, he⟩ := hb (P n z) ⟨z, hz, rfl⟩
      exact ⟨hg.2.2.2.1 (hn z hz), ⟨v, he⟩⟩
    · intro z hz
      obtain ⟨v, hv, he⟩ := hb (P n z) ⟨z, hz, rfl⟩
      change Q n v = F n (P n z) at he
      change Function.invFunOn (Q n) univ (F n (P n z)) ∈ _
      rw [← he, (physical_inj data.qCoord q _ hg.2.1).injOn.leftInvOn_invFunOn (mem_univ v)]
      exact hv
  have hnorm : ∀ᶠ n in freeFilter u,
      Holomorphic (M := .plane) (N := .plane) (D n) (Tn n) ∧
      Tn n 0 = 0 ∧ ‖deriv (Tn n) 0‖ = 1 ∧ EqOn (Q n ∘ Tn n) (F n ∘ P n) (D n) := by
    filter_upwards [hpos, hw, hyc, a.critical_source, flight_membership a] with n hp hw hc hn hnmem
    have hy : F n a.criticalValue = a.landing n := by
      change iter f (a.length n - 1) (f.val a.p.val) = _
      rw [orbit_add, Nat.sub_add_cancel (show 1 ≤ a.length n from (a.levels.history n).length_pos)]
      rfl
    obtain ⟨_, _, hh⟩ := thicknessData a.levels.uniform_thickness
    exact coordinate_normalization f _ (hh _ (level_mem_family a.levels n _)).1.1
      hy hnmem.2 hv hc hp.2 hw rfl
  obtain ⟨T, hT⟩ := FinalWidthLimit.finite_ultralimit (B := disk 0 κ) Metric.isOpen_ball
    (hnorm.mono fun _ hn => hn.1)
    (fun K _ hK => ⟨H, hH, hbounded.mono fun _ hn => ⟨hK.trans hn.1, hn.2.mono_left hK⟩⟩)
  obtain ⟨_, hT0, hTnorm, R, hR, hsub, hTuniv⟩ :=
    FinalWidthLimit.normalized_limit (Metric.mem_ball_self hκ) hT (hnorm.mono fun _ h => ⟨h.2.1, h.2.2.1⟩)
  have hRT : HolomorphicConvergence (M := .plane) (N := .plane)
      (freeFilter u) D Tn (disk 0 R) T := by
    exact ⟨Metric.isOpen_ball, hT.2.1,
      fun K hK hKR => hT.2.2.1 K hK (hKR.trans hsub),
      fun K hK hKR => hT.2.2.2 K hK (hKR.trans hsub)⟩
  refine ⟨⟨C, hC, hgeo.mono fun _ h => ⟨h.2.1, h.2.2.1⟩⟩,
    ⟨R, hR, T, hRT, hTuniv, hT0, hTnorm⟩, hangular, ?_⟩
  let V := disk (0 : ℂ) R
  let Up := fun n => planeSphereBeltramiPull (P n) data.μ
  let Vp := fun n => planeSphereBeltramiPull (Q n) data.μ
  have hUm (n : ℕ) : AEStronglyMeasurable (Up n) (DiskSpec.planeArea.restrict univ) := by
    rw [Measure.restrict_univ]
    exact physical_field_aestronglyMeasurable c p a.criticalValue (a.suffixRadius n) data.μ
  have hVm (n : ℕ) : AEStronglyMeasurable (Vp n) (DiskSpec.planeArea.restrict univ) := by
    rw [Measure.restrict_univ]
    exact physical_field_aestronglyMeasurable data.qCoord q (a.landing n) (a.suffixWidth n) data.μ
  let Us : ℕ → PlaneCoefficient univ := fun n => AEEqFun.mk (Up n) (hUm n)
  let Vs : ℕ → PlaneCoefficient univ := fun n => AEEqFun.mk (Vp n) (hVm n)
  have hUs (n : ℕ) : (Us n : ℂ → ℂ) =ᵐ[DiskSpec.planeArea] Up n := by
    simpa only [Measure.restrict_univ] using AEEqFun.coeFn_mk (Up n) (hUm n)
  have hVs (n : ℕ) : (Vs n : ℂ → ℂ) =ᵐ[DiskSpec.planeArea] Vp n := by
    simpa only [Measure.restrict_univ] using AEEqFun.coeFn_mk (Vp n) (hVm n)
  have hlocal : ∀ᶠ n in freeFilter u, Holomorphic (M := .plane) (N := .plane) V (Tn n) ∧
      InjOn (Tn n) V ∧ EqOn (Q n ∘ Tn n) (F n ∘ P n) V := by
    filter_upwards [hgeo, hA, hpos, hbounded, hnorm] with n hg hA hp hd hn
    have hVD := hsub.trans hd.1
    refine ⟨holomorphic_restrict hn.1 Metric.isOpen_ball hVD, ?_, hn.2.2.2.mono hVD⟩
    intro z hz w hw he
    apply (physical_inj c p a.criticalValue hp.2)
    apply hg.2.2.2.2.1.2 (hA z (hsub hz)) (hA w (hsub hw))
    exact (hn.2.2.2 (hVD hz)).symm.trans ((congrArg (Q n) he).trans (hn.2.2.2 (hVD hw)))
  have hconv : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun _ => V) Tn V T :=
    ⟨Metric.isOpen_ball, hlocal.mono fun _ hn => hn.1,
      fun _ _ hK => Eventually.of_forall fun _ => hK, hRT.2.2.2⟩
  have h0 : (0 : ℂ) ∈ V := Metric.mem_ball_self hR
  have hdeg : degree (M := .plane) (N := .plane) T 0 = 1 := by
    apply degree_one_of_chart_derivative (c := ()) (d := ()) (holomorphicLimit hRT) h0 trivial trivial
    change deriv T 0 ≠ 0
    intro h
    simp [h] at hTnorm
  have hboundedCoeffs : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in freeFilter u,
      (∀ᵐ z ∂DiskSpec.planeArea, ‖Us n z‖ ≤ C) ∧ (∀ᵐ z ∂DiskSpec.planeArea, ‖Vs n z‖ ≤ C) := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hpos, hw] with n hp hw
    constructor
    · filter_upwards [hUs n, physical_field_norm_le c p _ hp.2 data.normalized.2] with z hz h
      exact hz.symm ▸ h
    · filter_upwards [hVs n, physical_field_norm_le data.qCoord q _ hw data.normalized.2] with z hz h
      exact hz.symm ▸ h
  have hh : ∀ᶠ n in freeFilter u, (Us n : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict V]
      planeBeltramiPull (Tn n) (Vs n) := by
    filter_upwards [hlocal, hpos] with n hg hpn
    have hp := suffix_pullback data.normalized
      (physical_holo c p a.criticalValue (a.suffixRadius n))
      (physical_inj c p a.criticalValue hpn.2)
      (physical_holo data.qCoord q (a.landing n) (a.suffixWidth n)) hg.1 hg.2.1 hg.2.2
    have hcg := coefficientPull_ae (M := .plane) (N := .plane) hg.1
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) Metric.isOpen_ball hg.2.1) isOpen_univ
      (mapsTo_univ _ _) (by
        change Vp n =ᵐ[DiskSpec.planeArea.restrict univ] (Vs n : ℂ → ℂ)
        simpa only [Measure.restrict_univ] using (hVs n).symm)
    rw [coefficientPull_coordinates.1, coefficientPull_coordinates.1] at hcg
    have hSrc : (Us n : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict V] Up n :=
      ae_mono Measure.restrict_le_self (hUs n)
    exact hSrc.trans (hp.trans hcg)
  have he := trAngular_transport Us Vs hconv h0 isOpen_univ (mem_univ (T 0))
    (fun _ _ _ => Eventually.of_forall fun _ => subset_univ _)
    (fun _ _ _ => Eventually.of_forall fun _ => subset_univ _) hdeg hboundedCoeffs
    (by simpa only [preimage_univ, inter_univ, univ_inter] using hh)
  have hv := he.mp (angular_congr (Eventually.of_forall fun n => (hUs n).symm) hangular)
  rw [hT0] at hv
  exact angular_congr (Eventually.of_forall hVs) hv

end YeChenII
