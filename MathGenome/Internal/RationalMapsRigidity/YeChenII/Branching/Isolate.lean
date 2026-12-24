import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Isolate
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.EnDiskarea
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Obstacles
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.PeriodCover
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.PeriodWeight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.EnDiskarea
open Set Filter Function Metric
open scoped Topology

namespace YeChenII

open DiskSpec (unitDisk disk S)
open LimitSpec (TendstoLocallyUniformlyOn chartInverse)
open CompactConvergenceSpec (HolomorphicConvergence)
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private physical_chart_analytic physical_chart_structure from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Obstacles
open private sphericalDist_le_diam from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill

private theorem diskExhaustion {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ unitDisk) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ K ⊆ disk 0 r := by
  by_cases he : K.Nonempty
  · obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn he continuous_norm.continuousOn
    have hn : ‖z‖ < 1 := by
      simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hKU hz
    refine ⟨(‖z‖ + 1) / 2, by linarith [norm_nonneg z], by linarith, ?_⟩
    intro w hw
    have hle : ‖w‖ ≤ ‖z‖ := hm hw
    simpa [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using
      (show ‖w‖ < (‖z‖ + 1) / 2 by linarith)
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    exact ⟨1 / 2, by norm_num, by norm_num, empty_subset _⟩

/-- Agreement of the two limits on the covering disk transfers to compact
sets of its limiting image. Compact containment follows from inversion. -/
private theorem returnOnLimitImage {ι : Type} (l : Filter ι) [l.NeBot]
    {Z Q M : ι → ℂ → ℂ} {dom : ι → Set ℂ} {z₀ : ℂ → ℂ}
    (hz₀ : DiskSpec.HolomorphicOn unitDisk z₀) (hzinj : InjOn z₀ unitDisk)
    (hZ : ∀ r : ℝ, 0 < r → r < 1 →
      HolomorphicConvergence (M := .plane) (N := .plane)
        l (fun _ => disk 0 r) Z (disk 0 r) z₀)
    (hZi : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ i in l, InjOn (Z i) (disk 0 r))
    (hQ : TendstoLocallyUniformlyOn l dist (fun _ => unitDisk) Q unitDisk z₀)
    (hEq : ∀ r : ℝ, 0 < r → r < 1 →
      ∀ᶠ i in l, MapsTo (Z i) (disk 0 r) (dom i) ∧ EqOn (M i ∘ Z i) (Q i) (disk 0 r)) :
    TendstoLocallyUniformlyOn l dist dom M (z₀ '' unitDisk) id := by
  have cover (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ z₀ '' unitDisk) :
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ i in l, K ⊆ Z i '' disk 0 r := by
    have hi := inverse_holomorphic (M := .plane) (N := .plane) hz₀ hzinj
    have hc : ContinuousOn (chartInverse unitDisk z₀) (z₀ '' unitDisk) :=
      fun x hx => (hi.2 x hx).continuousAt.continuousWithinAt
    let K' := chartInverse unitDisk z₀ '' K
    have hK' : IsCompact K' := hK.image_of_continuousOn (hc.mono hKD)
    have hK'U : K' ⊆ unitDisk := by
      rintro _ ⟨x, hx, rfl⟩
      exact invFunOn_mem (hKD hx)
    obtain ⟨r, hr, hr1, hKr⟩ := diskExhaustion hK' hK'U
    have hKZ : K ⊆ z₀ '' disk 0 r := by
      intro x hx
      exact ⟨chartInverse unitDisk z₀ x, hKr (mem_image_of_mem _ hx), invFunOn_eq (hKD hx)⟩
    have hInv := inverseOnCompacta (hZ r hr hr1)
      (hzinj.mono (Metric.ball_subset_ball hr1.le)) (hZi r hr hr1)
    exact ⟨r, hr, hr1, hInv.2.2.1 K hK hKZ⟩
  constructor
  · intro K hK hKD
    obtain ⟨r, hr, hr1, hKZ⟩ := cover K hK hKD
    filter_upwards [hKZ, hEq r hr hr1] with i hKi hi x hx
    obtain ⟨v, hv, rfl⟩ := hKi hx
    exact hi.1 hv
  · intro K hK hKD ε hε
    obtain ⟨r, hr, hr1, hKZ⟩ := cover K hK hKD
    let r' := (r + 1) / 2
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr'1 : r' < 1 := by dsimp [r']; linarith
    let C : Set ℂ := Metric.closedBall 0 r
    have hC : IsCompact C := isCompact_closedBall _ _
    have hCZ : C ⊆ disk 0 r' := Metric.closedBall_subset_ball hrr'
    have hCU : C ⊆ unitDisk := Metric.closedBall_subset_ball hr1
    filter_upwards [hKZ, hEq r hr hr1,
      (hZ r' (hr.trans hrr') hr'1).2.2.2 C hC hCZ (ε / 2) (half_pos hε),
      hQ.2 C hC hCU (ε / 2) (half_pos hε)] with i hKi hi hz hq x hx
    obtain ⟨v, hv, rfl⟩ := hKi hx
    have hvC : v ∈ C := Metric.ball_subset_closedBall hv
    have ht := dist_triangle (Q i v) (z₀ v) (Z i v)
    rw [dist_comm (z₀ v) (Z i v)] at ht
    change dist (M i (Z i v)) (Z i v) < ε
    rw [show M i (Z i v) = Q i v from hi.2 hv]
    have hzv : dist (Z i v) (z₀ v) < ε / 2 := hz v hvC
    linarith only [ht, hzv, hq v hvC]


open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (A UnitPhase sphericalDisk sphericalDiam PlaneSphereHolomorphicOn)
open CoverdefsSpec (IsPointedDiskCover)

private theorem physicalChart_zero (c : SphereCoordinate) (u : UnitPhase) (y : S)
    (hy : y ∈ (sphereCoordinate c).source) (s : ℝ) : A c u y s 0 = y := by
  change DiskSpec.rotationAt c u y (DiskSpec.sphereFinite ((s : ℂ) * 0)) = y
  rw [mul_zero]
  exact rotationAt_center c u y hy

/-- Shrinkage in the spherical metric gives finiteness of the rescaled
cover on each fixed smaller disk, even as the chart scale tends to zero. -/
private theorem rescaledCoverOnDisk {ι : Type} {l : Filter ι}
    {c : ι → SphereCoordinate} {phase : ι → UnitPhase} {y : ι → S}
    {s : ι → ℝ} {π : ι → ℂ → S} {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hcharts : ∀ᶠ i in l, y i ∈ (sphereCoordinate (c i)).source ∧ 0 < s i)
    (hπ : ∀ᶠ i in l, PlaneSphereHolomorphicOn unitDisk (π i) ∧ π i 0 = y i)
    (hshrink : ∀ᶠ i in l, sphericalDiam (π i '' Metric.closedBall 0 r) < Real.pi / 4) :
    let P := fun i => A (c i) (phase i) (y i) (s i)
    let Z := fun i => chartInverse univ (P i) ∘ π i
    ∀ᶠ i in l, MapsTo (π i) (disk 0 r) (P i '' univ) ∧
      DiskSpec.HolomorphicOn (disk 0 r) (Z i) ∧ Z i 0 = 0 ∧
      EqOn (P i ∘ Z i) (π i) (disk 0 r) := by
  dsimp only
  filter_upwards [hcharts, hπ, hshrink] with i hi hc hd
  let P := A (c i) (phase i) (y i) (s i)
  have hp := physical_chart_analytic (c := c i) (phase := phase i) (y := y i) hi.2
  have hPi := (physical_chart_structure (c := c i) (phase := phase i) (y := y i) hi.2).2.1
  have hmap : MapsTo (π i) (disk 0 r) (P '' univ) := by
    intro z hz
    have hzcl : z ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hz
    have h0cl : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := Metric.mem_closedBall_self hr.le
    have hdist := (sphericalDist_le_diam (mem_image_of_mem (π i) h0cl)
      (mem_image_of_mem (π i) hzcl)).trans_lt hd
    rw [hc.2] at hdist
    have hsph : π i z ∈ DiskSpec.sphericalDisk (y i) (Real.pi / 4) := hdist
    rw [← physicalChart_disk (c i) (phase i) (y i) hi.1 (s i) hi.2 (Real.pi / 4)
      (by positivity) (by linarith [Real.pi_pos])] at hsph
    exact image_mono (subset_univ _) hsph
  have hπ' : PlaneSphereHolomorphicOn (disk 0 r) (π i) :=
    ⟨Metric.isOpen_ball, fun z hz => hc.1.2 z (Metric.ball_subset_ball hr1.le hz)⟩
  have hZ := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
    hπ' (inverse_holomorphic hp hPi.injOn) hmap
  refine ⟨hmap, hZ, ?_, fun z hz => invFunOn_eq (hmap hz)⟩
  change chartInverse univ P (π i 0) = 0
  rw [hc.2, ← physicalChart_zero (c i) (phase i) (y i) hi.1 (s i)]
  exact hPi.injOn.leftInvOn_invFunOn (mem_univ 0)


open private bounded_holomorphic_ultralimit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Obstacles

private theorem eval_tendsto {ι : Type} {l : Filter ι} {F : ι → ℂ → ℂ}
    {V : Set ℂ} {g : ℂ → ℂ} {domains : ι → Set ℂ}
    (h : TendstoLocallyUniformlyOn l dist domains F V g) {z : ℂ} (hz : z ∈ V) :
    Tendsto (fun i => F i z) l (𝓝 (g z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (h.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε).mono fun _ hi =>
    hi z (mem_singleton z)

/-- Take the compact-open ultralimit using individual smaller disks. -/
private theorem locallyBoundedDiskLimit {ι : Type} (u : Ultrafilter ι) {F : ι → ℂ → ℂ}
    (hF : ∀ r : ℝ, 0 < r → r < 1 → ∃ B > (0 : ℝ), ∀ᶠ i in u.toFilter,
      DiskSpec.HolomorphicOn (disk 0 r) (F i) ∧ ∀ z ∈ disk 0 r, ‖F i z‖ ≤ B) :
    ∃ G : ℂ → ℂ, DiskSpec.HolomorphicOn unitDisk G ∧
      TendstoLocallyUniformlyOn u.toFilter dist (fun _ => unitDisk) F unitDisk G := by
  classical
  let : u.toFilter.NeBot := u.neBot
  let I := Set.Ioo (0 : ℝ) 1
  have hex (r : I) : ∃ g : ℂ → ℂ, DiskSpec.HolomorphicOn (disk 0 r.val) g ∧
      TendstoLocallyUniformlyOn u.toFilter dist (fun _ => disk 0 r.val) F (disk 0 r.val) g := by
    obtain ⟨B, hB, hBd⟩ := hF r.val r.property.1 r.property.2
    exact bounded_holomorphic_ultralimit u Metric.isOpen_ball F hB hBd
  choose g hg using hex
  have radius (z : ℂ) (hz : z ∈ unitDisk) : ∃ r : I, z ∈ disk 0 r.val := by
    obtain ⟨r, hr, hr1, hz'⟩ := diskExhaustion (K := {z}) isCompact_singleton
      (singleton_subset_iff.mpr hz)
    exact ⟨⟨r, hr, hr1⟩, hz' (mem_singleton z)⟩
  let G (z : ℂ) := if hz : z ∈ unitDisk then g (radius z hz).choose z else 0
  have hEq (r : I) : EqOn G (g r) (disk 0 r.val) := by
    intro z hz
    have hzu : z ∈ unitDisk := Metric.ball_subset_ball r.property.2.le hz
    rw [show G z = g (radius z hzu).choose z by simp only [G, dite_eq_left hzu]]
    exact tendsto_nhds_unique
      (eval_tendsto (hg _).2 (radius z hzu).choose_spec) (eval_tendsto (hg r).2 hz)
  refine ⟨G, ⟨Metric.isOpen_ball, ?_⟩, fun K _ hKU => Eventually.of_forall fun _ => hKU, ?_⟩
  · intro z hz
    obtain ⟨r, hr⟩ := radius z hz
    apply ((hg r).1.2 z hr).congr_of_eventuallyEq
    exact (show ∀ᶠ w in 𝓝 z, w ∈ disk 0 r.val from Metric.isOpen_ball.mem_nhds hr).mono
      fun w hw => hEq r hw
  · intro K hK hKU ε hε
    obtain ⟨r, hr, hr1, hKr⟩ := diskExhaustion hK hKU
    let t : I := ⟨r, hr, hr1⟩
    exact ((hg t).2.2 K hK hKr ε hε).mono fun i hi z hz => by
      rw [hEq t (hKr hz)]
      exact hi z hz

/-- The identity germ identifies the two plane limits by analytic continuation. -/
private theorem terminalLimitsAgree {ι : Type} {l : Filter ι} [l.NeBot]
    {Z Q M : ι → ℂ → ℂ} {zm qm : ℂ → ℂ} {domains : ι → Set ℂ} {R : ℝ}
    (hR : 0 < R) (hz0 : zm 0 = 0)
    (hz : DiskSpec.HolomorphicOn unitDisk zm) (hq : DiskSpec.HolomorphicOn unitDisk qm)
    (hZ : TendstoLocallyUniformlyOn l dist (fun _ => unitDisk) Z unitDisk zm)
    (hQ : TendstoLocallyUniformlyOn l dist (fun _ => unitDisk) Q unitDisk qm)
    (hM : TendstoLocallyUniformlyOn l dist domains M (disk 0 R) id)
    (hEq : ∀ z ∈ unitDisk, ∀ᶠ i in l, M i (Z i z) = Q i z) :
    EqOn zm qm unitDisk := by
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hevent : zm =ᶠ[𝓝 (0 : ℂ)] qm := by
    have hzm : ContinuousAt zm 0 := (hz.2 0 h0).continuousAt
    let T := disk 0 (R / 2)
    have ht : T ∈ 𝓝 (zm 0) := by rw [hz0]; exact Metric.ball_mem_nhds _ (half_pos hR)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one, hzm ht] with x hx hxm
    have hzlim := eval_tendsto hZ hx
    have htin : ∀ᶠ i in l, Z i x ∈ T := hzlim (Metric.isOpen_ball.mem_nhds hxm)
    have hMZ : Tendsto (fun i => M i (Z i x)) l (𝓝 (zm x)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hcompact := hM.2 (Metric.closedBall 0 (R / 2)) (isCompact_closedBall _ _)
        (Metric.closedBall_subset_ball (half_lt_self hR)) (ε / 2) (half_pos hε)
      filter_upwards [hcompact, htin, Metric.tendsto_nhds.mp hzlim (ε / 2) (half_pos hε)]
        with i hi ha hb
      have hc := hi (Z i x) (Metric.ball_subset_closedBall ha)
      change dist (M i (Z i x)) (Z i x) < ε / 2 at hc
      exact (dist_triangle _ (Z i x) _).trans_lt (by linarith)
    exact tendsto_nhds_unique hMZ ((eval_tendsto hQ hx).congr' (Filter.EventuallyEq.symm (hEq x hx)))
  have hana {f : ℂ → ℂ} (hf : DiskSpec.HolomorphicOn unitDisk f) :
      AnalyticOnNhd ℂ f unitDisk :=
    fun x hx => ((show DifferentiableOn ℂ f unitDisk from fun z hz => (hf.2 z hz).differentiableWithinAt).analyticOnNhd hf.1) x hx
  exact (hana hz).eqOn_of_preconnected_of_eventuallyEq (hana hq)
    (convex_ball (0 : ℂ) 1).isPreconnected h0 hevent

/-- An identity limit near each point gives the plane compact conclusion. -/
private theorem returnOnPlane {ι : Type} {l : Filter ι}
    {domains : ι → Set ℂ} {M : ι → ℂ → ℂ}
    (h : ∀ w : ℂ, ∃ D : Set ℂ, IsOpen D ∧ w ∈ D ∧
      TendstoLocallyUniformlyOn l dist domains M D id) :
    TendstoLocallyUniformlyOn l dist domains M univ id := by
  classical
  choose D hDo hDw hD using h
  have localCompact (w : ℂ) : ∃ C : Set ℂ, C ∈ 𝓝 w ∧ IsCompact C ∧ C ⊆ D w := by
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp (hDo w) w (hDw w)
    exact ⟨Metric.closedBall w (r / 2), Metric.closedBall_mem_nhds w (half_pos hr),
      isCompact_closedBall _ _, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrD⟩
  choose C hCn hCc hCD using localCompact
  have finiteTest (K : Set ℂ) (hK : IsCompact K) (p : ι → ℂ → Prop)
      (hp : ∀ w : ℂ, ∀ᶠ i in l, ∀ x ∈ C w, p i x) :
      ∀ᶠ i in l, ∀ x ∈ K, p i x := by
    obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover C (fun x _ => hCn x)
    have hr := (t.eventually_all).mpr (fun w _ => hp w)
    filter_upwards [hr] with i hi x hx
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact hi w hw x hxw
  exact ⟨fun K hK _ => finiteTest K hK (fun i x => x ∈ domains i)
    (fun w => (hD w).1 (C w) (hCc w) (hCD w)),
    fun K hK _ ε hε => finiteTest K hK (fun i x => dist (M i x) (id x) < ε)
      (fun w => (hD w).2 (C w) (hCc w) (hCD w) ε hε)⟩

open BranchdefsSpec (IsProperAnalyticBoundaryMap weightedRamification)
open DiskSpec (sphereFinite finiteChart unitCircle UnivalentOn)

private theorem rotationOfEventuallyProperLifts
    (hrotation : EnDiskareaSpec.enDiskareaRotation_type.{0})
    {ι : Type} {l : Filter ι} [l.NeBot] {V : ι → Set S} {p : ι → S → S}
    {π : ι → ℂ → S} {x : ι → S} {B : ℝ} {L : ℂ → ℂ}
    (hgood : ∀ᶠ i in l, IsProperAnalyticBoundaryMap (V i) (sphereFinite '' unitDisk) (p i) ∧
      p i (x i) = sphereFinite 0 ∧
      (weightedRamification (V i) (p i) (x i) : EReal) ≤ (B : EReal) ∧
      IsPointedDiskCover (V i) (x i) (π i))
    (hL : TendstoLocallyUniformlyOn l dist (fun _ => unitDisk)
      (fun i => finiteChart ∘ p i ∘ π i) unitDisk L)
    (hu : UnivalentOn unitDisk L) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn L (fun z => c * z) unitDisk := by
  classical
  obtain ⟨i₀, hi₀⟩ := hgood.exists
  let good (i : ι) := IsProperAnalyticBoundaryMap (V i) (sphereFinite '' unitDisk) (p i) ∧
    p i (x i) = sphereFinite 0 ∧
    (weightedRamification (V i) (p i) (x i) : EReal) ≤ (B : EReal) ∧
    IsPointedDiskCover (V i) (x i) (π i)
  let j (i : ι) := if good i then i else i₀
  have hj (i : ι) : good (j i) := by
    dsimp [j]
    split
    · assumption
    · exact hi₀
  have he : j =ᶠ[l] id := hgood.mono fun i hi => ite_eq_left (show good i from hi)
  apply hrotation (ι := ι) l (M := B) (V := V ∘ j) (p := p ∘ j) (x := x ∘ j)
    (π := π ∘ j) (fun i => (hj i).1) (fun i => (hj i).2.1)
    (fun i => (hj i).2.2.1) (fun i => (hj i).2.2.2) _ hu
  refine ⟨hL.1, fun K hK hKU ε hε => ?_⟩
  filter_upwards [hL.2 K hK hKU ε hε, he] with i hi hji z hz
  simpa only [Function.comp_apply, hji, id_eq] using hi z hz

private theorem rotationImage {L G : ℂ → ℂ} {D : Set ℂ}
    (hrot : ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn L (fun z => c * z) unitDisk)
    (hG : G '' unitDisk = D) :
    (G ∘ L) '' unitDisk = D := by
  obtain ⟨c, hc, he⟩ := hrot
  have hc₀ : c ≠ 0 := by intro h; simp [h] at hc
  have hL : L '' unitDisk = unitDisk := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      apply mem_ball_zero_iff.mpr
      rw [he hw, norm_mul, hc, one_mul]
      exact mem_ball_zero_iff.mp hw
    · intro hz
      refine ⟨z / c, ?_, ?_⟩
      · exact mem_ball_zero_iff.mpr (by
          rw [norm_div, hc, div_one]
          exact mem_ball_zero_iff.mp hz)
      · rw [he (mem_ball_zero_iff.mpr (by
          rw [norm_div, hc, div_one]
          exact mem_ball_zero_iff.mp hz))]
        change c * (z / c) = z
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc₀]
  change (fun z => G (L z)) '' unitDisk = D
  rw [← image_image G L unitDisk, hL, hG]

/-- Central derivative bounds and univalence on each smaller disk yield a
univalent compact-open limit on the full disk. -/
private theorem univalentDiskLimit {ι : Type} (u : Ultrafilter ι) {Z : ι → ℂ → ℂ}
    (hZ : ∀ r : ℝ, 0 < r → r < 1 →
      ∀ᶠ i in u.toFilter, UnivalentOn (disk 0 r) (Z i))
    (h0 : ∀ᶠ i in u.toFilter, Z i 0 = 0)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hd : ∀ᶠ i in u.toFilter, b ≤ ‖deriv (Z i) 0‖ ∧ ‖deriv (Z i) 0‖ ≤ B) :
    ∃ z₀ : ℂ → ℂ, UnivalentOn unitDisk z₀ ∧ z₀ 0 = 0 ∧
      TendstoLocallyUniformlyOn u.toFilter dist (fun _ => unitDisk) Z unitDisk z₀ := by
  let : u.toFilter.NeBot := u.neBot
  have estimate (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
      ∃ C > (0 : ℝ), ∀ᶠ i in u.toFilter, ∀ z ∈ disk 0 r, ∀ w ∈ disk 0 r,
        b / C / C * ‖z - w‖ ≤ ‖Z i z - Z i w‖ ∧
        ‖Z i z‖ ≤ C * B * r := by
    let R := (r + 1) / 2
    have hrR : r < R := by dsimp [R]; linarith
    have hR : 0 < R := hr.trans hrR
    have hR1 : R < 1 := by dsimp [R]; linarith
    obtain ⟨C, hC, hest⟩ := koebeTwoPoint (r / R) (div_nonneg hr.le hR.le)
      ((div_lt_one hR).mpr hrR)
    have hC0 : 0 < C := zero_lt_one.trans_le hC
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hZ R hR hR1, h0, hd] with i hi hzi hdi z hz w hw
    have hsub : disk 0 r ⊆ Metric.closedBall 0 (r / R * R) := by
      rw [div_mul_cancel₀ _ hR.ne']
      exact Metric.ball_subset_closedBall
    have ho := hsub (Metric.mem_ball_self hr)
    have hzw := hest (Z i) 0 R hR hi z (hsub hz) w (hsub hw)
    have hw0 := hest (Z i) 0 R hR hi w (hsub hw) 0 ho
    have hz0 := (hest (Z i) 0 R hR hi z (hsub hz) 0 ho).2.2.2
    rw [hzi, sub_zero, sub_zero] at hz0
    have hz' : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
    refine ⟨?_, hz0.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdi.2 hC0.le)
      hz' (norm_nonneg z) (mul_nonneg hC0.le hB.le))⟩
    calc
      b / C / C * ‖z - w‖ ≤ ‖deriv (Z i) w‖ / C * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hdi.1 hC0.le).trans hw0.1)
            hC0.le) (norm_nonneg _)
      _ = ‖deriv (Z i) w‖ * ‖z - w‖ / C := by ring
      _ ≤ _ := hzw.2.2.1
  obtain ⟨z₀, hz₀, hzlim⟩ := locallyBoundedDiskLimit u (F := Z) fun r hr hr1 => by
    obtain ⟨C, hC, hest⟩ := estimate r hr hr1
    refine ⟨C * B * r, mul_pos (mul_pos hC hB) hr, ?_⟩
    filter_upwards [hZ r hr hr1, hest] with i hi he
    exact ⟨hi.1, fun z hz => (he z hz 0 (Metric.mem_ball_self hr)).2⟩
  have hz0 : z₀ 0 = 0 := tendsto_nhds_unique (eval_tendsto hzlim (Metric.mem_ball_self zero_lt_one))
    (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm h0))
  refine ⟨z₀, ⟨hz₀, ?_⟩, hz0, hzlim⟩
  intro z hz w hw heq
  have hcompact : IsCompact ({z, w} : Set ℂ) := (isCompact_singleton (x := w)).insert z
  have hsub : ({z, w} : Set ℂ) ⊆ unitDisk := by
    intro t ht
    rcases ht with ht | ht
    · exact (show t = z from ht) ▸ hz
    · exact (show t = w from ht) ▸ hw
  obtain ⟨r, hr, hr1, hinc⟩ := diskExhaustion hcompact hsub
  obtain ⟨C, hC, he⟩ := estimate r hr hr1
  have hbound : b / C / C * ‖z - w‖ ≤ ‖z₀ z - z₀ w‖ :=
    ge_of_tendsto (((eval_tendsto hzlim hz).sub (eval_tendsto hzlim hw)).norm)
      (he.mono fun i hi => (hi z (hinc (by simp)) w (hinc (by simp))).1)
  rw [heq, sub_self, norm_zero] at hbound
  by_contra hn
  exact (mul_pos (div_pos (div_pos hb hC) hC) (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge hbound

/-- A lift of a physical disk of radius b through the center controls the
cover's central derivative from below in the scaled plane chart. -/
private theorem rescaledCover_deriv_lower {V : Set S} {P π : ℂ → S} {b : ℝ}
    (hb : 0 < b) (hP : PlaneSphereHolomorphicOn univ P)
    (hPinj : Injective P) (hp : IsPointedDiskCover V (P 0) π)
    (hV : P '' disk 0 b ⊆ connectedComponentIn V (P 0))
    (hz : DifferentiableAt ℂ (chartInverse univ P ∘ π) 0) :
    b ≤ ‖deriv (chartInverse univ P ∘ π) 0‖ := by
  let S₀ : ℂ → ℂ := fun z => (b : ℂ) * z
  let Z := chartInverse univ P ∘ π
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hS : MapsTo S₀ unitDisk (disk 0 b) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    simpa [S₀, norm_mul, Complex.norm_real, abs_of_pos hb] using
      mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hb
  have hPS : PlaneSphereHolomorphicOn unitDisk (P ∘ S₀) :=
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      ⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id.const_mul (b : ℂ)⟩
      hP (mapsTo_univ _ _)
  obtain ⟨g, hg, hgu, hg0, hgEq, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .sphere)
      (a := 0) (e := 0) Lift.unitDisk_simplyConnected hp.2.1 hPS
      (fun z hz => hV (mem_image_of_mem P (hS hz))) h0 h0
      (by simpa [S₀] using hp.2.2)
  have hEq : Z ∘ g =ᶠ[𝓝 (0 : ℂ)] S₀ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz'
    change chartInverse univ P (π (g z)) = S₀ z
    rw [show π (g z) = P (S₀ z) from hgEq hz']
    exact hPinj.injOn.leftInvOn_invFunOn (mem_univ _)
  have hZg : HasDerivAt Z (deriv Z 0) (g 0) := hg0.symm ▸ hz.hasDerivAt
  have hcomp := hZg.comp 0 (hg.2 0 h0).hasDerivAt
  have hder : deriv Z 0 * deriv g 0 = (b : ℂ) := by
    rw [← hcomp.deriv, hEq.deriv_eq]
    simp [S₀]
  have hgder := Complex.norm_deriv_le_one_of_mapsTo_ball
    (fun z hz' => (hg.2 z hz').differentiableWithinAt)
    (by rw [hg0]; exact hgu.mono_right Metric.ball_subset_closedBall) zero_lt_one
  have hnorm := congrArg norm hder
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at hnorm
  calc
    b = ‖deriv Z 0‖ * ‖deriv g 0‖ := hnorm.symm
    _ ≤ ‖deriv Z 0‖ := mul_le_of_le_one_right (norm_nonneg _) hgder

/-- The unnormalized terminal coordinate takes values in a bounded disk.
Cauchy's estimate there, and convergence of the return derivative to one,
give the upper bound independently of the Riemann map normalization. -/
private theorem rescaledCover_deriv_upper {Z Q M : ℂ → ℂ} {B : ℝ}
    (hz : DifferentiableAt ℂ Z 0) (hz0 : Z 0 = 0)
    (hq : DiskSpec.HolomorphicOn unitDisk Q) (hB : ∀ z ∈ unitDisk, ‖Q z‖ ≤ B)
    (hm : DifferentiableAt ℂ M 0) (hmder : 1 / 2 ≤ ‖deriv M 0‖)
    (he : M ∘ Z =ᶠ[𝓝 (0 : ℂ)] Q) : ‖deriv Z 0‖ ≤ 4 * B := by
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hqder : ‖deriv Q 0‖ ≤ 2 * B := by
    simpa using Complex.norm_deriv_le_div_of_mapsTo_ball
      (fun z hz' => (hq.2 z hz').differentiableWithinAt)
      (fun z hz' => Metric.mem_closedBall.mpr <| by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hB z hz', hB 0 h0]))
      (show (0 : ℝ) < 1 from zero_lt_one)
  have hMZ : HasDerivAt M (deriv M 0) (Z 0) := hz0.symm ▸ hm.hasDerivAt
  have hcomp := hMZ.comp 0 hz.hasDerivAt
  have hnorm := congrArg norm (hcomp.deriv.symm.trans he.deriv_eq)
  rw [norm_mul] at hnorm
  have hhalf := mul_le_mul_of_nonneg_right hmder (norm_nonneg (deriv Z 0))
  linarith only [hhalf, hnorm, hqder]

open D12Complex (DiskPhiInv)

private theorem diskPhiInv_tendsto {ι : Type} {l : Filter ι} {a w : ι → ℂ}
    {a₀ w₀ : ℂ} (ha₀ : a₀ ∈ unitDisk) (hw₀ : w₀ ∈ unitDisk)
    (ha : Tendsto a l (𝓝 a₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i => DiskPhiInv (a i) (w i)) l (𝓝 (DiskPhiInv a₀ w₀)) := by
  have hz : 1 + star a₀ * w₀ ≠ 0 := by
    intro he
    have h : star a₀ * w₀ = -1 := eq_neg_of_add_eq_zero_right he
    have hnorm : ‖a₀‖ * ‖w₀‖ = 1 := by
      simpa [norm_mul, Complex.norm_conj] using congrArg norm h
    have hb : ‖a₀‖ * ‖w₀‖ < 1 := (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp ha₀).le).trans_lt
      (mem_ball_zero_iff.mp hw₀)
    linarith
  exact (hw.add ha).div (tendsto_const_nhds.add (ha.star.mul hw)) hz

/-- Apply the supplied rotation theorem and transfer the limit back to the
plane coordinates once the terminal disk has been conformally normalized. -/
private theorem returnOnTerminalDisk
    (hrotation : EnDiskareaSpec.enDiskareaRotation_type.{0})
    {ι : Type} (u : Ultrafilter ι)
    {Z Q M : ι → ℂ → ℂ} {dom : ι → Set ℂ} {R b B ZB : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hB : 0 < B) (hZB : 0 < ZB)
    (hM : TendstoLocallyUniformlyOn u.toFilter dist dom M (disk 0 R) id)
    (hZ : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ i in u.toFilter, UnivalentOn (disk 0 r) (Z i))
    (hz0 : ∀ᶠ i in u.toFilter, Z i 0 = 0)
    (hzder : ∀ᶠ i in u.toFilter, b ≤ ‖deriv (Z i) 0‖ ∧ ‖deriv (Z i) 0‖ ≤ ZB)
    (hQ : ∀ᶠ i in u.toFilter, DiskSpec.HolomorphicOn unitDisk (Q i) ∧
      ∀ z ∈ unitDisk, ‖Q i z‖ ≤ B)
    (hEq : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ i in u.toFilter,
      MapsTo (Z i) (disk 0 r) (dom i) ∧ EqOn (M i ∘ Z i) (Q i) (disk 0 r))
    {D : Set ℂ} {G : ℂ → ℂ} (hGD : G '' unitDisk = D)
    (hGc : ContinuousOn G unitDisk)
    {a : ι → ℂ} {a₀ : ℂ} (ha₀ : a₀ ∈ unitDisk) (ha : Tendsto a u.toFilter (𝓝 a₀))
    {V : ι → Set S} {p : ι → S → S} {π : ι → ℂ → S} {x : ι → S} {weight : ℝ}
    (hgood : ∀ᶠ i in u.toFilter,
      IsProperAnalyticBoundaryMap (V i) (sphereFinite '' unitDisk) (p i) ∧
      p i (x i) = sphereFinite 0 ∧
      (weightedRamification (V i) (p i) (x i) : EReal) ≤ (weight : EReal) ∧
      IsPointedDiskCover (V i) (x i) (π i))
    (hL : let L := fun i => finiteChart ∘ p i ∘ π i
      ∀ᶠ i in u.toFilter, DiskSpec.HolomorphicOn unitDisk (L i) ∧
        MapsTo (L i) unitDisk unitDisk ∧ L i 0 = 0 ∧
        EqOn (G ∘ DiskPhiInv (a i) ∘ L i) (Q i) unitDisk) :
    TendstoLocallyUniformlyOn u.toFilter dist dom M D id := by
  let : u.toFilter.NeBot := u.neBot
  let L := fun i => finiteChart ∘ p i ∘ π i
  obtain ⟨z₀, hz, hz₀, hZlim⟩ := univalentDiskLimit u hZ hz0 hb hZB hzder
  obtain ⟨q₀, hq, hQlim⟩ := bounded_holomorphic_ultralimit u Metric.isOpen_ball Q hB hQ
  obtain ⟨l₀, hl, hLlim⟩ := bounded_holomorphic_ultralimit u Metric.isOpen_ball L zero_lt_one
    (hL.mono fun i hi => ⟨hi.1, fun z hz' => (mem_ball_zero_iff.mp (hi.2.1 hz')).le⟩)
  have hql : EqOn z₀ q₀ unitDisk :=
    terminalLimitsAgree hR hz₀ hz.1 hq hZlim hQlim hM (fun z hz' => by
      obtain ⟨r, hr, hr1, hzr⟩ := diskExhaustion (K := {z}) isCompact_singleton
        (singleton_subset_iff.mpr hz')
      exact (hEq r hr hr1).mono fun i hi => hi.2 (hzr (mem_singleton z)))
  have hlmap : MapsTo l₀ unitDisk unitDisk := by
    intro z hz'
    have hbnd : ‖l₀ z‖ ≤ ‖z‖ := le_of_tendsto (eval_tendsto hLlim hz').norm <|
      hL.mono fun i hi =>
        Complex.norm_le_norm_of_mapsTo_ball (R := 1)
          (fun w hw => (hi.1.2 w hw).differentiableWithinAt)
          (hi.2.1.mono_right Metric.ball_subset_closedBall) hi.2.2.1 (mem_ball_zero_iff.mp hz')
    exact mem_ball_zero_iff.mpr (hbnd.trans_lt (mem_ball_zero_iff.mp hz'))
  let G₀ := G ∘ DiskPhiInv a₀
  have hpair := (diskAutomorphism_normalized a₀ ha₀).1
  have hGL : EqOn z₀ (G₀ ∘ l₀) unitDisk := by
    intro z hz'
    have hlin := diskPhiInv_tendsto ha₀ (hlmap hz') ha (eval_tendsto hLlim hz')
    have hwithin : Tendsto (fun i => DiskPhiInv (a i) (L i z)) u.toFilter
        (𝓝[unitDisk] (DiskPhiInv a₀ (l₀ z))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlin
      have ha' := ha (Metric.isOpen_ball.mem_nhds ha₀)
      filter_upwards [hL, ha'] with i hi hai
      exact (diskAutomorphism_normalized (a i) hai).1.2.2.2.1 (hi.2.1 hz')
    have hGLlim : Tendsto (fun i => G (DiskPhiInv (a i) (L i z))) u.toFilter _ :=
      (show Tendsto G _ (𝓝 (G (DiskPhiInv a₀ (l₀ z)))) from
        hGc _ (hpair.2.2.2.1 (hlmap hz'))).comp hwithin
    have hqG := (eval_tendsto hQlim hz').congr'
      (hL.mono fun i hi => (hi.2.2.2 hz').symm)
    exact (hql hz').trans (tendsto_nhds_unique hqG hGLlim)
  have hli : InjOn l₀ unitDisk := by
    intro z hz' w hw' he
    apply hz.2 hz' hw'
    rw [hGL hz', hGL hw']
    exact congrArg G₀ he
  have hrot := rotationOfEventuallyProperLifts hrotation hgood hLlim ⟨hl, hli⟩
  have hG₀ : G₀ '' unitDisk = D := by
    have himg : DiskPhiInv a₀ '' unitDisk = unitDisk :=
      hpair.2.2.2.1.image_subset.antisymm <| by
        intro v hv
        exact ⟨D12Complex.DiskPhi a₀ v, hpair.2.2.1 hv, hpair.2.2.2.2.1 hv⟩
    change (fun z => G (DiskPhiInv a₀ z)) '' unitDisk = D
    rw [← image_image G (DiskPhiInv a₀) unitDisk, himg, hGD]
  have hzD : z₀ '' unitDisk = D :=
    (hGL.image_eq).trans (rotationImage hrot hG₀)
  rw [← hzD]
  apply returnOnLimitImage u.toFilter hz.1 hz.2 _ (fun r hr hr1 => (hZ r hr hr1).mono fun _ hi => hi.2)
    _ hEq
  · intro r hr hr1
    have hs : disk 0 r ⊆ unitDisk := Metric.ball_subset_ball hr1.le
    exact ⟨Metric.isOpen_ball, (hZ r hr hr1).mono fun _ hi => hi.1,
      fun K _ hKr => Eventually.of_forall fun _ => hKr,
      fun K hK hKr ε hε => hZlim.2 K hK (hKr.trans hs) ε hε⟩
  · refine ⟨hQlim.1, fun K hK hKU ε hε => ?_⟩
    exact (hQlim.2 K hK hKU ε hε).mono fun i hi z hz' => by
      rw [hql (hKU hz')]
      exact hi z hz'

open Topology

open GermSpec (Model chart chosenChart coordinateMap)
open BranchdefsSpec (IsAnalyticJordanCurve IsAnalyticBorderedDomain)
open private analytic_germ chart_open holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
open private one_curve_domain from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
open private frontier_image_of_compact_closure from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Obstacles
open private finiteEmbedding_holomorphic from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection

private theorem imageUnitCircle_analytic {F : ℂ → S} {U : Set ℂ}
    (hF : PlaneSphereHolomorphicOn U F) (hinj : InjOn F U) (hsub : unitCircle ⊆ U) :
    IsAnalyticJordanCurve (F '' unitCircle) := by
  let γ (t : AddCircle (1 : ℝ)) : ℂ := (AddCircle.toCircle t : Circle)
  have hcircle : ∀ t, γ t ∈ unitCircle := by
    intro t
    change γ t ∈ frontier (Metric.ball (0 : ℂ) 1)
    rw [frontier_ball _ one_ne_zero]
    exact (AddCircle.toCircle t : Circle).property
  have hγ : Continuous γ := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hγi : Injective γ :=
    Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  have hrange : range γ = unitCircle := by
    refine (range_subset_iff.mpr hcircle).antisymm ?_
    intro z hz
    change z ∈ frontier (Metric.ball (0 : ℂ) 1) at hz
    rw [frontier_ball _ one_ne_zero] at hz
    obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective
      (⟨z, hz⟩ : Circle)
    rw [AddCircle.homeomorphCircle_apply] at ht
    exact ⟨t, congrArg Subtype.val ht⟩
  refine ⟨F ∘ γ, ?_, ?_, ?_, ?_⟩
  · exact (continuous_iff_continuousAt.mpr fun t =>
      (hF.2 _ (hsub (hcircle t))).1.comp hγ.continuousAt)
  · intro v w h
    exact hγi (hinj (hsub (hcircle v)) (hsub (hcircle w)) h)
  · rw [range_comp, hrange]
  intro t
  let z := γ (t : AddCircle (1 : ℝ))
  have hz : z ∈ U := hsub (hcircle _)
  let c := chosenChart .sphere (F z)
  have hc := Germs.chart_valid .sphere (F z)
  refine ⟨c, hc, ?_⟩
  let H : ℂ → ℂ := chart c ∘ F
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ U ∧ F w ∈ (chart c).source :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U from hF.1.mem_nhds hz).and ((hF.2 z hz).1 ((chart_open c).mem_nhds hc))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hHu : UnivalentOn (disk z r) H := by
    refine ⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩
    · intro w hw
      have h := hball hw
      exact (analytic_germ.mp
        (((Germs.holomorphic_iff (M := .plane) (N := .sphere) U F).mp hF).2 w h.1 |>.2
          () c (mem_univ _) h.2)).differentiableAt
    · intro v hv w hw he
      exact hinj (hball hv).1 (hball hw).1
        ((chart c).injOn (hball hv).2 (hball hw).2 he)
  have hdH := univalent_deriv_ne hr hHu (Metric.mem_ball_self hr)
  have haH : AnalyticAt ℂ H z := analytic_germ.mp
    (((Germs.holomorphic_iff (M := .plane) (N := .sphere) U F).mp hF).2 z hz |>.2
      () c (mem_univ _) hc)
  let k : ℂ := (2 * (Real.pi : ℂ)) * Complex.I
  let α : ℝ → ℂ := fun s => γ (s : AddCircle (1 : ℝ))
  have hα : α = fun s : ℝ => Complex.exp (k * (s : ℂ)) := by
    ext s
    rw [show α s = ↑(AddCircle.toCircle (s : AddCircle (1 : ℝ))) from rfl,
      AddCircle.toCircle_apply_mk, Circle.coe_exp]
    push_cast
    simp [k]
    ring_nf
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hαd : HasDerivAt α (Complex.exp (k * t) * k) t := by
    rw [hα]
    simpa only [id_eq, mul_one, Function.comp_def] using ((Complex.hasDerivAt_exp (k * t)).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul k)).comp_ofReal
  have hαa : AnalyticAt ℝ α t := by
    rw [hα]
    exact ((analyticAt_cexp : AnalyticAt ℂ Complex.exp (k * t)).restrictScalars (𝕜 := ℝ)).comp (f := fun s : ℝ => k * (s : ℂ))
      (analyticAt_const.mul (Complex.ofRealCLM.analyticAt t))
  change AnalyticAt ℝ (H ∘ α) t ∧ deriv (H ∘ α) t ≠ 0
  refine ⟨(haH.restrictScalars (𝕜 := ℝ)).comp (f := α) hαa, ?_⟩
  have hd := (haH.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hαd
  change deriv (H ∘ α) t ≠ 0
  rw [hd.deriv]
  have he : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv H z)).restrictScalars ℝ)
      (Complex.exp (k * t) * k) ≠ 0 := by
    change (Complex.exp (k * t) * k) * deriv H z ≠ 0
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hk) hdH
  exact he

private theorem unitDiskSphere_bordered :
    IsAnalyticBorderedDomain (sphereFinite '' unitDisk) := by
  have he : IsOpenEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe
  have hU : IsOpen unitDisk := Metric.isOpen_ball
  have hF : PlaneSphereHolomorphicOn univ sphereFinite :=
    ⟨isOpen_univ, fun z _ => finiteEmbedding_holomorphic z⟩
  have hfront : frontier (sphereFinite '' unitDisk) = sphereFinite '' unitCircle := by
    apply frontier_image_of_compact_closure hU (he.isOpenMap _ hU)
    · change IsCompact (closure (Metric.ball (0 : ℂ) 1))
      rw [closure_ball _ one_ne_zero]
      exact isCompact_closedBall _ _
    · exact he.continuous.continuousOn
    · exact he.injective.injOn
  exact one_curve_domain (he.isOpenMap _ hU)
    ((Metric.isConnected_ball zero_lt_one).image _ he.continuous.continuousOn)
    (hfront ▸ imageUnitCircle_analytic hF he.injective.injOn (subset_univ _))

open private componentwiseNonconstant_of_injOn degree_one_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private continuousOn_holomorphic nonconstant_restrict open_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
open private connected_extension maps_to_closure from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary

/-- A conformal change defined on a neighborhood of the old target's closure
preserves the proper analytic boundary class and the ramification sum. -/
private theorem properConformalTarget {V W Y W' : Set S} {p q : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) (hY : IsAnalyticBorderedDomain Y)
    (hq : DiskSpec.SphereHolomorphicOn W' q) (hqi : InjOn q W')
    (hW : closure W ⊆ W') (himg : q '' W = Y) :
    IsProperAnalyticBoundaryMap V Y (q ∘ p) ∧
      ∀ x ∈ V, weightedRamification V (q ∘ p) x = weightedRamification V p x := by
  let r := chartInverse W q
  have hsub : W ⊆ W' := subset_closure.trans hW
  have hqW := holomorphic_restrict (M := .sphere) (N := .sphere) hq hp.2.1.1 hsub
  have hr := inverse_holomorphic (M := .sphere) (N := .sphere) hqW (hqi.mono hsub)
  rw [himg] at hr
  have hqy : MapsTo q W Y := fun x hx => himg ▸ mem_image_of_mem q hx
  have hrw : MapsTo r Y W := fun x hx => invFunOn_mem (show x ∈ q '' W from himg.symm ▸ hx)
  have hl : LeftInvOn r q W := (hqi.mono hsub).leftInvOn_invFunOn
  have hr' : RightInvOn r q Y := fun x hx => invFunOn_eq (show x ∈ q '' W from himg.symm ▸ hx)
  refine ⟨?_, weightedRamification_conformal_target hp hqW hr hqy hrw hl hr'⟩
  let e : W ≃ₜ Y :=
    { toFun := fun w => ⟨q w, hqy w.property⟩
      invFun := fun y => ⟨r y, hrw y.property⟩
      left_inv := fun w => Subtype.ext (hl w.property)
      right_inv := fun y => Subtype.ext (hr' y.property)
      continuous_toFun := (continuousOn_holomorphic hqW).domRestrict.subtype_mk _
      continuous_invFun := (continuousOn_holomorphic (M := .sphere) (N := .sphere) hr).domRestrict.subtype_mk _ }
  obtain ⟨hm, hpp⟩ := hp.2.2.2.1
  refine ⟨hp.1, hY, Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere) hp.2.2.1 hqW hm, ⟨hqy.comp hm, ?_⟩, ?_⟩
  · exact e.isProperMap.comp hpp
  obtain ⟨U, f, hU, hf, hnf, he, hreg⟩ := connected_extension hp
  let U' := U ∩ f ⁻¹' W'
  have hU' : IsOpen U' :=
    (continuousOn_holomorphic hf).isOpen_inter_preimage (open_holomorphic hf)
      (open_holomorphic (M := .sphere) (N := .sphere) hq)
  have hc : closure V ⊆ U' := fun z hz =>
    ⟨hU hz, hW (maps_to_closure hU hf he hm hz)⟩
  have hf' := holomorphic_restrict hf hU' inter_subset_left
  have hmap : MapsTo f U' W' := fun _ hz => hz.2
  have hqnc := componentwiseNonconstant_of_injOn
    (M := .sphere) (N := .sphere) (open_holomorphic (M := .sphere) (N := .sphere) hq) hqi
  refine ⟨U', q ∘ f, hc, Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere) hf' hq hmap,
    fun z hz => congrArg q (he hz), ?_⟩
  intro z hz
  have hz' := hc (frontier_subset_closure hz)
  change GermSpec.degree (M := .sphere) (N := .sphere) (q ∘ f) z = 1
  have hregular : GermSpec.degree (M := .sphere) (N := .sphere) f z = 1 := hreg z hz
  rw [Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere) hf' hq hmap (nonconstant_restrict hf hnf hU' inter_subset_left) hqnc hz',
    hregular, degree_one_of_injOn (M := .sphere) (N := .sphere) hq hqi (hmap hz'), mul_one]

open D12Complex (DiskPhi)
open Topology

private theorem closure_unitImage {Y : Type} [TopologicalSpace Y] [T2Space Y] {F : ℂ → Y}
    (hF : ContinuousOn F (Metric.closedBall 0 1)) :
    closure (F '' unitDisk) = F '' Metric.closedBall 0 1 := by
  have he : closure unitDisk = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  apply Subset.antisymm
  · exact closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn hF).isClosed
  · rw [← he]
    exact (he ▸ hF : ContinuousOn F (closure unitDisk)).image_closure

private def diskPhiDomain (a : ℂ) : Set ℂ := {z | 1 - star a * z ≠ 0}

private theorem diskPhiDomain_open (a : ℂ) : IsOpen (diskPhiDomain a) :=
  isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const

private theorem closedDisk_subset_diskPhiDomain {a : ℂ} (ha : a ∈ unitDisk) :
    Metric.closedBall (0 : ℂ) 1 ⊆ diskPhiDomain a := by
  intro z hz
  change 1 - star a * z ≠ 0
  intro he
  have h := congrArg norm (sub_eq_zero.mp he)
  simp only [norm_one, norm_mul, norm_star] at h
  have hb := (mul_le_of_le_one_right (norm_nonneg a) (mem_closedBall_zero_iff.mp hz)).trans_lt
    (mem_ball_zero_iff.mp ha)
  linarith

private theorem diskPhi_holo (a : ℂ) : DiskSpec.HolomorphicOn (diskPhiDomain a) (DiskPhi a) :=
  ⟨diskPhiDomain_open a, fun _ hz =>
    (differentiableAt_id.sub_const a).div ((differentiableAt_const (c := (1 : ℂ))).sub
      (differentiableAt_id.const_mul (star a))) hz⟩

private theorem diskPhi_inj {a : ℂ} (ha : a ∈ unitDisk) :
    InjOn (DiskPhi a) (diskPhiDomain a) := by
  intro v hv w hw he
  change (v - a) / (1 - star a * v) = (w - a) / (1 - star a * w) at he
  have hd := (div_eq_div_iff (show 1 - star a * v ≠ 0 from hv)
    (show 1 - star a * w ≠ 0 from hw)).mp he
  have hprod : (v - w) * (1 - star a * a) = 0 := by linear_combination hd
  exact sub_eq_zero.mp <| (mul_eq_zero.mp hprod).resolve_right <|
    closedDisk_subset_diskPhiDomain ha (ball_subset_closedBall ha)

private theorem extendedDiskNormalization {P : ℂ → S} {G : ℂ → ℂ} {r : ℝ}
    (hr : 1 < r) (hP : PlaneSphereHolomorphicOn univ P) (hPinj : Injective P)
    (hG : UnivalentOn (disk 0 r) G) {a : ℂ} (ha : a ∈ unitDisk) :
    let H := P ∘ G
    let W := H '' unitDisk
    let q := sphereFinite ∘ DiskPhi a ∘ chartInverse (disk 0 r) H
    ∃ W', closure W ⊆ W' ∧ DiskSpec.SphereHolomorphicOn W' q ∧ InjOn q W' ∧
      q '' W = sphereFinite '' unitDisk := by
  dsimp only
  let H := P ∘ G
  let J := chartInverse (disk 0 r) H
  let q := sphereFinite ∘ DiskPhi a ∘ J
  have hH : PlaneSphereHolomorphicOn (disk 0 r) H :=
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      hG.1 hP (mapsTo_univ _ _)
  have hHi : InjOn H (disk 0 r) := fun _ hz _ hw ee => hG.2 hz hw (hPinj ee)
  have hJ := inverse_holomorphic (M := .plane) (N := .sphere) hH hHi
  let W' := (H '' disk 0 r) ∩ J ⁻¹' diskPhiDomain a
  have hW'o := (continuousOn_holomorphic hJ).isOpen_inter_preimage
    (open_holomorphic hJ) (diskPhiDomain_open a)
  have hJ' := holomorphic_restrict hJ hW'o inter_subset_left
  have hqp : PlaneSphereHolomorphicOn univ sphereFinite :=
    ⟨isOpen_univ, fun z _ => finiteEmbedding_holomorphic z⟩
  refine ⟨W', ?_, ?_, ?_, ?_⟩
  · have hs : Metric.closedBall (0 : ℂ) 1 ⊆ disk 0 r := Metric.closedBall_subset_ball hr
    rw [closure_unitImage ((continuousOn_holomorphic (M := .plane) (N := .sphere) hH).mono hs)]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem H (hs hz), ?_⟩
    change J (H z) ∈ diskPhiDomain a
    rw [show J (H z) = z from hHi.leftInvOn_invFunOn (hs hz)]
    exact closedDisk_subset_diskPhiDomain ha hz
  · exact Germs.holomorphic_comp (M := .sphere) (N := .plane) (P := .sphere)
      (Germs.holomorphic_comp (M := .sphere) (N := .plane) (P := .plane)
        hJ' (diskPhi_holo a) (fun _ hz => hz.2)) hqp (mapsTo_univ _ _)
  · intro v hv w hw he
    have hj : J v = J w := diskPhi_inj ha hv.2 hw.2 (OnePoint.coe_injective he)
    exact (invFunOn_eq hv.1).symm.trans ((congrArg H hj).trans (invFunOn_eq hw.1))
  · have hPhi := (diskAutomorphism_normalized a ha).1
    have hIm : DiskPhi a '' unitDisk = unitDisk :=
      hPhi.2.2.1.image_subset.antisymm <| by
        intro v hv
        exact ⟨DiskPhiInv a v, hPhi.2.2.2.1 hv, hPhi.2.2.2.2.2 hv⟩
    have hleft : EqOn (q ∘ H) (sphereFinite ∘ DiskPhi a) unitDisk := by
      intro z hz
      change sphereFinite (DiskPhi a (J (H z))) = sphereFinite (DiskPhi a z)
      rw [show J (H z) = z from hHi.leftInvOn_invFunOn (Metric.ball_subset_ball hr.le hz)]
    change q '' (H '' unitDisk) = sphereFinite '' unitDisk
    rw [image_image]
    change (q ∘ H) '' unitDisk = _
    rw [hleft.image_eq]
    change (fun z => sphereFinite (DiskPhi a z)) '' unitDisk = sphereFinite '' unitDisk
    rw [← image_image sphereFinite (DiskPhi a) unitDisk, hIm]

open ObstaclesSpec (AnalyticDisk)
open IsolationSpec (chartPrefixDomain chartPrefix ChartIdentityLimit ChartReturnOn physicalPrefix)

private theorem terminalCoverReturn
    (hrotation : EnDiskareaSpec.enDiskareaRotation_type.{0})
    {ι : Type} (u : Ultrafilter ι) {f : ι → S → S} {h : ι → ℕ}
    {c : ι → SphereCoordinate} {phase : ι → UnitPhase} {y : ι → S}
    {s : ι → ℝ} {R : ℝ} {D : Set ℂ} {π : ι → ℂ → S} {V : ι → Set S}
    {B weight : ℝ}
    (hR : 0 < R) (hD : AnalyticDisk D) (hD₀ : (0 : ℂ) ∈ D) (hB : 0 < B)
    (hDb : ∀ z ∈ D, ‖z‖ ≤ B)
    (hcharts : ∀ᶠ i in u.toFilter, y i ∈ (sphereCoordinate (c i)).source ∧ 0 < s i)
    (hT : ∀ᶠ i in u.toFilter, DiskSpec.SphereHolomorphicOn univ (f i)^[h i])
    (hshrink : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ i in u.toFilter,
      sphericalDiam (π i '' Metric.closedBall 0 r) < Real.pi / 4)
    (hπinj : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ i in u.toFilter, InjOn (π i) (disk 0 r)) :
    let P := fun i => A (c i) (phase i) (y i) (s i)
    let M := fun i => chartPrefix (f i) (P i) univ (h i)
    (∀ᶠ i in u.toFilter, ChartReturnOn (f i) (h i) (P i) (M i) univ (disk 0 R)) →
    (∀ᶠ i in u.toFilter, V i = connectedComponentIn ((f i)^[h i] ⁻¹' (P i '' D)) (y i) ∧
      IsProperAnalyticBoundaryMap (V i) (P i '' D) ((f i)^[h i]) ∧
      (weightedRamification (V i) ((f i)^[h i]) (y i) : EReal) ≤ (weight : EReal) ∧
      IsPointedDiskCover (V i) (y i) (π i)) →
    ChartIdentityLimit u.toFilter f h P (fun _ => univ) (disk 0 R) →
    TendstoLocallyUniformlyOn u.toFilter dist
      (fun i => chartPrefixDomain (f i) (P i) univ (h i)) M D id := by
  classical
  let : u.toFilter.NeBot := u.neBot
  intro P M hret hgood hlim
  let T := fun i => (f i)^[h i]
  let Z := fun i => chartInverse univ (P i) ∘ π i
  let Q := fun i => chartInverse univ (P i) ∘ T i ∘ π i
  let dom := fun i => chartPrefixDomain (f i) (P i) univ (h i)
  obtain ⟨G, r₀, hr₀, hGu, hGD, _⟩ := hD
  let J := chartInverse (disk 0 r₀) G
  let a := fun i => J (M i 0)
  let a₀ := J 0
  have hGhol : DiskSpec.HolomorphicOn (disk 0 r₀) G := hGu.1
  have hGcont : ContinuousOn G unitDisk :=
    (continuousOn_holomorphic (M := .plane) (N := .plane) hGhol).mono
      (Metric.ball_subset_ball hr₀.le)
  have hJo : DiskSpec.HolomorphicOn (G '' disk 0 r₀) J := inverse_holomorphic (M := .plane) (N := .plane) hGhol hGu.2
  have hDsub : D ⊆ G '' disk 0 r₀ := hGD ▸ image_mono (Metric.ball_subset_ball hr₀.le)
  have hDo : IsOpen D := by
    rw [hGD]
    exact Germs.open_image (M := .plane) (N := .plane) hGhol
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hGhol.1 hGu.2) Metric.isOpen_ball
      (Metric.ball_subset_ball hr₀.le)
  have hJmap : MapsTo J D unitDisk := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (hGD ▸ hz : z ∈ G '' unitDisk)
    change invFunOn G (disk 0 r₀) (G x) ∈ unitDisk
    rw [hGu.2.leftInvOn_invFunOn (Metric.ball_subset_ball hr₀.le hx)]
    exact hx
  have h0R : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self hR
  have ha₀ := hJmap hD₀
  have hM0 : Tendsto (fun i => M i 0) u.toFilter (𝓝 0) := eval_tendsto hlim h0R
  have ha : Tendsto a u.toFilter (𝓝 a₀) := (show Tendsto J (𝓝 0) (𝓝 a₀) from (hJo.2 0 (hDsub hD₀)).continuousAt).comp hM0
  have hP : ∀ᶠ i in u.toFilter, PlaneSphereHolomorphicOn univ (P i) ∧
      Injective (P i) ∧ P i 0 = y i :=
    hcharts.mono fun i hi => ⟨physical_chart_analytic hi.2,
      (physical_chart_structure hi.2).2.1, physicalChart_zero _ _ _ hi.1 _⟩
  have hpi : ∀ᶠ i in u.toFilter, CoverdefsSpec.IsPlaneSphereHolomorphicCover unitDisk (V i) (π i) ∧
      π i 0 = y i := hgood.mono fun i hi => by
    have hc := hi.2.1.1.2.1.isPreconnected.connectedComponentIn hi.2.2.2.1
    exact ⟨hc ▸ hi.2.2.2.2.1, hi.2.2.2.2.2⟩
  have hfin (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :=
    rescaledCoverOnDisk (phase := phase) hr hr1 hcharts
      (hpi.mono fun _ hi => ⟨hi.1.1, hi.2⟩) (hshrink r hr hr1)
  have hZ (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
      ∀ᶠ i in u.toFilter, UnivalentOn (disk 0 r) (Z i) := by
    filter_upwards [hfin r hr hr1, hπinj r hr hr1] with i hf hi
    exact ⟨hf.2.1, fun x hx y hy he =>
      hi hx hy ((hf.2.2.2 hx).symm.trans ((congrArg (P i) he).trans (hf.2.2.2 hy)))⟩
  have hQ : ∀ᶠ i in u.toFilter, DiskSpec.HolomorphicOn unitDisk (Q i) ∧ MapsTo (Q i) unitDisk D ∧
      EqOn (P i ∘ Q i) (T i ∘ π i) unitDisk := by
    filter_upwards [hgood, hpi, hP] with i hi hpi' hp
    have hmap : MapsTo (T i ∘ π i) unitDisk (P i '' D) :=
      hi.2.1.2.2.2.1.choose.comp hpi'.1.2.2.1.choose
    have hhol := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hpi'.1.1 hi.2.1.2.2.1 hpi'.1.2.2.1.choose
    have hmap' := hmap.mono_right (image_mono (subset_univ _))
    refine ⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
      hhol (inverse_holomorphic (M := .plane) (N := .sphere) hp.1 hp.2.1.injOn) hmap', ?_, fun z hz => invFunOn_eq (hmap' hz)⟩
    intro z hz
    obtain ⟨v, hv, he⟩ := hmap hz
    change invFunOn (P i) univ (T i (π i z)) ∈ D
    rw [← show P i v = T i (π i z) from he, hp.2.1.injOn.leftInvOn_invFunOn (mem_univ v)]
    exact hv
  have hEq (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
      ∀ᶠ i in u.toFilter, MapsTo (Z i) (disk 0 r) (dom i) ∧
        EqOn (M i ∘ Z i) (Q i) (disk 0 r) := by
    filter_upwards [hfin r hr hr1, hQ] with i hz hq
    have hval z (hz' : z ∈ disk 0 r) : P i (Z i z) = π i z := hz.2.2.2 hz'
    refine ⟨fun z hz' => ⟨mem_univ _, ?_⟩, fun z hz' => ?_⟩
    · change T i (P i (Z i z)) ∈ P i '' univ
      rw [hval z hz']
      exact ⟨Q i z, mem_univ _, hq.2.2 (Metric.ball_subset_ball hr1.le hz')⟩
    · change chartInverse univ (P i) (T i (P i (Z i z))) =
        chartInverse univ (P i) (T i (π i z))
      rw [hval z hz']
  have hMhol : ∀ᶠ i in u.toFilter, DiskSpec.HolomorphicOn (disk 0 R) (M i) := by
    filter_upwards [hP, hT, hret] with i hp ht hr
    have hH : PlaneSphereHolomorphicOn (disk 0 R) (physicalPrefix (f i) (P i) (h i)) :=
      Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
        ⟨Metric.isOpen_ball, fun z _ => hp.1.2 z (mem_univ z)⟩ ht (mapsTo_univ _ _)
    exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
      hH (inverse_holomorphic (M := .plane) (N := .sphere) hp.1 hp.2.1.injOn)
      (fun z hz => ⟨M i z, mem_univ _, (hr.2.2 hz).symm⟩)
  have hMder : ∀ᶠ i in u.toFilter, (1 : ℝ) / 2 ≤ ‖deriv (M i) 0‖ := by
    have hml : _root_.TendstoLocallyUniformlyOn M id u.toFilter (disk 0 R) := by
      apply (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr
      exact fun K hKU hK => Metric.tendstoUniformlyOn_iff.mpr (fun ε hε =>
        (hlim.2 K hK hKU ε hε).mono fun i hi z hz => by
          rw [dist_comm]; exact hi z hz)
    have hd := hml.deriv (hMhol.mono fun i hi z hz => (hi.2 z hz).differentiableWithinAt)
      Metric.isOpen_ball
    have ht := (hd.tendsto_at h0R).norm
    change Tendsto (fun i => ‖deriv (M i) 0‖) u.toFilter (𝓝 ‖deriv id (0 : ℂ)‖) at ht
    simp only [deriv_id, norm_one] at ht
    exact (show ∀ᶠ i in u.toFilter, ‖deriv (M i) 0‖ ∈ Ioi (1 / 2 : ℝ) from
      ht (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).mono fun _ hi => le_of_lt hi
  obtain ⟨t, ht, htD⟩ := Metric.isOpen_iff.mp hDo 0 hD₀
  let b := min R t / 4
  have hb : 0 < b := div_pos (lt_min hR ht) (by norm_num)
  have hbR : b < R := (show b < min R t by dsimp [b]; linarith [lt_min hR ht]).trans_le
    (min_le_left _ _)
  have hbt : b ≤ t / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hsmall : ∀ᶠ i in u.toFilter, MapsTo (M i) (disk 0 b) D := by
    filter_upwards [hlim.2 (Metric.closedBall 0 b) (isCompact_closedBall _ _)
        (Metric.closedBall_subset_ball hbR) (t / 2) (half_pos ht)] with i hi z hz
    apply htD
    have hd := hi z (Metric.ball_subset_closedBall hz)
    have htri := dist_triangle (M i z) z 0
    have hzn := mem_ball_zero_iff.mp hz
    rw [dist_zero_right, dist_zero_right] at htri
    exact mem_ball_zero_iff.mpr (by change dist (M i z) z < t / 2 at hd; linarith)
  have hVb : ∀ᶠ i in u.toFilter, P i '' disk 0 b ⊆ connectedComponentIn (V i) (y i) := by
    filter_upwards [hgood, hP, hret, hsmall] with i hi hp hr hsmall'
    rw [hi.2.1.1.2.1.isPreconnected.connectedComponentIn hi.2.2.2.1]
    rw [hi.1]
    apply IsPreconnected.subset_connectedComponentIn
      ((convex_ball (0 : ℂ) b).isPreconnected.image _
        ((continuousOn_holomorphic (M := .plane) (N := .sphere) hp.1).mono (subset_univ _)))
    · rw [← hp.2.2]
      exact mem_image_of_mem _ (Metric.mem_ball_self hb)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨M i z, hsmall' hz, (hr.2.2 (Metric.ball_subset_ball hbR.le hz)).symm⟩
  have hder : ∀ᶠ i in u.toFilter, b ≤ ‖deriv (Z i) 0‖ ∧ ‖deriv (Z i) 0‖ ≤ 4 * B := by
    let r : ℝ := 1 / 2
    have hr : 0 < r := by norm_num [r]
    have hr1 : r < 1 := by norm_num [r]
    filter_upwards [hfin r hr hr1, hEq r hr hr1, hQ, hgood, hP,
      hMhol, hMder, hVb] with i hz he hq hg hp hm hmd hv
    have hZd := hz.2.1.2 0 (Metric.mem_ball_self hr)
    exact ⟨rescaledCover_deriv_lower hb hp.1 hp.2.1
      (hp.2.2.symm ▸ hg.2.2.2) (hp.2.2.symm ▸ hv) hZd,
      rescaledCover_deriv_upper hZd hz.2.2.1 hq.1 (fun z hz' => hDb _ (hq.2.1 hz'))
        (hm.2 0 h0R) hmd ((show ∀ᶠ z : ℂ in 𝓝 0, z ∈ disk 0 r from Metric.ball_mem_nhds (0 : ℂ) hr).mono fun z hz' => he.2 hz')⟩
  let H := fun i => P i ∘ G
  let q := fun i => sphereFinite ∘ DiskPhi (a i) ∘ chartInverse (disk 0 r₀) (H i)
  let p := fun i => q i ∘ T i
  have hgood' : ∀ᶠ i in u.toFilter,
      IsProperAnalyticBoundaryMap (V i) (sphereFinite '' unitDisk) (p i) ∧
      p i (y i) = sphereFinite 0 ∧
      (weightedRamification (V i) (p i) (y i) : EReal) ≤ (weight : EReal) ∧
      IsPointedDiskCover (V i) (y i) (π i) := by
    filter_upwards [hgood, hP, hret, hM0 (hDo.mem_nhds hD₀)] with i hi hp hr hm0
    obtain ⟨W', hW', hq, hqi, hqY⟩ := extendedDiskNormalization hr₀ hp.1 hp.2.1 hGu
      (hJmap hm0)
    have hW : H i '' unitDisk = P i '' D := by
      rw [hGD, image_image]
      rfl
    rw [hW] at hW' hqY
    obtain ⟨hp', hw⟩ := properConformalTarget hi.2.1 unitDiskSphere_bordered hq hqi hW' hqY
    have hId : chartInverse (disk 0 r₀) (H i) (P i (M i 0)) = a i := by
      obtain ⟨v, hv, he⟩ := (show M i 0 ∈ G '' unitDisk from hGD ▸ hm0)
      change chartInverse (disk 0 r₀) (H i) (P i (M i 0)) = J (M i 0)
      rw [← he, show P i (G v) = H i v from rfl]
      have hv' := Metric.ball_subset_ball hr₀.le hv
      have hHi : InjOn (H i) (disk 0 r₀) :=
        fun _ hz _ hw ee => hGu.2 hz hw (hp.2.1 ee)
      exact (hHi.leftInvOn_invFunOn hv').trans
        (hGu.2.leftInvOn_invFunOn hv').symm
    have hp0 : p i (y i) = sphereFinite 0 := by
      change sphereFinite (DiskPhi (a i) (chartInverse (disk 0 r₀) (H i) (T i (y i)))) = _
      rw [← hp.2.2, show T i (P i 0) = P i (M i 0) from hr.2.2 h0R, hId]
      exact congrArg sphereFinite (diskAutomorphism_normalized (a i) (hJmap hm0)).2.1
    exact ⟨hp', hp0, hw _ hi.2.2.2.1 ▸ hi.2.2.1, hi.2.2.2⟩
  apply returnOnTerminalDisk hrotation u hR hb hB (by positivity : 0 < 4 * B)
    hlim hZ ((hfin (1 / 2) (by norm_num) (by norm_num)).mono fun _ hz => hz.2.2.1)
    hder (hQ.mono fun _ hq => ⟨hq.1, fun _ hz => hDb _ (hq.2.1 hz)⟩) hEq
    hGD.symm hGcont ha₀ ha hgood'
  filter_upwards [hQ, hP, hM0 (hDo.mem_nhds hD₀), hgood'] with i hq hp hm0 hgoodi
  let L := finiteChart ∘ p i ∘ π i
  have hLe : EqOn L (DiskPhi (a i) ∘ J ∘ Q i) unitDisk := by
    intro z hz
    obtain ⟨v, hv, he⟩ := (show Q i z ∈ G '' unitDisk from hGD ▸ hq.2.1 hz)
    have hTQ : T i (π i z) = P i (G v) := ((hq.2.2 hz).symm).trans (congrArg (P i) he.symm)
    change finiteChart (sphereFinite (DiskPhi (a i)
      (chartInverse (disk 0 r₀) (H i) (T i (π i z))))) = DiskPhi (a i) (J (Q i z))
    rw [show T i (π i z) = H i v from hTQ, ← he]
    have hv' := Metric.ball_subset_ball hr₀.le hv
    have hHi : InjOn (H i) (disk 0 r₀) :=
      fun _ hz' _ hw' ee => hGu.2 hz' hw' (hp.2.1 ee)
    change finiteChart (sphereFinite (DiskPhi (a i) (invFunOn (H i) (disk 0 r₀) (H i v)))) =
      DiskPhi (a i) (invFunOn G (disk 0 r₀) (G v))
    rw [hHi.leftInvOn_invFunOn hv', hGu.2.leftInvOn_invFunOn hv']
    rfl
  have hpair := (diskAutomorphism_normalized (a i) (hJmap hm0)).1
  have hh : DiskSpec.HolomorphicOn unitDisk (DiskPhi (a i) ∘ J ∘ Q i) :=
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
      (Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane) hq.1 hJo
        (hq.2.1.mono_right hDsub)) hpair.1 (hJmap.comp hq.2.1)
  refine ⟨⟨Metric.isOpen_ball, fun z hz =>
    (hh.2 z hz).congr_of_eventuallyEq ((show ∀ᶠ w in 𝓝 z, w ∈ unitDisk from Metric.isOpen_ball.mem_nhds hz).mono
      fun w hw => hLe hw)⟩,
    fun z hz => show L z ∈ unitDisk by rw [hLe hz]; exact hpair.2.2.1 (hJmap (hq.2.1 hz)), ?_, ?_⟩
  · change finiteChart (p i (π i 0)) = 0
    rw [hgoodi.2.2.2.2.2, hgoodi.2.1]
    rfl
  · intro z hz
    change G (DiskPhiInv (a i) (L z)) = Q i z
    rw [hLe hz]
    change G (DiskPhiInv (a i) (DiskPhi (a i) (J (Q i z)))) = Q i z
    rw [hpair.2.2.2.2.1 (hJmap (hq.2.1 hz))]
    exact invFunOn_eq (show Q i z ∈ G '' disk 0 r₀ from hDsub (hq.2.1 hz))

open ObstaclesSpec (SegmentObstacles PeriodicOmission criticalValues)
open RatdefsSpec (Rat ratIterate)
open PeriodCoverSpec (ObstacleData CoverConclusion PointedPeriodCover)
open IsolationSpec (NormalizedReturnOn PrefixDiametersShrink PrefixDerivativeLowerBound)
open LimitSpec (FreeUltrafilter freeFilter jointFilter ordinaryFilter)
open private cycle_is_finite orbit_step exact_period_iterate from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.PeriodCover
open private segment_obstacles prefixes_univalent periodic_omission_for_charts curryUltrafilter
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Obstacles
open scoped ENNReal

private theorem analyticDiskTopology {D : Set ℂ} (hD : AnalyticDisk D) :
    IsOpen D ∧ IsConnected D ∧ Nonempty (D ≃ₜ ↥unitDisk) := by
  obtain ⟨G, r, hr, ⟨hG, hi⟩, hD, _⟩ := hD
  have hsub : unitDisk ⊆ disk 0 r := Metric.ball_subset_ball hr.le
  have hg := holomorphic_restrict (M := .plane) (N := .plane) hG Metric.isOpen_ball hsub
  have hinv := inverse_holomorphic (M := .plane) (N := .plane) hg (hi.mono hsub)
  have hJ : DiskSpec.HolomorphicOn D (chartInverse unitDisk G) := hD ▸ hinv
  have hcont := continuousOn_holomorphic hg
  have hmaps : MapsTo G unitDisk D := fun _ hz => hD ▸ mem_image_of_mem _ hz
  have hrmap : MapsTo (chartInverse unitDisk G) D unitDisk :=
    fun z hz => invFunOn_mem (show z ∈ G '' unitDisk from hD ▸ hz)
  refine ⟨hJ.1, ?_, ⟨?_⟩⟩
  · rw [hD]
    exact (isConnected_ball zero_lt_one).image G hcont
  · exact
      { toFun := fun z => ⟨chartInverse unitDisk G z, hrmap z.property⟩
        invFun := fun z => ⟨G z, hmaps z.property⟩
        left_inv := fun z => Subtype.ext
          (invFunOn_eq (show (z : ℂ) ∈ G '' unitDisk from hD ▸ z.property))
        right_inv := fun z => Subtype.ext ((hi.mono hsub).leftInvOn_invFunOn z.property)
        continuous_toFun := (continuousOn_holomorphic (M := .plane) (N := .plane) hJ).domRestrict.subtype_mk _
        continuous_invFun := hcont.domRestrict.subtype_mk _ }

private theorem analyticDiskPhysical {D : Set ℂ} {P : ℂ → S}
    (hD : AnalyticDisk D) (hP : PlaneSphereHolomorphicOn univ P) (hPi : Injective P) :
    IsOpen (P '' D) ∧ IsConnected (P '' D) ∧ IsAnalyticJordanCurve (frontier (P '' D)) := by
  have ⟨ho, hc, _⟩ := analyticDiskTopology hD
  have hpo := Germs.open_image (M := .plane) (N := .sphere) hP
    (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) isOpen_univ hPi.injOn)
    ho (subset_univ _)
  have hpc := hc.image P ((continuousOn_holomorphic (M := .plane) (N := .sphere) hP).mono
    (subset_univ _))
  obtain ⟨G, r, hr, ⟨hG, hGi⟩, hD, _⟩ := hD
  let H := P ∘ G
  have he : P '' D = H '' unitDisk := by rw [hD, image_image]; rfl
  have hH : PlaneSphereHolomorphicOn (disk 0 r) H :=
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      hG hP (mapsTo_univ _ _)
  have hi : InjOn H (disk 0 r) := fun _ hz _ hw h => hGi hz hw (hPi h)
  have hk : closure unitDisk = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hsub : closure unitDisk ⊆ disk 0 r := by
    rw [hk]; exact Metric.closedBall_subset_ball hr
  refine ⟨hpo, hpc, ?_⟩
  rw [he, frontier_image_of_compact_closure (show IsOpen unitDisk from Metric.isOpen_ball) (he ▸ hpo)
    (by rw [hk]; exact isCompact_closedBall _ _)
    ((continuousOn_holomorphic (M := .plane) (N := .sphere) hH).mono hsub) (hi.mono hsub)]
  exact imageUnitCircle_analytic hH hi (frontier_subset_closure.trans hsub)

private theorem periodicOmission_properties {d : ℕ} {f : Rat d} {E : Set S}
    (hE : PeriodicOmission f E) :
    E.Finite ∧ LoopSeparationSpec.OmitsThree Eᶜ ∧ MapsTo f.val E E ∧
      ∀ q ∈ E, ∃ k : ℕ, 0 < k ∧ (f.val^[k]) q = q := by
  obtain ⟨cycles, hEq, hcard⟩ := hE
  have hEf : E.Finite := hEq ▸ cycles.finite_toSet.biUnion fun c _ => cycle_is_finite c
  have hthree : LoopSeparationSpec.OmitsThree Eᶜ := by
    have henc : (3 : ℕ∞) ≤ E.encard := by
      rw [← hEf.cast_ncard_eq]
      exact_mod_cast hcard
    obtain ⟨F, hFE, hF⟩ := exists_subset_encard_eq henc
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := encard_eq_three.mp hF
    exact ⟨a, by simpa using hFE (by simp : a ∈ ({a, b, c} : Set S)),
      b, by simpa using hFE (by simp : b ∈ ({a, b, c} : Set S)),
      c, by simpa using hFE (by simp : c ∈ ({a, b, c} : Set S)), hab, hac, hbc⟩
  have hper (q : S) (hq : q ∈ E) : ∃ n : ℕ, 0 < n ∧ (f.val^[n]) q = q := by
    rw [hEq] at hq
    obtain ⟨cyc, _, hq⟩ := mem_iUnion₂.mp hq
    obtain ⟨z, k, hk, he⟩ := cyc.property
    rw [he] at hq
    obtain ⟨n, rfl⟩ := hq
    exact ⟨k, hk.1, (exact_period_iterate hk n).2.1⟩
  refine ⟨hEf, hthree, ?_, hper⟩
  intro q hq
  rw [hEq] at hq ⊢
  obtain ⟨cyc, hcyc, hq⟩ := mem_iUnion₂.mp hq
  exact mem_iUnion₂.mpr ⟨cyc, hcyc, orbit_step cyc.property.choose_spec.choose_spec.2 hq 1⟩

open PeriodWeightSpec (returnComponent)
open IsolationSpec (FixedMinimizedReturn JointMinimizedReturn IsolatedUpTo)

private theorem finishSegment
    (hrotation : EnDiskareaSpec.enDiskareaRotation_type.{0})
    {ι : Type} (u : Ultrafilter ι) {d : ι → ℕ} (f : ∀ i, Rat (d i))
    (h : ι → ℕ) (c : ι → SphereCoordinate) (phase : ι → UnitPhase)
    (y : ι → S) (s : ι → ℝ) (R δ : ℝ) (w : ℂ) {D B : Set ℂ} {E : ι → Set S}
    {π : ι → ℂ → S} (dmax : ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ dmax)
    (hn : NormalizedReturnOn u.toFilter (fun i => (f i).val) h c phase y s R δ)
    (hD : SegmentObstacles u.toFilter (fun i => (f i).val) h
      (fun i => A (c i) (phase i) (y i) (s i)) δ w B D)
    (hDb : Bornology.IsBounded D) :
    let P := fun i => A (c i) (phase i) (y i) (s i)
    (∀ᶠ i in u.toFilter, PlaneSphereUnivalentOn (disk 0 δ) (physicalPrefix (f i).val (P i) (h i))) →
    (∀ᶠ i in u.toFilter, MapsTo (f i).val (E i) (E i) ∧ Disjoint (P i '' D) (E i)) →
    (∀ᶠ i in u.toFilter, PointedPeriodCover (f i).val (h i) (P i '' D) (y i) (π i)) →
    (∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ i in u.toFilter,
      sphericalDiam (π i '' Metric.closedBall 0 r) < Real.pi / 4) →
    (∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ i in u.toFilter, InjOn (π i) (disk 0 r)) →
    IsOpen D ∧ w ∈ D ∧
      TendstoLocallyUniformlyOn u.toFilter dist
        (fun i => chartPrefixDomain (f i).val (P i) univ (h i))
        (fun i => chartPrefix (f i).val (P i) univ (h i)) D id := by
  intro P huni hE hπ hshr hji
  obtain ⟨hδ, hδR, hc, hlim⟩ := hn
  obtain ⟨ρ, N, idx, G, b, r, r', hρ, hρδ, hr, hrr', hB, _, hsub, _, _, _, hseg, haD, ho⟩ := hD
  have hBD : Metric.closedBall b r ⊆ disk 0 δ :=
    (Metric.closedBall_subset_closedBall hrr'.le).trans
      (hsub.trans (Metric.ball_subset_ball hρδ.le))
  obtain ⟨ψ, t, η, ht, ht1, hη, hη1, hψh, hψi, hψim, _, hψin, hψzero⟩ :=
    obstacleDiskParameters δ r b hr hBD
  let C := ((1 + t) / 2 + t) / ((1 + t) / 2 - t) * Real.log (1 / η)
  have hC : 0 ≤ C := by
    apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.log_nonneg _)
    exact (one_le_div hη).mpr hη1.le
  let weight : ℝ := (2 * dmax : ℕ) * C
  let V := fun i => connectedComponentIn ((f i).val^[h i] ⁻¹' (P i '' D)) (y i)
  have hgood : ∀ᶠ i in u.toFilter,
      V i = connectedComponentIn ((f i).val^[h i] ⁻¹' (P i '' D)) (y i) ∧
      IsProperAnalyticBoundaryMap (V i) (P i '' D) ((f i).val^[h i]) ∧
      (weightedRamification (V i) ((f i).val^[h i]) (y i) : EReal) ≤ (weight : EReal) ∧
      IsPointedDiskCover (V i) (y i) (π i) := by
    filter_upwards [hc, huni, hE, hπ, ho] with i hi hu he hpi ho'
    have hP : PlaneSphereHolomorphicOn univ (P i) := physical_chart_analytic hi.2.1
    have hPi : Injective (P i) := (physical_chart_structure hi.2.1).2.1
    have hP0 : P i 0 = y i := physicalChart_zero _ _ _ hi.1 _
    obtain ⟨hopen, hconn, hcurve⟩ := analyticDiskPhysical haD hP hPi
    have hnon : (f i).val^[h i] (P i 0) ∈ P i '' D := hP0.symm ▸ hpi.1
    have hδhol : PlaneSphereHolomorphicOn (disk 0 δ) (P i) :=
      ⟨Metric.isOpen_ball, fun z _ => hP.2 z (mem_univ _)⟩
    have hiv : ∀ j, 0 < j → j ≤ h i → Disjoint (frontier (P i '' D))
        (ratIterate (f i) j '' DegreeDefsSpec.criticalSet univ (ratIterate (f i) j)) :=
      fun j hj hjh => ho'.1 j hj hjh
    have hdis : ∀ j ≤ h i, ∀ k < h i, Disjoint
        (ratIterate (f i) j '' (physicalPrefix (f i).val (P i) k '' B)) (P i '' D) :=
      fun j hj k hk => (ho'.2 k hk).2.2 j hj
    obtain ⟨hproper, _, _, hweight⟩ := periodWeight (f i) (P i) δ B (P i '' D) (E i) ψ t η
      (hd i).1 hδ ht ht1 hη hη1 hδhol hu hi.2.2.2 hopen hconn hcurve hnon hiv he.1 he.2 hdis
      hψh hψi (hψim ▸ mapsTo_image ψ unitDisk) (hB ▸ hψin) hψzero
    have hcv : returnComponent (f i) (h i) (P i 0) (P i '' D) (h i) = V i := by
      simp [returnComponent, V, RatdefsSpec.ratIterate, hP0]
    have hw : weightedRamification (V i) ((f i).val^[h i]) (y i) ≤ ENNReal.ofReal weight := by
      change weightedRamification (returnComponent (f i) (h i) (P i 0) (P i '' D) (h i))
        ((f i).val^[h i]) (P i 0) ≤ _ at hweight
      rw [hcv, hP0] at hweight
      apply hweight.trans
      have hnum : 2 * d i - 2 ≤ 2 * dmax := (Nat.sub_le _ _).trans
        (Nat.mul_le_mul_left 2 (hd i).2)
      calc
        ((2 * d i - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal C ≤
            ((2 * dmax : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by gcongr
        _ = ENNReal.ofReal weight := by
          rw [show weight = ((2 * dmax : ℕ) : ℝ) * C from rfl,
            ENNReal.ofReal_mul (Nat.cast_nonneg (2 * dmax)), ENNReal.ofReal_natCast]
    have hw0 : 0 ≤ weight := mul_nonneg (Nat.cast_nonneg _) hC
    have hww : (weightedRamification (V i) ((f i).val^[h i]) (y i) : EReal) ≤ (weight : EReal) := by
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hw).trans_eq
        (by rw [EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast hw0)])
    rw [hcv] at hproper
    have hyv : y i ∈ V i := mem_connectedComponentIn hpi.1
    have hvconnected := hproper.1.2.1.isPreconnected.connectedComponentIn hyv
    refine ⟨rfl, hproper, hww, hyv, ?_, hpi.2.2⟩
    rw [hvconnected]
    exact hpi.2.1
  have hD₀ := hseg (left_mem_segment ℝ (0 : ℂ) w)
  have hDw := hseg (right_mem_segment ℝ (0 : ℂ) w)
  obtain ⟨L, hL⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hDb
  have hLpos : 0 < L := by simpa using mem_ball_zero_iff.mp (hL hD₀)
  refine ⟨(analyticDiskTopology haD).1, hDw, ?_⟩
  apply terminalCoverReturn hrotation u (hR := hδ.trans hδR) haD hD₀ hLpos
    (fun z hz => (mem_ball_zero_iff.mp (hL hz)).le)
    (hc.mono fun _ hi => ⟨hi.1, hi.2.1⟩)
    (Eventually.of_forall fun i => iterate_holomorphic (f i) (h i)) hshr hji
    (hc.mono fun _ hi => hi.2.2.1) hgood hlim

private theorem smallerNormalizedReturn {ι : Type} {l : Filter ι} [l.NeBot]
    {d : ι → ℕ} (f : ∀ i, Rat (d i)) (h : ι → ℕ) (c : ι → SphereCoordinate)
    (phase : ι → UnitPhase) (y : ι → S) (s : ι → ℝ) {R δ : ℝ}
    (hn : NormalizedReturnOn l (fun i => (f i).val) h c phase y s R δ) :
    let P := fun i => A (c i) (phase i) (y i) (s i)
    ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ NormalizedReturnOn l (fun i => (f i).val) h c phase y s R τ ∧
      ∀ᶠ i in l, PlaneSphereUnivalentOn (disk 0 τ) (physicalPrefix (f i).val (P i) (h i)) := by
  intro P
  obtain ⟨hδ, hδR, hc, hlim⟩ := hn
  have hP : ∀ᶠ i in l, PlaneSphereHolomorphicOn univ (P i) ∧ Injective (P i) :=
    hc.mono fun i hi => ⟨physical_chart_analytic hi.2.1, (physical_chart_structure hi.2.1).2.1⟩
  obtain ⟨τ, hτ, hτδ, huni⟩ := prefixes_univalent f h hδ hδR hP
    (hc.mono fun _ hi => hi.2.2.1) hlim
  have hsm : disk 0 τ ⊆ disk 0 δ := Metric.ball_subset_ball hτδ.le
  refine ⟨τ, hτ, hτδ, ⟨hτ, hτδ.trans hδR, ?_, hlim⟩, huni.mono fun i hi => hi _ le_rfl⟩
  filter_upwards [hc] with i hi
  refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, fun j k hj hk => ?_⟩
  exact (hi.2.2.2.2 j k hj hk).mono (image_mono (image_mono hsm)) (image_mono (image_mono hsm))

open private sphericalDiam_mono from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill

private theorem smallerPrefixDiameters {ι : Type} {l : Filter ι} {f : ι → S → S}
    {h : ι → ℕ} {P : ι → ℂ → S} {δ τ : ℝ} (hτ : 0 < τ) (hτδ : τ ≤ δ)
    (hp : PrefixDiametersShrink l f h P (disk 0 δ)) :
    PrefixDiametersShrink l f h P (disk 0 τ) := by
  intro ε hε
  exact (hp ε hε).mono fun i hi j hj =>
    (sphericalDiam_mono ((show (disk 0 τ).Nonempty from ⟨0, Metric.mem_ball_self hτ⟩).image _)
      (image_mono (Metric.ball_subset_ball hτδ))).trans_lt (hi j hj)

private theorem segmentCoverInputs {ι : Type} {l : Filter ι} {f : ι → S → S}
    {h : ι → ℕ} {P : ι → ℂ → S} {y : ι → S} {R τ δ : ℝ} {w : ℂ}
    {B D : Set ℂ} (hR : 0 < R) (hτδ : τ ≤ δ)
    (hret : ∀ᶠ i in l, P i 0 = y i ∧
      ChartReturnOn (f i) (h i) (P i) (chartPrefix (f i) (P i) univ (h i)) univ (disk 0 R))
    (hlim : ChartIdentityLimit l f h P (fun _ => univ) (disk 0 R))
    (hseg : SegmentObstacles l f h P τ w B D) (hDb : Bornology.IsBounded D) :
    IsOpen D ∧ Nonempty (D ≃ₜ ↥unitDisk) ∧ (∃ L > (0 : ℝ), D ⊆ Metric.closedBall 0 L) ∧
    B.Nonempty ∧ B ⊆ disk 0 δ ∧
    ∀ᶠ i in l, (f i)^[h i] (y i) ∈ P i '' D ∧
      ∀ j < h i, ∀ k ≤ h i, Disjoint ((f i)^[k] '' (physicalPrefix (f i) (P i) j '' B)) (P i '' D) := by
  obtain ⟨ρ, N, j, g, b, r, r', hρ, hρτ, hr, hrr', he, _, hsub, _, _, _, hseg, hD, ho⟩ := hseg
  have ⟨hDo, _, hDh⟩ := analyticDiskTopology hD
  obtain ⟨L, hL⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hDb
  have hzD := hseg (left_mem_segment ℝ (0 : ℂ) w)
  refine ⟨hDo, hDh, ⟨L, ?_, hL.trans Metric.ball_subset_closedBall⟩, ?_, ?_, ?_⟩
  · simpa using mem_ball_zero_iff.mp (hL hzD)
  · rw [he]
    exact ⟨b, Metric.mem_closedBall_self hr.le⟩
  · rw [he]
    exact (Metric.closedBall_subset_closedBall hrr'.le).trans (hsub.trans
      (Metric.ball_subset_ball (hρτ.le.trans hτδ)))
  have ht : Tendsto (fun i => chartPrefix (f i) (P i) univ (h i) 0) l (𝓝 0) :=
    eval_tendsto hlim (Metric.mem_ball_self hR)
  filter_upwards [hret, ht (hDo.mem_nhds hzD), ho] with i hi hval ho'
  refine ⟨⟨_, hval, ?_⟩, fun j hj k hk => (ho'.2 j hj).2.2 k hk⟩
  rw [← hi.1]
  exact (hi.2.2.2 (Metric.mem_ball_self hR)).symm

private theorem eventualWitness {ι A : Type} [Nonempty A] {l : Filter ι}
    {P : ι → A → Prop} (he : ∀ᶠ i in l, ∃ a, P i a) :
    ∃ g : ι → A, ∀ᶠ i in l, P i (g i) := by
  classical
  exact ⟨fun i => if h : ∃ a, P i a then h.choose else Classical.choice inferInstance,
    he.mono fun i hi => by dsimp only; rw [dite_eq_left hi]; exact hi.choose_spec⟩

private theorem eventuallyFromUltrafilters {ι : Type} {l : Filter ι} {P : ι → Prop}
    (h : ∀ u : Ultrafilter ι, u.toFilter ≤ l → ∀ᶠ i in u.toFilter, P i) :
    ∀ᶠ i in l, P i :=
  le_principal_iff.mp (Filter.le_iff_ultrafilter.mpr fun u hu => le_principal_iff.mpr (h u hu))

/-- Ordinary plane extension after the preliminary minimizing change. -/
theorem isolateFixed_conditional (hrotation : EnDiskareaSpec.enDiskareaRotation_type.{0}) :
    IsolateSpec.isolateFixed_type := by
  intro d f h c phase y s R δ hdata
  let P := fun n => A (c n) (phase n) (y n) (s n)
  have hfilt (u : Ultrafilter ℕ) (hu : u.toFilter ≤ ordinaryFilter) :
      ChartIdentityLimit u.toFilter (fun _ => f.val) h P (fun _ => univ) univ := by
    let : u.toFilter.NeBot := u.neBot
    obtain ⟨⟨hd, hs, ⟨hδ, hδR, hc, hlim⟩, hsp⟩, hmin⟩ := hdata
    have hN : NormalizedReturnOn u.toFilter (fun _ => f.val) h c phase y s R δ :=
      ⟨hδ, hδR, hc.filter_mono hu, (fun K hK hKU => (hlim.1 K hK hKU).filter_mono hu),
        fun K hK hKU ε hε => (hlim.2 K hK hKU ε hε).filter_mono hu⟩
    obtain ⟨τ, hτ, hτδ, hN', huni⟩ :=
      smallerNormalizedReturn (fun _ => f) h c phase y s hN
    apply returnOnPlane
    intro w
    have hsp' : PrefixDiametersShrink u.toFilter (fun _ => f.val) h P (disk 0 δ) :=
      fun ε hε => (hsp ε hε).filter_mono hu
    obtain ⟨B, D, hseg, hDb⟩ := segment_obstacles u (fun _ => f) h c phase y s R τ hN'
      (hs.mono_left hu) (smallerPrefixDiameters hτ hτδ.le hsp') (hmin.filter_mono hu) w
    have hcharts : ∀ᶠ i in u.toFilter, y i ∈ (sphereCoordinate (c i)).source ∧ 0 < s i :=
      (hc.filter_mono hu).mono fun _ hi => ⟨hi.1, hi.2.1⟩
    obtain ⟨x, E, _, hE, _, hmiss⟩ :=
      periodic_omission_for_charts f hd u hcharts (hs.mono_left hu) hDb
    obtain ⟨hEf, hEthree, hEMap, hEPer⟩ := periodicOmission_properties hE
    have hreturns : ∀ᶠ i in u.toFilter, P i 0 = y i ∧
        ChartReturnOn f.val (h i) (P i) (chartPrefix f.val (P i) univ (h i)) univ (disk 0 R) :=
      (hc.filter_mono hu).mono fun i hi =>
        ⟨physicalChart_zero (c i) (phase i) (y i) hi.1 (s i), hi.2.2.1⟩
    obtain ⟨hDo, hDh, hDbd, hBn, hBsub, havoid⟩ :=
      segmentCoverInputs (hδ.trans hδR) hτδ.le hreturns hN.2.2.2 hseg hDb
    have hobs : ObstacleData u.toFilter f.val h P y (disk 0 δ) D B E :=
      ⟨hDo, hDh, hDbd, hBn, hBsub, hEf, hEthree, hEMap, hEPer,
        (havoid.and hmiss).mono fun _ hi => ⟨hi.1.1, hi.2, hi.1.2⟩⟩
    obtain ⟨hpex, hpc⟩ := periodCoverInner f u.toFilter hd hu h c phase y s δ D B E
      hδ hcharts (hs.mono_left hu) hsp' hobs
    obtain ⟨π, hπ⟩ := eventualWitness hpex
    have hcon := hpc π hπ
    exact ⟨D, finishSegment hrotation u (fun _ => f) h c phase y s R τ w d
      (fun _ => ⟨hd, le_rfl⟩) hN' hseg hDb huni
      (hmiss.mono fun _ hi => ⟨hEMap, hi⟩) hπ
      (fun r hr hr1 => (hcon.1 r hr1 (Real.pi / 4) (by positivity)).mono fun i hi => by
        simpa using hi 0 (Nat.zero_le (h i)))
      (fun r _ hr1 => hcon.2.2 r hr1)⟩
  exact ⟨fun K hK hKU => eventuallyFromUltrafilters fun u hu => (hfilt u hu).1 K hK hKU,
    fun K hK hKU ε hε => eventuallyFromUltrafilters fun u hu => (hfilt u hu).2 K hK hKU ε hε⟩

/-- Plane extension in the ordered product of the outer and inner filters. -/
theorem isolateJoint_conditional (hrotation : EnDiskareaSpec.enDiskareaRotation_type.{0}) :
    IsolateSpec.isolateJoint_type := by
  classical
  intro d f outer inner h c phase y s R δ hdata
  let u := curryUltrafilter outer.val inner.val
  let : u.toFilter.NeBot := u.neBot
  let P := fun i => A (c i) (phase i) (y i) (s i)
  have hdata' := hdata
  obtain ⟨⟨hsep, _, hN, hs, hsp⟩, hmin⟩ := hdata
  obtain ⟨⟨dmax, hd⟩, _⟩ := hsep
  obtain ⟨hδ, hδR, hc, hlim⟩ := hN
  have hN' : NormalizedReturnOn u.toFilter (fun i => (f i.1).val) h c phase y s R δ :=
    ⟨hδ, hδR, hc, hlim⟩
  obtain ⟨τ, hτ, hτδ, hNt, huni⟩ :=
    smallerNormalizedReturn (fun i => f i.1) h c phase y s hN'
  have hsj : Tendsto s u.toFilter (𝓝 0) :=
    innerTendstoJoint (freeFilter outer) (freeFilter inner) (fun a n => s (a,n)) 0 hs
  have hsp' : PrefixDiametersShrink u.toFilter (fun i => (f i.1).val) h P (disk 0 δ) := by
    intro ε hε
    exact eventually_curry_iff.mpr (hsp.mono fun _ hi => hi ε hε)
  apply returnOnPlane
  intro w
  obtain ⟨B, D, hseg, hDb⟩ := segment_obstacles u (fun i => f i.1) h c phase y s R τ hNt
    hsj (smallerPrefixDiameters hτ hτδ.le hsp') hmin w
  have hcharts : ∀ᶠ i in u.toFilter, y i ∈ (sphereCoordinate (c i)).source ∧ 0 < s i :=
    hc.mono fun _ hi => ⟨hi.1, hi.2.1⟩
  have hc' := eventually_curry_iff.mp (show ∀ᶠ i in u.toFilter, _ from hcharts)
  have hEex : ∀ᶠ a in freeFilter outer, ∃ E : Set S, PeriodicOmission (f a) E ∧
      ∀ᶠ n in freeFilter inner, Disjoint (P (a,n) '' D) E := by
    filter_upwards [hc', hs] with a ha hsa
    obtain ⟨x, E, _, hE, _, hmiss⟩ :=
      periodic_omission_for_charts (f a) (hd a).1 inner.val ha hsa hDb
    exact ⟨E, hE, hmiss⟩
  obtain ⟨E, hE⟩ := eventualWitness hEex
  have hreturns : ∀ᶠ i in u.toFilter, P i 0 = y i ∧
      ChartReturnOn (f i.1).val (h i) (P i) (chartPrefix (f i.1).val (P i) univ (h i))
        univ (disk 0 R) :=
    hc.mono fun i hi => ⟨physicalChart_zero (c i) (phase i) (y i) hi.1 (s i), hi.2.2.1⟩
  obtain ⟨hDo, hDh, hDbd, hBn, hBsub, havoid⟩ :=
    segmentCoverInputs (hδ.trans hδR) hτδ.le hreturns hlim hseg hDb
  have hav := eventually_curry_iff.mp (show ∀ᶠ i in u.toFilter, _ from havoid)
  have hobs : ∀ᶠ a in freeFilter outer,
      ObstacleData (freeFilter inner) (f a).val (fun n => h (a,n)) (fun n => P (a,n))
        (fun n => y (a,n)) (disk 0 δ) D B (E a) := by
    filter_upwards [hE, hav] with a ha hov
    obtain ⟨hf, ht, hm, hp⟩ := periodicOmission_properties ha.1
    exact ⟨hDo, hDh, hDbd, hBn, hBsub, hf, ht, hm, hp,
      (hov.and ha.2).mono fun _ hi => ⟨hi.1.1, hi.2, hi.1.2⟩⟩
  obtain ⟨hpex, hpc⟩ := periodCoverJoint d f outer inner h c phase y s R δ
    (fun _ => D) (fun _ => B) E hdata' hobs
  obtain ⟨π, hπ⟩ := eventualWitness hpex
  obtain ⟨hCon, hInj⟩ := hpc π hπ
  have hsh (r : ℝ) (_ : 0 < r) (hr1 : r < 1) :
      ∀ᶠ i in u.toFilter, sphericalDiam (π i '' Metric.closedBall 0 r) < Real.pi / 4 := by
    apply eventually_curry_iff.mpr
    exact hCon.mono fun a ha => (ha.1 r hr1 (Real.pi / 4) (by positivity)).mono fun n hn => by
      simpa using hn 0 (Nat.zero_le (h (a,n)))
  have hE' : ∀ᶠ i in u.toFilter, MapsTo (f i.1).val (E i.1) (E i.1) ∧
      Disjoint (P i '' D) (E i.1) := eventually_curry_iff.mpr
    (hE.mono fun a ha => ha.2.mono fun n hn => ⟨(periodicOmission_properties ha.1).2.2.1, hn⟩)
  exact ⟨D, finishSegment hrotation u (fun i => f i.1) h c phase y s R τ w dmax
    (fun i => hd i.1) hNt hseg hDb huni hE' hπ hsh (fun r _ hr1 => hInj r hr1)⟩

end YeChenII

theorem _root_.«YeChenII».«isolateFixed» : _root_.«YeChenII».«IsolateSpec».«isolateFixed_type» :=
  @_root_.«YeChenII».«isolateFixed_conditional» (@_root_.«YeChenII».«enDiskareaRotation».{0})
theorem _root_.«YeChenII».«isolateJoint» : _root_.«YeChenII».«IsolateSpec».«isolateJoint_type» :=
  @_root_.«YeChenII».«isolateJoint_conditional» (@_root_.«YeChenII».«enDiskareaRotation».{0})
