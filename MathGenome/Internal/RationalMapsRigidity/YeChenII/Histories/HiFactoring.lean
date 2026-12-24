import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFactoring
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate)
open YeChenII.DiskSpec YeChenII.CoverdefsSpec YeChenII.HiRescaledSpec
open YeChenII.HiFactoringSpec YeChenII.KerneldefsSpec YeChenII.LimitSpec
open YeChenII.RatdefsSpec YeChenII.GermSpec YeChenII.CompactConvergenceSpec
open YeChenII.HiSourceCompactSpec YeChenII.HiLevelSequenceSpec

noncomputable section

namespace YeChenII
namespace HistoryFactoring

open private physicalChart_injective exists_rotation_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private scaledChart_mobius physicalHolomorphic finiteProjection from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private holomorphic_restrict chart_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private holContinuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private physical_near_center scaledChart_continuous scaledChart_surjective
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sourceRadius_pos sourceRadius_tendsto sourceKernel_geometry
  iterate_maps_level level_mem_family julia_mapsTo_iterate excludes_hausdorff_limit
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private thicknessData from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private localCoverage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
variable {h : RescaledHistory f u}

private theorem pointwise_limit {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ}
    {B : Set ℂ} {g : ℂ → ℂ}
    (hl : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist D F B g)
    {z : ℂ} (hz : z ∈ B) : Tendsto (fun n => F n z) (freeFilter u) (𝓝 (g z)) := by
  apply Metric.tendsto_nhds.mpr
  exact fun ε hε => (hl.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε).mono
    fun _ hn => hn z (mem_singleton z)

private theorem finite_limit_on_open {V : Set ℂ} {F : ℕ → ℂ → ℂ} {M : ℝ}
    (hV : IsOpen V) (hF : ∀ᶠ n in freeFilter u,
      HolomorphicOn V (F n) ∧ ∀ z ∈ V, ‖F n z‖ ≤ M) :
    ∃ g, HolomorphicOn V g ∧ _root_.TendstoLocallyUniformlyOn F g (freeFilter u) V := by
  classical
  haveI : (freeFilter u).NeBot := u.val.neBot
  let family := {g : ℂ → ℂ | HolomorphicOn V g ∧ ∀ z ∈ V, ‖g z‖ ≤ M}
  obtain ⟨m, hm, hcompact⟩ :=
    (D12Complex.Ch11.Montel.locallyBounded_iff_compactClosure V family hV
      (fun _ hg => hg.1)).mp (fun _ _ hKV => ⟨max M 0, le_max_right _ _, fun _ hg z hz => (hg.2 z (hKV hz)).trans (le_max_left _ _)⟩)
  letI := m
  let W := D12Complex.Ch11.HolomorphicSpace V
  obtain ⟨n₀, hn₀⟩ := hF.exists
  have hex (n : ℕ) (hn : F n ∈ family) : ∃ w : W, ∀ z : V, w.val z = F n z :=
    D12Complex.Ch11.HolomorphicComplete.restriction V (F n) hn.1
  let G (n : ℕ) : W := if hn : F n ∈ family then (hex n hn).choose else (hex n₀ hn₀).choose
  have hG : ∀ᶠ n in freeFilter u, ∀ z : V, (G n).val z = F n z := by
    filter_upwards [hF] with n hn z
    have hn' : F n ∈ family := hn
    simpa only [G, dite_eq_left hn'] using (hex n hn').choose_spec z
  have hG' : ∀ᶠ n in freeFilter u,
      G n ∈ closure (D12Complex.Ch11.Montel.restrictedFamily V family) :=
    (hF.and hG).mono fun n hn => subset_closure ⟨F n, hn.1, hn.2⟩
  obtain ⟨g, _, hg⟩ := compactUltralimit u.val _ G hcompact hG'
  let g₀ := D12Complex.Ch11.extendFromOpen V g.val
  refine ⟨g₀, g.property, ?_⟩
  letI : LocallyCompactSpace V := hV.locallyCompactSpace
  rw [tendsto_iff_dist_tendsto_zero] at hg
  simp_rw [hm] at hg
  have hg' := (D12Complex.Ch11.CompactOpenMetric.topology V hV ℕ (freeFilter u)
    (fun n => (G n).val) g.val).mpr hg
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly] at hg'
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have heq : (fun n (z : V) => (G n).val z) =ᶠ[freeFilter u] (fun n (z : V) => F n z) :=
    hG.mono fun _ hn => funext hn
  have hw := hg'.congr_inseparable (heq.mono fun _ hn z => Inseparable.of_eq (congrFun hn z))
  exact hw.congr_right fun z => by simp [g₀, D12Complex.Ch11.extendFromOpen, z.property]

private theorem varying_finite_limit {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {B : Set ℂ}
    (hB : IsOpen B) (hhol : ∀ᶠ n in freeFilter u, HolomorphicOn (D n) (F n))
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ B →
      ∃ M : ℝ, ∀ᶠ n in freeFilter u, K ⊆ D n ∧ ∀ z ∈ K, ‖F n z‖ ≤ M) :
    ∃ g, HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D F B g := by
  classical
  haveI : (freeFilter u).NeBot := u.val.neBot
  have hloc (z : ℂ) (hz : z ∈ B) : ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ B ∧
      ∃ g, _root_.TendstoLocallyUniformlyOn F g (freeFilter u) V := by
    obtain ⟨R, hR, hRb⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hz)
    let r := R / 2
    have hr : 0 < r := half_pos hR
    have hsub : Metric.closedBall z r ⊆ B :=
      (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRb
    obtain ⟨M, hM⟩ := hb _ (isCompact_closedBall z r) hsub
    refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      Metric.ball_subset_closedBall.trans hsub, ?_⟩
    obtain ⟨g, _, hg⟩ := finite_limit_on_open (u := u) Metric.isOpen_ball
      ((hhol.and hM).mono fun n hn => ⟨holomorphic_restrict (M := .plane) (N := .plane)
        hn.1 Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hn.2.1),
        fun w hw => hn.2.2 w (Metric.ball_subset_closedBall hw)⟩)
    exact ⟨g, hg⟩
  have hp (z : ℂ) : ∃ w : ℂ, z ∈ B → Tendsto (fun n => F n z) (freeFilter u) (𝓝 w) := by
    by_cases hz : z ∈ B
    · obtain ⟨_, _, hzV, _, g, hg⟩ := hloc z hz
      exact ⟨g z, fun _ => hg.tendsto_at hzV⟩
    · exact ⟨0, fun hh => (hz hh).elim⟩
  choose g hg using hp
  have hlu : _root_.TendstoLocallyUniformlyOn F g (freeFilter u) B := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z hz
    obtain ⟨V, hV, hzV, hVB, v, hv⟩ := hloc z hz
    obtain ⟨L, hLz, hLV, hL⟩ := local_compact_nhds (hV.mem_nhds hzV)
    exact ⟨L, mem_nhdsWithin_of_mem_nhds hLz,
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hv L hLV hL).congr_right
        fun w hw => tendsto_nhds_unique (hv.tendsto_at (hLV hw)) (hg w (hVB (hLV hw)))⟩
  refine ⟨g, hB, hhol, fun K hK hKB => ?_, fun K hK hKB ε hε => ?_⟩
  · exact (hb K hK hKB).choose_spec.mono fun _ hn => hn.1
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hB).mp hlu K hKB hK) ε hε] with n hn
    exact fun z hz => by simpa only [GermSpec.distance, dist_comm] using hn z hz

private theorem chart_zero (c : SphereCoordinate) (p : UnitPhase) (x : S) (r : ℝ)
    (hx : x ∈ (sphereCoordinate c).source) : A c p x r 0 = x := by
  simpa only [DiskSpec.A, mul_zero] using YeChenII.rotationAt_center c p x hx

private theorem coordinate_iterate_holomorphic {U : Set S} (hU : IsOpen U)
    (k : ℕ) (c c' : SphereCoordinate) (p p' : UnitPhase) (x x' : S) {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') :
    HolomorphicOn (A c p x r ⁻¹' U ∩
      (ratIterate f k ∘ A c p x r) ⁻¹' range (A c' p' x' r'))
      (chartInverse univ (A c' p' x' r') ∘ ratIterate f k ∘ A c p x r) := by
  open D12Complex.Mobius in
  obtain ⟨M, hM, hQ⟩ := scaledChart_mobius c' p' x' hr'
  let P := A c p x r
  let Q := A c' p' x' r'
  let F := ratIterate f k ∘ P
  let I := D12Complex.Mobius.mobiusMap (D12Complex.Mobius.inverseCoefficients M)
  have hI := D12Complex.Mobius.mobiusMap_inverse M hM
  have hIQ (z : ℂ) : I (Q z) = sphereFinite z := by
    change I (scaledSphereChart c' p' x' r' (sphereFinite z)) = sphereFinite z
    rw [hQ]
    exact hI.1 _
  have hfin (y : S) : y ∈ range Q ↔ I y ≠ sphereInfty := by
    constructor
    · rintro ⟨z, rfl⟩
      rw [hIQ]
      exact OnePoint.coe_ne_infty _
    · intro hy
      rcases D12Complex.sphere_eq_infty_or_finite (I y) with hinfty | ⟨z, hz⟩
      · exact (hy hinfty).elim
      · exact ⟨z, (show LeftInverse (D12Complex.Mobius.mobiusMap M) I from hI.2).injective ((hIQ z).trans hz.symm)⟩
  have hP := physicalHolomorphic c p x hr
  have hF : Holomorphic (M := .plane) (N := .sphere) univ F :=
    Germs.holomorphic_comp hP (iterate_holomorphic f k) (mapsTo_univ _ _)
  have hIF : Holomorphic (M := .plane) (N := .sphere) univ (I ∘ F) :=
    Germs.holomorphic_comp hF
      (D12Complex.Mobius.mobiusMap_holomorphic _ (D12Complex.Mobius.regular_inverseCoefficients M hM))
      (mapsTo_univ _ _)
  let D := P ⁻¹' U ∩ F ⁻¹' range Q
  have hcontP := continuousOn_univ.mp (holContinuous (M := .plane) (N := .sphere) hP)
  have hcont := continuousOn_univ.mp (holContinuous (M := .plane) (N := .sphere) hIF)
  have hD : IsOpen D := by
    have he : F ⁻¹' range Q = (I ∘ F) ⁻¹' {sphereInfty}ᶜ := Set.ext fun z => hfin (F z)
    exact (hU.preimage hcontP).inter (he ▸ (isClosed_singleton.isOpen_compl.preimage hcont))
  have hplane := finiteProjection (holomorphic_restrict hIF hD (subset_univ _))
    (fun z hz => (hfin (F z)).mp hz.2)
  refine ⟨hD, ?_⟩
  intro z hz
  refine (hplane.2 z hz).congr_of_eventuallyEq ?_
  filter_upwards [hD.mem_nhds hz] with w hw
  obtain ⟨v, hv⟩ := hw.2
  change Q v = F w at hv
  change chartInverse univ Q (F w) = finiteCoordinate (I (F w))
  rw [← hv, hIQ]
  exact (physicalChart_injective c' p' x' r' hr').injOn.leftInvOn_invFunOn (mem_univ _)

private def compatibleCoord (c : SphereCoordinate) (x : S) : SphereCoordinate := by
  classical
  exact if x ∈ (sphereCoordinate c).source then c else (exists_rotation_center x).choose

private theorem compatibleCoord_mem (c : SphereCoordinate) (x : S) :
    x ∈ (sphereCoordinate (compatibleCoord c x)).source := by
  unfold compatibleCoord
  split
  · assumption
  · exact (exists_rotation_center x).choose_spec.choose_spec.1

private theorem compatibleCoord_eq (c : SphereCoordinate) {x : S}
    (hx : x ∈ (sphereCoordinate c).source) : compatibleCoord c x = c := by
  classical
  simp [compatibleCoord, hx]

private def truncateHistory (t : LevelHistory f) (k : ℕ) (hk : 0 < k)
    (hkN : k ≤ t.length) : LevelHistory f where
  seed := t.seed
  admissible := t.admissible
  base := t.base
  length := k
  length_pos := hk
  source := t.mark ⟨k, Nat.lt_succ_of_le hkN⟩
  source_mem_julia := julia_mapsTo_iterate f _ t.source_mem_julia
  source_mem_level := LevelHistory.mark_mem_level t ⟨k, Nat.lt_succ_of_le hkN⟩

private def cutHistory (t : LevelHistory f) (i : ℕ) : LevelHistory f :=
  if hi : 0 < i ∧ i ≤ t.length then truncateHistory t i hi.1 hi.2 else t

private def cutData (data : LevelHistorySequence f u) (i : ℕ → ℕ) : LevelHistorySequence f u where
  history n := cutHistory (data.history n) (i n)
  base_tendsto := by
    convert data.base_tendsto using 1
    funext n
    unfold cutHistory
    split <;> rfl
  uniform_thickness := by
    have hs (n : ℕ) : (cutHistory (data.history n) (i n)).seed = (data.history n).seed := by
      unfold cutHistory
      split <;> rfl
    simpa only [hs] using data.uniform_thickness
  uniform_decay ε he := by
    have hs (n : ℕ) : (cutHistory (data.history n) (i n)).seed = (data.history n).seed := by
      unfold cutHistory
      split <;> rfl
    simpa only [hs] using data.uniform_decay ε he

private theorem complement_limit (data : LevelHistorySequence f u)
    (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase) :
    ∃ E : Set S, IsClosed E ∧ TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement (c n) (p n) (data.history n).source
        (sourceRadius (data.history n)) (sourceLevel (data.history n))) E := by
  letI := sphericalSpace
  obtain ⟨_, _, hlevels⟩ := thicknessData data.uniform_thickness
  let F (n : ℕ) : TopologicalSpace.NonemptyCompacts S :=
    let t := data.history n
    let hu := hlevels (sourceLevel t) (level_mem_family data n t.length)
    { carrier := scaledComplement (c n) (p n) t.source (sourceRadius t) (sourceLevel t)
      isCompact' := (hu.1.1.isClosed_compl.preimage (scaledChart_continuous (c n) (p n)
        t.source (sourceRadius_pos data n))).isCompact
      nonempty' := hu.2.1.preimage (scaledChart_surjective (c n) (p n) t.source (sourceRadius_pos data n)) }
  obtain ⟨E, _, hE⟩ := compactUltralimit u.val univ F isCompact_univ
    (Eventually.of_forall (fun _ => mem_univ _))
  refine ⟨E, E.isCompact.isClosed, ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hE ε hε] with n hn
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hn
  have hf := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (F n).nonempty E.nonempty (F n).isCompact.isBounded E.isCompact.isBounded
  constructor
  · intro z hz
    simpa only [sphericalSpace_dist] using Metric.exists_dist_lt_of_hausdorffDist_lt hz hn hf
  · intro z hz
    obtain ⟨w, hw, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hz hn hf
    exact ⟨w, hw, by simpa only [dist_comm w z, sphericalSpace_dist] using hd⟩

private theorem moving_point_limit {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ}
    {B : Set ℂ} {g : ℂ → ℂ} {w : ℕ → ℂ} {z : ℂ}
    (hl : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist D F B g)
    (hB : IsOpen B) (hg : ContinuousOn g B) (hz : z ∈ B)
    (hw : Tendsto w (freeFilter u) (𝓝 z)) :
    (∀ᶠ n in freeFilter u, w n ∈ D n) ∧ Tendsto (fun n => F n (w n)) (freeFilter u) (𝓝 (g z)) := by
  obtain ⟨R, hR, hRb⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hz)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrB : Metric.closedBall z r ⊆ B :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRb
  have hball : ∀ᶠ n in freeFilter u, w n ∈ Metric.closedBall z r :=
    (hw.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).mono
      (fun _ hn => Metric.ball_subset_closedBall hn)
  refine ⟨((hl.1 _ (isCompact_closedBall z r) hrB).and hball).mono
    (fun _ hn => hn.1 hn.2), ?_⟩
  have hgw := (hg.continuousAt (hB.mem_nhds hz)).tendsto.comp hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [hl.2 _ (isCompact_closedBall z r) hrB _ he, hball,
    Metric.tendsto_nhds.mp hgw _ he] with n hn hb hd
  change dist (g (w n)) (g z) < ε / 2 at hd
  exact (dist_triangle _ (g (w n)) _).trans_lt (by linarith [hn (w n) hb])

private theorem componentwise_nonconstant {B : Set ℂ} {g : ℂ → ℂ}
    (hB : IsPreconnected B) (hg : ∃ z ∈ B, ∃ w ∈ B, g z ≠ g w) :
    ComponentwiseNonconstant B g := by
  intro z hz he
  rcases hg with ⟨a, ha, b, hb, hab⟩
  rw [hB.connectedComponentIn hz] at he
  exact hab ((he ha).trans (he hb).symm)

private theorem limit_lands {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {B : Set ℂ} {g : ℂ → ℂ}
    {G : ℕ → Set S} {E : Set S}
    (hB : IsPreconnected B) (h0 : (0 : ℂ) ∈ B) (hg0 : g 0 = 0)
    (hconv : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D F B g)
    (hnon : ∃ z ∈ B, ∃ w ∈ B, g z ≠ g w)
    (hE : TendstoSphericalHausdorff (freeFilter u) G E)
    (hmap : ∀ᶠ n in freeFilter u, MapsTo (F n) (D n) (planeComplement (G n))) :
    MapsTo g B (pointedKernel E) := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  have hmaps : MapsTo g B (planeComplement E) := by
    intro z hz
    obtain ⟨V, hV, he⟩ := localCoverage hconv (componentwise_nonconstant hB hnon)
      hz (univ_mem : (univ : Set ℂ) ∈ 𝓝 z)
    apply excludes_hausdorff_limit hV hE
    filter_upwards [he, hmap] with n hn hm w hw
    obtain ⟨a, ha, rfl⟩ := hn hw
    exact hm ha.1
  intro z hz
  have himg : IsPreconnected (g '' B) :=
    hB.image _ (holContinuous (M := .plane) (N := .plane) (holomorphicLimit hconv))
  exact himg.subset_connectedComponentIn
    (show (0 : ℂ) ∈ g '' B from ⟨0, h0, hg0⟩) hmaps.image_subset (mem_image_of_mem _ hz)

/-- An inverse-chart identity on a single point of the actual domain. -/
private theorem apply_coordinate_inverse {Q : ℂ → S} {w : S} (hw : w ∈ range Q) :
    Q (chartInverse univ Q w) = w := by
  rcases hw with ⟨z, rfl⟩
  exact invFunOn_apply_eq (mem_univ z)

private theorem compose_iterate_limits
    {i j : ℕ → ℕ} {P Q R : ℕ → ℂ → S} {U V : ℕ → Set S}
    {B C : Set ℂ} {D : ℕ → Set ℂ} {g H F : ℂ → ℂ}
    (hgi : HasIterateChartLimit f u i P U Q B g)
    (hH : HasIterateChartLimit f u j Q V R C H)
    (hF : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist D
      (fun n => chartInverse univ (R n) ∘ ratIterate f (j n + i n) ∘ P n) B F)
    (hg : MapsTo g B C) : EqOn F (H ∘ g) B := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  intro z hz
  let a := fun n => chartInverse univ (Q n) (ratIterate f (i n) (P n z))
  have ha : Tendsto a (freeFilter u) (𝓝 (g z)) := pointwise_limit hgi.2 hz
  have hDom := hgi.2.1 {z} isCompact_singleton (singleton_subset_iff.mpr hz)
  have hcomp := (moving_point_limit hH.2 hH.1.1
    (holContinuous (M := .plane) (N := .plane) hH.1) (hg hz) ha).2
  refine tendsto_nhds_unique (pointwise_limit hF hz) (hcomp.congr' ?_)
  filter_upwards [hDom] with n hn
  have hq := apply_coordinate_inverse (hn (mem_singleton z)).2
  change chartInverse univ (R n) (ratIterate f (j n) (Q n (a n))) =
    chartInverse univ (R n) (ratIterate f (j n + i n) (P n z))
  rw [show Q n (a n) = _ from hq]
  congr 1
  exact (Function.iterate_add_apply _ _ _ _).symm

private theorem convergence_congr {D D' : ℕ → Set ℂ} {F F' : ℕ → ℂ → ℂ}
    {B : Set ℂ} {g : ℂ → ℂ}
    (hconv : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist D F B g)
    (hD : D =ᶠ[freeFilter u] D') (hF : F =ᶠ[freeFilter u] F') :
    LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist D' F' B g := by
  refine ⟨fun K hK hKB => ?_, fun K hK hKB ε hε => ?_⟩
  · filter_upwards [hconv.1 K hK hKB, hD] with n hn he using he ▸ hn
  · filter_upwards [hconv.2 K hK hKB ε hε, hF] with n hn he using he ▸ hn

private theorem bounded_prefix {data : LevelHistorySequence f u}
    {c : ℕ → SphereCoordinate} {p : ℕ → UnitPhase} {E : Set S}
    (hE : SourceKernelData data c p E) (i : ℕ → ℕ)
    (hi : ∀ᶠ n in freeFilter u, i n ≤ (data.history n).length)
    (c' : SphereCoordinate) (p' : UnitPhase) (x' : ℕ → S) (r' : ℕ → ℝ)
    (hmark : ∀ᶠ n in freeFilter u,
      x' n ∈ (sphereCoordinate c').source ∧
      x' n = ratIterate f ((data.history n).length - i n) (data.history n).source ∧
      r' n = coveringRadius ((data.history n).level (i n)) (x' n))
    (hr' : ∀ᶠ n in freeFilter u, 0 < r' n)
    (hs' : Tendsto r' (freeFilter u) (𝓝 0)) :
    ∃ g, HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => sourceChart data c p n ⁻¹' sourceLevel (data.history n) ∩
          (ratIterate f ((data.history n).length - i n) ∘ sourceChart data c p n) ⁻¹'
            range (A c' p' (x' n) (r' n)))
        (fun n => chartInverse univ (A c' p' (x' n) (r' n)) ∘
          ratIterate f ((data.history n).length - i n) ∘ sourceChart data c p n)
        (pointedKernel E) g := by
  have hgeom := sourceKernel_geometry hE
  apply varying_finite_limit hgeom.2.1.2.1
  · filter_upwards [hr'] with n hn
    obtain ⟨_, _, hlevels⟩ := thicknessData data.uniform_thickness
    have hopen := hlevels _ (level_mem_family data n (data.history n).length)
    exact coordinate_iterate_holomorphic hopen.1.1 _ _ _ _ _ _ _ (sourceRadius_pos data n) hn
  · intro K hK hKB
    obtain ⟨_, C, _, hC, hK'⟩ := (levelHistorySourceCompact data c p E hE).2 K hK hKB
    let M := 2 * C
    have hM : 0 < M := by dsimp [M]; positivity
    have hsmall : ∀ᶠ n in freeFilter u, r' n * M ≤ 1 := by
      have hh := hs'.mul_const M
      rw [zero_mul] at hh
      exact (hh.eventually_lt_const zero_lt_one).mono fun _ hn => hn.le
    refine ⟨M, ?_⟩
    filter_upwards [hK', hi, hmark, hr', hsmall] with n hn hin hm hr hs
    let k : Fin ((data.history n).length + 1) := ⟨i n, Nat.lt_succ_of_le hin⟩
    have hx : x' n = (data.history n).mark k := hm.2.1
    have hR : r' n = (data.history n).radius k := hm.2.2.trans
      (congrArg (coveringRadius ((data.history n).level (i n))) hx)
    have hex (z : ℂ) (hz : z ∈ K) : ∃ w, ‖w‖ < M ∧
        A c' p' (x' n) (r' n) w =
          ratIterate f ((data.history n).length - i n) (sourceChart data c p n z) := by
      have hd := hn.2 k (mem_image_of_mem _ hz)
      change sphericalDist ((data.history n).mark k)
        (ratIterate f ((data.history n).length - i n) (sourceChart data c p n z)) <
        C * (data.history n).radius k at hd
      rw [← hx, ← hR] at hd
      obtain ⟨w, hwe, hwn⟩ := physical_near_center (u := p') hm.1 hr hM hs
        (p := ratIterate f ((data.history n).length - i n) (sourceChart data c p n z))
        (by dsimp [M]; nlinarith only [hd])
      exact ⟨w, hwn, hwe⟩
    obtain ⟨hcontains, _⟩ := hn
    constructor
    · intro z hz
      obtain ⟨w, _, hw⟩ := hex z hz
      obtain ⟨hzU, _⟩ := hcontains z hz
      exact ⟨hzU, ⟨w, hw⟩⟩
    · intro z hz
      obtain ⟨w, hw, he⟩ := hex z hz
      change ‖chartInverse univ (A c' p' (x' n) (r' n))
        (ratIterate f ((data.history n).length - i n) (sourceChart data c p n z))‖ ≤ M
      rw [← he]
      change ‖invFunOn (A c' p' (x' n) (r' n)) univ (A c' p' (x' n) (r' n) w)‖ ≤ M
      rw [(physicalChart_injective c' p' (x' n) (r' n) hr).injOn.leftInvOn_invFunOn
        (mem_univ w)]
      exact hw.le

private theorem target_from_positive (hh : IsPositiveRescaledHistory h) :
    PositiveTarget h.levels h.q h.targetCoord h.targetPhase h.r h.α₀ := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨_, _, ⟨_, _, _, hsrc⟩, hE, _, ht, hF, _, _⟩ := hh.1
  have h0 : (0 : ℂ) ∈ h.kernel := mem_connectedComponentIn hE.2.1
  obtain ⟨k, hk, hconv⟩ := hF.2
  have hk0 : k.val =ᶠ[freeFilter u] fun _ => 0 :=
    Quotient.exact hk
  obtain ⟨l, b, ht⟩ := ht
  obtain ⟨n₀, hn₀⟩ := ht.exists
  obtain ⟨hqcrit, hqJ, hqc, _, hα, hl, hb, _⟩ := hn₀
  refine ⟨hqJ, hqcrit, hqc, hα, ⟨⟨?_,
    Asymptotics.IsBigO.of_bound l⁻¹ ?_⟩, ⟨ht.mono fun _ hn => hn.2.2.2.1,
    Asymptotics.IsBigO.of_bound b ?_⟩⟩,
    b, hb, ?_⟩
  · filter_upwards [ht] with n hn
    obtain ⟨_, _, _, hr, _, _, _, hlr, _⟩ := hn
    exact (mul_pos hl hr).trans_le hlr
  · filter_upwards [ht] with n hn
    obtain ⟨_, _, _, hr, _, _, _, hlow, _⟩ := hn
    rw [Real.norm_eq_abs, abs_of_pos hr, Real.norm_eq_abs,
      abs_of_nonneg ((mul_pos hl hr).le.trans hlow), ← div_eq_inv_mul]
    exact (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using hlow)
  · filter_upwards [ht] with n hn
    obtain ⟨_, _, _, hr, _, _, _, hlow, hupp, _⟩ := hn
    change ‖coveringRadius ((h.levels.history n).level 0) h.q‖ ≤ b * ‖h.r n‖
    have hR : 0 ≤ coveringRadius ((h.levels.history n).level 0) h.q :=
      (mul_pos hl hr).le.trans hlow
    simpa only [Real.norm_eq_abs, abs_of_nonneg hR, abs_of_pos hr] using
      (show coveringRadius ((h.levels.history n).level 0) h.q ≤ b * h.r n from hupp)
  · have hε : 0 < h.α₀ - ‖h.F 0‖ := sub_pos.mpr hh.2.2.1
    filter_upwards [ht, hk0, hsrc, hconv.1 {0} isCompact_singleton (singleton_subset_iff.mpr h0),
      hconv.2 {0} isCompact_singleton (singleton_subset_iff.mpr h0) _ hε] with n hn hk hsrcn hd hne
    obtain ⟨_, _, _, _, _, _, _, _, _, hmem, hrad⟩ := hn
    refine ⟨fun z hz => ⟨hmem (mem_image_of_mem _ hz),
      (hrad _ (mem_image_of_mem _ hz)).2⟩, ?_⟩
    let w := h.prefix (k.val n) n 0
    have hw : ‖w‖ < h.α₀ := by
      have hh' := hne 0 (mem_singleton 0)
      change dist w (h.F 0) < _ at hh'
      have htri := norm_add_le (w - h.F 0) (h.F 0)
      rw [sub_add_cancel] at htri
      rw [dist_eq_norm] at hh'
      linarith
    refine ⟨w, by simpa [DiskSpec.disk, dist_zero_right] using hw, ?_⟩
    have hp := apply_coordinate_inverse (hd (mem_singleton 0))
    change h.terminalChart n w = ratIterate f ((h.levels.history n).length - k.val n)
      (h.sourceChart n 0) at hp
    have htch : h.terminalChart = h.referenceChart := by
      change (match h.terminal with | .positiveScale => _ | .smallerScale _ _ _ _ _ => _) = _
      rw [hh.2.1]
    rw [htch] at hp
    change h.referenceChart n w = ratIterate f ((h.levels.history n).length - 0)
      (h.levels.history n).source
    rw [hp, show k.val n = 0 from hk]
    change ratIterate f _ (A h.sourceCoord h.sourcePhase (h.levels.history n).source
      (h.sourceScale n) 0) = _
    rw [chart_zero _ _ _ _ hsrcn.1]
private abbrev sourceCoords (h : RescaledHistory f u) : ℕ → SphereCoordinate :=
  fun n => compatibleCoord h.sourceCoord (h.levels.history n).source

private theorem sourceScale_eq (h : RescaledHistory f u) (n : ℕ) :
    h.sourceScale n = sourceRadius (h.levels.history n) := by
  simp only [RescaledHistory.sourceScale, HiLevelSequenceSpec.LevelHistory.radius,
    HiLevelSequenceSpec.LevelHistory.mark, sourceRadius, sourceLevel,
    Nat.sub_self, RatdefsSpec.ratIterate, Function.iterate_zero_apply]

private theorem source_geometry (hh : HasRescaledHistory h) :
    SourceKernelData h.levels (sourceCoords h) (fun _ => h.sourcePhase) h.complementLimit ∧
    sourceChart h.levels (sourceCoords h) (fun _ => h.sourcePhase) =ᶠ[freeFilter u] h.sourceChart := by
  obtain ⟨_, _, ⟨x, hx, hxt, he⟩, hE, _⟩ := hh
  have hc : sourceCoords h =ᶠ[freeFilter u] fun _ => h.sourceCoord :=
    he.mono fun _ hn => compatibleCoord_eq _ hn.1
  refine ⟨⟨fun n => compatibleCoord_mem h.sourceCoord (h.levels.history n).source, hE.1, ?_⟩,
    hc.mono ?_⟩
  · intro ε hε
    filter_upwards [hE.2.2 ε hε, hc] with n hn hcn
    simpa only [hcn, sourceScale_eq, sourceLevel] using hn
  · intro n hn
    change A (sourceCoords h n) _ _ _ = A h.sourceCoord _ _ _
    rw [show sourceCoords h n = h.sourceCoord from hn, sourceScale_eq]

private abbrev lagCoords (i : RescaledLagSequence h) (c : SphereCoordinate) : ℕ → SphereCoordinate :=
  fun n => compatibleCoord c ((cutData h.levels i.val).history n).source

private theorem cut_agrees (i : RescaledLagSequence h) (hi : ∀ᶠ n in freeFilter u, 0 < i.val n) :
    ∀ᶠ n in freeFilter u,
      let t := (cutData h.levels i.val).history n
      t.length = i.val n ∧ t.level = (h.levels.history n).level ∧ t.source = lagCenter i n := by
  filter_upwards [hi, i.property] with n hn hn'
  have hh : 0 < i.val n ∧ i.val n ≤ (h.levels.history n).length := ⟨hn, hn'⟩
  simp only [cutData, cutHistory, dite_eq_left hh]
  exact ⟨rfl, rfl, rfl⟩

private theorem lag_coord_eventually (i : RescaledLagSequence h) {c : SphereCoordinate}
    (hx : ∃ x ∈ (sphereCoordinate c).source, Tendsto (lagCenter i) (freeFilter u) (𝓝 x)) :
    ∀ᶠ n in freeFilter u, lagCenter i n ∈ (sphereCoordinate c).source := by
  obtain ⟨x, hx, ht⟩ := hx
  exact ht.eventually ((chart_open (M := .sphere) c).mem_nhds hx)

private theorem lag_geometry (i : RescaledLagSequence h) (hi : ∀ᶠ n in freeFilter u, 0 < i.val n)
    (c : SphereCoordinate) (p : UnitPhase)
    (hc : ∀ᶠ n in freeFilter u, lagCenter i n ∈ (sphereCoordinate c).source) :
    let data := cutData h.levels i.val
    let C := lagCoords i c
    (∀ᶠ n in freeFilter u, 0 < lagRadius i n) ∧
    Tendsto (lagRadius i) (freeFilter u) (𝓝 0) ∧
    sourceChart data C (fun _ => p) =ᶠ[freeFilter u] lagChart i c p ∧
    ∀ E : Set S, IsClosed E →
      (TendstoSphericalHausdorff (freeFilter u) (fun n => scaledComplement (C n) p
        (data.history n).source (sourceRadius (data.history n)) (sourceLevel (data.history n))) E ↔
       TendstoSphericalHausdorff (freeFilter u) (fun n => scaledComplement c p
        (lagCenter i n) (lagRadius i n) (lagLevel i n)) E) := by
  let data := cutData h.levels i.val
  let C := lagCoords i c
  have hEq : ∀ᶠ n in freeFilter u, let t := data.history n
      t.source = lagCenter i n ∧ sourceLevel t = lagLevel i n ∧
        sourceRadius t = lagRadius i n ∧ C n = c := by
    filter_upwards [cut_agrees i hi, hc] with n hn hc'
    obtain ⟨hlen, hlev, hcenter⟩ := hn
    have hlevel : sourceLevel (data.history n) = lagLevel i n := by
      change ((cutData h.levels i.val).history n).level ((cutData h.levels i.val).history n).length = _
      rw [hlev, hlen]
      rfl
    refine ⟨hcenter, hlevel, ?_, ?_⟩
    · rw [sourceRadius, hlevel, hcenter]
      rfl
    · exact compatibleCoord_eq c (hcenter ▸ hc' : (data.history n).source ∈ _)
  have hr : (fun n => sourceRadius (data.history n)) =ᶠ[freeFilter u] lagRadius i :=
    hEq.mono fun _ hn => hn.2.2.1
  refine ⟨((Eventually.of_forall (sourceRadius_pos data)).and hr).mono (fun _ hn => hn.2 ▸ hn.1),
    (sourceRadius_tendsto data).congr' hr, hEq.mono ?_, ?_⟩
  · intro n hn
    change A (C n) p (data.history n).source (sourceRadius (data.history n)) = _
    rw [hn.1, hn.2.2.1, hn.2.2.2]
    rfl
  · intro E _
    have he := hEq.mono fun n hn => by
      show scaledComplement (C n) p (data.history n).source (sourceRadius (data.history n))
        (sourceLevel (data.history n)) = scaledComplement c p (lagCenter i n) (lagRadius i n) (lagLevel i n)
      rw [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
    constructor <;> intro ht ε hε
    · filter_upwards [ht ε hε, he] with n hn he' using he' ▸ hn
    · filter_upwards [ht ε hε, he] with n hn he' using he'.symm ▸ hn

private theorem lag_source_data (i : RescaledLagSequence h) (hi : ∀ᶠ n in freeFilter u, 0 < i.val n)
    (c : SphereCoordinate) (p : UnitPhase)
    (hc : ∀ᶠ n in freeFilter u, lagCenter i n ∈ (sphereCoordinate c).source)
    {E : Set S} (hE : IsLagKernel i c p E) :
    SourceKernelData (cutData h.levels i.val) (lagCoords i c) (fun _ => p) E :=
  ⟨fun _ => compatibleCoord_mem _ _, hE.1,
    ((lag_geometry i hi c p hc).2.2.2 E hE.1).mpr hE.2.2⟩

private abbrev ChartConvergence (f : Rat d) (u : FreeUltrafilter) (k : ℕ → ℕ)
    (P : ℕ → ℂ → S) (U : ℕ → Set S) (Q : ℕ → ℂ → S) (B : Set ℂ) (g : ℂ → ℂ) :=
  HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
    (fun n => P n ⁻¹' U n ∩ (ratIterate f (k n) ∘ P n) ⁻¹' range (Q n))
    (fun n => chartInverse univ (Q n) ∘ ratIterate f (k n) ∘ P n) B g

private theorem transport_chart_convergence {k k' : ℕ → ℕ} {P P' Q Q' : ℕ → ℂ → S}
    {U U' : ℕ → Set S} {B : Set ℂ} {g : ℂ → ℂ}
    (hconv : ChartConvergence f u k P U Q B g)
    (he : ∀ᶠ n in freeFilter u, k n = k' n ∧ P n = P' n ∧ U n = U' n ∧ Q n = Q' n) :
    ChartConvergence f u k' P' U' Q' B g := by
  have hd : (fun n => P n ⁻¹' U n ∩ (ratIterate f (k n) ∘ P n) ⁻¹' range (Q n)) =ᶠ[freeFilter u]
      (fun n => P' n ⁻¹' U' n ∩ (ratIterate f (k' n) ∘ P' n) ⁻¹' range (Q' n)) :=
    he.mono fun n hn => by simp only [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  have hf : (fun n => chartInverse univ (Q n) ∘ ratIterate f (k n) ∘ P n) =ᶠ[freeFilter u]
      (fun n => chartInverse univ (Q' n) ∘ ratIterate f (k' n) ∘ P' n) :=
    he.mono fun n hn => by simp only [hn.1, hn.2.1, hn.2.2.2]
  refine ⟨hconv.1, ?_, convergence_congr hconv.2.2 hd hf⟩
  filter_upwards [hconv.2.1, hd, hf] with n hn hd' hf'
  exact hd' ▸ hf' ▸ hn

private theorem chart_limit_at_zero {k : ℕ → ℕ} {P Q : ℕ → ℂ → S}
    {U : ℕ → Set S} {B : Set ℂ} {g : ℂ → ℂ}
    (hl : HasIterateChartLimit f u k P U Q B g) (h0 : (0 : ℂ) ∈ B)
    (hzero : ∀ᶠ n in freeFilter u, ratIterate f (k n) (P n 0) = Q n 0 ∧ Injective (Q n)) :
    g 0 = 0 := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  apply tendsto_nhds_unique (pointwise_limit hl.2 h0)
  apply tendsto_const_nhds.congr'
  filter_upwards [hzero] with n hn
  change (0 : ℂ) = chartInverse univ (Q n) (ratIterate f (k n) (P n 0))
  rw [hn.1]
  exact (hn.2.injOn.leftInvOn_invFunOn (mem_univ (0 : ℂ))).symm

private theorem lag_landing (i : RescaledLagSequence h)
    {c : SphereCoordinate} {p : UnitPhase} {E : Set S}
    {k : ℕ → ℕ} {P : ℕ → ℂ → S} {U : ℕ → Set S} {B : Set ℂ} {g : ℂ → ℂ}
    (hE : IsLagKernel i c p E) (hB : IsPreconnected B) (h0 : (0 : ℂ) ∈ B) (hg0 : g 0 = 0)
    (hg : ChartConvergence f u k P U (lagChart i c p) B g)
    (hmap : ∀ᶠ n in freeFilter u, MapsTo (ratIterate f (k n)) (U n) (lagLevel i n))
    (hnon : ∃ z ∈ B, ∃ w ∈ B, g z ≠ g w) : MapsTo g B (pointedKernel E) := by
  refine limit_lands hB h0 hg0 hg hnon hE.2.2 ?_
  filter_upwards [hmap] with n hn z hz
  change (chartInverse univ (lagChart i c p n) ∘ ratIterate f (k n) ∘ P n) z ∈
    planeComplement (scaledComplement c p (lagCenter i n) (lagRadius i n) (lagLevel i n))
  rw [← scaledDomain_eq_planeComplement]
  change lagChart i c p n (chartInverse univ (lagChart i c p n) (ratIterate f (k n) (P n z))) ∈ lagLevel i n
  have he := apply_coordinate_inverse (Q := lagChart i c p n)
    (w := ratIterate f (k n) (P n z)) hz.2
  rw [he]
  exact hn hz.1

private theorem terminal_convergence (hh : IsPositiveRescaledHistory h)
    (i : RescaledLagSequence h) (hi : ∀ᶠ n in freeFilter u, 0 < i.val n)
    (c : SphereCoordinate) (p : UnitPhase) {E : Set S} (hE : IsLagKernel i c p E)
    (hc : ∀ᶠ n in freeFilter u, lagCenter i n ∈ (sphereCoordinate c).source) :
    ∃ H, HasIterateChartLimit f u i.val (lagChart i c p) (lagLevel i)
        h.terminalChart (pointedKernel E) H := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  let data := cutData h.levels i.val
  let C := lagCoords i c
  have hs := lag_source_data i hi c p hc hE
  have ht := target_from_positive hh
  have ht' : PositiveTarget data h.q h.targetCoord h.targetPhase h.r h.α₀ := by
    obtain ⟨hq, hc, hqc, hα, hscale, M, hM, hm⟩ := ht
    have hEq := cut_agrees i hi
    have hR : (fun n => coveringRadius ((h.levels.history n).level 0) h.q) =ᶠ[freeFilter u]
      (fun n => coveringRadius ((data.history n).level 0) h.q) :=
      hEq.mono fun n hn => by change _ = coveringRadius ((data.history n).level 0) h.q; rw [hn.2.1]
    refine ⟨hq, hc, hqc, hα,
      ⟨⟨?_, hscale.1.2.congr' EventuallyEq.rfl hR⟩,
       ⟨hscale.2.1, hscale.2.2.congr' hR EventuallyEq.rfl⟩⟩, M, hM, ?_⟩
    · filter_upwards [hscale.1.1, hR] with n hn hr
      change 0 < coveringRadius (((cutData h.levels i.val).history n).level 0) h.q
      exact hr ▸ hn
    · filter_upwards [hm, hEq, i.property] with n hn he hle
      refine ⟨?_, ?_⟩
      · intro z hz
        let qz := A h.targetCoord h.targetPhase h.q (h.r n) z
        change qz ∈ ((cutData h.levels i.val).history n).level 0 ∧
          coveringRadius (((cutData h.levels i.val).history n).level 0) qz ≤ M * h.r n
        rw [he.2.1]
        exact hn.1 z hz
      · change ratIterate f ((data.history n).length - 0) (data.history n).source ∈ _
        rw [he.1, he.2.2]
        have hsum : i.val n - 0 + ((h.levels.history n).length - i.val n) =
            (h.levels.history n).length - 0 := by omega
        simp only [lagCenter, YeChenII.ratIterate, ratIterate_conditional, RatdefsSpec.ratIterate,
          ← Function.iterate_add_apply, hsum]
        exact hn.2
  have hv := levelHistoryFinalBounded data C (fun _ => p) E h.q h.targetCoord h.targetPhase
    h.r h.α₀ hs ht'
  have htch : h.terminalChart = h.referenceChart := by
    change (match h.terminal with | .positiveScale => _ | .smallerScale _ _ _ _ _ => _) = _
    rw [hh.2.1]
  let D := fun n => finalCoordinateDomain (data.history n) (sourceChart data C (fun _ => p) n)
    (h.referenceChart n)
  let F := fun n => finalCoordinateMap (data.history n) (sourceChart data C (fun _ => p) n)
    (h.referenceChart n)
  have hhol : ∀ᶠ n in freeFilter u, HolomorphicOn (D n) (F n) := by
    filter_upwards [ht.2.2.2.2.1.2.1] with n hn
    obtain ⟨_, _, hlevels⟩ := thicknessData data.uniform_thickness
    have hopen := hlevels _ (level_mem_family data n (data.history n).length)
    exact coordinate_iterate_holomorphic hopen.1.1 _ _ _ _ _ _ _ (sourceRadius_pos data n) hn
  have hbound (K : Set ℂ) (hK : IsCompact K) (hKB : K ⊆ pointedKernel E) :
      ∃ M : ℝ, ∀ᶠ n in freeFilter u, K ⊆ D n ∧ ∀ z ∈ K, ‖F n z‖ ≤ M := by
    obtain ⟨M, _, hM⟩ := hv.2 K hK hKB
    refine ⟨M, hM.mono ?_⟩
    intro n hn
    refine ⟨hn.1, fun z hz => ?_⟩
    have hz' : dist (F n z) 0 < M := hn.2 hz
    rw [dist_zero_right] at hz'
    exact hz'.le
  obtain ⟨H, hH⟩ := varying_finite_limit (sourceKernel_geometry hs).2.1.2.1 hhol hbound
  have htransport := transport_chart_convergence hH
    (((cut_agrees i hi).and (lag_geometry i hi c p hc).2.2.1).mono fun n hn =>
      ⟨hn.1.1, hn.2, by rw [sourceLevel, hn.1.1, hn.1.2.1], congrFun htch.symm n⟩)
  exact ⟨H, holomorphicLimit htransport, htransport.2.2⟩

private theorem split_final_convergence (hh : IsPositiveRescaledHistory h)
    (i : RescaledLagSequence h) :
    LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (h.prefixDomain 0)
      (fun n => chartInverse univ (h.terminalChart n) ∘
        ratIterate f (i.val n + ((h.levels.history n).length - i.val n)) ∘ h.sourceChart n)
      h.kernel h.F := by
  obtain ⟨_, _, _, _, _, _, ⟨_, j, hj, hconv⟩, _⟩ := hh.1
  have hj0 : j.val =ᶠ[freeFilter u] fun _ => 0 := Quotient.exact hj
  refine convergence_congr hconv (hj0.mono ?_) ((hj0.and i.property).mono ?_)
  · intro n hn
    simp only [show j.val n = 0 from hn]
  · intro n hn
    change (chartInverse univ (h.terminalChart n) ∘
      ratIterate f ((h.levels.history n).length - j.val n) ∘ h.sourceChart n) = _
    simp only [show j.val n = 0 from hn.1, Nat.sub_zero, Nat.add_sub_of_le hn.2]

theorem lagChartChoice_aux : lagChartChoice_type := by
  intro d f u h i
  obtain ⟨x, _, hx⟩ := compactUltralimit u.val univ (lagCenter i) isCompact_univ
    (Eventually.of_forall fun _ => mem_univ _)
  obtain ⟨c, _, hc, _⟩ := exists_rotation_center x
  exact ⟨c, x, hc, hx⟩

theorem historyFactors_aux : historyFactors_type := by
  intro d f u h i c p hh hi hx
  haveI : (freeFilter u).NeBot := u.val.neBot
  have hc := lag_coord_eventually i hx
  let data := cutData h.levels i.val
  let C := lagCoords i c
  have hgdata := lag_geometry i hi c p hc
  obtain ⟨E, hEc, hE⟩ := complement_limit data C (fun _ => p)
  have hEs : SourceKernelData data C (fun _ => p) E :=
    ⟨fun _ => compatibleCoord_mem _ _, hEc, hE⟩
  have hEk : IsLagKernel i c p E := ⟨hEc, (sourceKernel_geometry hEs).1,
    (hgdata.2.2.2 E hEc).mp hE⟩
  have hs := source_geometry hh.1
  have hBs := sourceKernel_geometry hs.1
  have h0 : (0 : ℂ) ∈ h.kernel := mem_connectedComponentIn hBs.1
  have hi0 : (0 : ℂ) ∈ pointedKernel E := mem_connectedComponentIn hEk.2.1
  obtain ⟨g, hg⟩ := bounded_prefix hs.1 i.val i.property c p (lagCenter i) (lagRadius i)
    (hc.mono fun _ hn => ⟨hn, rfl, rfl⟩) hgdata.1 hgdata.2.1
  have hg' := transport_chart_convergence hg (hs.2.mono fun n hn => ⟨rfl, hn, rfl, rfl⟩)
  have hgconv : HasIterateChartLimit f u (fun n => (h.levels.history n).length - i.val n)
    h.sourceChart (fun n => (h.levels.history n).level (h.levels.history n).length)
    (lagChart i c p) h.kernel g := ⟨holomorphicLimit hg', hg'.2.2⟩
  obtain ⟨H, hH⟩ := terminal_convergence hh i hi c p hEk hc
  obtain ⟨_, _, ⟨_, _, _, hscoord⟩, _, _, _, _, hFnon, _⟩ := hh.1
  have hgz := chart_limit_at_zero hgconv h0 (by
    filter_upwards [hscoord, hc, hgdata.1] with n hn hc' hr
    refine ⟨?_, physicalChart_injective c p _ _ hr⟩
    change ratIterate f _ (A h.sourceCoord h.sourcePhase _ (h.sourceScale n) 0) =
      A c p (lagCenter i n) (lagRadius i n) 0
    rw [chart_zero _ _ _ _ hn.1, chart_zero _ _ _ _ hc']
    rfl)
  have hfull := split_final_convergence hh i
  have hgNon : ∃ z ∈ h.kernel, ∃ w ∈ h.kernel, g z ≠ g w := by
    by_contra! hconst
    have hgMaps : MapsTo g h.kernel (pointedKernel E) := fun z hz =>
      (show g z = 0 from (hconst z hz 0 h0).trans hgz).symm ▸ hi0
    have hEq := compose_iterate_limits hgconv hH hfull hgMaps
    rcases hFnon with ⟨z, hz, w, hw, hzw⟩
    exact hzw ((hEq hz).trans ((congrArg H (hconst z hz w hw)).trans (hEq hw).symm))
  have hm : ∀ᶠ n in freeFilter u,
      MapsTo (ratIterate f ((h.levels.history n).length - i.val n))
        (sourceLevel (h.levels.history n)) (lagLevel i n) :=
    i.property.mono fun n hn => iterate_maps_level (h.levels.history n) hn
  have hgMaps := lag_landing i hEk hBs.2.1.2.2 h0 hgz hg' hm hgNon
  have hEq := compose_iterate_limits hgconv hH hfull hgMaps
  rcases hFnon with ⟨z, hz, w, hw, hzw⟩
  have hHnon : H (g z) ≠ H (g w) := fun he => hzw ((hEq hz).trans (he.trans (hEq hw).symm))
  exact ⟨E, g, H, hEk, hgconv, hH, hgMaps, hgNon, ⟨g z, hgMaps hz, g w, hgMaps hw, hHnon⟩, hEq⟩

theorem historyInterveningFactor_aux : historyInterveningFactor_type := by
  intro d f u h i j ci cj pi pj Ei Ej gi gj hh hij hxi hxj hEi hEj hgi hgj hgjM hgiN
  haveI : (freeFilter u).NeBot := u.val.neBot
  have hi := hij.mono fun _ hn => hn.1
  have hj := hij.mono fun _ hn => hn.1.trans hn.2
  have hci := lag_coord_eventually i hxi
  have hcj := lag_coord_eventually j hxj
  let data := cutData h.levels j.val
  have hdata := cut_agrees j hj
  have hEs := lag_source_data j hj cj pj hcj hEj
  have hgeo := lag_geometry i hi ci pi hci
  have hjgeo := lag_geometry j hj cj pj hcj
  have hmark : ∀ᶠ n in freeFilter u,
      lagCenter i n ∈ (sphereCoordinate ci).source ∧
      lagCenter i n = ratIterate f ((data.history n).length - i.val n) (data.history n).source ∧
      lagRadius i n = coveringRadius ((data.history n).level (i.val n)) (lagCenter i n) := by
    filter_upwards [hdata, hci, hij, j.property] with n hn hc hijn hjn
    refine ⟨hc, ?_, ?_⟩
    · rw [hn.1, hn.2.2]
      simp only [lagCenter, YeChenII.ratIterate, ratIterate_conditional, RatdefsSpec.ratIterate,
        ← Function.iterate_add_apply,
        show j.val n - i.val n + ((h.levels.history n).length - j.val n) =
          (h.levels.history n).length - i.val n by omega]
    · rw [hn.2.1]
      rfl
  obtain ⟨K, hK⟩ := bounded_prefix hEs i.val ((hdata.and hij).mono fun n hn => by
    change i.val n ≤ (data.history n).length
    rw [hn.1.1]
    exact hn.2.2.le) ci pi (lagCenter i) (lagRadius i) hmark hgeo.1 hgeo.2.1
  have hK' := transport_chart_convergence hK ((hdata.and hjgeo.2.2.1).mono fun n hn =>
    ⟨by rw [hn.1.1], hn.2, by rw [sourceLevel, hn.1.1, hn.1.2.1], rfl⟩)
  have hKconv : HasIterateChartLimit f u (fun n => j.val n - i.val n) (lagChart j cj pj) (lagLevel j)
    (lagChart i ci pi) (pointedKernel Ej) K := ⟨holomorphicLimit hK', hK'.2.2⟩
  have hgi' : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist _
      (fun n => chartInverse univ (lagChart i ci pi n) ∘
        RatdefsSpec.ratIterate f (j.val n - i.val n + ((h.levels.history n).length - j.val n)) ∘
          h.sourceChart n) h.kernel gi := convergence_congr hgi.2 EventuallyEq.rfl (by
    filter_upwards [hij, j.property] with n hn hjn
    simp only [show j.val n - i.val n + ((h.levels.history n).length - j.val n) =
        (h.levels.history n).length - i.val n by omega])
  have heq := compose_iterate_limits hgj hKconv hgi' hgjM
  obtain ⟨z, hz, w, hw, hzw⟩ := hgiN
  have hKN : ∃ z ∈ pointedKernel Ej, ∃ w ∈ pointedKernel Ej, K z ≠ K w :=
    ⟨gj z, hgjM hz, gj w, hgjM hw, fun he => hzw ((heq hz).trans (he.trans (heq hw).symm))⟩
  have hz0 : (0 : ℂ) ∈ pointedKernel Ej := mem_connectedComponentIn hEj.2.1
  have hK0 := chart_limit_at_zero hKconv hz0 (by
    filter_upwards [hmark, hdata, hci, hcj, hgeo.1] with n hn hjn hcin hcjn hr
    refine ⟨?_, physicalChart_injective ci pi _ _ hr⟩
    change ratIterate f _ (A cj pj (lagCenter j n) (lagRadius j n) 0) =
      A ci pi (lagCenter i n) (lagRadius i n) 0
    rw [chart_zero _ _ _ _ hcjn, chart_zero _ _ _ _ hcin]
    rw [hjn.1, hjn.2.2] at hn
    exact hn.2.1.symm)
  have hm : ∀ᶠ n in freeFilter u, MapsTo (ratIterate f (j.val n - i.val n))
      (lagLevel j n) (lagLevel i n) := by
    filter_upwards [hdata, hij] with n hn hin
    have hi' : i.val n ≤ (data.history n).length := by rw [hn.1]; exact hin.2.le
    have hmap := iterate_maps_level (data.history n) hi'
    change MapsTo (RatdefsSpec.ratIterate f (((cutData h.levels j.val).history n).length - i.val n))
      (sourceLevel ((cutData h.levels j.val).history n))
      (((cutData h.levels j.val).history n).level (i.val n)) at hmap
    change MapsTo (RatdefsSpec.ratIterate f (j.val n - i.val n)) _ _
    simpa only [sourceLevel, hn.1, hn.2.1, lagLevel] using hmap
  have hKM := lag_landing i hEi (sourceKernel_geometry hEs).2.1.2.2 hz0 hK0 hK' hm hKN
  exact ⟨K, hKconv, hKM, hKN, heq.symm⟩

end HistoryFactoring

theorem lagChartChoice : HiFactoringSpec.lagChartChoice_type := HistoryFactoring.lagChartChoice_aux

theorem historyFactors : HiFactoringSpec.historyFactors_type := HistoryFactoring.historyFactors_aux

theorem historyInterveningFactor : HiFactoringSpec.historyInterveningFactor_type :=
  HistoryFactoring.historyInterveningFactor_aux

abbrev IsLagKernel := @HiFactoringSpec.IsLagKernel
abbrev HasIterateChartLimit := @HiFactoringSpec.HasIterateChartLimit

end YeChenII
