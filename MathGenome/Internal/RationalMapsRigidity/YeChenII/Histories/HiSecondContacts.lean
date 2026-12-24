import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSecondContacts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSecondLoss
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbEnergy
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShift
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace YeChenII

set_option maxHeartbeats 600000
set_option maxRecDepth 2048

open Set Function Topology DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec
open HiPullLossSpec HiShiftSpec HiShiftWidthSpec HiSecondLossSpec HiSecondContactsSpec
open HiEnergySpec GreenSpec BranchdefsSpec DegreeDefsSpec GermSpec
open scoped ENNReal ContDiff
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "sphereSphericalDeriv" => DiskSpec.sphereSphericalDeriv
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance
local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "historyRadius" => HistorySpec.historyRadius
local notation "historyWidth" => HistorySpec.historyWidth
local notation "historyInverseScale" => HistorySpec.historyInverseScale
local notation "historyBallPullback" => HiPullLossSpec.historyBallPullback
local notation "sphereGreen" => GreenSpec.sphereGreen
local notation "sphereGreenExtended" => GreenSpec.sphereGreenExtended

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private spherical_center_mem from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
open private sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private ball_frontier_distance from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss
open private firstLossContinuous local_disk_dist_bound from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstLoss
open private thick_hyperbolic radius_positive iterate_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private history_iterate_segment from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShift
open private shiftedEndpointDerivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShiftWidth
open private boundary_le_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private degree_positive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper

attribute [local instance] sphericalSpace

private theorem secondContact_gain {x y : S} {F : S → S}
    {a b κ c C M r : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hF : SphereHolomorphicOn (sphericalDisk x (κ * a)) F)
    (hbound : HiLiftsSpec.HasDiskBounds F x y a b κ c C M)
    (hxy : F x = y) (hr : r < κ * a) {p : S}
    (hp : sphericalDist x p ≤ r) :
    sphericalDist y (F p) ≤ (M * sphereSphericalDeriv F x) * r := by
  have hx := spherical_center_mem x (mul_pos hκ ha)
  have hFpos := (hbound.1 x hx x hx).1
  rw [← hxy]
  exact (local_disk_dist_bound hF (hp.trans_lt hr) (fun z hz =>
    (div_le_iff₀ hFpos).mp (hbound.1 z hz x hx).2)).trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg (by
      have := (hbound.1 x hx x hx).2
      rw [div_self hFpos.ne'] at this
      linarith) hFpos.le))

private theorem secondContact_push {d n : ℕ} {f : Rat d} {U : ℕ → Set S}
    (g : BackwardHistory f U n) (r : ℝ) (s j : Fin (n + 1)) (hsj : s ≤ j) :
    MapsTo (ratIterate f (j.val - s.val))
      (historyBallPullback f (g.mark 0) r j.val (g.mark j))
      (historyBallPullback f (g.mark 0) r s.val (g.mark s)) := by
  let F := ratIterate f (j.val - s.val)
  let D := fun i : Fin (n + 1) => historyBallPullback f (g.mark 0) r i.val (g.mark i)
  have hmark : F (g.mark j) = g.mark s := by
    have he : j.val - s.val + s.val = j.val := Nat.sub_add_cancel hsj
    have he' : (⟨j.val - s.val + s.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext he
    simpa only [he'] using history_iterate_segment g s.val (j.val - s.val)
      (he.trans_le (Nat.le_of_lt_succ j.isLt))
  have he : ratIterate f s.val ∘ F = ratIterate f j.val := by
    change f.val^[s.val] ∘ f.val^[j.val - s.val] = f.val^[j.val]
    rw [← Function.iterate_add, Nat.add_sub_of_le hsj]
  intro y hy
  change F y ∈ D s
  have hsub : F '' D j ⊆ ratIterate f s.val ⁻¹' sphericalDisk (g.mark 0) r := by
    rintro _ ⟨z, hz, rfl⟩
    change (ratIterate f s.val ∘ F) z ∈ sphericalDisk (g.mark 0) r
    rw [he]
    exact connectedComponentIn_subset (ratIterate f j.val ⁻¹' sphericalDisk (g.mark 0) r) (g.mark j) hz
  have hpre : IsPreconnected (F '' D j) :=
    isPreconnected_connectedComponentIn.image _ (firstLossContinuous
      (iterate_holomorphic f _) |>.mono (subset_univ _))
  have hj : g.mark j ∈ D j := mem_connectedComponentIn
    (connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩)
  exact hpre.subset_connectedComponentIn (hmark ▸ mem_image_of_mem F hj) hsub
    (mem_image_of_mem F hy)

private theorem secondContact_index {d N n : ℕ} {f : Rat d} {U : ℕ → Set S}
    {g : BackwardHistory f U n} {a q : Fin (N + 1)} {s t : Fin (n + 1)}
    {r : ℝ} {i : ℤ} (hi : i ∈ (secondContactData g a q s t r).indices) :
    (0 ≤ i ∧ s.val < i.toNat ∧ i.toNat ≤ t.val) := by
  have hh := Finset.mem_Icc.mp hi
  change (s.val : ℤ) + 1 ≤ i ∧ i ≤ (t.val : ℤ) at hh
  omega

private theorem secondContact_radiusBall {𝒲 : Set (Set S)} {L α : ℝ}
    (hα : 0 < α) (hαL : α ≤ L / 2)
    (hb : ∀ X ∈ 𝒲, ∀ x ∈ X, L * coveringRadius X x ≤ boundaryDistance X x)
    {X : Set S} (hX : X ∈ 𝒲) {x : S} (hx : x ∈ X)
    (hR : 0 < coveringRadius X x) :
    IsCompact (closure (sphericalDisk x (α * coveringRadius X x))) ∧
      closure (sphericalDisk x (α * coveringRadius X x)) ⊆ X := by
  refine ⟨isClosed_closure.isCompact, ?_⟩
  intro y hy
  have he : sphericalDisk x (α * coveringRadius X x) = Metric.ball x (α * coveringRadius X x) := by
    ext z
    change sphericalDist x z < _ ↔ dist z x < _
    rw [sphericalSpace_dist, sphericalDist_comm x z]
  rw [he] at hy
  have hh := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy)
  by_contra h
  have hd : boundaryDistance X x ≤ dist y x :=
    (boundary_le_dist (x := x) (show y ∈ Xᶜ from h)).trans_eq
      ((sphericalSpace_dist x y).symm.trans (dist_comm x y))
  have hLT : α * coveringRadius X x < L * coveringRadius X x :=
    mul_lt_mul_of_pos_right (by linarith) hR
  linarith [hb X hX x hx]

private theorem secondContact_atBand {d N n : ℕ} {f : Rat d} {U : ℕ → Set S}
    (g : BackwardHistory f U n) (a q : Fin (N + 1)) (s t : Fin (n + 1)) (r : ℝ) :
    Finset.map
      ⟨(fun i : Fin (n + 1) => (i.val : ℤ)), by
        intro i j h
        exact Fin.ext (Int.ofNat.inj h)⟩
      (Finset.Ioc s t) = (secondContactData g a q s t r).indices := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hj
    have h1' : s.val < j.val := h1
    have h2' : j.val ≤ t.val := h2
    apply Finset.mem_Icc.mpr
    change (s.val : ℤ) + 1 ≤ (j.val : ℤ) ∧ (j.val : ℤ) ≤ (t.val : ℤ)
    omega
  · intro hi
    obtain ⟨hi0, hs, ht⟩ := secondContact_index hi
    let j : Fin (n + 1) := ⟨i.toNat, ht.trans_lt t.isLt⟩
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Ioc.mpr ⟨hs, ht⟩, Int.toNat_of_nonneg hi0⟩

-- Local smooth defining functions for the regular pullback of the second disk.
private def HasSmoothHistoryPullbacks : Prop :=
  ∀ {d n : ℕ} {f : Rat d} {U : ℕ → Set S}
    (g : BackwardHistory f U n) (r : ℝ), 0 < r → r < Real.pi / 2 →
      ∀ i : Fin (n + 1),
        Disjoint (frontier (sphericalDisk (g.mark 0) r))
          (ratIterate f i.val '' criticalSet univ (ratIterate f i.val)) →
        IsAnalyticBorderedDomain (historyBallPullback f (g.mark 0) r i.val (g.mark i)) →
        IsSmoothlyBoundedDomain (historyBallPullback f (g.mark 0) r i.val (g.mark i))

open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate finiteCoordinate_sphereFinite)
open private ball_chart ball_simplyConnected ball_analytic_boundary iterate_mark
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss
open private sphericalDisk_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private analytic_germ chart_inverse_open_preimage coordinate_at from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private sphere_local_homeomorph rat_data regular_preimage_degree
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary

private theorem secondContact_smoothPullback : HasSmoothHistoryPullbacks := by
  intro d n f U g r hr hrπ i hreg hD
  let B := sphericalDisk (g.mark 0) r
  let F := ratIterate f i.val
  let D := historyBallPullback f (g.mark 0) r i.val (g.mark i)
  have hFi : F (g.mark i) ∈ B := by
    change ratIterate f i.val (g.mark i) ∈ sphericalDisk (g.mark 0) r
    rw [iterate_mark f g.mark (fun j => g.step j) i]
    exact spherical_center_mem _ hr
  obtain ⟨f', hf'⟩ := rat_iterate f i.val
  have hFhol : Holomorphic (M := .sphere) (N := .sphere) univ F := by
    change Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f i.val)
    exact hf' ▸ (rat_data f').1
  have hFn : ComponentwiseNonconstant univ F := by
    change ComponentwiseNonconstant univ (ratIterate f i.val)
    exact hf' ▸ Proper.sphere_componentwiseNonconstant (rat_data f').2.2
  have hproper : IsProperAnalyticBoundaryMap D B F := by
    have hh := AnalyticBoundary.pullback f' (sphericalDisk_open _ _)
      (ball_simplyConnected _ hr hrπ).isPathConnected.isConnected (ball_analytic_boundary _ hr hrπ)
      (show Disjoint (frontier B) (f'.val '' criticalSet univ f'.val) by rwa [hf'])
      (show f'.val (g.mark i) ∈ B by rwa [hf'])
    simpa only [D, B, F, HiPullLossSpec.historyBallPullback, hf'] using hh
  refine ⟨hD.1, hD.2.1, ?_⟩
  intro x hx
  have hxF : F x ∈ frontier B :=
    AnalyticBoundary.boundary_maps_to hproper (subset_univ _) hFhol (fun _ _ => rfl) hx
  have hFdeg : localDegree F x = 1 := regular_preimage_degree hFhol hFn hreg hxF
  obtain ⟨e, ⟨rot, hrot⟩, he⟩ := ball_chart (g.mark 0) hr hrπ
  let R := Real.tan r
  have hR : 0 < R := Real.tan_pos_of_pos_of_lt_pi_div_two hr hrπ
  let C := Metric.ball (0 : ℂ) R
  let L := e ∘ sphereFinite
  have hL : IsOpenEmbedding L := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hLC : L '' C = B := he
  have hLCf : L '' Metric.sphere 0 R = frontier B := by
    rw [← hLC, frontier, (hL.isOpenMap _ Metric.isOpen_ball).interior_eq]
    have hcl : closure (L '' C) = L '' closure C := by
      refine (closure_minimal (image_mono subset_closure) ?_).antisymm
        (image_closure_subset_closure_image hL.continuous)
      change IsClosed (L '' closure (Metric.ball 0 R))
      rw [closure_ball _ hR.ne']
      exact ((isCompact_closedBall (0 : ℂ) R).image hL.continuous).isClosed
    have heC : closure C \ C = Metric.sphere 0 R := by
      change closure (Metric.ball 0 R) \ Metric.ball 0 R = _
      have hh := frontier_ball (0 : ℂ) hR.ne'
      rwa [frontier, Metric.isOpen_ball.interior_eq] at hh
    rw [hcl, ← Set.image_sdiff hL.injective, heC]
  obtain ⟨z₀, hz₀, hzF⟩ := hLCf.symm ▸ hxF
  obtain ⟨J, hxJ, hJ⟩ := sphere_local_homeomorph hFhol hFdeg
  have hFJ : F x ∈ J.target := by
    rw [hJ hxJ]
    exact J.map_source hxJ
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.mp
    (hL.continuous.continuousAt (J.open_target.mem_nhds (hzF.symm ▸ hFJ)))
  let Q := Metric.ball z₀ δ
  have hQT : L '' Q ⊆ J.target := fun _ ⟨w, hw, hew⟩ => hew ▸ hδJ hw
  let O := J.symm '' (L '' Q)
  have hOo : IsOpen O := J.symm.isOpen_image_of_subset_source (hL.isOpenMap _ Metric.isOpen_ball) hQT
  have hOx : x ∈ O := by
    refine ⟨F x, ⟨z₀, Metric.mem_ball_self hδ, hzF⟩, ?_⟩
    rw [hJ hxJ, J.left_inv hxJ]
  have hOF : ∀ y ∈ O, F y ∈ L '' Q := by
    rintro _ ⟨w, hw, rfl⟩
    rwa [hJ (J.map_target (hQT hw)), J.right_inv (hQT hw)]
  let A := F ⁻¹' B
  have hOC : O ∩ A = J.symm '' (L '' (Q ∩ C)) := by
    ext y
    constructor
    · rintro ⟨⟨w, ⟨v, hv, rfl⟩, rfl⟩, hb⟩
      have ht := hQT (mem_image_of_mem L hv)
      change F (J.symm (L v)) ∈ B at hb
      rw [hJ (J.map_target ht), J.right_inv ht, ← hLC] at hb
      obtain ⟨b, hb, heq⟩ := hb
      exact ⟨L v, ⟨v, ⟨hv, (hL.injective heq) ▸ hb⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have ht := hQT (mem_image_of_mem L hv.1)
      refine ⟨⟨L v, mem_image_of_mem L hv.1, rfl⟩, ?_⟩
      change F (J.symm (L v)) ∈ B
      rw [hJ (J.map_target ht), J.right_inv ht, ← hLC]
      exact mem_image_of_mem L hv.2
  have hOD : O ∩ A ⊆ D := by
    have hP : IsPreconnected (O ∩ A) := by
      rw [hOC]
      exact (((convex_ball z₀ δ).inter (convex_ball 0 R)).isPreconnected.image _
        hL.continuous.continuousOn).image _ (J.continuousOn_symm.mono
          ((image_mono inter_subset_left).trans hQT))
    obtain ⟨y, hyO, hyD⟩ := mem_closure_iff.mp (frontier_subset_closure hx) O hOo hOx
    change O ∩ A ⊆ connectedComponentIn A (g.mark i)
    rw [connectedComponentIn_eq (show y ∈ connectedComponentIn A (g.mark i) from hyD)]
    exact hP.subset_connectedComponentIn ⟨hyO, connectedComponentIn_subset _ _ hyD⟩ inter_subset_right
  have hOA {y : S} (hy : y ∈ O) : y ∈ D ↔ F y ∈ B :=
    ⟨fun hyD => connectedComponentIn_subset A (g.mark i) hyD, fun hyB => hOD ⟨hy, hyB⟩⟩
  let c : SphereCoordinate := GermSpec.chosenChart .sphere x
  have hc : x ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere x
  have heInv : ∃ rotInv : Rat 1, rotInv.val = (e.symm : S → S) := by
    apply (degree_one_iff_mobius _).mpr
    obtain ⟨M, hM, hm⟩ := (degree_one_iff_mobius _).mp ⟨rot, hrot⟩
    let Minv := D12Complex.Mobius.inverseCoefficients M
    refine ⟨Minv, D12Complex.Mobius.regular_inverseCoefficients M hM, ?_⟩
    funext w
    apply e.injective
    rw [e.apply_symm_apply, hm]
    exact ((D12Complex.Mobius.mobiusMap_inverse M hM).2 w).symm
  obtain ⟨rotInv, hrotInv⟩ := heInv
  have hehol : Holomorphic (M := .sphere) (N := .sphere) univ e.symm := by
    exact hrotInv ▸ (rat_data rotInv).1
  have hen := Proper.sphere_componentwiseNonconstant
    (show ∃ a b : S, e.symm a ≠ e.symm b from
      ⟨sphereInfty, sphereFinite 0, fun h => OnePoint.infty_ne_coe 0 (e.symm.injective h)⟩)
  let H := e.symm ∘ F
  have hH : Holomorphic (M := .sphere) (N := .sphere) univ H :=
    Germs.holomorphic_comp hFhol hehol (mapsTo_univ _ _)
  have hHn : ComponentwiseNonconstant univ H :=
    Proper.sphere_componentwiseNonconstant (by
      obtain ⟨a, b, hab⟩ := (rat_data f').2.2
      exact ⟨a, b, fun h => hab (by simpa [H, F, ← hf'] using e.symm.injective h)⟩)
  have hHdeg : localDegree H x = 1 := by
    change degree (M := .sphere) (N := .sphere) H x = 1
    rw [Germs.degree_comp hFhol hehol (mapsTo_univ _ _) hFn hen (mem_univ x)]
    change localDegree F x * localDegree e.symm (F x) = 1
    rw [hFdeg, one_mul]
    exact le_antisymm (hrotInv ▸ rat_localDegree_le rotInv (F x))
      (degree_positive hehol hen (mem_univ (F x)))
  have hHz : H x = sphereFinite z₀ := by
    change e.symm (F x) = _
    rw [← hzF]
    exact e.symm_apply_apply _
  have hfinite {y : S} (hy : y ∈ O) : H y ∈ (chart (M := .sphere) .finite).source := by
    obtain ⟨w, _, hw⟩ := hOF y hy
    have heq : H y = sphereFinite w := by
      change e.symm (F y) = _
      rw [← hw]
      exact e.symm_apply_apply _
    rw [heq]
    exact OnePoint.coe_ne_infty w
  let W := sphereChartRegion c O
  have hWo : IsOpen W := chart_inverse_open_preimage (M := .sphere) c hOo
  let φ := coordinateMap (M := .sphere) (N := .sphere) c .finite H
  let ρ := fun z => ‖φ z‖ ^ 2 - R ^ 2
  have hφ (w) (hw : w ∈ W) : AnalyticAt ℂ φ w := by
    let y := (sphereCoordinate c).symm w
    have hys : y ∈ (sphereCoordinate c).source := (sphereCoordinate c).map_target hw.1
    have heq : sphereCoordinate c y = w := (sphereCoordinate c).right_inv hw.1
    rw [← heq]
    exact analytic_germ.mp (((Germs.holomorphic_iff _ _).mp hH).2 y (mem_univ y) |>.2
      c .finite hys (hfinite hw.2))
  have hwx : sphereCoordinate c x ∈ W := by
    refine ⟨(sphereCoordinate c).map_source hc, ?_⟩
    change (sphereCoordinate c).symm (sphereCoordinate c x) ∈ O
    rwa [(sphereCoordinate c).left_inv hc]
  have hφx : φ (sphereCoordinate c x) = z₀ := by
    rw [show φ (sphereCoordinate c x) = chart (M := .sphere) .finite (H x) from coordinate_at hc, hHz]
    exact finiteCoordinate_sphereFinite z₀
  have hnorm : ‖z₀‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀
  refine ⟨c, hc, W, ρ, hWo, hwx, inter_subset_left, ?_, ?_, ?_, ?_⟩
  · have hcd : ContDiffOn ℝ ∞ φ W :=
      fun w hw => ((hφ w hw).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
    exact (hcd.norm_sq ℝ).sub contDiffOn_const
  · simp [ρ, hφx, hnorm]
  · have h' : deriv φ (sphereCoordinate c x) ≠ 0 := by
      intro hh
      have hh' := (Germs.derivative_order (M := .sphere) (N := .sphere) c .finite hH hHn (mem_univ x) hc (hfinite hOx)).2.mpr hh
      change x ∈ univ ∧ 1 < localDegree H x at hh'
      exact (by simpa [hHdeg] using hh'.2)
    let w := sphereCoordinate c x
    let v := z₀ / deriv φ w
    have hdφ := ((hφ w hwx).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have hdρ := (hdφ.norm_sq.sub_const (R ^ 2)).fderiv
    change fderiv ℝ ρ w ≠ 0
    rw [hdρ]
    intro hzero
    have hval := DFunLike.congr_fun hzero v
    have hdir : (((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ w)).restrictScalars ℝ) v) = z₀ := by
      change v * deriv φ w = z₀
      exact div_mul_cancel₀ _ h'
    change (2 : ℕ) • inner ℝ (φ w)
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ w)).restrictScalars ℝ) v) = 0 at hval
    rw [hdir, hφx, real_inner_self_eq_norm_sq, hnorm, two_nsmul] at hval
    nlinarith [sq_pos_of_pos hR]
  · ext w
    constructor
    · rintro ⟨hw, hwD⟩
      refine ⟨hw, ?_⟩
      have hB := (hOA hw.2).mp hwD.2
      rw [← hLC] at hB
      obtain ⟨v, hv, hvF⟩ := hB
      have hφw : φ w = v := by
        change finiteCoordinate (e.symm (F ((sphereCoordinate c).symm w))) = v
        rw [← hvF]
        change finiteCoordinate (e.symm (e (sphereFinite v))) = v
        simp
      rw [show ρ w = ‖v‖ ^ 2 - R ^ 2 by simp [ρ, hφw]]
      have hvR : ‖v‖ < R := by simpa [C, Metric.mem_ball, dist_zero_right] using hv
      nlinarith [norm_nonneg v]
    · rintro ⟨hw, hwρ⟩
      refine ⟨hw, hw.1, (hOA hw.2).mpr ?_⟩
      obtain ⟨v, _, hvF⟩ := hOF _ hw.2
      have hφw : φ w = v := by
        change finiteCoordinate (e.symm (F ((sphereCoordinate c).symm w))) = v
        rw [← hvF]
        change finiteCoordinate (e.symm (e (sphereFinite v))) = v
        simp
      rw [← hLC]
      refine ⟨v, ?_, hvF⟩
      have hvR : ‖v‖ < R := by
        change ‖φ w‖ ^ 2 - R ^ 2 < 0 at hwρ
        rw [hφw] at hwρ
        nlinarith [norm_nonneg v]
      simpa [C, Metric.mem_ball, dist_zero_right] using hvR

private theorem secondContact_fromSmooth
    (hsmooth : HasSmoothHistoryPullbacks) (loss : historyBandSecondLoss_type) :
    historyBandSecondContacts_type := by
  intro d f F hd hF
  obtain ⟨ξ₀, hξ₀, K, hK, hcompare⟩ := history_nestedRadiusComparison hF
  refine ⟨ξ₀, hξ₀, ?_⟩
  intro η ε ξ κ M β σ cStar hη hε hξ hκ hξκ hM hβ hσ hσκ hMs hStar
  have hξp := hξ.1
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hσp := hσ.1
  have hcStar := hStar.1
  obtain ⟨Wfam, L₀, hFW, hW, hL₀, hloss⟩ := loss f F hd hF
  obtain ⟨c₅, c₀, hc₅, hc₀, hloss⟩ :=
    hloss η ξ κ M β σ cStar hη hξ.1 hκ hM hβ hσ hσκ hMs hStar
  obtain ⟨L, Uc, hL, _, hWcmp⟩ := hW.2
  obtain ⟨βE, hβE, henergy⟩ := rbEnergy Wfam hW
  obtain ⟨_, κO, _, cO, CO, MO, _, _, hκO, _, _, _, hMO, _, hlocal⟩ :=
    historyLocalEstimates f F hF η ε hη hε
  obtain ⟨α₀, hα₀, hcompare⟩ := hcompare ξ hξ MO (by linarith)
  let α := min α₀ (min (κO / 2) (L / 2))
  have hα : 0 < α := lt_min hα₀ (lt_min (by linarith [hκO.1]) (by positivity))
  have hα₀' : α ≤ α₀ := min_le_left _ _
  have hακ : α < κO := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [hκO.1]))
  have hαL : α ≤ L / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨K, 2 * M * ξ, α, max 2 (1 / (c₅ * βE)), hK, by positivity, hα, le_max_left _ _, ?_⟩
  intro T hT
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTp : 0 < T := by linarith
  let b := L₀ * min 1 (cStar / T)
  let b₀ := 1 / (c₅ * T)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hbE : b₀ ≤ βE := by
    apply (div_le_iff₀ (mul_pos hc₅ hTp)).mpr
    have hh := (div_le_iff₀ (mul_pos hc₅ hβE)).mp ((le_max_right _ _).trans hT)
    linarith only [hh, show βE * (c₅ * T) = T * (c₅ * βE) by ring]
  obtain ⟨CE, hCE, henergy⟩ := henergy b α hb hα
  refine ⟨c₀ / CE, by positivity, ?_⟩
  intro B hB
  obtain ⟨δ, hδ, hloss⟩ := hloss T B hT2 hB
  refine ⟨δ, hδ, ?_⟩
  intro N U h hUF cutoffs units hclear a l q ha hq hstatus
  dsimp only
  intro hγ₁ hE hsmall hwq hℓ hℓB hdq hw g hg hgclear hgBounds hWmono s t has hst htql hWsL hWsU hWtL hWtU
  obtain ⟨r, hr, hrπ, hrU, hrReg, hzero, hdom, harr, hDs, hws, hwsL, hwt, hwtU, hearly,
    hcut, hcmp, crit, hcritLate, hcrit, hγ, hgreen, hsum⟩ :=
    hloss h hUF cutoffs units ε hclear a l q ha hq hstatus hE hsmall hwq hℓ hℓB hdq hw
      g hg hgclear hgBounds hWmono s t has hst htql hWsL hWsU hWtL hWtU
  let D := fun i : Fin (N - q.val + 1) => historyBallPullback f (g.mark 0) r i.val (g.mark i)
  let Y := fun i : Fin (N - q.val + 1) => connectedComponentIn (D i ∩ U (i.val + q.val)) (g.mark i)
  let data := secondContactData g a q s t r
  have hWsp : 0 < historyWidth g s := (mul_pos (mul_pos (mul_pos hβ.1 hTp) hℓ) hE).trans_le hWsL
  have hrp : 0 < r := lt_trans (mul_pos (by positivity) hWsp) hr.1
  have hlevel (i : ℕ) : U i ∈ Wfam := hFW (hUF (mem_range_self _))
  have hropen (i : ℕ) : IsOpen (U i) := (hWcmp _ (hlevel i)).1
  have hfIndex {i : ℤ} (hi : i ∈ data.indices) :
      ∃ k : Fin (N - q.val + 1), k.val = i.toNat ∧ s < k ∧ k ≤ t ∧
        data.D i = D k ∧ data.V i = U (k.val + q.val) ∧ data.z i = g.mark k ∧ data.Y i = Y k := by
    obtain ⟨_, hsi, hit⟩ := secondContact_index hi
    let k : Fin (N - q.val + 1) := ⟨i.toNat, hit.trans_lt t.isLt⟩
    have hm : min i.toNat (N - q.val) = i.toNat := min_eq_left (by have := t.isLt; omega)
    have he : (⟨min i.toNat (N - q.val), by omega⟩ : Fin (N - q.val + 1)) = k := Fin.ext hm
    have hD : data.D i = D k := by
      change historyBallPullback f (g.mark 0) r i.toNat (g.mark _) = D k
      rw [he]
    have hz : data.z i = g.mark k := congrArg g.mark he
    refine ⟨k, rfl, hsi, hit, hD, rfl, hz, ?_⟩
    change connectedComponentIn (data.D i ∩ data.V i) (data.z i) = _
    rw [hD, hz]
    rfl
  have hmark : data.HasMarkedDomains := by
    refine ⟨hropen a.val, ?_⟩
    intro i hi
    obtain ⟨k, _, hsk, hkt, hD, hV, hz, _⟩ := hfIndex hi
    rw [hD, hV, hz]
    have hc := hcmp k hsk hkt
    exact ⟨hsmooth g r hrp hrπ k (hrReg _ (Nat.le_of_lt_succ k.isLt)) (hdom k).2.1,
      hc.2.2.1, hropen _, hc.2.2.2.1⟩
  have hfam : data.HasThickDomains Wfam := by
    refine ⟨hW, hlevel _, ?_⟩
    intro i hi
    obtain ⟨k, _, hsk, hkt, hD, _, _, hY⟩ := hfIndex hi
    rw [hD, hY]
    exact ⟨(hcmp k hsk hkt).1, (hcmp k hsk hkt).2.1⟩
  have hrat : data.HasRadiusComparison b b₀ := by
    refine ⟨hb, hb₀, ?_⟩
    intro i hi
    obtain ⟨k, _, hsk, hkt, hD, _, hz, hY⟩ := hfIndex hi
    change b * coveringRadius (data.D i) (data.z i) ≤ coveringRadius (data.Y i) (data.z i) ∧
      coveringRadius (data.Y i) (data.z i) ≤ b₀ * coveringRadius (data.D i) (data.z i)
    rw [hD, hz, hY]
    have hc := (hcmp k hsk hkt).2.2.2.2.2.2.2.2
    exact ⟨hc.1, (by simpa only [b₀, one_div, inv_mul_eq_div] using hc.2)⟩
  have hballs : data.HasCompactInnerBalls α := by
    refine ⟨hα, ?_⟩
    intro i hi
    have hmem := mem_connectedComponentIn (hmark.2 i hi).2.2.2
    have hY := (hfam.2.2 i hi).2
    exact secondContact_radiusBall hα hαL (fun X hX x hx => ((hWcmp X hX).2 x hx).1)
      hY hmem (radius_positive (thick_hyperbolic hW hY) hmem)
  have hcut' : data.HasCutoff (q.val : ℤ) := by
    refine ⟨by omega, ?_⟩
    intro i hi j hj hij
    obtain ⟨ki, hki, _, _, _, hV, _, _⟩ := hfIndex hi
    obtain ⟨kj, hkj, _, _, hD, _, _, _⟩ := hfIndex hj
    have hi0 := (secondContact_index hi).1
    have hj0 := (secondContact_index hj).1
    rw [hD, hV]
    exact hcut ki kj (by omega)
  have hgreen' : data.HasAmbientGreenBound crit.val (historyBandGreenHeight h cutoffs a l) := by
    intro i hi
    obtain ⟨k, _, hsk, hkt, _, _, hz, _⟩ := hfIndex hi
    change sphereGreenExtended (U a.val) crit.val (data.z i) ≤ _
    rw [hz]
    have hne : g.mark k ≠ crit.val := by
      intro he
      have ht : 1 ≤ k.val := by have : s.val < k.val := hsk; omega
      have hc : cutoffs crit ≤ (k.val : ℕ∞) :=
        hcritLate.trans (by exact_mod_cast (show a.val ≤ k.val by have : s.val < k.val := hsk; omega))
      have hsep : ε * (units crit).val ≤ sphericalDist (g.mark k) crit.val :=
        ((hgclear.2.2 k ht crit).2 hc).1
      have hz0 : sphericalDist crit.val crit.val = 0 :=
        (sphericalSpace_dist _ _).symm.trans (dist_self _)
      exact (not_le_of_gt (mul_pos hε (units crit).2))
        (hsep.trans_eq ((congrArg (fun x => sphericalDist x crit.val) he).trans hz0))
    exact (le_of_eq (sphereGreenExtended_of_ne hne)).trans
      (ENNReal.ofReal_le_ofReal (hgreen k hsk hkt).1)
  have hsum' : c₀ ≤ data.energySum crit.val := by
    change c₀ ≤ ∑ i ∈ data.indices, (data.v crit.val i) ^ 2
    rw [← secondContact_atBand g a q s t r, Finset.sum_map]
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro k hk
    have hm : min k.val (N - q.val) = k.val := min_eq_left (Nat.le_of_lt_succ k.isLt)
    change sphereGreen (historyBallPullback f (g.mark 0) r (Int.toNat (k.val : ℤ))
      (g.mark ⟨min (Int.toNat (k.val : ℤ)) (N - q.val), _⟩))
      (g.mark ⟨min (Int.toNat (k.val : ℤ)) (N - q.val), _⟩) crit.val ^ 2 =
        sphereGreen (D k) (g.mark k) crit.val ^ 2
    simp only [Int.toNat_natCast, hm, D]
  have hEn := hsum'.trans (henergy data b₀ (q.val : ℤ) crit.val _ hmark hfam hrat hbE
    hballs hcut' hcrit hγ hγ₁ hgreen')
  have hcount : c₀ / CE / historyBandGreenHeight h cutoffs a l - 1 ≤ (data.P α q.val : ℝ) := by
    rw [sub_le_iff_le_add, div_div, div_le_iff₀ (mul_pos hCE hγ)]
    convert hEn using 1
    ring
  refine ⟨r, hr, hrπ, hrU, hrReg, hγ, hcount, ?_⟩
  intro i hi j hj hij hijq hcontact
  obtain ⟨ki, hki, hski, hkit, hDi, hVi, hzi, hYi⟩ := hfIndex hi
  obtain ⟨kj, hkj, hskj, hkjt, hDj, hVj, hzj, hYj⟩ := hfIndex hj
  have hi0 := (secondContact_index hi).1
  have hj0 := (secondContact_index hj).1
  let u := q.val - (j - i).toNat
  have hu : 0 < u ∧ u < q.val := by dsimp [u]; omega
  let p : Fin (N + 1) := ⟨s.val + u, by have := t.isLt; have := q.isLt; dsimp [u]; omega⟩
  let v : Fin (N + 1) := ⟨u, hu.2.trans q.isLt⟩
  let orig : Fin (N + 1) := ⟨ki.val + q.val, by have := ki.isLt; have := q.isLt; omega⟩
  let ss : Fin (N + 1) := ⟨s.val, by have := s.isLt; omega⟩
  have hseg : orig.val - p.val = kj.val - s.val := by
    have hskj' : s.val < kj.val := hskj
    dsimp [orig, p, u]
    omega
  have hporig : p ≤ orig := by
    change s.val + u ≤ ki.val + q.val
    have : s.val < ki.val := hski
    omega
  have hssp : ss ≤ p := Nat.le_add_right ..
  have hpo : ratIterate f (orig.val - p.val) (h.mark orig) = h.mark p := by
    have he : orig.val - p.val + p.val = orig.val := Nat.sub_add_cancel hporig
    simpa only [show (⟨orig.val - p.val + p.val, by omega⟩ : Fin (N + 1)) = orig from Fin.ext he]
      using history_iterate_segment h p.val (orig.val - p.val)
        (he.trans_le (Nat.le_of_lt_succ orig.isLt))
  have hgki : g.mark ki = h.mark orig := congrFun hg ki
  obtain ⟨y, hyA, hyD⟩ := hcontact.1
  have hyDist : sphericalDist (h.mark orig) y =
      α * coveringRadius (Y ki) (g.mark ki) := by
    rw [← hgki]
    change y ∈ frontier (sphericalDisk (data.z i) (α * coveringRadius (data.Y i) (data.z i))) at hyA
    rw [hYi, hzi] at hyA
    exact ball_frontier_distance hyA
  have hYhyp := thick_hyperbolic hW (hcmp ki hski hkit).2.1
  have hYle : coveringRadius (Y ki) (g.mark ki) ≤ historyRadius h orig := by
    rw [hgki]
    exact coveringRadius_mono (M := .sphere) hYhyp (thick_hyperbolic hF (hUF (mem_range_self _)))
      (fun _ hy => (connectedComponentIn_subset _ _ hy).2) _
  have hradOrig : 0 < historyRadius h orig :=
    radius_positive (thick_hyperbolic hF (hUF (mem_range_self _))) (h.mem_level orig)
  have hradP : 0 < historyRadius h p :=
    radius_positive (thick_hyperbolic hF (hUF (mem_range_self _))) (h.mem_level p)
  obtain ⟨hwpos, _, _, I, hlocal, _, _, _⟩ := hlocal h hUF cutoffs units hclear
  obtain ⟨_, _, _, hFuniv, hFmap, hFbound, _, _⟩ := hlocal orig p hporig
  let G := ratIterate f (orig.val - p.val)
  have hGA : sphericalDist (h.mark orig) y ≤ α * historyRadius h orig :=
    hyDist.le.trans (mul_le_mul_of_nonneg_left hYle hα.le)
  have hGain := secondContact_gain hradOrig hκO.1 hFuniv.1 hFbound hpo
    (mul_lt_mul_of_pos_right hακ hradOrig) hGA
  have hRadiusGain : historyRadius h orig * sphereSphericalDeriv G (h.mark orig) ≤ historyRadius h p := by
    have hgMap : MapsTo G (U orig.val) (U p.val) := by
      intro z hz
      rw [h.system.2.1 orig.val] at hz
      rw [h.system.2.1 p.val]
      change (ratIterate f p.val ∘ G) z ∈ U 0
      have he : ratIterate f p.val ∘ G = ratIterate f orig.val := by
        change f.val^[p.val] ∘ f.val^[orig.val - p.val] = f.val^[orig.val]
        rw [← Function.iterate_add, Nat.add_sub_of_le hporig]
      rwa [he]
    have hcontract := coveringRadius_comp_le (M := .sphere) (N := .sphere)
      (thick_hyperbolic hF (hUF (mem_range_self orig.val)))
      (thick_hyperbolic hF (hUF (mem_range_self p.val)))
      (holomorphic_restrict (iterate_holomorphic f _) (hropen orig.val) (subset_univ _))
      hgMap _ (h.mem_level orig)
    change sphereSphericalDeriv G (h.mark orig) * historyRadius h orig ≤
      coveringRadius (U p.val) (G (h.mark orig)) at hcontract
    calc
      _ = sphereSphericalDeriv G (h.mark orig) * historyRadius h orig := mul_comm _ _
      _ ≤ coveringRadius (U p.val) (G (h.mark orig)) := hcontract
      _ = historyRadius h p := congrArg (coveringRadius (U p.val)) hpo
  have hnear : sphericalDist (G y) (h.mark p) ≤ MO * α * historyRadius h p := by
    rw [sphericalDist_comm (G y)]
    exact hGain.trans (by
      calc
        (MO * sphereSphericalDeriv G (h.mark orig)) * (α * historyRadius h orig) =
            (MO * α) * (historyRadius h orig * sphereSphericalDeriv G (h.mark orig)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRadiusGain (by positivity))
  rw [hDj] at hyD
  have hpush : G y ∈ D s := by
    change ratIterate f (orig.val - p.val) y ∈ D s
    rw [hseg]
    exact secondContact_push g r s kj hskj.le hyD
  have hcmpMarks := hcompare α ⟨hα, hα₀'⟩ h hUF ss p hssp (g.mark s) (g.mem_level s)
    (G y) (hDs hpush) hnear
  obtain ⟨hnearMarks, hupper, hlower⟩ := hcmpMarks
  obtain ⟨c, C, I', hgb⟩ := hgBounds
  have hszero : ratIterate f s.val (g.mark s) = g.mark 0 := by
    simpa using history_iterate_segment g 0 s.val (Nat.le_of_lt_succ s.isLt)
  obtain ⟨hρ, _, _, hguniv, _, hgbound, _, _⟩ := hgb s 0 (Fin.zero_le _)
  have hgbound' : HiLiftsSpec.HasDiskBounds (ratIterate f s.val) (g.mark s) (g.mark 0)
      (historyRadius g s) (historyWidth g s) κ c C M := by
    simpa [HistorySpec.historyWidth] using hgbound
  have hx : h.mark p ∈ sphericalDisk (g.mark s) (κ * historyRadius g s) :=
    hnearMarks.trans_lt (mul_lt_mul_of_pos_right hξκ hρ)
  have hcenter := spherical_center_mem (g.mark s) (mul_pos hκ.1 hρ)
  have hDist0 := secondContact_gain hρ hκ.1 (by simpa using hguniv.1) hgbound' hszero
    (mul_lt_mul_of_pos_right hξκ hρ) hnearMarks
  have hder : historyWidth g s / historyRadius g s =
      sphereSphericalDeriv (ratIterate f s.val) (g.mark s) := by
    simp [HistorySpec.historyWidth, hρ.ne', mul_div_cancel_left₀]
  have hmarkV : ratIterate f s.val (h.mark p) = h.mark v := by
    simpa [p, v, Nat.add_comm] using history_iterate_segment h v.val s.val
      (show s.val + v.val ≤ N from Nat.le_of_lt_succ p.isLt)
  have hg0 : g.mark 0 = h.mark q := by
    refine (congrFun hg 0).trans (congrArg h.mark ?_)
    apply Fin.ext
    simp
  have hfinalDist : sphericalDist (h.mark v) (h.mark q) ≤
      (2 * M * ξ) * T * historyInverseScale h q * historyWidth h a := by
    rw [hmarkV, hg0, sphericalDist_comm (h.mark q)] at hDist0
    refine hDist0.trans ?_
    calc
      _ = (2 * M * ξ) * historyWidth g s := by unfold HistorySpec.historyWidth; ring
      _ ≤ _ := by
        have hnonneg : 0 ≤ 2 * M * ξ := by positivity
        simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hWsU hnonneg)
  have hvpos := hwpos v
  have heq := shiftedEndpointDerivative h v p (show v ≤ p from Nat.le_add_left ..) hvpos
  have hEqFinal : historyInverseScale h v * historyWidth h p / historyRadius h p =
      sphereSphericalDeriv (ratIterate f s.val) (h.mark p) := by
    have heq' := congrArg (fun D : ℝ => D / historyRadius h p) heq.symm
    simpa [p, v, Nat.add_sub_cancel, hradP.ne', mul_div_cancel_left₀] using heq'
  have hmemP : h.mark p ∈ U s.val := h.system.1 hssp (h.mem_level p)
  refine ⟨hu.1, hu.2, hmemP, hnearMarks, hupper, hlower, hfinalDist, ?_, ?_, hEqFinal⟩
  · rw [hder]
    exact (div_le_iff₀ (hgbound'.1 _ hx _ hcenter).1).mp (hgbound'.1 _ hx _ hcenter).2
  · rw [hder]
    exact (div_le_iff₀ (hgbound'.1 _ hcenter _ hx).1).mp (hgbound'.1 _ hcenter _ hx).2

theorem historyBandSecondContacts : historyBandSecondContacts_type :=
  secondContact_fromSmooth secondContact_smoothPullback historyBandSecondLoss

end YeChenII
