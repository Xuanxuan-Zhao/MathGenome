import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiWidthLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrGrowth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section
namespace YeChenII
open HiWidthLimitSpec HiSourceCompactSpec
open HistorySpec HiLevelSequenceSpec LimitSpec RatdefsSpec KerneldefsSpec
open DiskSpec CoverdefsSpec GermSpec CompactConvergenceSpec

local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphereSphericalDeriv" => DiskSpec.sphereSphericalDeriv
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "disk" => DiskSpec.disk
local notation "A" => DiskSpec.A
local notation "sphereFinite" => DiskSpec.sphereFinite
local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "chartInverse" => LimitSpec.chartInverse

set_option linter.style.haveILetI false

open private FinalWidth.backward from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrGrowth
open private level_mem_family sourceRadius_pos sourceKernel_geometry
  final_chart_right_inv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private physical_near_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private physicalHolomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private physicalChart_injective sphericalDist_nonneg dist_zero_infty dist_zero_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private physical_center physical_derivative boundary_pos boundary_le_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private pointwise_of_compact_convergence from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private thicknessData distance_bound_from_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private distance_off_component from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

namespace FinalWidthLimit

private theorem final_mark {d : ℕ} {f : Rat d} (h : LevelHistory f) :
    h.mark (Fin.last h.length) = h.source := by
  simp [HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate]

private theorem width_eq {d : ℕ} {f : Rat d} (h : LevelHistory f) :
    h.width (Fin.last h.length) =
      sourceRadius h * sphereSphericalDeriv (ratIterate f h.length) h.source := by
  change coveringRadius (h.level h.length) (h.mark (Fin.last h.length)) *
    sphereSphericalDeriv (ratIterate f h.length) (h.mark (Fin.last h.length)) = _
  rw [final_mark]
  rfl

private theorem width_bounds {d : ℕ} {f : Rat d} (hd : 2 ≤ d) {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (m : ℕ → HistoryCutoffs f) (s : ℕ → HistoryUnits f)
    (hclear : ∀ᶠ n in freeFilter u,
      HasHistoryClearance (FinalWidth.backward data hd n) η ε (m n) (s n)) :
    ∀ᶠ n in freeFilter u, ∀ i : Fin ((data.history n).length+1),
      0 < (data.history n).width i ∧ (data.history n).width i ≤ (data.history n).radius 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hloc⟩ :=
    historyLocalEstimates f _ data.uniform_thickness η ε hη hε
  filter_upwards [hclear] with n hn
  have hlevels : range (data.history n).level ⊆
      range (fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (data.history p.1).seed p.2) := by
    rintro _ ⟨i, rfl⟩
    exact level_mem_family data n i
  have h := hloc (FinalWidth.backward data hd n) hlevels (m n) (s n) hn
  refine fun i => ⟨h.1 i, ?_⟩
  induction i using Fin.induction with
  | zero => exact (historyWidth_zero (FinalWidth.backward data hd n)).le
  | succ i ih => exact ((div_le_one (h.1 i.castSucc)).mp (h.2.2.1 i).2).trans ih

private theorem in_width_chart {u : FreeUltrafilter} {r : ℕ → ℝ} {x : ℕ → S}
    {c : ℕ → SphereCoordinate} {p : ℕ → UnitPhase} (V : ℕ → Set S) (F : ℕ → S → S)
    {C : ℝ} (hC : 0 < C) (hr0 : Tendsto r (freeFilter u) (𝓝 0))
    (hr : ∀ᶠ n in freeFilter u, 0 < r n)
    (hc : ∀ᶠ n in freeFilter u, x n ∈ (sphereCoordinate (c n)).source)
    (h : ∀ᶠ n in freeFilter u, ∀ z ∈ V n, sphericalDist (x n) (F n z) ≤ C * r n) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in freeFilter u, ∀ z ∈ V n,
      F n z ∈ A (c n) (p n) (x n) (r n) '' disk 0 H := by
  let H := 2 * (C + 1)
  have hH : 0 < H := by dsimp [H]; positivity
  have hrH := hr0.mul_const H
  rw [zero_mul] at hrH
  refine ⟨H, hH, ?_⟩
  filter_upwards [hr, hc, h, hrH.eventually_lt_const zero_lt_one] with n hn hcn hb hsmall
  intro z hz
  have hd : sphericalDist (x n) (F n z) < r n * H / 2 := by
    calc
      _ ≤ C * r n := hb z hz
      _ < _ := by dsimp [H]; nlinarith
  obtain ⟨w, hw, hwH⟩ := physical_near_center (u := p n) hcn hn hH hsmall.le hd
  exact ⟨w, by simpa [DiskSpec.disk, dist_zero_right] using hwH, hw⟩

private theorem hyperbolic_displacement {𝒰 : Set (Set S)} (ht : IsUniformlyThick 𝒰)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ z : S,
      hyperbolicDistance U x z ≤ ENNReal.ofReal D →
      sphericalDist x z ≤ C * coveringRadius U x := by
  obtain ⟨l, hl, geom⟩ := thicknessData ht
  obtain ⟨_, b, _, hb, hbounds⟩ := ht.2
  let a := Real.exp (D/l) - 1
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg hD hl.le))
  refine ⟨b * a + 1, by positivity, ?_⟩
  intro U hU x hx z hz
  obtain ⟨hH, hne, hlow⟩ := geom U hU
  have hz' : z ∈ connectedComponentIn U x := by
    by_contra hz'
    rw [show hyperbolicDistance U x z = ⊤ from
      distance_off_component (M := .sphere) U x z hz'] at hz
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hz)
  have hδ := boundary_pos hH.1 hne hx
  have hR := ((hbounds U hU).2 x hx).2
  have hRp := pos_of_mul_pos_right (hδ.trans_le hR) hb.le
  have hlog := ENNReal.ofReal_le_ofReal_iff hD |>.mp
    ((distance_bound_from_center hl hH hne hlow hx hz').trans hz)
  have hpos : 0 < 1 + sphericalDist x z / boundaryDistance U x := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sphericalDist_nonneg x z) hδ.le)
  have hxz := (Real.log_le_iff_le_exp hpos).mp ((le_div_iff₀ hl).mpr (by
    simpa [mul_comm] using hlog))
  have hd : sphericalDist x z ≤ a * boundaryDistance U x :=
    (div_le_iff₀ hδ).mp (by dsimp [a]; linarith)
  calc
    _ ≤ a * (b * coveringRadius U x) := hd.trans (mul_le_mul_of_nonneg_left hR ha)
    _ = (b * a) * coveringRadius U x := by ring
    _ ≤ _ := by rw [add_mul, one_mul]; exact le_add_of_nonneg_right hRp.le

/-- Thickness keeps the rescaled complements uniformly away from the origin. -/
private theorem empty_kernel_zero {u : FreeUltrafilter}
    {U : ℕ → Set S} {x : ℕ → S} {r : ℕ → ℝ}
    {c : ℕ → SphereCoordinate} {p : ℕ → UnitPhase} {E : Set S}
    (ht : IsUniformlyThick (range U))
    (hx : ∀ n, x n ∈ U n ∧ x n ∈ (sphereCoordinate (c n)).source)
    (hr : ∀ n, 0 < r n) (hR : ∀ n, r n = coveringRadius (U n) (x n))
    (he : TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement (c n) (p n) (x n) (r n) (U n)) E) :
    sphereFinite 0 ∉ E := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨l, _, hl, _, hU⟩ := ht.2
  intro hzero
  obtain ⟨n, hn⟩ := (he (Real.arctan l) (Real.arctan_pos.mpr hl)).exists
  obtain ⟨a, ha, hd⟩ := hn.2 _ hzero
  induction a using OnePoint.rec with
  | infty =>
    change sphericalDist (sphereFinite 0) DiskSpec.sphereInfty < Real.arctan l at hd
    rw [dist_zero_infty] at hd
    exact (Real.arctan_lt_pi_div_two l).not_gt hd
  | coe z =>
    change sphericalDist (sphereFinite 0) (sphereFinite z) < Real.arctan l at hd
    rw [dist_zero_finite] at hd
    have hzl : ‖z‖ < l := Real.arctan_lt_arctan_iff.mp hd
    change A (c n) (p n) (x n) (r n) z ∈ (U n)ᶜ at ha
    have hdist := boundary_le_dist (x := x n) ha
    rw [physicalChart_dist (c n) (p n) (x n) (hx n).2 (r n) (hr n)] at hdist
    have hb := ((hU _ (mem_range_self n)).2 _ (hx n).1).1
    rw [← hR n] at hb
    have hle := hb.trans (hdist.trans (Real.arctan_le_self (mul_nonneg (hr n).le (norm_nonneg z))))
    exact (mul_lt_mul_of_pos_left hzl (hr n)).not_ge (by simpa [mul_comm] using hle)

private theorem holomorphic_id_on {B : Set ℂ} (hB : IsOpen B) :
    HolomorphicOn B id :=
  ⟨hB, fun _ _ => differentiableAt_id⟩

end FinalWidthLimit

open FinalWidthLimit in
theorem emptyHistoryWidthLimit : emptyHistoryWidthLimit_type := by
  intro d f u U x c p E ht hx r hr0 hE he P B
  have hr (n : ℕ) : 0 < r n := by
    obtain ⟨l, hl, hgeom⟩ := thicknessData ht
    obtain ⟨H, hne, _⟩ := hgeom (U n) (mem_range_self n)
    obtain ⟨_, b, _, hb, hbds⟩ := ht.2
    exact pos_of_mul_pos_right
      ((boundary_pos H.1 hne (hx n).1).trans_le ((hbds _ (mem_range_self n)).2 _ (hx n).1).2) hb.le
  have hzero := empty_kernel_zero ht (fun n => ⟨(hx n).1, (hx n).2.2⟩)
    hr (fun _ => rfl) he
  have hB : IsOpen B := (isDomain_pointedKernel E hE hzero).2.1
  have h0 : (0 : ℂ) ∈ B := mem_connectedComponentIn hzero
  obtain ⟨a, ha, haB⟩ := Metric.isOpen_iff.mp hB 0 h0
  have hU (n : ℕ) : IsOpen (U n) :=
    ((thicknessData ht).choose_spec.2 _ (mem_range_self n)).1.1
  have hP (n : ℕ) := physicalHolomorphic (c n) (p n) (x n) (hr n)
  have hdomain (n : ℕ) :
      P n ⁻¹' U n ∩ (ratIterate f 0 ∘ P n) ⁻¹' range (P n) = P n ⁻¹' U n := by
    exact inter_eq_left.mpr fun z _ => ⟨z, rfl⟩
  have hfun (n : ℕ) : chartInverse univ (P n) ∘ ratIterate f 0 ∘ P n = id := by
    funext z
    exact (physicalChart_injective (c n) (p n) (x n) (r n) (hr n)).injOn.leftInvOn_invFunOn
      (mem_univ z)
  refine ⟨?_, ⟨hB, Eventually.of_forall ?_, ?_, ?_⟩, h0,
    a, ha, haB, holomorphic_id_on Metric.isOpen_ball, fun _ _ _ _ h => h⟩
  · intro D hD
    obtain ⟨C, hC, hbound⟩ := hyperbolic_displacement ht D hD
    exact in_width_chart (p := p)
      (fun n => {z | hyperbolicDistance (U n) (x n) z ≤ ENNReal.ofReal D})
      (fun _ => ratIterate f 0) hC hr0 (Eventually.of_forall hr)
      (Eventually.of_forall fun n => (hx n).2.2)
      (Eventually.of_forall fun n z hz => hbound _ (mem_range_self n) _ (hx n).1 z hz)
  · intro n
    change Holomorphic (M := .plane) (N := .plane)
      (P n ⁻¹' U n ∩ (ratIterate f 0 ∘ P n) ⁻¹' range (P n))
      (chartInverse univ (P n) ∘ ratIterate f 0 ∘ P n)
    rw [hdomain, hfun]
    exact holomorphic_id_on ((hU n).preimage (continuous_iff_continuousAt.mpr
      fun z => ((Germs.holomorphic_iff _ _).mp (hP n)).2 z (mem_univ z) |>.1))
  · intro K hK hKB
    filter_upwards [eventuallyContainsCompacts_pointedKernel hE hzero he K hK hKB] with n hn
    rw [hdomain, show P n ⁻¹' U n = _ from scaledDomain_eq_planeComplement _ _ _ _ _]
    exact hn
  · intro K _ _ δ hδ
    refine Eventually.of_forall fun n z _ => ?_
    change dist ((chartInverse univ (P n) ∘ ratIterate f 0 ∘ P n) z) z < δ
    rw [congrFun (hfun n) z, id_eq, dist_self]
    exact hδ

namespace FinalWidthLimit

private theorem finite_source (z : ℂ) :
    sphereFinite z ∈ (sphereCoordinate .finite).source :=
  OnePoint.coe_ne_infty z

private theorem finite_holomorphic {U : Set ℂ} {g : ℂ → ℂ} (hg : HolomorphicOn U g) :
    PlaneSphereHolomorphicOn U (sphereFinite ∘ g) := by
  refine ⟨hg.1, fun z hz => ?_⟩
  have ha := ((Germs.holomorphic_iff (M := .plane) (N := .plane) U g).mp hg).2 z hz
  have hgerm := ha.2 () () trivial trivial
  change D12Complex.HolomorphicGermAt g z at hgerm
  apply (D12Complex.planeSphereHolomorphicAt_iff_chart _ z .finite (finite_source (g z))).mpr
  refine ⟨D12Complex.continuous_sphereFinite.continuousAt.comp ha.1, ?_⟩
  simpa [D12Complex.sphereCoordinate, D12Complex.finiteChart, Function.comp_def] using
    hgerm

private theorem finite_normal {V : Set ℂ} {G : Set (ℂ → ℂ)}
    (hV : IsOpen V) (hh : ∀ g ∈ G, HolomorphicOn V g)
    (hb : Specs.D12Complex.Ch11.HolomorphicCompactness.LocallyBounded_value V G) :
    NormalSpec.NormalOn V ((fun g => sphereFinite ∘ g) '' G) := by
  classical
  refine ⟨hV, fun F hF => ?_⟩
  choose g hg he using hF
  obtain ⟨σ, a, hσ, ha, hl⟩ :=
    (D12Complex.Ch11.Montel.locallyBounded_iff_finiteNormal V G hV hh).mp hb g hg
  refine ⟨σ, sphereFinite ∘ a, hσ,
    D12Complex.continuous_sphereFinite.comp_continuousOn (fun z hz => (ha.2 z hz).continuousAt.continuousWithinAt),
    fun _ _ hKV => Eventually.of_forall fun _ => hKV, ?_⟩
  intro K hK hKV ε hε
  have hπ : 0 < (2 / Real.pi : ℝ) := div_pos (by norm_num) Real.pi_pos
  have hL := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hl K hKV hK
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hL) _ (mul_pos hπ hε)] with n hn z hz
  change sphericalDist (F (σ n) z) (sphereFinite (a z)) < ε
  rw [← he (σ n)]
  have hA := (sphericalChordalBounds (sphereFinite (g (σ n) z)) (sphereFinite (a z))).2.1
  have hB : D12Complex.Chordal.chordal (sphereFinite (g (σ n) z)) (sphereFinite (a z)) ≤
      dist (g (σ n) z) (a z) := by
    rw [D12Complex.Chordal.chordal_finite, dist_eq_norm]
    apply div_le_self (norm_nonneg _)
    have hroot (w : ℂ) : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖w‖]
    exact one_le_mul_of_one_le_of_one_le (hroot _) (hroot _)
  rw [dist_comm] at hB
  exact lt_of_mul_lt_mul_left (hA.trans_lt (hB.trans_lt (hn z hz))) hπ.le

private theorem finite_coordinate_domain (U : Set ℂ) (g : ℂ → S)
    (h : ∀ z ∈ U, g z ∈ (sphereCoordinate .finite).source) :
    coordinateDomain (M := .plane) (N := .sphere) () .finite U g = U := by
  ext z
  change (True ∧ z ∈ U ∧ g z ∈ (sphereCoordinate .finite).source) ↔ z ∈ U
  exact ⟨fun hz => hz.2.1, fun hz => ⟨trivial, hz, h z hz⟩⟩

/-- Apply normality on relatively compact open subsets. The compact bounds
keep the resulting sphere-valued ultralimit in the finite chart. -/
private theorem finite_ultralimit {u : FreeUltrafilter} {D : ℕ → Set ℂ}
    {G : ℕ → ℂ → ℂ} {B : Set ℂ} (hB : IsOpen B)
    (hh : ∀ᶠ n in freeFilter u, HolomorphicOn (D n) (G n))
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ B → ∃ H : ℝ, 0 < H ∧
      ∀ᶠ n in freeFilter u, K ⊆ D n ∧ MapsTo (G n) K (disk 0 H)) :
    ∃ T : ℂ → ℂ,
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D G B T := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  let F := fun n => sphereFinite ∘ G n
  have hD : EventuallyContainsCompacts (freeFilter u) D B := by
    intro K hK hKB
    obtain ⟨H, _, he⟩ := hb K hK hKB
    exact he.mono fun _ hn => hn.1
  obtain ⟨S₀, _, hl, _⟩ :=
    normalOn_varyingDomains_ultralimit (M := .plane) (F := F) (domains := D) u hB
      (hh.mono fun _ hn => finite_holomorphic hn) hD (by
        intro V hV hcl hsub
        obtain ⟨H, hp, he⟩ := hb (closure V) hcl hsub
        let family := {g : ℂ → ℂ | HolomorphicOn V g ∧ MapsTo g V (disk 0 H)}
        have hf : ∀ g ∈ family, HolomorphicOn V g := fun _ hg => hg.1
        refine ⟨(fun g => sphereFinite ∘ g) '' family, finite_normal hV hf ?_, ?_, ?_⟩
        · intro K _ hKV
          exact ⟨H, hp.le, fun g hg z hz => (show ‖g z‖ < H by
            simpa [DiskSpec.disk, dist_zero_right] using hg.2 (hKV hz)).le⟩
        · rintro _ ⟨g, hg, rfl⟩
          exact finite_holomorphic hg.1
        · filter_upwards [he, hh] with n hn hol
          exact ⟨G n, ⟨holomorphic_restrict (M := .plane) (N := .plane) hol hV
            (subset_closure.trans hn.1), hn.2.mono_left subset_closure⟩, rfl⟩)
  have hfinite (z : ℂ) (hz : z ∈ B) : S₀ z ∈ (sphereCoordinate .finite).source := by
    obtain ⟨H, _, he⟩ := hb {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    let K := sphereFinite '' Metric.closedBall (0 : ℂ) H
    have hK : IsClosed K :=
      ((isCompact_closedBall _ _).image D12Complex.continuous_sphereFinite).isClosed
    have hzK : S₀ z ∈ K := hK.mem_of_tendsto (pointwise_of_compact_convergence hl.2.2 hz)
      (he.mono fun n hn => ⟨G n z, Metric.ball_subset_closedBall (hn.2 (mem_singleton z)), rfl⟩)
    obtain ⟨w, _, hw⟩ := hzK
    rw [← hw]
    exact finite_source w
  have hcoord := coordinateDerivativeConvergence hl () .finite 0
  simp only [iteratedDeriv_zero, finite_coordinate_domain _ _ hfinite] at hcoord
  have hde (n : ℕ) : coordinateDomain (M := .plane) (N := .sphere) () .finite (D n) (F n) = D n :=
    finite_coordinate_domain _ _ fun z _ => finite_source (G n z)
  simp only [hde, F] at hcoord
  exact ⟨coordinateMap (M := .plane) (N := .sphere) () .finite S₀, hB, hh, hcoord⟩

private theorem normalized_limit {u : FreeUltrafilter} {D : ℕ → Set ℂ}
    {G : ℕ → ℂ → ℂ} {B : Set ℂ} {T : ℂ → ℂ} (h0 : (0 : ℂ) ∈ B)
    (h : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D G B T)
    (hn : ∀ᶠ n in freeFilter u, G n 0 = 0 ∧ ‖deriv (G n) 0‖ = 1) :
    HolomorphicOn B T ∧ T 0 = 0 ∧ ‖deriv T 0‖ = 1 ∧
      ∃ a : ℝ, 0 < a ∧ disk 0 a ⊆ B ∧ UnivalentOn (disk 0 a) T := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  have hh : HolomorphicOn B T := holomorphicLimit h
  have pointwise {H : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {V : ℕ → Set ℂ}
      (hH : TendstoLocallyUniformlyOn (freeFilter u) dist V H B F) :
      Tendsto (fun n => H n 0) (freeFilter u) (𝓝 (F 0)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hH.2 {0} isCompact_singleton (singleton_subset_iff.mpr h0) ε hε).mono
      fun n hn => hn 0 (mem_singleton 0)
  have hval := pointwise h.2.2
  have hT0 : T 0 = 0 := tendsto_nhds_unique hval
    (tendsto_const_nhds.congr' (hn.mono fun _ h => h.1.symm))
  have hcd := coordinateDerivativeConvergence h () () 1
  have hcD (U : Set ℂ) (f : ℂ → ℂ) :
      coordinateDomain (M := .plane) (N := .plane) () () U f = U := by
    ext z
    change (True ∧ z ∈ U ∧ True) ↔ z ∈ U
    simp
  have hcM (f : ℂ → ℂ) : coordinateMap (M := .plane) (N := .plane) () () f = f := rfl
  simp only [hcD, hcM, iteratedDeriv_one] at hcd
  have hd := (continuous_norm.tendsto _).comp (pointwise hcd)
  have hnorm : ‖deriv T 0‖ = 1 := tendsto_nhds_unique hd
    (tendsto_const_nhds.congr' (hn.mono fun _ h => h.2.symm))
  obtain ⟨V, W, g, hV0, _, hVB, hpair, _⟩ :=
    D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse B T 0 hh h0
      (fun hd => by simp [hd] at hnorm)
  obtain ⟨a, ha, haV⟩ := Metric.isOpen_iff.mp hpair.1.1 0 hV0
  have haB := haV.trans hVB
  exact ⟨hh, hT0, hnorm, a, ha, haB,
    holomorphic_restrict (M := .plane) (N := .plane) hh Metric.isOpen_ball haB,
    fun z hz w hw he => by
      have hz' := hpair.2.2.2.2.1 (haV hz)
      have hw' := hpair.2.2.2.2.1 (haV hw)
      exact hz'.symm.trans ((congrArg g he).trans hw')⟩

end FinalWidthLimit


open FinalWidthLimit in
theorem levelHistoryWidthLimit : levelHistoryWidthLimit_type := by
  intro d f hd u data cS cT pS pT E m s η ε hker hcT hη hε hclear P Q B
  have hclear' : ∀ᶠ n in freeFilter u,
      HasHistoryClearance (FinalWidth.backward data hd n) η ε (m n) (s n) :=
    hclear.mono fun n hn => ⟨hη, hε, hn⟩
  have hw := width_bounds hd data hη hε m s hclear'
  let r := fun n => (data.history n).width (Fin.last (data.history n).length)
  have hr : ∀ᶠ n in freeFilter u, 0 < r n := hw.mono fun _ hn => (hn _).1
  have hr0 : Tendsto r (freeFilter u) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hw, levelHistoryRadiiVanish data δ hδ] with n hn hsmall
    rw [Real.dist_eq, sub_zero, abs_of_pos (hn _).1]
    exact (hn _).2.trans_lt (hsmall 0)
  let F := fun n => ratIterate f (data.history n).length
  let D := fun n => finalCoordinateDomain (data.history n) (P n) (Q n)
  let G := fun n => finalCoordinateMap (data.history n) (P n) (Q n)
  have hnear (L : ℝ) (hL : 0 ≤ L) : ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in freeFilter u,
      ∀ z : S, hyperbolicDistance (sourceLevel (data.history n)) (data.history n).source z ≤
        ENNReal.ofReal L → F n z ∈ Q n '' disk 0 H := by
    obtain ⟨C, hC, hg⟩ := trGrowth f hd data η ε L hη hε hL
    apply in_width_chart (p := pT)
      (fun n => {z | hyperbolicDistance (sourceLevel (data.history n))
        (data.history n).source z ≤ ENNReal.ofReal L}) F hC hr0 hr hcT
    filter_upwards [hclear] with n hn z hz
    letI := sphericalSpace
    have heq : sphericalDist ((data.history n).mark 0) (F n z) =
        sphericalDist (F n z) ((data.history n).mark 0) :=
      (sphericalSpace_dist _ _).symm.trans ((dist_comm _ _).trans (sphericalSpace_dist _ _))
    rw [heq]
    exact (hg n (m n) (s n) hn z hz).2
  have hbounded (K : Set ℂ) (hK : IsCompact K) (hKB : K ⊆ B) :
      ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in freeFilter u, K ⊆ D n ∧ MapsTo (G n) K (disk 0 H) := by
    obtain ⟨L, _, hL, _, he⟩ := (levelHistorySourceCompact data cS pS E hker).2 K hK hKB
    obtain ⟨H, hH, hfor⟩ := hnear L hL.le
    refine ⟨H, hH, ?_⟩
    filter_upwards [he, hfor, hr] with n hn hfor hrn
    have hpoint (z : ℂ) (hz : z ∈ K) := hfor (P n z) (hn.1 z hz).2
    refine ⟨fun z hz => ⟨(hn.1 z hz).1, ?_⟩, ?_⟩
    · obtain ⟨a, _, ha⟩ := hpoint z hz
      exact ⟨a, ha⟩
    · intro z hz
      obtain ⟨a, ha, heq⟩ := hpoint z hz
      change Function.invFunOn (Q n) univ (F n (P n z)) ∈ _
      have hi : Injective (Q n) := physicalChart_injective (cT n) (pT n) _ _ hrn
      rw [← heq, hi.injOn.leftInvOn_invFunOn (mem_univ a)]
      exact ha
  have hB : IsOpen B := (sourceKernel_geometry hker).2.1.2.1
  have h0 : (0 : ℂ) ∈ B := mem_connectedComponentIn (sourceKernel_geometry hker).1
  have h0D : ∀ᶠ n in freeFilter u, (0 : ℂ) ∈ D n := by
    obtain ⟨H, _, he⟩ := hbounded {0} isCompact_singleton (singleton_subset_iff.mpr h0)
    exact he.mono fun _ hn => hn.1 (mem_singleton 0)
  have hnormhol : ∀ᶠ n in freeFilter u, HolomorphicOn (D n) (G n) ∧
      G n 0 = 0 ∧ ‖deriv (G n) 0‖ = 1 := by
    filter_upwards [hr, hcT, h0D] with n hrn hcn hzero
    let h := data.history n
    have hPn : Holomorphic (M := .plane) (N := .sphere) univ (P n) :=
      physicalHolomorphic (cS n) (pS n) h.source (sourceRadius_pos data n)
    have hQn : Holomorphic (M := .plane) (N := .sphere) univ (Q n) :=
      physicalHolomorphic (cT n) (pT n) (h.mark 0) hrn
    have hPS : P n 0 = h.source := physical_center (cS n) (pS n) h.source (hker.1 n) _
    have hQT : Q n 0 = h.mark 0 := physical_center (cT n) (pT n) (h.mark 0) hcn _
    have hFP : Holomorphic (M := .plane) (N := .sphere) univ (F n ∘ P n) :=
      Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hPn
        (iterate_holomorphic f h.length) (mapsTo_univ _ _)
    have hInv : Holomorphic (M := .sphere) (N := .plane) (range (Q n))
        (chartInverse univ (Q n)) := by
      rw [← image_univ]
      exact inverse_holomorphic hQn (physicalChart_injective (cT n) (pT n) _ _ hrn).injOn
    have hU : IsOpen (sourceLevel h) :=
      ((thicknessData data.uniform_thickness).choose_spec.2 _
        (level_mem_family data n h.length)).1.1
    have hcP : Continuous (P n) := continuous_iff_continuousAt.mpr fun z =>
      ((Germs.holomorphic_iff _ _).mp hPn).2 z (mem_univ z) |>.1
    have hcFP : Continuous (F n ∘ P n) := continuous_iff_continuousAt.mpr fun z =>
      ((Germs.holomorphic_iff _ _).mp hFP).2 z (mem_univ z) |>.1
    have hDopen : IsOpen (D n) := (hU.preimage hcP).inter
      (((Germs.holomorphic_iff _ _).mp hInv).1.preimage hcFP)
    have hGh : Holomorphic (M := .plane) (N := .plane) (D n) (G n) :=
      Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
        (holomorphic_restrict hFP hDopen (subset_univ _)) hInv (fun z hz => hz.2)
    have heq : EqOn (Q n ∘ G n) (F n ∘ P n) (D n) :=
      fun z hz => final_chart_right_inv h hz
    have hGy : G n 0 = 0 := by
      have hi : Injective (Q n) := physicalChart_injective (cT n) (pT n) _ _ hrn
      apply hi
      have he := heq hzero
      change Q n (G n 0) = F n (P n 0) at he
      rw [hPS] at he
      exact he.trans hQT.symm
    refine ⟨hGh, hGy, ?_⟩
    have hprod := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
      hGh hQn (mapsTo_univ _ _) hzero
    have hbase := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
      hPn (iterate_holomorphic f h.length) (mapsTo_univ _ _) (mem_univ 0)
    have hderEq : derivativeNorm (M := .plane) (N := .sphere) (Q n ∘ G n) 0 =
        derivativeNorm (M := .plane) (N := .sphere) (F n ∘ P n) 0 := by
      have hQG := Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
        hGh hQn (mapsTo_univ _ _)
      refine tendsto_nhds_unique (Germs.derivative_norm_distance_limit hQG hzero) ?_
      apply (Germs.derivative_norm_distance_limit hFP (mem_univ 0)).congr'
      filter_upwards [nhdsWithin_le_nhds (hDopen.mem_nhds hzero)] with z hz
      rw [heq hz, heq hzero]
    have hQder : derivativeNorm (M := .plane) (N := .sphere) (Q n) 0 = r n := by
      change derivativeNorm (M := .plane) (N := .sphere) (A (cT n) (pT n) (h.mark 0) (r n)) 0 = _
      have hh := physical_derivative (cT n) (pT n) (h.mark 0) hcn (r n) hrn 0
      simpa using hh
    have hPder : derivativeNorm (M := .plane) (N := .sphere) (P n) 0 = sourceRadius h := by
      change derivativeNorm (M := .plane) (N := .sphere) (A (cS n) (pS n) h.source (sourceRadius h)) 0 = _
      have hh := physical_derivative (cS n) (pS n) h.source (hker.1 n) (sourceRadius h)
        (sourceRadius_pos data n) 0
      simpa using hh
    rw [hGy, hQder] at hprod
    rw [hPS, hPder] at hbase
    -- Both compositions have spherical derivative equal to the physical width.
    have hmul : r n * ‖deriv (G n) 0‖ = r n := by
      calc
        _ = derivativeNorm (M := .plane) (N := .sphere) (Q n ∘ G n) 0 := hprod.symm
        _ = derivativeNorm (M := .plane) (N := .sphere) (F n ∘ P n) 0 := hderEq
        _ = sphereSphericalDeriv (F n) h.source * sourceRadius h := hbase
        _ = r n := (mul_comm _ _).trans (width_eq h).symm
    exact mul_left_cancel₀ hrn.ne' (hmul.trans (mul_one _).symm)
  obtain ⟨T, hT⟩ := finite_ultralimit hB (hnormhol.mono fun _ hn => hn.1) hbounded
  exact ⟨hr, hnear, hbounded, T, hT, normalized_limit h0 hT (hnormhol.mono fun _ hn => hn.2)⟩

end YeChenII
