import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Uniformization
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SurfaceEmbedding
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicLittlePicard
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Topology

namespace YeChenExp.Uniformization

open Specs.YeChenExp.Uniformization
open Specs.YeChenExp.PathSurface (Surface charts basepoint projection)
open Specs.YeChenExp.OpenLoop (HasThreeOmissions)
open D12Complex (BiholomorphicPair PlaneSphereHolomorphicOn SphereCoordinate
  sphereFinite sphereInfty)

open private holomorphic_comp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
open private pair_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private holomorphicCover_of_inverse finiteCoordinateCover from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OpenLoop

private theorem planeSphere_holomorphic {f : ℂ → Sphere}
    (hf : HolomorphicInChartsOn planeCharts sphereCharts univ f) :
    PlaneSphereHolomorphicOn univ f := by
  refine ⟨isOpen_univ, fun z hz => ⟨(continuousOn_univ.mp hf.2.1).continuousAt, ?_⟩⟩
  obtain ⟨c, hc, d, hd, _, hfd, W, hzW, _, _, _, hW⟩ := hf.2.2 z hz
  obtain rfl : c = PartialEquiv.refl ℂ := hc
  have hd' : d = finiteChart ∨ d = infinityChart := by
    simpa [sphereCharts, Specs.YeChenExp.Geometry.sphereCharts] using hd
  rcases hd' with rfl | rfl
  · exact ⟨SphereCoordinate.finite, hfd, W, hzW, hW⟩
  · exact ⟨SphereCoordinate.reciprocal, hfd, W, hzW, hW⟩

private theorem proper_surface_image {U : Set Sphere} {u : U}
    (hU : IsOpen U) (hc : IsConnected U) (ho : HasThreeOmissions U)
    {F : Surface u → ℂ} {G : ℂ → Surface u}
    (hGF : LeftInvOn G F univ)
    (hG : HolomorphicInChartsOn planeCharts (charts u) (range F) G) :
    range F ≠ univ := by
  intro he
  let P : Surface u → Sphere := Subtype.val ∘ projection
  have hP : IsHolomorphicCover (charts u) sphereCharts univ U P :=
    PathSurface.holomorphic_projection hU hc u
  have hPG : PlaneSphereHolomorphicOn univ (P ∘ G) :=
    planeSphere_holomorphic (he ▸ holomorphic_comp Cover.plane_atlas
      (PathSurface.surface_atlas hU u) Cover.sphere_atlas hG hP.2.1 (mapsTo_univ _ _))
  obtain ⟨a, b, c, ha, hb, hco, hab, hac, hbc⟩ := ho
  obtain ⟨q, hq⟩ := D12Complex.MeromorphicLittlePicard.sphere_little_picard (P ∘ G) a b c
    hPG hab hac hbc (fun z hz => ha (hz ▸ (projection (G z)).property))
    (fun z hz => hb (hz ▸ (projection (G z)).property))
    (fun z hz => hco (hz ▸ (projection (G z)).property))
  obtain ⟨hm, hs, _⟩ := hP.2.2.1
  have hconst : U ⊆ {q} := by
    intro y hy
    obtain ⟨⟨s, _⟩, hs'⟩ := hs ⟨y, hy⟩
    have hgs : G (F s) = s := hGF (mem_univ s)
    exact (congrArg Subtype.val hs').symm.trans (by simpa [hgs] using hq (F s))
  have hqu : q ∈ U := hq 0 ▸ (projection (G 0)).property
  have hs' : U = {q} := Subset.antisymm hconst (singleton_subset_iff.mpr hqu)
  have hopen : IsOpen ({q} : Set Sphere) := hs' ▸ hU
  exact not_isOpen_singleton (show OnePoint ℂ from q) hopen

theorem sphere_disk_cover : sphere_disk_cover_type := by
  intro U hU hc ho x hx
  let u : U := ⟨x, hx⟩
  obtain ⟨T, hTs, hTsep⟩ := CoverTower.coverTower U hU hc ho u
  have hAtlas := PathSurface.surface_atlas hU u
  obtain ⟨c, hc', hcx⟩ := hAtlas.1 (basepoint u)
  obtain ⟨_, _, _, _, _, _, F, G, _, _, _, _, hEmb, hSC, hF, hGm, hGF, hFG, hG, hF0, _⟩ :=
    SurfaceEmbedding.surfaceEmbedding T c hc' hcx hTs hTsep
  have h0 : (0 : ℂ) ∈ range F := ⟨basepoint u, hF0⟩
  have hproper := proper_surface_image hU hc ho hGF hG
  have hR := YeChenExp.normalized_riemann_pair
    (YeChenExp.isRiemannComponent_of_domain hEmb.isOpen_range hSC hproper h0)
  let ψ := (normalizedRiemannPair (range F) 0).1
  let φ := (normalizedRiemannPair (range F) 0).2
  have hψ0 : ψ 0 = 0 := hR.2.2.1
  have hpair : BiholomorphicPair unitDisk (range F) ψ φ := by
    simpa only [hSC.isPathConnected.isConnected.isPreconnected.connectedComponentIn h0]
      using hR.2.1
  let : T2Space (Surface u) := hEmb.toIsEmbedding.t2Space
  have hGcover : IsHolomorphicCover planeCharts (charts u) (range F) univ G :=
    holomorphicCover_of_inverse hG hF hGm (fun s _ => mem_range_self s) hFG hGF
  have hψcover : PlaneHolomorphicCover unitDisk (range F) ψ :=
    holomorphicCover_of_inverse ((Cover.plane_holomorphic_iff _ _).mpr hpair.1)
      ((Cover.plane_holomorphic_iff _ _).mpr hpair.2.1)
      hpair.2.2.1 hpair.2.2.2.1 hpair.2.2.2.2.1 hpair.2.2.2.2.2
  let P : Surface u → Sphere := Subtype.val ∘ projection
  have hP : IsHolomorphicCover (charts u) sphereCharts univ U P :=
    PathSurface.holomorphic_projection hU hc u
  refine ⟨P ∘ (G ∘ ψ), Cover.holomorphic_cover_comp Cover.plane_atlas hAtlas Cover.sphere_atlas
    (Cover.holomorphic_cover_comp Cover.plane_atlas Cover.plane_atlas hAtlas hψcover hGcover)
    hP, ?_⟩
  change P (G (ψ 0)) = x
  rw [hψ0, ← hF0, hGF (mem_univ (basepoint u))]
  exact congrArg Subtype.val (PathSurface.projection_basepoint u)

private theorem finite_chart_cover {U : Set ℂ} (hU : IsOpen U) :
    IsHolomorphicCover sphereCharts planeCharts (sphereFinite '' U) U finiteChart := by
  have he : sphereFinite '' U = finiteChart.source ∩ finiteChart ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨OnePoint.coe_ne_infty z, hz⟩
    · rintro ⟨hy, hu⟩
      exact ⟨finiteChart y, hu, finiteChart.left_inv hy⟩
  rw [he]
  exact Cover.holomorphic_cover_restrict Cover.sphere_atlas Cover.plane_atlas
    finiteCoordinateCover hU (subset_univ _)

private theorem planar_cover_deriv_ne_zero {A B : Set ℂ} {p : ℂ → ℂ}
    (hp : PlaneHolomorphicCover A B p) {z : ℂ} (hz : z ∈ A) : deriv p z ≠ 0 := by
  obtain ⟨W, Z, g, hzW, hW, hWA, _, hpW, hgZ, hl, hr, hg⟩ := hp.2.2.2 z hz
  have hp' := (Cover.plane_holomorphic_iff _ _).mp hp.2.1
  have hpair : BiholomorphicPair W Z p g :=
    ⟨⟨hW, fun w hw => hp'.2 w (hWA hw)⟩, (Cover.plane_holomorphic_iff _ _).mp hg,
      hpW, hgZ, hl, hr⟩
  intro h
  simpa [h] using pair_deriv_mul hpair hzW

theorem plane_disk_cover : plane_disk_cover_type := by
  intro U hU a b hab ha hb x hx
  let V := sphereFinite '' U
  have he : IsOpenEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe
  have hVo : IsOpen V := he.isOpenMap _ hU.2.1
  have hVc : IsConnected V := (show IsConnected U from ⟨hU.1, hU.2.2⟩).image _
    he.continuous.continuousOn
  have hVo' : HasThreeOmissions V := by
    refine ⟨sphereFinite a, sphereFinite b, sphereInfty, ?_, ?_, ?_,
      fun h => hab (he.injective h), OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
    · rintro ⟨z, hz, heq⟩
      exact ha (he.injective heq ▸ hz)
    · rintro ⟨z, hz, heq⟩
      exact hb (he.injective heq ▸ hz)
    · rintro ⟨z, _, heq⟩
      exact OnePoint.coe_ne_infty z heq
  obtain ⟨P, hP, hP0⟩ := sphere_disk_cover hVo hVc hVo' (sphereFinite x)
    (mem_image_of_mem _ hx)
  have hp : PlaneHolomorphicCover unitDisk U (finiteChart ∘ P) :=
    Cover.holomorphic_cover_comp Cover.plane_atlas Cover.sphere_atlas Cover.plane_atlas hP
      (finite_chart_cover hU.2.1)
  refine ⟨finiteChart ∘ P, ⟨hp, ?_⟩, fun z hz => planar_cover_deriv_ne_zero hp hz⟩
  exact congrArg finiteChart hP0

end YeChenExp.Uniformization
