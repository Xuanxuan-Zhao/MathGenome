import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Planar
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.RiemannMapping
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.PlanarEquivalences
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Topology
open D12Complex.Mobius
open D12Complex.Reflection (chartParam chartProjection chartParam_projection
  chartProjection_param sphereHolomorphicAt_comp planeSphereHolomorphicAt_comp)
open D12Complex (finiteCoordinate)

namespace YeChenII

open DiskSpec

def chartDomain_conditional : PlanarSpec.chartDomain_type := PlanarSpec.chartDomain

theorem exists_mobius_pole_conditional : PlanarSpec.exists_mobius_pole_type := by
  intro p
  by_cases hp : p = sphereInfty
  · subst p
    exact ⟨1, by simp [Regular], by rw [mobiusMap_one]; rfl⟩
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    let M : Coefficients := !![0, 1; 1, -z]
    have hM : Regular M := by norm_num [M, Regular, Matrix.det_fin_two]
    have hc : M 1 0 ≠ 0 := one_ne_zero
    refine ⟨M, hM, ?_⟩
    change mobiusMap M (D12Complex.sphereFinite z) = D12Complex.sphereInfty
    simpa [M] using mobiusMap_pole M hM hc

private def mobiusHomeomorph (M : Coefficients) (hM : Regular M) : S ≃ₜ S := by
  obtain ⟨hF, hG, hleft, hright⟩ := mobiusMap_biholomorphic M hM
  exact ⟨⟨mobiusMap M, mobiusMap (inverseCoefficients M), hleft, hright⟩,
    continuous_iff_continuousAt.mpr (fun x => (hF.2 x trivial).1),
    continuous_iff_continuousAt.mpr (fun x => (hG.2 x trivial).1)⟩

private theorem mobius_finite_on {U : Set S} {p : S} {M : Coefficients}
    (hp : p ∉ U) (hM : Regular M) (hMp : mobiusMap M p = sphereInfty)
    {x : S} (hx : x ∈ U) : mobiusMap M x ≠ sphereInfty := by
  intro h
  exact hp ((mobiusMap_bijective M hM).1 (hMp.trans h.symm) ▸ hx)

private theorem finite_image_chartDomain {U : Set S} {p : S} {M : Coefficients}
    (hp : p ∉ U) (hM : Regular M) (hMp : mobiusMap M p = sphereInfty) :
    sphereFinite '' PlanarSpec.chartDomain M U = mobiusHomeomorph M hM '' U := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨chartParam M z, hz, (mobiusMap_inverse M hM).2 (sphereFinite z)⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (mobius_finite_on hp hM hMp hx)
    refine ⟨z, ?_, hz⟩
    change mobiusMap (inverseCoefficients M) (sphereFinite z) ∈ U
    rwa [show sphereFinite z = mobiusMap M x from hz, (mobiusMap_inverse M hM).1]

private theorem chartDomain_properties {U : Set S} {p : S} {M : Coefficients}
    (ho : IsOpen U) (hc : IsConnected U) (hp : p ∉ U)
    (hM : Regular M) (hMp : mobiusMap M p = sphereInfty) :
    IsDomain (PlanarSpec.chartDomain M U) ∧
      (IsSimplyConnected U ↔ IsSimplyConnected (PlanarSpec.chartDomain M U)) ∧
      (IsConnected Uᶜ ↔ IsConnected (sphereFinite '' PlanarSpec.chartDomain M U)ᶜ) := by
  let e := mobiusHomeomorph M hM
  have himage : sphereFinite '' PlanarSpec.chartDomain M U = e '' U :=
    finite_image_chartDomain hp hM hMp
  have hemb : IsOpenEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe
  have hparam : Continuous (chartParam M) :=
    e.symm.continuous.comp hemb.continuous
  refine ⟨⟨?_, ho.preimage hparam, ?_⟩, ?_, ?_⟩
  · apply Set.Nonempty.of_image (f := sphereFinite)
    rw [himage]
    exact hc.nonempty.image e
  · exact hemb.isEmbedding.isInducing.isPreconnected_image.mp
      (himage ▸ (e.isConnected_image.mpr hc).isPreconnected)
  · exact (e.isSimplyConnected_image.symm.trans (himage ▸
      (hemb.isEmbedding.isSimplyConnected_image (s := PlanarSpec.chartDomain M U))))
  · rw [himage, ← e.image_compl, e.isConnected_image]

theorem sphere_planar_equivalences_conditional : PlanarSpec.sphere_planar_equivalences_type := by
  intro U p M ho hc hp hM hMp
  obtain ⟨hΩ, hsc, hconn⟩ := chartDomain_properties ho hc hp hM hMp
  have hsc' : IsSimplyConnected U ↔ SimplyConnectedSpace (PlanarSpec.chartDomain M U) := hsc
  refine ⟨hΩ, ?_⟩
  have hexp : D12Complex.E = Complex.exp := D12Complex.Exponential.E_eq_exp
  simpa only [hsc', hconn, hexp] using
    (D12Complex.PlanarEquivalences.planar_equivalences _ hΩ)

theorem sphere_simply_connected_iff_conditional : PlanarSpec.sphere_simply_connected_iff_type := by
  intro U ho hc hproper
  obtain ⟨p, hp⟩ := nonempty_compl.mpr hproper
  obtain ⟨M, hM, hMp⟩ := exists_mobius_pole_conditional p
  exact (sphere_planar_equivalences_conditional U p M ho hc hp hM hMp).2.out 1 2

theorem simply_connected_planar_calculus_conditional :
    PlanarSpec.simply_connected_planar_calculus_type := by
  intro Ω hΩ hsc
  have h := D12Complex.PlanarEquivalences.planar_equivalences Ω hΩ
  refine ⟨(h.out 1 4).mp hsc, ?_, (h.out 1 7).mp hsc⟩
  have hexp : D12Complex.E = Complex.exp := D12Complex.Exponential.E_eq_exp
  have hlog := (h.out 1 5).mp hsc
  simpa only [hexp] using hlog

theorem normalized_riemann_pair_conditional : PlanarSpec.normalized_riemann_pair_type := by
  intro Ω hΩ hsc hproper z₀ hz₀
  obtain ⟨F, ⟨⟨G, hFG⟩, hF₀, hpos⟩, huniq⟩ :=
    D12Complex.RiemannMapping.normalized_riemann_mapping Ω hΩ hsc hproper z₀ hz₀
  refine ⟨F, G, hFG, hF₀, ?_, hpos, ?_⟩
  · simpa only [hF₀] using hFG.2.2.2.2.1 hz₀
  · intro F' G' hFG' hF'₀ hpos'
    have heq : EqOn F' F Ω := huniq F' ⟨⟨G', hFG'⟩, hF'₀, hpos'⟩
    refine ⟨heq, fun w hw => ?_⟩
    have hG'w := hFG'.2.2.2.1 hw
    have hFw : F (G' w) = w :=
      (heq hG'w).symm.trans (hFG'.2.2.2.2.2 hw)
    calc
      G' w = G (F (G' w)) := (hFG.2.2.2.2.1 hG'w).symm
      _ = G w := congrArg G hFw

open private finiteLift_holomorphic from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection

theorem normalized_sphere_riemann_pair_conditional :
    PlanarSpec.normalized_sphere_riemann_pair_type := by
  intro U p q M ho hc hsc hp hq hpq hM hMp x hx
  obtain ⟨hΩ, hscΩ, _⟩ := chartDomain_properties ho hc hp hM hMp
  have hfinite : ∀ y ∈ U, mobiusMap M y ≠ sphereInfty :=
    fun _ hy => mobius_finite_on hp hM hMp hy
  have hproj : ∀ y ∈ U, chartProjection M y ∈ PlanarSpec.chartDomain M U := by
    intro y hy
    change chartParam M (chartProjection M y) ∈ U
    rwa [chartParam_projection M hM y (hfinite y hy)]
  have hproper : PlanarSpec.chartDomain M U ≠ univ := by
    intro heq
    have hqfin := mobius_finite_on (U := {q}) (p := p)
      (show p ∉ ({q} : Set S) from hpq) hM hMp (mem_singleton q)
    have hqproj : chartProjection M q ∈ PlanarSpec.chartDomain M U := by
      rw [heq]
      trivial
    apply hq
    simpa only [PlanarSpec.chartDomain, mem_preimage,
      chartParam_projection M hM q hqfin] using hqproj
  obtain ⟨f, g, ⟨hf, hg, hfm, hgm, hleft, hright⟩, hf₀, hg₀, hpos, _⟩ :=
    normalized_riemann_pair_conditional _ hΩ (hscΩ.mp hsc) hproper _ (hproj x hx)
  let F := f ∘ chartProjection M
  let G := chartParam M ∘ g
  refine ⟨F, G, ⟨ho, ?_⟩, ⟨hg.1, ?_⟩,
    fun y hy => hfm (hproj y hy), fun w hw => hgm hw, ?_, ?_, hf₀, ?_, ?_⟩
  · intro y hy
    have hlocal : D12Complex.HolomorphicGermAt f (finiteCoordinate (mobiusMap M y)) :=
      ⟨PlanarSpec.chartDomain M U, hproj y hy, hf⟩
    exact sphereHolomorphicAt_comp (finiteLift_holomorphic (hfinite y hy) hlocal)
      ((mobiusMap_holomorphic M hM).2 y trivial)
  · intro w hw
    have hgfin : D12Complex.PlaneSphereHolomorphicAt (sphereFinite ∘ g) w := by
      refine ⟨D12Complex.continuous_sphereFinite.continuousAt.comp
        (hg.2 w hw).continuousAt, .finite, OnePoint.coe_ne_infty _, ?_⟩
      exact ⟨unitDisk, hw, hg⟩
    exact planeSphereHolomorphicAt_comp
      ((mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)).2 _ trivial) hgfin
  · intro y hy
    change chartParam M (g (f (chartProjection M y))) = y
    rw [hleft (hproj y hy), chartParam_projection M hM y (hfinite y hy)]
  · intro w hw
    change f (chartProjection M (chartParam M (g w))) = w
    rw [chartProjection_param M hM, hright hw]
  · change chartParam M (g 0) = x
    rw [hg₀, chartParam_projection M hM x (hfinite x hx)]
  · have hcomp : F ∘ chartParam M = f := by
      funext z
      change f (chartProjection M (chartParam M z)) = f z
      rw [chartProjection_param M hM]
    rw [hcomp]
    exact hpos

end YeChenII

noncomputable def _root_.«YeChenII».«chartDomain» : _root_.«YeChenII».«PlanarSpec».«chartDomain_type» :=
  @_root_.«YeChenII».«chartDomain_conditional»
theorem _root_.«YeChenII».«exists_mobius_pole» : _root_.«YeChenII».«PlanarSpec».«exists_mobius_pole_type» :=
  @_root_.«YeChenII».«exists_mobius_pole_conditional»
theorem _root_.«YeChenII».«normalized_riemann_pair» : _root_.«YeChenII».«PlanarSpec».«normalized_riemann_pair_type» :=
  @_root_.«YeChenII».«normalized_riemann_pair_conditional»
theorem _root_.«YeChenII».«normalized_sphere_riemann_pair» : _root_.«YeChenII».«PlanarSpec».«normalized_sphere_riemann_pair_type» :=
  @_root_.«YeChenII».«normalized_sphere_riemann_pair_conditional»
theorem _root_.«YeChenII».«simply_connected_planar_calculus» : _root_.«YeChenII».«PlanarSpec».«simply_connected_planar_calculus_type» :=
  @_root_.«YeChenII».«simply_connected_planar_calculus_conditional»
theorem _root_.«YeChenII».«sphere_planar_equivalences» : _root_.«YeChenII».«PlanarSpec».«sphere_planar_equivalences_type» :=
  @_root_.«YeChenII».«sphere_planar_equivalences_conditional»
theorem _root_.«YeChenII».«sphere_simply_connected_iff» : _root_.«YeChenII».«PlanarSpec».«sphere_simply_connected_iff_type» :=
  @_root_.«YeChenII».«sphere_simply_connected_iff_conditional»
