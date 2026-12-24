import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.OpenLoop
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PolygonLoops
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PlaneInscribedPolygons
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Subpath
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter Topology D12Complex
open scoped unitInterval

namespace YeChenExp.OpenLoop

open Specs.YeChenExp.OpenLoop
open Specs.YeChenExp.Geometry

open private mobiusHomeomorph exists_chartHomeomorph mobius_sends_to_infty
  finite_coincidences from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PolygonLoops
open private holomorphic_of_coordinates coordinateRegion from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover

private theorem holomorphicCover_of_inverse
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {CX : Set (PartialEquiv X ℂ)} {CY : Set (PartialEquiv Y ℂ)}
    {U : Set X} {V : Set Y} {f : X → Y} {g : Y → X}
    (hf : HolomorphicInChartsOn CX CY U f) (hg : HolomorphicInChartsOn CY CX V g)
    (hfv : MapsTo f U V) (hgu : MapsTo g V U)
    (hgf : LeftInvOn g f U) (hfg : RightInvOn g f V) :
    IsHolomorphicCover CX CY U V f := by
  let e : U ≃ₜ V :=
    { toFun := hfv.restrict f U V
      invFun := hgu.restrict g V U
      left_inv := fun x => Subtype.ext (hgf x.property)
      right_inv := fun y => Subtype.ext (hfg y.property)
      continuous_toFun := hf.2.1.domRestrict.codRestrict _
      continuous_invFun := hg.2.1.domRestrict.codRestrict _ }
  refine ⟨hg.1, hf, ⟨hfv, e.surjective, ?_⟩, fun x hx =>
    ⟨U, V, g, hx, hf.1, subset_rfl, subset_rfl, hfv, hgu, hgf, hfg, hg⟩⟩
  refine (isCoveringMap_iff_isCoveringMapOn_univ (f := ⇑e)).mpr ?_
  apply e.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    have he : e ⁻¹' {y} = {e.symm y} := by
      ext x
      exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply y).symm),
        fun h => (congrArg e h).trans (e.apply_symm_apply y)⟩
    rw [he]
    exact finite_singleton _
  · exact e.isLocalHomeomorph.isLocalHomeomorphOn.mono (subset_univ _)

private theorem mobius_holomorphicInCharts (M : Mobius.Coefficients) (hM : Mobius.Regular M) :
    HolomorphicInChartsOn sphereCharts sphereCharts univ (Mobius.mobiusMap M) := by
  have H := Mobius.mobiusMap_holomorphic M hM
  refine holomorphic_of_coordinates Cover.sphere_atlas Cover.sphere_atlas isOpen_univ
    (mobiusHomeomorph M hM).continuous.continuousOn ?_
  intro c hc d hd z hz
  have hr (e : PartialEquiv RiemannSphere ℂ) (he : e ∈ sphereCharts) :
      ∃ i : SphereCoordinate, sphereCoordinate i = e := by
    have he' : e = finiteChart ∨ e = infinityChart := by simpa [Specs.YeChenExp.Geometry.sphereCharts] using he
    rcases he' with rfl | rfl
    · exact ⟨.finite, rfl⟩
    · exact ⟨.reciprocal, rfl⟩
  obtain ⟨i, rfl⟩ := hr c hc
  obtain ⟨j, rfl⟩ := hr d hd
  let w := (sphereCoordinate i).symm z
  have hw : w ∈ (sphereCoordinate i).source := (sphereCoordinate i).map_target hz.1
  have h := (sphereHolomorphicAt_iff_charts _ w i j hw hz.2.2).mp (H.2 w (mem_univ _))
  have he : sphereCoordinate i w = z := (sphereCoordinate i).right_inv hz.1
  exact he ▸ h.2.differentiableAt

private theorem mobiusCover (M : Mobius.Coefficients) (hM : Mobius.Regular M) :
    SphereHolomorphicCover univ univ (Mobius.mobiusMap M) :=
  holomorphicCover_of_inverse (mobius_holomorphicInCharts M hM)
    (mobius_holomorphicInCharts _ (Mobius.regular_inverseCoefficients M hM))
    (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun _ _ => (Mobius.mobiusMap_inverse M hM).1 _)
    (fun _ _ => (Mobius.mobiusMap_inverse M hM).2 _)

private def finiteSphere : Set RiemannSphere := finiteChart.source

private theorem finiteSphere_open : IsOpen finiteSphere :=
  finiteChart_homeomorph.1

private theorem finite_holomorphicInCharts :
    HolomorphicInChartsOn planeCharts sphereCharts univ sphereFinite := by
  refine ⟨isOpen_univ, OnePoint.continuous_coe.continuousOn, fun x _ => ?_⟩
  refine ⟨PartialEquiv.refl ℂ, by simp [Specs.YeChenExp.Geometry.planeCharts], finiteChart, by simp [Specs.YeChenExp.Geometry.sphereCharts],
    trivial, OnePoint.coe_ne_infty x, univ, trivial, fun _ _ => ⟨trivial, trivial⟩,
    subset_univ _, fun a _ => OnePoint.coe_ne_infty a, isOpen_univ, fun a _ => ?_⟩
  change DifferentiableAt ℂ (fun z => finiteCoordinate (sphereFinite z)) a
  exact differentiableAt_id

private theorem finiteCoordinate_holomorphicInCharts :
    HolomorphicInChartsOn sphereCharts planeCharts finiteSphere finiteCoordinate := by
  refine ⟨finiteSphere_open, ?_, fun x hx => ?_⟩
  · exact (Cover.sphere_atlas.2.1 finiteChart (by simp [Specs.YeChenExp.Geometry.sphereCharts])).2.2.1
  · refine ⟨finiteChart, by simp [Specs.YeChenExp.Geometry.sphereCharts], PartialEquiv.refl ℂ, by simp [Specs.YeChenExp.Geometry.planeCharts],
      hx, trivial, univ, trivial, fun z _ => ⟨OnePoint.coe_ne_infty z, OnePoint.coe_ne_infty z⟩,
      subset_univ _, fun _ _ => trivial, isOpen_univ, fun a _ => ?_⟩
    change DifferentiableAt ℂ (fun z => finiteCoordinate (sphereFinite z)) a
    exact differentiableAt_id

private theorem finiteCover : IsHolomorphicCover planeCharts sphereCharts univ finiteSphere sphereFinite :=
  holomorphicCover_of_inverse finite_holomorphicInCharts finiteCoordinate_holomorphicInCharts
    (fun x _ => OnePoint.coe_ne_infty x) (mapsTo_univ _ _)
    (fun _ _ => rfl) (fun _ hx => finiteChart.left_inv hx)

private theorem finiteCoordinateCover :
    IsHolomorphicCover sphereCharts planeCharts finiteSphere univ finiteCoordinate :=
  holomorphicCover_of_inverse finiteCoordinate_holomorphicInCharts finite_holomorphicInCharts
    (mapsTo_univ _ _) (fun x _ => OnePoint.coe_ne_infty x)
    (fun _ hx => finiteChart.left_inv hx) (fun _ _ => rfl)

private def puncturedPlane : Set ℂ := {0}ᶜ

private theorem planarSquareCover :
    PlaneHolomorphicCover puncturedPlane puncturedPlane (fun z => z ^ 2) := by
  have ho : IsOpen puncturedPlane := isClosed_singleton.isOpen_compl
  have hm : MapsTo (fun z : ℂ => z ^ 2) puncturedPlane puncturedPlane :=
    fun z hz => pow_ne_zero 2 hz
  have hp : ConformalOn puncturedPlane (fun z => z ^ 2) := by
    refine ⟨⟨ho, fun z _ => differentiableAt_id.pow 2⟩, fun z hz => ?_⟩
    have hd : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
      have he : ((fun w : ℂ => w) ^ 2) = fun w => w ^ 2 := by
        funext w
        simp
      simpa only [he, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        (show HasDerivAt (fun w : ℂ => w) 1 z from hasDerivAt_id z).pow 2
    rw [hd.deriv]
    exact mul_ne_zero (by norm_num) hz
  refine Cover.plane_cover_of_noncritical ho hp hm ?_ ?_
  · intro z
    let w := z.val ^ ((2 : ℂ)⁻¹)
    have hw : w ^ 2 = z.val := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)
    exact ⟨⟨w, fun h : w = 0 => z.property (by rw [← hw, h]; norm_num)⟩, Subtype.ext hw⟩
  · exact isCoveringMap_npow 2 (by norm_num : (2 : ℂ) ≠ 0)

private def puncturedSphere : Set RiemannSphere := sphereFinite '' puncturedPlane

private theorem puncturedPlane_open : IsOpen puncturedPlane :=
  isClosed_singleton.isOpen_compl

private theorem puncturedSphere_open : IsOpen puncturedSphere :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ puncturedPlane_open

private theorem sphereSquareCover :
    SphereHolomorphicCover puncturedSphere puncturedSphere
      (sphereFinite ∘ (fun z : ℂ => z ^ 2) ∘ finiteCoordinate) := by
  have ha := Cover.holomorphic_cover_restrict Cover.sphere_atlas Cover.plane_atlas
    finiteCoordinateCover puncturedPlane_open (subset_univ _)
  have hb := Cover.holomorphic_cover_restrict Cover.plane_atlas Cover.sphere_atlas
    finiteCover puncturedSphere_open
    (show puncturedSphere ⊆ finiteSphere from by
      intro x hx
      obtain ⟨z, _, rfl⟩ := hx
      exact OnePoint.coe_ne_infty z)
  have h₁ : finiteSphere ∩ finiteCoordinate ⁻¹' puncturedPlane = puncturedSphere := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      exact ⟨finiteCoordinate z, hz', finiteChart.left_inv hz⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨OnePoint.coe_ne_infty w, hw⟩
  have h₂ : univ ∩ sphereFinite ⁻¹' puncturedSphere = puncturedPlane := by
    rw [univ_inter]
    exact preimage_image_eq _ OnePoint.coe_injective
  rw [h₁] at ha
  rw [h₂] at hb
  let square : ℂ → ℂ := fun z => z ^ 2
  have hmid := Cover.holomorphic_cover_comp Cover.plane_atlas Cover.plane_atlas Cover.sphere_atlas
    (p := square) (q := sphereFinite) planarSquareCover hb
  exact Cover.holomorphic_cover_comp Cover.sphere_atlas Cover.plane_atlas Cover.sphere_atlas
    (p := finiteCoordinate) (q := sphereFinite ∘ square) ha hmid

private def sphereSquare : RiemannSphere → RiemannSphere :=
  sphereFinite ∘ (fun z : ℂ => z ^ 2) ∘ finiteCoordinate

private theorem sphereSquare_finite (z : ℂ) :
    sphereSquare (sphereFinite z) = sphereFinite (z ^ 2) := rfl

private theorem sphereSquare_then_mobius (M : Mobius.Coefficients) (hM : Mobius.Regular M) :
    SphereHolomorphicCover puncturedSphere (Mobius.mobiusMap M '' puncturedSphere)
      (Mobius.mobiusMap M ∘ sphereSquare) := by
  let m := mobiusHomeomorph M hM
  have he : univ ∩ m ⁻¹' (m '' puncturedSphere) = puncturedSphere := by
    rw [univ_inter, preimage_image_eq _ m.injective]
  have hc := Cover.holomorphic_cover_restrict Cover.sphere_atlas Cover.sphere_atlas
    (mobiusCover M hM) (m.isOpenMap _ puncturedSphere_open) (subset_univ _)
  change SphereHolomorphicCover (univ ∩ m ⁻¹' (m '' puncturedSphere)) (m '' puncturedSphere)
    (Mobius.mobiusMap M) at hc
  rw [he] at hc
  exact Cover.holomorphic_cover_comp Cover.sphere_atlas Cover.sphere_atlas Cover.sphere_atlas
    sphereSquareCover hc

private theorem mobius_square_component (M : Mobius.Coefficients) (hM : Mobius.Regular M)
    {U : Set RiemannSphere} (ho : IsOpen U) (hc : IsConnected U)
    (hU : U ⊆ Mobius.mobiusMap M '' puncturedSphere) (hthree : HasThreeOmissions U)
    {e : RiemannSphere} (he : e ∈ puncturedSphere)
    (heU : Mobius.mobiusMap M (sphereSquare e) ∈ U) :
    ∃ V : Set RiemannSphere, IsOpen V ∧ IsConnected V ∧ HasThreeOmissions V ∧
      e ∈ V ∧ V ⊆ puncturedSphere ∧
      SphereHolomorphicCover V U (Mobius.mobiusMap M ∘ sphereSquare) := by
  let f := Mobius.mobiusMap M ∘ sphereSquare
  let S := puncturedSphere ∩ f ⁻¹' U
  let V := connectedComponentIn S e
  have heS : e ∈ S := ⟨he, heU⟩
  have hV : V ⊆ puncturedSphere := (connectedComponentIn_subset S e).trans inter_subset_left
  have hcov := Cover.holomorphic_cover_component Cover.sphere_atlas Cover.sphere_atlas
    (sphereSquare_then_mobius M hM) ho hc hU he heU
  refine ⟨V, hcov.2.1.1, isConnected_connectedComponentIn_iff.mpr heS, ?_,
    mem_connectedComponentIn heS, hV, hcov⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hthree
  have hx : ∃ x : RiemannSphere, x ∉ U ∧
      x ≠ Mobius.mobiusMap M sphereInfty ∧ x ≠ Mobius.mobiusMap M (sphereFinite 0) := by
    by_cases h₁ : a = Mobius.mobiusMap M sphereInfty
    · by_cases h₂ : b = Mobius.mobiusMap M (sphereFinite 0)
      · exact ⟨c, hc, h₁ ▸ hac.symm, h₂ ▸ hbc.symm⟩
      · exact ⟨b, hb, h₁ ▸ hab.symm, h₂⟩
    · by_cases h₂ : a = Mobius.mobiusMap M (sphereFinite 0)
      · by_cases h₃ : b = Mobius.mobiusMap M sphereInfty
        · exact ⟨c, hc, h₃ ▸ hbc.symm, h₂ ▸ hac.symm⟩
        · exact ⟨b, hb, h₃, h₂ ▸ hab.symm⟩
      · exact ⟨a, ha, h₁, h₂⟩
  obtain ⟨x, hx, hxi, hxz⟩ := hx
  obtain ⟨y, rfl⟩ := (Mobius.mobiusMap_bijective M hM).2 x
  induction y using OnePoint.rec with
  | infty => exact (hxi rfl).elim
  | coe z =>
    have hz : z ≠ 0 := fun h => hxz (by rw [h]; rfl)
    let w := z ^ ((2 : ℂ)⁻¹)
    have hw : w ^ 2 = z := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)
    have hwn : w ≠ 0 := fun h => hz (by rw [← hw, h]; norm_num)
    refine ⟨sphereInfty, sphereFinite 0, sphereFinite w, ?_, ?_, ?_,
      OnePoint.infty_ne_coe _, OnePoint.infty_ne_coe _, ?_⟩
    · intro h
      obtain ⟨_, _, heq⟩ := hV h
      exact OnePoint.coe_ne_infty _ heq
    · intro h
      obtain ⟨u, hu, heq⟩ := hV h
      exact hu (OnePoint.coe_injective heq)
    · intro h
      have hmem := (connectedComponentIn_subset S e h).2
      change Mobius.mobiusMap M (sphereFinite (w ^ 2)) ∈ U at hmem
      exact hx (hw ▸ hmem)
    · exact fun h => hwn (OnePoint.coe_injective h).symm

private def coincidences {X : Type*} (γ : I → X) : Set (I × I) :=
  {st | st.1 < st.2 ∧ γ st.1 = γ st.2}

private def closedPath {X : Type*} [TopologicalSpace X] (γ : C(I, X)) (h : γ 1 = γ 0) :
    Path (γ 0) (γ 0) :=
  ⟨γ, rfl, h⟩

private theorem finitePolygonCoincidences
    {U : Set RiemannSphere} {M : Mobius.Coefficients}
    {x : U} (p : Path x x) {y : Specs.YeChenExp.PolygonLoops.chartImage M U}
    (r : Path y y) {n : ℕ} (hn : 0 < n) {v : Fin (n + 1) → ℂ}
    (hpr : ∀ t, sphereFinite (r t).val = Mobius.mobiusMap M (p t).val)
    (hr : Specs.YeChenExp.PolygonLoops.IsPolygon r v)
    (hv : Specs.YeChenExp.PolygonLoops.InGeneralPosition v) :
    (coincidences p).Finite := by
  refine (finite_coincidences hn hr hv).subset ?_
  rintro ⟨s, t⟩ ⟨hst, hp⟩
  refine ⟨hst, Subtype.ext (OnePoint.coe_injective ?_)⟩
  change sphereFinite (r s).val = sphereFinite (r t).val
  exact (hpr s).trans ((congrArg (fun u : U => Mobius.mobiusMap M u.val) hp).trans (hpr t).symm)

private theorem coincidence_strict_decrease {X Y : Type*}
    {γ : I → X} {δ : I → Y} {f : Y → X} (hproj : ∀ t, f (δ t) = γ t)
    (hfinite : (coincidences γ).Finite)
    {s t : I} (hst : s < t) (he : γ s = γ t) (hne : δ s ≠ δ t) :
    (coincidences δ).Finite ∧ (coincidences δ).ncard < (coincidences γ).ncard := by
  have hsub : coincidences δ ⊆ coincidences γ := by
    rintro ⟨u, v⟩ ⟨huv, heq⟩
    exact ⟨huv, by rw [← hproj u, ← hproj v, heq]⟩
  refine ⟨hfinite.subset hsub, Set.ncard_lt_ncard ?_ hfinite⟩
  exact (Set.ssubset_iff_of_subset hsub).mpr ⟨(s, t), ⟨hst, he⟩, fun h => hne h.2⟩

private theorem lift_closed_path_noncontractible
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (γ : C(I, X)) (δ : C(I, Y)) (f : C(Y, X)) (hproj : ∀ t, f (δ t) = γ t)
    (hγ : γ 1 = γ 0) (hδ : δ 1 = δ 0)
    (hnon : ¬ (closedPath γ hγ).Homotopic (Path.refl (γ 0))) :
    ¬ (closedPath δ hδ).Homotopic (Path.refl (δ 0)) := by
  intro h
  have he := (h.map f).pathCast (hproj 0).symm (hproj 0).symm
  have hp : ((closedPath δ hδ).map f.continuous).cast (hproj 0).symm (hproj 0).symm =
      closedPath γ hγ := by
    ext t
    exact hproj t
  have hr : ((Path.refl (δ 0)).map f.continuous).cast (hproj 0).symm (hproj 0).symm =
      Path.refl (γ 0) := by
    ext t
    exact hproj 0
  rw [hp, hr] at he
  exact hnon he

/-- It suffices to find one cover and a lift that separates one coincidence.
A closed lift remains noncontractible, and a lift cannot create a coincidence. -/
private theorem tower_of_decreasing_lifts
    (step : ∀ {U : Set RiemannSphere} (γ : C(I, U)),
      IsOpen U → IsConnected U → HasThreeOmissions U →
      ∀ (hγ : γ 1 = γ 0), ¬ (closedPath γ hγ).Homotopic (Path.refl (γ 0)) →
      (coincidences γ).Finite →
      ∃ (V : Set RiemannSphere) (δ : C(I, V)) (f : RiemannSphere → RiemannSphere),
        IsOpen V ∧ IsConnected V ∧ HasThreeOmissions V ∧ SphereHolomorphicCover V U f ∧
        (∀ t, f (δ t).val = (γ t).val) ∧
        ∃ s t : I, s < t ∧ γ s = γ t ∧ δ s ≠ δ t)
    {U : Set RiemannSphere} (γ : C(I, U))
    (ho : IsOpen U) (hc : IsConnected U) (hm : HasThreeOmissions U)
    (hγ : γ 1 = γ 0) (hn : ¬ (closedPath γ hγ).Homotopic (Path.refl (γ 0)))
    (hfin : (coincidences γ).Finite) : SeparatesByCoverTower U γ := by
  generalize hncard : (coincidences γ).ncard = n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    obtain ⟨V, δ, f, hVo, hVc, hVm, hf, hproj, s, t, hst, he, hne⟩ :=
      step γ ho hc hm hγ hn hfin
    apply SeparatesByCoverTower.lift f ho hc hm hf hproj
    by_cases hδ : δ 1 = δ 0
    · obtain ⟨hmap, _, hcov⟩ := hf.2.2.1
      let F : C(V, U) := ⟨hmap.restrict f V U, hcov.continuous⟩
      have hF (t : I) : F (δ t) = γ t := Subtype.ext (hproj t)
      obtain ⟨hδfin, hlt⟩ := coincidence_strict_decrease hF hfin hst he hne
      rw [hncard] at hlt
      exact ih _ hlt δ hVo hVc hVm hδ (lift_closed_path_noncontractible γ δ F hF hγ hδ hn)
        hδfin rfl
    · exact SeparatesByCoverTower.opened hVo hVc hVm (Ne.symm hδ)

private abbrev ParameterCircle := Specs.YeChenExp.JordanSides.ParameterCircle

private structure JordanRegions (K D E : Set ℂ) : Prop where
  open_inside : IsOpen D
  open_outside : IsOpen E
  connected_inside : IsConnected D
  connected_outside : IsConnected E
  bounded_inside : Bornology.IsBounded D
  unbounded_outside : ¬ Bornology.IsBounded E
  separated : Disjoint D E
  exhaust : D ∪ E = Kᶜ
  frontier_inside : frontier D = K
  frontier_outside : frontier E = K

private theorem continuousJordanRegions (γ : C(ParameterCircle, ℂ)) (hγ : Injective γ) :
    ∃ D E : Set ℂ, JordanRegions (range γ) D E := by
  let e := Complex.orthonormalBasisOneI.repr
  let H := e.toContinuousLinearEquiv.toHomeomorph
  let γ' : C(ParameterCircle, P202Specs.PlanarRegionTopology.Plane) :=
    ⟨H ∘ γ, H.continuous.comp γ.continuous⟩
  obtain ⟨A, B, hA, hB, hAc, hBc, hd, hu, hfA, hfB⟩ :=
    P202.PlaneInscribedPolygons.JordanPolygon.continuous_spherical_jordan_separation γ' (H.injective.comp hγ)
  let T := ((↑) : P202Specs.PlanarRegionTopology.Plane → OnePoint P202Specs.PlanarRegionTopology.Plane) '' range γ'
  have hinfty : (OnePoint.infty : OnePoint P202Specs.PlanarRegionTopology.Plane) ∈ A ∪ B :=
    hu.symm ▸ OnePoint.infty_notMem_image_coe
  have build (A B : Set (OnePoint P202Specs.PlanarRegionTopology.Plane))
      (hA : IsOpen A) (hB : IsOpen B) (hAc : IsConnected A) (hBc : IsConnected B)
      (hd : Disjoint A B) (hu : A ∪ B = Tᶜ)
      (hfA : frontier A = T) (hfB : frontier B = T)
      (hiB : OnePoint.infty ∈ B) :
      ∃ D E : Set ℂ, JordanRegions (range γ) D E := by
    let A' := P202Specs.PlanarRegionTopology.planarPart A
    let B' := P202Specs.PlanarRegionTopology.planarPart B
    let D := H ⁻¹' A'
    let E := H ⁻¹' B'
    have hD : IsOpen D := (hA.preimage OnePoint.continuous_coe).preimage H.continuous
    have hE : IsOpen E := (hB.preimage OnePoint.continuous_coe).preimage H.continuous
    have hcD : IsConnected D := H.isConnected_preimage.mpr
      (P202.PlanarRegionComponents.planarPart_connected hA hAc)
    have hcE : IsConnected E := H.isConnected_preimage.mpr
      (P202.PlanarRegionComponents.planarPart_connected hB hBc)
    have hbd : Bornology.IsBounded D := by
      have hbA : Bornology.IsBounded A' :=
        P202.PlanarRegionComponents.planarPart_bounded_of_not_infty
          (hfA.symm ▸ OnePoint.infty_notMem_image_coe) (fun h => disjoint_left.mp hd h hiB)
      exact e.isometry.antilipschitzWith.isBounded_preimage hbA
    have hbu : ¬ Bornology.IsBounded E := by
      intro hb
      have heq : H '' E = B' := image_preimage_eq _ H.surjective
      have hb' : Bornology.IsBounded (H '' E) := e.isometry.lipschitzWith.isBounded_image hb
      rw [heq] at hb'
      exact P202.PlanarRegionComponents.planarPart_unbounded_of_infty hB hiB hb'
    have hFinj : Injective (fun z : ℂ => (H z : OnePoint P202Specs.PlanarRegionTopology.Plane)) :=
      OnePoint.coe_injective.comp H.injective
    have hT : T = (fun z : ℂ => (H z : OnePoint P202Specs.PlanarRegionTopology.Plane)) '' range γ := by
      dsimp only [T]
      rw [show range γ' = H '' range γ from (range_comp H γ)]
      rw [image_image]
    have hUnion : D ∪ E = (range γ)ᶜ := by
      change (fun z : ℂ => (H z : OnePoint _)) ⁻¹' A ∪
        (fun z : ℂ => (H z : OnePoint _)) ⁻¹' B = _
      rw [← preimage_union, hu, preimage_compl, hT, preimage_image_eq _ hFinj]
    have hfront (S : Set (OnePoint P202Specs.PlanarRegionTopology.Plane)) (hs : frontier S = T) :
        frontier ((fun z : ℂ => (H z : OnePoint _)) ⁻¹' S) = range γ := by
      change frontier ((OnePoint.some ∘ H) ⁻¹' S) = _
      rw [← (OnePoint.isOpenMap_coe.comp H.isOpenMap).preimage_frontier_eq_frontier_preimage
        (OnePoint.continuous_coe.comp H.continuous), hs, hT]
      exact preimage_image_eq _ hFinj
    exact ⟨D, E, hD, hE, hcD, hcE, hbd, hbu, hd.preimage _, hUnion,
      hfront A hfA, hfront B hfB⟩
  have hu' : A ∪ B = Tᶜ := hu
  rcases hinfty with hiA | hiB
  · exact build B A hB hA hBc hAc hd.symm ((union_comm B A).trans hu') hfB hfA hiA
  · exact build A B hA hB hAc hBc hd hu' hfA hfB hiB

private theorem JordanRegions.inside_disjoint_trace {K D E : Set ℂ} (H : JordanRegions K D E) :
    Disjoint D K :=
  disjoint_left.mpr fun z hD hK => (show z ∈ Kᶜ from H.exhaust ▸ Or.inl hD) hK

private theorem JordanRegions.outside_disjoint_trace {K D E : Set ℂ} (H : JordanRegions K D E) :
    Disjoint E K :=
  disjoint_left.mpr fun z hE hK => (show z ∈ Kᶜ from H.exhaust ▸ Or.inr hE) hK

private theorem JordanRegions.closure_outside {K D E : Set ℂ} (H : JordanRegions K D E) :
    closure E = Dᶜ := by
  rw [closure_eq_self_union_frontier, H.frontier_outside]
  ext z
  constructor
  · rintro (hE | hK) hD
    · exact disjoint_left.mp H.separated hD hE
    · exact disjoint_left.mp H.inside_disjoint_trace hD hK
  · intro hz
    by_cases hK : z ∈ K
    · exact Or.inr hK
    · have hDE := show z ∈ D ∪ E from H.exhaust.symm ▸ hK
      exact Or.inl (hDE.resolve_left hz)

private theorem JordanRegions.mem_inside_of_frontier_subset {K D E Q : Set ℂ}
    (H : JordanRegions K D E) (hQ : IsOpen Q) (hcQ : IsConnected Q)
    (hbQ : Bornology.IsBounded Q) (hsub : Q ⊆ Kᶜ) (hfQ : frontier Q ⊆ K) :
    Q = D := by
  have hh : Q ⊆ D ∪ E := H.exhaust.symm ▸ hsub
  have full (V : Set ℂ) (hcV : IsConnected V) (hV : V ⊆ Kᶜ) (hqv : Q ⊆ V) : Q = V := by
    refine subset_antisymm hqv (hcV.isPreconnected.subset_of_closure_inter_subset hQ ?_ ?_)
    · obtain ⟨x, hx⟩ := hcQ.nonempty
      exact ⟨x, hqv hx, hx⟩
    · rintro x ⟨hxc, hxv⟩
      by_contra hxq
      exact hV hxv (hfQ (hQ.frontier_eq.symm ▸ ⟨hxc, hxq⟩))
  rcases hcQ.isPreconnected.subset_or_subset H.open_inside H.open_outside H.separated hh with hD | hE
  · exact full D H.connected_inside (fun _ hz => H.exhaust ▸ Or.inl hz) hD
  · exact (H.unbounded_outside ((full E H.connected_outside
      (fun _ hz => H.exhaust ▸ Or.inr hz) hE) ▸ hbQ)).elim

private theorem JordanRegions.neg_trace_disjoint_inside {K D E : Set ℂ}
    (H : JordanRegions K D E) (hcK : IsConnected K)
    (hneg : Disjoint ((fun z : ℂ => -z) '' K) K) :
    Disjoint ((fun z : ℂ => -z) '' K) D := by
  let N : ℂ ≃ₜ ℂ := Homeomorph.neg ℂ
  let K' := N ⁻¹' K
  let D' := N ⁻¹' D
  let E' := N ⁻¹' E
  have hnK : N '' K = K' := by
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ => by change -z ∈ K; rw [← hwz]; simpa [N] using hw,
      fun h => ⟨-z, h, neg_neg _⟩⟩
  have hk' : IsConnected K' := N.isConnected_preimage.mpr hcK
  have hK'sub : K' ⊆ D ∪ E := by
    rw [H.exhaust]
    exact (disjoint_left.mp (hnK ▸ hneg))
  rcases hk'.isPreconnected.subset_or_subset H.open_inside H.open_outside H.separated hK'sub with hKD | hKE
  · have hD' : IsOpen D' := H.open_inside.preimage N.continuous
    have hE' : IsOpen E' := H.open_outside.preimage N.continuous
    have hD'E' : Disjoint D' E' := H.separated.preimage N
    have hbest : Dᶜ ⊆ D' ∪ E' := by
      intro z hz
      change N z ∈ D ∪ E
      rw [H.exhaust]
      exact fun h => hz (hKD h)
    have hc : IsConnected Dᶜ := H.closure_outside ▸ H.connected_outside.closure
    rcases hc.isPreconnected.subset_or_subset hD' hE' hD'E' hbest with hcd | hce
    · have hbd' : Bornology.IsBounded D' := by
        have hEq : D' = (fun z : ℂ => -z) '' D := by
          ext z
          exact ⟨fun hz => ⟨-z, hz, neg_neg _⟩, fun ⟨w, hw, he⟩ => by
            change -z ∈ D; rw [← he, neg_neg]; exact hw⟩
        rw [hEq]
        exact (show Isometry (fun z : ℂ => -z) from isometry_neg).lipschitzWith.isBounded_image H.bounded_inside
      have hbound : Bornology.IsBounded E := hbd'.subset
        (fun z hz => hcd (fun hz' => disjoint_left.mp H.separated hz' hz))
      exact (H.unbounded_outside hbound).elim
    · have hs : D' ⊆ D := by
        intro z hz
        by_contra hn
        exact disjoint_left.mp hD'E' hz (hce hn)
      have hs' : D ⊆ D' := by
        intro z hz
        have hzz : -z ∈ D' := by
          change -(-z) ∈ D
          simpa using hz
        exact hs hzz
      have hEq := subset_antisymm hs hs'
      have hFront : frontier D' = K' := by
        change frontier (N ⁻¹' D) = N ⁻¹' K
        rw [← N.preimage_frontier, H.frontier_inside]
      have hKK : K' = K := by rw [← hFront, hEq, H.frontier_inside]
      obtain ⟨z, hz⟩ := hcK.nonempty
      have hdz : Disjoint K' K := hnK ▸ hneg
      exact (disjoint_left.mp hdz (hKK.symm ▸ hz) hz).elim
  · change Disjoint (Set.image (fun z : ℂ => N z) K) D
    rw [hnK]
    exact H.separated.symm.mono_left hKE

private theorem square_eq_iff {z w : ℂ} : z ^ 2 = w ^ 2 ↔ z = w ∨ z = -w := by
  constructor
  · intro h
    have hzero : (z - w) * (z + w) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hzero with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)
  · rintro (rfl | rfl) <;> simp

private theorem simple_circle_square_obstruction
    (γ L : C(ParameterCircle, ℂ)) (hi : Injective γ)
    (hn : ∀ t, γ t ≠ 0) (hL : ∀ t, L t ^ 2 = γ t)
    {D E : Set ℂ} (H : JordanRegions (range γ) D E) :
    0 ∉ D := by
  have hiL : Injective L := fun x y h => hi ((hL x).symm.trans ((congrArg (· ^ 2) h).trans (hL y)))
  obtain ⟨A, B, J⟩ := continuousJordanRegions L hiL
  have hneg : Disjoint ((fun z : ℂ => -z) '' range L) (range L) := by
    apply disjoint_left.mpr
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨t, ht⟩
    have e : t = s := hi (by rw [← hL t, ← hL s, ht]; simp)
    subst t
    have hzero : L s = 0 := by linear_combination ht / 2
    exact hn s (by rw [← hL, hzero]; norm_num)
  have hcL : IsConnected (range L) := isConnected_range L.continuous
  have hdis := J.neg_trace_disjoint_inside hcL hneg
  have hAz : (0 : ℂ) ∉ A := by
    intro hz
    have hnegA : ∀ z ∈ A, -z ∈ A := by
      let g := (fun z : ℂ => -z)
      let A' := g '' A
      have hfront : frontier A' = g '' range L := by
        exact ((Homeomorph.neg ℂ).image_frontier A).symm.trans
          (congrArg (g '' ·) J.frontier_inside)
      have hAo : IsOpen A' := (Homeomorph.neg ℂ).isOpenMap _ J.open_inside
      have hcA : IsConnected A' := J.connected_inside.image g continuous_neg.continuousOn
      have hA' : A ⊆ A' := J.connected_inside.isPreconnected.subset_of_closure_inter_subset hAo
        ⟨0, hz, ⟨0, hz, neg_zero⟩⟩ (by
          rintro w ⟨hwcl, hwA⟩
          by_contra hw
          exact disjoint_left.mp hdis (hfront ▸ (hAo.frontier_eq.symm ▸ ⟨hwcl, hw⟩)) hwA)
      intro z hz'
      obtain ⟨w, hw, he⟩ := hA' hz'
      have hw' : w = -z := by simpa [g] using congrArg Neg.neg he
      exact hw' ▸ hw
    have hEq : (fun z : ℂ => -z) '' A = A := by
      refine subset_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hnegA z hz) ?_
      exact fun z hz => ⟨-z, hnegA z hz, neg_neg _⟩
    have heq : (fun z : ℂ => -z) '' range L = range L := by
      rw [← J.frontier_inside]
      change (Homeomorph.neg ℂ) '' frontier A = frontier A
      rw [(Homeomorph.neg ℂ).image_frontier A]
      change frontier ((fun z : ℂ => -z) '' A) = frontier A
      rw [hEq]
    obtain ⟨z, hz⟩ := hcL.nonempty
    exact disjoint_left.mp hneg (heq.symm ▸ hz) hz
  let q : ℂ → ℂ := fun z => z ^ 2
  let Q := q '' A
  have hq : Continuous q := continuous_id.pow 2
  have hQsub : Q ⊆ (range γ)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨t, ht⟩
    have heq : z ^ 2 = L t ^ 2 := ht.symm.trans (hL t).symm
    rcases square_eq_iff.mp heq with rfl | rfl
    · exact disjoint_left.mp J.inside_disjoint_trace hz ⟨t, rfl⟩
    · exact disjoint_left.mp hdis ⟨L t, ⟨t, rfl⟩, rfl⟩ hz
  have hQ : IsOpen Q := by
    obtain ⟨hm, _, hc⟩ := planarSquareCover.2.2.1
    have hA : IsOpen ((Subtype.val : puncturedPlane → ℂ) ⁻¹' A) :=
      J.open_inside.preimage continuous_subtype_val
    have heq : Q = Subtype.val '' (hm.restrict q puncturedPlane puncturedPlane ''
        ((Subtype.val : puncturedPlane → ℂ) ⁻¹' A)) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwp : w ∈ puncturedPlane := fun h => hAz (h ▸ hw)
        exact ⟨⟨q w, hm hwp⟩, ⟨⟨w, hwp⟩, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w.val, hw, rfl⟩
    rw [heq]
    exact puncturedPlane_open.isOpenEmbedding_subtypeVal.isOpenMap _ (hc.isOpenMap _ hA)
  have hQbd : Bornology.IsBounded Q :=
    ((J.bounded_inside.isCompact_closure.image hq).isBounded).subset (image_mono subset_closure)
  have hQf : frontier Q ⊆ range γ := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (isClosedMap_pow ℂ 2).closure_image_subset A hz.1
    have hwA : w ∉ A := fun h => (hQ.frontier_eq ▸ hz).2 ⟨w, h, rfl⟩
    have hwK := J.frontier_inside ▸ (J.open_inside.frontier_eq.symm ▸
      (show w ∈ closure A \ A from ⟨hw, hwA⟩))
    obtain ⟨t, rfl⟩ := hwK
    exact ⟨t, (hL t).symm⟩
  rw [← H.mem_inside_of_frontier_subset hQ
    (J.connected_inside.image q hq.continuousOn) hQbd hQsub hQf]
  rintro ⟨w, hw, hz⟩
  exact hAz (((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz) ▸ hw)

private theorem circleFactor {X : Type*} [TopologicalSpace X] (γ : C(I, X))
    (he : γ 1 = γ 0) :
    ∃ c : C(ParameterCircle, X), (∀ t : I, c (t.val : ParameterCircle) = γ t) ∧
      range c = range γ ∧
      ((∀ s t : I, s < t → γ s = γ t → s = 0 ∧ t = 1) → Injective c) := by
  let g := (closedPath γ he).extend
  have h01 : g 0 = g 1 := by simp [g]
  let c : C(ParameterCircle, X) :=
    ⟨AddCircle.liftIco 1 0 g, AddCircle.liftIco_zero_continuous h01 g.continuous.continuousOn⟩
  have hrep (a : I) (ha : a.val < 1) : c (a.val : ParameterCircle) = γ a := by
    change AddCircle.liftIco 1 0 g _ = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨a.property.1, ha⟩]
    exact (closedPath γ he).extend_apply a.property
  have hall (a : I) : c (a.val : ParameterCircle) = γ a := by
    rcases a.property.2.lt_or_eq with h | h
    · exact hrep a h
    · have h₀ := hrep 0 (by norm_num)
      have ha : a = 1 := Subtype.ext h
      subst a
      rw [he, ← h₀]
      change c ((1 : ℝ) : ParameterCircle) = c ((0 : ℝ) : ParameterCircle)
      rw [AddCircle.coe_period, AddCircle.coe_zero]
  have hnorm (z : ParameterCircle) :
      ∃ a : I, a.val < 1 ∧ (a.val : ParameterCircle) = z := by
    obtain ⟨a, ha, hz⟩ := AddCircle.eq_coe_Ico z
    exact ⟨⟨a, ha.1, ha.2.le⟩, ha.2, hz⟩
  refine ⟨c, hall, ?_, fun hs z w hzw => ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨a, _, ha⟩ := hnorm z
      exact ⟨a, ha ▸ (hall a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, hall a⟩
  · obtain ⟨a, ha, rfl⟩ := hnorm z
    obtain ⟨b, hb, rfl⟩ := hnorm w
    have heq := (hall a).symm.trans (hzw.trans (hall b))
    rcases lt_trichotomy a b with h | h | h
    · exact (hb.ne (congrArg Subtype.val (hs a b h heq).2)).elim
    · rw [h]
    · exact (ha.ne (congrArg Subtype.val (hs b a h heq.symm).2)).elim

open private chart_basis locallyPathConnected_of_basis from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover

private theorem compactConnectedEnvelope {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace X]
    {S E : Set X} (hS : IsCompact S) (hE : IsOpen E) (hcE : IsConnected E) (hSE : S ⊆ E)
    {a : X} (ha : a ∈ S) :
    ∃ G : Set X, IsCompact G ∧ IsConnected G ∧ S ⊆ G ∧ G ⊆ E := by
  classical
  obtain ⟨O, ho, hSO, hOE⟩ := hS.exists_isOpen_closure_subset (hE.mem_nhdsSet.mpr hSE)
  let W (x : S) := connectedComponentIn O x.val
  have hxW (x : S) : x.val ∈ W x := mem_connectedComponentIn (hSO x.property)
  have hWo (x : S) : IsOpen (W x) := ho.connectedComponentIn
  have hWc (x : S) : IsConnected (W x) :=
    isConnected_connectedComponentIn_iff.mpr (hSO x.property)
  obtain ⟨i, hi⟩ := hS.elim_finite_subcover W hWo (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  let F (x : S) : Set X := closure (W x)
  have hfsub (x : S) : F x ⊆ E :=
    (closure_mono (connectedComponentIn_subset O x.val)).trans hOE
  have hpath : ∀ x : S, JoinedIn E a x.val :=
    fun x => (hE.isConnected_iff_isPathConnected.mp hcE).joinedIn a (hSE ha) x.val (hSE x.property)
  choose p hp using hpath
  let K (x : S) : Set X := F x ∪ range (p x)
  have hK (x : S) : IsCompact (K x) := isClosed_closure.isCompact.union
    (isCompact_range (p x).continuous)
  have hKsub (x : S) : K x ⊆ E := union_subset (hfsub x) (range_subset_iff.mpr (hp x))
  have hKc (x : S) : IsConnected (K x) :=
    (hWc x).closure.union ⟨x.val, subset_closure (hxW x), 1, (p x).target⟩
      (isConnected_range (p x).continuous)
  have hak (x : S) : a ∈ K x := Or.inr ⟨0, (p x).source⟩
  let G := ⋃ x ∈ i, K x
  have haG : a ∈ G := by
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hi ha)
    obtain ⟨hx', -⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx', hak x⟩⟩
  refine ⟨G, i.finite_toSet.isCompact_biUnion (fun x _ => hK x), ?_, ?_, ?_⟩
  · obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp haG
    exact IsConnected.biUnion_of_reflTransGen ⟨x, hx⟩ (fun x _ => hKc x)
      (fun x hx y _ => Relation.ReflTransGen.single ⟨⟨a, hak x, hak y⟩, hx⟩)
  · intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hi hz)
    obtain ⟨hxi, hzx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxi, Or.inl (subset_closure hzx)⟩⟩
  · intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hz
    obtain ⟨_, hzx⟩ := mem_iUnion.mp hx
    exact hKsub x hzx

private theorem filled_region_contracts {K D E : Set ℂ} (H : JordanRegions K D E)
    {U : Set RiemannSphere} (hU : IsOpen U) (hi : sphereInfty ∉ U)
    (hFill : sphereFinite '' closure D ⊆ U) (γ : C(I, U)) (hγ : γ 1 = γ 0)
    (htrace : ∀ t, (γ t).val ∈ sphereFinite '' K) :
    (closedPath γ hγ).Homotopic (Path.refl (γ 0)) := by
  let X : Set RiemannSphere := (sphereFinite '' closure D)ᶜ
  let E' : Set RiemannSphere := sphereFinite '' E
  have hXopen : IsOpen X := ((H.bounded_inside.isCompact_closure.image
    OnePoint.continuous_coe).isClosed).isOpen_compl
  have hclD : closure D = Eᶜ :=
    (by
      rw [closure_eq_self_union_frontier, H.frontier_inside]
      ext z
      constructor
      · rintro (hd | hk) hE
        · exact disjoint_left.mp H.separated hd hE
        · exact disjoint_left.mp H.outside_disjoint_trace hE hk
      · intro hz
        by_cases hk : z ∈ K
        · exact Or.inr hk
        · have he := show z ∈ D ∪ E from H.exhaust.symm ▸ hk
          exact Or.inl (he.resolve_right hz))
  have hX : X = E' ∪ {sphereInfty} := by
    ext z
    induction z using OnePoint.rec with
    | infty => exact iff_of_true OnePoint.infty_notMem_image_coe (Or.inr rfl)
    | coe w =>
      change (sphereFinite w ∉ sphereFinite '' closure D) ↔
        sphereFinite w ∈ E' ∪ {sphereInfty}
      rw [hclD]
      simp only [E', mem_union, mem_singleton_iff,
        show sphereFinite w ≠ sphereInfty from OnePoint.coe_ne_infty w, or_false]
      constructor
      · intro h
        exact ⟨w, Classical.not_not.mp (fun hn => h ⟨w, hn, rfl⟩), rfl⟩
      · rintro ⟨v, hv, he⟩ ⟨u, hu, hu'⟩
        have hvw : v = w := OnePoint.coe_injective he
        have huw : u = w := OnePoint.coe_injective hu'
        exact hu ((hvw.trans huw.symm) ▸ hv)
  have hinf : sphereInfty ∈ closure E' := by
    rw [mem_closure_iff]
    intro O hO hOn
    have hc := (OnePoint.isOpen_iff_of_mem' hOn).mp hO |>.1
    by_contra h
    apply H.unbounded_outside (hc.isBounded.subset ?_)
    intro z hz
    exact fun hzO => h ⟨sphereFinite z, hzO, ⟨z, hz, rfl⟩⟩
  have hXc : IsConnected X := by
    rw [hX]
    exact (H.connected_outside.image sphereFinite OnePoint.continuous_coe.continuousOn).subset_closure
      subset_union_left (union_subset subset_closure (singleton_subset_iff.mpr hinf))
  let : LocallyPathConnectedSpace RiemannSphere :=
    locallyPathConnected_of_basis (chart_basis Cover.sphere_atlas)
  obtain ⟨G, hGc, hGconn, hUG, hGX⟩ := compactConnectedEnvelope
    hU.isClosed_compl.isCompact hXopen hXc (compl_subset_compl.mpr hFill) hi
  have hG_U : Gᶜ ⊆ U := by simpa only [compl_compl] using compl_subset_compl.mpr hUG
  have hγG (t : I) : (γ t).val ∈ Gᶜ := by
    intro h
    exact hGX h (image_mono (H.frontier_inside ▸ frontier_subset_closure) (htrace t))
  let V := connectedComponentIn Gᶜ (γ 0).val
  let : SimplyConnectedSpace V := (spherical_continuum_component G hGc hGconn _ (hγG 0)).2
  let Γ : C(I, RiemannSphere) := ⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩
  have hVγ : range Γ ⊆ V :=
    (isConnected_range Γ.continuous).isPreconnected.subset_connectedComponentIn
      ⟨0, rfl⟩ (range_subset_iff.mpr hγG)
  let δ : C(I, V) := ⟨fun t => ⟨Γ t, hVγ (mem_range_self t)⟩, Γ.continuous.subtype_mk _⟩
  have hδ : δ 1 = δ 0 := Subtype.ext (congrArg (fun z : U => z.val) hγ)
  let F : C(V, U) := ⟨Set.inclusion ((connectedComponentIn_subset _ _).trans hG_U),
    continuous_inclusion _⟩
  have hm (t : I) : F (δ t) = γ t := rfl
  have hnull := (SimplyConnectedSpace.paths_homotopic (closedPath δ hδ) (Path.refl (δ 0))).map F
  convert hnull using 1 <;> ext t <;> rfl

private theorem JordanRegions.image {K D E : Set ℂ} (H : JordanRegions K D E)
    (e : ℂ ≃ₜ ℂ) (he : Isometry e) :
    JordanRegions (e '' K) (e '' D) (e '' E) where
  open_inside := e.isOpenMap _ H.open_inside
  open_outside := e.isOpenMap _ H.open_outside
  connected_inside := H.connected_inside.image e e.continuous.continuousOn
  connected_outside := H.connected_outside.image e e.continuous.continuousOn
  bounded_inside := he.lipschitzWith.isBounded_image H.bounded_inside
  unbounded_outside := fun hb => H.unbounded_outside (by
    have h := he.antilipschitzWith.isBounded_preimage hb
    rwa [preimage_image_eq _ e.injective] at h)
  separated := H.separated.image (e.injective.injOn (s := univ)) (subset_univ _) (subset_univ _)
  exhaust := by rw [← image_union, H.exhaust, image_compl_eq e.bijective]
  frontier_inside := by rw [← e.image_frontier, H.frontier_inside]
  frontier_outside := by rw [← e.image_frontier, H.frontier_outside]

/-- A square cover detects a coincidence if every lift to its punctured
source separates some pair of coincident parameters. -/
private def DetectsCoincidence {U : Set RiemannSphere} (γ : C(I, U)) : Prop :=
  ∃ M : Mobius.Coefficients, Mobius.Regular M ∧ U ⊆ Mobius.mobiusMap M '' puncturedSphere ∧
    ∀ δ : C(I, puncturedSphere),
      (∀ t, Mobius.mobiusMap M (sphereSquare (δ t).val) = (γ t).val) →
      ∃ s t : I, s < t ∧ γ s = γ t ∧ δ s ≠ δ t

private theorem square_detects_simple {U : Set RiemannSphere} (γ : C(I, U))
    (hU : IsOpen U) (hO : HasThreeOmissions U) (hγ : γ 1 = γ 0)
    (hnon : ¬ (closedPath γ hγ).Homotopic (Path.refl (γ 0)))
    (hsimple : ∀ s t : I, s < t → γ s = γ t → s = 0 ∧ t = 1) :
    DetectsCoincidence γ := by
  obtain ⟨a, _, _, ha, _⟩ := hO
  obtain ⟨M, hM, hMa⟩ := mobius_sends_to_infty a
  let m := mobiusHomeomorph M hM
  obtain ⟨chart, hchart⟩ := exists_chartHomeomorph U ha M hM hMa
  let α : C(I, ℂ) :=
    ⟨fun t => (chart (γ t)).val, continuous_subtype_val.comp (chart.continuous.comp γ.continuous)⟩
  have hα : α 1 = α 0 := congrArg (fun u : U => (chart u).val) hγ
  have hαsimple (s t : I) (hst : s < t) (he : α s = α t) : s = 0 ∧ t = 1 :=
    hsimple s t hst (chart.injective (Subtype.ext he))
  obtain ⟨c, hc, hcr, hci⟩ := circleFactor α hα
  obtain ⟨D, E, H⟩ := continuousJordanRegions c (hci hαsimple)
  let U' := m '' U
  have hU'o : IsOpen U' := m.isOpenMap _ hU
  have hU'i : sphereInfty ∉ U' := by
    rintro ⟨v, hv, he⟩
    exact ha (m.injective (he.trans hMa.symm) ▸ hv)
  have htrace : sphereFinite '' range c ⊆ U' := by
    rw [hcr]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨(γ t).val, (γ t).property, (hchart (γ t)).symm⟩
  have hb : ∃ b ∈ D, sphereFinite b ∉ U' := by
    by_contra! h
    have hD : sphereFinite '' closure D ⊆ U' := by
      rw [closure_eq_self_union_frontier, H.frontier_inside, image_union]
      exact union_subset (fun _ ⟨b, hb, he⟩ => he ▸ h b hb) htrace
    let e : U ≃ₜ U' := m.image U
    let Γ : C(I, U') := ⟨e ∘ γ, e.continuous.comp γ.continuous⟩
    have hΓ : Γ 1 = Γ 0 := congrArg e hγ
    have htr (t : I) : (Γ t).val ∈ sphereFinite '' range c :=
      ⟨α t, hcr.symm ▸ mem_range_self t, hchart (γ t)⟩
    have hnull := filled_region_contracts H hU'o hU'i hD Γ hΓ htr
    exact lift_closed_path_noncontractible γ Γ ⟨e.symm, e.symm.continuous⟩
      (fun t => e.symm_apply_apply _) hγ hΓ hnon hnull
  obtain ⟨b, hbD, hb⟩ := hb
  let T : Mobius.Coefficients := !![1, b; 0, 1]
  have hT : Mobius.Regular T := by simp [T, Mobius.Regular, Matrix.det_fin_two]
  let N := Mobius.inverseCoefficients M * T
  have hN : Mobius.Regular N := Mobius.regular_mul _ _
    (Mobius.regular_inverseCoefficients M hM) hT
  have hNval (z : ℂ) :
      m (Mobius.mobiusMap N (sphereFinite z)) = sphereFinite (z + b) := by
    rw [show N = Mobius.inverseCoefficients M * T from rfl,
      Mobius.mobiusMap_mul _ _ (Mobius.regular_inverseCoefficients M hM) hT]
    change m (m.symm (Mobius.mobiusMap T (sphereFinite z))) = _
    rw [m.apply_symm_apply]
    simpa [T] using Mobius.mobiusMap_finite T z (by simp [T])
  have hsub : U ⊆ Mobius.mobiusMap N '' puncturedSphere := by
    intro u hu
    let z := (chart ⟨u, hu⟩).val
    have hz : z ≠ b := by
      intro h
      exact hb ⟨u, hu, (hchart ⟨u, hu⟩).symm.trans (congrArg sphereFinite h)⟩
    refine ⟨sphereFinite (z - b), ⟨z - b, sub_ne_zero.mpr hz, rfl⟩, m.injective ?_⟩
    rw [hNval, sub_add_cancel]
    exact hchart ⟨u, hu⟩
  refine ⟨N, hN, hsub, fun δ hd => ⟨0, 1, by norm_num [← Subtype.coe_lt_coe], hγ.symm, ?_⟩⟩
  intro hend
  let β : C(I, ℂ) := ⟨fun t => finiteCoordinate (δ t).val, by
    apply finiteCoordinate_holomorphicInCharts.2.1.comp_continuous
      (continuous_subtype_val.comp δ.continuous)
    intro t
    change (δ t).val ∈ finiteSphere
    obtain ⟨z, _, hz⟩ := (δ t).property
    rw [← hz]
    exact OnePoint.coe_ne_infty z⟩
  have hβ : β 1 = β 0 := congrArg (fun z : puncturedSphere => finiteCoordinate z.val) hend.symm
  obtain ⟨L, hL, _, _⟩ := circleFactor β hβ
  let e : ℂ ≃ₜ ℂ := Homeomorph.subRight b
  have he : Isometry e := Isometry.of_dist_eq fun x y => by
    change dist (x - b) (y - b) = dist x y
    simp
  let c' : C(ParameterCircle, ℂ) := ⟨e ∘ c, e.continuous.comp c.continuous⟩
  have H' : JordanRegions (range c') (e '' D) (e '' E) := by
    rw [show range c' = e '' range c from range_comp e c]
    exact H.image e he
  have hnonzero (t : ParameterCircle) : c' t ≠ 0 := by
    intro heq
    have heqb : c t = b := sub_eq_zero.mp heq
    exact disjoint_left.mp H.inside_disjoint_trace hbD ⟨t, heqb⟩
  have hroot (t : ParameterCircle) : L t ^ 2 = c' t := by
    obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico t
    let v : I := ⟨u, hu.1, hu.2.le⟩
    change L (v.val : ParameterCircle) ^ 2 = e (c (v.val : ParameterCircle))
    rw [hL v, hc v]
    have hfinite : sphereFinite (β v) = (δ v).val := by
      apply finiteChart.left_inv
      obtain ⟨z, _, hz⟩ := (δ v).property
      rw [← hz]
      exact OnePoint.coe_ne_infty z
    have hme := congrArg m (hd v)
    rw [← hfinite, sphereSquare_finite, hNval] at hme
    have hh : β v ^ 2 + b = α v := OnePoint.coe_injective (hme.trans (hchart (γ v)).symm)
    exact eq_sub_of_add_eq hh
  exact simple_circle_square_obstruction c' L (e.injective.comp (hci hαsimple))
    hnonzero hroot H' ⟨b, hbD, sub_self b⟩

private theorem convexComb_strictMono {s t : I} (hst : s < t) :
    StrictMono (Icc.convexComb s t) := by
  intro u v huv
  change (u : ℝ) < v at huv
  change (s : ℝ) < t at hst
  change (Icc.convexComb s t u : ℝ) < Icc.convexComb s t v
  simp only [Icc.coe_convexComb]
  nlinarith [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hst)]

private def spliceTime (s t u : I) : I :=
  if s = 0 then Icc.convexComb t 1 u
  else if t = 1 then Icc.convexComb 0 s u
  else if h : (u : ℝ) ≤ 1 / 2 then
    Icc.convexComb 0 s ⟨2 * u, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨u.2.1, h⟩⟩
  else
    Icc.convexComb t 1 ⟨2 * u - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, u.2.2⟩⟩

private theorem spliceTime_strictMono {s t : I} (hst : s < t) (hp : s ≠ 0 ∨ t ≠ 1) :
    StrictMono (spliceTime s t) := by
  intro u v huv
  by_cases hs : s = 0
  · have ht : t < 1 := lt_of_le_of_ne t.2.2 (hp.resolve_left (not_not.mpr hs))
    simpa only [spliceTime, ite_eq_left hs] using convexComb_strictMono ht huv
  · have hs' : 0 < s := lt_of_le_of_ne s.2.1 (Ne.symm hs)
    by_cases ht : t = 1
    · simpa only [spliceTime, ite_eq_right hs, ite_eq_left ht] using convexComb_strictMono hs' huv
    · change (u : ℝ) < v at huv
      simp only [spliceTime, ite_eq_right hs, ite_eq_right ht]
      split_ifs with hu hv hv
      · apply convexComb_strictMono hs'
        change 2 * (u : ℝ) < 2 * v
        linarith
      · exact lt_of_le_of_lt (Icc.convexComb_le s.2.1 _)
          (hst.trans_le (Icc.le_convexComb t.2.2 _))
      · exfalso
        linarith
      · apply convexComb_strictMono (lt_of_le_of_ne t.2.2 ht)
        change 2 * (u : ℝ) - 1 < 2 * v - 1
        linarith

private theorem spliceTime_missing {s t : I} (hst : s < t) :
    (s, t) ∉ range (fun st : I × I => (spliceTime s t st.1, spliceTime s t st.2)) := by
  rintro ⟨⟨u, v⟩, he⟩
  have hu : spliceTime s t u = s := congrArg Prod.fst he
  have hv : spliceTime s t v = t := congrArg Prod.snd he
  by_cases hs : s = 0
  · simp only [spliceTime, ite_eq_left hs] at hu
    exact hst.not_ge (hu ▸ Icc.le_convexComb t.2.2 u)
  · by_cases ht : t = 1
    · simp only [spliceTime, ite_eq_right hs, ite_eq_left ht] at hv
      exact hst.not_ge (hv ▸ Icc.convexComb_le s.2.1 v)
    · simp only [spliceTime, ite_eq_right hs, ite_eq_right ht] at hv
      split_ifs at hv with h
      · exact hst.not_ge (hv ▸ Icc.convexComb_le s.2.1 _)
      · have heq := (Icc.convexComb_zero t 1).trans hv.symm
        have hz := (convexComb_strictMono (lt_of_le_of_ne t.2.2 ht)).injective heq
        have hz' := congrArg Subtype.val hz
        change (0 : ℝ) = 2 * (v : ℝ) - 1 at hz'
        linarith

private def splicePath {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t : I) (he : p s = p t) : Path x y :=
  if hs : s = 0 then (p.subpath t 1).cast (p.source.symm.trans ((congrArg p hs).symm.trans he))
    p.target.symm
  else if ht : t = 1 then (p.subpath 0 s).cast p.source.symm
    (p.target.symm.trans ((congrArg p ht).symm.trans he.symm))
  else ((p.subpath 0 s).cast p.source.symm rfl).trans
    ((p.subpath t 1).cast he p.target.symm)

private theorem splicePath_apply {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t : I) (he : p s = p t) (u : I) :
    splicePath p s t he u = p (spliceTime s t u) := by
  by_cases hs : s = 0
  · rw [splicePath, dite_eq_left hs, spliceTime, ite_eq_left hs]
    rfl
  · by_cases ht : t = 1
    · rw [splicePath, dite_eq_right hs, dite_eq_left ht, spliceTime, ite_eq_right hs, ite_eq_left ht]
      rfl
    · rw [splicePath, dite_eq_right hs, dite_eq_right ht, spliceTime, ite_eq_right hs, ite_eq_right ht, Path.trans_apply]
      split_ifs <;> rfl

private theorem splicePath_homotopic {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t : I) (he : p s = p t)
    (hn : ((p.subpath s t).cast rfl he).Homotopic (Path.refl (p s))) :
    p.Homotopic (splicePath p s t he) := by
  let A := (p.subpath 0 s).cast p.source.symm rfl
  let B := (p.subpath t 1).cast he p.target.symm
  have hab : p.Homotopic (A.trans B) := by
    let C := (p.subpath s t).cast rfl he
    have hp : ((A.trans C).trans B).Homotopic p := by
      have h₁ := (Path.Homotopic.subpath_trans_subpath p 0 s t).pathCast p.source.symm he
      have h₂ := (Path.Homotopic.subpath_trans_subpath p 0 t 1).pathCast p.source.symm p.target.symm
      have h₃ := h₁.hcomp (Path.Homotopic.refl B)
      have heq : (p.subpath 0 1).cast p.source.symm p.target.symm = p := by
        ext u
        simp [Path.subpath_zero_one]
      rw [heq] at h₂
      exact h₃.trans h₂
    exact hp.symm.trans
      (((Path.Homotopic.refl A).hcomp hn).hcomp (Path.Homotopic.refl B) |>.trans
        ((Path.Homotopic.trans_refl A).hcomp (Path.Homotopic.refl B)))
  refine hab.trans ?_
  unfold splicePath
  split_ifs with hs ht
  · let hx : x = p s := p.source.symm.trans (congrArg p hs).symm
    let B' := B.cast hx rfl
    have hA : A.cast rfl hx = Path.refl x := by
      subst s
      ext u
      simp [A, Path.subpath_self]
    have hAB : A.trans B = (A.cast rfl hx).trans B' := by
      ext u
      simp [B', Path.trans_apply]
    rw [hAB, hA]
    exact Path.Homotopic.refl_trans B'
  · let hy : y = p s := p.target.symm.trans ((congrArg p ht).symm.trans he.symm)
    let A' := A.cast rfl hy
    have hB : B.cast hy rfl = Path.refl y := by
      subst t
      ext u
      simpa only [B, Path.cast_coe, Path.subpath_self, Path.refl_apply] using p.target
    have hAB : A.trans B = A'.trans (B.cast hy rfl) := by
      ext u
      simp [A', Path.trans_apply]
    rw [hAB, hB]
    exact Path.Homotopic.trans_refl A'
  · exact Path.Homotopic.refl _

private theorem reparam_coincidences_decrease {X : Type*} {γ q : I → X} {τ : I → I}
    (hτ : StrictMono τ) (h : ∀ u, q u = γ (τ u))
    (hfin : (coincidences γ).Finite) {s t : I}
    (hst : s < t) (he : γ s = γ t)
    (hmiss : (s, t) ∉ range (fun st : I × I => (τ st.1, τ st.2))) :
    (coincidences q).Finite ∧ (coincidences q).ncard < (coincidences γ).ncard := by
  let f : I × I → I × I := fun st => (τ st.1, τ st.2)
  have hfi : Injective f := fun a b e => Prod.ext
    (hτ.injective (congrArg Prod.fst e)) (hτ.injective (congrArg Prod.snd e))
  have hfsub : coincidences q ⊆ f ⁻¹' coincidences γ := by
    rintro ⟨u, v⟩ ⟨huv, heq⟩
    exact ⟨hτ huv, (h u).symm.trans (heq.trans (h v))⟩
  have hsub : f '' coincidences q ⊆ coincidences γ :=
    image_subset_iff.mpr hfsub
  have hss := (Set.ssubset_iff_of_subset hsub).mpr
    ⟨(s, t), ⟨hst, he⟩, fun hz => hmiss (image_subset_range f _ hz)⟩
  have hcard := Set.ncard_lt_ncard hss hfin
  rw [Set.ncard_image_of_injective _ hfi] at hcard
  exact ⟨(hfin.preimage hfi.injOn).subset hfsub, hcard⟩

private theorem not_homotopic_of_closedPath {X : Type*} [TopologicalSpace X]
    {x : X} (p : Path x x) (h : ¬ p.Homotopic (Path.refl x)) :
    ¬ (closedPath p.toContinuousMap (p.target.trans p.source.symm)).Homotopic
      (Path.refl (p.toContinuousMap 0)) := by
  intro hnull
  apply h
  have hc := hnull.pathCast p.source.symm p.source.symm
  convert hc using 1 <;> ext t
  · rfl
  · exact p.source.symm

private theorem square_detects_finite_loop
    {U : Set RiemannSphere} (hU : IsOpen U) (hO : HasThreeOmissions U)
    {x : U} (p : Path x x) (hn : ¬ p.Homotopic (Path.refl x))
    (hfin : (coincidences p).Finite) :
    DetectsCoincidence p.toContinuousMap := by
  generalize hncard : (coincidences p).ncard = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hs : ∀ s t : I, s < t → p s = p t → s = 0 ∧ t = 1
    · exact square_detects_simple p.toContinuousMap hU hO
        (p.target.trans p.source.symm) (not_homotopic_of_closedPath p hn) hs
    · push Not at hs
      obtain ⟨s, t, hst, he, hends⟩ := hs
      have hproper : s ≠ 0 ∨ t ≠ 1 := by tauto
      let q := (p.subpath s t).cast rfl he
      by_cases hq : q.Homotopic (Path.refl (p s))
      · let r := splicePath p s t he
        have hr : ¬ r.Homotopic (Path.refl x) := fun h =>
          hn ((splicePath_homotopic p s t he hq).trans h)
        obtain ⟨hfin', hcard⟩ := reparam_coincidences_decrease
          (spliceTime_strictMono hst hproper) (splicePath_apply p s t he) hfin
          hst he (spliceTime_missing hst)
        rw [hncard] at hcard
        obtain ⟨M, hM, hsub, hdetect⟩ := ih _ hcard r hr hfin' rfl
        refine ⟨M, hM, hsub, fun δ hd => ?_⟩
        by_cases hδ : δ s = δ t
        · let P : Path (δ 0) (δ 1) := ⟨δ, rfl, rfl⟩
          let d := splicePath P s t hδ
          have hcomp (u : I) : Mobius.mobiusMap M (sphereSquare (d u).val) = (r u).val := by
            rw [splicePath_apply P s t hδ u, splicePath_apply p s t he u]
            exact hd _
          obtain ⟨u, v, huv, hrEQ, hδNE⟩ := hdetect d.toContinuousMap hcomp
          refine ⟨spliceTime s t u, spliceTime s t v, spliceTime_strictMono hst hproper huv, ?_, ?_⟩
          · simpa only [r, Path.coe_toContinuousMap, splicePath_apply] using hrEQ
          · change d u ≠ d v at hδNE
            rw [show d u = P (spliceTime s t u) from splicePath_apply P s t hδ u,
              show d v = P (spliceTime s t v) from splicePath_apply P s t hδ v] at hδNE
            exact hδNE
        · exact ⟨s, t, hst, he, hδ⟩
      · let τ := Icc.convexComb s t
        have hmiss : ((0 : I), (1 : I)) ∉ range (fun st : I × I => (τ st.1, τ st.2)) := by
          rintro ⟨⟨u, v⟩, heq⟩
          have hsu := Icc.le_convexComb hst.le u
          have htv := Icc.convexComb_le hst.le v
          have hu : τ u = 0 := congrArg Prod.fst heq
          have hv : τ v = 1 := congrArg Prod.snd heq
          have h0 : s = 0 := le_antisymm (hu ▸ hsu) s.2.1
          have h1 : t = 1 := le_antisymm t.2.2 (hv ▸ htv)
          exact hproper.elim (fun h => h h0) (fun h => h h1)
        have h01 : (0 : I) < 1 := by norm_num [← Subtype.coe_lt_coe]
        obtain ⟨hfin', hcard⟩ := reparam_coincidences_decrease
          (convexComb_strictMono hst) (show ∀ u, q u = p (τ u) from fun _ => rfl)
          hfin h01 (p.source.trans p.target.symm) hmiss
        rw [hncard] at hcard
        obtain ⟨M, hM, hsub, hdetect⟩ := ih _ hcard q hq hfin' rfl
        refine ⟨M, hM, hsub, fun δ hd => ?_⟩
        let d : C(I, puncturedSphere) :=
          ⟨δ ∘ τ, δ.continuous.comp (Icc.continuous_convexComb s t)⟩
        obtain ⟨u, v, huv, heq, hne⟩ := hdetect d (fun w => hd (τ w))
        exact ⟨τ u, τ v, convexComb_strictMono hst huv, heq, hne⟩

private theorem decreasing_cover_lift
    {U : Set RiemannSphere} (γ : C(I, U)) (ho : IsOpen U) (hc : IsConnected U)
    (hm : HasThreeOmissions U) (hγ : γ 1 = γ 0)
    (hn : ¬ (closedPath γ hγ).Homotopic (Path.refl (γ 0)))
    (hfin : (coincidences γ).Finite) :
    ∃ (V : Set RiemannSphere) (δ : C(I, V)) (f : RiemannSphere → RiemannSphere),
      IsOpen V ∧ IsConnected V ∧ HasThreeOmissions V ∧ SphereHolomorphicCover V U f ∧
      (∀ t, f (δ t).val = (γ t).val) ∧ ∃ s t : I, s < t ∧ γ s = γ t ∧ δ s ≠ δ t := by
  obtain ⟨M, hM, hsub, hdetect⟩ := square_detects_finite_loop ho hm (closedPath γ hγ) hn hfin
  let f := Mobius.mobiusMap M ∘ sphereSquare
  let O := Mobius.mobiusMap M '' puncturedSphere
  obtain ⟨hmaps, hsurj, _⟩ := (sphereSquare_then_mobius M hM).2.2.1
  obtain ⟨e, he⟩ := hsurj (⟨(γ 0).val, hsub (γ 0).property⟩ : O)
  have hef : f e.val = (γ 0).val := congrArg (fun z : O => z.val) he
  have heU : f e.val ∈ U := hef.symm ▸ (γ 0).property
  obtain ⟨V, hVo, hVc, hVm, heV, hVsub, hcov⟩ :=
    mobius_square_component M hM ho hc hsub hm e.property heU
  obtain ⟨hmap, _, hcover⟩ := hcov.2.2.1
  obtain ⟨δ, ⟨_, hd⟩, _⟩ := Cover.path_lifting hcover γ ⟨e.val, heV⟩ (Subtype.ext hef)
  have hd' (t : I) : f (δ t).val = (γ t).val :=
    congrArg (fun z : U => z.val) (congrFun hd t)
  let L : C(I, puncturedSphere) := ⟨Set.inclusion hVsub ∘ δ,
    (continuous_inclusion hVsub).comp δ.continuous⟩
  obtain ⟨s, t, hs, heq, hne⟩ := hdetect L hd'
  exact ⟨V, δ, f, hVo, hVc, hVm, hcov, hd', s, t, hs, heq, fun h => hne
    (congrArg (Set.inclusion hVsub) h)⟩

end YeChenExp.OpenLoop

namespace YeChenExp

open Specs.YeChenExp.OpenLoop

theorem openPolygonLoop : openPolygonLoop_type := by
  intro U hU hc hO a ha M hM hMa x p hn y r n v hpr h3 hr hv
  exact OpenLoop.tower_of_decreasing_lifts OpenLoop.decreasing_cover_lift
    p.toContinuousMap hU hc hO (p.target.trans p.source.symm)
    (OpenLoop.not_homotopic_of_closedPath p hn)
    (OpenLoop.finitePolygonCoincidences p r (by omega) hpr hr hv)

end YeChenExp
