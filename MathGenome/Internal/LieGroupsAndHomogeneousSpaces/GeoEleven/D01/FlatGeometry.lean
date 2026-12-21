import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FlatGeometry
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HopfRinow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TotallyGeodesicCurvature
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold

namespace GeoEleven.FlatGeometry

open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.FlatGeometry
  Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.TotallyGeodesicCurvature

open private exponential_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic

section

variable {E F : Type*} {M N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local notation "IE" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem image_exponential_endpoint
    {C : AffineConnectionValue (M := M) IE} {D : AffineConnectionValue (M := N) IF}
    {i : M → N} (hi : TotallyGeodesicValue C D i)
    {γ : ℝ → M} {V : (t : ℝ) → TangentSpace IE (γ t)}
    (hg : IsGeodesicOnValue C γ V univ)
    {p : M} {v : TangentSpace IE p} (hinit : HasGeodesicInitialDataValue γ V p v) :
    GeodesicExponentialAtValue D (i p) (mfderiv IE IF i p v) (i (γ 1)) := by
  refine ⟨univ, i ∘ γ, fun t => mfderiv IE IF i (γ t) (V t),
    isOpen_univ, ordConnected_univ, mem_univ 0, mem_univ 1,
    hi γ V univ isOpen_univ hg, ?_, rfl⟩
  exact congrArg (fun w : TangentBundle IE M =>
    (⟨i w.proj, mfderiv IE IF i w.proj w.2⟩ : TangentBundle IF N)) hinit

variable [T2Space N] [SecondCountableTopology N]

private theorem exp_eq_of_endpoint
    (D : AffineConnectionValue (M := N) IF)
    (p : N) (v : geodesicExpDomainValue D p) {q : N}
    (hq : GeodesicExponentialAtValue D p v q) :
    geodesicExpValue D p v = q := by
  obtain ⟨family, hfamily, _⟩ := GeodesicBasic.family_exists D
  have h := exponential_iff D family hfamily p v
  exact (((h _).mp (Classical.choose_spec v.property)).2).symm.trans ((h q).mp hq).2

end

theorem range_eq_exp_tangent : range_eq_exp_tangentType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC _ hg _ i _ _ hi p
  let T := LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p).toLinearMap
  change ∃ hdom : ∀ v : T, (v : TangentSpace 𝓘(ℝ, F) (i p)) ∈ geodesicExpDomainValue D (i p),
    range i = range (fun v : T => geodesicExpValue D (i p) ⟨v, hdom v⟩)
  have hcomplete := (HopfRinow.hopfRinow g C hC).1.mp hg
  have hreach (v : T) :
      ∃ q ∈ range i, GeodesicExponentialAtValue D (i p) v q := by
    obtain ⟨w, hw⟩ := v.property
    obtain ⟨γ, V, hγ, hinit⟩ := hcomplete p w
    refine ⟨i (γ 1), mem_range_self _, ?_⟩
    rw [← hw]
    exact image_exponential_endpoint hi hγ hinit
  let hdom (v : T) : (v : TangentSpace 𝓘(ℝ, F) (i p)) ∈ geodesicExpDomainValue D (i p) := by
    obtain ⟨q, _, hq⟩ := hreach v
    exact ⟨q, hq⟩
  refine ⟨hdom, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨γ, V, hγ, hzero, hone, _⟩ := HopfRinow.minimizingGeodesic g C hC hg p q
    have hstart : ∃ w : TangentSpace 𝓘(ℝ, E) p, HasGeodesicInitialDataValue γ V p w := by
      subst p
      exact ⟨V 0, rfl⟩
    obtain ⟨w, hw⟩ := hstart
    let v : T := ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p w, ⟨w, rfl⟩⟩
    have hend := image_exponential_endpoint hi hγ hw
    exact ⟨v, (exp_eq_of_endpoint D (i p) ⟨v, hdom v⟩ hend).trans (congrArg i hone)⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨q, hq, hend⟩ := hreach v
    change geodesicExpValue D (i p) ⟨v, hdom v⟩ ∈ range i
    rwa [exp_eq_of_endpoint D (i p) ⟨v, hdom v⟩ hend]

theorem sectionalCurvature_eq_zero : sectionalCurvature_eq_zeroType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD i hi hmetric hTG
    R R' hR hR' hflat p x y hx hy hxy
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcurv⟩ :=
    TotallyGeodesicCurvature.immersion g h C D hC hD i hi.1.1 hi.1.2 hmetric
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  have hzero := (hcurv hTG R R' hR hR' p v w w).symm
  rw [hflat p, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero] at hzero
  simp only [sectionalCurvatureValue, curvatureFormValue, ContinuousLinearMap.coe_coe, hzero,
    map_zero, zero_apply, zero_div]

end GeoEleven.FlatGeometry
