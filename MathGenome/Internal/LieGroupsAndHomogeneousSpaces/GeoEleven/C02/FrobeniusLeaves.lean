import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.DistributionBridge
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.FrobeniusLeaves
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FrobeniusTheorem
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Set
open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
open SmoothManifolds.BundleOperationsData SmoothManifolds.DistributionData
open SmoothManifolds.MapData SmoothManifolds.DifferentialData
open Specs.GeoEleven.FrobeniusLeaves

set_option linter.style.haveILetI false

namespace GeoEleven.FrobeniusLeaves

universe u v
variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n k : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}
  {C : CotangentBundle S}

local notation "IE" => 𝓘(ℝ, E)

private theorem differential_comparison {N : Type v} [TopologicalSpace N]
    [ChartedSpace (Euclidean k) N] [IsManifold 𝓘(ℝ, Euclidean k) ∞ N]
    {T : SmoothManifolds.AtlasData.SmoothManifold k .euclidean N}
    (hS : GenomeAtlas.Matches a S)
    (hT : GenomeAtlas.Matches (ContinuousLinearEquiv.refl ℝ (Euclidean k)) T)
    (D : SmoothDistribution C k)
    (L : ∀ x : M, TangentSpace IE x ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S x)
    (hL : ∀ x, GenomeTangent.Evaluates x (L x))
    (f : N → M) (hf : IsSmoothMap T S f) (x : N)
    (df : SmoothManifolds.TangentData.TangentSpace T x →ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace S (f x))
    (hdf : IsDifferential T S f x df) :
    (Function.Injective df ∧ LinearMap.range df = D.fiber (f x)) ↔
    (Function.Injective (mfderiv 𝓘(ℝ, Euclidean k) IE f x) ∧
      LinearMap.range (mfderiv 𝓘(ℝ, Euclidean k) IE f x).toLinearMap =
        (D.fiber (f x)).comap (L (f x)).toLinearMap) := by
  let b := ContinuousLinearEquiv.refl ℝ (Euclidean k)
  obtain ⟨K, hK, _⟩ := GenomeTangent.fiberComparison b T hT
  have hfm := (GenomeAtlas.smoothMaps hT hS f).1.mpr hf
  have heq := GenomeTangent.naturality b a T S hT hS K L hK hL f hfm x df hdf
  let d := mfderiv 𝓘(ℝ, Euclidean k) IE f x
  constructor
  · rintro ⟨hi, hr⟩
    refine ⟨fun y z hyz => (K x).injective (hi ?_), ?_⟩
    · rw [heq y, heq z, hyz]
    · ext y
      change (∃ z, d z = y) ↔ L (f x) y ∈ D.fiber (f x)
      rw [← hr]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨K x z, heq z⟩
      · rintro ⟨z, hz⟩
        obtain ⟨w, rfl⟩ := (K x).surjective z
        exact ⟨w, (L (f x)).injective ((heq w).symm.trans hz)⟩
  · rintro ⟨hi, hr⟩
    refine ⟨?_, ?_⟩
    · intro y z hyz
      obtain ⟨y, rfl⟩ := (K x).surjective y
      obtain ⟨z, rfl⟩ := (K x).surjective z
      rw [heq y, heq z] at hyz
      exact congrArg (K x) (hi ((L (f x)).injective hyz))
    · ext y
      obtain ⟨y, rfl⟩ := (L (f x)).surjective y
      change (∃ z, df z = L (f x) y) ↔ L (f x) y ∈ D.fiber (f x)
      change _ ↔ y ∈ (D.fiber (f x)).comap (L (f x)).toLinearMap
      rw [← hr]
      change (∃ z, df z = L (f x) y) ↔ ∃ z, d z = y
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨w, rfl⟩ := (K x).surjective z
        exact ⟨w, (L (f x)).injective ((heq w).symm.trans hz)⟩
      · rintro ⟨z, rfl⟩
        exact ⟨K x z, heq z⟩

theorem existsLeaves : existsLeavesType.{u,v} := by
  intro E M _ _ _ _ _ n k a S hS C B D hD L hL
  obtain ⟨_, A, hA, hcover, hpartition, _, _, hleaves⟩ :=
    (Geo06.FrobeniusTheorem.frobenius.{v,v} D B).2.2.2 hD
  refine ⟨A, hA, hcover, hpartition, ?_⟩
  intro p
  obtain ⟨T, hconn, hbasis, hcharts, hinc, hfactor, _, _⟩ := hleaves p
  letI := leafTopology A k p
  let b := ContinuousLinearEquiv.refl ℝ (Euclidean k)
  obtain ⟨cs, hs, hT⟩ := GenomeAtlas.fromGenome b T
  letI := cs
  letI := hs
  refine ⟨⟨T, cs, hs, hT, hconn, hbasis, hcharts, ?_, ?_⟩⟩
  · let f : leafSet A k p → M := Subtype.val
    have hf : IsSmoothMap T S f := hinc.1
    refine ⟨(GenomeAtlas.smoothMaps hT hS f).1.mpr hf, ?_⟩
    obtain ⟨J, hJ, hr⟩ := hinc.2.2.2
    intro x
    exact (differential_comparison hS hT D L hL f hf x (J x) (hJ x)).mp
      ⟨SmoothManifolds.GlobalLeaves.differential_injective T S f hf hinc.2.1 x (J x) (hJ x), hr x⟩
  · intro N _ _ _ _ _ _ f hf x₀ hx₀
    obtain ⟨R, hR⟩ := GenomeAtlas.toGenome (M := N) b
    have hfG := (GenomeAtlas.smoothMaps hR hS f).1.mp hf.1
    have hfInt : Specs.Geo06.DistributionInvolutivity.IsIntegralImmersion
        D R.smoothStructure.val f := by
      apply (Geo06.DistributionInvolutivity.smooth_integral_immersion_iff R D f hfG).mpr
      intro x
      exact (differential_comparison hS hR D L hL f hfG x _
        (Geo06.TangentDifferential.differential_spec R S f hfG x)).mpr (hf.2 x)
    obtain ⟨g, hg, _⟩ := hfactor f hfInt x₀ hx₀
    refine ⟨g, ⟨hg.1, (GenomeAtlas.smoothMaps hR hT g).1.mpr ?_⟩, ?_⟩
    · exact (hg.2.2.2 ⊤ ⊤ R.smoothStructure.property.1 le_top le_rfl hfG).1
    · intro g' hg'
      exact funext fun x => Subtype.ext ((hg'.1 x).trans (hg.1 x).symm)

theorem plaqueChart : plaqueChartType.{u,v} := by
  intro E M _ _ _ _ n k P A p L
  letI := leafTopology A k p
  letI := L.charts
  intro e he z hz
  obtain ⟨hk, d, hd, hs, hcoord⟩ := L.plaqueCharts e he z hz
  rw [L.atlasMatches] at hd
  obtain ⟨c, hc, rfl⟩ := hd
  exact ⟨hk, c, hc, hs, hcoord⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem integralImmersion_comp {N : Type v} [TopologicalSpace N]
    [ChartedSpace (Euclidean k) N]
    {P : (x : M) → Submodule ℝ (TangentSpace IE x)}
    {i : N → M} (hi : IntegralImmersion (k := k) P i)
    (f : M ≃ₘ⟮IE, IE⟯ M)
    (hf : ∀ x, (P x).map (mfderiv IE IE f x).toLinearMap = P (f x)) :
    IntegralImmersion (k := k) P (f ∘ i) := by
  refine ⟨f.contMDiff.comp hi.1, fun x => ?_⟩
  have hd' : Function.Injective (mfderiv IE IE f (i x)) := by
    rw [← f.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (f.mfderivToContinuousLinearEquiv (by simp) (i x)).injective
  have hc := mfderiv_comp x (f.mdifferentiable (by simp) (i x))
    (hi.1.mdifferentiable (by simp) x)
  rw [hc]
  refine ⟨hd'.comp (hi.2 x).1, ?_⟩
  change LinearMap.range ((mfderiv IE IE f (i x)).toLinearMap.comp
    (mfderiv 𝓘(ℝ, Euclidean k) IE i x).toLinearMap) = P (f (i x))
  rw [LinearMap.range_comp, (hi.2 x).2, hf]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem inverse_preserves {P : (x : M) → Submodule ℝ (TangentSpace IE x)}
    (f : M ≃ₘ⟮IE, IE⟯ M)
    (hf : ∀ x, (P x).map (mfderiv IE IE f x).toLinearMap = P (f x))
    (x : M) :
    (P x).map (mfderiv IE IE f.symm x).toLinearMap = P (f.symm x) := by
  have hid : (f.symm : M → M) ∘ f = id := funext f.symm_apply_apply
  have hc (y : M) : (mfderiv IE IE f.symm (f y)).toLinearMap.comp
      (mfderiv IE IE f y).toLinearMap = LinearMap.id := by
    have hh := mfderiv_comp y (f.symm.mdifferentiable (by simp) (f y))
      (f.mdifferentiable (by simp) y)
    rw [hid, mfderiv_id] at hh
    exact congrArg ContinuousLinearMap.toLinearMap hh.symm
  have h (y : M) : (P (f y)).map (mfderiv IE IE f.symm (f y)).toLinearMap = P y := by
    rw [← hf y, ← Submodule.map_comp, hc y]
    exact Submodule.map_id _
  let F (z : M) : Submodule ℝ E := (P z).map (mfderiv IE IE f.symm z).toLinearMap
  have hfx : F (f (f.symm x)) = (P (f.symm x) : Submodule ℝ E) := h (f.symm x)
  exact (congrArg F (f.apply_symm_apply x).symm).trans hfx

theorem leafDiffeomorph : leafDiffeomorphType.{u,v} := by
  intro E M _ _ _ _ _ n k P A cover leaves f hf p
  letI := leafTopology A k p
  letI := (leaves p).charts
  letI := (leaves p).smooth
  letI := (leaves p).connected
  letI := (leaves p).genome.topologicalManifold.hausdorff
  letI := (leaves p).genome.topologicalManifold.secondCountable
  letI := leafTopology A k (f p)
  letI := (leaves (f p)).charts
  letI := (leaves (f p)).smooth
  letI := (leaves (f p)).connected
  letI := (leaves (f p)).genome.topologicalManifold.hausdorff
  letI := (leaves (f p)).genome.topologicalManifold.secondCountable
  let x₀ : leafSet A k p := ⟨p, cover p⟩
  let y₀ : leafSet A k (f p) := ⟨f p, cover (f p)⟩
  obtain ⟨g, hg, _⟩ := (leaves (f p)).factor (f ∘ Subtype.val)
    (integralImmersion_comp (leaves p).inclusion f hf) x₀ (cover (f p))
  have hy : (f.symm ∘ (Subtype.val : leafSet A k (f p) → M)) y₀ ∈ leafSet A k p := by
    simpa [y₀] using cover p
  obtain ⟨h, hh, _⟩ := (leaves p).factor (f.symm ∘ Subtype.val)
    (integralImmersion_comp (leaves (f p)).inclusion f.symm (inverse_preserves f hf)) y₀ hy
  let e : leafSet A k p ≃ leafSet A k (f p) :=
    { toFun := g
      invFun := h
      left_inv := fun x => Subtype.ext (by rw [hh.1, Function.comp_apply, hg.1,
        Function.comp_apply, f.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by rw [hg.1, Function.comp_apply, hh.1,
        Function.comp_apply, f.apply_symm_apply]) }
  exact ⟨⟨e, hg.2, hh.2⟩, hg.1⟩

end GeoEleven.FrobeniusLeaves
