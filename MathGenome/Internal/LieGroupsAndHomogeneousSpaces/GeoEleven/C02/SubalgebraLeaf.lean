import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.TangentFactorization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TranslationCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.SubalgebraLeaf

open Set
open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
open SmoothManifolds.BundleOperationsData SmoothManifolds.DistributionData
open SmoothManifolds.FrobeniusData

namespace GeoEleven.SubalgebraLeaf

open Specs.GeoEleven.SubalgebraLeaf

universe u v

noncomputable abbrev plane : planeType.{u,v} := @planeValue

section

variable {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

local notation "GI" => 𝓘(ℝ, E)

private theorem plane_one (h : Submodule ℝ (GroupLieAlgebra GI G)) :
    plane h (1 : G) = h := by
  change h.map (mfderiv GI GI ((1 : G) * ·) (1 : G)).toLinearMap = h
  rw [show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
  exact Submodule.map_id h

variable [LieGroup 𝓘(ℝ, E) ∞ G]

set_option backward.isDefEq.respectTransparency false in
private theorem plane_map_mul_left (h : Submodule ℝ (GroupLieAlgebra GI G)) (a x : G) :
    (plane h x).map (mfderiv GI GI (a * ·) x).toLinearMap = plane h (a * x) := by
  change (h.map (mfderiv GI GI (x * ·) (1 : G)).toLinearMap).map
    (mfderiv GI GI (a * ·) x).toLinearMap =
      h.map (mfderiv GI GI ((a * x) * ·) (1 : G)).toLinearMap
  rw [← Submodule.map_comp]
  congr 1
  ext v
  change mfderiv GI GI (a * ·) x (mfderiv GI GI (x * ·) 1 v) =
    mfderiv GI GI ((a * x) * ·) 1 v
  have hcomp : (fun y : G => (a * x) * y) = (a * ·) ∘ (x * ·) :=
    funext (mul_assoc a x)
  rw [hcomp]
  have hd (g y : G) : MDifferentiableAt GI GI (g * ·) y :=
    (contMDiff_mul_left (I := GI) (n := ∞)).mdifferentiableAt (by simp)
  exact (mfderiv_comp_apply_of_eq (1 : G) (hd a x) (hd x 1) (mul_one x) v).symm

end

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem existsSubalgebraLeaf : existsSubalgebraLeafType.{u,v} := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ I h k
  letI : LieRing (GroupLieAlgebra I G) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ (GroupLieAlgebra I G) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    tangentSpace_finiteDimensional (I := I) (1 : G)
  letI : FiniteDimensional ℝ h :=
    FiniteDimensional.of_injective (V₂ := GroupLieAlgebra I G) h.toSubmodule.subtype h.toSubmodule.injective_subtype
  let b : Module.Basis (Fin k) ℝ h := Module.finBasis ℝ h
  let T (g : G) : h →ₗ[ℝ] TangentSpace I g :=
    (mfderiv I I (g * ·) (1 : G)).toLinearMap.comp h.toSubmodule.subtype
  let X (i : Fin k) (g : G) : TangentSpace I g := T g (b i)
  have hT (g : G) : LinearMap.range (T g) = plane h.toSubmodule g := by
    change LinearMap.range ((mfderiv I I (g * ·) (1 : G)).toLinearMap.comp
      h.toSubmodule.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have hspan (g : G) :
      Submodule.span ℝ (range fun i => X i g) = plane h.toSubmodule g := by
    rw [← hT g, ← Submodule.map_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  have hsmooth (i : Fin k) : Specs.GeoEleven.Fields.SmoothFieldValue I (X i) :=
    (leftInvariantExtension (E := E) (G := G) (b i : GroupLieAlgebra I G)).1
  have hli (g : G) : LinearIndependent ℝ (fun i => X i g) := by
    obtain ⟨f, hf⟩ := leftTranslation_isDiffeomorph (E := E) g
    have hd : Function.Injective (mfderiv I I (g * ·) (1 : G)) := by
      change (f : G → G) = (g * ·) at hf
      rw [← hf, ← f.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (f.mfderivToContinuousLinearEquiv (by simp) (1 : G)).injective
    exact b.linearIndependent.map_injOn (T g)
      (hd.comp h.toSubmodule.injective_subtype).injOn
  have hbracket (i j : Fin k) (g : G) :
      VectorField.mlieBracket I (X i) (X j) g ∈
        Submodule.span ℝ (range fun l => X l g) := by
    rw [hspan, ← hT]
    let w : h := ⁅b i, b j⁆
    refine ⟨w, ?_⟩
    exact congrFun (leftInvariantExtension_bracket (E := E) (G := G)
      (b i : GroupLieAlgebra I G) (b j : GroupLieAlgebra I G)) g
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := G) a
  obtain ⟨C, B, D, K, hK, hD, hinv, _⟩ :=
    DistributionBridge.existsDistribution X hsmooth hli hbracket a S hS
  let P (g : G) := (D.fiber g).comap (K g).toLinearMap
  have hP (g : G) : P g = plane h.toSubmodule g := by
    change (D.fiber g).comap (K g).toLinearMap = _
    rw [hD g]
    change (Submodule.span ℝ (range ((K g).toLinearMap ∘ fun i => X i g))).comap
      (K g).toLinearMap = _
    rw [Set.range_comp, ← Submodule.map_span,
      Submodule.comap_map_eq_of_injective (K g).injective, hspan]
  have hPP : P = plane h.toSubmodule := funext hP
  obtain ⟨A, hA, hcover, _, hleaves⟩ := FrobeniusLeaves.existsLeaves hS B D hinv K hK
  let Hset := leafSet A k (1 : G)
  let L₀ : FrobeniusLeaves.Leaf P A k (1 : G) := Classical.choice (hleaves 1)
  letI := leafTopology A k (1 : G)
  letI := L₀.charts
  letI := L₀.smooth
  letI := L₀.connected
  let J := 𝓘(ℝ, Euclidean k)
  let incl : Hset → G := Subtype.val
  let e : Hset := ⟨1, hcover 1⟩
  have hlift (a : G) (x₀ : Hset) (hx₀ : a * x₀.val ∈ Hset) :
      ∃ f : Hset → Hset, (∀ x, (f x).val = a * x.val) ∧ ContMDiff J J ∞ f := by
    let f : Hset → G := (a * ·) ∘ incl
    have hf : ContMDiff J I ∞ f := contMDiff_mul_left.comp L₀.inclusion.1
    have ht (x : Hset) : LinearMap.range (mfderiv J I f x).toLinearMap ≤ P (f x) := by
      rw [mfderiv_comp x ((contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
          (L₀.inclusion.1.mdifferentiable (by simp) x)]
      change LinearMap.range ((mfderiv I I (a * ·) (incl x)).toLinearMap.comp
        (mfderiv J I incl x).toLinearMap) ≤ _
      rw [LinearMap.range_comp, (L₀.inclusion.2 x).2, hP, hP]
      exact (plane_map_mul_left h.toSubmodule a (incl x)).le
    exact (TangentFactorization.tangentFactorization hS D K hK A hA L₀ f hf ht x₀ hx₀).exists
  -- The two translated inclusions meet the identity leaf at the indicated base points.
  have hleft (x : Hset) := hlift x.val e (by simp [e, x.property])
  have hinverse (x : Hset) := hlift x.val⁻¹ x (by simpa using hcover (1 : G))
  let H : Subgroup G :=
    { carrier := Hset
      one_mem' := hcover 1
      mul_mem' := by
        intro x y hx hy
        obtain ⟨f, hf, _⟩ := hleft ⟨x, hx⟩
        exact hf ⟨y, hy⟩ ▸ (f ⟨y, hy⟩).property
      inv_mem' := by
        intro x hx
        obtain ⟨f, hf, _⟩ := hinverse ⟨x, hx⟩
        simpa [hf e, e] using (f e).property }
  have hdiffeo (x : Hset) :
      ∃ f : Diffeomorph J J Hset Hset ∞, ∀ y, (f y).val = x.val * y.val := by
    obtain ⟨f, hf, hfs⟩ := hleft x
    obtain ⟨g, hg, hgs⟩ := hinverse x
    let F : Hset ≃ Hset :=
      { toFun := f
        invFun := g
        left_inv := fun y => Subtype.ext (by rw [hg, hf, inv_mul_cancel_left])
        right_inv := fun y => Subtype.ext (by rw [hf, hg, mul_inv_cancel_left]) }
    exact ⟨⟨F, hfs, hgs⟩, hf⟩
  have hexp (w : h) : ∃ γ : ℝ → Hset, ContMDiff 𝓘(ℝ, ℝ) J ∞ γ ∧
      ∀ t : ℝ, (γ t).val = Exponential.exp (t • (w : GroupLieAlgebra I G)) := by
    let γ := Exponential.gamma (w : GroupLieAlgebra I G)
    have hv := Exponential.gamma_hasInitialVelocity (w : GroupLieAlgebra I G)
    have hγ := OneParameter.homomorphism_integralCurve (w : GroupLieAlgebra I G) γ hv
    have ht (t : ℝ) :
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ) I γ t).toLinearMap ≤ P (γ t) := by
      intro z hz
      obtain ⟨s, rfl⟩ := LinearMap.mem_range.mp hz
      rw [hP]
      change mfderiv 𝓘(ℝ, ℝ) I γ t s ∈ _
      rw [(hγ t).mfderiv]
      change (show ℝ from s) • T (γ t) w ∈ plane h.toSubmodule (γ t)
      rw [← hT]
      exact (LinearMap.range (T (γ t))).smul_mem s (LinearMap.mem_range_self _ _)
    have hzero : γ 0 ∈ Hset := by rw [show γ 0 = 1 from hv.2.1]; exact hcover 1
    obtain ⟨η, ⟨hη, hηs⟩, _⟩ :=
      TangentFactorization.tangentFactorization hS D K hK A hA L₀ γ hv.1 ht 0 hzero
    exact ⟨η, hηs, fun t => (hη t).trans (Exponential.gamma_eq_exp_smul _ t)⟩
  let L : FrobeniusLeaves.Leaf (plane h.toSubmodule) A k (1 : G) :=
    { L₀ with
      inclusion := by
        rw [← hPP]
        exact L₀.inclusion
      factor := by
        rw [← hPP]
        intro N _ _ _ _ _ _ f hf x₀ hx₀
        exact L₀.factor f hf x₀ hx₀ }
  refine ⟨_, a, S, hS, C, D, K, A, hinv, hA, hK, hP, L, H, hcover 1, rfl, ?_, hdiffeo, hexp⟩
  exact ((L₀.inclusion.2 e).2.trans (hP 1)).trans (plane_one h.toSubmodule)

end GeoEleven.SubalgebraLeaf
