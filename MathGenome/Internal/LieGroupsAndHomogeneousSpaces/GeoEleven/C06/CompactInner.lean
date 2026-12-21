import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.CompactInner
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace GeoEleven.C06.CompactInner

open MeasureTheory
open AN06.Groups.Haar (compactHaar)

universe u v

/-- Averaging a real inner product with compact Haar probability produces
an invariant real inner product. -/
theorem exists_invariant_inner_product
    {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V]
    (ρ : G →* (V ≃ₗ[ℝ] V))
    (hρ : Continuous (fun p : G × V => ρ p.1 p.2))
    (b : LinearMap.BilinForm ℝ V) (hb : b.IsSymm) (hpos : ∀ x ≠ 0, 0 < b x x) :
    ∃ B : LinearMap.BilinForm ℝ V,
      (∀ x y, B x y = ∫ g, b (ρ g x) (ρ g y) ∂compactHaar G) ∧
      B.IsSymm ∧ (∀ x ≠ 0, 0 < B x x) ∧
      (∀ g x y, B (ρ g x) (ρ g y) = B x y) := by
  have orbitContinuous (x : V) : Continuous (fun g : G => ρ g x) :=
    hρ.comp (continuous_id.prodMk continuous_const)
  have integrandContinuous (x y : V) : Continuous (fun g : G => b (ρ g x) (ρ g y)) :=
    (IsModuleTopology.continuous_bilinear_of_finite_left b).comp
      ((orbitContinuous x).prodMk (orbitContinuous y))
  have integrandIntegrable (x y : V) :
      Integrable (fun g : G => b (ρ g x) (ρ g y)) (compactHaar G) :=
    (integrandContinuous x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let average (x y : V) : ℝ := ∫ g, b (ρ g x) (ρ g y) ∂compactHaar G
  have add_left (x y z : V) : average (x + y) z = average x z + average y z := by
    simp only [average, map_add, LinearMap.add_apply]
    exact integral_add (integrandIntegrable x z) (integrandIntegrable y z)
  have smul_left (r : ℝ) (x y : V) : average (r • x) y = r • average x y := by
    simp only [average, map_smul, LinearMap.smul_apply]
    exact integral_smul r _
  have add_right (x y z : V) : average x (y + z) = average x y + average x z := by
    simp only [average, map_add]
    exact integral_add (integrandIntegrable x y) (integrandIntegrable x z)
  have smul_right (r : ℝ) (x y : V) : average x (r • y) = r • average x y := by
    simp only [average, map_smul]
    exact integral_smul r _
  let B : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ average add_left smul_left add_right smul_right
  have formula (x y : V) : B x y = ∫ g, b (ρ g x) (ρ g y) ∂compactHaar G := rfl
  refine ⟨B, formula, ⟨?_⟩, ?_, ?_⟩
  · intro x y
    rw [formula, formula]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => hb.eq (ρ g x) (ρ g y))
  · intro x hx
    rw [formula]
    have hdiag (g : G) : 0 < b (ρ g x) (ρ g x) := by
      apply hpos
      intro hzero
      exact hx ((ρ g).injective (hzero.trans (map_zero (ρ g)).symm))
    exact integral_pos_of_integrable_nonneg_nonzero (integrandContinuous x x)
      (integrandIntegrable x x) (fun g => (hdiag g).le) (hdiag 1).ne'
  · intro a x y
    rw [formula, formula]
    simp only [← LinearEquiv.mul_apply, ← map_mul]
    exact (HaarProbability.compactHaar_measurePreserving_mul_right G a).integral_comp
      (Homeomorph.mulRight a).measurableEmbedding (fun g => b (ρ g x) (ρ g y))

end GeoEleven.C06.CompactInner
