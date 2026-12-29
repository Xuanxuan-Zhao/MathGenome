import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal
universe u
namespace A056.Geometry

namespace GBodies

abbrev unitBody (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ConvexBody V :=
  A056.Geometry.unitBody V

abbrev κ (d : ℕ) : ℝ≥0∞ :=
  A056.Geometry.κ d

abbrev bodySupport {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) : ℝ :=
  A056.Geometry.bodySupport K u

abbrev supportFace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) : Set V :=
  A056.Geometry.supportFace K u

abbrev translatedFace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) (_hu : ‖u‖ = 1) : Set (ℝ ∙ u)ᗮ :=
  A056.Geometry.translatedFace K u _hu

abbrev volumeCentroid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (_h : 0 < volume (K : Set V)) : V :=
  A056.Geometry.volumeCentroid K _h

end GBodies

theorem κ_eq_ω :
  ∀ d : ℕ, κ d = ω d := by
  intro d
  have h := (lebesgueVolume_unitBalls (0 : E d)).2
  rw [lebesgueVolume_apply] at h
  exact h

theorem κ_zero :
  κ 0 = 1 := (κ_eq_ω 0).trans ω_zero

theorem volume_coordinates :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V],
    MeasurePreserving (stdOrthonormalBasis ℝ V).repr volume (euclideanVolume (Module.finrank ℝ V)) := by
  intro V _ _ _ _ _
  exact (stdOrthonormalBasis ℝ V).measurePreserving_repr

theorem translatedFace_image :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) (hu : ‖u‖ = 1),
    Subtype.val '' translatedFace K u hu = (fun x : V => x - bodySupport K u • u) '' supportFace K u := by
  intro V _ _ K u hu
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · rintro _ ⟨x, hx, rfl⟩
    have hperp : x - bodySupport K u • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hx.2]
      simp
    exact ⟨⟨_, hperp⟩, ⟨x, hx, rfl⟩, rfl⟩

theorem empty_body_sum :
  ∀ {ι : Type*} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ι → ConvexBody V),
    ((∑ i ∈ (∅ : Finset ι), K i : ConvexBody V) : Set V) = {0} := by
  intro ι V _ _ K
  rw [Finset.sum_empty]
  rfl

end A056.Geometry
