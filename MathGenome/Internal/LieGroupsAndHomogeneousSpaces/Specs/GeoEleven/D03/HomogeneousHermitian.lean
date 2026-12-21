import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.EquivariantBundles
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.SmoothRepresentation
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Specs.GeoEleven.D03.HomogeneousHermitian

open AN06.Groups
open Specs.GeoEleven.AssociatedBundle Specs.GeoEleven.EquivariantBundles

/-- The linear left action underlying the given unitary representation. -/
abbrev unitaryAction {H W : Type*} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (σ : UnitaryRepresentation H W) :
    MulAction H W where
  smul h w := σ h w
  one_smul w := congrArg (fun e : W ≃ₗᵢ[ℂ] W => e w) (map_one σ.toMonoidHom)
  mul_smul h k w := congrArg (fun e : W ≃ₗᵢ[ℂ] W => e w) (map_mul σ.toMonoidHom h k)

/-- Smoothness of a fiber metric, expressed by smooth local scalar extensions
at every pair in the same fiber. -/
def SmoothFiberPairing {B Q X : Type*}
    [TopologicalSpace Q] [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace X Q]
    (β : Q → B) (m : ∀ b, Fiber β b → Fiber β b → ℂ) : Prop :=
  ∀ (x y : Q) (_h : β y = β x), ∃ f : Q × Q → ℂ,
    ContMDiffAt (𝓘(ℝ, X).prod 𝓘(ℝ, X)) 𝓘(ℝ, ℂ) ∞ f (x, y) ∧
    ∀ᶠ z in 𝓝 (x, y), ∀ hz : β z.2 = β z.1,
      f z = m (β z.1) ⟨z.1, rfl⟩ ⟨z.2, hz⟩

/-- Continuous-section identification and the Hermitian metric of the homogeneous bundle. -/
def homogeneousHermitianType : Prop :=
  ∀ {E G W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∀ [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (σ : UnitaryRepresentation H W),
    letI := CosetPrincipal.rightMulAction H
    letI := unitaryAction σ
    let Q := Total H G W
    ∃ (B : Submodule ℝ E) (CB : ChartedSpace B (G ⧸ H))
      (CQ : ChartedSpace (B × W) Q),
      letI := CB
      letI := CQ
      IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧ IsManifold 𝓘(ℝ, B × W) ∞ Q ∧
      ∃ hover : BundleCharts.RightActionOverValue H (proj H),
      let β : Q → G ⧸ H := base (proj H) hover
      ∃ action : MulAction G Q,
      letI := action
      ∃ A : ∀ b, AddCommGroup (Fiber β b),
      letI := A
      ∃ M : ∀ b, Module ℂ (Fiber β b),
      letI := M
      IsEquivariantBundle (EG := E) (EB := B) (ET := B × W) (V := W) (𝕜 := ℂ) H β ∧
      (∀ (a g : G) (w : W), a • mk (H := H) g w = mk (H := H) (a * g) w) ∧
      ∃ m : ∀ b, Fiber β b → Fiber β b → ℂ,
        SmoothFiberPairing (X := B × W) β m ∧
        (∀ g : G, ∃ L : W ≃ₗ[ℂ] Fiber β (proj H g),
          (∀ w, (L w).val = mk (H := H) g w) ∧
          ∀ v w, m (proj H g) (L v) (L w) = inner ℂ w v) ∧
        ∃ (U : Submodule ℂ (G → W)) (S : Submodule ℂ ((b : G ⧸ H) → Fiber β b)),
        (∀ f, f ∈ U ↔ Continuous f ∧ ∀ (g : G) (h : H),
          f (g * (h : G)) = σ h⁻¹ (f g)) ∧
        (∀ s, s ∈ S ↔ Continuous (fun b => (s b).val)) ∧
        ∃ e : U ≃ₗ[ℂ] S,
          (∀ (f : U) g, ((e f).val (proj H g)).val = mk (H := H) g (f.val g)) ∧
          (∀ (f : U) g,
            Real.sqrt (m (proj H g) ((e f).val (proj H g)) ((e f).val (proj H g))).re =
              ‖f.val g‖) ∧
          ∀ (a : G) (f : U), ∃ f' : U,
            (∀ g, f'.val g = f.val (a⁻¹ * g)) ∧
            ∀ b, ((e f').val b).val = a • ((e f).val (a⁻¹ • b)).val

end Specs.GeoEleven.D03.HomogeneousHermitian
