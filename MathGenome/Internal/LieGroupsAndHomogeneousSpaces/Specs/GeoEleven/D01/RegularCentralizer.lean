import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedCompactForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRegular
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusCentralizer

open scoped TensorProduct Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace Specs.GeoEleven.D01.RegularCentralizer

open CartanData (Data kValue)
open RestrictedCompactForm (formValue)
open RestrictedRootDefs (isMaximalAbelianValue isRegularValue rootSpaceValue)
open Specs.GeoEleven.AutomorphismLie (End identityComponentValue coordinateNorm coordinateNormedSpace)
open Specs.GeoEleven.C05.Complexification (space)

attribute [local instance] coordinateNorm coordinateNormedSpace

universe u

/-- The regular centralizer in the compact adjoint group, with its Lie
algebra measured in the actual tangent space of that group. -/
def RegularCentralizerType : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ H : a, isRegularValue L a H →
    let M := ↥(formValue d)
    letI : FiniteDimensional ℝ M := RestrictedCompactForm.formFinite d
    let U := identityComponentValue M
    ∃ h : M, (h : space L) = Complex.I ⊗ₜ[ℝ] (H : L) ∧
    ∃ A : Submodule ℝ (End M), ∃ c : ChartedSpace A U,
      letI := c
      ∃ (m : IsManifold 𝓘(ℝ, A) ∞ U) (g : LieGroup 𝓘(ℝ, A) ∞ U),
        letI := m
        letI := g
        letI := TangentLie.tangentLieRingValue (E := A) (G := U)
        letI := TangentLie.tangentLieAlgebraValue (E := A) (G := U)
        _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, End M)
          (U.subtype : U → (End M)ˣ) ∧
        ∃ e : GroupLieAlgebra 𝓘(ℝ, A) U ≃ₗ⁅ℝ⁆ M,
          (∀ v, AdjointPolar.adEnd (e v) =
            mfderiv 𝓘(ℝ, A) 𝓘(ℝ, End M) (fun b : U => (b.val : End M)) 1 v) ∧
          ∃ S : Subgroup U,
            (S : Set U) = closure (Set.range (fun t : ℝ =>
                Exponential.expValue (E := A) (t • e.symm h))) ∧
            TorusDefs.IsTorusValue S ∧
            let C := Subgroup.centralizer (S : Set U)
            IsConnected (C : Set U) ∧
            (∀ b : U, b ∈ C ↔ b.val.val h = h) ∧
            (∀ v, v ∈ ClosedDirections.directionsValue (E := A) C ↔ ⁅e v, h⁆ = 0) ∧
            (∀ z : M, ⁅z, h⁆ = 0 ↔
              ∃ x : ↥(kValue L d ⊓ rootSpaceValue L a 0), ∃ y : a,
                (z : space L) = (1 : ℂ) ⊗ₜ[ℝ] (x : L) + Complex.I ⊗ₜ[ℝ] (y : L)) ∧
            (∀ b : U, b ∈ C → ∀ y : M,
              (∃ Y : a, (y : space L) = Complex.I ⊗ₜ[ℝ] (Y : L)) → b.val.val y = y)

end Specs.GeoEleven.D01.RegularCentralizer
