import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.EquivariantBundles
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Function
open scoped ContDiff Manifold

namespace Specs.GeoEleven.TangentAssociated

open EquivariantBundles AssociatedBundle

noncomputable section

section Tangent

variable {B M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace M] [ChartedSpace B M]

abbrev tangentProj : TangentBundle 𝓘(ℝ, B) M → M := Bundle.TotalSpace.proj

/-- The fiber of the total-space projection, with the tangent space's linear structure. -/
def fiberCoordinates (b : M) : Fiber (tangentProj (B := B) (M := M)) b ≃ B where
  toFun x := x.val.2
  invFun v := ⟨⟨b, v⟩, rfl⟩
  left_inv := by rintro ⟨⟨_, v⟩, rfl⟩; rfl
  right_inv _ := rfl

instance fiberAdd (b : M) :
    AddCommGroup (Fiber (tangentProj (B := B) (M := M)) b) :=
  (fiberCoordinates b).addCommGroup

instance fiberModule (b : M) :
    Module ℝ (Fiber (tangentProj (B := B) (M := M)) b) :=
  ({ toEquiv := fiberCoordinates b, map_add' := fun _ _ => rfl } :
    Fiber (tangentProj (B := B) (M := M)) b ≃+ B).module ℝ

end Tangent

/-- The tangent lift uses the derivative in the base variable. The associated
bundle uses the quotient of the adjoint action on the Lie algebra quotient. -/
def tangentAssociatedType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ (A B K : Submodule ℝ E) (c : ChartedSpace B (G ⧸ H)) (cH : ChartedSpace K H),
      letI := c
      letI := cH
      ∃ m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H),
      letI := m
      ∃ lH : LieGroup 𝓘(ℝ, K) ∞ H,
      letI := lH
      (A : Set E) = ClosedDirections.directionsValue H ∧
      ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ (H.subtype : H → G) ∧
      _root_.GeoEleven.SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (proj H) ∧
      let I := 𝓘(ℝ, B)
      let M := G ⧸ H
      let T := TangentBundle I M
      letI : ChartedSpace (B × B) T :=
        inferInstanceAs (ChartedSpace (ModelProd B B) (TangentBundle 𝓘(ℝ, B) (G ⧸ H)))
      let p : T → M := tangentProj
      letI : IsClosed (A : Set E) := A.closed_of_finiteDimensional
      let V := E ⧸ A
      ∃ actT : MulAction G T,
        letI := actT
        IsEquivariantBundle (EG := E) (EB := B) (ET := B × B) (V := V) (𝕜 := ℝ) H p ∧
        (∀ (g : G) (x : T), g • x = tangentMap I I (fun y : M => g • y) x) ∧
        ∃ (e : V ≃ₗ[ℝ] TangentSpace I (origin H)) (ρ : H →* (V ≃ₗ[ℝ] V)),
          (∀ v : E, e (A.mkQ v) = mfderiv 𝓘(ℝ, E) I (proj H) (1 : G) v) ∧
          (∀ (h : H) (v : E),
            ρ h (A.mkQ v) = A.mkQ (Adjoint.adjointLinearValue (h : G) v)) ∧
          (∀ (h : H) (v : V),
            e (ρ h v) = mfderiv I I (fun y : M => (h : G) • y) (origin H) (e v)) ∧
          ∃ actV : MulAction H V,
            letI := actV
            ContMDiffSMul 𝓘(ℝ, K) 𝓘(ℝ, V) ∞ H V ∧
            (∀ (h : H) (v : V), h • v = ρ h v) ∧
            letI := CosetPrincipal.rightMulAction H
            let Q := Total H G V
            let β : Q → M := base (proj H)
              (fun g h => QuotientGroup.mk_mul_of_mem g h.property)
            ∃ CQ : ChartedSpace (B × V) Q,
              letI := CQ
              IsManifold 𝓘(ℝ, B × V) ∞ Q ∧
              ∃ actQ : MulAction G Q,
                letI := actQ
                ∃ addQ : ∀ b, AddCommGroup (Fiber β b),
                  letI := addQ
                  ∃ modQ : ∀ b, Module ℝ (Fiber β b),
                    letI := modQ
                    IsEquivariantBundle (EG := E) (EB := B) (ET := B × V)
                      (V := V) (𝕜 := ℝ) H β ∧
                    (∀ (a g : G) (v : V), a • mk (H := H) g v = mk (H := H) (a * g) v) ∧
                    ∃ F : Q ≃ₘ⟮𝓘(ℝ, B × V), 𝓘(ℝ, B × B)⟯ T,
                      LinearEquivOver (𝕜 := ℝ) β p id F ∧
                      (∀ (g : G) q, F (g • q) = g • F q) ∧
                      ∀ (g : G) (v : V),
                        F (mk (H := H) g v) =
                          tangentMap I I (fun y : M => g • y) ⟨origin H, e v⟩

end

end Specs.GeoEleven.TangentAssociated
