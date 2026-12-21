import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.NormalSlice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.AssociatedBundle
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.CosetPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LocalInverse

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.SliceLocal

open SmoothActions NormalSlice CosetPrincipal
open AssociatedBundle (Total mk)

abbrev normalBall {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (r : ℝ) : Set V :=
  {v | Real.sqrt (b v v) < r}

abbrev ballAction {H V : Type*} [Group H] [AddCommGroup V] [Module ℝ V]
    (ρ : H →* (V ≃ₗ[ℝ] V)) (b : LinearMap.BilinForm ℝ V) (r : ℝ)
    (hi : ∀ h v w, b (ρ h v) (ρ h w) = b v w) : MulAction H (normalBall b r) where
  smul h v := ⟨ρ h v.val, by
    change Real.sqrt (b (ρ h v.val) (ρ h v.val)) < r
    rw [hi]
    exact v.property⟩
  one_smul v := Subtype.ext (show ρ 1 v.val = v.val by simp)
  mul_smul h k v := Subtype.ext (show ρ (h * k) v.val = ρ h (ρ k v.val) by simp)

section LeftAction

variable {G W : Type*} [Group G] (H : Subgroup G) [MulAction H W]
local instance : MulAction Hᵐᵒᵖ G := rightMulAction H

/-- Left translation on the first coordinate descends to the associated quotient. -/
def leftTranslate (a : G) : Total H G W → Total H G W :=
  Quotient.lift (fun p : G × W => mk (H := H) (a * p.1) p.2) (by
    rintro p q ⟨h, hp, hv⟩
    apply Quotient.sound
    refine ⟨h, ?_, hv⟩
    change (a * p.1) * h.val = a * q.1
    change p.1 * h.val = q.1 at hp
    rw [mul_assoc, hp])

end LeftAction

set_option maxHeartbeats 1500000

def localSliceConclusion
    {E G F M V B Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace B] [ChartedSpace V B] [TopologicalSpace Q]
    (x : M) (b : LinearMap.BilinForm ℝ V) (j : V →L[ℝ] F) (r : ℝ) (o : B)
    (val : B → V) (m : G × B → Q) (L : G → Q → Q) (s : V → M) : Prop :=
  T2Space Q ∧ SecondCountableTopology Q ∧
  ∃ (K : Submodule ℝ E) (c : ChartedSpace (K × V) Q),
    letI := c
    IsManifold 𝓘(ℝ, K × V) ∞ Q ∧
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K × V) ∞ m ∧
    (∀ q : Q, ∃ W : Opens Q, q ∈ W ∧ ∃ l : W → G × B,
      ContMDiff 𝓘(ℝ, K × V) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ∞ l ∧
      ∀ z : W, m (l z) = z.val) ∧
    (∀ a : G, ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, K × V) ∞ (L a)) ∧
    ∃ f : Q → M,
      ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, F) ∞ f ∧
      (∀ g v, f (m (g, v)) = g • s (val v)) ∧
      (∀ a q, f (L a q) = a • f q) ∧
      (let d := mfderiv 𝓘(ℝ, K × V) 𝓘(ℝ, F) f (m (1, o))
       let p := mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K × V) m (1, o)
       let D : E →L[ℝ] F := leftOrbitDifferentialValue (E := E) (G := G) 𝓘(ℝ, F) x
       let R := LinearMap.ker D.toLinearMap
       Bijective d ∧ Surjective p ∧
       (∀ u : E × V, (show F from d (p u)) = D u.1 + j u.2) ∧
       (R : Set E) =
         ClosedDirections.directionsValue (leftStabilizerValue (G := G) x) ∧
       ∃ e : ((E ⧸ R) × V) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, K × V) (m (1, o)),
         ∀ (u : E) (v : V), e (R.mkQ u, v) = p (u, v)) ∧
      ∃ (N : Opens Q) (O : Opens G) (δ : ℝ),
        m (1, o) ∈ N ∧ (1 : G) ∈ O ∧ 0 < δ ∧ δ ≤ r ∧
        InjOn f N ∧
        (∀ g ∈ O, ∀ v : B, val v ∈ normalBall b δ → m (g, v) ∈ N) ∧
        ∀ (g : G) (v : B), val v ∈ normalBall b δ →
          IsLocalDiffeomorphAt 𝓘(ℝ, K × V) 𝓘(ℝ, F) ∞ f (m (g, v))

/-- The canonical local slice map, with its differential expressed on the
representatives of the tangent quotient and the shrunk radius in the same norm. -/
def exists_sliceLocalType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M → ∀ x : M,
    let H := leftStabilizerValue (G := G) x
    let T := orbitTangent (E := E) (G := G) x
    let V := F ⧸ T
    letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
    letI := rightMulAction H
    ∃ (ρ : H →* (V ≃ₗ[ℝ] V)) (b : LinearMap.BilinForm ℝ V) (j : V →L[ℝ] F),
      (∀ h u, ρ h (T.mkQ u) = T.mkQ (stabilizerDifferential x h u)) ∧
      b.IsSymm ∧ (∀ v ≠ 0, 0 < b v v) ∧
      (∀ v, T.mkQ (j v) = v) ∧
      ∃ (hi : ∀ h v w, b (ρ h v) (ρ h w) = b v w) (r : ℝ) (hr : 0 < r)
        (hB : IsOpen (normalBall b r)),
        let B : Opens V := ⟨normalBall b r, hB⟩
        let o : B := ⟨0, by change Real.sqrt (b 0 0) < r; simpa using hr⟩
        letI : MulAction H B := ballAction ρ b r hi
        let Q := Total H G B
        let m : G × B → Q := fun p => mk (H := H) p.1 p.2
        ∃ s : V → M, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ s B ∧ s 0 = x ∧
          (tangentSpaceCastModel 𝓘(ℝ, F) (s 0)) ∘L
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) s 0 ∘L
            (tangentSpaceCastModel 𝓘(ℝ, V) (0 : V)).symm = j ∧
          (∀ h v, v ∈ B → s (ρ h v) = (h : G) • s v) ∧
          localSliceConclusion (E := E) (F := F) x b j r o Subtype.val m (leftTranslate H) s

end Specs.GeoEleven.SliceLocal
