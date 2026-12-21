import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TransvectionAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.TransitiveOrbit

open Set
open scoped ContDiff Manifold
open _root_.GeoEleven (RiemannianMetricData SmoothSubmersion)

namespace Specs.GeoEleven.SymmetricConverse

open AffineDefs ComponentGeneration GeodesicDefs GlobalSymmetryDefs IsometryFrames
open LengthDistance LeviCivitaBasic ParallelTransport RiemannianDefs

/-- The symmetric-space presentation in the compact-open isometry group.
The same identity component supplies both the transvections and the
equivariant Riemannian identification with the stabilizer quotient. -/
noncomputable def symmetricConverseConclusion
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) : Prop :=
    completeDef g ∧
    let Iso := isometryGroupValue g
    letI : TopologicalSpace Iso := isometryCompactOpenTopologyValue g
    ∃ (A : Submodule ℝ (E × (E →L[ℝ] E))) (charts : ChartedSpace A Iso) (ops : Group Iso),
      letI := charts
      letI := ops
      ∃ lie : LieGroup 𝓘(ℝ, A) ∞ Iso,
        letI := lie
        let G := component A Iso
        ∃ hOpen : IsOpen (G : Set Iso),
          let U : TopologicalSpace.Opens Iso := ⟨G, hOpen⟩
          letI : ChartedSpace A G := U.instChartedSpace
          FiniteDimensional ℝ A ∧ IsManifold 𝓘(ℝ, A) ∞ Iso ∧
          T2Space Iso ∧ SecondCountableTopology Iso ∧ LieGroup 𝓘(ℝ, A) ∞ G ∧
          (1 : Iso).val = Diffeomorph.refl 𝓘(ℝ, E) M ∞ ∧
          (∀ f k : Iso, (f * k).val = k.val.trans f.val) ∧
          (∀ f : Iso, (f⁻¹).val = f.val.symm) ∧
          ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
            (fun p : Iso × M => p.1.val p.2) ∧
          (∀ (s : M → Iso), (∀ p, IsPointSymmetryValue g p (s p)) →
            ∀ {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}, IsLeviCivitaValue g C →
            ∀ {γ : ℝ → M} {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)},
              IsGeodesicOnValue C γ V univ →
              ∃ τ : ℝ → G,
                τ 0 = 1 ∧ (∀ t u, τ (t + u) = τ t * τ u) ∧
                ContMDiff 𝓘(ℝ) 𝓘(ℝ, A) ∞ τ ∧
                (∀ t, (τ t).val.val = (s (γ 0)).val.trans (s (γ (t / 2))).val) ∧
                (∀ t r, (τ t).val.val (γ r) = γ (r + t)) ∧
                ∀ (t r : ℝ) (v : TangentSpace 𝓘(ℝ, E) (γ r)),
                  (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (τ t).val.val (γ r) v) =
                    transportValue C γ univ ⟨r, mem_univ _⟩ ⟨r + t, mem_univ _⟩ v) ∧
          ∃ act : MulAction G M,
            letI := act
            (∀ (k : G) (x : M), k • x = k.val.val x) ∧
            ContMDiffSMul 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ G M ∧
            MulAction.IsPretransitive G M ∧
            ∀ o : M,
              let H := MulAction.stabilizer G o
              let Q := G ⧸ H
              IsClosed (H : Set G) ∧
              (∀ s : Iso, IsPointSymmetryValue g o s →
                ∃ σ : MulAut G,
                  Function.Involutive σ ∧ ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ σ ∧
                  (∀ k : G, (σ k).val = s * k.val * s) ∧
                  let K := σ.toMonoidHom.eqLocus (MonoidHom.id G)
                  connectedComponentIn (K : Set G) (1 : G) ⊆ (H : Set G) ∧ H ≤ K) ∧
              T2Space Q ∧ SecondCountableTopology Q ∧
              ∃ (B : Submodule ℝ A) (c : ChartedSpace B Q),
                letI := c
                ∃ hc : IsManifold 𝓘(ℝ, B) ∞ Q,
                  letI := hc
                  SmoothSubmersion 𝓘(ℝ, A) 𝓘(ℝ, B) (QuotientGroup.mk : G → Q) ∧
                  ∃ (b : RiemannianMetricData (M := Q) 𝓘(ℝ, B))
                    (e : RiemannianIsometryValue b g),
                    (∀ k : G, e.val (QuotientGroup.mk k) = k • o) ∧
                    (∀ (k : G) (q : Q), e.val (k • q) = k • e.val q) ∧
                    ∀ k : G, pullbackTangentFormValue
                      (I := 𝓘(ℝ, B)) (J := 𝓘(ℝ, B)) (fun q : Q => k • q) b.inner = b.inner

def symmetricConverseType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)),
    IsGloballySymmetricValue g → symmetricConverseConclusion g

/-- In a half-space presentation the point symmetries force the boundary
to be empty. The Euclidean presentation uses the same points and metric,
identified with the original presentation by the identity isometry. -/
def symmetricConverse_boundaryPresentationType : Prop :=
  ∀ {n : ℕ} [NeZero n] {M : Type*} [t : TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M]
    [c : ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {g : RiemannianMetricData (M := M) (𝓡∂ n)}, IsGloballySymmetricValue g →
    ∃ (d : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (hd : @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ M t d)
      (h : @RiemannianMetricData _ _ M _ _ _ t d (𝓡 n) hd)
      (e : @RiemannianIsometryValue _ _ M _ _ _ t d (𝓡 n)
        _ _ M _ _ _ t c (𝓡∂ n) hd _ h g),
      (∀ x, e.val x = x) ∧ @IsGloballySymmetricValue _ _ M _ _ _ t d (𝓡 n) hd h ∧
        @symmetricConverseConclusion _ M _ _ _ t _ _ _ d hd h

end Specs.GeoEleven.SymmetricConverse
