import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SliceLocal

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.Slice

open SmoothActions NormalSlice CosetPrincipal SliceLocal
open AssociatedBundle (Total mk)

/-- The restriction of a left action to an invariant open set. -/
abbrev invariantOpenAction {G M : Type*} [Group G] [MulAction G M]
    [TopologicalSpace M] (U : Opens M) (hU : ∀ g : G, ∀ y ∈ U, g • y ∈ U) :
    MulAction G U where
  smul g y := ⟨g • y.val, hU g y.val y.property⟩
  one_smul y := Subtype.ext (one_smul G y.val)
  mul_smul g h y := Subtype.ext (mul_smul g h y.val)

/-- An open-submanifold realization of the associated quotient. Its representative map
is smooth and has smooth local lifts, as in the associated-bundle charts. -/
def sliceOnBall
    {E G F M V K Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [TopologicalSpace Q] [ChartedSpace (K × V) Q]
    (x : M) (H : Subgroup G)
    (B : Opens V) [MulAction H B] (o : B) (s : V → M) (m : G × B → Q) : Prop :=
  letI := rightMulAction H
  ∃ (R : Opens Q) (e : Total H G B ≃ₜ R),
    (∀ g v, (e (mk (H := H) g v)).val = m (g, v)) ∧
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K × V) ∞
      (fun p : G × B => e (mk (H := H) p.1 p.2)) ∧
    (∀ q : R, ∃ W : Opens R, q ∈ W ∧ ∃ l : W → G × B,
      ContMDiff 𝓘(ℝ, K × V) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ∞ l ∧
      ∀ z : W, e (mk (H := H) (l z).1 (l z).2) = z.val) ∧
    ∃ (U : Opens M) (hU : ∀ g : G, ∀ y ∈ U, g • y ∈ U),
      letI := invariantOpenAction U hU
      (∀ g : G, g • x ∈ U) ∧
      ∃ d : R ≃ₘ⟮𝓘(ℝ, K × V), 𝓘(ℝ, F)⟯ U,
        (d (e (mk (H := H) 1 o))).val = x ∧
        (∀ g v, (d (e (mk (H := H) g v))).val = g • s v.val) ∧
        (∀ a (q : Total H G B), d (e (leftTranslate H a q)) = a • d (e q)) ∧
        ∃ k : LeftOrbitSpaceValue G U ≃ₜ LeftOrbitSpaceValue H B,
          ∀ g v, k (leftOrbitProjectionValue (G := G) (d (e (mk (H := H) g v)))) =
            leftOrbitProjectionValue (G := H) v

/-- The proper slice theorem on all sufficiently small balls in the normal
quotient, with the induced homeomorphism on orbit spaces. -/
def exists_sliceType : Prop :=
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
    ∃ (ρ : H →* (V ≃ₗ[ℝ] V)) (b : LinearMap.BilinForm ℝ V),
      (∀ h u, ρ h (T.mkQ u) = T.mkQ (stabilizerDifferential x h u)) ∧
      b.IsSymm ∧ (∀ v ≠ 0, 0 < b v v) ∧
      ∃ (hi : ∀ h v w, b (ρ h v) (ρ h w) = b v w) (s : V → M),
        s 0 = x ∧
        ∃ (r : ℝ) (hB : IsOpen (normalBall b r)),
          let B : Opens V := ⟨normalBall b r, hB⟩
          letI : MulAction H B := ballAction ρ b r hi
          let Q := Total H G B
          T2Space Q ∧ SecondCountableTopology Q ∧
          ∃ (K : Submodule ℝ E) (c : ChartedSpace (K × V) Q),
            letI := c
            IsManifold 𝓘(ℝ, K × V) ∞ Q ∧
            ∃ (ε : ℝ) (_hε : 0 < ε) (hεr : ε ≤ r),
              ∀ (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε),
              ∃ hD : IsOpen (normalBall b δ),
                let D : Opens V := ⟨normalBall b δ, hD⟩
                let o : D := ⟨0, by change Real.sqrt (b 0 0) < δ; simpa using hδ⟩
                letI : MulAction H D := ballAction ρ b δ hi
                let i : D → B := fun v => ⟨v.val, lt_of_lt_of_le v.property
                  (le_trans hδε hεr)⟩
                sliceOnBall (E := E) (F := F) (K := K) x H D o s
                  (fun p => mk (H := H) p.1 (i p.2))

end Specs.GeoEleven.Slice
