import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SpecialLinearQuotient

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.CartanDecomposition

open AutomorphismLie CartanData AdjointPolar

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra I G

/-- Both Cartan coordinate maps for one compact embedded subgroup and the
smooth quotient by its right action. -/
def Coordinates
    (d : letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
         letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
         Data L) (K : Subgroup G) : Prop :=
    letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    IsCompact (K : Set G) ∧ ConnectedSpace K ∧
    ∃ T : LieSubalgebra ℝ L, (T : Set L) = (kValue L d : Set L) ∧
      let A : Submodule ℝ E := T.toSubmodule
      let P : Submodule ℝ E := pValue L d
      let J := 𝓘(ℝ, A)
      let IP := 𝓘(ℝ, P)
      ∃ c : ChartedSpace A K,
        letI := c
        ∃ (m : IsManifold J ∞ K) (h : LieGroup J ∞ K),
          letI := m
          letI := h
          letI := TangentLie.tangentLieRingValue (E := A) (G := K)
          letI := TangentLie.tangentLieAlgebraValue (E := A) (G := K)
          _root_.GeoEleven.SmoothEmbedding J I (K.subtype : K → G) ∧
          (∃ l : GroupLieAlgebra J K ≃ₗ⁅ℝ⁆ T,
            ∀ v, (l v : L) = LieGroups.groupHomDifferentialValue K.subtype v) ∧
          (∃ e : (K × P) ≃ₘ⟮J.prod IP, I⟯ G,
            ∀ (k : K) (X : P), e (k, X) = k.val * Exponential.expValue (E := E) (G := G) X.val) ∧
          (∃ r : (P × K) ≃ₘ⟮IP.prod J, I⟯ G,
            ∀ (X : P) (k : K), r (X, k) = Exponential.expValue (E := E) (G := G) X.val * k.val) ∧
          ∃ (F : Submodule ℝ E) (cq : ChartedSpace F (G ⧸ K)),
            letI := cq
            ∃ _ : IsManifold 𝓘(ℝ, F) ∞ (G ⧸ K),
              T2Space (G ⧸ K) ∧ SecondCountableTopology (G ⧸ K) ∧
              _root_.GeoEleven.SmoothSubmersion I 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ K) ∧
              ∃ e : P ≃ₘ⟮IP, 𝓘(ℝ, F)⟯ (G ⧸ K),
                ∀ X : P, e X = QuotientGroup.mk (Exponential.expValue (E := E) (G := G) X.val)

end

/-- Global Cartan decomposition for the specified Cartan involution. -/
def decompositionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
      ∃ a : G →* identityComponentValue L,
        (∀ g (x : L), (a g).val.val x =
          (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) ∧
        let K := (compactSubgroupValue d).comap ((identityComponentValue L).subtype.comp a)
        (∀ (k : K) (x : L),
          d.theta ((a k.val).val.val x) = (a k.val).val.val (d.theta x)) ∧
        Coordinates (E := E) (G := G) d K

open scoped Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open SpecialLinearCartan SpecialLinearQuotient MatrixModels
open _root_.GeoEleven

attribute [local instance] LieRing.ofAssociativeRing

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The symmetric pair on the standard matrix group, with the trace inner
product on its symmetric trace-zero tangent space. -/
def SpecialLinearSymmetricPair {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [ChartedSpace A (SL n)]
    [LieGroup 𝓘(ℝ, A) ∞ (SL n)]
    (e : letI := TangentLie.tangentLieRingValue (E := A) (G := SL n)
         letI := TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
         GroupLieAlgebra 𝓘(ℝ, A) (SL n) ≃ₗ⁅ℝ⁆ SpecialLinearKilling.SLAlgebra n)
    (d : letI := TangentLie.tangentLieRingValue (E := A) (G := SL n)
         letI := TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
         Data (GroupLieAlgebra 𝓘(ℝ, A) (SL n))) : Prop :=
  let L := GroupLieAlgebra 𝓘(ℝ, A) (SL n)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := A) (G := SL n)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
  let P := pValue L d
  let ad (k : orthogonal n) (v : L) : L := Adjoint.adjointLinearValue (E := A) k.val v
  (∃ σ : SL n ≃* SL n,
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ σ ∧ Function.Involutive σ ∧
    (∀ g : SL n, slMatrix (σ g) = (slMatrix g⁻¹).transpose) ∧
    (∀ g : SL n, σ g = g ↔ g ∈ orthogonal n) ∧
    ∀ v : L, LieGroups.groupHomDifferentialValue σ.toMonoidHom v = d.theta v) ∧
  (∀ v : L, v ∈ P ↔ (e v).val.transpose = (e v).val) ∧
  (∀ (k : orthogonal n) (v : P), ad k v.val ∈ P) ∧
  ∃ b : LinearMap.BilinForm ℝ P,
    (∀ v w : P, b v w = Matrix.trace ((e v.val).val * (e w.val).val)) ∧
    (∀ v w : P, b v w = b w v) ∧
    (∀ v : P, v ≠ 0 → 0 < b v v) ∧
    (∀ (k : orthogonal n) (v w : P) (hv : ad k v.val ∈ P) (hw : ad k w.val ∈ P),
      b ⟨ad k v.val, hv⟩ ⟨ad k w.val, hw⟩ = b v w) ∧
    ∀ v w : P, killingForm ℝ L v.val w.val = 2 * (n : ℝ) * b v w

/-- The Cartan coordinates, symmetric pair, and positive definite matrix
model for the standard embedded special linear group. The quotient smooth
structure is determined by its submersion. -/
def specialLinearType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    letI := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace n ℝ
    let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Mat n) - Module.finrank ℝ ℝ))
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ))
    let D := EuclideanSpace ℝ (Fin (Module.finrank ℝ (symmetric n) - Module.finrank ℝ ℝ))
    let H := orthogonal n
    ∃ c : ChartedSpace A (SL n),
      IsSliceAtlas (E := Mat n) B (SLValue n ℝ : Set (GLValue n ℝ)) c ∧
      (letI := c
       ∃ (m : IsManifold 𝓘(ℝ, A) ∞ (SL n)) (g : LieGroup 𝓘(ℝ, A) ∞ (SL n)),
         letI := m
         letI := g
         letI : SecondCountableTopology (SL n) :=
           (Units.isOpenEmbedding_val.isEmbedding.comp
             (Topology.IsEmbedding.subtypeVal (p := (SLValue n ℝ : Set (GLValue n ℝ))))).secondCountableTopology
         let L := GroupLieAlgebra 𝓘(ℝ, A) (SL n)
         letI : LieRing L := TangentLie.tangentLieRingValue (E := A) (G := SL n)
         letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
         ∃ (e : L ≃ₗ⁅ℝ⁆ SpecialLinearKilling.SLAlgebra n) (d : Data L),
           (∀ v, (e v).val = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat n) (slMatrix (n := n)) 1 v) ∧
           (∀ v, (e (d.theta v)).val = -(e v).val.transpose) ∧
           Coordinates (E := A) (G := SL n) d H ∧
           SpecialLinearSymmetricPair (n := n) (A := A) e d ∧
           ∀ (F : Submodule ℝ A) (q : ChartedSpace F (SL n ⧸ H)),
             letI := q
             ∀ [IsManifold 𝓘(ℝ, F) ∞ (SL n ⧸ H)],
               SmoothSubmersion 𝓘(ℝ, A) 𝓘(ℝ, F) (QuotientGroup.mk : SL n → SL n ⧸ H) →
               ∃ (h : IsOpen (positive n)) (s : ChartedSpace D (positiveDetOne h)),
                 IsSliceAtlas (E := symmetric n) B (positiveDetOne h) s ∧
                 (letI := s
                  ∃ _ : IsManifold 𝓘(ℝ, D) ∞ (positiveDetOne h),
                    SmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, Mat n) (matrix (h := h)) ∧
                    ∃ f : (SL n ⧸ H) ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, D)⟯ (positiveDetOne h),
                      (∀ a : SL n, matrix (f (QuotientGroup.mk a)) =
                        slMatrix a * (slMatrix a).transpose) ∧
                      ∀ Q : positiveDetOne h, ∃ p : SL n,
                        (slMatrix p).PosDef ∧ (slMatrix p) ^ 2 = matrix Q ∧
                        (∀ P : Mat n, P.PosDef → P ^ 2 = matrix Q → P = slMatrix p) ∧
                        f.symm Q = QuotientGroup.mk p))

end Specs.GeoEleven.D01.CartanDecomposition
