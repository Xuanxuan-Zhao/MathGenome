import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SpecialLinearCartan
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.HomogeneousSpace

open Set TopologicalSpace
open scoped Matrix.Norms.Operator ContDiff Manifold Specs.GeoEleven.MatrixGL

noncomputable section

namespace Specs.GeoEleven.D01.SpecialLinearQuotient

open SpecialLinearCartan AutomorphismLie CartanData AdjointPolar
open Specs.GeoEleven.MatrixModels
open Specs.GeoEleven.MatrixGL
open _root_.GeoEleven

/-- The copy of the special orthogonal group inside the special linear group. -/
abbrev orthogonal (n : ℕ) : Subgroup (SL n) :=
  (SOValue n).comap (SLValue n ℝ).subtype

/-- Real symmetric matrices form the ambient vector space for the positive cone. -/
def symmetric (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {A | A.transpose = A}
  zero_mem' := Matrix.transpose_zero
  add_mem' := by
    intro A B hA hB
    change A.transpose = A at hA
    change B.transpose = B at hB
    change (A + B).transpose = A + B
    rw [Matrix.transpose_add, hA, hB]
  smul_mem' := by
    intro r A hA
    change A.transpose = A at hA
    change (r • A).transpose = r • A
    rw [Matrix.transpose_smul, hA]

def positive (n : ℕ) : Set (symmetric n) :=
  {A | A.val.PosDef}

def determinant {n : ℕ} (h : IsOpen (positive n)) :
    (⟨positive n, h⟩ : Opens (symmetric n)) → ℝ :=
  fun A => A.val.val.det

abbrev positiveDetOne {n : ℕ} (h : IsOpen (positive n)) :=
  determinant h ⁻¹' {1}

abbrev matrix {n : ℕ} {h : IsOpen (positive n)} (Q : positiveDetOne h) : Mat n :=
  Q.val.val.val

attribute [local instance] coordinateNorm coordinateNormedSpace AutomorphismLie.endComplete
attribute [local instance] LieRing.ofAssociativeRing

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The compact subgroup from global Cartan decomposition, using negative
transpose in the matrix Lie algebra, is the specified copy of SO(n). -/
def cartanSOType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Mat n) - Module.finrank ℝ ℝ))
  ∀ [c : ChartedSpace A (SL n)] [IsManifold 𝓘(ℝ, A) ∞ (SL n)]
    [LieGroup 𝓘(ℝ, A) ∞ (SL n)],
  SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, Mat n) (slMatrix (n := n)) →
  let L := GroupLieAlgebra 𝓘(ℝ, A) (SL n)
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ A)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := A) (G := SL n)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := A) (G := SL n)
  ∀ (e : L ≃ₗ⁅ℝ⁆ SpecialLinearKilling.SLAlgebra n),
    (∀ v, (e v).val = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat n) (slMatrix (n := n)) 1 v) →
    ∀ (d : Data L), (∀ v, (e (d.theta v)).val = -(e v).val.transpose) →
    ∀ (a : SL n →* identityComponentValue L),
      (∀ g (v : L), (a g).val.val v =
        (show L from Adjoint.adjointLinearValue (E := A) g (show A from v))) →
      (compactSubgroupValue d).comap ((identityComponentValue L).subtype.comp a) =
        orthogonal n

set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous-space diffeomorphism with the ordinary embedded regular
level in the open cone of positive symmetric matrices. -/
def quotientType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  letI := matrixGLChartedSpace n ℝ
  let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Mat n) - Module.finrank ℝ ℝ))
  let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ))
  let D := EuclideanSpace ℝ (Fin (Module.finrank ℝ (symmetric n) - Module.finrank ℝ ℝ))
  let H := orthogonal n
  ∃ c : ChartedSpace A (SL n),
    IsSliceAtlas (E := Mat n) B (SLValue n ℝ : Set (GLValue n ℝ)) c ∧
    (letI := c
     ∃ (_ : IsManifold 𝓘(ℝ, A) ∞ (SL n)) (_ : LieGroup 𝓘(ℝ, A) ∞ (SL n)),
     ∃ (F : Submodule ℝ A) (q : ChartedSpace F (SL n ⧸ H)),
       letI := q
       ∃ _ : IsManifold 𝓘(ℝ, F) ∞ (SL n ⧸ H),
       SmoothSubmersion 𝓘(ℝ, A) 𝓘(ℝ, F) (QuotientGroup.mk : SL n → SL n ⧸ H) ∧
       ∃ (h : IsOpen (positive n)) (s : ChartedSpace D (positiveDetOne h)),
         IsSliceAtlas (E := symmetric n) B (positiveDetOne h) s ∧
         (letI := s
          ∃ _ : IsManifold 𝓘(ℝ, D) ∞ (positiveDetOne h),
          SmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, Mat n) (matrix (h := h)) ∧
          ∃ f : (SL n ⧸ H) ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, D)⟯ (positiveDetOne h),
            (∀ g : SL n, matrix (f (QuotientGroup.mk g)) =
              slMatrix g * (slMatrix g).transpose) ∧
            ∀ Q : positiveDetOne h, ∃ p : SL n,
              (slMatrix p).PosDef ∧ (slMatrix p) ^ 2 = matrix Q ∧
              (∀ P : Mat n, P.PosDef → P ^ 2 = matrix Q → P = slMatrix p) ∧
              f.symm Q = QuotientGroup.mk p))

end Specs.GeoEleven.D01.SpecialLinearQuotient
