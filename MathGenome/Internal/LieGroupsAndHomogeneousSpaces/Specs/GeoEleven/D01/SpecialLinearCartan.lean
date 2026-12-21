import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SpecialLinearKilling
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.PositiveLogSmooth
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SORotations
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped Matrix.Norms.Operator ContDiff Manifold Specs.GeoEleven.MatrixGL
open NormedSpace

namespace Specs.GeoEleven.D01.SpecialLinearCartan

open MatrixModels SpecialLinearKilling Specs.GeoEleven.MatrixGL
open _root_.GeoEleven

attribute [local instance] LieRing.ofAssociativeRing

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
open Specs.GeoEleven.D01

abbrev SL (n : ℕ) := ↥(SLValue n ℝ)
abbrev SO (n : ℕ) := ↥(SOValue n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

abbrev slMatrix {n : ℕ} := subgroupMatrixValValue (SLValue n ℝ)
abbrev soMatrix {n : ℕ} := subgroupMatrixValValue (SOValue n)

set_option backward.isDefEq.respectTransparency false in
/-- The standard embedded real Lie group has the trace-zero Lie algebra, with
negative transpose as Cartan involution. Its two eigenspaces are the skew and
symmetric trace-zero matrices. -/
def cartanType : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    letI := matrixGLChartedSpace n ℝ
    let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Mat n) - Module.finrank ℝ ℝ))
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ))
    (∃ c : ChartedSpace A (SL n),
      IsSliceAtlas (E := Mat n) B (SLValue n ℝ : Set (GLValue n ℝ)) c ∧
      (letI := c
       ∃ _ : IsManifold 𝓘(ℝ, A) ∞ (SL n), ∃ _ : LieGroup 𝓘(ℝ, A) ∞ (SL n),
         SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, Mat n) (slMatrix (n := n)) ∧
         ∃ e : GroupLieAlgebra 𝓘(ℝ, A) (SL n) ≃ₗ⁅ℝ⁆ SLAlgebra n,
           ∀ v, (e v).val = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat n) (slMatrix (n := n)) 1 v)) ∧
    ∃ d : CartanData.Data (SLAlgebra n),
      (∀ X : SLAlgebra n, (d.theta X).val = -X.val.transpose) ∧
      (∀ X : SLAlgebra n, X ∈ CartanData.kValue (SLAlgebra n) d ↔
        X.val.transpose = -X.val) ∧
      (∀ X : SLAlgebra n, X ∈ CartanData.pValue (SLAlgebra n) d ↔
        X.val.transpose = X.val)

def centerScalarType : Prop :=
  ∀ (n : ℕ) (_ : 2 ≤ n) (g : SL n),
    g ∈ Subgroup.center (SL n) ↔
      ∃ r : ℝ, r ^ n = 1 ∧ slMatrix g = Matrix.scalar (Fin n) r

def centerFiniteType : Prop :=
  ∀ n : ℕ, 1 ≤ n → Finite (Subgroup.center (SL n))

def oneSubsingletonType : Prop := Subsingleton (SL 1)

/-- The positive left polar factor is the unique positive square root of
the Gram matrix. Its logarithm is symmetric and traceless. -/
def polarType : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n) (g : SL n),
    ∃ (P H : Mat n) (k : SO n),
      P.PosDef ∧ P.det = 1 ∧ P ^ 2 = slMatrix g * (slMatrix g).transpose ∧
      (∀ Q : Mat n, Q.PosDef → Q ^ 2 = slMatrix g * (slMatrix g).transpose → Q = P) ∧
      H.transpose = H ∧ H.trace = 0 ∧ exp H = P ∧ slMatrix g = P * soMatrix k

def pathConnectedType : Prop :=
  ∀ n : ℕ, 1 ≤ n → PathConnectedSpace (SL n)

end Specs.GeoEleven.D01.SpecialLinearCartan
