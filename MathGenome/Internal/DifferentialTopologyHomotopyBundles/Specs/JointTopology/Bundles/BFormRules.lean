import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BForms
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch07.Cartan

namespace JointTopology.Bundles.FormRules
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds ModelData TangentData VectorFieldData LieBracketData
  ExteriorData CartanData MaximalFlowData PartitionData CovectorData FormData
noncomputable section
universe u
set_option maxHeartbeats 800000

variable {n m d r k l q : ℕ} {M N G : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace G] [Group G]
  {a b : ModelKind} {S : Manifold n a M} {T : Manifold m b N}
  {L : Manifold d .euclidean G}

def shift (h : k = l) : smoothFormValue S k →ₗ[ℝ] smoothFormValue S l :=
  h ▸ (LinearMap.id : smoothFormValue S k →ₗ[ℝ] smoothFormValue S k)

def expand {I : Type} [Fintype I] (L : Manifold d .euclidean G)
    (x : I → PrincipalLieAlgebra L) (A : I → smoothFormValue S k) : LieForm S L k :=
  fun t => ∑ i, principalLieCoordinates L (x i) t • A i

def matrixExpand {I : Type} [Fintype I] (x : I → Matrix (Fin r) (Fin r) ℝ)
    (A : I → smoothFormValue S k) : formMatrixValue S k (Fin r) (Fin r) :=
  Matrix.of fun t s => ∑ i, x i t s • A i

def naturalType : Prop :=
  ∀ {n m d r k l : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    {N : Type u} [TopologicalSpace N] {b : ModelKind}
    {G : Type u} [TopologicalSpace G] [Group G] {L : Manifold d .euclidean G}
    (S : Manifold n a M) (T : Manifold m b N) (H : LieStructure L)
    (f : M → N) (hf : IsSmooth S T f) (A : VectorForm T r k)
    (B : LieForm T L k) (C : LieForm T L l),
  vectorDerivative (vectorDerivative A) = 0 ∧
  vectorPullback f hf (vectorDerivative A) = vectorDerivative (vectorPullback f hf A) ∧
  vectorPullback f hf (formBracket H B C) =
    formBracket H (vectorPullback f hf B) (vectorPullback f hf C)

def scalarType : Prop :=
  ∀ {n m k l : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    {N : Type u} [TopologicalSpace N] {b : ModelKind}
    (S : Manifold n a M) (T : Manifold m b N)
    (f : M → N) (hf : IsSmooth S T f) (A : smoothFormValue T k)
    (B : smoothFormValue T l),
  pullbackValue f hf _ (wedgeValue A B) =
    wedgeValue (pullbackValue f hf _ A) (pullbackValue f hf _ B) ∧
  exteriorDerivativeValue T _ (wedgeValue A B) =
    shift (by omega) (wedgeValue (exteriorDerivativeValue T k A) B) +
    (-1 : ℝ)^k • wedgeValue A (exteriorDerivativeValue T l B)

def expansionType : Prop :=
  ∀ {n d k l : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    {G : Type u} [TopologicalSpace G] [Group G] {L : Manifold d .euclidean G}
    (S : Manifold n a M) (H : LieStructure L)
    {I J : Type} [Fintype I] [Fintype J] (x : I → PrincipalLieAlgebra L)
    (y : J → PrincipalLieAlgebra L) (A : I → smoothFormValue S k)
    (B : J → smoothFormValue S l) (t : Fin d),
  formBracket H (expand L x A) (expand L y B) t =
    ∑ i, ∑ j, principalLieCoordinates L (principalLieBracket H (x i) (y j)) t •
      wedgeValue (A i) (B j)

def matrixType : Prop :=
  ∀ {n r k l : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    (S : Manifold n a M) {I J : Type} [Fintype I] [Fintype J]
    (x : I → Matrix (Fin r) (Fin r) ℝ) (y : J → Matrix (Fin r) (Fin r) ℝ)
    (A : I → smoothFormValue S k) (B : J → smoothFormValue S l) (t s : Fin r),
  matrixWedgeValue (matrixExpand x A) (matrixExpand y B) t s =
    ∑ i, ∑ j, (x i * y j) t s • wedgeValue (A i) (B j) ∧
  gradedCommutatorValue (matrixExpand x A) (matrixExpand y B) t s =
    ∑ i, ∑ j, (x i * y j - y j * x i) t s • wedgeValue (A i) (B j)

def gradedType : Prop :=
  ∀ {n d k l : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    {G : Type u} [TopologicalSpace G] [Group G] {L : Manifold d .euclidean G}
    (S : Manifold n a M) (H : LieStructure L)
    (A : LieForm S L k) (B : LieForm S L l) (t : Fin d),
  formBracket H A B t = -((-1 : ℝ)^(k*l) • shift (Nat.add_comm l k) (formBracket H B A t)) ∧
  vectorDerivative (formBracket H A B) t =
    shift (by omega) (formBracket H (vectorDerivative A) B t) +
    (-1 : ℝ)^k • formBracket H A (vectorDerivative B) t

def jacobiType : Prop :=
  ∀ {n d k l q : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    {G : Type u} [TopologicalSpace G] [Group G] {L : Manifold d .euclidean G}
    (S : Manifold n a M) (H : LieStructure L)
    (A : LieForm S L k) (B : LieForm S L l) (C : LieForm S L q) (t : Fin d),
  formBracket H A (formBracket H B C) t =
    shift (by omega) (formBracket H (formBracket H A B) C t) +
    (-1 : ℝ)^(k*l) • shift (by omega) (formBracket H B (formBracket H A C) t)

def cartanType : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    (S : Manifold n a M) (A : VectorForm S r 1)
    (X : SmoothField (cotangentValue S).tangent) (F : CurveFamily M)
    (O : Set M) (i : Fin r),
  IsLocalFlowOn X F O →
  ∃ g : smoothFormValue S 0, g.val = contraction (cotangentValue S) X.val 1 (A i).val ∧
    HasFlowLieDerivativeOn (cotangentValue S) F 1 (A i).val
      ((exteriorDerivativeValue S 0 g).val +
        contraction (cotangentValue S) X.val 2 (vectorDerivative A i).val) O

def fieldsType : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    (S : Manifold n a M) (A : VectorForm S r 1)
    (X Y : SmoothField (cotangentValue S).tangent)
    (br : SmoothField (cotangentValue S).tangent → SmoothField (cotangentValue S).tangent →
      SmoothField (cotangentValue S).tangent) (i : Fin r),
  BracketOperation br →
  ∃ (f g : M → ℝ) (hf : PartitionData.ScalarSmooth S.smoothStructure.val f)
    (hg : PartitionData.ScalarSmooth S.smoothStructure.val g),
    (∀ p, f p = evaluate (TangentData.TangentSpace S p) 1 ((A i).val p) (fun _ => X.val p)) ∧
    (∀ p, g p = evaluate (TangentData.TangentSpace S p) 1 ((A i).val p) (fun _ => Y.val p)) ∧
    ∀ p, evaluate (TangentData.TangentSpace S p) 2 ((vectorDerivative A i).val p) ![X.val p,Y.val p] =
      (X.val p).val (functionGerm S g hg p) - (Y.val p).val (functionGerm S f hf p) -
      evaluate (TangentData.TangentSpace S p) 1 ((A i).val p) (fun _ => (br X Y).val p)

end
end JointTopology.Bundles.FormRules
