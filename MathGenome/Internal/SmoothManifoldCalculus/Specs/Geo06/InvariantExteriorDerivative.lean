import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VectorFieldLieBracket

/-! The invariant evaluation of the exterior derivative (GEO-06 C04.04). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.InvariantExteriorDerivative

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.PartitionData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.CovectorData
  _root_.SmoothManifolds.VectorFieldData _root_.SmoothManifolds.LieBracketData

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S}

/-- Scalar evaluation after omitting the indicated field. -/
def omittedEvaluation {k : ℕ} (ω : Field S k)
    (X : Fin (k+1) → SmoothField C.tangent) (i : Fin (k+1)) (p : M) : ℝ :=
  evaluate (TangentSpace S p) k (ω p) (i.removeNth (fun j => (X j).val p))

/-- The pair `(i.castSucc, j.succ)` ranges over the original pairs of slots
with strictly increasing indices as `i ≤ j`. Delete the smaller slot first,
then the slot of index `j` in the shortened tuple, and insert the bracket first. -/
def bracketSum (b : SmoothField C.tangent → SmoothField C.tangent → SmoothField C.tangent) :
    (k : ℕ) → Field S k → (Fin (k+1) → SmoothField C.tangent) → M → ℝ
  | 0, _, _, _ => 0
  | k+1, ω, X, p =>
    ∑ i : Fin (k+1), ∑ j ∈ Finset.Ici i, (-1 : ℝ)^(i.val+j.val+1) *
      evaluate (TangentSpace S p) (k+1) (ω p)
        (Matrix.vecCons ((b (X i.castSucc) (X j.succ)).val p)
          (j.removeNth (i.castSucc.removeNth (fun l => (X l).val p))))

/-- Both sums use the intrinsic tangent fibers. A field differentiates the
germ of the indicated scalar evaluation at the point of evaluation. -/
def invariantSum {k : ℕ}
    (b : SmoothField C.tangent → SmoothField C.tangent → SmoothField C.tangent)
    (ω : Field S k) (X : Fin (k+1) → SmoothField C.tangent)
    (hf : ∀ i, ScalarSmooth S.smoothStructure.val (omittedEvaluation ω X i)) (p : M) : ℝ :=
  (∑ i : Fin (k+1), (-1 : ℝ)^i.val *
    ((X i).val p).val (functionGerm S (omittedEvaluation ω X i) (hf i) p)) +
  bracketSum b k ω X p

/-- The invariant sum equals evaluation of the derivative and is additive and
smooth-function homogeneous in every field. The smoothness of the scalar
evaluations used in the sum is part of the conclusion. -/
def HasInvariantEvaluation {k : ℕ} (ω : Field S k) (η : Field S (k+1)) : Prop :=
  ∀ (b : SmoothField C.tangent → SmoothField C.tangent → SmoothField C.tangent),
    BracketOperation b →
    ∃ hf : ∀ (X : Fin (k+1) → SmoothField C.tangent) i,
        ScalarSmooth S.smoothStructure.val (omittedEvaluation ω X i),
      let R := fun X => invariantSum b ω X (hf X)
      (∀ X p, R X p =
        evaluate (TangentSpace S p) (k+1) (η p) (fun i => (X i).val p)) ∧
      (∀ (X : Fin (k+1) → SmoothField C.tangent) (i : Fin (k+1))
          (Y Z W : SmoothField C.tangent), (∀ p, W.val p = Y.val p + Z.val p) →
        ∀ p, R (Function.update X i W) p =
          R (Function.update X i Y) p + R (Function.update X i Z) p) ∧
      (∀ (X : Fin (k+1) → SmoothField C.tangent) (i : Fin (k+1))
          (h : GlobalSmooth S) (Y W : SmoothField C.tangent),
        (∀ p, W.val p = h.val p • Y.val p) →
        ∀ p, R (Function.update X i W) p = h.val p * R (Function.update X i Y) p)

/-- The formula and smooth-function multilinearity for the exterior derivative
of every smooth form, including degree zero. -/
def invariant_evaluationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (C : CotangentBundle S) (k : ℕ) (B : FormBundle C k) (ω : Field S k),
    IsForm B ω → HasInvariantEvaluation (C := C) ω
      (ExteriorDerivative.exteriorDerivativeValue C k ω)

/-- On each open submanifold, evaluate the restricted derivative using
arbitrary fields on that open submanifold. -/
def invariant_evaluation_on_openType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (C : CotangentBundle S) (s : Set M) (hs : IsOpen s),
    ∃ (T : SmoothManifold n a s) (hi : IsSmoothMap T S Subtype.val),
      T.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas S.smoothStructure.val s hs) ∧
      ∀ (A : CotangentBundle T) (k : ℕ) (B : FormBundle C k) (ω : Field S k), IsForm B ω →
        let res : ∀ {j : ℕ}, Field S j → Field T j :=
          @FormPullback.smoothPullbackValue n n a a s M _ _ T S Subtype.val hi
        HasInvariantEvaluation (C := A) (res ω) (res (ExteriorDerivative.exteriorDerivativeValue C k ω))

end Specs.Geo06.InvariantExteriorDerivative
