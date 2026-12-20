import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.SegmentExtension

set_option autoImplicit false

namespace Specs.Geo0702.Index.IndexParts

open Set MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData P202.LeviCivitaData
  P202.MetricData P202.SecondVariationData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData

universe u


def IndexIntegrable : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (R : CurvatureTensor S)
    (V W : piecewiseC1Fields γ),
    IntervalIntegrable (indexIntegrand g C R (baseCurve γ) a b
      (extendField γ V.val) (extendField γ W.val)) volume a b

def IndexSymmetric : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (_hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (_hR : RepresentsCurvature C R) {m : ℕ∞} (hm : 1 ≤ m),
    let B := indexForm (C := C) g R γ m hm
    let B₀ := fixedIndexForm (C := C) g R γ m hm
    (∀ V W, B V W = B W V) ∧ (∀ V W, B₀ V W = B₀ W V)

def IndexSubdivision : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (R : CurvatureTensor S)
    (P : Partition a b) (V W : γ.Field)
    (_hV : ∀ i, FieldRegularOn 1 γ V (P.piece i))
    (_hW : ∀ i, FieldRegularOn 1 γ W (P.piece i)),
    indexIntegral g R γ V W =
      ∑ i : Fin (P.interiorNodes + 1),
        P202.SecondVariationData.indexForm g C R (baseCurve γ)
          (P.node i.castSucc) (P.node i.succ) (extendField γ V) (extendField γ W)

/-- Restricting the integral to any nondegenerate subinterval agrees with
recomputing the derivatives and tangent within the subinterval. -/
def IndexRestriction : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (R : CurvatureTensor S)
    (V W : piecewiseC1Fields γ) {l r : ℝ} (_hal : a ≤ l) (_hlr : l < r) (_hrb : r ≤ b),
    (∫ t in l..r, indexIntegrand g C R (baseCurve γ) a b
      (extendField γ V.val) (extendField γ W.val) t) =
    P202.SecondVariationData.indexForm g C R (baseCurve γ) l r
      (extendField γ V.val) (extendField γ W.val)

/-- Splitting at any interior point gives two canonical restricted integrals. -/
def IndexSplit : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (R : CurvatureTensor S)
    (V W : piecewiseC1Fields γ) {c : ℝ} (_hac : a < c) (_hcb : c < b),
    indexIntegral g R γ V.val W.val =
      P202.SecondVariationData.indexForm g C R (baseCurve γ) a c
        (extendField γ V.val) (extendField γ W.val) +
      P202.SecondVariationData.indexForm g C R (baseCurve γ) c b
        (extendField γ V.val) (extendField γ W.val)

section
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}

/-- A Jacobi solution on one piece, with the derivative taken within that
closed piece at its two endpoints. Each piece has its own derivative field. -/
def IsJacobiOnPiece (γ : Segment C a b) (R : CurvatureTensor S)
    (J : γ.Field) (K : Set ℝ) : Prop :=
  ∃ D : (t : ℝ) → TangentSpace S (baseCurve γ t),
    ∀ t ∈ K,
      HasCovariantDerivativeWithinAt C (baseCurve γ) (extendField γ J) K t (D t) ∧
      HasCovariantDerivativeWithinAt C (baseCurve γ) D K t
        (-(R.val (baseCurve γ t) (extendField γ J t)
          (γ.phaseRepresentative t).2 (γ.phaseRepresentative t).2))

def IsJacobiOnPieceType := type_of% (@IsJacobiOnPiece.{u})

/-- The boundary sum evaluates each of the two traces within its own piece. -/
noncomputable def jacobiBoundarySum (γ : Segment C a b) (g : RiemannianMetric S)
    (P : Partition a b) (J W : γ.Field) : ℝ :=
  ∑ i : Fin (P.interiorNodes + 1),
    let trace := fun t => pairing g (baseCurve γ t)
      (covariantDerivativeWithin C (baseCurve γ) (extendField γ J) (P.piece i) t)
      (extendField γ W t)
    trace (P.node i.succ) - trace (P.node i.castSucc)

def JacobiBoundarySumType := type_of% (@jacobiBoundarySum.{u})

end

def JacobiGreenOnPartition : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (_hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (P : Partition a b) (J W : γ.Field)
    (_hJ : ∀ i, FieldRegularOn 1 γ J (P.piece i))
    (_hW : ∀ i, FieldRegularOn 1 γ W (P.piece i))
    (_hJac : ∀ i, IsJacobiOnPiece γ R J (P.piece i)),
    indexIntegral g R γ J W = jacobiBoundarySum γ g P J W

def PiecewiseJacobiGreen : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (_hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (P : Partition a b) {m : ℕ∞} (_hm : 1 ≤ m)
    (J W : piecewiseFields m γ)
    (_hJac : ∀ i, IsJacobiOnPiece γ R J.val (P.piece i)),
    ∃ Q : Partition a b,
      (∀ i, ∃ j, Q.piece i ⊆ P.piece j) ∧
      (∀ i, FieldRegularOn 1 γ J.val (Q.piece i) ∧ FieldRegularOn 1 γ W.val (Q.piece i)) ∧
      indexIntegral g R γ J.val W.val = jacobiBoundarySum γ g Q J.val W.val

/-- For a Jacobi field on the entire segment, the internal traces cancel. -/
def JacobiGreen : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (_hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (_hR : RepresentsCurvature C R)
    {m : ℕ∞} (_hm : 1 ≤ m) (J D : γ.Field) (W : piecewiseFields m γ)
    (_hJac : γ.IsJacobiJet R J D),
    indexIntegral g R γ J W.val =
      pairing g (baseCurve γ b) (γ.fieldRepresentative D b) (extendField γ W.val b) -
      pairing g (baseCurve γ a) (γ.fieldRepresentative D a) (extendField γ W.val a)

def JacobiGreenFixed : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {a b : ℝ} {γ : Segment C a b} (g : RiemannianMetric S) (_hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (_hR : RepresentsCurvature C R)
    {m : ℕ∞} (hm : 1 ≤ m) (J W : fixedEndpoints γ (piecewiseFields m γ))
    (D : γ.Field) (_hJac : γ.IsJacobiJet R J.val.val D),
    fixedIndexForm g R γ m hm J W = 0

end Specs.Geo0702.Index.IndexParts
