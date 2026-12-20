import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.ShortJacobi
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.FiniteInertia

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

namespace Specs.Geo0702.Index.NodalReduction

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
open Specs.Geo0702.Index.ShortJacobi

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)}
  {a b : ℝ} (γ : Segment C a b) (P : Partition a b)

def nodeTime (j : Fin (P.interiorNodes + 2)) : Icc a b :=
  ⟨P.node j, by
    constructor
    · simpa only [P.first] using P.strictMono.monotone (Fin.zero_le j)
    · simpa only [P.last] using P.strictMono.monotone (Fin.le_last j)⟩

abbrev interiorTime (j : Fin P.interiorNodes) : Icc a b :=
  nodeTime P j.succ.castSucc

abbrev NodalValues :=
  (j : Fin P.interiorNodes) → TangentSpace S (γ.phase (interiorTime P j)).1

theorem pieceOrder (i : Fin (P.interiorNodes + 1)) : P.node i.castSucc < P.node i.succ :=
  P.strictMono (Fin.castSucc_lt_succ (i := i))

def pieceSegment (i : Fin (P.interiorNodes + 1)) :=
  subsegment γ (pieceOrder P i) (P.piece_subset i)

def restrictField (i : Fin (P.interiorNodes + 1)) :
    γ.Field →ₗ[ℝ] (pieceSegment γ P i).Field where
  toFun V t := V ⟨t, P.piece_subset i t.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev FixedFields := fixedEndpoints γ (piecewiseSmoothFields γ)

def nodeEvaluation : FixedFields γ →ₗ[ℝ] NodalValues γ P where
  toFun V j := V.val.val (interiorTime P j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def brokenJacobi (R : CurvatureTensor S) : Submodule ℝ (FixedFields γ) :=
  ⨅ i, (jacobiFields (pieceSegment γ P i) R).comap
    ((restrictField γ P i).comp
      ((piecewiseSmoothFields γ).subtype.comp (FixedFields γ).subtype))

/-- The nodal form is the pullback of the fixed-endpoint index form by
the linear interpolant. -/
noncomputable def nodalForm (g : RiemannianMetric S) (R : CurvatureTensor S)
    (j : NodalValues γ P →ₗ[ℝ] FixedFields γ) :
    LinearMap.BilinForm ℝ (NodalValues γ P) :=
  (fixedIndexForm g R γ ⊤ (by simp)).compl₁₂ j j

/-- The index is realized by a finite-dimensional negative subspace. -/
def Attains {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (k : ℕ∞) : Prop :=
  ∃ U : Submodule ℝ V, FiniteDimensional ℝ U ∧
    (∀ x ∈ U, x ≠ 0 → B x x < 0) ∧ k = (Module.finrank ℝ U : ℕ∞)

/-- A linear interpolant identifies the nodal values with the broken Jacobi
subspace, with the fields zero at the nodes forming a positive orthogonal summand. -/
def NodalConclusion {V N : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup N] [Module ℝ N] (J : Submodule ℝ V)
    (ev : V →ₗ[ℝ] N) (B : LinearMap.BilinForm ℝ V) : Prop :=
  ∃ e : N ≃ₗ[ℝ] J,
    let j := J.subtype.comp e.toLinearMap
    let Q := B.compl₁₂ j j
    (∀ x, ev (j x) = x) ∧
    (∀ v : V, ∃! p : J × ev.ker, p.1.val + p.2.val = v) ∧
    (∀ v : J, ∀ w : ev.ker, B v.val w.val = 0) ∧
    (∀ w : ev.ker, w ≠ 0 → 0 < B w.val w.val) ∧
    Q.IsSymm ∧ FormIndex.index B = FormIndex.index Q ∧
    FormIndex.nullity B = FormIndex.nullity Q ∧
    FiniteDimensional ℝ (FormIndex.radical B) ∧ Attains B (FormIndex.index B)

/-- On a subdivision whose pieces have positive fixed-endpoint index forms,
the whole fixed-endpoint index form reduces to its finite nodal form. -/
def Reduction : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {a b : ℝ} (γ : Segment C a b) (P : Partition a b),
    (∀ i, PositiveFixedIndex g R (pieceSegment γ P i)) →
    ∃ e : NodalValues γ P ≃ₗ[ℝ] brokenJacobi γ P R,
      let ev := nodeEvaluation γ P
      let B := fixedIndexForm g R γ ⊤ le_top
      let j := (brokenJacobi γ P R).subtype.comp e.toLinearMap
      let Q := nodalForm γ P g R j
      (∀ x, ev (j x) = x) ∧
      (∀ V : FixedFields γ, ∃! p : brokenJacobi γ P R × ev.ker,
        p.1.val + p.2.val = V) ∧
      (∀ J : brokenJacobi γ P R, ∀ W : ev.ker, B J.val W.val = 0) ∧
      (∀ W : ev.ker, W ≠ 0 → 0 < B W.val W.val) ∧ Q.IsSymm ∧
      fixedIndex g R γ ⊤ le_top = @FormIndex.index (NodalValues γ P) Pi.addCommGroup inferInstance Q ∧
      fixedNullity g R γ ⊤ le_top = @FormIndex.nullity (NodalValues γ P) Pi.addCommGroup inferInstance Q ∧
      fixedNullity g R γ ⊤ le_top < Cardinal.aleph0 ∧
      ∃ (U : Submodule ℝ (FixedFields γ)) (k : ℕ),
        Module.rank ℝ U = (k : Cardinal) ∧
        (∀ x ∈ U, x ≠ 0 → B x x < 0) ∧ fixedIndex g R γ ⊤ le_top = (k : ℕ∞)

end Specs.Geo0702.Index.NodalReduction
