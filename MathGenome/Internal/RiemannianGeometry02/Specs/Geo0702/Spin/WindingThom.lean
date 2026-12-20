import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.FibreGenerator
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.BasicFundamentalGroups

noncomputable section

open CategoryTheory HomologicalComplex
open scoped unitInterval
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.Topology P202Specs.Topology.BasicFundamentalGroups
open Geo0702.FibreGenerator.Spec

namespace Geo0702.WindingThom.Spec

abbrev complexPair := fibrePair ℂ
abbrev Triangle := simplexPair 2 ⟶ complexPair
abbrev K := ordinaryFunctor ℤ ℤ

/-- Radial projection with no change in the complex argument. -/
def radial : C(complexPair.sub, Circle) where
  toFun z := ⟨z.val / (‖z.val‖ : ℂ), by
    have hz : z.val ≠ 0 := z.property
    exact mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div
      (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))

def facePath (t : Triangle) (i : Fin 3) :
    Path (t.restrict (boundaryFace i (Convexity.StdSimplex.single 0)))
      (t.restrict (boundaryFace i (Convexity.StdSimplex.single 1))) where
  toContinuousMap := t.restrict.hom.comp ((boundaryFace i).comp
    ⟨Convexity.StdSimplex.homeomorphI.symm, Convexity.StdSimplex.homeomorphI.symm.continuous⟩)
  source' := by simp
  target' := by simp

def vertex (t : Triangle) (i : Fin 3) (h : (Convexity.StdSimplex.single i : P202.Cellular.StandardSimplex 2) ∈
    (simplexPair 2).subspace) : complexPair.sub :=
  t.restrict ⟨_, h⟩

private theorem vertex_mem (i : Fin 3) :
    (Convexity.StdSimplex.single i : P202.Cellular.StandardSimplex 2) ∈ (simplexPair 2).subspace := by
  refine ⟨i + 1, ?_⟩
  have h : i + 1 ≠ i := by fin_cases i <;> decide
  exact Finsupp.single_eq_of_ne h

abbrev corner (t : Triangle) (i : Fin 3) := vertex t i (vertex_mem i)

private theorem face_vertex (t : Triangle) (i : Fin 3) (j : Fin 2) :
    t.restrict (boundaryFace i (Convexity.StdSimplex.single j)) = corner t (i.succAbove j) := by
  apply Subtype.ext
  apply congrArg (fun x : P202.Cellular.StandardSimplex 2 => t.map x)
  exact Convexity.StdSimplex.map_single _ _

def edge (t : Triangle) (i : Fin 3) :
    Path (corner t (i.succAbove 0)) (corner t (i.succAbove 1)) :=
  (facePath t i).cast (face_vertex t i 0).symm (face_vertex t i 1).symm

/-- Traverse vertices 0, 1, 2, 0 in that order. -/
def boundaryLoop (t : Triangle) : Path (corner t 0) (corner t 0) :=
  ((edge t 2).trans (edge t 0)).trans (edge t 1).symm

def normalizingMap (t : Triangle) : C(complexPair.sub, Circle) :=
  ⟨fun z => radial z / radial (corner t 0), radial.continuous.div' continuous_const⟩

def normalizedLoop (t : Triangle) : Path (1 : Circle) 1 :=
  ((boundaryLoop t).map (normalizingMap t).continuous).cast
    (div_self' _).symm (div_self' _).symm

/-- The signed chain in the punctured plane, with the inherited +, −, + face order. -/
def boundaryChain (t : Triangle) : (K.obj complexPair.sub).X 1 :=
  (K.map t.restrict).f 1 (orientedBoundaryZ ℤ ℤ 1 1)

abbrev relativeChain := relativeAffineChain ℤ ℤ 2 1

def relativeClass (t : Triangle)
    (hz : (ordinary ℤ ℤ (simplexPair 2)).d 2 1 relativeChain = 0) :
    relativeHomology ℤ ℤ complexPair 2 :=
  (relativeHomologyFunctor ℤ ℤ 2).map t
    (classOf ℤ (ordinary ℤ ℤ (simplexPair 2)) 2 relativeChain hz)

def connectingBoundary_type : Prop :=
  ∃ h : P202Specs.ChainLES.DegreewiseShortExact (sequence K complexPair),
    ∀ t : Triangle,
    ∃ (hz : (ordinary ℤ ℤ (simplexPair 2)).d 2 1 relativeChain = 0)
      (hb : (K.obj complexPair.sub).d 1 0 (boundaryChain t) = 0),
      P202Specs.ChainLES.connecting h 2 1 (by decide) (relativeClass t hz) =
        classOf ℤ (K.obj complexPair.sub) 1 (boundaryChain t) hb

def evaluation_eq_winding_type : Prop :=
  ∃ e : Pi1 Circle 1 ≃* Multiplicative ℤ,
    (∀ (a : SourcePath (1 : Circle) 1) (L : C(unitInterval, ℝ)),
      (∀ s, circleCover (L s) = a s) → L 0 = 0 →
      ((e (loopClass a)).toAdd : ℝ) = L 1) ∧
    ∀ (t : Triangle) (c : FibreCohomology ℤ ℂ 2),
      (∀ a : InteriorWeights 2, EvaluatesTo ℤ Complex.basisOneI a c 1) →
      ∃ hz : (ordinary ℤ ℤ (simplexPair 2)).d 2 1 relativeChain = 0,
        Geo0702.Cohomology.Spec.relativeEval ℤ complexPair 2 c (relativeClass t hz) =
          (e (loopClass (normalizedLoop t))).toAdd

end Geo0702.WindingThom.Spec
