import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
namespace IndexGeometry.AN10.Compacts.Spec
open ExpandedFA.CStar
universe u

def SequenceSpaceType := Type
abbrev SequenceSpace : SequenceSpaceType := ↥(lp (fun _ : ℕ => ℂ) 2)

def basisVectorType := ℕ → SequenceSpace
def basisVector : basisVectorType := fun i => lp.single 2 i 1

def e11Type := Star.Spec.Operator SequenceSpace
def e11 : e11Type :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0)

def compactIdealType := Star.Spec.ClosedTwoSidedIdeal (Star.Spec.Operator SequenceSpace)
def compactIdeal : compactIdealType where
  toSubmodule := compactOperator (RingHom.id ℂ) SequenceSpace SequenceSpace
  isClosed := isClosed_setOfPred_isCompactOperator
  isTwoSided := by
    constructor
    · intro a x hx
      exact IsCompactOperator.clm_comp (f := x) hx a
    · intro x a hx
      exact IsCompactOperator.comp_clm (f := x) hx a

instance compactClosed : IsClosed (IdealApproximateIdentities.starCore compactIdeal :
    Set (Star.Spec.Operator SequenceSpace)) :=
  IdealApproximateIdentities.starCore_isClosed _

def KType := Type
abbrev K : KType := ↥(IdealApproximateIdentities.starCore compactIdeal)

abbrev H (A : Type u) [NonUnitalCStarAlgebra A] :=
  ↥(lp (FaithfulGNS.gnsFamily (Unitization ℂ A)).H 2)
abbrev tensorSpace (A : Type u) [NonUnitalCStarAlgebra A] :=
  ↥(lp (fun _ : ℕ => H A) 2)

def representationType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  Star.Spec.Representation A (H A)
def representation : representationType.{u} := fun A _ =>
  (FaithfulGNS.sumRepresentation (FaithfulGNS.gnsFamily (Unitization ℂ A))).toNonUnitalStarAlgHom.comp
    (Star.Spec.inclusion A)

def blockType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  ℕ → ℕ → A → Star.Spec.Operator (tensorSpace A)
def block : blockType.{u} := fun A _ i j a =>
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H A) 2 i).comp
    ((representation A a).comp (lp.evalCLM ℂ (fun _ : ℕ => H A) 2 j))

def finiteCornerType := ∀ (A : Type u) [NonUnitalCStarAlgebra A] (m : ℕ),
  Matrix (Fin m) (Fin m) A → Star.Spec.Operator (tensorSpace A)
def finiteCorner : finiteCornerType.{u} := fun A _ _ x =>
  ∑ i, ∑ j, block A i.val j.val (x i j)

def finiteCorners (A : Type u) [NonUnitalCStarAlgebra A] :=
  ⋃ m : ℕ, Set.range (finiteCorner A m)

def stableAlgebra (A : Type u) [NonUnitalCStarAlgebra A] :=
  (NonUnitalStarAlgebra.adjoin ℂ (finiteCorners A)).topologicalClosure

instance stableClosed (A : Type u) [NonUnitalCStarAlgebra A] :
    IsClosed (stableAlgebra A : Set (Star.Spec.Operator (tensorSpace A))) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

def stabilizationType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  Set (Star.Spec.Operator (tensorSpace A))
def stabilization : stabilizationType.{u} := fun A _ => closure (finiteCorners A)

def BType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Type u
abbrev B : BType.{u} := fun A _ => ↥(stableAlgebra A)

def cornerType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], A → B A
def corner : cornerType.{u} := fun A _ a =>
  ⟨finiteCorner A 1 (fun _ _ => a), NonUnitalStarSubalgebra.le_topologicalClosure _
    (NonUnitalStarAlgebra.subset_adjoin ℂ (finiteCorners A)
      (Set.mem_iUnion.mpr ⟨1, (fun _ _ => a), rfl⟩))⟩

def stable_eq : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  (stableAlgebra A : Set (Star.Spec.Operator (tensorSpace A))) = stabilization A

def faithful : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Isometry (representation A)

def compact_iff : Prop := ∀ T : Star.Spec.Operator SequenceSpace,
  T ∈ IdealApproximateIdentities.starCore compactIdeal ↔ IsCompactOperator T

def corner_eq : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A),
  (corner A a).val = block A 0 0 a

end IndexGeometry.AN10.Compacts.Spec
