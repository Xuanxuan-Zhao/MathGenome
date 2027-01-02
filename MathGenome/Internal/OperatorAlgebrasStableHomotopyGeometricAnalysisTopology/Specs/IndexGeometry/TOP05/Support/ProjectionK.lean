import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result5_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

noncomputable section
namespace IndexGeometry.TOP05.ProjectionK
open AN10 AN10.StableData.Spec AN10.Star.Spec AN10.StableOperations.Spec
open AN10.D01.Groups.Spec Swan BundleKSpec Algebra
universe u v
set_option maxHeartbeats 1500000
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
abbrev Rep (X : Type u) [TopologicalSpace X] [CompactSpace X] := Projections C(X,ℂ)
abbrev Image (p : Rep X) := ↥(LinearMap.range (CStarMatrix.ofMatrix.symm p.2.val).mulVecLin)

def Represents (E : PlaneBundle ℂ X) (p : Rep X) : Prop :=
  ∃ S : Sections E, Nonempty (Γ S ≃ₗ[C(X,ℂ)] Image p)

/-- Range modules present the monoid of finite projectives, including its direct sum. -/
def modulesType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X],
  (∀ (D : Type v) [AddCommGroup D] [Module C(X,ℂ) D],
    Module.Finite C(X,ℂ) D ∧ Module.Projective C(X,ℂ) D ↔
    ∃ p : Rep X, Nonempty (D ≃ₗ[C(X,ℂ)] Image p)) ∧
  (∀ p q : Rep X, Nonempty (Image p ≃ₗ[C(X,ℂ)] Image q) ↔ StableEquivalent _ p q) ∧
  ∀ p q : Rep X, ∃ h : Projection C(X,ℂ) (blockSum p.2.val q.2.val),
    Nonempty ((Image p × Image q) ≃ₗ[C(X,ℂ)] Image (X:=X) ⟨_,_,h⟩)

def bundlesType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X],
  (∀ E : PlaneBundle ℂ X, ∃ p, Represents E p) ∧
  (∀ p : Rep X, ∃ E, Represents E p) ∧
  ∀ {E F : PlaneBundle ℂ X} {p q : Rep X}, Represents E p → Represents F q →
    (Nonempty (E.Iso F) ↔ StableEquivalent _ p q) ∧
    (Nonempty (E.Iso F) ↔ StableProjectionPath _ p q) ∧
    ∃ h : Projection C(X,ℂ) (blockSum p.2.val q.2.val), Represents (E.sum F) ⟨_,_,h⟩

/-- Pullback is entrywise precomposition on representatives. -/
def pullType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (f : C(Y,X)) {E : PlaneBundle ℂ X} {p : Rep X}, Represents E p →
    ∃ h : Projection C(Y,ℂ) (amplify (fun a : C(X,ℂ) => a.comp f) p.2.val),
      Represents (E.pullback f) ⟨_,_,h⟩

/-- On generators, the first equivalence takes sections in the projective
monoid presentation above. The second inserts the projection into the
forced unitization. These formulas and pullType specify naturality. -/
def groupsType : Prop :=
  ∃ (l : projectionMonoid.{u}) (r : scalarRank.{u}),
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    letI := vMonoidWith l C(X,ℂ)
    letI := vMonoidWith l (ForcedUnitization C(X,ℂ))
    ∃ (e : K0 X ≃+ GVWith l C(X,ℂ)) (k : GVWith l C(X,ℂ) ≃+ K0With l r C(X,ℂ)),
    ∀ {E : PlaneBundle ℂ X} {p : Rep X}, Represents E p →
      e (ofBundle E) = GrothendieckAddGroup.of (Quot.mk (StableEquivalent _) p) ∧
      ∃ h : Projection (ForcedUnitization C(X,ℂ)) (amplify (inclusion C(X,ℂ)) p.2.val),
        (k (e (ofBundle E))).val = D01.Basics.Spec.gen l h
end IndexGeometry.TOP05.ProjectionK
