import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Smooth
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains

noncomputable section

namespace Specs.JointGeometry.GEO13_Fundamental

open _root_.JointGeometry.Smooth (Manifold IsClosedManifold boundary)
open _root_.JointGeometry.Homology.Specs (H HR chains homologyFunctor relativeHomologyFunctor)
open _root_.SmoothManifolds (ModelKind)
open CategoryTheory
open P202Specs.LocalOrientation (IsGenerator)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues boundaryPair interiorPointMap
  boundaryHom boundaryHomSucc)
open P202Specs.RelativeSingularChains (projection)

universe u

abbrev F₂ := ZMod 2

/-- An absolute fundamental class restricts to a generator at every point. -/
def IsAbsoluteClass {M : Type u} [TopologicalSpace M] (n : ℕ)
    (g : H F₂ (TopCat.of M) (n : ℤ)) : Prop :=
  ∀ x : M, IsGenerator F₂ (absoluteLocalValues F₂ n g x)

/-- Relative localization is at the actual ambient pair `(M, M ∖ {x})` for
each point outside the intrinsic boundary. -/
def IsRelativeClass {M : Type u} [TopologicalSpace M] (n : ℕ) (B : Set M)
    (g : HR F₂ (boundaryPair M B) (n : ℤ)) : Prop :=
  ∀ x : {x : M // x ∉ B},
    IsGenerator F₂ ((relativeHomologyFunctor F₂ (n : ℤ)).map (interiorPointMap B x) g)

def closedClassType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M), IsClosedManifold S → H F₂ (TopCat.of M) (n : ℤ)

def closedClassValue : closedClassType.{u} :=
  by
    intro n a M _ S hS
    exact Classical.epsilon (IsAbsoluteClass n)

def relativeClassType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M), HR F₂ (boundaryPair M (boundary S)) (n : ℤ)

def relativeClassValue : relativeClassType.{u} :=
  by
    intro n a M _ _ S
    exact Classical.epsilon (IsRelativeClass n (boundary S))

def boundaryClassType :=
  ∀ {q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold (q + 1) a M), H F₂ (TopCat.of (boundary S)) (q : ℤ)

def boundaryClassValue : boundaryClassType.{u} :=
  by
    intro q a M _ _ S
    exact Classical.epsilon (IsAbsoluteClass q)

def closedClass_spec : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (hS : IsClosedManifold S),
    IsAbsoluteClass n (closedClassValue S hS) ∧
      ∀ g, IsAbsoluteClass n g → g = closedClassValue S hS

def relativeClass_spec : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M),
    IsRelativeClass n (boundary S) (relativeClassValue S) ∧
      ∀ g, IsRelativeClass n (boundary S) g → g = relativeClassValue S

def boundaryClass_spec : Prop :=
  ∀ {q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold (q + 1) a M),
    IsAbsoluteClass q (boundaryClassValue S) ∧
      ∀ g, IsAbsoluteClass q g → g = boundaryClassValue S

abbrev pairExact {M : Type u} [TopologicalSpace M] (B : Set M) :=
  P202.RelativeSingularChains.sequence_shortExact (chains F₂) (boundaryPair M B)

def boundaryClass_eq : Prop :=
  ∀ {q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold (q + 1) a M),
    boundaryHomSucc F₂ (boundary S) (pairExact (boundary S)) q (relativeClassValue S) =
      boundaryClassValue S

def boundaryClass_pushforward : Prop :=
  ∀ {q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold (q + 1) a M),
    (homologyFunctor F₂ (q : ℤ)).map (boundaryPair M (boundary S)).inclusion
      (boundaryClassValue S) = 0

def relativeClass_of_boundary_empty : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M) (hB : boundary S = ∅),
    HomologicalComplex.homologyMap (projection (chains F₂) (boundaryPair M (boundary S)))
      (n : ℤ) (closedClassValue S ⟨inferInstance, hB⟩) = relativeClassValue S

def zeroBoundary : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold 0 a M),
    boundary S = ∅ ∧
      boundaryHom F₂ (boundary S) (pairExact (boundary S)) 0 = 0

end Specs.JointGeometry.GEO13_Fundamental
