import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HomotopyLES

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular JointTopology JointTopology.Homotopy
open HReplacements.Spec
universe u
namespace IndexGeometry.TOP05.ConnectedLiftSpec
open Spaces

variable {V W : BasedSpace.{u}} (p : Maps V W)

def extendsOver (X : Type u) [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (h : C(X,W)) (a : C(A,mappingPath p.hom)),
    (∀ z, pathProj p.hom (a z) = h z.val) →
    ∃ l : C(X,mappingPath p.hom), (∀ z : A, l z.val = a z) ∧
      ∀ x, pathProj p.hom (l x) = h x

def relative : Prop :=
  ∀ {V W : BasedSpace.{u}} (p : Maps V W), IsCGWH V → IsCGWH W →
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (R : RelativeCWAttachment X A),
    (HPi.Spec.weakEquivalence p.hom ∨
      ∃ k, connectedMap k p ∧ ∀ n, Nonempty (R.layer n).Index → n ≤ k) →
    extendsOver p X A

def subcomplex : Prop :=
  ∀ {V W : BasedSpace.{u}} (p : Maps V W), IsCGWH V → IsCGWH W →
    ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (A : Subcomplex X),
    (HPi.Spec.weakEquivalence p.hom ∨
      ∃ k, connectedMap k p ∧ ∀ n (e : Cell X n), e ∉ A.cells n → n ≤ k) →
    extendsOver p X A.carrier

def post (X : BasedSpace.{u}) : Classes X V → Classes X W :=
  Quotient.map (BasedMap.comp p) (fun _ _ h =>
    ContinuousMap.HomotopicRel.comp_continuousMap h p.hom)

def classes : Prop :=
  ∀ {V W : BasedSpace.{u}} (p : Maps V W), IsCGWH V → IsCGWH W →
    ∀ (X : BasedSpace.{u}) (C₀ : basedCells X),
    (∀ k, connectedMap k p →
      (dimensionLE X C₀ k → Function.Surjective (post p X)) ∧
      (∀ d, d < k → dimensionLE X C₀ d → Function.Injective (post p X))) ∧
    (HPi.Spec.weakEquivalence p.hom → Function.Bijective (post p X))

end IndexGeometry.TOP05.ConnectedLiftSpec
