import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HomotopyLES
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_8

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.RelativeFundamentalClass P202Specs.SingularChains
open JointTopology.Homotopy HDiskClass.Spec HRel.Spec C1_2.Spec
open scoped TensorProduct
universe u
namespace IndexGeometry.TOP05.HurewiczSpec
open Chains Spaces OrdinarySpec

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

abbrev Comparison := ∀ C : Ch.{u}, C ≅ tensorChains C ℤ

def relativeIso (e : Comparison.{u}) (h : Family.{u}) : Prop :=
  ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [CompactlyGeneratedSpace X]
    (A : Set X) (x : A), connected 1 (TopCat.of A) → relativeConnected (n+1) A →
    let P := boundaryPair X A
    let φ : relativePi (n+1) A x → Chains.relativeHomology P ℤ (↑(n+2 : ℕ)) :=
      fun a => homologyMap (e (integralChains P)).hom _ (h n X A x a)
    Function.Bijective φ ∧
    (∃ G : Group (relativePi (n+1) A x), letI := G
      laws G ∧ ∀ a b, φ (a * b) = φ a + φ b) ∧
    ∀ i : ℕ, i < n+2 → Subsingleton (Chains.relativeHomology P ℤ i)

def absoluteIso (e : Comparison.{u}) (f : Absolute.{u}) : Prop :=
  ∀ (n : ℕ) (X : BasedSpace.{u}) [CompactlyGeneratedSpace X],
    connected (↑(n+1 : ℕ)) X.space →
    let φ : pi (n+2) X → Chains.singularHomology X.space ℤ (↑(n+2 : ℕ)) :=
      fun a => homologyMap (e (ordinaryComplex ℤ ℤ X.space)).hom _
        (f n X X.point (MulOpposite.op a))
    Function.Bijective φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
    ∀ i : ℕ, i < n+2 → Subsingleton (Chains.reducedHomology X ℤ i)

/-- With the tensor comparison fixed on chains, the same oriented disk classes
give both isomorphisms. Compatibility uses the top face in the triple sequence. -/
def integral : Prop :=
  ∃ (e : Comparison.{u}) (z : ∀ n, Volume.{u} (n+1)) (h : Family.{u}) (f : Absolute.{u}),
    (∀ C i x, (e C).hom.f i x = x ⊗ₜ[ℤ] (1 : ℤ)) ∧
    (∀ n, ∃ l : Volume.{u} (n+1) ≃ₗ[ℤ] ℤ, l (z n) = 1) ∧
    formula z h ∧ natural h ∧ additive h ∧ compatible h ∧ specializes h f ∧
    sphereFormula f ∧ C2_8.Spec.basedNatural f ∧
    C2_8.Spec.relative h ∧ C2_8.Spec.absolute f ∧ relativeIso e h ∧ absoluteIso e f

end IndexGeometry.TOP05.HurewiczSpec
