import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FredholmBundle

noncomputable section
namespace IndexGeometry.TOP05.FamilyIndex
open ExpandedFA.Fredholm FredholmBundle BundleKSpec BundleGroup
open scoped unitInterval
universe u v w z t r

def Represents {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : X → E →L[ℂ] F) (k : K0 X) : Prop :=
  ∃ V : Submodule ℂ F, FiniteDimensional ℂ V ∧
    (∀ x, Function.Surjective (augment (T x) V)) ∧
    ∃ B : FredholmBundle.KernelBundle (fun x => augment (T x) V),
      k = ofBundle B.bundle - ofBundle (.trivial ℂ X (Module.finrank ℂ V))

namespace Spec
def unique : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : X → E →L[ℂ] F), Continuous T → (∀ x, IsFredholm (T x)) →
    ∃! k, Represents T k

def natural : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : X → E →L[ℂ] F), Continuous T → (∀ x, IsFredholm (T x)) →
    ∀ {Y : Type z} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (f : C(Y,X)) (p : K0 X →+ K0 Y), Pulls f p →
      ∀ k, Represents T k → Represents (T ∘ f) (p k)

def homotopy : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : X × I → E →L[ℂ] F), Continuous T → (∀ x, IsFredholm (T x)) →
    ∀ k l, Represents (fun x => T (x,0)) k → Represents (fun x => T (x,1)) l → k = l

def point : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : X → E →L[ℂ] F), Continuous T → (∀ x, IsFredholm (T x)) →
    ∀ k, Represents T k → ∀ x, rankAt ℂ x k =
      (Module.finrank ℂ (T x).ker : ℤ) - Module.finrank ℂ (F ⧸ (T x).range)

def additive : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G : Type z} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {H : Type t} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : X → E →L[ℂ] F), Continuous T → (∀ x, IsFredholm (T x)) →
    ∀ (S : X → G →L[ℂ] H), Continuous S → (∀ x, IsFredholm (S x)) →
    ∀ k l, Represents T k → Represents S l →
    let a := WithLp.prodContinuousLinearEquiv 2 ℂ E G
    let b := (WithLp.prodContinuousLinearEquiv 2 ℂ F H).symm
    let U := fun x => b.toContinuousLinearMap.comp
      (((T x).prodMap (S x)).comp a.toContinuousLinearMap)
    Continuous U ∧ (∀ x, IsFredholm (U x)) ∧ Represents U (k + l)

end Spec
end IndexGeometry.TOP05.FamilyIndex
