import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHirschDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOriginalLayer

noncomputable section
universe u
namespace JointTopology.Homotopy.HHirschLayer.Spec
open P202.Cellular HUniversalPrimitive.Spec HCG.Spec HPrism.Spec PL Twist HHirschDisk.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B E : Type u} [TopologicalSpace B] [TopologicalSpace E] [CWStructure B]

def projection (s : C(E,B)) (n : ℕ) :
    C({x : E // s x ∈ skeletonLT B (n+1)}, ↥(skeletonLT B (n+1))) :=
  ⟨fun x => ⟨s x.val,x.property⟩, by fun_prop⟩

/-- The relative comparison for the restricted map over the n-skeleton,
including n = 0 and arbitrary sets of cells. -/
def layerComparison : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {B E : Type u} [TopologicalSpace B] [TopologicalSpace E]
    [Generated B] [Generated E] [CWStructure B] (s : C(E,B)),
    C1_5.Spec.IsHurewiczFibration.{u,u,u} s → ∀ n : ℕ,
    let D := ↥(skeletonLT B (n+1))
    let A := {x : D | x.val ∈ skeletonLT B n}
    let p := projection s n
    let X := {x : E // s x ∈ skeletonLT B (n+1)}
    ∀ (ι : Type) [Fintype ι] (r : ℕ) (ω : ι → Form P D (r+2)),
    (∀ i, (Alg P D).d (ω i).val = 0) →
    ∀ (U : Extension (Alg P D) (r+1) ω)
      (L : Extension (Alg P ↥A) (r+1) (fun i => res P (incl A) _ (ω i)))
      (R : CDGA.Hom U.T L.T) (F : CDGA.Hom U.T (Alg P X)),
    (∀ a, R.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom ((pull P (incl A)).toAlgHom a)) →
    (∀ v, R.toAlgHom (U.j v) = L.j v) →
    (∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a) →
    (∀ x, FreeOnFiber P p x (F.toAlgHom.comp U.j)) →
    let K := LinearMap.ker R.toAlgHom.toLinearMap
    let W := relative P (p ⁻¹' A)
    (∀ z ∈ K, F.toAlgHom z ∈ W) ∧
      IsoH U.T.d (Alg P X).d F.toAlgHom.toLinearMap K ⊥ W ⊥

end JointTopology.Homotopy.HHirschLayer.Spec
