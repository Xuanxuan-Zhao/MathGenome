import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMarkedDisk

noncomputable section
open P202.Cellular P202.Attachments Set
universe u
namespace JointTopology.Homotopy.HCWStep.Spec
open HReplacements.Spec HRel.Spec HMarkedDisk.Spec

variable {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X] [CWStructure Z]

abbrev base (f : C(Z,X)) (z : Z) : range (cylinderIn f) :=
  ⟨cylinderIn f z,z,rfl⟩

abbrev Index (f : C(Z,X)) (n : ℕ) :=
  Σ z : ↥(skeleton Z 0), relativePi n (range (cylinderIn f)) (base f z.val)

def step : Prop :=
  ∀ (Z : TopCat.{u}) [CWStructure Z] (X : Type u) [TopologicalSpace X]
    [HCG.Spec.Generated X] (f : C(Z,X)) (n : ℕ),
    relativeConnected n (range (cylinderIn f)) →
    ∃ (d : Chart n) (_ : good d)
      (b : ∀ j : Index f n, relativeCube n (range (cylinderIn f)) (base f j.1.val))
      (a : Index f n → C(Sphere (n+1), Z))
      (W : KTheoryFoundations.PlusCellModelSpec.AttachmentCW (X := Z) (n+1) a)
      (g : C(Attached (fun _ : Index f n => n+1) a,X)),
      letI := W.cw
      (∀ j, C1_2.Spec.cls (b j) = j.2 ∧ range (a j) ⊆ skeletonLT Z (n+1) ∧
        (∀ s, cylinderIn f (a j s) = forget d (b j) (boundaryInclusion (n+1) s)) ∧
        ∀ p, g (cell (fun _ : Index f n => diskBoundary (n+1)) a j p) =
          cylinderProj f (forget d (b j) p)) ∧
      HCWGlueSpec.SubcomplexMap (inclusion (fun _ : Index f n => n+1) a) ∧
      g.comp (inclusion (fun _ : Index f n => n+1) a) = f ∧
      relativeConnected (n+1) (range (cylinderIn g))

end JointTopology.Homotopy.HCWStep.Spec
