import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCylinder

noncomputable section
open JointGeometry.Spectra.Specs Topology P202Specs.Topology
open JointTopology.Homotopy HRel.Spec C1_2.Spec HReplacements.Spec HCG
open scoped unitInterval
universe u v
namespace IndexGeometry.TOP05.HomotopyLES
open Spaces

def sequences : Prop :=
  C1_4.Spec.pairSequence.{u,v} ∧ C1_8.Spec.fibrationLES.{u,v} ∧
  SpaceBridge.cubicalComparison.{u} ∧ SpaceBridge.cubicalComparison.{v} ∧
  ∀ (X : BasedSpace.{u}) (Y : BasedSpace.{v}) (f : PointedMap X Y X.point Y.point),
    (∀ n (a : pi (n+1) X),
      higherInduced n f (MulOpposite.op a) = MulOpposite.op (rawHigherMap n f a)) ∧
    ∀ x : X, componentMap f.map (ZerothHomotopy.mk x : components X.space) =
      (ZerothHomotopy.mk (f.map x) : components Y.space)

variable {X Y : BasedSpace.{u}} (f : Maps X Y)

abbrev bottom := Set.range (cylinderIn f.hom)
def origin : bottom f := ⟨cylinderIn f.hom X.point, Set.mem_range_self _⟩

/-- Relative degree n+1, using the ordinary mapping cylinder. -/
abbrev relativeMap (n : ℕ) := relativePi n (bottom f) (origin f)

def fiber := homotopyFiber f Y.point
abbrev rawFiber := {p : X × C(I,Y) // p.2 0 = f p.1 ∧ p.2 1 = Y.point}
def unpack : fiber f ≃ rawFiber f := Equiv.refl _
def center : fiber f :=
  (unpack f).symm ⟨(X.point, ContinuousMap.const I Y.point), f.point_eq.symm, rfl⟩

def comparison : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : Maps X Y), IsCGWH X → IsCGWH Y →
    IsEmbedding (cylinderIn f.hom) ∧
    (∃ h : Continuous (cylinderProj f.hom),
      HasHomotopyInverse (⟨_, h⟩ : C(cylinder f.hom,Y))) ∧
    (∀ x, cylinderProj f.hom (cylinderIn f.hom x) = f x) ∧
    ∃ q : PointedMap (P (bottom f) (origin f)) (fiber f) (base _ _) (center f),
      (∀ p, cylinderIn f.hom (unpack f (q.map p)).val.1 = (forgetK p).val 1) ∧
      (∀ p t, (unpack f (q.map p)).val.2 t = cylinderProj f.hom ((forgetK p).val (σ t))) ∧
      HasHomotopyInverse q.map ∧
      (∃ e : relativeMap f 0 ≃ components (fiber f),
        e (constantClass 0 _ _) = ZerothHomotopy.mk (center f) ∧
        ∀ a : relativeCube 0 (bottom f) (origin f), ∃ b, adjoint a b ∧
          e (cls a) = ZerothHomotopy.mk (q.map (b.val 0))) ∧
      ∀ n : ℕ, ∃ G : Group (relativeMap f (n+1)), letI := G
        laws G ∧ ∃ e : relativeMap f (n+1) ≃*
          (pi (n+1) (based (fiber f) (center f)))ᵐᵒᵖ,
          ∀ a : relativeCube (n+1) (bottom f) (origin f), ∃ b, adjoint a b ∧
            e (cls a) = cubeClass (cubeMap q b)

end IndexGeometry.TOP05.HomotopyLES
