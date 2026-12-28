import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DLinearSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalCompare

noncomputable section
open CategoryTheory Bundle P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open scoped Bundle
namespace JointTopology.BOrientationSpec
open DiskSpec LinearSignSpec
universe u
variable {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X)

abbrev H (x : X) := relativeHomology ℤ ℤ (localPair (V.E x) 0) V.rank
abbrev Frame (x : X) := E V.rank ≃L[ℝ] V.E x
abbrev Chart := {e : Trivialization V.F (π V.F V.E) // e.IsLinear ℝ}
def model : E V.rank ≃L[ℝ] V.F :=
  (EuclideanSpace.equiv (Fin V.rank) ℝ).trans V.standard.symm

def frame (e : Chart V) (x : X) (h : x ∈ e.val.baseSet) : Frame V x :=
  letI := e.property
  (model V).trans (e.val.continuousLinearEquivAt ℝ x h).symm

def fiberType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (x : X),
    (∀ b : Frame V x, ∃! a : H V x, Oriented ℤ b 1 a ∧ IsGenerator ℤ a) ∧
    (∀ j : ℤ, j ≠ V.rank → Limits.IsZero (relativeHomology ℤ ℤ (localPair (V.E x) 0) j))

def transitionType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (x : X)
    (b c : Frame V x) (a d : H V x), Oriented ℤ b 1 a → Oriented ℤ c 1 d →
      a = sign (b.trans c.symm) • d

structure Orientation (V : VBundle ℝ X) where
  system : LocalSystems.System.{0,0,u} ℤ X
  fiber : ∀ x : X, H V x ≃ₗ[ℤ] system.obj ⟨x⟩
  chart : ∀ (e : Chart V) {x y : X} (p : Path x y)
    (hx : x ∈ e.val.baseSet) (hy : y ∈ e.val.baseSet),
    (∀ t, p t ∈ e.val.baseSet) → ∀ (a : H V x) (d : H V y),
    Oriented ℤ (frame V e x hx) 1 a → Oriented ℤ (frame V e y hy) 1 d →
    system.map (FundamentalGroupoid.fromPath (.mk p)) (fiber x a) = fiber y d

def assemblyType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X), Nonempty (Orientation V)

end JointTopology.BOrientationSpec
