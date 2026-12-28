import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCap

noncomputable section
namespace JointTopology.Annulus
open Cap HandleData GlueData SmoothManifolds ModelData Set Filter Topology
open scoped ContDiff
universe u

/-- The smooth mapping torus of the identity or reflection, specified by
the local parametrizations and exact fibers of its universal covering. -/
def Standard {X : Type u} [TopologicalSpace X] {k : ModelKind}
    (S : Manifold 2 k X) (twist : Bool) : Prop :=
  ∃ p : ℝ × ℝ → X, Function.Surjective p ∧
    (∀ z, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z ∈ U ∧
      openProduct (ambient Subtype.val) (charts S) (fun x : U => p x.val)) ∧
    ∀ x y, p x = p y ↔ ∃ m n : ℤ, y.2 = x.2 + n ∧
      y.1 = (if twist = true ∧ Odd n then -x.1 else x.1) + m * period

variable {C D : Input.{u} 1}

/-- A smooth embedded interval, cut out of an extended smooth curve.
Endpoint transversality is tested in the signed collar coordinate. -/
def Bridge (P : Joined C) (B : Set P.space.Y) : Prop :=
  ∃ (g : ℝ → P.space.Y) (a b : ℝ), a < b ∧
    IsEmbedding (fun t : Icc a b => g t.val) ∧
    (∀ t ∈ Icc a b, g t ∈ B ∧ matchesAt (ambient id) (charts P.smooth) g t) ∧
    (∀ t ∈ Ioo a b, g t ∉ range P.space.j) ∧
    (∃ x y, g a = P.space.j x ∧ g b = P.space.j y ∧ y ∉ connectedComponent x) ∧
    ∀ t ∈ ({a,b} : Set ℝ), ∃ z : ℝ → Strip C, (z t).2.val = 0 ∧
      g =ᶠ[𝓝 t] P.space.seam ∘ z ∧ deriv (fun s => (z s).2.val) t ≠ 0

/-- W = E.M and Z = H.M are the two punctured surfaces.
E caps W to recover P, H caps Z to give the standard model,
and J glues their full boundaries to recover Q. -/
def SumModel (P : Joined C) (Q : Joined D) (twist : Bool) : Prop :=
  ∃ (E H J : Input.{u} 1) (A : Joined E) (T : Joined H) (R : Joined J),
    Full E ∧ Disks E.N 1 ∧ Full H ∧ Disks H.N 1 ∧
    Full J ∧ J.M = E.M ∧ J.N = H.M ∧ Standard T.smooth twist ∧
    (∃ f, IsDiffeomorphism R.smooth Q.smooth f) ∧
    ∃ e, IsDiffeomorphism A.smooth P.smooth e ∧
      let B := interior (range (e ∘ A.space.j))
      range P.space.j ⊆ B ∧ Bridge P B

def sameType : Prop :=
  ∀ (D C : Input.{u} 1) (P : Joined C) (Q : Joined D),
    AnnulusReplacement D C P Q →
    (∀ x y, P.space.j y ∈ connectedComponent (P.space.j x)) →
    ∃ twist, SumModel P Q twist

def distinctType : Prop :=
  ∀ (D C : Input.{u} 1) (P : Joined C) (Q : Joined D),
    AnnulusReplacement D C P Q →
    (∃ x y, P.space.j y ∉ connectedComponent (P.space.j x)) →
    connectedSumValue D C P Q

end JointTopology.Annulus
