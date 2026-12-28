import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSectionGeneral

noncomputable section
namespace JointTopology.NormalIndex
open SmoothManifolds SectionData DoubleData
universe u
variable {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N}
  {f : M → N} (B : BundleDefs.NormalBundle S T f)
  (o : DetData.SmoothOrientation T)

/-- Sum over exactly the zeros, in the tangent-first quotient convention.
The two copies of a tangent frame in HasZeroSign require no orientation of M. -/
def HasSum (p : BundleDefs.NormalSection B) (r : ℝ) : Prop :=
  ∃ (Z : Finset M) (s : M → ℝ), (∀ x, x ∈ Z ↔ p.val x = 0) ∧
    (∀ x ∈ Z, HasZeroSign B o p x (s x)) ∧ ∑ x ∈ Z, s x = r

def invariantType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold (m+m) .euclidean N) (f : M → N),
    2 ≤ m → IsClosedManifold S → IsSmoothImmersion S T f →
    ∀ (B : BundleDefs.NormalBundle S T f) (e : BundleOperationsData.TangentIndex T),
    e.val.source = Set.univ → ∀ o : DetData.SmoothOrientation T,
    letI := (normal B).topology
    let D := (normal B).bundle
    ∃ r : ℝ, (∀ p : BundleDefs.NormalSection B, Regular D p.val →
      ∀ t, HasSum B o p t ↔ t = r) ∧ (Odd m → r = 0)
end JointTopology.NormalIndex
