import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSeparate

namespace JointTopology.Contracts
open SmoothManifolds ModelData MorseData MorseOpen Separation Set
universe u

/-- TOP02-3.5, including separation in every smooth neighborhood. -/
def morseGenericType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M), boundary S = ∅ →
    @IsOpen _ (cTwo S) {f | IsMorse S f.val} ∧
    @Dense _ (scalarSmoothTopology S) {f | IsMorse S f.val} ∧
    ∀ f : Functions S, IsMorse S f.val →
      {x | IsCritical S f.val x}.Finite ∧
      ∀ W ∈ @nhds _ (scalarSmoothTopology S) f, ∃ g ∈ W,
        IsMorse S g.val ∧ InjOn g.val {x | IsCritical S g.val x} ∧
        (∀ x, IsCritical S g.val x ↔ IsCritical S f.val x) ∧
        (∀ x k, HasIndex S g.val x k ↔ HasIndex S f.val x k)

end JointTopology.Contracts
