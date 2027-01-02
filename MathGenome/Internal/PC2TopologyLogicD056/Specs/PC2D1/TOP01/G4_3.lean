import Mathlib.Topology.UniformSpace.CompactConvergence

open scoped Uniformity Topology
universe u v
namespace PC2D1.TOP01.Expected

def compactEntourageBasisType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] {Y : Type v} [UniformSpace Y],
    (𝓤 C(X, Y)).HasBasis
      (fun p : Set X × Set (Y × Y) => IsCompact p.1 ∧ p.2 ∈ 𝓤 Y)
      (fun p => {fg : C(X, Y) × C(X, Y) | ∀ t ∈ p.1, (fg.1 t, fg.2 t) ∈ p.2})

def compactOpen_eq_inducedType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] {Y : Type v} [UniformSpace Y],
    (ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) =
      TopologicalSpace.induced
        (ContinuousMap.toUniformOnFunIsCompact : C(X, Y) → UniformOnFun X Y {K | IsCompact K})
        inferInstance

def compactOpenBallBasisType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] {Y : Type v} [UniformSpace Y]
    (f : C(X, Y)),
    (𝓝 f).HasBasis
      (fun p : Set X × Set (Y × Y) => IsCompact p.1 ∧ p.2 ∈ 𝓤 Y)
      (fun p => {g : C(X, Y) | ∀ t ∈ p.1, (f t, g t) ∈ p.2})

end PC2D1.TOP01.Expected
