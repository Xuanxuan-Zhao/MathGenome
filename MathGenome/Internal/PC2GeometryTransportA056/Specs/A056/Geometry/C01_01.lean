import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls

universe u v
namespace A056.Geometry.C01_01Spec

def relativeInterior_nonempty : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (_hC : Convex ℝ C) (_hne : C.Nonempty),
    (intrinsicInterior ℝ C).Nonempty

def relativeInterior_closure : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (_hC : Convex ℝ C) (_hne : C.Nonempty),
    intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C

def closure_relativeInterior : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (_hC : Convex ℝ C) (_hne : C.Nonempty),
    closure (intrinsicInterior ℝ C) = closure C

def relativeInterior_segment : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (_hC : Convex ℝ C) (x y : V) (_hx : x ∈ intrinsicInterior ℝ C)
    (_hy : y ∈ closure C) (t : ℝ) (_ht : 0 < t) (_ht' : t ≤ 1),
    (1 - t) • y + t • x ∈ intrinsicInterior ℝ C

def relativeInterior_affine_image : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : V →ᵃ[ℝ] W) (C : Set V) (_hC : Convex ℝ C) (_hne : C.Nonempty),
    T '' intrinsicInterior ℝ C = intrinsicInterior ℝ (T '' C)

def relativeInterior_inter_and_closure : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C D : Set V) (_hC : Convex ℝ C) (_hD : Convex ℝ D)
    (_h : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty),
    intrinsicInterior ℝ (C ∩ D) = intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D ∧
    closure (C ∩ D) = closure C ∩ closure D

end A056.Geometry.C01_01Spec
