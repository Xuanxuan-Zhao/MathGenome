import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C01_01
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.RelativeInteriorAffine

universe u v
namespace A056.Geometry

theorem relativeInterior_nonempty :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (_hC : Convex ℝ C) (_hne : C.Nonempty),
    (intrinsicInterior ℝ C).Nonempty := by
  intro V _ _ _ C hC hne
  exact VariationalNotes.ConvexGeometry.relativeInterior_nonempty C hC hne

theorem relativeInterior_closure :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (_hC : Convex ℝ C) (_hne : C.Nonempty),
    intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C := by
  intro V _ _ _ C hC hne
  exact VariationalNotes.ConvexGeometry.relativeInterior_closure C hC hne

theorem closure_relativeInterior :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (_hC : Convex ℝ C) (_hne : C.Nonempty),
    closure (intrinsicInterior ℝ C) = closure C := by
  intro V _ _ _ C hC hne
  exact VariationalNotes.ConvexGeometry.closure_relativeInterior C hC hne

theorem relativeInterior_segment :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (_hC : Convex ℝ C) (x y : V) (_hx : x ∈ intrinsicInterior ℝ C)
    (_hy : y ∈ closure C) (t : ℝ) (_ht : 0 < t) (_ht' : t ≤ 1),
    (1 - t) • y + t • x ∈ intrinsicInterior ℝ C := by
  intro V _ _ _ C hC x y hx hy t ht ht'
  have h := VariationalNotes.ConvexGeometry.relativeInterior_halfOpenSegment
    C hC x y hx hy (1 - t) (sub_nonneg.mpr ht') (sub_lt_self 1 ht)
  rw [sub_sub_cancel, add_comm] at h
  exact h

theorem relativeInterior_affine_image :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : V →ᵃ[ℝ] W) (C : Set V) (_hC : Convex ℝ C) (_hne : C.Nonempty),
    T '' intrinsicInterior ℝ C = intrinsicInterior ℝ (T '' C) := by
  intro V _ _ _ W _ _ _ T C hC hne
  exact (VariationalNotes.ConvexGeometry.relativeInterior_affine_image T C hC hne).symm

theorem relativeInterior_inter_and_closure :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C D : Set V) (_hC : Convex ℝ C) (_hD : Convex ℝ D)
    (_h : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty),
    intrinsicInterior ℝ (C ∩ D) = intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D ∧
    closure (C ∩ D) = closure C ∩ closure D := by
  intro V _ _ _ C D hC hD h
  let S : Bool → Set V := fun b => if b then C else D
  have pair (f : Bool → Set V) : (⋂ b, f b) = f true ∩ f false := by
    ext z
    rw [Set.mem_iInter, Set.mem_inter_iff]
    exact ⟨fun hz => ⟨hz true, hz false⟩, fun hz b => by cases b; exacts [hz.2, hz.1]⟩
  have hc : ∀ b, Convex ℝ (S b) := by
    intro b
    cases b
    · exact hD
    · exact hC
  have hn : (⋂ b, VariationalNotes.ConvexGeometry.relativeInterior (S b)).Nonempty := by
    rw [pair]
    exact h
  have hi := VariationalNotes.ConvexGeometry.relativeInterior_iInter S hc hn
  have hl := VariationalNotes.ConvexGeometry.closure_iInter S hc hn
  rw [pair, pair] at hi hl
  exact ⟨hi, hl⟩

end A056.Geometry
