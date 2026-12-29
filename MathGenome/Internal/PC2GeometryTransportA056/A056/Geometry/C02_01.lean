import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyRows

universe u v
namespace A056.Geometry

/- A missing list of lower or upper bounds makes the pairwise condition vacuous.
The zero-coefficient rows still have to hold. -/
open VariationalNotes.ConvexGeometry in
theorem fourierMotzkin {E : Type u} [AddCommGroup E] [Module ℝ E]
    (s : Finset ((ℝ × E) →ᵃ[ℝ] ℝ)) (x : E) :
    (∃ t : ℝ, ∀ a ∈ s, a (t, x) ≤ 0) ↔
      (∀ a ∈ s, scalarCoefficient a = 0 → scalarResidual a x ≤ 0) ∧
      (∀ a ∈ s, scalarCoefficient a < 0 → ∀ b ∈ s,
        0 < scalarCoefficient b → scalarBound a x ≤ scalarBound b x) := by
  classical
  rw [← eliminatedRows_iff]
  simp only [eliminatedRows, Finset.forall_mem_union, Finset.forall_mem_image,
    Finset.mem_filter, Prod.forall, Finset.mem_product,
    and_imp]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h a ha hn b hb hp
    exact sub_nonpos.mp (h a b ha hn hb hp)
  · intro h a b ha hn hb hp
    exact sub_nonpos.mpr (h a ha hn b hb hp)

theorem polyhedron_projection {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (P : Set (E × F)) (h : VariationalNotes.ConvexGeometry.IsPolyhedron P) :
    IsPolyhedron (Prod.snd '' P) :=
  (isPolyhedron_iff_affine _).mpr (VariationalNotes.ConvexGeometry.polyhedron_projection P h)

theorem IsPolyhedron.affineImage {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E →ᵃ[ℝ] F) {P : Set E} (h : IsPolyhedron P) : IsPolyhedron (f '' P) :=
  (isPolyhedron_iff_affine _).mpr
    (VariationalNotes.ConvexGeometry.polyhedron_affine_image f P
      ((isPolyhedron_iff_affine P).mp h))

theorem IsPolyhedron.coordinateProjection {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (p : κ → ι) {P : Set (EuclideanSpace ℝ ι)} (h : IsPolyhedron P) :
    IsPolyhedron ((fun x : EuclideanSpace ℝ ι =>
      (WithLp.toLp 2 (fun j => x (p j)) : EuclideanSpace ℝ κ)) '' P) := by
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ :=
    { toFun := fun x => WithLp.toLp 2 (fun j => x (p j))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact h.affineImage f.toAffineMap

end A056.Geometry
