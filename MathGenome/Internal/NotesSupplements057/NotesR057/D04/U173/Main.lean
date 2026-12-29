import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Directed
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Geometry

/-! R057-D04-173. Finite piecewise Stokes on the original mixed bodies. -/
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open Specs.NotesR057.D04.U173.Main
open D04.GeometricUnion (compatible_regular_refl geometric_union_integral_exists
  geometric_union_integral_eq_sum geometric_union_integral_independent)

namespace NotesR057.D04.U173.Main

theorem piece_dimension : piece_dimensionType := by
  intro d n O p hp
  cases p with
  | inl c =>
    unfold MixedPiece.admissible at hp
    have h := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ (cellExtension c) 0).toLinearMap) (hp.2 0 (D04.Cells.zero_mem_cube _))
    simpa only [E, finrank_euclideanSpace_fin] using h
  | inr M => exact M.orientation.manifold.2.1

theorem bulk_value : bulk_valueType := by
  rintro d n O ⟨c | M, count, face, induced⟩ ω v hv
  · exact hv.2
  · exact fun Q => (hv.2.2.2 Q).2

theorem piecewise_stokes : piecewise_stokesType := by
  intro d n m r O P a outer hm ω hω
  obtain ⟨I,hI,hs⟩ := Directed.directed P a outer hm ω hω
  exact ⟨I, fun i => ⟨hI i, bulk_value _ _ _ (hI i)⟩, hs⟩

/-- R057-D04-173. Extend the geometric construction to all dimensions by
using the empty decomposition when there is no piece to supply the rank bound. -/
private theorem display {d n m : ℕ} {O : Set (E n)} (hO : IsOpen O)
    (p : Fin m → MixedPiece d n O) (hp : ∀ i, (p i).admissible)
    (hover : ∀ i j, i ≠ j → ∃ T : Set (Set (E n)), T.Countable ∧
      (∀ B ∈ T, LowerPiece d n B) ∧ (p i).carrier ∩ (p j).carrier ⊆ ⋃₀ T) :
  ∃ D : GeometricDecomposition (d+1) n O, ∃ e : Fin D.count ≃ Fin m,
    MixedDisplay p D e ∧
    (∀ x, x ∉ D.seams.carrier →
      (∑ i, (p i).carrier.indicator (fun _ => (1 : ℝ)) x) =
        D.carrier.indicator (fun _ => (1 : ℝ)) x) ∧
    (∀ η : FormField n (d+1), IsCrForm (some 0) O η →
      (∀ i, ∃ v, (p i).HasIntegral η v) ∧
      (∀ v : Fin m → ℝ, (∀ i, (p i).HasIntegral η (v i)) →
        geometricUnionIntegral D η = ∑ i, v i) ∧
      (∃! v, HasGeometricUnionIntegral D η v) ∧
      ∀ F : GeometricDecomposition (d+1) n O,
        CompatibleRegularDecompositions D.toRegularDecomposition F.toRegularDecomposition →
        geometricUnionIntegral D η = geometricUnionIntegral F η) := by
  cases m with
  | succ m => exact mixed_geometry (piece_dimension (p 0) (hp 0)) hO p hp hover
  | zero =>
    let D : GeometricDecomposition (d+1) n O :=
      { count := 0
        piece := Fin.elim0
        compact := fun i => Fin.elim0 i
        regular := Fin.elim0
        subset := fun i => Fin.elim0 i
        orientation := fun i => Fin.elim0 i
        seams := ⟨∅, isCompact_empty, ∅, countable_empty, empty_subset _⟩
        singular := fun i => Fin.elim0 i
        overlap := fun i => Fin.elim0 i
        representation := fun i => Fin.elim0 i }
    refine ⟨D, Equiv.refl (Fin 0), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, fun i => Fin.elim0 i⟩ <;> simp [D, RegularDecomposition.carrier]
    · intro x _
      simp [D, RegularDecomposition.carrier]
    intro η hη
    refine ⟨fun i => Fin.elim0 i, ?_, geometric_union_integral_exists D η hη,
      fun F hc => geometric_union_integral_independent D F hc η hη⟩
    intro v _
    exact geometric_union_integral_eq_sum D D (compatible_regular_refl D.toRegularDecomposition)
      η hη v (fun i => Fin.elim0 i)

theorem geometric_stokes : geometric_stokesType := by
  intro d n m O hO P p hp hover
  obtain ⟨D,e,hD,hcount,hcont⟩ := display hO p hp hover
  refine ⟨D,e,hD,hcount,hcont,?_⟩
  intro r outer hm ω hω
  obtain ⟨I,hI,hs⟩ := piecewise_stokes P (fun _ => 1) outer hm ω hω
  have heq := (hcont (exteriorDerivative ω)
    (D04.exteriorDerivative_continuous O ω hω)).2.1 I (fun i => (hI i).2)
  refine ⟨I,hI,heq.symm,heq.trans ?_⟩
  simpa only [Int.cast_one, one_mul] using hs

end NotesR057.D04.U173.Main
