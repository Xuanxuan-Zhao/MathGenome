import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Geometry
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Seams

/-! R057-D04-173. Assembly of the mixed geometric union. -/
noncomputable section
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open D04.GeometricUnion (cell_interior_orientation cell_frontier_seams finite_seams
  multiplicity_one geometric_piece_integral_exists geometric_union_integral_eq_sum
  compatible_regular_refl geometric_union_integral_exists geometric_union_integral_independent)

namespace NotesR057.D04.U173
variable {d n : ℕ} {O : Set (E n)}

private lemma piece_geometry (p : MixedPiece d n O) :
    IsCompact p.carrier ∧ p.regular ⊆ p.carrier ∧
    p.carrier \ p.regular ⊆ p.faces ∧
    ∃ s : AmbientSeams (d+1) n, s.carrier = p.faces := by
  cases p with
  | inl a =>
    refine ⟨(D04.DiscontinuityCriterion.carrier_compact (cubeBox (d+1))).image_of_continuousOn
      ((D04.Cells.extension_C1 a).continuousOn.mono (extension_spec a).2.1),
      image_mono interior_subset, ?_, cell_frontier_seams a⟩
    rintro y ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x, ⟨subset_closure hx, fun hi => hn (mem_image_of_mem _ hi)⟩, rfl⟩
  | inr m =>
    exact ⟨m.compact, Subset.rfl, fun _ h => (h.2 h.1).elim,
      ⟨∅, isCompact_empty, ∅, countable_empty, empty_subset _⟩, rfl⟩

private lemma represent_piece (hkn : d+1 ≤ n) (p : MixedPiece d n O) (hp : p.admissible) :
    ∃ o : PositiveManifoldOrientation 1 (d+1) p.regular,
    ∃ R : PieceRepresentation p.carrier p.regular o O,
      p.Represents o R ∧ ∀ η v, R.HasIntegral η v ↔ p.HasIntegral η v := by
  cases p with
  | inl a =>
    unfold MixedPiece.admissible at hp
    obtain ⟨c,o,_,hs,hf,_,_,hpos⟩ := cell_interior_orientation a (Nat.succ_pos d) hkn
      hp.1 (fun x hx => hp.2 x (interior_subset hx))
    exact ⟨o, .cell a hp.1 hp.2 rfl rfl c hs hf hpos,
      ⟨hp.1, hp.2, rfl, rfl, c, hs, hf, hpos, rfl⟩, fun _ _ => Iff.rfl⟩
  | inr m =>
    exact ⟨m.orientation, .manifold rfl m.subset_domain,
      ⟨HEq.rfl, rfl, m.subset_domain, rfl⟩, fun _ _ => Iff.rfl⟩

/-- R057-D04-173. The family may be empty. Every representation is built
before introducing the form, and all intersections enter the same seam set. -/
theorem mixed_geometry : mixed_geometryType := by
  intro d n O hkn _ ι _ p hp hover
  let A := fun i => (p i).carrier
  let e := (Fintype.equivFin ι).symm
  have hg := fun i => piece_geometry (p i)
  obtain ⟨s,hs⟩ := mixed_overlap_seams A (fun i => (hg i).1) hover
  have overlap (i j : ι) (h : i ≠ j) : A i ∩ A j ⊆ s.carrier := by
    rw [hs]
    exact subset_iUnion_of_subset i (subset_iUnion_of_subset ⟨j,h.symm⟩ Subset.rfl)
  choose t ht using fun i => (hg i).2.2.2
  obtain ⟨z,hz⟩ := finite_seams (fun i => t (e i))
  have hz' : z.carrier = ⋃ i, (p i).faces := by
    rw [hz]
    simp_rw [ht]
    exact e.surjective.iUnion_comp (fun i => (p i).faces)
  choose o R hR hv using fun i => represent_piece hkn (p i) (hp i)
  let D : GeometricDecomposition (d+1) n O :=
    { count := Fintype.card ι
      piece := fun i => A (e i)
      compact := fun i => (hg (e i)).1
      regular := fun i => (p (e i)).regular
      subset := fun i => (hg (e i)).2.1
      orientation := fun i => o (e i)
      seams := appendSeams s z
      singular := by
        intro i x hx
        right
        rw [hz']
        exact mem_iUnion.mpr ⟨e i, (hg (e i)).2.2.1 hx⟩
      overlap := fun i j hij _ hx => Or.inl (overlap _ _ (e.injective.ne hij) hx)
      representation := fun i => R (e i) }
  have hD : D.carrier = ⋃ i, A i := e.surjective.iUnion_comp A
  refine ⟨D, e, ⟨hD, congrArg₂ (· ∪ ·) hs hz',
    fun i => ⟨rfl,rfl,hR (e i),hv (e i)⟩⟩, ?_, ?_⟩
  · intro x hx
    rw [hD]
    exact multiplicity_one A s.carrier overlap x (fun h => hx (Or.inl h))
  intro η hη
  refine ⟨?_, ?_, geometric_union_integral_exists D η hη,
    fun F hc => geometric_union_integral_independent D F hc η hη⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    obtain ⟨v,h⟩ := geometric_piece_integral_exists D η hη j
    exact ⟨v,(hv (e j) η v).mp h⟩
  · intro v h
    refine (geometric_union_integral_eq_sum D D (compatible_regular_refl D.toRegularDecomposition)
      η hη (fun i => v (e i)) ?_).trans (Equiv.sum_comp e v)
    exact fun i => (hv (e i) η _).mpr (h (e i))

end NotesR057.D04.U173
