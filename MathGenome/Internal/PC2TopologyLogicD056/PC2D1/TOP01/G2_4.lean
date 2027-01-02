import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_3
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.TwoClosed
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Homeomorph.Lemmas

namespace PC2D1.TOP01.G2_4
open TopologicalSpace DimValue
universe u v
variable {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
  {ι : Type v}

private def inside {A E : Set X} (h : A ⊆ E) :
    (Subtype.val ⁻¹' A : Set E) ≃ₜ A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem union_bound (F : ι → Set X) (hF : ∀ i, IsClosed (F i))
    (n : ℕ) (hd : ∀ i,
      letI : CompactSpace (F i) := isCompact_iff_compactSpace.mp (hF i).isCompact
      Dim (F i) ≤ ((n : ℤ) : WithTop ℤ))
    (s : Finset ι) (E : Set X) [CompactSpace E] (he : E = ⋃ i ∈ s, F i) :
    Dim E ≤ ((n : ℤ) : WithTop ℤ) := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty =>
    have : IsEmpty E := ⟨fun x => by simpa [he] using x.property⟩
    rw [dim_empty, WithTop.coe_le_coe]
    omega
  | @insert i s _ ih =>
    let G := ⋃ j ∈ s, F j
    have hg : IsClosed G := isClosed_biUnion_finset fun j _ => hF j
    have eq : E = F i ∪ G := by
      rw [he]
      change (⋃ j ∈ (↑(insert i s) : Set ι), F j) = _
      rw [Finset.coe_insert, Set.biUnion_insert]
      rfl
    let : CompactSpace G := isCompact_iff_compactSpace.mp hg.isCompact
    let : CompactSpace (F i) := isCompact_iff_compactSpace.mp (hF i).isCompact
    refine TwoClosed.dim_le_of_two_closed (Subtype.val ⁻¹' F i : Set E)
      (Subtype.val ⁻¹' G) ((hF i).preimage continuous_subtype_val)
      (hg.preimage continuous_subtype_val) ?_ n ?_ ?_
    · ext x
      exact iff_of_true (show x.val ∈ F i ∪ G from eq ▸ x.property) trivial
    · let : CompactSpace (Subtype.val ⁻¹' F i : Set E) :=
        isCompact_iff_compactSpace.mp ((hF i).preimage continuous_subtype_val).isCompact
      exact (G2_1.dim_homeomorph (inside (show F i ⊆ E by rw [eq]; exact Set.subset_union_left))).le.trans (hd i)
    · let : CompactSpace (Subtype.val ⁻¹' G : Set E) :=
        isCompact_iff_compactSpace.mp (hg.preimage continuous_subtype_val).isCompact
      exact (G2_1.dim_homeomorph (inside (show G ⊆ E by rw [eq]; exact Set.subset_union_right))).le.trans (ih G rfl)

theorem dim_finite_closed_union [Finite ι] [Nonempty ι] (F : ι → Set X)
    (hF : ∀ i, IsClosed (F i)) (cover : (⋃ i, F i) = Set.univ) :
    IsGreatest (Set.range fun i =>
      letI : CompactSpace (F i) := isCompact_iff_compactSpace.mp (hF i).isCompact
      Dim (F i)) (Dim X) := by
  classical
  let := Fintype.ofFinite ι
  let (i : ι) : CompactSpace (F i) := isCompact_iff_compactSpace.mp (hF i).isCompact
  have lower (i : ι) : Dim (F i) ≤ Dim X := G2_3.dim_closedSubspace_le X _ (hF i)
  refine ⟨?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => Dim (F j))
      Finset.univ_nonempty
    have bound (j : ι) : Dim (F j) ≤ Dim (F i) := hi j (Finset.mem_univ j)
    refine ⟨i, le_antisymm (lower i) ?_⟩
    change Dim X ≤ Dim (F i)
    cases isEmpty_or_nonempty X with
    | inl hx => exact ((dim_empty X).trans (dim_empty (F i)).symm).le
    | inr hx =>
      obtain ⟨x⟩ := hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ j, F j by rw [cover]; trivial)
      let : Nonempty (F j) := ⟨⟨x,hj⟩⟩
      have pos : ((0 : ℤ) : WithTop ℤ) ≤ Dim (F i) := by
        apply le_trans _ (bound j)
        rw [dim_nonempty]
        exact (Monotone.withTop_map (f := Int.ofNat) (fun _ _ h => Int.ofNat_le.mpr h))
          (show (0 : ℕ∞) ≤ JointGeometry.coveringDimension (F j) from zero_le)
      generalize hm : Dim (F i) = m at pos ⊢
      cases m using WithTop.recTopCoe with
      | top => exact le_top
      | coe z =>
        have hz := WithTop.coe_le_coe.mp pos
        have eq : Dim (F i) = ((z.toNat : ℤ) : WithTop ℤ) := by
          rw [Int.toNat_of_nonneg hz, hm]
        rw [← hm, eq]
        let : CompactSpace (Set.univ : Set X) := isCompact_iff_compactSpace.mp isCompact_univ
        apply (G2_1.dim_homeomorph (Homeomorph.Set.univ X)).ge.trans
        exact union_bound F hF z.toNat (fun k => (bound k).trans eq.le)
          Finset.univ Set.univ (by simpa using cover.symm)
  · rintro _ ⟨i,rfl⟩
    exact lower i

end PC2D1.TOP01.G2_4
