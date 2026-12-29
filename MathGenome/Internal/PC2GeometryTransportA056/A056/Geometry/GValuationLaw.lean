import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationLaw
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSteiner

open MeasureTheory
open scoped Pointwise
universe u
namespace A056.Geometry.GValuationLaw

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K L : Set V}

/-- A convex window meeting both closed pieces meets their overlap. -/
private theorem meet_overlap (hk : IsClosed K) (hl : IsClosed L)
    (hu : Convex ℝ (K ∪ L)) {W : Set V} (hw : Convex ℝ W)
    (ha : (W ∩ K).Nonempty) (hb : (W ∩ L).Nonempty) :
    (W ∩ (K ∩ L)).Nonempty := by
  obtain ⟨a, aw, ak⟩ := ha
  obtain ⟨b, bw, bl⟩ := hb
  obtain ⟨z, ⟨zw, _⟩, hz⟩ := isPreconnected_closed_iff.mp (hw.inter hu).isPreconnected
    K L hk hl Set.inter_subset_right ⟨a, ⟨aw, Or.inl ak⟩, ak⟩ ⟨b, ⟨bw, Or.inr bl⟩, bl⟩
  exact ⟨z, zw, hz⟩

theorem inter_add_of_convex_union (hk : IsClosed K) (hl : IsClosed L)
    (hu : Convex ℝ (K ∪ L)) {C : Set V} (hc : Convex ℝ C) :
    (K ∩ L) + C = (K + C) ∩ (L + C) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, ⟨zk, zl⟩, c, h, rfl⟩
    exact ⟨⟨z, zk, c, h, rfl⟩, ⟨z, zl, c, h, rfl⟩⟩
  · rintro x ⟨⟨a, ak, c, h, e⟩, ⟨b, bl, d, g, f⟩⟩
    obtain ⟨z, ⟨y, hy, w, hw, he⟩, hz⟩ := meet_overlap hk hl hu
      ((convex_singleton x).sub hc)
      ⟨a, ⟨x, rfl, c, h, sub_eq_iff_eq_add.mpr e.symm⟩, ak⟩
      ⟨b, ⟨x, rfl, d, g, sub_eq_iff_eq_add.mpr f.symm⟩, bl⟩
    rw [Set.mem_singleton_iff] at hy
    exact ⟨z, hz, w, hw, (sub_eq_iff_eq_add.mp he).symm.trans hy⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem intrinsicVolumeSet_valuation {j : ℕ} (hj : j ≤ Module.finrank ℝ V)
    (K L : Set V) (hk : IsCompact K) (ck : Convex ℝ K) (hl : IsCompact L)
    (cl : Convex ℝ L) (hu : Convex ℝ (K ∪ L)) :
    intrinsicVolumeSet j (K ∪ L) + intrinsicVolumeSet j (K ∩ L) =
      intrinsicVolumeSet j K + intrinsicVolumeSet j L := by
  rcases K.eq_empty_or_nonempty with rfl | nk
  · simp [intrinsicVolumeSet_empty]
  rcases L.eq_empty_or_nonempty with rfl | nl
  · simp [intrinsicVolumeSet_empty]
  have ni : (K ∩ L).Nonempty := by
    simpa using meet_overlap hk.isClosed hl.isClosed hu convex_univ
      (by simpa using nk) (by simpa using nl)
  let A : ConvexBody V := ⟨K, ck, hk, nk⟩
  let B : ConvexBody V := ⟨L, cl, hl, nl⟩
  let U : ConvexBody V := ⟨K ∪ L, hu, hk.union hl, nk.mono Set.subset_union_left⟩
  let I : ConvexBody V := ⟨K ∩ L, ck.inter cl, hk.inter hl, ni⟩
  change intrinsicVolumeSet j (U : Set V) + intrinsicVolumeSet j (I : Set V) =
    intrinsicVolumeSet j (A : Set V) + intrinsicVolumeSet j (B : Set V)
  simp only [intrinsicVolumeSet_coe]
  let a := fun i => intrinsicVolume i A + intrinsicVolume i B - intrinsicVolume i I
  suffices a j = intrinsicVolume j U from (eq_sub_iff_add_eq.mp this.symm)
  refine steiner_unique rfl U a ?_ j hj
  intro r hr
  have hvol : ∀ C : ConvexBody V,
      volume.real ((U + C : ConvexBody V) : Set V) +
      volume.real ((I + C : ConvexBody V) : Set V) =
      volume.real ((A + C : ConvexBody V) : Set V) +
      volume.real ((B + C : ConvexBody V) : Set V) := by
    intro C
    simp only [ConvexBody.coe_add]
    change volume.real ((K ∪ L) + (C : Set V)) + volume.real ((K ∩ L) + (C : Set V)) =
      volume.real (K + (C : Set V)) + volume.real (L + (C : Set V))
    rw [Set.union_add, inter_add_of_convex_union hk.isClosed hl.isClosed hu C.convex]
    exact measureReal_union_add_inter (hl.add C.isCompact).measurableSet
      (hk.add C.isCompact).measure_lt_top.ne (hl.add C.isCompact).measure_lt_top.ne
  rw [eq_sub_iff_add_eq.mpr (hvol (r • unitBody V))]
  simp only [intrinsicVolume_steiner (V := V) rfl _ r hr, a, mul_sub, mul_add, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

end A056.Geometry.GValuationLaw
