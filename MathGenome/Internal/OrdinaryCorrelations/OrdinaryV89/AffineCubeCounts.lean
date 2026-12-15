import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubesDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeData

namespace OrdinaryV89.AffineCubeCounts

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)
open scoped BigOperators

noncomputable section

namespace Definitions

abbrev cubesAtBase := OrdinaryV89.AffineCubeCounts.cubesAtBase
abbrev pairCollisions := @OrdinaryV89.AffineCubeCounts.pairCollisions
abbrev baseCollisions := OrdinaryV89.AffineCubeCounts.baseCollisions
abbrev integerCollisions := OrdinaryV89.AffineCubeCounts.integerCollisions
abbrev residueCollisions := OrdinaryV89.AffineCubeCounts.residueCollisions

end Definitions

open LocalUniformity in
private theorem translate_cubes (s m : ℕ) :
    (CubeData.cubes s m).map (CubeData.translate s (-1)) = cubes s m := by
  have hcard : (blockInterval m).integers.card = m := by
    have hfloor : ⌊(-1 : ℝ) + (m : ℝ)⌋ = (m : ℤ) - 1 := by
      rw [add_comm, ← sub_eq_add_neg, ← Int.cast_one, Int.floor_sub_intCast]
      simp
    have hleft : ⌊(-1 : ℝ)⌋ = -1 := by norm_num
    simp [blockInterval, ShortInterval.integers, hfloor, hleft, Int.card_Ioc]
  have hfloor : ⌊(blockInterval m).v⌋ = -1 := by norm_num [blockInterval]
  have ht := CubeData.translate_cubes s (blockInterval m)
  rw [hcard, hfloor] at ht
  exact ht

theorem cube_count : Spec.cubeCountStatement := by
  intro s m hm
  simpa only [← translate_cubes s m, Finset.card_map] using
    LocalUniformity.CubeData.cube_count s m hm

private def blockPoints (m : ℕ) : Finset ℤ := Finset.Ico 0 (m : ℤ)

private theorem card_blockPoints (m : ℕ) : (blockPoints m).card = m := by
  simp [blockPoints, Int.card_Ico]

private theorem vertex_mem_blockPoints {s m : ℕ} {c : CubeTuple s}
    (hc : c ∈ cubes s m) (v : CubeVertex s) : position c.1 c.2 v ∈ blockPoints m :=
  Finset.mem_Ico.mpr (mem_cubes.mp hc v)

theorem cubes_at_base_count : Spec.cubesAtBaseCountStatement := by
  classical
  intro s m i
  let box := Fintype.piFinset fun _ : Fin s => blockPoints m
  have hbox : box.card = m ^ s := by
    simp [box, card_blockPoints]
  rw [← hbox]
  refine Finset.card_le_card_of_injOn (fun c : CubeTuple s => fun j => c.1 + c.2 j) ?_ ?_
  · intro c hc
    have h := (Finset.mem_filter.mp hc).1
    exact Fintype.mem_piFinset.mpr fun j => by
      simpa [position] using vertex_mem_blockPoints h {j}
  · intro c hc d hd he
    have hb : c.1 = d.1 := (Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2.symm
    refine Prod.ext hb (funext fun j => ?_)
    have hj := congrFun he j
    change c.1 + c.2 j = d.1 + d.2 j at hj
    rw [hb] at hj
    exact add_left_cancel hj

/-- The base and all singleton vertices except `j` determine a colliding cube. -/
private theorem pair_count_of_mem {s m : ℕ} {v w : CubeVertex s}
    {j : Fin s} (hv : j ∈ v) (hw : j ∉ w) :
    (pairCollisions m v w).card ≤ m * m ^ (s - 1) := by
  classical
  let box := blockPoints m ×ˢ Fintype.piFinset (fun _ : {k : Fin s // k ≠ j} => blockPoints m)
  have hdim : Fintype.card {k : Fin s // k ≠ j} = s - 1 := by
    rw [Fintype.card_subtype_compl (fun k : Fin s => k = j),
      Fintype.card_subtype_eq, Fintype.card_fin]
  have hbox : box.card = m * m ^ (s - 1) := by
    simp [box, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, hdim, card_blockPoints]
  rw [← hbox]
  let code (c : CubeTuple s) : ℤ × ({k : Fin s // k ≠ j} → ℤ) :=
    (c.1, fun k => c.1 + c.2 k)
  refine Finset.card_le_card_of_injOn code ?_ ?_
  · intro c hc
    have h := (Finset.mem_filter.mp hc).1
    refine Finset.mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr fun k => ?_⟩
    · simpa [code, position] using vertex_mem_blockPoints h ∅
    · simpa [code, position] using vertex_mem_blockPoints h {(k : Fin s)}
  · intro c hc d hd he
    have hb : c.1 = d.1 := congrArg (fun a => a.1) he
    have hstep (k : Fin s) (hk : k ≠ j) : c.2 k = d.2 k := by
      have he' : c.1 + c.2 k = d.1 + d.2 k := congrArg (fun a => a.2 ⟨k, hk⟩) he
      rw [hb] at he'
      exact add_left_cancel he'
    have sameSum (u : CubeVertex s) (hu : j ∉ u) :
        ∑ k ∈ u, c.2 k = ∑ k ∈ u, d.2 k :=
      Finset.sum_congr rfl fun k hk => hstep k (by rintro rfl; exact hu hk)
    have hc' := (Finset.mem_filter.mp hc).2
    have hd' := (Finset.mem_filter.mp hd).2
    simp only [position] at hc' hd'
    rw [← Finset.sum_erase_add _ c.2 hv, hb, sameSum _ (Finset.notMem_erase j v),
      sameSum w hw] at hc'
    rw [← Finset.sum_erase_add _ d.2 hv] at hd'
    have hj : c.2 j = d.2 j := by omega
    refine Prod.ext hb (funext fun k => ?_)
    by_cases hk : k = j
    · simpa [hk] using hj
    · exact hstep k hk

theorem pair_collision_count : Spec.pairCollisionCountStatement := by
  classical
  intro s m v w hne
  have hsep : ∃ j, (j ∈ v ∧ j ∉ w) ∨ (j ∈ w ∧ j ∉ v) := by
    by_contra! h
    exact hne (Finset.ext fun j => ⟨(h j).1, (h j).2⟩)
  have hcount : (pairCollisions m v w).card ≤ m * m ^ (s - 1) := by
    obtain ⟨j, h | h⟩ := hsep
    · exact pair_count_of_mem h.1 h.2
    · have hswap : pairCollisions m v w = pairCollisions m w v := by
        ext c
        simp only [pairCollisions, Finset.mem_filter]
        exact and_congr_right fun _ => eq_comm
      rw [hswap]
      exact pair_count_of_mem h.1 h.2
  exact hcount.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem base_collision_count : Spec.baseCollisionCountStatement := by
  classical
  intro s m
  let vertices := (Finset.univ : Finset (CubeVertex s)).erase ∅
  have hvertices : vertices.card = 2 ^ s - 1 := by
    simp [vertices, Finset.card_erase_of_mem, Fintype.card_finset]
  have hUnion : baseCollisions s m = vertices.biUnion fun v => pairCollisions m v ∅ := by
    apply Finset.ext
    intro c
    unfold baseCollisions
    rw [Finset.mem_filter]
    simp only [vertices, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_univ, and_true, pairCollisions, position,
      Finset.sum_empty, add_zero]
    constructor
    · rintro ⟨hc, v, hv, he⟩
      exact ⟨v, hv, hc, he⟩
    · rintro ⟨v, hv, hc, he⟩
      exact ⟨hc, v, hv, he⟩
  rw [hUnion, ← hvertices]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun v hv =>
    pair_collision_count (Finset.mem_erase.mp hv).1

open LocalUniformity in
private theorem position_translate {s : ℕ} (c : CubeTuple s) (v : CubeVertex s) :
    position (CubeData.translate s (-1) c).1 (CubeData.translate s (-1) c).2 v =
      -1 + position c.1 c.2 v := by
  change (-1 + c.1) + (∑ j ∈ v, c.2 j) = -1 + (c.1 + ∑ j ∈ v, c.2 j)
  exact add_assoc _ _ _

open LocalUniformity in
private theorem translate_integer_collisions (s m : ℕ) :
    (CubeData.integerCollisions s m).map (CubeData.translate s (-1)) =
      integerCollisions s m := by
  classical
  unfold integerCollisions CubeData.integerCollisions CubeDataSpec.integerCollisions
  rw [← translate_cubes s m, Finset.filter_map]
  congr 1
  ext c
  simp only [Finset.mem_filter, Function.comp_apply, Function.not_injective_iff,
    position_translate, add_right_inj]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => and_comm

open LocalUniformity in
private theorem translate_residue_collisions (s m p : ℕ) :
    (CubeData.residueCollisions s m p).map (CubeData.translate s (-1)) =
      residueCollisions s m p := by
  classical
  unfold residueCollisions CubeData.residueCollisions CubeDataSpec.residueCollisions
  rw [← translate_cubes s m, Finset.filter_map]
  congr 1
  ext c
  simp only [Finset.mem_filter, Function.comp_apply, Function.not_injective_iff,
    position_translate, Int.cast_add, add_right_inj]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => and_comm

theorem integer_collision_bound : Spec.integerCollisionBoundStatement := by
  intro s
  obtain ⟨C, hC, h⟩ := LocalUniformity.CubeData.integer_collision_bound s
  refine ⟨C, hC, fun m hm => ?_⟩
  simpa only [← translate_integer_collisions s m, ← translate_cubes s m, Finset.card_map]
    using h m hm

theorem residue_collision_bound : Spec.residueCollisionBoundStatement := by
  intro s
  obtain ⟨C, hC, h⟩ := LocalUniformity.CubeData.residue_collision_bound s
  refine ⟨C, hC, fun m p hm hp => ?_⟩
  simpa only [← translate_residue_collisions s m p, ← translate_cubes s m, Finset.card_map]
    using h m p hm hp

theorem collision_prime_le : Spec.collisionPrimeLeStatement := by
  intro s m p c hres hint
  rw [← translate_residue_collisions] at hres
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hres
  refine LocalUniformity.CubeData.collision_prime_le hd fun h => hint ?_
  rw [← translate_integer_collisions]
  exact Finset.mem_map.mpr ⟨d, h, rfl⟩

end
end OrdinaryV89.AffineCubeCounts
