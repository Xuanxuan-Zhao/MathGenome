import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeForms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeData

open scoped BigOperators

namespace LocalUniformity.CubeData

noncomputable section

open CubeDataSpec (CubeTuple)

abbrev cubes := CubeDataSpec.cubes
abbrev integerCollisions := CubeDataSpec.integerCollisions
abbrev residueCollisions := CubeDataSpec.residueCollisions
abbrev translate := CubeDataSpec.translate

theorem mem_cubes : CubeDataSpec.memCubesStatement := by
  intro j N c
  obtain ⟨b, h⟩ := c
  change (b, h) ∈ Cube.intervalCubes j ⟨0, (N : ℝ)⟩ ↔ _
  rw [Cube.mem_intervalCubes]
  simp only [ShortInterval.integers, zero_add, Int.floor_zero, Int.floor_natCast,
    Finset.mem_Ioc]
  exact forall_congr' fun _ => ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

theorem cube_count : CubeDataSpec.cubeCountStatement := by
  intro j N hN
  let I : ShortInterval := ⟨0, (N : ℝ)⟩
  change N ^ (j + 1) ≤ (j + 1) ^ (j + 1) * (Cube.intervalCubes j I).card ∧
    (Cube.intervalCubes j I).card ≤ N ^ (j + 1)
  have hcard : I.integers.card = N := by
    simp [I, ShortInterval.integers, Int.card_Ioc]
  simpa only [hcard] using Cube.intervalCube_count j I (hcard ▸ hN)

theorem shift_bound : CubeDataSpec.shiftBoundStatement := by
  intro j N c hc i
  have hb := mem_cubes.mp hc ∅
  have hi := mem_cubes.mp hc {i}
  simp only [CubeSpec.position, Finset.sum_empty, add_zero] at hb
  simp only [CubeSpec.position, Finset.sum_singleton] at hi
  rw [abs_le]
  omega

private theorem position_translate {j : ℕ} (k : ℤ) (c : CubeTuple j) (ω : CubeVertex j) :
    CubeSpec.position (translate j k c).1 (translate j k c).2 ω =
      k + CubeSpec.position c.1 c.2 ω := by
  change (k + c.1) + (∑ i ∈ ω, c.2 i) = k + (c.1 + (∑ i ∈ ω, c.2 i))
  exact add_assoc _ _ _

theorem translate_cubes : CubeDataSpec.translateCubesStatement := by
  classical
  intro j I
  let k := ⌊I.v⌋
  let l := ⌊I.v + I.length⌋
  have hn : I.integers.card = (l - k).toNat := Int.card_Ioc k l
  have htranslate (c : CubeTuple j) :
      translate j k c ∈ Cube.intervalCubes j I ↔ c ∈ cubes j I.integers.card := by
    change (_, _) ∈ Cube.intervalCubes j I ↔ _
    rw [Cube.mem_intervalCubes, mem_cubes]
    refine forall_congr' fun ω => ?_
    have he : CubeSpec.position (k + c.1) c.2 ω = k + CubeSpec.position c.1 c.2 ω :=
      position_translate k c ω
    rw [he]
    simp only [ShortInterval.integers, Finset.mem_Ioc]
    change (k < k + CubeSpec.position c.1 c.2 ω ∧
      k + CubeSpec.position c.1 c.2 ω ≤ l) ↔
      (1 ≤ CubeSpec.position c.1 c.2 ω ∧
        CubeSpec.position c.1 c.2 ω ≤ (I.integers.card : ℤ))
    rw [hn]
    omega
  ext c
  constructor
  · intro hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc
    exact (htranslate d).2 hd
  · intro hc
    let d : CubeTuple j := (c.1 - k, c.2)
    have he : translate j k d = c := by
      change (k + (c.1 - k), c.2) = c
      exact Prod.ext (by omega) rfl
    exact Finset.mem_map.mpr ⟨d, (htranslate d).1 (he ▸ hc), he⟩

theorem translate_mean : CubeDataSpec.translateMeanStatement := by
  intro j I f
  unfold CubeSpec.intervalCubeMean finiteAverage Finset.expect
  rw [← translate_cubes j I, Finset.card_map, Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  simp only [CubeSpec.cornerProduct, position_translate]

theorem collision_prime_le : CubeDataSpec.collisionPrimeLeStatement := by
  classical
  intro j N p c hp hdistinct
  obtain ⟨hc, ω, ω', hne, hmod⟩ := Finset.mem_filter.mp hp
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hmod
  have hneq : CubeSpec.position c.1 c.2 ω' - CubeSpec.position c.1 c.2 ω ≠ 0 := by
    intro he
    exact hdistinct (Finset.mem_filter.mpr ⟨hc, ω, ω', hne, (sub_eq_zero.mp he).symm⟩)
  have hbound := Int.natAbs_le_of_dvd_ne_zero hd hneq
  rw [Int.natAbs_natCast] at hbound
  have h₁ := mem_cubes.mp hc ω
  have h₂ := mem_cubes.mp hc ω'
  omega

/-- Modulus zero represents equality on the integers. -/
private def pairCollisions {j : ℕ} (N p : ℕ) (ω ω' : CubeVertex j) :
    Finset (CubeTuple j) := by
  classical
  exact (cubes j N).filter fun c =>
    ((CubeSpec.position c.1 c.2 ω : ℤ) : ZMod p) =
      ((CubeSpec.position c.1 c.2 ω' : ℤ) : ZMod p)

private theorem pair_count_of_mem {j : ℕ} (N p : ℕ) {ω ω' : CubeVertex j}
    {i : Fin j} (hi : i ∈ ω) (hi' : i ∉ ω') :
    (pairCollisions N p ω ω').card ≤ N * (2 * N + 1) ^ (j - 1) * (2 * N / p + 1) := by
  classical
  let L := (N : ℤ)
  let D := (2 * N / p : ℕ)
  let bases := Finset.Icc (1 : ℤ) L
  let shifts := Finset.Icc (-L) L
  let quotients := Finset.Icc (0 : ℤ) (D : ℤ)
  let box := bases ×ˢ
    ((Fintype.piFinset fun _ : {k : Fin j // k ≠ i} => shifts) ×ˢ quotients)
  -- The collision condition fixes the remainder of the omitted shift.
  let code (c : CubeTuple j) : ℤ × (({k : Fin j // k ≠ i} → ℤ) × ℤ) :=
    (c.1, (fun k => c.2 k, (c.2 i + L) / (p : ℤ)))
  have hdim : Fintype.card {k : Fin j // k ≠ i} = j - 1 := by
    rw [Fintype.card_subtype_compl (fun k : Fin j => k = i), Fintype.card_subtype_eq,
      Fintype.card_fin]
  have hbases : bases.card = N := by
    dsimp [bases, L]
    rw [Int.card_Icc]
    simp
  have hshifts : shifts.card = 2 * N + 1 := by
    dsimp [shifts, L]
    rw [Int.card_Icc]
    omega
  have hquotients : quotients.card = D + 1 := by
    change (Finset.Icc (0 : ℤ) (D : ℤ)).card = D + 1
    rw [Int.card_Icc]
    simp only [sub_zero, ← Int.natCast_succ, Int.toNat_natCast, Nat.succ_eq_add_one]
  have hbox : box.card = N * (2 * N + 1) ^ (j - 1) * (2 * N / p + 1) := by
    dsimp [box]
    rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hdim,
      hbases, hshifts, hquotients, mul_assoc]
  rw [← hbox]
  refine Finset.card_le_card_of_injOn code ?_ ?_
  · intro c hc
    have hc' : c ∈ cubes j N := (Finset.mem_filter.mp hc).1
    have hb := mem_cubes.mp hc' ∅
    simp only [CubeSpec.position, Finset.sum_empty, add_zero] at hb
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp (shift_bound hc' k))
    · have h := abs_le.mp (shift_bound hc' i)
      apply Finset.mem_Icc.mpr
      change 0 ≤ (c.2 i + L) / (p : ℤ) ∧ (c.2 i + L) / (p : ℤ) ≤ (D : ℤ)
      rw [show (D : ℤ) = (2 * L) / (p : ℤ) by simp [D, L, Int.natCast_ediv]]
      by_cases hp : p = 0
      · simp [hp]
      · exact ⟨Int.ediv_nonneg (by omega) (by positivity),
          Int.ediv_le_ediv (by exact_mod_cast Nat.pos_of_ne_zero hp) (by omega)⟩
  · intro x hx y hy hxy
    have hbase := congrArg Prod.fst hxy
    change x.1 = y.1 at hbase
    have hother : ∀ k : {k : Fin j // k ≠ i}, x.2 k = y.2 k :=
      fun k => congrArg (fun t => t.2.1 k) hxy
    have hq : (x.2 i + L) / (p : ℤ) = (y.2 i + L) / (p : ℤ) :=
      congrArg (fun t => t.2.2) hxy
    have sameSum (v : CubeVertex j) (hv : i ∉ v) :
        ∑ k ∈ v, x.2 k = ∑ k ∈ v, y.2 k :=
      Finset.sum_congr rfl fun k hk => hother ⟨k, by rintro rfl; exact hv hk⟩
    have hnot : ∑ k ∈ ω', x.2 k = ∑ k ∈ ω', y.2 k := sameSum ω' hi'
    have herase : ∑ k ∈ ω.erase i, x.2 k = ∑ k ∈ ω.erase i, y.2 k :=
      sameSum _ (Finset.notMem_erase i ω)
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    simp only [CubeSpec.position] at hx' hy'
    rw [← Finset.sum_erase_add _ x.2 hi, hbase, hnot, herase] at hx'
    rw [← Finset.sum_erase_add _ y.2 hi] at hy'
    push_cast at hx' hy'
    have hre : (x.2 i : ZMod p) = (y.2 i : ZMod p) :=
      add_left_cancel (add_left_cancel (hx'.trans hy'.symm))
    have hr : (x.2 i + L) % (p : ℤ) = (y.2 i + L) % (p : ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
      push_cast
      rw [hre]
    have hxi : x.2 i = y.2 i := by
      have hxdiv := Int.mul_ediv_add_emod (x.2 i + L) (p : ℤ)
      have hydiv := Int.mul_ediv_add_emod (y.2 i + L) (p : ℤ)
      rw [hq, hr, hydiv] at hxdiv
      omega
    apply Prod.ext hbase
    funext k
    by_cases hk : k = i
    · simpa [hk] using hxi
    · exact hother ⟨k, hk⟩

private theorem pair_count {j : ℕ} (N p : ℕ) {ω ω' : CubeVertex j} (hne : ω ≠ ω') :
    (pairCollisions N p ω ω').card ≤ N * (2 * N + 1) ^ (j - 1) * (2 * N / p + 1) := by
  classical
  have hsep : ∃ i, (i ∈ ω ∧ i ∉ ω') ∨ (i ∈ ω' ∧ i ∉ ω) := by
    by_contra! h
    apply hne
    ext i
    exact ⟨(h i).1, (h i).2⟩
  obtain ⟨i, h | h⟩ := hsep
  · exact pair_count_of_mem N p h.1 h.2
  · have hsym : pairCollisions N p ω ω' = pairCollisions N p ω' ω := by
      ext c
      simp only [pairCollisions, Finset.mem_filter]
      exact and_congr_right fun _ => eq_comm
    rw [hsym]
    exact pair_count_of_mem N p h.1 h.2

private theorem residue_collision_count (j N p : ℕ) :
    (residueCollisions j N p).card ≤
      (2 ^ j) ^ 2 * (N * (2 * N + 1) ^ (j - 1) * (2 * N / p + 1)) := by
  classical
  let pairs := (Finset.univ : Finset (CubeVertex j × CubeVertex j)).filter
    fun a => a.1 ≠ a.2
  let pairSet (a : CubeVertex j × CubeVertex j) := pairCollisions N p a.1 a.2
  have hsets : residueCollisions j N p = pairs.biUnion pairSet := by
    ext c
    simp only [CubeDataSpec.residueCollisions, Finset.mem_filter, Finset.mem_biUnion,
      pairs, pairSet, pairCollisions, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨hc, ω, ω', hne, hm⟩
      exact ⟨ω, ω', hne, hc, hm⟩
    · rintro ⟨ω, ω', hne, hc, hm⟩
      exact ⟨hc, ω, ω', hne, hm⟩
  rw [hsets]
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun a ha =>
    pair_count N p (Finset.mem_filter.mp ha).2).trans ?_
  apply Nat.mul_le_mul_right
  calc
    pairs.card ≤ Fintype.card (CubeVertex j × CubeVertex j) := Finset.card_le_univ _
    _ = (2 ^ j) ^ 2 := by simp [Fintype.card_prod, Fintype.card_finset, pow_two]

private theorem integer_collisions_eq_residue_zero (j N : ℕ) :
    integerCollisions j N = residueCollisions j N 0 := by
  classical
  ext c
  simp [CubeDataSpec.integerCollisions, CubeDataSpec.residueCollisions]

/-- Normalize the box count using the lower bound for the full cube sample. -/
private theorem residue_proportion_succ (j N p : ℕ) (hN : 0 < N) :
    ((residueCollisions (j + 1) N p).card : ℝ) / ((cubes (j + 1) N).card : ℝ) ≤
      ((2 : ℝ) ^ (j + 1)) ^ 2 * 3 ^ j * ((j : ℝ) + 2) ^ (j + 2) *
        ((2 * N / p + 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hNorm : (N : ℝ) ^ (j + 2) ≤
      ((j : ℝ) + 2) ^ (j + 2) * ((cubes (j + 1) N).card : ℝ) := by
    exact_mod_cast (cube_count (j + 1) N hN).1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hCard : (0 : ℝ) < ((cubes (j + 1) N).card : ℝ) := by
    by_contra! h
    have hz : ((cubes (j + 1) N).card : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz, mul_zero] at hNorm
    exact not_lt_of_ge hNorm (by positivity)
  have hCount : ((residueCollisions (j + 1) N p).card : ℝ) ≤
      ((2 : ℝ) ^ (j + 1)) ^ 2 * ((N : ℝ) * (2 * (N : ℝ) + 1) ^ j *
        ((2 * N / p + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (residue_collision_count (j + 1) N p)
  have hRange : (2 * (N : ℝ) + 1) ^ j ≤ (3 * (N : ℝ)) ^ j := by
    have hOne : (1 : ℝ) ≤ N := by exact_mod_cast hN
    gcongr
    linarith
  have hRatio : (N : ℝ) ^ (j + 1) / ((cubes (j + 1) N).card : ℝ) ≤
      ((j : ℝ) + 2) ^ (j + 2) / (N : ℝ) := by
    apply (div_le_div_iff₀ hCard hNr).2
    simpa only [pow_succ] using hNorm
  calc
    _ ≤ (((2 : ℝ) ^ (j + 1)) ^ 2 * ((N : ℝ) * (3 * (N : ℝ)) ^ j *
        ((2 * N / p + 1 : ℕ) : ℝ))) / ((cubes (j + 1) N).card : ℝ) := by
      apply div_le_div_of_nonneg_right _ hCard.le
      exact hCount.trans (by gcongr)
    _ = ((2 : ℝ) ^ (j + 1)) ^ 2 * 3 ^ j * ((2 * N / p + 1 : ℕ) : ℝ) *
        ((N : ℝ) ^ (j + 1) / ((cubes (j + 1) N).card : ℝ)) := by
      rw [mul_pow, pow_succ]
      ring
    _ ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 * 3 ^ j * ((2 * N / p + 1 : ℕ) : ℝ) *
        (((j : ℝ) + 2) ^ (j + 2) / (N : ℝ)) := by gcongr
    _ = _ := by ring

theorem integer_collision_bound : CubeDataSpec.integerCollisionBoundStatement := by
  intro j
  cases j with
  | zero =>
      refine ⟨1, by positivity, fun N _ => ?_⟩
      have hz : CubeDataSpec.integerCollisions 0 N = ∅ := by
        classical
        ext c
        simp [CubeDataSpec.integerCollisions]
      rw [hz]
      simp
  | succ j =>
      refine ⟨((2 : ℝ) ^ (j + 1)) ^ 2 * 3 ^ j * ((j : ℝ) + 2) ^ (j + 2),
        by positivity, fun N hN => ?_⟩
      change ((integerCollisions (j + 1) N).card : ℝ) / _ ≤ _
      rw [integer_collisions_eq_residue_zero]
      simpa using residue_proportion_succ j N 0 hN

theorem residue_collision_bound : CubeDataSpec.residueCollisionBoundStatement := by
  intro j
  cases j with
  | zero =>
      refine ⟨1, by positivity, fun N p _ _ => ?_⟩
      have hz : CubeDataSpec.residueCollisions 0 N p = ∅ := by
        classical
        ext c
        simp [CubeDataSpec.residueCollisions]
      rw [hz]
      simp
      positivity
  | succ j =>
      let C := ((2 : ℝ) ^ (j + 1)) ^ 2 * 3 ^ j * ((j : ℝ) + 2) ^ (j + 2)
      have hC : 0 < C := by dsimp [C]; positivity
      refine ⟨2 * C, by positivity, fun N p hN hp => ?_⟩
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hq : ((2 * N / p : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (p : ℝ) := by
        apply (le_div_iff₀ hpr).2
        exact_mod_cast Nat.div_mul_le_self (2 * N) p
      calc
        _ ≤ C * ((2 * N / p + 1 : ℕ) : ℝ) / (N : ℝ) :=
          residue_proportion_succ j N p hN
        _ ≤ C * (2 * (N : ℝ) / (p : ℝ) + 1) / (N : ℝ) := by
          push_cast
          gcongr
        _ = C * (2 * (p : ℝ)⁻¹ + (N : ℝ)⁻¹) := by field_simp
        _ ≤ _ := by
          have hInv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
          calc
            _ ≤ C * (2 * (p : ℝ)⁻¹ + 2 * (N : ℝ)⁻¹) := by gcongr; linarith
            _ = _ := by ring

end

end LocalUniformity.CubeData
