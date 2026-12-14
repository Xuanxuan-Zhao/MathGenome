import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace LocalUniformity.Cube

noncomputable section

abbrev position := @CubeSpec.position
abbrev conjugateAt := @CubeSpec.conjugateAt
abbrev cornerProduct := @CubeSpec.cornerProduct
abbrev intervalCubes := CubeSpec.intervalCubes
abbrev intervalCubeMean := @CubeSpec.intervalCubeMean
abbrev intervalGowers := CubeSpec.intervalGowers
abbrev groupCubeMean := @CubeSpec.groupCubeMean
abbrev groupGowers := @CubeSpec.groupGowers
abbrev boxShifts := @CubeSpec.boxShifts
abbrev groupBoxMixed := @CubeSpec.groupBoxMixed
abbrev groupBox := @CubeSpec.groupBox
abbrev integerBoxMixed := @CubeSpec.integerBoxMixed
abbrev integerBox := @CubeSpec.integerBox

@[simp] theorem position_empty {G : Type*} [AddCommMonoid G] {j : ℕ}
    (x : G) (h : Fin j → G) : position x h ∅ = x := by
  simp [CubeSpec.position]

@[simp] theorem position_singleton {G : Type*} [AddCommMonoid G] {j : ℕ}
    (x : G) (h : Fin j → G) (i : Fin j) : position x h {i} = x + h i := by
  simp [CubeSpec.position]

theorem mem_intervalCubes : CubeSpec.memIntervalCubesStatement := by
  classical
  intro j I x h
  unfold CubeSpec.intervalCubes
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  have hbase : x ∈ I.integers := by simpa using hv ∅
  refine Finset.mem_product.mpr ⟨hbase, Fintype.mem_piFinset.mpr fun i => ?_⟩
  have hsingle : x + h i ∈ I.integers := by simpa using hv {i}
  simp only [ShortInterval.integers, Finset.mem_Ioc] at hbase hsingle
  apply Finset.mem_Icc.mpr
  change ⌊I.v⌋ - ⌊I.v + I.length⌋ ≤ h i ∧ h i ≤ ⌊I.v + I.length⌋ - ⌊I.v⌋
  omega

private theorem intervalCube_card_upper (j : ℕ) (I : ShortInterval) :
    (intervalCubes j I).card ≤ I.integers.card ^ (j + 1) := by
  let vertices := I.integers ×ˢ Fintype.piFinset (fun _ : Fin j => I.integers)
  have hcard : vertices.card = I.integers.card ^ (j + 1) := by
    dsimp [vertices]
    rw [Finset.card_product, Fintype.card_piFinset_const, pow_succ']
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun (c : ℤ × (Fin j → ℤ)) => (c.1, fun i => c.1 + c.2 i)) ?_ ?_
  · intro c hc
    have hv := mem_intervalCubes.mp hc
    refine Finset.mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr fun i => ?_⟩
    · simpa using hv ∅
    · simpa using hv {i}
  · intro c _ d _ heq
    have hx := congrArg (fun p : ℤ × (Fin j → ℤ) => p.1) heq
    change c.1 = d.1 at hx
    apply Prod.ext hx
    funext i
    have hi := congrFun (congrArg Prod.snd heq) i
    dsimp at hx hi
    omega

private theorem intervalCube_card_lower (j : ℕ) (I : ShortInterval)
    (hpos : 0 < I.integers.card) :
    I.integers.card ^ (j + 1) ≤ (j + 1) ^ (j + 1) * (intervalCubes j I).card := by
  let lo := Int.floor I.v
  let hi := Int.floor (I.v + I.length)
  let N := I.integers.card
  let K := (N - 1) / (j + 1)
  have hlohi : lo ≤ hi := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hx' : lo < x ∧ x ≤ hi := Finset.mem_Ioc.mp hx
    omega
  have hN : (N : ℤ) = hi - lo := Int.card_Ioc_of_le lo hi hlohi
  have hK : (j + 1) * K ≤ N - 1 := Nat.mul_div_le (N - 1) (j + 1)
  have hfit : (j : ℤ) * (K : ℤ) + K ≤ (N : ℤ) - 1 := by
    have hcast : ((j + 1) * K : ℕ) ≤ N - 1 := hK
    have hcast' : (((j + 1) * K : ℕ) : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by
      exact_mod_cast hcast
    push_cast [Nat.cast_sub (show 1 ≤ N from hpos)] at hcast'
    simpa [add_mul] using hcast'
  let bases := Finset.Icc (lo + 1) (lo + 1 + (K : ℤ))
  let shifts := Finset.Icc (0 : ℤ) (K : ℤ)
  have hbases : bases.card = K + 1 := by
    dsimp [bases]
    rw [Int.card_Icc, show lo + 1 + (K : ℤ) + 1 - (lo + 1) = (↑(K + 1) : ℤ) by omega]
    simp
  have hshifts : shifts.card = K + 1 := by
    dsimp [shifts]
    rw [Int.card_Icc, show (K : ℤ) + 1 - 0 = (↑(K + 1) : ℤ) by omega]
    simp
  have hsubset : bases ×ˢ Fintype.piFinset (fun _ : Fin j => shifts) ⊆ intervalCubes j I := by
    intro c hc
    obtain ⟨hx, hh⟩ := Finset.mem_product.mp hc
    have hx' : lo + 1 ≤ c.1 ∧ c.1 ≤ lo + 1 + (K : ℤ) := Finset.mem_Icc.mp hx
    have hh' (i : Fin j) : 0 ≤ c.2 i ∧ c.2 i ≤ (K : ℤ) :=
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hh i)
    apply mem_intervalCubes.mpr
    intro ω
    have hnonneg : 0 ≤ ∑ i ∈ ω, c.2 i := Finset.sum_nonneg fun i _ => (hh' i).1
    have hsmall : (∑ i ∈ ω, c.2 i) ≤ (j : ℤ) * K := by
      calc
        (∑ i ∈ ω, c.2 i) ≤ ∑ _i ∈ ω, (K : ℤ) := Finset.sum_le_sum fun i _ => (hh' i).2
        _ = (ω.card : ℤ) * K := by simp
        _ ≤ (j : ℤ) * K := by
          have hcω : ω.card ≤ j := by simpa using ω.card_le_univ
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcω) (by positivity)
    change c.1 + (∑ i ∈ ω, c.2 i) ∈ Finset.Ioc lo hi
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hrect := Finset.card_le_card hsubset
  rw [Finset.card_product, Fintype.card_piFinset_const, hbases, hshifts, ← pow_succ'] at hrect
  have hNK : N ≤ (j + 1) * (K + 1) := by
    have h := Nat.succ_le_of_lt (Nat.lt_mul_div_succ (N - 1) (Nat.succ_pos j))
    simpa [Nat.sub_add_cancel (show 1 ≤ N from hpos), K] using h
  calc
    N ^ (j + 1) ≤ ((j + 1) * (K + 1)) ^ (j + 1) := Nat.pow_le_pow_left hNK _
    _ = (j + 1) ^ (j + 1) * (K + 1) ^ (j + 1) := mul_pow _ _ _
    _ ≤ (j + 1) ^ (j + 1) * (intervalCubes j I).card := Nat.mul_le_mul_left _ hrect

theorem intervalCube_count : CubeSpec.intervalCubeCountStatement :=
  fun j I h => ⟨intervalCube_card_lower j I h, intervalCube_card_upper j I⟩

private theorem cornerProduct_one {G : Type*} [AddCommMonoid G] {j : ℕ}
    (x : G) (h : Fin j → G) : cornerProduct (fun _ _ => 1) x h = 1 := by
  simp [CubeSpec.cornerProduct, CubeSpec.conjugateAt, conjugate]

theorem intervalGowers_one : CubeSpec.intervalGowersOneStatement := by
  intro j I hI
  obtain ⟨x, hx⟩ := hI
  have hc : (intervalCubes j I).Nonempty := by
    refine ⟨(x, fun _ => 0), mem_intervalCubes.mpr fun ω => ?_⟩
    simpa [CubeSpec.position] using hx
  simp [CubeSpec.intervalGowers, CubeSpec.intervalCubeMean, finiteAverage, cornerProduct_one, hc]

theorem groupGowers_one : CubeSpec.groupGowersOneStatement := by
  intro G _ _ j
  simp [CubeSpec.groupGowers, CubeSpec.groupCubeMean, finiteAverage, cornerProduct_one]

theorem integerBox_eq_sum : CubeSpec.integerBoxSumStatement := by
  intro j H f
  unfold CubeSpec.integerBoxMixed
  apply finsum_eq_sum_of_support_subset
  intro x
  contrapose!
  intro hx
  have hzero : f ∅ x = 0 := Finsupp.notMem_support_iff.mp hx
  rw [Function.notMem_support]
  apply Finset.expect_eq_zero
  intro ab _
  unfold CubeSpec.cornerProduct
  apply Finset.prod_eq_zero (Finset.mem_univ (∅ : CubeVertex j))
  simp [CubeSpec.conjugateAt, hzero]

end
end LocalUniformity.Cube
