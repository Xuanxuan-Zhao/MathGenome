import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMarked
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCornerBound

open scoped BigOperators

namespace OrdinaryV89.AffineMarked

open LocalUniformity (CubeVertex ShortInterval)
open LocalUniformity.CubeSpec (position intervalCubes)
open AffineCubeTransfer (translatedBlock translatedBlockIntegers)
open AffineCornerBound (integerCornerSum integerCornerSum_eq_sum norm_integerCornerSum_le)

noncomputable section

private theorem mem_blockInterval {n : ℕ} {v : ℤ} :
    v ∈ (blockInterval n).integers ↔ 0 ≤ v ∧ v < (n : ℤ) := by
  have he : blockInterval n = translatedBlock 0 n := by
    simp [blockInterval, translatedBlock, AffineCubeTransferSpec.translatedBlock]
  rw [he, translatedBlockIntegers, Finset.mem_Ico, zero_add]

private theorem residueCount (H q : ℕ) (hq : 0 < q) (hqH : q ≤ H) (a : Fin q) :
    let n := ((Finset.Ico (0 : ℤ) (H : ℤ)).filter
      (fun i => i % (q : ℤ) = (a.val : ℤ))).card
    0 < n ∧ q * n ≤ 2 * H ∧ (H : ℤ) ≤ (a.val : ℤ) + (q : ℤ) * n ∧
      ∀ v : ℤ, (0 ≤ (a.val : ℤ) + (q : ℤ) * v ∧
        (a.val : ℤ) + (q : ℤ) * v < (H : ℤ)) ↔ (0 ≤ v ∧ v < (n : ℤ)) := by
  classical
  let A : ℤ := a.val
  let Q : ℤ := q
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hA : A < Q := by dsimp [A, Q]; exact_mod_cast a.isLt
  have hQH : Q ≤ (H : ℤ) := by dsimp [Q]; exact_mod_cast hqH
  let L := ((H : ℤ) - 1 - A) / Q
  have hL : 0 ≤ L := Int.ediv_nonneg (by omega) hQ.le
  let m := L.toNat + 1
  have hm : (m : ℤ) = L + 1 := by simp [m, Int.toNat_of_nonneg hL]
  have hmod₀ := Int.emod_nonneg ((H : ℤ) - 1 - A) hQ.ne'
  have hmod₁ := Int.emod_lt_of_pos ((H : ℤ) - 1 - A) hQ
  have he : ((H : ℤ) - 1 - A) % Q + Q * L = (H : ℤ) - 1 - A :=
    Int.emod_add_mul_ediv _ _
  have hlast : A + Q * L < (H : ℤ) := by omega
  have hnext : (H : ℤ) ≤ A + Q * (m : ℤ) := by rw [hm, mul_add, mul_one]; omega
  have hrow (v : ℤ) : (0 ≤ A + Q * v ∧ A + Q * v < (H : ℤ)) ↔
      (0 ≤ v ∧ v < (m : ℤ)) := by
    constructor
    · intro hv
      constructor
      · by_contra! hn
        have hh := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) hQ.le
        rw [mul_neg, mul_one] at hh
        omega
      · by_contra! hn
        have hh := mul_le_mul_of_nonneg_left hn hQ.le
        omega
    · intro hv
      refine ⟨add_nonneg hA₀ (mul_nonneg hQ.le hv.1), ?_⟩
      have hh := mul_le_mul_of_nonneg_left (show v ≤ L by omega) hQ.le
      omega
  let R := (Finset.Ico (0 : ℤ) (H : ℤ)).filter (fun i => i % Q = A)
  have hcard : (Finset.Ico (0 : ℤ) (m : ℤ)).card = R.card := by
    let embed : ℤ → ℤ := fun v => A + Q * v
    apply Finset.card_nbij embed
    · intro v hv
      have hh := (hrow v).mpr (Finset.mem_Ico.mp hv)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hh, by
        simp [embed, Int.emod_eq_of_lt hA₀ hA]⟩
    · intro v _ w _ heq
      exact mul_left_cancel₀ hQ.ne' (add_left_cancel heq)
    · intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hrep : A + Q * (i / Q) = i := by rw [← hi'.2]; exact Int.emod_add_mul_ediv _ _
      refine ⟨i / Q, Finset.mem_Ico.mpr ((hrow _).mp ?_), hrep⟩
      rw [hrep]
      exact Finset.mem_Ico.mp hi'.1
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at hcard
  change 0 < R.card ∧ q * R.card ≤ 2 * H ∧ (H : ℤ) ≤ A + Q * (R.card : ℤ) ∧ _
  rw [← hcard]
  refine ⟨by simp [m], ?_, hnext, hrow⟩
  have hh : Q * (m : ℤ) ≤ 2 * (H : ℤ) := by rw [hm, mul_add, mul_one]; omega
  dsimp [Q] at hh
  exact_mod_cast hh

private def liftCube {s q : ℕ} (a : Fin q) (u : Fin s → Fin q) (c : CubeTuple s) :
    CubeTuple s :=
  ((a.val : ℤ) + (q : ℤ) * c.1, fun k => (u k).val + (q : ℤ) * c.2 k)

private theorem liftCube_position {s q : ℕ} (a : Fin q) (u : Fin s → Fin q)
    (c : CubeTuple s) (ω : CubeVertex s) :
    position (liftCube a u c).1 (liftCube a u c).2 ω =
      (a.val : ℤ) + (∑ k ∈ ω, ((u k).val : ℤ)) + (q : ℤ) * position c.1 c.2 ω := by
  simp only [liftCube, position, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring

private theorem offset_bounds {s q : ℕ} (u : Fin s → Fin q) (ω : CubeVertex s) :
    0 ≤ (∑ k ∈ ω, ((u k).val : ℤ)) ∧
      (∑ k ∈ ω, ((u k).val : ℤ)) ≤ (s : ℤ) * q := by
  refine ⟨Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  calc
    (∑ k ∈ ω, ((u k).val : ℤ)) ≤ ∑ _k ∈ ω, (q : ℤ) :=
      Finset.sum_le_sum (fun k _ => by exact_mod_cast (u k).isLt.le)
    _ = (ω.card : ℤ) * q := by simp
    _ ≤ (s : ℤ) * q := by
      gcongr
      exact_mod_cast (Finset.card_le_univ ω).trans (by simp)

private theorem pullback_mem {s H q n : ℕ} (a : Fin q) (u : Fin s → Fin q)
    (hnext : (H : ℤ) ≤ (a.val : ℤ) + (q : ℤ) * n)
    (ω : CubeVertex s) (v : ℤ)
    (hv : 0 ≤ (a.val : ℤ) + (∑ k ∈ ω, ((u k).val : ℤ)) + (q : ℤ) * v ∧
      (a.val : ℤ) + (∑ k ∈ ω, ((u k).val : ℤ)) + (q : ℤ) * v < (H : ℤ)) :
    v ∈ (translatedBlock (-(s : ℤ) - 1) (n + s + 3)).integers := by
  have ha : (a.val : ℤ) < (q : ℤ) := by exact_mod_cast a.isLt
  obtain ⟨hd₀, hd₁⟩ := offset_bounds u ω
  rw [translatedBlockIntegers, Finset.mem_Ico]
  constructor
  · by_contra! hh
    have hmul := mul_le_mul_of_nonneg_left
      (show v ≤ -(s : ℤ) - 1 by omega) (show (0 : ℤ) ≤ q by positivity)
    rw [mul_sub, mul_neg, mul_one, mul_comm (q : ℤ) (s : ℤ)] at hmul
    omega
  · have hvn : v < (n : ℤ) := by
      by_contra! hh
      have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℤ) ≤ q by positivity)
      omega
    push_cast
    omega

private def pullbackWord {s q : ℕ} (H : ℕ) (a : Fin q) (f : CubeVertex s → IntegerSequence)
    (u : Fin s → Fin q) (ω : CubeVertex s) (v : ℤ) : ℂ :=
  let x := (a.val : ℤ) + (∑ k ∈ ω, ((u k).val : ℤ)) + (q : ℤ) * v
  if 0 ≤ x ∧ x < (H : ℤ) then f ω x else 0

private theorem partition_marked_sum {s H q n : ℕ} (a : Fin q)
    (hq : 0 < q) (f : CubeVertex s → IntegerSequence)
    (hnext : (H : ℤ) ≤ (a.val : ℤ) + (q : ℤ) * n) :
    (∑ c ∈ cubes s H, if c.1 % (q : ℤ) = (a.val : ℤ) then
      (q : ℂ) * ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω) else 0) =
      (q : ℂ) * ∑ u : Fin s → Fin q,
        integerCornerSum (fun _ => false) (pullbackWord H a f u) := by
  classical
  let I := translatedBlock (-(s : ℤ) - 1) (n + s + 3)
  let S := (cubes s H).filter (fun c => c.1 % (q : ℤ) = (a.val : ℤ))
  let P := (Finset.univ : Finset (Fin s → Fin q)) ×ˢ intervalCubes s I
  let T := P.filter (fun p => liftCube a p.1 p.2 ∈ cubes s H)
  let F (c : CubeTuple s) := ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω)
  let G (p : (Fin s → Fin q) × CubeTuple s) := ∏ ω : CubeVertex s,
    pullbackWord H a f p.1 ω (position p.2.1 p.2.2 ω)
  have hQ : (0 : ℤ) < q := by exact_mod_cast hq
  have ha₀ : (0 : ℤ) ≤ a.val := by positivity
  have ha₁ : (a.val : ℤ) < q := by exact_mod_cast a.isLt
  let rem (x : ℤ) : Fin q := ⟨(x % (q : ℤ)).toNat, by
    have h₀ := Int.emod_nonneg x hQ.ne'
    have h₁ := Int.emod_lt_of_pos x hQ
    omega⟩
  have hrem (x : ℤ) : ((rem x).val : ℤ) = x % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hQ.ne')
  let splitCube (c : CubeTuple s) : (Fin s → Fin q) × CubeTuple s :=
    (fun k => rem (c.2 k), (c.1 / (q : ℤ), fun k => c.2 k / (q : ℤ)))
  have hjoin (c : CubeTuple s) (hc : c.1 % (q : ℤ) = (a.val : ℤ)) :
      liftCube a (splitCube c).1 (splitCube c).2 = c := by
    apply Prod.ext
    · change (a.val : ℤ) + (q : ℤ) * (c.1 / (q : ℤ)) = c.1
      rw [← hc, Int.emod_add_mul_ediv]
    · funext k
      change ((rem (c.2 k)).val : ℤ) + (q : ℤ) * (c.2 k / (q : ℤ)) = c.2 k
      rw [hrem, Int.emod_add_mul_ediv]
  have hsplit (p : (Fin s → Fin q) × CubeTuple s) :
      splitCube (liftCube a p.1 p.2) = p := by
    apply Prod.ext
    · funext k
      apply Fin.ext
      have hu₀ : (0 : ℤ) ≤ (p.1 k).val := by positivity
      have hu₁ : ((p.1 k).val : ℤ) < q := by exact_mod_cast (p.1 k).isLt
      have hh := hrem ((p.1 k).val + (q : ℤ) * p.2.2 k)
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hu₀ hu₁] at hh
      exact_mod_cast hh
    · apply Prod.ext
      · change ((a.val : ℤ) + (q : ℤ) * p.2.1) / (q : ℤ) = p.2.1
        rw [Int.add_mul_ediv_left _ _ hQ.ne', Int.ediv_eq_zero_of_lt ha₀ ha₁, zero_add]
      · funext k
        change (((p.1 k).val : ℤ) + (q : ℤ) * p.2.2 k) / (q : ℤ) = p.2.2 k
        rw [Int.add_mul_ediv_left _ _ hQ.ne', Int.ediv_eq_zero_of_lt (by positivity)
          (by exact_mod_cast (p.1 k).isLt), zero_add]
  have hvalid (p : (Fin s → Fin q) × CubeTuple s) (hp : liftCube a p.1 p.2 ∈ cubes s H)
      (ω : CubeVertex s) :
      0 ≤ position (liftCube a p.1 p.2).1 (liftCube a p.1 p.2).2 ω ∧
        position (liftCube a p.1 p.2).1 (liftCube a p.1 p.2).2 ω < (H : ℤ) := by
    rcases p with ⟨u, j, t⟩
    exact mem_cubes.mp hp ω
  have hpartition : ∑ c ∈ S, F c = ∑ p ∈ T, G p := by
    apply Finset.sum_nbij' splitCube (fun p => liftCube a p.1 p.2)
    · intro c hc
      have hc' := Finset.mem_filter.mp hc
      have h := hjoin c hc'.2
      have hv := hvalid (splitCube c) (h.symm ▸ hc'.1)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, h.symm ▸ hc'.1⟩
      apply LocalUniformity.Cube.mem_intervalCubes.mpr
      intro ω
      have hh := hv ω
      rw [liftCube_position] at hh
      exact pullback_mem a _ hnext ω _ hh
    · intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, by
        simp [liftCube, Int.emod_eq_of_lt ha₀ ha₁]⟩
    · intro c hc
      exact hjoin c (Finset.mem_filter.mp hc).2
    · intro p _
      exact hsplit p
    · intro c hc
      have hc' := Finset.mem_filter.mp hc
      have h := hjoin c hc'.2
      have hv := hvalid (splitCube c) (h.symm ▸ hc'.1)
      apply Finset.prod_congr rfl
      intro ω _
      have hh := hv ω
      rw [liftCube_position] at hh
      change f ω (position c.1 c.2 ω) = pullbackWord H a f (splitCube c).1 ω _
      rw [pullbackWord, ite_eq_left hh, ← liftCube_position, h]
  have hzero (p : (Fin s → Fin q) × CubeTuple s)
      (hp : liftCube a p.1 p.2 ∉ cubes s H) : G p = 0 := by
    have hh : ¬ ∀ ω : CubeVertex s,
        0 ≤ position (liftCube a p.1 p.2).1 (liftCube a p.1 p.2).2 ω ∧
          position (liftCube a p.1 p.2).1 (liftCube a p.1 p.2).2 ω < (H : ℤ) := by
      rcases p with ⟨u, j, t⟩
      intro hall
      exact hp (mem_cubes.mpr hall)
    obtain ⟨ω, hω⟩ := not_forall.mp hh
    rw [liftCube_position] at hω
    exact Finset.prod_eq_zero (Finset.mem_univ ω) (ite_eq_right hω)
  have hfull : ∑ p ∈ T, G p = ∑ p ∈ P, G p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hpt
    exact hzero p (fun hc => hpt (Finset.mem_filter.mpr ⟨hp, hc⟩))
  have hsupport (u : Fin s → Fin q) (ω : CubeVertex s) (v : ℤ)
      (hv : v ∉ I.integers) : pullbackWord H a f u ω v = 0 :=
    ite_eq_right (fun hh => hv (pullback_mem a u hnext ω v hh))
  calc
    _ = ∑ c ∈ S, (q : ℂ) * F c := (Finset.sum_filter ..).symm
    _ = (q : ℂ) * ∑ p ∈ P, G p := by rw [← Finset.mul_sum, hpartition, hfull]
    _ = _ := by
      congr 1
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u _
      simpa only [G, Bool.false_eq_true, ↓reduceIte] using
        (integerCornerSum_eq_sum I (fun _ => false) (pullbackWord H a f u) (hsupport u)).symm

/-- Lemma 19.1, with a constant depending only on the cube order. -/
theorem norm_markedCornerMean_le : AffineMarkedSpec.markedCornerStatement := by
  classical
  intro s hs
  obtain ⟨K, hK, hbound⟩ := norm_integerCornerSum_le s hs
  let R : ℝ := ((s + 1 : ℕ) : ℝ) ^ (s + 1)
  refine ⟨K * (2 : ℝ) ^ (s + 1) * R, by dsimp [R]; positivity, ?_⟩
  intro H q hq hqH a f hf
  dsimp only
  let n := ((Finset.Ico (0 : ℤ) (H : ℤ)).filter
    (fun i => i % (q : ℤ) = (a.val : ℤ))).card
  obtain ⟨hn, hqn, hnext, hrow⟩ := residueCount H q hq hqH a
  let b : IntegerSequence := fun j => f ∅ ((a.val : ℤ) + (q : ℤ) * j)
  let B := blockGowers s n b
  have hB : 0 ≤ B :=
    Real.rpow_nonneg (AffineCubeCs.intervalCube_power (blockInterval n) b (by omega)).2.1 _
  let I := translatedBlock (-(s : ℤ) - 1) (n + s + 3)
  let M (u : Fin s → Fin q) := integerCornerSum (fun _ => false) (pullbackWord H a f u)
  have hM (u : Fin s → Fin q) : ‖M u‖ ≤ K * (n : ℝ) ^ (s + 1) * B := by
    apply hbound n I (fun _ => false) (pullbackWord H a f u) b hn (Or.inl rfl) rfl
    · intro v
      simp only [pullbackWord, Finset.sum_empty, add_zero, b, mem_blockInterval, hrow, n]
    · intro ω _ v hv
      exact ite_eq_right (fun hh => hv (pullback_mem a u hnext ω v hh))
    · intro ω _ v
      simp only [pullbackWord]
      split
      · rename_i hx
        exact hf ω _ hx.1 hx.2
      · simp
  have hH : 0 < H := hq.trans_le hqH
  let D : ℝ := (cubes s H).card
  have hcount : (H : ℝ) ^ (s + 1) ≤ R * D := by
    dsimp [R, D]
    exact_mod_cast (AffineCubeCounts.cube_count s H hH).1
  have hD : 0 < D := by
    have hpos : (0 : ℝ) < (H : ℝ) ^ (s + 1) := by positivity
    have hR : 0 < R := by dsimp [R]; positivity
    exact pos_of_mul_pos_right (hpos.trans_le hcount) hR.le
  rw [partition_marked_sum a hq f hnext, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast]
  change (q : ℝ) * ‖∑ u, M u‖ / D ≤ K * (2 : ℝ) ^ (s + 1) * R * B
  apply (div_le_iff₀ hD).mpr
  have hqnr : (q : ℝ) * (n : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hqn
  calc
    (q : ℝ) * ‖∑ u, M u‖ ≤ (q : ℝ) * ∑ u, ‖M u‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (q : ℝ) * ∑ _u : Fin s → Fin q, (K * (n : ℝ) ^ (s + 1) * B) := by
      gcongr with u
      exact hM u
    _ = K * ((q : ℝ) * (n : ℝ)) ^ (s + 1) * B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, pow_succ' (q : ℝ) s, mul_pow]
      ring
    _ ≤ K * (2 * (H : ℝ)) ^ (s + 1) * B := by
      gcongr
    _ = K * (2 : ℝ) ^ (s + 1) * (H : ℝ) ^ (s + 1) * B := by rw [mul_pow]; ring
    _ ≤ K * (2 : ℝ) ^ (s + 1) * (R * D) * B := by gcongr
    _ = K * (2 : ℝ) ^ (s + 1) * R * B * D := by ring

end
end OrdinaryV89.AffineMarked
