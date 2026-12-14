import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvBracketSlice

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LatticeSlice
namespace LocalUniformity.InvBracketSlice

open InvSizeSpec InvLatticeSpec InvBracketSliceSpec
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

private theorem power_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (hCD : C ≤ D) :
    power A C ≤ power A D :=
  pow_le_pow_right₀ (by linarith) hCD

private theorem bound_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (hCD : C ≤ D) :
    Q A C ≤ Q A D :=
  Real.exp_le_exp.mpr (power_mono hA hCD)

private theorem one_le_power {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ power A C :=
  one_le_pow₀ (by linarith)

private theorem double_bound {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    2 * Q A C ≤ Q A (C + 1) := by
  have hpow : power A C + 1 ≤ power A (C + 1) := by
    have h₁ := one_le_power hA C
    have h₂ : 2 * power A C ≤ A * power A C :=
      mul_le_mul_of_nonneg_right hA (by linarith)
    rw [show power A (C + 1) = A * power A C by simp [power, pow_succ, mul_comm]]
    linarith
  calc
    2 * Q A C ≤ Real.exp 1 * Q A C := by
      exact mul_le_mul_of_nonneg_right (by convert Real.add_one_le_exp 1 using 1; norm_num) (Real.exp_pos _).le
    _ = Real.exp (power A C + 1) := by rw [Real.exp_add, Q, mul_comm]
    _ ≤ Q A (C + 1) := Real.exp_le_exp.mpr hpow

private theorem cubed_bound {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    Q A C ^ 3 ≤ Q A (C + 2) := by
  have hpow : 3 * power A C ≤ power A (C + 2) := by
    have hsq : 3 ≤ A ^ 2 := by nlinarith
    have hp : 0 ≤ power A C := (zero_le_one.trans (one_le_power hA C))
    simpa [power, pow_add, mul_comm] using mul_le_mul_of_nonneg_right hsq hp
  rw [Q, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  simpa using hpow

private def append {d : ℕ} (v : CoordinateSpace d) (t : ℝ) : CoordinateSpace (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) t)

private theorem inner_append {d : ℕ} (a : CoordinateSpace d) (z : CoordinateSpace (d + 1)) :
    ⟪append a 1, z⟫_ℝ =
      ⟪a, WithLp.toLp 2 (fun j : Fin d => z j.castSucc)⟫_ℝ + z (Fin.last d) := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  rw [Fin.sum_univ_castSucc]
  simp [append]

private theorem norm_le_sum_abs {d : ℕ} (z : CoordinateSpace d) :
    ‖z‖ ≤ ∑ j : Fin d, |z j| := by
  have hz : (∑ j : Fin d, EuclideanSpace.single j (z j)) = z := by
    ext i
    simp [EuclideanSpace.single, WithLp.ofLp_sum, Finset.sum_apply]
  calc
    ‖z‖ = ‖∑ j : Fin d, EuclideanSpace.single j (z j)‖ := congrArg norm hz.symm
    _ ≤ ∑ j : Fin d, ‖EuclideanSpace.single j (z j)‖ := norm_sum_le _ _
    _ = _ := by simp [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

private def augmentedMap {r d : ℕ} (v : Fin r → CoordinateSpace d) (u : Fin r → ℝ) :
    CoordinateSpace r →ₗ[ℝ] CoordinateSpace (d + 1) :=
  ∑ i : Fin r, (PiLp.projₗ 2 (fun _ : Fin r => ℝ) i : CoordinateSpace r →ₗ[ℝ] ℝ).smulRight (append (v i) (u i))

private theorem augmentedMap_apply {r d : ℕ} (v : Fin r → CoordinateSpace d)
    (u : Fin r → ℝ) (x : CoordinateSpace r) (j : Fin (d + 1)) :
    augmentedMap v u x j = ∑ i, x i * append (v i) (u i) j := by
  simp [augmentedMap, WithLp.ofLp_sum, Finset.sum_apply, PiLp.projₗ, smul_eq_mul]

private theorem augmentedMap_single {r d : ℕ} (v : Fin r → CoordinateSpace d)
    (u : Fin r → ℝ) (i : Fin r) :
    augmentedMap v u (EuclideanSpace.single i 1) = append (v i) (u i) := by
  ext j
  simp [augmentedMap_apply, EuclideanSpace.single, PiLp.single_apply]

private def dropLast (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun z j := z j.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem abs_cast_le_height (q : ℚ) : |(q : ℝ)| ≤ (rationalHeight q : ℝ) := by
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q.den)]
  calc
    |(q.num : ℝ)| / (q.den : ℝ) ≤ |(q.num : ℝ)| := div_le_self (abs_nonneg _) hden
    _ = (q.num.natAbs : ℝ) := by simp
    _ ≤ (rationalHeight q : ℝ) := by exact_mod_cast le_max_left q.num.natAbs q.den

/-- Projecting the augmented slice preserves its basis because the last axis
cannot lie in a space where the augmented functional is small. -/
theorem bracketSlice_conditional (slice : LatticeSliceSpec.sliceStatement) :
    bracketSliceStatement := by
  intro r C
  obtain ⟨D, E, hs⟩ := slice r (C + 1)
  let K := max C D
  have hCK : C ≤ K := le_max_left _ _
  have hDK : D ≤ K := le_max_right _ _
  refine ⟨K + 2, max E (D + 1), ?_⟩
  intro A N d hA hN hd v a c u H ha hH hbox hh
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.1
  have hNslice : LongEnough A E N :=
    ⟨hN.1, (power_mono hA (le_max_left E (D + 1))).trans hN.2⟩
  have hscale : Q A D < (N : ℝ) := by
    apply (Real.lt_log_iff_exp_lt hNpos).mp
    exact (pow_lt_pow_right₀ (by linarith : 1 < A) (Nat.lt_succ_self D)).trans_le
      ((power_mono hA (le_max_right E (D + 1))).trans hN.2)
  have hQin : Q A C ≤ Q A (C + 1) := bound_mono hA (Nat.le_succ C)
  have hdim : ControlledCount A (C + 1) (d + 1) := by
    have hp := one_le_power hA C
    have h₂ : 2 * power A C ≤ A * power A C :=
      mul_le_mul_of_nonneg_right hA (by linarith)
    change (d : ℝ) ≤ power A C at hd
    change ((d + 1 : ℕ) : ℝ) ≤ power A (C + 1)
    rw [Nat.cast_add, Nat.cast_one, show power A (C + 1) = A * power A C by
      simp [power, pow_succ, mul_comm]]
    linarith
  have hb : ‖append a 1‖ ≤ Q A (C + 1) := by
    have hn : ‖append a 1‖ ≤ ‖a‖ + 1 := by
      have hsquare : ‖append a 1‖ ^ 2 = ‖a‖ ^ 2 + 1 := by
        simp only [PiLp.norm_sq_eq_of_L2]
        rw [Fin.sum_univ_castSucc]
        simp [append]
      nlinarith [norm_nonneg (append a 1), norm_nonneg a]
    have hQone : 1 ≤ Q A C := Real.one_le_exp (by
      exact zero_le_one.trans (one_le_power hA C))
    exact hn.trans ((by linarith : ‖a‖ + 1 ≤ 2 * Q A C).trans (double_bound hA C))
  have hphase : ∀ h ∈ H, ∃ k : ℤ,
      |c + ⟪append a 1, WithLp.toLp 2 (fun j =>
        Int.fract (augmentedMap v u (WithLp.toLp 2 (integerCast h)) j))⟫_ℝ -
        (k : ℝ)| ≤ Q A (C + 1) / (N : ℝ) := by
    intro h hm
    obtain ⟨k, hk⟩ := hh h hm
    let s : ℝ := ∑ i, u i * (h i : ℝ)
    refine ⟨k - ⌊s⌋, ?_⟩
    rw [inner_append]
    have hbase (j : Fin d) :
        augmentedMap v u (WithLp.toLp 2 (integerCast h)) j.castSucc =
          (∑ i, (h i : ℝ) • v i) j := by
      simp [augmentedMap_apply, append, integerCast, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    have hlast : augmentedMap v u (WithLp.toLp 2 (integerCast h)) (Fin.last d) = s := by
      simp [augmentedMap_apply, append, integerCast, s, mul_comm]
    have heq : (fun j : Fin d =>
        (WithLp.toLp 2 (fun j => Int.fract
          (augmentedMap v u (WithLp.toLp 2 (integerCast h)) j)) :
            CoordinateSpace (d + 1)) j.castSucc) =
        (fun j => Int.fract ((∑ i, (h i : ℝ) • v i) j)) := by
      funext j
      exact congrArg Int.fract (hbase j)
    rw [heq]
    change |c + (⟪a, WithLp.toLp 2 (fun j =>
      Int.fract ((∑ i, (h i : ℝ) • v i) j))⟫_ℝ +
      Int.fract (augmentedMap v u (WithLp.toLp 2 (integerCast h)) (Fin.last d))) -
      ((k - ⌊s⌋ : ℤ) : ℝ)| ≤ _
    rw [hlast, Int.cast_sub]
    convert hk.trans (div_le_div_of_nonneg_right hQin hNpos.le) using 1
    congr 1
    simp only [Int.fract, s]
    ring
  obtain ⟨W, hW, hV, hslab⟩ := hs A N (d + 1) hA hNslice hdim
    (augmentedMap v u) (append a 1) c H hb
    ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hQin).trans hH)
    hbox hphase
  let P := W.map (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toLinearMap
  let L := P.map (dropLast d)
  obtain ⟨m, M, hdM, hmM, hM, hli, hspan⟩ := hW
  have hinj : Set.InjOn (dropLast d) (P : Set (Fin (d + 1) → ℝ)) := by
    intro x hx y hy hxy
    have hmem : WithLp.toLp 2 (x - y) ∈ W := by
      obtain ⟨z, hz, heq⟩ := Submodule.mem_map.mp (P.sub_mem hx hy)
      rwa [← heq]
    let t := (x - y) (Fin.last d)
    have hzero (j : Fin d) : (x - y) j.castSucc = 0 :=
      sub_eq_zero.mpr (congrFun hxy j)
    have hv : WithLp.toLp 2 (x - y) = EuclideanSpace.single (Fin.last d) t := by
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [EuclideanSpace.single, t]
      · simpa [EuclideanSpace.single, PiLp.single_apply] using hzero i
    have ht := hslab _ hmem
    rw [inner_append] at ht
    have hdrop : (fun j : Fin d => (WithLp.toLp 2 (x - y) :
        CoordinateSpace (d + 1)) j.castSucc) = 0 := funext hzero
    rw [hdrop, WithLp.toLp_zero, inner_zero_right, zero_add] at ht
    change |t| ≤ Q A D * ‖(WithLp.toLp 2 (x - y) : CoordinateSpace (d + 1))‖ / (N : ℝ) at ht
    rw [hv, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs] at ht
    have ht0 : |t| = 0 := by
      have hh := (le_div_iff₀ hNpos).mp ht
      by_contra h
      have hpos : 0 < |t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
      nlinarith [mul_pos (sub_pos.mpr hscale) hpos]
    funext j
    refine Fin.lastCases ?_ (fun i => congrFun hxy i) j
    exact sub_eq_zero.mp (abs_eq_zero.mp ht0)
  have hout : D ≤ K + 2 := hDK.trans (Nat.le_add_right K 2)
  refine ⟨L, m, fun j t => M j.castSucc t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hd.trans (power_mono hA (hCK.trans (Nat.le_add_right K 2)))
  · exact hmM.trans (power_mono hA hout)
  · intro j t
    exact (hM j.castSucc t).trans (bound_mono hA hout)
  · exact hli.map_injOn (dropLast d) (by rw [hspan]; exact hinj)
  · change Submodule.span ℝ (Set.range ((dropLast d) ∘ fun t j => (M j t : ℝ))) = L
    rw [Set.range_comp, ← Submodule.map_span, hspan]
  · intro i
    obtain ⟨w, hw, hr⟩ := hV i
    refine ⟨dropLast d (WithLp.ofLp w), Submodule.mem_map.mpr ⟨_, ?_, rfl⟩, ?_⟩
    · exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    rw [augmentedMap_single] at hr
    obtain ⟨hn, hj, q, b, e, hq, hqb, he⟩ := hr
    refine ⟨hn, hj, q, fun j => b j.castSucc, fun j => e j.castSucc, hq,
      hqb.trans (bound_mono hA hout), ?_⟩
    intro j
    refine ⟨?_, (he j.castSucc).2.trans
      (div_le_div_of_nonneg_right (bound_mono hA hout) (by positivity))⟩
    simpa [append, dropLast, PiLp.sub_apply] using (he j.castSucc).1
  · intro t
    let z : CoordinateSpace (d + 1) := WithLp.toLp 2 (fun j => (M j t : ℝ))
    have hzP : (fun j => (M j t : ℝ)) ∈ P := by
      change _ ∈ W.map _
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_range_self t)
    have hz : z ∈ W := by
      obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hzP
      have hwz : w = z := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).injective he
      exact hwz ▸ hw
    let q := M (Fin.last d) t
    have hq : (q.den : ℝ) ≤ Q A (K + 2) :=
      (show (q.den : ℝ) ≤ (rationalHeight q : ℝ) by exact_mod_cast le_max_right _ _).trans
        ((hM (Fin.last d) t).trans (bound_mono hA hout))
    refine ⟨hN.1, by decide, q.den, fun _ => -q.num, fun _ => ⟪append a 1, z⟫_ℝ,
      q.den_pos, hq, ?_⟩
    intro j
    refine ⟨?_, ?_⟩
    · rw [inner_append, Int.cast_neg, neg_div]
      change _ = -((q.num : ℝ) / (q.den : ℝ)) + (_ + (q : ℝ))
      rw [← Rat.cast_def]
      ring
    have hnorm : ‖z‖ ≤ ((d + 1 : ℕ) : ℝ) * Q A D := by
      apply (norm_le_sum_abs z).trans
      calc
        _ ≤ ∑ j : Fin (d + 1), Q A D := Finset.sum_le_sum (fun j _ =>
          (abs_cast_le_height (M j t)).trans (hM j t))
        _ = _ := by simp
    have hcount : ((d + 1 : ℕ) : ℝ) ≤ Q A K :=
      (show ((d + 1 : ℕ) : ℝ) ≤ power A D from hdM).trans
        ((power_mono hA hDK).trans
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    have hD : Q A D ≤ Q A K := bound_mono hA hDK
    have hnorm' : ‖z‖ ≤ Q A K * Q A K :=
      hnorm.trans (mul_le_mul hcount hD (Real.exp_pos _).le (Real.exp_pos _).le)
    calc
      _ ≤ Q A D * ‖z‖ / (N : ℝ) := hslab z hz
      _ ≤ Q A K ^ 3 / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul hD hnorm' (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by simpa using div_le_div_of_nonneg_right (cubed_bound hA K) hNpos.le

end

end LocalUniformity.InvBracketSlice

theorem _root_.«LocalUniformity».«InvBracketSlice».«bracketSlice» : _root_.«LocalUniformity».«InvBracketSliceSpec».«bracketSliceStatement» :=
  @_root_.«LocalUniformity».«InvBracketSlice».«bracketSlice_conditional» (@_root_.«LocalUniformity».«LatticeSlice».«latticeSlice»)
