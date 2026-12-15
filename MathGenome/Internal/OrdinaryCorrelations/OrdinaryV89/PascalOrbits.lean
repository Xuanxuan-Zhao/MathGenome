import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PascalOrbits
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Function Filter Set
open scoped ENat Polynomial NNReal Topology

namespace OrdinaryV89.PascalOrbits

abbrev Torus := PascalOrbitsSpec.Torus
noncomputable abbrev step := PascalOrbitsSpec.step
noncomputable abbrev observable := PascalOrbitsSpec.observable

theorem continuousStep : PascalOrbitsSpec.continuousStep := by
  intro D
  apply continuous_pi
  intro i
  by_cases h : i.val < D
  · simp only [PascalOrbitsSpec.step, dite_eq_left h]
    fun_prop
  · simpa only [step, PascalOrbitsSpec.step, dite_eq_right h] using continuous_apply i

theorem continuousObservable : PascalOrbitsSpec.continuousObservable := by
  intro D
  exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply 0))

theorem realizesPolynomial : PascalOrbitsSpec.realizesPolynomial := by
  intro D P hP
  let x (t : ℝ) (i : Fin (D + 1)) : UnitAddCircle :=
    ↑((fwdDiff (1 : ℝ))^[i.val] P.eval t)
  have advance (t : ℝ) (i : ℕ) :
      (fwdDiff (1 : ℝ))^[i] P.eval t + (fwdDiff (1 : ℝ))^[i + 1] P.eval t =
        (fwdDiff (1 : ℝ))^[i] P.eval (t + 1) := by
    simp only [iterate_succ_apply', fwdDiff, add_sub_cancel]
  have hstep (t : ℝ) : step D (x t) = x (t + 1) := by
    funext i
    by_cases h : i.val < D
    · simp only [step, PascalOrbitsSpec.step, dite_eq_left h, x]
      rw [← AddCircle.coe_add, advance]
    · have hi : i.val = D := by have := i.isLt; omega
      have hz : (fwdDiff (1 : ℝ))^[D + 1] P.eval = 0 :=
        P.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hP)
      have ht := advance t D
      simp only [hz, Pi.zero_apply, add_zero] at ht
      rw [step, PascalOrbitsSpec.step, dite_eq_right h]
      simp only [x, hi, ht]
  have horbit (j : ℕ) : (step D)^[j] (x 0) = x (j : ℝ) := by
    induction j with
    | zero => exact congrArg x (Nat.cast_zero (R := ℝ)).symm
    | succ j ih => rw [iterate_succ_apply', ih, hstep, Nat.cast_succ]
  refine ⟨x 0, fun j => ?_⟩
  rw [horbit]
  simp [PascalOrbitsSpec.observable, x, AddCircle.toCircle_apply_mk, Circle.coe_exp]

/-- At coordinate i there are only D - i further coordinates that can feed
into the orbit. Bound the two contributions at each step using this exponent. -/
private theorem coordinateDistance (D j : ℕ) (x y : Torus D) (i : Fin (D + 1)) :
    dist (((step D)^[j] x) i) (((step D)^[j] y) i) ≤
      (1 + (j : ℝ)) ^ (D - i.val) * dist x y := by
  induction j generalizing i with
  | zero => simpa using dist_le_pi_dist x y i
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    by_cases h : i.val < D
    · let k : Fin (D + 1) := ⟨i.val + 1, Nat.succ_lt_succ h⟩
      have hk : D - i.val = (D - k.val) + 1 := by dsimp [k]; omega
      simp only [PascalOrbitsSpec.step, dite_eq_left h]
      change dist (_ + ((step D)^[j] x) k) (_ + ((step D)^[j] y) k) ≤ _
      calc
        _ ≤ dist (((step D)^[j] x) i) (((step D)^[j] y) i) +
              dist (((step D)^[j] x) k) (((step D)^[j] y) k) := dist_add_add_le _ _ _ _
        _ ≤ (1 + (j : ℝ)) ^ (D - i.val) * dist x y +
              (1 + (j : ℝ)) ^ (D - k.val) * dist x y := add_le_add (ih i) (ih k)
        _ = (1 + ((j + 1 : ℕ) : ℝ)) * (1 + (j : ℝ)) ^ (D - k.val) * dist x y := by
              rw [hk, pow_succ, Nat.cast_succ]
              ring
        _ ≤ (1 + ((j + 1 : ℕ) : ℝ)) ^ (D - i.val) * dist x y := by
              rw [hk, pow_succ, mul_comm ((1 + ((j + 1 : ℕ) : ℝ)) ^ (D - k.val))]
              gcongr
              exact_mod_cast Nat.le_succ j
    · have hi : D - i.val = 0 := by omega
      simpa only [step, PascalOrbitsSpec.step, dite_eq_right h, hi, pow_zero, one_mul] using ih i

theorem iterateDistanceBound : PascalOrbitsSpec.iterateDistanceBound := by
  intro D j x y
  refine (dist_pi_le_iff (by positivity)).2 fun i => (coordinateDistance D j x y i).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg j)) (Nat.sub_le _ _)) dist_nonneg

private noncomputable def gridPoint {N : ℕ} (k : Fin N) : UnitAddCircle :=
  ↑((k.val : ℝ) / N)

private theorem exists_near_grid {N : ℕ} (hN : 0 < N) (y : UnitAddCircle) :
    ∃ k : Fin N, dist (gridPoint k) y ≤ 1 / (N : ℝ) := by
  obtain ⟨r, hr, rfl⟩ := AddCircle.eq_coe_Ico y
  have hr₀ : 0 ≤ r := hr.1
  have hr₁ : r < 1 := hr.2
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfloor : ⌊r * (N : ℝ)⌋₊ < N :=
    (Nat.floor_lt (mul_nonneg hr₀ hN'.le)).2 (by nlinarith)
  refine ⟨⟨_, hfloor⟩, ?_⟩
  let a : ℝ := (⌊r * (N : ℝ)⌋₊ : ℝ) / N
  have ha : a ≤ r :=
    (div_le_iff₀ hN').2 (Nat.floor_le (mul_nonneg hr₀ hN'.le))
  change dist (↑a : UnitAddCircle) (↑r : UnitAddCircle) ≤ _
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha)]
  apply (le_div_iff₀ hN').2
  have hmul : a * (N : ℝ) = ⌊r * (N : ℝ)⌋₊ := div_mul_cancel₀ _ hN'.ne'
  rw [sub_mul, hmul]
  exact (Nat.self_sub_floor_lt_one _).le

theorem orbitNetBound : PascalOrbitsSpec.orbitNetBound := by
  classical
  intro D δ hδ
  let B : ℕ := ⌊1 / δ⌋₊ + 1
  have hB : 0 < B := Nat.succ_pos _
  have hBδ : 1 / δ < (B : ℝ) := by
    simpa [B] using Nat.lt_floor_add_one (1 / δ)
  refine ⟨B ^ (D + 1), pow_pos hB _, fun m => ?_⟩
  let N : ℕ := B * (1 + m) ^ D
  have hN : 0 < N := by dsimp [N]; positivity
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hscale : (1 + (m : ℝ)) ^ D / N < δ := by
    apply (div_lt_iff₀ hN').2
    have h : 1 < (B : ℝ) * δ := (div_lt_iff₀ hδ).1 hBδ
    have hp : 0 < (1 + (m : ℝ)) ^ D := by positivity
    push_cast [N]
    nlinarith
  let center (q : Fin (D + 1) → Fin N) : Torus D := fun i => gridPoint (q i)
  let s := Finset.univ.image center
  refine ⟨s, ?_, ?_⟩
  · intro y _
    choose q hq using fun i => exists_near_grid hN (y i)
    have hgrid : dist (center q) y ≤ 1 / (N : ℝ) :=
      (dist_pi_le_iff (by positivity)).2 hq
    refine mem_iUnion₂.2 ⟨center q, Finset.mem_image_of_mem center (Finset.mem_univ q), ?_⟩
    let r : ℝ≥0 := ⟨δ, hδ.le⟩
    change (Finset.range m).sup (fun j => nndist ((step D)^[j] (center q))
      ((step D)^[j] y)) < r
    refine (Finset.sup_lt_iff (show ⊥ < r from hδ)).2 fun j hj => ?_
    change dist ((step D)^[j] (center q)) ((step D)^[j] y) < δ
    calc
      _ ≤ (1 + (j : ℝ)) ^ D * dist (center q) y := iterateDistanceBound D j _ _
      _ ≤ (1 + (m : ℝ)) ^ D * (1 / (N : ℝ)) := by
        gcongr
        exact_mod_cast (Finset.mem_range.mp hj).le
      _ < δ := by simpa only [mul_one_div] using hscale
  · calc
      s.card ≤ N ^ (D + 1) := by
        simpa [s, Fintype.card_fun] using
          (Finset.card_image_le (s := Finset.univ) (f := center))
      _ = _ := by dsimp only [N]; rw [mul_pow, ← pow_mul]

private theorem eventually_polynomial_le_exp (C k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (C : ℝ) * (1 + (m : ℝ)) ^ k ≤ Real.exp (ε * m) := by
  have hshift : Tendsto (fun m : ℕ => 1 + (m : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) ε hε).comp hshift
  have hlim : Tendsto (fun m : ℕ =>
      (C : ℝ) * (1 + (m : ℝ)) ^ k / Real.exp (ε * m)) atTop (𝓝 0) := by
    have hh := tendsto_const_nhds (x := (C : ℝ) * Real.exp ε) |>.mul ht
    rw [mul_zero] at hh
    refine hh.congr fun m => ?_
    dsimp only [Function.comp_apply]
    rw [Real.rpow_natCast, show -ε * (1 + (m : ℝ)) = -(ε * m) - ε by ring,
      Real.exp_sub, Real.exp_neg]
    field_simp
  filter_upwards [hlim.eventually_lt_const one_pos] with m hm
  exact ((div_lt_iff₀ (Real.exp_pos _)).1 hm).le.trans_eq (one_mul _)

theorem zeroEntropy : PascalOrbitsSpec.zeroEntropy := by
  intro D δ hδ ε hε
  obtain ⟨C, _, hnet⟩ := orbitNetBound D δ hδ
  filter_upwards [eventually_polynomial_le_exp C (D * (D + 1)) ε hε] with m hm
  obtain ⟨s, hs, hcard⟩ := hnet m
  have hN : LocalUniformity.orbitBallCoverNumber (step D) δ m ≤ (s.card : ℕ∞) :=
    iInf₂_le s hs
  refine (ENat.toENNReal_mono hN).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact (by exact_mod_cast hcard : (s.card : ℝ) ≤ (C : ℝ) * (1 + (m : ℝ)) ^ (D * (D + 1)))
    |>.trans hm

end OrdinaryV89.PascalOrbits
