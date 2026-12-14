import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Height
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RealCube
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MainProd
open scoped BigOperators

namespace LocalUniformity.Height

open CubeDataSpec (CubeTuple cubes)
open CubePhaseSpec (realFactor)
open RealCubeSpec (amplitude)

/-- A cube is determined by its base, the remaining shifts, and the restricted shift. -/
private theorem smallShift_count {j L : ℕ} (s : ℝ) (hs : 0 ≤ s) (i : Fin j) :
    ((cubes j L).filter (fun c => |(c.2 i : ℝ)| ≤ s)).card ≤
      L * (2 * L + 1) ^ (j - 1) * (2 * ⌊s⌋₊ + 1) := by
  classical
  let bases := Finset.Icc (1 : ℤ) (L : ℤ)
  let shifts := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let small := Finset.Icc (-((⌊s⌋₊ : ℕ) : ℤ)) ((⌊s⌋₊ : ℕ) : ℤ)
  let box := bases ×ˢ ((Fintype.piFinset fun _ : {r : Fin j // r ≠ i} => shifts) ×ˢ small)
  let code (c : CubeTuple j) : ℤ × (({r : Fin j // r ≠ i} → ℤ) × ℤ) :=
    (c.1, (fun r => c.2 r, c.2 i))
  have hdim : Fintype.card {r : Fin j // r ≠ i} = j - 1 := by
    rw [Fintype.card_subtype_compl (fun r : Fin j => r = i), Fintype.card_subtype_eq,
      Fintype.card_fin]
  have hbases : bases.card = L := by
    simp [bases, Int.card_Icc]
  have hshifts : shifts.card = 2 * L + 1 := by
    dsimp [shifts]
    rw [Int.card_Icc]
    omega
  have hsmall : small.card = 2 * ⌊s⌋₊ + 1 := by
    dsimp [small]
    rw [Int.card_Icc]
    omega
  have hbox : box.card = L * (2 * L + 1) ^ (j - 1) * (2 * ⌊s⌋₊ + 1) := by
    dsimp [box]
    rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, hdim, hbases, hshifts, hsmall, mul_assoc]
  rw [← hbox]
  refine Finset.card_le_card_of_injOn code ?_ ?_
  · intro c hc
    obtain ⟨hc, hi⟩ := Finset.mem_filter.mp hc
    have hb := CubeData.mem_cubes.mp hc ∅
    simp only [CubeSpec.position, Finset.sum_empty, add_zero] at hb
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Fintype.mem_piFinset.mpr fun r =>
        Finset.mem_Icc.mpr (abs_le.mp (CubeData.shift_bound hc r))
    · have ha : |c.2 i| ≤ (⌊s⌋₊ : ℤ) := by
        rw [Int.natCast_floor_eq_floor hs]
        exact Int.le_floor.mpr (by exact_mod_cast hi)
      exact Finset.mem_Icc.mpr (abs_le.mp ha)
  · intro c _ d _ hcd
    have hbase := congrArg Prod.fst hcd
    change c.1 = d.1 at hbase
    apply Prod.ext hbase
    funext r
    by_cases hr : r = i
    · subst r
      exact congrArg (fun x => x.2.2) hcd
    · exact congrArg (fun x => x.2.1 ⟨r, hr⟩) hcd

private def countingConstant (j : ℕ) : ℝ :=
  (j : ℝ) * 3 ^ (j - 1) * ((j : ℝ) + 1) ^ (j + 1)

private theorem smallShift_proportion {j L : ℕ} (hj : 0 < j) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) :
    let bad := (cubes j L).filter (fun c => ∃ i : Fin j, |(c.2 i : ℝ)| ≤ s)
    (bad.card : ℝ) / (cubes j L).card ≤ countingConstant j * ((2 * s + 1) / (L : ℝ)) := by
  classical
  let bad := (cubes j L).filter (fun c => ∃ i : Fin j, |(c.2 i : ℝ)| ≤ s)
  change (bad.card : ℝ) / (cubes j L).card ≤ _
  have hbad : bad.card ≤ j * (L * (2 * L + 1) ^ (j - 1) * (2 * ⌊s⌋₊ + 1)) := by
    have hset : bad = Finset.univ.biUnion (fun i : Fin j =>
        (cubes j L).filter (fun c => |(c.2 i : ℝ)| ≤ s)) := by
      ext c
      simp [bad, and_comm]
    rw [hset]
    simpa using Finset.card_biUnion_le_card_mul Finset.univ
      (fun i : Fin j => (cubes j L).filter (fun c => |(c.2 i : ℝ)| ≤ s))
      (L * (2 * L + 1) ^ (j - 1) * (2 * ⌊s⌋₊ + 1)) (fun i _ => smallShift_count s hs i)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hcubes : (L : ℝ) ^ (j + 1) ≤ ((j : ℝ) + 1) ^ (j + 1) * (cubes j L).card := by
    exact_mod_cast (CubeData.cube_count j L hL).1
  have hcard : (0 : ℝ) < (cubes j L).card := by
    by_contra! h
    exact (not_le_of_gt (pow_pos hLr _)) (hcubes.trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  have hnum : (bad.card : ℝ) ≤ (j : ℝ) * (L : ℝ) ^ j * (3 : ℝ) ^ (j - 1) * (2 * s + 1) := by
    calc
      _ ≤ (j : ℝ) * ((L : ℝ) * (2 * L + 1) ^ (j - 1) * (2 * (⌊s⌋₊ : ℕ) + 1)) := by
        exact_mod_cast hbad
      _ ≤ (j : ℝ) * ((L : ℝ) * (3 * L) ^ (j - 1) * (2 * s + 1)) := by
        have hf := Nat.floor_le hs
        gcongr
        linarith
      _ = _ := by
        have hpow : (L : ℝ) ^ j = (L : ℝ) ^ (j - 1) * L := by
          rw [← pow_succ, Nat.sub_add_cancel hj]
        rw [mul_pow, hpow]
        ring
  calc
    _ ≤ (j : ℝ) * (L : ℝ) ^ j * (3 : ℝ) ^ (j - 1) * (2 * s + 1) /
        ((L : ℝ) ^ (j + 1) / ((j : ℝ) + 1) ^ (j + 1)) :=
      div_le_div₀ (by positivity) hnum (by positivity) ((div_le_iff₀ (by positivity)).2
        (by simpa only [mul_comm] using hcubes))
    _ = _ := by
      unfold countingConstant
      rw [pow_succ (L : ℝ) j]
      field_simp

/-- Removing cubes with a small shift leaves a cube with large weight. -/
private theorem exists_large_shift_cube {j L : ℕ} {δ : ℝ} {w : CubeTuple j → ℝ}
    (hj : 0 < j) (hL : 0 < L) (hδ : 0 < δ)
    (hlen : 4 * countingConstant j / δ ≤ (L : ℝ))
    (hw : ∀ c ∈ cubes j L, w c ≤ 1)
    (hmean : δ ≤ finiteAverage (cubes j L) w) :
    ∃ c ∈ cubes j L, (∀ i : Fin j,
      δ / (8 * countingConstant j) * (L : ℝ) < |(c.2 i : ℝ)|) ∧ δ / 4 ≤ w c := by
  classical
  let S := cubes j L
  let T := countingConstant j
  have hT : 0 < T := by
    unfold T countingConstant
    positivity
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  let s := δ / (8 * T) * (L : ℝ)
  have hs : 0 ≤ s := by positivity
  let bad := S.filter (fun c => ∃ i : Fin j, |(c.2 i : ℝ)| ≤ s)
  have hprop : (bad.card : ℝ) / S.card ≤ δ / 2 := by
    refine (smallShift_proportion hj hL s hs).trans ?_
    change T * ((2 * s + 1) / (L : ℝ)) ≤ δ / 2
    have hTL : T / (L : ℝ) ≤ δ / 4 := by
      apply (div_le_iff₀ hLr).2
      have hh := (div_le_iff₀ hδ).1 hlen
      linarith
    calc
      _ = δ / 4 + T / (L : ℝ) := by
        dsimp [s]
        field_simp
        ring
      _ ≤ _ := by linarith
  have hcard : (0 : ℝ) < S.card := by
    by_contra! h
    have hz : (S.card : ℝ) = 0 := le_antisymm h (by positivity)
    unfold finiteAverage at hmean
    rw [Finset.expect_eq_sum_div_card, ← show S = cubes j L from rfl, hz, div_zero] at hmean
    exact hδ.not_ge hmean
  by_contra! hn
  have hsum : (∑ c ∈ S, w c) ≤ (bad.card : ℝ) + S.card * (δ / 4) := by
    calc
      _ ≤ ∑ c ∈ S, ((if ∃ i : Fin j, |(c.2 i : ℝ)| ≤ s then 1 else 0) + δ / 4) := by
        apply Finset.sum_le_sum
        intro c hc
        split_ifs with h
        · linarith [hw c hc]
        · have hh : ∀ i : Fin j, s < |(c.2 i : ℝ)| := by simpa only [not_exists, not_le] using h
          linarith [hn c hc hh]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
  have htotal : finiteAverage S w ≤ δ / 2 + δ / 4 := by
    rw [finiteAverage, Finset.expect_eq_sum_div_card]
    calc
      _ ≤ ((bad.card : ℝ) + S.card * (δ / 4)) / S.card :=
        div_le_div_of_nonneg_right hsum hcard.le
      _ = (bad.card : ℝ) / S.card + δ / 4 := by
        rw [add_div, mul_comm (S.card : ℝ), mul_div_cancel_right₀ _ hcard.ne']
      _ ≤ _ := add_le_add_left hprop _
  linarith [show δ ≤ finiteAverage S w from hmean]

private theorem realFactor_mean_lower {j L : ℕ} {X δ : ℝ}
    {a : ModelPair} {f : ArithmeticSequence} (hf : OneBounded f)
    (hprod : δ ≤ MainProdSpec.factorProductMean (j := j) f X a (fun _ => 0) L) :
    δ ≤ finiteAverage (cubes j L) (fun c => ‖realFactor X a.tau c‖) := by
  classical
  let _ : NeZero (a.xi.level : ℕ) := ⟨a.xi.level.pos.ne'⟩
  apply hprod.trans
  rw [MainProdSpec.factorProductMean, finiteAverage, finiteAverage,
    Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro c _
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro p _
  let _ : Fact p.val.val.Prime := ⟨p.val.property⟩
  exact (Padic.local_cube p.val.val _
    (Padic.local_factor_measurable a.xi.character f a.tau p.val.val 0)
    (Padic.local_factor_bound a.xi.character f hf a.tau p.val.val 0 (by simp)) c).2

/-- The positive product mean forces the stated height bound for the same pair. -/
theorem heightBound_conditional.{u,v}
    (positiveProduct : MainProdSpec.positiveProductStatement.{u,v}) :
    HeightSpec.heightBoundStatement.{u,v} := by
  classical
  intro N k dim M hk B F hF η hη
  let j := k + 1
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hjpos : 0 < j := by omega
  obtain ⟨δ, H₁, hδ, hpositive⟩ := positiveProduct B F hF η hη
  obtain ⟨D, hD, hreal⟩ := RealCube.realFactor_bound j hj
  let T := countingConstant j
  let b := δ / (8 * T) / 2
  have hT : 0 < T := by
    unfold T countingConstant
    positivity
  have hb : 0 < b := by positivity
  let K := (D / (δ / 4)) / b ^ j
  refine ⟨K, max H₁ (max 2 (4 * T / δ + 1)), by positivity, ?_⟩
  intro A C
  obtain ⟨X₀, hX₀⟩ := hpositive A C
  refine ⟨X₀, ?_⟩
  intro X H f a hX hH hadm hf hmul ha hbias hcond hτ
  have hH₁ : H₁ ≤ H := (le_max_left _ _).trans hH
  have hH₂ : 2 ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hH₃ : 4 * T / δ + 1 ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  obtain ⟨L, _, hclose, _, hprod⟩ :=
    hX₀ X H f a hX hH₁ hadm hf hmul ha hbias hcond hτ
  obtain ⟨hclo, hchi⟩ := abs_le.mp hclose
  have hLr : (0 : ℝ) < L := by linarith
  have hL : 0 < L := by exact_mod_cast hLr
  have hXp : 0 < X := hadm.1.trans_le hadm.2
  have hXone : 1 ≤ X := by linarith [hadm.2]
  have hLX : (L : ℝ) ≤ X + 1 := by linarith [hadm.2]
  have hlen : 4 * T / δ ≤ (L : ℝ) := by linarith
  have hmean := realFactor_mean_lower hf (hprod (fun _ => 0) (by simp))
  obtain ⟨c, hc, hsteps, hnorm⟩ := exists_large_shift_cube hjpos hL hδ hlen
    (fun c hc => CubePhase.norm_realFactor_le_one hXp hc a.tau) hmean
  change |a.tau| ≤ K * (X / H) ^ j
  by_cases ht : a.tau = 0
  · rw [ht, abs_zero]
    positivity
  have hsteps' (i : Fin j) : b * H ≤ |(c.2 i : ℝ)| := by
    refine le_trans ?_ (hsteps i).le
    calc
      b * H = (δ / (8 * T)) * (H / 2) := by dsimp [b]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hP : (b * H) ^ j ≤ ∏ i : Fin j, |(c.2 i : ℝ)| := by
    calc
      _ = ∏ _ : Fin j, (b * H) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hsteps' i)
  have hU : 0 < amplitude X a.tau c := by
    apply div_pos _ (pow_pos hXp _)
    exact mul_pos (abs_pos.mpr ht) ((pow_pos (mul_pos hb hadm.1) _).trans_le hP)
  have hUbound : amplitude X a.tau c ≤ D / (δ / 4) := by
    have h := hnorm.trans ((hreal X a.tau L c hXone hLX hc hU).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le))
    rw [← div_eq_mul_inv, le_div_iff₀ hU] at h
    exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h)
  have hscale : |a.tau| * (b * H) ^ j / X ^ j ≤ D / (δ / 4) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
      (pow_nonneg hXp.le _)).trans hUbound
  rw [div_le_iff₀ (pow_pos hXp j)] at hscale
  have hid : K * (X / H) ^ j * (b * H) ^ j = (D / (δ / 4)) * X ^ j := by
    dsimp only [K]
    rw [mul_assoc, ← mul_pow]
    have he : X / H * (b * H) = b * X := by
      rw [mul_comm b H, ← mul_assoc, div_mul_cancel₀ _ hadm.1.ne', mul_comm]
    rw [he, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  exact (le_of_mul_le_mul_right (hscale.trans_eq hid.symm) (pow_pos (mul_pos hb hadm.1) j))

end LocalUniformity.Height

universe v8_closure_3fb55c5884a517c9_u0 v8_closure_3fb55c5884a517c9_u1
theorem _root_.«LocalUniformity».«Height».«heightBound» : _root_.«LocalUniformity».«HeightSpec».«heightBoundStatement».{v8_closure_3fb55c5884a517c9_u0, v8_closure_3fb55c5884a517c9_u1} :=
  @_root_.«LocalUniformity».«Height».«heightBound_conditional».{v8_closure_3fb55c5884a517c9_u0, v8_closure_3fb55c5884a517c9_u1} (@_root_.«LocalUniformity».«MainProd».«positiveProduct».{v8_closure_3fb55c5884a517c9_u0, v8_closure_3fb55c5884a517c9_u1})
