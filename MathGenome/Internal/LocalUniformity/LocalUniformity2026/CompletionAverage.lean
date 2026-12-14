import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CompletionAverage
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteFourier
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

open Classical

namespace LocalUniformity.CompletionAverage

open CompletionAverageSpec
open private eq_of_cast_eq interval_diameter interval_cast_inj cast_position cyclicExtend_apply
  cyclicExtend_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

noncomputable section

private theorem modulus_large (k : ℕ) (I : ShortInterval) (hI : I.integers.Nonempty) :
    2 * I.integers.card < modulus k I := by
  have ht := Finset.card_pos.mpr hI
  dsimp [modulus]
  nlinarith

theorem noWrap : noWrapStatement := by
  intro k I b _ hk hI
  exact Box.intervalGowers_cyclicExtend I b (by omega) hI (modulus_large k I hI)

private theorem conjugateAt_mul {k : ℕ} (ω : CubeVertex k) (a b : ℂ) :
    CubeSpec.conjugateAt ω (a * b) = CubeSpec.conjugateAt ω a * CubeSpec.conjugateAt ω b := by
  simp only [CubeSpec.conjugateAt, conjugate]
  split <;> simp

private theorem conjugateAt_twice {k : ℕ} (ω : CubeVertex k) (a : ℂ) :
    CubeSpec.conjugateAt ω (CubeSpec.conjugateAt ω a) = a := by
  by_cases h : Even ω.card <;> simp [CubeSpec.conjugateAt, conjugate, h]

private theorem norm_conjugateAt {k : ℕ} (ω : CubeVertex k) (a : ℂ) :
    ‖CubeSpec.conjugateAt ω a‖ = ‖a‖ := by
  by_cases h : Even ω.card <;> simp [CubeSpec.conjugateAt, conjugate, h]

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem norm_groupGowers_le_one {k : ℕ} (f : G → ℂ) (hk : 0 < k) (hf : ∀ x, ‖f x‖ ≤ 1) :
    CubeSpec.groupGowers k f ≤ 1 := by
  have hm : ‖CubeSpec.groupCubeMean (j := k) (fun _ => f)‖ ≤ 1 := by
    change ‖Finset.expect Finset.univ (fun c : G × (Fin k → G) =>
      CubeSpec.cornerProduct (fun _ => f) c.1 c.2)‖ ≤ 1
    calc
      _ ≤ Finset.expect Finset.univ (fun c : G × (Fin k → G) =>
        ‖CubeSpec.cornerProduct (fun _ => f) c.1 c.2‖) := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 1 := by
        calc
          _ ≤ Finset.expect Finset.univ (fun _ : G × (Fin k → G) => (1 : ℝ)) := by
            apply Finset.expect_le_expect
            intro c _
            rw [CubeSpec.cornerProduct, norm_prod]
            exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => by
              rw [norm_conjugateAt]
              exact hf _)
          _ = 1 := Fintype.expect_const _
  unfold CubeSpec.groupGowers
  rw [← Real.one_rpow ((2 ^ k : ℝ)⁻¹)]
  exact Real.rpow_le_rpow (Box.groupCube_nonneg (j := k) f hk).2 ((Complex.re_le_norm _).trans hm) (by positivity)

/-- The alternating cube product of an additive character cancels in order at least two. -/
private theorem character_cube {k : ℕ} (hk : 2 ≤ k) (χ : AddChar G ℂ)
    (x : G) (h : Fin k → G) :
    CubeSpec.cornerProduct (fun _ => ⇑χ) x h = 1 := by
  classical
  have pair (i : Fin k) (v : CubeVertex k → ℂ)
      (hv : ∀ s, i ∉ s → CubeSpec.conjugateAt s (v s) *
        CubeSpec.conjugateAt (insert i s) (v (insert i s)) = 1) :
      (∏ s : CubeVertex k, CubeSpec.conjugateAt s (v s)) = 1 := by
    let S := (Finset.univ : Finset (Fin k)).erase i
    have hs : insert i S = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
    have hi : i ∉ S := Finset.notMem_erase _ _
    have hu : (Finset.univ : Finset (CubeVertex k)) = Finset.univ.powerset := by
      ext s
      simp
    rw [hu, ← hs, Finset.prod_powerset_insert hi, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro s hmem
    exact hv s (fun hm => hi (Finset.mem_powerset.mp hmem hm))
  have cancel (i : Fin k) (v : CubeVertex k → ℂ)
      (hv : ∀ s, i ∉ s → v (insert i s) = v s)
      (hn : ∀ s, ‖v s‖ = 1) :
      (∏ s : CubeVertex k, CubeSpec.conjugateAt s (v s)) = 1 := by
    apply pair i
    intro s hs
    have he : Even (insert i s).card ↔ ¬ Even s.card := by
      rw [Finset.card_insert_of_notMem hs, Nat.even_add_one]
    have hz : star (v s) * v s = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hn]
      norm_num
    rw [hv s hs]
    by_cases hp : Even s.card
    · simpa [CubeSpec.conjugateAt, conjugate, hp, he, mul_comm] using hz
    · simpa [CubeSpec.conjugateAt, conjugate, hp, he] using hz
  have hc (y : G) : ‖χ y‖ = 1 := FiniteFourier.unitary χ y
  have hpos (s : CubeVertex k) :
      χ (CubeSpec.position x h s) = χ x * ∏ i : Fin k, if i ∈ s then χ (h i) else 1 := by
    rw [CubeSpec.position, χ.map_add_eq_mul]
    have hsum (s : Finset (Fin k)) : χ (∑ i ∈ s, h i) = ∏ i ∈ s, χ (h i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, χ.map_add_eq_mul, ih]
    rw [hsum]
    rw [← Finset.prod_filter]
    congr 1
    apply Finset.prod_congr (by ext; simp)
    intro i _
    rfl
  simp only [CubeSpec.cornerProduct, hpos, conjugateAt_mul, Finset.prod_mul_distrib]
  have hbase := cancel ⟨0, by omega⟩ (fun _ => χ x) (fun _ _ => rfl) (fun _ => hc x)
  rw [hbase, one_mul]
  have hprod (s : CubeVertex k) :
      CubeSpec.conjugateAt s (∏ i : Fin k, if i ∈ s then χ (h i) else 1) =
      ∏ i : Fin k, CubeSpec.conjugateAt s (if i ∈ s then χ (h i) else 1) := by
    by_cases hp : Even s.card <;> simp only [CubeSpec.conjugateAt, conjugate, hp, ite_false, ite_true, ← starRingEnd_apply, map_prod]
  simp_rw [hprod]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro i _
  have hnt : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨j, hj⟩ := exists_ne i
  apply cancel j (fun s => if i ∈ s then χ (h i) else 1)
  · intro s _
    simp [hj.symm]
  · intro s
    split_ifs <;> simp [hc]

private theorem groupGowers_mul_character {k : ℕ} (hk : 2 ≤ k)
    (b : G → ℂ) (χ : AddChar G ℂ) :
    CubeSpec.groupGowers k (fun n => b n * χ n) = CubeSpec.groupGowers k b := by
  unfold CubeSpec.groupGowers CubeSpec.groupCubeMean
  congr 3
  funext c
  simp only [CubeSpec.cornerProduct, conjugateAt_mul, Finset.prod_mul_distrib]
  rw [show (∏ ω : CubeVertex k, CubeSpec.conjugateAt ω (χ (CubeSpec.position c.1 c.2 ω))) =
    1 from character_cube hk χ c.1 c.2, mul_one]

private def knownProduct {k : ℕ} (f : CubeVertex k → G → ℂ) (x : G) (h : Fin k → G) : ℂ :=
  ∏ ω ∈ (Finset.univ : Finset (CubeVertex k)).erase ∅, f ω (CubeSpec.position x h ω)

private theorem norm_character_sum {k : ℕ} (hk : 2 ≤ k) (b : G → ℂ)
    (f : CubeVertex k → G → ℂ) (hf : ∀ ω ≠ ∅, ∀ x, ‖f ω x‖ ≤ 1)
    (χ : Fin k → AddChar G ℂ) :
    ‖∑ c : G × (Fin k → G), (∏ i, χ i (c.2 i)) * (b c.1 * knownProduct f c.1 c.2)‖ ≤
      (Fintype.card G : ℝ) ^ (k + 1) * CubeSpec.groupGowers k b := by
  classical
  -- Place each frequency at its singleton corner and undo its base phase at the origin.
  let g (ω : CubeVertex k) (x : G) : ℂ :=
    if ω = ∅ then b x * (∑ i, -(χ i)) x else
      CubeSpec.conjugateAt ω (f ω x * ∏ i, if ω = {i} then χ i x else 1)
  have hbase (x : G) : g ∅ x = b x * (∑ i, -(χ i)) x := ite_eq_left rfl
  have hcorner (x : G) (h : Fin k → G) :
      CubeSpec.cornerProduct g x h = (∏ i, χ i (h i)) * (b x * knownProduct f x h) := by
    unfold CubeSpec.cornerProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex k))]
    simp only [Cube.position_empty, hbase]
    have hzero (z : ℂ) : CubeSpec.conjugateAt (∅ : CubeVertex k) z = z := by
      simp [CubeSpec.conjugateAt]
    rw [hzero]
    have hknown : (∏ ω ∈ (Finset.univ : Finset (CubeVertex k)).erase ∅,
        CubeSpec.conjugateAt ω (g ω (CubeSpec.position x h ω))) =
        knownProduct f x h * ∏ i, χ i (x + h i) := by
      unfold knownProduct
      calc
        _ = ∏ ω ∈ (Finset.univ : Finset (CubeVertex k)).erase ∅,
            f ω (CubeSpec.position x h ω) *
              ∏ i, if ω = {i} then χ i (CubeSpec.position x h ω) else 1 := by
          apply Finset.prod_congr rfl
          intro ω hω
          rw [show g ω (CubeSpec.position x h ω) = _ from
            ite_eq_right (Finset.mem_erase.mp hω).1, conjugateAt_twice]
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_comm]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [Finset.prod_eq_single_of_mem {i} (by simp)]
          · simp
          · intro ω _ hω
            simp [hω]
    rw [hknown, AddChar.sum_apply]
    simp_rw [AddChar.neg_apply', AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    have hcancel : (∏ i, (χ i x)⁻¹) * (∏ i, χ i x) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      have hχ : χ i x ≠ 0 := by
        intro he
        simpa [he] using FiniteFourier.unitary (χ i) x
      simp [hχ]
    calc
      _ = (b x * knownProduct f x h) * (((∏ i, (χ i x)⁻¹) * (∏ i, χ i x)) *
          ∏ i, χ i (h i)) := by ring
      _ = _ := by rw [hcancel, one_mul, mul_comm]
  have hg (ω : CubeVertex k) (hω : ω ≠ ∅) (x : G) : ‖g ω x‖ ≤ 1 := by
    rw [show g ω x = _ from ite_eq_right hω, norm_conjugateAt, norm_mul, norm_prod]
    simpa only [apply_ite (fun z : ℂ => ‖z‖), AddChar.norm_apply, norm_one, ite_self,
      Finset.prod_const_one, mul_one] using hf ω hω x
  have hm : ‖CubeSpec.groupCubeMean g‖ ≤ CubeSpec.groupGowers k b := by
    apply (Box.norm_groupCubeMean_le g (by omega)).trans
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex k))]
    have hb : CubeSpec.groupGowers k (g ∅) = CubeSpec.groupGowers k b := by
      change CubeSpec.groupGowers k (fun x => g ∅ x) = _
      simp_rw [hbase]
      exact groupGowers_mul_character hk b _
    rw [hb]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (Box.groupCube_nonneg (j := k) b (by omega)).2 _)
      (Finset.prod_le_one₀
        (fun _ _ => Real.rpow_nonneg (Box.groupCube_nonneg (j := k) _ (by omega)).2 _)
        (fun ω hω => norm_groupGowers_le_one _ (by omega) (hg ω (Finset.mem_erase.mp hω).1)))
  rw [CubeSpec.groupCubeMean, finiteAverage, Finset.expect_eq_sum_div_card, norm_div,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← pow_succ', Complex.norm_natCast] at hm
  push_cast at hm
  have hp : 0 < (Fintype.card G : ℝ) ^ (k + 1) := by positivity
  simpa only [hcorner, mul_comm ((Fintype.card G : ℝ) ^ (k + 1))] using (div_le_iff₀ hp).mp hm

variable {D : Type*} [Fintype D]

private def differenceCount (q : D → G) (h : G) : ℂ := by
  classical
  exact ∑ a : D, ∑ b : D, if q a - q b = h then 1 else 0

/-- Fourier coefficient of the unnormalized difference count. -/
private def spectrum (q : D → G) (χ : AddChar G ℂ) : ℂ :=
  (‖∑ a : D, χ (q a)‖ ^ 2 / (Fintype.card G : ℝ) : ℝ)

private theorem spectrum_eq (q : D → G) (χ : AddChar G ℂ) :
    spectrum q χ = (∑ a : D, ∑ b : D, χ (q b) * star (χ (q a))) / (Fintype.card G : ℂ) := by
  unfold spectrum
  push_cast
  congr 1
  rw [← Complex.conj_mul']
  simp only [Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_comm]
  rw [Finset.sum_comm]

private theorem char_orthog_sum (x y : G) :
    (∑ χ : AddChar G ℂ, χ x * star (χ y)) = if x = y then (Fintype.card G : ℂ) else 0 := by
  classical
  simpa only [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj,
    starRingEnd_apply, sub_eq_zero] using AddChar.sum_apply_eq_ite (x - y)

private theorem spectrum_inversion (q : D → G) (h : G) :
    differenceCount q h = ∑ χ : AddChar G ℂ, spectrum q χ * χ h := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hχ (χ : AddChar G ℂ) :
      spectrum q χ * χ h =
      (∑ a : D, ∑ b : D, χ (h + q b) * star (χ (q a))) / (Fintype.card G : ℂ) := by
    rw [spectrum_eq, div_mul_eq_mul_div]
    simp_rw [Finset.sum_mul, AddChar.map_add_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hχ]
  rw [← Finset.sum_div]
  have hsum :
      (∑ χ : AddChar G ℂ, ∑ a : D, ∑ b : D, χ (h + q b) * star (χ (q a))) =
      ∑ a : D, ∑ b : D, ∑ χ : AddChar G ℂ, χ (h + q b) * star (χ (q a)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  rw [hsum]
  simp_rw [char_orthog_sum, Finset.sum_div]
  unfold differenceCount
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he : h + q b = q a ↔ q a - q b = h := by
    rw [sub_eq_iff_eq_add, eq_comm]
  rw [he]
  split <;> simp [hcard]

private theorem spectrum_total (q : D → G) (hq : Function.Injective q) :
    ∑ χ : AddChar G ℂ, ‖spectrum q χ‖ = (Fintype.card D : ℝ) := by
  classical
  have h := spectrum_inversion q 0
  simp only [AddChar.map_zero_eq_one, mul_one] at h
  have hd : differenceCount q 0 = (Fintype.card D : ℂ) := by
    simp [differenceCount, sub_eq_zero, hq.eq_iff]
  rw [hd] at h
  have hn (χ : AddChar G ℂ) : ‖spectrum q χ‖ = (spectrum q χ).re := by
    rw [spectrum, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
  simpa only [hn, Complex.re_sum, Complex.natCast_re] using (congrArg Complex.re h).symm


private theorem sum_differenceCount {k : ℕ} (q : D → G) (F : (Fin k → G) → ℂ) :
    (∑ h : Fin k → G, (∏ i, differenceCount q (h i)) * F h) =
    ∑ uv : (Fin k → D) × (Fin k → D), F (fun i => q (uv.1 i) - q (uv.2 i)) := by
  classical
  have hcount (h : G) :
      differenceCount q h = ∑ uv : D × D, if q uv.1 - q uv.2 = h then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    rfl
  let diff (uv : Fin k → D × D) (i : Fin k) := q (uv i).1 - q (uv i).2
  simp_rw [hcount, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcollapse (uv : Fin k → D × D) :
      (∑ h : Fin k → G, (∏ i, if diff uv i = h i then (1 : ℂ) else 0) * F h) =
        F (diff uv) := by
    simp_rw [Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff, ite_mul, one_mul,
      zero_mul, Fintype.sum_ite_eq]
  simp_rw [show ∀ (uv : Fin k → D × D) (i : Fin k), q (uv i).1 - q (uv i).2 = diff uv i
      from fun _ _ => rfl, hcollapse]
  let e : (Fin k → D × D) ≃ (Fin k → D) × (Fin k → D) :=
    ⟨fun uv => (fun i => (uv i).1, fun i => (uv i).2),
      fun uv i => (uv.1 i, uv.2 i), fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem norm_triangular_sum {k : ℕ} (hk : 2 ≤ k)
    (q : D → G) (hq : Function.Injective q) (b : G → ℂ) (f : CubeVertex k → G → ℂ)
    (hf : ∀ ω ≠ ∅, ∀ x, ‖f ω x‖ ≤ 1) :
    ‖∑ x : G, ∑ uv : (Fin k → D) × (Fin k → D),
      b x * knownProduct f x (fun i => q (uv.1 i) - q (uv.2 i))‖ ≤
      (Fintype.card D : ℝ) ^ k * ((Fintype.card G : ℝ) ^ (k + 1) * CubeSpec.groupGowers k b) := by
  classical
  let F (c : G × (Fin k → G)) := b c.1 * knownProduct f c.1 c.2
  have he :
      (∑ x : G, ∑ uv : (Fin k → D) × (Fin k → D),
        b x * knownProduct f x (fun i => q (uv.1 i) - q (uv.2 i))) =
      ∑ c : G × (Fin k → G), (∏ i, differenceCount q (c.2 i)) * F c := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => (sum_differenceCount q (fun h => F (x,h))).symm
  rw [he]
  have hFourier :
      (∑ c : G × (Fin k → G), (∏ i, differenceCount q (c.2 i)) * F c) =
      ∑ χ : Fin k → AddChar G ℂ,
        (∏ i, spectrum q (χ i)) *
          ∑ c : G × (Fin k → G), (∏ i, χ i (c.2 i)) * F c := by
    simp_rw [spectrum_inversion, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.prod_mul_distrib, mul_assoc]
  rw [hFourier]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul, norm_prod]
  calc
    _ ≤ ∑ χ : Fin k → AddChar G ℂ, (∏ i, ‖spectrum q (χ i)‖) *
        ((Fintype.card G : ℝ) ^ (k + 1) * CubeSpec.groupGowers k b) := by
      apply Finset.sum_le_sum
      intro χ _
      exact mul_le_mul_of_nonneg_left (norm_character_sum hk b f hf χ) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin k) (χ : AddChar G ℂ) => ‖spectrum q χ‖),
        spectrum_total q hq, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]

end Group

private theorem extension_injective {k : ℕ} {I : ShortInterval} (hI : I.integers.Nonempty) :
    Set.InjOn (fun n : ℤ => (n : ZMod (modulus k I))) (extension k I) := by
  intro a ha b hb he
  apply eq_of_cast_eq he
  have ht : 0 < (I.integers.card : ℤ) := by exact_mod_cast Finset.card_pos.mpr hI
  have al := (Finset.mem_Icc.mp ha).1
  have au := (Finset.mem_Icc.mp ha).2
  have bl := (Finset.mem_Icc.mp hb).1
  have bu := (Finset.mem_Icc.mp hb).2
  simp only [modulus, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [abs_lt]
  constructor <;> nlinarith

private theorem position_mem_extension {k : ℕ} {I : ShortInterval}
    {n : ℤ} (hn : n ∈ I.integers) (uv : Draw k I × Draw k I) (ω : CubeVertex k) :
    CubeSpec.position n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ)) ω ∈ extension k I := by
  have hn' := Finset.mem_Ioc.mp hn
  have hcard : (I.integers.card : ℤ) = ⌊I.v + I.length⌋ - ⌊I.v⌋ :=
    Int.card_Ioc_of_le _ _ (hn'.1.le.trans hn'.2)
  have ht : 0 ≤ (I.integers.card : ℤ) := by positivity
  have hc : (ω.card : ℤ) ≤ k := by exact_mod_cast (Finset.card_le_univ ω).trans_eq (Fintype.card_fin k)
  let d (i : Fin k) := (uv.1 i : ℤ) - (uv.2 i : ℤ)
  have hd (i : Fin k) : -(I.integers.card : ℤ) ≤ d i ∧ d i ≤ I.integers.card :=
    abs_le.mp (interval_diameter I (uv.2 i).property (uv.1 i).property)
  have hl : (∑ i ∈ ω, -(I.integers.card : ℤ)) ≤ ∑ i ∈ ω, d i :=
    Finset.sum_le_sum (fun i _ => (hd i).1)
  have hu : (∑ i ∈ ω, d i) ≤ ∑ i ∈ ω, (I.integers.card : ℤ) :=
    Finset.sum_le_sum (fun i _ => (hd i).2)
  simp only [Finset.sum_const, nsmul_eq_mul] at hl hu
  apply Finset.mem_Icc.mpr
  change ⌊I.v⌋ - (k : ℤ) * I.integers.card ≤ n + ∑ i ∈ ω, d i ∧
    n + ∑ i ∈ ω, d i ≤ ⌊I.v⌋ + ((k : ℤ) + 1) * I.integers.card
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hc ht]

private theorem cyclicExtend_oneBounded {m : ℕ} (S : Finset ℤ) (f : ℤ → ℂ)
    (hinj : Set.InjOn (fun n : ℤ => (n : ZMod m)) S)
    (hf : ∀ n ∈ S, ‖f n‖ ≤ 1) (x : ZMod m) :
    ‖BoxSpec.cyclicExtend m S f x‖ ≤ 1 := by
  change ‖Box.cyclicExtend m S f x‖ ≤ 1
  by_cases hx : ∃ n ∈ S, (n : ZMod m) = x
  · obtain ⟨n, hn, rfl⟩ := hx
    rw [cyclicExtend_apply hinj hn]
    exact hf n hn
  · rw [cyclicExtend_eq_zero f hx]
    simp

private theorem sum_cyclicExtend_mul {m : ℕ} [NeZero m] (S : Finset ℤ) (b : ℤ → ℂ)
    (F : ZMod m → ℂ) :
    (∑ x : ZMod m, BoxSpec.cyclicExtend m S b x * F x) =
      ∑ n ∈ S, b n * F (n : ZMod m) := by
  classical
  simp only [BoxSpec.cyclicExtend, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_eq_single_of_mem (n : ZMod m) (Finset.mem_univ _)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

theorem tensor : tensorStatement := by
  classical
  intro k I b f hk hf
  by_cases hI : I.integers.Nonempty
  · let m := modulus k I
    let T := I.integers.card
    have ht : 0 < T := Finset.card_pos.mpr hI
    have hm : 2 * T < m := modulus_large k I hI
    let : NeZero m := ⟨by omega⟩
    let q (n : ↥I.integers) : ZMod m := (n.val : ZMod m)
    have hq : Function.Injective q := fun a b hab =>
      Subtype.ext (interval_cast_inj I hm a.property b.property hab)
    let b₀ := BoxSpec.cyclicExtend m I.integers b
    let f₀ (ω : CubeVertex k) := BoxSpec.cyclicExtend m (extension k I) (f ω)
    have hi : Set.InjOn (fun n : ℤ => (n : ZMod m)) (extension k I) := extension_injective hI
    have hf₀ (ω : CubeVertex k) (hω : ω ≠ ∅) (x : ZMod m) : ‖f₀ ω x‖ ≤ 1 :=
      cyclicExtend_oneBounded _ _ hi (hf ω hω) x
    have h := norm_triangular_sum hk q hq b₀ f₀ hf₀
    rw [Fintype.card_coe, ZMod.card] at h
    have hrewrite :
        (∑ x : ZMod m, ∑ uv : Draw k I × Draw k I,
          b₀ x * knownProduct f₀ x (fun i => q (uv.1 i) - q (uv.2 i))) =
        ∑ n ∈ I.integers, ∑ uv : Draw k I × Draw k I,
          b n * knownProduct f n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ)) := by
      simp_rw [← Finset.mul_sum]
      rw [sum_cyclicExtend_mul]
      apply Finset.sum_congr rfl
      intro n hn
      congr 1
      apply Finset.sum_congr rfl
      intro uv _
      unfold knownProduct
      apply Finset.prod_congr rfl
      intro ω _
      let d (i : Fin k) := (uv.1 i : ℤ) - (uv.2 i : ℤ)
      have hc : (fun i : Fin k => q (uv.1 i) - q (uv.2 i)) = fun i => (d i : ZMod m) := by
        funext i
        exact (Int.cast_sub _ _).symm
      rw [hc]
      change f₀ ω (Cube.position (n : ZMod m) (fun i => (d i : ZMod m)) ω) =
        f ω (Cube.position n d ω)
      rw [← cast_position]
      exact cyclicExtend_apply hi (position_mem_extension hn uv ω)
    rw [hrewrite] at h
    -- The no-wrap transfer separates the norm of the interval indicator.
    have hnorm : CubeSpec.groupGowers k b₀ ≤ CubeSpec.intervalGowers k I b := by
      rw [noWrap k I b hk hI]
      exact mul_le_of_le_one_left
        (Real.rpow_nonneg (Box.intervalCube_nonneg (j := k) I b (by omega)).2 _)
        (norm_groupGowers_le_one _ (by omega) (cyclicExtend_oneBounded _ _
          (interval_cast_inj I hm) fun _ _ => norm_one.le))
    have hT : (0 : ℝ) < T := by exact_mod_cast ht
    have hden : (0 : ℝ) < (T : ℝ) * ((T : ℝ) ^ k * (T : ℝ) ^ k) := by positivity
    change ‖finiteAverage I.integers (fun n => b n * average k I f n)‖ ≤ _
    have hav :
        finiteAverage I.integers (fun n => b n * average k I f n) =
          (∑ n ∈ I.integers, ∑ uv : Draw k I × Draw k I,
            b n * knownProduct f n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ))) /
          ((T : ℂ) * ((T : ℂ) ^ k * (T : ℂ) ^ k)) := by
      simp only [average, finiteAverage, Finset.expect_eq_sum_div_card, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      change (∑ n ∈ I.integers, b n * ((∑ uv : Draw k I × Draw k I,
        knownProduct f n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ))) /
        ((T ^ k * T ^ k : ℕ) : ℂ))) / (T : ℂ) = _
      push_cast
      simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div, div_div]
      ring
    simp only [hav, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have hscale :
        (T : ℝ) ^ k * ((m : ℝ) ^ (k + 1) * CubeSpec.groupGowers k b₀) /
          ((T : ℝ) * ((T : ℝ) ^ k * (T : ℝ) ^ k)) =
        bound k * CubeSpec.groupGowers k b₀ := by
      change (T : ℝ) ^ k * ((((4 * k + 4) * T : ℕ) : ℝ) ^ (k + 1) *
        CubeSpec.groupGowers k b₀) / _ = _
      push_cast
      rw [mul_pow, pow_succ, bound]
      field_simp
      ring
    exact ((div_le_div_of_nonneg_right h hden.le).trans_eq hscale).trans
      (mul_le_mul_of_nonneg_left hnorm (by unfold bound; positivity))
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    simp only [hI, finiteAverage, Finset.expect_empty, norm_zero, CubeSpec.intervalGowers]
    exact mul_nonneg (by unfold bound; positivity)
      (Real.rpow_nonneg (Box.intervalCube_nonneg (j := k) I b (by omega)).2 _)

theorem realLength : realLengthStatement := by
  intro k I b f hk hL hf
  have h := tensor k I b f hk hf
  let u (n : ℤ) := b n * average k I f n
  have he : I.average u = ((I.integers.card : ℂ) / (I.length : ℂ)) *
      finiteAverage I.integers u := by
    by_cases hI : I.integers = ∅
    · simp [ShortInterval.average, hI]
    · have hcard : (I.integers.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
        (fun h => hI (Finset.card_eq_zero.mp h))
      simp only [ShortInterval.average, Complex.ofReal_one, one_mul, finiteAverage, Finset.expect_eq_sum_div_card]
      field_simp
  change ‖I.average u‖ ≤ _
  rw [he, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have hp : 0 ≤ (I.integers.card : ℝ) / I.length := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hp

theorem approximation : approximationStatement := by
  classical
  intro k I b B M f ζ hk hL hζ hf happrox
  by_cases hI : I.integers.Nonempty
  · have : Nonempty ↥I.integers := by
      obtain ⟨n, hn⟩ := hI
      exact ⟨⟨n, hn⟩⟩
    let A (t : Fin M) (n : ℤ) := average k I (f t) n
    let e (n : ℤ) := B n - ∑ t, A t n
    have eNorm (n : ℤ) (hn : n ∈ I.integers) : ‖e n‖ ≤ ζ := by
      let E (uv : Draw k I × Draw k I) :=
        B n - ∑ t, knownProduct (f t) n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ))
      have he : e n = Finset.expect Finset.univ E := by
        change B n - (∑ t, Finset.expect Finset.univ (fun uv : Draw k I × Draw k I =>
          knownProduct (f t) n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ)))) = _
        dsimp [E]
        rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_sum_comm]
      rw [he]
      calc
        _ ≤ Finset.expect Finset.univ (fun uv => ‖E uv‖) := RCLike.norm_expect_le (K := ℂ)
        _ ≤ Finset.expect Finset.univ (fun _ : Draw k I × Draw k I => ζ) :=
          Finset.expect_le_expect (fun uv _ => happrox n hn uv)
        _ = ζ := Fintype.expect_const ζ
    have herr : ‖I.average (fun n => b n * e n)‖ ≤
        ζ * ((∑ n ∈ I.integers, ‖b n‖) / I.length) := by
      simp only [ShortInterval.average, Complex.ofReal_one, one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hL.le
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn => by
        rw [norm_mul, mul_comm ζ ‖b n‖]
        exact mul_le_mul_of_nonneg_left (eNorm n hn) (norm_nonneg (b n))
    have hdecomp :
        I.average (fun n => b n * B n) =
        I.average (fun n => b n * e n) + ∑ t, I.average (fun n => b n * A t n) := by
      simp only [ShortInterval.average, Complex.ofReal_one, one_mul, ← Finset.sum_div, ← add_div]
      rw [Finset.sum_comm (s := Finset.univ) (t := I.integers), ← Finset.sum_add_distrib]
      apply congrArg (fun z : ℂ => z / (I.length : ℂ))
      apply Finset.sum_congr rfl
      intro n _
      change b n * B n = b n * (B n - ∑ t, A t n) + ∑ t, b n * A t n
      rw [← Finset.mul_sum, ← mul_add, sub_add_cancel]
    rw [hdecomp]
    refine (norm_add_le _ _).trans (add_le_add herr ((norm_sum_le _ _).trans ?_))
    calc
      _ ≤ ∑ _t : Fin M, (I.integers.card : ℝ) / I.length * bound k *
          CubeSpec.intervalGowers k I b := by
        exact Finset.sum_le_sum fun t _ => realLength k I b (f t) hk hL (hf t)
      _ = _ := by simp [nsmul_eq_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    simp [ShortInterval.average, hI]

end
end LocalUniformity.CompletionAverage
