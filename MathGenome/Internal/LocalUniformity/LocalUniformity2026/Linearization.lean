import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Linearization
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGraph
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvAdditiveGraph
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvBohr
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvProgression
import Mathlib.Combinatorics.Pigeonhole
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Pointwise

namespace LocalUniformity.Linearization

noncomputable section
open Finset InvSizeSpec InvProgressionSpec

open private mem_graph graph_card from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvAdditiveGraph

private theorem signed_eq {G : Type} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (k l : ℕ) :
    InvAdditiveGraphSpec.signedSum B k l = k • B - l • B := by
  cases Subsingleton.elim (inferInstance : DecidableEq G) (Classical.decEq G)
  rfl

private theorem circle_int (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨z, by simp⟩

private theorem lift_phase {D M : ℕ} [NeZero M] {ℓ : Fin D → ℤ}
    {u : ZMod M} {x : Coordinates D} (hx : IsLift ℓ u x) (i : Fin D) :
    (x i : UnitAddCircle) = ZMod.toAddCircle ((ℓ i : ZMod M) * u) := by
  obtain ⟨k, z, rfl, hx⟩ := hx
  rw [hx, AddCircle.coe_add, circle_int, zero_add, ← Int.cast_mul, ZMod.toAddCircle_intCast]
  push_cast
  congr 1
  ring

private theorem progression_bohr_subset {M : ℕ} [NeZero M] {D : ℕ}
    {S : Finset (ZMod M)} {ℓ : Fin D → ℤ} {ρ : ℝ}
    (hℓ : ∀ s ∈ S, ∃ i, (ℓ i : ZMod M) = s) (hρ : ρ ≤ 1 / 4) :
    bohrSet M ℓ ρ ⊆ InvBohrSpec.bohr S ρ := by
  rintro u ⟨x, hx, hbound⟩ s hs
  obtain ⟨i, rfl⟩ := hℓ s hs
  rw [← lift_phase hx i, (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr]
  · exact hbound i
  · norm_num
    linarith [hbound i]

private def bin (x : ℝ) : Fin 20 :=
  ⟨⌊20 * Int.fract x⌋₊, (Nat.floor_lt (by positivity)).mpr (by
    norm_num
    linarith [Int.fract_lt_one x])⟩

private theorem bin_mem (x : ℝ) :
    Int.fract x ∈ Set.Ico ((bin x : ℕ) / (20 : ℝ)) (((bin x : ℕ) + 1 : ℝ) / 20) := by
  have hn : 0 ≤ 20 * Int.fract x := by positivity
  have hl := Nat.floor_le hn
  have hu := Nat.lt_floor_add_one (20 * Int.fract x)
  change (↑⌊20 * Int.fract x⌋₊ : ℝ) / 20 ≤ Int.fract x ∧
    Int.fract x < ((↑⌊20 * Int.fract x⌋₊ : ℝ) + 1) / 20
  constructor <;> linarith

private theorem circle_fract (x : ℝ) : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [Int.fract, AddCircle.coe_sub, circle_int, sub_zero]

private theorem small_congruent {x y : ℝ} (h : (x : UnitAddCircle) = (y : UnitAddCircle))
    (hsmall : |x - y| < 1) : x = y := by
  have he : ((x - y : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp he
  have hn' : (n : ℝ) = x - y := by simpa using hn
  have hlt : |(n : ℝ)| < 1 := hn' ▸ hsmall
  rw [abs_lt] at hlt
  have h₁ : -1 < n := by exact_mod_cast hlt.1
  have h₂ : n < 1 := by exact_mod_cast hlt.2
  have hz : n = 0 := by omega
  simp [hz] at hn'
  linarith

private theorem cast_injOn {N : ℕ} (hN : 0 < N) {H : Finset ℕ}
    (hH : H ⊆ initialSegment N) :
    Set.InjOn (fun h : ℕ => (h : ZMod (100 * N))) (H : Set ℕ) := by
  have : NeZero (100 * N) := ⟨by omega⟩
  intro a ha b hb he
  have hlt (v : ℕ) (hv : v ∈ H) : v < 100 * N := by
    have hv' := (Finset.mem_Icc.mp (hH hv)).2
    omega
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] using
    congrArg ZMod.val he

private theorem round_error (x ε : ℝ) (hε : 0 < ε) :
    |x - ε * (round (x / ε) : ℝ)| ≤ ε := by
  have hx : x = ε * (x / ε) := by field_simp
  calc
    |x - ε * (round (x / ε) : ℝ)| = ε * |x / ε - round (x / ε)| := by
      rw [← abs_of_pos hε, ← abs_mul]
      simp only [abs_of_pos hε]
      rw [mul_sub, ← hx]
    _ ≤ ε := by
      calc
        _ ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round _) hε.le
        _ ≤ _ := by linarith

/-- Averaging all pairs of a shift and a progression point gives a translate,
together with one common box of fractional parts. -/
private theorem choose_translate_box {M D : ℕ} [NeZero M]
    {ι : Type} [Fintype ι] (P : ι → ZMod M) (hP : Function.Injective P)
    (H : Finset ℕ) (β : Fin D → ℝ) :
    ∃ (H' : Finset ℕ) (t : ZMod M) (c : Fin D → Fin 20),
      H' ⊆ H ∧ (H.card : ℝ) * Fintype.card ι / ((M : ℝ) * 20 ^ D) ≤ H'.card ∧
      ∀ h ∈ H', ∃ n, (h : ZMod M) - P n = t ∧
        ∀ i, bin (β i * (h : ℝ)) = c i := by
  classical
  let W := H ×ˢ (univ : Finset ι)
  let F (p : ℕ × ι) : ZMod M × (Fin D → Fin 20) :=
    ((p.1 : ZMod M) - P p.2, fun i => bin (β i * (p.1 : ℝ)))
  let L : ℝ := (H.card : ℝ) * Fintype.card ι / ((M : ℝ) * 20 ^ D)
  have havg : (Fintype.card (ZMod M × (Fin D → Fin 20))) • L ≤
      ∑ _p ∈ W, (1 : ℝ) := by
    simp only [nsmul_eq_mul, Fintype.card_prod, ZMod.card, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      sum_const, W, card_product, card_univ]
    dsimp [L]
    have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    field_simp
    rfl
  obtain ⟨v, _, hv⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := F) (s := W) (w := fun _ => (1 : ℝ))
    (fun _ _ => mem_univ _) univ_nonempty (by simpa using havg)
  let V := W.filter fun p => F p = v
  have hv' : L ≤ (V.card : ℝ) := by simpa [V] using hv
  refine ⟨V.image Prod.fst, v.1, v.2, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨⟨a, n⟩, hn, rfl⟩ := mem_image.mp hh
    exact (mem_product.mp (mem_filter.mp hn).1).1
  · apply hv'.trans
    apply Nat.cast_le.mpr
    rw [card_image_of_injOn]
    rintro ⟨a, n⟩ hn ⟨b, m⟩ hm (rfl : a = b)
    have e := congrArg Prod.fst ((mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm)
    change (a : ZMod M) - P n = (a : ZMod M) - P m at e
    exact Prod.ext rfl (hP (sub_right_injective e))
  · intro h hh
    obtain ⟨⟨a, n⟩, hn, rfl⟩ := mem_image.mp hh
    have e := (mem_filter.mp hn).2
    exact ⟨n, congrArg Prod.fst e, fun i => congrFun (congrArg Prod.snd e) i⟩

/-- Short lifts in the same translate have the same coordinate differences
as the real fractional parts once those fractional parts share a bin. -/
private theorem lift_sub_eq_fract_sub {M D : ℕ} [NeZero M] {ℓ : Fin D → ℤ}
    {h k : ℕ} {u v t : ZMod M} {x y : Coordinates D} {ρ : ℝ}
    (hx : IsLift ℓ u x) (hy : IsLift ℓ v y)
    (hu : (h : ZMod M) - u = t) (hv : (k : ZMod M) - v = t)
    (hρ : ρ ≤ 1 / 4) (i : Fin D) (hxi : |x i| ≤ ρ / 2) (hyi : |y i| ≤ ρ / 2)
    (hb : bin (((ℓ i : ℝ) / M) * (h : ℝ)) = bin (((ℓ i : ℝ) / M) * (k : ℝ))) :
    x i - y i = Int.fract (((ℓ i : ℝ) / M) * (h : ℝ)) -
      Int.fract (((ℓ i : ℝ) / M) * (k : ℝ)) := by
  let F := fun a : ℕ => ((ℓ i : ℝ) / M) * (a : ℝ)
  have hphase (a : ℕ) : (F a : UnitAddCircle) =
      ZMod.toAddCircle ((ℓ i : ZMod M) * (a : ZMod M)) := by
    rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.toAddCircle_intCast]
    dsimp [F]
    push_cast
    congr 1
    ring
  change x i - y i = Int.fract (F h) - Int.fract (F k)
  apply small_congruent
  · rw [AddCircle.coe_sub, AddCircle.coe_sub, lift_phase hx i, lift_phase hy i,
      circle_fract, circle_fract, hphase, hphase, ← map_sub, ← map_sub,
      ← mul_sub, ← mul_sub]
    have he : u - v = (h : ZMod M) - (k : ZMod M) := by
      calc
        u - v = ((h : ZMod M) - (k : ZMod M)) -
            (((h : ZMod M) - u) - ((k : ZMod M) - v)) := by abel
        _ = _ := by rw [hu, hv, sub_self, sub_zero]
    rw [he]
  · have hh := bin_mem (F h)
    have hk := bin_mem (F k)
    change bin (F h) = bin (F k) at hb
    rw [hb] at hh
    rw [abs_le] at hxi hyi
    rw [abs_lt]
    exact ⟨by linarith [hh.1, hh.2, hk.1, hk.2, hxi.1, hxi.2, hyi.1, hyi.2],
      by linarith [hh.1, hh.2, hk.1, hk.2, hxi.1, hxi.2, hyi.1, hyi.2]⟩

private theorem absorb_constant (c : ℝ) (k : ℕ) :
    ∃ p : ℕ, ∀ A : ℝ, 2 ≤ A → c * A ^ k ≤ A ^ p := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  refine ⟨j + k, fun A hA => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (hj.le.trans (pow_le_pow_left₀ (by norm_num) hA j)) (by positivity)

private theorem bound_bohr_parameters (C : ℝ) (hC : 0 < C) (K : ℕ) :
    ∃ p q : ℕ, ∀ (A α : ℝ) (D : ℕ), 2 ≤ A → 0 < α → α ≤ 1 →
      1 / α ≤ 100 * Q A K → (D : ℝ) ≤ C * (2 + Real.log (1 / α)) ^ 4 →
      ControlledCount A p D ∧ (1000 * (1 + (D : ℝ)) / Real.sqrt α) ≤ Q A q := by
  obtain ⟨p, hp⟩ := absorb_constant (C * 103 ^ 4) (K * 4)
  obtain ⟨q, hq⟩ := absorb_constant 200001 (K + p)
  refine ⟨p, q, fun A α D hA hα hα₁ hαQ hD => ?_⟩
  have hAK : 1 ≤ A ^ K := one_le_pow₀ (by linarith)
  have hAp : 1 ≤ A ^ p := one_le_pow₀ (by linarith)
  have hlog : Real.log (1 / α) ≤ 100 + A ^ K := by
    calc
      _ ≤ Real.log (100 * Q A K) := Real.log_le_log (by positivity) hαQ
      _ = Real.log 100 + A ^ K := by
        unfold Q power
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
  have hlog₀ : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg ((le_div_iff₀ hα).mpr (by simpa using hα₁))
  have hd : ControlledCount A p D := by
    calc
      (D : ℝ) ≤ C * (2 + Real.log (1 / α)) ^ 4 := hD
      _ ≤ C * (103 * A ^ K) ^ 4 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (by linarith only [hAK, hlog]) 4) hC.le
      _ = (C * 103 ^ 4) * A ^ (K * 4) := by rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ A ^ p := hp A hA
  have hs : α ≤ Real.sqrt α := by
    have hsq := Real.sq_sqrt hα.le
    have hsl := Real.sqrt_le_one.mpr hα₁
    nlinarith [mul_nonneg (Real.sqrt_nonneg α) (sub_nonneg.mpr hsl)]
  have hsum : A ^ K + 200000 * A ^ p ≤ A ^ q := by
    have h₁ : A ^ K ≤ A ^ (K + p) := pow_le_pow_right₀ (by linarith) (by omega)
    have h₂ : A ^ p ≤ A ^ (K + p) := pow_le_pow_right₀ (by linarith) (by omega)
    exact (by linarith : A ^ K + 200000 * A ^ p ≤ 200001 * A ^ (K+p)) |>.trans (hq A hA)
  exact ⟨hd, calc
    1000 * (1 + (D : ℝ)) / Real.sqrt α
        ≤ (1000 * (1 + (D : ℝ))) * (1 / α) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hα hs) (by positivity)
    _ ≤ (1000 * (2 * A ^ p)) * (100 * Q A K) := by
          change (D : ℝ) ≤ A ^ p at hd
          gcongr
          linarith
    _ = (200000 * A ^ p) * Q A K := by ring
    _ ≤ Real.exp (200000 * A ^ p) * Q A K :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (200000 * A ^ p)])
            (Real.exp_nonneg _)
    _ ≤ Q A q := by
          unfold Q power
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith⟩

private theorem bound_total_loss (K P p : ℕ) :
    ∃ L : ℕ, p ≤ L ∧ ∀ (A : ℝ) (D : ℕ), 2 ≤ A → ControlledCount A p D →
      Q A K * Q A P * (20 : ℝ) ^ D ≤ Q A L := by
  obtain ⟨l, hl⟩ := absorb_constant 22 (K + P + p)
  let L := l + p
  refine ⟨L, by dsimp [L]; omega, fun A D hA hd => ?_⟩
  have hA₁ : 1 ≤ A := by linarith
  have h₁ : A ^ K ≤ A ^ (K + P + p) := pow_le_pow_right₀ hA₁ (by omega)
  have h₂ : A ^ P ≤ A ^ (K + P + p) := pow_le_pow_right₀ hA₁ (by omega)
  have h₃ : (D : ℝ) ≤ A ^ (K + P + p) := hd.trans (pow_le_pow_right₀ hA₁ (by omega))
  have hexp : (20 : ℝ) ^ D ≤ Real.exp ((D : ℝ) * 20) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (20 : ℝ)]) _
  have h : A ^ K + A ^ P + (D : ℝ) * 20 ≤ A ^ L := calc
    _ ≤ 22 * A ^ (K + P + p) := by linarith
    _ ≤ A ^ l := hl A hA
    _ ≤ A ^ L := by dsimp [L]; gcongr; omega
  unfold Q power
  calc
    _ ≤ Real.exp (A ^ K) * Real.exp (A ^ P) * Real.exp ((D : ℝ) * 20) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ Real.exp (A ^ L) := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr h

set_option maxHeartbeats 900000 in
private theorem linearize_additive {K p q Pexp L N d : ℕ} {C A : ℝ}
    (hA : 2 ≤ A) (hN₀ : 0 < N) (hpL : p ≤ L)
    (hbohr : ∀ (M : ℕ) [NeZero M] (U : Finset (ZMod M)), U.Nonempty →
      let α := InvPeriodsSpec.density U
      ∃ S : Finset (ZMod M), (1 : ZMod M) ∈ S ∧
        (S.card : ℝ) ≤ C * (2 + Real.log (1 / α)) ^ 4 ∧
        InvBohrSpec.bohr S (InvBohrSpec.radius α S) ⊆ ((U + U - (U + U)) : Finset (ZMod M)))
    (hpq : ∀ (A α : ℝ) (D : ℕ), 2 ≤ A → 0 < α → α ≤ 1 →
      1 / α ≤ 100 * Q A K → (D : ℝ) ≤ C * (2 + Real.log (1 / α)) ^ 4 →
      ControlledCount A p D ∧ (1000 * (1 + (D : ℝ)) / Real.sqrt α) ≤ Q A q)
    (hPexp : ∀ (A : ℝ) (D M : ℕ) (ρ : ℝ) (R : Fin D → ℤ),
      2 ≤ A → 0 < D → 0 < ρ → ρ ≤ 1 / 4 →
      ControlledCount A p D → ρ⁻¹ ≤ Q A q →
      (ρ / (2 * (D : ℝ))) ^ D * (2 : ℝ)⁻¹ ^ (D ^ 2) * M ≤
        (Fintype.card (CoefficientBox R) : ℝ) →
      (M : ℝ) / Q A Pexp ≤ (Fintype.card (CoefficientBox R) : ℝ))
    (hL : ∀ (A : ℝ) (D : ℕ), 2 ≤ A → ControlledCount A p D →
      Q A K * Q A Pexp * (20 : ℝ) ^ D ≤ Q A L)
    (H₀ : Finset ℕ) (G : ℕ → Fin d → ℝ) (F : ZMod (100 * N) → Fin d → ℝ)
    (hH₀domain : H₀ ⊆ initialSegment N) (hH₀card : (N : ℝ) / Q A K ≤ H₀.card)
    (hadd : let U := InvAdditiveGraphSpec.signedSum (InvAdditiveGraphSpec.cyclicBase N H₀) 2 2
      ∀ x y, x ∈ U → y ∈ U → x + y ∈ U → F (x + y) = F x + F y)
    (hdiff : ∀ a ∈ H₀, ∀ b ∈ H₀,
      F ((a : ZMod (100 * N)) - (b : ZMod (100 * N))) = G a - G b) :
    ∃ (H' : Finset ℕ) (m : ℕ) (β : Fin m → ℝ) (b : Fin d → ℝ)
      (a : Fin m → Fin d → ℝ) (l u : Fin m → ℝ),
      H' ⊆ H₀ ∧ (N : ℝ) / Q A L ≤ (H'.card : ℝ) ∧ ControlledCount A L m ∧
      (∀ j, 0 ≤ l j ∧ l j < u j ∧ u j ≤ 1 ∧ u j - l j ≤ 1 / 20) ∧
      ∀ h ∈ H', (∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Ico (l j) (u j)) ∧
        ∀ i, G h i = b i + ∑ j, a j i * Int.fract (β j * (h : ℝ)) := by
  classical
  have hQpos (k : ℕ) : 0 < Q A k := Real.exp_pos _
  let M := 100 * N
  have hM : 0 < M := by dsimp [M]; omega
  have : NeZero M := ⟨hM.ne'⟩
  let A₀ := InvAdditiveGraphSpec.cyclicBase N H₀
  have hA₀card : A₀.card = H₀.card :=
    card_image_of_injOn (cast_injOn hN₀ hH₀domain)
  have hA₀pos : 0 < A₀.card := by
    rw [hA₀card]
    exact_mod_cast ((div_pos (Nat.cast_pos.mpr hN₀) (hQpos K)).trans_le hH₀card)
  let α := InvPeriodsSpec.density A₀
  have hα : 0 < α := div_pos (by exact_mod_cast hA₀pos) (by exact_mod_cast hM)
  have hα₁ : α ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hM)).mpr
    exact_mod_cast (card_le_univ A₀).trans_eq (ZMod.card M)
  have hαQ : 1 / α ≤ 100 * Q A K := by
    apply (div_le_iff₀ hα).mpr
    change (1 : ℝ) ≤ _ * ((A₀.card : ℝ) / M)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by exact_mod_cast hM)).mpr
    have h := (div_le_iff₀ (hQpos K)).mp hH₀card
    rw [hA₀card]
    dsimp [M]
    push_cast
    nlinarith
  obtain ⟨S, hS, hD, hSsub⟩ := @hbohr M _ A₀ (card_pos.mp hA₀pos)
  let D := S.card
  let e : Fin D ≃ S := S.equivFin.symm
  have hDpos : 0 < D := card_pos.mpr ⟨1, hS⟩
  let ℓ (i : Fin D) : ℤ := ((e i).1.val : ℤ)
  have hℓcast (i : Fin D) : (ℓ i : ZMod M) = (e i).1 := by simp [ℓ]
  have hℓ (s : ZMod M) (hs : s ∈ S) : ∃ i, (ℓ i : ZMod M) = s := by
    refine ⟨e.symm ⟨s, hs⟩, ?_⟩
    rw [hℓcast, e.apply_symm_apply]
  obtain ⟨i, hi⟩ := hℓ 1 hS
  have hi₁ : ℓ i = 1 := by
    have hval : (e i).1 = (1 : ZMod M) := (hℓcast i).symm.trans hi
    have hM₁ : 1 < M := by dsimp [M]; omega
    simp only [ℓ, hval, ZMod.val_one'' (by omega : M ≠ 1), Int.natCast_one]
  let ρ := InvBohrSpec.radius α S
  have hρ : 0 < ρ := div_pos (Real.sqrt_pos.2 hα) (by positivity)
  have hρ' : ρ ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hS₀ : (0 : ℝ) ≤ S.card := by positivity
    linarith [Real.sqrt_le_one.mpr hα₁]
  obtain ⟨hDp, hρinv⟩ := hpq A α D hA hα hα₁ hαQ hD
  have hρQ : ρ⁻¹ ≤ Q A q := by simpa [ρ, InvBohrSpec.radius, D, inv_div] using hρinv
  obtain ⟨basis, R, g, _, hRcard, hlift, hinj, hxbound, hPmem, hPdiff, hlinear⟩ :=
    InvProgression.progression D M ℓ ρ hM ⟨i, hi₁⟩ hρ hρ'
  let P (n : CoefficientBox R) : ZMod M := g (∑ j, (n j : ℤ) • basis j)
  have hPlarge := hPexp A D M ρ R hA hDpos hρ hρ' hDp hρQ hRcard
  have hsub : bohrSet M ℓ ρ ⊆
      (InvAdditiveGraphSpec.signedSum A₀ 2 2 : Set (ZMod M)) := by
    intro u hu
    simpa [signed_eq, two_nsmul] using
      hSsub (progression_bohr_subset hℓ hρ' hu)
  obtain ⟨T, hT⟩ := hlinear d F (fun x y hx hy hxy => hadd x y (hsub hx) (hsub hy) (hsub hxy))
  let β (j : Fin D) : ℝ := (ℓ j : ℝ) / M
  obtain ⟨H', t, c, hH', hsize, hbox⟩ := choose_translate_box P hinj H₀ β
  have hdense : (N : ℝ) / Q A L ≤ (H'.card : ℝ) := calc
    _ ≤ (N : ℝ) / (Q A K * Q A Pexp * 20 ^ D) :=
      div_le_div_of_nonneg_left (by positivity) (by unfold Q; positivity) (hL A D hA hDp)
    _ = ((N : ℝ) / Q A K) * ((M : ℝ) / Q A Pexp) / ((M : ℝ) * 20 ^ D) := by
      have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
    _ ≤ _ := by
      gcongr
      exact (div_pos (Nat.cast_pos.mpr hM) (hQpos Pexp)).le
    _ ≤ _ := hsize
  obtain ⟨k, hk⟩ := card_pos.mp (by
    exact_mod_cast ((div_pos (Nat.cast_pos.mpr hN₀) (hQpos L)).trans_le hdense))
  obtain ⟨n₀, hn₀, hc₀⟩ := hbox k hk
  let V (h : ℕ) : Coordinates D := WithLp.toLp 2 (fun j => Int.fract (β j * (h : ℝ)))
  have hV (h : ℕ) (hh : h ∈ H') : G h - G k = T (V h - V k) := by
    obtain ⟨n, hn, hc⟩ := hbox h hh
    have he : P n - P n₀ = (h : ZMod M) - (k : ZMod M) := by
      calc
        P n - P n₀ = ((h : ZMod M) - (k : ZMod M)) -
            (((h : ZMod M) - P n) - ((k : ZMod M) - P n₀)) := by abel
        _ = _ := by rw [hn, hn₀, sub_self, sub_zero]
    have hf := hadd (P n - P n₀) (P n₀) (hsub (hPdiff n n₀)) (hsub (hPmem n₀))
      (by rw [sub_add_cancel]; exact hsub (hPmem n))
    rw [sub_add_cancel, hT n, hT n₀, he, hdiff h (hH' hh) k (hH' hk)] at hf
    have hl (m : CoefficientBox R) : IsLift ℓ (P m) (liftedVector basis m) := by
      simpa only [P, liftedVector, Submodule.coe_sum, Submodule.coe_smul] using
        hlift (∑ i, (m i : ℤ) • basis i)
    have hex : liftedVector basis n - liftedVector basis n₀ = V h - V k := by
      ext j
      exact lift_sub_eq_fract_sub (hl n) (hl n₀)
        hn hn₀ hρ' j (hxbound n j) (hxbound n₀ j) ((hc j).trans (hc₀ j).symm)
    rw [← hex, map_sub, eq_sub_iff_add_eq]
    exact hf.symm
  let Bstd := EuclideanSpace.basisFun (Fin D) ℝ
  let b := G k - T (V k)
  let a (j : Fin D) := T (Bstd j)
  refine ⟨H', D, β, b, a, (fun j => (c j : ℕ) / 20),
    (fun j => ((c j : ℕ) + 1 : ℝ) / 20),
    hH', hdense, hDp.trans (pow_le_pow_right₀ (by linarith) hpL),
    ?_, ?_⟩
  · intro j
    have hc : ((c j : ℕ) : ℝ) < 20 := by exact_mod_cast (c j).isLt
    have hc' : ((c j : ℕ) : ℝ) + 1 ≤ 20 := by exact_mod_cast (show (c j : ℕ) + 1 ≤ 20 by omega)
    constructor <;> try positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h hh
    refine ⟨fun j => ?_, fun i => ?_⟩
    · simpa only [(hbox h hh).choose_spec.2 j] using bin_mem (β j * (h : ℝ))
    · have hrepr : T (V h) i = ∑ j, a j i * Int.fract (β j * (h : ℝ)) := by
        conv_lhs => rw [← Bstd.sum_repr (V h), map_sum]
        simp [Bstd, EuclideanSpace.basisFun_repr, V, a, mul_comm]
      have he := congrFun (hV h hh) i
      rw [map_sub] at he
      change G h i - G k i = T (V h) i - T (V k) i at he
      rw [hrepr] at he
      change G h i = (G k i - T (V k) i) +
        (∑ j, a j i * Int.fract (β j * (h : ℝ)))
      linarith

set_option maxHeartbeats 900000 in
theorem linearization : LinearizationSpec.linearizationStatement := by
  classical
  intro Cdim Cin
  obtain ⟨J, hJ⟩ := InvGraph.extract Cdim Cin 9
  let K := J + 5
  obtain ⟨C, hC, hbohr⟩ := InvBohr.bohrNeighborhood
  obtain ⟨p, q, hpq⟩ := bound_bohr_parameters C hC K
  obtain ⟨Pexp, hPexp⟩ := InvProgression.controlledProgressionCard p q
  obtain ⟨L, hpL, hL⟩ := bound_total_loss K Pexp p
  refine ⟨L, ?_⟩
  intro A N d hA hN hd H f ε hH hε hquad
  have hN₀ := hN.1
  obtain ⟨_, _, B, hB, hBcard, _, hgrowth⟩ := hJ A N d hA hN₀ hd H f ε hH hε hquad
  let z (h : ℕ) (i : Fin d) : ℤ := round (f 0 h i / ε i)
  let G (h : ℕ) := InvAdditiveGraphSpec.roundedValue ε z h
  have hG (a : ℕ) : G a = InvGraphSpec.rounded ε (f 0 a) := by
    funext i
    rfl
  let H₁ := B.image (fun x => x.1.toNat)
  have hH₁ (h : ℕ) : h ∈ H₁ ↔ ((h : ℤ), G h) ∈ B := by
    constructor
    · intro hh
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hh
      obtain ⟨a, _, rfl⟩ := mem_image.mp (hB hx)
      simpa only [Int.toNat_natCast, hG] using hx
    · intro hh
      exact mem_image.mpr ⟨_, hh, by simp⟩
  have hH₁sub : H₁ ⊆ H 0 := by
    intro h hh
    obtain ⟨a, ha, he⟩ := mem_image.mp (hB ((hH₁ h).mp hh))
    have ei : (a : ℤ) = h := congrArg Prod.fst he
    have e : a = h := by exact_mod_cast ei
    simpa [e] using ha
  have hBg : InvAdditiveGraphSpec.graph H₁ G = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨h, hh, rfl⟩ := mem_graph.mp hx
      exact (hH₁ h).mp hh
    · intro hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp (hB hx)
      exact mem_graph.mpr ⟨a, (hH₁ a).mpr (hG a ▸ hx), by rw [hG]⟩
  have hcard₁ : H₁.card = B.card := by
    rw [← hBg, graph_card]
  obtain ⟨H₀, hH₀, hH₀card, _, F, _, hadd, hdiff⟩ :=
    InvAdditiveGraph.extract J A hA N d hN₀ H₁ ε z (hH₁sub.trans (hH 0)) hε
      (by rw [hcard₁]; exact hBcard) (by
        change ((InvAdditiveGraphSpec.signedSum (InvAdditiveGraphSpec.graph H₁ G) 9 8).card : ℝ) ≤ _
        rw [hBg]
        let nativeEq := @instDecidableEqProd ℤ (Fin d → ℝ) Int.instDecidableEq
          (fun a b => @Fintype.decidablePiFintype (Fin d) (fun _ => ℝ)
            (fun _ => Real.decidableEq) _ a b)
        rw [@signed_eq _ _ nativeEq]
        exact hgrowth 9 8 (by omega) (by omega))

  obtain ⟨H', m, β, b, a, l, u, hsub, hsize, hm, hlu, hvalues⟩ :=
    linearize_additive hA hN₀ hpL hbohr hpq hPexp hL H₀ G F
      (hH₀.trans (hH₁sub.trans (hH 0))) hH₀card hadd hdiff
  refine ⟨H', m, β, b, a, (fun h => f 0 h - G h), l, u,
    hsub.trans (hH₀.trans hH₁sub), hsize, hm, hlu, ?_⟩
  intro h hh
  obtain ⟨hβ, hval⟩ := hvalues h hh
  refine ⟨hβ, fun i => ⟨?_, round_error (f 0 h i) (ε i) (hε i)⟩⟩
  change f 0 h i = _ + (f 0 h i - G h i)
  rw [← hval i]
  ring

end
end LocalUniformity.Linearization
