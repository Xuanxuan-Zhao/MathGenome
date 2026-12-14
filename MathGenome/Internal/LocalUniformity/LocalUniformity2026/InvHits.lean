import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvHits
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvHits

open scoped BigOperators
open ScalarLeadingSpec InvHitsSpec

private def Near (x ε : ℝ) : Prop := ∃ z : ℤ, |x - z| ≤ ε

private theorem near_iff {x ε : ℝ} : Near x ε ↔ integerDistance x ≤ ε := by
  constructor
  · rintro ⟨z, hz⟩
    exact (round_le x z).trans hz
  · exact fun h => ⟨round x, h⟩

private theorem Near.sub {x y ε η : ℝ} (hx : Near x ε) (hy : Near y η) :
    Near (x - y) (ε + η) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a - b, ?_⟩
  push_cast
  rw [show x - y - (a - b) = (x - a) - (y - b) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

private theorem Near.int_mul {x ε : ℝ} (hx : Near x ε) (m : ℤ) :
    Near ((m : ℝ) * x) (|(m : ℝ)| * ε) := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨m * a, ?_⟩
  push_cast
  rw [← mul_sub, abs_mul]
  gcongr

private theorem Near.mono {x ε η : ℝ} (hx : Near x ε) (h : ε ≤ η) : Near x η :=
  let ⟨z, hz⟩ := hx
  ⟨z, hz.trans h⟩

/-- The short-arc estimate on a signed interval, with the same scale in the error term. -/
private theorem linearApproximation (N : ℕ) (B ε α b : ℝ) (S : Finset ℤ)
    (hB : 2 ≤ B) (hN : 144 * B ^ 2 ≤ (N : ℝ))
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / (48 * B))
    (hS : ∀ n ∈ S, -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ))
    (hdense : (N : ℝ) / B ≤ (S.card : ℝ))
    (hnear : ∀ n ∈ S, Near ((n : ℝ) * α + b) ε) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 6 * B ∧
      Near ((q : ℝ) * α) (144 * B ^ 2 * ε / (N : ℝ)) := by
  classical
  let M := 2 * N + 1
  let ρ := 1 / (3 * B)
  let T := S.image (fun n => (n + (N : ℤ) + 1).toNat)
  have hBpos : 0 < B := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hMr : (M : ℝ) = 2 * (N : ℝ) + 1 := by simp [M]
  have hNp : 0 < (N : ℝ) := by
    have : 0 < 144 * B ^ 2 := by positivity
    linarith
  have hN1 : 1 ≤ (N : ℝ) := by nlinarith
  have hlen : 2 * ε ≤ ρ / 8 := by
    convert mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 2) using 1
    dsimp [ρ]
    field_simp
    norm_num
  have hlong : 16 / ρ ^ 2 ≤ (M : ℝ) := by
    rw [show 16 / ρ ^ 2 = 144 * B ^ 2 by dsimp [ρ]; field_simp; norm_num, hMr]
    linarith
  have hcast (n : ℤ) (hn : n ∈ S) :
      (((n + (N : ℤ) + 1).toNat : ℕ) : ℤ) = n + (N : ℤ) + 1 := by
    exact Int.toNat_of_nonneg (by have := (hS n hn).1; omega)
  have hcard : T.card = S.card := by
    apply Finset.card_image_iff.mpr
    intro a ha c hc he
    have he' := congrArg (fun k : ℕ => (k : ℤ)) he
    dsimp at he'
    rw [hcast a ha, hcast c hc] at he'
    omega
  have hsub : T ⊆ initialSegment M := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    change _ ∈ Finset.Icc 1 M
    rw [Finset.mem_Icc]
    have := hS n hn
    dsimp [M]
    omega
  have hd : ρ * (M : ℝ) ≤ (T.card : ℝ) := by
    rw [hcard]
    apply le_trans _ hdense
    rw [hMr]
    dsimp [ρ]
    calc
      1 / (3 * B) * (2 * (N : ℝ) + 1) ≤ 1 / (3 * B) * (3 * (N : ℝ)) := by
        gcongr
        linarith
      _ = (N : ℝ) / B := by field_simp
  have harc : ∀ t ∈ T, HitsArc ((t : ℝ) * α) (((N : ℝ) + 1) * α - b - ε) (2 * ε) := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z, hz⟩ := hnear n hn
    have hen := congrArg (fun k : ℤ => (k : ℝ)) (hcast n hn)
    push_cast at hen
    rw [hen]
    refine ⟨z, ?_, ?_⟩ <;> rw [abs_le] at hz <;> linarith [hz.1, hz.2]
  obtain ⟨q, hq, hqb, hqa⟩ :=
    ScalarLeading.shortArcRecurrence M α _ _ ρ T hρ (by positivity) hlen hlong hsub hd harc
  refine ⟨q, hq, ?_, near_iff.mpr (hqa.trans ?_)⟩
  · convert hqb using 1
    dsimp [ρ]
    field_simp
    norm_num
  · rw [show 8 * (2 * ε) / (ρ ^ 2 * (M : ℝ)) =
        144 * B ^ 2 * ε / (M : ℝ) by dsimp [ρ]; field_simp; ring]
    apply div_le_div_of_nonneg_left (by positivity) hNp
    linarith


/-- Counting fibers with a uniform upper bound. -/
private theorem richFibers {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (t : Finset Y) (f : X → Y) (threshold cap : ℝ)
    (hthreshold : 0 ≤ threshold) (ht : ∀ x ∈ s, f x ∈ t)
    (hcap : ∀ y ∈ t, ((s.filter (fun x => f x = y)).card : ℝ) ≤ cap) :
    let good := t.filter (fun y => threshold ≤ ((s.filter (fun x => f x = y)).card : ℝ))
    (s.card : ℝ) ≤ good.card * cap + t.card * threshold := by
  classical
  dsimp only
  have hc := Finset.card_eq_sum_card_fiberwise ht
  have hc' :
      (s.card : ℝ) = ∑ y ∈ t, ((s.filter (fun x => f x = y)).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  calc
    _ ≤ ∑ y ∈ t, if threshold ≤ ((s.filter (fun x => f x = y)).card : ℝ)
        then cap else threshold := by
      apply Finset.sum_le_sum
      intro y hy
      split_ifs with h
      · exact hcap y hy
      · exact le_of_not_ge h
    _ = ∑ y ∈ t, (if threshold ≤ ((s.filter (fun x => f x = y)).card : ℝ)
        then cap else 0) +
        ∑ y ∈ t, (if threshold ≤ ((s.filter (fun x => f x = y)).card : ℝ)
        then 0 else threshold) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      split_ifs <;> simp
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro y hy
      split_ifs
      · exact hthreshold
      · exact le_rfl

private theorem exists_fiber_of_le_card {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (t : Finset Y) (f : X → Y) (threshold : ℝ)
    (ht : ∀ x ∈ s, f x ∈ t) (hne : s.Nonempty)
    (h : (t.card : ℝ) * threshold ≤ s.card) :
    ∃ y ∈ t, threshold ≤ ((s.filter (fun x => f x = y)).card : ℝ) := by
  classical
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, ht x hx⟩
  by_contra! hf
  have hc : (s.card : ℝ) = ∑ y ∈ t, ((s.filter (fun x => f x = y)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise ht
  have hlt := Finset.sum_lt_sum_of_nonempty htn (fun y hy => hf y hy)
  rw [Finset.sum_const, nsmul_eq_mul, ← hc] at hlt
  linarith

private theorem pigeonholeDenominator {X : Type*} (S : Finset X) (U ε : ℝ) (g : X → ℝ)
    (hS : S.Nonempty) (hU : 0 < U)
    (hg : ∀ x ∈ S, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ U ∧ Near ((q : ℝ) * g x) ε) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ U ∧ ∃ T ⊆ S,
      (S.card : ℝ) / U ≤ (T.card : ℝ) ∧ ∀ x ∈ T, Near ((q : ℝ) * g x) ε := by
  classical
  choose q hqpos hqbound hqnear using hg
  let f : X → ℕ := fun x => if h : x ∈ S then q x h else 0
  let t := Finset.Icc 1 ⌊U⌋₊
  have hmaps : ∀ x ∈ S, f x ∈ t := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨by simpa [f, hx] using (Nat.succ_le_of_lt (hqpos x hx)),
      by simpa [f, hx] using (Nat.le_floor (hqbound x hx))⟩
  have ht : (t.card : ℝ) ≤ U := by
    dsimp [t]
    simpa using (Nat.floor_le hU.le)
  have hh : (t.card : ℝ) * ((S.card : ℝ) / U) ≤ S.card := by
    calc
      _ ≤ U * ((S.card : ℝ) / U) := by gcongr
      _ = _ := by field_simp
  obtain ⟨k, hk, hcard⟩ := exists_fiber_of_le_card S t f _ hmaps hS hh
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  refine ⟨k, hk1, (Nat.cast_le.mpr hk2).trans (Nat.floor_le hU.le),
    S.filter (fun x => f x = k), Finset.filter_subset _ _, hcard, ?_⟩
  intro x hx
  obtain ⟨hx, hfx⟩ := Finset.mem_filter.mp hx
  simp only [f, dite_eq_left hx] at hfx
  rw [← hfx]
  exact hqnear x hx


private theorem denseDifferences (N : ℕ) (B : ℝ) (S : Finset ℤ)
    (hB : 2 ≤ B) (hN : 0 < N)
    (hS : ∀ n ∈ S, -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ))
    (hdense : (N : ℝ) / B ≤ (S.card : ℝ)) :
    ∃ H : Finset ℤ, (N : ℝ) / (4 * B) ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, (-(N : ℤ) ≤ h ∧ h ≤ (N : ℤ)) ∧
        ∃ T ⊆ S, (N : ℝ) / (32 * B ^ 2) ≤ (T.card : ℝ) ∧
          ∀ n ∈ T, n + h ∈ S := by
  classical
  let S₁ := S.filter (fun n => n ≤ 0)
  let S₂ := S.filter (fun n => ¬ n ≤ 0)
  let T := if S₁.card ≤ S₂.card then S₂ else S₁
  have ht : T ⊆ S := by
    dsimp [T]
    split_ifs <;> apply Finset.filter_subset
  have hhalf : (S.card : ℝ) ≤ 2 * (T.card : ℝ) := by
    have hsum : (S₁.card : ℝ) + (S₂.card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun n => n ≤ 0)
    dsimp [T]
    split_ifs with h
    · have hr : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := by exact_mod_cast h
      linarith
    · have hr : (S₂.card : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast (le_of_not_ge h)
      linarith
  have hTp (a b : ℤ) (ha : a ∈ T) (hb : b ∈ T) :
      -(N : ℤ) ≤ b - a ∧ b - a ≤ (N : ℤ) := by
    have ha₀ := hS a (ht ha)
    have hb₀ := hS b (ht hb)
    dsimp [T] at ha hb
    split_ifs at ha hb
    · have ha₁ := (Finset.mem_filter.mp ha).2
      have hb₁ := (Finset.mem_filter.mp hb).2
      omega
    · have ha₁ := (Finset.mem_filter.mp ha).2
      have hb₁ := (Finset.mem_filter.mp hb).2
      omega
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let pairs := T ×ˢ T
  let f : ℤ × ℤ → ℤ := fun p => p.2 - p.1
  let fiber := fun h => pairs.filter (fun p => f p = h)
  have hmaps : ∀ x ∈ pairs, f x ∈ I := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hx
    exact Finset.mem_Icc.mpr (hTp x.1 x.2 h₁ h₂)
  have hinj (h : ℤ) : Set.InjOn Prod.fst (fiber h : Set (ℤ × ℤ)) := by
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hb heq
    have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    dsimp [f] at h₁ h₂ heq
    congr
    omega
  have hfsub (h : ℤ) : (fiber h).image Prod.fst ⊆ T := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hfc (h : ℤ) : ((fiber h).image Prod.fst).card = (fiber h).card :=
    Finset.card_image_iff.mpr (hinj h)
  have hcap (h : ℤ) (_hh : h ∈ I) : ((fiber h).card : ℝ) ≤ T.card := by
    exact_mod_cast (hfc h ▸ Finset.card_le_card (hfsub h))
  have hBp : 0 < B := by linarith
  have hNp : 0 < (N : ℝ) := by positivity
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let ε := (N : ℝ) / (32 * B ^ 2)
  let H := I.filter (fun h => ε ≤ ((fiber h).card : ℝ))
  have hcount := richFibers pairs I f ε (T.card : ℝ) (by positivity) hmaps hcap
  change (pairs.card : ℝ) ≤ (H.card : ℝ) * T.card + (I.card : ℝ) * ε at hcount
  have hpairs : (pairs.card : ℝ) = (T.card : ℝ) ^ 2 := by simp [pairs, pow_two]
  rw [hpairs] at hcount
  have hI : (I.card : ℝ) ≤ 3 * (N : ℝ) := by
    have he : I.card = 2 * N + 1 := by
      dsimp [I]
      rw [Int.card_Icc]
      omega
    rw [he]
    push_cast
    linarith
  have hTlow : (N : ℝ) / (2 * B) ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hd := (div_le_iff₀ hBp).mp hdense
    nlinarith [mul_le_mul_of_nonneg_right hhalf hBp.le]
  have hterr : (I.card : ℝ) * ε ≤ (T.card : ℝ) ^ 2 / 2 := by
    calc
      _ ≤ (3 * (N : ℝ)) * ε := by gcongr
      _ ≤ ((N : ℝ) / (2 * B)) ^ 2 / 2 := by
        dsimp [ε]
        field_simp
        nlinarith
      _ ≤ _ := by gcongr
  have hTp' : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hTlow
  have hHlow : (T.card : ℝ) / 2 ≤ (H.card : ℝ) := by
    rw [← mul_le_mul_iff_left₀ hTp']
    nlinarith
  refine ⟨H, ?_, ?_⟩
  · calc
      (N : ℝ) / (4 * B) = ((N : ℝ) / (2 * B)) / 2 := by ring
      _ ≤ (T.card : ℝ) / 2 := by gcongr
      _ ≤ _ := hHlow
  · intro h hh
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hh
    refine ⟨Finset.mem_Icc.mp hi, (fiber h).image Prod.fst, (hfsub h).trans ht, ?_, ?_⟩
    · simpa only [hfc] using hf
    · intro n hn
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      change b - a = h at he
      change a + h ∈ S
      rw [show a + h = b by omega]
      exact ht (Finset.mem_product.mp hp).2


private theorem powerBound {B : ℝ} (hB : 2 ≤ B) {a b : ℕ} (h : a ≤ b) :
    B ^ a ≤ B ^ b := pow_le_pow_right₀ (by linarith) h

private theorem twoBound {B : ℝ} (hB : 2 ≤ B) (a : ℕ) :
    (2 : ℝ) ^ a ≤ B ^ a := pow_le_pow_left₀ (by norm_num) hB a

private theorem natPowerBound {B : ℝ} (hB : 2 ≤ B) (d : ℕ) :
    (d : ℝ) ≤ B ^ d := by
  have h : d ≤ 2 ^ d := Nat.le_of_lt (Nat.lt_two_pow_self (n := d))
  exact (by exact_mod_cast h : (d : ℝ) ≤ (2 : ℝ) ^ d).trans (twoBound hB d)

private theorem powerTwoLe {B : ℝ} (hB : 2 ≤ B) {E : ℕ} (hE : 0 < E) :
    2 ≤ B ^ E := by
  exact hB.trans (by simpa using powerBound hB (Nat.succ_le_of_lt hE))

private theorem linearControlled (N : ℕ) (B α : ℝ) (E j : ℕ) (S : Finset ℤ)
    (hB : 2 ≤ B) (hE : 0 < E) (hj : 0 < j)
    (hN : B ^ (2 * E + 8) ≤ (N : ℝ))
    (hS : ∀ n ∈ S, -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ))
    (hd : (N : ℝ) / B ^ E ≤ (S.card : ℝ))
    (hs : ∀ n ∈ S, Near ((n : ℝ) * α) (B ^ E / (N : ℝ) ^ j)) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ (E + 3) ∧
      Near ((q : ℝ) * α) (B ^ (3 * E + 8) / (N : ℝ) ^ (j + 1)) := by
  let D := B ^ E
  have hD := powerTwoLe hB hE
  have h144 : (144 : ℝ) ≤ B ^ 8 := (by norm_num : (144 : ℝ) ≤ 2 ^ 8).trans (twoBound hB 8)
  have h6 : (6 : ℝ) ≤ B ^ 3 := (by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans (twoBound hB 3)
  have hDN : 144 * D ^ 2 ≤ (N : ℝ) := by
    apply le_trans _ hN
    dsimp [D]
    rw [← pow_mul, pow_add, Nat.mul_comm 2 E]
    exact (mul_le_mul_of_nonneg_right h144 (by positivity)).trans_eq (mul_comm _ _)
  have hNp : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hN1 : 1 ≤ (N : ℝ) := (powerBound hB (Nat.zero_le _)).trans hN
  have hsmall : D / (N : ℝ) ^ j ≤ 1 / (48 * D) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hp : (N : ℝ) ≤ (N : ℝ) ^ j := by
      simpa using pow_le_pow_right₀ hN1 (Nat.succ_le_of_lt hj)
    calc
      _ ≤ 144 * D ^ 2 := by nlinarith
      _ ≤ _ := by simpa using hDN.trans hp
  obtain ⟨q, hq, hqb, hqa⟩ :=
    linearApproximation N D (D / (N : ℝ) ^ j) α 0 S hD hDN (by positivity) hsmall hS hd
      (fun n hn => by simpa using hs n hn)
  refine ⟨q, hq, hqb.trans ?_, hqa.mono ?_⟩
  · rw [pow_add]
    exact (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq (mul_comm _ _)
  · have he : 144 * D ^ 2 * (D / (N : ℝ) ^ j) / (N : ℝ) =
        144 * D ^ 3 / (N : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      ring
    rw [he, show 3 * E + 8 = E * 3 + 8 by omega, pow_add B, pow_mul B]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h144 (by positivity)).trans_eq (mul_comm _ _)) (by positivity)

open private LocalUniformity.ScalarLeading.polynomial_difference from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading

open Polynomial in
private theorem removeLeading (P : Polynomial ℝ) (d : ℕ) (hP : P.natDegree ≤ d + 1)
    (q : ℕ) :
    let R := C (q : ℝ) * P - monomial (d + 1) ((q : ℝ) * P.coeff (d + 1))
    R.natDegree ≤ d ∧ ∀ k ≤ d, R.coeff k = (q : ℝ) * P.coeff k := by
  dsimp only
  simp only [natDegree_le_iff_coeff_eq_zero, coeff_sub, coeff_C_mul, coeff_monomial]
  constructor
  · intro k hk
    by_cases he : d + 1 = k
    · simp [he]
    · simp [he, coeff_eq_zero_of_natDegree_lt (show P.natDegree < k by omega)]
  · intro k hk
    simp [show d + 1 ≠ k by omega]

private theorem cancelTopAt (N : ℕ) (j d q : ℕ) (B U : ℝ) (P : Polynomial ℝ) (n : ℤ)
    (hN : 0 < N) (hn : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)) (hU : 0 ≤ U)
    (hp : Near (P.eval (n : ℝ)) (B / (N : ℝ) ^ j))
    (hq : Near ((q : ℝ) * P.coeff d) (U / (N : ℝ) ^ (j + d))) :
    Near ((Polynomial.C (q : ℝ) * P -
      Polynomial.monomial d ((q : ℝ) * P.coeff d)).eval (n : ℝ))
      (((q : ℝ) * B + U) / (N : ℝ) ^ j) := by
  have h₁ := hp.int_mul (q : ℤ)
  have h₂ := hq.int_mul (n ^ d)
  push_cast at h₁ h₂
  rw [abs_of_nonneg (Nat.cast_nonneg q)] at h₁
  rw [abs_pow] at h₂
  have hh : |(n : ℝ)| ≤ (N : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
  have h₂' := h₂.mono (show |(n : ℝ)| ^ d * (U / (N : ℝ) ^ (j + d)) ≤
      U / (N : ℝ) ^ j from calc
    _ ≤ (N : ℝ) ^ d * (U / (N : ℝ) ^ (j + d)) := by gcongr
    _ = _ := by rw [pow_add]; field_simp)
  have hr := h₁.sub h₂'
  rw [← mul_div_assoc, ← add_div] at hr
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_monomial, mul_comm] using hr


open Polynomial in
private theorem recurrenceUnivariate (d : ℕ) :
    ∃ C L : ℕ, ∀ (B : ℝ) (N j : ℕ) (P : Polynomial ℝ) (S : Finset ℤ),
      2 ≤ B → 0 < N → B ^ L ≤ (N : ℝ) → 0 < j → P.natDegree ≤ d →
      (∀ n ∈ S, -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)) →
      (N : ℝ) / B ≤ (S.card : ℝ) →
      (∀ n ∈ S, Near (P.eval (n : ℝ)) (B / (N : ℝ) ^ j)) →
      ∀ k ≤ d, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ C ∧
        Near ((q : ℝ) * P.coeff k) (B ^ C / (N : ℝ) ^ (j + k)) := by
  induction d with
  | zero =>
    refine ⟨1, 0, ?_⟩
    intro B N j P S hB hN _ hj hP hS hd hs k hk
    have hcard : 0 < (S.card : ℝ) :=
      lt_of_lt_of_le (by
        have : 0 < B := by linarith
        positivity) hd
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
    have heval : P.eval (n : ℝ) = P.coeff 0 := by
      rw [eval_eq_sum_range' (n := 1) (by omega)]
      simp
    have hk0 : k = 0 := by omega
    refine ⟨1, by decide, ?_, ?_⟩
    · simp only [Nat.cast_one, pow_one]
      linarith
    · simpa [heval, hk0] using hs n hn
  | succ d ih =>
    obtain ⟨C, L, ih⟩ := ih
    let F := 8 * C + 3
    let D := 3 * F + 8
    let K := F + 3 + 8 * C + (d + 1)
    let G := max (K + 1) D + 1
    let Lout := max (8 * L) (max (2 * F + 8) (G * L))
    let Cout := G * C + K + G
    refine ⟨Cout, Lout, ?_⟩
    intro B N j P S hB hN hlen hj hP hS hd hs k hk
    have hBp : 0 < B := by linarith
    have hNp : 0 < (N : ℝ) := by positivity
    have hpow {a b : ℕ} (h : a ≤ b) := powerBound hB h
    have hlen₁ : (B ^ 8) ^ L ≤ (N : ℝ) := by
      rw [← pow_mul]; exact (hpow (by dsimp [Lout]; omega)).trans hlen
    have hlen₂ : B ^ (2 * F + 8) ≤ (N : ℝ) :=
      (hpow (by dsimp [Lout]; omega)).trans hlen
    have hlen₃ : (B ^ G) ^ L ≤ (N : ℝ) := by
      rw [← pow_mul]; exact (hpow (by dsimp [Lout]; omega)).trans hlen
    have hb8 : 2 ≤ B ^ 8 := powerTwoLe hB (by decide)
    have hb₃ : 4 * B ≤ B ^ 3 := by
      change 4 * B ≤ B ^ (2 + 1)
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (twoBound hB 2)) hBp.le
    have hdf : 32 * B ^ 2 ≤ B ^ 8 := by
      change 32 * B ^ 2 ≤ B ^ (6 + 2)
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right
        ((by norm_num : (32 : ℝ) ≤ 2 ^ 6).trans (twoBound hB 6)) (by positivity)
    obtain ⟨H, hHd, hH⟩ := denseDifferences N B S hB hN hS hd
    have hneH : H.Nonempty := Finset.card_pos.mp (by
      have hh : 0 < (H.card : ℝ) := lt_of_lt_of_le (by positivity) hHd
      exact_mod_cast hh)
    have hshift (h : ℤ) (hh : h ∈ H) :
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ (8 * C) ∧
          Near ((q : ℝ) * ((h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.coeff (d + 1)))
            (B ^ (8 * C) / (N : ℝ) ^ (j + d)) := by
      obtain ⟨_, T, hTS, hTd, hT⟩ := hH h hh
      have hTd' : (N : ℝ) / B ^ 8 ≤ (T.card : ℝ) :=
        (div_le_div_of_nonneg_left hNp.le (by positivity) hdf).trans hTd
      have hdiff := LocalUniformity.ScalarLeading.polynomial_difference P d hP (h : ℝ)
      have hnear (n : ℤ) (hn : n ∈ T) :
          Near ((taylor (h : ℝ) P - P).eval (n : ℝ)) (B ^ 8 / (N : ℝ) ^ j) := by
        rw [eval_sub, taylor_eval]
        have he := (hs (n + h) (hT n hn)).sub (hs n (hTS hn))
        push_cast at he
        refine he.mono ?_
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hb : B ≤ B ^ 7 := by simpa using hpow (show 1 ≤ 7 by decide)
        change B + B ≤ B ^ (7 + 1)
        rw [pow_succ]
        nlinarith
      obtain ⟨q, hq, hqb, hqa⟩ := ih (B ^ 8) N j _ T hb8 hN hlen₁ hj hdiff.1
        (fun n hn => hS n (hTS hn)) hTd' hnear d le_rfl
      rw [← pow_mul] at hqb hqa
      rw [hdiff.2] at hqa
      refine ⟨q, hq, hqb, ?_⟩
      rw [show (q : ℝ) * ((h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.coeff (d + 1)) =
        (q : ℝ) * (((d + 1 : ℕ) : ℝ) * (h : ℝ) * P.coeff (d + 1)) by ring]
      exact hqa
    obtain ⟨u, hu, hub, T, hTH, hTd, hT⟩ :=
      pigeonholeDenominator H (B ^ (8 * C)) _ _ hneH (by positivity) hshift
    have hTd' : (N : ℝ) / B ^ F ≤ (T.card : ℝ) := by
      calc
        _ = ((N : ℝ) / B ^ 3) / B ^ (8 * C) := by
          rw [div_div, ← pow_add, show F = 3 + 8 * C by dsimp [F]; omega]
        _ ≤ (H.card : ℝ) / B ^ (8 * C) :=
          div_le_div_of_nonneg_right
            ((div_le_div_of_nonneg_left hNp.le (by positivity) hb₃).trans hHd) (by positivity)
        _ ≤ _ := hTd
    let α : ℝ := (u : ℝ) * ((d + 1 : ℕ) : ℝ) * P.coeff (d + 1)
    have hlin (n : ℤ) (hn : n ∈ T) :
        Near ((n : ℝ) * α) (B ^ F / (N : ℝ) ^ (j + d)) := by
      have hh := (hT n hn).mono (div_le_div_of_nonneg_right
        (hpow (show 8 * C ≤ F by dsimp [F]; omega)) (by positivity : 0 ≤ (N : ℝ) ^ (j + d)))
      rw [show (n : ℝ) * α = (u : ℝ) * ((n : ℝ) * ((d + 1 : ℕ) : ℝ) *
        P.coeff (d + 1)) by dsimp [α]; ring]
      exact hh
    obtain ⟨v, hv, hvb, hva⟩ := linearControlled N B α F (j + d) T hB
      (by dsimp [F]; omega) (by omega) hlen₂ (fun n hn => (hH n (hTH hn)).1) hTd' hlin
    let q := v * u * (d + 1)
    have hq : 0 < q := by dsimp [q]; positivity
    have hqb : (q : ℝ) ≤ B ^ K := by
      dsimp [q, K]
      rw [Nat.cast_mul, Nat.cast_mul, pow_add, pow_add]
      exact mul_le_mul (mul_le_mul hvb hub (by positivity) (by positivity))
        (natPowerBound hB (d + 1)) (by positivity) (by positivity)
    have hqa : Near ((q : ℝ) * P.coeff (d + 1)) (B ^ D / (N : ℝ) ^ (j + (d + 1))) := by
      rw [show (q : ℝ) * P.coeff (d + 1) = (v : ℝ) * α by dsimp [q, α]; push_cast; ring,
        ← Nat.add_assoc]
      exact hva
    by_cases he : k = d + 1
    · subst k
      refine ⟨q, hq, hqb.trans (hpow (by dsimp [Cout]; omega)), hqa.mono ?_⟩
      exact div_le_div_of_nonneg_right (hpow (by dsimp [Cout, G]; omega)) (by positivity)
    · have hkd : k ≤ d := by omega
      let R := Polynomial.C (q : ℝ) * P - monomial (d + 1) ((q : ℝ) * P.coeff (d + 1))
      have hR := removeLeading P d hP q
      have hGb : B ≤ B ^ G := by
        simpa using hpow (show 1 ≤ G by dsimp [G]; omega)
      have hreduce (n : ℤ) (hn : n ∈ S) :
          Near (R.eval (n : ℝ)) (B ^ G / (N : ℝ) ^ j) := by
        apply (cancelTopAt N j (d + 1) q B (B ^ D) P n hN (hS n hn) (by positivity)
          (hs n hn) hqa).mono
        apply div_le_div_of_nonneg_right _ (by positivity)
        let J := max (K + 1) D
        have h₁ : (q : ℝ) * B ≤ B ^ J := by
          apply le_trans (mul_le_mul_of_nonneg_right hqb hBp.le)
          rw [← pow_succ]
          exact hpow (Nat.le_max_left _ _)
        have h₂ : B ^ D ≤ B ^ J := hpow (Nat.le_max_right _ _)
        rw [show G = J + 1 from rfl, pow_succ]
        calc
          _ ≤ B ^ J + B ^ J := add_le_add h₁ h₂
          _ = B ^ J * 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
      obtain ⟨w, hw, hwb, hwa⟩ := ih (B ^ G) N j R S (hB.trans hGb) hN hlen₃ hj hR.1 hS
        ((div_le_div_of_nonneg_left hNp.le hBp hGb).trans hd) hreduce k hkd
      rw [← pow_mul] at hwb hwa
      have hqR := hR.2 k hkd
      change R.coeff k = _ at hqR
      rw [hqR] at hwa
      refine ⟨w * q, by positivity, ?_, ?_⟩
      · rw [Nat.cast_mul]
        apply (mul_le_mul hwb hqb (by positivity) (by positivity)).trans
        rw [← pow_add]
        exact hpow (by dsimp [Cout]; omega)
      · rw [Nat.cast_mul, mul_assoc]
        exact hwa.mono (div_le_div_of_nonneg_right (hpow (by dsimp [Cout]; omega)) (by positivity))


private theorem denseCoordinateFibers (r N : ℕ) (B : ℝ) (S : Finset (Fin (r + 1) → ℤ))
    (hB : 2 ≤ B) (hN : 0 < N) (hS : ∀ n ∈ S, InBox N n)
    (hd : (N : ℝ) ^ (r + 1) / B ≤ (S.card : ℝ)) :
    ∃ H : Finset (Fin r → ℤ), (N : ℝ) ^ r / B ^ 4 ≤ (H.card : ℝ) ∧
      ∀ y ∈ H, InBox N y ∧ ∃ T : Finset ℤ,
        (N : ℝ) / B ^ (2 * r + 2) ≤ (T.card : ℝ) ∧
        (∀ n ∈ T, -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)) ∧
        ∀ n ∈ T, Fin.cons n y ∈ S := by
  classical
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let X := Fintype.piFinset (fun _ : Fin r => I)
  let tail : (Fin (r + 1) → ℤ) → (Fin r → ℤ) := Fin.tail
  let fiber := fun y => S.filter (fun n => tail n = y)
  have hmaps : ∀ x ∈ S, tail x ∈ X := by
    intro x hx
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hS x hx i.succ))
  have himg (y : Fin r → ℤ) : ((fiber y).image (fun x => x 0)).card = (fiber y).card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    have ha' : Fin.tail a = y := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' : Fin.tail b = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    change a 0 = b 0 at hab
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, ha', hb', hab]
  have hsubset (y : Fin r → ℤ) : (fiber y).image (fun x => x 0) ⊆ I := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr (hS a (Finset.mem_filter.mp ha).1 0)
  have hNp : 0 < (N : ℝ) := by positivity
  have hBp : 0 < B := by linarith
  have hI : (I.card : ℝ) ≤ 3 * (N : ℝ) := by
    have he : I.card = 2 * N + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [he]
    push_cast
    linarith
  have hcap (y : Fin r → ℤ) (_ : y ∈ X) : ((fiber y).card : ℝ) ≤ 3 * (N : ℝ) := by
    apply le_trans _ hI
    exact_mod_cast (himg y ▸ Finset.card_le_card (hsubset y))
  let θ := (N : ℝ) / B ^ (2 * r + 2)
  let H := X.filter (fun y => θ ≤ ((fiber y).card : ℝ))
  have hcount := richFibers S X tail θ (3 * (N : ℝ)) (by positivity) hmaps hcap
  change (S.card : ℝ) ≤ (H.card : ℝ) * (3 * (N : ℝ)) + (X.card : ℝ) * θ at hcount
  have hX : (X.card : ℝ) ≤ (3 * (N : ℝ)) ^ r := by
    simp only [X, Fintype.card_piFinset_const, Nat.cast_pow]
    gcongr
  have hthin : (X.card : ℝ) * θ ≤ (N : ℝ) ^ (r + 1) / (2 * B) := by
    have hb2 : (3 : ℝ) ≤ B ^ 2 :=
      (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans (twoBound hB 2)
    have hc : (3 : ℝ) ^ r ≤ B ^ (2 * r) := by
      rw [pow_mul]
      gcongr
    calc
      _ ≤ (3 * (N : ℝ)) ^ r * θ := by gcongr
      _ = 3 ^ r * (N : ℝ) ^ r * θ := by rw [mul_pow]
      _ ≤ B ^ (2 * r) * (N : ℝ) ^ r * θ := by gcongr
      _ = (N : ℝ) ^ (r + 1) / B ^ 2 := by
        dsimp [θ]
        rw [pow_add B, pow_succ (N : ℝ)]
        field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [pow_two]
        gcongr
  have hmass : (N : ℝ) ^ (r + 1) / (2 * B) ≤ (H.card : ℝ) * (3 * (N : ℝ)) := by
    have ht : (N : ℝ) ^ (r + 1) / B = 2 * ((N : ℝ) ^ (r + 1) / (2 * B)) := by ring
    rw [ht] at hd
    linarith
  have h6 : 6 * B ≤ B ^ 4 := by
    change 6 * B ≤ B ^ (3 + 1)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans (twoBound hB 3)) hBp.le
  refine ⟨H, ?_, ?_⟩
  · calc
      _ ≤ (N : ℝ) ^ r / (6 * B) := div_le_div_of_nonneg_left (by positivity) (by positivity) h6
      _ ≤ _ := by
        apply (mul_le_mul_iff_right₀ (show 0 < 3 * (N : ℝ) by positivity)).mp
        have he : (N : ℝ) ^ r / (6 * B) * (3 * (N : ℝ)) =
            (N : ℝ) ^ (r + 1) / (2 * B) := by rw [pow_succ]; ring
        simpa only [mul_comm (3 * (N : ℝ)), he] using hmass
  · intro y hy
    obtain ⟨hy', hycard⟩ := Finset.mem_filter.mp hy
    refine ⟨fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy' i),
      (fiber y).image (fun x => x 0), ?_, ?_, ?_⟩
    · simpa only [himg] using hycard
    · exact fun n hn => Finset.mem_Icc.mp (hsubset y hn)
    · intro n hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨has, hay⟩ := Finset.mem_filter.mp ha
      change Fin.tail a = y at hay
      rwa [← hay, Fin.cons_self_tail]

private noncomputable def fiberPolynomial {r d : ℕ}
    (c : Exponent (r + 1) d → ℝ) (y : Fin r → ℤ) : Polynomial ℝ :=
  ∑ k : Fin (d + 1), Polynomial.monomial k.val (evaluate (fun β => c (Fin.cons k β)) y)

private theorem fiberPolynomial_degree {r d : ℕ} (c : Exponent (r + 1) d → ℝ) (y : Fin r → ℤ) :
    (fiberPolynomial c y).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

private theorem fiberPolynomial_coeff {r d : ℕ}
    (c : Exponent (r + 1) d → ℝ) (y : Fin r → ℤ) (k : Fin (d + 1)) :
    (fiberPolynomial c y).coeff k.val = evaluate (fun β => c (Fin.cons k β)) y := by
  simp only [fiberPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj]
  simp

private theorem fiberPolynomial_eval {r d : ℕ}
    (c : Exponent (r + 1) d → ℝ) (y : Fin r → ℤ) (n : ℤ) :
    (fiberPolynomial c y).eval (n : ℝ) = evaluate c (Fin.cons n y) := by
  unfold evaluate
  let e := Fin.consEquiv (fun _ : Fin (r + 1) => Fin (d + 1))
  rw [← e.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [fiberPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro k _
  unfold evaluate
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp [e, Fin.consEquiv, Fin.prod_univ_succ, mul_comm, mul_assoc]


private theorem evaluate_scale {r d : ℕ} (c : Exponent r d → ℝ) (x : Fin r → ℤ) (a : ℝ) :
    evaluate (fun β => a * c β) x = a * evaluate c x := by
  simp only [evaluate, Finset.mul_sum, mul_assoc]

private theorem recurrenceMultivariate (d r : ℕ) :
    ∃ C L : ℕ, ∀ (B : ℝ) (N j : ℕ) (c : Exponent r d → ℝ) (S : Finset (Fin r → ℤ)),
      2 ≤ B → 0 < N → B ^ L ≤ (N : ℝ) → 0 < j →
      (∀ x ∈ S, InBox N x) → (N : ℝ) ^ r / B ≤ (S.card : ℝ) →
      (∀ x ∈ S, Near (evaluate c x) (B / (N : ℝ) ^ j)) →
      ∀ β, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ C ∧
        Near ((q : ℝ) * c β) (B ^ C / (N : ℝ) ^ (j + weight β)) := by
  induction r with
  | zero =>
    refine ⟨1, 0, ?_⟩
    intro B N j c S hB hN _ hj hS hd hs β
    have hBp : 0 < B := by linarith
    have hcard : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hd
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
    have he : evaluate c x = c β := by
      unfold evaluate
      rw [Finset.sum_eq_single β]
      · simp
      · intro b _ h
        exact (h (Subsingleton.elim _ _)).elim
      · intro h
        exact (h (Finset.mem_univ _)).elim
    refine ⟨1, by decide, ?_, ?_⟩
    · simp only [Nat.cast_one, pow_one]
      linarith
    · simpa [he, weight] using hs x hx
  | succ r ih =>
    obtain ⟨Cr, Lr, ihr⟩ := ih
    obtain ⟨Cu, Lu, ihu⟩ := recurrenceUnivariate d
    let E := 2 * r + 2
    let U := E * Cu
    let F := 4 + U
    let Lout := max (E * Lu) (F * Lr)
    refine ⟨F * Cr + U, Lout, ?_⟩
    intro B N j c S hB hN hlen hj hb hd hs β
    have hNp : 0 < (N : ℝ) := by positivity
    have hlen₁ : (B ^ E) ^ Lu ≤ (N : ℝ) := by
      rw [← pow_mul]
      exact (powerBound hB (Nat.le_max_left _ _)).trans hlen
    have hlen₂ : (B ^ F) ^ Lr ≤ (N : ℝ) := by
      rw [← pow_mul]
      exact (powerBound hB (Nat.le_max_right _ _)).trans hlen
    have hbE : 2 ≤ B ^ E := powerTwoLe hB (by dsimp [E]; omega)
    have hbF : 2 ≤ B ^ F := powerTwoLe hB (by dsimp [F]; omega)
    have hbE' : B ≤ B ^ E := by
      simpa using powerBound hB (show 1 ≤ E by dsimp [E]; omega)
    obtain ⟨H, hHd, hH⟩ := denseCoordinateFibers r N B S hB hN hb hd
    let k := β 0
    let g : Exponent r d → ℝ := fun α => c (Fin.cons k α)
    have hchoice (y : Fin r → ℤ) (hy : y ∈ H) :
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ U ∧
          Near ((q : ℝ) * evaluate g y) (B ^ U / (N : ℝ) ^ (j + k.val)) := by
      obtain ⟨_, T, hTd, hTb, hTS⟩ := hH y hy
      have hnear (n : ℤ) (hn : n ∈ T) :
          Near ((fiberPolynomial c y).eval (n : ℝ)) (B ^ E / (N : ℝ) ^ j) := by
        rw [fiberPolynomial_eval]
        exact (hs _ (hTS n hn)).mono (div_le_div_of_nonneg_right hbE' (by positivity))
      obtain ⟨q, hq, hqb, hqa⟩ := ihu (B ^ E) N j _ T hbE hN hlen₁ hj
        (fiberPolynomial_degree c y) hTb hTd hnear k.val (by omega)
      rw [← pow_mul] at hqb hqa
      rw [fiberPolynomial_coeff c y k] at hqa
      exact ⟨q, hq, hqb, hqa⟩
    have hneH : H.Nonempty := Finset.card_pos.mp (by
      have hh : 0 < (H.card : ℝ) := lt_of_lt_of_le (by positivity) hHd
      exact_mod_cast hh)
    obtain ⟨u, hu, hub, T, hTH, hTd, hT⟩ :=
      pigeonholeDenominator H (B ^ U) _ _ hneH (by positivity) hchoice
    have hd' : (N : ℝ) ^ r / B ^ F ≤ (T.card : ℝ) := by
      rw [show F = 4 + U from rfl, pow_add, ← div_div]
      exact (div_le_div_of_nonneg_right hHd (by positivity)).trans hTd
    have hnear' (y : Fin r → ℤ) (hy : y ∈ T) :
        Near (evaluate (fun α => (u : ℝ) * g α) y) (B ^ F / (N : ℝ) ^ (j + k.val)) := by
      rw [evaluate_scale]
      exact (hT y hy).mono (div_le_div_of_nonneg_right
        (powerBound hB (show U ≤ F by dsimp [F]; omega)) (by positivity))
    obtain ⟨v, hv, hvb, hva⟩ := ihr (B ^ F) N (j + k.val) _ T hbF hN hlen₂ (by omega)
      (fun y hy => (hH y (hTH hy)).1) hd' hnear' (Fin.tail β)
    have hw : weight β = k.val + weight (Fin.tail β) := by
      simp [weight, Fin.sum_univ_succ, k, Fin.tail]
    have hg : g (Fin.tail β) = c β := by simp [g, k, Fin.cons_self_tail]
    rw [← pow_mul] at hvb hva
    rw [hg, Nat.add_assoc, ← hw] at hva
    refine ⟨v * u, by positivity, ?_, ?_⟩
    · rw [Nat.cast_mul, pow_add]
      exact mul_le_mul hvb hub (by positivity) (by positivity)
    · rw [Nat.cast_mul, mul_assoc]
      exact hva.mono (div_le_div_of_nonneg_right (powerBound hB (by omega)) (by positivity))

private theorem inputPowerBound (A : ℝ) (hA : 2 ≤ A) (a b : ℕ) :
    InvSizeSpec.Q A a ^ b ≤ InvSizeSpec.Q A (a + b) := by
  unfold InvSizeSpec.Q InvSizeSpec.power
  rw [← Real.exp_nat_mul, pow_add]
  apply Real.exp_le_exp.mpr
  have h := natPowerBound hA b
  calc
    _ = A ^ a * (b : ℝ) := by ring
    _ ≤ _ := by gcongr

/-- Coefficient recurrence from dense small values on an integer box. -/
theorem recurrence : recurrenceStatement := by
  intro r d a
  obtain ⟨C, L, h⟩ := recurrenceMultivariate d r
  refine ⟨a + C, a + L, ?_⟩
  intro A N j hA hN hj c S hbox hd hsmall β
  let B := InvSizeSpec.Q A a
  have hB : 2 ≤ B := by
    have ha : 1 ≤ A ^ a := by
      simpa using powerBound hA (Nat.zero_le a)
    have h₁ := Real.add_one_le_exp (A ^ a)
    change 2 ≤ Real.exp (A ^ a)
    linarith
  have hNp : 0 < (N : ℝ) := by have := hN.1; positivity
  have hscale : B ^ L ≤ (N : ℝ) := by
    apply (inputPowerBound A hA a L).trans
    calc
      InvSizeSpec.Q A (a + L) ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hN.2
      _ = (N : ℝ) := Real.exp_log hNp
  obtain ⟨q, hq, hqb, z, hz⟩ := h B N j c S hB hN.1 hscale hj hbox hd
    (fun x hx => near_iff.mpr (hsmall x hx)) β
  have hqp : 0 < (q : ℝ) := by positivity
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hBpow := inputPowerBound A hA a C
  refine ⟨hN.1, by omega, q, fun _ => z, fun _ => c β - (z : ℝ) / (q : ℝ),
    hq, hqb.trans hBpow, ?_⟩
  intro i
  refine ⟨by ring, ?_⟩
  rw [show c β - (z : ℝ) / (q : ℝ) =
    ((q : ℝ) * c β - (z : ℝ)) / (q : ℝ) by field_simp]
  rw [abs_div, abs_of_pos hqp]
  calc
    _ ≤ |(q : ℝ) * c β - (z : ℝ)| / 1 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hq1
    _ ≤ B ^ C / (N : ℝ) ^ (j + weight β) := by simpa using hz
    _ ≤ _ := div_le_div_of_nonneg_right hBpow (by positivity)

end LocalUniformity.InvHits
