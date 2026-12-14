import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpSeeds
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Budget
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TriangleCompletion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
open Filter
open scoped BigOperators Classical

namespace LocalUniformity.SpSeeds

open Finset SpRecordsSpec SpRelationSpec SpSeedsSpec

universe u v w z i

private theorem sum_sq_degree {α : Type*} (s : Finset α) (r : α → α → Prop)
    (hr : Std.Symm r) :
    (∑ ab ∈ s ×ˢ s, ((s.filter fun x => r ab.1 x ∧ r ab.2 x).card : ℝ)) =
      ∑ x ∈ s, ((s.filter (r x)).card : ℝ) ^ 2 := by
  conv_lhs =>
    simp only [Finset.cast_card, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_filter, ← Finset.cast_card]
  apply sum_congr rfl
  intro x hx
  have h : (s ×ˢ s).filter (fun ab => r ab.1 x ∧ r ab.2 x) =
      (s.filter (r x)) ×ˢ (s.filter (r x)) := by
    ext ab
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hax, hbx⟩
      exact ⟨⟨ha, (hr.symm _ _ hax)⟩, ⟨hb, (hr.symm _ _ hbx)⟩⟩
    · rintro ⟨⟨ha, hxa⟩, hb, hxb⟩
      exact ⟨⟨ha, hb⟩, (hr.symm _ _ hxa), (hr.symm _ _ hxb)⟩
  rw [h, card_product, Nat.cast_mul, pow_two]

private theorem degree_cauchy {α : Type*} (s : Finset α) (f : α → ℝ)
    : (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

private theorem exists_ge_average {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) {b : ℝ} (h : (s.card : ℝ) * b ≤ ∑ a ∈ s, f a) :
    ∃ a ∈ s, b ≤ f a := by
  by_contra! hn
  have hlt := Finset.sum_lt_sum_of_nonempty hs hn
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge h) hlt

/-- Dependent random choice with two draws, counting ordered bad pairs
including the diagonal. -/
private theorem dependentChoice {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (r : α → α → Prop) (hr : Std.Symm r) (M : ℕ) :
    let e := ∑ a ∈ s, ((s.filter (r a)).card : ℝ)
    ∃ A : Finset α, A ⊆ s ∧
      e ^ 2 / (s.card : ℝ) ^ 3 - (M : ℝ) ^ 2 ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, M ≤ (s.filter fun x => r a x ∧ r b x).card := by
  let m : ℝ := s.card
  let e := ∑ a ∈ s, ((s.filter (r a)).card : ℝ)
  let common (ab : α × α) := s.filter fun x => r ab.1 x ∧ r ab.2 x
  let bad := (s ×ˢ s).filter fun ab => (common ab).card < M
  let pairs (xy : α × α) := bad.filter fun ab => ab.1 ∈ common xy ∧ ab.2 ∈ common xy
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hs.card_pos
  have hcauchy : e ^ 2 ≤ m * ∑ xy ∈ s ×ˢ s, ((common xy).card : ℝ) := by
    rw [sum_sq_degree s r hr]
    exact degree_cauchy s _
  have hbad : (∑ xy ∈ s ×ˢ s, ((pairs xy).card : ℝ)) ≤ m ^ 2 * (M : ℝ) ^ 2 := by
    change (∑ xy ∈ s ×ˢ s, ((bad.filter _).card : ℝ)) ≤ _
    conv_lhs =>
      simp only [Finset.cast_card, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_filter, ← Finset.cast_card]
    calc
      _ ≤ ∑ _ab ∈ bad, (M : ℝ) ^ 2 := by
        apply sum_le_sum
        intro ab hab
        have heq : (s ×ˢ s).filter (fun xy => ab.1 ∈ common xy ∧ ab.2 ∈ common xy) =
            common ab ×ˢ common ab := by
          ext xy
          simp only [common, mem_filter, mem_product]
          constructor
          · rintro ⟨⟨hx, hy⟩, ⟨_, hxa, hya⟩, _, hxb, hyb⟩
            exact ⟨⟨hx, (hr.symm _ _ hxa), (hr.symm _ _ hxb)⟩, hy, (hr.symm _ _ hya), (hr.symm _ _ hyb)⟩
          · rintro ⟨⟨hx, hax, hbx⟩, hy, hay, hby⟩
            have hab' := (mem_product.mp (mem_filter.mp hab).1)
            exact ⟨⟨hx, hy⟩, ⟨hab'.1, (hr.symm _ _ hax), (hr.symm _ _ hay)⟩, hab'.2, (hr.symm _ _ hbx), (hr.symm _ _ hby)⟩
        rw [heq, card_product, Nat.cast_mul, ← pow_two]
        gcongr
        exact_mod_cast (mem_filter.mp hab).2.le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, pow_two m, ← Nat.cast_mul, ← card_product]
        gcongr
        exact filter_subset _ _
  have hsum : m ^ 2 * (e ^ 2 / m ^ 3 - (M : ℝ) ^ 2) ≤
      ∑ xy ∈ s ×ˢ s, (((common xy).card : ℝ) - ((pairs xy).card : ℝ)) := by
    rw [sum_sub_distrib]
    have hdiv : e ^ 2 / m ≤ ∑ xy ∈ s ×ˢ s, ((common xy).card : ℝ) :=
      (div_le_iff₀ hm).2 (by rwa [mul_comm])
    have hid : m ^ 2 * (e ^ 2 / m ^ 3 - (M : ℝ) ^ 2) =
        e ^ 2 / m - m ^ 2 * (M : ℝ) ^ 2 := by field_simp
    linarith
  obtain ⟨xy, hxy, hscore⟩ := exists_ge_average (s ×ˢ s) (hs.product hs)
    (b := e ^ 2 / m ^ 3 - (M : ℝ) ^ 2)
    (fun xy => ((common xy).card : ℝ) - ((pairs xy).card : ℝ))
    (by simpa [card_product, Nat.cast_mul, m, pow_two] using hsum)
  let removed := (pairs xy).image Prod.fst
  let A := common xy \ removed
  refine ⟨A, fun a ha => (mem_filter.mp (mem_sdiff.mp ha).1).1, ?_, ?_⟩
  · have hle : removed.card ≤ (pairs xy).card := card_image_le
    have hcard : (common xy).card ≤ A.card + removed.card :=
      Finset.card_le_card_sdiff_add_card
    change e ^ 2 / m ^ 3 - (M : ℝ) ^ 2 ≤ (A.card : ℝ)
    have hl : ((common xy).card : ℝ) ≤ (A.card : ℝ) + ((pairs xy).card : ℝ) := by
      exact_mod_cast hcard.trans (Nat.add_le_add_left hle _)
    linarith
  · intro a ha b hb
    by_contra! hab
    have hpair : (a, b) ∈ pairs xy := by
      have ha' := (mem_sdiff.mp ha).1
      have hb' := (mem_sdiff.mp hb).1
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_filter.mp ha').1, (mem_filter.mp hb').1⟩, hab⟩, ha', hb'⟩
    exact (mem_sdiff.mp ha).2 (mem_image_of_mem Prod.fst hpair)

/-- All two-step walks from a member lie in the radius twice the edge radius. -/
private theorem denseWindow {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (r : α → α → Prop) (hr : Std.Symm r) (pos : α → ℝ) (L b : ℝ)
    (hL : 0 ≤ L) (hloc : ∀ a c, r a c → |pos a - pos c| ≤ L)
    (hb : 0 ≤ b) (hdense : (s.card : ℝ) * b ≤
      ∑ a ∈ s, ((s.filter (r a)).card : ℝ)) :
    ∃ a ∈ s, let W := s.filter (fun c => |pos c - pos a| ≤ 2 * L)
      b ^ 2 ≤ ∑ y ∈ W, ((W.filter (r y)).card : ℝ) := by
  let deg (y : α) : ℝ := (s.filter (r y)).card
  let walk (a : α) : ℝ := ∑ y ∈ s.filter (r a), deg y
  have hwalk : ∑ a ∈ s, walk a = ∑ y ∈ s, deg y ^ 2 := calc
    _ = ∑ a ∈ s, ∑ y ∈ s, if r a y then deg y else 0 := by
      simp only [walk, Finset.sum_filter]
    _ = ∑ y ∈ s, ∑ a ∈ s, if r a y then deg y else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y hy
      simp only [← Finset.sum_filter, sum_const, nsmul_eq_mul, pow_two]
      have heq : (s.filter fun a => r a y) = s.filter (r y) := by
        apply filter_congr
        exact fun a _ => ⟨hr.symm _ _, hr.symm _ _⟩
      rw [heq]
  have hm : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hmean : (s.card : ℝ) * b ^ 2 ≤ ∑ a ∈ s, walk a := by
    rw [hwalk]
    have hsq : ((s.card : ℝ) * b) ^ 2 ≤ (∑ a ∈ s, deg a) ^ 2 := by gcongr
    have hc := hsq.trans (degree_cauchy s deg)
    rw [mul_pow] at hc
    apply le_of_mul_le_mul_left _ hm
    simpa only [pow_two, mul_assoc] using hc
  obtain ⟨a, ha, hau⟩ := exists_ge_average s hs walk hmean
  let W := s.filter (fun c => |pos c - pos a| ≤ 2 * L)
  refine ⟨a, ha, hau.trans ?_⟩
  change (∑ y ∈ s.filter (r a), deg y) ≤ _
  have hsub : s.filter (r a) ⊆ W := by
    intro y hy
    obtain ⟨hys, hyr⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hys, (hloc _ _ ((hr.symm _ _ hyr))).trans (by linarith)⟩
  calc
    _ ≤ ∑ y ∈ s.filter (r a), ((W.filter (r y)).card : ℝ) := by
      apply sum_le_sum
      intro y hy
      apply Nat.cast_le.mpr
      apply card_le_card
      intro z hz
      obtain ⟨hzs, hzr⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzs, (abs_sub_le (pos z) (pos y) (pos a)).trans
        (by linarith [hloc _ _ ((hr.symm _ _ hzr)), hloc _ _ ((hr.symm _ _ (mem_filter.mp hy).2))])⟩, hzr⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

private theorem mem_bandPrimes {p : ℕ} {T : ℝ} :
    p ∈ bandPrimes T ↔ GridDSpec.PrimeInBand T p := by
  unfold bandPrimes
  rw [mem_filter, mem_range]
  exact and_iff_right_of_imp (fun h => Nat.lt_ceil.mpr h.2.2)

private theorem primeCount_upper {T : ℝ} (hT : 0 < T) :
    (primeCount T : ℝ) ≤ 2 * T + 1 := by
  unfold primeCount bandPrimes
  calc
    _ ≤ (Nat.ceil (2 * T) : ℝ) := by
      exact_mod_cast (card_filter_le (s := range (Nat.ceil (2 * T))) (GridDSpec.PrimeInBand T)).trans_eq (card_range _)
    _ ≤ _ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * T)).le

/-- An interval of radius `2R` contains at most `R⁴` one-separated points. -/
private theorem separated_card {α : Type*} (s : Finset α) (y : α → ℝ) (c R : ℝ)
    (hR : 2 ≤ R) (hsep : ∀ a b, a ≠ b → 1 ≤ |y a - y b|)
    (hs : ∀ a ∈ s, |y a - c| ≤ 2 * R) :
    (s.card : ℝ) ≤ R ^ 4 := by
  let lo := ⌊c - 2 * R⌋
  let hi := ⌊c + 2 * R⌋
  have hinterval : s.image (fun a => ⌊y a⌋) ⊆ Icc lo hi := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    have h := abs_le.mp (hs a ha)
    exact mem_Icc.mpr ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
  have hinj : Set.InjOn (fun a => ⌊y a⌋) s := by
    intro a ha b hb heq
    by_contra hn
    have hya := Int.floor_le (y a)
    have hyb := Int.floor_le (y b)
    have hya' := Int.lt_floor_add_one (y a)
    have hyb' := Int.lt_floor_add_one (y b)
    change ⌊y a⌋ = ⌊y b⌋ at heq
    rw [heq] at hya hya'
    exact (not_lt_of_ge (hsep a b hn)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hlo : lo ≤ hi := Int.floor_mono (by linarith)
  have hlen : ((Icc lo hi).card : ℝ) ≤ 4 * R + 2 := by
    have hm := Int.card_Icc_of_le lo hi (show lo ≤ hi + 1 by omega)
    have hm' : ((Icc lo hi).card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by exact_mod_cast hm
    rw [hm']
    linarith [Int.floor_le (c + 2 * R), Int.lt_floor_add_one (c - 2 * R)]
  calc
    _ = ((s.image (fun a => ⌊y a⌋)).card : ℝ) := by rw [card_image_of_injOn hinj]
    _ ≤ ((Icc lo hi).card : ℝ) := Nat.cast_le.mpr (card_le_card hinterval)
    _ ≤ _ := hlen.trans (by
      have hsq : 0 ≤ R ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg hsq (sq_nonneg R), sq_nonneg (R - 1)])

private theorem card_pair_fiber {α β : Type*} [DecidableEq β] (s : Finset (α × β)) (b : β) :
    ((s.filter fun a => a.2 = b).image Prod.fst).card =
      (s.filter fun a => a.2 = b).card := by
  apply card_image_of_injOn
  intro x hx y hy h
  change x ∈ s.filter (fun a => a.2 = b) at hx
  change y ∈ s.filter (fun a => a.2 = b) at hy
  exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

private theorem label_window_bound {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {F : FilteredLieGroup N k} {V : Type w} (W : WindowFamily F V)
    (T R center : ℝ) (hT : 0 < T) (hR : 2 ≤ R) (p : ℕ) (hp : T ≤ (p : ℝ))
    (s : Finset (V × ℕ))
    (hs : ∀ a ∈ s, |(a.2 : ℝ) * position W a.1 - center| ≤ 2 * (R * T)) :
    ((s.filter fun a => a.2 = p).card : ℝ) ≤ R ^ 4 := by
  rw [← card_pair_fiber s p]
  apply separated_card _ (position W) (center / p) R hR W.separated
  intro a ha
  obtain ⟨x, hx, hxa⟩ := mem_image.mp ha
  obtain ⟨hxs, hxp⟩ := mem_filter.mp hx
  have hpos : (0 : ℝ) < p := hT.trans_le hp
  have hmain := hs x hxs
  rw [hxp, show x.1 = a from hxa] at hmain
  have heq : position W a - center / p =
      ((p : ℝ) * position W a - center) / p := by field_simp
  rw [heq, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).2
  exact hmain.trans (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2 * R by positivity)])

private theorem sum_degree_delete {α : Type*} [DecidableEq α] (s b : Finset α) (hb : b ⊆ s)
    (r : α → α → Prop) (hr : Std.Symm r) (D : ℝ)
    (hD : ∀ x ∈ s, ((s.filter (r x)).card : ℝ) ≤ D) :
    (∑ x ∈ s, ((s.filter (r x)).card : ℝ)) ≤
      (∑ x ∈ s \ b, (((s \ b).filter (r x)).card : ℝ)) + 2 * (b.card : ℝ) * D := by
  let t := s \ b
  let deg (S : Finset α) (x : α) : ℝ := (S.filter (r x)).card
  have hsplit : ∀ x, deg s x = deg t x + deg b x := by
    intro x
    simp only [deg, Finset.cast_card, Finset.sum_filter]
    exact (sum_sdiff hb).symm
  have hsum : (∑ x ∈ s, deg s x) = (∑ x ∈ t, deg s x) + ∑ x ∈ b, deg s x :=
    (sum_sdiff hb).symm
  have hcross : (∑ x ∈ t, deg b x) = ∑ y ∈ b, deg t y := calc
    _ = ∑ x ∈ t, ∑ y ∈ b, if r x y then (1 : ℝ) else 0 := by
      simp only [deg, Finset.cast_card, Finset.sum_filter]
    _ = ∑ y ∈ b, ∑ x ∈ t, if r x y then (1 : ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y hy
      simp only [deg, Finset.cast_card, Finset.sum_filter]
      apply sum_congr rfl
      intro x hx
      congr 1
      exact propext ⟨hr.symm _ _, hr.symm _ _⟩
  have hremoved : (∑ x ∈ b, deg s x) ≤ (b.card : ℝ) * D := by
    simpa using sum_le_sum (fun x hx => hD x (hb hx))
  have hcut : (∑ x ∈ t, deg b x) ≤ (b.card : ℝ) * D := by
    rw [hcross]
    apply le_trans _ hremoved
    apply sum_le_sum
    intro y hy
    apply Nat.cast_le.mpr
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  change (∑ x ∈ s, deg s x) ≤ (∑ x ∈ t, deg t x) + 2 * (b.card : ℝ) * D
  rw [hsum, sum_congr rfl (fun x (_ : x ∈ t) => hsplit x), sum_add_distrib]
  linarith

private theorem card_pairs_eq_sum {α : Type*} (s : Finset α) (r : α → α → Prop) :
    ((s ×ˢ s).filter fun ab => r ab.1 ab.2).card =
      ∑ a ∈ s, (s.filter (r a)).card := by
  simp only [card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private theorem card_le_card_mul_of_fibers {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ a ∈ s, f a ∈ t)
    (D : ℝ) (hD : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ D) :
    (s.card : ℝ) ≤ (t.card : ℝ) * D := by
  have heq := card_eq_sum_card_fiberwise (s := s) (t := t)
    (f := f) (fun a ha => hf a (mem_coe.mp ha))
  rw [heq, Nat.cast_sum]
  simpa using sum_le_sum hD

private theorem many_labels {V : Type*} (U : Finset V) (P : Finset ℕ)
    (B : Finset (V × ℕ)) (hB : B ⊆ U ×ˢ P) (R : ℝ) (hR : 2 ≤ R)
    (hu : U.Nonempty) (hcount : (U.card : ℝ) * P.card / R ^ 9 ≤ (B.card : ℝ)) :
    ∃ labels ⊆ P, (P.card : ℝ) / R ^ 10 ≤ (labels.card : ℝ) ∧
      ∀ p ∈ labels, (U.card : ℝ) / R ^ 10 ≤
        (((B.filter fun a => a.2 = p).image Prod.fst).card : ℝ) := by
  let count (p : ℕ) : ℝ := (B.filter fun a => a.2 = p).card
  let labels := P.filter (fun p => (U.card : ℝ) / R ^ 10 ≤ count p)
  have hmaps : ∀ a ∈ B, a.2 ∈ P := fun a ha => (mem_product.mp (hB ha)).2
  have htotal : (B.card : ℝ) = ∑ p ∈ P, count p := by
    rw [card_eq_sum_card_fiberwise (s := B) (t := P) (f := Prod.snd)
      (fun a ha => hmaps a (mem_coe.mp ha)), Nat.cast_sum]
  have hcap : ∀ p ∈ labels, count p ≤ (U.card : ℝ) := by
    intro p hp
    change ((B.filter fun a => a.2 = p).card : ℝ) ≤ _
    rw [← card_pair_fiber B p]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact (mem_product.mp (hB (mem_filter.mp hb).1)).1
  have hupper : (B.card : ℝ) ≤ (labels.card : ℝ) * U.card +
      (P.card : ℝ) * ((U.card : ℝ) / R ^ 10) := by
    rw [htotal, ← sum_sdiff (filter_subset _ _ : labels ⊆ P)]
    rw [add_comm]
    apply add_le_add
    · simpa using sum_le_sum hcap
    · calc
        _ ≤ ∑ _ ∈ P \ labels, (U.card : ℝ) / R ^ 10 := by
          apply sum_le_sum
          intro p hp
          exact le_of_not_ge (fun h =>
            (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, h⟩))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact sdiff_subset
  have hu' : 0 < (U.card : ℝ) := by exact_mod_cast hu.card_pos
  have hlower : 2 * ((U.card : ℝ) * P.card / R ^ 10) ≤ (B.card : ℝ) := by
    apply le_trans _ hcount
    rw [pow_succ, div_mul_eq_div_div]
    calc
      _ ≤ R * (((U.card : ℝ) * P.card / R ^ 9) / R) := by gcongr
      _ = _ := mul_div_cancel₀ _ (by linarith)
  refine ⟨labels, filter_subset _ _, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hu'
    have hrewrite : (P.card : ℝ) * ((U.card : ℝ) / R ^ 10) =
        (U.card : ℝ) * P.card / R ^ 10 := by ring
    rw [hrewrite] at hupper
    have hbound : (U.card : ℝ) * P.card / R ^ 10 ≤ (labels.card : ℝ) * U.card := by
      linarith only [hupper, hlower]
    convert hbound using 1 <;> ring
  · intro p hp
    rw [card_pair_fiber B p]
    exact (mem_filter.mp hp).2

section ComparisonGraph

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}

private def leftEnd (I : Incidence V E) (e : E) : V × ℕ := (I.src e, I.p e)
private def rightEnd (I : Incidence V E) (e : E) : V × ℕ := (I.dst e, I.q e)

private def adjacent (I : Incidence V E) (a b : V × ℕ) : Prop :=
  ∃ e, leftEnd I e = a ∧ rightEnd I e = b

omit [Fintype V] [Fintype E] in
private theorem adjacent_symm (I : Incidence V E) : Std.Symm (adjacent I) :=
  ⟨fun a b ⟨e, h₁, h₂⟩ => ⟨I.reverse e,
    by simpa only [leftEnd, rightEnd, I.reverse_src, I.reverse_p] using h₂,
    by simpa only [leftEnd, rightEnd, I.reverse_dst, I.reverse_q] using h₁⟩⟩

variable (G : ComparisonGraph X d V E C)

private theorem adjacent_related {a b : V × ℕ} (hab : adjacent G.incidence a b) :
    Related G.windows G.basis G.lattice G.T G.diameter a b := by
  obtain ⟨e, rfl, rfl⟩ := hab
  exact ⟨G.error e, G.rightFactor e, G.comparison e⟩

private theorem bound_record_fibers (U : Finset V) :
    let A := U ×ˢ bandPrimes G.T
    (edgeCount G.incidence U U : ℝ) ≤ (G.J₀ : ℝ) *
      ∑ a ∈ A, ((A.filter (adjacent G.incidence a)).card : ℝ) := by
  let I := G.incidence
  let A := U ×ˢ bandPrimes G.T
  let s := recordsBetween I U U
  let t := (A ×ˢ A).filter (fun ab => adjacent I ab.1 ab.2)
  let f (e : E) := (leftEnd I e, rightEnd I e)
  have hmaps : ∀ e ∈ s, f e ∈ t := by
    intro e he
    have he' : I.src e ∈ U ∧ I.dst e ∈ U := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨he'.1, mem_bandPrimes.mpr (G.comparison e).1⟩,
        mem_product.mpr ⟨he'.2, mem_bandPrimes.mpr (G.comparison e).2.1⟩⟩, ⟨e, rfl, rfl⟩⟩
  have hcap : ∀ b ∈ t, ((s.filter fun e => f e = b).card : ℝ) ≤ G.J₀ := by
    intro b hb
    apply Nat.cast_le.mpr
    apply le_trans _ (G.multiplicity_le b.1.1 b.1.2 b.2.2)
    apply card_le_card
    intro e he
    have heq : f e = b := (mem_filter.mp he).2
    change (leftEnd I e, rightEnd I e) = b at heq
    apply mem_filter.mpr
    exact ⟨mem_univ _, congrArg (fun ab : (V × ℕ) × (V × ℕ) => ab.1.1) heq,
      congrArg (fun ab : (V × ℕ) × (V × ℕ) => ab.1.2) heq,
      congrArg (fun ab : (V × ℕ) × (V × ℕ) => ab.2.2) heq⟩
  have h := card_le_card_mul_of_fibers s t f hmaps (G.J₀ : ℝ) hcap
  change (#s : ℝ) ≤ _
  rw [mul_comm (G.J₀ : ℝ)]
  exact h.trans (by
    change (↑(#((A ×ˢ A).filter _)) : ℝ) * _ ≤ _
    rw [card_pairs_eq_sum A (adjacent I), Nat.cast_sum])

private noncomputable def scaledPosition (a : V × ℕ) : ℝ :=
  (a.2 : ℝ) * position G.windows a.1

private theorem window_fibers (R center : ℝ) (hR : 2 ≤ R)
    (s : Finset (V × ℕ))
    (hloc : ∀ a ∈ s, |scaledPosition G a - center| ≤ 2 * (R * G.T)) :
    ∀ p ∈ bandPrimes G.T, ((s.filter fun a => a.2 = p).card : ℝ) ≤ R ^ 4 :=
  fun p hp => label_window_bound G.windows G.T R center G.T_pos hR p
    (mem_bandPrimes.mp hp).2.1 s hloc

private theorem complete_from_common (R H : ℝ) (C₀ c : ℕ)
    (hcomplete : ∀ (a b : V × ℕ) (S : Finset ℕ),
      (H * G.diameter) ^ C₀ < (S.card : ℝ) →
      (∀ p ∈ S, ∃ y : V,
        Related G.windows G.basis G.lattice G.T G.diameter a (y, p) ∧
        Related G.windows G.basis G.lattice G.T G.diameter (y, p) b) →
      Related G.windows G.basis G.lattice G.T (H ^ c * G.diameter) a b)
    (hR : 2 ≤ R) (hcap : (H * G.diameter) ^ C₀ ≤ R ^ (2 * C₀))
    (s : Finset (V × ℕ)) (hs : ∀ a ∈ s, a.2 ∈ bandPrimes G.T)
    (hfiber : ∀ p ∈ bandPrimes G.T, ((s.filter fun a => a.2 = p).card : ℝ) ≤ R ^ 4)
    (a b : V × ℕ)
    (hcommon : R ^ (2 * C₀ + 4) <
      ((s.filter fun x => adjacent G.incidence a x ∧ adjacent G.incidence b x).card : ℝ)) :
    Related G.windows G.basis G.lattice G.T (H ^ c * G.diameter) a b := by
  let neigh := s.filter (fun x => adjacent G.incidence a x ∧ adjacent G.incidence b x)
  let labels := neigh.image Prod.snd
  have hcard : (neigh.card : ℝ) ≤ (labels.card : ℝ) * R ^ 4 := by
    apply card_le_card_mul_of_fibers neigh labels Prod.snd (fun x hx => mem_image_of_mem _ hx)
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans
      (hfiber _ (hs _ (mem_filter.mp hx).1))
  apply hcomplete a b labels
  · apply hcap.trans_lt
    refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ R ^ (4 : ℕ) by positivity)
    rw [← pow_add]
    exact hcommon.trans_le hcard
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨_, hax, hbx⟩ := mem_filter.mp hx
    exact ⟨x.1, adjacent_related G hax, adjacent_related G ((adjacent_symm _).symm _ _ hbx)⟩

end ComparisonGraph

set_option maxHeartbeats 600000 in
private theorem finiteSeeds {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {V : Type w} {E : Type z}
    [Fintype V] [Fintype E] {C : PositionBounds}
    (G : ComparisonGraph X d V E C) (U : Finset V) (H R δ : ℝ) (C₀ c K : ℕ)
    (hstruct : 4 * C₀ + 37 ≤ K) (hdiamExp : c + 1 ≤ K)
    (hR : 2 ≤ R) (hH : H ≤ R) (hmodel : GridDSpec.ControlledModel X G.lattice G.basis H)
    (hdiam : G.diameter ≤ R) (hJ : (G.J₀ : ℝ) ≤ R)
    (hd₁ : 1 / R ≤ δ) (hd₂ : δ ≤ density G U)
    (hPbig : R ^ K ≤ (primeCount G.T : ℝ)) (hTbig : R ^ K ≤ G.T)
    (hlength : G.T ^ (10 : ℕ) ≤ G.windows.length)
    (htriangle : ∀ (a b : V × ℕ) (S : Finset ℕ),
      (H * G.diameter) ^ C₀ < (S.card : ℝ) →
      (H * G.diameter) ^ C₀ * G.T ^ 3 ≤ G.windows.length →
      (∀ p ∈ S, ∃ y : V,
        Related G.windows G.basis G.lattice G.T G.diameter a (y, p) ∧
        Related G.windows G.basis G.lattice G.T G.diameter (y, p) b) →
      Related G.windows G.basis G.lattice G.T (H ^ c * G.diameter) a b) :
    HasSeeds G U R K := by
  let primes := bandPrimes G.T
  let P : ℝ := primes.card
  let n : ℝ := U.card
  let D := H ^ c * G.diameter
  let A := U ×ˢ primes
  let r := adjacent G.incidence
  let pos := scaledPosition G
  let deg (s : Finset (V × ℕ)) (a : V × ℕ) : ℝ := (s.filter (r a)).card
  have hr := adjacent_symm G.incidence
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hpow : ∀ q : ℕ, q ≤ K → R ^ q ≤ P := fun q hq =>
    (pow_le_pow_right₀ hR₁ hq).trans hPbig
  have hp : 0 < P := (show 0 < R ^ K by positivity).trans_le hPbig
  have hu : U.Nonempty := by
    by_contra! hu
    rw [hu] at hd₂
    exact (not_le_of_gt ((one_div_pos.mpr hR₀).trans_le hd₁)) (by simpa [density] using hd₂)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hu.card_pos
  have hA : (A.card : ℝ) = n * P := by simp [A, n, P, card_product]
  have hloc : ∀ a b, r a b → |pos a - pos b| ≤ R * G.T := by
    intro a b hab
    obtain ⟨_, _, h⟩ := adjacent_related G hab
    exact h.2.2.1.trans (mul_le_mul_of_nonneg_right hdiam G.T_pos.le)
  have prime_of_mem {a : V × ℕ} (ha : a ∈ A) : a.2 ∈ primes := (mem_product.mp ha).2
  have hcap : (H * G.diameter) ^ C₀ ≤ R ^ (2 * C₀) := by
    rw [pow_mul, pow_two]
    have hd0 : 0 ≤ G.diameter := by linarith [G.diameter_ge]
    have hH0 : 0 ≤ H := by linarith [hmodel.1]
    exact pow_le_pow_left₀ (mul_nonneg hH0 hd0) (mul_le_mul hH hdiam hd0 hR₀.le) _
  have hT₁ : 1 ≤ G.T := (one_le_pow₀ hR₁).trans hTbig
  have hsize : (H * G.diameter) ^ C₀ * G.T ^ 3 ≤ G.windows.length := calc
    _ ≤ G.T * G.T ^ 3 := by
      gcongr
      exact hcap.trans ((pow_le_pow_right₀ hR₁ (by omega)).trans hTbig)
    _ = G.T ^ 4 := by ring
    _ ≤ G.T ^ 10 := pow_le_pow_right₀ hT₁ (by omega)
    _ ≤ _ := hlength
  have hcomplete := fun a b S hs => htriangle a b S hs hsize
  have hDlo : G.diameter ≤ D :=
    le_mul_of_one_le_left (by linarith [G.diameter_ge]) (one_le_pow₀ (by linarith [hmodel.1]))
  have hDhi : D ≤ R ^ K := calc
    _ ≤ R ^ c * R := by
      dsimp [D]
      gcongr <;> linarith [G.diameter_ge, hmodel.1]
    _ = R ^ (c + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hR₁ hdiamExp
  have htotal : n * P ^ 2 / R ^ 2 ≤ ∑ a ∈ A, deg A a := by
    have he : n * P ^ 2 / R ≤ (edgeCount G.incidence U U : ℝ) := by
      have hh := (le_div_iff₀ (show 0 < n * P ^ 2 by positivity)).mp (hd₁.trans hd₂)
      simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hh
    have hbound := bound_record_fibers G U
    have he' : n * P ^ 2 / R ≤ R * ∑ a ∈ A, deg A a :=
      he.trans (hbound.trans (mul_le_mul_of_nonneg_right hJ (sum_nonneg (fun _ _ => by positivity))))
    apply (mul_le_mul_iff_right₀ hR₀).mp
    calc
      _ = n * P ^ 2 / R := by field_simp
      _ ≤ _ := he'
  have window_bound (s : Finset (V × ℕ)) (hs : s ⊆ A) (center : ℝ)
      (hw : ∀ x ∈ s, |pos x - center| ≤ 2 * (R * G.T)) :
      (s.card : ℝ) ≤ R ^ 4 * P := by
    rw [mul_comm]
    exact card_le_card_mul_of_fibers s primes Prod.snd
      (fun a ha => prime_of_mem (hs ha)) _ (window_fibers G R center hR s hw)
  have hdegree : ∀ a ∈ A, deg A a ≤ R ^ 4 * P := by
    intro a ha
    apply window_bound _ (filter_subset _ _) (pos a)
    intro x hx
    exact (hloc _ _ (hr.symm _ _ (mem_filter.mp hx).2)).trans
      (by linarith only [mul_nonneg hR₀.le G.T_pos.le])
  let B := A.filter fun a => ∃ Q : Finset (V × ℕ), a ∈ Q ∧ Q ⊆ A ∧
    P / R ^ 25 ≤ (Q.card : ℝ) ∧ IsCluster G.windows G.basis G.lattice G.T D Q
  have hB : B ⊆ A := filter_subset _ _
  have hBcard : n * P / R ^ 9 ≤ (B.card : ℝ) := by
    by_contra! hsmall
    let s := A \ B
    let b := P / R ^ 3
    have hb : 0 < b := by dsimp [b]; positivity
    have hdelete : n * P ^ 2 / R ^ 2 ≤ (∑ a ∈ s, deg s a) +
        2 * (B.card : ℝ) * (R ^ 4 * P) := by
      apply htotal.trans
      simpa only [s, deg] using sum_degree_delete A B hB r hr (R ^ 4 * P) hdegree
    have hlost : 2 * (B.card : ℝ) * (R ^ 4 * P) ≤ (n * P ^ 2 / R ^ 2) / 2 := calc
      _ ≤ 2 * (n * P / R ^ 9) * (R ^ 4 * P) := by gcongr
      _ = (n * P ^ 2 / R ^ 2) * (2 / R ^ 3) := by field_simp
      _ ≤ _ := by
        rw [div_eq_mul_inv (n * P ^ 2 / R ^ 2) 2]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ (show 0 < R ^ (3 : ℕ) by positivity)).2
        have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hR 3
        norm_num at h8
        linarith
    have hmass : n * P * b ≤ (n * P ^ 2 / R ^ 2) / 2 := calc
      _ = (n * P ^ 2 / R ^ 2) * (1 / R) := by dsimp [b]; field_simp
      _ ≤ _ := by
        rw [div_eq_mul_inv (n * P ^ 2 / R ^ 2) 2]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hR)
    have hdense : (s.card : ℝ) * b ≤ ∑ a ∈ s, deg s a := by
      have hcard : (s.card : ℝ) ≤ n * P := by
        rw [← hA]
        exact Nat.cast_le.mpr (card_le_card sdiff_subset)
      have hm := (mul_le_mul_of_nonneg_right hcard hb.le).trans hmass
      linarith only [hm, hlost, hdelete]
    have hsne : s.Nonempty := by
      by_contra! hsne
      have hz : (∑ a ∈ s, deg s a) = 0 := by simp [hsne]
      have hs₀ : 0 < n * P ^ 2 / R ^ 2 := by positivity
      linarith only [hz, hdelete, hlost, hs₀]
    obtain ⟨center, ha, hwindow⟩ := denseWindow s hsne r hr pos (R * G.T) b
      (mul_nonneg hR₀.le G.T_pos.le) hloc hb.le hdense
    let W := s.filter (fun x => |pos x - pos center| ≤ 2 * (R * G.T))
    have hWs : W ⊆ s := filter_subset _ _
    have hWA : W ⊆ A := hWs.trans sdiff_subset
    have hWne : W.Nonempty := by
      refine ⟨center, mem_filter.mpr ⟨ha, ?_⟩⟩
      rw [sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hR₀.le G.T_pos.le)
    have hWbound : (W.card : ℝ) ≤ R ^ 4 * P :=
      window_bound W hWA (pos center) (fun a ha => (mem_filter.mp ha).2)
    let M := Nat.ceil (R ^ (2 * C₀ + 4)) + 1
    have hMlo : R ^ (2 * C₀ + 4) < (M : ℝ) := by
      dsimp [M]
      push_cast
      linarith [Nat.le_ceil (R ^ (2 * C₀ + 4))]
    have hMhi : (M : ℝ) ≤ R ^ (2 * C₀ + 6) := by
      have hx : 1 ≤ R ^ (2 * C₀ + 4) := one_le_pow₀ hR₁
      have hy : 4 ≤ R ^ 2 := by nlinarith
      rw [show 2 * C₀ + 6 = (2 * C₀ + 4) + 2 by omega, pow_add]
      have hz := mul_le_mul_of_nonneg_left hy (show 0 ≤ R ^ (2 * C₀ + 4) by positivity)
      dsimp [M]
      push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ R ^ (2 * C₀ + 4) by positivity)]
    have hMsmall : (M : ℝ) ^ 2 ≤ P / R ^ 25 := by
      apply (le_div_iff₀ (show 0 < R ^ (25 : ℕ) by positivity)).2
      calc
        _ ≤ (R ^ (2 * C₀ + 6)) ^ 2 * R ^ 25 := by gcongr
        _ = R ^ (4 * C₀ + 37) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ _ := hpow _ hstruct
    obtain ⟨Q, hQW, hQsize, hQcommon⟩ := dependentChoice W hWne r hr M
    let e := ∑ a ∈ W, deg W a
    have he : b ^ 2 ≤ e := hwindow
    have hratio : P / R ^ 24 ≤ e ^ 2 / (W.card : ℝ) ^ 3 := by
      have hwpos : 0 < (W.card : ℝ) := by exact_mod_cast hWne.card_pos
      apply (le_div_iff₀ (show 0 < (W.card : ℝ) ^ 3 by positivity)).2
      calc
        _ ≤ P / R ^ 24 * (R ^ 4 * P) ^ 3 := by gcongr
        _ = (b ^ 2) ^ 2 := by dsimp [b]; field_simp
        _ ≤ _ := by gcongr
    have hlarge : P / R ^ 25 ≤ (Q.card : ℝ) := by
      have hgain : 2 * (P / R ^ 25) ≤ P / R ^ 24 := calc
        _ ≤ R * (P / R ^ 25) := by gcongr
        _ = _ := by rw [show (25 : ℕ) = 24 + 1 by decide, pow_succ]; field_simp
      change e ^ 2 / (W.card : ℝ) ^ 3 - (M : ℝ) ^ 2 ≤ (Q.card : ℝ) at hQsize
      linarith only [hratio, hMsmall, hgain, hQsize]
    have hcluster : IsCluster G.windows G.basis G.lattice G.T D Q := by
      refine ⟨G.diameter_ge.trans hDlo, ?_⟩
      intro a ha b hb
      apply complete_from_common G R H C₀ c hcomplete hR hcap W
        (fun x hx => prime_of_mem (hWA hx))
        (window_fibers G R (pos center) hR W (fun x hx => (mem_filter.mp hx).2))
      exact hMlo.trans_le (Nat.cast_le.mpr (hQcommon a ha b hb))
    have hQne : Q.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((show 0 < P / R ^ (25 : ℕ) by positivity).trans_le hlarge))
    obtain ⟨x, hx⟩ := hQne
    have hxA := hWA (hQW hx)
    exact (mem_sdiff.mp (hWs (hQW hx))).2
      (mem_filter.mpr ⟨hxA, Q, hx, hQW.trans hWA, hlarge, hcluster⟩)
  obtain ⟨labels, hlabel, hlabelCount, hvertices⟩ := many_labels U primes B hB R hR hu hBcard
  have lower_weaken (x : ℝ) (hx : 0 ≤ x) (j : ℕ) (hj : j ≤ K) :
      x / R ^ K ≤ x / R ^ j :=
    div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ hR₁ hj)
  refine ⟨D, hDlo, hDhi, labels, hlabel, (lower_weaken P hp.le 10 (by omega)).trans hlabelCount, ?_⟩
  intro p hp'
  let S := (B.filter fun a => a.2 = p).image Prod.fst
  have hmem : ∀ a ∈ S, (a,p) ∈ B := by
    intro a ha
    obtain ⟨⟨x,q⟩, hx, hxa⟩ := mem_image.mp ha
    obtain ⟨hxB, rfl⟩ := mem_filter.mp hx
    change x = a at hxa
    simpa only [hxa] using hxB
  refine ⟨S, fun a ha => (mem_product.mp (hB (hmem a ha))).1,
    (lower_weaken n hn.le 10 (by omega)).trans (hvertices p hp'), ?_⟩
  intro a ha
  obtain ⟨Q, hQ, hQA, hQsize, hcluster⟩ := (mem_filter.mp (hmem a ha)).2
  exact ⟨Q, hQ, fun x hx => (mem_product.mp (hQA hx)).1,
    (lower_weaken P hp.le 25 (by omega)).trans hQsize, hcluster⟩

private theorem eventually_scaleBudget
    (budget : BudgetSpec.logarithmicBudgetStatement.{i})
    {ι : Type i} (l : Filter ι) (x Y h T R : ι → ℝ) (K : ℕ)
    (hx : Tendsto x l atTop)
    (hY : SpScaleSpec.IsLogarithmicScale l x Y)
    (hh : SpScaleSpec.HasFixedLogPowerSize l x h)
    (hR : SpScaleSpec.IsSpectralBound l x R)
    (hmajor : ∀ᶠ j in l, 2 ≤ R j ∧ 0 < T j ∧ T j ^ (10 : ℕ) ≤ h j ∧
      SpScaleSpec.S (Y j) (h j) ^ (1000 : ℕ) ≤ (primeCount (T j) : ℝ)) :
    ∀ᶠ j in l, 2 ≤ R j ∧ 0 < T j ∧ T j ^ (10 : ℕ) ≤ h j ∧
      R j ^ K ≤ (primeCount (T j) : ℝ) ∧ R j ^ K ≤ T j := by
  obtain ⟨hN, _, hpower, _⟩ := budget l x Y h hx hY hh
  have hS : Tendsto (fun j => SpScaleSpec.S (Y j) (h j)) l atTop :=
    Real.tendsto_log_atTop.comp hN
  have hk : 0 < ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + 2)
  filter_upwards [hmajor, hS.eventually_ge_atTop 1, hpower R hR _ (inv_pos.mpr hk)]
    with j hj hs hsmall
  obtain ⟨hr, ht, hh', hp⟩ := hj
  have hsmall' : R j ≤ SpScaleSpec.S (Y j) (h j) ^ (((K + 2 : ℕ) : ℝ)⁻¹) :=
    (le_abs_self _).trans hsmall
  have hP : R j ^ (K + 2) ≤ (primeCount (T j) : ℝ) := by
    calc
      _ ≤ SpScaleSpec.S (Y j) (h j) := by
        rw [← Real.rpow_natCast]
        exact (Real.le_rpow_inv_iff_of_pos (by linarith) (by linarith) hk).mp hsmall'
      _ ≤ SpScaleSpec.S (Y j) (h j) ^ (1000 : ℕ) := by
        simpa only [pow_one] using pow_le_pow_right₀ hs (by decide : 1 ≤ (1000 : ℕ))
      _ ≤ _ := hp
  have h4 : 4 * R j ^ K ≤ (primeCount (T j) : ℝ) := by
    apply le_trans _ hP
    rw [pow_add]
    nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ R j) K)
      (show 0 ≤ R j ^ 2 - 4 by nlinarith)]
  have h1 : 1 ≤ R j ^ K := one_le_pow₀ (by linarith)
  exact ⟨hr, ht, hh', by linarith, by linarith [primeCount_upper ht]⟩

theorem producingSeeds_conditional.{a,b,c,e,f}
    (budget : BudgetSpec.logarithmicBudgetStatement.{f}) :
    producingSeedsStatement.{a,b,c,e,f} := by
  intro k d
  obtain ⟨C₀, ct, _, hcomplete⟩ := TriangleCompletion.complete.{a,b,c} k d
  let K := max (4 * C₀ + 37) (ct + 1)
  have hk : 4 * C₀ + 37 ≤ K := le_max_left _ _
  refine ⟨K, by omega, ?_⟩
  intro ι l x Y h T R hx hY hh hR hmajor
  filter_upwards [eventually_scaleBudget budget l x Y h T R K hx hY hh hR hmajor]
    with j hj
  intro N X C V E _ _ G U H δ hGY hGh hGT hmodel hH hD hJ hd₁ hd₂
  have htriangle := fun a b S hS hlength =>
    hcomplete C₀ le_rfl X G.windows G.lattice G.basis H G.diameter G.T a b S
      hmodel G.diameter_ge G.T_pos hS hlength
  rw [← hGT, ← hGh] at hj
  exact finiteSeeds G U H (R j) δ C₀ ct K hk (le_max_right _ _) hj.1 hH hmodel hD hJ
    hd₁ hd₂ hj.2.2.2.1 hj.2.2.2.2 hj.2.2.1 htriangle

end LocalUniformity.SpSeeds

universe v8_closure_2bc0f803918f39b0_u0 v8_closure_2bc0f803918f39b0_u1 v8_closure_2bc0f803918f39b0_u2 v8_closure_2bc0f803918f39b0_u3 v8_closure_2bc0f803918f39b0_u4
theorem _root_.«LocalUniformity».«SpSeeds».«producingSeeds» : _root_.«LocalUniformity».«SpSeedsSpec».«producingSeedsStatement».{v8_closure_2bc0f803918f39b0_u0, v8_closure_2bc0f803918f39b0_u1, v8_closure_2bc0f803918f39b0_u2, v8_closure_2bc0f803918f39b0_u3, v8_closure_2bc0f803918f39b0_u4} :=
  @_root_.«LocalUniformity».«SpSeeds».«producingSeeds_conditional».{v8_closure_2bc0f803918f39b0_u0, v8_closure_2bc0f803918f39b0_u1, v8_closure_2bc0f803918f39b0_u2, v8_closure_2bc0f803918f39b0_u3, v8_closure_2bc0f803918f39b0_u4} (@_root_.«LocalUniformity».«Budget».«logarithmicBudget».{v8_closure_2bc0f803918f39b0_u4})
