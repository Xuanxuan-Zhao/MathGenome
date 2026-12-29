import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOExistence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOStrict
import Batteries.Tactic.OpenPrivate

open private potNonneg from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOExistence

namespace A056.OT.JKO

variable {n : ℕ} {V : E n → ℝ} {τ : ℝ} {m ν : Law n}

lemma admissible_of_step (h : Admissible V τ m) (s : Step V τ m ν) :
    Admissible V τ ν := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro e
    have hl := objective_lowerBound h ν
    rw [objective, e, EReal.add_bot] at hl
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hl)
  · intro e
    have ht : objective V τ m m < ⊤ :=
      lt_top_iff_ne_top.mpr (EReal.add_ne_top (EReal.coe_ne_top _) h.2.2.2.2)
    have hl := (s m).trans_lt ht
    rw [objective, e, EReal.coe_add_top] at hl
    exact lt_irrefl _ hl

theorem unique_step : Spec.unique_step := by
  intro n V τ m h
  obtain ⟨ν, s, hb, ht⟩ := exists_step h
  refine ⟨ν, s, ?_⟩
  intro μ t
  by_contra hn
  have g := admissible_of_step h t
  obtain ⟨σ, _, _, _, hs⟩ := objective_strict h.1 h.2.1 h.2.2.1 m μ ν hn
    g.2.2.2.1 g.2.2.2.2 hb ht (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have he := le_antisymm (t ν) (s μ)
  have bad := (s σ).trans_lt hs
  rw [he, objective, ← EReal.coe_toReal ht hb, ← EReal.coe_add,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff] at bad
  linarith

theorem unique_sequence : Spec.unique_sequence := by
  intro n V τ m h
  let D := {ν : Law n // Admissible V τ ν}
  have ex : ∀ x : D, ∃ y : D, Step V τ x.val y.val := by
    intro x
    obtain ⟨ν, s, _⟩ := exists_step x.property
    exact ⟨⟨ν, admissible_of_step x.property s⟩, s⟩
  choose f hf using ex
  let u : ℕ → D := Nat.rec (motive := fun _ => D) ⟨m, h⟩ (fun _ x => f x)
  refine ⟨fun i => (u i).val, ⟨h, rfl, fun i => hf (u i)⟩, ?_⟩
  intro μ hm
  funext i
  induction i with
  | zero => exact hm.2.1
  | succ i ih =>
    have t := hm.2.2 i
    rw [ih] at t
    exact (unique_step (u i).property).unique t (hf (u i))

theorem energy_estimate : Spec.energy_estimate := by
  intro n V τ m μ h k
  induction k with
  | zero => simpa [action, h.2.1] using h.1
  | succ k ih =>
    have s := h.2.2 k
    have g := admissible_of_step ih.1 s
    refine ⟨g, ?_⟩
    have hs := s (μ k)
    have hz : penalty τ (μ k) (μ k) = 0 := by
      simp [penalty, (wp_eq_zero_iff (μ k) (μ k)).mpr rfl]
    unfold objective at hs
    rw [hz, EReal.coe_zero, zero_add, ← EReal.coe_toReal g.2.2.2.2 g.2.2.2.1,
      ← EReal.coe_toReal ih.1.2.2.2.2 ih.1.2.2.2.1, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hs
    rw [action, Finset.sum_range_succ, add_assoc]
    exact (add_le_add le_rfl hs).trans ih.2

lemma displacement_sq_le (ht : 0 < τ) (μ : ℕ → Law n) (k : ℕ) :
    Wp (μ 0) (μ k) ^ 2 ≤ 2 * (k * τ) * action τ μ k := by
  let d := fun i : ℕ => Wp (μ i) (μ (i + 1))
  have path : Wp (μ 0) (μ k) ≤ ∑ i ∈ Finset.range k, d i := by
    induction k with
    | zero => simp [(wp_eq_zero_iff (μ 0) (μ 0)).mpr rfl]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (wp_triangle _ (μ k) _).trans (add_le_add ih le_rfl)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => (1 : ℝ)) d
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at cs
  refine ((pow_le_pow_left₀ (wp_nonneg _ _) path 2).trans cs).trans_eq ?_
  unfold action penalty
  rw [← Finset.sum_div]
  change (k : ℝ) * (∑ i ∈ Finset.range k, d i ^ 2) =
    2 * (k * τ) * ((∑ i ∈ Finset.range k, d i ^ 2) / (2 * τ))
  field_simp

theorem moment_estimate : Spec.moment_estimate := by
  intro n V τ m μ h k
  have hd := displacement_sq_le h.1.2.2.1 μ k
  rw [h.2.1] at hd
  linarith only [hd, momentBound m (μ k)]

private lemma absorb {T t A F M L U : ℝ} (ht : 0 < T) (hle : t ≤ T) (ha : 0 ≤ A)
    (hm : U ≤ 2 * M + 4 * t * A)
    (he : A + (-(1 / (8 * T)) * U - L) ≤ F) :
    A ≤ 2 * (F + 2 * (1 / (8 * T)) * M + L) := by
  have hm' : U ≤ 2 * M + 4 * T * A := by
    linarith only [hm, mul_le_mul_of_nonneg_right hle ha]
  have hid : 1 / (8 * T) * (4 * T * A) = A / 2 := by field_simp; ring
  linarith only [he, hid, mul_le_mul_of_nonneg_left hm'
    (show 0 ≤ 1 / (8 * T) by positivity)]

theorem uniform_estimates : Spec.uniform_estimates := by
  intro n V τ m μ h T k hk α B
  have ht := h.1.2.2.1
  have ha : 0 ≤ action τ μ k :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by positivity)
  have hn : 0 ≤ T := le_trans (by positivity : 0 ≤ (k : ℝ) * τ) hk
  have hm := moment_estimate h k
  have hb : action τ μ k ≤ B := by
    unfold B
    split
    · next hz =>
        have hk0 : k = 0 := by
          by_contra hne
          have hp : 0 < (k : ℝ) * τ := by positivity
          exact hp.not_ge (hz ▸ hk)
        simp [hk0, action]
    · next hz =>
        have hp := lt_of_le_of_ne hn (Ne.symm hz)
        have hα : 0 < α := by unfold α; positivity
        obtain ⟨g, he⟩ := energy_estimate h k
        have hl := le_add_of_le_of_nonneg (entropy_lowerBound (μ k).law (μ k).2 hα)
          (potNonneg h.1.1 (μ k))
        change _ ≤ freeEnergy V (μ k).law at hl
        rw [← EReal.coe_toReal g.2.2.2.2 g.2.2.2.1, EReal.coe_le_coe_iff] at hl
        exact absorb hp hk ha hm ((add_le_add le_rfl hl).trans he)
  refine ⟨⟨ha, hb⟩, hm.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hb ha (by positivity)

end A056.OT.JKO
