import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalOrthogonality
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InverseCorollary
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Arith
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Circle
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lengths
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PlusSign

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InverseCorollary
open Filter MeasureTheory
open scoped Topology BigOperators

namespace LocalUniformity.LocalOrthogonality

universe u v

private theorem localUniformity_nonneg
    {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (f : ArithmeticSequence) (X H : ℝ) :
    0 ≤ AtomSpec.localUniformity F f X H :=
  integral_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

private theorem distance_diverges (f : ArithmeticSequence)
    (hf : ∀ p : ℕ, p.Prime → f p = -1) (k : ℕ) (X H : ℕ → ℝ)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (Q : ℕ) (C : ℝ) (hQ : 1 ≤ Q) (_hC : 1 ≤ C) (D : ℝ) :
    ∀ᶠ j in atTop, ∀ (ξ : ModelCharacter) (τ : ℝ),
      ξ.character.conductor ≤ Q → |τ| ≤ C * (X j / H j) ^ (k + 1) →
      D < pretentiousDistanceSq f (characterTwist ξ.character τ) (X j) := by
  have hA : 1 ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
  obtain ⟨X₀, hX₀, hplus⟩ :=
    PlusSign.plusSign (Q : ℝ) ((k + 2 : ℕ) : ℝ) (by exact_mod_cast hQ)
      hA 1 Nat.one_pos (D + 1)
  filter_upwards [hX.eventually_ge_atTop X₀, hX.eventually_ge_atTop C,
    hH.eventually_ge_atTop 1] with j hj hCj hHj
  intro ξ τ hcond hτ
  have hXj : 0 ≤ X j := by linarith
  have hHj' : 0 < H j := zero_lt_one.trans_le hHj
  have hratio : X j / H j ≤ X j := (div_le_iff₀ hHj').mpr (by nlinarith)
  have hheight : |τ| ≤ X j ^ ((k + 2 : ℕ) : ℝ) := calc
    |τ| ≤ C * (X j / H j) ^ (k + 1) := hτ
    _ ≤ X j * (X j / H j) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hCj (pow_nonneg (div_nonneg hXj hHj'.le) _)
    _ ≤ X j * X j ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hXj hHj'.le) hratio _) hXj
    _ = X j ^ ((k + 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact (pow_succ' (X j) (k + 1)).symm
  have hlevel : ((ξ.level : ℕ) : ℝ) ≤ Q := by
    exact_mod_cast (ξ.primitive ▸ hcond : (ξ.level : ℕ) ≤ Q)
  have hsum := hplus (X j) hj (ξ.level : ℕ) hlevel ξ.character τ hheight
  have heq :
      (∑ p ∈ (primesUpTo (X j)).filter (fun p => ¬ p ∣ (1 : ℕ)),
        (1 + (characterTwist ξ.character τ p).re) / (p : ℝ)) =
      pretentiousDistanceSq f (characterTwist ξ.character τ) (X j) := by
    have hprime {p : ℕ} (hp : p ∈ primesUpTo (X j)) : p.Prime :=
      (Finset.mem_filter.mp hp).2
    have hfilter :
        (primesUpTo (X j)).filter (fun p => ¬ p ∣ (1 : ℕ)) = primesUpTo (X j) := by
      ext p
      rw [Finset.mem_filter]
      exact ⟨And.left, fun hp => ⟨hp, fun h => (hprime hp).ne_one (Nat.dvd_one.mp h)⟩⟩
    rw [hfilter, pretentiousDistanceSq]
    apply Finset.sum_congr rfl
    intro p hp
    simp [hf p (hprime hp), conjugate, sub_neg_eq_add]
  rw [heq] at hsum
  linarith

private theorem weighted_sequence
    (inverse : InverseCorollarySpec.inverseCorollaryStatement.{u,v})
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F)
    (f : ArithmeticSequence) (hf : OneBounded f) (hm : CoprimeMultiplicative f)
    (hp : ∀ p : ℕ, p.Prime → f p = -1)
    (w : ArithmeticSequence) (hw : BoundedPeriodic w)
    (X H : ℕ → ℝ) (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (had : ∀ᶠ j in atTop, ShortAdmissible (X j) (H j)) :
    Tendsto (fun j => AtomSpec.localUniformity F (fun n => f n * w n)
      (X j) (H j) / (X j * H j)) atTop (𝓝 0) := by
  obtain ⟨_, A, S, W, _, N', M', B', _, π₁, π₂, hdata⟩ := Circle.periodicProduct B F hF w hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hF', _, hcor⟩ := hdata
  let F' : M'.Quotient → ℂ := fun x => F (π₁ x) * AtomSpec.normalizeObservable W A (π₂ x)
  have hlimit := inverse B' F' hF' f hf hm X H hH had (distance_diverges f hp _ X H hX hH)
  have hscaled : Tendsto (fun j => max 1 A *
      (AtomSpec.localUniformity F' f (X j) (H j) / (X j * H j))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := max 1 A)).mul hlimit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
  · filter_upwards [had] with j hj
    exact div_nonneg (localUniformity_nonneg _ _ _ _) (mul_nonneg (hj.1.le.trans hj.2) hj.1.le)
  · filter_upwards [had] with j hj
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((hcor f).2.2 _ _ hj.1 hj.2).2
      (mul_nonneg (hj.1.le.trans hj.2) hj.1.le)

private theorem cutoff_of_sequence {f : ℝ → ℝ → ℝ}
    (hn : ∀ X H, ShortAdmissible X H → 0 ≤ f X H)
    (hs : Lengths.SequenceVanishes 0 f)
    (L : ℝ → ℝ) (hLpos : ∀ X, 0 < L X) (hL : Tendsto L atTop atTop)
    (hLX : ∀ᶠ X in atTop, L X ≤ X) :
    Tendsto (fun X => sSup (f X '' Set.Icc (L X) X)) atTop (𝓝 0) := by
  have hu : Lengths.UniformVanishes 0 f := by
    by_contra hfail
    obtain ⟨ε, hε, X, H, _, _, hX, hH, hbad⟩ := Lengths.bad_lengths 0 f hfail
    have ht := hs X H hX hH (Eventually.of_forall fun j => (hbad j).1)
    obtain ⟨j, hj⟩ := ((tendsto_order.1 ht).2 ε hε).exists
    exact (not_lt_of_ge (hbad j).2) hj
  have hwitness (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ X in atTop, L X ≤ X ∧ ∀ H ∈ Set.Icc (L X) X, f X H ≤ ε := by
    obtain ⟨X₀, H₀, hb⟩ := hu ε hε
    filter_upwards [hLX, eventually_ge_atTop X₀, hL.eventually_ge_atTop H₀] with X hXX hX hH
    refine ⟨hXX, fun H hm => (hb X H hX (hH.trans hm.1) ?_).le⟩
    have hHp := (hLpos X).trans_le hm.1
    exact ⟨⟨hHp, hm.2⟩, hHp.le⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hwitness 1 zero_lt_one] with X hX
    have hx : X ∈ Set.Icc (L X) X := ⟨hX.1, le_rfl⟩
    have hb : BddAbove (f X '' Set.Icc (L X) X) :=
      ⟨1, by rintro _ ⟨H, hH, rfl⟩; exact hX.2 H hH⟩
    exact ha.trans_le ((hn X X ⟨(hLpos X).trans_le hX.1, le_rfl⟩).trans
      (le_csSup hb ⟨X, hx, rfl⟩))
  · intro ε hε
    filter_upwards [hwitness (ε / 2) (half_pos hε)] with X hX
    apply lt_of_le_of_lt _ (half_lt_self hε)
    refine csSup_le ⟨f X X, X, ⟨hX.1, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨H, hH, rfl⟩
    exact hX.2 H hH

theorem periodicLocalOrthogonality_conditional
    (inverse : InverseCorollarySpec.inverseCorollaryStatement.{u,v}) :
    LocalOrthogonalitySpec.periodicLocalOrthogonalityStatement.{u,v} := by
  intro N k d M B F hF wLiouville wMoebius hwLiouville hwMoebius L hLpos hL hLX
  apply cutoff_of_sequence _ _ L hLpos hL hLX
  · intro X H had
    exact div_nonneg (add_nonneg (localUniformity_nonneg _ _ _ _)
      (localUniformity_nonneg _ _ _ _)) (mul_nonneg (had.1.le.trans had.2) had.1.le)
  · intro X H hX hH had
    have had' := had.mono fun _ h => h.1
    have hl := weighted_sequence inverse B F hF liouville Arith.liouville_one_bounded
      (fun m n hm hn _ => Arith.liouville_completely_multiplicative m n hm hn)
      Arith.liouville_prime wLiouville hwLiouville X H hX hH had'
    have hm := weighted_sequence inverse B F hF moebius Arith.moebius_one_bounded
      Arith.moebius_multiplicative Arith.moebius_prime wMoebius hwMoebius X H hX hH had'
    simpa only [← add_div, add_zero] using hl.add hm

theorem localOrthogonality_conditional
    (inverse : InverseCorollarySpec.inverseCorollaryStatement.{u,v}) :
    LocalOrthogonalitySpec.localOrthogonalityStatement.{u,v} := by
  intro N k d M B F hF L hLpos hL hLX
  have hOne : BoundedPeriodic (fun _ => 1) :=
    ⟨⟨1, zero_le_one, by simp⟩, ⟨1, Nat.one_pos, fun _ _ => rfl⟩⟩
  simpa only [mul_one] using
    periodicLocalOrthogonality_conditional inverse B F hF (fun _ => 1) (fun _ => 1)
      hOne hOne L hLpos hL hLX

end LocalUniformity.LocalOrthogonality

universe v8_closure_f53ba8598597c834_u0 v8_closure_f53ba8598597c834_u1
theorem _root_.«LocalUniformity».«LocalOrthogonality».«localOrthogonality» : _root_.«LocalUniformity».«LocalOrthogonalitySpec».«localOrthogonalityStatement».{v8_closure_f53ba8598597c834_u0, v8_closure_f53ba8598597c834_u1} :=
  @_root_.«LocalUniformity».«LocalOrthogonality».«localOrthogonality_conditional».{v8_closure_f53ba8598597c834_u0, v8_closure_f53ba8598597c834_u1} (@_root_.«LocalUniformity».«InverseCorollary».«inverseCorollary».{v8_closure_f53ba8598597c834_u0, v8_closure_f53ba8598597c834_u1})
theorem _root_.«LocalUniformity».«LocalOrthogonality».«periodicLocalOrthogonality» : _root_.«LocalUniformity».«LocalOrthogonalitySpec».«periodicLocalOrthogonalityStatement».{v8_closure_f53ba8598597c834_u0, v8_closure_f53ba8598597c834_u1} :=
  @_root_.«LocalUniformity».«LocalOrthogonality».«periodicLocalOrthogonality_conditional».{v8_closure_f53ba8598597c834_u0, v8_closure_f53ba8598597c834_u1} (@_root_.«LocalUniformity».«InverseCorollary».«inverseCorollary».{v8_closure_f53ba8598597c834_u0, v8_closure_f53ba8598597c834_u1})
