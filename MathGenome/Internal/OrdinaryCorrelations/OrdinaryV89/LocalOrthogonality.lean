import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalOrthogonality
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalInversePeriodic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DistanceHeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalInversePeriodic
open Filter MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.LocalOrthogonality

open LocalUniformity (NilpotentLieGroup FilteredNilmanifold AdaptedIntegralBasis
  ModelCharacter ShortAdmissible)
open LocalUniformity.AtomSpec (localUniformity IsFixedObservable)
open LocalOrthogonalitySpec

universe u v

/-- At polynomial height the distances eventually exceed any fixed bound,
simultaneously for all primitive characters of bounded conductor. -/
private theorem eventually_large_distance (b : ArithmeticSequence)
    (hb : OneBounded b) (hD : D b) (k Q : ℕ) (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ ξ : ModelCharacter, ξ.character.conductor ≤ Q →
      ∀ t : ℝ, |t| ≤ X ^ ((k + 2 : ℕ) : ℝ) →
        R < pretentiousDistanceSq b (characterTwist ξ.character t) X := by
  have h := (dAtHeight_iff_uniform ((k + 2 : ℕ) : ℝ) b).mp
    ((DistanceHeights.heightInvariant b hb _ (by exact_mod_cast (show 1 ≤ k + 2 by omega))).mp hD)
  have hfinite : ∀ᶠ X : ℝ in atTop, ∀ q : Fin (Q + 1), ∀ hq : NeZero (q : ℕ),
      ∀ χ : DirichletCharacter ℂ (q : ℕ), ∀ t : ℝ, |t| ≤ X ^ ((k + 2 : ℕ) : ℝ) →
        R + 1 ≤ pretentiousDistanceSq b (characterTwist χ t) X := by
    apply eventually_all.2
    intro q
    by_cases hq : (q : ℕ) = 0
    · exact Eventually.of_forall fun _ hz => by
        let := hz
        exact (NeZero.ne (q : ℕ) hq).elim
    · let : NeZero (q : ℕ) := ⟨hq⟩
      have hq' : ∀ᶠ X : ℝ in atTop, ∀ χ : DirichletCharacter ℂ (q : ℕ),
          ∀ t : ℝ, |t| ≤ X ^ ((k + 2 : ℕ) : ℝ) →
            R + 1 ≤ pretentiousDistanceSq b (characterTwist χ t) X :=
        eventually_all.2 fun χ => h (q : ℕ) χ (R + 1)
      exact hq'.mono fun _ hX _ => hX
  filter_upwards [hfinite] with X hX ξ hξ t ht
  have hlevel : (ξ.level : ℕ) ≤ Q := ξ.primitive ▸ hξ
  have hd := hX ⟨ξ.level, Nat.lt_succ_of_le hlevel⟩ inferInstance ξ.character t ht
  linarith

private theorem cancellation_of_inverse
    {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (b a : ArithmeticSequence)
    (hb : OneBounded b) (hD : D b)
    (inverse : ∀ η : ℝ, 0 < η →
      ∃ (X₀ H₀ : ℝ) (Q : ℕ) (R C : ℝ),
        ∀ X H : ℝ, X₀ ≤ X → H₀ ≤ H → H ≤ X →
          η * X * H ≤ localUniformity F a X H →
          ∃ (ξ : ModelCharacter) (τ : ℝ), ξ.character.conductor ≤ Q ∧
            pretentiousDistanceSq b (characterTwist ξ.character τ) X ≤ R ∧
            |τ| ≤ C * (X / H) ^ (k + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₁ H₁ : ℝ, 1 ≤ H₁ ∧
      ∀ X H : ℝ, X₁ ≤ X → H₁ ≤ H → H ≤ X →
        localUniformity F a X H / (X * H) < ε := by
  intro ε hε
  obtain ⟨X₀, H₀, Q, R, C, hinverse⟩ := inverse ε hε
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.1 (eventually_large_distance b hb hD k Q R)
  refine ⟨max (max X₀ X₂) C, max 1 H₀, le_max_left .., ?_⟩
  intro X H hX hH hHX
  have hH₁ : 1 ≤ H := (le_max_left ..).trans hH
  have hHpos : 0 < H := zero_lt_one.trans_le hH₁
  have hXpos : 0 < X := hHpos.trans_le hHX
  by_contra! hbad
  have htrigger : ε * X * H ≤ localUniformity F a X H := by
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hXpos hHpos)).mp hbad
  obtain ⟨ξ, τ, hξ, hdist, hτ⟩ := hinverse X H
    ((le_max_left X₀ X₂).trans ((le_max_left ..).trans hX))
    ((le_max_right ..).trans hH) hHX htrigger
  have hratio : X / H ≤ X :=
    div_le_self hXpos.le hH₁
  have hn : 0 ≤ X / H := div_nonneg hXpos.le hHpos.le
  have hheight : |τ| ≤ X ^ ((k + 2 : ℕ) : ℝ) := calc
    |τ| ≤ C * (X / H) ^ (k + 1) := hτ
    _ ≤ X * (X / H) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right ((le_max_right ..).trans hX) (pow_nonneg hn _)
    _ ≤ X * X ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hratio _) hXpos.le
    _ = X ^ ((k + 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact (pow_succ' X (k + 1)).symm
  exact (not_lt_of_ge hdist) (hX₂ X ((le_max_right X₀ X₂).trans
    ((le_max_left ..).trans hX)) ξ hξ τ hheight)

private theorem local_cancel
    (inverse : LocalInverseSpec.originalTwistStatement.{u,v})
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : IsFixedObservable B F)
    (b : ArithmeticSequence) (hb : OneBounded b) (hm : Multiplicative b) (hD : D b) :
    ∀ ε : ℝ, 0 < ε → ∃ X₁ H₁ : ℝ, 1 ≤ H₁ ∧
      ∀ X H : ℝ, X₁ ≤ X → H₁ ≤ H → H ≤ X →
        localUniformity F b X H / (X * H) < ε := by
  apply cancellation_of_inverse F b b hb hD
  intro η hη
  obtain ⟨X₀, H₀, Q, R, C, c, _, _, _, _, _, _, h⟩ :=
    inverse B F hF η hη
  refine ⟨X₀, H₀, Q, R, C, fun X H hX hH hHX hlarge => ?_⟩
  obtain ⟨ξ, τ, hξ, hr, ht, _, _⟩ := h X H b hX hH hHX hb hm.2 hlarge
  exact ⟨ξ, τ, hξ, hr, ht⟩

private theorem local_nonneg
    {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (a : ArithmeticSequence) (X H : ℝ)
    (hH : 0 ≤ H) (hHX : H ≤ X) :
    0 ≤ localUniformity F a X H / (X * H) :=
  div_nonneg (integral_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (mul_nonneg (hH.trans hHX) hH)

private theorem uniform_above_cutoff {f : ℝ → ℝ → ℝ}
    (hn : ∀ X H, 0 ≤ H → H ≤ X → 0 ≤ f X H)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ X₁ H₁ : ℝ, 1 ≤ H₁ ∧
      ∀ X H : ℝ, X₁ ≤ X → H₁ ≤ H → H ≤ X → f X H < ε)
    (L : ℝ → ℝ) (hL : Tendsto L atTop atTop) (hLX : ∀ᶠ X in atTop, L X ≤ X) :
    Tendsto (fun X => sSup (f X '' Set.Icc (L X) X)) atTop (𝓝 0) := by
  have hbound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ X in atTop, L X ≤ X ∧ 0 ≤ X ∧
        ∀ H ∈ Set.Icc (L X) X, f X H ≤ ε := by
    obtain ⟨X₁, H₁, hH₁, hsmall⟩ := hs ε hε
    filter_upwards [hLX, eventually_ge_atTop X₁, hL.eventually_ge_atTop H₁] with X hx hX hH
    exact ⟨hx, (zero_le_one.trans hH₁).trans (hH.trans hx),
      fun H h => (hsmall X H hX (hH.trans h.1) h.2).le⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hbound 1 zero_lt_one] with X hX
    have hb : BddAbove (f X '' Set.Icc (L X) X) :=
      ⟨1, by rintro _ ⟨H, hH, rfl⟩; exact hX.2.2 H hH⟩
    exact ha.trans_le ((hn X X hX.2.1 le_rfl).trans
      (le_csSup hb ⟨X, ⟨hX.1, le_rfl⟩, rfl⟩))
  · intro ε hε
    filter_upwards [hbound (ε / 2) (half_pos hε)] with X hX
    apply lt_of_le_of_lt _ (half_lt_self hε)
    refine csSup_le ⟨f X X, X, ⟨hX.1, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨H, hH, rfl⟩
    exact hX.2.2 H hH

theorem localOrthogonality_conditional.{a,b}
    (inverse : LocalInverseSpec.originalTwistStatement.{a,b}) :
    localOrthogonalityStatement.{a,b} := by
  intro b hb hm hD N k d M B F hF L hL hLX
  exact uniform_above_cutoff (local_nonneg F b)
    (local_cancel inverse B F hF b hb hm hD) L hL hLX

theorem periodicLocalOrthogonality_conditional.{a,b}
    (inverse : LocalInversePeriodicSpec.periodicTwistStatement.{a,b}) :
    periodicLocalOrthogonalityStatement.{a,b} := by
  intro b hb hm hD N k d M B F hF w hw L hL hLX
  apply uniform_above_cutoff (local_nonneg F (fun n => b n * w n)) _ L hL hLX
  apply cancellation_of_inverse F b (fun n => b n * w n) hb hD
  intro η hη
  obtain ⟨X₀, H₀, Q, R, C, c, _, _, _, _, _, _, h⟩ :=
    inverse B F hF w hw η hη
  refine ⟨X₀, H₀, Q, R, C, fun X H hX hH hHX hlarge => ?_⟩
  obtain ⟨ξ, τ, hξ, hr, ht, _, _⟩ := h X H b hX hH hHX hb hm.2 hlarge
  exact ⟨ξ, τ, hξ, hr, ht⟩

theorem distanceImpliesUniformity_conditional
    (inverse : LocalInverseSpec.originalTwistStatement.{0,0}) :
    distanceImpliesUniformityStatement := by
  classical
  intro b hb hm hD
  apply (ordinaryLocalUniformity_iff b).2
  intro s hs ε hε
  by_contra! hbad
  have hex (j : ℕ) : ∃ (X : ℝ) (m : ℕ), (j : ℝ) + 1 ≤ X ∧ j + 1 ≤ m ∧
      (m : ℝ) ≤ X ∧ ε ≤ |dyadicCubeAverage s m b X| := by
    obtain ⟨X, m, hX, hm, hmx, hbad⟩ := hbad ((j : ℝ) + 1) (j + 1) (by omega)
    exact ⟨X, m, hX, hm, hmx, hbad⟩
  choose X m hX hm' hmx hbad' using hex
  have hmpos j : 0 < m j := (Nat.zero_lt_succ j).trans_le (hm' j)
  have hXone j : 1 ≤ X j := by linarith [hX j, Nat.cast_nonneg (α := ℝ) j]
  have hXt : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith [hX j]) tendsto_natCast_atTop_atTop
  have hmt : Tendsto (fun j => (m j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (Nat.le_succ j).trans (hm' j)
  have had : ∀ j, ShortAdmissible (X j) (m j) :=
    fun j => ⟨by exact_mod_cast hmpos j, hmx j⟩
  have hmean := LocalUniformity.LocalInverse.meanGowers s hs (fun _ => b) X
    (fun j => (m j : ℝ)) (fun _ n hn => (hb n hn).trans (by norm_num))
    hXt hmt (Eventually.of_forall had) ?_
  · have herr : Tendsto (fun j => (2 : ℝ) / X j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hXt
    obtain ⟨j, hjmean, hjerr⟩ :=
      (((Metric.tendsto_nhds.1 hmean) (ε / 2) (half_pos hε)).and
        ((tendsto_order.1 herr).2 (ε / 2) (half_pos hε))).exists
    let I : ℝ := ∫ x in Set.Icc (X j) (2 * X j),
      LocalUniformity.CubeSpec.intervalGowers s ⟨x, m j⟩ (zeroExtend b)
    let S : ℝ := ∑ n ∈ Finset.Ioc ⌊X j⌋₊ ⌊2 * X j⌋₊, A s (m j) b n
    have hclose : |I - S| ≤ 2 := by
      dsimp only [I, S]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hXone j])]
      exact CubeIntervals.realIntegral s (m j) b hs (hmpos j) hb (X j) (hXone j)
    have hI : |I / X j| < ε / 2 := by
      simpa only [dist_zero_right, Real.norm_eq_abs, I] using hjmean
    have hpos : 0 < X j := zero_lt_one.trans_le (hXone j)
    have hdiff : |S / X j - I / X j| ≤ 2 / X j := by
      rw [← sub_div, abs_div, abs_of_pos hpos, abs_sub_comm S I]
      exact div_le_div_of_nonneg_right hclose hpos.le
    have hS : |S / X j| < ε := calc
      |S / X j| ≤ |S / X j - I / X j| + |I / X j| := by
        simpa only [sub_add_cancel] using
          (abs_add_le (S / X j - I / X j) (I / X j))
      _ < ε := by linarith
    exact (not_lt_of_ge (hbad' j)) hS
  · intro k _ N M d B F hF
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun j =>
        ha.trans_le (local_nonneg F b _ _ (had j).1.le (had j).2)
    · intro δ hδ
      obtain ⟨X₁, H₁, _, hsmall⟩ := local_cancel inverse B F hF b hb hm hD δ hδ
      filter_upwards [hXt.eventually_ge_atTop X₁, hmt.eventually_ge_atTop H₁] with j hXj hHj
      exact hsmall (X j) (m j) hXj hHj (hmx j)

end OrdinaryV89.LocalOrthogonality

universe v8_closure_6f7043ad5c5bc4f1_u0 v8_closure_6f7043ad5c5bc4f1_u1
theorem _root_.«OrdinaryV89».«LocalOrthogonality».«distanceImpliesUniformity» : _root_.«OrdinaryV89».«LocalOrthogonalitySpec».«distanceImpliesUniformityStatement» :=
  @_root_.«OrdinaryV89».«LocalOrthogonality».«distanceImpliesUniformity_conditional» (@_root_.«OrdinaryV89».«LocalInverse».«originalTwist».{0, 0})
theorem _root_.«OrdinaryV89».«LocalOrthogonality».«localOrthogonality» : _root_.«OrdinaryV89».«LocalOrthogonalitySpec».«localOrthogonalityStatement».{v8_closure_6f7043ad5c5bc4f1_u0, v8_closure_6f7043ad5c5bc4f1_u1} :=
  @_root_.«OrdinaryV89».«LocalOrthogonality».«localOrthogonality_conditional».{v8_closure_6f7043ad5c5bc4f1_u0, v8_closure_6f7043ad5c5bc4f1_u1} (@_root_.«OrdinaryV89».«LocalInverse».«originalTwist».{v8_closure_6f7043ad5c5bc4f1_u0, v8_closure_6f7043ad5c5bc4f1_u1})
theorem _root_.«OrdinaryV89».«LocalOrthogonality».«periodicLocalOrthogonality» : _root_.«OrdinaryV89».«LocalOrthogonalitySpec».«periodicLocalOrthogonalityStatement».{v8_closure_6f7043ad5c5bc4f1_u0, v8_closure_6f7043ad5c5bc4f1_u1} :=
  @_root_.«OrdinaryV89».«LocalOrthogonality».«periodicLocalOrthogonality_conditional».{v8_closure_6f7043ad5c5bc4f1_u0, v8_closure_6f7043ad5c5bc4f1_u1} (@_root_.«OrdinaryV89».«LocalInversePeriodic».«periodicTwist».{v8_closure_6f7043ad5c5bc4f1_u0, v8_closure_6f7043ad5c5bc4f1_u1})
