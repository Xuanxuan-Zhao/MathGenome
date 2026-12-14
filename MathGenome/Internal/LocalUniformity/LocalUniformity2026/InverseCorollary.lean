import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InverseCorollary
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MultiplicativeInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lengths
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MultiplicativeInverse
open Filter MeasureTheory
open scoped Topology

namespace LocalUniformity.InverseCorollary

theorem inverseCorollary_conditional.{u,v}
    (inverse : MultiplicativeInverseSpec.inverseTheoremStatement.{u,v}) :
    InverseCorollarySpec.inverseCorollaryStatement.{u,v} := by
  intro N k d M B F hF f hf hmul X H hH had hdist
  let r (j : ℕ) := AtomSpec.localUniformity F f (X j) (H j) / (X j * H j)
  have hr : ∀ᶠ j in atTop, 0 ≤ r j := had.mono fun j hj => by
    have hU : 0 ≤ AtomSpec.localUniformity F f (X j) (H j) :=
      integral_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
    exact div_nonneg hU (mul_nonneg (hj.1.le.trans hj.2) hj.1.le)
  change Tendsto r atTop (𝓝 0)
  by_contra hn
  obtain ⟨η, hη, s, hs, hbad⟩ := Lengths.bad_subsequence r hr hn
  obtain ⟨X₀, H₀, Q, D, C, _, _, hQ, _, _, hmodel⟩ := inverse B F hF η hη
  have hX : Tendsto X atTop atTop := tendsto_atTop.2 fun b =>
    ((hH.eventually_ge_atTop b).and had).mono fun _ h => h.1.trans h.2.2
  have hfar := hdist Q (max 1 C) (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hQ))
    (le_max_left _ _) D
  have htail : ∀ᶠ j in atTop,
      X₀ ≤ X j ∧ H₀ ≤ H j ∧ ShortAdmissible (X j) (H j) ∧
        ∀ (ξ : ModelCharacter) (τ : ℝ), ξ.character.conductor ≤ Q →
          |τ| ≤ max 1 C * (X j / H j) ^ (k + 1) →
          D < pretentiousDistanceSq f (characterTwist ξ.character τ) (X j) := by
    filter_upwards [hX.eventually_ge_atTop X₀, hH.eventually_ge_atTop H₀, had, hfar]
      with j hx hh ha hd
    exact ⟨hx, hh, ha, hd⟩
  obtain ⟨j, hx, hh, ha, hd⟩ := (hs.tendsto_atTop.eventually htail).exists
  have hprod : 0 < X (s j) * H (s j) := mul_pos (ha.1.trans_le ha.2) ha.1
  have hcorr : η * X (s j) * H (s j) ≤ AtomSpec.localUniformity F f (X (s j)) (H (s j)) := by
    rw [mul_assoc]
    exact (le_div_iff₀ hprod).mp (hbad j)
  obtain ⟨ξ, τ, hξ, hD, hτ⟩ := hmodel (X (s j)) (H (s j)) f hx hh ha.2 hf hmul hcorr
  have hpow : 0 ≤ (X (s j) / H (s j)) ^ (k + 1) :=
    pow_nonneg (div_nonneg (ha.1.le.trans ha.2) ha.1.le) _
  exact (not_lt_of_ge hD) (hd ξ τ hξ
    (hτ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)))

private theorem constantLocalCorrelation.{u,v}
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) {x H : ℝ} (hx : 0 ≤ x) :
    AtomSpec.localCorrelation (M := M) (fun _ => 1) (fun _ => 1) x H =
      ((ShortInterval.mk x H).integers.card : ℝ) := by
  have : Nonempty M.AdaptedPolynomial := by
    refine ⟨⟨fun _ => 0, fun i => ?_⟩⟩
    obtain ⟨j, _, hj⟩ := B.adapted_tail i
    change (0 : N.Algebra) ∈ M.lieLayer i
    rw [hj]
    exact Submodule.zero_mem _
  have hs (n : ℤ) (hn : n ∈ (ShortInterval.mk x H).integers) :
      zeroExtend (fun _ => 1) n = 1 := by
    have hfloor : 0 ≤ Int.floor x := Int.le_floor.mpr (by simpa using hx)
    exact ite_eq_left (hfloor.trans_lt (Finset.mem_Ioc.mp hn).1)
  have hsum (g : M.AdaptedPolynomial) :
      (∑ n ∈ (ShortInterval.mk x H).integers,
        zeroExtend (fun _ => 1) n * AtomSpec.nilsequence (fun _ => 1) g n) =
      ((ShortInterval.mk x H).integers.card : ℂ) := by
    calc
      _ = ∑ _n ∈ (ShortInterval.mk x H).integers, (1 : ℂ) :=
        Finset.sum_congr rfl fun n hn => by simp [AtomSpec.nilsequence, hs n hn]
      _ = _ := by simp
  simp only [AtomSpec.localCorrelation, hsum, Complex.norm_natCast, ciSup_const]

private theorem constantNormalizedEstimate.{u,v}
    {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) {X H : ℝ} (had : ShortAdmissible X H) :
    |AtomSpec.localUniformity (M := M) (fun _ => 1) (fun _ => 1) X H / (X * H) - 1|
      ≤ 1 / H := by
  let s := Set.Icc X (2 * X)
  let g (x : ℝ) : ℝ := ((ShortInterval.mk x H).integers.card : ℝ)
  have hX : 0 < X := had.1.trans_le had.2
  have hcard (x : ℝ) : |g x - H| < 1 := Lengths.interval_card ⟨x, H⟩ had.1.le
  have hg (x : ℝ) : g x = (Int.floor (x + H) : ℝ) - (Int.floor x : ℝ) := by
    have he := Int.card_Ioc_of_le (a := Int.floor x) (b := Int.floor (x + H))
      (Int.floor_mono (le_add_of_nonneg_right had.1.le))
    change ((Finset.Ioc (Int.floor x) (Int.floor (x + H))).card : ℝ) = _
    exact_mod_cast he
  have hmeas : Measurable g := by
    rw [show g = (fun x => (Int.floor (x + H) : ℝ) - (Int.floor x : ℝ)) from funext hg]
    have hcast : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
    exact (hcast.comp ((measurable_id.add_const H).floor)).sub
      (hcast.comp Int.measurable_floor)
  have hvol : volume s = ENNReal.ofReal X := by
    simp only [s, Real.volume_Icc, two_mul, add_sub_cancel_right]
  have hreal : volume.real s = X := by
    simp [Measure.real, hvol, ENNReal.toReal_ofReal hX.le]
  have hfinite : volume s < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have hgint : IntegrableOn g s := by
    apply Measure.integrableOn_of_bounded hfinite.ne hmeas.aestronglyMeasurable (M := H + 1)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g x by exact Nat.cast_nonneg _)]
      linarith [(abs_lt.mp (hcard x)).2]
  have herror : |(∫ x in s, g x - H)| ≤ X := by
    simpa only [Real.norm_eq_abs, hreal, one_mul] using
      (norm_setIntegral_le_of_norm_le_const_ae (f := fun x => g x - H) hfinite
        (Eventually.of_forall fun x => (hcard x).le))
  have hconst : (∫ _ in s, H) = X * H := by
    rw [setIntegral_const, hreal, smul_eq_mul]
  have hU : AtomSpec.localUniformity (M := M) (fun _ => 1) (fun _ => 1) X H =
      ∫ x in s, g x := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact constantLocalCorrelation B (hX.le.trans hx.1)
  have hsub : |AtomSpec.localUniformity (M := M) (fun _ => 1) (fun _ => 1) X H - X * H|
      ≤ X := by
    rwa [integral_sub hgint (integrable_const H), hconst, ← hU] at herror
  have hp : 0 < X * H := mul_pos hX had.1
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp]
  calc
    _ ≤ X / (X * H) := div_le_div_of_nonneg_right hsub hp.le
    _ = 1 / H := by field_simp

theorem constantCorrelation_conditional.{u,v} :
    InverseCorollarySpec.constantCorrelationStatement.{u,v} := by
  intro N k d M B hk
  refine ⟨by intro n hn; simp, by intro m n hm hn hmn; simp,
    ⟨hk, ⟨0, le_rfl, by simp⟩, by simp⟩,
    fun X H had => constantNormalizedEstimate B had, ?_⟩
  intro X H hH had
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun j => 1 / H j) (Eventually.of_forall fun _ => dist_nonneg)
    (had.mono fun j hj => ?_) ?_
  · rw [Real.dist_eq]
    exact constantNormalizedEstimate B hj
  · simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hH)

end LocalUniformity.InverseCorollary

universe v8_closure_782ccac353e711e1_u0 v8_closure_782ccac353e711e1_u1
theorem _root_.«LocalUniformity».«InverseCorollary».«constantCorrelation» : _root_.«LocalUniformity».«InverseCorollarySpec».«constantCorrelationStatement».{v8_closure_782ccac353e711e1_u0, v8_closure_782ccac353e711e1_u1} :=
  @_root_.«LocalUniformity».«InverseCorollary».«constantCorrelation_conditional».{v8_closure_782ccac353e711e1_u0, v8_closure_782ccac353e711e1_u1}
theorem _root_.«LocalUniformity».«InverseCorollary».«inverseCorollary» : _root_.«LocalUniformity».«InverseCorollarySpec».«inverseCorollaryStatement».{v8_closure_782ccac353e711e1_u0, v8_closure_782ccac353e711e1_u1} :=
  @_root_.«LocalUniformity».«InverseCorollary».«inverseCorollary_conditional».{v8_closure_782ccac353e711e1_u0, v8_closure_782ccac353e711e1_u1} (@_root_.«LocalUniformity».«MultiplicativeInverse».«inverseTheorem».{v8_closure_782ccac353e711e1_u0, v8_closure_782ccac353e711e1_u1})
