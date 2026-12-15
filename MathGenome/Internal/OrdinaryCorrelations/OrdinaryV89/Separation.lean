import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Separation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SeparateLow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SeparateHigh

open Filter Finset LocalUniformity
open scoped BigOperators ComplexConjugate

namespace OrdinaryV89.Separation

noncomputable section

private theorem twist_norm_on_rough_prime {X : ℝ} {a : ModelPair}
    (ha : ModelSpec.AdmissiblePair X a) {p : ℕ} (hp : p.Prime)
    (hRp : modelCutoff X < (p : ℝ)) :
    ‖characterTwist a.xi.character a.tau p‖ = 1 := by
  have hR : 1 ≤ modelCutoff X := Real.one_le_exp (sq_nonneg _)
  have hq : (a.xi.level : ℝ) ≤ Real.sqrt (modelCutoff X) := by
    simpa only [(DirichletCharacter.isPrimitive_def _).mp a.xi.primitive] using ha.1
  have hqp : (a.xi.level : ℕ) < p := by
    exact_mod_cast (hq.trans (Real.sqrt_le_self_iff.mpr (Or.inr hR))).trans_lt hRp
  have hc := Nat.coprime_of_lt_prime a.xi.level.ne_zero hqp hp
  have hu : IsUnit (p : ZMod (a.xi.level : ℕ)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hc
  have hn : ‖characterSequence a.xi.character p‖ = 1 := by
    change ‖a.xi.character (p : ZMod (a.xi.level : ℕ))‖ = 1
    rw [← hu.unit_spec]
    exact a.xi.character.unit_norm_eq_one hu.unit
  change ‖characterSequence a.xi.character p * archimedeanTwist a.tau p‖ = 1
  rw [norm_mul, hn, one_mul, archimedeanTwist, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem conjugate_twist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) :
    conjugate (characterTwist χ t n) =
      conjugate (characterSequence χ n) * archimedeanTwist (-t) n := by
  change conj (characterSequence χ n * Complex.exp _) =
    conj (characterSequence χ n) * _
  rw [map_mul, ← Complex.exp_conj]
  simp only [archimedeanTwist, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem unit_defect_triangle (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ ≤ 1) :
    1 - (u * conjugate v).re ≤
      2 * ((1 - (w * conjugate u).re) + (1 - (w * conjugate v).re)) := by
  have ht : ‖u - v‖ ≤ ‖w - u‖ + ‖w - v‖ := by
    simpa only [dist_eq_norm, norm_sub_rev u w] using dist_triangle u w v
  have hsq : ‖u - v‖ ^ 2 ≤ (‖w - u‖ + ‖w - v‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
  have hw' : ‖w‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hw
  have hsum : ‖u - v‖ ^ 2 ≤ 2 * (‖w - u‖ ^ 2 + ‖w - v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖w - u‖ - ‖w - v‖)]
  simp only [Complex.sq_norm, Complex.normSq_sub] at hsum
  simp only [Complex.normSq_eq_norm_sq, hu, hv] at hsum
  change 1 - (u * conj v).re ≤ 2 * ((1 - (w * conj u).re) + (1 - (w * conj v).re))
  nlinarith

private theorem rough_defect_triangle {X : ℝ} {a b : ModelPair}
    (ha : ModelSpec.AdmissiblePair X a) (hb : ModelSpec.AdmissiblePair X b)
    {f : ArithmeticSequence} (hf : OneBounded f) :
    roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
        b.xi.character b.tau ≤
      2 * (roughDistanceSq X (modelCutoff X) f a.xi.character a.tau +
        roughDistanceSq X (modelCutoff X) f b.xi.character b.tau) := by
  unfold roughDistanceSq
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpX, hRp⟩ := mem_filter.mp hp
  have hp' := ((LocalUniformity.mem_primesUpTo X p).mp hpX).1
  have h := unit_defect_triangle (characterTwist a.xi.character a.tau p)
    (characterTwist b.xi.character b.tau p) (f p)
    (twist_norm_on_rough_prime ha hp' hRp) (twist_norm_on_rough_prime hb hp' hRp)
    (hf p hp'.pos)
  simp only [conjugate_twist, ← mul_assoc] at h
  have hdiv := div_le_div_of_nonneg_right h (Nat.cast_nonneg p : 0 ≤ (p : ℝ))
  simpa only [add_div, mul_div_assoc] using hdiv

theorem separation : SeparationSpec.separationStatement := by
  obtain ⟨δ, hδ, hδmax, hlow⟩ := SeparateLow.separation
  obtain ⟨c, hc, hhigh⟩ := SeparateHigh.separate_high
  let γ := min δ (c / 20)
  have hγ : 0 < γ := lt_min hδ (by positivity)
  have hγδ : γ ≤ δ := min_le_left _ _
  have hγc : 20 * γ ≤ c := by
    have : γ ≤ c / 20 := min_le_right _ _
    linarith
  refine ⟨γ, hγ, hγδ.trans_lt hδmax, ?_⟩
  have hl : Tendsto modelLogLog atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hlow, hhigh, hl.eventually_gt_atTop 0] with X hlo hhi hlog a b ha hb
  have hsep (hs : a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) :
      20 * γ * modelLogLog X ≤
        roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
          b.xi.character b.tau := by
    by_cases h : |a.tau - b.tau| ≤ Real.exp (modelLog X ^ (1 / 3 : ℝ))
    · exact (mul_le_mul_of_nonneg_right (by linarith [hγδ]) hlog.le).trans
        (hlo a b ⟨ha, hb, hs, h⟩)
    · exact (mul_le_mul_of_nonneg_right hγc hlog.le).trans
        (hhi a b ha hb (lt_of_not_ge h))
  refine ⟨hsep, ?_⟩
  intro f hf hfa hfb
  have hclose := rough_defect_triangle ha hb hf
  have h8 : roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
      b.xi.character b.tau ≤ 8 * γ * modelLogLog X := by linarith
  have hn : ¬ (a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) := by
    intro hs
    have hpos := mul_pos hγ hlog
    linarith [hsep hs]
  exact ⟨h8, not_not.mp (fun h => hn (Or.inl h)), lt_of_not_ge (fun h => hn (Or.inr h))⟩

theorem companionSeparation : SeparationSpec.companionSeparationStatement := by
  obtain ⟨γ, hγ, hγmax, h⟩ := separation
  refine ⟨γ, hγ, hγmax, ?_⟩
  filter_upwards [h] with X hX q₁ q₂ _ _ ψ₁ ψ₂ hψ₁ hψ₂ hq₁ hq₂ v₁ v₂ hv₁ hv₂
  let a : ModelPair := ⟨⟨⟨q₁, Nat.pos_of_ne_zero (NeZero.ne q₁)⟩, ψ₁, hψ₁⟩, v₁⟩
  let b : ModelPair := ⟨⟨⟨q₂, Nat.pos_of_ne_zero (NeZero.ne q₂)⟩, ψ₂, hψ₂⟩, v₂⟩
  let forget (ξ : ModelCharacter) : Σ q : ℕ, DirichletCharacter ℂ q :=
    ⟨ξ.level, ξ.character⟩
  obtain ⟨hsep, hclose⟩ := hX a b ⟨hq₁, hv₁⟩ ⟨hq₂, hv₂⟩
  constructor
  · rintro (hneq | hfreq)
    · exact hsep (Or.inl (fun heq => hneq (congrArg forget heq)))
    · exact hsep (Or.inr hfreq)
  · intro f hf _ hfa hfb
    obtain ⟨_, hξ, hfreq⟩ := hclose f hf hfa hfb
    exact ⟨congrArg forget hξ, hfreq⟩

end

end OrdinaryV89.Separation
