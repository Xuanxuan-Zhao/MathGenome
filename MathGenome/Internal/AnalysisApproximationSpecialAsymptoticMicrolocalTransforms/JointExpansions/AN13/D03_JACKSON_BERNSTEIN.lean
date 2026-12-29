import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D03_ERROR_NORM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.KSampling
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D03_GEOMETRIC_HARDY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.BernsteinToK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D03_JACKSON_BERNSTEIN
import Batteries.Tactic.OpenPrivate

open scoped ENNReal NNReal
noncomputable section
namespace JointExpansions.AN13
open private shifted_bound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D03_ERROR_NORM

private def past (ρ : ℝ≥0∞) (b : ℕ → ℝ≥0∞) (k : ℕ) :=
  ∑' l : ℕ, ρ ^ l * (if l ≤ k then b (k-l) else 0)

private lemma decay (d : ℝ) (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) * d))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-d)) ^ n := by
  rw [show -((n : ℝ) * d) = -d * n by ring, Real.rpow_mul_natCast (by norm_num),
    ENNReal.ofReal_pow (by positivity)]

private lemma past_bound (d N : ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (k : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * d)) * N +
      ∑ m ∈ Finset.range k, (2 : ℝ) ^ (-(((k : ℝ) - (m + 1 : ℝ)) * d)) * a m) ≤
    past (ENNReal.ofReal ((2 : ℝ) ^ (-d)))
      (Nat.casesOn · (ENNReal.ofReal N) (fun j => ENNReal.ofReal (a j))) k := by
  unfold past
  refine ENNReal.ofReal_add_le.trans (le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (k+1))))
  rw [Finset.sum_range_succ, add_comm, if_pos le_rfl, Nat.sub_self,
    ENNReal.ofReal_mul (by positivity), decay]
  apply add_le_add_left
  rw [← Finset.sum_range_reflect (fun l => ENNReal.ofReal ((2 : ℝ) ^ (-d)) ^ l *
    (if l ≤ k then Nat.casesOn (motive := fun _ => ℝ≥0∞) (k-l) (ENNReal.ofReal N)
      (fun j => ENNReal.ofReal (a j)) else 0)) k]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity) (ha j))]
  apply Finset.sum_le_sum
  intro m hm
  have h := Finset.mem_range.mp hm
  rw [if_pos (by omega), show k - (k - 1 - m) = m+1 by omega,
    ENNReal.ofReal_mul (by positivity), ← decay,
    show ((k - 1 - m : ℕ) : ℝ) = k - (m + 1 : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring]

universe u v w
variable {𝕜 : Type u} [RCLike 𝕜]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : Scheme 𝕜 X) (i : InterpolationInclusion 𝕜 Y X)

theorem jacksonToK (r J : ℝ)
    (jack : ∀ (n : ℕ+) (y : Y), schemeError S n (i.val y) ≤ J * (n.val : ℝ) ^ (-r) * ‖y‖)
    (n : ℕ+) (f : X) :
    schemeError S n f ≤ max 1 J * kFunctional i f ((n.val : ℝ) ^ (-r)) := by
  have hp : 0 < max 1 J := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  rw [mul_comm, ← div_le_iff₀ hp]
  apply le_ciInf
  intro y
  rw [div_le_iff₀ hp, mul_comm, mul_add]
  have h : schemeError S n f ≤ schemeError S n (i.val y) + dist f (i.val y) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_eq_norm, add_comm] at h
  refine h.trans (add_le_add (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
    ((jack n y).trans ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

private lemma sequenceBounds (q : ScaleExponent) (d J C : ℝ) (hd : 0 < d)
    (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    ∃ P Q : ℝ≥0∞, P ≠ ⊤ ∧ Q ≠ ⊤ ∧
    ∀ (N : ℝ) (a z : ℕ → ℝ), (∀ j, 0 ≤ a j) →
    (∀ k, a k ≤ J * z k) →
    (∀ k, z k ≤ C * (a k + 2 ^ (-((k : ℝ) * d)) * N +
          ∑ m ∈ Finset.range k, (2 : ℝ) ^ (-(((k : ℝ) - (m + 1 : ℝ)) * d)) * a m)) →
    let A := ellQ q (fun j => ENNReal.ofReal (a j))
    let Z := ellQ q (fun j => ENNReal.ofReal (z j))
    A ≤ P * Z ∧ Z ≤ Q * (ENNReal.ofReal N + A) := by
  let ρ := ENNReal.ofReal ((2 : ℝ) ^ (-d))
  have hρ : ρ < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hd))
  obtain ⟨H,_,hh⟩ := geometricHardy ρ (by unfold ρ; positivity) hρ q
  obtain ⟨P,hP,hp⟩ := shifted_bound q 0 (ENNReal.ofReal J) (by finiteness)
  obtain ⟨L,hL,hl⟩ := shifted_bound q 1 1 (by finiteness)
  obtain ⟨R,hR,hr⟩ := shifted_bound q 0 (ENNReal.ofReal C) (by finiteness)
  refine ⟨P,R * (1 + H * L),hP,by finiteness,?_⟩
  intro N a z ha hj hc A Z
  constructor
  · refine hp _ _ _ _ (le_refl Z) (le_refl Z) (by simp) ?_
    intro k
    refine (ENNReal.ofReal_le_ofReal (hj k)).trans ?_
    rw [ENNReal.ofReal_mul hJ]
    exact mul_le_mul_right le_self_add _
  let T := ENNReal.ofReal N + A
  let b := fun n : ℕ => Nat.casesOn (motive := fun _ => ℝ≥0∞) n (ENNReal.ofReal N)
    (fun j => ENNReal.ofReal (a j))
  have hat : A ≤ T := le_add_self
  have hb : ellQ q b ≤ L * T := by
    refine hl _ _ _ _ hat hat ?_ ?_
    · intro j hj
      obtain rfl : j = 0 := by omega
      rw [one_mul]
      exact le_self_add
    · intro j
      rw [one_mul]
      exact le_self_add
  rw [mul_assoc, add_mul, one_mul, mul_assoc]
  have hh' : ellQ q (past ρ b) ≤ H * (L * T) :=
    (hh b).1.trans (mul_le_mul_right hb _)
  refine hr _ _ _ _ (hat.trans le_self_add) (hh'.trans le_add_self) (by simp) ?_
  intro k
  refine (ENNReal.ofReal_le_ofReal (hc k)).trans ?_
  rw [ENNReal.ofReal_mul hC, add_assoc]
  exact mul_le_mul_right (ENNReal.ofReal_add_le.trans
    (add_le_add le_rfl (past_bound d N a ha k))) _

private lemma assemble {N E K A Z c d g h P Q : ℝ≥0∞}
    (he : E ≤ c * A) (ha : A ≤ d * E) (hk : K ≤ g * Z) (hz : Z ≤ h * K)
    (hp : A ≤ P * Z) (hq : Z ≤ Q * (N + A)) :
    N + E ≤ (1 + c * P * h) * (N + K) ∧
    N + K ≤ (1 + g * Q * (1 + d)) * (N + E) := by
  constructor
  · rw [add_mul, one_mul, mul_assoc, mul_assoc]
    exact add_le_add le_self_add (he.trans (mul_le_mul_right
      (hp.trans (mul_le_mul_right (hz.trans (mul_le_mul_right le_add_self _)) _)) _))
  · rw [add_mul, one_mul, mul_assoc, mul_assoc, add_mul, one_mul]
    exact add_le_add le_self_add (hk.trans (mul_le_mul_right
      (hq.trans (mul_le_mul_right (add_le_add le_self_add
        (ha.trans (mul_le_mul_right le_add_self _))) _)) _))

open private equivBounds from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.KSampling

private lemma equalLoci {F G : X → ℝ≥0∞} (h : scaleEquivalent F G) :
    finiteLocus F = finiteLocus G := by
  obtain ⟨c,d,_,_,h⟩ := h
  ext f
  change F f < ⊤ ↔ G f < ⊤
  exact ⟨fun hf => (h f).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf),
    fun hg => (h f).1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)⟩

theorem jacksonBernstein (S : Scheme 𝕜 X) (i : InterpolationInclusion 𝕜 Y X)
    (r J B : ℝ) (hr : 0 < r) (_hJ : 0 < J) (hB : 0 < B)
    (inc : ∀ n, S.V n ⊆ Set.range i.val)
    (jack : ∀ (n : ℕ+) (y : Y), schemeError S n (i.val y) ≤ J * (n.val : ℝ) ^ (-r) * ‖y‖)
    (bern : ∀ (n : ℕ+) (y : Y), i.val y ∈ S.V n → ‖y‖ ≤ B * (n.val : ℝ) ^ r * ‖i.val y‖)
    (s : {s : ℝ // 0 < s}) (hs : s.val < r) (q : ScaleExponent) :
    let θ : InterpolationTheta := ⟨s.val / r, div_pos s.property hr, (div_lt_one hr).2 hs⟩
    approximationSpace S s q = realMethodSpace i θ q ∧
    scaleEquivalent (approximationNorm S s q) (realMethodNorm i θ q) := by
  intro θ
  suffices e : scaleEquivalent (approximationNorm S s q) (realMethodNorm i θ q) from
    ⟨equalLoci e,e⟩
  obtain ⟨c,d,_,_,he⟩ := errorSampling.{u,w} s q
  obtain ⟨g,h,_,_,hk⟩ := realMethod_sampling i θ q r hr
  obtain ⟨hC,hb⟩ := bernsteinToK S i r B s.val hr hB s.property hs inc bern
  obtain ⟨P,Q,hP,hQ,hseq⟩ := sequenceBounds q (r-s.val) (max 1 J) _
    (sub_pos.mpr hs) (by positivity) hC.le
  refine equivBounds (1 + c * P * h) (1 + g * Q * (1 + (d : ℝ≥0∞)))
    (by finiteness) (by finiteness) ?_
  intro f
  let a := fun j : ℕ => (2 : ℝ) ^ ((j : ℝ) * s.val) * schemeError S (2 ^ j) f
  let z := fun j : ℕ => (2 : ℝ) ^ ((j : ℝ) * s.val) *
    kFunctional i f (2 ^ (-((j : ℝ) * r)))
  have hj (j : ℕ) : a j ≤ max 1 J * z j := by
    unfold a z
    rw [mul_left_comm (max 1 J)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e := jacksonToK S i r J jack (2 ^ j) f
    simpa [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_neg] using e
  obtain ⟨hp,hq⟩ := hseq ‖f‖ a z
    (fun _ => mul_nonneg (by positivity) Metric.infDist_nonneg) hj (hb f)
  have ea : (fun j => ENNReal.ofReal (a j)) =
      fun j : ℕ => ((2 : ℝ≥0∞) ^ j) ^ s.val * ENNReal.ofReal (schemeError S (2 ^ j) f) := by
    funext j
    unfold a
    rw [ENNReal.ofReal_mul (by positivity), Real.rpow_natCast_mul (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) s.property.le,
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [ea] at hp hq
  have ek := hk f
  have ht : θ.val * r = s.val := div_mul_cancel₀ _ hr.ne'
  simp only [mul_assoc _ θ.val r, ht, neg_mul] at ek
  exact assemble (he S f).2.2.1 (he S f).2.2.2 ek.1 ek.2 hp hq

end JointExpansions.AN13
