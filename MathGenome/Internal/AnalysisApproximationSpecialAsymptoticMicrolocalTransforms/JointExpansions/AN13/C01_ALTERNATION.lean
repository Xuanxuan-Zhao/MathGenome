import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_ALTERNATION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_HAAR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.AlternatingCofactors
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.IntervalPoly
import Mathlib.Data.Fin.Tuple.Sort

namespace JointExpansions.AN13
open Set

private theorem interval_size {a b : ℝ} (hab : a < b) (d : ℕ) :
    ↑d ≤ (univ : Set (Icc a b)).encard := by
  let := (Icc_infinite hab).to_subtype
  rw [encard_univ, ENat.card_eq_top.mpr inferInstance]
  exact le_top

theorem intervalPoly_haar : Expected.intervalPoly_haar := by
  intro a b hab n
  have dim := intervalPoly_finrank ℝ a b hab n
  let : FiniteDimensional ℝ (intervalPoly ℝ a b n) :=
    FiniteDimensional.of_finrank_pos (dim.symm ▸ Nat.succ_pos n)
  apply (haar_iff_zeroBound _ (Nat.succ_pos n) (interval_size hab _) dim).mpr
  intro v hv
  apply lt_of_not_ge
  intro h
  obtain ⟨x, hz, hi⟩ := (Set.le_encard_iff_exists_fin_injective _ (n+1)).mp h
  obtain ⟨p, hp, heq⟩ := v.property
  have hdeg := Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (Subtype.val_injective.comp hi)
    · intro i
      have hz' : v.val (x i) = 0 := hz i
      rw [← heq, intervalRestrict_apply, RCLike.ofReal_real_eq_id] at hz'
      exact hz'
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le hdeg
  apply hv
  apply Subtype.ext
  rw [← heq, hp0, map_zero]
  rfl

private theorem sign_match {w u z : ℝ} (hw : 0 < w) (hu : |u| = 1) (hz : |z| = 1)
    (hp : 0 ≤ w * u * z) : u = z := by
  have h := (mul_nonneg_iff_of_pos_left hw).mp (mul_assoc w u z ▸ hp : 0 ≤ w * (u * z))
  have he : u * z = 1 := by rw [← abs_of_nonneg h, abs_mul, hu, hz, one_mul]
  have hs : z * z = 1 := by rw [← sq, ← sq_abs, hz, one_pow]
  calc
    u = u * (z * z) := by rw [hs, mul_one]
    _ = z := by rw [← mul_assoc, he, one_mul]

theorem intervalAlternation : Expected.intervalAlternation := by
  intro a b hab V d hd dim H f v hv he
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (dim.symm ▸ hd)
  let _ : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
  let B := Module.finBasisOfFinrankEq ℝ V dim
  obtain ⟨δ, hδ, _, cof⟩ := intervalCofactors hab hd H B
  simp only [Function.id_comp, id_eq] at cof
  rw [(active B f v hd hv he).2]
  let e := f - v
  constructor
  · rintro ⟨_, s, x, w, hs, hi, hx, hw, hw1, ha⟩
    rw [dim] at hs
    have size := haar_certificate_size V hd (interval_size hab d) dim H e he x w hs hi hx hw hw1 ha
    subst s
    let p := Tuple.sort x
    have inc : StrictMono (x ∘ p) :=
      (Tuple.monotone_sort x).strictMono_of_injective (hi.comp p.injective)
    obtain ⟨pos, rel⟩ := cof _ inc
    obtain ⟨r, hr⟩ := (rel (fun i => w (p i) * activeSign e (x (p i)))).mp (by
      intro u
      exact (Equiv.sum_comp p (fun j => w j * activeSign e (x j) * u.val (x j))).trans
        (ha u.val u.property))
    obtain ⟨ε, hε, hp⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ i, 0 ≤ w (p i) * activeSign e (x (p i)) * (ε * (-1 : ℝ) ^ i.val) := by
      rcases le_total 0 r with h | h
      · refine ⟨δ, hδ, fun i => ?_⟩
        rw [hr, mul_assoc, mul_comm (signedMinor _ _ _)]
        exact mul_nonneg h (pos i).le
      · refine ⟨-δ, by rcases hδ with h' | h' <;> simp [h'], fun i => ?_⟩
        rw [hr, neg_mul, mul_neg, ← neg_mul, ← neg_mul, mul_assoc,
          mul_comm (signedMinor _ _ _)]
        exact mul_nonneg (neg_nonneg.mpr h) (pos i).le
    refine ⟨he, Nat.succ_pos _, _, ε, inc, hε, fun i => ?_⟩
    apply (div_eq_iff he.ne').mp
    exact sign_match (hw _) (Extrema.abs_activeSign he (hx _))
      (by rcases hε with h | h <;> simp [abs_pow, h]) (hp i)
  · rintro ⟨_, _, x, ε, inc, hε, hx⟩
    let w := fun i : Fin (d+1) => δ * (-1 : ℝ) ^ i.val * signedMinor B x i
    have hw : ∀ i, 0 < w i := (cof x inc).1
    let S := ∑ i, w i
    have hS : 0 < S := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    refine ⟨he, d+1, x, fun i => w i * S⁻¹, by rw [dim], inc.injective, ?_,
      fun i => mul_pos (hw i) (inv_pos.mpr hS), ?_, ?_⟩
    · intro i
      change |(f-v) (x i)| = ‖f-v‖
      rw [hx]
      rcases hε with h | h <;> simp [abs_mul, abs_pow, h, abs_of_pos he]
    · rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ hS.ne'
    · intro u hu
      have ann : ∑ i, signedMinor B x i * u (x i) = 0 :=
        signedMinor_relation B x ⟨u, hu⟩
      calc
        _ = (δ * ε * S⁻¹) * ∑ i, signedMinor B x i * u (x i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [activeSign, hx, mul_div_cancel_right₀ _ he.ne']
          have sqr : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
          dsimp only [w]
          calc
            _ = ((-1 : ℝ) ^ i.val) ^ 2 * (δ * ε * S⁻¹ * (signedMinor B x i * u (x i))) := by ring
            _ = _ := by rw [sqr, one_mul]
        _ = 0 := by rw [ann, mul_zero]

theorem intervalPoly_alternation : Expected.intervalPoly_alternation := by
  intro a b hab n
  exact intervalAlternation hab _ (Nat.succ_pos n) (intervalPoly_finrank ℝ a b hab n)
    (intervalPoly_haar hab n)

end JointExpansions.AN13
