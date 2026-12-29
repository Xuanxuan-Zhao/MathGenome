import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.RationalDescent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_PERTURBATION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Improve
import MathGenome.Internal.FourierSobolev.P102.Approximation.Alternation
import Mathlib.Tactic.FieldSimp

namespace JointExpansions.AN13
open Polynomial P102.Approximation
variable {a b : ℝ}

private theorem separator (hab : a < b) (e : C(Set.Icc a b, ℝ)) (d : ℕ)
    (he : 0 < ‖e‖) (hn : ¬ HasIntervalAlternant e (d + 2)) :
    ∃ w : ℝ[X], w.natDegree ≤ d ∧ ∀ x ∈ activeSet e, 0 < e x * w.eval x.val := by
  let S := fun c : ℝ => Subtype.val '' {x | e x = c}
  have compact (c) : IsCompact (S c) :=
    (isClosed_eq e.continuous continuous_const).isCompact.image continuous_subtype_val
  have chain (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ¬ StartsAlternating (S (s * ‖e‖)) (S (-(s * ‖e‖))) (d + 2) := by
    rintro ⟨x, hx, hm⟩
    have nodes (i : Fin (d + 2)) :
        ∃ y : Set.Icc a b, y.val = x i ∧ e y = s * (-1)^i.val * ‖e‖ := by
      have hi := hm i
      rw [neg_one_pow_eq_ite]
      split_ifs at hi ⊢ with h
      · obtain ⟨y, hy, hxy⟩ := hi
        exact ⟨y, hxy, by rw [mul_one]; exact hy⟩
      · obtain ⟨y, hy, hxy⟩ := hi
        exact ⟨y, hxy, by rw [mul_neg_one, neg_mul]; exact hy⟩
    choose y hy hey using nodes
    apply hn
    refine ⟨he, by omega, y, s, ?_, hs, hey⟩
    intro i j hij
    change (y i).val < (y j).val
    rw [hy, hy]
    exact hx hij
  have hd : Disjoint (S ‖e‖) (S (-‖e‖)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have h : y = x := Subtype.ext hyx
    subst y
    change e x = ‖e‖ at hx
    change e x = -‖e‖ at hy
    linarith
  obtain ⟨x, hx, _⟩ := uniformNorm_attained a b hab e
  have hne : (S ‖e‖ ∪ S (-‖e‖)).Nonempty := by
    rcases (abs_eq he.le).mp hx with h | h
    · exact ⟨x.val, Or.inl ⟨x, h, rfl⟩⟩
    · exact ⟨x.val, Or.inr ⟨x, h, rfl⟩⟩
  obtain ⟨w, hw, hp, hm⟩ := compact_sign_separator d _ _ (compact _) (compact _) hd hne
    (by simpa using chain 1 (.inl rfl)) (by simpa using chain (-1) (.inr rfl))
  refine ⟨w, natDegree_le_of_degree_le hw, ?_⟩
  intro z hz
  rcases (abs_eq he.le).mp hz with h | h
  · exact mul_pos (h.symm ▸ he) (hp _ ⟨z, h, rfl⟩)
  · exact mul_pos_of_neg_of_neg (h.trans_lt (neg_neg_of_pos he)) (hm _ ⟨z, h, rfl⟩)

private theorem smallStep [Nonempty (Set.Icc a b)] (q v : ℝ[X])
    (hq : ∀ x : Set.Icc a b, 0 < q.eval x.val) {τ : ℝ} (hτ : 0 < τ) :
    ∃ t : ℝ, 0 < t ∧ 2*t < τ ∧
      ∀ x : Set.Icc a b, q.eval x.val / 2 < q.eval x.val + t * v.eval x.val := by
  let V := v.toContinuousMapOn (Set.Icc a b)
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (q.toContinuousMapOn (Set.Icc a b)).continuous.continuousOn
  have hd : 0 < ‖V‖ + 1 := by positivity
  obtain ⟨t, ht, ht'⟩ := exists_between
    (lt_min (half_pos hτ) (div_pos (half_pos (hq y)) hd))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht'
  refine ⟨t, ht, by linarith, ?_⟩
  intro x
  have hmin : q.eval y.val ≤ q.eval x.val := hy (Set.mem_univ x)
  have hv : -‖V‖ ≤ v.eval x.val := V.neg_norm_le_apply x
  linarith [(lt_div_iff₀ hd).mp h₂, mul_le_mul_of_nonneg_left hv ht.le]

private theorem changeFormula (p q u v t : ℝ) (hq : 0 < q) (hd : 0 < q + t*v) :
    (p + t*u)/(q + t*v) = p/q + (t*q/(q + t*v)) * ((u*q - p*v)/q^2) := by
  field_simp
  <;> ring

theorem rationalDescent (hab : a < b) {m n : ℕ} (f r : C(Set.Icc a b, ℝ))
    (hr : r ∈ rationalClass a b m n) (he : 0 < ‖f - r‖)
    (hn : ¬ HasIntervalAlternant (f - r) (m + n - rationalDefect m n r + 2)) :
    ∃ g ∈ rationalClass a b m n, ‖f - g‖ < ‖f - r‖ := by
  letI : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
  obtain ⟨p, q, h⟩ := hr
  rw [rationalDefectEq hab h] at hn
  obtain ⟨w, hw, hs⟩ := separator hab _ _ he hn
  obtain ⟨u, v, hu, hv, huv⟩ := (rationalVariationRange hab h w).mp hw
  have hq := h.2.2.2.2.1
  let H : C(Set.Icc a b, ℝ) := ⟨fun x => w.eval x.val / (q.eval x.val)^2,
    (w.continuous.comp continuous_subtype_val).div
      ((q.continuous.comp continuous_subtype_val).pow 2) (fun x => pow_ne_zero _ (hq x).ne')⟩
  have hH : ∀ x ∈ activeSet (f-r), 0 < (f-r) x * H x := by
    intro x hx
    change 0 < (f-r) x * (w.eval x.val / (q.eval x.val)^2)
    rw [← mul_div_assoc]
    exact div_pos (hs x hx) (pow_pos (hq x) _)
  obtain ⟨c, τ, hc, hτ, improve⟩ := uniformImprovement _ H he hH
  obtain ⟨t, ht, htτ, hhalf⟩ := smallStep q v hq hτ
  let P := p + t • u
  let Q := q + t • v
  have pos (x : Set.Icc a b) : 0 < Q.eval x.val := by
    simp only [Q, eval_add, eval_smul, smul_eq_mul]
    exact (half_pos (hq x)).trans (hhalf x)
  let g : C(Set.Icc a b, ℝ) := ⟨fun x => P.eval x.val / Q.eval x.val,
    (P.continuous.comp continuous_subtype_val).div
      (Q.continuous.comp continuous_subtype_val) (fun x => (pos x).ne')⟩
  refine ⟨g, (ratioNormalization hab m n g).mpr ?_, ?_⟩
  · exact ⟨P, Q, (natDegree_add_le ..).trans (max_le h.1 ((natDegree_smul_le ..).trans hu)),
      (natDegree_add_le ..).trans (max_le h.2.1 ((natDegree_smul_le ..).trans hv)),
      fun x => ⟨(pos x).ne', rfl⟩⟩
  -- At the new maximum the exact change is a step along H of length below τ.
  obtain ⟨x, hx, _⟩ := uniformNorm_attained a b hab (f-g)
  let s := t * q.eval x.val / Q.eval x.val
  have sp : 0 < s := div_pos (mul_pos ht (hq x)) (pos x)
  have st : s < τ := by
    apply lt_trans _ htτ
    apply (div_lt_iff₀ (pos x)).mpr
    simp only [Q, eval_add, eval_smul, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left (hhalf x) ht]
  have eq : (f-g) x = (f-r - s • H) x := by
    have hd := pos x
    simp only [Q, eval_add, eval_smul, smul_eq_mul] at hd
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, (h.2.2.1 x).2,
      g, H, s, P, Q, ContinuousMap.coe_mk, eval_add, eval_smul, smul_eq_mul,
      ← huv, eval_sub, eval_mul]
    rw [changeFormula _ _ _ _ _ (hq x) hd, sub_add_eq_sub_sub]
  rw [← hx, eq, ← Real.norm_eq_abs]
  exact ((ContinuousMap.norm_coe_le_norm _ x).trans (improve s sp st)).trans_lt
    (sub_lt_self _ (mul_pos hc sp))

end JointExpansions.AN13
