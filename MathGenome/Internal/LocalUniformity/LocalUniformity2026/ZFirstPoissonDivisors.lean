import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFirstPoissonDivisors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.FirstPoissonDivisors

open Classical FirstPoissonDivisorsSpec
open scoped BigOperators

noncomputable section

open private idealMul idealNorm_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private prodIdeal q_one_le divisor_norm_le exists_prod_of_le goodSquarefree_of_le
  coprime_of_squarefree_prod goodSquarefree_prod from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows

private theorem qMul (a b : NonzeroIdeal) :
    (idealNorm (idealMul (a, b)) : ℝ) = (idealNorm a : ℝ) * idealNorm b := by
  rw [idealNorm_mul, Nat.cast_mul]

private theorem q_le_qMul_left (a b : NonzeroIdeal) :
    (idealNorm a : ℝ) ≤ idealNorm (idealMul (a, b)) := by
  rw [qMul]
  exact le_mul_of_one_le_right (by positivity) (q_one_le b)

private theorem q_le_qMul_right (a b : NonzeroIdeal) :
    (idealNorm b : ℝ) ≤ idealNorm (idealMul (a, b)) := by
  rw [qMul]
  exact le_mul_of_one_le_left (by positivity) (q_one_le a)

private theorem mem_commonColumns_iff_product {S : Set (Ideal Integer)} {T : ℝ}
    {C t x : NonzeroIdeal} :
    x ∈ commonColumns S T C t ↔ idealMul (t, x) ∈ residualColumns S T C := by
  constructor
  · rintro ⟨h, hx⟩
    exact hx
  · intro hx
    exact ⟨(idealMul (t, x)).property, hx⟩

theorem residualColumns_finite : residualColumnsFiniteStatement := by
  intro S T C
  refine (ZCount.ideals_up_to_finite T).subset ?_
  intro b hb
  exact (q_le_qMul_right C b).trans hb.2.2

theorem compatibleFactors_finite : compatibleFactorsFiniteStatement := by
  intro S T C
  refine (ZCount.ideals_up_to_finite (2 * T)).subset ?_
  intro t ht
  exact (le_mul_of_one_le_left (by positivity) (q_one_le C)).trans ht.2.2

private theorem idealMul_left_injective (t : NonzeroIdeal) :
    Function.Injective (fun x : NonzeroIdeal => idealMul (t, x)) := by
  intro x y h
  exact Subtype.ext (mul_left_cancel₀ t.property (congrArg Subtype.val h))

theorem commonColumns_finite : commonColumnsFiniteStatement := by
  intro S T C t
  apply ((residualColumns_finite S T C).preimage
    (idealMul_left_injective t).injOn).subset
  intro x hx
  exact mem_commonColumns_iff_product.mp hx

theorem windowColumns_finite : windowColumnsFiniteStatement := by
  intro S u v L C t hL
  refine (ZCount.ideals_up_to_finite (v * L)).subset ?_
  intro x hx
  have hbound := (div_le_iff₀ hL).mp hx.2.2
  have hCt : (1 : ℝ) ≤ (idealNorm C : ℝ) * idealNorm t :=
    one_le_mul_of_one_le_of_one_le (q_one_le C) (q_one_le t)
  exact (le_mul_of_one_le_left (by positivity) hCt).trans hbound

private theorem coprime_mul_right (C a b : NonzeroIdeal) :
    CoeffSpec.Coprime C (idealMul (a, b)) ↔ CoeffSpec.Coprime C a ∧ CoeffSpec.Coprime C b := by
  change C.val ⊔ (a.val * b.val) = ⊤ ↔ C.val ⊔ a.val = ⊤ ∧ C.val ⊔ b.val = ⊤
  constructor
  · intro h
    exact ⟨top_le_iff.mp (h ▸ sup_le_sup_left Ideal.mul_le_left _),
      top_le_iff.mp (h ▸ sup_le_sup_left Ideal.mul_le_right _)⟩
  · rintro ⟨ha, hb⟩
    exact (Ideal.sup_mul_eq_of_coprime_left ha).trans hb

private theorem coprime_symm {a b : NonzeroIdeal} (h : CoeffSpec.Coprime a b) :
    CoeffSpec.Coprime b a :=
  (sup_comm b.val a.val).trans h

private theorem compatible_of_common {S : Set (Ideal Integer)} {T : ℝ}
    {C t x : NonzeroIdeal} (hx : x ∈ commonColumns S T C t) :
    t ∈ compatibleFactors S T C := by
  have h := mem_commonColumns_iff_product.mp hx
  refine ⟨goodSquarefree_of_le h.1 Ideal.mul_le_left,
    ((coprime_mul_right C t x).mp h.2.1).1, ?_⟩
  have hq : (idealNorm (idealMul (C, t)) : ℝ) ≤
      idealNorm (idealMul (C, idealMul (t, x))) := by
    rw [qMul C t, qMul C (idealMul (t, x))]
    exact mul_le_mul_of_nonneg_left (q_le_qMul_left t x) (by positivity)
  have hT : (idealNorm (idealMul (C, t)) : ℝ) ≤ T := hq.trans h.2.2
  have hT0 : 0 ≤ T := (by positivity : 0 ≤ (idealNorm (idealMul (C, t)) : ℝ)).trans hT
  rw [qMul] at hT
  exact hT.trans (by linarith)

theorem mem_commonColumns : memCommonColumnsStatement := by
  intro moduli S T C t x hS ht
  rw [mem_commonColumns_iff_product]
  constructor
  · intro hx
    have hnorm : (idealNorm (idealMul (C, idealMul (t, x))) : ℝ) ≤ T := hx.2.2
    rw [qMul, qMul, ← mul_assoc] at hnorm
    exact ⟨goodSquarefree_of_le hx.1 Ideal.mul_le_right,
      coprime_symm (coprime_of_squarefree_prod hx.1.2),
      coprime_symm ((coprime_mul_right C t x).mp hx.2.1).2, hnorm⟩
  · rintro ⟨hx, hxt, hxC, hnorm⟩
    refine ⟨goodSquarefree_prod hS ht.1 hx (coprime_symm hxt),
      (coprime_mul_right C t x).mpr ⟨ht.2.1, coprime_symm hxC⟩, ?_⟩
    change (idealNorm (idealMul (C, idealMul (t, x))) : ℝ) ≤ T
    rwa [qMul, qMul, ← mul_assoc]

private def commonDivisors (b c : NonzeroIdeal) : Set NonzeroIdeal :=
  {t | b.val ≤ t.val ∧ c.val ≤ t.val}

private theorem commonDivisors_finite (b c : NonzeroIdeal) : (commonDivisors b c).Finite :=
  (ZCount.ideals_up_to_finite (idealNorm b : ℝ)).subset fun _ ht => divisor_norm_le ht.1

private theorem mobius_coprime_indicator (b c : NonzeroIdeal) :
    (∑ᶠ t : NonzeroIdeal, if b.val ≤ t.val ∧ c.val ≤ t.val then idealMobius t else 0) =
      if CoeffSpec.Coprime b c then 1 else 0 := by
  let g : NonzeroIdeal := ⟨b.val ⊔ c.val, fun he => b.property
    (le_bot_iff.mp (le_sup_left.trans_eq he))⟩
  simpa only [g, sup_le_iff] using Eis.mobius_divisor_sum g

/-- Map the quotient columns back to their residual columns and common divisor. -/
private def assembleColumns {S : Set (Ideal Integer)} {T : ℝ} (C : NonzeroIdeal) :
    (Σ t : compatibleFactors S T C, commonColumns S T C t.val × commonColumns S T C t.val) →
      (Σ bc : residualColumns S T C × residualColumns S T C, commonDivisors bc.1.val bc.2.val) :=
  fun p =>
    ⟨(⟨commonColumnProduct p.2.1, Classical.choose_spec p.2.1.property⟩,
      ⟨commonColumnProduct p.2.2, Classical.choose_spec p.2.2.property⟩),
      ⟨p.1.val, Ideal.mul_le_left, Ideal.mul_le_left⟩⟩

private theorem assembleColumns_bijective {S : Set (Ideal Integer)} {T : ℝ} (C : NonzeroIdeal) :
    Function.Bijective (assembleColumns (S := S) (T := T) C) := by
  constructor
  · rintro ⟨t, x₁, x₂⟩ ⟨s, y₁, y₂⟩ h
    have ht : t = s := Subtype.ext (congrArg (fun p => p.2.val) h)
    subst s
    have h₁ : x₁ = y₁ := Subtype.ext
      (idealMul_left_injective t.val (congrArg (fun p => p.1.1.val) h))
    have h₂ : x₂ = y₂ := Subtype.ext
      (idealMul_left_injective t.val (congrArg (fun p => p.1.2.val) h))
    subst y₁
    subst y₂
    rfl
  · rintro ⟨⟨b, c⟩, t⟩
    obtain ⟨x₁, h₁⟩ := exists_prod_of_le t.property.1
    obtain ⟨x₂, h₂⟩ := exists_prod_of_le t.property.2
    change idealMul (t.val, x₁) = b.val at h₁
    change idealMul (t.val, x₂) = c.val at h₂
    have hx₁ : x₁ ∈ commonColumns S T C t.val := by
      rw [mem_commonColumns_iff_product, h₁]
      exact b.property
    have hx₂ : x₂ ∈ commonColumns S T C t.val := by
      rw [mem_commonColumns_iff_product, h₂]
      exact c.property
    refine ⟨⟨⟨t.val, compatible_of_common hx₁⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩,
      Sigma.ext (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)) ?_⟩
    let t' : commonDivisors (idealMul (t.val, x₁)) (idealMul (t.val, x₂)) :=
      ⟨t.val, Ideal.mul_le_left, Ideal.mul_le_left⟩
    change t' ≍ t
    refine (Subtype.heq_iff_coe_eq (fun a : NonzeroIdeal => ?_)).2 ?_
    · change (idealMul (t.val, x₁)).val ≤ a.val ∧ (idealMul (t.val, x₂)).val ≤ a.val ↔
        b.val.val ≤ a.val ∧ c.val.val ≤ a.val
      rw [h₁, h₂]
    · rfl

private theorem sum_mobius_commonDivisors (b c : NonzeroIdeal)
    [Fintype (commonDivisors b c)] :
    (∑ t : commonDivisors b c, (idealMobius t.val : ℂ)) =
      if CoeffSpec.Coprime b c then 1 else 0 := by
  rw [← Int.cast_sum, ← finsum_eq_sum_of_fintype]
  have hsum : (∑ᶠ t : commonDivisors b c, idealMobius t.val) =
      ∑ᶠ t : NonzeroIdeal, if b.val ≤ t.val ∧ c.val ≤ t.val then idealMobius t else 0 := by
    rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def]
    apply finsum_congr
    intro t
    by_cases ht : b.val ≤ t.val ∧ c.val ≤ t.val
    · rw [Set.indicator_of_mem (show t ∈ commonDivisors b c from ht), ite_eq_left ht]
    · rw [Set.indicator_of_notMem (show t ∉ commonDivisors b c from ht), ite_eq_right ht]
  rw [hsum, mobius_coprime_indicator]
  split_ifs <;> norm_num

theorem sum_commonColumns : sumCommonColumnsStatement := by
  intro S T C G
  let B := residualColumns S T C
  let E := compatibleFactors S T C
  let U (bc : B × B) := commonDivisors bc.1.val bc.2.val
  let X (t : E) := commonColumns S T C t.val
  let : Fintype B := (residualColumns_finite S T C).fintype
  let : Fintype E := (compatibleFactors_finite S T C).fintype
  let : ∀ t, Fintype (X t) := fun t => (commonColumns_finite S T C t.val).fintype
  let : ∀ bc, Fintype (U bc) := fun bc => (commonDivisors_finite _ _).fintype
  let leftTerm (p : Σ bc : B × B, U bc) : ℂ :=
    (idealMobius p.2.val : ℂ) * G p.1.1.val p.1.2.val
  let rightTerm (p : Σ t : E, X t × X t) : ℂ :=
    (idealMobius p.1.val : ℂ) * G (commonColumnProduct p.2.1) (commonColumnProduct p.2.2)
  change (∑ᶠ b : B, ∑ᶠ c : B,
    if CoeffSpec.Coprime b.val c.val then G b.val c.val else 0) =
    ∑ᶠ t : E, ∑ᶠ x₁ : X t, ∑ᶠ x₂ : X t, rightTerm ⟨t, x₁, x₂⟩
  simp only [finsum_eq_sum_of_fintype]
  -- Insert the Möbius indicator before changing the order of the finite sums.
  calc
    _ = ∑ bc : B × B, ∑ t : U bc, leftTerm ⟨bc, t⟩ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      change _ = ∑ t : U (b, c), (idealMobius t.val : ℂ) * G b.val c.val
      rw [← Finset.sum_mul, sum_mobius_commonDivisors]
      split_ifs <;> simp
    _ = ∑ p : Σ bc : B × B, U bc, leftTerm p :=
      (Fintype.sum_sigma _).symm
    _ = ∑ p : Σ t : E, X t × X t, rightTerm p := by
      exact (Fintype.sum_equiv (Equiv.ofBijective (assembleColumns C)
        (assembleColumns_bijective C)) rightTerm leftTerm (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem sum_windowColumns : sumWindowColumnsStatement := by
  intro moduli S u v L C t hS hL ht G hG
  rw [finsum_set_coe_eq_finsum_mem, finsum_set_coe_eq_finsum_mem, finsum_mem_def, finsum_mem_def]
  apply finsum_congr
  intro x
  have hc := mem_commonColumns hS ht (x := x)
  by_cases ha : x ∈ commonColumns S (v * L) C t
  · rw [Set.indicator_of_mem ha]
    obtain ⟨hgood, _, _, hq⟩ := hc.mp ha
    by_cases hl : u ≤ (idealNorm C : ℝ) * idealNorm t * idealNorm x / L
    · exact (Set.indicator_of_mem
        (show x ∈ windowColumns S u v L C t from ⟨hgood, hl, (div_le_iff₀ hL).mpr hq⟩) _).symm
    · rw [Set.indicator_of_notMem (show x ∉ windowColumns S u v L C t from fun h => hl h.2.1)]
      exact hG x (Or.inl hl)
  · rw [Set.indicator_of_notMem ha]
    by_cases hb : x ∈ windowColumns S u v L C t
    · rw [Set.indicator_of_mem hb]
      symm
      apply hG
      by_contra hn
      push Not at hn
      exact ha (hc.mpr ⟨hb.1, hn.2.1, hn.2.2, (div_le_iff₀ hL).mp hb.2.2⟩)
    · exact (Set.indicator_of_notMem hb _).symm

end
end LocalUniformity.Eisenstein.FirstPoissonDivisors
