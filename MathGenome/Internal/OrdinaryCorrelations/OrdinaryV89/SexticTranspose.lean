import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticTranspose
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticTranspose

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec
open scoped BigOperators

noncomputable section

private theorem matrix_norm_sq_le_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ^ 2 ≤ C ↔
      ∀ z : κ → ℂ, ∑ i, ‖∑ j, M i j * z j‖ ^ 2 ≤ C * ∑ j, ‖z j‖ ^ 2 := by
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have hE (z : κ → ℂ) :
      ‖T (WithLp.toLp 2 z)‖ ^ 2 = ∑ i, ‖∑ j, M i j * z j‖ ^ 2 := by
    change ‖Matrix.toEuclideanLin M (WithLp.toLp 2 z)‖ ^ 2 = _
    rw [Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2]
    rfl
  have hz (z : κ → ℂ) : ‖(WithLp.toLp 2 z : EuclideanSpace ℂ κ)‖ ^ 2 =
      ∑ j, ‖z j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  change ‖T‖ ^ 2 ≤ C ↔ _
  constructor
  · intro h z
    rw [← hE, ← hz]
    calc
      _ ≤ (‖T‖ * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ κ)‖) ^ 2 := by
        gcongr
        exact T.le_opNorm _
      _ = ‖T‖ ^ 2 * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ κ)‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := by gcongr
  · intro h
    have hT : ‖T‖ ≤ Real.sqrt C := by
      apply T.opNorm_le_bound (Real.sqrt_nonneg C)
      intro x
      have hx := h (WithLp.ofLp x)
      rw [← hE, ← hz] at hx
      simp only [WithLp.toLp_ofLp] at hx
      have hs : ‖T x‖ ^ 2 ≤ (Real.sqrt C * ‖x‖) ^ 2 := by
        rwa [mul_pow, Real.sq_sqrt hC]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (by decide : 2 ≠ 0)).mp hs
    calc
      _ ≤ (Real.sqrt C) ^ 2 := by gcongr
      _ = C := Real.sq_sqrt hC

private theorem sieveNorm_nonneg (S : Set (Ideal Integer)) (A B : ℝ) :
    0 ≤ sieveNormValue S A B := by
  unfold sieveNormValue
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem extremal : Spec.extremalStatement := by
  classical
  intro S A B C hC
  unfold sieveNormValue
  have h : Finite (columnsValue S A) ∧ Finite (columnsValue S B) :=
    ⟨(SexticSieveDefs.columns_finite S A).to_subtype,
      (SexticSieveDefs.columns_finite S B).to_subtype⟩
  rw [dite_eq_left h]
  let : Finite (columnsValue S A) := h.1
  let : Finite (columnsValue S B) := h.2
  let := Fintype.ofFinite (columnsValue S A)
  let := Fintype.ofFinite (columnsValue S B)
  simpa only [finsum_eq_sum_of_fintype] using matrix_norm_sq_le_iff (matrixValue S A B) hC

private theorem sum_over_embedding {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid R] (e : ι ↪ κ) (f : κ → R)
    (hf : ∀ k, k ∉ Set.range e → f k = 0) :
    ∑ k, f k = ∑ i, f (e i) := by
  classical
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  exact hf k (by simpa [Finset.mem_map] using hk)

theorem monotonicity : Spec.monotonicityStatement := by
  classical
  intro S A A' B B' hA hB
  let : Finite (columnsValue S A) := (SexticSieveDefs.columns_finite S A).to_subtype
  let : Finite (columnsValue S A') := (SexticSieveDefs.columns_finite S A').to_subtype
  let : Finite (columnsValue S B) := (SexticSieveDefs.columns_finite S B).to_subtype
  let : Finite (columnsValue S B') := (SexticSieveDefs.columns_finite S B').to_subtype
  let := Fintype.ofFinite (columnsValue S A)
  let := Fintype.ofFinite (columnsValue S A')
  let := Fintype.ofFinite (columnsValue S B)
  let := Fintype.ofFinite (columnsValue S B')
  let eA : columnsValue S A ↪ columnsValue S A' :=
    ⟨fun a => ⟨a.val, a.property.1, a.property.2.1, a.property.2.2.trans hA⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : columnsValue S A' => a.val) h)⟩
  let eB : columnsValue S B ↪ columnsValue S B' :=
    ⟨fun b => ⟨b.val, b.property.1, b.property.2.1, b.property.2.2.trans hB⟩,
      fun _ _ h => Subtype.ext (congrArg (fun b : columnsValue S B' => b.val) h)⟩
  let C := sieveNormValue S A' B'
  have hC : 0 ≤ C := sieveNorm_nonneg S A' B'
  apply (extremal S A B C hC).mpr
  intro z
  let w : columnsValue S B' → ℂ := Function.extend eB z 0
  have hw (b) : w (eB b) = z b := eB.injective.extend_apply _ _ _
  have hw0 (b) (hb : b ∉ Set.range eB) : w b = 0 := by
    simpa only [w, Pi.zero_apply] using Function.extend_apply' z (0 : columnsValue S B' → ℂ) b hb
  have hm : (∑ b, ‖w b‖ ^ 2) = ∑ b, ‖z b‖ ^ 2 := by
    rw [sum_over_embedding eB _ (fun b hb => by simp [hw0 b hb])]
    simp only [hw]
  let F (a : columnsValue S A') := ‖∑ b, matrixValue S A' B' a b * w b‖ ^ 2
  have hrow a : F (eA a) = ‖∑ b, matrixValue S A B a b * z b‖ ^ 2 := by
    dsimp only [F]
    rw [sum_over_embedding eB _ (fun b hb => by simp [hw0 b hb])]
    simp only [hw]
    rfl
  have hlarge := (extremal S A' B' C hC).mp le_rfl w
  simp only [finsum_eq_sum_of_fintype] at hlarge ⊢
  rw [← hm]
  calc
    _ = ∑ a, F (eA a) := Finset.sum_congr rfl (fun a _ => (hrow a).symm)
    _ ≤ ∑ a, F a := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hlarge

open private matrix_bound_by_classes reciprocity_residue
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
open private good_odd_generator good_generator_ne_zero quotient_unit
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private generator_spec not_unit_residue
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem sextic_zero_of_not_coprime {S : Set (Ideal Integer)}
    {I J : NonzeroIdeal} (hI : CoeffSpec.Good ∅ S I) (h : ¬ CoeffSpec.Coprime I J) :
    sexticSymbol I (normalizedGenerator J) = 0 := by
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
  have hIP : I.val ≤ P := le_sup_left.trans hle
  have hP0 : P ≠ ⊥ := fun he => I.property (le_bot_iff.mp (he ▸ hIP))
  apply (SexticIdeals.good_symbol_nonunit ∅ S I hI.1 hI.2 1 _).mpr
  apply (not_unit_residue I _).mpr
  refine ⟨⟨P, hP0⟩, hP.isPrime, hIP, le_sup_right.trans hle ?_⟩
  rw [← generator_spec J]
  exact Ideal.mem_span_singleton_self _

private theorem entry_reciprocity {S : Set (Ideal Integer)} {I J : NonzeroIdeal}
    (hI : CoeffSpec.Good ∅ S I) (hJ : CoeffSpec.Good ∅ S J) :
    sexticSymbol I (normalizedGenerator J) =
      QuadraticSpec.reciprocityValue (normalizedGenerator J) (normalizedGenerator I) *
        sexticSymbol J (normalizedGenerator I) := by
  by_cases h : CoeffSpec.Coprime I J
  · have hu : IsUnit (Ideal.Quotient.mk J.val (normalizedGenerator I)) := by
      apply quotient_unit
      simpa only [generator_spec, sup_comm] using h
    have hn : sexticSymbol J (normalizedGenerator I) ≠ 0 :=
      fun he => (SexticIdeals.good_symbol_nonunit ∅ S J hJ.1 hJ.2 1 _).mp he hu
    have hr := ZCoeff.sextic_reciprocity ∅ S I J hI hJ h
    rw [(QuadraticFormula.bicharacter.1 _ _ (good_odd_generator hI)
      (good_odd_generator hJ)).2] at hr
    exact (div_eq_iff hn).mp hr
  · have h' : ¬ CoeffSpec.Coprime J I := by simpa only [CoeffSpec.Coprime, sup_comm] using h
    rw [sextic_zero_of_not_coprime hI h, sextic_zero_of_not_coprime hJ h', mul_zero]

theorem transpose_bound : Spec.transposeStatement := by
  classical
  intro S hS
  let J : NonzeroIdeal := ⟨principal 4, Ideal.span_singleton_eq_bot.not.mpr (by decide)⟩
  let _ := Symbols.finite_residue J
  let _ := Fintype.ofFinite (QuadraticSpec.Residues 4)
  refine ⟨(Fintype.card (QuadraticSpec.Residues 4) : ℝ) + 1, by positivity, ?_⟩
  intro A B _ _
  let _ := (SexticSieveDefs.columns_finite S A).to_subtype
  let _ := (SexticSieveDefs.columns_finite S B).to_subtype
  let _ := Fintype.ofFinite (columnsValue S A)
  let _ := Fintype.ofFinite (columnsValue S B)
  let c (b : columnsValue S B) := QuadraticSpec.residue 4 (normalizedGenerator b.val)
  let r (m : columnsValue S A) (g : QuadraticSpec.Residues 4) : ℂ :=
    if h : ∃ b, c b = g then
      QuadraticSpec.reciprocityValue (normalizedGenerator m.val)
        (normalizedGenerator (Classical.choose h).val)
    else 0
  have good {X : ℝ} (b : columnsValue S X) : CoeffSpec.Good ∅ S b.val :=
    ⟨hS, b.property.1⟩
  have hr m g : ‖r m g‖ ≤ 1 := by
    dsimp only [r]
    split
    · rename_i h
      have hsign := (QuadraticFormula.bicharacter.1 _ _
        (good_odd_generator (good m)) (good_odd_generator (good (Classical.choose h)))).1
      obtain he | he := (Set.mem_insert_iff.mp hsign)
      · rw [he, norm_one]
      · rw [Set.mem_singleton_iff.mp he, norm_neg, norm_one]
    · simp
  have hentry (m : columnsValue S A) (b : columnsValue S B) :
      matrixValue S A B m b = r m (c b) * matrixValue S B A b m := by
    have h : ∃ b', c b' = c b := ⟨b, rfl⟩
    dsimp only [r]
    rw [dite_eq_left h]
    rw [reciprocity_residue QuadraticFormula.invariance.1
      (good_generator_ne_zero _) (good_generator_ne_zero _) (good_generator_ne_zero _)
      (good_odd_generator (good m)) (good_odd_generator (good (Classical.choose h)))
      (good_odd_generator (good b)) (Classical.choose_spec h)]
    exact entry_reciprocity (good b) (good m)
  let C := sieveNormValue S B A
  have hC : 0 ≤ C := sieveNorm_nonneg S B A
  have hB := (extremal S B A C hC).mp le_rfl
  apply (extremal S A B _ (mul_nonneg (by positivity) hC)).mpr
  intro z
  have hmat := matrix_bound_by_classes c r hr hentry hC (fun y => by
    simpa only [finsum_eq_sum_of_fintype, mul_comm] using hB y) z
  simp only [finsum_eq_sum_of_fintype]
  calc
    _ ≤ ((Fintype.card (QuadraticSpec.Residues 4) : ℝ) * C) * ∑ b, ‖z b‖ ^ 2 := by
      simpa only [mul_comm] using hmat
    _ ≤ _ := by gcongr; linarith

end

end OrdinaryV89.SexticTranspose
