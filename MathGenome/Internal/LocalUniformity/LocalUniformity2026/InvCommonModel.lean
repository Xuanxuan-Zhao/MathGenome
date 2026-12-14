import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvCommonModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteModels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvNormalize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
import Mathlib.Combinatorics.Pigeonhole

open scoped BigOperators

namespace LocalUniformity.InvCommonModel

noncomputable section
universe u v

open InvCommonModelSpec InvRankDataSpec InvSizeSpec InvPolySpec InvVerticalSpec
open InvMultidegreeDataSpec FiniteModelsSpec

open private one_le_Q Q_mono height_mono height_abs budget_le_Q ceil_Q_pos
  Q_pow_le ceil_Q_count two_le_Q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private modelClass from MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteModels
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem count_mono {A : ℝ} (hA : 2 ≤ A) {C D n : ℕ} (h : C ≤ D)
    (hn : ControlledCount A C n) : ControlledCount A D n :=
  hn.trans (InvSize.boundsMonotone A C D hA h).1

private theorem large_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D)
    {m : ℂ} (hm : LargeMean A C m) : LargeMean A D m :=
  (one_div_le_one_div_of_le (Real.exp_pos _) (Q_mono hA h)).trans hm

private theorem dense_mono {A : ℝ} (hA : 2 ≤ A) {C D n N : ℕ} (h : C ≤ D)
    (hn : Dense A C n N) : Dense A D n N :=
  ⟨hn.1, hn.2.1, (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _)
    (Q_mono hA h)).trans hn.2.2⟩

private theorem subspace_mono {A : ℝ} (hA : 2 ≤ A) {C D d : ℕ} (h : C ≤ D)
    {W : Submodule ℝ (Fin d → ℝ)} (hW : ControlledSubspace A C W) :
    ControlledSubspace A D W := by
  obtain ⟨m, B, hd, hm, hB, hi, hs⟩ := hW
  exact ⟨m, B, count_mono hA h hd, count_mono hA h hm,
    fun i j => (hB i j).trans (Q_mono hA h), hi, hs⟩

private theorem observable_mono {A : ℝ} (hA : 2 ≤ A) {C D t d : ℕ} (h : C ≤ D)
    {G : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold G t}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} (hF : ControlledObservable B A C F) :
    ControlledObservable B A D F := by
  obtain ⟨s, L, hs, hL, hsum, hb, hl⟩ := hF
  exact ⟨s, L, hs, hL, hsum.trans (Q_mono hA h), hb, hl⟩

private theorem model_height_mono {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {X : FilteredNilmanifold G t} {B : AdaptedIntegralBasis X d} {S T : ℝ}
    (hB : B.structureConstantsHeightAtMost S) (h : S ≤ T) :
    B.structureConstantsHeightAtMost T :=
  fun i j k => height_mono (hB i j k) h

private theorem nilsequence_mono {A : ℝ} (hA : 2 ≤ A) {C D t : ℕ} (h : C ≤ D)
    {B : Nilsequence.{u,v} t} (hB : B.IsControlled A C) : B.IsControlled A D :=
  ⟨count_mono hA h hB.1, model_height_mono hB.2.1 (Q_mono hA h),
    observable_mono hA h hB.2.2⟩

private theorem shift_mono {A : ℝ} (hA : 2 ≤ A) {C D t : ℕ} (h : C ≤ D)
    {φ : ShiftTest.{u,v} t} (hφ : φ.IsControlled A C) : φ.IsControlled A D := by
  obtain ⟨⟨⟨hd, hb, hf⟩, ho⟩, hv, m, b, hm, hc, hη⟩ := hφ
  exact ⟨⟨⟨count_mono hA h hd, model_height_mono hb (Q_mono hA h),
    fun α hα => subspace_mono hA h (hf α hα)⟩, observable_mono hA h ho⟩, hv, m, b,
    count_mono hA h hm, fun i j => height_mono (hc i j) (Q_mono hA h),
    fun i => height_mono (hη i) (Q_mono hA h)⟩

private theorem four_mono {A : ℝ} (hA : 2 ≤ A) {C D t : ℕ} (h : C ≤ D)
    {φ : ShiftTest.{u,v} t} {H K : Finset ℕ} (hKH : K ⊆ H)
    (hφ : HasFourShiftProperty A C H φ) : HasFourShiftProperty A D K φ := by
  intro h₁ hh₁ h₂ hh₂ h₃ hh₃ h₄ hh₄ heq x
  obtain ⟨B, hB, he⟩ := hφ h₁ (hKH hh₁) h₂ (hKH hh₂) h₃ (hKH hh₃) h₄ (hKH hh₄) heq x
  exact ⟨B, nilsequence_mono hA h hB, he⟩

private theorem observable_bounds {A : ℝ} {C t d : ℕ} {G : NilpotentLieGroup.{u,v}}
    {X : FilteredNilmanifold G t} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    (hF : ControlledObservable B A C F) : ObservableBounds B (Q A C) (Q A C) F := by
  obtain ⟨s, L, hs, hL, hsum, hb, hl⟩ := hF
  exact ⟨fun x => (hb x).trans (by linarith), fun x y =>
    (hl x y).trans (mul_le_mul_of_nonneg_right (by linarith) (quotientDistance_nonneg B x y))⟩

private theorem bounds_observable {A : ℝ} (hA : 2 ≤ A) {C t d : ℕ}
    {G : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold G t}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    (hF : ObservableBounds B (Q A C) (Q A C) F) : ControlledObservable B A (C + 1) F := by
  have h : Q A C + Q A C ≤ Q A (C + 1) := by
    have hq := one_le_Q hA C
    calc
      _ ≤ Q A C ^ 2 := by
        have hh : 2 ≤ Q A C := by
          have h₂ := Real.add_one_le_exp (1 : ℝ)
          norm_num at h₂
          exact h₂.trans (Real.exp_le_exp.mpr (one_le_pow₀ (by linarith : 1 ≤ A)))
        nlinarith
      _ ≤ _ := Q_pow_le hA C 1 2 (by decide)
  exact ⟨Q A C, Q A C, (Real.exp_pos _).le, (Real.exp_pos _).le, h, hF.1, hF.2⟩

private theorem controlled_lipschitzNorm {A : ℝ} {C t d : ℕ} {G : NilpotentLieGroup.{u,v}}
    {X : FilteredNilmanifold G t} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    (hF : ControlledObservable B A C F) :
    B.LipschitzObservable F ∧ B.lipschitzNorm F ≤ Q A C := by
  obtain ⟨s, L, hs, hL, hsum, hb, hl⟩ := hF
  refine ⟨⟨L, hL, hl⟩, ?_⟩
  unfold AdaptedIntegralBasis.lipschitzNorm
  let T := {c : ℝ | 0 ≤ c ∧ ∀ x y, ‖F x - F y‖ ≤ c * B.quotientDistance x y}
  have hi : sInf T ≤ L := csInf_le ⟨0, fun _ h => h.1⟩ (show L ∈ T from ⟨hL, hl⟩)
  exact (add_le_add (ciSup_le hb) hi).trans hsum

private theorem lipschitz_of_norm_le {t d : ℕ} {G : NilpotentLieGroup.{u,v}}
    {X : FilteredNilmanifold G t} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    {S R : ℝ} (hF : B.LipschitzObservable F) (hb : ∀ x, ‖F x‖ ≤ S)
    (hR : B.lipschitzNorm F ≤ R) (x y : X.Quotient) :
    ‖F x - F y‖ ≤ R * B.quotientDistance x y := by
  obtain ⟨c, hc, hl⟩ := hF
  let T := {L : ℝ | 0 ≤ L ∧ ∀ z w, ‖F z - F w‖ ≤ L * B.quotientDistance z w}
  have hsup : 0 ≤ ⨆ z, ‖F z‖ := (norm_nonneg (F x)).trans
    (le_ciSup ⟨S, by simpa [upperBounds] using hb⟩ x)
  have hi : sInf T ≤ R := by
    change (⨆ z, ‖F z‖) + sInf T ≤ R at hR
    linarith
  rcases (quotientDistance_nonneg B x y).eq_or_lt with he | hp
  · simpa only [← he, mul_zero] using hl x y
  · apply (div_le_iff₀ hp).mp
    exact (le_csInf (show T.Nonempty from ⟨c, hc, hl⟩)
      (fun L hL => (div_le_iff₀ hp).mpr (hL.2 x y))).trans hi

/-- A common zero character gives an observable on the quotient by the last bracket space. -/
theorem zeroFrequency : zeroFrequencyStatement.{u,v} := by
  intro t C
  obtain ⟨R, hquot⟩ := InvRankAlgebra.quotient.{u,v} t
  let J := max C ((C + 3) * (3 * R + 1))
  refine ⟨J + 2, ?_⟩
  intro A N l f H φ M hA hl _ hInput hzero
  obtain ⟨ht, hf, hH, hd, hφ, hfour, hM, htests⟩ := hInput
  let m := ⌈Q A C⌉₊
  have hJ : C ≤ J := le_max_left _ _
  have hD : C ≤ J + 2 := hJ.trans (Nat.le_add_right _ _)
  have hbudget : (GridsSpec.budget M.dimension m R : ℝ) ≤ Q A J :=
    (budget_le_Q C R hA hM.2.2.1.1).trans (Q_mono hA (le_max_right _ _))
  obtain ⟨P, Y, e, E, π, L, he, hE, _, _, hsurj, _, _, hlattice, _, hrank, hp, hdesc⟩ :=
    hquot M.group M.dimension m M.manifold M.basis l (ceil_Q_pos (A := A) C)
      (model_height_mono hM.2.2.1.2.1 (Nat.le_ceil _)) hl
  refine ⟨ht, hf, hH, dense_mono hA hD hd, shift_mono hA hD hφ,
    four_mono hA hD (fun _ h => h) hfour, ?_⟩
  intro h hh
  obtain ⟨p, F, hF, _, _, hchar, hcorr⟩ := htests h hh
  obtain ⟨q, hq⟩ := hp p
  obtain ⟨hLip, hnorm⟩ := controlled_lipschitzNorm hF
  obtain ⟨G, hG, hGval, _, hGnorm⟩ := hdesc F hLip (by
    intro z hz x
    have hv := hchar.2.2 ⟨z, hz⟩ x
    rw [hzero] at hv
    simpa [additivePhase] using hv)
  have hgBound : ∀ y, ‖G y‖ ≤ Q A C := by
    intro y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, rfl⟩ := hsurj b
    rw [hGval]
    exact (observable_bounds hF).1 _
  have hQE := Q_mono hA hJ
  have hQJ : Q A J ^ 2 ≤ Q A (J + 1) := Q_pow_le hA J 1 2 (by decide)
  have hgNorm : E.lipschitzNorm G ≤ Q A (J + 1) := by
    refine hGnorm.trans ?_
    calc
      _ ≤ Q A J ^ 2 := by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left (hnorm.trans hQE) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hbudget (Real.exp_pos _).le)
      _ ≤ _ := hQJ
  have hgObs : ControlledObservable E A (J + 2) G :=
    bounds_observable hA ⟨fun y => (hgBound y).trans (Q_mono hA (hJ.trans (Nat.le_add_right _ _))),
      lipschitz_of_norm_le hG hgBound hgNorm⟩
  let B : Nilsequence.{u,v} t := ⟨P, Y, e, E, q, G⟩
  refine ⟨B, ⟨count_mono hA hD ((show (e : ℝ) ≤ M.dimension by exact_mod_cast he).trans
    hM.2.2.1.1), model_height_mono hE (hbudget.trans (Q_mono hA (Nat.le_add_right _ _))),
    hgObs⟩, hrank, ?_⟩
  have heval (n : ℤ) : B.eval n = (M.sequence p F).eval n := by
    change G (QuotientGroup.mk (q.eval Y (n : ℝ))) =
      F (QuotientGroup.mk (p.eval M.manifold (n : ℝ)))
    rw [hq, hGval]
  exact large_mono hA hD (show Correlates A C N f φ h B by simpa only [Correlates, heval] using hcorr)

private theorem dense_fiber {α : Type*} [DecidableEq α] {A : ℝ} {C R N : ℕ}
    (hA : 2 ≤ A) (H : Finset ℕ) (S : Finset α) (color : ℕ → α)
    (hd : Dense A C H.card N) (hS : (S.card : ℝ) ≤ Q A R)
    (hcolor : ∀ h ∈ H, color h ∈ S) :
    ∃ a ∈ S, Dense A (max C R + 1) (H.filter (fun h => color h = a)).card N := by
  classical
  let D := max C R
  have hp : Q A C * (S.card : ℝ) ≤ Q A (D + 1) := by
    refine le_trans ?_ (Q_pow_le hA D 1 2 (by decide))
    rw [pow_two]
    exact mul_le_mul (Q_mono hA (le_max_left _ _))
      (hS.trans (Q_mono hA (le_max_right _ _))) (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hN : 0 < (N : ℝ) := by exact_mod_cast hd.1
  have hH : H.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (div_pos hN (Real.exp_pos _)).trans_le hd.2.2)
  obtain ⟨h, hh⟩ := hH
  obtain ⟨i, hi, hb⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (w := fun _ => (1 : ℝ)) (b := (N : ℝ) / Q A (D + 1))
    hcolor ⟨color h, hcolor h hh⟩ (by
      simp only [nsmul_eq_mul, Finset.sum_const, mul_one]
      refine le_trans ?_ hd.2.2
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (show 0 < Q A (D + 1) from Real.exp_pos _)
        (show 0 < Q A C from Real.exp_pos _)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hp hN.le])
  refine ⟨i, hi, hd.1, (Finset.card_filter_le _ _).trans hd.2.1, ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hb

private def pack {t : ℕ} (B : Nilsequence.{u,v} t) : Model.{u,v} t B.dimension :=
  ⟨B.group, B.manifold, B.basis⟩

private theorem sameData_symm {t d : ℕ} {A B : Model.{u,v} t d} (h : SameData A B) :
    SameData B A := ⟨fun i j k => (h.1 i j k).symm, fun i => (h.2 i).symm⟩

private theorem sameData_trans {t d : ℕ} {A B E : Model.{u,v} t d}
    (h : SameData A B) (hh : SameData B E) : SameData A E :=
  ⟨fun i j k => (h.1 i j k).trans (hh.1 i j k), fun i => (h.2 i).trans (hh.2 i)⟩

private theorem controlled_models (t C : ℕ) :
    ∃ R : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ n : ℕ, ∃ L : Fin n → Σ e, Model.{u,v} t e,
      (n : ℝ) ≤ Q A R ∧ ∀ B : Nilsequence.{u,v} t, B.IsControlled A C →
        ∃ j : Fin n, ∃ h : (L j).1 = B.dimension, SameData (h ▸ (L j).2) (pack B) := by
  obtain ⟨r, hr⟩ := FiniteModels.modelCount.{u,v} t
  let J := max 1 C
  refine ⟨(J + 2) * r, ?_⟩
  intro A hA
  let d := ⌊power A C⌋₊
  let M := Q A J
  obtain ⟨n, L, hL, hn⟩ := hr d M (two_le_Q hA (le_max_left _ _))
  have hd : (d : ℝ) ≤ power A C := Nat.floor_le (by unfold power; positivity)
  have hp : power A C ≤ power A J := (InvSize.boundsMonotone _ _ _ hA (le_max_right _ _)).1
  have hb : 1 + (d : ℝ) + Real.log (2 * M) ≤ A ^ (J + 2) := by
    have hlog : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show M = Real.exp (power A J) by rfl, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, pow_add]
    have hu : 1 ≤ power A J := one_le_pow₀ (by linarith)
    have hsq : (4 : ℝ) ≤ A ^ 2 := by nlinarith
    change _ ≤ power A J * A ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ power A J from zero_le_one.trans hu)]
  refine ⟨n, L, hn.trans (Real.exp_le_exp.mpr ?_), ?_⟩
  · unfold power
    rw [pow_mul]
    apply pow_le_pow_left₀ _ hb
    have hm : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by
      dsimp [M]
      linarith [one_le_Q hA J])
    positivity
  · intro B hB
    apply hL.2 B.dimension
    · exact Nat.le_floor hB.1
    · exact (FiniteModels.complexityFloor.{u,v} (pack B) (Real.exp_pos _).le).mpr
        (model_height_mono hB.2.1 (Q_mono hA (le_max_right _ _)))

private def sampleWeight {t : ℕ} (N : ℕ) (f : IntegerSequence)
    (φ : ShiftTest.{u,v} t) (h n : ℕ) : ℂ :=
  derivative N f h n * φ.eval h n

private theorem sampleWeight_le {A : ℝ} {C N t : ℕ} {f : IntegerSequence}
    {φ : ShiftTest.{u,v} t} (hf : OneBoundedOnSegment N f) (hφ : φ.IsControlled A C)
    (h n : ℕ) : ‖sampleWeight N f φ h n‖ ≤ Q A C := by
  have trunc (m : ℤ) : ‖truncateToSegment N f m‖ ≤ 1 := by
    unfold truncateToSegment
    split_ifs with hm
    · have hn : 1 ≤ m.toNat ∧ m.toNat ≤ N := by omega
      have he : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      simpa only [he] using hf m.toNat (Finset.mem_Icc.mpr hn)
    · simp
  have hφn : ‖φ.eval h n‖ ≤ Q A C := (observable_bounds hφ.1.2).1 _
  unfold sampleWeight derivative LocalUniformity.conjugate
  rw [norm_mul, norm_mul, norm_star]
  calc
    _ ≤ 1 * 1 * Q A C :=
      mul_le_mul (mul_le_mul (trunc _) (trunc _) (norm_nonneg _) (by norm_num))
        hφn (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem card_segment (N : ℕ) : (initialSegment N).card = N := by
  simp [initialSegment, Nat.card_Icc]

private theorem weightedMean_segment {Y : Type v} (N : ℕ)
    (e : Fin N ≃ (initialSegment N : Type)) (x : ℕ → Y) (w : ℕ → ℂ) (F : Y → ℂ) :
    weightedMean (fun i => x (e i)) (fun i => w (e i)) F =
      finiteAverage (initialSegment N) (fun n => w n * F (x n)) := by
  have hs : (∑ i, w (e i) * F (x (e i))) =
      ∑ n ∈ initialSegment N, w n * F (x n) := by
    rw [Equiv.sum_comp e (fun (i : (initialSegment N : Type)) => w i * F (x i))]
    exact Finset.sum_attach (initialSegment N) (fun n => w n * F (x n))
  rw [weightedMean, hs, finiteAverage, Finset.expect, card_segment]
  rw [NNRat.smul_def, div_eq_inv_mul, NNRat.cast_inv, NNRat.cast_natCast]

private def unaryIndex (t : ℕ) : MultiIndex 1 t ≃ Fin (t + 1) where
  toFun β := ⟨β.val 0, by
    have h := β.property
    simp [totalDegree] at h
    omega⟩
  invFun i := ⟨fun _ => i.val, by simpa [totalDegree, Fin.sum_univ_one] using Nat.le_of_lt_succ i.isLt⟩
  left_inv β := Subtype.ext (funext fun i => by fin_cases i; rfl)
  right_inv i := Fin.ext rfl

private def unaryMulti {G : NilpotentLieGroup.{u,v}} {t : ℕ} {X : FilteredLieGroup G t}
    (p : X.AdaptedPolynomial) : InvPolySpec.AdaptedPolynomial X 1 where
  coefficient β := p.coefficient (unaryIndex t β)
  mem_layer β := by
    have hw : totalDegree β.val = (unaryIndex t β).val := by
      simp only [totalDegree, Fin.sum_univ_one]
      rfl
    rw [hw]
    exact p.mem_layer (unaryIndex t β)

private def multiUnary {G : NilpotentLieGroup.{u,v}} {t : ℕ} {X : FilteredLieGroup G t}
    (p : InvPolySpec.AdaptedPolynomial X 1) : X.AdaptedPolynomial where
  coefficient i := p.coefficient ((unaryIndex t).symm i)
  mem_layer i := by
    have h := p.mem_layer ((unaryIndex t).symm i)
    change _ ∈ X.lieLayer (∑ _ : Fin 1, i.val) at h
    simpa using h

private theorem multiUnary_eval {G : NilpotentLieGroup.{u,v}} {t : ℕ} {X : FilteredLieGroup G t}
    (p : InvPolySpec.AdaptedPolynomial X 1) (x : Fin 1 → ℝ) :
    FilteredLieGroup.AdaptedPolynomial.eval (multiUnary p) (x 0) = p.eval x := by
  unfold FilteredLieGroup.AdaptedPolynomial.eval InvPolySpec.AdaptedPolynomial.eval
    InvPolySpec.AdaptedPolynomial.logPolynomial
  congr 1
  symm
  calc
    _ = ∑ β : MultiIndex 1 t, (x 0) ^ (unaryIndex t β).val • p.coefficient β := by
      simp only [monomial, Fin.prod_univ_one]
      rfl
    _ = _ := by
      simpa only [multiUnary, Equiv.symm_apply_apply] using
        (Equiv.sum_comp (unaryIndex t) (fun i => (x 0) ^ i.val • (multiUnary p).coefficient i))

private theorem unaryMulti_eval {G : NilpotentLieGroup.{u,v}} {t : ℕ} {X : FilteredLieGroup G t}
    (p : X.AdaptedPolynomial) (x : Fin 1 → ℝ) :
    (unaryMulti p).eval x = FilteredLieGroup.AdaptedPolynomial.eval p (x 0) := by
  rw [← multiUnary_eval]
  congr 1

private theorem dense_nonempty {A : ℝ} {C N : ℕ} {H : Finset ℕ}
    (h : Dense A C H.card N) : H.Nonempty := by
  apply Finset.card_pos.mp
  exact_mod_cast (div_pos (Nat.cast_pos.mpr h.1) (Real.exp_pos _)).trans_le h.2.2

private theorem identify_tests {t d e : ℕ} (A : Model.{u,v} t d) (B : Model.{u,v} t e)
    (hd : d = e) (hAB : SameData (hd ▸ A) B)
    (a : ℝ) (C : ℕ) (p : B.space.AdaptedPolynomial) (F : B.space.Quotient → ℂ)
    (hF : ControlledObservable B.basis a C F) :
    ∃ q : A.space.AdaptedPolynomial, ∃ G : A.space.Quotient → ℂ,
      ControlledObservable A.basis a C G ∧ AtomSpec.nilsequence G q = AtomSpec.nilsequence F p := by
  subst e
  obtain ⟨J⟩ := FiniteModels.identification.{u,v} A B hAB
  obtain ⟨s, L, hs, hL, hb, hsup, hLip⟩ := hF
  refine ⟨J.polynomial.symm p, F ∘ J.quotient,
    ⟨s, L, hs, hL, hb, fun x => hsup _, ?_⟩, ?_⟩
  · intro x y
    simpa only [Function.comp_apply, J.quotient_dist] using hLip (J.quotient x) (J.quotient y)
  · simpa only [Equiv.apply_symm_apply] using (J.nilsequence F (J.polynomial.symm p)).symm

/-- Pigeonhole the structure constants and the dimensions of the layers. The
chosen coordinate system comes from a test in the retained fiber. -/
private theorem sharedModel (t C : ℕ) :
    ∃ R : ℕ, ∀ (A : ℝ) (N l : ℕ) (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{u,v} t),
    2 ≤ A → Dense A C H.card N →
    (∀ h ∈ H, ∃ B : Nilsequence.{u,v} t,
      B.IsControlled A C ∧ RankAtMost B.manifold l ∧ Correlates A C N f φ h B) →
    ∃ (K : Finset ℕ) (d : ℕ) (M : Model.{u,v} t d), K ⊆ H ∧ Dense A R K.card N ∧
      ControlledCount A C d ∧ M.basis.structureConstantsHeightAtMost (Q A C) ∧
      RankAtMost M.space l ∧
      ∀ h ∈ K, ∃ p : M.space.AdaptedPolynomial, ∃ F : M.space.Quotient → ℂ,
        ControlledObservable M.basis A C F ∧
        LargeMean A C (finiteAverage (initialSegment N)
          (fun n => sampleWeight N f φ h n * AtomSpec.nilsequence F p n)) := by
  classical
  obtain ⟨R, hR⟩ := controlled_models.{u,v} t C
  refine ⟨max C R + 1, ?_⟩
  intro A N l f H φ hA hH hTests
  choose B hB hrank hcorr using hTests
  obtain ⟨n, L, hCount, hList⟩ := hR A hA
  have hhList (h : ℕ) (hh : h ∈ H) := hList (B h hh) (hB h hh)
  choose j hj hdata using hhList
  obtain ⟨h₀, hh₀⟩ := dense_nonempty hH
  let color (h : ℕ) := if hh : h ∈ H then j h hh else j h₀ hh₀
  obtain ⟨i, _, hi⟩ := dense_fiber hA H Finset.univ color hH
    (by simpa using hCount) (fun h _ => Finset.mem_univ _)
  let K := H.filter (fun h => color h = i)
  obtain ⟨h₁, hh₁⟩ := dense_nonempty (H := K) hi
  have hKH : K ⊆ H := Finset.filter_subset _ _
  let B₁ := B h₁ (hKH hh₁)
  have members (h : ℕ) (hh : h ∈ K) :
      ∃ e : (L i).1 = (B h (hKH hh)).dimension,
        SameData (e ▸ (L i).2) (pack (B h (hKH hh))) := by
    have hmem : h ∈ H := hKH hh
    have hc := (Finset.mem_filter.mp hh).2
    rw [show color h = j h hmem by simp [color, hmem]] at hc
    have hrep : ∃ e : (L (j h hmem)).1 = (B h hmem).dimension,
        SameData (e ▸ (L (j h hmem)).2) (pack (B h hmem)) := ⟨hj h hmem, hdata h hmem⟩
    exact Eq.mp (congrArg (fun j₀ : Fin n => ∃ e : (L j₀).1 = (B h hmem).dimension,
      SameData (e ▸ (L j₀).2) (pack (B h hmem))) hc) hrep
  obtain ⟨e₁, hd₁⟩ := members h₁ hh₁
  refine ⟨K, B₁.dimension, pack B₁, hKH, hi, (hB h₁ _).1, (hB h₁ _).2.1, hrank h₁ _, ?_⟩
  intro h hh
  obtain ⟨eh, hdₕ⟩ := members h hh
  have hd := e₁.symm.trans eh
  have hdata' : SameData (hd ▸ pack B₁) (pack (B h (hKH hh))) := by
    have aux {d₀ d₁ d₂ : ℕ} (P : Model.{u,v} t d₀) (Q : Model.{u,v} t d₁)
        (R : Model.{u,v} t d₂) (a : d₀ = d₁) (b : d₀ = d₂)
        (hQ : SameData (a ▸ P) Q) (hR : SameData (b ▸ P) R) :
        SameData ((a.symm.trans b) ▸ Q) R := by
      subst d₁ d₂
      exact sameData_trans (sameData_symm hQ) hR
    exact aux (L i).2 (pack B₁) (pack (B h (hKH hh))) e₁ eh hd₁ hdₕ
  obtain ⟨q, G, hG, heval⟩ := identify_tests (pack B₁) (pack (B h (hKH hh))) hd hdata' A C
    (B h (hKH hh)).trajectory (B h (hKH hh)).observable (hB h _).2.2
  refine ⟨q, G, hG, ?_⟩
  rw [heval]
  exact hcorr h (hKH hh)

private theorem central_coordinates (t C : ℕ) :
    ∃ R : ℕ, ∀ (A : ℝ) {d : ℕ} (M : Model.{u,v} t d) (l : ℕ),
      2 ≤ A → 0 < l → ControlledCount A C d →
      M.basis.structureConstantsHeightAtMost (Q A C) →
      ∃ e : ℕ, ∃ b : Module.Basis (Fin e) ℝ (lastBracketSpace M.space l),
        IsRationalCentralSpace M.space (lastBracketSpace M.space l) ∧
        ControlledCount A R e ∧ CentralBasisBounds M.basis b A R ∧ IsPeriodBasis (X := M.space) b := by
  obtain ⟨r, hRat⟩ := InvRankAlgebra.rationalBracketSpaces.{u,v} t
  let J := max C ((C + 3) * (3 * r + 1))
  obtain ⟨p, hp⟩ := InvVertical.periodBasis.{u,v} t t J
  refine ⟨max J p, ?_⟩
  intro A d M l hA hl hd hB
  let T := lastBracketSpace M.space l
  let m := ⌈Q A C⌉₊
  obtain ⟨H, ⟨hH, V, e, a, hV, ha⟩, hExp⟩ :=
    (hRat M.group d m M.space M.basis (ceil_Q_pos (A := A) C) (model_height_mono hB (Nat.le_ceil _))).1 l
  have hi : Function.Injective M.group.exp := (Bch.diffeomorphism M.group).1.injective
  have hset : (T : Set M.group.Algebra) = M.group.exp ⁻¹' (H : Set M.group.G) := by
    rw [hExp, Set.preimage_image_eq _ hi]
    rfl
  have ha' : V = T := SetLike.coe_injective (hV.trans hset.symm)
  subst V
  have hcentral : IsRationalCentralSpace M.space T :=
    ⟨fun Z x => ((InvRankAlgebra.lastSpaces.{u,v} M.group t M.space.toFilteredLieGroup).2.2
      l hl).2.2 Z Z.property x, H, hH, hset⟩
  have he : e ≤ d := by
    simpa only [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis M.basis.basis,
      Fintype.card_fin] using T.finrank_le
  have heA : ControlledCount A C e :=
    (show (e : ℝ) ≤ d by exact_mod_cast he).trans hd
  have hAJ : C ≤ J := le_max_left _ _
  have hBQ : (GridsSpec.budget d m r : ℝ) ≤ Q A J :=
    (budget_le_Q C r hA hd).trans (Q_mono hA (le_max_right _ _))
  obtain ⟨b, hb, _, _, hbc⟩ :=
    hp A M.group d e M.space M.basis T a hA (modelClass M) hcentral
      ⟨count_mono hA hAJ hd, model_height_mono hB (Q_mono hA hAJ),
        fun i j => height_mono (ha i j) hBQ⟩
  refine ⟨e, b, hcentral, count_mono hA (hAJ.trans (le_max_left _ _)) heA,
    ⟨count_mono hA (hAJ.trans (le_max_left _ _)) hd,
      model_height_mono hB (Q_mono hA (hAJ.trans (le_max_left _ _))),
      fun i j => height_mono (hbc i j) (Q_mono hA (le_max_right _ _))⟩, hb⟩

private theorem normalizedComponent (t C R : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (N l : ℕ) (f : IntegerSequence) (φ : ShiftTest.{u,v} t)
    {d e : ℕ} (M : Model.{u,v} t d) (b : Module.Basis (Fin e) ℝ (lastBracketSpace M.space l)),
    2 ≤ A → OneBoundedOnSegment N f → φ.IsControlled A C →
    CentralBasisBounds M.basis b A R → IsRationalCentralSpace M.space (lastBracketSpace M.space l) →
    ∀ (h : ℕ) (p : M.space.AdaptedPolynomial) (F : M.space.Quotient → ℂ),
    ControlledObservable M.basis A C F →
    LargeMean A C (finiteAverage (initialSegment N)
      (fun n => sampleWeight N f φ h n * AtomSpec.nilsequence F p n)) →
    ∃ (q : M.space.AdaptedPolynomial) (G : M.space.Quotient → ℂ)
      (η : lastBracketSpace M.space l →ₗ[ℝ] ℝ),
      ControlledObservable M.basis A D G ∧ FilteredLieGroup.AdaptedPolynomial.eval q 0 = 1 ∧
      (∀ i j, |M.basis.basis.repr (q.coefficient i) j| ≤ Q A D) ∧
      HasVerticalFrequency M.space η G ∧ FrequencyHeight b (Q A D) η ∧
      LargeMean A D (finiteAverage (initialSegment N)
        (fun n => sampleWeight N f φ h n * AtomSpec.nilsequence G q n)) := by
  let J := max C (R + 1)
  obtain ⟨V, hv⟩ := InvNormalize.normalization.{u,v} t t 1 J
  let U := max J V
  obtain ⟨W, hw⟩ := InvVertical.retention.{u,v} t t U C C
  let D := max (U + 1) W
  refine ⟨D, ?_⟩
  intro A N l f φ d e M b hA hf hφ hb hT h p F hF hmean
  have hJ : C ≤ J := le_max_left _ _
  have hRJ : R ≤ J := (Nat.le_add_right R 1).trans (le_max_right _ _)
  have hRU : R ≤ U := hRJ.trans (le_max_left _ _)
  let m := ⌈Q A R⌉₊
  have hm : (m : ℝ) ≤ Q A J := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Q A R from (Real.exp_pos _).le)
    have hq := one_le_Q hA R
    have hsq : Q A R + 1 ≤ Q A R ^ 2 := by
      have htwo : 2 ≤ Q A R := (Real.add_one_le_exp (power A R)).trans'
        (by have hp : 1 ≤ power A R := one_le_pow₀ (by linarith); linarith)
      nlinarith
    exact (hc.le.trans (hsq.trans (Q_pow_le hA R 1 2 (by decide)))).trans
      (Q_mono hA (le_max_right _ _))
  have hM : Model.HasComplexity M m := by
    simpa only [Nat.floor_natCast] using
      (FiniteModels.complexityFloor.{u,v} M (Nat.cast_nonneg (α := ℝ) m)).mpr
        (model_height_mono hb.2.1 (Nat.le_ceil _))
  obtain ⟨q, _, a, _, _, _, _, hq₀, hqB, hFa, hval, _, _⟩ :=
    hv M.basis A m hA (count_mono hA hRJ hb.1) (ceil_Q_pos (A := A) R) hm hM
      (modelClass M) (unaryMulti p) F (observable_bounds (observable_mono hA hJ hF))
  let F' : M.space.Quotient → ℂ := fun x => F (a • x)
  have hFB : ObservableBounds M.basis (Q A U) (Q A U) F' := by
    have hQ := Q_mono hA (le_max_right J V)
    exact ⟨fun x => (hFa.1 x).trans hQ, fun x y => (hFa.2 x y).trans
      (mul_le_mul_of_nonneg_right hQ (quotientDistance_nonneg M.basis x y))⟩
  obtain ⟨modes, η, G, hexp, hret⟩ :=
    hw A M.group d e M.space M.basis _ b F' hA (modelClass M) hT
      ⟨count_mono hA hRU hb.1, model_height_mono hb.2.1 (Q_mono hA hRU),
        fun i j => height_mono (hb.2.2 i j) (Q_mono hA hRU)⟩ hFB
  let q' := multiUnary q
  let x (n : ℕ) : M.space.Quotient := QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval q' (n : ℝ))
  let idx : Fin N ≃ (initialSegment N : Type) :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using card_segment N)).symm
  have htest (n : ℕ) : F' (x n) = AtomSpec.nilsequence F p n := by
    have h := hval (fun _ : Fin 1 => (n : ℤ))
    rw [← multiUnary_eval] at h
    simpa only [F', x, q',
      unaryMulti_eval, Int.cast_natCast, AtomSpec.nilsequence] using h
  obtain ⟨i, hi⟩ := hret N (fun i => x (idx i)) (fun i => sampleWeight N f φ h (idx i))
    (fun _ => sampleWeight_le hf hφ _ _) (by
      rw [weightedMean_segment]
      simpa only [htest] using hmean)
  rw [weightedMean_segment] at hi
  have hcomp := hexp.2.2.1 i
  refine ⟨q', G i, η i, observable_mono hA (le_max_left _ _) (bounds_observable hA hcomp.2.2),
    ?_, ?_, hcomp.1, fun j => height_mono (hcomp.2.1 j) (Q_mono hA (le_max_right _ _)),
    large_mono hA (le_max_right _ _) hi⟩
  · simpa only [q', ← multiUnary_eval, Pi.zero_apply] using hq₀
  · intro i j
    exact (hqB ((unaryIndex t).symm i) j).trans
      (Q_mono hA ((le_max_right J V).trans ((Nat.le_add_right U 1).trans (le_max_left _ _))))

private theorem frequency_fiber {A : ℝ} (hA : 2 ≤ A) {C R D N e : ℕ}
    {V : Type u} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin e) ℝ V)
    (H : Finset ℕ) (η : (h : ℕ) → h ∈ H → V →ₗ[ℝ] ℝ)
    (hd : Dense A C H.card N) (he : ControlledCount A R e)
    (hη : ∀ h hh i, ∃ z : ℤ, η h hh (b i) = (z : ℝ) ∧ |(z : ℝ)| ≤ Q A D) :
    ∃ K : Finset ℕ, ∃ (h₀ : ℕ) (hh₀ : h₀ ∈ H),
      ∃ hKH : K ⊆ H, Dense A (max C (R + (max 1 D + 3)) + 1) K.card N ∧
        ∀ h (hh : h ∈ K), η h (hKH hh) = η h₀ hh₀ := by
  classical
  let m := ⌈Q A D⌉₊
  let S := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have zeroS : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr (by constructor <;> omega)
  choose z hz hzb using hη
  let color (h : ℕ) : Fin e → (S : Type) := fun i =>
    if hh : h ∈ H then ⟨z h hh i, Finset.mem_Icc.mpr (by
      have hb := (hzb h hh i).trans (Nat.le_ceil (Q A D))
      rw [abs_le] at hb
      exact_mod_cast hb)⟩ else ⟨0, zeroS⟩
  have hcount : (Fintype.card (Fin e → (S : Type)) : ℝ) ≤ Q A (R + (max 1 D + 3)) := by
    have hSc : S.card = 2 * m + 1 := by
      dsimp [S]
      rw [Int.card_Icc]
      omega
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hSc, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    refine (pow_le_pow_left₀ (by positivity) (ceil_Q_count hA D) e).trans ?_
    unfold Q power
    rw [← Real.exp_nat_mul, Real.exp_le_exp, pow_add A R (max 1 D + 3)]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  obtain ⟨code, _, hc⟩ := dense_fiber hA H Finset.univ color hd (by simpa using hcount)
    (fun _ _ => Finset.mem_univ _)
  let K := H.filter (fun h => color h = code)
  have hKH : K ⊆ H := Finset.filter_subset _ _
  obtain ⟨h₀, hh₀⟩ := dense_nonempty (H := K) hc
  refine ⟨K, h₀, hKH hh₀, hKH, hc, ?_⟩
  intro h hh
  have hc' := (Finset.mem_filter.mp hh).2.trans (Finset.mem_filter.mp hh₀).2.symm
  apply b.ext
  intro i
  have hv := congrArg (fun c : Fin e → (S : Type) => (c i : ℤ)) hc'
  simp only [color, dite_eq_left (hKH hh), dite_eq_left (hKH hh₀)] at hv
  rw [hz, hz, hv]

/-- Extract a normalized common model with one retained vertical frequency. -/
theorem commonModel : commonModelStatement.{u,v} := by
  classical
  intro t C
  obtain ⟨S, hShare⟩ := sharedModel.{u,v} t C
  obtain ⟨R, hCentral⟩ := central_coordinates.{u,v} t C
  obtain ⟨E, hComponent⟩ := normalizedComponent.{u,v} t C R
  let L := max S (R + (max 1 E + 3)) + 1
  let D := max C (max R (max E L))
  refine ⟨D, ?_⟩
  intro A N l f H φ hA hl _ hInput
  obtain ⟨ht, hf, hH, hd, hφ, hfour, htests⟩ := hInput
  obtain ⟨J, d, M, hJH, hdJ, hdM, hMb, hMr, htestsJ⟩ :=
    hShare A N l f H φ hA hd htests
  obtain ⟨e, b, hT, he, hb, hperiod⟩ := hCentral A M l hA hl hdM hMb
  have components (h : ℕ) (hh : h ∈ J) :
      ∃ (q : M.space.AdaptedPolynomial) (G : M.space.Quotient → ℂ)
        (η : lastBracketSpace M.space l →ₗ[ℝ] ℝ),
        ControlledObservable M.basis A E G ∧ FilteredLieGroup.AdaptedPolynomial.eval q 0 = 1 ∧
        (∀ i j, |M.basis.basis.repr (q.coefficient i) j| ≤ Q A E) ∧
        HasVerticalFrequency M.space η G ∧ FrequencyHeight b (Q A E) η ∧
        LargeMean A E (finiteAverage (initialSegment N)
          (fun n => sampleWeight N f φ h n * AtomSpec.nilsequence G q n)) := by
    obtain ⟨p, F, hF, hmean⟩ := htestsJ h hh
    exact hComponent A N l f φ M b hA hf hφ hb hT h p F hF hmean
  choose q G η hG hq₀ hqB hfreq hheight hmean using components
  have intCode (h : ℕ) (hh : h ∈ J) (i : Fin e) :
      ∃ z : ℤ, η h hh (b i) = (z : ℝ) ∧ |(z : ℝ)| ≤ Q A E := by
    obtain ⟨z, hz⟩ := (hfreq h hh).2.1 (b i) ((hperiod (b i)).2 (fun j => by
      by_cases hj : i = j
      · subst j
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Ne.symm hj]⟩))
    exact ⟨z, hz, hz ▸ height_abs (hheight h hh i)⟩
  obtain ⟨K, h₀, hh₀, hKJ, hdK, heq⟩ := frequency_fiber hA b J η hdJ he intCode
  let X : CommonModel.{u,v} t l := ⟨M.group, M.space, d, M.basis, e, b, η h₀ hh₀⟩
  have hcD : C ≤ D := le_max_left _ _
  have hrD : R ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have heD : E ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlD : L ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKH := hKJ.trans hJH
  refine ⟨K, X, hKH, ht, hf, hKH.trans hH, dense_mono hA hlD hdK,
    shift_mono hA hcD hφ, four_mono hA hcD hKH hfour,
    ⟨hMr, count_mono hA hrD he,
      ⟨count_mono hA hrD hb.1, model_height_mono hb.2.1 (Q_mono hA hrD),
        fun i j => height_mono (hb.2.2 i j) (Q_mono hA hrD)⟩,
      fun j => height_mono (hheight h₀ hh₀ j) (Q_mono hA heD)⟩, ?_⟩
  intro h hh
  have hj := hKJ hh
  refine ⟨q h hj, G h hj, observable_mono hA heD (hG h hj), hq₀ h hj,
    fun i j => (hqB h hj i j).trans (Q_mono hA heD), ?_, large_mono hA heD (hmean h hj)⟩
  change HasVerticalFrequency M.space (η h₀ hh₀) (G h hj)
  rw [← heq h hh]
  exact hfreq h hj

/-- Exposing the witnesses of the rank invariant allows the reduction to
retain a subset of the given shifts and keep their fixed test. -/
theorem rankCorrelation_iff_exists_on (A : ℝ) (C N t l : ℕ) (f : IntegerSequence) :
    RankCorrelation.{u,v} A C N t l f ↔
      ∃ (H : Finset ℕ) (φ : ShiftTest.{u,v} t), RankCorrelationOn A C N l f H φ := by
  constructor
  · rintro ⟨ht, hf, H, φ, hH, hd, hφ, hfour, htests⟩
    exact ⟨H, φ, ht, hf, hH, hd, hφ, hfour, htests⟩
  · rintro ⟨H, φ, ht, hf, hH, hd, hφ, hfour, htests⟩
    exact ⟨ht, hf, H, φ, hH, hd, hφ, hfour, htests⟩

end
end LocalUniformity.InvCommonModel
