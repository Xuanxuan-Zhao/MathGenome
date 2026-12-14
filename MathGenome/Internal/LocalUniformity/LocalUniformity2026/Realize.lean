import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Realize
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RealizeRestriction
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RealizeTaggedStep
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvCommonModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagFour
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvUnit
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RealizeShiftProducts
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RealizeRestriction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RealizeTaggedStep
open scoped BigOperators

namespace LocalUniformity.Realize

universe u v a b

noncomputable section

open InvCommonModelSpec InvRankDataSpec InvSizeSpec InvMultidegreeDataSpec

open private dense_mono shift_mono four_mono nilsequence_mono large_mono model_height_mono
  dense_fiber from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvCommonModel
open private filtration_nilpotent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private Q_mono Q_pow_le one_le_Q height_abs from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private count_add controlledObservable_product from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RealizeShiftProducts

private theorem lastLayer_eq_bot (B : Nilsequence t) (hrank : RankAtMost B.manifold 0) : B.manifold.layer t = ⊥ := by
  let Y := B.manifold
  have h : Filtration.lieLayerSpace Y.toFilteredLieGroup t = ⊥ := by
    rw [← (InvRankAlgebra.lastSpaces B.group t Y.toFilteredLieGroup).1]
    exact hrank
  refine bot_unique fun g hg => ?_
  have hl : B.group.log g ∈ Filtration.lieLayerSpace Y.toFilteredLieGroup t := by
    rw [← SetLike.mem_coe, InvRankAlgebra.layer B.group t Y.toFilteredLieGroup]
    change B.group.exp (B.group.log g) ∈ Y.layer t
    rwa [(Bch.diffeomorphism B.group).2.1]
  rw [h, Submodule.mem_bot] at hl
  rw [Subgroup.mem_bot, ← (Bch.diffeomorphism B.group).2.1 g, hl]
  exact (ExpDerivative.exponential B.group).1.1

private theorem lowerDegree_of_rankZero {t : ℕ} (ht : 1 ≤ t) {A : ℝ} {C : ℕ}
    (B : Nilsequence.{u, v} t) (hB : B.IsControlled A C)
    (hrank : RankAtMost B.manifold 0) :
    ∃ D : Nilsequence.{u, v} (t - 1), D.IsControlled A C ∧ D.eval = B.eval := by
  cases t with
  | zero => omega
  | succ k =>
    have hb := lastLayer_eq_bot B hrank
    let D : Nilsequence.{u, v} k :=
      ⟨B.group, InvTagFour.lowerDegree hb, B.dimension,
        InvTagFour.lowerDegreeBasis hb B.basis,
        InvTagFour.lowerDegreePolynomial hb B.trajectory, B.observable⟩
    have hc (xs : List B.group.G) (x y : B.group.G) :
        D.basis.chainCost x xs y = B.basis.chainCost x xs y := by
      induction xs generalizing x with
      | nil => rfl
      | cons z zs ih =>
        simp only [AdaptedIntegralBasis.chainCost, ih]
        rfl
    have hdist (x y : D.manifold.Quotient) :
        D.basis.quotientDistance x y = B.basis.quotientDistance x y := by
      unfold AdaptedIntegralBasis.quotientDistance AdaptedIntegralBasis.chainDistance
      simp only [hc]
      rfl
    obtain ⟨hd, hbasis, s, L, hs, hL, hbound, hsup, hlip⟩ := hB
    refine ⟨D, ⟨hd, hbasis, s, L, hs, hL, hbound, hsup, ?_⟩,
      funext fun n => congrArg (fun g => B.observable (QuotientGroup.mk g))
        (InvTagFour.lowerDegreePolynomial_eval hb B.trajectory (n : ℝ))⟩
    intro x y
    rw [hdist]
    exact hlip x y

private theorem iterateRankReduction (step : RealizeSpec.rankStepStatement.{u,v})
    {t : ℕ} (ht : 1 ≤ t) (l : ℕ) (hlt : l ≤ t) :
    ∀ C, ∃ D L : ℕ, ∀ (A : ℝ) (N : ℕ) (f : IntegerSequence)
      (H : Finset ℕ) (φ : ShiftTest.{u,v} t),
      2 ≤ A → LongEnough A L N →
      RankCorrelationOn A C N l f H φ →
      ∃ (K : Finset ℕ) (ψ : ShiftTest.{u,v} t),
        K ⊆ H ∧ ψ.ambientDegree ≤ max φ.ambientDegree (t + 1) ∧
        RankCorrelationOn A D N 0 f K ψ := by
  induction l with
  | zero =>
    intro C
    exact ⟨C, 0, fun _ _ _ H φ _ _ h => ⟨H, φ, fun _ hh => hh, le_max_left _ _, h⟩⟩
  | succ l ih =>
    intro C
    obtain ⟨E, L₁, hstep⟩ := step t C ht
    obtain ⟨D, L₂, hiter⟩ := ih (Nat.le_of_succ_le hlt) E
    refine ⟨D, max L₁ L₂, ?_⟩
    intro A N f H φ hA hN hIn
    have length_mono {L : ℕ} (h : L ≤ max L₁ L₂) : LongEnough A L N :=
      ⟨hN.1, ((InvSize.boundsMonotone A L (max L₁ L₂) hA h).1).trans hN.2⟩
    obtain ⟨H', φ', hsub, hdeg, hRank⟩ := hstep A N (l + 1) f H φ hA
      (length_mono (le_max_left _ _)) (Nat.succ_pos l) hlt hIn
    obtain ⟨K, ψ, hK, hdeg', hZero⟩ := hiter A N f H' φ' hA
      (length_mono (le_max_right _ _)) hRank
    exact ⟨K, ψ, hK.trans hsub, hdeg'.trans (max_le hdeg (le_max_right _ _)), hZero⟩

/-- Iterate the rank step and remove the vacuous last layer from each residual. -/
theorem postReduction_of_rankStep (step : RealizeSpec.rankStepStatement.{u,v}) :
    RealizeSpec.postReductionStatement.{u,v} := by
  intro t C ht
  obtain ⟨D, L, hIter⟩ := iterateRankReduction step ht t le_rfl C
  refine ⟨D, L, ?_⟩
  intro A N f H φ hA hN hIn
  obtain ⟨K, ψ, hsub, hdeg, _, hf, hK, hd, hψ, _, hcorr⟩ :=
    hIter A N f H φ hA hN hIn
  refine ⟨K, ψ, hsub, hdeg, hf, hK, hd, hψ, ?_⟩
  intro h hh
  obtain ⟨B, hB, hZero, hMean⟩ := hcorr h hh
  obtain ⟨B', hB', heval⟩ := lowerDegree_of_rankZero ht B hB hZero
  exact ⟨B', hB', by simpa only [Correlates, heval] using hMean⟩

private theorem class_bound_of_ambientDegree {t : ℕ} (ψ : ShiftTest.{u,v} t)
    (hψ : ψ.ambientDegree ≤ t + 1) : ψ.group.lowerCentral (t + 2) = ⊥ := by
  have h := filtration_nilpotent ψ.manifold.toFilteredLieGroup
  change LieModule.lowerCentralSeries ℝ ψ.group.Algebra ψ.group.Algebra ψ.ambientDegree = ⊥ at h
  change LieModule.lowerCentralSeries ℝ ψ.group.Algebra ψ.group.Algebra (t + 1) = ⊥
  exact eq_bot_iff.mpr ((LieModule.antitone_lowerCentralSeries ℝ ψ.group.Algebra
    ψ.group.Algebra hψ).trans h.le)

private theorem coordinate_correlation {A : ℝ} {C D N r : ℕ} (hA : 2 ≤ A)
    (F : ℕ → ℂ) (Θ : ℕ → EuclideanSpace ℂ (Fin r))
    (hr : (r : ℝ) ≤ Q A D) (hΘ : ∀ n, ‖Θ n‖ = 1)
    (hF : LargeMean A C (finiteAverage (initialSegment N) F)) :
    ∃ j : Fin r, LargeMean A (max C D + 1)
      (finiteAverage (initialSegment N) fun n => (F n * conjugate (Θ n j)) * Θ n j) := by
  classical
  let g (n : ℕ) (j : Fin r) := (F n * conjugate (Θ n j)) * Θ n j
  let μ (j : Fin r) := finiteAverage (initialSegment N) fun n => g n j
  have hinsert (n : ℕ) : F n = ∑ j, g n j := InvUnit.insertion ℕ r F Θ hΘ n
  have hsum : finiteAverage (initialSegment N) F = ∑ j, μ j := by
    unfold μ finiteAverage
    rw [← Finset.expect_sum_comm]
    exact Finset.expect_congr rfl fun n _ => hinsert n
  have hprec : (r : ℝ) * precision A (max C D + 1) ≤ precision A C := by
    have hproduct : (r : ℝ) * Q A C ≤ Q A (max C D + 1) := by
      refine le_trans ?_ (Q_pow_le hA (max C D) 1 2 (by decide))
      rw [pow_two]
      exact mul_le_mul (hr.trans (Q_mono hA (le_max_right _ _)))
        (Q_mono hA (le_max_left _ _)) (Real.exp_pos _).le (Real.exp_pos _).le
    unfold precision
    rw [mul_one_div]
    exact (div_le_div_iff₀ (show 0 < Q A (max C D + 1) from Real.exp_pos _)
      (show 0 < Q A C from Real.exp_pos _)).mpr (by simpa using hproduct)
  by_contra! h
  have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty := by
    by_contra hEmpty
    have hzero : (Finset.univ : Finset (Fin r)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    unfold LargeMean at hF
    rw [hsum, hzero, Finset.sum_empty, norm_zero] at hF
    exact (not_le_of_gt (one_div_pos.mpr (Real.exp_pos _))) hF
  have hlt : (∑ j, ‖μ j‖) < (r : ℝ) * precision A (max C D + 1) := by
    have hh (j : Fin r) : ‖μ j‖ < precision A (max C D + 1) := lt_of_not_ge (h j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_lt_sum_of_nonempty hnonempty (fun j _ => hh j))
  apply (not_lt_of_ge hF)
  rw [hsum]
  exact (norm_sum_le _ _).trans_lt (hlt.trans_le hprec)

/-- Choose a coordinate of the same vector test on a dense common set of shifts. -/
theorem selectCoordinate {A : ℝ} {C D N r : ℕ} (hA : 2 ≤ A)
    (H : Finset ℕ) (F : ℕ → ℕ → ℂ) (Θ : ℕ → ℕ → EuclideanSpace ℂ (Fin r))
    (hd : Dense A C H.card N) (hr : (r : ℝ) ≤ Q A D)
    (hΘ : ∀ h ∈ H, ∀ n, ‖Θ h n‖ = 1)
    (hF : ∀ h ∈ H, LargeMean A C (finiteAverage (initialSegment N) (F h))) :
    ∃ (K : Finset ℕ) (j : Fin r), K ⊆ H ∧ Dense A (max C D + 1) K.card N ∧
      ∀ h ∈ K, LargeMean A (max C D + 1)
        (finiteAverage (initialSegment N) fun n =>
          (F h n * conjugate (Θ h n j)) * Θ h n j) := by
  classical
  have hchoose (h : ℕ) (hh : h ∈ H) :=
    coordinate_correlation hA (F h) (Θ h) hr (hΘ h hh) (hF h hh)
  have hH : H.Nonempty := Finset.card_pos.mp (by
    have hN : (0 : ℝ) < N := by exact_mod_cast hd.1
    exact_mod_cast (div_pos hN (Real.exp_pos _)).trans_le hd.2.2)
  obtain ⟨h₀, hh₀⟩ := hH
  let color (h : ℕ) : Fin r := if hh : h ∈ H then (hchoose h hh).choose else
    (hchoose h₀ hh₀).choose
  obtain ⟨j, _, hj⟩ := dense_fiber hA H Finset.univ color hd
    (by simpa using hr) (fun _ _ => Finset.mem_univ _)
  refine ⟨H.filter (fun h => color h = j), j, Finset.filter_subset _ _, hj, ?_⟩
  intro h hh
  obtain ⟨hh, hc⟩ := Finset.mem_filter.mp hh
  have hm := (hchoose h hh).choose_spec
  change color h = j at hc
  rw [show color h = (hchoose h hh).choose from dite_eq_left hh] at hc
  rwa [hc] at hm

/-- The only branch that needs the tagged model has nonzero common frequency. -/
private def NonzeroRankStep : Prop :=
  ∀ t l C : ℕ, 1 ≤ t → 1 ≤ l → l ≤ t → ∃ D length : ℕ,
    ∀ (A : ℝ) (N : ℕ) (f : IntegerSequence) (H : Finset ℕ)
      (φ : ShiftTest.{u,v} t) (M : CommonModel.{u,v} t l),
      2 ≤ A → LongEnough A length N → CommonCorrelationOn A C N f H φ M →
      M.frequency ≠ 0 →
      ∃ (K : Finset ℕ) (ψ : ShiftTest.{u,v} t),
        K ⊆ H ∧ ψ.ambientDegree ≤ max φ.ambientDegree (t + 1) ∧
        RankCorrelationOn A D N (l - 1) f K ψ

private theorem rankCorrelation_mono {A : ℝ} {C D N t l : ℕ}
    (hA : 2 ≤ A) (hCD : C ≤ D) {f : IntegerSequence} {H : Finset ℕ}
    {φ : ShiftTest.{u,v} t} (h : RankCorrelationOn A C N l f H φ) :
    RankCorrelationOn A D N l f H φ := by
  obtain ⟨ht, hf, hH, hd, hφ, hfour, hcorr⟩ := h
  refine ⟨ht, hf, hH, dense_mono hA hCD hd, shift_mono hA hCD hφ,
    four_mono hA hCD (fun _ h => h) hfour, ?_⟩
  intro k hk
  obtain ⟨B, hB, hrank, hm⟩ := hcorr k hk
  exact ⟨B, nilsequence_mono hA hCD hB, hrank, large_mono hA hCD hm⟩

/-- Normalize once before branching. Both budgets are uniform over all input ranks. -/
private theorem rankStep_of_nonzero (step : NonzeroRankStep.{u,v}) :
    RealizeSpec.rankStepStatement.{u,v} := by
  classical
  intro t C ht
  obtain ⟨E, hcommon⟩ := InvCommonModel.commonModel.{u,v} t C
  obtain ⟨D₀, hzero⟩ := InvCommonModel.zeroFrequency.{u,v} t E
  let Δ := ↥(Finset.Icc 1 t)
  let : Fintype Δ := inferInstanceAs (Fintype ↥(Finset.Icc 1 t))
  let chooseBudget (i : Δ) :=
    step t i.val E ht (Finset.mem_Icc.mp i.property).1 (Finset.mem_Icc.mp i.property).2
  let d (i : Δ) := (chooseBudget i).choose
  let length (i : Δ) := (chooseBudget i).choose_spec.choose
  let D := max D₀ (Finset.univ.sup d)
  let L := Finset.univ.sup length
  refine ⟨D, L, ?_⟩
  intro A N l f H φ hA hN hl hlt hIn
  obtain ⟨H', M, hsub, hM⟩ := hcommon A N l f H φ hA hl hlt hIn
  by_cases hz : M.frequency = 0
  · exact ⟨H', φ, hsub, le_max_left _ _,
      rankCorrelation_mono hA (le_max_left _ _) (hzero A N l f H' φ M hA hl hlt hM hz)⟩
  · let i : Δ := ⟨l, Finset.mem_Icc.mpr ⟨hl, hlt⟩⟩
    have hiL : length i ≤ L := Finset.le_sup (Finset.mem_univ i)
    have hiD : d i ≤ D :=
      (Finset.le_sup (f := d) (Finset.mem_univ i)).trans (le_max_right _ _)
    have hN' : LongEnough A (length i) N :=
      ⟨hN.1, ((InvSize.boundsMonotone A _ _ hA hiL).1).trans hN.2⟩
    obtain ⟨K, ψ, hK, hdeg, hrank⟩ :=
      (chooseBudget i).choose_spec.choose_spec A N f H' φ M hA hN' hM hz
    exact ⟨K, ψ, hK.trans hsub, hdeg, rankCorrelation_mono hA hiD hrank⟩

/-- Pigeonhole a single coordinate after expansion of the common unit vector.
The hypotheses express the evaluations of the fixed tests and the residuals
on the same family of model points. -/
theorem rankReduction_of_coordinateTests {t l C D E N r : ℕ} {A : ℝ}
    (hA : 2 ≤ A) (ht : 1 ≤ t) (f : IntegerSequence) (H : Finset ℕ)
    (hf : OneBoundedOnSegment N f) (hH : H ⊆ initialSegment N) (hd : Dense A C H.card N)
    (F : ℕ → ℤ → ℂ) (φ : ℤ → ℤ → ℂ) (Θ : ℕ → ℤ → EuclideanSpace ℂ (Fin r))
    (hr : (r : ℝ) ≤ Q A D) (hΘ : ∀ h ∈ H, ∀ n, ‖Θ h n‖ = 1)
    (hMean : ∀ h ∈ H, LargeMean A C (finiteAverage (initialSegment N) fun n =>
      derivative N f h n * φ h n * F h n))
    (ψ : Fin r → ShiftTest.{u,v} t)
    (hψ : ∀ j, (ψ j).IsControlled A E ∧ HasFourShiftProperty A E H (ψ j))
    (heψ : ∀ j h, h ∈ H → ∀ n : ℤ, (ψ j).eval h n = φ h n * Θ h n j)
    (hR : ∀ j h, h ∈ H → ∃ R : Nilsequence.{u,v} t, R.IsControlled A E ∧
      RankAtMost R.manifold (l - 1) ∧
      ∀ n : ℤ, R.eval n = F h n * conjugate (Θ h n j)) :
    ∃ (K : Finset ℕ) (j : Fin r),
      K ⊆ H ∧ RankCorrelationOn A (max (max C D + 1) E) N (l - 1) f K (ψ j) := by
  obtain ⟨K, j, hK, hdK, hKMean⟩ :=
    selectCoordinate hA H (fun h n => derivative N f h n * φ h n * F h n)
      (fun h n => Θ h n) hd hr (fun h hh n => hΘ h hh n) hMean
  refine ⟨K, j, hK, ht, hf, hK.trans hH, dense_mono hA (le_max_left _ _) hdK,
    shift_mono hA (le_max_right _ _) (hψ j).1,
    four_mono hA (le_max_right _ _) hK (hψ j).2, ?_⟩
  intro h hh
  obtain ⟨R, hRc, hRank, he⟩ := hR j h (hK hh)
  refine ⟨R, nilsequence_mono hA (le_max_right _ _) hRc, hRank,
    large_mono hA (le_max_left _ _) ?_⟩
  have hprod (n : ℕ) : derivative N f h n * (ψ j).eval h n * R.eval n =
      ((derivative N f h n * φ h n * F h n) * conjugate (Θ h n j)) * Θ h n j := by
    rw [heψ j h (hK hh), he]
    ring
  simpa only [hprod] using hKMean h hh

/-- The termwise product filtration preserves the degree of the four-shift
residual models, even when the two model groups live in different universes. -/
theorem controlledNilsequence_mul {A : ℝ} {C k : ℕ} (hA : 2 ≤ A)
    {f g : IntegerSequence}
    (hf : IsControlledNilsequence.{u,v} A C k f)
    (hg : IsControlledNilsequence.{a,b} A C k g) :
    IsControlledNilsequence.{max u a,max v b} A (C + 1) k (fun n => f n * g n) := by
  obtain ⟨F, hF, rfl⟩ := hf
  obtain ⟨G, hG, rfl⟩ := hg
  obtain ⟨P, M, B, e, π₁, π₂, _, _, _, _, hπ₁, hπ₂, hheight, hdist, _, hpoly⟩ :=
    CircleModel.product F.basis G.basis
  obtain ⟨p, hp⟩ := hpoly F.trajectory G.trajectory
  have hd := count_add hA hF.1 hG.1
  let Y : Nilsequence.{max u a,max v b} (max k k) :=
    ⟨P, M, F.dimension + G.dimension, B, p, fun x => F.observable (π₁ x) * G.observable (π₂ x)⟩
  have hY : Y.IsControlled A (C + 1) :=
    ⟨hd, model_height_mono (hheight (Q A C) (one_le_Q hA C) hF.2.1 hG.2.1)
      (Q_mono hA (Nat.le_succ _)),
      controlledObservable_product hA B π₁ π₂ hdist hF.2.2 hG.2.2⟩
  have hval : Y.eval = fun n => F.eval n * G.eval n := by
    funext n
    change F.observable (π₁ (QuotientGroup.mk (p.eval M n))) *
        G.observable (π₂ (QuotientGroup.mk (p.eval M n))) = _
    rw [hπ₁, hπ₂, hp]
    rfl
  have transport {i k : ℕ} (e : i = k) (P : Nilsequence.{max u a,max v b} i)
      (hP : P.IsControlled A (C + 1)) (hval : P.eval = fun n => F.eval n * G.eval n) :
      IsControlledNilsequence.{max u a,max v b} A (C + 1) k
        (fun n => F.eval n * G.eval n) := by
    subst k
    exact ⟨P, hP, hval⟩
  exact transport (max_self k) Y hY hval

/-- The linear mode cancels in the four-shift expression. The remaining
expression is the product of the four-shift tests for the two factors. -/
private theorem fourShiftProperty_mulMode {t C : ℕ} {A : ℝ} (hA : 2 ≤ A)
    {H : Finset ℕ} {φ ψ : ShiftTest.{u,v} t}
    (hφ : HasFourShiftProperty A C H φ) (mode : IntegerSequence)
    (hmode : ∀ n x : ℤ, mode n * mode (n + x) * conjugate (mode n * mode (n + x)) = 1)
    (w : ℕ → IntegerSequence)
    (heval : ∀ h ∈ H, ∀ n : ℤ, ψ.eval h n = φ.eval h n * mode n * w h n)
    (hfour : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, ∀ h₄ ∈ H, h₁ + h₂ = h₃ + h₄ →
      ∀ x : ℤ, IsControlledNilsequence.{0,0} A C (t - 1) (fun n =>
        w h₁ n * w h₂ (n + x) * conjugate (w h₃ n * w h₄ (n + x)))) :
    HasFourShiftProperty A (C + 1) H ψ := by
  intro h₁ h₁H h₂ h₂H h₃ h₃H h₄ h₄H hsum x
  have hφ' := hφ h₁ h₁H h₂ h₂H h₃ h₃H h₄ h₄H hsum x
  have hw := hfour h₁ h₁H h₂ h₂H h₃ h₃H h₄ h₄H hsum x
  obtain ⟨B, hB, hEq⟩ := controlledNilsequence_mul hA hφ' hw
  refine ⟨B, hB, hEq.trans ?_⟩
  funext n
  rw [heval h₁ h₁H, heval h₂ h₂H, heval h₃ h₃H, heval h₄ h₄H]
  symm
  calc
    _ = (φ.eval h₁ n * φ.eval h₂ (n + x) * conjugate (φ.eval h₃ n * φ.eval h₄ (n + x)) *
        (w h₁ n * w h₂ (n + x) * conjugate (w h₃ n * w h₄ (n + x)))) *
        (mode n * mode (n + x) * conjugate (mode n * mode (n + x))) := by
          simp only [conjugate, star_mul]
          ring
    _ = _ := by rw [hmode, mul_one]

private theorem assembleNonzeroRankStep
    (restriction : RealizeRestrictionSpec.restrictionStatement.{u,v})
    (realization : RealizeTaggedStepSpec.realizationStatement.{u,v}) : NonzeroRankStep.{u,v} := by
  classical
  intro t l C ht hl hlt
  obtain ⟨C₁, length, hRestrict⟩ := restriction t l C hl hlt
  obtain ⟨C₂, hRealize⟩ := realization t C₁
  obtain ⟨Cmode, _, hPhase⟩ := RealizeShiftProducts.linearPhaseShiftTest
  obtain ⟨C₃, hModeProduct⟩ := RealizeShiftProducts.shiftTestProduct.{u,v,0,0} t (max C₁ Cmode)
  obtain ⟨C₄, hTagProduct⟩ := RealizeShiftProducts.shiftTestProduct.{u,v,0,0} t (max C₃ C₂)
  let B := max C₁ C₂
  let E := max C₄ (B + 1)
  have hBE : B + 1 ≤ E := le_max_right _ _
  have hC₂E : C₂ ≤ E := (le_max_right C₁ C₂).trans ((Nat.le_succ B).trans hBE)
  refine ⟨E, length, ?_⟩
  intro A N f H φ M hA hN hCommon hη
  obtain ⟨K, ⟨P⟩⟩ := hRestrict A N hA hN f H φ M hCommon hη
  let M' := ErrSSpec.replaceLattice M.manifold _ P.lattice P.rational
  obtain ⟨J, b, q, G, ξ, r, Θ, p, _, _, _, hΘ, hUnit, _, _, hTests, hResidual, hFour⟩ :=
    hRealize A hA M.group M.dimension M' P.basis l M.frequency P.lifts
      ht hl P.rank P.modelBounds P.frequencyIntegral
      ⟨M.centralDimension, M.centralBasis, P.centralBounds, fun j => height_abs (P.frequencyHeight j)⟩
      P.W P.L P.P P.linear_le P.petal_le P.spaceBounds P.petalCondition
      P.count P.countBound P.constant P.amplitude P.β P.lo P.hi K
      (fun h i => P.petal i h) P.trajectory P.observable P.constant_mem P.amplitude_mem P.petal_mem
      P.normalized (fun h hh i _ => P.coefficient_eq h hh i)
      (fun h hh => ⟨P.observableBounds h hh, P.vertical h hh⟩) (fun j => (P.window j).2.2.2)
      (fun h hh j => ⟨(P.fractional_mem h hh j).1, (P.fractional_mem h hh j).2.le⟩)
      P.fractional_add
  let mode := ErrSSpec.linearMode N P.period P.index₁ P.index₂
  let slope : ℝ := (P.index₁ : ℝ) / (4 * N) + (P.index₂ : ℝ) / P.period
  obtain ⟨μ, hμdegree, _, hμ, hμeval, hμfour, _, _⟩ := hPhase t ht slope
  have hμmode (h n : ℤ) : μ.eval h n = mode n := hμeval h n
  have hm (n x : ℤ) : mode n * mode (n + x) * conjugate (mode n * mode (n + x)) = 1 := by
    simpa only [hμmode] using hμfour 0 0 0 0 n x
  obtain ⟨φ', hφ', hModeModel, hφ'eval⟩ := hModeProduct A hA φ μ
    (shift_mono hA (le_max_left _ _) P.fixedTest) (shift_mono hA (le_max_right _ _) (hμ A hA))
  let evalVector (h : ℕ) (n : ℤ) : EuclideanSpace ℂ (Fin r) :=
    Θ (QuotientGroup.mk ((p h).eval G.space (n : ℝ)))
  let evalAdjusted (h : ℕ) (n : ℤ) : ℂ :=
    P.observable h (QuotientGroup.mk ((P.trajectory h).eval M.manifold (n : ℝ)))
  have hProducts (j : Fin r) : ∃ ψ : ShiftTest.{u,v} t,
      ψ.ambientDegree ≤ max φ.ambientDegree (t + 1) ∧
      (ψ.IsControlled A E ∧ HasFourShiftProperty A E K ψ) ∧
      ∀ h ∈ K, ∀ n : ℤ, ψ.eval h n = φ.eval h n * mode n * evalVector h n j := by
    obtain ⟨τ, hτdegree, hτ, hτeval⟩ := hTests j
    obtain ⟨ψ, hψ, hTagModel, hψeval⟩ := hTagProduct A hA φ' τ
      (shift_mono hA (le_max_left _ _) hφ') (shift_mono hA (le_max_right _ _) hτ)
    have heval (h : ℕ) (hh : h ∈ K) (n : ℤ) :
        ψ.eval h n = φ.eval h n * mode n * evalVector h n j := by
      rw [hψeval, hφ'eval, hμmode, hτeval h hh]
    have hDegree : ψ.ambientDegree ≤ max φ.ambientDegree (t + 1) := by
      rw [hTagModel.1, hModeModel.1, hμdegree, hτdegree]
      exact max_le (max_le (le_max_left _ _) (by omega)) (le_max_right _ _)
    have hCoordinateFour : ∀ h₁ ∈ K, ∀ h₂ ∈ K, ∀ h₃ ∈ K, ∀ h₄ ∈ K, h₁ + h₂ = h₃ + h₄ →
        ∀ x : ℤ, IsControlledNilsequence.{0,0} A B (t - 1) (fun n =>
          evalVector h₁ n j * evalVector h₂ (n + x) j *
            conjugate (evalVector h₃ n j * evalVector h₄ (n + x) j)) := by
      intro h₁ hh₁ h₂ hh₂ h₃ hh₃ h₄ hh₄ hsum x
      let shifts : Fin 4 → ℕ := ![h₁, h₂, h₃, h₄]
      have hShifts (i : Fin 4) : shifts i ∈ K := by
        fin_cases i <;> assumption
      obtain ⟨R, hR, he⟩ := hFour shifts hShifts hsum (fun _ => j) x
      exact ⟨R, nilsequence_mono hA (le_max_right _ _) hR, he⟩
    have hφFour : HasFourShiftProperty A B K φ :=
      four_mono hA (le_max_left _ _) (fun _ hh => hh) P.fourShift
    have hψFour : HasFourShiftProperty A (B + 1) K ψ :=
      fourShiftProperty_mulMode hA hφFour mode hm (fun h n => evalVector h n j) heval hCoordinateFour
    exact ⟨ψ, hDegree, ⟨shift_mono hA (le_max_left _ _) hψ,
      four_mono hA hBE (fun _ hh => hh) hψFour⟩, heval⟩
  choose ψ hψDegree hψ hψeval using hProducts
  have hMean (h : ℕ) (hh : h ∈ K) : LargeMean A C₁ (finiteAverage (initialSegment N) fun n =>
      derivative N f h n * (φ.eval h n * mode n) * evalAdjusted h n) := by
    simpa only [mode, evalAdjusted, Int.cast_natCast, mul_assoc] using P.mean h hh
  have hR (j : Fin r) (h : ℕ) (hh : h ∈ K) :
      ∃ R : Nilsequence.{u,v} t, R.IsControlled A E ∧ RankAtMost R.manifold (l - 1) ∧
        ∀ n : ℤ, R.eval n = evalAdjusted h n * conjugate (evalVector h n j) := by
    obtain ⟨R, hRC, hRank, he⟩ := hResidual h hh j
    exact ⟨R, nilsequence_mono hA hC₂E hRC, hRank, fun n => he (n : ℝ)⟩
  obtain ⟨K', j, hK', hRank⟩ := rankReduction_of_coordinateTests hA ht f K hCommon.2.1
    (P.subset.trans hCommon.2.2.1) P.density evalAdjusted (fun h n => φ.eval h n * mode n)
    evalVector hΘ.1 (fun _ _ _ => hUnit _) hMean ψ hψ hψeval hR
  exact ⟨K', ψ j, hK'.trans P.subset, hψDegree j,
    rankCorrelation_mono hA (max_le hBE le_rfl) hRank⟩

/-- Start the rank iteration with a fixed degree-one circle test when the
input test is identically one on integer arguments. -/
theorem postReductionFromConstant_of_postReduction (post : RealizeSpec.postReductionStatement.{0,0}) :
    RealizeSpec.postReductionFromConstantStatement := by
  intro t C ht
  obtain ⟨C₀, _, hCircle⟩ := RealizeShiftProducts.linearPhaseShiftTest
  obtain ⟨φ₀, hDegree, _, hControlled, hEval, _, _, _⟩ := hCircle t ht 0
  have hOne (h n : ℤ) : φ₀.eval h n = 1 := by
    simpa [additivePhase] using hEval h n
  obtain ⟨D, L, hPost⟩ := post t (max C C₀) ht
  refine ⟨D, L, ?_⟩
  intro A N f H φ hA hN hRank hφ
  obtain ⟨_, hf, hH, hd, _, hFour, hCorr⟩ := hRank
  have hNew : RankCorrelationOn A (max C C₀) N t f H φ₀ := by
    refine ⟨ht, hf, hH, dense_mono hA (le_max_left _ _) hd,
      shift_mono hA (le_max_right _ _) (hControlled A hA), ?_, ?_⟩
    · intro a ha b hb c hc d hd hab x
      obtain ⟨R, hR, he⟩ := hFour a ha b hb c hc d hd hab x
      exact ⟨R, nilsequence_mono hA (le_max_left _ _) hR, by simpa only [hφ, hOne] using he⟩
    · intro h hh
      obtain ⟨R, hR, hRank, he⟩ := hCorr h hh
      exact ⟨R, nilsequence_mono hA (le_max_left _ _) hR, hRank,
        large_mono hA (le_max_left _ _) (by simpa only [Correlates, hφ, hOne] using he)⟩
  obtain ⟨K, ψ, hK, hψ, hPost⟩ := hPost A N f H φ₀ hA hN hNew
  have hψ' : ψ.ambientDegree ≤ t + 1 := hψ.trans (max_le (by rw [hDegree]; omega) le_rfl)
  exact ⟨K, ψ, hK, hψ', class_bound_of_ambientDegree ψ hψ', hPost⟩

theorem rankStep_conditional.{w,z}
    (restriction : RealizeRestrictionSpec.restrictionStatement.{w,z})
    (realization : RealizeTaggedStepSpec.realizationStatement.{w,z}) :
    RealizeSpec.rankStepStatement.{w,z} :=
  rankStep_of_nonzero (assembleNonzeroRankStep restriction realization)

theorem postReduction_conditional.{w,z}
    (restriction : RealizeRestrictionSpec.restrictionStatement.{w,z})
    (realization : RealizeTaggedStepSpec.realizationStatement.{w,z}) :
    RealizeSpec.postReductionStatement.{w,z} :=
  postReduction_of_rankStep (rankStep_conditional restriction realization)

theorem postReductionFromConstant_conditional
    (restriction : RealizeRestrictionSpec.restrictionStatement.{0,0})
    (realization : RealizeTaggedStepSpec.realizationStatement.{0,0}) :
    RealizeSpec.postReductionFromConstantStatement :=
  postReductionFromConstant_of_postReduction (postReduction_conditional restriction realization)

end

end LocalUniformity.Realize

universe v8_closure_0560d6f4aa668c9a_u0 v8_closure_0560d6f4aa668c9a_u1
theorem _root_.«LocalUniformity».«Realize».«postReduction» : _root_.«LocalUniformity».«RealizeSpec».«postReductionStatement».{v8_closure_0560d6f4aa668c9a_u0, v8_closure_0560d6f4aa668c9a_u1} :=
  @_root_.«LocalUniformity».«Realize».«postReduction_conditional».{v8_closure_0560d6f4aa668c9a_u0, v8_closure_0560d6f4aa668c9a_u1} (@_root_.«LocalUniformity».«RealizeRestriction».«restriction».{v8_closure_0560d6f4aa668c9a_u0, v8_closure_0560d6f4aa668c9a_u1}) (@_root_.«LocalUniformity».«RealizeTaggedStep».«realization».{v8_closure_0560d6f4aa668c9a_u0, v8_closure_0560d6f4aa668c9a_u1})
theorem _root_.«LocalUniformity».«Realize».«postReductionFromConstant» : _root_.«LocalUniformity».«RealizeSpec».«postReductionFromConstantStatement» :=
  @_root_.«LocalUniformity».«Realize».«postReductionFromConstant_conditional» (@_root_.«LocalUniformity».«RealizeRestriction».«restriction».{0, 0}) (@_root_.«LocalUniformity».«RealizeTaggedStep».«realization».{0, 0})
theorem _root_.«LocalUniformity».«Realize».«rankStep» : _root_.«LocalUniformity».«RealizeSpec».«rankStepStatement».{v8_closure_0560d6f4aa668c9a_u0, v8_closure_0560d6f4aa668c9a_u1} :=
  @_root_.«LocalUniformity».«Realize».«rankStep_conditional».{v8_closure_0560d6f4aa668c9a_u0, v8_closure_0560d6f4aa668c9a_u1} (@_root_.«LocalUniformity».«RealizeRestriction».«restriction».{v8_closure_0560d6f4aa668c9a_u0, v8_closure_0560d6f4aa668c9a_u1}) (@_root_.«LocalUniformity».«RealizeTaggedStep».«realization».{v8_closure_0560d6f4aa668c9a_u0, v8_closure_0560d6f4aa668c9a_u1})
