import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.BoundedSum
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.HyperfiniteBound

open MeasureTheory MeasurableSpace Filter
open scoped ENNReal Topology
namespace JointAnalysis.Loeb
universe u
private theorem integrable_of_truncations {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ m : ℕ, 0 < m →
      Integrable (fun x => min |f x| (m : ℝ)) μ ∧
      (∫ x, min |f x| (m : ℝ) ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, |f x| ∂μ) ≤ C := by
  let g (n : ℕ) (x : α) := min |f x| ((n + 1 : ℕ) : ℝ)
  have hi (n : ℕ) : Integrable (g n) μ := (h _ (Nat.succ_pos n)).1
  have hb (n : ℕ) : (∫ x, g n x ∂μ) ≤ C := (h _ (Nat.succ_pos n)).2
  have hn (n : ℕ) : 0 ≤ᵐ[μ] g n :=
    Eventually.of_forall fun x => le_min (abs_nonneg _) (Nat.cast_nonneg _)
  have hc : 0 ≤ C := (integral_nonneg_of_ae (hn 0)).trans (hb 0)
  have bound : (∫⁻ x, ENNReal.ofReal |f x| ∂μ) ≤ ENNReal.ofReal C := by
    have ht : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal |f x| ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hi n).aemeasurable.ennreal_ofReal) ?_ ?_
      · exact Eventually.of_forall fun x i j hij =>
          ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr (Nat.succ_le_succ hij)))
      · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
        obtain ⟨k, hk⟩ := exists_nat_gt |f x|
        filter_upwards [eventually_ge_atTop k] with n hn'
        simp only [g, min_eq_left (hk.le.trans (Nat.cast_le.mpr (hn'.trans (Nat.le_succ n))))]
    apply le_of_tendsto' ht
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  constructor
  · refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact bound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => abs_nonneg (f x)) (continuous_abs.measurable.comp hf).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal hc)

private theorem truncate_eval {U : Ultrafilter ℕ} {X : Type u}
    (F : InternalFun U X ℝ) (m : ℕ) (x : Star U X) :
    let G := Germ.map (fun f : X → ℝ => fun y => min |f y| (m : ℝ)) F
    |evalFun G x| ≤ standard U (m : ℝ) ∧
    evalFun G x ≤ |evalFun F x| ∧
    (IsFiniteReal (evalFun F x) →
      st (evalFun G x) = min |st (evalFun F x)| (m : ℝ)) := by
  obtain ⟨f,rfl⟩ := representative U _ F
  obtain ⟨y,rfl⟩ := representative U _ x
  let a (i : ℕ) := f i (y i)
  let b (i : ℕ) := min |a i| (m : ℝ)
  change |starMk U b| ≤ standard U (m : ℝ) ∧ starMk U b ≤ |starMk U a| ∧
    (IsFiniteReal (starMk U a) → st (starMk U b) = min |st (starMk U a)| (m : ℝ))
  rw [Germ.abs_def, Germ.abs_def]
  refine ⟨Eventually.of_forall ?_, Eventually.of_forall ?_, fun h => ?_⟩
  · intro i
    change |b i| ≤ (m : ℝ)
    rw [abs_of_nonneg (show 0 ≤ b i from le_min (abs_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  · exact fun i => min_le_left |a i| (m : ℝ)
  · exact (finite_and_st_of_tendsto (f := b) ((tendsto_st h).abs.min tendsto_const_nhds)).2

theorem hyperfiniteBound :
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (w F : InternalFun U X ℝ),
    Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) →
    IsFiniteReal (hfSum H w) →
    IsFiniteReal (absMass H w F) →
    ∀ (M : InternalMass U H), M.family = subFamily H →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A w) →
    ∀ (ν : @Measure (realize H) (generateFrom M.algebra)),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    (∀ m : ℕ, 0 < m →
      let G := Filter.Germ.map (fun f : X → ℝ => fun x => min |f x| (m : ℝ)) F
      IsFiniteReal (hfSum H (w * G)) ∧
      Integrable (fun x => min |standardPartOn H F x| (m : ℝ)) ν.completion ∧
      (∫ x, min |standardPartOn H F x| (m : ℝ) ∂ν.completion) =
        st (hfSum H (w * G)) ∧
      st (hfSum H (w * G)) ≤ st (absMass H w F)) ∧
    Integrable (standardPartOn H F) ν.completion ∧
    (∫ x, |standardPartOn H F x| ∂ν.completion) ≤ st (absMass H w F) := by
  intro U X _ H w F hh hw ht hf M hfamily hmap ν agree
  let : MeasurableSpace (realize H) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  obtain ⟨_, _, hnull, hmeas⟩ :=
    loebMeasurability H w F hh hw ht hf M hfamily hmap ν agree
  have hfin : ∀ᵐ x : realize H ∂ν.completion, IsFiniteReal (evalFun F x.val) :=
    ae_iff.mpr hnull
  have trunc :
    (∀ m : ℕ, 0 < m →
      let G := Filter.Germ.map (fun f : X → ℝ => fun x => min |f x| (m : ℝ)) F
      IsFiniteReal (hfSum H (w * G)) ∧
      Integrable (fun x => min |standardPartOn H F x| (m : ℝ)) ν.completion ∧
      (∫ x, min |standardPartOn H F x| (m : ℝ) ∂ν.completion) =
        st (hfSum H (w * G)) ∧
      st (hfSum H (w * G)) ≤ st (absMass H w F)) := by
    intro m _ G
    have hG (x : Star U X) (_ : x ∈ realize H) : |evalFun G x| ≤ standard U (m : ℝ) :=
      (truncate_eval F m x).1
    obtain ⟨hs, hi, he⟩ := boundedSum H w G hh hw ht m hG M hfamily hmap ν agree
    have heq : standardPartOn H G =ᵐ[ν.completion]
        (fun x => min |standardPartOn H F x| (m : ℝ)) := by
      filter_upwards [hfin] with x hx
      have hg : IsFiniteReal (evalFun G x.val) := ⟨m, hG x.val x.property⟩
      change IsFiniteReal (evalFun F x.val) at hx
      simp only [standardPartOn, ite_eq_left hx, ite_eq_left hg]
      exact (truncate_eval F m x.val).2.2 hx
    refine ⟨hs, hi.congr heq, (integral_congr_ae heq.symm).trans he, stMono hs hf ?_⟩
    apply Hyperfinite.sumMono
    intro x hx
    have prod : evalFun (w * G) x = evalFun w x * evalFun G x := by
      obtain ⟨a,rfl⟩ := representative U _ w
      unfold G
      obtain ⟨f,rfl⟩ := representative U _ F
      obtain ⟨y,rfl⟩ := representative U _ x
      rfl
    rw [prod, eval_weightedAbs]
    exact mul_le_mul_of_nonneg_left (truncate_eval F m x).2.1 (hw x hx)
  refine ⟨trunc, integrable_of_truncations hmeas ?_⟩
  intro m hm
  obtain ⟨_, hi, he, hb⟩ := trunc m hm
  exact ⟨hi, he.trans_le hb⟩

end JointAnalysis.Loeb
