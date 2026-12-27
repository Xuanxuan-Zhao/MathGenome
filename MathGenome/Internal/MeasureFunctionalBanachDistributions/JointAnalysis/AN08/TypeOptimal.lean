import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_TYPE_DEF
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TypeOptimal
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace JointAnalysis.AN08.TypeOptimal
open Rademacher SignLaw
open Specs.JointAnalysis.AN08.TypeOptimal
universe u

private lemma comparePowers {a b K : ℝ}
    (h : ∀ m : ℕ, 0 < m → (m : ℝ) ^ a ≤ K * (m : ℝ) ^ b) : a ≤ b := by
  by_contra! hab
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m, hm, hk⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (eventually_gt_atTop K))).exists
  change K < (m : ℝ) ^ (a - b) at hk
  rw [Real.rpow_sub (by positivity), lt_div_iff₀ (by positivity)] at hk
  exact hk.not_ge (h m hm)

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def testLists (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ℝ) :=
  ∀ m : ℕ, 0 < m → ∃ x : Fin m → X, (∀ i, ‖x i‖ = 1) ∧
    ∀ ω, ‖signSum x ω‖ = (m : ℝ) ^ a

private lemma mean_eq {m : ℕ} {x : Fin m → X} {a : ℝ}
    (h : ∀ ω, ‖signSum x ω‖ = (m : ℝ) ^ a) : quadraticMean x = (m : ℝ) ^ a := by
  unfold quadraticMean moment expectation
  simp_rw [h]
  rw [Fintype.expect_const, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma typeBound {a p T : ℝ} (w : testLists X a) (h : hasType X p T) :
    a ≤ 1 / p := by
  apply comparePowers (K := T)
  intro m hm
  obtain ⟨x,hx,hs⟩ := w m hm
  simpa [mean_eq hs, listNorm, hx] using h.2 x

private lemma cotypeBound {a C : ℝ} {q : ℝ≥0∞} (w : testLists X a)
    (ht : q ≠ ⊤) (h : hasCotype X q C) : 1 / q.toReal ≤ a := by
  apply comparePowers (K := C)
  intro m hm
  obtain ⟨x,hx,hs⟩ := w m hm
  simpa [mean_eq hs, cotypeNorm, ht, listNorm, hx] using h.2 x

private lemma sign_norm {m : ℕ} (i : Fin m) (ω : Fin m → Bool) : ‖sign i ω‖ = 1 := by
  unfold sign
  split <;> simp

section
variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]

private lemma pos_r : 0 < r := zero_lt_one.trans_le Fact.out

private lemma lpTests (hr : r ≠ ⊤) (w : disjointLists μ r) :
    testLists (Lp ℝ r μ) (1 / r.toReal) := by
  intro m _
  obtain ⟨x,hx,hd⟩ := w m
  refine ⟨x,hx, fun ω => ?_⟩
  have hp := ENNReal.toReal_pos (pos_r (r := r)).ne' hr
  have formula (f : Lp ℝ r μ) :
      ‖f‖ = (∫ a, ‖f a‖ ^ r.toReal ∂μ) ^ r.toReal⁻¹ :=
    lpNorm_eq_integral_norm_rpow_toReal pos_r.ne' hr (Lp.aestronglyMeasurable f)
  have hu (i : Fin m) : (∫ a, ‖x i a‖ ^ r.toReal ∂μ) = 1 := by
    have h := congrArg (fun t : ℝ => t ^ r.toReal) ((formula (x i)).symm.trans (hx i))
    dsimp at h
    rwa [Real.rpow_inv_rpow (integral_nonneg fun a => by positivity) hp.ne',
      Real.one_rpow] at h
  have he : ⇑(signSum x ω) =ᵐ[μ] ∑ i, sign i ω • ⇑(x i) :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => Lp.coeFn_smul _ _)
  have hi : (∫ a, ‖signSum x ω a‖ ^ r.toReal ∂μ) =
      ∫ a, ∑ i, ‖x i a‖ ^ r.toReal ∂μ := by
    apply integral_congr_ae
    filter_upwards [he,hd] with a ha hd'
    simp only [ha, Finset.sum_apply, Pi.smul_apply]
    by_cases hz : ∀ i, x i a = 0
    · simp [hz, Real.zero_rpow hp.ne']
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    have hzero (j : Fin m) (hj : j ≠ i) := (hd' i j hj.symm).resolve_left hi
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [norm_smul, sign_norm, one_mul]
    · intro j _ hj
      simp [hzero j hj, Real.zero_rpow hp.ne']
    · simp
    · intro j _ hj
      simp [hzero j hj]
    · simp
  rw [formula, hi, integral_finsetSum _ (fun i _ =>
    (Lp.memLp (x i)).integrable_norm_rpow pos_r.ne' hr)]
  simp only [hu]
  simp [one_div]

theorem optimal (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ⊤)
    (w : disjointLists μ r) :
    (∀ p T, hasType (Lp ℝ r μ) p T → p ≤ min 2 r.toReal) ∧
    (∀ q C, hasCotype (Lp ℝ r μ) q C → max 2 r ≤ q) := by
  have tests := lpTests hr w
  have hp := ENNReal.toReal_pos (pos_r (r := r)).ne' hr
  constructor
  · intro p T h
    exact le_min h.1.2 ((one_div_le_one_div hp (zero_lt_one.trans_le h.1.1)).mp
      (typeBound tests h))
  · intro q C h
    refine max_le h.1 ?_
    by_cases ht : q = ⊤
    · simp [ht]
    have hq := ENNReal.toReal_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) h.1).ne' ht
    exact (ENNReal.toReal_le_toReal hr ht).mp
      ((one_div_le_one_div hq hp).mp (cotypeBound tests ht h))

private lemma fromSets (hr : r ≠ ⊤) (s : ℕ → Set α)
    (hs : ∀ i, MeasurableSet (s i)) (hp : ∀ i, 0 < μ (s i))
    (hf : ∀ i, μ (s i) ≠ ⊤)
    (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j)) : disjointLists μ r := by
  intro m
  let b (i : ℕ) := μ.real (s i) ^ (1 / r.toReal)
  let x (i : Fin m) := indicatorConstLp r (hs i) (hf i) (b i)⁻¹
  refine ⟨x, ?_, ?_⟩
  · intro i
    have hb : 0 < b i := Real.rpow_pos_of_pos (ENNReal.toReal_pos (hp i).ne' (hf i)) _
    unfold x
    rw [norm_indicatorConstLp pos_r.ne' hr, norm_inv, Real.norm_of_nonneg hb.le]
    exact inv_mul_cancel₀ hb.ne'
  · have hv : ∀ᵐ a ∂μ, ∀ i : Fin m, a ∉ s i → x i a = 0 :=
      ae_all_iff.mpr fun i => indicatorConstLp_coeFn_notMem
    filter_upwards [hv] with a ha
    intro i j hij
    by_cases hi : a ∈ s i
    · exact Or.inr (ha j (Set.disjoint_left.mp (hd i j (fun e => hij (Fin.ext e))) hi))
    exact Or.inl (ha i hi)

theorem examples (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ⊤) :
    disjointLists (Measure.count : Measure ℕ) r ∧
    disjointLists (volume.restrict (Set.Icc (0 : ℝ) 1)) r := by
  constructor
  · exact fromSets hr (fun i => {i}) (fun i => measurableSet_singleton i)
      (by simp) (by simp) (by simp)
  · let t (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
    have ht : StrictAnti t := by
      intro i j hij
      exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)
    let s (i : ℕ) := Set.Ioc (t (i+1)) (t i)
    have hs (i : ℕ) : s i ⊆ Set.Icc (0 : ℝ) 1 := by
      intro a ha
      exact ⟨le_trans (by unfold t; positivity) ha.1.le,
        ha.2.trans (show t i ≤ t 0 from ht.antitone (Nat.zero_le i)) |>.trans (by simp [t])⟩
    have he (i : ℕ) : volume.restrict (Set.Icc (0 : ℝ) 1) (s i) =
        ENNReal.ofReal (t i - t (i+1)) := by
      rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_self_of_subset_left (hs i)]
      exact Real.volume_Ioc
    apply fromSets hr s (fun i => measurableSet_Ioc)
    · intro i
      rw [he, ENNReal.ofReal_pos]
      exact sub_pos.mpr (ht (Nat.lt_succ_self i))
    · simp [he]
    · have aux (i j : ℕ) (h : i < j) : Disjoint (s i) (s j) := by
        exact Set.disjoint_left.mpr fun _ hi hj =>
          hi.1.not_ge (hj.2.trans (ht.antitone (Nat.succ_le_of_lt h)))
      intro i j hij
      exact (lt_or_gt_of_ne hij).elim (aux i j) fun h => (aux j i h).symm
end


private lemma realize {ι : Type} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, ‖f i‖ ≤ 1) :
    ∃ x : nullSequences, ∀ n : ℕ, (x.val n) =
      if h : n < Fintype.card ι then f ((Fintype.equivFin ι).symm ⟨n,h⟩) else 0 := by
  let g (n : ℕ) := if h : n < Fintype.card ι then f ((Fintype.equivFin ι).symm ⟨n,h⟩) else 0
  have hg (n : ℕ) : ‖g n‖ ≤ 1 := by
    unfold g
    split
    · apply hf
    · simp
  refine ⟨⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete g 1 hg, ?_⟩, fun n => rfl⟩
  change Tendsto g atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Fintype.card ι)] with n hn
  simp [g, hn.not_gt]

private lemma matrixTests {a : ℝ} (h : ∀ m : ℕ, 0 < m →
    ∃ (ι : Type) (_ : Fintype ι) (f : Fin m → ι → ℝ),
      (∀ i j, ‖f i j‖ ≤ 1) ∧ (∀ i, ∃ j, ‖f i j‖ = 1) ∧
      ∀ ω, (∀ j, ‖∑ i, sign i ω * f i j‖ ≤ (m : ℝ) ^ a) ∧
        ∃ j, ‖∑ i, sign i ω * f i j‖ = (m : ℝ) ^ a) :
    testLists nullSequences a := by
  intro m hm
  obtain ⟨ι,inst,f,hf,hu,hs⟩ := h m hm
  choose x hx using fun i => realize (f i) (hf i)
  have eval (i : Fin m) (j : ι) : (x i).val (Fintype.equivFin ι j).val = f i j := by
    rw [hx, dite_eq_left (Fin.isLt _)]
    simp
  refine ⟨x, ?_, ?_⟩
  · intro i
    change ‖(x i).val‖ = 1
    apply le_antisymm
    · apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
      intro n
      rw [hx]
      split
      · apply hf
      · simp
    · obtain ⟨j,hj⟩ := hu i
      exact hj.ge.trans ((eval i j) ▸ (x i).val.norm_coe_le_norm (Fintype.equivFin ι j).val)
  · intro ω
    have ev (n : ℕ) : (signSum x ω).val n = ∑ i, sign i ω * (x i).val n := by
      unfold signSum
      rw [Submodule.coe_sum, BoundedContinuousFunction.sum_apply]
      rfl
    change ‖(signSum x ω).val‖ = _
    apply le_antisymm
    · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro n
      rw [ev]
      by_cases hn : n < Fintype.card ι
      · simp only [hx, dite_eq_left hn]
        exact (hs ω).1 _
      · simp only [hx, dite_eq_right hn, mul_zero, Finset.sum_const_zero, norm_zero]
        positivity
    · obtain ⟨j,hj⟩ := (hs ω).2
      have he := (signSum x ω).val.norm_coe_le_norm (Fintype.equivFin ι j).val
      simp only [ev, eval, hj] at he
      exact he

private lemma units : testLists nullSequences 0 := by
  apply matrixTests
  intro m hm
  refine ⟨Fin m, inferInstance, fun i j => if i = j then 1 else 0, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j <;> simp [h]
  · intro i
    exact ⟨i, by simp⟩
  · intro ω
    have he (j : Fin m) :
        ‖∑ i, sign i ω * (if i = j then 1 else 0)‖ = (m : ℝ) ^ (0 : ℝ) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, sign_norm, Real.rpow_zero]
    exact ⟨fun j => (he j).le, ⟨⟨0, hm⟩, he _⟩⟩

private lemma patterns : testLists nullSequences 1 := by
  apply matrixTests
  intro m _
  refine ⟨Fin m → Bool, inferInstance, sign, fun i j => (sign_norm i j).le,
    fun i => ⟨fun _ => true, sign_norm _ _⟩, ?_⟩
  intro ω
  rw [Real.rpow_one]
  constructor
  · intro j
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, sign_norm, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, le_refl]
  · refine ⟨ω, ?_⟩
    have he (i : Fin m) : sign i ω * sign i ω = 1 := by
      unfold sign
      split <;> simp
    simp [he]

private lemma transport {a : ℝ} (e : nullSequences →ₗᵢ[ℝ] X)
    (h : testLists nullSequences a) : testLists X a := by
  intro m hm
  obtain ⟨x,hx,hs⟩ := h m hm
  refine ⟨fun i => e (x i), fun i => (e.norm_map _).trans (hx i), fun ω => ?_⟩
  rw [← hs ω, ← e.norm_map (signSum x ω)]
  change ‖∑ i, sign i ω • e.toLinearMap (x i)‖ = ‖e.toLinearMap (∑ i, sign i ω • x i)‖
  simp only [map_sum, map_smul]

private lemma exclude (e : nullSequences →ₗᵢ[ℝ] X) :
    (∀ p T, 1 < p → ¬ hasType X p T) ∧
    (∀ q C, q ≠ ⊤ → ¬ hasCotype X q C) := by
  constructor
  · intro p T hp h
    exact ((div_lt_iff₀ (zero_lt_one.trans hp)).mpr (by simpa using hp) : 1 / p < 1).not_ge
      (typeBound (transport e patterns) h)
  · intro q C ht h
    have hq := ENNReal.toReal_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) h.1).ne' ht
    exact (one_div_pos.mpr hq).not_ge (cotypeBound (transport e units) ht h)

theorem endpoints :
    ((∀ p T, 1 < p → ¬ hasType nullSequences p T) ∧
     (∀ q C, q ≠ ⊤ → ¬ hasCotype nullSequences q C)) ∧
    ((∀ p T, 1 < p → ¬ hasType (BoundedContinuousFunction ℕ ℝ) p T) ∧
     (∀ q C, q ≠ ⊤ → ¬ hasCotype (BoundedContinuousFunction ℕ ℝ) q C)) :=
  ⟨exclude LinearIsometry.id, exclude nullSequences.subtypeₗᵢ⟩

end JointAnalysis.AN08.TypeOptimal
