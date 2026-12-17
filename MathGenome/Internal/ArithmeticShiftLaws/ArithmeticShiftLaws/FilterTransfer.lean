import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FilterTransfer
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FilterTails
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology
open ShiftLimits.ProcessSpec (marginal)
open ShiftLimits.EntropySpec (symbolCoding)

namespace ArithmeticShiftLaws.FilterTransfer

open ShiftLawSpec FilterTransferSpec TailCriteriaSpec

open private map_ordinary from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule
open private ordinary_center from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

noncomputable section

private local instance : PolishSpace ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.polishSpace

@[instance_reducible]
private def boundedMetric (E : Type*) [MetricSpace E] : MetricSpace E := by
  let d (x y : E) := min (dist x y) 1
  have tri (x y z : E) : d x z ≤ d x y + d y z := by
    dsimp [d]
    by_cases hxy : 1 ≤ dist x y
    · rw [min_eq_right hxy]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min dist_nonneg zero_le_one))
    by_cases hyz : 1 ≤ dist y z
    · rw [min_eq_right hyz]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min dist_nonneg zero_le_one))
    rw [min_eq_left (le_of_not_ge hxy), min_eq_left (le_of_not_ge hyz)]
    exact (min_le_left _ _).trans (dist_triangle x y z)
  let p : PseudoMetricSpace E := PseudoMetricSpace.ofDistTopology d
    (by simp [d]) (fun x y => by simp only [d, dist_comm x y]) tri (by
      intro s
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨r, hr, hball⟩ := hs x hx
        refine ⟨min r 1, lt_min hr zero_lt_one, fun y hy => hball ?_⟩
        change min (dist x y) 1 < min r 1 at hy
        rw [Metric.mem_ball, dist_comm]
        exact ((min_lt_iff.mp hy).resolve_right (not_lt_of_ge (min_le_right r 1))).trans_le
          (min_le_left r 1)
      · intro hs x hx
        obtain ⟨r, hr, hball⟩ := hs x hx
        refine ⟨r, hr, fun y hy => hball y ?_⟩
        exact (min_le_left _ _).trans_lt (by simpa [Metric.mem_ball, dist_comm] using hy))
  exact @MetricSpace.ofT0PseudoMetricSpace E p (by infer_instance)

theorem arrayFilterTransfer : arrayFilterTransferStatement := by
  intro l H f m N a htail htight hprod μ hμ
  obtain ⟨φ, hφ, hN, hμ⟩ := hμ
  let E := Fin l → ℂ
  let X (k : ℕ) := filteredRow m (H (φ k)) (f (φ k))
  let T (D k : ℕ) := truncatedRow m (H (φ k)) (f (φ k)) D
  let M := N ∘ φ
  let rows (k i : ℕ) : ℕ → E := Nat.casesOn i (X k) (fun D => T D k)
  have ht : ∀ i, ExtractSpec.TightLaws
      (fun k => marginal 0 (ordinaryEmpiricalLaw a (rows k i) (M k))) := by
    intro i
    cases i with
    | zero =>
      apply Extract.weakLimitTight _ (marginal 0 μ)
      exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
        (continuous_apply (0 : ℤ))
    | succ D =>
      exact (htight D).subset (by
        rintro _ ⟨k, rfl⟩
        exact ⟨φ k, rfl⟩)
  let bmetric : MetricSpace E := boundedMetric E
  have happrox : @ApproxRuleSpec.Approximation E bmetric _ M (fun _ => a) rows := by
    refine ⟨ht, ?_⟩
    intro ε hε δ hδ
    filter_upwards [htail ε hε δ hδ] with D hD
    refine Eventually.of_forall fun k => ?_
    let S : Set (ℕ → E) := {z | ε < min (dist (z (D + 1)) (z 0)) 1}
    have hS : MeasurableSet S := measurableSet_lt measurable_const
      (((measurable_pi_apply (D + 1)).dist (measurable_pi_apply 0)).min measurable_const)
    change (ordinaryEmpiricalLaw (fun _ => a) (fun n i => rows k i n)
      (M k) : Measure (Path (ℕ → E))) ((fun x : Path (ℕ → E) => x 0) ⁻¹' S) ≤ δ
    rw [← ProbabilityMeasure.map_apply' _ (measurable_pi_apply (0 : ℤ)).aemeasurable hS]
    change (marginal 0 (ordinaryEmpiricalLaw (fun _ => a) (fun n i => rows k i n)
      (M k)) : Measure (ℕ → E)) S ≤ δ
    rw [ordinary_center _ _ _ hS]
    refine (measure_mono (t := {n | ε < ‖X k n - T D k n‖}) ?_).trans (hD (φ k))
    intro n hn
    change ε < min (dist (T D k n) (X k n)) 1 at hn
    change ε < ‖X k n - T D k n‖
    simpa only [dist_comm (T D k n), dist_eq_norm] using
      hn.trans_le (min_le_left _ _)
  refine @ApproxRule.conditionalProduct.{0,0} E bmetric _ _ _
    ⟨1, fun _ _ => min_le_right _ _⟩ M (fun _ => a) rows hN happrox ?_ μ ?_
  · intro r ν hν
    apply hprod r ν
    obtain ⟨ψ, hψ, hM, hν⟩ := hν
    exact ⟨φ ∘ ψ, hφ.comp hψ, hM, hν⟩
  · exact ⟨id, strictMono_id, hN, hμ⟩

open private sum_prefix_multiples from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FilterTails

private theorem prefix_markov (N : ℕ+) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (ε : ℝ) (hε : 0 < ε) :
    (CoreSpec.uniformPrefix N N.prop : Measure ℕ) {n | ε < g n} ≤
      ENNReal.ofReal (CoreSpec.prefixAverage N g / ε) := by
  let P : Measure ℕ := CoreSpec.uniformPrefix N N.prop
  have : IsFiniteMeasure P := inferInstanceAs
    (IsFiniteMeasure (CoreSpec.uniformPrefix N N.prop : Measure ℕ))
  have hi : Integrable g P := by
    change Integrable g (ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ)))
    unfold ProbabilityTheory.uniformOn ProbabilityTheory.cond
    apply Integrable.smul_measure
    · change IntegrableOn g (Set.Icc 1 (N : ℕ)) Measure.count
      let s := Finset.Icc 1 (N : ℕ)
      rw [← Finset.coe_Icc, ← (s : Set ℕ).biUnion_of_singleton,
        integrableOn_finite_biUnion s.finite_toSet]
      intro n _
      exact integrableOn_singleton (by finiteness) (by simp)
    · simpa using (Set.nonempty_Icc.mpr N.property).ne_empty
  change P _ ≤ _
  refine (measure_mono (t := {n : ℕ | ε ≤ g n}) (fun n (hn : ε < g n) => show ε ≤ g n from le_of_lt hn)).trans ?_
  rw [← ofReal_measureReal (μ := P) (s := {n | ε ≤ g n})]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hε).mpr
  rw [mul_comm, show CoreSpec.prefixAverage N g = ∫ n, g n ∂P from
    prefixAverage_eq_integral N N.prop g]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hg) hi ε

private theorem tight_of_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (a : E) (X : ℕ → ℕ → E) (B : ℝ)
    (hB : ∀ k, CoreSpec.prefixAverage (N k) (fun n => ‖X k n‖) ≤ B) :
    ExtractSpec.TightLaws (fun k => marginal 0 (ordinaryEmpiricalLaw a (X k) (N k))) := by
  rw [ExtractSpec.TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  obtain ⟨ε, _, hε, hεδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hε' : 0 < ε := by simpa using hε
  let R := (|B| + 1) / ε
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [ordinary_center _ _ _ Metric.isClosed_closedBall.measurableSet.compl]
  have he : X k ⁻¹' (Metric.closedBall (0 : E) R)ᶜ = {n | R < ‖X k n‖} := by
    ext n
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [he]
  refine (prefix_markov (N k) _ (fun _ => norm_nonneg _) R hR).trans
    ((ENNReal.ofReal_le_ofReal ?_).trans hεδ.le)
  apply (div_le_iff₀ hR).mpr
  apply le_of_lt
  calc
    _ ≤ B := hB k
    _ ≤ |B| := le_abs_self _
    _ < ε * R := by dsimp [R]; rw [mul_div_cancel₀ _ hε'.ne']; linarith

private theorem lift_mean_bound (f : ℕ → ℂ) (C : ℝ)
    (hf : FilterTailsSpec.AbsolutePrefixMeanBound f C) (hC : 0 ≤ C)
    (d N : ℕ+) :
    CoreSpec.prefixAverage N (fun n => ‖ShiftLawSpec.divisibilityLift d f n‖) ≤ C := by
  change (∑ n ∈ Finset.Icc 1 (N : ℕ), ‖ShiftLawSpec.divisibilityLift d f n‖) / ((N : ℕ) : ℝ) ≤ C
  simp only [ShiftLawSpec.divisibilityLift, apply_ite norm, norm_zero]
  rw [← Finset.sum_filter]
  have hsum := sum_prefix_multiples (fun v => ‖f v‖) (N : ℕ) (d : ℕ) d.prop
  change (∑ a ∈ (Finset.Icc 1 (N : ℕ)).filter (fun a => (d : ℕ) ∣ a),
    ‖f (a / (d : ℕ))‖) / ((N : ℕ) : ℝ) ≤ C
  rw [hsum]
  by_cases hq : (N : ℕ) / (d : ℕ) = 0
  · simp [hq, hC]
  have hpos : 0 < (N : ℕ) / (d : ℕ) := Nat.pos_of_ne_zero hq
  have hqreal : (0 : ℝ) < ((N : ℕ) / (d : ℕ) : ℕ) := by exact_mod_cast hpos
  have hNreal : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.prop
  have hle : (((N : ℕ) / (d : ℕ) : ℕ) : ℝ) ≤ (N : ℕ) := by
    exact_mod_cast Nat.div_le_self (N : ℕ) (d : ℕ)
  apply (div_le_iff₀ hNreal).mpr
  exact ((div_le_iff₀ hqreal).mp (hf _ hpos)).trans (mul_le_mul_of_nonneg_left hle hC)

private theorem prefixAverage_le_sum {l : ℕ} (N : ℕ+) (g : ℕ → ℝ)
    (v : Fin l → ℕ → ℝ) (B : Fin l → ℝ)
    (hg : ∀ n ∈ Finset.Icc 1 (N : ℕ), g n ≤ ∑ i, v i n)
    (hB : ∀ i, CoreSpec.prefixAverage N (v i) ≤ B i) :
    CoreSpec.prefixAverage N g ≤ ∑ i, B i := by
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.prop
  calc
    _ ≤ (∑ n ∈ Finset.Icc 1 (N : ℕ), ∑ i, v i n) / ((N : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hg) hN.le
    _ = ∑ i, CoreSpec.prefixAverage N (v i) := by
      rw [Finset.sum_comm, Finset.sum_div]
      rfl
    _ ≤ _ := Finset.sum_le_sum fun i _ => hB i

private def positiveSucc (d : ℕ) : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩

private theorem lift_truncation (H f : ℕ → ℂ) (m : ℕ+) (D n : ℕ) (hn : 0 < n) :
    ShiftLawSpec.divisibilityLift m (TailCriteriaSpec.truncatedConvolution H f D) n =
      ∑ d : Fin D, H (d.val + 1) * ShiftLawSpec.divisibilityLift (m * positiveSucc d.val) f n := by
  by_cases hm : (m : ℕ) ∣ n
  · have hq : 0 < n / (m : ℕ) := Nat.div_pos (Nat.le_of_dvd hn hm) m.prop
    change (if (m : ℕ) ∣ n then TailCriteriaSpec.truncatedConvolution H f D (n / (m : ℕ)) else 0) = _
    rw [ite_eq_left hm, truncationAsLifts H f D _ hq, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro d hd
    congr 1
    change (if d.val + 1 ∣ n / (m : ℕ) then f (n / (m : ℕ) / (d.val + 1)) else 0) =
      (if (m : ℕ) * (d.val + 1) ∣ n then f (n / ((m : ℕ) * (d.val + 1))) else 0)
    have heq : d.val + 1 ∣ n / (m : ℕ) ↔ (m : ℕ) * (d.val + 1) ∣ n := by
      obtain ⟨v, hv⟩ := hm
      have hd : n / (m : ℕ) = v := hv ▸ Nat.mul_div_cancel_left v m.prop
      constructor
      · intro hs
        have hs' : d.val + 1 ∣ v := hd ▸ hs
        exact hv.symm ▸ Nat.mul_dvd_mul_left (m : ℕ) hs'
      · intro hs
        have hs' : d.val + 1 ∣ v :=
          (Nat.mul_dvd_mul_iff_left m.prop).mp (hv ▸ hs)
        exact hd.symm ▸ hs'
    simp only [heq, Nat.div_div_eq_div_mul]
  · change (if (m : ℕ) ∣ n then TailCriteriaSpec.truncatedConvolution H f D (n / (m : ℕ)) else 0) = _
    rw [ite_eq_right hm]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    have hnd : ¬ (m : ℕ) * (d.val + 1) ∣ n :=
      fun hv => hm (dvd_trans (dvd_mul_right _ _) hv)
    change H (d.val + 1) *
      (if (m : ℕ) * (d.val + 1) ∣ n then f (n / ((m : ℕ) * (d.val + 1))) else 0) = 0
    rw [ite_eq_right hnd, mul_zero]

private theorem lift_error {l : ℕ} (m : Fin l → ℕ+) (H f : Fin l → ℕ → ℂ)
    (D n : ℕ) (i : Fin l) :
    (filteredRow m H f n - truncatedRow m H f D n) i =
      ShiftLawSpec.divisibilityLift (m i) (TailCriteriaSpec.truncationError (H i) (f i) D) n := by
  simp only [filteredRow, truncatedRow, Pi.sub_apply, ShiftLawSpec.divisibilityLift,
    TailCriteriaSpec.truncationError]
  split <;> first | rfl | simp

private theorem norm_le_sum_norm {l : ℕ} (x : Fin l → ℂ) :
    ‖x‖ ≤ ∑ i, ‖x i‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    fun i => Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)

private theorem ordinary_congr_positive {E : Type*} [MeasurableSpace E]
    (a : E) {X Y : ℕ → E} (h : ∀ n, 0 < n → X n = Y n) (N : ℕ+) :
    ordinaryEmpiricalLaw a X N = ordinaryEmpiricalLaw a Y N := by
  have he : CoreSpec.signedExtension a X = CoreSpec.signedExtension a Y := by
    funext z
    unfold CoreSpec.signedExtension
    split
    · rename_i hz
      exact h _ (by omega)
    · rfl
  unfold ordinaryEmpiricalLaw ShiftLawSpec.ordinaryEmpiricalLaw
  rw [he]

theorem fixedFilterTransfer : fixedFilterTransferStatement := by
  intro f C hf N hprod l H m a hH μ hμ
  have hC : 0 ≤ C := by simpa [CoreSpec.prefixAverage] using
    (norm_nonneg (f 1)).trans (by simpa [CoreSpec.prefixAverage] using hf 1 Nat.one_pos)
  have herr (D : ℕ) (M : ℕ+) :
      CoreSpec.prefixAverage M
        (fun n => ‖filteredRow m H (fun _ => f) n - truncatedRow m H (fun _ => f) D n‖) ≤
      ∑ i, C * reciprocalKernelTail (H i) D / (m i : ℕ) := by
    apply prefixAverage_le_sum M _ (fun i n =>
      ‖ShiftLawSpec.divisibilityLift (m i) (TailCriteriaSpec.truncationError (H i) f D) n‖)
    · intro n _
      simpa only [← lift_error m H (fun _ => f) D n] using
        norm_le_sum_norm (filteredRow m H (fun _ => f) n - truncatedRow m H (fun _ => f) D n)
    · intro i
      exact liftedFilterTailBound (H i) f C hf (hH i) (m i) D M M.prop
  refine arrayFilterTransfer l (fun _ => H) (fun _ _ => f) m N a ?_ ?_ ?_ μ hμ
  · intro ε hε δ hδ
    obtain ⟨η, hη0, hη, hηδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    have hc : Tendsto (fun D : ℕ => ∑ i, C * reciprocalKernelTail (H i) D / (m i : ℕ))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ =>
        (tendsto_const_nhds.mul (reciprocalKernelTail_tendsto_zero (H i) (hH i))).div_const
          ((m i : ℕ) : ℝ))
    filter_upwards [(tendsto_order.mp hc).2 (ε * η) (mul_pos hε (by simpa using hη))] with D hD
    intro k
    refine (prefix_markov (N k) _ (fun _ => norm_nonneg _) ε hε).trans ?_
    refine le_trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hε).mpr ?_)) hηδ.le
    rw [mul_comm]
    exact (herr D (N k)).trans hD.le
  · intro D
    apply tight_of_mean N a _ (∑ i, ∑ d : Fin D, ‖H i (d.val + 1)‖ * C)
    intro k
    apply prefixAverage_le_sum (N k) _ (fun i n =>
      ∑ d : Fin D, ‖H i (d.val + 1)‖ *
        ‖ShiftLawSpec.divisibilityLift (m i * positiveSucc d.val) f n‖)
    · intro n hn
      refine (norm_le_sum_norm _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [truncatedRow, lift_truncation _ _ _ _ _ (Finset.mem_Icc.mp hn).1]
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun d : Fin D =>
        H i (d.val + 1) * ShiftLawSpec.divisibilityLift (m i * positiveSucc d.val) f n)
    · intro i
      unfold CoreSpec.prefixAverage
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_le_sum
      intro d _
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (lift_mean_bound f C hf hC _ (N k)) (norm_nonneg _)
  · intro r ν hν
    have hz := (Extract.defaultIndependent (fun _ : Fin r => a) 0 _ N ν).mp hν
    obtain ⟨φ, hφ, hφN, hν⟩ := hz
    let e := Fintype.equivFin (Fin l × Fin r)
    let d (p : Fin l × Fin r) : ℕ+ := m p.1 * positiveSucc p.2.val
    let base (i : Fin _) (n : ℕ) := ShiftLawSpec.divisibilityLift (d (e.symm i)) f n
    let b (x : Fin _ → ℂ) (D : Fin r) (i : Fin l) :=
      ∑ s : Fin D.val, H i (s.val + 1) * x (e (i, ⟨s.val, s.isLt.trans D.isLt⟩))
    have hb : Continuous b := continuous_pi fun D => continuous_pi fun i =>
      continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply _)
    obtain ⟨_, ρ, ψ, hψ, hψN, hρ⟩ := Extract.jointExtraction
      (N ∘ φ) (0 : Fin _ → ℂ) (fun _ => base) hφN
      (fun i => tight_of_mean (N ∘ φ) 0 _ C
        (fun k => lift_mean_bound f C hf hC _ (N (φ k))))
    have hbase : IsOrdinaryShiftLimit 0 (fun _ n i => base i n) N ρ :=
      ⟨φ ∘ ψ, hφ.comp hψ, hψN, hρ⟩
    have hp := hprod _ (fun i => d (e.symm i)) ρ hbase
    have ha : b 0 = 0 := by ext D i; simp [b]
    have heq (n : ℕ) (hn : 0 < n) :
        b (fun i => base i n) = fun (D : Fin r) => truncatedRow m H (fun _ => f) D n := by
      funext D i
      simp only [b, base, Equiv.symm_apply_apply, d, truncatedRow]
      exact (lift_truncation _ _ _ _ _ hn).symm
    have he : ρ.map (symbolCoding b) = ν := by
      -- The extraction used above follows the given convergent truncation subsequence.
      let : BorelSpace (ℤ → Fin r → Fin l → ℂ) := inferInstance
      let : OpensMeasurableSpace (ℤ → Fin r → Fin l → ℂ) := inferInstance
      let : HasOuterApproxClosed (ℤ → Fin r → Fin l → ℂ) := inferInstance
      have hc : Continuous (symbolCoding b) :=
        continuous_pi fun j => hb.comp (continuous_apply j)
      have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hρ hc
      have hlim' : Tendsto (fun k =>
          ShiftLawSpec.ordinaryEmpiricalLaw (0 : Fin r → Fin l → ℂ)
            (fun n D => truncatedRow m H (fun _ => f) D n) (N (φ (ψ k))))
          atTop (𝓝 (ρ.map (symbolCoding b))) := by
        convert hlim using 1
        funext k
        change ShiftLawSpec.ordinaryEmpiricalLaw (0 : Fin r → Fin l → ℂ) _ (N (φ (ψ k))) =
          (ShiftLawSpec.ordinaryEmpiricalLaw 0 (fun n i => base i n) (N (φ (ψ k)))).map
            (symbolCoding b)
        rw [map_ordinary b hb.measurable, ha]
        exact (ordinary_congr_positive 0 heq (N (φ (ψ k)))).symm
      exact tendsto_nhds_unique hlim' (hν.comp hψ.tendsto_atTop)
    rw [← he]
    exact KernelRecovery.siteMap ρ b hb.measurable hp

end

end ArithmeticShiftLaws.FilterTransfer
