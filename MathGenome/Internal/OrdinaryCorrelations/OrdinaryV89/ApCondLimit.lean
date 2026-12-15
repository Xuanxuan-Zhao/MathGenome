import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCondLimit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondition
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDynkin
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApNested

open MeasureTheory MeasurableSpace Filter Set
open scoped ENNReal Topology symmDiff

namespace OrdinaryV89.ApCondLimit

variable {Ω 𝕜 : Type*} [mΩ : MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}

private def fieldL2 (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    ClosedSubmodule 𝕜 (Lp 𝕜 2 μ) :=
  ⟨@lpMeas Ω 𝕜 𝕜 _ _ _ m mΩ 2 μ, @ApCondition.closedL2 Ω 𝕜 mΩ _ μ m hm⟩

private theorem fieldL2_le {m n : MeasurableSpace Ω} {hm : m ≤ mΩ} {hn : n ≤ mΩ}
    (h : m ≤ n) : @fieldL2 Ω 𝕜 mΩ _ μ m hm ≤ @fieldL2 Ω 𝕜 mΩ _ μ n hn := by
  intro f hf
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono h)

theorem indicatorInClosure : Specs.IndicatorInClosure := by
  intro Ω 𝕜 mΩ _ μ _ F hF hmono A hA c
  classical
  let V (n : ℕ) := fieldL2 (μ := μ) (𝕜 := 𝕜) (F n) (hF n)
  have hV : Monotone V := fun _ _ h => fieldL2_le (hmono h)
  let S := ⨆ n, V n
  let ind (B : Set Ω) (hB : MeasurableSet B) : Lp 𝕜 2 μ :=
    indicatorConstLp 2 hB (measure_ne_top μ B) c
  have ind_congr {B C : Set Ω} (e : B = C) (hB : MeasurableSet B)
      (hC : MeasurableSet C) : ind B hB = ind C hC := by
    subst C
    rfl
  have hstage {B : Set Ω} {n : ℕ} (hB : MeasurableSet[F n] B) :
      ind B (hF n B hB) ∈ S :=
    (le_iSup V n) (mem_lpMeas_indicatorConstLp (hF n) hB _)
  have huniv : ind univ MeasurableSet.univ ∈ S :=
    hstage (n := 0) MeasurableSet.univ
  have hadd {B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet C)
      (hd : Disjoint B C) : ind (B ∪ C) (hB.union hC) = ind B hB + ind C hC :=
    indicatorConstLp_disjoint_union hB hC _ _ hd c
  let D : DynkinSystem Ω :=
    { Has := fun B => ∃ hB : MeasurableSet B, ind B hB ∈ S
      has_empty := ⟨MeasurableSet.empty, by simp [ind, indicatorConstLp_empty]⟩
      has_compl := by
        rintro B ⟨hB, hmem⟩
        refine ⟨hB.compl, ?_⟩
        have he : ind univ MeasurableSet.univ = ind B hB + ind Bᶜ hB.compl :=
          (ind_congr (union_compl_self B).symm _ _).trans (hadd hB hB.compl disjoint_compl_right)
        rw [show ind Bᶜ hB.compl = ind univ MeasurableSet.univ - ind B hB by rw [he, add_sub_cancel_left]]
        exact S.sub_mem huniv hmem
      has_iUnion_nat := by
        intro B hd hB
        choose hmeas hmem using hB
        have hacc (n : ℕ) : MeasurableSet (accumulate B n) :=
          MeasurableSet.biUnion (Set.to_countable _) fun i _ => hmeas i
        have hpartial (n : ℕ) : ind (accumulate B n) (hacc n) ∈ S := by
          induction n with
          | zero =>
            rw [ind_congr (accumulate_zero_nat B) _ (hmeas 0)]
            exact hmem 0
          | succ n ih =>
            have hd' : Disjoint (accumulate B n) (B (n + 1)) := by
              rw [accumulate_def, disjoint_iUnion_left]
              intro i
              rw [disjoint_iUnion_left]
              intro hi
              exact hd (Nat.ne_of_lt (Nat.lt_succ_of_le hi))
            rw [ind_congr (accumulate_succ B n) _ ((hacc n).union (hmeas (n + 1))),
              hadd (hacc n) (hmeas (n + 1)) hd']
            exact S.add_mem ih (hmem (n + 1))
        refine ⟨MeasurableSet.iUnion hmeas, ?_⟩
        refine S.isClosed.mem_of_tendsto (f := fun n => ind (accumulate B n) (hacc n))
          (b := atTop) ?_ (Eventually.of_forall hpartial)
        apply tendsto_indicatorConstLp_set (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        have htail := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
          (μ := μ) (fun i => (hmeas i).nullMeasurableSet) hd
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
        · intro n
          exact zero_le
        · intro n
          apply measure_mono
          rw [symmDiff_of_le (accumulate_subset_iUnion n)]
          intro x hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
          have hni : n ≤ i := by
            by_contra! hin
            exact hx.2 (mem_iUnion₂.mpr ⟨i, hin.le, hi⟩)
          exact mem_iUnion₂.mpr ⟨i, hni, hi⟩ }
  let P : Set (Set Ω) := {B | ∃ n, MeasurableSet[F n] B}
  have hgen : generateFrom P = ⨆ n, F n := by
    have hP : P = ⋃ n, {B | MeasurableSet[F n] B} := by
      ext B
      simp [P]
    rw [hP, ← iSup_generateFrom]
    exact iSup_congr fun n => @generateFrom_measurableSet Ω (F n)
  have hπ := ApDynkin.dynkinSystemEqGenerated P ⟨0, MeasurableSet.univ⟩
    (by
      rintro B ⟨i, hB⟩ C ⟨j, hC⟩
      exact ⟨max i j, ((hmono (le_max_left i j)) B hB).inter ((hmono (le_max_right i j)) C hC)⟩)
  have hle : DynkinSystem.generate P ≤ D := D.generate_le (by
    rintro B ⟨n, hB⟩
    exact ⟨hF n B hB, hstage hB⟩)
  rw [hπ, hgen] at hle
  obtain ⟨_, hmem⟩ := hle A hA
  change ind A ((iSup_le hF) A hA) ∈ closure (⋃ n, (V n : Set (Lp 𝕜 2 μ)))
  rw [← ApNested.increasingSupCarrier V hV]
  exact hmem

theorem l2Closure : Specs.L2Closure := by
  intro Ω 𝕜 mΩ _ μ _ F hF hmono
  let V (n : ℕ) := fieldL2 (μ := μ) (𝕜 := 𝕜) (F n) (hF n)
  let W := fieldL2 (μ := μ) (𝕜 := 𝕜) (⨆ n, F n) (iSup_le hF)
  have hV : Monotone V := fun _ _ h => fieldL2_le (hmono h)
  change closure (⋃ n, (V n : Set (Lp 𝕜 2 μ))) = (W : Set (Lp 𝕜 2 μ))
  rw [← ApNested.increasingSupCarrier V hV]
  let S := ⨆ n, V n
  suffices S = W by
    exact congrArg (fun Q : ClosedSubmodule 𝕜 (Lp 𝕜 2 μ) => (Q : Set (Lp 𝕜 2 μ))) this
  apply le_antisymm
  · exact iSup_le fun i => fieldL2_le (le_iSup F i)
  · intro f hf
    refine Lp.induction_stronglyMeasurable (iSup_le hF) (by norm_num)
      (fun g => g ∈ S) ?_ ?_ ?_ f (mem_lpMeas_iff_aestronglyMeasurable.mp hf)
    · intro c A hA hμ
      change indicatorConstLp 2 ((iSup_le hF) A hA) hμ.ne c ∈ (S : Set (Lp 𝕜 2 μ))
      rw [ApNested.increasingSupCarrier V hV]
      exact indicatorInClosure F hF hmono A hA c
    · intro f g hf hg _ _ _ hf' hg'
      exact S.add_mem hf' hg'
    · exact S.isClosed.preimage continuous_subtype_val

theorem l2Convergence : Specs.L2Convergence := by
  intro Ω 𝕜 mΩ _ μ _ F hF hmono Y hY
  let V (n : ℕ) := fieldL2 (μ := μ) (𝕜 := 𝕜) (F n) (hF n)
  let W := fieldL2 (μ := μ) (𝕜 := 𝕜) (⨆ n, F n) (iSup_le hF)
  have hV : Monotone V := fun _ _ h => fieldL2_le (hmono h)
  have he : (⨆ n, V n) = W := by
    apply SetLike.coe_injective
    rw [ApNested.increasingSupCarrier V hV]
    exact l2Closure F hF hmono
  have ht := ApNested.increasingProjectionLimit V hV (hY.toLp Y)
  have he' := congrArg (fun Q : ClosedSubmodule 𝕜 (Lp 𝕜 2 μ) =>
    Q.toSubmodule.starProjection (hY.toLp Y)) he
  rw [he'] at ht
  have hn := tendsto_iff_dist_tendsto_zero.mp ht
  simp only [dist_eq_norm] at hn
  have hp := ENNReal.tendsto_ofReal hn
  simp only [ENNReal.ofReal_zero, ofReal_norm, Lp.enorm_def] at hp
  refine hp.congr fun n => eLpNorm_congr_ae ?_
  exact (Lp.coeFn_sub _ _).trans
    ((ApCondition.projection (F n) (hF n) Y hY).sub
      (ApCondition.projection (⨆ j, F j) (iSup_le hF) Y hY))

private theorem l1Convergence_of_memLp [IsProbabilityMeasure μ]
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ n, F n ≤ mΩ)
    (hmono : Monotone F) (Y : Ω → 𝕜) (hY : MemLp Y 2 μ) :
    Tendsto (fun n => ∫ x, ‖μ[Y | F n] x - μ[Y | ⨆ j, F j] x‖ ∂μ) atTop (𝓝 0) := by
  have h (n : ℕ) : Integrable (μ[Y | F n] - μ[Y | ⨆ j, F j]) μ :=
    integrable_condExp.sub integrable_condExp
  have hb (n : ℕ) :
      (∫ x, ‖μ[Y | F n] x - μ[Y | ⨆ j, F j] x‖ ∂μ) ≤
        (eLpNorm (μ[Y | F n] - μ[Y | ⨆ j, F j]) 2 μ).toReal := by
    rw [show (∫ x, ‖μ[Y | F n] x - μ[Y | ⨆ j, F j] x‖ ∂μ) =
          (eLpNorm (μ[Y | F n] - μ[Y | ⨆ j, F j]) 1 μ).toReal by
      rw [eLpNorm_one_eq_lintegral_enorm (h n).aestronglyMeasurable]
      exact integral_norm_eq_lintegral_enorm (h n).aestronglyMeasurable]
    exact ENNReal.toReal_mono ((hY.condExp one_le_two).sub
      (hY.condExp one_le_two)).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) hb
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (l2Convergence F hF hmono Y hY)

private theorem integralNormTriangle {U V W : Ω → 𝕜}
    (hU : Integrable U μ) (hV : Integrable V μ) (hW : Integrable W μ) :
    (∫ x, ‖U x - W x‖ ∂μ) ≤ (∫ x, ‖U x - V x‖ ∂μ) + ∫ x, ‖V x - W x‖ ∂μ := by
  calc
    _ ≤ ∫ x, ‖U x - V x‖ + ‖V x - W x‖ ∂μ :=
      integral_mono (hU.sub hW).norm ((hU.sub hV).norm.add (hV.sub hW).norm)
        fun x => norm_sub_le_norm_sub_add_norm_sub (U x) (V x) (W x)
    _ = _ := integral_add (hU.sub hV).norm (hV.sub hW).norm

theorem l1Convergence : Specs.L1Convergence := by
  intro Ω 𝕜 mΩ _ μ _ F hF hmono Y hY
  let T := ApCondition.Specs.truncate Y
  obtain ⟨hT, happrox⟩ := ApCondition.truncationExtension mΩ (le_refl mΩ) Y hY
  have hdist : Tendsto (fun k => ∫ x, ‖T k x - Y x‖ ∂μ) atTop (𝓝 0) := by
    refine happrox.congr fun k => integral_congr_ae ?_
    have hTk := (ApCondition.projection mΩ le_rfl (T k) (hT k)).trans
      (condExp_of_aestronglyMeasurable' le_rfl (hT k).aestronglyMeasurable
        ((hT k).integrable one_le_two))
    have hY' := condExp_of_aestronglyMeasurable' le_rfl hY.aestronglyMeasurable hY
    exact (hTk.sub hY').mono fun x hx => congrArg norm hx
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg fun _ => norm_nonneg _)
  · intro ε hε
    obtain ⟨k, hk⟩ := ((tendsto_order.1 hdist).2 (ε / 3) (by positivity)).exists
    have hTk := (hT k).integrable one_le_two
    have hsmall := (tendsto_order.1 (l1Convergence_of_memLp F hF hmono (T k) (hT k))).2
      (ε / 3) (by positivity)
    filter_upwards [hsmall] with n hn
    have hfirst := ApCondition.l1Contraction (F n) (hF n) Y (T k) hY hTk
    simp_rw [norm_sub_rev (Y _) (T k _)] at hfirst
    have hlast := ApCondition.l1Contraction (⨆ j, F j) (iSup_le hF) (T k) Y hTk hY
    have htri₁ := integralNormTriangle (U := μ[Y | F n]) (V := μ[T k | F n])
      (W := μ[Y | ⨆ j, F j]) integrable_condExp integrable_condExp integrable_condExp
    have htri₂ := integralNormTriangle (U := μ[T k | F n]) (V := μ[T k | ⨆ j, F j])
      (W := μ[Y | ⨆ j, F j]) integrable_condExp integrable_condExp integrable_condExp
    linarith

end OrdinaryV89.ApCondLimit
