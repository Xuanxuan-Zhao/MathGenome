import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTQuadraticCycles

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace A056.OT

private lemma slack_bound {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {c : Z → EReal} {u : Z → ℝ} {a ε : ℝ}
    (hc : Admissible ρ c) (ha : integral ρ c = (a : EReal))
    (hu : Measurable u) (hi : Integrable u ρ) (h : ∀ z, (u z : EReal) ≤ c z)
    (he : a - ε < ∫ z, u z ∂ρ) :
    (∫⁻ z, (c z - (u z : EReal)).toENNReal ∂ρ) ≤ ENNReal.ofReal ε := by
  have hn : Admissible ρ (fun z => ((-u z : ℝ) : EReal)) := by
    refine ⟨hu.neg.coe_real_ereal, fun _ => EReal.coe_ne_bot _, ?_⟩
    simp only [EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
    exact hi.lintegral_lt_top
  have eq := (integral_add hc hn).2
  rw [ha, integral_real (f := fun z => -u z) hi.neg, integral_neg] at eq
  simp only [EReal.coe_neg, ← sub_eq_add_neg, ← EReal.coe_sub] at eq
  have hp : ∀ z, 0 ≤ c z - (u z : EReal) := fun z =>
    (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).mpr (h z)
  rw [integral_nonneg_part (Eventually.of_forall hp)] at eq
  have ht := congrArg EReal.toENNReal eq
  rw [EReal.toENNReal_coe, EReal.real_coe_toENNReal] at ht
  exact ht.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem optimalCycles : Spec.optimalCycles := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν π c b hc hb hp ht
  have had := (integral_shift (μ := (π : Measure (X × Y))) hc.measurable hb).1
  have hbot : planCost c π ≠ ⊥ := by
    have hl := (kantorovichDuality μ ν hc hb).1
    rw [hp.2, hl]
    exact ne_of_gt ((EReal.bot_lt_coe (dualObjective μ ν (fun _ => b) (fun _ => 0))).trans_le
      (le_iSup_of_le (BoundedContinuousFunction.const X b) (le_iSup_of_le
        (BoundedContinuousFunction.const Y (0 : ℝ)) (le_iSup_of_le
          (show DualFeasible c (fun _ => b) (fun _ => 0) from fun x y => by
            simpa using hb (x,y)) le_rfl))))
  let a := (planCost c π).toReal
  have ha : planCost c π = (a : EReal) := (EReal.coe_toReal ht hbot).symm
  have approx (n : ℕ) := (kantorovichDuality μ ν hc hb).2 (a - (2⁻¹ : ℝ)^n)
    (by rw [← hp.2, ha, EReal.coe_lt_coe_iff]; exact sub_lt_self _ (by positivity))
  choose f g L hfg using approx
  let u := fun n (z : X × Y) => f n z.1 + g n z.2
  have hu (n : ℕ) : Measurable (u n) :=
    ((f n).continuous.measurable.comp measurable_fst).add
      ((g n).continuous.measurable.comp measurable_snd)
  let s := fun n z => (c z - (u n z : EReal)).toENNReal
  have ms (n : ℕ) : Measurable (s n) :=
    (hc.measurable.add (hu n).coe_real_ereal.neg).ereal_toENNReal
  have bound (n : ℕ) : (∫⁻ z, s n z ∂(π : Measure (X × Y))) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    obtain ⟨hi, he⟩ := integral_marginal_sum hp.1 ((f n).integrable _) ((g n).integrable _)
    have h := slack_bound had ha (hu n) hi (fun z => (hfg n).1 z.1 z.2)
      (ε := (2⁻¹ : ℝ)^n) (he.symm ▸ (hfg n).2.2.2)
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat] at h
    exact h
  have hsum : (∫⁻ z, ∑' n, s n z ∂(π : Measure (X × Y))) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (ms n).aemeasurable)]
    exact ne_of_lt ((ENNReal.tsum_le_tsum bound).trans_lt (by
      rw [ENNReal.tsum_geometric_two]; norm_num))
  let Γ := {z | ∑' n, s n z < ∞}
  have msum : Measurable (fun z => ∑' n, s n z) := Measurable.tsum ms
  have fin (z) (hz : z ∈ Γ) : c z ≠ ⊤ ∧ c z ≠ ⊥ := by
    refine ⟨?_, had.2.1 z⟩
    intro e
    have h := ENNReal.ne_top_of_tsum_ne_top (f := fun n => s n z) (ne_of_lt hz) 0
    simp [s, e] at h
  refine ⟨Γ, measurableSet_lt msum measurable_const, ae_lt_top msum hsum, fin, ?_⟩
  have conv (z) (hz : z ∈ Γ) : Tendsto (fun n => u n z) atTop (𝓝 (c z).toReal) := by
    have hl := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (f := fun n => s n z) (ne_of_lt hz)
    have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
    have eq (n : ℕ) : (s n z).toReal = (c z).toReal - u n z := by
      have hp' : 0 ≤ c z - (u n z : EReal) :=
        (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).mpr
          ((hfg n).1 z.1 z.2)
      unfold s
      rw [EReal.toReal_toENNReal hp', EReal.toReal_sub (fin z hz).1 (fin z hz).2
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
    simpa only [Function.comp_def, eq, sub_sub_cancel, ENNReal.toReal_zero, sub_zero] using
      (tendsto_const_nhds (x := (c z).toReal)).sub hr
  intro m z hz
  have hlim : Tendsto (fun n => ∑ i, u n (z i)) atTop (𝓝 (∑ i, (c (z i)).toReal)) :=
    tendsto_finsetSum _ (fun i _ => conv _ (hz i))
  have ed : (∑ i, c (z i)) = ((∑ i, (c (z i)).toReal : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => (EReal.coe_toReal (fin _ (hz i)).1 (fin _ (hz i)).2).symm
  rw [ed]
  refine le_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall fun n => ?_)
  let r := finRotate (m+1)
  have er : (∑ i, u n (z i)) = ∑ i, (f n (z i).1 + g n (z (r i)).2) := by
    simp only [u, Finset.sum_add_distrib]
    rw [Equiv.sum_comp r (fun i => g n (z i).2)]
  change ((∑ i, u n (z i) : ℝ) : EReal) ≤ _
  rw [er, EReal.coe_finsetSum]
  exact Finset.sum_le_sum fun i _ => (hfg n).1 _ _

theorem optimalSupportCycles : Spec.optimalSupportCycles := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν π c b hc hb hp ht
  obtain ⟨Γ, _, hΓ, _, hcy⟩ := optimalCycles μ ν π
    (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
    (fun z => EReal.coe_le_coe_iff.mpr (hb z)) hp ht
  have hs : (π : Measure (X × Y)).support ⊆ closure Γ :=
    Measure.support_subset_of_isClosed isClosed_closure (hΓ.mono fun _ h => subset_closure h)
  intro m z hz
  choose w hw tw using fun i => mem_closure_iff_seq_limit.mp (hs (hz i))
  simp only [← EReal.coe_finsetSum, EReal.coe_le_coe_iff]
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun i _ => (hc.tendsto _).comp (tw i))
    (tendsto_finsetSum _ fun i _ => (hc.tendsto _).comp
      ((tw i).fst_nhds.prodMk_nhds (tw (finRotate (m+1) i)).snd_nhds))
    (Eventually.of_forall fun n => ?_)
  simpa only [← EReal.coe_finsetSum, EReal.coe_le_coe_iff, Function.comp_apply] using
    hcy m (fun i => w i n) (fun i => hw i n)

theorem quadraticCycleEquivalence : Spec.quadraticCycleEquivalence := @A056.quadraticCycles

end A056.OT
