import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.FiniteDomination
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.StateMeasure
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SummingIdeal

open MeasureTheory
namespace JointAnalysis.AN08.Pietsch
open Summing NormingSet StateMeasure
universe u v

theorem fullBall : Spec.fullBall.{u} := NormingSet.fullBall

private theorem atomicState {S : Type u} [TopologicalSpace S] [CompactSpace S]
    {n : ℕ} (a : Fin n → S) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) :
    ∃ L ∈ states S, ∀ f : C(S, ℝ), L f = ∑ i, w i * f (a i) := by
  let A : C(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ i, w i * f (a i)
      map_add' := by intro f g; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        simp [Finset.mul_sum, mul_left_comm] }
  have hb (f : C(S, ℝ)) : ‖A f‖ ≤ 1 * ‖f‖ := by
    change ‖∑ i, w i * f (a i)‖ ≤ _
    calc
      _ ≤ ∑ i, ‖w i * f (a i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, w i * ‖f‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hw i)
      _ = _ := by rw [← Finset.sum_mul, hs]
  let B := A.mkContinuous 1 hb
  refine ⟨StrongDual.toWeakDual B, ⟨B.opNorm_le_bound zero_le_one hb, ?_, ?_⟩, fun _ => rfl⟩
  · change ∑ i, w i * (1 : C(S, ℝ)) (a i) = 1
    simpa using hs
  · intro f hf
    change 0 ≤ ∑ i, w i * f (a i)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf (a i))

variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {K : Set (WeakDual 𝕜 X)} {p : ℝ} {T : X →L[𝕜] Y}

private theorem continuousPower (K : Set (WeakDual 𝕜 X)) (hp : 1 ≤ p) (x : X) :
    Continuous fun φ : K => ‖φ.val x‖ ^ p :=
  ((WeakDual.eval_continuous x).comp continuous_subtype_val).norm.rpow_const
    (fun _ => Or.inr (zero_le_one.trans hp))

private theorem simultaneous [CompactSpace K] (hK : IsNorming K) (hp : 1 ≤ p)
    (hT : AbsolutelySumming p T) (hc : 0 < piNorm p T) :
    ∃ L ∈ states K, ∀ x : X, (‖T x‖ / piNorm p T) ^ p ≤
      L ⟨_, continuousPower K hp x⟩ := by
  classical
  let g : X → C(K, ℝ) := fun x => ⟨_, continuousPower K hp x⟩
  let D := fun x : X => {L : WeakDual ℝ C(K, ℝ) | (‖T x‖ / piNorm p T) ^ p ≤ L (g x)}
  have closedD (x : X) : IsClosed (D x) :=
    isClosed_le continuous_const (WeakDual.eval_continuous (g x))
  have finiteD (s : Finset X) : (states K ∩ ⋂ x ∈ s, D x).Nonempty := by
    let e := s.equivFin
    obtain ⟨n, a, w, hw, hs, ha⟩ := FiniteDomination.finiteDomination hK hp hT hc
      (fun i => (e.symm i).val)
    obtain ⟨L, hL, eval⟩ := atomicState a w hw hs
    refine ⟨L, hL, Set.mem_iInter₂.mpr fun x hx => ?_⟩
    change (‖T x‖ / piNorm p T) ^ p ≤ L (g x)
    rw [eval]
    have h := ha (e ⟨x, hx⟩)
    rw [Equiv.symm_apply_apply] at h
    exact h
  obtain ⟨L, hL, hall⟩ := (compactStates K).inter_iInter_nonempty D closedD finiteD
  exact ⟨L, hL, Set.mem_iInter.mp hall⟩

variable [CompleteSpace X] [CompleteSpace Y] [MeasurableSpace K] [BorelSpace K]

theorem optimalMeasure (hK : IsNorming K) (hp : 1 ≤ p) (hT : AbsolutelySumming p T) :
    ∃ μ : Measure K, Dominates K T p (piNorm p T) μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.2.1
  have hc := norm_le_piNorm hp T hT
  rcases (norm_nonneg T).trans hc |>.eq_or_lt with hz | hpos
  · have he := norm_le_zero_iff.mp (hc.trans hz.ge)
    obtain ⟨φ, hφ⟩ := hK.1
    obtain ⟨L, hL, _⟩ := atomicState (fun _ : Fin 1 => (⟨φ, hφ⟩ : K))
      (fun _ => 1) (fun _ => zero_le_one) (by simp)
    obtain ⟨μ, hμ, hr, _, _⟩ := representState K L hL
    refine ⟨μ, hK, hp, hz.le, hμ, hr, ?_⟩
    intro x
    rw [← hz, he]
    simp
  obtain ⟨L, hL, hall⟩ := simultaneous hK hp hT hpos
  obtain ⟨μ, hμ, hr, _, hrep⟩ := representState K L hL
  refine ⟨μ, hK, hp, hpos.le, hμ, hr, fun x => ?_⟩
  have h := (hall x).trans_eq (hrep _).2
  rw [mul_comm, ← div_le_iff₀ hpos, one_div]
  exact (Real.le_rpow_inv_iff_of_pos (div_nonneg (norm_nonneg _) hpos.le)
    ((Real.rpow_nonneg (div_nonneg (norm_nonneg _) hpos.le) _).trans h)
    (zero_lt_one.trans_le hp)).mpr h

theorem admissible {c : ℝ} {μ : Measure K} (h : Dominates K T p c μ) :
    c ∈ constants p T := by
  obtain ⟨hK, hp, hc, hμ, _, hdom⟩ := h
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.2.1
  have hp0 := zero_lt_one.trans_le hp
  refine ⟨hc, fun m x => ?_⟩
  let g := fun (i : Fin m) (φ : K) => ‖φ.val (x i)‖ ^ p
  have hi (i : Fin m) (_ : i ∈ Finset.univ) : Integrable (g i) μ :=
    (continuousPower K hp (x i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb := weakNorm_bounds 𝕜 hp x
  have hw := hb.2.2.2.1
  have bound (φ : K) : ∑ i, g i φ ≤ weakNorm 𝕜 p x ^ p := by
    apply (Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) hw hp0).mp
    rw [← one_div]
    exact hb.2.2.1.1 ⟨φ.val.toStrongDual, hK.2.2.1 _ φ.property, rfl⟩
  have hsum : (∑ i, ∫ φ, g i φ ∂μ) ≤ weakNorm 𝕜 p x ^ p := by
    rw [← integral_finsetSum _ hi]
    exact (integral_mono (integrable_finsetSum _ hi)
      (integrable_const (weakNorm 𝕜 p x ^ p)) bound).trans_eq (by simp)
  unfold listNorm
  rw [one_div, Real.rpow_inv_le_iff_of_pos
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hc hw) hp0,
    Real.mul_rpow hc hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hc p))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : 0 ≤ ∫ φ, g i φ ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hi' : ‖T (x i)‖ ≤ c * (∫ φ, g i φ ∂μ) ^ (1 / p) := hdom _
  refine (Real.rpow_le_rpow (norm_nonneg _) hi' hp0.le).trans_eq ?_
  rw [Real.mul_rpow hc (Real.rpow_nonneg hn _), one_div, Real.rpow_inv_rpow hn hp0.ne']

theorem domination {K : Set (WeakDual 𝕜 X)} [MeasurableSpace K] [BorelSpace K]
    (hK : IsNorming K) {p : ℝ} (hp : 1 ≤ p) (T : X →L[𝕜] Y) :
    (AbsolutelySumming p T ↔ ∃ c : ℝ, ∃ μ : Measure K, Dominates K T p c μ) ∧
    (AbsolutelySumming p T →
      IsLeast {c : ℝ | ∃ μ : Measure K, Dominates K T p c μ} (piNorm p T)) := by
  refine ⟨⟨fun h => ⟨_, optimalMeasure hK hp h⟩, ?_⟩, fun h =>
    ⟨optimalMeasure hK hp h, ?_⟩⟩
  · rintro ⟨c, μ, h⟩
    exact ⟨c, admissible h⟩
  · rintro c ⟨μ, hm⟩
    exact (isLeast_piNorm p T h).2 (admissible hm)

end JointAnalysis.AN08.Pietsch
