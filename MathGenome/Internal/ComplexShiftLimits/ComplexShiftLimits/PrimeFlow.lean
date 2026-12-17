import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeFlow
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PrimeFlow
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology

open private curve_add timeLaw_toMeasure from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PrimeFlow

namespace ComplexShiftLimits.PrimeFlow

private theorem eventually_uniform_open_mass
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (U : Set (P → Circle)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧
      ∀ᶠ L : ℝ in atTop, ∀ q : P → Circle,
        δ ≤ (ShiftLimits.PrimeFlow.averageLaw P L : Measure (P → Circle))
          ((fun x => q * x) ⁻¹' U) := by
  classical
  let G := P → Circle
  let μ : Measure G := ShiftLimits.PrimeFlow.torusHaar P
  let : Measure.IsMulLeftInvariant (ShiftLimits.ProcessSpec.circleHaar : Measure Circle) := by
    change Measure.IsMulLeftInvariant (Measure.haarMeasure _)
    infer_instance
  let : Measure.IsOpenPosMeasure (ShiftLimits.ProcessSpec.circleHaar : Measure Circle) := by
    change Measure.IsOpenPosMeasure (Measure.haarMeasure _)
    infer_instance
  let : Measure.IsMulLeftInvariant μ := by
    change Measure.IsMulLeftInvariant
      (Measure.pi fun _ : P => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle))
    infer_instance
  let : Measure.IsOpenPosMeasure μ := by
    change Measure.IsOpenPosMeasure
      (Measure.pi fun _ : P => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle))
    infer_instance
  obtain ⟨u, hu⟩ := hne
  let m : G × G → G := fun x => x.1 * x.2
  have hm : Continuous m := continuous_fst.mul continuous_snd
  have h_nhds : m ⁻¹' U ∈ 𝓝 ((1 : G), u) :=
    (hU.preimage hm).mem_nhds (by simpa [m] using hu)
  obtain ⟨V, W, hV, h1V, hW, huW, hVW⟩ := mem_nhds_prod_iff'.mp h_nhds
  obtain ⟨δ, hδ, hδW⟩ := exists_between (hW.measure_pos μ ⟨u, huW⟩)
  -- If q belongs to N g, the translate of U specified by q contains B g.
  let N (g : G) := (fun q => q * g⁻¹) ⁻¹' V
  let B (g : G) := (fun x => g * x) ⁻¹' W
  have hN (g : G) : IsOpen (N g) := hV.preimage (continuous_id.mul continuous_const)
  have hB (g : G) : IsOpen (B g) := hW.preimage (continuous_const.mul continuous_id)
  have hcover : (univ : Set G) ⊆ ⋃ g, N g := by
    intro g _
    refine mem_iUnion.mpr ⟨g, ?_⟩
    change g * g⁻¹ ∈ V
    rwa [mul_inv_cancel]
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover N hN hcover
  have hevent (g : G) :
      ∀ᶠ L : ℝ in atTop,
        δ ≤ (ShiftLimits.PrimeFlow.averageLaw P L : Measure G) (B g) := by
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (ShiftLimits.PrimeFlow.equidistributed P hP) (hB g)
    have hmass : μ (B g) = μ W := measure_preimage_mul μ g W
    have hlt : δ < atTop.liminf
        (fun L : ℝ => (ShiftLimits.PrimeFlow.averageLaw P L : Measure G) (B g)) :=
      (hδW.trans_eq hmass.symm).trans_le hlim
    exact (eventually_lt_of_lt_liminf hlt).mono fun _ h => h.le
  refine ⟨δ, hδ, hδW.trans_le le_top, ?_⟩
  have hfinite := (eventually_all_finset S).mpr (fun g _ => hevent g)
  filter_upwards [hfinite] with L hL q
  obtain ⟨g, hg, hq⟩ := mem_iUnion₂.mp (hS (mem_univ q))
  refine (hL g hg).trans (measure_mono ?_)
  intro x hx
  have h := hVW (show (q * g⁻¹, g * x) ∈ V ×ˢ W from ⟨hq, hx⟩)
  change (q * g⁻¹) * (g * x) ∈ U at h
  rwa [mul_assoc, inv_mul_cancel_left] at h

theorem uniformBoxFraction : PrimeFlowSpec.uniformBoxFraction := by
  classical
  intro P hP U hU hne
  let box : Set (P → Circle) := univ.pi U
  have hopen : IsOpen box := isOpen_set_pi finite_univ (fun p _ => hU p)
  have hbox : box.Nonempty := by
    choose z hz using hne
    exact ⟨z, fun p _ => hz p⟩
  obtain ⟨δ, hδ, hδfin, hevent⟩ := eventually_uniform_open_mass P hP box hopen hbox
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  refine ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hδfin.ne, max T 1, by positivity, ?_⟩
  intro A L hL z
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_right T 1).trans hL)
  -- Moving the time origin to A absorbs the starting phase into the rotation.
  let q : P → Circle := z * ShiftLimits.PrimeFlow.curve P A
  let V := (fun x => q * x) ⁻¹' box
  have hV : IsOpen V := hopen.preimage (continuous_const.mul continuous_id)
  have hc := (ShiftLimits.PrimeFlow.continuous_curve P).measurable
  have hmass := hT L ((le_max_left T 1).trans hL) q
  change δ ≤ (((ShiftLimits.PrimeFlowSpec.timeLaw L).map
    (ShiftLimits.PrimeFlow.curve P)) : Measure (P → Circle)) V at hmass
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hc hV.measurableSet,
    timeLaw_toMeasure hLpos, Measure.smul_apply,
    Measure.restrict_apply (hc hV.measurableSet), smul_eq_mul] at hmass
  let hits := {t ∈ Ioo A (A + L) | ∀ p : P,
    z p * ShiftLimits.PrimeFlowSpec.curve P t p ∈ U p}
  have hshift : (fun t : ℝ => A + t) ⁻¹' hits =
      ShiftLimits.PrimeFlow.curve P ⁻¹' V ∩ Ioo 0 L := by
    ext t
    change (A + t ∈ Ioo A (A + L) ∧ ∀ p : P,
      z p * ShiftLimits.PrimeFlow.curve P (A + t) p ∈ U p) ↔
        (q * ShiftLimits.PrimeFlow.curve P t ∈ box ∧ t ∈ Ioo 0 L)
    rw [curve_add]
    simp only [mem_Ioo, lt_add_iff_pos_right, add_lt_add_iff_left, box, Set.mem_pi,
      mem_univ, true_implies, q, Pi.mul_apply, mul_assoc, and_comm]
  have hvol : volume (ShiftLimits.PrimeFlow.curve P ⁻¹' V ∩ Ioc 0 L) =
      volume hits := by
    calc
      _ = volume (ShiftLimits.PrimeFlow.curve P ⁻¹' V ∩ Ioo 0 L) :=
        measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioo_ae_eq_Ioc.symm)
      _ = _ := by rw [← hshift, measure_preimage_add]
  rw [hvol] at hmass
  change ENNReal.ofReal (δ.toReal * L) ≤ volume hits
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hδfin.ne]
  calc
    δ * ENNReal.ofReal L ≤ (ENNReal.ofReal L)⁻¹ * volume hits * ENNReal.ofReal L :=
      mul_le_mul_left hmass _
    _ = (ENNReal.ofReal L * (ENNReal.ofReal L)⁻¹) * volume hits := by ac_rfl
    _ = volume hits := by
      rw [ENNReal.mul_inv_cancel (by simp [hLpos]) ENNReal.ofReal_ne_top, one_mul]

theorem visitsBox : PrimeFlowSpec.visitsBox := by
  intro P hP U hU hne
  obtain ⟨c, hc, L₀, hL₀, hlower⟩ := uniformBoxFraction P hP U hU hne
  refine ⟨L₀, hL₀, fun A L hL => ?_⟩
  have h := hlower A L hL 1
  simp only [Pi.one_apply, one_mul] at h
  exact nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.mpr
    (mul_pos hc (hL₀.trans_le hL))).trans_le h).ne'

end ComplexShiftLimits.PrimeFlow
