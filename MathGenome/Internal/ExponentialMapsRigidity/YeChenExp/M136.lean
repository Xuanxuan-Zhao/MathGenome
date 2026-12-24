import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M136
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M132

noncomputable section

open Filter Function MeasureTheory Set
open scoped Asymptotics ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M136 Specs.YeChenExp.M132
open Specs.YeChenExp.MThreeData (h)
open Specs.YeChenExp.MThreeLift
open Specs.YeChenExp.Exp (Parameter)

private theorem sqrt_gap_small {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    (fun n => Real.sqrt (g n)) =o[atTop] g := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hroot : Tendsto (fun n => Real.sqrt (g n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hg
  filter_upwards [hg.eventually_ge_atTop 0, hroot.eventually_ge_atTop (1 / ε)]
    with n hn hsmall
  have hmul : 1 ≤ Real.sqrt (g n) * ε := (div_le_iff₀ hε).mp hsmall
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hn]
  calc
    Real.sqrt (g n) = 1 * Real.sqrt (g n) := (one_mul _).symm
    _ ≤ (Real.sqrt (g n) * ε) * Real.sqrt (g n) :=
      mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
    _ = ε * (Real.sqrt (g n)) ^ 2 := by ring
    _ = ε * g n := by rw [Real.sq_sqrt hn]

private theorem firstCrossing_unique {c : Parameter} {x : ℂ} {h₀ a₀ : ℝ} {m n : ℕ}
    (hm : FirstCrossing c x h₀ a₀ m) (hn : FirstCrossing c x h₀ a₀ n) : m = n := by
  rcases lt_trichotomy m n with hlt | heq | hlt
  · exact (not_lt_of_ge (hn.2 _ hlt) hm.1).elim
  · exact heq
  · exact (not_lt_of_ge (hm.2 _ hlt) hn.1).elim

private theorem measurableSet_firstCrossing (c : Parameter) (h₀ a₀ : ℝ) (n : ℕ) :
    MeasurableSet {x | FirstCrossing c x h₀ a₀ n} := by
  have hc (j : ℕ) : Continuous (fun x : ℂ => ((Specs.YeChenExp.Exp.f c)^[j] x).re) :=
    Complex.continuous_re.comp ((by
      unfold Specs.YeChenExp.Exp.f
      fun_prop : Continuous (Specs.YeChenExp.Exp.f c)).iterate j)
  have heq : {x | FirstCrossing c x h₀ a₀ n} =
      {x | ((Specs.YeChenExp.Exp.f c)^[n] x).re < h₀ - a₀} ∩
        ⋂ j : ℕ, ⋂ (_ : j < n), {x | h₀ - a₀ ≤ ((Specs.YeChenExp.Exp.f c)^[j] x).re} := by
    ext x
    simp [FirstCrossing]
  rw [heq]
  exact ((hc n).isOpen_preimage _ isOpen_Iio).measurableSet.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isClosed_le continuous_const (hc j)).measurableSet)

private theorem endpoint_firstCrossing {c : Parameter} {x : ℂ} {s : ThreeMarkedOrbitData}
    {A N : ℝ} (P : HorizontalChart c x) (hA : 0 < A) (hN : 2 < N)
    (hh : P.h = h c s) (hB : A < Specs.YeChenExp.MHorizontal.HorizontalChart.B P)
    (hS : ENNReal.ofReal (Real.log N) < P.S) (hstay : StaysInside c s A P) :
    FirstCrossing c (P.P (-(N : ℂ))) (h c s) (2 * A) P.k := by
  have hn : 1 < N := by linarith
  obtain ⟨hmem, heq⟩ := HorizontalChart.stretch_lift P N hn hS
  refine ⟨?_, fun j hj => (hstay j hj _ hmem).2.2.le⟩
  rw [heq, (horizontalStretch_coordinates _ _ _).1, hh]
  change h c s + N * (((Specs.YeChenExp.Exp.f c)^[P.k] x).re - h c s) < h c s - 2 * A
  have hBA : A < h c s - ((Specs.YeChenExp.Exp.f c)^[P.k] x).re := by
    simpa [Specs.YeChenExp.MHorizontal.HorizontalChart.B,
      Specs.YeChenExp.MHorizontal.HorizontalChart.w, hh] using hB
  have h1 := mul_lt_mul_of_pos_left hBA (by linarith : 0 < N)
  have h2 := mul_lt_mul_of_pos_right hN hA
  linarith

theorem threeMarked_obstruction : threeMarked_obstruction_type := by
  classical
  intro c μ E C hfield hmeas hJulia hbounded hpositive hpoints hsep hentry
  rintro ⟨s, hs⟩
  let A (n : ℕ) := Real.sqrt (Specs.YeChenExp.MThreeData.J (s n))
  have hgap := threeMarked_logGap hs
  have hA : Tendsto A atTop atTop := Real.tendsto_sqrt_atTop.comp hgap
  obtain ⟨S, hS, hh, hcharts⟩ :=
    threeMarked_horizontalCharts (le_refl atTop) hs hA (sqrt_gap_small hgap)
      hbounded hsep hentry
  -- One null set removes the puncture orbits at every scale.
  let F := E \ liftException c s
  have hFE : F ⊆ E := fun _ hx => hx.1
  obtain ⟨hcount, hzero⟩ := threeMarked_liftException c s
  have hFmeas : NullMeasurableSet F planeArea := hmeas.diff hcount.measurableSet.nullMeasurableSet
  have hFarea : planeArea F = planeArea E := measure_sdiff_null hzero
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hbounded
  have hnull : planeArea F = 0 := by
    apply horizontal_stretch_null c R μ F 1
    intro L
    let N := max L 2 + 1
    have hLN : L < N := by dsimp [N]; linarith [le_max_left L 2]
    have hN : 2 < N := by dsimp [N]; linarith [le_max_right L 2]
    have hN₁ : 1 < N := by linarith
    have hlog := hS.eventually_gt_atTop (Real.log N)
    have hpos := hA.eventually_gt_atTop 0
    -- Start on the tail where every chart contains the stretch segment.
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hcharts.and (hlog.and hpos))
    have htail (n : ℕ) := hm (n + m) (Nat.le_add_left m n)
    let P : Charts c F := fun n x => Classical.choose ((htail n).1 x x.property)
    have hp (n : ℕ) (x : F) :
        (P n x).h = h c (s (n + m)) ∧ (P n x).S = ENNReal.ofReal (S (n + m)) ∧
        FirstCrossing c x (h c (s (n + m))) (A (n + m)) (P n x).k ∧
        A (n + m) < Specs.YeChenExp.MHorizontal.HorizontalChart.B (P n x) ∧
        Specs.YeChenExp.MHorizontal.HorizontalChart.B (P n x) ≤ A (n + m) + C ∧
        StaysInside c (s (n + m)) (A (n + m)) (P n x) :=
      Classical.choose_spec ((htail n).1 x x.property)
    have hrad (n : ℕ) (x : F) : ENNReal.ofReal (Real.log N) < (P n x).S := by
      rw [(hp n x).2.1]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.log_nonneg hN₁.le)).mpr (htail n).2.1
    refine ⟨N, hLN, P, fun _ => F, ?_, ?_⟩
    · refine ⟨hfield, hFmeas, fun x hx => ⟨hJulia (hFE hx), hR (hFE hx)⟩,
        fun x => (hpoints x (hFE x.property)).1, fun x => (hpoints x (hFE x.property)).2,
        ?_, ?_, ?_⟩
      · intro x
        exact (hh.comp (tendsto_add_atTop_nat m)).congr fun n => (hp n x).1.symm
      · intro x
        exact tendsto_atTop.mpr fun b =>
          ((hA.comp (tendsto_add_atTop_nat m)).eventually_ge_atTop b).mono fun n hn =>
            hn.trans (hp n x).2.2.2.1.le
      · intro x
        exact (ENNReal.tendsto_ofReal_atTop.comp (hS.comp (tendsto_add_atTop_nat m))).congr
          fun n => (hp n x).2.1.symm
    · refine ⟨hN₁, ?_, ?_, fun _ => hFmeas, fun _ => subset_rfl, hrad, ?_, ?_⟩
      · intro n
        apply (countable_range (fun k : ℕ => (k, h c (s (n + m))))).mono
        rintro _ ⟨x, rfl⟩
        exact ⟨(P n x).k, Prod.ext rfl (hp n x).1.symm⟩
      · intro n l
        by_cases hl : h c (s (n + m)) = l.2
        · have heq : {x : ℂ | ∃ hx : x ∈ F, ((P n ⟨x, hx⟩).k, (P n ⟨x, hx⟩).h) = l} =
              F ∩ {x | FirstCrossing c x (h c (s (n + m))) (A (n + m)) l.1} := by
            ext x
            constructor
            · rintro ⟨hx, he⟩
              exact ⟨hx, (congrArg Prod.fst he) ▸ (hp n ⟨x, hx⟩).2.2.1⟩
            · rintro ⟨hx, he⟩
              refine ⟨hx, Prod.ext ?_ ((hp n ⟨x, hx⟩).1.trans hl)⟩
              exact firstCrossing_unique (hp n ⟨x, hx⟩).2.2.1 he
          rw [heq]
          exact hFmeas.inter (measurableSet_firstCrossing _ _ _ _).nullMeasurableSet
        · have heq : {x : ℂ | ∃ hx : x ∈ F, ((P n ⟨x, hx⟩).k, (P n ⟨x, hx⟩).h) = l} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro x ⟨hx, he⟩
            exact hl ((hp n ⟨x, hx⟩).1.symm.trans (congrArg Prod.snd he))
          rw [heq]
          exact MeasurableSet.empty.nullMeasurableSet
      · filter_upwards [ae_restrict_mem₀ hFmeas] with x hx
        exact Eventually.of_forall fun _ => hx
      · intro n y
        simp only [Nat.cast_one]
        apply encard_le_one_iff.mpr
        rintro x z ⟨hx, hxy⟩ ⟨hz, hzy⟩
        let p := P n ⟨x, hx⟩
        let q := P n ⟨z, hz⟩
        have hpx := hp n ⟨x, hx⟩
        have hqz := hp n ⟨z, hz⟩
        have hpc := endpoint_firstCrossing p (htail n).2.2 hN hpx.1 hpx.2.2.2.1
          (hrad n ⟨x, hx⟩) hpx.2.2.2.2.2
        have hqc := endpoint_firstCrossing q (htail n).2.2 hN hqz.1 hqz.2.2.2.1
          (hrad n ⟨z, hz⟩) hqz.2.2.2.2.2
        rw [show p.P (-(N : ℂ)) = y from hxy] at hpc
        rw [show q.P (-(N : ℂ)) = y from hzy] at hqc
        -- The common endpoint fixes the time and the scale fixes the height.
        exact MHorizontalLift.recover_source p q hN₁ (hrad n ⟨x, hx⟩) (hrad n ⟨z, hz⟩)
          (firstCrossing_unique hpc hqc) (hpx.1.trans hqz.1.symm) (hxy.trans hzy.symm)
  exact hpositive.ne' (hFarea.symm.trans hnull)

end YeChenExp
