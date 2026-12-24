import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AdditivePeriods
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterModels
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OpenHyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OmittedAttraction
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

/-- The additive parameters with an attracting orbit of least period `p`. -/
def additivePeriodLocus (p : ℕ) : Set ℂ :=
  {c | ∃ z : ℂ, ((0 < p ∧ (additiveExp c)^[p] z = z) ∧
    ‖deriv ((additiveExp c)^[p]) z‖ < 1) ∧
    ∀ j : ℕ, 0 < j → j < p → (additiveExp c)^[j] z ≠ z}

private def multiplicativePeriodLocus (p : ℕ) : Set Parameter :=
  {param | ∃ z : ℂ, Attracting param p z ∧
    ∀ j : ℕ, 0 < j → j < p → (f param)^[j] z ≠ z}

private theorem mem_additivePeriodLocus_iff {c : ℂ} {p : ℕ} :
    c ∈ additivePeriodLocus p ↔ expParameter c ∈ multiplicativePeriodLocus p := by
  have hreturn (z : ℂ) (j : ℕ) (hj : 0 < j) :
      (f (expParameter c))^[j] z = z ↔ (additiveExp c)^[j] (z + c) = z + c := by
    simpa only [PeriodicPoint, hj, true_and] using
      (additiveExp_cycles (expParameter c) c rfl j z).1
  constructor
  · rintro ⟨w, h, hshort⟩
    obtain ⟨z, rfl⟩ := (additiveExp_conjugacy (expParameter c) c rfl).1.surjective w
    exact ⟨z, (additiveExp_cycles (expParameter c) c rfl p z).2.2.mpr h,
      fun j hj hjp => (hreturn z j hj).not.mpr (hshort j hj hjp)⟩
  · rintro ⟨z, h, hshort⟩
    exact ⟨z + c, (additiveExp_cycles (expParameter c) c rfl p z).2.2.mp h,
      fun j hj hjp => (hreturn z j hj).not.mp (hshort j hj hjp)⟩

private theorem isOpen_multiplicativePeriodLocus (p : ℕ) :
    IsOpen (multiplicativePeriodLocus p) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro param ⟨z, hz, hshort⟩
  obtain ⟨ε, g, hε, _, _, _, hg⟩ := attractingCyclePersists param p z hz
  have hball : ball (param : ℂ) ε ∈ 𝓝 (param : ℂ) := ball_mem_nhds _ hε
  have hpre : Subtype.val ⁻¹' ball (param : ℂ) ε ∈ 𝓝 param :=
    continuousAt_subtype_val.preimage_mem_nhds hball
  exact mem_of_superset hpre fun μ hμ =>
    ⟨g μ, (hg μ hμ).1, fun j hj hjp => (hg μ hμ).2 j hj hjp (hshort j hj hjp)⟩

theorem isOpen_additivePeriodLocus (p : ℕ) : IsOpen (additivePeriodLocus p) := by
  have heq : additivePeriodLocus p = expParameter ⁻¹' multiplicativePeriodLocus p :=
    Set.ext fun _ => mem_additivePeriodLocus_iff
  have hcont : Continuous expParameter :=
    Complex.continuous_exp.subtype_mk (fun c => Complex.exp_ne_zero c)
  rw [heq]
  exact (isOpen_multiplicativePeriodLocus p).preimage hcont

private theorem attracting_cycles_intersect {param z w : ℂ} {p q : ℕ}
    (hparam : param ≠ 0) (hz : Attracting param p z) (hw : Attracting param q w) :
    (cycle param p z ∩ cycle param q w).Nonempty := by
  by_contra hempty
  have hdisj : Disjoint (cycle param p z) (cycle param q w) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hempty)
  have hzCompact : IsCompact (cycle param p z) := (finite_range _).isCompact
  have hwClosed : IsClosed (cycle param q w) := (finite_range _).isClosed
  obtain ⟨δ, hδ, hsep⟩ := hdisj.exists_thickenings hzCompact hwClosed
  have hzNonempty : (cycle param p z).Nonempty := ⟨z, ⟨⟨0, hz.1.1⟩, rfl⟩⟩
  have hwNonempty : (cycle param q w).Nonempty := ⟨w, ⟨⟨0, hw.1.1⟩, rfl⟩⟩
  have hzLimit := (omittedValue_attracted param hparam p z hz).2
  have hwLimit := (omittedValue_attracted param hparam q w hw).2
  obtain ⟨n, hnz, hnw⟩ :=
    ((hzLimit.eventually_lt_const hδ).and (hwLimit.eventually_lt_const hδ)).exists
  exact Set.disjoint_left.mp hsep
    ((mem_thickening_iff_infDist_lt hzNonempty).mpr hnz)
    ((mem_thickening_iff_infDist_lt hwNonempty).mpr hnw)

private theorem eq_minimalPeriod_of_no_shorter_return {param z : ℂ} {p : ℕ}
    (hp : PeriodicPoint param p z)
    (hshort : ∀ j : ℕ, 0 < j → j < p → (f param)^[j] z ≠ z) :
    minimalPeriod (f param) z = p := by
  have hperiod : IsPeriodicPt (f param) p z := hp.2
  apply (hperiod.minimalPeriod_le hp.1).antisymm
  exact le_of_not_gt fun hlt =>
    hshort _ (hperiod.minimalPeriod_pos hp.1) hlt (iterate_minimalPeriod)

private theorem attracting_periodicOrbit_eq {param z w : ℂ} {p q : ℕ}
    (hparam : param ≠ 0) (hz : Attracting param p z) (hw : Attracting param q w) :
    periodicOrbit (f param) z = periodicOrbit (f param) w := by
  obtain ⟨u, ⟨i, hi⟩, ⟨j, hj⟩⟩ := attracting_cycles_intersect hparam hz hw
  change (f param)^[i.val] z = u at hi
  change (f param)^[j.val] w = u at hj
  calc
    periodicOrbit (f param) z = periodicOrbit (f param) ((f param)^[i.val] z) :=
      (periodicOrbit_apply_iterate_eq (mk_mem_periodicPts hz.1.1 hz.1.2) i.val).symm
    _ = periodicOrbit (f param) ((f param)^[j.val] w) := by rw [hi, hj]
    _ = periodicOrbit (f param) w :=
      periodicOrbit_apply_iterate_eq (mk_mem_periodicPts hw.1.1 hw.1.2) j.val

theorem pairwiseDisjoint_additivePeriodLocus :
    (Set.univ : Set ℕ).PairwiseDisjoint additivePeriodLocus := by
  intro p _ q _ hpq
  refine Set.disjoint_left.mpr fun c hc hd => hpq ?_
  obtain ⟨z, hz, hzShort⟩ := mem_additivePeriodLocus_iff.mp hc
  obtain ⟨w, hw, hwShort⟩ := mem_additivePeriodLocus_iff.mp hd
  have hOrbit := attracting_periodicOrbit_eq (expParameter c).property hz hw
  simpa only [periodicOrbit_length, eq_minimalPeriod_of_no_shorter_return hz.1 hzShort,
    eq_minimalPeriod_of_no_shorter_return hw.1 hwShort] using congrArg Cycle.length hOrbit

theorem iUnion_additivePeriodLocus :
    (⋃ p : ℕ, additivePeriodLocus p) = {c : ℂ | additiveHyperbolic c} := by
  ext c
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨p, z, hz, _⟩
    exact ⟨p, z, hz⟩
  · intro hc
    obtain ⟨p, z, hz⟩ := (additiveHyperbolic_iff c).mp hc
    let param := expParameter c
    obtain ⟨_, _, hatt, _⟩ := least_period_cycle hz.1
    refine ⟨minimalPeriod (f param) z, mem_additivePeriodLocus_iff.mpr ⟨z, hatt.mp hz, ?_⟩⟩
    exact fun _ hj hjm => not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj.ne' hjm

@[simp] theorem additivePeriodLocus_zero : additivePeriodLocus 0 = ∅ := by
  ext c
  simp [additivePeriodLocus]

end YeChenExp
