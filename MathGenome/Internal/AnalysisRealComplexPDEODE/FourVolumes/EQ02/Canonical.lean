import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Survival
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_09

open Metric
open scoped Topology
open Specs.D13Unified.Ch04.MaximalSolutionMap

open Set D13Unified
open Specs.D13Unified.Ch03.LocalLipschitz
open Specs.D13Unified.Ch04.MaximalSolution
namespace FourVolumes.EQ02.Canonical
universe u v

theorem eval_mem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E) (h : (s, ξ) ∈ F.domain) :
    F.eval s ξ = F.field ⟨(s, ξ), h⟩ := by
  exact F.eval_of_mem h

theorem parameter_eval_mem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P) (h : ((s, ξ), p) ∈ F.domain) :
    F.eval s ξ p = F.field ⟨((s, ξ), p), h⟩ := by
  exact dite_eq_left h

theorem solution_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (I : TimeInterval) (x : ℝ → E) :
    ClassicalSolution F.domain F.eval I.carrier x ↔
      I.carrier.Nontrivial ∧ IsSolutionOn F I x := by
  constructor
  · intro h
    exact ⟨h.1.2, h.2.2.1, h.2.1, h.2.2.2.2⟩
  · rintro ⟨hn, hc, hg, hd⟩
    exact ⟨⟨I.ordConnected, hn⟩, hg, hc,
      F.continuousOn_eval.comp (continuousOn_id.prodMk hc) (fun t ht => hg t ht), hd⟩

theorem open_solution_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (I : OpenTimeInterval) (x : ℝ → E) :
    ClassicalSolution F.domain F.eval I.carrier x ↔ IsClassicalSolutionOn F I x := by
  obtain ⟨s, hs⟩ := I.nonempty
  obtain ⟨a, b, hab, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (I.isOpen.mem_nhds hs)
  obtain ⟨r, hr, hrb⟩ := exists_between hab.2
  have hn : I.carrier.Nontrivial := ⟨s, hs, r, sub ⟨hab.1.trans hr, hrb⟩, hr.ne⟩
  exact (solution_iff F I.toTimeInterval x).trans
    ((and_iff_right hn).trans (classical_iff_solutionOn F I x).symm)

theorem maximal_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (x : Solution F) :
    MaximalClassicalSolution F.domain F.eval x.interval.carrier x.representative ↔
      D13Unified.IsMaximal x := by
  constructor
  · rintro h ⟨y, he, hlt⟩
    exact hlt.2 (h.2 _ _ ((open_solution_iff F y.interval _).mpr y.isSolution) he)
  · intro hm
    refine ⟨(open_solution_iff F x.interval _).mpr x.isSolution, ?_⟩
    intro J y hy e
    obtain ⟨K, z, hk, ez, ho⟩ :=
      hy.exists_maximal_extension F.isOpen_domain F.continuousOn_eval
    let B : OpenTimeInterval := ⟨⟨K, hk.1.1.2.nonempty, hk.1.1.1⟩, ho⟩
    let w : Solution F := ⟨B, z, (open_solution_iff F B z).mp hk.1⟩
    have sub := e.1.trans ez.1
    by_contra bad
    exact hm ⟨w, ⟨sub, fun t ht => (ez.2 (e.1 ht)).trans (e.2 ht)⟩,
      sub, fun rev => bad (ez.1.trans rev)⟩

theorem maximalThrough {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E) :
    TwoSidedLocalUniqueness F.domain F.eval → (s, ξ) ∈ F.domain →
    MaximalThrough F s ξ := by
  intro hu hs
  have localEx : ∀ t z, (t, z) ∈ F.domain →
      ∃ J ∈ 𝓝 t, ∃ y, ClassicalIVP F.domain F.eval J y t z := by
    intro t z h
    obtain ⟨a, ha, y, hy⟩ := peano_local (f := F.eval)
      (mem_interior_iff_mem_nhds.mpr (F.isOpen_domain.mem_nhds h)) F.continuousOn_eval
    exact ⟨_, Icc_mem_nhds (sub_lt_self t ha) (lt_add_of_pos_right t ha), y, hy⟩
  obtain ⟨I, x, hm, hb, ho, largest, unique⟩ := hu.exists_unique_maximal localEx hs
  let B : OpenTimeInterval := ⟨⟨I, ⟨s, hb.1⟩, hm.1.1.1⟩, ho⟩
  let w : Solution F := ⟨B, x, (open_solution_iff F B x).mp hm.1⟩
  refine ⟨w, hb.1, hb.2, (maximal_iff F w).mp hm,
    D13Unified.Ch04.MaximalSolution.open_interval_endpoints B s hb.1, ?_, ?_⟩
  · intro J y hy
    exact largest _ y ⟨(open_solution_iff F J y).mpr hy.1, hy.2⟩
  · intro y hy he my
    obtain ⟨eq, val⟩ := unique s hb.1 _ _ ((maximal_iff F y).mpr my)
      ⟨hy, he.trans hb.2.symm⟩
    exact ⟨eq.symm, fun t ht => (val (eq.symm ▸ ht : t ∈ I)).symm⟩

theorem canonical {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E) :
    TwoSidedLocalUniqueness F.domain F.eval → (s, ξ) ∈ F.domain →
    let I := (F.maximalInterval s ξ).carrier
    let x := F.solutionCurve s ξ
    MaximalClassicalSolution F.domain F.eval I x ∧ BasedAt I x s ξ ∧
    F.lowerEndpoint s ξ < (s : EReal) ∧ (s : EReal) < F.upperEndpoint s ξ ∧
    I = {t : ℝ | F.lowerEndpoint s ξ < (t : EReal) ∧ (t : EReal) < F.upperEndpoint s ξ} ∧
    (∀ J y, ClassicalIVP F.domain F.eval J y s ξ → ExtendsCurve J y I x) ∧
    (∀ J y, MaximalClassicalSolution F.domain F.eval J y → BasedAt J y s ξ →
      SameCurve I x J y) ∧
    ∀ t, (t, (s, ξ)) ∈ F.solutionDomain ↔ t ∈ I := by
  intro hu hs
  have h := maximalThrough F s ξ hu hs
  have good : DataCorrect F s ξ (maximalDataValue F s ξ) := by
    have spec := Classical.choose_spec h
    have ends := Classical.choose_spec (Classical.choose_spec spec.2.2.2.1)
    unfold maximalDataValue
    rw [dite_eq_left h]
    exact ⟨(Classical.choose h).isSolution, spec.1, spec.2.1, spec.2.2.1,
      ends, spec.2.2.2.2⟩
  obtain ⟨hc, hi, he, hm, ends, large, _⟩ := good
  let w : Solution F := ⟨F.maximalInterval s ξ, F.solutionCurve s ξ, hc⟩
  have mx := (maximal_iff F w).mpr hm
  have largest : ∀ J y, ClassicalIVP F.domain F.eval J y s ξ →
      ExtendsCurve J y w.interval.carrier w.representative := by
    intro J y hy
    obtain ⟨K, z, hk, ez, ho⟩ :=
      hy.1.exists_maximal_extension F.isOpen_domain F.continuousOn_eval
    let B : OpenTimeInterval := ⟨⟨K, hk.1.1.2.nonempty, hk.1.1.1⟩, ho⟩
    have e := large B z ⟨(open_solution_iff F B z).mp hk.1,
      ez.1 hy.2.1, (ez.2 hy.2.1).trans hy.2.2⟩
    exact ⟨ez.1.trans e.1, fun t ht => (e.2 (ez.1 ht)).trans (ez.2 ht)⟩
  refine ⟨mx, ⟨hi, he⟩, ends.1, ends.2.1, ends.2.2, largest, ?_,
    fun _ => ⟨fun h => h.2, fun ht => ⟨hs, ht⟩⟩⟩
  intro J y hy hb
  have e := largest J y ⟨hy.1, hb⟩
  have sub := hy.2 _ _ mx.1 e
  exact ⟨Subset.antisymm sub e.1, fun t ht => e.2 (sub ht)⟩

theorem ode_eval {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E) (t : ℝ) :
    (t, (s, ξ)) ∈ F.solutionDomain →
    odeTimeMap F t s ξ = F.solutionCurve s ξ t := by
  intro ht
  exact dite_eq_left ht

theorem parameter_canonical {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P) :
    TwoSidedLocalUniqueness (DomainSlice F.domain p) (FieldSlice F.eval p) →
    ((s, ξ), p) ∈ F.domain →
    let I := lifespan F s ξ p
    let x := F.solutionCurve s ξ p
    let D := DomainSlice F.domain p
    let f := FieldSlice F.eval p
    MaximalThrough (F.atParameter p) s ξ ∧
    MaximalClassicalSolution D f I x ∧ BasedAt I x s ξ ∧
    lowerLifetime F s ξ p < (s : EReal) ∧ (s : EReal) < upperLifetime F s ξ p ∧
    I = {t : ℝ | lowerLifetime F s ξ p < (t : EReal) ∧ (t : EReal) < upperLifetime F s ξ p} ∧
    (∀ J y, ClassicalIVP D f J y s ξ → ExtendsCurve J y I x) ∧
    (∀ J y, MaximalClassicalSolution D f J y → BasedAt J y s ξ → SameCurve I x J y) ∧
    ∀ t, (t, ((s, ξ), p)) ∈ solutionDomain F ↔ t ∈ I := by
  intro hu hs
  exact ⟨maximalThrough (F.atParameter p) s ξ hu hs, canonical (F.atParameter p) s ξ hu hs⟩

theorem parameter_eval {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P) (t : ℝ)
    (h : (t, ((s, ξ), p)) ∈ solutionDomain F) :
    solutionValue F t s ξ p = F.solutionCurve s ξ p t ∧
    solutionMap F ⟨_, h⟩ = F.solutionCurve s ξ p t ∧
    restrictedTimeMap F t s p ⟨ξ, h⟩ = F.solutionCurve s ξ p t := by
  have e := ode_eval (F.atParameter p) s ξ t h
  exact ⟨e, e, e⟩

theorem autonomous_canonical {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E) (ξ : E) :
    TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval → ξ ∈ F.domain →
    let I := autonomousInterval F ξ
    let x := F.toODE.solutionCurve 0 ξ
    MaximalClassicalSolution F.toODE.domain F.toODE.eval I x ∧ BasedAt I x 0 ξ ∧
    ∀ t, (ξ ∈ autonomousSurvivors F t ↔ t ∈ I) ∧
      (ξ ∈ autonomousSurvivors F t → autonomousTimeMap F t ξ = x t) := by
  intro hu hs
  have c := canonical F.toODE 0 ξ hu hs
  exact ⟨c.1, c.2.1, fun t => ⟨⟨fun h => h.2, fun ht => ⟨hs, ht⟩⟩,
    ode_eval F.toODE 0 ξ t⟩⟩

theorem lipschitz_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) :
    LocalStateLipschitzOnTime univ F.domain F.eval ↔ locallyLipschitzInStateValue F := by
  constructor
  · intro h s ξ hs
    obtain ⟨_, A, hA, B, hB, D, hD, _, sub, L, hL, est⟩ := h ((s, ξ), ()) hs
    rw [nhdsWithin_univ] at hA
    obtain ⟨a, ha, sa⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨b, hb, sb⟩ := Metric.mem_nhds_iff.mp hB
    have hd := mem_of_mem_nhds hD
    refine ⟨a, b, L, ha, hb, hL, ?_, ?_⟩
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact sub (a := ((t, x), ())) ⟨⟨sa ht, sb hx⟩, hd⟩
    · exact fun t ht x hx y hy => est t (sa ht) x (sb hx) y (sb hy) () hd
  · intro h
    rintro ⟨⟨s, ξ⟩, p⟩ hs
    obtain ⟨a, b, L, ha, hb, hL, sub, est⟩ := h s ξ hs
    exact ⟨mem_univ _, ball s a, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ ha),
      ball ξ b, ball_mem_nhds _ hb, univ, Filter.univ_mem, subset_univ _,
      fun _ hq => sub hq.1, L, hL, fun t ht x hx y hy _ _ => est t ht x hx y hy⟩

theorem parameter_lipschitz_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) :
    LocalStateLipschitz F.domain F.eval ↔ parameterLocallyLipschitzInStateValue F := by
  constructor
  · intro h s ξ p hs
    obtain ⟨_, A, hA, B, hB, D, hD, _, sub, L, hL, est⟩ := h ((s, ξ), p) hs
    rw [nhdsWithin_univ] at hA
    obtain ⟨a, ha, sa⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨b, hb, sb⟩ := Metric.mem_nhds_iff.mp hB
    obtain ⟨c, hc, sc⟩ := Metric.mem_nhds_iff.mp hD
    exact ⟨a, b, c, L, ha, hb, hc, hL, (prod_mono (prod_mono sa sb) sc).trans sub,
      fun q hq t ht x hx y hy => est t (sa ht) x (sb hx) y (sb hy) q (sc hq)⟩
  · intro h
    rintro ⟨⟨s, ξ⟩, p⟩ hs
    obtain ⟨a, b, c, L, ha, hb, hc, hL, sub, est⟩ := h s ξ p hs
    exact ⟨mem_univ _, ball s a, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ ha),
      ball ξ b, ball_mem_nhds _ hb, ball p c, ball_mem_nhds _ hc, subset_univ _,
      sub, L, hL, fun t ht x hx y hy q hq => est q hq t ht x hx y hy⟩

end FourVolumes.EQ02.Canonical
