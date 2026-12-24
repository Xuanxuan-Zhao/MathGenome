import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCompetingDerivative
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftDerivative
noncomputable section

open Filter Set Function MeasureTheory
open scoped ENNReal Function Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Limits Specs.YeChenExp.Scales Specs.YeChenExp.LEntries
open Specs.YeChenExp.LCompetition Specs.YeChenExp.L213 Specs.YeChenExp.LRecordChart
open Specs.YeChenExp.LCompetingDerivative Specs.YeChenExp.LLiftDerivative
open Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CReturnDef

open private crossSection_slice_point from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem source_disk_error {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    (hr : MRegime.MRegime c μ) (hE : _root_.«Specs».«YeChenExp».«LEntries».«FirstEntrySource» c Γ μ E)
    {x : ℕ → ℂ} (hx : ∀ n, x n ∈ E) : M131.UniformDiskError μ x := by
  obtain ⟨hμ, A, _, _, _, hnorm⟩ := hr.1.2.2.2.1
  have hunit : ∀ᵐ z ∂Base.planeArea, ‖μ z‖ ≤ 1 := hnorm.mono fun z hz => by
    change ‖μ z‖ = _ at hz
    rw [hz]
    classical
    rw [Set.indicator_apply]
    split <;> norm_num
  intro ε hε
  have h := hE.2.2.2.2.2.1.1.and
    (hE.2.2.2.2.2.1.2.eventually (Iio_mem_nhds hε))
  obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨d, hd, fun n t ht htd => ?_⟩
  obtain ⟨hb, he⟩ := hsub (show t ∈ Ioo 0 d from ⟨ht, htd⟩)
  have herror := (le_csSup hb ⟨x n, hx n, rfl⟩).trans_lt he
  let M := Base.planeArea.restrict (Base.disk (x n) t)
  have : MeasureTheory.IsFiniteMeasure M := ⟨by
    simp only [M, MeasureTheory.Measure.restrict_apply_univ]
    exact MeasureTheory.measure_ball_lt_top⟩
  have hInt : MeasureTheory.Integrable μ M :=
    MeasureTheory.Integrable.of_bound
      (hμ.aestronglyMeasurable.mono_measure MeasureTheory.Measure.restrict_le_self)
      1 (MeasureTheory.ae_restrict_of_ae hunit)
  have hDiff : MeasureTheory.Integrable (fun z => μ z - μ (x n)) M := hInt.sub (MeasureTheory.integrable_const (μ (x n)))
  have harea : 0 < Real.pi * t ^ 2 := by positivity
  change (∫ z in Base.disk (x n) t, ‖μ z - μ (x n)‖ ∂Base.planeArea) /
    (Real.pi * t ^ 2) < ε at herror
  change (∫⁻ z, ‖μ z - μ (x n)‖ₑ ∂M) < _
  rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hDiff]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos harea hε)).2
    (by simpa [mul_comm] using (div_lt_iff₀ harea).mp herror)

private theorem path_meets_cross_section {H : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    {P : ℝ → ℂ} {N : ℝ} (hN : 1 ≤ N) (hP : ContinuousOn P (Icc 1 N))
    (h₁ : P 1 ∉ annulusInnerDisk Φ (-1)) (hN' : P N ∈ annulusInnerDisk Φ (-1)) :
    ∃ v ∈ Icc 1 N, P v ∈ annulusCrossSection Φ (-1) := by
  classical
  by_contra! h
  let C := annulusCrossSection Φ (-1)
  have hpre := isPreconnected_Icc.image P hP
  have hsub : P '' Icc 1 N ⊆ Cᶜ := by
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  have hstart := hpre.subset_connectedComponentIn
    (mem_image_of_mem P (right_mem_Icc.mpr hN)) hsub
    (mem_image_of_mem P (left_mem_Icc.mpr hN))
  exact h₁ ⟨hsub (mem_image_of_mem P (left_mem_Icc.mpr hN)),
    (connectedComponentIn_eq hstart) ▸ hN'.2⟩

private theorem iterate_univalent {c : ℂ} {R : Set ℂ} {J : ℂ → ℂ} {m k : ℕ}
    (hm : m ≤ k) (hJ : Base.UnivalentOn R J)
    (hk : Base.UnivalentOn R ((Specs.YeChenExp.Exp.f c)^[k] ∘ J)) :
    Base.UnivalentOn R ((Specs.YeChenExp.Exp.f c)^[m] ∘ J) := by
  have hf : Differentiable ℂ (Specs.YeChenExp.Exp.f c) := by
    unfold Specs.YeChenExp.Exp.f
    fun_prop
  refine ⟨⟨hJ.1.1, fun x hx => ((hf.iterate m) _).comp x (hJ.1.2 x hx)⟩, ?_⟩
  intro x hx y hy heq
  apply hk.2 hx hy
  change (Specs.YeChenExp.Exp.f c)^[k] (J x) = (Specs.YeChenExp.Exp.f c)^[k] (J y)
  suffices (Specs.YeChenExp.Exp.f c)^[k - m + m] (J x) = (Specs.YeChenExp.Exp.f c)^[k - m + m] (J y) by
    rwa [show k - m + m = k by omega] at this
  simp only [iterate_add_apply]
  exact congrArg _ heq

private theorem rescaled_iterate_univalent {c : ℂ} {R : Set ℂ} {J : ℂ → ℂ} {m k : ℕ}
    {r : ℝ} (hr : r ≠ 0) (hm : m ≤ k) (hJ : Base.UnivalentOn R J)
    (hk : Base.UnivalentOn R ((Specs.YeChenExp.Exp.f c)^[k] ∘ J)) :
    Base.UnivalentOn R (fun v => (Specs.YeChenExp.Exp.f c)^[m] (J v) / (r : ℂ)) := by
  have h := iterate_univalent hm hJ hk
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  exact ⟨⟨h.1.1, fun x hx => (h.1.2 x hx).div_const _⟩, fun x hx y hy heq => h.2 hx hy ((div_left_inj' hr').mp heq)⟩

/-- One inner row suffices for a uniform estimate over any collection of marks,
provided the positive lower bound for the competing scales is fixed on that row. -/
private theorem row_derivative
    (bound : liftDerivative_bound_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {R Q : Set ℂ} {ρ d₀ M : ℝ} {Y : Type} {P : ℕ → Y → Prop}
    (regime : MRegime.MRegime c μ) (boundary : CPuzzleDef.PuzzleBoundary c Γ)
    (scale : _root_.«Specs».«YeChenExp».«Scales».«IsScale» U r) (source : _root_.«Specs».«YeChenExp».«LEntries».«FirstEntrySource» c Γ μ E) (hE : E.Nonempty)
    (domain : D12Complex.IsDomain R) (hone : (1 : ℂ) ∈ R)
    (hQ : IsCompact Q) (hQR : Q ⊆ R) (hρ : 0 < ρ)
    (hdisk : ∀ v ∈ Q, Base.disk v ρ ⊆ R) (hd₀ : 0 < d₀)
    (J : ℕ → Y → ℂ → ℂ) (m : ℕ → Y → ℕ) (v w : ℕ → Y → ℂ)
    (s : ℕ → Y → ℝ)
    (hdata : ∀ n y, P n y →
      J n y 1 ∈ E ∧ 1 ≤ m n y ∧ Base.UnivalentOn R (J n y) ∧
      (let B := fun z => (Specs.YeChenExp.Exp.f c)^[m n y] (J n y z) / (r n : ℂ)
       Base.UnivalentOn R B ∧ v n y ∈ Q ∧ d₀ ≤ s n y ∧
        w n y ∈ MSingularSet.closedSingularSet c U r ∧
        ‖B (v n y)‖ ≤ M ∧ ‖B (v n y) - w n y‖ ≤ 6 * s n y)) :
    ∀ᶠ n in freeFilter U, ∀ y, P n y →
      ‖deriv (fun z => (Specs.YeChenExp.Exp.f c)^[m n y] (J n y z) / (r n : ℂ))
        (v n y)‖ ≤ (24 / ρ + 1) * s n y := by
  classical
  let bad (n : ℕ) (y : Y) := P n y ∧
    (24 / ρ + 1) * s n y <
      ‖deriv (fun z => (Specs.YeChenExp.Exp.f c)^[m n y] (J n y z) / (r n : ℂ)) (v n y)‖
  by_contra h
  have hbad : ∀ᶠ n in freeFilter U, ∃ y, bad n y := by
    apply (Ultrafilter.eventually_not (f := U.1)).mpr at h
    filter_upwards [h] with n hn
    simpa only [bad, not_forall, not_imp, not_le, exists_prop] using hn
  obtain ⟨x₀, hx₀⟩ := hE
  let J' n := if hb : ∃ y, bad n y then J n (Classical.choose hb) else fun _ => x₀
  let m' n := if hb : ∃ y, bad n y then m n (Classical.choose hb) else 0
  let v' n := if hb : ∃ y, bad n y then v n (Classical.choose hb) else 0
  let s' n := if hb : ∃ y, bad n y then s n (Classical.choose hb) else d₀
  let B' := liftMap c r J' m'
  let C := MSingularSet.closedSingularSet c U r
  have hjE : ∀ n, J' n 1 ∈ E := by
    intro n
    dsimp [J']
    split
    · rename_i hb
      exact (hdata n _ (Classical.choose_spec hb).1).1
    · exact hx₀
  have hgood : ∀ᶠ n in freeFilter U, 1 ≤ m' n ∧ Base.UnivalentOn R (J' n) ∧
      Base.UnivalentOn R (B' n) ∧ v' n ∈ Q ∧ d₀ ≤ s' n ∧
      ‖B' n (v' n)‖ ≤ M ∧ Metric.infDist (B' n (v' n)) C ≤ 6 * s' n ∧
      (24 / ρ + 1) * s' n < ‖deriv (B' n) (v' n)‖ := by
    filter_upwards [hbad] with n hn
    have hh := Classical.choose_spec hn
    obtain ⟨_, hm, hj, hb, hv, hs, hw, hM, h6⟩ := hdata n _ hh.1
    have hBn : B' n = fun z => (Specs.YeChenExp.Exp.f c)^[m n (Classical.choose hn)]
        (J n (Classical.choose hn) z) / (r n : ℂ) := by
      funext z
      change (Specs.YeChenExp.Exp.f c)^[m' n] (J' n z) / (r n : ℂ) = _
      simp only [m', J', dite_eq_left hn]
    simp only [hBn, J', m', v', s', dite_eq_left hn]
    exact ⟨hm, hj, hb, hv, hs, hM,
      (Metric.infDist_le_dist_of_mem hw).trans (by rwa [dist_eq_norm]), hh.2⟩
  obtain ⟨C₀, hC₀⟩ := source.1.exists_norm_le
  have hset : LiftSetting c μ Γ U r R (fun _ => R) J' m' :=
    ⟨regime, boundary, scale, domain, hone, ⟨C₀, Eventually.of_forall fun n => hC₀ _ (hjE n)⟩,
      fun n => (source.2.2.2.2.1 _ (hjE n)).1, source_disk_error regime source hjE,
      fun _ _ h => Eventually.of_forall fun _ => h,
      hgood.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  have hmark : DerivativeMark U R B' v' ρ s' :=
    ⟨⟨Q, hQ, hQR, hgood.mono fun _ h => h.2.2.2.1⟩,
      hgood.mono fun _ h => hdisk _ h.2.2.2.1,
      ⟨M, hgood.mono fun _ h => h.2.2.2.2.2.1⟩,
      ⟨d₀, hd₀, hgood.mono fun _ h => h.2.2.2.2.1⟩⟩
  obtain ⟨a, b, ha, hb, hab, _⟩ := bound c μ Γ U r R (fun _ => R) J' m' v' ρ s' hset hρ hmark
  let : (freeFilter U).NeBot := show U.1.toFilter.NeBot by infer_instance
  have hble : b ≤ 6 := le_of_tendsto hb <| hgood.mono fun n h =>
    (div_le_iff₀ (hd₀.trans_le h.2.2.2.2.1)).mpr h.2.2.2.2.2.2.1
  have halower : 24 / ρ + 1 ≤ a := ge_of_tendsto ha <| hgood.mono fun n h =>
    le_of_lt ((lt_div_iff₀ (hd₀.trans_le h.2.2.2.2.1)).mpr h.2.2.2.2.2.2.2)
  have ha' : a ≤ 24 / ρ := (le_div_iff₀ hρ).mpr (by nlinarith)
  linarith


private theorem completed_chart_bound {c : ℂ} {r s α β : ℝ} {w ξ Z : ℂ} {T : ℕ}
    (hdir : ξ = w / (α : ℂ) ∨ ξ = -(w / (α : ℂ)))
    (hβ : β ∈ Icc (0 : ℝ) 1) (hZ : ‖Z‖ ≤ 4)
    (h : ∀ W : ℂ, ‖W‖ ≤ 4 →
      ‖recordChartIterate c r s w ξ T W - (W - Complex.I * (β : ℂ))‖ ≤ 1) :
    ‖recordChartIterate c r s w (w / (α : ℂ)) T Z‖ ≤ 6 := by
  have hM (W : ℂ) (hW : ‖W‖ ≤ 4) : ‖recordChartIterate c r s w ξ T W‖ ≤ 6 := by
    have hβ' : ‖Complex.I * (β : ℂ)‖ ≤ 1 := by simp [abs_of_nonneg hβ.1, hβ.2]
    have hcent := (norm_sub_le W (Complex.I * (β : ℂ))).trans (add_le_add hW hβ')
    have hparts := norm_add_le
      (recordChartIterate c r s w ξ T W - (W - Complex.I * (β : ℂ)))
      (W - Complex.I * (β : ℂ))
    rw [sub_add_cancel] at hparts
    linarith [h W hW]
  rcases hdir with he | he
  · exact he ▸ hM Z hZ
  · simpa [he, recordChartIterate, recordChartInv, recordChart] using
      hM (-Z) (by simpa using hZ)

private theorem completed_value {c : ℂ} {l T : ℕ} {p q : ℕ} {t : ℤ} {r s α : ℝ}
    {w Z z : ℂ} (ht : annulusTime p q t < T) (hlin : (s : ℂ) * (w / (α : ℂ)) ≠ 0)
    (h : (Specs.YeChenExp.Exp.f c)^[l] z =
      annulusIterateChart (Specs.YeChenExp.Exp.f c) (recordChart r s w (w / (α : ℂ))) p q t Z) :
    (Specs.YeChenExp.Exp.f c)^[l + T - annulusTime p q t] z / (r : ℂ) =
      w + (s : ℂ) * (w / (α : ℂ)) * recordChartIterate c r s w (w / (α : ℂ)) T Z := by
  let f := Specs.YeChenExp.Exp.f c
  let j := annulusTime p q t
  let chart := recordChart r s w (w / (α : ℂ))
  change (f^[l]) z = (f^[j]) (chart Z) at h
  have htime : l + T - j = (T - j) + l := by omega
  have hsum : (T - j) + j = T := by omega
  change (f^[l + T - j]) z / (r : ℂ) = _
  rw [htime, iterate_add_apply, h, ← iterate_add_apply, hsum]
  unfold recordChartIterate recordChartInv
  rw [mul_div_cancel₀ _ hlin]
  ring


set_option maxHeartbeats 1200000 in
theorem competitionCrossingDerivative_conditional
    (support : Specs.YeChenExp.L231.entrySupport_subset_closedSingularSet_type)
    (bound : liftDerivative_bound_type) : competitionCrossingDerivative_type := by
  classical
  intro c Γ E μ U r α ν A b₀ V regime boundary scale source radius distribution hA
    F δ W N R J hN hR domain hsegment g f S Φ D label T p q a b chart _hemb hslice hlift
  let Q := (fun v : ℝ => (v : ℂ)) '' Icc 1 N
  have hQ : IsCompact Q := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨ρ, hρ, hthick⟩ := hQ.exists_thickening_subset_open hR.1 hsegment
  have hdisk (v : ℂ) (hv : v ∈ Q) : Base.disk v ρ ⊆ R :=
    (Metric.ball_subset_thickening hv ρ).trans hthick
  let B (j : ℕ × ℕ) (x : ℂ) (m : ℕ) (v : ℂ) := (f^[m]) (J j x v) / (r j.2 : ℂ)
  let Good (j : ℕ × ℕ) (x : ℂ) (u : Fin (F j.1).M) (m : ℕ) (v : ℝ) :=
    J j x 1 ∈ E ∧ 1 ≤ m ∧ Base.UnivalentOn R (J j x) ∧ Base.UnivalentOn R (B j x m) ∧
    (v : ℂ) ∈ Q ∧ ‖B j x m (v : ℂ)‖ ≤ α + 6 ∧
    ‖B j x m (v : ℂ) - (F j.1).w u‖ ≤ 6 * (F j.1).s u
  have hsB := (support regime boundary source scale radius distribution).1
  have hderiv : ∀ᶠ j in g, ∀ (x : ℂ) (u : Fin (F j.1).M) (m : ℕ) (v : ℝ),
      Good j x u m v → ‖deriv (B j x m) (v : ℂ)‖ ≤ (24 / ρ + 1) * (F j.1).s u := by
    change ∀ᶠ j in (freeFilter V).curry (freeFilter U), _
    rw [Filter.eventually_curry_iff]
    refine Eventually.of_forall fun h => ?_
    let Y := ℂ × Fin (F h).M × ℕ × ℝ
    let u₀ : Fin (F h).M := ⟨0, (F h).positive⟩
    have hE : E.Nonempty := ⟨(F h).x u₀ 0, ((F h).row u₀).2.2.1.2.1 0⟩
    have hpos : 0 < competitionMinScale (F h) := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
        ⟨u₀, Finset.mem_univ _⟩ (F h).s
      change competitionMinScale (F h) = (F h).s i at hi
      rw [hi]
      exact ((F h).row i).2.2.2.2.2.1
    have hrow := row_derivative bound regime boundary scale source hE domain hR.2.1 hQ
      hsegment hρ hdisk hpos (Y := Y) (P := fun n y => Good (h,n) y.1 y.2.1 y.2.2.1 y.2.2.2)
      (fun n y => J (h,n) y.1) (fun _ y => y.2.2.1) (fun _ y => (y.2.2.2 : ℂ))
      (fun _ y => (F h).w y.2.1) (fun _ y => (F h).s y.2.1) (M := α + 6) (by
        intro n y hy
        obtain ⟨hs, hm, hj, hb, hv, hnorm, hdiff⟩ := hy
        exact ⟨hs, hm, hj, hb, hv, Finset.inf'_le _ (Finset.mem_univ y.2.1),
          hsB ((F h).row y.2.1).2.2.1.1, hnorm, hdiff⟩)
    exact hrow.mono fun n hn x u m v hv => hn (x,u,m,v) hv
  have hlarge : ∀ᶠ j in g, 4 ≤ A j.1 := by
    change ∀ᶠ _ in (freeFilter V).curry (freeFilter U), _
    exact Filter.eventually_curry_iff.mpr ((hA.eventually_ge_atTop 4).mono fun _ h =>
      Eventually.of_forall fun _ => h)
  have hrows : ∀ᶠ j in g, ∀ u,
      0 < (F j.1).p u j.2 ∧ (F j.1).p u j.2 < T j u ∧
      ∀ Z : ℂ, ‖Z‖ ≤ (A j.1 : ℝ) →
        ‖recordChartIterate c (r j.2) ((F j.1).s u) ((F j.1).w u) ((F j.1).ξ u)
          (T j u) Z - (Z - Complex.I * ((F j.1).β u : ℂ))‖ ≤ 1 / (A j.1 : ℝ) := by
    change ∀ᶠ _ in (freeFilter V).curry (freeFilter U), _
    apply Filter.eventually_curry_iff.mpr
    refine Eventually.of_forall fun h => ?_
    have hrows := eventually_all.mpr (fun u : Fin (F h).M =>
      ((F h).row u).2.2.2.2.2.2.2.2.2.2)
    filter_upwards [hrows] with n hn u
    have hu := hn u
    exact ⟨hu.1, hu.2.1, fun Z hZ => (hu.2.2.2.2.2.2.2 Z hZ).2.1⟩
  refine ⟨24 / ρ + 1, by positivity, fun ε hε => ?_⟩
  have hε' : 0 < min ε 1 := lt_min hε zero_lt_one
  filter_upwards [hlarge, hrows, hslice _ hε', hlift, hderiv] with j hlarge hrows hslice hlift hderiv
  intro x hx i hi l u hlu hmiss hhit
  obtain ⟨hJ1, hJ, hJlast⟩ := hlift x hx i hi
  have hJₗ := iterate_univalent (show l ≤ i.1 + T j i.2 by omega) hJ hJlast
  have hc : ContinuousOn (fun v : ℝ => (f^[l]) (J j x (v : ℂ))) (Icc 1 N) :=
    (show ContinuousOn ((f^[l]) ∘ J j x) R from fun z hz =>
      (hJₗ.1.2 z hz).continuousAt.continuousWithinAt).comp Complex.continuous_ofReal.continuousOn
      (fun v hv => hsegment ⟨v, hv, rfl⟩)
  obtain ⟨v, hv, hcross⟩ := path_meets_cross_section (Φ := Φ j u) hN.le hc (by
    simp only [Complex.ofReal_one, hJ1]
    exact hmiss) hhit
  obtain ⟨hp₀, hpT, htest⟩ := hrows u
  obtain ⟨hA₁, _, hwE, hα, hw, hs, hdir, hβ, hsmall, _⟩ := (F j.1).row u
  have htimes : 0 < p j u ∧ 0 < q j u ∧ returnTime (p j u) (q j u) = T j u := by
    dsimp [T] at hpT ⊢
    dsimp [p, q, competitionReturns, returnTime, Specs.YeChenExp.CReturnDef.returnTime]
    split <;> dsimp <;> omega
  have hlengths : 0 < a j u ∧ 0 < b j u ∧ a j u ≤ 2 ∧ b j u ≤ 2 := by
    have hβlo : 0 ≤ (F j.1).β u := hβ.1
    have hβhi : (F j.1).β u ≤ 1 := hβ.2
    dsimp [a, b, competitionLengths]
    split <;> dsimp <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨t, y, _, hy, hcrossEq⟩ := crossSection_slice_point
    htimes.1 htimes.2.1 hlengths.1 hlengths.2.1 hcross
  let Z := annulusSliceCoordinate f (chart j u) univ (W j u) (p j u) (q j u)
    (a j u) (b j u) t (-1) y
  have hzerr : ‖Z - ((-1 : ℂ) + (y : ℂ) * Complex.I)‖ < min ε 1 :=
    hslice u t y ⟨hy.1, hy.2.le⟩
  have hyle : y ≤ 2 := hy.2.le.trans (by
    unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
    split <;> first | exact hlengths.2.2.1 | exact hlengths.2.2.2)
  have hz : ‖Z‖ ≤ 4 := by
    have hcent := (norm_add_le (-1 : ℂ) ((y : ℂ) * Complex.I)).trans
      (show ‖(-1 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ ≤ 3 by
        simp [abs_of_nonneg hy.1]
        linarith)
    have hsum := norm_add_le (Z - ((-1 : ℂ) + (y : ℂ) * Complex.I))
      ((-1 : ℂ) + (y : ℂ) * Complex.I)
    rw [sub_add_cancel] at hsum
    linarith [hzerr.trans_le (min_le_right ε 1)]
  have hzre : |Z.re + 1| < ε := by
    have h := Complex.abs_re_le_norm (Z - ((-1 : ℂ) + (y : ℂ) * Complex.I))
    exact (by simpa [sub_eq_add_neg] using h : |Z.re + 1| ≤ _)
      |>.trans_lt (hzerr.trans_le (min_le_left ε 1))
  have htime : annulusTime (p j u) (q j u) t < T j u := by
    rw [← htimes.2.2]
    exact annulusTime_lt (by rw [htimes.2.2]; omega) _
  let m := l + T j u - annulusTime (p j u) (q j u) t
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm' : m ≤ i.1 + T j i.2 := by dsimp [m]; omega
  have hB := rescaled_iterate_univalent (scale.1 j.2).ne' hm' hJ hJlast
  have hunit : ‖(F j.1).w u / (α : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, hw, div_self hα.ne']
  have hlin : ((F j.1).s u : ℂ) * ((F j.1).w u / (α : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (by
      apply norm_ne_zero_iff.mp
      rw [hunit]; exact one_ne_zero)
  have hval := completed_value htime hlin hcrossEq
  have hAreal : (4 : ℝ) ≤ (A j.1 : ℝ) := by exact_mod_cast hlarge
  have hd₁ : 1 / (A j.1 : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hM := completed_chart_bound hdir hβ hz (fun Z' hZ' =>
    (htest Z' (hZ'.trans hAreal)).trans hd₁)
  have hdiff : ‖B j x m (v : ℂ) - (F j.1).w u‖ ≤ 6 * (F j.1).s u := by
    change ‖(f^[m]) (J j x (v : ℂ)) / (r j.2 : ℂ) - (F j.1).w u‖ ≤ _
    rw [hval, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, hunit, mul_one, mul_comm 6]
    exact mul_le_mul_of_nonneg_left hM hs.le
  have hsa : (F j.1).s u ≤ 1 := by
    have haux := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (A j.1 : ℝ) by linarith) hs.le
    linarith
  have hBnorm : ‖B j x m (v : ℂ)‖ ≤ α + 6 := by
    have hh := norm_add_le (B j x m (v : ℂ) - (F j.1).w u) ((F j.1).w u)
    rw [sub_add_cancel, hw] at hh
    linarith
  have hGood : Good j x u m v :=
    ⟨by rw [hJ1]; exact hx.1.1, hm, hJ, hB, ⟨v, hv, rfl⟩, hBnorm, hdiff⟩
  exact ⟨v, t, Z, hv, hz, hzre, hcross, hcrossEq, htime, hm, hm', hB, hval, hdiff,
    hderiv x u m v hGood⟩

end YeChenExp

theorem _root_.«YeChenExp».«competitionCrossingDerivative» : _root_.«Specs».«YeChenExp».«LCompetingDerivative».«competitionCrossingDerivative_type» :=
  @_root_.«YeChenExp».«competitionCrossingDerivative_conditional» (@_root_.«YeChenExp».«entrySupport_subset_closedSingularSet») (@_root_.«YeChenExp».«liftDerivative_bound»)
