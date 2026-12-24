import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClTrap
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClImplicit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

namespace YeChenII

open Set Filter Topology
open scoped UniformConvergence
open private chordalTopology ratUniformInducing from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
open private iterate_cont iterate_add iterateDeriv iterateDeriv_add iterateDeriv_return
  exact_period_iterate iterate_mul_fixed phase_basin sphere_dist_cont sphere_dist_self sphere_dist_nonneg
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private homeChart homeChart_equiv chart_open chart_inverse_continuous
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open ClTrapSpec (coord next)
open GermSpec (chart chosenChart)
open D12Complex (SphereCoordinate sphereCoordinate)
local notation "chartDomain" => ClParamdefsSpec.rationalChartDomain
local notation "chartRat" => ClParamdefsSpec.ratInCoefficientChart
local notation "projPoint" => RatdefsSpec.projectivePoint

private theorem jointRatEval {d : ℕ} :
    Continuous (fun u : Rat d × S => u.1.val u.2) := by
  let T := RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace
  have h : @Continuous (Rat d × S) S (instTopologicalSpaceProd (t₂ := T)) T
      (fun u : Rat d × S => u.1.val u.2) := by
    let : MetricSpace S := RatdefsSpec.chordalMetric
    let : TopologicalSpace S := T
    let e : (S →ᵤ[{univ}] S) ≃ᵤ (S →ᵤ S) :=
      UniformOnFun.uniformEquivUniformFun S {univ} (mem_singleton _)
    have hcont (f : Rat d) : @Continuous S S T T f.val := by
      exact (congrArg (fun U => @Continuous S S U U f.val) chordalTopology).mpr
        (iterate_cont f 1)
    apply continuous_iff_continuousAt.mpr
    rintro ⟨f, z⟩
    have hc : ContinuousAt (UniformOnFun.toFun {univ} (e.symm (UniformFun.ofFun f.val))) z :=
      (hcont f).continuousAt
    have hm : Continuous (fun u : Rat d × S => (e.symm (UniformFun.ofFun u.1.val), u.2)) :=
      ((e.symm.continuous.comp (ratUniformInducing d).continuous).comp continuous_fst).prodMk
        continuous_snd
    have heval := UniformOnFun.continuousAt_eval₂ ⟨univ, mem_singleton _, univ_mem⟩ hc
    exact heval.comp (f := fun u : Rat d × S => (e.symm (UniformFun.ofFun u.1.val), u.2))
      (x := (f, z)) hm.continuousAt
  have hT : T = (OnePoint.instTopologicalSpace : TopologicalSpace S) := chordalTopology
  exact (congrArg (fun U => @Continuous (Rat d × S) S (instTopologicalSpaceProd (t₂ := U)) U
    (fun u : Rat d × S => u.1.val u.2)) hT).mp h

private theorem jointRatIterate {d : ℕ} (n : ℕ) :
    Continuous (fun u : Rat d × S => ratIterate u.1 n u.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    change Continuous (fun u : Rat d × S => u.1.val^[n + 1] u.2)
    simp only [Function.iterate_succ', Function.comp_apply]
    exact jointRatEval.comp (continuous_fst.prodMk ih)

theorem finite_strict_entries : ClTrapSpec.finite_strict_entries_type := by
  intro d f₀ ι _ y n D hy hD hbase
  have h : ∀ᶠ f in 𝓝 f₀, ∀ j, ratIterate f (n j) (y j f) ∈ D j := by
    apply eventually_all.2
    intro j
    exact ((jointRatIterate (n j)).continuousAt.comp
      (continuousAt_id.prodMk (hy j))) ( (hD j).mem_nhds (hbase j))
  obtain ⟨U, hU, hopen, h₀⟩ := mem_nhds_iff.mp h
  exact ⟨U, hopen, h₀, fun _ hf => hU hf⟩

private abbrev Par (d : ℕ) := ParameterSpace (2 * d + 1)
private abbrev sc (c : SphereCoordinate) := chart (M := .sphere) c

private theorem chart_target (c : SphereCoordinate) : (sc c).target = univ := by
  cases c <;> rfl

private def inputPair (c : SphereCoordinate) (z : ℂ) : ℂ × ℂ :=
  match c with
  | .finite => (z, 1)
  | .reciprocal => (1, z)

private theorem inputPair_ne (c : SphereCoordinate) (z : ℂ) : inputPair c z ≠ 0 := by
  cases c <;> simp [inputPair, Prod.ext_iff]

private theorem inputPair_point (c : SphereCoordinate) (z : ℂ) :
    projPoint (inputPair c z).1 (inputPair c z).2 = (sc c).symm z := by
  cases c with
  | finite =>
    change (if (1 : ℂ) = 0 then DiskSpec.sphereInfty else DiskSpec.sphereFinite (z / 1)) = _
    simp
    rfl
  | reciprocal =>
    change (if z = 0 then DiskSpec.sphereInfty else DiskSpec.sphereFinite (1 / z)) = _
    change _ = D12Complex.infinityParametrization z
    simp [D12Complex.infinityParametrization, one_div, DiskSpec.sphereInfty, DiskSpec.sphereFinite]

private theorem outputPair (c : SphereCoordinate) {X Y : ℂ} (h : (X,Y) ≠ 0) :
    let den := match c with | .finite => Y | .reciprocal => X
    let num := match c with | .finite => X | .reciprocal => Y
    (projPoint X Y ∈ (sc c).source ↔ den ≠ 0) ∧
    (den ≠ 0 → sc c (projPoint X Y) = num / den) := by
  cases c with
  | finite =>
    change (projPoint X Y ∈ D12Complex.finiteChart.source ↔ Y ≠ 0) ∧ _
    by_cases hY : Y = 0
    · simp [RatdefsSpec.projectivePoint, chart, sphereCoordinate, D12Complex.finiteChart, hY,
        DiskSpec.sphereInfty]
    · simp [RatdefsSpec.projectivePoint, chart, sphereCoordinate, D12Complex.finiteChart, hY,
        DiskSpec.sphereFinite, D12Complex.finiteCoordinate, D12Complex.sphereFinite, D12Complex.sphereInfty]
  | reciprocal =>
    change (projPoint X Y ∈ D12Complex.infinityChart.source ↔ X ≠ 0) ∧ _
    by_cases hY : Y = 0
    · have hX : X ≠ 0 := fun hx => h (by simp [hx, hY])
      simp [RatdefsSpec.projectivePoint, chart, sphereCoordinate, D12Complex.infinityChart, hY, hX,
        DiskSpec.sphereInfty, D12Complex.sphereInfty, D12Complex.sphereFinite,
        D12Complex.infinityCoordinate]
    · simp [RatdefsSpec.projectivePoint, chart, sphereCoordinate, D12Complex.infinityChart, hY,
        DiskSpec.sphereFinite, D12Complex.sphereFinite, D12Complex.infinityCoordinate, inv_div]

private def coefficientPair {d : ℕ} (i : CoefficientIndex d) (t : Par d) :
    RatdefsSpec.HomogeneousPair d :=
  (pairCoefficients d).symm (normalizedCoefficients i t)

private def iteratedPair {d : ℕ} (i : CoefficientIndex d) (c : SphereCoordinate) :
    ℕ → Par d × ℂ → ℂ × ℂ
  | 0, u => inputPair c u.2
  | n+1, u =>
    let M := coefficientPair i u.1
    let v := iteratedPair i c n u
    (RatdefsSpec.evalBinaryForm M.1 v.1 v.2, RatdefsSpec.evalBinaryForm M.2 v.1 v.2)

private theorem iteratedPair_represents {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    (c : SphereCoordinate) (t : chartDomain i) (z : ℂ) (n : ℕ) :
    let v := iteratedPair i c n (t.val, z)
    v ≠ 0 ∧ projPoint v.1 v.2 =
      ratIterate (chartRat hd i t) n ((sc c).symm z) := by
  induction n with
  | zero => exact ⟨inputPair_ne c z, inputPair_point c z⟩
  | succ n ih =>
    let v := iteratedPair i c n (t.val, z)
    let M : RatdefsSpec.AdmissiblePair d := ⟨coefficientPair i t.val, t.property⟩
    change v ≠ 0 ∧ projPoint v.1 v.2 = _ at ih
    constructor
    · have H := M.property v.1 v.2 ih.1
      intro h
      rcases H with H | H
      · exact H (congrArg Prod.fst h)
      · exact H (congrArg Prod.snd h)
    · change projPoint _ _ = (chartRat hd i t).val^[n + 1] _
      rw [Function.iterate_succ_apply']
      change _ = (chartRat hd i t).val (ratIterate (chartRat hd i t) n ((sc c).symm z))
      rw [← ih.2]
      exact (evalHomogeneousPair_projectivePoint M _ _ ih.1).symm


private theorem normalized_analytic {d : ℕ} (i k : CoefficientIndex d) (t : Par d) :
    AnalyticAt ℂ (fun s => normalizedCoefficients i s k) t := by
  induction k using Fin.succAboveCases i with
  | x => simpa [normalizedCoefficients, ClParamdefsSpec.normalizedCoefficients] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : Par d => (1 : ℂ)) t)
  | p k =>
    simpa [normalizedCoefficients, ClParamdefsSpec.normalizedCoefficients] using
      ((PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : Fin (2*d+1) => ℂ) k).analyticAt t)

private theorem iteratedPair_analytic {d : ℕ} (i : CoefficientIndex d)
    (c : SphereCoordinate) (n : ℕ) (u : Par d × ℂ) :
    AnalyticAt ℂ (iteratedPair i c n) u := by
  induction n with
  | zero =>
    cases c
    · exact analyticAt_snd.prod analyticAt_const
    · exact analyticAt_const.prod analyticAt_snd
  | succ n ih =>
    let j : Fin (d + 1) ⊕ Fin (d + 1) ≃ CoefficientIndex d :=
      finSumFinEquiv.trans (finCongr (by omega))
    have hz : AnalyticAt ℂ (fun u => (iteratedPair i c n u).1) u :=
      analyticAt_fst.comp ih
    have hw : AnalyticAt ℂ (fun u => (iteratedPair i c n u).2) u :=
      analyticAt_snd.comp ih
    have hm (k : Fin (d + 1)) (l : CoefficientIndex d) :
        AnalyticAt ℂ (fun u => normalizedCoefficients i u.1 l *
          ((iteratedPair i c n u).1 ^ k.val * (iteratedPair i c n u).2 ^ (d-k.val))) u :=
      ((normalized_analytic i l u.1).comp analyticAt_fst).mul
        ((hz.pow _).mul (hw.pow _))
    exact (Finset.analyticAt_fun_sum _ (fun k _ => hm k (j (.inl k)))).prod
      (Finset.analyticAt_fun_sum _ (fun k _ => hm k (j (.inr k))))

private def quotientDen {E : Type*} (c : SphereCoordinate) (v : E → ℂ × ℂ) : E → ℂ :=
  match c with
  | .finite => fun u => (v u).2
  | .reciprocal => fun u => (v u).1

private def quotientNum {E : Type*} (c : SphereCoordinate) (v : E → ℂ × ℂ) : E → ℂ :=
  match c with
  | .finite => fun u => (v u).1
  | .reciprocal => fun u => (v u).2

private def coordinateIterate {d : ℕ} (i : CoefficientIndex d) (c e : SphereCoordinate)
    (n : ℕ) (u : Par d × ℂ) : ℂ :=
  quotientNum e (iteratedPair i c n) u / quotientDen e (iteratedPair i c n) u

private theorem coordinateIterate_analytic {d : ℕ} (i : CoefficientIndex d)
    (c e : SphereCoordinate) (n : ℕ) (u : Par d × ℂ)
    (hu : quotientDen e (iteratedPair i c n) u ≠ 0) :
    AnalyticAt ℂ (coordinateIterate i c e n) u := by
  have h := iteratedPair_analytic i c n u
  cases e
  · exact (analyticAt_fst.comp h).div (analyticAt_snd.comp h) hu
  · exact (analyticAt_snd.comp h).div (analyticAt_fst.comp h) hu

private theorem coordinateIterate_correct {d : ℕ} (hd : 1 ≤ d)
    (i : CoefficientIndex d) (c e : SphereCoordinate) (n : ℕ)
    (t : chartDomain i) (z : ℂ) :
    let y := ratIterate (chartRat hd i t) n ((sc c).symm z)
    (y ∈ (sc e).source ↔ quotientDen e (iteratedPair i c n) (t.val,z) ≠ 0) ∧
    (y ∈ (sc e).source → sc e y = coordinateIterate i c e n (t.val,z)) := by
  obtain ⟨hv, he⟩ := iteratedPair_represents hd i c t z n
  have H := outputPair e hv
  rw [← he]
  cases e <;> exact ⟨H.1, fun hy => H.2 (H.1.mp hy)⟩


private theorem iterate_points_injective {d : ℕ} {f : Rat d} {a : S} {p : ℕ}
    (hp : HasExactPeriod f a p) : Function.Injective (fun j : Fin p => ratIterate f j.val a) := by
  have hlt (j k : Fin p) (hjk : j < k) :
      ratIterate f j.val a ≠ ratIterate f k.val a := by
    intro he
    have e := congrArg (ratIterate f (p - j.val)) he
    change ratIterate f (p-j.val) (ratIterate f j.val a) =
      ratIterate f (p-j.val) (ratIterate f k.val a) at e
    simp only [← Function.comp_apply (f := ratIterate f (p-j.val)), ← iterate_add] at e
    have h₁ : p-j.val+j.val = p := by have := j.isLt; omega
    have h₂ : p-j.val+k.val = (k.val-j.val)+p := by
      have := j.isLt
      have h : j.val < k.val := hjk
      omega
    rw [h₁, h₂, iterate_add, Function.comp_apply, hp.2.1] at e
    exact hp.2.2 (k.val-j.val) (Nat.sub_pos_of_lt hjk) (by have := k.isLt; omega) e.symm
  intro j k he
  rcases lt_trichotomy j k with h | h | h
  · exact (hlt j k h he).elim
  · exact h
  · exact (hlt k j h he.symm).elim

private theorem iterate_next {d : ℕ} {f : Rat d} {a : S} {p : ℕ}
    (hp : ratIterate f p a = a) (j : Fin p) :
    f.val (ratIterate f j.val a) = ratIterate f (next j).val a := by
  change f.val (f.val^[j.val] a) = f.val^[(j.val+1)%p] a
  rw [← Function.iterate_succ_apply' f.val j.val a]
  by_cases h : j.val+1 < p
  · rw [Nat.mod_eq_of_lt h]
  · have e : j.val+1 = p := by have := j.isLt; omega
    have e' : j.val.succ = p := e
    rw [e', e, Nat.mod_self]
    exact hp

private theorem iterateDeriv_prod {d : ℕ} (f : Rat d) (a : S) (p : ℕ) :
    ‖iterateDeriv f p a‖ = ∏ j ∈ Finset.range p, ‖iterateDeriv f 1 (ratIterate f j a)‖ := by
  induction p with
  | zero =>
    have h : (fun z => coord a ((coord a).symm z)) = id :=
      funext fun z => (coord a).right_inv (by rw [show (coord a).target = univ from
        chart_target (chosenChart .sphere a)]; trivial)
    change ‖deriv (fun z => coord a ((coord a).symm z)) (coord a a)‖ = _
    simp [h]
  | succ n ih =>
    rw [show n+1 = 1+n by omega, iterateDeriv_add, norm_mul, ih, Nat.add_comm 1 n,
      Finset.prod_range_succ, mul_comm]

private theorem radius_weights {p : ℕ} (A : Fin p → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hprod : ∏ j, A j < 1) :
    ∃ (L w : Fin p → ℝ), (∀ j, A j < L j ∧ 0 < w j ∧ L j * w j < w (next j)) := by
  have hcont : Continuous (fun e : ℝ => ∏ j, (A j + e)) :=
    continuous_finsetProd _ fun _ _ => continuous_const.add continuous_id
  have he : ∀ᶠ e : ℝ in 𝓝 0, ∏ j, (A j+e) < 1 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hprod)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp he
  let e := δ/2
  have hepos : 0 < e := by dsimp [e]; positivity
  have heprod : ∏ j, (A j+e) < 1 := hδsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hepos]
    dsimp [e]
    linarith)
  let B : ℕ → ℝ := fun n => if hn : n < p then A ⟨n, hn⟩ + e else 1
  have Bpos (n) : 0 < B n := by
    unfold B
    split
    · linarith [hA ⟨n, ‹n < p›⟩]
    · exact zero_lt_one
  let w (j : Fin p) := ∏ k ∈ Finset.range j.val, B k
  have wpos (j : Fin p) : 0 < w j := Finset.prod_pos (fun k _ => Bpos k)
  have hBprod : ∏ k ∈ Finset.range p, B k < 1 := by
    rw [← Fin.prod_univ_eq_prod_range]
    simpa [B] using heprod
  refine ⟨fun j => A j+e/2, w, fun j => ⟨by linarith, wpos j, ?_⟩⟩
  have hm : (A j+e/2) * w j < w j * B j.val := by
    rw [mul_comm (w j)]
    apply mul_lt_mul_of_pos_right _ (wpos j)
    simp [B, j.isLt]
    linarith
  refine hm.trans_le ?_
  change w j * B j.val ≤ ∏ k ∈ Finset.range ((j.val+1)%p), B k
  rw [show w j * B j.val = ∏ k ∈ Finset.range (j.val+1), B k from
    (Finset.prod_range_succ _ _).symm]
  by_cases hj : j.val+1 < p
  · rw [Nat.mod_eq_of_lt hj]
  · have e : j.val+1 = p := by have := j.isLt; omega
    rw [e, Nat.mod_self]
    simpa using hBprod.le


private def spaceDerivative {d : ℕ} (F : Par d × ℂ → ℂ) (u : Par d × ℂ) : ℂ :=
  fderiv ℂ F u (0, 1)

private theorem spaceDerivative_eq {d : ℕ} {F : Par d × ℂ → ℂ} {t : Par d} {z : ℂ}
    (hF : DifferentiableAt ℂ F (t, z)) :
    spaceDerivative F (t, z) = deriv (fun w => F (t, w)) z := by
  have hz : HasDerivAt (fun w : ℂ => (t, w)) ((0,1) : Par d × ℂ) z :=
    (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
  exact (hF.hasFDerivAt.comp_hasDerivAt z hz).deriv.symm

private theorem spaceDerivative_analytic {d : ℕ} {F : Par d × ℂ → ℂ} {u : Par d × ℂ}
    (hF : AnalyticAt ℂ F u) : AnalyticAt ℂ (spaceDerivative F) u :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : Par d × ℂ)).analyticAt _).comp hF.fderiv

private theorem denominatorNeighborhood {d : ℕ} (i : CoefficientIndex d)
    (c e : SphereCoordinate) (n : ℕ) {u : Par d × ℂ}
    (h : quotientDen e (iteratedPair i c n) u ≠ 0) :
    ∀ᶠ v in 𝓝 u, quotientDen e (iteratedPair i c n) v ≠ 0 := by
  have ha := (iteratedPair_analytic i c n u).continuousAt
  cases e
  · exact (continuous_snd.continuousAt.comp ha).eventually_ne h
  · exact (continuous_fst.continuousAt.comp ha).eventually_ne h

private theorem coordinateIterate_deriv {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    (c e : SphereCoordinate) (n : ℕ) (t : chartDomain i) (z : ℂ)
    (hz : quotientDen e (iteratedPair i c n) (t.val, z) ≠ 0) :
    HasDerivAt (fun w => sc e (ratIterate (chartRat hd i t) n ((sc c).symm w)))
      (spaceDerivative (coordinateIterate i c e n) (t.val,z)) z := by
  have hF := (coordinateIterate_analytic i c e n (t.val,z) hz).differentiableAt
  have hw : ContinuousAt (fun w : ℂ => (t.val, w)) z :=
    continuousAt_const.prodMk continuousAt_id
  have hpair : DifferentiableAt ℂ (fun w : ℂ => (t.val, w)) z :=
    (differentiableAt_const (c := t.val)).prodMk differentiableAt_id
  have hh := hF.comp z hpair
  rw [spaceDerivative_eq hF]
  apply hh.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [hw (denominatorNeighborhood i c e n hz)] with w hw
  obtain ⟨he, hv⟩ := coordinateIterate_correct hd i c e n t w
  exact hv (he.mpr hw)

private theorem local_coordinate_bounds {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    (c e : SphereCoordinate) (n : ℕ) (t₀ : chartDomain i) (z₀ : ℂ) {L : ℝ}
    (hsrc : ratIterate (chartRat hd i t₀) n ((sc c).symm z₀) ∈ (sc e).source)
    (hbound : ‖deriv (fun w => sc e
      (ratIterate (chartRat hd i t₀) n ((sc c).symm w))) z₀‖ < L) :
    ∃ (V : Set (Par d)) (R : ℝ), V ∈ 𝓝 t₀.val ∧ 0 < R ∧
      ∀ (t : chartDomain i), t.val ∈ V → ∀ z ∈ Metric.closedBall z₀ R,
        ratIterate (chartRat hd i t) n ((sc c).symm z) ∈ (sc e).source ∧
        ∃ k : ℂ, HasDerivAt (fun w => sc e
          (ratIterate (chartRat hd i t) n ((sc c).symm w))) k z ∧ ‖k‖ < L := by
  let u := (t₀.val, z₀)
  let F := coordinateIterate i c e n
  let P := quotientDen e (iteratedPair i c n)
  have hP : P u ≠ 0 := (coordinateIterate_correct hd i c e n t₀ z₀).1.mp hsrc
  have hv : ‖spaceDerivative F u‖ < L := by
    rw [← (coordinateIterate_deriv hd i c e n t₀ z₀ hP).deriv]
    exact hbound
  have hq : ∀ᶠ v in 𝓝 u, ‖spaceDerivative F v‖ < L :=
    (spaceDerivative_analytic (coordinateIterate_analytic i c e n u hP)).continuousAt.norm
      |>.eventually_lt continuousAt_const hv
  have h := (denominatorNeighborhood i c e n hP).and hq
  change {v | P v ≠ 0 ∧ ‖spaceDerivative F v‖ < L} ∈ 𝓝 (t₀.val,z₀) at h
  rw [nhds_prod_eq] at h
  obtain ⟨⟨V,R⟩, ⟨hV,hR⟩, hsub⟩ :=
    ((𝓝 t₀.val).basis_sets.prod Metric.nhds_basis_closedBall).mem_iff.mp h
  refine ⟨V,R,hV,hR,fun t ht z hz => ?_⟩
  obtain ⟨hP', hq'⟩ := hsub (show (t.val,z) ∈ V ×ˢ Metric.closedBall z₀ R from ⟨ht,hz⟩)
  exact ⟨(coordinateIterate_correct hd i c e n t z).1.mpr hP',
    spaceDerivative F (t.val,z), coordinateIterate_deriv hd i c e n t z hP', hq'⟩


private theorem all_targets {a : S} {U : Set ℂ} : U ⊆ (coord a).target := by
  change U ⊆ (sc (chosenChart .sphere a)).target
  rw [chart_target]
  exact subset_univ _

private def closedDisk (a : S) (r : ℝ) : Set S :=
  (coord a).symm '' Metric.closedBall (coord a a) r

private theorem closedDisk_isCompact (a : S) (r : ℝ) : IsCompact (closedDisk a r) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (fun _ h => (chart_inverse_continuous _ (all_targets h)).continuousWithinAt)

private theorem closure_disk_subset (a : S) (r : ℝ) :
    closure (ClTrapSpec.disk a r) ⊆ closedDisk a r :=
  closure_minimal (image_mono Metric.ball_subset_closedBall)
    (closedDisk_isCompact a r).isClosed

private theorem disk_open (a : S) (r : ℝ) : IsOpen (ClTrapSpec.disk a r) := by
  let c := chosenChart .sphere a
  have he := homeChart_equiv c
  change IsOpen ((sc c).symm '' Metric.ball (coord a a) r)
  change (homeChart c).toPartialEquiv = sc c at he
  rw [← he]
  exact (homeChart c).isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (by rw [show (homeChart c).target = (coord a).target from congrArg PartialEquiv.target he]
        exact all_targets)

private theorem disk_center (a : S) {r : ℝ} (hr : 0 < r) : a ∈ ClTrapSpec.disk a r :=
  ⟨coord a a, Metric.mem_ball_self hr, (coord a).left_inv (Germs.chart_valid .sphere a)⟩

private theorem small_scale {ι : Type*} [Finite ι] (w R : ι → ℝ)
    (hR : ∀ j, 0 < R j) :
    ∃ s > (0 : ℝ), ∀ j, s * w j < R j := by
  have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, s*w j < R j :=
    eventually_all.2 fun j => (continuousAt_id.mul continuousAt_const).eventually_lt
      continuousAt_const (by simpa using hR j)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨δ/2, by linarith, hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ/2)]
    linarith)⟩

private theorem closedBall_lipschitz {F : ℂ → ℂ} {z : ℂ} {r : ℝ} {q : NNReal}
    (h : ∀ w ∈ Metric.closedBall z r, ∃ k, HasDerivAt F k w ∧ ‖k‖ < (q : ℝ)) :
    LipschitzOnWith q F (Metric.closedBall z r) :=
  (convex_closedBall z r).lipschitzOnWith_of_nnnorm_deriv_le
    (fun w hw => (h w hw).choose_spec.1.differentiableAt)
    (fun w hw => by
      obtain ⟨k,hk,hle⟩ := h w hw
      rw [hk.deriv]
      exact hle.le)

private theorem coordinate_trapping_disks {d : ℕ} (hd : 2 ≤ d)
    (i : CoefficientIndex d) (t₀ : chartDomain i) (a : S) (p : ℕ)
    (hp : HasExactPeriod (chartRat (by omega) i t₀) a p)
    (hatt : ‖returnMultiplier (chartRat (by omega) i t₀) a p‖ < 1)
    (W : Fin p → Set S) :
    let f₀ := chartRat (by omega : 1 ≤ d) i t₀
    let x := fun j : Fin p => ratIterate f₀ j.val a
    (∀ j, IsOpen (W j) ∧ x j ∈ W j) →
    ∃ (r : Fin p → ℝ) (V : Set (Par d)),
      V ∈ 𝓝 t₀.val ∧
      (∀ j, 0 < r j ∧ closedDisk (x j) (r j) ⊆ W j) ∧
      Pairwise (fun j k => Disjoint (closedDisk (x j) (r j)) (closedDisk (x k) (r k))) ∧
      ∀ (t : chartDomain i), t.val ∈ V → ∀ j,
        let f := chartRat (by omega : 1 ≤ d) i t
        MapsTo f.val (closedDisk (x j) (r j)) (ClTrapSpec.disk (x (next j)) (r (next j))) ∧
        ∃ q : NNReal, q < 1 ∧
          LipschitzOnWith q (fun z => coord (x j) (ratIterate f p ((coord (x j)).symm z)))
            (Metric.closedBall (coord (x j) (x j)) (r j) ) := by
  dsimp only
  intro hW
  let hd' : 1 ≤ d := by omega
  let f₀ := chartRat hd' i t₀
  let x := fun j : Fin p => ratIterate f₀ j.val a
  let c := fun j => chosenChart .sphere (x j)
  let z := fun j => coord (x j) (x j)
  have hc (j : Fin p) : x j ∈ (sc (c j)).source := Germs.chart_valid .sphere (x j)
  have hc' (j : Fin p) : (sc (c j)).symm (z j) = x j := (sc (c j)).left_inv (hc j)
  have hx : Function.Injective x := iterate_points_injective hp
  have hnext (j : Fin p) : f₀.val (x j) = x (next j) := iterate_next hp.2.1 j
  have hper (j : Fin p) : HasExactPeriod f₀ (x j) p := exact_period_iterate hp j.val
  have hret (j : Fin p) : returnMultiplier f₀ (x j) p = returnMultiplier f₀ a p := by
    let C := cycleOf f₀ a ⟨p,hp⟩
    exact (multiplier_cycle C ⟨j.val,rfl⟩ (hper j)).trans
      (multiplier_cycle C ⟨0,rfl⟩ hp).symm
  let A := fun j : Fin p => ‖iterateDeriv f₀ 1 (x j)‖
  have hAprod : ∏ j, A j < 1 := by
    change ∏ j : Fin p, (fun k : ℕ => ‖iterateDeriv f₀ 1 (ratIterate f₀ k a)‖) j.val < 1
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => ‖iterateDeriv f₀ 1 (ratIterate f₀ k a)‖) p,
      ← iterateDeriv_prod, iterateDeriv_return f₀ p a hp.2.1]
    exact hatt
  obtain ⟨L,w,hweights⟩ := radius_weights A (fun _ => norm_nonneg _) hAprod
  obtain ⟨q,hq,hqone⟩ := exists_between hatt
  have hqpos : 0 ≤ q := (norm_nonneg _).trans hq.le
  have hLpos (j : Fin p) : 0 ≤ L j := (norm_nonneg _).trans (hweights j).1.le
  obtain ⟨U,hU,hUsep⟩ := (finite_range x).t2_separation
  have hneighborhood (j : Fin p) :
      ∃ R > (0 : ℝ), closedDisk (x j) R ⊆ W j ∩ U (x j) := by
    have hin := ((hW j).1.inter (hU (x j)).2).mem_nhds ⟨(hW j).2, (hU (x j)).1⟩
    have hmem : (coord (x j)).symm ⁻¹' (W j ∩ U (x j)) ∈ 𝓝 (z j) := by
      have H := chart_inverse_continuous (c j) (all_targets (U := univ) trivial :
        z j ∈ (sc (c j)).target)
      exact H (by rwa [hc'] : W j ∩ U (x j) ∈ 𝓝 ((sc (c j)).symm (z j)))
    obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem
    exact ⟨R,hR,image_subset_iff.mpr hsub⟩
  choose R₀ hR₀ hsub using hneighborhood
  have hstep (j : Fin p) :
      ‖deriv (fun v => sc (c (next j)) (ratIterate f₀ 1 ((sc (c j)).symm v))) (z j)‖ < L j := by
    have h := (hweights j).1
    change ‖deriv (fun v => sc (chosenChart .sphere (ratIterate f₀ 1 (x j)))
      (ratIterate f₀ 1 ((sc (c j)).symm v))) (z j)‖ < L j at h
    rw [show ratIterate f₀ 1 (x j) = x (next j) from hnext j] at h
    exact h
  have hloc₁ (j : Fin p) := local_coordinate_bounds hd' i (c j) (c (next j)) 1 t₀ (z j)
    (by rw [hc', show ratIterate f₀ 1 (x j) = x (next j) from hnext j]; exact hc _) (hstep j)
  have hloc₂ (j : Fin p) := local_coordinate_bounds hd' i (c j) (c j) p t₀ (z j)
    (by rw [hc', (hper j).2.1]; exact hc j)
    (by change ‖returnMultiplier f₀ (x j) p‖ < q; rw [hret]; exact hq)
  choose V₁ R₁ hV₁ hR₁ H₁ using hloc₁
  choose V₂ R₂ hV₂ hR₂ H₂ using hloc₂
  obtain ⟨s,hs,hsR⟩ := small_scale w (fun j => min (R₀ j) (min (R₁ j) (R₂ j)))
    (fun j => lt_min (hR₀ j) (lt_min (hR₁ j) (hR₂ j)))
  let r := fun j => s*w j
  have hr (j) : 0 < r j := mul_pos hs (hweights j).2.1
  have hr0 (j) : r j ≤ R₀ j := (lt_min_iff.mp (hsR j)).1.le
  have hr12 (j) := lt_min_iff.mp (lt_min_iff.mp (hsR j)).2
  have hmargin (j) : 0 < r (next j) - L j*r j := by
    have h := mul_lt_mul_of_pos_left (hweights j).2.2 hs
    dsimp [r]
    linarith only [show L j * (s * w j) < s * w (next j) by
      simpa only [mul_left_comm (L j) s] using h]
  let F (j : Fin p) := coordinateIterate i (c j) (c (next j)) 1
  have hcenter (j) :
      ∀ᶠ t in 𝓝 t₀.val, dist (F j (t,z j)) (z (next j)) < r (next j) - L j*r j := by
    have hy : ratIterate f₀ 1 ((sc (c j)).symm (z j)) ∈ (sc (c (next j))).source := by
      rw [hc', show ratIterate f₀ 1 (x j) = x (next j) from hnext j]
      exact hc _
    obtain ⟨hyiff, hcoord⟩ := coordinateIterate_correct hd' i (c j) (c (next j)) 1 t₀ (z j)
    have hbase : F j (t₀.val,z j) = z (next j) := by
      change coordinateIterate i (c j) (c (next j)) 1 (t₀.val,z j) = _
      rw [← hcoord hy, hc', show ratIterate f₀ 1 (x j) = x (next j) from hnext j]
      rfl
    have hF := (coordinateIterate_analytic i (c j) (c (next j)) 1 _ (hyiff.mp hy)).continuousAt
    have hFt : ContinuousAt (fun t : Par d => F j (t,z j)) t₀.val :=
      hF.comp (f := fun t : Par d => (t,z j)) (continuousAt_id.prodMk continuousAt_const)
    have hmem : Metric.ball (z (next j)) (r (next j) - L j*r j) ∈ 𝓝 (F j (t₀.val,z j)) := by
      rw [hbase]
      exact Metric.ball_mem_nhds _ (hmargin j)
    exact hFt hmem
  let V := {t : Par d | ∀ j : Fin p, t ∈ V₁ j ∧ t ∈ V₂ j ∧
    dist (F j (t,z j)) (z (next j)) < r (next j) - L j*r j}
  have hV : V ∈ 𝓝 t₀.val := eventually_all.2 fun j => Filter.Eventually.and (hV₁ j) (Filter.Eventually.and (hV₂ j) (hcenter j))
  have hW' (j) : closedDisk (x j) (r j) ⊆ W j ∩ U (x j) :=
    (image_mono (Metric.closedBall_subset_closedBall (hr0 j))).trans (hsub j)
  refine ⟨r,V,hV,fun j => ⟨hr j,(hW' j).trans inter_subset_left⟩,?_,?_⟩
  · intro j k hjk
    exact (hUsep (mem_range_self j) (mem_range_self k) (fun h => hjk (hx h))).mono
      ((hW' j).trans inter_subset_right) ((hW' k).trans inter_subset_right)
  intro t ht j
  let f := chartRat hd' i t
  let G := fun v => sc (c (next j)) (ratIterate f 1 ((sc (c j)).symm v))
  have hG (v) (hv : v ∈ Metric.closedBall (z j) (r j)) :=
    H₁ j t (ht j).1 v (Metric.closedBall_subset_closedBall (hr12 j).1.le hv)
  have hLip : LipschitzOnWith (⟨L j, hLpos j⟩ : NNReal) G (Metric.closedBall (z j) (r j)) :=
    closedBall_lipschitz (fun v hv => (hG v hv).2)
  have hzj : z j ∈ Metric.closedBall (z j) (r j) := Metric.mem_closedBall_self (hr j).le
  have hdist : dist (G (z j)) (z (next j)) < r (next j) - L j*r j := by
    change dist (sc (c (next j)) (ratIterate f 1 ((sc (c j)).symm (z j)))) _ < _
    rw [(coordinateIterate_correct hd' i (c j) (c (next j)) 1 t (z j)).2 (hG _ hzj).1]
    exact (ht j).2.2
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨G v, ?_, (sc (c (next j))).left_inv (hG v hv).1⟩
    rw [Metric.mem_ball]
    have hle := hLip.dist_le_mul v hv (z j) hzj
    change dist (G v) (G (z j)) ≤ L j * dist v (z j) at hle
    have hv' := Metric.mem_closedBall.mp hv
    have hc' := mul_le_mul_of_nonneg_left hv' (hLpos j)
    change dist (G v) (z (next j)) < r (next j)
    linarith only [dist_triangle (G v) (G (z j)) (z (next j)), hle, hc', hdist]
  · exact ⟨⟨q,hqpos⟩, hqone, closedBall_lipschitz fun v hv =>
      (H₂ j t (ht j).2.1 v (Metric.closedBall_subset_closedBall (hr12 j).2.le hv)).2⟩


private def advance {p : ℕ} (j : Fin p) (n : ℕ) : Fin p :=
  ⟨(j.val + n) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

private theorem advance_zero {p : ℕ} (j : Fin p) : advance j 0 = j := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

private theorem advance_succ {p : ℕ} (j : Fin p) (n : ℕ) :
    advance j (n+1) = next (advance j n) := by
  apply Fin.ext
  change ((j.val+n)+1)%p = ((j.val+n)%p+1)%p
  rw [Nat.add_mod (j.val+n) 1 p, Nat.add_mod ((j.val+n)%p) 1 p, Nat.mod_mod]

private theorem advance_period {p : ℕ} (j : Fin p) : advance j p = j := by
  apply Fin.ext
  change (j.val+p)%p = j.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem trapping_iterate {d p : ℕ} {f : Rat d} {x : Fin p → S} {r : Fin p → ℝ}
    (H : ∀ j, MapsTo f.val (closedDisk (x j) (r j)) (ClTrapSpec.disk (x (next j)) (r (next j))))
    (j : Fin p) (n : ℕ) :
    MapsTo (ratIterate f n) (ClTrapSpec.disk (x j) (r j))
      (ClTrapSpec.disk (x (advance j n)) (r (advance j n))) := by
  induction n with
  | zero => rw [advance_zero]; exact fun _ h => h
  | succ n ih =>
    rw [advance_succ]
    intro y hy
    change f.val^[n+1] y ∈ _
    rw [Function.iterate_succ_apply']
    exact H _ (image_mono Metric.ball_subset_closedBall (ih hy))

private theorem standard_conformal (c : SphereCoordinate) {b : S} (hb : b ∈ (sc c).source) :
    GermSpec.ConformalChartAt (M := .sphere) (homeChart (M := .sphere) c) b := by
  have h := homeChart_equiv (M := .sphere) c
  change b ∈ (homeChart (M := .sphere) c).toPartialEquiv.source ∧
    D12Complex.HolomorphicGermAt
      (fun z => coord b ((homeChart (M := .sphere) c).toPartialEquiv.symm z))
      ((homeChart (M := .sphere) c).toPartialEquiv b) ∧
    D12Complex.HolomorphicGermAt
      (fun z => (homeChart (M := .sphere) c).toPartialEquiv ((coord b).symm z)) (coord b b)
  rw [h]
  exact ⟨hb, D12Complex.sphereCoordinate_transition c (chosenChart .sphere b) b hb
    (Germs.chart_valid .sphere b),
    D12Complex.sphereCoordinate_transition (chosenChart .sphere b) c b
      (Germs.chart_valid .sphere b) hb⟩

private theorem branch_of_return {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d)
    (t₀ : chartDomain i) (a : S) (p : ℕ) (r : ℝ) (hr : 0 < r)
    (hfix : ratIterate (chartRat (by omega) i t₀) p a = a)
    (hatt : ‖returnMultiplier (chartRat (by omega) i t₀) a p‖ < 1)
    (V₀ : Set (Par d)) (hV₀ : V₀ ∈ 𝓝 t₀.val) :
    ∃ (V : Set (Par d)) (g : Par d → ℂ) (μ : Par d → ℂ),
      IsOpen V ∧ t₀.val ∈ V ∧ V ⊆ V₀ ∧
      ∃ hV : V ⊆ chartDomain i,
      g t₀.val = coord a a ∧
      DifferentiableOn ℂ g V ∧ DifferentiableOn ℂ μ V ∧
      ∀ t (ht : t ∈ V),
        let b := (coord a).symm (g t)
        let f := chartRat (by omega : 1 ≤ d) i ⟨t,hV ht⟩
        b ∈ ClTrapSpec.disk a r ∧ ratIterate f p b = b ∧
        μ t = returnMultiplier f b p ∧ ‖μ t‖ < 1 := by
  let c := chosenChart .sphere a
  let z₀ := coord a a
  let F := coordinateIterate i c c p
  let Q := quotientDen c (iteratedPair i c p)
  let P : Par d × ℂ → ℂ := fun u => F u - u.2
  let f₀ := chartRat (by omega : 1 ≤ d) i t₀
  have htgt : a ∈ (sc c).source := Germs.chart_valid .sphere a
  have hi : (sc c).symm z₀ = a := (sc c).left_inv htgt
  have hy : ratIterate f₀ p ((sc c).symm z₀) ∈ (sc c).source := by
    rw [hi,hfix]
    exact htgt
  obtain ⟨hden,hvalue⟩ := coordinateIterate_correct (by omega : 1 ≤ d) i c c p t₀ z₀
  have hQ : Q (t₀.val,z₀) ≠ 0 := hden.mp hy
  have hF : AnalyticAt ℂ F (t₀.val,z₀) := coordinateIterate_analytic i c c p _ hQ
  have hPzero : P (t₀.val,z₀) = 0 := by
    change F (t₀.val,z₀) - z₀ = 0
    rw [show F (t₀.val,z₀) = _ from (hvalue hy).symm, hi, hfix]
    exact sub_self _
  have hDf : spaceDerivative F (t₀.val,z₀) = returnMultiplier f₀ a p :=
    (coordinateIterate_deriv (by omega : 1 ≤ d) i c c p t₀ z₀ hQ).deriv.symm
  have hPder : deriv (fun z => P (t₀.val,z)) z₀ ≠ 0 := by
    have hg : DifferentiableAt ℂ (fun z : ℂ => F (t₀.val,z)) z₀ :=
      hF.differentiableAt.comp z₀ ((differentiableAt_const (c := t₀.val)).prodMk differentiableAt_id)
    change deriv (fun z => F (t₀.val,z) - z) z₀ ≠ 0
    have hs : HasDerivAt (fun z => F (t₀.val,z) - z)
        (deriv (fun z => F (t₀.val,z)) z₀ - 1) z₀ := hg.hasDerivAt.sub (hasDerivAt_id z₀)
    rw [hs.deriv, ← spaceDerivative_eq hF.differentiableAt, hDf]
    exact sub_ne_zero.mpr (fun h => by rw [h, norm_one] at hatt; exact (lt_irrefl _ hatt))
  let U := {u : Par d × ℂ | Q u ≠ 0}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun u hu =>
    denominatorNeighborhood i c c p hu
  have hPa : DifferentiableOn ℂ P U := fun u hu =>
    ((coordinateIterate_analytic i c c p u hu).sub analyticAt_snd).differentiableAt.differentiableWithinAt
  obtain ⟨B,Z,g,hB,hZ,htB,hzZ,hBZ,hg0,hg,hgZ,hroot⟩ :=
    holomorphicSimpleZero hU hQ hPa hPzero hPder
  let μ : Par d → ℂ := fun t => spaceDerivative F (t, g t)
  have hgraph (t) (ht : t ∈ B) : AnalyticAt ℂ F (t,g t) :=
    coordinateIterate_analytic i c c p _ (hBZ ⟨ht,hgZ ht⟩)
  have hgdiff : DifferentiableOn ℂ μ B := by
    intro t ht
    have hm : DifferentiableAt ℂ (fun u : Par d => (u,g u)) t :=
      differentiableAt_id.prodMk (hg.differentiableAt (hB.mem_nhds ht))
    exact ((spaceDerivative_analytic (hgraph t ht)).differentiableAt.comp t hm).differentiableWithinAt
  have hdom : IsOpen (chartDomain i) := (rat_coefficient_charts hd).1 i
  have hatμ : ‖μ t₀.val‖ < 1 := by
    change ‖spaceDerivative F (t₀.val, g t₀.val)‖ < 1
    rwa [hg0, hDf]
  have hnear : {t | g t ∈ Metric.ball z₀ r ∧ ‖μ t‖ < 1} ∈ 𝓝 t₀.val := by
    apply Filter.Eventually.and
    · exact (hg.continuousOn.continuousAt (hB.mem_nhds htB))
        (by rw [hg0]; exact Metric.ball_mem_nhds _ hr)
    · exact (hgdiff.continuousOn.continuousAt (hB.mem_nhds htB)).norm.eventually_lt
        continuousAt_const hatμ
  obtain ⟨V,hsub,hVo,hV₁⟩ := mem_nhds_iff.mp
    (inter_mem hV₀ (inter_mem (hB.mem_nhds htB) (inter_mem (hdom.mem_nhds t₀.property) hnear)))
  have hV : V ⊆ chartDomain i := fun _ ht => (hsub ht).2.2.1
  refine ⟨V,g,μ,hVo,hV₁,fun _ ht => (hsub ht).1,hV,hg0,
    hg.mono (fun _ ht => (hsub ht).2.1),hgdiff.mono (fun _ ht => (hsub ht).2.1),?_⟩
  intro t ht
  let t' : chartDomain i := ⟨t,hV ht⟩
  let f := chartRat (by omega : 1 ≤ d) i t'
  let b := (sc c).symm (g t)
  have hbchart : b ∈ (sc c).source := (sc c).map_target (by rw [chart_target]; trivial)
  have hbval : sc c b = g t := (sc c).right_inv (by rw [chart_target]; trivial)
  have hQB : Q (t,g t) ≠ 0 := hBZ ⟨(hsub ht).2.1,hgZ (hsub ht).2.1⟩
  obtain ⟨hsource,hcoord⟩ := coordinateIterate_correct (by omega : 1 ≤ d) i c c p t' (g t)
  have hhsource := hsource.mpr hQB
  have hzero : P (t,g t) = 0 :=
    (hroot t (hsub ht).2.1 (g t) (hgZ (hsub ht).2.1)).mpr rfl
  have hval : F (t,g t) = g t := sub_eq_zero.mp hzero
  have hreturn : ratIterate f p b = b :=
    (sc c).injOn hhsource hbchart ((hcoord hhsource).trans (hval.trans hbval.symm))
  have hder := (coordinateIterate_deriv (by omega : 1 ≤ d) i c c p t' (g t) hQB).deriv
  have hmu : μ t = returnMultiplierIn (sc c) f b p := by
    unfold returnMultiplierIn
    rw [hbval]
    exact hder.symm
  have hchart := multiplier_chart f b p (homeChart c) hreturn (standard_conformal c hbchart)
  rw [homeChart_equiv] at hchart
  exact ⟨⟨g t,(hsub ht).2.2.2.1,rfl⟩,hreturn,hmu.trans hchart,(hsub ht).2.2.2.2⟩


private theorem disk_source {a : S} {r : ℝ} :
    ClTrapSpec.disk a r ⊆ (coord a).source := by
  rintro _ ⟨z,_,rfl⟩
  exact (coord a).map_target (all_targets (U := univ) trivial)

private theorem closedDisk_source {a : S} {r : ℝ} :
    closedDisk a r ⊆ (coord a).source := by
  rintro _ ⟨z,_,rfl⟩
  exact (coord a).map_target (all_targets (U := univ) trivial)

private theorem trapping_closed_iterate {d p : ℕ} {f : Rat d} {x : Fin p → S} {r : Fin p → ℝ}
    (H : ∀ j, MapsTo f.val (closedDisk (x j) (r j)) (ClTrapSpec.disk (x (next j)) (r (next j))))
    (j : Fin p) (n : ℕ) :
    MapsTo (ratIterate f n) (closedDisk (x j) (r j))
      (closedDisk (x (advance j n)) (r (advance j n))) := by
  induction n with
  | zero => rw [advance_zero]; exact fun _ h => h
  | succ n ih =>
    rw [advance_succ]
    intro y hy
    change f.val^[n+1] y ∈ _
    rw [Function.iterate_succ_apply']
    exact image_mono Metric.ball_subset_closedBall (H _ (ih hy))

private theorem trapping_convergence {d p : ℕ} {f : Rat d} {x : Fin p → S} {r : Fin p → ℝ}
    (H : ∀ j, MapsTo f.val (closedDisk (x j) (r j)) (ClTrapSpec.disk (x (next j)) (r (next j))))
    (j : Fin p) {q : NNReal} (hq : q < 1)
    (hLip : LipschitzOnWith q
      (fun z => coord (x j) (ratIterate f p ((coord (x j)).symm z)))
      (Metric.closedBall (coord (x j) (x j)) (r j)))
    {y b : S} (hy : y ∈ ClTrapSpec.disk (x j) (r j))
    (hb : b ∈ ClTrapSpec.disk (x j) (r j)) (hbfix : ratIterate f p b = b) :
    Tendsto (fun n : ℕ => ratIterate f (p*n) y) atTop (𝓝 b) := by
  let c := coord (x j)
  let D := Metric.closedBall (c (x j)) (r j)
  let G := fun z => c (ratIterate f p (c.symm z))
  have hs (u : S) (hu : u ∈ closedDisk (x j) (r j)) : c u ∈ D := by
    obtain ⟨z,hz,rfl⟩ := hu
    rw [c.right_inv (all_targets hz)]
    exact hz
  have hclose := trapping_closed_iterate H j p
  rw [advance_period] at hclose
  have hG : MapsTo G D D := fun z hz => hs _ (hclose ⟨z,hz,rfl⟩)
  have hy' : c y ∈ D := hs _ (image_mono Metric.ball_subset_closedBall hy)
  have hb' : c b ∈ D := hs _ (image_mono Metric.ball_subset_closedBall hb)
  have hsub : ContractingWith q (hG.restrict G D D) :=
    ⟨hq, fun u v => hLip u.property v.property⟩
  have hfix : Function.IsFixedPt (hG.restrict G D D) ⟨c b,hb'⟩ := by
    apply Subtype.ext
    change G (c b) = c b
    dsimp only [G]
    rw [c.left_inv (disk_source hb),hbfix]
  let : CompleteSpace D := (Metric.isClosed_closedBall : IsClosed D).completeSpace_coe
  let : Nonempty D := ⟨⟨c y,hy'⟩⟩
  have hlim := hsub.tendsto_iterate_fixedPoint ⟨c y,hy'⟩
  rw [← hsub.fixedPoint_unique hfix] at hlim
  have hcomp (z : D) : c.symm ((hG.restrict G D D) z).val =
      ratIterate f p (c.symm z.val) :=
    c.left_inv (closedDisk_source (hclose ⟨z.val,z.property,rfl⟩))
  have hn (n : ℕ) :
      c.symm (((hG.restrict G D D)^[n]) ⟨c y,hy'⟩).val = ratIterate f (p*n) y := by
    induction n with
    | zero =>
      rw [Function.iterate_zero, id_eq, Nat.mul_zero]
      exact c.left_inv (disk_source hy)
    | succ n ih =>
      rw [Function.iterate_succ_apply', hcomp, ih, Nat.mul_succ, Nat.add_comm (p*n),
        iterate_add, Function.comp_apply]
  have hcv : ContinuousAt c.symm (c b) :=
    chart_inverse_continuous (chosenChart .sphere (x j)) (all_targets hb')
  have hlim' := hcv.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hlim)
  change Tendsto (fun n : ℕ => c.symm (((hG.restrict G D D)^[n]) ⟨c y,hy'⟩).val)
    atTop (𝓝 (c.symm (c b))) at hlim'
  simpa only [hn, c.left_inv (disk_source hb)] using hlim'

private theorem return_tendsToCycle {d p : ℕ} {f : Rat d} {C : Cycle f} {y b : S}
    (hp : 0 < p) (hb : b ∈ C.val)
    (h : Tendsto (fun n : ℕ => ratIterate f (p*n) y) atTop (𝓝 b)) : TendsToCycle y C := by
  have hC : ∃ a, C.val = forwardOrbit f a := ⟨C.property.choose,C.property.choose_spec.choose_spec.2⟩
  apply (phase_basin (U := {y}) hC hp hb ?_) (mem_singleton y)
  intro j ε hε
  have h' := (sphere_dist_cont (ratIterate f j b)).continuousAt.tendsto.comp
    ((iterate_cont f j).continuousAt.tendsto.comp h)
  have hz := (Metric.tendsto_nhds.mp h') ε hε
  filter_upwards [hz] with n hn u hu
  rw [mem_singleton_iff] at hu
  subst u
  rw [Nat.add_comm, iterate_add, Function.comp_apply]
  change dist (sphericalDist (ratIterate f j (ratIterate f (p*n) y)) (ratIterate f j b))
    (sphericalDist (ratIterate f j b) (ratIterate f j b)) < ε at hn
  rw [sphere_dist_self, Real.dist_eq, sub_zero, abs_of_nonneg (sphere_dist_nonneg _ _)] at hn
  exact hn


private theorem range_iterates_of_fixed {d p : ℕ} {f : Rat d} {b : S}
    (hp : 0 < p) (hb : ratIterate f p b = b) :
    range (fun j : Fin p => ratIterate f j.val b) = forwardOrbit f b := by
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.val,rfl⟩
  · rintro ⟨n,rfl⟩
    refine ⟨⟨n%p,Nat.mod_lt _ hp⟩, ?_⟩
    change ratIterate f (n%p) b = ratIterate f n b
    calc
      ratIterate f (n%p) b =
          ratIterate f (n%p) (ratIterate f (p*(n/p)) b) := by
        rw [iterate_mul_fixed f b p hb]
      _ = ratIterate f n b := by
        rw [← Function.comp_apply (f := ratIterate f (n%p)), ← iterate_add, Nat.mod_add_div]

theorem attracting_cycle_trapping : ClTrapSpec.attracting_cycle_trapping_type := by
  intro d hd i t₀ C hC a p ha hp W hW
  classical
  dsimp only
  let hd' : 1 ≤ d := by omega
  let base := chartRat hd' i t₀
  let x := fun j : Fin p => ratIterate base j.val a
  let c := fun j => chosenChart .sphere (x j)
  have hpos : 0 < p := hp.1
  let j₀ : Fin p := ⟨0,hpos⟩
  have hatt : ‖returnMultiplier base a p‖ < 1 := by
    have he : returnMultiplier base a p = cycleMultiplier C := multiplier_cycle C ha hp
    rw [he]
    exact hC
  obtain ⟨r,V₀,hV₀,hr,hdisj,H⟩ := coordinate_trapping_disks hd i t₀ a p hp hatt W hW
  let D : Fin p → Set S := fun j => ClTrapSpec.disk (x j) (r j)
  obtain ⟨V,g,μ,hVo,ht₀,hVV,hV,hg₀,hg,hμ,hbranch⟩ :=
    branch_of_return hd i t₀ a p (r j₀) (hr j₀).1 hp.2.1 hatt V₀ hV₀
  let tCoe : V → chartDomain i := fun t => ⟨t.val,hV t.property⟩
  let f : V → Rat d := fun t => chartRat hd' i (tCoe t)
  let β : Par d → S := fun t => (coord a).symm (g t)
  let b : Par d → Fin p → S := fun t j =>
    if ht : t ∈ V then ratIterate (f ⟨t,ht⟩) j.val (β t) else x j
  have hb (t : V) (j : Fin p) : b t.val j = ratIterate (f t) j.val (β t.val) := by
    simp only [b,dite_eq_left t.property]
  have hβ (t : V) : β t.val ∈ D j₀ ∧ ratIterate (f t) p (β t.val) = β t.val ∧
      μ t.val = returnMultiplier (f t) (β t.val) p ∧ ‖μ t.val‖ < 1 :=
    hbranch t.val t.property
  have hstep (t : V) (j : Fin p) := (H (tCoe t) (hVV t.property) j).1
  have hmem (t : V) (j : Fin p) : b t.val j ∈ D j := by
    rw [hb]
    have e : advance j₀ j.val = j := by
      apply Fin.ext
      change (0+j.val)%p = j.val
      rw [zero_add, Nat.mod_eq_of_lt j.isLt]
    have hh := trapping_iterate (hstep t) j₀ j.val (hβ t).1
    rwa [e] at hh
  have hdisj' (j k : Fin p) (hjk : j ≠ k) : Disjoint (D j) (D k) :=
    (hdisj hjk).mono (image_mono Metric.ball_subset_closedBall) (image_mono Metric.ball_subset_closedBall)
  have hbperiod (t : V) : HasExactPeriod (f t) (β t.val) p := by
    refine ⟨hpos,(hβ t).2.1,?_⟩
    intro n hn hnp he
    let j : Fin p := ⟨n,hnp⟩
    have hj : j ≠ j₀ := by intro e; exact (Nat.ne_of_gt hn) (congrArg Fin.val e)
    have hh := hmem t j
    rw [hb, show j.val = n from rfl, he] at hh
    exact (Set.disjoint_left.mp (hdisj' j j₀ hj)) hh (hβ t).1
  let C' : (t : V) → Cycle (f t) := fun t => cycleOf (f t) (β t.val) ⟨p,hbperiod t⟩
  have hCrange (t : V) : (C' t).val = range (b t.val) := by
    rw [show b t.val = fun j => ratIterate (f t) j.val (β t.val) from funext (hb t)]
    exact (range_iterates_of_fixed hpos (hβ t).2.1).symm
  have hmult (t : V) : μ t.val = cycleMultiplier (C' t) :=
    (hβ t).2.2.1.trans (multiplier_cycle (C' t) ⟨0,rfl⟩ (hbperiod t))
  have hbbase : b t₀.val = x := by
    funext j
    rw [hb (⟨t₀.val,ht₀⟩ : V) j]
    have hβ₀ : β t₀.val = a := by
      change (coord a).symm (g t₀.val) = a
      rw [hg₀, (coord a).left_inv (Germs.chart_valid .sphere a)]
    rw [hβ₀]
  have hbhol (j : Fin p) : ParameterSphereHolomorphicOn V (fun t => b t j) := by
    change ClParamdefsSpec.ParameterSphereHolomorphicOn V (fun t => b t j)
    refine ⟨hVo,fun t ht => ⟨c j,V,hVo,ht,Subset.rfl,?_ ,?_⟩⟩
    · intro u hu
      exact disk_source (hmem ⟨u,hu⟩ j)
    · let F := coordinateIterate i (chosenChart .sphere a) (c j) j.val
      have hF (t : Par d) (ht : t ∈ V) : AnalyticAt ℂ F (t,g t) := by
        have hc := coordinateIterate_correct hd' i (chosenChart .sphere a) (c j)
          j.val (tCoe ⟨t,ht⟩) (g t)
        have hh := disk_source (hmem (⟨t,ht⟩ : V) j)
        rw [hb ⟨t,ht⟩ j] at hh
        exact coordinateIterate_analytic i _ _ _ _ (hc.1.mp hh)
      have hdiff : DifferentiableOn ℂ (fun t => F (t,g t)) V := by
        intro u hu
        have hpair : DifferentiableAt ℂ (fun u => (u,g u)) u :=
          differentiableAt_id.prodMk (hg.differentiableAt (hVo.mem_nhds hu))
        exact ((hF u hu).differentiableAt.comp u hpair).differentiableWithinAt
      apply hdiff.congr
      intro u hu
      have hc := coordinateIterate_correct hd' i (chosenChart .sphere a) (c j)
        j.val (tCoe ⟨u,hu⟩) (g u)
      have hh := disk_source (hmem (⟨u,hu⟩ : V) j)
      rw [hb ⟨u,hu⟩ j] at hh
      change sc (c j) (b (⟨u,hu⟩ : V).val j) = _
      rw [hb ⟨u,hu⟩ j]
      exact hc.2 hh
  refine ⟨r,V,hVo,ht₀,hV,b,μ,C',?_,?_,hbbase,hbhol,hμ,?_,?_⟩
  · intro j k hjk
    exact (hdisj hjk).mono (closure_disk_subset _ _) (closure_disk_subset _ _)
  · intro j
    exact ⟨(hr j).1,disk_open _ _,disk_center _ (hr j).1,
      (closure_disk_subset _ _).trans (hr j).2,all_targets⟩
  · intro t
    refine ⟨?_,hmult t,hCrange t,fun j => ⟨hmem t j,?_,?_,?_,?_⟩⟩
    · change ‖cycleMultiplier (C' t)‖ < 1
      rw [← hmult t]
      exact (hβ t).2.2.2
    · rw [hb]
      exact exact_period_iterate (hbperiod t) j.val
    · rw [hb,hb]
      exact iterate_next (hβ t).2.1 j
    · exact fun _ hy => hstep t j (closure_disk_subset _ _ hy)
    · exact (H (tCoe t) (hVV t.property) j).2
  · intro t y n j hy
    obtain ⟨q,hq,hLip⟩ := (H (tCoe t) (hVV t.property) j).2
    have hfix : ratIterate (f t) p (b t.val j) = b t.val j := by
      rw [hb]
      exact (exact_period_iterate (hbperiod t) j.val).2.1
    have hconv := trapping_convergence (hstep t) j hq hLip hy (hmem t j) hfix
    have hc : b t.val j ∈ (C' t).val := by rw [hCrange]; exact mem_range_self j
    have hbasin := return_tendsToCycle hpos hc hconv
    change Tendsto (fun k => sphericalDistToSet
      (ratIterate (f t) k (ratIterate (f t) n y)) (C' t).val) atTop (𝓝 0) at hbasin
    change Tendsto (fun k => sphericalDistToSet
      (ratIterate (f t) k y) (C' t).val) atTop (𝓝 0)
    apply (tendsto_add_atTop_iff_nat n).1
    simpa only [iterate_add, Function.comp_apply] using hbasin

end YeChenII
