import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Gaussian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpinChartRadius
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

noncomputable section
namespace IndexGeometry.GEO12.SupertraceDensity.ChartComparison
open Filter Set Spin Getzler
open scoped _root_.Manifold ContDiff Topology Matrix.Norms.Elementwise
set_option maxHeartbeats 800000
variable {r : ℕ}

/-- Compare squared radii along a ray. The shift avoids division by zero at its endpoint. -/
lemma ray_bound (h d : ℝ → ℝ) (c : ℝ) (hz : h 0 = 0)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt h (d t) t)
    (hb : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a : ℝ, a * d t - h t ≤ c * a^2) :
    h 1 ≤ c := by
  have lim : Tendsto (fun e : ℝ => h 1 / (1+e)) (𝓝[>] 0) (𝓝 (h 1)) := by
    simpa using! (tendsto_const_nhds (x := h 1) (f := 𝓝[>] (0:ℝ))).div
      (tendsto_const_nhds.add (nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)))
      (show (1:ℝ) + 0 ≠ 0 by norm_num)
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  let f := fun t => h t / (t+e) - t*c
  let df := fun t => (d t * (t+e) - h t * 1) / (t+e)^2 - 1*c
  have H (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (df t) t :=
    ((hd t ht).div ((hasDerivAt_id' t).add_const e) (add_pos_of_nonneg_of_pos ht.1 he).ne').sub
      ((hasDerivAt_id' t).mul_const c)
  have ha : AntitoneOn f (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := df) (convex_Icc _ _)
      (fun t ht => (H t ht).continuousAt.continuousWithinAt)
      (fun t ht => (H t (interior_subset ht)).hasDerivWithinAt)
    rw [interior_Icc]
    intro t ht
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (pow_pos (add_pos ht.1 he) 2)).mpr
    simpa [mul_comm] using hb t ht (t+e)
  have hh := ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [f,hz,sub_nonpos] using hh

variable {M : Manifold} {g : RiemannianMetric M} {p : M}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A local Gauss identity in the source vector space of the chart. -/
structure RadialChart (g : RiemannianMetric M) (p : M) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  e : OpenPartialHomeomorph V M
  mem : 0 ∈ e.source
  center : e 0 = p
  diff : e.MDifferentiable 𝓘(ℝ,V) M.model
  form : V →L[ℝ] V →L[ℝ] ℝ
  symm : ∀ x y, form x y = form y x
  gauss : ∀ᶠ x in 𝓝 0, ∀ v : V,
    let D := mfderiv 𝓘(ℝ,V) M.model e x
    g.g (e x) (D x) (D v) = form x v

namespace RadialChart
variable (C : RadialChart g p V) (D : RadialChart g p W)

def transition := D.e.symm ∘ C.e

lemma origin : transition C D 0 = 0 := by
  unfold transition
  rw [Function.comp_apply,C.center.trans D.center.symm,D.e.left_inv D.mem]

lemma target : C.e 0 ∈ D.e.target := by
  rw [C.center.trans D.center.symm]
  exact D.e.map_source D.mem

lemma tendsto : Tendsto (transition C D) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (transition C D) 0 :=
    (D.e.symm.continuousAt (target C D)).comp (C.e.continuousAt C.mem)
  simpa only [origin] using h.tendsto

def pull (x u v : V) :=
  let L := mfderiv 𝓘(ℝ,V) M.model C.e x
  g.g (C.e x) (L u) (L v)

lemma change :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ (transition C D) x ∧
      ∀ v, D.pull (transition C D x) (fderiv ℝ (transition C D) x v)
        (fderiv ℝ (transition C D) x v) = C.pull x v v := by
  have ht := (C.e.continuousAt C.mem).eventually (D.e.open_target.eventually_mem (target C D))
  filter_upwards [ht, C.e.open_source.eventually_mem C.mem] with x hx hs
  have hf := (D.diff.symm.mdifferentiableAt hx).comp x (C.diff.mdifferentiableAt hs)
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp hf, fun v => ?_⟩
  have he : D.e ∘ transition C D =ᶠ[𝓝 x] C.e :=
    ((C.e.continuousAt hs).eventually (D.e.open_target.eventually_mem hx)).mono
      fun _ h => D.e.right_inv h
  have hm := mfderiv_comp x (D.diff.mdifferentiableAt (D.e.map_target hx)) hf
  rw [mfderiv_eq_fderiv] at hm
  unfold pull
  dsimp only
  let P := D.e ∘ transition C D
  suffices g.g (P x) (mfderiv 𝓘(ℝ,V) M.model P x v)
      (mfderiv 𝓘(ℝ,V) M.model P x v) = C.pull x v v by
    unfold P transition at this
    rw [hm] at this
    exact this
  have hh : mfderiv 𝓘(ℝ,V) M.model P x =
      (tangentSpaceCast M.model (C.e x) (P x)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,V) M.model C.e x) := he.mfderiv_eq
  rw [hh]
  exact congrArg (fun z => g.g z
    (tangentSpaceCast M.model (C.e x) z (mfderiv 𝓘(ℝ,V) M.model C.e x v))
    (tangentSpaceCast M.model (C.e x) z (mfderiv 𝓘(ℝ,V) M.model C.e x v))) he.self_of_nhds

lemma young (x v : V) (a : ℝ) :
    a * (C.pull x x v + C.pull x v x) - C.pull x x x ≤ C.pull x v v * a^2 := by
  let L := mfderiv 𝓘(ℝ,V) M.model C.e x
  have h : 0 ≤ g.g (C.e x) (L x - a • L v) (L x - a • L v) := by
    by_cases hz : L x - a • L v = 0
    · simp [hz]
    exact (g.positive _ _ hz).le
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h
  unfold pull
  dsimp only [L] at *
  linarith

lemma speed (v : V) (t : ℝ) (ht : 0 < t)
    (h : C.pull (t • v) (t • v) v = C.form (t • v) v) :
    C.pull (t • v) v v = C.form v v := by
  apply mul_left_cancel₀ ht.ne'
  unfold pull at *
  let L : V →L[ℝ] Tangent M (C.e (t • v)) := mfderiv 𝓘(ℝ,V) M.model C.e (t • v)
  change g.g _ (L (t • v)) (L v) = _ at h
  simpa only [map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul] using! h

/-- For the image u of the ray t ↦ t • x under the transition, put h = form u u.
The Gauss identities identify its derivative with twice the metric pairing
of the radial vector and the velocity, and the squared speed with form x x.
Positivity on the radial vector minus a times the velocity gives the bound. -/
lemma bound : ∀ᶠ x in 𝓝 0,
    D.form (transition C D x) (transition C D x) ≤ C.form x x := by
  let f := transition C D
  have h := (change C D).and (C.gauss.and ((tendsto C D).eventually D.gauss))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : V) hε] with x hx
  have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := hb (show t • x ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hx)
  let u := fun t : ℝ => f (t • x)
  let v := fun t : ℝ => fderiv ℝ f (t • x) x
  have he : D.form (u 1) (u 1) ≤ C.form x x := by
    apply ray_bound (fun t => D.form (u t) (u t))
      (fun t => D.form (v t) (u t) + D.form (u t) (v t))
    · simp [u,f,origin]
    · intro t ht
      have hd : HasDerivAt u (v t) t := by
        have h' := (H t ht).1.1.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).smul_const x)
        simpa only [one_smul] using! h'
      exact (D.form.hasFDerivAt.comp_hasDerivAt t hd).clm_apply hd
    · intro t ht a
      obtain ⟨⟨_,hc⟩,hg,hk⟩ := H t (Ioo_subset_Icc_self ht)
      have hy := D.young (u t) (v t) a
      have hs : D.pull (u t) (v t) (v t) = C.form x x :=
        (hc x).trans (C.speed x t ht.1 (hg x))
      have hg' : ∀ w, D.pull (u t) (u t) w = D.form (u t) w := hk
      have hsym : D.pull (u t) (v t) (u t) = D.pull (u t) (u t) (v t) := g.symm _ _ _
      rw [hs,hsym,hg',hg'] at hy
      rw [D.symm (v t)]
      exact hy
  simpa [u,f] using he

lemma equal : ∀ᶠ x in 𝓝 0,
    D.form (transition C D x) (transition C D x) = C.form x x := by
  filter_upwards [bound C D,(tendsto C D).eventually (bound D C),
    C.e.open_source.eventually_mem C.mem,
    (C.e.continuousAt C.mem).eventually (D.e.open_target.eventually_mem (target C D))]
    with x h k hx hy
  apply le_antisymm h
  simpa only [transition,Function.comp_apply,D.e.right_inv hy,C.e.left_inv hx] using k

end RadialChart

open ContinuousLinearMap

lemma euler_constant {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W}
    (h : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x ∧ fderiv ℝ f x x = 0) :
    ∀ᶠ x in 𝓝 0, f x = f 0 := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : V) hε] with x hx
  let g := fun t : ℝ => f ((1-t) • x)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      DifferentiableAt ℝ f ((1-t) • x) ∧ fderiv ℝ f ((1-t) • x) ((1-t) • x) = 0 := by
    apply hb
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)) hx
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (fderiv ℝ f ((1-t) • x) ((-1:ℝ) • x)) t :=
    (hd t ht).1.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).const_sub (1:ℝ)).smul_const x)
  have H := constant_of_has_deriv_right_zero
    (show ContinuousOn g (Icc (0:ℝ) 1) from fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (by
      intro t ht
      have ht' := Ico_subset_Icc_self ht
      have hz := (hd t ht').2
      rw [map_smul,smul_eq_zero] at hz
      have he := hg t ht'
      rw [map_smul,hz.resolve_left (sub_pos.mpr ht.2).ne',smul_zero] at he
      exact he.hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [g] using H.symm
section Gauss
variable {n : ℕ} {Q : Ball n r} {x : X n}

lemma linear_sum_diff (f : Fin n → X n → ℝ)
    (h : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i, f i y * y i) x :=
  DifferentiableAt.fun_sum fun i _ => (h i).mul (differentiableAt_apply i x)

lemma linear_sum_deriv (f : Fin n → X n → ℝ)
    (h : ∀ i, DifferentiableAt ℝ (f i) x) (v : X n) :
    fderiv ℝ (fun y => ∑ i, f i y * y i) x v =
      ∑ i, (f i x * v i + fderiv ℝ (f i) x v * x i) := by
  rw [fderiv_fun_sum (A := fun i y => f i y * y i)
    (fun i _ => (h i).mul (differentiableAt_apply i x)),sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (h i) (differentiableAt_apply i x), add_apply]
  simp [fderiv_apply, mul_comm]

lemma theta_entry (h : DifferentiableAt ℝ Q.θ x) (a b : Fin n) :
    DifferentiableAt ℝ (fun y => Q.θ y a b) x :=
  (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.differentiableAt.comp x h

lemma theta_entry_deriv (h : DifferentiableAt ℝ Q.θ x) (a b : Fin n) (v : X n) :
    fderiv ℝ (fun y => Q.θ y a b) x v = fderiv ℝ Q.θ x v a b := by
  let L := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  exact congrArg (fun D => D v) (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv

lemma radial_deriv (h : DifferentiableAt ℝ Q.θ x)
    (hr : ∀ᶠ y in 𝓝 x, (Q.θ y).mulVec y = y) (a j : Fin n) :
    Q.θ x a j + ∑ i, pd j Q.θ x a i * x i = (Pi.single j 1 : X n) a := by
  have e : (fun y => ∑ i, Q.θ y a i * y i) =ᶠ[𝓝 x] fun y => y a :=
    hr.mono fun y hy => congrFun hy a
  have he := congrArg (fun D : X n →L[ℝ] ℝ => D (Pi.single j 1)) e.fderiv_eq
  rw [linear_sum_deriv (fun i y => Q.θ y a i) (theta_entry h a), Finset.sum_add_distrib] at he
  rw [(hasFDerivAt_apply a x (𝕜 := ℝ)).fderiv] at he
  simpa [theta_entry_deriv h,Pi.single_apply,pd] using! he

lemma coframe_diff (Q : Ball n r) : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ Q.θ x := by
  have h : ContDiffAt ℝ 1 Q.θ 0 := Q.smooth.1.of_le (by simp)
  filter_upwards [h.eventually (by simp)] with y hy
  exact hy.differentiableAt (by decide)

lemma theta_euler (Q : Ball n r) :
    ∀ᶠ x in 𝓝 0, ∀ a j, Q.θ x a j + fderiv ℝ Q.θ x x a j =
      (Pi.single j 1 : X n) a + (Q.LC j x).mulVec x a := by
  filter_upwards [coframe_diff Q,Q.torsion,Q.radial.eventually_nhds] with x hd ht hr
  intro a j
  have he : fderiv ℝ Q.θ x x = ∑ i, x i • pd i Q.θ x := by
    unfold pd
    simp only [← map_smul,← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have e (i : Fin n) : pd i Q.θ x a j =
      pd j Q.θ x a i + (Q.LC j x * Q.θ x) a i - (Q.LC i x * Q.θ x) a j :=
    eq_sub_of_add_eq (ht i j a)
  have he0 := hr.self_of_nhds
  have zero := congrArg (fun D : Rotation n => (D * Q.θ x) a j) he0.2.1
  simp only [Finset.sum_mul,smul_mul_assoc,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,zero_mul,Matrix.zero_apply] at zero
  have aux : ∑ i, x i * (Q.LC j x * Q.θ x) a i = (Q.LC j x).mulVec x a := by
    have hh := Matrix.mulVec_mulVec x (Q.LC j x) (Q.θ x)
    rw [he0.1] at hh
    rw [hh]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [he,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,e,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,zero,sub_zero,aux]
  rw [← add_assoc,← radial_deriv hd (hr.mono fun y hy => hy.1) a j]
  simp only [mul_comm]

lemma skew_zero (D : Rotation n) (h : D.transpose = -D) (x : X n) :
    ∑ i, D.mulVec x i * x i = 0 := by
  have e : ∀ i j, D j i = -D i j := fun i j => congrArg (fun A : Rotation n => A i j) h
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply eq_zero_of_neg_eq
  rw [← Finset.sum_neg_distrib,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e j i]
  ring

lemma gauss_coframe (Q : Ball n r) :
    ∀ᶠ x in 𝓝 0, (Q.θ x).transpose.mulVec x = x := by
  suffices ∀ j, ∀ᶠ x in 𝓝 0, ∑ i, Q.θ x i j * x i = x j from
    (eventually_all.mpr this).mono fun _ h => funext h
  intro j
  let f := fun y => (∑ i, Q.θ y i j * y i) - y j
  have H : ∀ᶠ x in 𝓝 0, f x = f 0 := by
    apply euler_constant
    filter_upwards [coframe_diff Q,theta_euler Q,Q.skew] with x hd he hs
    have h := fun i => theta_entry hd i j
    have hg := linear_sum_diff (fun i y => Q.θ y i j) h
    refine ⟨hg.sub (differentiableAt_apply j x),?_⟩
    unfold f
    rw [fderiv_fun_sub hg (differentiableAt_apply j x),sub_apply,linear_sum_deriv _ h,
      (hasFDerivAt_apply j x (𝕜 := ℝ)).fderiv,ContinuousLinearMap.proj_apply]
    simp only [theta_entry_deriv hd,← add_mul,he]
    simp only [add_mul,Finset.sum_add_distrib,
      skew_zero _ (hs j).1,add_zero]
    simp [Pi.single_apply]
  simpa [f,sub_eq_zero] using H

end Gauss

def dotForm (n : ℕ) : X n →L[ℝ] X n →L[ℝ] ℝ :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i : X n →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i)

lemma dot_eq {n : ℕ} (u v : X n) : dotForm n u v = dotProduct u v := by
  simp [dotForm, dotProduct]

open Heat Heat.Radial
variable {E : SmoothBundle M ℂ} {C : CliffordModule g E} {G : Grading C}
  {m : ℕ}

def spinChart (B : LocalSpin G m r p) : RadialChart g p (X (2*m)) where
  e := B.chart
  mem := B.mem
  center := B.center
  diff := ⟨B.smooth.mdifferentiableOn (by simp), B.inverse.mdifferentiableOn (by simp)⟩
  form := dotForm _
  symm := by intro x y; rw [dot_eq,dot_eq,dotProduct_comm]
  gauss := by
    filter_upwards [B.metric,B.Q.radial,gauss_coframe B.Q] with x hm hr ht
    intro v
    refine (hm x v).trans ?_
    change dotProduct ((B.Q.θ x).mulVec x) ((B.Q.θ x).mulVec v) = _
    rw [hr.1,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,ht,dot_eq]

open Heat.Radial.C0303 Heat.Radial.C0303.Gaussian

def heatChart (A : Data E) (p : M) {ρ : ℝ} (N : Normal A.g ρ) :
    RadialChart A.g p (Sobolev.X M) where
  e := N.e p
  mem := zero_mem N p
  center := center_eq N p
  diff := normal_differentiable N p
  form := metricForm A.g p
  symm := A.g.symm p
  gauss := by
    filter_upwards [(N.e p).open_source.eventually_mem (zero_mem N p)] with x hx
    intro v
    have h := gauss_exp N p hx v
    unfold euler parallelCoord at h
    rw [pushed_exp N p id hx, pushed_exp N p (fun _ => v) hx] at h
    exact h

end IndexGeometry.GEO12.SupertraceDensity.ChartComparison

namespace IndexGeometry.GEO12.SupertraceDensity
open ChartComparison Heat Heat.Radial Spin
open scoped Topology

theorem chart_radius {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
    {C : CliffordModule A.g E} {G : Grading C} {m r : ℕ} (_hd : M.dim = 2*m)
    {p : M} (B : LocalSpin G m r p) {ρ : ℝ} (N : Normal A.g ρ) :
    ∀ᶠ x in 𝓝 0, radius A.g p ((N.e p).symm (B.chart x)) ^ 2 / 2 =
      ∑ i, x i * x i / 2 := by
  filter_upwards [RadialChart.equal (spinChart B) (heatChart A p N)] with x h
  let v := (N.e p).symm (B.chart x)
  change A.g.g p v v = dotForm _ x x at h
  rw [dot_eq] at h
  have hn : 0 ≤ A.g.g p v v := by
    rw [h]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  unfold radius
  rw [Real.sq_sqrt hn,h,← Finset.sum_div]
  rfl

end IndexGeometry.GEO12.SupertraceDensity
