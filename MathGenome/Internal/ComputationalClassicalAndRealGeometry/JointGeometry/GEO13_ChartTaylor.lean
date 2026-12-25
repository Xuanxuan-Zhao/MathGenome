import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ChartTaylor
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealAffine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AnalyticInverse
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dual.Lemmas

open Set Filter Function
open scoped Topology BigOperators

open private JointGeometry.Nash.AnalyticGraphChart.lift
  JointGeometry.Nash.AnalyticGraphChart.project
  JointGeometry.Nash.AnalyticGraphChart.lift_analytic
  JointGeometry.Nash.AnalyticGraphChart.project_lift
  JointGeometry.Nash.AnalyticGraphChart.lift_project
  JointGeometry.Nash.AnalyticGraphChart.param_project
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

namespace JointGeometry.ChartTaylor

open Nash RealAffine
open Specs.GEO13_ChartTaylor

noncomputable section

private theorem eval_analytic {n d : ℕ} {f : Euclidean d → Euclidean n}
    {t : Euclidean d} (hf : AnalyticAt ℝ f t) (P : Poly n) :
    AnalyticAt ℝ (fun x => MvPolynomial.eval (coordinates n (f x)) P) t :=
  AnalyticAt.aeval_mvPolynomial
    (f := fun x => coordinates n (f x))
    (fun i => ((ContinuousLinearMap.proj i).comp (coordinates n).toContinuousLinearMap
      |>.analyticAt (f t)).comp hf) P

theorem polynomialContinuation : PolynomialContinuation := by
  intro n d M hM hconn p P hp
  let _ : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.mp hconn.2
  let f : M → ℝ := fun x => MvPolynomial.eval (coordinates n x.val) P
  let S : Set M := {x | ∀ᶠ y in 𝓝 x, f y = 0}
  have hS : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hclosed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨k, c, hc⟩ := hM.1 x
    let a := c.project x.val
    have ha : a ∈ c.base := c.fst_mem_base hc
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp c.isOpen_base a ha
    let B := Metric.ball a r
    let U : Set M := {z | z.val ∈ c.ambient ∧ c.project z.val ∈ B}
    have hU : IsOpen U := (c.isOpen_ambient.preimage continuous_subtype_val).inter
      (Metric.isOpen_ball.preimage (c.project.continuous.comp continuous_subtype_val))
    have hxU : x ∈ U := ⟨hc, Metric.mem_ball_self hr⟩
    obtain ⟨z, hzU, hzS⟩ := (mem_closure_iff.mp hx) U hU hxU
    let g : Euclidean d → ℝ := fun t => MvPolynomial.eval (coordinates n (c.lift t)) P
    have hg : AnalyticOnNhd ℝ g B := fun t ht => eval_analytic (c.lift_analytic t (hsub ht)) P
    have he : ∀ᶠ t in 𝓝 (c.project z.val), g t = 0 := by
      have hzbase : c.project z.val ∈ c.base := hsub hzU.2
      have hccont : ContinuousAt (fun t : c.base => c.param t)
          ⟨c.project z.val, hzbase⟩ :=
        ((c.lift_analytic.continuousOn.comp_continuous continuous_subtype_val
          (fun t : c.base => t.property)).subtype_mk (fun t => (c.param t).property)).continuousAt
      have hzparam := c.param_project z hzU.1
      have hzS' : ∀ᶠ t : c.base in 𝓝 ⟨c.project z.val, hzbase⟩, f (c.param t) = 0 :=
        hccont.tendsto.eventually (hzparam.symm ▸ hzS)
      rw [← map_nhds_subtype_coe_eq_nhds hzbase (c.isOpen_base.mem_nhds hzbase)]
      exact hzS'
    have hzero : EqOn g 0 B :=
      hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected hzU.2 he
    filter_upwards [hU.mem_nhds hxU] with y hy
    have h := hzero hy.2
    change MvPolynomial.eval (coordinates n (c.lift (c.project y.val))) P = 0 at h
    rwa [c.lift_project ⟨y.property, hy.1⟩] at h
  have hu := (show IsClopen S from ⟨hclosed, hS⟩).eq_univ ⟨p, hp⟩
  intro x hx
  have hxS : (⟨x, hx⟩ : M) ∈ S := by rw [hu]; trivial
  exact (show ∀ᶠ y : M in 𝓝 (⟨x, hx⟩ : M), f y = 0 from hxS).self_of_nhds

private theorem coeff_homogeneousPart {d : ℕ} (k : ℕ) (s : Series d) (a : Fin d →₀ ℕ) :
    (homogeneousPart k s).coeff a = if a.degree = k then MvPowerSeries.coeff a s else 0 := by
  classical
  simp [homogeneousPart, MvPowerSeries.coeff_truncFinset]

private theorem series_ext {d : ℕ} {s t : Series d}
    (h : ∀ k (v : Euclidean d), MvPolynomial.eval (coordinates d v) (homogeneousPart k s) =
      MvPolynomial.eval (coordinates d v) (homogeneousPart k t)) : s = t := by
  ext a
  have hh : homogeneousPart a.degree s = homogeneousPart a.degree t :=
    MvPolynomial.funext fun v => by simpa using h a.degree ((coordinates d).symm v)
  simpa [coeff_homogeneousPart] using congrArg (fun (P : Poly d) => P.coeff a) hh

private theorem taylor_unique {d : ℕ} {f g : Euclidean d → ℝ} {s t : Series d}
    (hs : IsTaylorSeries f s) (ht : IsTaylorSeries g t) (h : f =ᶠ[𝓝 0] g) : s = t := by
  obtain ⟨q, hq, hs⟩ := hs
  obtain ⟨r, hr, ht⟩ := ht
  apply series_ext
  intro k v
  rw [hs, ht]
  have hzero : HasFPowerSeriesAt (0 : Euclidean d → ℝ) (q - r) 0 := by
    apply ((hq.congr h).sub hr).congr
    filter_upwards with z
    exact sub_self _
  simpa [sub_eq_zero] using hzero.apply_eq_zero k v

private theorem taylor_zero_iff {d : ℕ} {f : Euclidean d → ℝ} {s : Series d}
    (hs : IsTaylorSeries f s) : s = 0 ↔ f =ᶠ[𝓝 0] 0 := by
  constructor
  · rintro rfl
    obtain ⟨p, ⟨r, hp⟩, h⟩ := hs
    filter_upwards [Metric.eball_mem_nhds (0 : Euclidean d) hp.r_pos] with v hv
    have hh := hp.hasSum (y := v) hv
    simp only [zero_add] at hh
    have hz (n : ℕ) : p n (fun _ => v) = 0 := by
      rw [← h]
      simp [homogeneousPart]
    simpa [hz] using hh.tsum_eq.symm
  · intro h
    apply taylor_unique hs _ h
    refine ⟨_, hasFPowerSeriesAt_const (c := (0 : ℝ)), ?_⟩
    intro k v
    by_cases hk : k = 0
    · subst k
      simp [homogeneousPart, constFormalMultilinearSeries]
    · simp [homogeneousPart, constFormalMultilinearSeries_apply_of_nonzero hk]

private def diagonalPolynomial {d k : ℕ} (q : Euclidean d [×k]→L[ℝ] ℝ) : Poly d :=
  ∑ j : Fin k → Fin d,
    MvPolynomial.C (q fun a => (coordinates d).symm (Pi.single (j a) 1)) *
      ∏ a : Fin k, MvPolynomial.X (j a)

private theorem diagonalPolynomial_homogeneous {d k : ℕ}
    (q : Euclidean d [×k]→L[ℝ] ℝ) : (diagonalPolynomial q).IsHomogeneous k := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  apply MvPolynomial.IsHomogeneous.C_mul
  convert MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun a => MvPolynomial.X (R := ℝ) (j a)) (fun _ : Fin k => 1)
    (fun a _ => MvPolynomial.isHomogeneous_X ℝ (j a)) using 1
  simp

private theorem eval_diagonalPolynomial {d k : ℕ}
    (q : Euclidean d [×k]→L[ℝ] ℝ) (v : Euclidean d) :
    MvPolynomial.eval (coordinates d v) (diagonalPolynomial q) = q (fun _ => v) := by
  classical
  have hv : (∑ i : Fin d, coordinates d v i • (coordinates d).symm (Pi.single i 1)) = v := by
    apply (coordinates d).injective
    simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hv]
  rw [show (q (fun _ => ∑ i : Fin d, coordinates d v i •
        (coordinates d).symm (Pi.single i 1))) =
      ∑ j : Fin k → Fin d, q (fun a => coordinates d v (j a) •
        (coordinates d).symm (Pi.single (j a) 1)) from q.toMultilinearMap.map_sum _]
  simp only [diagonalPolynomial, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

private theorem taylor_exists {d : ℕ} {f : Euclidean d → ℝ}
    (hf : AnalyticAt ℝ f 0) : ∃ s : Series d, IsTaylorSeries f s := by
  obtain ⟨q, hq⟩ := hf
  let s : Series d := fun a => (diagonalPolynomial (q a.degree)).coeff a
  refine ⟨s, q, hq, fun k v => ?_⟩
  rw [← eval_diagonalPolynomial (q k) v]
  congr 1
  ext a
  rw [coeff_homogeneousPart]
  split_ifs with ha
  · exact congrArg (fun j => (diagonalPolynomial (q j)).coeff a) ha
  · exact ((diagonalPolynomial_homogeneous (q k)).coeff_eq_zero ha).symm

private theorem taylor_add {d : ℕ} {f g : Euclidean d → ℝ} {s t : Series d}
    (hf : IsTaylorSeries f s) (hg : IsTaylorSeries g t) : IsTaylorSeries (f + g) (s + t) := by
  obtain ⟨p, hp, hs⟩ := hf
  obtain ⟨q, hq, ht⟩ := hg
  refine ⟨p + q, hp.add hq, fun k v => ?_⟩
  simpa only [homogeneousPart, map_add, FormalMultilinearSeries.add_apply,
    add_apply] using congrArg₂ (· + ·) (hs k v) (ht k v)

private theorem homogeneousPart_monomial {d : ℕ} (k : ℕ) (a : Fin d →₀ ℕ) (r : ℝ) :
    homogeneousPart k (MvPowerSeries.monomial a r) =
      if a.degree = k then MvPolynomial.monomial a r else 0 := by
  classical
  unfold homogeneousPart
  split_ifs with h
  · exact MvPowerSeries.truncFinset_monomial r (by simpa using h)
  · exact MvPowerSeries.truncFinset_monomial_eq_zero r (by simpa using h)

private theorem taylor_const {d : ℕ} (r : ℝ) :
    IsTaylorSeries (fun _ : Euclidean d => r) (MvPowerSeries.C r) := by
  refine ⟨_, hasFPowerSeriesAt_const, fun k v => ?_⟩
  cases k with
  | zero => simp [← MvPowerSeries.monomial_zero_eq_C, homogeneousPart_monomial,
      MvPolynomial.monomial_zero', constFormalMultilinearSeries]
  | succ k => simp [← MvPowerSeries.monomial_zero_eq_C, homogeneousPart_monomial]

private theorem taylor_coordinate {d : ℕ} (i : Fin d) :
    IsTaylorSeries (fun v : Euclidean d => coordinates d v i) (MvPowerSeries.X i) := by
  let L : Euclidean d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (coordinates d).toContinuousLinearMap
  refine ⟨_, L.hasFPowerSeriesAt 0, fun k v => ?_⟩
  cases k with
  | zero => simp [MvPowerSeries.X, homogeneousPart_monomial, L,
      ContinuousLinearMap.fpowerSeries]
  | succ k =>
    cases k with
    | zero => simp [MvPowerSeries.X, homogeneousPart_monomial, ← show MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℝ) from rfl, L,
        ContinuousLinearMap.fpowerSeries]
    | succ k => simp [MvPowerSeries.X, homogeneousPart_monomial,
        ContinuousLinearMap.fpowerSeries]

private theorem taylor_constantCoeff {d : ℕ} {f : Euclidean d → ℝ} {s : Series d}
    (hs : IsTaylorSeries f s) : MvPowerSeries.constantCoeff s = f 0 := by
  obtain ⟨p, hp, h⟩ := hs
  have hed : homogeneousPart 0 s = MvPolynomial.C (MvPowerSeries.constantCoeff s) := by
    ext a
    by_cases ha : a = 0
    · subst a; simp [coeff_homogeneousPart]
    · simp [coeff_homogeneousPart, Finsupp.degree_eq_zero_iff, ha, Ne.symm ha]
  simpa [hed, hp.coeff_zero] using h 0 0

private theorem homogeneousPart_mul {d : ℕ} (s t : Series d) (k : ℕ) :
    homogeneousPart k (s * t) = ∑ ij ∈ Finset.antidiagonal k,
      homogeneousPart ij.1 s * homogeneousPart ij.2 t := by
  classical
  ext a
  simp only [coeff_homogeneousPart, MvPowerSeries.coeff_mul, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_mul]
  rw [Finset.sum_comm]
  split_ifs with hk
  · apply Finset.sum_congr rfl
    intro ij hij
    have hdeg : ij.1.degree + ij.2.degree = k := by
      rw [← map_add, Finset.mem_antidiagonal.mp hij, hk]
    rw [Finset.sum_eq_single (ij.1.degree, ij.2.degree)]
    · simp
    · intro b _ hb
      rcases b with ⟨i, j⟩
      by_cases hi : ij.1.degree = i
      · have hj : ij.2.degree ≠ j := fun h => hb (Prod.ext hi.symm h.symm)
        simp [hj]
      · simp [hi]
    · simp [Finset.mem_antidiagonal, hdeg]
  · symm
    apply Finset.sum_eq_zero
    intro ij hij
    apply Finset.sum_eq_zero
    intro b hb
    by_cases hi : ij.1.degree = b.1
    · have hj : ij.2.degree ≠ b.2 := by
        intro hj
        apply hk
        rw [← Finset.mem_antidiagonal.mp hij, map_add, hi, hj, Finset.mem_antidiagonal.mp hb]
      simp [hj]
    · simp [hi]

private theorem derivative_along_line {d : ℕ} {f : Euclidean d → ℝ}
    {p : FormalMultilinearSeries ℝ (Euclidean d) ℝ} (hp : HasFPowerSeriesAt f p 0)
    (v : Euclidean d) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f (t • v)) 0 =
      (k.factorial : ℝ) * p k (fun _ => v) := by
  let L : ℝ →L[ℝ] Euclidean d := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have h : HasFPowerSeriesAt (f ∘ L) (p.compContinuousLinearMap L) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := L) (by simpa using hp)
  obtain ⟨r, hr⟩ := h
  simpa [iteratedDeriv, L, FormalMultilinearSeries.compContinuousLinearMap, Function.comp_def, nsmul_eq_mul] using
    (hr.factorial_smul (1 : ℝ) k).symm

private theorem taylor_mul {d : ℕ} {f g : Euclidean d → ℝ} {s t : Series d}
    (hf : IsTaylorSeries f s) (hg : IsTaylorSeries g t) : IsTaylorSeries (f * g) (s * t) := by
  obtain ⟨p, hp, hs⟩ := hf
  obtain ⟨q, hq, ht⟩ := hg
  obtain ⟨u, hu⟩ := hp.analyticAt.mul hq.analyticAt
  refine ⟨u, hu, fun k v => ?_⟩
  rw [homogeneousPart_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [map_mul, hs, ht]
  have hline : AnalyticAt ℝ (fun t : ℝ => t • v) 0 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).analyticAt _
  have hfline : AnalyticAt ℝ (fun t : ℝ => f (t • v)) 0 :=
    AnalyticAt.comp (f := fun t : ℝ => t • v) (g := f) (by simpa only [zero_smul] using hp.analyticAt) hline
  have hgline : AnalyticAt ℝ (fun t : ℝ => g (t • v)) 0 :=
    AnalyticAt.comp (f := fun t : ℝ => t • v) (g := g) (by simpa only [zero_smul] using hq.analyticAt) hline
  have hmul' := iteratedDeriv_fun_mul (n := k) hfline.contDiffAt hgline.contDiffAt
  change iteratedDeriv k (fun t : ℝ => (f * g) (t • v)) 0 = _ at hmul'
  rw [derivative_along_line hu] at hmul'
  simp_rw [derivative_along_line hp, derivative_along_line hq] at hmul'
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  rw [hmul', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hfac : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [← hfac]
  ring

private theorem coordinate_minor {n d : ℕ} (L : Euclidean d →L[ℝ] Euclidean n)
    (hL : Injective L) :
    ∃ (j : Fin d ↪ Fin n) (A : Euclidean d ≃L[ℝ] Euclidean d),
      ∀ x i, coordinates d (A x) i = coordinates n (L x) (j i) := by
  classical
  let row (i : Fin n) : Module.Dual ℝ (Euclidean d) :=
    (LinearMap.proj i).comp ((coordinates n).toLinearEquiv.toLinearMap.comp L.toLinearMap)
  have hrows : Submodule.span ℝ (range row) = ⊤ := by
    apply top_unique
    intro K _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have hx' := (Submodule.mem_iInf _).mp hx
    have hzero : L x = 0 := by
      apply (coordinates n).injective
      ext i
      exact hx' i
    have he : x = 0 := hL (hzero.trans L.map_zero.symm)
    simp [he]
  obtain ⟨κ, j, hj, hspan, hli⟩ := exists_linearIndependent' ℝ row
  let : Finite κ := Finite.of_injective j hj
  let : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ ℝ (Module.Dual ℝ (Euclidean d)) :=
    Module.Basis.mk hli (hspan.trans hrows).ge
  have hcard : Fintype.card κ = d := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq, finrank_euclideanSpace_fin]
  let e := Fintype.equivFinOfCardEq hcard
  let b' := b.reindex e
  let A := ((Module.evalEquiv ℝ (Euclidean d)).trans
      (b'.dualBasis.equivFun.trans (coordinates d).symm.toLinearEquiv)).toContinuousLinearEquiv
  refine ⟨⟨j ∘ e.symm, hj.comp e.symm.injective⟩, A, fun x i => ?_⟩
  simp [A, b', b, row]

open private JointGeometry.Nash.semialgebraic_ball
  JointGeometry.Nash.semialgebraic_inter
  JointGeometry.Nash.embedded_open
  JointGeometry.Nash.embedded_inter_open
  JointGeometry.Nash.polynomial_graph
  JointGeometry.Nash.semialgebraic_range
  JointGeometry.Nash.analyticMap_of_localExtension
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

theorem centeredCharts : CenteredCharts := by
  intro n d M hM p
  obtain ⟨k, c, hc⟩ := hM.1 p
  let a := c.project p.val
  have ha : a ∈ c.base := c.fst_mem_base hc
  have hap : c.lift a = p.val := c.lift_project ⟨p.property, hc⟩
  let L := fderiv ℝ c.lift a
  have hL : HasFDerivAt c.lift L a := (c.lift_analytic a ha).differentiableAt.hasFDerivAt
  have hleft : c.project.comp L = ContinuousLinearMap.id ℝ (Euclidean d) := by
    apply HasFDerivAt.unique ((c.project.hasFDerivAt).comp a hL)
    rw [show c.project ∘ c.lift = id from funext c.project_lift]
    exact hasFDerivAt_id a
  have hLi : Injective L := by
    intro x y hxy
    have he (z : Euclidean d) : c.project (L z) = z := DFunLike.congr_fun hleft z
    rw [← he x, ← he y, hxy]
  obtain ⟨j, A, hA⟩ := coordinate_minor L hLi
  let J : Euclidean n →L[ℝ] Euclidean d :=
    (coordinates d).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (j i)).comp
        (coordinates n).toContinuousLinearMap)
  let F : Euclidean n → Euclidean d := fun x => J x - J p.val
  have hF : AnalyticOnNhd ℝ F univ := fun x _ => (J.analyticAt x).sub analyticAt_const
  have hJ (x) (i : Fin d) : coordinates d (J x) i = coordinates n x (j i) := by simp [J]
  have hF0 : F p.val = 0 := sub_self _
  have hDF : HasFDerivAt (F ∘ c.lift) (A : Euclidean d →L[ℝ] Euclidean d) a := by
    convert ((J.hasFDerivAt (x := c.lift a)).sub_const (J p.val)).comp a hL using 1
    ext x i
    have hh : A x = J (L x) := by
      apply (coordinates d).injective
      ext i
      rw [hA, hJ]
    exact congrArg (fun z : Euclidean d => z i) hh
  have hFl : AnalyticOnNhd ℝ (F ∘ c.lift) c.base :=
    fun t ht => (hF (c.lift t) trivial).comp (c.lift_analytic t ht)
  obtain ⟨e, he, hae, _, hes, _, hei⟩ := analyticInverse c.isOpen_base ha hFl hDF
  have he0 : e a = 0 := by rw [he]; exact (congrArg F hap).trans hF0
  let O := c.ambient ∩ c.project ⁻¹' e.source
  have hO : IsOpen O := c.isOpen_ambient.inter (e.open_source.preimage c.project.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO p.val ⟨hc, hae⟩
  let U := Metric.ball p.val r
  let B := e.source ∩ c.lift ⁻¹' U
  let V := e '' B
  have hBo : IsOpen B := (c.lift_analytic.mono hes).continuousOn.isOpen_inter_preimage
    e.open_source Metric.isOpen_ball
  have hVo : IsOpen V := e.isOpen_image_of_subset_source hBo inter_subset_left
  have hpU : p.val ∈ U := Metric.mem_ball_self hr
  have h0V : (0 : Euclidean d) ∈ V := ⟨a, ⟨hae, show c.lift a ∈ U by rw [hap]; exact hpU⟩, he0⟩
  have hVtarget : V ⊆ e.target := by
    rintro _ ⟨t, ht, rfl⟩
    exact e.map_source ht.1
  let G : Euclidean d → Euclidean n := c.lift ∘ e.symm
  have hG : AnalyticOnNhd ℝ G V :=
    fun t ht => (c.lift_analytic _ (hes (e.map_target (hVtarget ht)))).comp (hei _ (hVtarget ht))
  have hGp (t : V) : G t.val ∈ M ∩ U := by
    obtain ⟨s, hs, hst⟩ := t.property
    change c.lift (e.symm t.val) ∈ M ∩ U
    rw [← hst, e.left_inv hs.1]
    exact ⟨(c.param ⟨s, hes hs.1⟩).property, hs.2⟩
  have hFV (x : (M ∩ U : Set (Euclidean n))) : F x.val ∈ V := by
    have hxa := c.lift_project ⟨x.property.1, (hball x.property.2).1⟩
    refine ⟨c.project x.val, ⟨(hball x.property.2).2, ?_⟩, ?_⟩
    · change c.lift (c.project x.val) ∈ U
      rw [hxa]
      exact x.property.2
    · rw [he]
      exact congrArg F hxa
  let E : (M ∩ U : Set (Euclidean n)) ≃ V :=
    { toFun := fun x => ⟨F x.val, hFV x⟩
      invFun := fun t => ⟨G t.val, hGp t⟩
      left_inv := fun x => by
        apply Subtype.ext
        change c.lift (e.symm (F x.val)) = x.val
        have hx := hball x.property.2
        have hpj := c.lift_project ⟨x.property.1, hx.1⟩
        have hh : e (c.project x.val) = F x.val := by rw [he]; exact congrArg F hpj
        rw [← hh, e.left_inv hx.2, hpj]
      right_inv := fun t => by
        apply Subtype.ext
        change (F ∘ c.lift) (e.symm t.val) = t.val
        rw [← he]
        exact e.right_inv (hVtarget t.property) }
  let pol (i : Fin d) : Poly n := MvPolynomial.X (j i) -
    MvPolynomial.C (coordinates n p.val (j i))
  have hcoord (x : Euclidean n) (i : Fin d) :
      coordinates d (F x) i = coordinates n x (j i) - coordinates n p.val (j i) := by
    simp [F, hJ]
  have hpol : polynomialMap pol = F := by
    funext x
    apply (coordinates d).injective
    ext i
    simp [polynomialMap, pol, hcoord]
  have hMV : IsSemialgebraic (M ∩ U) := JointGeometry.Nash.semialgebraic_inter hM.2 (JointGeometry.Nash.semialgebraic_ball _ hr)
  have hGraph : HasSemialgebraicGraph E := by
    have hP : MapsTo (polynomialMap pol) (M ∩ U) V := by
      intro x hx
      rw [hpol]
      exact hFV ⟨x, hx⟩
    have hEq : (fun x : (M ∩ U : Set (Euclidean n)) =>
        (⟨polynomialMap pol x.val, hP x.property⟩ : V)) = E := by
      funext x
      exact Subtype.ext (congrFun hpol x.val)
    exact hEq ▸ JointGeometry.Nash.polynomial_graph pol hP hMV
  have hVs : IsSemialgebraic V := by
    have hEq : (range fun x => (E x).val) = V := by
      ext t
      exact ⟨fun ⟨x, hx⟩ => hx ▸ (E x).property,
        fun ht => ⟨E.symm ⟨t, ht⟩, congrArg Subtype.val (E.apply_symm_apply ⟨t, ht⟩)⟩⟩
    exact hEq ▸ JointGeometry.Nash.semialgebraic_range hGraph
  have hMe : IsEmbeddedAnalyticManifold M := fun x => by
    obtain ⟨l, b, hx⟩ := hM.1 x
    exact ⟨d, l, b, hx⟩
  have hDU := JointGeometry.Nash.embedded_inter_open hMe (U := U) Metric.isOpen_ball
  have hVe := JointGeometry.Nash.embedded_open hVo
  have hFE : IsAnalyticMap E := JointGeometry.Nash.analyticMap_of_localExtension hDU hVe fun x =>
    ⟨univ, F, isOpen_univ, trivial, hF, fun _ _ => rfl⟩
  have hGE : IsAnalyticMap E.symm := JointGeometry.Nash.analyticMap_of_localExtension hVe hDU fun t =>
    ⟨V, G, hVo, t.property, hG, fun _ _ => rfl⟩
  have hN : IsNashMap E := ⟨⟨hDU, hMV⟩, ⟨hVe, hVs⟩, hFE, hGraph⟩
  exact ⟨⟨j, U, V, Metric.isOpen_ball, hpU, hVo, h0V, E,
    ⟨hN, nashInverses E hN hGE⟩, fun x i => hcoord x.val i, G, hG, fun _ => rfl⟩⟩

private def chartProjection {n d : ℕ} {M : Set (Euclidean n)} {p : M}
    (c : CenteredChart (d := d) M p) (x : Euclidean n) : Euclidean d :=
  (coordinates d).symm fun i => coordinates n x (c.indices i) - coordinates n p.val (c.indices i)

private theorem chartProjection_eq {n d : ℕ} {M : Set (Euclidean n)} {p : M}
    (c : CenteredChart (d := d) M p) (x : (M ∩ c.neighborhood : Set (Euclidean n))) :
    chartProjection c x.val = (c.equiv x).val := by
  apply (coordinates d).injective
  ext i
  simpa [chartProjection] using (c.coordinates_eq x i).symm

private theorem chart_param_zero {n d : ℕ} {M : Set (Euclidean n)} {p : M}
    (c : CenteredChart (d := d) M p) : c.param 0 = p.val := by
  let x : (M ∩ c.neighborhood : Set (Euclidean n)) := ⟨p.val, p.property, c.point_mem⟩
  have hx : c.equiv x = ⟨0, c.zero_mem⟩ := by
    apply Subtype.ext
    rw [← chartProjection_eq c x]
    simp [chartProjection, x, show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl]
  rw [c.param_eq ⟨0, c.zero_mem⟩, ← hx, c.equiv.symm_apply_apply]

private theorem chart_germ_zero_iff {n d : ℕ} {M : Set (Euclidean n)} {p : M}
    (c : CenteredChart (d := d) M p) (P : Poly n) :
    (∀ᶠ t in 𝓝 0, MvPolynomial.eval (coordinates n (c.param t)) P = 0) ↔
    (∀ᶠ x : M in 𝓝 p, MvPolynomial.eval (coordinates n x.val) P = 0) := by
  constructor
  · intro h
    have hc : Continuous (chartProjection c ∘ (Subtype.val : M → Euclidean n)) := by
      apply Continuous.comp _ continuous_subtype_val
      exact (coordinates d).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply (c.indices i) |>.comp (coordinates n).continuous).sub
          continuous_const)
    have ht : Tendsto (chartProjection c ∘ (Subtype.val : M → Euclidean n)) (𝓝 p) (𝓝 0) := by
      have he : (chartProjection c ∘ (Subtype.val : M → Euclidean n)) p = 0 := by
        simp [chartProjection, show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl]
      exact he ▸ hc.continuousAt.tendsto
    have hpU : ∀ᶠ x : M in 𝓝 p, x.val ∈ c.neighborhood :=
      (c.neighborhood_open.preimage continuous_subtype_val).mem_nhds c.point_mem
    filter_upwards [ht.eventually h, hpU] with x hx hxU
    let x' : (M ∩ c.neighborhood : Set (Euclidean n)) := ⟨x.val, x.property, hxU⟩
    change MvPolynomial.eval (coordinates n (c.param (chartProjection c x'.val))) P = 0 at hx
    rw [chartProjection_eq c x', c.param_eq (c.equiv x'), c.equiv.symm_apply_apply] at hx
    exact hx
  · intro h
    let incl : c.image → M := fun t => ⟨c.param t.val, by
      rw [c.param_eq t]
      exact (c.equiv.symm t).property.1⟩
    have hcont : Continuous incl :=
      (c.param_analytic.continuousOn.comp_continuous continuous_subtype_val
        (fun x : c.image => x.property)).subtype_mk _
    have hp : incl ⟨0, c.zero_mem⟩ = p := Subtype.ext (chart_param_zero c)
    rw [← map_nhds_subtype_coe_eq_nhds c.zero_mem (c.image_open.mem_nhds c.zero_mem)]
    exact hcont.continuousAt.tendsto.eventually (hp.symm ▸ h)

theorem chartTaylor : ChartTaylor := by
  intro n d M hM hconn p c
  dsimp only
  let W := zariskiClosure (coordinates n '' M)
  let I := vanishingIdeal W
  let f (P : Poly n) (t : Euclidean d) := MvPolynomial.eval (coordinates n (c.param t)) P
  have han (P : Poly n) : AnalyticAt ℝ (f P) 0 :=
    eval_analytic (c.param_analytic 0 c.zero_mem) P
  choose s hs using fun i : Fin n => taylor_exists (han (MvPolynomial.X i))
  let S := MvPolynomial.aeval (R := ℝ) s
  have hS (P : Poly n) : IsTaylorSeries (f P) (S P) := by
    induction P using MvPolynomial.induction_on with
    | C r =>
      simpa [f, S, MvPowerSeries.algebraMap_apply] using (taylor_const (d := d) r)
    | add P Q hp hq =>
      simpa only [f, map_add, Pi.add_def] using taylor_add hp hq
    | mul_X P i hp =>
      have hi : IsTaylorSeries (f (MvPolynomial.X i)) (S (MvPolynomial.X i)) := by
        simpa [S] using hs i
      simpa only [f, map_mul, Pi.mul_def] using taylor_mul hp hi
  have hzero (P : Poly n) : S P = 0 ↔
      ∀ᶠ x : M in 𝓝 p, MvPolynomial.eval (coordinates n x.val) P = 0 :=
    (taylor_zero_iff (hS P)).trans (chart_germ_zero_iff c P)
  have hI (P : Poly n) : S P = 0 ↔ P ∈ I := by
    rw [hzero, show I = vanishingIdeal (zariskiClosure (coordinates n '' M)) by rfl,
      vanishingIdeal_zariskiClosure, mem_vanishingIdeal]
    constructor
    · intro hg _ hx
      obtain ⟨x, hx, rfl⟩ := hx
      exact polynomialContinuation hM hconn p P hg x hx
    · intro h
      exact Filter.Eventually.of_forall fun x => h _ (mem_image_of_mem _ x.property)
  let T : coordRing W →ₐ[ℝ] Series d := Ideal.Quotient.liftₐ I S (fun P hP => (hI P).mpr hP)
  refine ⟨T, ?_, hS, ?_, ?_, hzero⟩
  · exact RingHom.lift_injective_of_ker_le_ideal I (f := S.toRingHom)
      (fun P hP => (hI P).mpr hP) (fun P hP => (hI P).mp hP)
  · intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ I a
    change MvPowerSeries.constantCoeff (S P) = MvPolynomial.eval (coordinates n p.val) P
    exact (taylor_constantCoeff (hS P)).trans (congrArg
      (fun x => MvPolynomial.eval (coordinates n x) P) (chart_param_zero c))
  · intro i
    apply taylor_unique (hS _) (taylor_coordinate i)
    filter_upwards [c.image_open.mem_nhds c.zero_mem] with t ht
    have hh := c.coordinates_eq (c.equiv.symm ⟨t, ht⟩) i
    rw [c.equiv.apply_symm_apply] at hh
    simpa [f, c.param_eq ⟨t, ht⟩] using hh.symm

end

end JointGeometry.ChartTaylor
