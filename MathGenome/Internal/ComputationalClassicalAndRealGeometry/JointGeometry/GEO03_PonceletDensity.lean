import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TangentBiquadratic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PonceletDensity
import MathGenome.Internal.MultivariableAnalysis.D04.C04.ImplicitFunction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO03.Poncelet.Density

open Specs.GEO03.Poncelet Specs.GEO03.Poncelet.Biquadratic
open JointGeometry.GEO03.Poncelet.Biquadratic
  (parametrization polynomial_data positive_discriminant tangency_criterion smooth_charts)
open Set Filter Topology
open scoped ContDiff

open Specs.GEO03.Poncelet.Density (chart density)

open Specs.GEO03.Poncelet.Density (ChartCover DensityTransition RootDerivativeSquares
  OrientedBranchTest SmoothInvariantLeftBranch)

open private point_mem circle_rescale from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TangentBiquadratic
open private oriented_endpoints center_mem_inside from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_NestedChords

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private theorem chart_ne (i : Bool) (x : ℝ) : chart i x ≠ 0 := by
  cases i with
  | false => exact fun h => one_ne_zero (congrFun h 0 : (1 : ℝ) = 0)
  | true => exact fun h => one_ne_zero (congrFun h 1 : (1 : ℝ) = 0)

private theorem chart_scale (s : Parameter) (hs : s ≠ 0) :
    ∃ (i : Bool) (x a : ℝ), a ≠ 0 ∧ s = a • chart i x := by
  by_cases h : s 0 = 0
  · have h1 : s 1 ≠ 0 := by
      intro he
      apply hs
      funext i
      fin_cases i <;> assumption
    refine ⟨true, 0, s 1, h1, ?_⟩
    funext i
    fin_cases i <;> simp [chart, h]
  · refine ⟨false, s 1 / s 0, s 0, h, ?_⟩
    funext i
    fin_cases i <;> simp [chart, mul_comm (s 0), h]

theorem chart_cover : ChartCover := by
  intro V P _ _ _ K p
  constructor
  · intro hp
    obtain ⟨_, F, _, hF, _⟩ := parametrization
    let y : Metric.sphere (0 : Plane) 1 := ⟨K.symm p, hp⟩
    have hf : (F (F.symm y)).val = K.symm p :=
      congrArg Subtype.val (F.apply_symm_apply y)
    let z := F.symm y
    let s := z.rep
    have hs : s ≠ 0 := z.rep_nonzero
    have he : Projectivization.mk ℝ s hs = F.symm y := z.mk_rep
    have hpoint : point K s = p := by
      rw [point, ← hF s hs, he, hf, K.apply_symm_apply]
    obtain ⟨i, x, a, ha, hscale⟩ := chart_scale s hs
    refine ⟨i, x, ?_⟩
    rwa [hscale, point, circle_rescale a ha _ (chart_ne i x)] at hpoint
  · rintro ⟨i, x, rfl⟩
    exact point_mem K _ (chart_ne i x)

theorem density_transition : DensityTransition := by
  intro V P _ _ _ K C hn
  refine ⟨fun i x => one_div_pos.mpr (Real.sqrt_pos.2
    (positive_discriminant K C hn _ (chart_ne i x))), ?_⟩
  intro s hs
  have he : chart false s = s • chart true s⁻¹ := by
    funext i
    fin_cases i <;> simp [chart, hs]
  constructor
  · conv_rhs => rw [he]
    exact congrArg K (circle_rescale s hs _ (chart_ne true s⁻¹)).symm
  · have hscale : discriminant K C (chart false s) =
        (s ^ 2) ^ 2 * discriminant K C (chart true s⁻¹) := by
      conv_lhs => rw [he]
      rw [(polynomial_data K C).2.2.2.2]
      ring
    rw [density, density, hscale, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _), deriv_inv, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    rw [one_div, one_div, mul_inv_rev]

private theorem quadratic_hasDerivAt (a b d t : ℝ) :
    HasDerivAt (fun y : ℝ => a * y ^ 2 + b * y + d) (2 * a * t + b) t := by
  convert ((((hasDerivAt_id t).pow 2).const_mul a).add
    ((hasDerivAt_id t).const_mul b)).add_const d using 1
  all_goals simp <;> ring

private theorem root_square (a b d t : ℝ) (h : a * t ^ 2 + b * t + d = 0) :
    (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * d := by
  linear_combination 4 * a * h

private theorem q_deriv_square (K C : Plane ≃ᵃ[ℝ] P) (v : Parameter) (j : Bool) (t : ℝ)
    (h : Q K C v (chart j t) = 0) :
    deriv (fun y => Q K C v (chart j y)) t ^ 2 = discriminant K C v := by
  have hex := (polynomial_data K C).2.1 v
  cases j with
  | false =>
    have he (x : ℝ) : Q K C v (chart false x) =
        A K C v * x ^ 2 + B K C v * x + D K C v := by
      simpa [chart] using hex (chart false x)
    simp only [he] at h ⊢
    rw [(quadratic_hasDerivAt ..).deriv]
    exact root_square _ _ _ _ h
  | true =>
    have he (x : ℝ) : Q K C v (chart true x) =
        D K C v * x ^ 2 + B K C v * x + A K C v := by
      rw [hex (chart true x)]
      simp [chart]
      ring
    simp only [he] at h ⊢
    rw [(quadratic_hasDerivAt ..).deriv, root_square _ _ _ _ h]
    unfold discriminant
    ring

theorem root_derivative_squares : RootDerivativeSquares := by
  intro V P _ _ _ K C i j s t h
  have hsym (x : ℝ) : Q K C (chart i x) (chart j t) = Q K C (chart j t) (chart i x) :=
    (polynomial_data K C).1 _ _
  exact ⟨q_deriv_square K C _ j t h, by
    simp only [hsym] at h ⊢
    exact q_deriv_square K C _ i s h⟩

theorem oriented_branch_test : OrientedBranchTest := by
  intro V P _ _ _ o K C ho hn i j s t c hc h
  let p := point K (chart i s)
  let q := point K (chart j t)
  have hp : p ∈ boundary K := point_mem K _ (chart_ne i s)
  have hq : q ∈ boundary K := point_mem K _ (chart_ne j t)
  have ht : TangentChord C p q := (tangency_criterion K C hn _ _ (chart_ne i s) (chart_ne j t)).mp h
  obtain ⟨l, r, hl, hr, hall⟩ := oriented_endpoints ho hn hp
  change sideDet o p q c ≠ 0 ∧ (LeftStep o K C p q ↔ 0 < sideDet o p q c)
  rcases hall q hq ht with he | he
  · rw [he]
    exact ⟨(hl.2.2.2 c hc).ne', ⟨fun hh => hh.2.2.2 c hc, fun _ => hl⟩⟩
  · rw [he]
    have hneg := hr.2.2.2 c hc
    exact ⟨hneg.ne, ⟨fun hh => hh.2.2.2 c hc, fun hh => (hneg.not_gt hh).elim⟩⟩

private theorem q_smooth_right (K C : Plane ≃ᵃ[ℝ] P) (v : Parameter) (j : Bool) :
    ContDiff ℝ ∞ (fun y => Q K C v (chart j y)) := by
  have he := (polynomial_data K C).2.1 v
  simp only [he]
  cases j <;> simp [chart] <;> fun_prop

private theorem q_smooth (K C : Plane ≃ᵃ[ℝ] P) (i j : Bool) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => Q K C (chart i z.1) (chart j z.2)) := by
  have hconst (w : Parameter) : ContDiff ℝ ∞ (fun x => Q K C (chart i x) w) := by
    simp only [(polynomial_data K C).1 (chart i _) w]
    exact q_smooth_right K C w i
  have ha : ContDiff ℝ ∞ (fun x => A K C (chart i x)) := hconst _
  have hd : ContDiff ℝ ∞ (fun x => D K C (chart i x)) := hconst _
  have hb : ContDiff ℝ ∞ (fun x => B K C (chart i x)) :=
    ((hconst ![1, 1]).sub ha).sub hd
  have ha' := ha.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
  have hb' := hb.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
  have hd' := hd.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
  simp only [(polynomial_data K C).2.1]
  cases j <;> simp [chart] <;>
    dsimp only [Function.comp_def] at ha' hb' hd' <;> fun_prop

open Specs.D04.C01.EuclideanInterfaces.Model (E)
open Specs.D04.C04.ImplicitFunction.Model (solvedDerivative ImplicitNeighborhood)

private noncomputable def realCoordinate : E 1 ≃L[ℝ] ℝ :=
  ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ)).toContinuousLinearEquiv

/-- Transport the Euclidean implicit function theorem through the real coordinate. -/
private theorem real_implicit_graph (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (s t : ℝ) (hzero : F (s,t) = 0) (hdy : deriv (fun y => F (s,y)) t ≠ 0) :
    ∃ (U : Set ℝ) (f : ℝ → ℝ), IsOpen U ∧ s ∈ U ∧ f s = t ∧
      ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, F (x, f x) = 0 := by
  let e := realCoordinate
  let G : E 1 × E 1 → E 1 := fun z => e.symm (F (e z.1, e z.2))
  let a := e.symm s
  let b := e.symm t
  have hG : ContDiff ℝ ∞ G := by
    have he : ContDiff ℝ ∞ (e : E 1 → ℝ) := e.toContinuousLinearMap.contDiff
    have he' : ContDiff ℝ ∞ (e.symm : ℝ → E 1) := e.symm.toContinuousLinearMap.contDiff
    exact he'.comp (hF.comp ((he.comp contDiff_fst).prodMk (he.comp contDiff_snd)))
  have hab : G (a,b) = 0 := by simp [G, a, b, hzero]
  have hInv : (solvedDerivative G (a,b)).IsInvertible := by
    let g : ℝ → ℝ := fun y => F (s,y)
    let m := deriv g t
    have hg : DifferentiableAt ℝ g t :=
      (hF.differentiable (by simp)).differentiableAt.comp t
        (hasFDerivAt_prodMk_right s t).differentiableAt
    let S : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ m hdy).toContinuousLinearEquiv
    have hscalar : fderiv ℝ g t = S.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro y
      rw [fderiv_eq_deriv_mul]
      rfl
    have hslice := (hG.differentiable (by simp)).differentiableAt.hasFDerivAt.comp b
      (hasFDerivAt_prodMk_right a b)
    have hbt : e b = t := e.apply_symm_apply t
    have hg' : HasFDerivAt g (fderiv ℝ g t) (e b) := by
      rw [hbt]
      exact hg.hasFDerivAt
    have hmid := hg'.comp b e.toContinuousLinearMap.hasFDerivAt
    have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp b hmid
    have heq : (fun y => G (a,y)) =
        e.symm.toContinuousLinearMap ∘ (g ∘ e.toContinuousLinearMap) := by
      funext y
      change e.symm (F (e a, e y)) = e.symm (F (s, e y))
      rw [e.apply_symm_apply]
    have hcomp' : HasFDerivAt (fun y => G (a,y))
        (e.symm.toContinuousLinearMap.comp (S.toContinuousLinearMap.comp e.toContinuousLinearMap)) b := by
      rw [heq, ← hscalar]
      exact hcomp
    have hd : solvedDerivative G (a,b) =
        e.symm.toContinuousLinearMap.comp (S.toContinuousLinearMap.comp e.toContinuousLinearMap) :=
      hslice.unique hcomp'
    rw [hd]
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (ContinuousLinearMap.isInvertible_equiv.comp ContinuousLinearMap.isInvertible_equiv)
  obtain ⟨A, B, φ, hgeom, hφ⟩ := D04.implicit_function_smooth univ G a b 0
    isOpen_univ ((D04.smoothOn_iff_contDiffOn _ _ isOpen_univ).mpr hG.contDiffOn)
    (mem_univ _) hab hInv
  obtain ⟨hA, _, ha, _, _, hmap, hbase, hgraph, _, _⟩ := hgeom
  let U := e.symm ⁻¹' A
  let f : ℝ → ℝ := fun x => e (φ (e.symm x))
  have hreg := (D04.smoothOn_iff_contDiffOn _ _ hA).mp hφ
  refine ⟨U, f, hA.preimage e.symm.continuous, ha, ?_, ?_, ?_⟩
  · simp [f, ← show a = e.symm s from rfl, hbase, b]
  · exact e.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hreg.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn (fun _ hx => hx))
  · intro x hx
    have hz := (hgraph (e.symm x) hx _ (hmap hx)).mpr rfl
    simpa [G, f] using congrArg e hz

private theorem graph_derivative (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ U, F (x,f x) = 0) {x : ℝ} (hx : x ∈ U) :
    deriv (fun a => F (a,f x)) x + deriv f x * deriv (fun b => F (x,b)) (f x) = 0 := by
  let D := fderiv ℝ F (x, f x)
  have hD : HasFDerivAt F D (x, f x) := (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hd := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hl := (hD.comp x (hasFDerivAt_prodMk_left x (f x))).hasDerivAt.deriv
  have hr := (hD.comp (f x) (hasFDerivAt_prodMk_right x (f x))).hasDerivAt.deriv
  have hc := (hD.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_id x) hd))
  have hzero : D (1, deriv f x) = 0 := by
    have h₀ : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    apply hc.unique
    apply h₀.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hz y hy
  change deriv (fun a => F (a,f x)) x = D (1,0) at hl
  change deriv (fun b => F (x,b)) (f x) = D (0,1) at hr
  rw [hl, hr, ← smul_eq_mul, ← map_smul, ← map_add]
  simpa using hzero

open private affine_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TangentBiquadratic

private theorem chart_point_continuous (o : P ≃ᵃ[ℝ] Plane) (K : Plane ≃ᵃ[ℝ] P) (i : Bool) :
    Continuous (fun x => o (point K (chart i x))) := by
  let L := K.trans o
  have hL : Continuous (L : Plane → Plane) := by
    change Continuous (fun p => L p)
    rw [show (fun p => L p) = (fun p => L.linear p + L 0) from funext (affine_apply L)]
    exact L.linear.toLinearMap.toContinuousLinearMap.continuous.add continuous_const
  have h := smooth_charts
  cases i
  · exact hL.comp h.1.continuous
  · exact hL.comp h.2.continuous

theorem smooth_invariant_left_branch : SmoothInvariantLeftBranch := by
  intro V P _ _ _ o K C ho hn i j s t hleft
  let F : ℝ × ℝ → ℝ := fun z => Q K C (chart i z.1) (chart j z.2)
  have hF : ContDiff ℝ ∞ F := q_smooth K C i j
  have hz : F (s,t) = 0 :=
    (tangency_criterion K C hn _ _ (chart_ne i s) (chart_ne j t)).mpr hleft.2.2.1
  have hpos (k : Bool) (y : ℝ) := positive_discriminant K C hn _ (chart_ne k y)
  have hdy : deriv (fun y => F (s,y)) t ≠ 0 := by
    have he := (root_derivative_squares K C i j s t hz).1
    change deriv (fun y => Q K C (chart i s) (chart j y)) t ≠ 0
    intro hh
    rw [hh, zero_pow (by decide : 2 ≠ 0)] at he
    exact (hpos i s).ne' he.symm
  obtain ⟨U, f, hU, hs, hbase, hf, heq⟩ := real_implicit_graph F hF s t hz hdy
  let c := C 0
  have hc : c ∈ inside C := center_mem_inside C
  let S : ℝ → ℝ := fun x => sideDet o (point K (chart i x)) (point K (chart j (f x))) c
  have hS : ContinuousOn S U := by
    have hp (k : Fin 2) : ContinuousOn (fun x => o (point K (chart i x)) k) U :=
      ((PiLp.continuous_apply 2 _ k).comp (chart_point_continuous o K i)).continuousOn
    have hq (k : Fin 2) : ContinuousOn (fun x => o (point K (chart j (f x))) k) U :=
      ((PiLp.continuous_apply 2 _ k).comp (chart_point_continuous o K j)).comp_continuousOn
        hf.continuousOn
    unfold S sideDet
    exact (((hq 0).sub (hp 0)).mul (continuousOn_const.sub (hp 1))).sub
      (((hq 1).sub (hp 1)).mul (continuousOn_const.sub (hp 0)))
  have hSs : 0 < S s := by simpa only [S, hbase] using hleft.2.2.2 c hc
  let W := U ∩ S ⁻¹' Ioi 0
  have hW : IsOpen W := hS.isOpen_inter_preimage hU isOpen_Ioi
  refine ⟨W, f, hW, ⟨hs, hSs⟩, hbase, hf.mono inter_subset_left, ?_⟩
  intro x hx
  have hroot := heq x hx.1
  refine ⟨(oriented_branch_test o K C ho hn i j x (f x) c hc hroot).2.mpr hx.2, ?_⟩
  have ⟨hy, hx'⟩ := root_derivative_squares K C i j x (f x) hroot
  have hdiff := graph_derivative F hF hU hf heq hx.1
  let dx := deriv (fun a => Q K C (chart i a) (chart j (f x))) x
  let dy := deriv (fun b => Q K C (chart i x) (chart j b)) (f x)
  change dx + deriv f x * dy = 0 at hdiff
  have hmul : |deriv f x| * |dy| = |dx| := by
    rw [← abs_mul, eq_neg_of_add_eq_zero_right hdiff, abs_neg]
  change dx ^ 2 = _ at hx'
  change dy ^ 2 = _ at hy
  unfold density
  rw [← hx', ← hy, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have hx0 : |dx| ≠ 0 := by
    rw [abs_ne_zero]
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hx'
    exact (hpos j (f x)).ne' hx'.symm
  have hy0 : |dy| ≠ 0 := by
    rw [abs_ne_zero]
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hy
    exact (hpos i x).ne' hy.symm
  field_simp
  nlinarith [hmul]

abbrev chart := Specs.GEO03.Poncelet.Density.chart
noncomputable abbrev density := @Specs.GEO03.Poncelet.Density.density

end JointGeometry.GEO03.Poncelet.Density
