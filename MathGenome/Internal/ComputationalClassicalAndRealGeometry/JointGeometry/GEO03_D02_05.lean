import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PonceletDensity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CircleTranslation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D02_05
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace JointGeometry.GEO03.Poncelet

open Specs.GEO03.Poncelet (PonceletClosure)
open Specs.GEO03.Poncelet.Biquadratic (Plane ParameterLine point discriminant)
open Filter Function
open scoped ContDiff

local notation "parameter" => Specs.GEO03.Poncelet.Density.chart
local notation "coeff" => Specs.GEO03.Poncelet.Density.density

open private chart_ne from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PonceletDensity

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private theorem chart_mk (i : Bool) (s : ℝ) :
    CircleTranslationSpec.chart i s = Projectivization.mk ℝ (parameter i s) (chart_ne i s) := by
  cases i
  · exact Projective.linePoint_some s
  · rfl

private theorem exists_boundary_equiv (K : Plane ≃ᵃ[ℝ] P) :
    ∃ e : ParameterLine ≃ boundary K,
      ∀ i s, (e (CircleTranslationSpec.chart i s)).val = point K (parameter i s) := by
  obtain ⟨_, F, _, hF, _⟩ := Biquadratic.parametrization
  let G : Metric.sphere (0 : Plane) 1 ≃ boundary K :=
    { toFun := fun p => ⟨K p.val, by
        change K.symm (K p.val) ∈ Metric.sphere 0 1
        rw [K.symm_apply_apply]
        exact p.property⟩
      invFun := fun p => ⟨K.symm p.val, p.property⟩
      left_inv := fun p => Subtype.ext (K.symm_apply_apply p.val)
      right_inv := fun p => Subtype.ext (K.apply_symm_apply p.val) }
  refine ⟨F.trans G, fun i s => ?_⟩
  rw [chart_mk]
  change K (F (Projectivization.mk ℝ (parameter i s) (chart_ne i s))).val = _
  rw [hF]
  rfl

private theorem exists_invariant_density (K C : Plane ≃ᵃ[ℝ] P) (hn : StrictlyNested K C) :
    ∃ d : CircleTranslationSpec.Density, d.coeff = coeff K C := by
  obtain ⟨hpositive, hoverlap⟩ := Density.density_transition K C hn
  refine ⟨⟨coeff K C, ?_, hpositive, ?_⟩, rfl⟩
  · intro i
    have hpos (x : ℝ) : 0 < discriminant K C (parameter i x) :=
      Biquadratic.positive_discriminant K C hn _ (chart_ne i x)
    have hsmooth : ContDiff ℝ ∞ (fun x => discriminant K C (parameter i x)) := by
      obtain ⟨a, b, c, d, e, hpoly⟩ := (Biquadratic.polynomial_data K C).2.2.2.1
      simp only [hpoly]
      cases i <;> simp only [Specs.GEO03.Poncelet.Density.chart, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> fun_prop
    exact contDiff_const.div (hsmooth.sqrt fun x => (hpos x).ne')
      (fun x => (Real.sqrt_pos.2 (hpos x)).ne')
  · intro x hx
    have h := (hoverlap x hx).2
    rwa [deriv_inv, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x)),
      ← div_eq_mul_inv, eq_comm] at h

private theorem step_translation (o : P ≃ᵃ[ℝ] Plane) (K C : Plane ≃ᵃ[ℝ] P)
    (ho : Positive o C) (hn : StrictlyNested K C) :
    ∃ (T : boundary K ≃ boundary K) (L : ℝ) (r : boundary K ≃ AddCircle L)
      (a : AddCircle L), (∀ p q : boundary K, LeftStep o K C p.val q.val ↔ T p = q) ∧
        ∀ p, r (T p) = r p + a := by
  obtain ⟨T, hleft, _, hfixed, _⟩ := oriented_step_equiv o K C ho hn
  obtain ⟨e, he⟩ := exists_boundary_equiv K
  obtain ⟨d, hd⟩ := exists_invariant_density K C hn
  let S := (e.trans T).trans e.symm
  have hinvariant : CircleTranslationSpec.Preserves d S := by
    intro i x
    let p := e (CircleTranslationSpec.chart i x)
    obtain ⟨j, y, hy⟩ := (Density.chart_cover K (T p).val).1 (T p).property
    have hq : e (CircleTranslationSpec.chart j y) = T p := Subtype.ext ((he j y).trans hy)
    have hstep : LeftStep o K C (point K (parameter i x)) (point K (parameter j y)) := by
      rw [← he i x, ← he j y, hq]
      exact (hleft p (T p)).2 rfl
    obtain ⟨U, g, hU, hx, _, hg, hgraph⟩ :=
      Density.smooth_invariant_left_branch o K C ho hn i j x y hstep
    refine ⟨j, g, hg.contDiffAt (hU.mem_nhds hx), ?_, ?_⟩
    · filter_upwards [hU.mem_nhds hx] with z hz
      have h := (hgraph z hz).1
      rw [← he i z, ← he j (g z)] at h
      change e.symm (T (e (CircleTranslationSpec.chart i z))) = _
      rw [(hleft _ _).1 h, e.symm_apply_apply]
    · rw [hd]
      exact (hgraph x hx).2
  have hS (p : ParameterLine) : S p ≠ p := by
    intro h
    apply hfixed (e p)
    simpa [S] using congrArg e h
  obtain ⟨_, r, a, _, hr⟩ := Projective.circleTranslation d S S.bijective hinvariant hS
  refine ⟨T, _, e.symm.trans r, a, hleft, fun p => ?_⟩
  simpa [S] using hr (e.symm p)

private theorem uniform_periods {X : Type*} (T : X → X)
    {L : ℝ} (r : X ≃ AddCircle L) (a : AddCircle L)
    (hr : ∀ p, r (T p) = r p + a) :
    ∀ (n : ℕ) (p q : X), IsPeriodicPt T n p → IsPeriodicPt T n q := by
  have hiter (n : ℕ) (p : X) : r (T^[n] p) = r p + n • a := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', hr, ih, succ_nsmul, add_assoc]
  intro n p q hp
  have hzero : n • a = 0 := by
    apply add_left_cancel (a := r p)
    rw [← hiter, show T^[n] p = p from hp, add_zero]
  apply r.injective
  rw [hiter, hzero, add_zero]

open private scaleCoords scaleCoords_symm_apply det_scaleCoords from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Poncelet
open private inner_coords from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TangentBiquadratic

/-- A reflection of the disk coordinates preserves the geometric left-step
relation and permits the use of a positively oriented inner chart. -/
private theorem positive_inner_chart (o : P ≃ᵃ[ℝ] Plane) (K C : Plane ≃ᵃ[ℝ] P) :
    ∃ C' : Plane ≃ᵃ[ℝ] P, Positive o C' ∧ filled C' = filled C ∧
      ∀ p q, LeftStep o K C p q ↔ LeftStep o K C' p q := by
  by_cases hC : Positive o C
  · exact ⟨C, hC, rfl, fun _ _ => Iff.rfl⟩
  let s : Fin 2 → ℝ := ![-1, 1]
  have hs (i : Fin 2) : s i ≠ 0 := by fin_cases i <;> norm_num [s]
  let R := scaleCoords s hs
  let C' := R.toAffineEquiv.trans C
  have hdetR : LinearMap.det R.toLinearMap = -1 := by
    rw [det_scaleCoords]
    norm_num [s]
  have horient : Positive o C' := by
    let δ := LinearMap.det (C.trans o).linear.toLinearMap
    have hδ : δ ≠ 0 := by
      simpa [δ] using Units.ne_zero (LinearEquiv.det (C.trans o).linear)
    have hneg : δ < 0 := lt_of_le_of_ne (le_of_not_gt hC) hδ
    change 0 < LinearMap.det ((C.trans o).linear.toLinearMap.comp R.toLinearMap)
    rw [LinearMap.det_comp, hdetR, mul_neg_one]
    exact neg_pos.mpr hneg
  have hinner (u x : Plane) :
      @inner ℝ Plane _ (R.symm u) (R.symm x) = @inner ℝ Plane _ u x := by
    rw [inner_coords, inner_coords]
    simp only [R, scaleCoords_symm_apply]
    simp [s, div_neg]
  have hnorm (u : Plane) : ‖R.symm u‖ = ‖u‖ := by
    have h := hinner u u
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hdist (u : Plane) : dist (R.symm u) 0 = dist u 0 := by
    simpa only [dist_zero_right] using hnorm u
  have hfilled : filled C' = filled C := by
    ext x
    change dist (R.symm (C.symm x)) 0 ≤ 1 ↔ dist (C.symm x) 0 ≤ 1
    rw [hdist]
  have hinside : Specs.GEO03.Poncelet.inside C' = Specs.GEO03.Poncelet.inside C := by
    ext x
    change dist (R.symm (C.symm x)) 0 < 1 ↔ dist (C.symm x) 0 < 1
    rw [hdist]
  have hsphere (u : Plane) :
      R.symm u ∈ Metric.sphere (0 : Plane) 1 ↔ u ∈ Metric.sphere (0 : Plane) 1 := by
    simp only [Metric.mem_sphere, hdist]
  have htangent (u : Plane) :
      Specs.GEO03.Poncelet.tangentLine C' (R.symm u) =
        Specs.GEO03.Poncelet.tangentLine C u := by
    ext x
    change @inner ℝ Plane _ (R.symm u) (R.symm (C.symm x)) = 1 ↔
      @inner ℝ Plane _ u (C.symm x) = 1
    rw [hinner]
  have hchord (p q : P) : Specs.GEO03.Poncelet.TangentChord C p q ↔
      Specs.GEO03.Poncelet.TangentChord C' p q := by
    constructor
    · rintro ⟨hne, u, hu, hp, hq⟩
      exact ⟨hne, R.symm u, (hsphere u).2 hu, by rwa [htangent], by rwa [htangent]⟩
    · rintro ⟨hne, u, hu, hp, hq⟩
      obtain ⟨v, rfl⟩ := R.symm.surjective u
      exact ⟨hne, v, (hsphere v).1 hu, by rwa [htangent] at hp, by rwa [htangent] at hq⟩
  refine ⟨C', horient, hfilled, fun p q => ?_⟩
  unfold LeftStep Specs.GEO03.Poncelet.LeftStep
  rw [hinside, hchord p q]

theorem poncelet_closure : PonceletClosure := by
  intro V P _ _ _ o K C hn
  obtain ⟨C', hpos, hfilled, hstep⟩ := positive_inner_chart o K C
  have hn' : StrictlyNested K C' := by
    change filled C' ⊆ inside K
    rwa [hfilled]
  obtain ⟨T, _, r, a, hleft, hr⟩ := step_translation o K C' hpos hn'
  have hperiod := uniform_periods T r a hr
  refine ⟨T, fun p q => (hstep p.val q.val).trans (hleft p q), hperiod, ?_⟩
  intro n p q _ hp
  have heq : minimalPeriod (⇑T) q = minimalPeriod (⇑T) p :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun m => ⟨hperiod m q p, hperiod m p q⟩
  exact heq.trans hp

end JointGeometry.GEO03.Poncelet
