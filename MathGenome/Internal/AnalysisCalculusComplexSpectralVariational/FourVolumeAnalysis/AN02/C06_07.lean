import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_07
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace FourVolumeAnalysis.AN02.Curved
open ContinuousLinearMap

@[simp] private lemma xp (a b : ℝ) : X (pt a b) = a := rfl
@[simp] private lemma yp (a b : ℝ) : Y (pt a b) = b := rfl

private lemma coords {v w : Plane} (hx : X v = X w) (hy : Y v = Y w) : v = w := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

private lemma splitPt (v : Plane) :
    v = X v • pt 1 0 + Y v • pt 0 1 := by
  apply coords <;> simp

private def du (z : Plane) := Y - (2 * X z) • X
private def df (z : Plane) := Y - (1/4 : ℝ) • ((2 * X z) • X)

private lemma sq {g : Plane → ℝ} {g' : Plane →L[ℝ] ℝ} {z : Plane}
    (h : HasFDerivAt g g' z) :
    HasFDerivAt (fun w => g w ^ 2) ((2 * g z) • g') z := by
  simpa [two_smul, two_mul] using h.pow 2

private lemma hu (z : Plane) : HasFDerivAt u (du z) z :=
  Y.hasFDerivAt.sub (sq X.hasFDerivAt)

private lemma hf (z : Plane) : HasFDerivAt f (df z) z :=
  Y.hasFDerivAt.sub ((sq X.hasFDerivAt).const_mul (1/4 : ℝ))

private lemma dg (z v : Plane) :
    fderiv ℝ G z v = du z v • pt 1 (2 * u z) := by
  have hG : G = (fun w => u w • pt 1 0) + (fun w => (u w)^2 • pt 0 1) := by
    funext w
    apply coords <;> simp [G]
  rw [hG, (((hu z).smul_const (pt 1 0)).add ((sq (hu z)).smul_const (pt 0 1))).fderiv]
  apply coords <;> simp
  exact mul_comm _ _

private lemma dGzero (v : Plane) : fderiv ℝ G 0 v = Y v • pt 1 0 := by
  simp [dg, du, u]

private lemma rankOne (z : Plane) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ G z).toLinearMap) = 1 := by
  have hr : LinearMap.range (fderiv ℝ G z).toLinearMap =
      Submodule.span ℝ {pt 1 (2 * u z)} := by
    ext w
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨du z v, (dg z v).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨pt 0 a, ?_⟩
      change fderiv ℝ G z _ = _
      simp [dg, du]
  rw [hr]
  apply finrank_span_singleton
  intro h
  simpa using congrArg X h

private def B := ((2 : ℝ) • X).smulRight X

private lemma hdu : HasFDerivAt du (-B) 0 := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) Y (0 : Plane)).sub
    ((X.hasFDerivAt.const_mul 2).smul_const X)
  rw [zero_sub] at h
  exact h

private lemma hdf : HasFDerivAt df (-((1/4 : ℝ) • B)) 0 := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) Y (0 : Plane)).sub
    (((X.hasFDerivAt.const_mul 2).smul_const X).const_smul (1/4 : ℝ))
  rw [zero_sub] at h
  exact h

private lemma ambient (t : ℝ) : diag f t = -t^2 / 2 := by
  have e : fderiv ℝ f = df := funext fun z => (hf z).fderiv
  rw [diag, e, hdf.fderiv]
  simp [B]
  ring

private def dL (γ : ℝ) (z : Plane) :=
  df z - (du z + γ • ((2 * u z) • du z))

private lemma constrained (t γ : ℝ) : diag (L γ) t = 3*t^2 / 2 := by
  have e : fderiv ℝ (L γ) = dL γ := by
    funext z
    exact ((hf z).sub ((hu z).add ((sq (hu z)).const_mul γ))).fderiv
  have h := hdf.sub (hdu.add ((((hu 0).const_mul 2).smul hdu).const_smul γ))
  rw [diag, e]
  have h' : HasFDerivAt (dL γ) _ 0 := h
  rw [h'.fderiv]
  simp [B, u, du]
  ring

private lemma feasible (z : Plane) : G z = 0 ↔ Y z = (X z)^2 := by
  constructor
  · intro h
    simpa [G, u, sub_eq_zero] using congrArg X h
  · intro h
    apply coords <;> simp [G, u, h]

private lemma tangent (v : Plane) : fderiv ℝ G 0 v = 0 ↔ ∃ t, v = pt t 0 := by
  constructor
  · intro h
    have hy : Y v = 0 := by simpa [dGzero] using congrArg X h
    exact ⟨X v, coords rfl (by simpa using hy)⟩
  · rintro ⟨t, rfl⟩
    simp [dGzero]

private lemma solutions (l : Plane →L[ℝ] ℝ) :
    fderiv ℝ f 0 = l.comp (fderiv ℝ G 0) ↔ ∃ γ, l = multiplier γ := by
  rw [(hf 0).fderiv]
  constructor
  · intro h
    have hl : 1 = l (pt 1 0) := by
      simpa [df, dGzero] using DFunLike.congr_fun h (pt 0 1)
    refine ⟨l (pt 0 1), ContinuousLinearMap.ext fun v => ?_⟩
    calc
      l v = l (X v • pt 1 0 + Y v • pt 0 1) := congrArg l (splitPt v)
      _ = multiplier (l (pt 0 1)) v := by simp [← hl, multiplier, mul_comm]
  · rintro ⟨γ, rfl⟩
    apply ContinuousLinearMap.ext
    intro v
    simp [df, dGzero, multiplier]

private lemma onCurve (x : ℝ) : f (pt x (x^2)) = 3*x^2 / 4 := by
  simp [f]
  ring

theorem curvedLevel : Specs.FourVolumeAnalysis.AN02.curvedLevel := by
  have hs : ContDiff ℝ 2 f := by
    unfold f
    fun_prop
  have hg : ContDiff ℝ 2 G := by
    have e : G = fun w => u w • pt 1 0 + (u w)^2 • pt 0 1 := by
      funext w
      apply coords <;> simp [G]
    rw [e]
    unfold u
    fun_prop
  refine ⟨hs, hg, ?_⟩
  refine ⟨rankOne, feasible, tangent, solutions, ?_, fun t => ⟨ambient t, constrained t⟩,
    ?_, onCurve, (feasible 0).mpr (by simp), ?_⟩
  · intro a b h
    simpa [multiplier] using DFunLike.congr_fun h (pt 0 1)
  · intro t ht
    constructor
    · rw [ambient, neg_div]
      exact neg_neg_of_pos (by positivity)
    · intro γ
      rw [constrained]
      positivity
  · intro z hz hn
    have hy := (feasible z).mp hz
    have hx : X z ≠ 0 := by
      intro h
      apply hn
      apply coords <;> simp [hy, h]
    have he : z = pt (X z) ((X z)^2) := coords rfl hy
    calc
      f 0 = 0 := by simp [f]
      _ < 3*(X z)^2 / 4 := by positivity
      _ = f z := (onCurve (X z)).symm.trans (congrArg f he.symm)

end FourVolumeAnalysis.AN02.Curved
