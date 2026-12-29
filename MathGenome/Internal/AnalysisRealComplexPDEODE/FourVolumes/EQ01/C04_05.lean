import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C03_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HalfSpace
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HalfUnique
import MathGenome.Internal.LinearPDE.P201.Potential.BallGreen

open Metric Set MeasureTheory Filter P201 P201Specs.Elliptic.HalfSpaceLift
open scoped Topology
namespace FourVolumes.EQ01.C04_05

theorem ballExtension : Spec.ballExtension := by
  intro n hn R hR g
  obtain ⟨_, _, h⟩ := C03_04.dirichlet (by omega : 1 ≤ n) ℝ 0 R hR
  obtain ⟨u, hu, _, huniq, _, hrep⟩ := h g
  exact ⟨u, hu, fun x hx => ⟨(BallPoisson.poisson_harmonic hn 0 R hR g).1 x hx,
    hrep hn x hx⟩, huniq⟩

open P201.BallGreen in
theorem inversion : Spec.inversion := by
  refine ⟨BallGreen.distribution, boundary_zero, smooth, correction_harmonic,
    normal_derivative, center, ?_⟩
  intro n hn R hR x hx hx0
  have ho := imagePoint_outside hR (by simpa [mem_ball] using hx : ‖x‖ < R) hx0
  refine ⟨ho, ?_⟩
  intro y hy
  have hne : y ≠ imagePoint R x := by
    have hle : ‖y‖ ≤ R := by simpa [mem_closedBall] using hy
    exact fun e => (not_le.mpr ho) (e ▸ hle)
  unfold P201Specs.BallGreen.kernel
  rw [sub_zero, sub_zero, correction_radius_image hR hx0,
    show ‖x‖ * ‖y-imagePoint R x‖ / R = (‖x‖ / R) * ‖y-imagePoint R x‖ by ring,
    profile_scale_all hn (div_pos (norm_pos_iff.mpr hx0) hR)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
    ← inv_pow, inv_div]
  have hlog : Real.log (R / ‖x‖) = -Real.log (‖x‖ / R) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog, show -(1 / (2 * Real.pi)) * Real.log (‖x‖ / R) =
    -Real.log (‖x‖ / R) / (2 * Real.pi) by ring]
  rfl

open P201.Elliptic.HalfSpaceLift in
theorem halfExtension : Spec.halfExtension := by
  refine ⟨HalfSpace.reflection, HalfSpace.mass, HalfSpace.dirichlet, ?_⟩
  intro m hm g v hv hl hb ht
  obtain ⟨M, hM⟩ := hb
  obtain ⟨hu, hd, he, ha⟩ := HalfSpace.dirichlet hm g
  let u := HalfSpace.Spec.extension g
  let U : Domain (m+1) := ⟨openHalfSpace m, isOpen_openHalfSpace m⟩
  have hw := (MeanValues.harmonic_bridge U (v - u)).mpr
    (((MeanValues.harmonic_bridge U v).mp ⟨hv, hl⟩).sub
      ((MeanValues.harmonic_bridge U u).mp ⟨hd, he⟩))
  have bound : ∀ p ∈ openHalfSpace m, |(v-u) p| ≤ M + ‖g‖ := by
    intro p hp
    rw [Pi.sub_apply, ← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (by simpa using hM p hp) (hu p hp).2)
  have trace : ∀ p : Space (m+1), p (Fin.last m) = 0 →
      Tendsto (v-u) (𝓝[openHalfSpace m] p) (𝓝 0) := by
    intro p hp
    have eq : point (horizontal p) 0 = p := by
      rw [← show height p = 0 from hp, point_horizontal_height]
    have h := (ht (horizontal p)).sub (ha (horizontal p))
    rw [eq, sub_self] at h
    exact h
  intro p hp
  exact sub_eq_zero.mp (HalfUnique.uniqueness (by omega : 2 ≤ m+1) (Fin.last m)
    (v-u) hw.1 hw.2 ⟨_, bound⟩ trace p hp)

theorem complexBallExtension : Spec.complexBallExtension := by
  intro n hn R hR g
  obtain ⟨_, _, h⟩ := C03_04.dirichlet (by omega : 1 ≤ n) ℂ 0 R hR
  obtain ⟨u, hu, _, huniq, _, hrep⟩ := h g
  exact ⟨u, hu, fun x hx => ⟨(BallPoisson.poisson_harmonic hn 0 R hR g).1 x hx,
    hrep hn x hx⟩, huniq⟩

open HalfSpace.Spec P201.Elliptic.HalfSpaceLift in
theorem complexHalfExtension : Spec.complexHalfExtension := by
  intro m hm g
  let U : Domain (m+1) := ⟨openHalfSpace m, isOpen_openHalfSpace m⟩
  let data := fun L : ℂ →L[ℝ] ℝ => BoundedContinuousFunction.comp L L.lipschitz g
  let f := fun L : ℂ →L[ℝ] ℝ => extension (data L)
  have harm (L : ℂ →L[ℝ] ℝ) : InnerProductSpace.HarmonicOnNhd (f L) (openHalfSpace m) := by
    obtain ⟨_, hd, hl, _⟩ := HalfSpace.dirichlet hm (data L)
    exact (MeanValues.harmonic_bridge U (f L)).mp ⟨hd, hl⟩
  let J : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  let u := fun p => Complex.ofRealCLM (f Complex.reCLM p) + J (f Complex.imCLM p)
  have hu : MeanValues.IsHarmonic U u := (MeanValues.harmonic_bridge U u).mpr
    (((harm Complex.reCLM).comp_CLM Complex.ofRealCLM).add ((harm Complex.imCLM).comp_CLM J))
  have combine (z : ℂ) : Complex.ofRealCLM (Complex.reCLM z) + J (Complex.imCLM z) = z :=
    Complex.re_add_im z
  have hi (p) (hp : p ∈ openHalfSpace m) :
      Integrable (fun y => density p y • g y) volume :=
    (HalfSpace.mass hm p hp).2.1.smul_bdd ‖g‖ g.continuous.aestronglyMeasurable
      (Eventually.of_forall g.norm_coe_le_norm)
  have rep (p) (hp : p ∈ openHalfSpace m) : u p = ∫ y, density p y • g y := by
    have proj (L : ℂ →L[ℝ] ℝ) : f L p = L (∫ y, density p y • g y) := by
      rw [← L.integral_comp_comm (hi p hp)]
      simp only [map_smul]
      rfl
    unfold u
    rw [proj, proj, combine]
  refine ⟨u, fun p hp => ⟨hi p hp, rep p hp⟩, ?_, hu.1, hu.2, ?_, ?_⟩
  · intro p hp
    obtain ⟨pos, hint, massOne⟩ := HalfSpace.mass hm p hp
    rw [rep p hp]
    calc
      _ ≤ ∫ y, density p y * ‖g‖ := by
        apply norm_integral_le_of_norm_le (hint.mul_const _)
        filter_upwards [] with y
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pos y)]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) (pos y).le
      _ = _ := by rw [integral_mul_const, massOne, one_mul]
  · intro a
    have ht (L : ℂ →L[ℝ] ℝ) :
        Tendsto (f L) (𝓝[openHalfSpace m] (point a 0)) (𝓝 (L (g a))) :=
      (HalfSpace.dirichlet hm (data L)).2.2.2 a
    rw [← combine (g a)]
    exact (Complex.ofRealCLM.continuous.continuousAt.tendsto.comp (ht Complex.reCLM)).add
      (J.continuous.continuousAt.tendsto.comp (ht Complex.imCLM))
  · rintro v hd hl ⟨M, hM⟩ ht p hp
    have eq (L : ℂ →L[ℝ] ℝ) : L (v p) = f L p := by
      have hv := (MeanValues.harmonic_bridge U (L ∘ v)).mpr
        (((MeanValues.harmonic_bridge U v).mp ⟨hd, hl⟩).comp_CLM L)
      refine halfExtension.2.2.2 hm (data L) (L ∘ v) hv.1 hv.2 ⟨‖L‖ * M, ?_⟩ ?_ hp
      · intro q hq
        exact (L.le_opNorm (v q)).trans (mul_le_mul_of_nonneg_left (hM q hq) (norm_nonneg L))
      · intro a
        exact L.continuous.continuousAt.tendsto.comp (ht a)
    unfold u
    rw [← eq, ← eq, combine]

end FourVolumes.EQ01.C04_05
