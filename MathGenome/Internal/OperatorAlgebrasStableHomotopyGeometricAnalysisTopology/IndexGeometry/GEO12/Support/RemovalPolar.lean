import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RemovalPolar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter
namespace IndexGeometry.GEO12.HarmonicDisk
open Neck Geometry
namespace Polar
private def e (i : Fin 2) : Plane := EuclideanSpace.single i 1
private def A (x : Plane) := Real.exp (-(x 0)) * Real.cos (x 1)
private def B (x : Plane) := Real.exp (-(x 0)) * Real.sin (x 1)
def polarMap (c x : Plane) := c + (A x • e 0 + B x • e 1)

private lemma sq (x : Plane) : A x ^ 2 + B x ^ 2 = Real.exp (-(x 0)) ^ 2 := by
  unfold A B
  rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos _ ^ 2), Real.sin_sq_add_cos_sq, mul_one]

lemma radius (c x : Plane) : dist (polarMap c x) c = Real.exp (-(x 0)) := by
  rw [dist_eq_norm, polarMap, add_sub_cancel_left]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, e] using sq x

lemma onto (c y : Plane) (hy : y ≠ c) : ∃ x, polarMap c x = y := by
  let z : ℂ := ⟨(y-c) 0, (y-c) 1⟩
  have hz : z ≠ 0 := by
    intro h
    apply hy
    apply sub_eq_zero.mp
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  refine ⟨pt (-Real.log ‖z‖) z.arg, ?_⟩
  have ha : A (pt (-Real.log ‖z‖) z.arg) = (y-c) 0 := by
    change Real.exp (- -Real.log ‖z‖) * Real.cos z.arg = z.re
    rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hz), Complex.norm_mul_cos_arg]
  have hb : B (pt (-Real.log ‖z‖) z.arg) = (y-c) 1 := by
    change Real.exp (- -Real.log ‖z‖) * Real.sin z.arg = z.im
    rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hz), Complex.norm_mul_sin_arg]
  rw [polarMap, ha, hb]
  ext i
  fin_cases i <;> simp [e]

private def pr (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i

lemma smooth (c : Plane) : ContDiff ℝ ∞ (polarMap c) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun x : Plane => x i) := (pr i).contDiff
  exact contDiff_const.add ((((h 0).neg.exp.mul (h 1).cos).smul contDiff_const).add
    (((h 0).neg.exp.mul (h 1).sin).smul contDiff_const))

private lemma dA (x : Plane) : HasFDerivAt A ((-A x) • pr 0 + (-B x) • pr 1) x := by
  convert ((pr 0).hasFDerivAt (x := x)).neg.exp.mul (pr 1).hasFDerivAt.cos using 1
  · rfl
  change _ = Real.exp (-(x 0)) • (-Real.sin (x 1) • pr 1) +
    Real.cos (x 1) • (Real.exp (-(x 0)) • -pr 0)
  unfold A B
  module

private lemma dB (x : Plane) : HasFDerivAt B ((-B x) • pr 0 + A x • pr 1) x := by
  convert ((pr 0).hasFDerivAt (x := x)).neg.exp.mul (pr 1).hasFDerivAt.sin using 1
  · rfl
  change _ = Real.exp (-(x 0)) • (Real.cos (x 1) • pr 1) +
    Real.sin (x 1) • (Real.exp (-(x 0)) • -pr 0)
  unfold A B
  module

private lemma columns (c x : Plane) :
    fderiv ℝ (polarMap c) x (e 0) = (-A x) • e 0 + (-B x) • e 1 ∧
    fderiv ℝ (polarMap c) x (e 1) = (-B x) • e 0 + A x • e 1 := by
  have hp := (hasFDerivAt_const (𝕜 := ℝ) c x).add (((dA x).smul_const (e 0)).add
    ((dB x).smul_const (e 1)))
  unfold polarMap
  erw [hp.fderiv]
  simp [pr, e]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
private def lap (F : Plane → V) (x : Plane) :=
  fderiv ℝ (fun y => fderiv ℝ F y (e 0)) x (e 0) +
  fderiv ℝ (fun y => fderiv ℝ F y (e 1)) x (e 1)

private lemma lap_polar (c x : Plane) : lap (polarMap c) x = 0 := by
  have h0 : (fun y => fderiv ℝ (polarMap c) y (e 0)) =
      fun y => (-A y) • e 0 + (-B y) • e 1 := funext fun y => (columns c y).1
  have h1 : (fun y => fderiv ℝ (polarMap c) y (e 1)) =
      fun y => (-B y) • e 0 + A y • e 1 := funext fun y => (columns c y).2
  unfold lap
  rw [h0, h1]
  have ha := ((dA x).neg.smul_const (e 0)).add ((dB x).neg.smul_const (e 1))
  have hb := ((dB x).neg.smul_const (e 0)).add ((dA x).smul_const (e 1))
  erw [ha.fderiv, hb.fderiv]
  simp [pr, e]
  module

private lemma second (F : Plane → V) (x : Plane) (hf : ContDiffAt ℝ ∞ F x) (v : Plane) :
    DifferentiableAt ℝ (fun y => fderiv ℝ F y v) x :=
  ((hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
    contDiffAt_const).differentiableAt (by simp)

private lemma chain (F : Plane → V) (c x : Plane)
    (hf : ContDiffAt ℝ ∞ F (polarMap c x)) (v : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (F ∘ polarMap c) y v) x v =
    fderiv ℝ F (polarMap c x) (fderiv ℝ (fun y => fderiv ℝ (polarMap c) y v) x v) +
    fderiv ℝ (fderiv ℝ F) (polarMap c x) (fderiv ℝ (polarMap c) x v)
      (fderiv ℝ (polarMap c) x v) := by
  have hp := (smooth c).differentiable (by simp)
  have he : (fun y => fderiv ℝ (F ∘ polarMap c) y v) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ F ∘ polarMap c) y (fderiv ℝ (polarMap c) y v) := by
    filter_upwards [((smooth c).continuous.continuousAt (x := x)).eventually
      ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y hy
    rw [fderiv_comp y (hy.differentiableAt (by simp)) (hp y)]
    rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (polarMap c x) :=
    (hf.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt (by simp)
  rw [he.fderiv_eq, ((hd.hasFDerivAt.comp x (hp x).hasFDerivAt).clm_apply
    (second _ _ (smooth c).contDiffAt v).hasFDerivAt).fderiv]
  rfl

private lemma lap_eq (F : Plane → V) (x : Plane) (hf : ContDiffAt ℝ ∞ F x) (v : Plane) :
    fderiv ℝ (fun y => fderiv ℝ F y v) x v = fderiv ℝ (fderiv ℝ F) x v v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hf.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt (by simp)
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

private lemma lap_comp (F : Plane → V) (c x : Plane)
    (hf : ContDiffAt ℝ ∞ F (polarMap c x)) :
    lap (F ∘ polarMap c) x = Real.exp (-(x 0)) ^ 2 • lap F (polarMap c x) := by
  unfold lap
  rw [chain F c x hf, chain F c x hf, add_add_add_comm, ← map_add,
    show fderiv ℝ (fun y => fderiv ℝ (polarMap c) y (e 0)) x (e 0) +
      fderiv ℝ (fun y => fderiv ℝ (polarMap c) y (e 1)) x (e 1) = 0 from lap_polar c x,
    map_zero, zero_add, lap_eq F _ hf, lap_eq F _ hf, (columns c x).1, (columns c x).2, ← sq]
  simp only [map_add, map_smul, add_apply, smul_apply]
  module

variable {N : Manifold} {u : Plane → N} {c x : Plane}

private lemma trace_pull {W : Type} [AddCommGroup W] [Module ℝ W]
    (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u (polarMap c x))
    (Q : Tangent N (u (polarMap c x)) →ₗ[ℝ] Tangent N (u (polarMap c x)) →ₗ[ℝ] W) :
    (∑ i, Q (partialMap (u ∘ polarMap c) i x) (partialMap (u ∘ polarMap c) i x)) =
    Real.exp (-(x 0)) ^ 2 •
      ∑ i, Q (partialMap u i (polarMap c x)) (partialMap u i (polarMap c x)) := by
  have he := mfderiv_comp x (hu.mdifferentiableAt (by simp))
    (((smooth c).contMDiff x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  let L : Plane →L[ℝ] Tangent N (u (polarMap c x)) :=
    (mfderiv 𝓘(ℝ, Plane) N.model u (polarMap c x)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (polarMap c x)).symm.toContinuousLinearMap
  have col (i : Fin 2) : partialMap (u ∘ polarMap c) i x =
      L (fderiv ℝ (polarMap c) x (e i)) :=
    DFunLike.congr_fun he (e i)
  simp only [col, Fin.sum_univ_two,
    (columns c x).1, (columns c x).2, ← sq, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply]
  have hl (i : Fin 2) : partialMap u i (polarMap c x) = L (e i) := rfl
  rw [hl, hl]
  module

lemma scale (h : RiemannianMetric N)
    (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u (polarMap c x)) :
    Real.sqrt (2 * density h (u ∘ polarMap c) x) =
    dist (polarMap c x) c * Real.sqrt (2 * density h u (polarMap c x)) := by
  unfold density
  simp only [Function.comp_apply, trace_pull hu (h.g (u (polarMap c x))), smul_eq_mul, radius]
  rw [show ∀ a b : ℝ, 2 * (a * b / 2) = a * (2 * (b / 2)) by intros; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

private def invChart (a : N) : Model N →L[ℝ] Tangent N a :=
  ((mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) a).inverse).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt N.model a a)).symm.toContinuousLinearMap

private lemma tension_chart (h : RiemannianMetric N)
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u y)
    (Q : Tangent N (u x) →ₗ[ℝ] Tangent N (u x) →ₗ[ℝ] Tangent N (u x))
    (hq : ∀ v, Q v v = leviCivita h (Geometry.extend (u x) v) (u x) v) :
    tension h u x = invChart (u x) (lap (extChartAt N.model (u x) ∘ u) x) +
      ∑ i, Q (partialMap u i x) (partialMap u i x) := by
  let a := u x
  have he (i : Fin 2) : (fun y => components a (u y) (partialMap u i y)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (extChartAt N.model a ∘ u) y (e i) := by
    filter_upwards [hu, hu.self_of_nhds.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := N.model) a).mem_nhds (mem_extChartAt_source a))] with y hy ha
    have hc : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) (u y) :=
      contMDiffAt_extChartAt' (by simpa using ha)
    have hd := mfderiv_comp y (hc.mdifferentiableAt (by simp)) (hy.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact (DFunLike.congr_fun hd (e i)).symm
  unfold tension
  dsimp only
  rw [Finset.sum_add_distrib, Fin.sum_univ_two, (he 0).fderiv_eq, (he 1).fderiv_eq,
    lap, map_add]
  simp only [hq]
  rfl

private lemma harmonic_aux (h : RiemannianMetric N)
    (hu : ∀ᶠ y in 𝓝 (polarMap c x), ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u y)
    (ht : tension h u (polarMap c x) = 0)
    (Q : Tangent N (u (polarMap c x)) →ₗ[ℝ] Tangent N (u (polarMap c x)) →ₗ[ℝ]
      Tangent N (u (polarMap c x)))
    (hq : ∀ v, Q v v = leviCivita h (Geometry.extend (u (polarMap c x)) v) (u (polarMap c x)) v) :
    tension h (u ∘ polarMap c) x = 0 := by
  have hv : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ (u ∘ polarMap c) y := by
    filter_upwards [(smooth c).continuous.continuousAt.eventually hu] with y hy
    exact hy.comp y ((smooth c).contMDiff y)
  have hc : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞
      (extChartAt N.model (u (polarMap c x))) (u (polarMap c x)) := contMDiffAt_extChartAt
  have hf := (hc.comp _ hu.self_of_nhds).contDiffAt
  rw [tension_chart h hu Q hq] at ht
  rw [tension_chart h hv Q hq, trace_pull hu.self_of_nhds Q, ← Function.comp_assoc, Function.comp_apply,
    lap_comp _ c x hf, map_smul, ← smul_add, ht, smul_zero]

open Transport Atlas
open P202.Geometry.ConnectionForms (pointDerivative pointDerivative_congr section_add_apply section_smul_apply
  pointDerivative_add_section pointDerivative_smul_section)
open SmoothManifolds.BundleOperationsData

private lemma rep (a : N) (v : Tangent N a) :
    ∃ S, Germ (Geometry.extend a v) S a :=
  (smooth_iff (isOpen_extChartAt_source a) _).mp (Native.extend_smooth a v) a
    (mem_extChartAt_source a)

private lemma pd (h : RiemannianMetric N) (a : N) (v w : Tangent N a)
    {S} (hs : Germ (Geometry.extend a v) S a) :
    tangentEquiv N a (leviCivita h (Geometry.extend a v) a w) =
    pointDerivative (connection h) S.val a (tangentEquiv N a w) := by
  rw [← pointDerivative_eq h (isOpen_extChartAt_source a) (Native.extend_smooth a v)
    (mem_extChartAt_source a)]
  exact DFunLike.congr_fun (pointDerivative_congr (TB N) (connection h) S.val
      (field (Geometry.extend a v)) a ⟨S, Eventually.of_forall fun _ => rfl⟩ hs).symm _

set_option maxHeartbeats 1200000 in
private def symbol (h : RiemannianMetric N) (a : N) :
    Tangent N a →ₗ[ℝ] Tangent N a →ₗ[ℝ] Tangent N a where
  toFun v := {
    toFun := leviCivita h (Geometry.extend a v) a
    map_add' w z := by
      obtain ⟨S, hs⟩ := rep a v
      apply (tangentEquiv N a).injective
      rw [map_add, pd h a v _ hs, pd h a v _ hs, pd h a v _ hs, map_add, map_add]
    map_smul' r w := by
      obtain ⟨S, hs⟩ := rep a v
      apply (tangentEquiv N a).injective
      rw [RingHom.id_apply, map_smul, pd h a v _ hs, pd h a v _ hs, map_smul, map_smul] }
  map_add' v w := by
    obtain ⟨S, hs⟩ := rep a v
    obtain ⟨T, ht⟩ := rep a w
    have he : Germ (Geometry.extend a (v+w)) (S+T) a := by
      filter_upwards [hs,ht] with y hy hz
      rw [section_add_apply, hy, hz]
      unfold field Geometry.extend components
      erw [map_add, map_add, map_add]
    apply LinearMap.ext
    intro z
    change leviCivita h (Geometry.extend a (v+w)) a z =
      leviCivita h (Geometry.extend a v) a z + leviCivita h (Geometry.extend a w) a z
    apply (tangentEquiv N a).injective
    rw [map_add, pd h a _ _ he, pd h a _ _ hs, pd h a _ _ ht, pointDerivative_add_section (TB N)]
  map_smul' r v := by
    obtain ⟨S, hs⟩ := rep a v
    have he : Germ (Geometry.extend a (r • v)) (r • S) a := by
      filter_upwards [hs] with y hy
      rw [section_smul_apply, hy]
      unfold field Geometry.extend components
      erw [map_smul, map_smul, map_smul]
    apply LinearMap.ext
    intro z
    change leviCivita h (Geometry.extend a (r • v)) a z = r • leviCivita h (Geometry.extend a v) a z
    apply (tangentEquiv N a).injective
    rw [map_smul, pd h a _ _ he, pd h a _ _ hs, pointDerivative_smul_section (TB N)]

end Polar
open Polar

theorem removalPolar : Specs.IndexGeometry.GEO12.HarmonicDisk.removalPolar := by
  intro N _ h u c r hr hu ht
  have hm : MapsTo (polarMap c) (slab (Ioi (-Real.log r))) (ball c r \ {c}) := by
    intro x hx
    change -Real.log r < x 0 at hx
    refine ⟨?_, ?_⟩
    · rw [mem_ball, radius]
      exact (Real.exp_lt_exp.mpr (neg_lt.mp hx)).trans_eq (Real.exp_log hr)
    · exact dist_pos.mp ((radius c x).symm ▸ Real.exp_pos _)
  have ho : IsOpen (ball c r \ {c}) := isOpen_ball.sdiff isClosed_singleton
  have hs (y) (hy : y ∈ ball c r \ {c}) := (hu y hy).contMDiffAt (ho.mem_nhds hy)
  refine ⟨polarMap c, -Real.log r, radius c, onto c, hu.comp (smooth c).contMDiff.contMDiffOn hm,
    ?_, ?_, fun x hx => scale h (hs _ (hm hx))⟩
  · intro t _ θ
    simp [polarMap, A, B, pt, period, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro x hx
    exact harmonic_aux h (by filter_upwards [ho.mem_nhds (hm hx)] with y hy using hs y hy) (ht _ (hm hx))
      (symbol h _) (fun _ => rfl)

end IndexGeometry.GEO12.HarmonicDisk
