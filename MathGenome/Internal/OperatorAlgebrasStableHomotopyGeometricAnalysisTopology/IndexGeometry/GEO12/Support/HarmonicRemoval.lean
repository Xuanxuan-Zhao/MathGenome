import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RemovalPolar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RemovalFlux
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RemovalRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HarmonicRemoval
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.HarmonicDisk

variable {N : Manifold} (h : RiemannianMetric N) {u : Plane → N} {c : Plane} {r : ℝ}

lemma halfBall_subset {x : Plane} (hx : dist x c < r / 2) :
    ball x (dist x c / 2) ⊆ ball c r \ {c} := by
  intro y hy
  rw [mem_ball] at hy
  have hd : 0 ≤ dist x c := dist_nonneg
  refine ⟨mem_ball.mpr ((dist_triangle y x c).trans_lt (by linarith)), ?_⟩
  rintro (rfl : y = c)
  rw [dist_comm] at hy
  have : 0 ≤ dist x y := dist_nonneg
  linarith

/-- The moving disks avoid the centre, even for the limiting radius zero. -/
lemma halfBall_integral {f : Plane → ℝ} (hr : 0 < r)
    (hi : IntegrableOn f (ball c r \ {c})) :
    Tendsto (fun x => ∫ y in ball x (dist x c / 2), f y) (𝓝 c) (𝓝 0) := by
  let μ := volume.restrict (ball c r \ {c})
  let F := fun x : Plane => (ball x (dist x c / 2)).indicator f
  have hfi : Integrable f μ := hi
  have ht : Tendsto (fun x => ∫ y, F x y ∂μ) (𝓝 c) (𝓝 (∫ _ : Plane, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    · exact Eventually.of_forall fun _ => hfi.aestronglyMeasurable.indicator measurableSet_ball
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _
    · exact hfi.norm
    · filter_upwards [ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton c))]
        with y hy
      have hd := dist_pos.mpr (show y ≠ c from hy.2)
      apply tendsto_const_nhds.congr'
      filter_upwards [ball_mem_nhds c (half_pos hd)] with x hx
      symm
      apply indicator_of_notMem
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle y x c]
  simp only [integral_zero] at ht
  apply ht.congr'
  filter_upwards [ball_mem_nhds c (half_pos hr)] with x hx
  unfold F μ
  rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr (halfBall_subset (mem_ball.mp hx))]

/-- Small energy on disks of half the distance to the puncture gives uniform
smallness of the scale-invariant gradient near the puncture. -/
theorem scaledGradient [CompactSpace N] (hr : 0 < r)
    (hs : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u (ball c r \ {c}))
    (he : ∀ x ∈ ball c r \ {c}, tension h u x = 0)
    (hi : IntegrableOn (density h u) (ball c r \ {c})) :
    Tendsto (fun x => dist x c * Real.sqrt (2 * density h u x)) (𝓝[≠] c) (𝓝 0) := by
  obtain ⟨ε,C,hε,_,hg⟩ := gradientEstimate h
  have ht := (halfBall_integral hr hi).mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
  have hl := ht.sqrt.const_mul (2*C)
  rw [Real.sqrt_zero, mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c (half_pos hr)), self_mem_nhdsWithin]
    with x hx hxc hne
  have hd := half_pos (dist_pos.mpr (show x ≠ c from hne))
  have sub := halfBall_subset (mem_ball.mp hxc)
  have H := hg u x (dist x c / 2)
    ⟨hd, hs.mono sub, fun y hy => he y (sub hy), hi.mono_set sub, hx⟩ x
    (mem_ball_self (half_pos hd))
  linarith

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.Neck
open HarmonicDisk
variable {N : Manifold} (h : RiemannianMetric N) {v : Plane → N}

def fluxIntegral (v : Plane → N) (t : ℝ) :=
  ∫ θ in Icc (0 : ℝ) period, square h v 0 (pt t θ) - square h v 1 (pt t θ)

lemma fluxBound {t ε : ℝ}
    (hs : ∀ θ, Real.sqrt (2 * density h v (pt t θ)) ≤ ε) :
    ‖fluxIntegral h v t‖ ≤ ε^2 * period := by
  have hp : 0 ≤ period := by unfold period; positivity
  have hm : volume.real (Icc (0 : ℝ) period) = period := by
    simp [Real.volume_real_Icc_of_le hp]
  unfold fluxIntegral
  refine (norm_setIntegral_le_of_norm_le_const (C := ε^2) measure_Icc_lt_top ?_).trans
    (by rw [hm])
  intro θ _
  have hn (i : Fin 2) : 0 ≤ square h v i (pt t θ) := by
    unfold square
    by_cases hz : partialMap v i (pt t θ) = 0
    · simp [hz]
    exact (h.positive _ _ hz).le
  have hd := (Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (density_nonneg h v (pt t θ)))).ge
  have hb := hd.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs θ) 2)
  simp only [density, Fin.sum_univ_two] at hb
  rw [Real.norm_eq_abs, abs_le]
  have h0 := hn 0
  have h1 := hn 1
  unfold square at *
  constructor <;> linarith

theorem fluxZero {a : ℝ}
    (hc : ∀ s ∈ Ioi a, ∀ t ∈ Ioi a, fluxIntegral h v s = fluxIntegral h v t)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ θ,
      Real.sqrt (2 * density h v (pt t θ)) ≤ ε) :
    ∀ s ∈ Ioi a, fluxIntegral h v s = 0 := by
  intro s ha
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have ht : Tendsto (fun ε : ℝ => ε^2 * period) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.pow 2).mul_const period
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨t,ht,hb⟩ := ((eventually_gt_atTop a).and (hs ε hε)).exists
  rw [hc s ha t ht]
  exact fluxBound h hb

theorem smallTail {a : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ v (slab (Ioi a)))
    (hp : ∀ t ∈ Ioi a, Function.Periodic (fun θ => v (pt t θ)) period)
    (he : ∀ x ∈ slab (Ioi a), tension h v x = 0)
    (hc : ∀ s ∈ Ioi a, ∀ t ∈ Ioi a, fluxIntegral h v s = fluxIntegral h v t)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ θ,
      Real.sqrt (2 * density h v (pt t θ)) ≤ ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ b > a, Harmonic h v (Ici b) η := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((eventually_gt_atTop a).and (hs η hη))
  have sub : Ici b ⊆ Ioi a := fun t ht => (hb t ht).1
  have sub' := interior_subset.trans sub
  refine ⟨b,(hb b le_rfl).1,hu.mono (fun x hx => sub hx),fun t ht => hp t (sub ht),
    fun x hx => he x (sub' hx),fun t ht => fluxZero h hc hs t (sub' ht),?_⟩
  intro x hx
  have ht : x 0 ∈ interior (Ici b) := hx
  have H := (hb (x 0) (interior_subset ht)).2 (x 1)
  rwa [pt_eta] at H

/-- Pass the scale-invariant disk bound to all angles simultaneously. -/
lemma uniformTail {u : Plane → N} {c : Plane} {p : Plane → Plane} {a : ℝ}
    (hr : ∀ x : Plane, dist (p x) c = Real.exp (-(x 0)))
    (hd : ∀ x ∈ slab (Ioi a), Real.sqrt (2 * density h v x) =
      dist (p x) c * Real.sqrt (2 * density h u (p x)))
    (hg : Tendsto (fun x => dist x c * Real.sqrt (2 * density h u x)) (𝓝[≠] c) (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ θ, Real.sqrt (2 * density h v (pt t θ)) ≤ ε := by
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhdsWithin_iff.mp (hg.eventually (gt_mem_nhds hε))
  have ht := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  filter_upwards [eventually_gt_atTop a, ht.eventually (gt_mem_nhds hδ)] with t ha hb
  intro θ
  rw [hd _ (show pt t θ ∈ slab (Ioi a) from ha)]
  apply le_of_lt
  apply H
  refine ⟨mem_ball.mpr ?_, show p (pt t θ) ≠ c from dist_pos.mp ?_⟩ <;> rw [hr]
  · exact hb
  · exact Real.exp_pos _

lemma diskPower {u : Plane → N} {c : Plane} {p : Plane → Plane} {a b K γ : ℝ}
    (hr : ∀ x : Plane, dist (p x) c = Real.exp (-(x 0)))
    (hp : ∀ y ≠ c, ∃ x, p x = y)
    (hd : ∀ x ∈ slab (Ioi a), Real.sqrt (2 * density h v x) =
      dist (p x) c * Real.sqrt (2 * density h u (p x)))
    (hg : ∀ x : Plane, b ≤ x 0 →
      Real.sqrt (2 * density h v x) ≤ K * Real.exp (-γ * x 0)) :
    ∀ᶠ y in 𝓝[≠] c, Real.sqrt (2 * density h u y) ≤ K * dist y c ^ (γ - 1) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c (Real.exp_pos (-(max a b)))),
    self_mem_nhdsWithin] with y hy hn
  obtain ⟨x,rfl⟩ := hp y hn
  rw [mem_ball, hr, Real.exp_lt_exp, neg_lt_neg_iff, max_lt_iff] at hy
  have H := hg x hy.2.le
  rw [hd x hy.1, hr] at H
  rw [hr, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(x 0)))
  rw [mul_left_comm, ← Real.exp_add, show -(x 0) + -(x 0) * (γ - 1) = -γ * x 0 by ring]
  exact H

/-- The ODE estimate on the half-cylinder bounds angular energy. The unit
disk estimate then gives pointwise exponential decay with half the exponent.
The smallness bound controls the far endpoint in `Harmonic.halfDecay`. -/
theorem halfGradient [CompactSpace N] :
    ∃ η > (0 : ℝ), ∀ (u : Plane → N) (a : ℝ), Harmonic h u (Ici a) η →
      ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ x : Plane, a + 2 ≤ x 0 →
        Real.sqrt (2 * density h u x) ≤ K * Real.exp (-γ * x 0) := by
  obtain ⟨n,f,hf,_,hinj⟩ := Support.existsEuclideanEmbedding N
  obtain ⟨D,_,hD⟩ := Extrinsic.comparison N h n f hf hinj
  let e : Imm N n := ⟨f,hf,hinj⟩
  have comp : Comparable h e D := hD
  obtain ⟨δ,c,hδ,hc,ode⟩ := neckODE h e comp
  obtain ⟨ε,C,hε,hC,grad⟩ := gradientEstimate h
  have unit : GradientEstimate h ε C := by
    intro u x hx
    simpa using grad u x 1 hx x (mem_ball_self (by norm_num))
  have hp : 0 < period := by unfold period; positivity
  let η := min δ (Real.sqrt (ε / (4 * period)))
  have hη : 0 < η := by unfold η; positivity
  have small : 2 * (period * η^2) < ε := by
    have hsq := pow_le_pow_left₀ hη.le (min_le_right δ (Real.sqrt (ε / (4 * period)))) 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hsq
    linarith
  refine ⟨η,hη,?_⟩
  intro u a hu
  let L := max 1 (D^4)
  have hL : 0 ≤ L := by unfold L; positivity
  have hθ : ∀ t ∈ Ici a, theta h u t ≤ L * barrier a a c (theta h u a) 0 t := by
    intro t ht
    simpa [L,barrier] using hu.halfDecay hc comp (ode η hη.le (min_le_left _ _)) t ht
  let A := C * Real.sqrt (2 * L * Real.exp c) * Real.sqrt (theta h u a) * Real.exp (c/2 * a)
  refine ⟨A + 1,c/2,by unfold A; positivity,half_pos hc,?_⟩
  intro x hx
  have inside : Icc (x 0 - 1) (x 0 + 1) ⊆ interior (Ici a) := by
    rw [interior_Ici]
    intro t ht
    exact show a < t by linarith [ht.1]
  refine (hu.gradient small hC unit hc (theta_nonneg h u a) le_rfl hL hθ inside).trans ?_
  simp only [barrier, Real.sqrt_zero, zero_mul, add_zero]
  refine le_trans (b := A * Real.exp (-(c/2) * x 0)) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  rw [show -(c/2) * (x 0 - a) = c/2 * a + -(c/2) * x 0 by ring, Real.exp_add]
  unfold A
  simp only [mul_assoc, le_refl]

end IndexGeometry.GEO12.Neck

namespace IndexGeometry.GEO12.HarmonicDisk
open Neck

/-- A finite-energy harmonic map on a punctured disk has a smooth harmonic
extension to the disk (D03.03, first assertion). -/
theorem harmonicRemoval : removal := by
  intro N _ h u c r hr hs he hi
  obtain ⟨p,a,hd,hp,hs',hp',he',hd'⟩ := removalPolar N h u c r hr hs he
  obtain ⟨η,hη,H⟩ := halfGradient h
  obtain ⟨b,_,hb⟩ := smallTail h hs' hp' he' (removalFlux N h _ a hs' hp' he')
    (uniformTail h hd hd' (scaledGradient h hr hs he hi)) hη
  obtain ⟨K,γ,hK,hγ,hg⟩ := H _ b hb
  exact removalRegularity N h u c r hr hs he hi K γ hK hγ (diskPower h hd hp hd' hg)

end IndexGeometry.GEO12.HarmonicDisk
