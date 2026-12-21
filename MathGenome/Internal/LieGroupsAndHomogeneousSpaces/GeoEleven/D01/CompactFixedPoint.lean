import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CompactFixedPoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HadamardDistanceHessian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HopfRinow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set MeasureTheory
open scoped ContDiff Manifold
open Specs.GeoEleven.CompactFixedPoint
open Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.LengthDistance
open Specs.AN06.Groups.Haar (compactHaar_expected)

namespace GeoEleven.CompactFixedPoint

noncomputable section

local instance {Q : Type*} [TopologicalSpace Q] : MeasurableSpace Q := borel Q
local instance {Q : Type*} [TopologicalSpace Q] : BorelSpace Q := ⟨rfl⟩

private theorem quadraticChord {f : ℝ → ℝ} {k : ℝ}
    (hf : Differentiable ℝ f)
    (h₂ : ∀ s : ℝ, ∃ a : ℝ, HasDerivAt (deriv f) a s ∧ k ≤ a)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    f t ≤ (1 - t) * f 0 + t * f 1 - k * (t * (1 - t)) / 2 := by
  let F : ℝ → ℝ := fun s => f s - k * s ^ 2 / 2
  have hF' (s : ℝ) : HasDerivAt F (deriv f s - k * s) s := by
    convert (hf s).hasDerivAt.sub ((((hasDerivAt_id s).fun_pow 2).const_mul k).div_const 2) using 1
    all_goals simp [F, Pi.sub_def]
    ring
  have hF'd : deriv F = fun s => deriv f s - k * s :=
    funext fun s => (hF' s).deriv
  have hF₂ (s : ℝ) : ∃ a : ℝ, HasDerivAt (deriv F) (a - k) s ∧ k ≤ a := by
    obtain ⟨a, ha, hka⟩ := h₂ s
    refine ⟨a, ?_, hka⟩
    rw [hF'd]
    simpa only [Pi.sub_def, id_eq, mul_one] using ha.sub ((hasDerivAt_id s).const_mul k)
  have hconv : ConvexOn ℝ univ F :=
    convexOn_univ_of_deriv2_nonneg (fun s => (hF' s).differentiableAt)
      (fun s => let ⟨_, ha, _⟩ := hF₂ s; ha.differentiableAt)
      (fun s => by
        obtain ⟨a, ha, hka⟩ := hF₂ s
        change 0 ≤ deriv (deriv F) s
        rw [ha.deriv]
        exact sub_nonneg.mpr hka)
  have h := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, F] at h
  nlinarith only [h]

private theorem compactSublevels {Q M : Type*} [TopologicalSpace Q] [T2Space Q]
    [CompactSpace Q] [MetricSpace M] [ProperSpace M]
    {μ : Measure Q} [IsProbabilityMeasure μ] {b : Q → M} (hb : Continuous b)
    (o : M) (F : M → ℝ)
    (hF : ∀ x : M, F x = ∫ q, dist x (b q) ^ 2 / 2 ∂μ) (hc : Continuous F)
    (hint : ∀ x : M, Integrable (fun q => dist x (b q) ^ 2 / 2) μ)
    (c : ℝ) : IsCompact {x | F x ≤ c} := by
  obtain ⟨R, hR⟩ : BddAbove (range fun q => dist o (b q)) :=
    (isCompact_range (continuous_const.dist hb)).bddAbove
  have hbound (q : Q) : dist o (b q) ≤ R := hR (mem_range_self q)
  have hclosed : IsClosed {x | F x ≤ c} := isClosed_le hc continuous_const
  refine (isCompact_closedBall o (R + |c| + 2)).of_isClosed_subset hclosed ?_
  intro x hx
  change F x ≤ c at hx
  rw [Metric.mem_closedBall]
  by_contra! hx'
  have hlow : ∀ q : Q, (|c| + 2) ^ 2 / 2 ≤ dist x (b q) ^ 2 / 2 := by
    intro q
    have htri := dist_triangle x (b q) o
    rw [dist_comm (b q) o] at htri
    have hd : |c| + 2 ≤ dist x (b q) := by linarith [hbound q]
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ |c| + 2) dist_nonneg).2 hd
    linarith
  have hi := integral_mono (integrable_const ((|c| + 2) ^ 2 / 2)) (hint x) hlow
  rw [integral_const, probReal_univ, one_smul, ← hF] at hi
  nlinarith only [hx, hi, abs_nonneg c, le_abs_self c, sq_nonneg |c|]

set_option maxHeartbeats 1000000 in
theorem compactFixedPoint : compactFixedPointType := by
  intro E M Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g C hC R hR hK hcomp haction o
  obtain ⟨d, hdtop, hdist, hcompact⟩ :=
    ((HopfRinow.hopfRinow g C hC).2.mp hcomp)
  let _ : MetricSpace M := d.replaceTopology hdtop.symm
  have hdist' (x y : M) : dist x y = distanceDef g x y := hdist x y
  let _ : ProperSpace M := ⟨fun x r => hcompact _ Metric.isClosed_closedBall Metric.isBounded_closedBall⟩
  let μ : Measure Q := compactHaar_expected Q
  let _ : IsProbabilityMeasure μ := AN06.Groups.Haar.compactHaar_probability Q
  let B : M → Q → ℝ := fun x q => dist x (q • o) ^ 2 / 2
  let F : M → ℝ := fun x => ∫ q, B x q ∂μ
  have horbit : Continuous (fun q : Q => q • o) := continuous_id.smul continuous_const
  have hB (x : M) : Continuous (B x) :=
    ((continuous_const.dist horbit).pow 2).div_const 2
  have hint (x : M) : Integrable (B x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (hB x).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  have hcont : Continuous F := by
    have hunc : Continuous (Function.uncurry B) :=
      ((continuous_fst.dist (horbit.comp continuous_snd)).pow 2).div_const 2
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hunc isCompact_univ
  have hsub := compactSublevels horbit o F (fun _ => rfl) hcont hint
  have hiso (q : Q) (x y : M) : dist (q • x) (q • y) = dist x y := by
    obtain ⟨f, hf⟩ := haction q
    simpa only [← hdist', hf] using LengthDistance.distance_isometry g g f x y
  have hinv (q : Q) (x : M) : F (q • x) = F x := by
    calc
      F (q • x) = ∫ r, B (q • x) (q * r) ∂μ :=
        (C06.HaarProbability.compactHaar_measurePreserving_mul_left Q q).integral_comp
          (measurableEmbedding_mulLeft q) (B (q • x)) |>.symm
      _ = F x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun r => by simp only [B, mul_smul, hiso])
  have hchord (x y : M) :
      ∃ γ : ℝ → M, ∀ t ∈ Icc (0 : ℝ) 1,
        F (γ t) ≤ (1 - t) * F x + t * F y - dist x y ^ 2 * (t * (1 - t)) / 2 := by
    obtain ⟨γ, V, hgeo, h0, h1, _, hspeed, _⟩ :=
      HopfRinow.minimizingGeodesic g C hC hcomp x y
    have hvel (s : ℝ) : ∃ A, HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ s A ∧
        A ((tangentSpaceCastModel 𝓘(ℝ) s).symm 1) = V s := by
      obtain ⟨A, hA, hv⟩ := hgeo.1 s (mem_univ _)
      exact ⟨A, hasMFDerivWithinAt_univ.mp hA, hv⟩
    have hsq (s : ℝ) : g.inner (γ s) (V s) (V s) = dist x y ^ 2 := by
      obtain ⟨A, hA, hv⟩ := hvel s
      have hs := hspeed s
      change Real.sqrt (g.inner (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s ((tangentSpaceCastModel 𝓘(ℝ) s).symm 1))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s ((tangentSpaceCastModel 𝓘(ℝ) s).symm 1))) = distanceDef g x y at hs
      rw [hA.mfderiv, hv, ← hdist'] at hs
      rw [← hs, Real.sq_sqrt]
      by_cases hz : V s = 0
      · simp [hz]
      · exact (g.pos (γ s) (V s) hz).le
    refine ⟨γ, fun t ht => ?_⟩
    have hpt (q : Q) :
        B (γ t) q ≤ (1 - t) * B x q + t * B y q - dist x y ^ 2 * (t * (1 - t)) / 2 := by
      obtain ⟨hsmooth, hhess⟩ :=
        HadamardDistanceHessian.distanceHessian g C hC R hR hK hcomp (q • o)
      let f : ℝ → ℝ := fun s => (distanceDef g (q • o) (γ s)) ^ 2 / 2
      have hf (s : ℝ) : f s = B (γ s) q := by
        dsimp [f, B]
        rw [← hdist', dist_comm]
      have hfd : Differentiable ℝ f := by
        intro s
        obtain ⟨_, hA, _⟩ := hvel s
        exact ((hsmooth.mdifferentiableAt (by simp)).comp s hA.mdifferentiableAt).differentiableAt
      have hf₂ (s : ℝ) : ∃ a, HasDerivAt (deriv f) a s ∧ dist x y ^ 2 ≤ a := by
        obtain ⟨a, ha, hle, _⟩ := hhess γ V univ isOpen_univ hgeo s (mem_univ _)
        exact ⟨a, ha, (hsq s).symm.trans_le hle⟩
      simpa only [hf, h0, h1] using quadraticChord hfd hf₂ ht
    have hx := (hint x).const_mul (1 - t)
    have hy := (hint y).const_mul t
    have hc : Integrable (fun _ : Q => dist x y ^ 2 * (t * (1 - t)) / 2) μ :=
      integrable_const _
    have hi := integral_mono (hint (γ t)) ((hx.add hy).sub hc) hpt
    rw [integral_sub' (hx.add hy) hc, integral_add' hx hy, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul] at hi
    exact hi
  have hresults :
      Continuous F ∧ (∀ c : ℝ, IsCompact {x | F x ≤ c}) ∧ (∀ (q : Q) (x : M), F (q • x) = F x) ∧
        ∃ p, (∀ x, F p ≤ F x) ∧ (∀ x, (∀ y, F x ≤ F y) → x = p) ∧ ∀ q : Q, q • p = p := by
    refine ⟨hcont, hsub, hinv, ?_⟩
    obtain ⟨p, hp, hpmin⟩ := (hsub (F o)).exists_isMinOn ⟨o, le_refl (F o)⟩ hcont.continuousOn
    have hmin (x : M) : F p ≤ F x := by
      by_cases hx : F x ≤ F o
      · exact hpmin hx
      · exact le_trans hp (le_of_not_ge hx)
    have huniq (x : M) (hx : ∀ y, F x ≤ F y) : x = p := by
      by_contra hne
      have hd : 0 < dist x p := dist_pos.mpr hne
      have heq := le_antisymm (hx p) (hmin x)
      obtain ⟨γ, hγ⟩ := hchord x p
      have hb := hγ (1 / 2) (by norm_num)
      have hm := hmin (γ (1 / 2))
      rw [heq] at hb
      nlinarith only [hb, hm, sq_pos_of_pos hd]
    exact ⟨p, hmin, huniq, fun q => huniq (q • p) (fun y => (hinv q p).trans_le (hmin y))⟩
  simpa only [← hdist'] using hresults

end

end GeoEleven.CompactFixedPoint
