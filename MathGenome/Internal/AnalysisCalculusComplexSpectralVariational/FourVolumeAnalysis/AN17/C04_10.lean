import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Green
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_09
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact

open Set
namespace FourVolumeAnalysis.AN17

local notation "J" => Icc (0 : ℝ) 1
local notation "X" => C(J, ℝ)

private lemma compactFamily (M : ℝ) (hM : 0 ≤ M) :
    IsCompact {u : X | LipschitzWith ⟨M,hM⟩ u ∧ ∀ t : J, |u t| ≤ M / 8} := by
  let K : NNReal := ⟨M,hM⟩
  let S := {u : X | LipschitzWith K u ∧ ∀ t : J, |u t| ≤ M / 8}
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · have e : ContinuousMap.toFun '' S =
        (univ.pi fun _ : J => Icc (-(M/8)) (M/8)) ∩ {g : J → ℝ | LipschitzWith K g} := by
      ext g
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨fun t _ => abs_le.mp (hu.2 t), hu.1⟩
      · rintro ⟨hg, hL⟩
        change LipschitzWith K g at hL
        exact ⟨⟨g, hL.continuous⟩, ⟨hL, fun t => abs_le.mpr (hg t trivial)⟩, rfl⟩
    rw [e]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_setOfPred_lipschitzWith K)
  · exact (LipschitzWith.uniformEquicontinuous (fun u : S => ⇑u.val) K
      (fun u => u.property.1)).equicontinuous

theorem dirichlet :
  ∀ f : J × ℝ → ℝ, Continuous f → ∀ M : ℝ, (∀ p, |f p| ≤ M) →
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u J ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ t : J, -derivWithin (derivWithin u J) J t = f (t, u t)) ∧
      ∀ t ∈ J, |u t| ≤ M / 8 := by
  intro f hf M hm
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hp : Continuous p := continuous_projIcc
  have hM := (abs_nonneg _).trans (hm (p 0, 0))
  let h (u : X) (s : ℝ) := f (p s, u (p s))
  have hc (u : X) : ContinuousOn (h u) J :=
    (hf.comp (hp.prodMk (u.continuous.comp hp))).continuousOn
  have reg := fun u => green_regularity (h u) (hc u)
  have est := fun u => green_estimates (h u) (hc u) M (fun s _ => hm _)
  let T (u : X) : X := ⟨fun t => green (h u) t,
    continuousOn_iff_continuous_domRestrict.mp (reg u).1.continuousOn⟩
  have ct : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    let k (z : X × J) (s : ℝ) := min (z.2 : ℝ) s * (1 - max (z.2 : ℝ) s) * h z.1 s
    have ck : Continuous (Function.uncurry k) := by
      unfold Function.uncurry k h
      fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ck 0 1
  have compact : ∀ B : Set X, Bornology.IsBounded B → IsCompact (closure (T '' B)) := by
    intro B _
    have c := compactFamily M hM
    apply c.of_isClosed_subset isClosed_closure
    apply closure_minimal _ c.isClosed
    rintro _ ⟨u, _, rfl⟩
    refine ⟨LipschitzWith.of_dist_le_mul ?_, fun t => (est u).1 t t.property⟩
    intro t s
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact (est u).2 t t.property s s.property
  have scaled : Bornology.IsBounded
      {u : X | ∃ t : ℝ, t ∈ J ∧ u = t • T u} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M / 8, ?_⟩
    rintro u ⟨t, ht, e⟩
    have b : ‖T u‖ ≤ M / 8 := by
      apply ((T u).norm_le (by positivity)).mpr
      intro s
      rw [Real.norm_eq_abs]
      exact (est u).1 s s.property
    calc
      ‖u‖ = ‖t • T u‖ := congrArg norm e
      _ = t * ‖T u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ ‖T u‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ ≤ _ := b
  obtain ⟨u, hu⟩ := schaefer ℝ X T ct compact scaled
  obtain ⟨smooth, left, right, eq⟩ := reg u
  refine ⟨green (h u), smooth, left, right, ?_, (est u).1⟩
  intro t
  rw [eq t t.property]
  have fixed : green (h u) t = u t := DFunLike.congr_fun hu t
  rw [fixed]
  simp [h, p, projIcc_of_mem zero_le_one t.property]

end FourVolumeAnalysis.AN17
