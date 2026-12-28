import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.NearOptimalMap
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Minimax
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_03
import Mathlib.Topology.Semicontinuity.Basic

namespace FourVolumeAnalysis.AN17

universe u v
variable {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X] [CompactSpace K]

theorem fixedBoundary_complete [CompleteSpace X] (B : Set K) (g : C(↥B, X)) :
    CompleteSpace (FixedBoundary B g) := by
  have hc : IsClosed {γ : C(K, X) | ∀ b : B, γ b = g b} :=
    by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_eq (continuous_eval_const (b : K)) continuous_const
  exact hc.completeSpace_coe


theorem continuous_maxEnergy [Nonempty K] {B : Set K} {g : C(↥B, X)} {J : X → ℝ}
    (hJ : Continuous J) :
    Continuous (maxEnergy (B := B) (g := g) J) := by
  let F : FixedBoundary B g → C(K, ℝ) := fun γ => (⟨J, hJ⟩ : C(X, ℝ)).comp γ.val
  have hF : Continuous F :=
    (ContinuousMap.continuous_postcomp (⟨J, hJ⟩ : C(X, ℝ))).comp continuous_subtype_val
  have bound (γ η : FixedBoundary B g) :
      maxEnergy J γ - maxEnergy J η ≤ dist (F γ) (F η) := by
    obtain ⟨q, hq⟩ := (maxEnergy_isGreatest hJ γ).1
    have hη : J (η.val q) ≤ maxEnergy J η := (maxEnergy_isGreatest hJ η).2 ⟨q, rfl⟩
    change J (γ.val q) = maxEnergy J γ at hq
    rw [← hq]
    refine (sub_le_sub_left hη _).trans ?_
    apply le_trans _ (ContinuousMap.dist_apply_le_dist (f := F γ) (g := F η) q)
    rw [Real.dist_eq]
    exact le_abs_self _
  refine Metric.continuous_iff.mpr fun γ ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp hF γ ε hε
  refine ⟨δ, hδ, fun η hη => lt_of_le_of_lt ?_ (hd η hη)⟩
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound η γ, (bound γ η).trans_eq (dist_comm _ _)⟩

theorem minimaxLevel_finite {B : Set K} {g : C(↥B, X)} {J : X → ℝ}
    (hJ : Continuous J) (hB : B.Nonempty)
    (hA : Nonempty (FixedBoundary B g)) :
    IsGLB (Set.range (maxEnergy (B := B) (g := g) J)) (minimaxLevel J B g) ∧
    ∀ b : B, J (g b) ≤ minimaxLevel J B g := by
  have hc := minimaxLevel_isGLB hJ hB hA
  refine ⟨hc, fun b => hc.2 ?_⟩
  let _ : Nonempty K := ⟨b.val⟩
  rintro _ ⟨γ, rfl⟩
  exact (maxEnergy_isGreatest hJ γ).2 ⟨b.val, congrArg J (γ.property b)⟩

theorem exists_nearOptimalMap [CompleteSpace X] {B : Set K} {g : C(↥B, X)} {J : X → ℝ}
    (hJ : Continuous J) (hB : B.Nonempty)
    (hA : Nonempty (FixedBoundary B g)) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : FixedBoundary B g, minimaxLevel J B g ≤ maxEnergy J γ ∧
      maxEnergy J γ ≤ minimaxLevel J B g + ε ∧
      ∀ η : FixedBoundary B g, maxEnergy J γ - ε * dist η γ ≤ maxEnergy J η := by
  let _ : Nonempty K := hB.to_subtype.map Subtype.val
  let _ := fixedBoundary_complete B g
  have hc := minimaxLevel_isGLB hJ hB hA
  obtain ⟨_, ⟨γ₀, rfl⟩, _, h₀⟩ := hc.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨γ, hγ, hs⟩ := ekeland (maxEnergy J)
    (continuous_maxEnergy hJ).lowerSemicontinuous ⟨_, hc.1⟩ ε hε γ₀
  refine ⟨γ, hc.1 ⟨γ, rfl⟩, hγ.trans h₀.le, fun η => ?_⟩
  by_cases he : η = γ
  · simp [he]
  exact (hs η he).le

end FourVolumeAnalysis.AN17
