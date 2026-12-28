import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Minimax

noncomputable section
namespace FourVolumeAnalysis.AN17

universe u v
variable {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X]

namespace Minimax

abbrev FixedBoundary (B : Set K) (g : C(↥B, X)) :=
  AN17.FixedBoundary B g

def maxEnergy {B : Set K} {g : C(↥B, X)} (J : X → ℝ) (γ : FixedBoundary B g) : ℝ :=
  AN17.maxEnergy J γ

def minimaxLevel (J : X → ℝ) (B : Set K) (g : C(↥B, X)) : ℝ :=
  AN17.minimaxLevel J B g

end Minimax

variable [CompactSpace K] {B : Set K} {g : C(↥B, X)}

theorem fixedBoundary_dist (γ η : FixedBoundary B g) :
    dist γ η = ⨆ q : K, dist (γ.val q) (η.val q) :=
  ContinuousMap.dist_eq_iSup (f := γ.val) (g := η.val)

variable {J : X → ℝ}

theorem maxEnergy_isGreatest [Nonempty K] (hJ : Continuous J) (γ : FixedBoundary B g) :
    IsGreatest (Set.range fun q => J (γ.val q)) (maxEnergy J γ) := by
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hJ.comp γ.val.continuous).continuousOn
  have hm : IsGreatest (Set.range fun t => J (γ.val t)) (J (γ.val q)) := by
    refine ⟨⟨q, rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hq (Set.mem_univ t)
  have he : maxEnergy J γ = J (γ.val q) := hm.csSup_eq
  rw [he]
  exact hm

theorem minimaxLevel_isGLB (hJ : Continuous J) (hB : B.Nonempty)
    (hA : Nonempty (FixedBoundary B g)) :
    IsGLB (Set.range (maxEnergy (B := B) (g := g) J)) (minimaxLevel J B g) := by
  obtain ⟨b, hb⟩ := hB
  let _ : Nonempty K := ⟨b⟩
  refine isGLB_csInf (Set.range_nonempty _) ?_
  refine ⟨J (g ⟨b, hb⟩), ?_⟩
  rintro _ ⟨γ, rfl⟩
  exact (maxEnergy_isGreatest hJ γ).2 ⟨b, congrArg J (γ.property ⟨b, hb⟩)⟩

end FourVolumeAnalysis.AN17
