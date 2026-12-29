import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DiskPrinciple
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Hull
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import Mathlib.Topology.Maps.Proper.Basic

open Metric Set
namespace FourVolumes.AN05

variable {n : ℕ} {D K : Set (Cn n)}

private theorem diskInHull {f : ℂ → Cn n} (hK : K ⊆ D) (hc : IsCompact K)
    (hf : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hb : MapsTo f (sphere 0 1) K) (hi : MapsTo f (closedBall 0 1) D) :
    MapsTo f (closedBall 0 1) (holomorphicHull D K) := by
  intro z hz
  refine ⟨hi hz, fun h hh => ?_⟩
  have dh := powerDifferentiable hh
  have hg : DiffContOnCl ℂ (h ∘ f) (ball 0 1) := by
    refine ⟨dh.comp hd (hi.mono_left ball_subset_closedBall), ?_⟩
    rw [closure_ball _ one_ne_zero]
    exact dh.continuousOn.comp hf hi
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg
  · rw [frontier_ball _ one_ne_zero]
    exact fun _ hw => (Hull.subset_hull hK hc (hb hw)).2 h hh
  · rwa [closure_ball _ one_ne_zero]

theorem diskPrinciple {F : unitInterval → ℂ → Cn n}
    (hD : IsHolomorphicallyConvex D) (hK : K ⊆ D) (hc : IsCompact K)
    (hf : Continuous (fun p : unitInterval × closedBall (0 : ℂ) 1 => F p.1 p.2))
    (hd : ∀ t, DifferentiableOn ℂ (F t) (ball 0 1))
    (hb : ∀ t, MapsTo (F t) (sphere 0 1) K)
    (hi : MapsTo (F 0) (closedBall 0 1) D) :
    ∀ t, MapsTo (F t) (closedBall 0 1) (holomorphicHull D K) := by
  let B := closedBall (0 : ℂ) 1
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hne : K.Nonempty := ⟨F 0 1, hb 0 (by simp [mem_sphere])⟩
  have hclosed := (hD.2 K hK hne hc).isClosed
  let S := {t | MapsTo (F t) B D}
  have inside (t) (ht : t ∈ S) : MapsTo (F t) B (holomorphicHull D K) := by
    apply diskInHull hK hc _ (hd t) (hb t) ht
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hf.comp (continuous_const.prodMk continuous_id))
  have ho : IsOpen S := by
    let G := fun p : unitInterval × B => F p.1 p.2
    have e : Sᶜ = Prod.fst '' (G ⁻¹' Dᶜ) := by
      ext t
      simp [S, MapsTo, G, Set.mem_image, Subtype.exists]
    apply isClosed_compl_iff.mp
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ (hD.1.1.isClosed_compl.preimage hf)
  have hs : IsClosed S := by
    have e : S = ⋂ z : B, {t | F t z ∈ holomorphicHull D K} := by
      ext t
      simp only [mem_iInter, mem_setOf_eq]
      exact ⟨fun ht z => inside t ht z.property, fun ht z hz => (ht ⟨z, hz⟩).1⟩
    rw [e]
    exact isClosed_iInter fun z => hclosed.preimage
      (hf.comp (continuous_id.prodMk (continuous_const (y := z))))
  have allS := IsClopen.eq_univ (show IsClopen S from ⟨hs, ho⟩) ⟨0, hi⟩
  exact fun t => inside t (allS.symm ▸ mem_univ t)

end FourVolumes.AN05
