import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C03_EXAMPLES
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ConvexHull
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C05_HOLE
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
open Set Metric Module

namespace FourVolumes.AN05.Examples

theorem convexExample : Expected.convexExample := by
  intro n D hD hc
  exact ConvexHull.convexDomainHolomorphicallyConvex hD hc

private theorem connectedShell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 1 < Module.rank ℝ E) (a : E) {r R : ℝ} (hr : 0 ≤ r) (hlt : r < R) :
    IsConnected (ball a R \ closedBall a r) := by
  let p : ℝ × E → E := fun v => v.1 • v.2 + a
  have h : p '' (Ioo r R ×ˢ sphere (0 : E) 1) = ball a R \ closedBall a r := by
    ext x
    constructor
    · rintro ⟨⟨t,u⟩, ⟨⟨ht,hT⟩,hu⟩, rfl⟩
      have he : dist (p (t,u)) a = t := by
        simp [p, dist_eq_norm, norm_smul, mem_sphere_zero_iff_norm.mp hu,
          abs_of_pos (hr.trans_lt ht)]
      simp only [mem_sdiff, mem_ball, mem_closedBall, he, not_le]
      exact ⟨hT, ht⟩
    · rintro ⟨hT, ht⟩
      have h₁ := lt_of_not_ge (mt mem_closedBall.mpr ht)
      have hp := hr.trans_lt h₁
      refine ⟨(dist x a, (dist x a)⁻¹ • (x - a)), ⟨⟨h₁, mem_ball.mp hT⟩, ?_⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        simp [norm_smul, ← dist_eq_norm, abs_of_pos hp, hp.ne']
      · simp [p, smul_inv_smul₀ hp.ne']
  rw [← h]
  exact ((isConnected_Ioo hlt).prod (isConnected_sphere hd 0 zero_le_one)).image p
    ((continuous_fst.smul continuous_snd).add continuous_const).continuousOn

theorem shellExample : Expected.shellExample := by
  intro n hn a r R hr hlt B S
  let E := EuclideanSpace ℂ (Fin n)
  let e : Cn n ≃ₜ E := (EuclideanSpace.equiv (Fin n) ℂ).symm.toHomeomorph
  have hd : 1 < Module.rank ℝ E := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
      finrank_euclideanSpace, Fintype.card_fin]
    omega
  have he (z : Cn n) : dist (e z) (e a) = euclideanDist z a := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    rfl
  have hb : B = e ⁻¹' ball (e a) R := by
    ext z
    rw [mem_preimage, mem_ball, he]
    rfl
  have hk : euclideanClosedBall a r = e ⁻¹' closedBall (e a) r := by
    ext z
    rw [mem_preimage, mem_closedBall, he]
    rfl
  have hp := hr.trans_lt hlt
  have hB : IsDomain B := by
    rw [hb]
    exact ⟨isOpen_ball.preimage e.continuous, e.isConnected_preimage.mpr (isConnected_ball hp)⟩
  have hK : IsCompact (euclideanClosedBall a r) := by
    rw [hk]
    exact e.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hsub : euclideanClosedBall a r ⊆ B := fun _ hz => lt_of_le_of_lt hz hlt
  have hS : IsDomain S := by
    refine ⟨hB.1.sdiff hK.isClosed, ?_⟩
    unfold S
    rw [hb, hk, ← preimage_sdiff]
    exact e.isConnected_preimage.mpr (connectedShell hd _ hr hlt)
  have extend := hartogsHole hn hB hsub hK hS.2.isPreconnected
  refine ⟨hS, ?_, ?_⟩
  · intro f hf
    obtain ⟨F,hF,heq,-⟩ := extend f hf
    exact ⟨F,hF,heq⟩
  rintro ⟨-, f, hf, hfail⟩
  obtain ⟨F,hF,heq,-⟩ := extend f hf
  obtain ⟨z,hz⟩ := hS.2.nonempty
  have ha : a ∈ euclideanClosedBall a r := by
    rw [hk]
    exact mem_closedBall_self hr
  have meet : (B ∩ frontier S).Nonempty := by
    by_contra h
    have cov : B ⊆ S ∪ (closure S)ᶜ := by
      intro x hx
      by_cases hc : x ∈ closure S
      · left
        by_contra hs
        exact h ⟨x,hx,hc,fun hi => hs (interior_subset hi)⟩
      exact Or.inr hc
    obtain ⟨x, -, xs, xc⟩ := hB.2.isPreconnected _ _ hS.1 isClosed_closure.isOpen_compl
      cov ⟨z,hz.1,hz⟩ ⟨a,hsub ha,(cov (hsub ha)).resolve_left (fun hs => hs.2 ha)⟩
    exact xc (subset_closure xs)
  exact hfail a R hp meet z ⟨hz.1,hz⟩ F hF
    (heq.symm.mono ((connectedComponentIn_subset _ _).trans inter_subset_right))

end FourVolumes.AN05.Examples
