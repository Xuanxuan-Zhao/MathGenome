import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C03_TUBE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Nonextension
import Batteries.Tactic.OpenPrivate

open Set Metric
open scoped ENNReal
namespace FourVolumes.AN05
open private touches ballFacts from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Nonextension

variable {n : ℕ} {D K : Set (Cn n)}

private lemma euclidean_subset_sup (b : Cn n) {r : ℝ} (hr : 0 < r) :
    euclideanBall b r ⊆ ball b r := by
  intro x hx
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
  intro j
  apply lt_of_le_of_lt _ (show euclideanLength (x - b) < r from hx)
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun i => ‖(x - b) i‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)

private lemma hullTubeInside (hd : IsDomainOfHolomorphy D) (hs : K ⊆ D)
    (hn : K.Nonempty) (hk : IsCompact K) {r : ℝ} (hr : 0 < r)
    (ht : ∀ x ∈ K, closedPolydisc x ⟨fun _ => r, fun _ => hr⟩ ⊆ D)
    {a : Cn n} (ha : a ∈ holomorphicHull D K) : ball a r ⊆ D := by
  obtain ⟨hD,f,hf,hno⟩ := hd
  obtain ⟨g,hg,he⟩ := uniformTubes hD hs hn hk hr ht a ha f hf
  have eq : polydisc a ⟨fun _ => r, fun _ => hr⟩ = ball a r := by
    ext x
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    rfl
  have hg' := powerReexpand hg
  rw [eq] at hg' he
  intro y hy
  by_contra hout
  obtain ⟨b,hb,hcl,hout'⟩ := touches hD.1 isOpen_ball (convex_ball a r).isPreconnected
    ⟨y,hy,hout⟩ (show a ∈ ball a r ∩ D from ⟨mem_ball_self hr,ha.1⟩)
  have hbd : b ∈ frontier D := by
    rw [frontier, hD.1.interior_eq]
    exact ⟨closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_right) hcl,hout'⟩
  obtain ⟨s,hs',hsub⟩ := Metric.isOpen_iff.mp isOpen_ball b hb
  have sub := (euclidean_subset_sup b hs').trans hsub
  have bo := (ballFacts b s).1
  have bb : b ∈ euclideanBall b s := by
    simpa [euclideanBall, euclideanDist, euclideanLength] using hs'
  obtain ⟨z,hz,hzc⟩ := _root_.mem_closure_iff.mp hcl _ bo bb
  apply hno b s hs' ⟨b,bb,hbd⟩ z ⟨hz,(connectedComponentIn_subset _ _ hzc).2⟩ g
    ((holomorphicIff bo).mpr ((powerDifferentiable hg').mono sub))
  rw [connectedComponentIn_eq hzc] at he
  exact he.symm.mono (connectedComponentIn_mono z (inter_subset_inter sub Subset.rfl))

theorem hullDistance (hd : IsDomainOfHolomorphy D) (hs : K ⊆ D)
    (hn : K.Nonempty) (hk : IsCompact K) :
    (⨅ z ∈ holomorphicHull D K, supComplementDistance D z) =
      ⨅ z ∈ K, supComplementDistance D z := by
  apply le_antisymm (le_iInf₂ fun x hx => iInf₂_le x (Hull.subset_hull hs hk hx))
  refine le_iInf₂ fun a ha => le_infEDist.mpr fun y hy => ?_
  by_contra! h
  obtain ⟨r,_,hry,hrK⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hr := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hry)
  rw [edist_comm, edist_dist] at hry
  apply hy
  refine hullTubeInside hd hs hn hk hr ?_ ha (mem_ball.mpr ((ENNReal.ofReal_lt_ofReal_iff hr).mp hry))
  intro x hx w hw
  by_contra ho
  have hl : ENNReal.ofReal r < infEDist x Dᶜ := hrK.trans_le (iInf₂_le x hx)
  apply (not_le_of_gt hl)
  apply (infEDist_le_edist_of_mem (show w ∈ Dᶜ from ho)).trans
  rw [edist_comm, edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg hr.le).mpr hw)

theorem cartanThullen (_hD : IsDomain D) :
    IsDomainOfHolomorphy D ↔ IsHolomorphicallyConvex D := by
  refine ⟨fun hd => ⟨hd.1, ?_⟩, convexImpliesDomainOfHolomorphy⟩
  intro K hs hn hk
  refine isCompact_iff_isClosed_bounded.mpr ⟨?_, Hull.hullBounded hd.1 hs hn hk⟩
  have hc : Continuous (supComplementDistance D) := continuous_infEDist
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hn hc.continuousOn
  have hp : 0 < supComplementDistance D x := by
    apply infEDist_pos_iff_notMem_closure.mpr
    rw [hd.1.1.isClosed_compl.closure_eq]
    exact fun h => h (hs hx)
  obtain ⟨F,hF,he⟩ := isClosed_induced_iff.mp (Hull.hullRelativelyClosed hd.1 hs hn hk)
  have hmem (z : Cn n) (hz : z ∈ D) : z ∈ F ↔ z ∈ holomorphicHull D K :=
    Set.ext_iff.mp he ⟨z,hz⟩
  have eq : holomorphicHull D K =
      F ∩ {z | supComplementDistance D x ≤ supComplementDistance D z} := by
    ext z
    constructor
    · intro hz
      refine ⟨(hmem z hz.1).mpr hz, ?_⟩
      have hl : supComplementDistance D x ≤ ⨅ w ∈ K, supComplementDistance D w :=
        le_iInf₂ fun _ hw => hmin hw
      rw [← hullDistance hd hs hn hk] at hl
      exact hl.trans (iInf₂_le z hz)
    · rintro ⟨hz,hge⟩
      have hpos : 0 < infEDist z Dᶜ := hp.trans_le hge
      have hzd : z ∈ D := by
        by_contra h
        exact hpos.ne' (infEDist_zero_of_mem (show z ∈ Dᶜ from h))
      exact (hmem z hzd).mp hz
  rw [eq]
  exact hF.inter (isClosed_le continuous_const hc)

end FourVolumes.AN05
