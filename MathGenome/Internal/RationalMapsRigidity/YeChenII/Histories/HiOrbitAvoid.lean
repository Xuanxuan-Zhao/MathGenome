import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiOrbitAvoid
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Batteries.Tactic.OpenPrivate

namespace YeChenII

open Set Function
open private rat_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

theorem orbitAvoid : HiOrbitAvoidSpec.orbitAvoid_type := by
  intro d hd f x hx havoid
  let orbit := fun n => ratIterate f n x
  let tail := fun l : ℕ => orbit '' Ici l
  let K := orbitOmegaLimit f x
  have hclosed : IsClosed K := isClosed_iInter fun _ => isClosed_closure
  have hKclosure (l : ℕ) : K ⊆ closure (tail l) := iInter_subset _ l
  have htail_subset (l : ℕ) : tail l ⊆ forwardOrbit f x := by
    rintro _ ⟨n, _, rfl⟩
    exact mem_range_self n
  have hKorbit : K ⊆ closure (forwardOrbit f x) :=
    (hKclosure 0).trans (closure_mono (htail_subset 0))
  have hstep (n : ℕ) : f.val (orbit n) = orbit (n + 1) :=
    (iterate_succ_apply' f.val n x).symm
  have hinvariant : MapsTo f.val K K := by
    intro y hy
    change f.val y ∈ ⋂ l : ℕ, closure (tail l)
    refine mem_iInter.mpr fun l => ?_
    have hmap : MapsTo f.val (tail l) (tail l) := by
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨n + 1, le_trans hn (Nat.le_succ n), (hstep n).symm⟩
    exact hmap.closure (rat_continuous f) (hKclosure l hy)
  have hJulia : MapsTo f.val (juliaSet f) (juliaSet f) := by
    intro y hy
    change y ∈ f.val ⁻¹' DynSpec.juliaSet f
    rw [juliaSet_preimage f]
    exact hy
  have hKJulia : K ⊆ juliaSet f := by
    apply hKorbit.trans
    apply closure_minimal _ (juliaSet_closed f)
    rintro _ ⟨n, rfl⟩
    exact hJulia.iterate n hx
  have hdisjoint : Disjoint (closure (forwardOrbit f x)) (inactiveCriticalSet f x) := by
    refine disjoint_left.mpr fun c hc hinactive => ?_
    have hcrit : c ∈ criticalSet univ f.val := hinactive.1
    have hnotK : c ∉ K := fun h => hinactive.2 ⟨h, hcrit⟩
    have hex : ∃ l, c ∉ closure (tail l) := by
      by_contra! h
      exact hnotK (mem_iInter.mpr h)
    obtain ⟨l, hl⟩ := hex
    let head := orbit '' Iio l
    have hhead : IsClosed head := ((finite_Iio l).image orbit).isClosed
    have hcover : forwardOrbit f x ⊆ head ∪ tail l := by
      rintro _ ⟨n, rfl⟩
      rcases lt_or_ge n l with hn | hn
      · exact Or.inl ⟨n, hn, rfl⟩
      · exact Or.inr ⟨n, hn, rfl⟩
    have hc' := closure_mono hcover hc
    rw [closure_union, hhead.closure_eq] at hc'
    rcases hc' with hc' | hc'
    · obtain ⟨n, _, rfl⟩ := hc'
      exact disjoint_left.mp havoid (mem_range_self n) hcrit
    · exact hl hc'
  have hfinite : (inactiveCriticalSet f x).Finite := by
    obtain ⟨C, hC, _⟩ := rat_total_ramification hd f
    exact C.finite_toSet.subset fun c hc => (hC c).mpr hc.1
  let _ : MetricSpace S := sphericalSpace
  obtain ⟨δ, hδ, hdist⟩ := Metric.exists_pos_forall_lt_edist
    (isClosed_closure.isCompact (s := closure (forwardOrbit f x))) hfinite.isClosed hdisjoint
  have hlower (y) (hy : y ∈ closure (forwardOrbit f x))
      (c) (hc : c ∈ inactiveCriticalSet f x) : (δ : ℝ) ≤ sphericalDist y c := by
    rw [← sphericalSpace_dist, dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top y c) (hdist y hy c hc).le
  exact ⟨hclosed.isCompact, hinvariant, hKJulia, (δ : ℝ), hδ,
    fun n c hc => hlower _ (subset_closure (mem_range_self n)) c hc,
    fun p hp n c hc => hlower _ (hKorbit (hinvariant.iterate n hp.1)) c hc⟩

end YeChenII
