import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.HolomorphicIntegral
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BASIC_CONSEQUENCES
import Mathlib.Topology.ContinuousMap.Compact

open FourVolumes.AN05 Set Filter Topology Metric MeasureTheory
namespace FourVolumes.EQ02
noncomputable section

variable {n m : ℕ} {K U : Set (Cn n)} {a b : ℝ}

private def extendTuple (g : C(K, Cn m)) (z : Cn n) : Cn m := by
  classical
  exact if hz : z ∈ K then g ⟨z, hz⟩ else 0

private lemma extend_mem (g : C(K, Cn m)) {z : Cn n} (hz : z ∈ K) :
    extendTuple g z = g ⟨z, hz⟩ := by simp [extendTuple, hz]

private def holoSpace (K : Set (Cn n)) (m : ℕ) : Submodule ℝ C(K, Cn m) where
  carrier := {g | DifferentiableOn ℂ (extendTuple g) (interior K)}
  zero_mem' := by
    refine (differentiableOn_const (c := (0 : Cn m))).congr ?_
    intro z hz
    rw [extend_mem _ (interior_subset hz)]
    rfl
  add_mem' := by
    intro f g hf hg
    refine (DifferentiableOn.add hf hg).congr ?_
    intro z hz
    simp only [Pi.add_apply, extend_mem _ (interior_subset hz)]
    rfl
  smul_mem' := by
    intro c f hf
    refine (DifferentiableOn.const_smul hf c).congr ?_
    intro z hz
    simp only [Pi.smul_apply, extend_mem _ (interior_subset hz)]
    rfl

private lemma holoSpace_closed [CompactSpace K] :
    IsClosed (holoSpace K m : Set C(K, Cn m)) := by
  apply closure_subset_iff_isClosed.mp
  intro g hg
  obtain ⟨G, hG, ht⟩ := mem_closure_iff_seq_limit.mp hg
  apply (holomorphicMapIff isOpen_interior).mp
  refine ⟨isOpen_interior, fun j => ?_⟩
  have hh : ∀ i, HolomorphicOn (fun z => extendTuple (G i) z j) (interior K) :=
    fun i => ((holomorphicMapIff isOpen_interior).mpr (hG i)).2 j
  refine (holomorphicLimit (p := atTop) isOpen_interior hh (f := fun z => extendTuple g z j) ?_).1
  intro L _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with i hi
  intro x _
  have hx : x.val ∈ K := interior_subset x.property
  rw [extend_mem _ hx, extend_mem _ hx, dist_eq_norm]
  rw [dist_comm, dist_eq_norm] at hi
  exact lt_of_le_of_lt ((norm_le_pi_norm ((g - G i) ⟨x.val, hx⟩) j).trans
    ((g - G i).norm_coe_le_norm _)) hi

private lemma eval_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) (hg : ContinuousOn g (uIcc a b)) (L : E →L[ℝ] Cn m) :
    (∫ t in a..b, L (g t)) = L (∫ t in a..b, g t) :=
  L.intervalIntegral_comp_comm hg.intervalIntegrable

/-- Integrate in the closed space of maps holomorphic on the interior.
Evaluation is continuous linear and hence commutes with the integral. -/
private lemma integral_on_compact [CompactSpace K] {F : ℝ → Cn n → Cn m}
    (ho : IsOpen U) (hk : K ⊆ U)
    (hc : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ U))
    (hh : ∀ t ∈ uIcc a b, HolomorphicMapOn (F t) U) :
    DifferentiableOn ℂ (fun z => ∫ t in a..b, F t z) (interior K) := by
  classical
  let H := holoSpace K m
  let : IsClosed (H : Set C(K, Cn m)) := holoSpace_closed
  let : CompleteSpace H := IsClosed.completeSpace_coe
  let f : C((uIcc a b) × K, Cn m) :=
    ⟨fun p => F p.1.val p.2.val, hc.comp_continuous
      (f := fun p : (uIcc a b) × K => (p.1.val, p.2.val))
      (by fun_prop) (fun p => ⟨p.1.property, hk p.2.property⟩)⟩
  have hmem : ∀ t : uIcc a b, f.curry t ∈ H := by
    intro t
    refine (((holomorphicMapIff ho).mp (hh t.val t.property)).mono
      (interior_subset.trans hk)).congr ?_
    intro z hz
    rw [extend_mem _ (interior_subset hz)]
    rfl
  let G : ℝ → H := fun t => if ht : t ∈ uIcc a b then ⟨f.curry ⟨t, ht⟩, hmem _⟩ else 0
  have hG : ContinuousOn G (uIcc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (uIcc a b).domRestrict G = fun t => (⟨f.curry t, hmem t⟩ : H) := by
      funext t
      simp [Set.domRestrict, G, t.property]
    rw [he]
    exact f.curry.continuous.subtype_mk _
  let I : H := ∫ t in a..b, G t
  have hI : DifferentiableOn ℂ (extendTuple I.val) (interior K) := I.property
  apply hI.congr
  intro z hz
  have hz' := interior_subset hz
  rw [extend_mem _ hz']
  let L : H →L[ℝ] Cn m := (ContinuousMap.evalCLM ℝ (⟨z, hz'⟩ : K)).comp H.subtypeL
  change _ = L (∫ t in a..b, G t)
  refine Eq.trans ?_ (eval_integral G hG L)
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [G, dite_eq_left ht]
  rfl

theorem holomorphicIntegral : Expected.holomorphicIntegral := by
  intro n m U a b F ho hc hh
  apply (holomorphicMapIff ho).mpr
  intro z hz
  obtain ⟨r, hr, hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let : CompactSpace (closedBall z r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hi := integral_on_compact ho hk hc hh
  exact (hi.differentiableAt (isOpen_interior.mem_nhds
    (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds z hr)))).differentiableWithinAt

end
end FourVolumes.EQ02
