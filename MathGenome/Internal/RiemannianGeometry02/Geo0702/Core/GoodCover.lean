import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0107
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Partitions

set_option autoImplicit false

namespace Geo0702

open SmoothManifolds SmoothManifolds.AtlasData
open P202.ConvexNormalData
open Specs.Geo0702.Core.GoodCover
open Set Filter
open scoped Topology

universe u v

/-- The exhaustion-band refinement of the basis of relatively compact
convex normal neighborhoods gives a smooth good cover. -/
theorem exists_goodCover : ExistsGoodCover.{u, v} := by
  classical
  intro n M _ S g κ W hW hcover
  let : T2Space M := S.topologicalManifold.hausdorff
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let : LocallyCompactSpace M :=
    TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨C, _, hC, _, _, _, _, hlocal⟩ := Geo0701.C0107.gauss_normal S g
  let P (x : M) (V : Set M) : Prop :=
    IsConvexNormalNeighborhood S g C x V ∧ IsCompact (closure V) ∧ ∃ k, V ⊆ W k
  have hbasis (x : M) : (𝓝 x).HasBasis (P x) (fun V => V) := by
    apply hasBasis_iff.mpr
    intro A
    constructor
    · intro hA
      obtain ⟨O, hOA, hO, hxO⟩ := mem_nhds_iff.mp hA
      obtain ⟨k, hxk⟩ := iUnion_eq_univ_iff.mp hcover x
      obtain ⟨K, hK, hxK, hKsub⟩ := exists_compact_subset (hO.inter (hW k)) ⟨hxO, hxk⟩
      obtain ⟨V, hVK, hV⟩ := hlocal x (interior K) (isOpen_interior.mem_nhds hxK)
      have hsub : V ⊆ O ∩ W k := hVK.trans (interior_subset.trans hKsub)
      have hclosure : closure V ⊆ K :=
        closure_minimal (hVK.trans interior_subset) hK.isClosed
      exact ⟨V, ⟨hV, hK.of_isClosed_subset isClosed_closure hclosure,
        k, hsub.trans inter_subset_right⟩, hsub.trans (inter_subset_left.trans hOA)⟩
    · rintro ⟨V, hV, hVA⟩
      exact mem_of_superset (hV.1.1.mem_nhds hV.1.2.1) hVA
  obtain ⟨ι, p, U, hU, hcov, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hbasis
  have hconv (i : ι) := (hU i).1
  have hopen (i : ι) := (hconv i).1
  have hcenter (i : ι) := (hconv i).2.1
  have hcompact (i : ι) := (hU i).2.1
  have hcount : Countable ι :=
    countable_univ_iff.mp (hlf.countable_univ (fun i => ⟨p i, hcenter i⟩))
  choose σ hσ _ using fun i => (hconv i).2.2.2
  have hagree (i j : ι) (q : M) (hq : q ∈ U i ∩ U j) (z : M) (hz : z ∈ U i ∩ U j) :
      EqOn (σ i q z) (σ j q z) (Icc 0 1) := by
    obtain ⟨γ, heq, hmin⟩ := (hσ i q hq.1 z hz.1).1
    exact heq.symm.trans ((hσ j q hq.2 z hz.2).2.2.1 γ hmin)
  obtain ⟨ρ, hρ, hsub⟩ :=
    SmoothManifolds.exists_smooth_partition S U hopen (iUnion_eq_univ_iff.mp hcov)
  refine ⟨C, ι, p, U, σ, ρ, hC, hcount, hcov, hlf, hconv, hcompact, fun i => (hU i).2.2,
    fun i => hlf.finite_nonempty_inter_compact (hcompact i), hagree, ?_, hρ, hsub⟩
  intro s i hi
  let V : Set M := ⋂ j ∈ s, U j
  have hVU {j : ι} (hj : j ∈ s) : V ⊆ U j := fun _ hx => mem_iInter₂.mp hx j hj
  refine ⟨?_, ?_⟩
  · intro q hq z hz
    obtain ⟨⟨γ, heq, hmin⟩, _, huniq, _, hsmooth⟩ := hσ i q (hVU hi hq) z (hVU hi hz)
    refine ⟨(heq (left_mem_Icc.mpr zero_le_one)).symm.trans hmin.1,
      (heq (right_mem_Icc.mpr zero_le_one)).symm.trans hmin.2.1, ⟨γ, heq, hmin⟩,
      huniq, fun t ht => ⟨?_, hsmooth t ht⟩⟩
    apply mem_iInter₂.mpr
    intro j hj
    rw [hagree i j q ⟨hVU hi hq, hVU hj hq⟩ z ⟨hVU hi hz, hVU hj hz⟩ ht]
    exact (hσ j q (hVU hj hq) z (hVU hj hz)).2.1 t ht
  · intro q hq
    have hqi := hVU hi hq
    refine ⟨(hσ i q hqi q hqi).2.2.2.1 rfl, ?_⟩
    intro w hw
    have hsmooth := (hσ i q hqi w.2 (hVU hi hw.2)).2.2.2.2 w.1 hw.1
    have hinsert : Continuous (fun a : ℝ × M => (a.1, q, a.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    exact (hsmooth.1.comp (f := fun a : ℝ × M => (a.1, q, a.2))
      hinsert.continuousAt).continuousWithinAt

end Geo0702
