import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPathPartition
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.Paracompact

namespace JointTopology.Bundles
open scoped unitInterval Topology BoundedContinuousFunction
open Set Filter Function

variable {X B ι : Type*} [TopologicalSpace X] [TopologicalSpace B]

private theorem partition_pull {Y : Type*} [MetricSpace Y] (F : C(X, Y))
    (W : X → Set Y) (ho : ∀ x, IsOpen (W x)) (hw : ∀ x, F x ∈ W x) :
    ∃ ρ : PartitionOfUnity X X univ, ρ.IsSubordinate (fun x => F ⁻¹' W x) := by
  let G : C(X, range F) := ⟨rangeFactorization F, F.continuous.rangeFactorization⟩
  let D : X → Set (range F) := fun x => Subtype.val ⁻¹' W x
  have hc : univ ⊆ ⋃ x, D x := by
    rintro ⟨_, x, rfl⟩ _
    exact mem_iUnion.mpr ⟨x, hw x⟩
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ D
    (fun x => (ho x).preimage continuous_subtype_val) hc
  let ρ : PartitionOfUnity X X univ := {
    toFun := fun x => (p x).comp G
    locallyFinite' := p.locallyFinite.preimage_continuous G.continuous
    nonneg' := fun i x => p.nonneg i (G x)
    sum_eq_one' := fun x _ => p.sum_eq_one (mem_univ (G x))
    sum_le_one' := fun x => p.sum_le_one (G x) }
  refine ⟨ρ, fun x => ?_⟩
  change closure (G ⁻¹' support (p x)) ⊆ G ⁻¹' D x
  exact (G.continuous.closure_preimage_subset _).trans (preimage_mono (hp x))

private theorem weights [TopologicalSpace ι] [DiscreteTopology ι]
    (p : PartitionOfUnity ι B univ) :
    ∃ f : C(B, ι →ᵇ ℝ), ∀ b i, f b i = p i b := by
  let f : B → (ι →ᵇ ℝ) := fun b =>
    BoundedContinuousFunction.mkOfDiscrete (fun i => p i b) 1 (by
      intro i j
      rw [Real.dist_eq, abs_le]
      exact ⟨neg_le_sub_iff_le_add.mpr ((p.le_one j b).trans
        (le_add_of_nonneg_left (p.nonneg i b))),
        (sub_le_self _ (p.nonneg j b)).trans (p.le_one i b)⟩)
  refine ⟨⟨f, continuous_iff_continuousAt.mpr fun b => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ := p.exists_finset_nhds b
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ha : ∀ᶠ y in 𝓝 b, ∀ i ∈ s, dist (p i y) (p i b) < ε / 2 :=
    (eventually_all_finset s).mpr fun i _ =>
      Metric.tendsto_nhds.mp (p i).continuous.continuousAt _ (half_pos hε)
  filter_upwards [hs, ha] with y hy h
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro i
  change dist (p i y) (p i b) ≤ ε / 2
  by_cases hi : i ∈ s
  · exact (h i hi).le
  have hz : p i y = 0 := not_ne_iff.mp fun hn => hi (hy.2 hn)
  have hz' : p i b = 0 := not_ne_iff.mp fun hn => hi (hs.self_of_nhds.2 hn)
  rw [hz, hz', dist_self]
  exact (half_pos hε).le

private theorem grid_neighborhood {Y : Type*} [TopologicalSpace Y]
    (O : ι → Set Y) (ho : ∀ i, IsOpen (O i)) (g : C(I, Y)) (hg : ∀ s, ∃ i, g s ∈ O i) :
    ∃ W : Set C(I, Y), IsOpen W ∧ g ∈ W ∧
      ∃ (n : ℕ) (t : ℕ → I) (i : Fin n → ι),
        t 0 = 0 ∧ Monotone t ∧ t n = 1 ∧
        ∀ k : Fin n, ∀ f ∈ W, MapsTo f (Icc (t k.val) (t (k.val + 1))) (O (i k)) := by
  obtain ⟨t, ht, hm, ⟨n, hn⟩, h⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => g ⁻¹' O i)
      (fun i => (ho i).preimage g.continuous) (fun s _ => mem_iUnion.mpr (hg s))
  choose i hi using h
  let W := fun k : Fin n =>
    {f : C(I, Y) | MapsTo f (Icc (t k.val) (t (k.val + 1))) (O (i k.val))}
  exact ⟨⋂ k, W k, isOpen_iInter_of_finite fun k =>
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (ho (i k.val)),
    mem_iInter.mpr fun k => hi k.val, n, t, fun k => i k.val, ht, hm, hn n le_rfl,
    fun k _ hf => mem_iInter.mp hf k⟩

/-- Encode each path by its partition coordinates. Only the image of this
encoding needs to be paracompact, and it is metrizable. -/
theorem pathPartition : Expected.pathPartitionType := by
  intro X B ι _ _ U hU H
  obtain ⟨_, _, p, hp⟩ := hU
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨f, hf⟩ := weights p
  let F := (f.comp H).curry
  let O := fun i : ι => {v : ι →ᵇ ℝ | 0 < v i}
  have ho : ∀ i, IsOpen (O i) := fun i =>
    isOpen_lt continuous_const (BoundedContinuousFunction.lipschitz_eval_const i).continuous
  have hc : ∀ x s, ∃ i, F x s ∈ O i := by
    intro x s
    obtain ⟨i, hi⟩ := p.exists_pos (mem_univ (H (x, s)))
    refine ⟨i, ?_⟩
    change 0 < f (H (x, s)) i
    rwa [hf]
  choose W hW using fun x => grid_neighborhood O ho (F x) (hc x)
  obtain ⟨ρ, hρ⟩ := partition_pull F W (fun x => (hW x).1) (fun x => (hW x).2.1)
  refine ⟨fun x => F ⁻¹' W x, ρ, hρ, fun x => ?_⟩
  obtain ⟨hopen, hx, n, t, i, ht, hm, hn, hi⟩ := hW x
  refine ⟨hopen.preimage F.continuous, hx, n, t, i, ht, hm, hn, ?_⟩
  intro k y hy s hs
  have hpos : 0 < f (H (y, s)) (i k) := hi k (F y) hy hs
  rw [hf] at hpos
  exact hp (i k) (subset_closure (show H (y, s) ∈ support (p (i k)) from hpos.ne'))

end JointTopology.Bundles
