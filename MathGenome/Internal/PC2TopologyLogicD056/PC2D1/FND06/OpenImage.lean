import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OpenImage
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_01
import Mathlib.Topology.UrysohnsLemma

namespace PC2D1.FND06.OpenImage
open TopologicalSpace Topology Set Filter Metric
universe u v w

/-- Use Urysohn's successive midpoint interpolants on all nested basis pairs. -/
theorem cubeEmbedding (S : Type v) [TopologicalSpace S] [SecondCountableTopology S]
    [RegularSpace S] [T1Space S] :
    ∃ (ι : Type v) (_ : Countable ι) (e : S → ι → unitInterval), IsEmbedding e := by
  obtain ⟨B, hc, -, hb⟩ := exists_countable_basis S
  let I : Set (Set S × Set S) := {p ∈ B ×ˢ B | closure p.1 ⊆ p.2}
  have sep (i : I) : Disjoint (closure i.val.1) i.val.2ᶜ :=
    disjoint_compl_right.mono_right (compl_subset_compl.mpr i.property.2)
  choose f h0 h1 hr using fun i : I =>
    exists_continuous_zero_one_of_isClosed isClosed_closure
      (hb.isOpen i.property.1.2).isClosed_compl (sep i)
  let e (x : S) (i : I) : unitInterval := ⟨f i x, hr i x⟩
  have he : Continuous e := continuous_pi fun i => (f i).continuous.subtype_mk _
  refine ⟨I, ((hc.prod hc).mono (sep_subset _ _)).to_subtype, e,
    IsInducing.isEmbedding (isInducing_iff_nhds.mpr fun x => le_antisymm
      (tendsto_iff_comap.mp (he.tendsto x)) ?_)⟩
  refine hb.nhds_hasBasis.ge_iff.mpr ?_
  rintro V ⟨hv, hx⟩
  obtain ⟨U, hu, hxu, hs⟩ := hb.exists_closure_subset (hb.mem_nhds hv hx)
  let i : I := ⟨(U,V), ⟨hu,hv⟩, hs⟩
  have H : Continuous (fun z : I → unitInterval => (z i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hx' : (e x i : ℝ) < 1 := by
    change f i x < 1
    rw [h0 i (subset_closure hxu)]
    exact zero_lt_one
  refine mem_comap.mpr ⟨_, H.continuousAt (gt_mem_nhds hx'), ?_⟩
  intro y hy
  change f i y < 1 at hy
  by_contra hn
  rw [h1 i hn] at hy
  exact lt_irrefl _ hy

private theorem shrinkingLimit {P : Type u} {K : Type w} [MetricSpace P] [CompleteSpace P]
    [MetricSpace K] (g : P → K) (z : K) {ι : Type v} (U : ι → Set P)
    (hne : ∀ i, (U i).Nonempty) (i₀ : ι) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    (step : ∀ n i, ∃ j, closure (U j) ⊆ U i ∧
      (∃ c, closure (U j) ⊆ ball c (r n / 2)) ∧
      ∀ x ∈ closure (U j), dist z (g x) < r n) :
    ∃ x, g x = z := by
  choose next hn hb hd using step
  let a : ℕ → ι := Nat.rec i₀ next
  let F (n : ℕ) := closure (U (a (n+1)))
  have anti : Antitone F := antitone_nat_of_succ_le fun n =>
    (hn (n+1) (a (n+1))).trans subset_closure
  have small (n : ℕ) : ∃ c, F n ⊆ ball c (r n / 2) := hb n (a n)
  have bound (n : ℕ) : Bornology.IsBounded (F n) :=
    isBounded_ball.subset (small n).choose_spec
  have lim : Tendsto (fun n => diam (F n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze ht (fun n => diam_nonneg) ?_
    intro n
    obtain ⟨c, hc⟩ := small n
    refine diam_le_of_forall_dist_le (hr n).le fun x hx y hy =>
      (dist_triangle_right x y c).trans ?_
    exact (add_le_add (mem_ball.mp (hc hx)).le (mem_ball.mp (hc hy)).le).trans
      (add_halves _).le
  have finite (N : ℕ) : (⋂ n ≤ N, F n).Nonempty := by
    obtain ⟨x,hx⟩ := hne (a (N+1))
    exact ⟨x, mem_iInter.mpr fun n => mem_iInter.mpr fun h => anti h (subset_closure hx)⟩
  obtain ⟨x,hx⟩ := nonempty_iInter_of_nonempty_biInter
    (s := F) (fun _ => isClosed_closure) bound finite lim
  exact ⟨x, (dist_eq_zero.mp (le_antisymm (ge_of_tendsto ht (Eventually.of_forall
    fun n => (hd n (a n) x (mem_iInter.mp hx n)).le)) dist_nonneg)).symm⟩

/-- At scale n, cut the open trace down to the interior of the points
within r n of every image point of the closed refinement. Thus even a
singleton image gets arbitrarily small open representatives. -/
theorem imageGdelta {P : Type u} {S : Type v} {K : Type w} [TopologicalSpace P] [PolishSpace P]
    [TopologicalSpace S] [TopologicalSpace K] [PolishSpace K]
    (p : P → S) (hp : Continuous p) (ho : IsOpenMap p) (hs : Function.Surjective p)
    (e : S → K) (he : IsEmbedding e) : IsGδ (range e) := by
  let := upgradeIsCompletelyMetrizable P
  let := upgradeIsCompletelyMetrizable K
  obtain ⟨B, hc, hne, hb⟩ := exists_countable_basis P
  haveI : Countable B := hc.to_subtype
  let U (i : B) : Set P := i.val
  choose O hO htr using fun i : B =>
    he.isInducing.isOpen_iff.mp (ho (U i) (hb.isOpen i.property))
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let g := e ∘ p
  have hg : Continuous g := he.continuous.comp hp
  let W (n : ℕ) (j : B) := O j ∩ interior
    {z : K | ∀ x ∈ closure (U j), dist z (g x) < r n}
  let T (n : ℕ) (i : B) := {z : K | ∃ j : B, closure (U j) ⊆ U i ∧
    (∃ c, closure (U j) ⊆ ball c (r n / 2)) ∧ z ∈ W n j}
  have topen (n : ℕ) (i : B) : IsOpen (T n i) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨j,hj,hc',hz⟩
    exact mem_of_superset (((hO j).inter isOpen_interior).mem_nhds hz)
      fun y hy => ⟨j,hj,hc',hy⟩
  have trace (s : S) (i : B) : e s ∈ O i ↔ s ∈ p '' U i := by
    rw [← htr i]; rfl
  suffices range e = (⋃ i, O i) ∩ ⋂ n, ⋂ i, ((O i)ᶜ ∪ T n i) by
    rw [this]
    exact (isOpen_iUnion hO).isGδ.inter (IsGδ.iInter fun n => IsGδ.iInter fun i =>
      (hO i).isClosed_compl.isGδ.union (topen n i).isGδ)
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    constructor
    · obtain ⟨x,hx⟩ := hs s
      obtain ⟨V,hv,hxv,-⟩ := hb.exists_subset_of_mem_open (mem_univ x) isOpen_univ
      exact mem_iUnion.mpr ⟨⟨V,hv⟩, (trace s ⟨V,hv⟩).mpr ⟨x,hxv,hx⟩⟩
    refine mem_iInter.mpr fun n => mem_iInter.mpr fun i => or_iff_not_imp_left.mpr ?_
    intro h
    obtain ⟨x,hxi,rfl⟩ := (trace s i).mp (not_not.mp h)
    have pos := half_pos (hr n)
    obtain ⟨D,hD,hxD,hd⟩ := hb.exists_closure_subset
      (inter_mem (hb.mem_nhds i.property hxi) (inter_mem (ball_mem_nhds x pos)
        (hg.continuousAt (ball_mem_nhds (g x) pos))))
    refine ⟨⟨D,hD⟩, fun y hy => (hd hy).1, ⟨x,fun y hy => (hd hy).2.1⟩,
      (trace _ ⟨D,hD⟩).mpr ⟨x,hxD,rfl⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset (ball_mem_nhds (g x) pos) fun y hy a ha =>
      (dist_triangle_right y (g a) (g x)).trans_lt ?_
    exact (add_lt_add (mem_ball.mp hy) (mem_ball.mp (hd ha).2.2)).trans_eq (add_halves _)
  · rintro ⟨hz,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    let A := {j : B // z ∈ O j}
    have nonempty (j : A) : (U j.val).Nonempty :=
      nonempty_iff_ne_empty.mpr fun heq => hne (heq ▸ j.val.property : (∅ : Set P) ∈ B)
    suffices ∃ x, g x = z by
      obtain ⟨x,hx⟩ := this
      exact ⟨p x,hx⟩
    apply shrinkingLimit g z (fun j : A => U j.val) nonempty ⟨i,hi⟩ r hr ht
    intro n j
    have hj : z ∈ T n j.val :=
      (mem_iInter.mp (mem_iInter.mp h n) j.val).resolve_left (fun hn => hn j.property)
    obtain ⟨k,hk,hb',ho',hd⟩ := hj
    exact ⟨⟨k,ho'⟩,hk,hb',interior_subset hd⟩

theorem polishOpenImage {P : Type u} {S : Type v} [TopologicalSpace P] [PolishSpace P]
    [TopologicalSpace S] [SecondCountableTopology S] [RegularSpace S] [T1Space S]
    (p : P → S) (hp : Continuous p) (ho : IsOpenMap p) (hs : Function.Surjective p) :
    PolishSpace S := by
  obtain ⟨ι, hι, e, he⟩ := cubeEmbedding S
  haveI : PolishSpace (range e) :=
    (C01_01.polish_subspace_iff _).mpr (imageGdelta p hp ho hs e he)
  exact he.toHomeomorph.isClosedEmbedding.polishSpace

end PC2D1.FND06.OpenImage
