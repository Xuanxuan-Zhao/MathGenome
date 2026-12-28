import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SheetCount

open Set TopologicalSpace D12Complex.Surfaces P202Specs.Topology
namespace FourVolumeAnalysis.AN04
universe u v
variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]

private theorem countableOverlapCover [ConnectedSpace E] (C : Set (Set E))
    (ho : ∀ U ∈ C, IsOpen U) (hs : ∀ U ∈ C, SecondCountableTopology U)
    (hc : ∀ x : E, ∃ U ∈ C, x ∈ U)
    (hn : ∀ U ∈ C, {V ∈ C | (U ∩ V).Nonempty}.Countable) :
    SecondCountableTopology E := by
  obtain ⟨x⟩ := ‹ConnectedSpace E›.toNonempty
  obtain ⟨U, hU, hx⟩ := hc x
  let layers : ℕ → Set (Set E) := Nat.rec {U}
    (fun _ L => ⋃ W ∈ L, {V ∈ C | (W ∩ V).Nonempty})
  have hl (n : ℕ) : layers n ⊆ C ∧ (layers n).Countable := by
    induction n with
    | zero => exact ⟨singleton_subset_iff.mpr hU, countable_singleton U⟩
    | succ n ih =>
      refine ⟨?_, ih.2.biUnion fun W hW => hn W (ih.1 hW)⟩
      exact iUnion₂_subset fun _ _ => fun _ h => h.1
  let A := ⋃ n, layers n
  have sub : A ⊆ C := iUnion_subset fun n => (hl n).1
  have ca : A.Countable := countable_iUnion fun n => (hl n).2
  have closed : IsClosed (⋃ W ∈ A, W) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hV, hyV⟩ := hc y
    refine ⟨V, ?_, ho V hV, hyV⟩
    intro z hz hz'
    obtain ⟨W, hW, hzW⟩ := mem_iUnion₂.mp hz'
    obtain ⟨n, hnW⟩ := mem_iUnion.mp hW
    have ha : V ∈ A := mem_iUnion.mpr ⟨n+1, mem_iUnion₂.mpr
      ⟨W, hnW, hV, z, hzW, hz⟩⟩
    exact hy (mem_iUnion₂.mpr ⟨V, ha, hyV⟩)
  have cl : IsClopen (⋃ W ∈ A, W) :=
    ⟨closed, isOpen_biUnion fun W hW => ho W (sub hW)⟩
  have all := cl.eq_univ ⟨x, mem_iUnion₂.mpr ⟨U, mem_iUnion.mpr ⟨0, rfl⟩, hx⟩⟩
  let := ca.to_subtype
  let : ∀ W : A, SecondCountableTopology (W.val) := fun W => hs _ (sub W.property)
  apply secondCountableTopology_of_countable_cover (U := fun W : A => W.val)
    (fun W => ho _ (sub W.property))
  rwa [iUnion_subtype]

private theorem countableMeeting {ι : Type*} {S : Set ι} (f : ι → Set E)
    (hd : S.PairwiseDisjoint f) (ho : ∀ i, IsOpen (f i))
    (W : Set E) [SecondCountableTopology W] :
    {i ∈ S | (W ∩ f i).Nonempty}.Countable := by
  let g := fun i => (Subtype.val : W → E) ⁻¹' f i
  have h : {i ∈ S | (W ∩ f i).Nonempty}.PairwiseDisjoint g := by
    intro i hi j hj hij
    exact Disjoint.preimage _ (hd hi.1 hj.1 hij)
  apply h.countable_of_isOpen (fun i _ => (ho i).preimage continuous_subtype_val)
  intro i hi
  obtain ⟨x, hx, hxi⟩ := hi.2
  exact ⟨⟨x, hx⟩, hxi⟩

theorem coveringTopology [ConnectedSpace E] (R : RiemannSurface X) {p : E → X}
    (hp : Covering p) : T2Space E ∧ SecondCountableTopology E := by
  let := R.hausdorff
  let := R.secondCountable
  choose U hu he using hp.2
  choose S hd hs using fun x => (he x).2
  have sheet (x : X) (y : E) (hy : p y ∈ U x) :
      ∃ s ∈ S x, y ∈ s.chart.source :=
    by
      have hm : y ∈ p ⁻¹' U x := hy
      rw [← hs x] at hm
      obtain ⟨s, hS, hsy⟩ := mem_iUnion₂.mp hm
      exact ⟨s, hS, hsy⟩
  constructor
  · have cp : Continuous p := by
      apply continuous_iff_continuousAt.mpr
      intro y
      obtain ⟨s, _, hy⟩ := sheet (p y) y (hu _)
      rw [← s.projection]
      exact s.chart.continuousAt hy
    constructor
    intro a b hab
    by_cases h : p a = p b
    · obtain ⟨s, hS, ha⟩ := sheet (p a) a (hu _)
      obtain ⟨t, hT, hb⟩ := sheet (p a) b (h.symm ▸ hu (p b))
      refine ⟨_, _, s.chart.open_source, t.chart.open_source, ha, hb, hd _ hS hT ?_⟩
      rintro rfl
      exact hab (s.chart.injOn ha hb (by rw [s.projection, h]))
    · obtain ⟨A, B, hA, hB, ha, hb, d⟩ := t2_separation h
      exact ⟨_, _, hA.preimage cp, hB.preimage cp, ha, hb, d.preimage p⟩
  · obtain ⟨D, hD, cov⟩ := TopologicalSpace.countable_cover_nhds fun x => (he x).1.mem_nhds (hu x)
    let f := fun (x : X) (s : CoveringSheet p (U x)) => s.chart.source
    let C := ⋃ x ∈ D, f x '' S x
    have props : ∀ W ∈ C, IsOpen W ∧ SecondCountableTopology W := by
      intro W hW
      obtain ⟨x, _, s, _, rfl⟩ := mem_iUnion₂.mp hW
      exact ⟨s.chart.open_source, s.chart.secondCountableTopology_source⟩
    apply countableOverlapCover C (fun W h => (props W h).1) (fun W h => (props W h).2)
    · intro y
      obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (cov.symm ▸ mem_univ (p y) :
        p y ∈ ⋃ x ∈ D, U x)
      obtain ⟨s, hS, hy'⟩ := sheet x y hy
      exact ⟨_, mem_iUnion₂.mpr ⟨x, hx, s, hS, rfl⟩, hy'⟩
    · intro W hW
      let := (props W hW).2
      have hc := hD.biUnion fun x _ =>
        (countableMeeting (f x) (hd x) (fun s => s.chart.open_source) W).image (f x)
      apply hc.mono
      rintro V ⟨hV, hmeet⟩
      obtain ⟨x, hx, s, hS, rfl⟩ := mem_iUnion₂.mp hV
      exact mem_iUnion₂.mpr ⟨x, hx, s, ⟨hS, hmeet⟩, rfl⟩

end FourVolumeAnalysis.AN04
