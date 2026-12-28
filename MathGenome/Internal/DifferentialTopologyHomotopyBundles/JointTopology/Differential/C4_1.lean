import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DJetTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBaire
import Mathlib.Data.Nat.Pairing

namespace JointTopology.C4_1
open SmoothManifolds Set Filter Topology TopologicalSpace JetAtlas JetTest Multijet
universe u v

private theorem compactCover {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {Z : Set X} (h : ∀ z ∈ Z, ∃ L : Set X, IsCompact L ∧ L ⊆ Z ∧
      ∀ᶠ w in 𝓝 z, w ∈ Z → w ∈ L) : IsSigmaCompact Z := by
  have aux (z : Z) : ∃ U L : Set X, IsOpen U ∧ z.val ∈ U ∧ IsCompact L ∧ L ⊆ Z ∧
      ∀ w ∈ U, w ∈ Z → w ∈ L := by
    obtain ⟨L,hL,hs,he⟩ := h z.val z.property
    obtain ⟨U,hu,ho,hz⟩ := mem_nhds_iff.mp he
    exact ⟨U,L,ho,hz,hL,hs,fun _ hw => hu hw⟩
  choose U L ho hz hc hs hw using aux
  obtain ⟨s,hs',hu⟩ := isOpen_iUnion_countable U ho
  have eq : (⋃ z ∈ s, L z) = Z := by
    refine Subset.antisymm (iUnion₂_subset fun z _ => hs z) ?_
    intro w hZ
    have hm : w ∈ ⋃ z ∈ s, U z := by
      rw [hu]
      exact mem_iUnion.mpr ⟨⟨w,hZ⟩,hz _⟩
    obtain ⟨z,hzs,hwz⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion₂.mpr ⟨z,hzs,hw z w hwz hZ⟩
  exact eq ▸ (isSigmaCompact_biUnion (S := L) hs' fun z _ => (hc z).isSigmaCompact)

variable {m n r q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}
  [TopologicalSpace (Jet S T r)]
  {e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r)}
  {Z : Set (Power S T r q)}

theorem sigmaCompactEmbedded (he : Compatible e) (hZ : Embedded e Z) : IsSigmaCompact Z := by
  let := DJetAtlas.countable_charts e he
  apply compactCover
  intro z hz
  choose i hi using fun j => DJetAtlas.base_cover S T (jetSource (z j)) (jetTarget (z j))
  let c := productChart e i
  have h : z ∈ c.source := by
    intro j _
    change z j ∈ (e (i j)).source
    rw [(he (i j)).1]
    exact hi j
  obtain ⟨k,D,hD,⟨U,ho,hu,hd⟩,_⟩ := (hZ z hz).2 i h
  let : ProperSpace (Space m n r q) := FiniteDimensional.proper ℝ (Space m n r q)
  obtain ⟨K,hK,hs,hc⟩ := local_compact_nhds
    (inter_mem (c.open_target.mem_nhds (c.map_source h)) (inter_mem (ho.mem_nhds hu) hD))
  have hc' : IsCompact (K ∩ D ⁻¹' {0}) :=
    hc.of_isClosed_subset ((hd.continuousOn.mono (fun _ hy => (hs hy).2.1)).preimage_isClosed_of_isClosed
      hc.isClosed isClosed_singleton) inter_subset_left
  refine ⟨c.symm '' (K ∩ D ⁻¹' {0}), hc'.image_of_continuousOn
    (c.symm.continuousOn.mono fun _ hy => (hs hy.1).1), ?_, ?_⟩
  · rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
    exact (show c.symm y ∈ Z ↔ D y = 0 from (hs hy).2.2).mpr hy'
  · filter_upwards [c.open_source.mem_nhds h, (c.continuousAt h).preimage_mem_nhds hK] with w hw hk hwZ
    refine ⟨c w,⟨hk,?_⟩,c.left_inv hw⟩
    exact (show c.symm (c w) ∈ Z ↔ D (c w) = 0 from (hs hk).2.2).mp (by rwa [c.left_inv hw])

private theorem assemble {X : Type*} [TopologicalSpace X] (F : X → SmoothMaps S T)
    (hX : MapContracts.countableTests X) (he : Compatible e) (hZ : Embedded e Z)
    (ht : ∀ K : Set (Fin q → M), IsCompact K → (∀ x ∈ K, Function.Injective x) →
      ∀ L, IsCompact L → L ⊆ Z →
      IsOpen (F ⁻¹' test e Z K L) ∧ Dense (F ⁻¹' test e Z K L)) :
    IsResidual (F ⁻¹' transverseMaps e Z) ∧ Dense (F ⁻¹' transverseMaps e Z) := by
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let : LocallyCompactSpace M := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  have ho : IsOpen {x : Fin q → M | Function.Injective x} :=
    DJetAtlas.open_tuples (continuous_id (X := M)) q
  have hC : IsSigmaCompact {x : Fin q → M | Function.Injective x} := by
    let := ho.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,eqK⟩ := hC
  obtain ⟨L,hL,eqL⟩ := sigmaCompactEmbedded he hZ
  have hi (i) : K i ⊆ {x | Function.Injective x} := eqK ▸ subset_iUnion K i
  have hs (j) : L j ⊆ Z := eqL ▸ subset_iUnion L j
  let U (n : ℕ) := F ⁻¹' test e Z (K (Nat.unpair n).1) (L (Nat.unpair n).2)
  have good (n) : IsOpen (U n) ∧ Dense (U n) :=
    ht _ (hK _) (fun _ hx => hi _ hx) _ (hL _) (hs _)
  have eq : F ⁻¹' transverseMaps e Z = ⋂ n, U n := by
    ext f
    rw [mem_iInter]
    constructor
    · exact fun hf _ x hx hy => hf x (hi _ hx) (hs _ hy)
    · intro hf x hx hy
      obtain ⟨i,hi'⟩ := mem_iUnion.mp (show x ∈ ⋃ i, K i by rw [eqK]; exact hx)
      obtain ⟨j,hj'⟩ := mem_iUnion.mp (show jets r (F f) x ∈ ⋃ j, L j by rw [eqL]; exact hy)
      have h := hf (Nat.pair i j)
      unfold U at h
      rw [Nat.unpair_pair] at h
      exact h x hi' hj'
  refine ⟨⟨U,good,eq⟩,?_⟩
  rw [eq]
  exact hX U (fun n => (good n).1) (fun n => (good n).2)

theorem general : Multijet.generalType.{u,v} := by
  intro m n r q a b M N _ _ S T hS hT hq _ e he Z hz
  let := smoothTopology S T
  exact assemble id (DBaire.completeTests S T hS hT).2 he hz
    (DJetTest.general hS hT hq e he Z hz)

theorem band : Multijet.bandType.{u} := by
  intro m r q a M _ S T hS ht hq _ e he Z hz g
  let := smoothTopology S T
  have hT : IsBoundaryless T := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨c,_,_,hx⟩
    exact hx
  exact assemble (Subtype.val : JetTest.band g → SmoothMaps S T)
    (DBaire.bandTests S T hS hT g).2.2 he hz fun K hk hi L hl hs =>
      DJetTest.band hS ht hq e he Z hz K hk hi L hl hs g

end JointTopology.C4_1
