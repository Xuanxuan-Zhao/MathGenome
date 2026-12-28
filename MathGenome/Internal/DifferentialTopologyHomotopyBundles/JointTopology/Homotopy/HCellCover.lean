import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import Mathlib.Analysis.Convex.Contractible

noncomputable section
universe u v
namespace JointTopology.Homotopy.HCellCover
open P202.Cellular P202.Topology P202Specs.Topology SubgroupCover Set Topology
open Spec (Lifts)

theorem localConditions : Spec.localConditions.{u} := by
  intro X _ _ _
  let := CWTopology.localPaths X
  exact ⟨this, pathConnectedSpace_iff_connectedSpace.mpr inferInstance, CWTopology.semilocal X⟩

private instance diskContract (n : ℕ) : ContractibleSpace (Disk n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
    (Metric.nonempty_closedBall.mpr zero_le_one)

private instance diskLocal (n : ℕ) : LocallyPathConnectedSpace (Disk n) := by
  apply LocallyPathConnectedSpace.of_bases
    (fun z => IsInducing.subtypeVal.basis_nhds (Metric.nhds_basis_ball (x := z.val)))
  intro z r hr
  rw [IsInducing.subtypeVal.isPathConnected_iff]
  change IsPathConnected (Subtype.val '' (Subtype.val ⁻¹' Metric.ball z.val r))
  rw [Subtype.image_preimage_val]
  exact ((convex_closedBall _ _).inter (convex_ball _ _)).isPathConnected
    ⟨z.val, z.property, Metric.mem_ball_self hr⟩

variable {X : Type u} [TopologicalSpace X] [CWStructure X]
  {E : Type v} [TopologicalSpace E] {p : E → X}

theorem diskLift (hp : IsCoveringMap p) (n : ℕ) (c : Cell X n) (z : Disk n)
    (y : E) (hy : p y = characteristic X n c z) :
    ∃! f : C(Disk n,E), (∀ w, p (f w) = characteristic X n c w) ∧ f z = y := by
  obtain ⟨f,⟨e,h⟩,hu⟩ := hp.existsUnique_continuousMap_lifts (characteristic X n c) z y hy
  exact ⟨f,⟨congrFun h,e⟩,fun g hg => hu g ⟨hg.2,funext hg.1⟩⟩

theorem deckOrbit : Spec.deckOrbit.{u} := by
  intro X _ _ _ b
  obtain ⟨hl,hc,hs⟩ := localConditions X
  have hp := (HCover.universalCover.{u,u} X hs b).1
  refine ⟨hp, ?_⟩
  intro n c
  let z : Disk n := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have h := covering_to_library hp
  constructor
  · obtain ⟨y,hy⟩ := hp.1 (characteristic X n c z)
    obtain ⟨f,hf,_⟩ := diskLift h n c z y hy
    exact ⟨f,hf.1⟩
  intro f k hf hk
  obtain ⟨g,hg,hu⟩ := HCover.simplyTransitive (f z) (k z) ((hf z).trans (hk z).symm)
  refine ⟨g,?_, fun a ha => hu a (ha z)⟩
  exact congrFun (h.eq_of_comp_eq ((HCover.continuous_prepend g).comp f.continuous)
    k.continuous (funext fun w => (hf w).trans (hk w).symm) z hg)

@[instance_reducible] private def cells (p : E → X) : CellStructure E where
  Cell := Lifts p
  characteristic _ f := f.val

private theorem liftInterior (hp : IsCoveringMap p) {n : ℕ} {c : Cell X n}
    {y : E} (hy : p y ∈ openCell X n c) :
    ∃ f : Lifts p n, y ∈ range (f.val ∘ interiorInclusion n) := by
  obtain ⟨z,hz⟩ := hy
  obtain ⟨f,⟨hf,e⟩,_⟩ := diskLift hp n c (interiorInclusion n z) y hz.symm
  exact ⟨⟨f,c,hf⟩,z,e⟩

private theorem weakLift (hp : IsCoveringMap p) (B : Set E)
    (h : ∀ n (f : Lifts p n), IsClosed (f.val ⁻¹' B)) : IsClosed B := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨U,ho,hu,hi⟩ := hp.isLocalHomeomorph.isLocallyInjective y
  let V := p '' (U ∩ Bᶜ)
  have hv : IsOpen V := by
    rw [← isClosed_compl_iff, CWStructure.weak_topology]
    intro n c
    rw [preimage_compl, isClosed_compl_iff, isOpen_iff_forall_mem_open]
    rintro z ⟨w,⟨hw,hb⟩,he⟩
    obtain ⟨f,⟨hf,rfl⟩,_⟩ := diskLift hp n c z w he
    refine ⟨f ⁻¹' (U ∩ Bᶜ), ?_, (ho.preimage f.continuous).inter
      (isOpen_compl_iff.mpr (h n ⟨f,c,hf⟩)), hw,hb⟩
    exact fun a ha => ⟨f a,ha,hf a⟩
  refine ⟨U ∩ p ⁻¹' V, ?_,ho.inter (hv.preimage hp.continuous),hu,y,⟨hu,hy⟩,rfl⟩
  rintro w ⟨hw,a,⟨ha,hb⟩,he⟩
  exact hi ha hw he ▸ hb

/-- Over compact K only finitely many lifted interiors of a given cell are needed.
Use a finite cover of the closed incidence relation in K × D. -/
private theorem finiteLifts (hp : IsCoveringMap p) {K : Set E} (hk : IsCompact K)
    (n : ℕ) (c : Cell X n) :
    ∃ F : Finset (Lifts p n), ∀ y ∈ K, p y ∈ openCell X n c →
      ∃ f ∈ F, y ∈ range (f.val ∘ interiorInclusion n) := by
  classical
  let I := {f : C(Disk n,E) // ∀ z, p (f z) = characteristic X n c z} ×
    {U : Set E // IsOpen U ∧ U.InjOn p}
  let V (i : I) : Set (E × Disk n) := i.2.val ×ˢ (i.1.val ⁻¹' i.2.val)
  have hV (i : I) : IsOpen (V i) :=
    i.2.property.1.prod (i.2.property.1.preimage i.1.val.continuous)
  have hK := (hk.prod (isCompact_univ (X := Disk n))).inter_right
    (isClosed_eq (hp.continuous.comp continuous_fst)
      ((characteristic X n c).continuous.comp continuous_snd))
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover V hV (by
    rintro ⟨y,z⟩ ⟨_,he⟩
    obtain ⟨f,⟨hf,e⟩,_⟩ := diskLift hp n c z y he
    obtain ⟨U,ho,hu,hi⟩ := hp.isLocalHomeomorph.isLocallyInjective y
    exact mem_iUnion.mpr ⟨(⟨f,hf⟩,⟨U,ho,hi⟩),hu,show f z ∈ U from e.symm ▸ hu⟩)
  let j (i : I) : Lifts p n := ⟨i.1.val,c,i.1.property⟩
  refine ⟨t.image j,?_⟩
  rintro y hy ⟨z,hz⟩
  obtain ⟨i,hi,ha,hb⟩ := mem_iUnion₂.mp
    (ht (a := (y,interiorInclusion n z)) ⟨⟨hy,mem_univ _⟩,hz.symm⟩)
  exact ⟨j i,Finset.mem_image_of_mem j hi,z,
    i.2.property.2 hb ha ((i.1.property _).trans hz)⟩

private theorem preimageComplex [CWStructure E] (hp : IsCoveringMap p)
    (e : ∀ n, Lifts p n ≃ Cell E n)
    (he : ∀ n f, characteristic E n (e n f) = f.val) (A : Subcomplex X) :
    ∃ B : Subcomplex E, B.carrier = p ⁻¹' A.carrier := by
  let S (n : ℕ) := {d : Cell E n | openCell E n d ⊆ p ⁻¹' A.carrier}
  have h : (⋃ (n : ℕ) (d : S n), openCell E n d.val) = p ⁻¹' A.carrier := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => iUnion_subset fun d => d.property
    intro y hy
    obtain ⟨n,c,z,hz⟩ := mem_iUnion₂.mp (show p y ∈ A.carrier from hy)
    obtain ⟨f,⟨hf,ef⟩,_⟩ := diskLift hp n c.val (interiorInclusion n z) y hz.symm
    let l : Lifts p n := ⟨f,c.val,hf⟩
    have eq (w : OpenDisk n) : interiorMap E n (e n l) w = f (interiorInclusion n w) := by
      unfold interiorMap
      rw [he]
      rfl
    have hs : e n l ∈ S n := by
      rintro _ ⟨w,rfl⟩
      exact mem_iUnion₂.mpr ⟨n,c,w,((congrArg p (eq w)).trans (hf _)).symm⟩
    exact mem_iUnion₂.mpr ⟨n,⟨e n l,hs⟩,z,(eq z).trans ef⟩
  refine ⟨⟨S,?_⟩,h⟩
  intro n d hd
  rw [h]
  exact closure_minimal hd ((CWTopology.closed A).preimage hp.continuous)

private theorem liftedCW (hp : IsCoveringMap p) :
    ∃ C : CWStructure E, C.toCellStructure = cells p := by
  classical
  let : T2Space E := by
    constructor
    intro x y h
    by_cases e : p x = p y
    · exact hp.isSeparatedMap x y e h
    obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation e
    exact ⟨p ⁻¹' U,p ⁻¹' V,hu.preimage hp.continuous,hv.preimage hp.continuous,
      hx,hy,hd.preimage p⟩
  let _ := cells p
  apply weakCWConstructor
  · intro n f
    obtain ⟨c,hc⟩ := f.property
    have he : p ∘ interiorMap E n f = interiorMap X n c :=
      funext fun z => hc (interiorInclusion n z)
    exact IsEmbedding.of_comp (f := interiorMap E n f) (g := p)
      ((characteristic E n f).continuous.comp (continuous_subtype_val.subtype_mk _))
      hp.continuous (he.symm ▸ CWStructure.interior_embedding n c)
  · rintro ⟨n,f⟩ _ ⟨m,g⟩ _ h
    apply disjoint_left.mpr
    rintro y ⟨z,hz⟩ ⟨w,hw⟩
    obtain ⟨c,hc⟩ := f.property
    obtain ⟨d,hd⟩ := g.property
    have ez : interiorMap X n c z = p y :=
      (hc (interiorInclusion n z)).symm.trans (congrArg p hz)
    have ew : interiorMap X m d w = p y :=
      (hd (interiorInclusion m w)).symm.trans (congrArg p hw)
    have he : (⟨n,c⟩ : Σ k, Cell X k) = ⟨m,d⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) (p y)
        ⟨z,ez⟩ ⟨w,ew⟩
    cases he
    have hwz := (CWStructure.interior_embedding n c).injective (ew.trans ez.symm)
    subst w
    apply h
    have e : f.val = g.val := (diskLift hp n c (interiorInclusion n z) y ez.symm).unique
      ⟨hc,hz⟩ ⟨hd,hw⟩
    exact congrArg (Sigma.mk n) (Subtype.ext e)
  · apply eq_univ_of_forall
    intro y
    have hy : p y ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c := by
      rw [CWStructure.cover]; exact mem_univ _
    obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hy
    obtain ⟨f,hf⟩ := liftInterior hp hc
    exact mem_iUnion₂.mpr ⟨n,f,hf⟩
  · intro n f z _
    obtain ⟨c,hc⟩ := f.property
    have hy : p (boundaryMap E n f z) ∈ skeletonLT X n := by
      change p (f.val (boundaryInclusion n z)) ∈ _
      rw [hc]
      exact CWStructure.boundary_lands n c (mem_univ z)
    obtain ⟨m,hm,hg⟩ := mem_iUnion₂.mp hy
    obtain ⟨d,hd⟩ := mem_iUnion.mp hg
    obtain ⟨g,hg⟩ := liftInterior hp hd
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨g,hg⟩⟩
  · intro n f
    obtain ⟨c,hc⟩ := f.property
    obtain ⟨F,hF⟩ := CWStructure.closure_finite n c
    have hk : IsCompact (closedCell E n f) := isCompact_range f.val.continuous
    choose G hG using finiteLifts hp hk
    let H (i : Σ m, Cell X m) : Finset (Σ m, Cell E m) :=
      (G i.1 i.2).image (Sigma.mk i.1)
    refine ⟨F.biUnion H,?_⟩
    intro y hy
    have hpy : p y ∈ closedCell X n c := by
      obtain ⟨z,rfl⟩ := hy
      exact ⟨z,(hc z).symm⟩
    obtain ⟨⟨m,d⟩,hd,he⟩ := mem_iUnion₂.mp (hF hpy)
    obtain ⟨g,hg,hgy⟩ := hG m d y hy he
    exact mem_iUnion₂.mpr ⟨⟨m,g⟩,Finset.mem_biUnion.mpr
      ⟨⟨m,d⟩,hd,Finset.mem_image_of_mem _ hg⟩,hgy⟩
  · exact fun B => ⟨fun h n f => h.preimage f.val.continuous, weakLift hp B⟩

theorem liftedStructure : Spec.liftedStructure.{u,v} := by
  intro X _ _ E _ p hp
  have h := covering_to_library hp
  refine ⟨diskLift h,?_⟩
  obtain ⟨C,hC⟩ := liftedCW h
  let e : ∀ n, Lifts p n ≃ @Cell E _ C.toCellStructure n :=
    fun n => Equiv.cast (congrArg (fun S => @Cell E _ S n) hC.symm)
  have he : ∀ n f, characteristic E n (e n f) = f.val := by
    intro n f
    change @characteristic E _ C.toCellStructure n
      (Equiv.cast (congrArg (fun S => @Cell E _ S n) hC.symm) f) = _
    generalize C.toCellStructure = T at hC ⊢
    subst T
    rfl
  exact ⟨C,e,he,preimageComplex h e he⟩

end JointTopology.Homotopy.HCellCover
