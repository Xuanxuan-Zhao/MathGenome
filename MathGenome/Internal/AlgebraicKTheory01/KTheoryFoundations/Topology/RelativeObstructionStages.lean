import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeObstructionStages
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Topology
open P202.Cellular P202Specs.CellularChains P202Specs.Topology
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.ChainLES
open P202.Topology.CellularApproximation
open scoped MonoidAlgebra

universe u v w

namespace KTheoryFoundations.RelativeObstructionStages

open RelativeObstructionStageSpec
open CoverHomologySpec

abbrev relativeObstructionStage := @RelativeObstructionStageSpec.relativeObstructionStage

open private cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

section Subcomplex

variable {X : Type u} [TopologicalSpace X] [CWStructure X] (B : Subcomplex X)

/-- The restricted characteristic disk of a selected cell. -/
def subcomplexCharacteristic (j : ℕ) (c : B.cells j) : C(Disk j, B) :=
  ⟨fun z => ⟨characteristic X j c.val z, selected_disk_mem B c.val c.property z⟩,
    (characteristic X j c.val).continuous.subtype_mk _⟩

@[instance_reducible] def subcomplexCellStructure : CellStructure B where
  Cell j := B.cells j
  characteristic := subcomplexCharacteristic B

private lemma subcomplexOpenCell (j : ℕ) (c : B.cells j) :
    letI := subcomplexCellStructure B
    openCell B j c = (Subtype.val : B → X) ⁻¹' openCell X j c.val := by
  letI := subcomplexCellStructure B
  ext x
  exact ⟨fun ⟨z,hz⟩ => ⟨z,congrArg Subtype.val hz⟩,
    fun ⟨z,hz⟩ => ⟨z,Subtype.ext hz⟩⟩

private def ambientCell (c : Σ j, B.cells j) : Σ j, Cell X j := ⟨c.1, c.2.val⟩

private lemma ambientCell_injective : Function.Injective (ambientCell B) :=
  Function.Injective.sigma_map Function.injective_id (fun _ => Subtype.val_injective)

private lemma subcomplex_skeleton (k : ℕ) :
    letI := subcomplexCellStructure B
    skeletonLT B k = (Subtype.val : B → X) ⁻¹' skeletonLT X k := by
  letI := subcomplexCellStructure B
  ext x
  simp only [skeletonLT, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨j,hj,c,hc⟩
    exact ⟨j,hj,c.val,by rwa [subcomplexOpenCell] at hc⟩
  · rintro ⟨j,hj,c,hc⟩
    exact ⟨j,hj,⟨c,cell_selected x.property hc⟩,by rwa [subcomplexOpenCell]⟩

/-- A subcomplex inherits the CW topology and the selected characteristic disks. -/
@[instance_reducible] def subcomplexCWStructure : CWStructure B := by
  classical
  letI := subcomplexCellStructure B
  letI : T2Space X := CWStructure.hausdorff
  apply P202.Topology.cwStructureOfWeak
  · intro j c
    apply (IsEmbedding.of_comp_iff (f := interiorMap B j c)
      (g := (Subtype.val : B → X)) IsEmbedding.subtypeVal).mp
    exact CWStructure.interior_embedding j c.val
  · intro c _ d _ hcd
    change Disjoint (openCell B c.1 c.2) (openCell B d.1 d.2)
    rw [subcomplexOpenCell, subcomplexOpenCell]
    apply Disjoint.preimage
    apply CWStructure.disjoint_interiors (mem_univ (ambientCell B c))
      (mem_univ (ambientCell B d))
    exact fun h => hcd (ambientCell_injective B h)
  · apply eq_univ_of_forall
    intro x
    obtain ⟨j,c,hc⟩ := mem_iUnion₂.mp x.property
    exact mem_iUnion₂.mpr ⟨j,c,by rwa [subcomplexOpenCell]⟩
  · intro j c z _
    rw [subcomplex_skeleton, mem_preimage]
    exact CWStructure.boundary_lands j c.val (mem_univ z)
  · intro j c
    obtain ⟨F, hF⟩ := CWStructure.closure_finite j c.val
    have hfinite : (ambientCell B ⁻¹' (F : Set (Σ m, Cell X m))).Finite :=
      Set.Finite.preimage (fun _ _ _ _ h => ambientCell_injective B h) F.finite_toSet
    refine ⟨hfinite.toFinset, ?_⟩
    rintro x ⟨z,hz⟩
    obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp (hF ⟨z,congrArg Subtype.val hz⟩)
    let e : Σ j, B.cells j := ⟨d.1,⟨d.2,cell_selected x.property hx⟩⟩
    exact mem_iUnion₂.mpr ⟨e,hfinite.mem_toFinset.mpr hd,by rwa [subcomplexOpenCell]⟩
  · intro S
    constructor
    · intro h j c
      exact h.preimage (subcomplexCharacteristic B j c).continuous
    · intro h
      let T := (Subtype.val : B → X) '' S
      have hT : T ⊆ B.carrier := fun _ ⟨x,_,hx⟩ => hx ▸ x.property
      have hpre : (Subtype.val : B → X) ⁻¹' T = S :=
        preimage_image_eq _ Subtype.val_injective
      rw [← hpre, P202.Topology.subcomplexWeakTopology B T hT]
      intro j c hc
      have hj := h j ⟨c,hc⟩
      rw [← hpre] at hj
      exact hj

end Subcomplex

section LiftedStages

variable {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Z)) [CWStructure Z]
  (hp : Covering p) (A : Subcomplex Z)

private abbrev liftedStageSubcomplex (n : ℕ) :=
  CoverHomology.liftedSubcomplex p hp (withSkeletonLT A (n + 1))

private lemma liftedStageSubcomplex_carrier (n : ℕ) :
    letI := CoverHomology.liftedCWStructure p hp
    (liftedStageSubcomplex p hp A n).carrier = relativeObstructionStage p A n := by
  letI := CoverHomology.liftedCWStructure p hp
  rw [CoverHomology.liftedSubcomplex_carrier, withSkeletonLT_carrier]
  rfl

open private liftedCharacteristic_center liftedCharacteristic_projects center_injective
  baseCell_center from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

/-- The CW structure obtained by restricting the lifted cells to the stage. -/
@[instance_reducible] def relativeObstructionStageCW (n : ℕ) :
    CWStructure (relativeObstructionStage p A n) := by
  letI := CoverHomology.liftedCWStructure p hp
  exact liftedStageSubcomplex_carrier p hp A n ▸ subcomplexCWStructure (liftedStageSubcomplex p hp A n)

theorem relativeObstructionStageCells :
    RelativeObstructionStageSpec.relativeObstructionStageCells.{u,v} := by
  intro Z E p hp _ A n
  letI := CoverHomology.liftedCWStructure p hp
  let B := liftedStageSubcomplex p hp A n
  have aux (S : Set E) (hS : B.carrier = S) :
      letI : CWStructure S := hS ▸ subcomplexCWStructure B
      ∃ e : ∀ j : ℕ, Cell S j ≃ selectedLiftedCenters p A n j,
        ∀ j c, ∃ d : Cell Z j, (d ∈ A.cells j ∨ j ≤ n) ∧
          (∀ x, p (characteristic S j c x).val = characteristic Z j d x) ∧
          (characteristic S j c (RelativeObstructionStageSpec.diskCenter j)).val =
            (e j c).val := by
    subst S
    letI := subcomplexCWStructure B
    have hc (j : ℕ) (c : B.cells j) :
        CoverHomology.baseCell p c.val ∈ A.cells j ∨ j ≤ n :=
      c.property.elim Or.inl (fun h => Or.inr (Nat.le_of_lt_succ h))
    let e (j : ℕ) : B.cells j ≃ selectedLiftedCenters p A n j :=
      { toFun := fun c => ⟨c.val.val, CoverHomology.baseCell p c.val, hc j c, baseCell_center p c.val⟩
        invFun := fun x => by
          let c : CoverHomology.LiftedCell p j :=
            ⟨x.val, x.property.choose, x.property.choose_spec.2⟩
          have heq : CoverHomology.baseCell p c = x.property.choose :=
            center_injective j ((baseCell_center p c).symm.trans x.property.choose_spec.2)
          refine ⟨c, ?_⟩
          change CoverHomology.baseCell p c ∈ A.cells j ∨ j < n + 1
          rw [heq]
          exact x.property.choose_spec.1.elim Or.inl (fun h => Or.inr (Nat.lt_succ_of_le h))
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    refine ⟨e, fun j c => ⟨CoverHomology.baseCell p c.val, hc j c, ?_, ?_⟩⟩
    · intro x
      exact congrArg (fun f : C(Disk j, Z) => f x) (liftedCharacteristic_projects p hp c.val)
    · exact liftedCharacteristic_center p hp c.val
  exact ⟨relativeObstructionStageCW p hp A n,
    aux _ (liftedStageSubcomplex_carrier p hp A n)⟩

end LiftedStages

section RelativeCompression

variable {X : Type u} [TopologicalSpace X] [CWStructure X]

/-- Restrict a subcomplex to the cells shared with another subcomplex. -/
private def intersectionSubcomplex (A B : Subcomplex X) : Subcomplex X where
  cells j := A.cells j ∩ B.cells j
  contains_closures := by
    intro j c hc x hx
    have ha := A.contains_closures j c hc.1 hx
    have hb := B.contains_closures j c hc.2 hx
    obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨m, ⟨d.val, d.property, cell_selected hb hd⟩, hd⟩

private lemma intersectionSubcomplex_carrier (A B : Subcomplex X) :
    (intersectionSubcomplex A B).carrier = A.carrier ∩ B.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,c,hc⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨j,⟨c.val,c.property.1⟩,hc⟩,
      mem_iUnion₂.mpr ⟨j,⟨c.val,c.property.2⟩,hc⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨j,c,hc⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨j,⟨c.val,c.property,cell_selected hb hc⟩,hc⟩

private def omitCell (A : Subcomplex X) (k : ℕ) (c : Cell X k)
    (h : ∀ (j : ℕ) (d : A.cells j), (⟨j,d.val⟩ : Σ m, Cell X m) ≠ ⟨k,c⟩ →
      Disjoint (closedCell X j d.val) (openCell X k c)) : Subcomplex X where
  cells j := {d ∈ A.cells j | (⟨j,d⟩ : Σ m, Cell X m) ≠ ⟨k,c⟩}
  contains_closures := by
    intro j d hd x hx
    have hx' := hx
    rw [P202.Topology.closureOpenCell] at hx'
    obtain ⟨m,e,he⟩ := mem_iUnion₂.mp (A.contains_closures j d hd.1 hx)
    refine mem_iUnion₂.mpr ⟨m,⟨e.val,e.property,?_⟩,he⟩
    intro heq
    apply Set.disjoint_left.mp (h j ⟨d,hd.1⟩ hd.2) hx'
    cases heq
    exact he

private lemma omitCell_carrier (A : Subcomplex X) (k : ℕ) (c : Cell X k) (h) :
    (omitCell A k c h).carrier = A.carrier \ openCell X k c := by
  ext x
  constructor
  · intro hx
    obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨m,⟨d.val,d.property.1⟩,hd⟩, fun hc =>
      d.property.2 (cellIndex_unique hd hc)⟩
  · rintro ⟨hx,hnot⟩
    obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨m,⟨d.val,d.property,?_⟩,hd⟩
    intro heq
    apply hnot
    cases heq
    exact hd

private lemma disjoint_of_maximal_outside {A B : Subcomplex X} {k : ℕ}
    {c : Cell X k} (hc : c ∉ B.cells k)
    (hmax : ∀ j (d : A.cells j), d.val ∉ B.cells j → j ≤ k)
    (j : ℕ) (d : A.cells j) (hne : (⟨j,d.val⟩ : Σ m, Cell X m) ≠ ⟨k,c⟩) :
    Disjoint (closedCell X j d.val) (openCell X k c) := by
  refine Set.disjoint_left.mpr (fun x hx hxc => ?_)
  by_cases hd : d.val ∈ B.cells j
  · obtain ⟨z,rfl⟩ := hx
    exact hc (cell_selected (selected_disk_mem B d.val hd z) hxc)
  · rcases closedCell_subset_openCell_union_skeletonLT j d.val hx with ho | hs
    · exact hne (cellIndex_unique ho hxc)
    · exact Set.disjoint_left.mp (P202.Topology.openCellDisjointSkeletonLT k c) hxc
        (skeletonLT_subset X (hmax j d hd) hs)

/-- Remove a maximal cell outside the fixed subcomplex. Higher selected cells
lie in the fixed subcomplex, whose closed cells avoid the cell being removed. -/
private lemma removeCellFromDisk {A B : Subcomplex X} {j k : ℕ} (hjk : j < k)
    (c : Cell X k) (hcA : c ∈ A.cells k) (hcB : c ∉ B.cells k)
    (hmax : ∀ l (d : A.cells l), d.val ∉ B.cells l → l ≤ k)
    (f : C(Disk j, A))
    (hf : ∀ z : Sphere j, (f (boundaryInclusion j z)).val ∈ B.carrier) :
    ∃ g : C(Disk j, A),
      (∀ z, (g z).val ∉ openCell X k c) ∧
      Nonempty (f.HomotopyRel g (range (boundaryInclusion j))) := by
  classical
  let A' := omitCell A k c (disjoint_of_maximal_outside hcB hmax)
  let U : Set A := (Subtype.val : A → X) ⁻¹' openCell X k c
  have hUc : Uᶜ = (Subtype.val : A → X) ⁻¹' A'.carrier := by
    ext x
    rw [mem_preimage, omitCell_carrier]
    change x.val ∉ openCell X k c ↔ x.val ∈ A.carrier ∧ x.val ∉ openCell X k c
    simp [x.property]
  have hClosed : IsClosed Uᶜ := hUc ▸ (P202.Topology.subcomplexClosed A').preimage
    (continuous_subtype_val : Continuous (Subtype.val : A → X))
  have hU : IsOpen U := isClosed_compl_iff.mp hClosed
  obtain ⟨g, H, y, hzero, hone, hfix, hmiss⟩ :=
    P202.Topology.avoidHigherCell j k hjk U hU (topCellChart A k c hcA) f
  let q : OpenDisk k := (cellHomeomorph k c).symm ⟨y.val.val,y.property⟩
  have hq : interiorMap X k c q = y.val.val :=
    congrArg Subtype.val ((cellHomeomorph k c).apply_symm_apply ⟨y.val.val,y.property⟩)
  let K := intersectionSubcomplex A (P202.Homology.CellLocalization.skeletalSubcomplex X (k + 1))
  have hK (x : X) : x ∈ K.carrier ↔ x ∈ A.carrier ∧ x ∈ skeletonLT X (k + 1) := by
    rw [intersectionSubcomplex_carrier, P202.Homology.CellLocalization.skeletalSubcomplex_carrier]
    rfl
  have hcK : c ∈ K.cells k := ⟨hcA, Nat.lt_succ_self _⟩
  have htop (l : ℕ) : (K.cells l).Nonempty → l ≤ k := by
    rintro ⟨d, hd⟩
    exact Nat.le_of_lt_succ hd.2
  obtain ⟨R,hRzero,hRfix,hRone⟩ := puncturedSubcomplexDeformation K k c hcK htop q
  let S : Set (Disk j × Interval) := {z | (g z.1).val ∈ K.carrier}
  let T : Set (Disk j × Interval) := {z | (g z.1).val ∉ openCell X k c}
  have hSclosed : IsClosed S := (P202.Topology.subcomplexClosed K).preimage
    (continuous_subtype_val.comp (g.continuous.comp continuous_fst))
  have hTclosed : IsClosed T := hClosed.preimage (g.continuous.comp continuous_fst)
  have hST : S ∪ T = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : (g z.1).val ∈ openCell X k c
    · exact Or.inl ((hK _).mpr ⟨(g z.1).property,
        mem_iUnion₂.mpr ⟨k, Nat.lt_succ_self k, mem_iUnion.mpr ⟨c,hz⟩⟩⟩)
    · exact Or.inr hz
  let lift : S → {x : K // x.val ≠ interiorMap X k c q} := fun z =>
    ⟨⟨(g z.val.1).val, z.property⟩, fun h =>
      hmiss z.val.1 (Subtype.ext (h.trans hq))⟩
  have hLift : Continuous lift := by
    have h0 : Continuous (fun z : S => (g z.val.1).val) :=
      continuous_subtype_val.comp (g.continuous.comp
        (continuous_fst.comp continuous_subtype_val))
    have h1 : Continuous (fun z : S => (⟨(g z.val.1).val,z.property⟩ : K)) :=
      h0.subtype_mk _
    exact h1.subtype_mk _
  let value (z : Disk j × Interval) : A :=
    if h : z ∈ S then
      let x := R (lift ⟨z,h⟩, z.2)
      ⟨x.val, ((hK _).mp x.property).1⟩
    else g z.1
  have hvalue (z : T) : value z.val = g z.val.1 := by
    dsimp only [value]
    split
    · rename_i hz
      exact Subtype.ext (congrArg (Subtype.val : K → X) (hRfix (lift ⟨z.val,hz⟩) _ z.property))
    · rfl
  have hval_S : ContinuousOn value S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont := (continuous_subtype_val.comp (R.continuous.comp
      (hLift.prodMk (continuous_snd.comp continuous_subtype_val)))).subtype_mk
        (fun z => ((hK _).mp (R (lift z,z.val.2)).property).1)
    refine hcont.congr (fun z => ?_)
    change _ = value z.val
    dsimp only [value]
    rw [dite_eq_left z.property]
    rfl
  have hval_T : ContinuousOn value T := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (g.continuous.comp (continuous_fst.comp continuous_subtype_val)).congr
      (fun z => (hvalue z).symm)
  have hval : Continuous value := continuousOn_univ.mp
    (hST ▸ hval_S.union_of_isClosed hval_T hSclosed hTclosed)
  let g' : C(Disk j,A) := ⟨fun z => value (z,1),
    hval.comp (continuous_id.prodMk continuous_const)⟩
  have hgb (z : Sphere j) : (g (boundaryInclusion j z)).val ∉ openCell X k c := by
    have hfb : (f (boundaryInclusion j z)).val ∉ openCell X k c :=
      fun he => hcB (cell_selected (hf z) he)
    rw [← hone, hfix _ _ hfb]
    exact hfb
  let H₀ : f.HomotopyRel g (range (boundaryInclusion j)) :=
    { toFun := fun z => H (z.2,z.1)
      continuous_toFun := H.continuous.comp continuous_swap
      map_zero_left := hzero
      map_one_left := hone
      prop' := by
        intro t z hz
        obtain ⟨w,rfl⟩ := hz
        exact hfix _ t (fun he => hcB (cell_selected (hf w) he)) }
  let H₁ : g.HomotopyRel g' (range (boundaryInclusion j)) :=
    { toFun := fun z => value (z.2,z.1)
      continuous_toFun := hval.comp continuous_swap
      map_zero_left := by
        intro z
        change value (z,0) = g z
        dsimp only [value]
        split
        · rename_i hz
          exact Subtype.ext (congrArg (Subtype.val : K → X) (hRzero (lift ⟨(z,0),hz⟩)))
        · rfl
      map_one_left := fun _ => rfl
      prop' := by
        intro t z hz
        obtain ⟨w,rfl⟩ := hz
        exact hvalue ⟨(boundaryInclusion j w,t),hgb w⟩ }
  refine ⟨g', ?_, ⟨H₀.trans H₁⟩⟩
  intro z
  change (value (z,1)).val ∉ _
  dsimp only [value]
  split
  · rename_i hz
    have hR := hRone (lift ⟨(z,1),hz⟩)
    rw [withoutTopCell_carrier] at hR
    exact hR.2
  · rename_i hz
    intro ho
    have hmem : (z, (1 : Interval)) ∈ S ∪ T := by rw [hST]; trivial
    exact hmem.elim hz (fun hn => hn ho)


/-- If a subcomplex contains the (n)-skeleton, every disk of dimension
at most (n) with boundary in the subcomplex compresses relative to the boundary. -/
theorem subcomplexCompressesDisksThrough (B : Subcomplex X) (n : ℕ)
    (hB : skeletonLT X (n + 1) ⊆ B.carrier) :
    CompressesDisksThrough B.carrier n := by
  classical
  intro j hj f hf
  have compress : ∀ M : ℕ, ∀ (A : Subcomplex X) (hA : A.IsFinite)
      (f : C(Disk j, X)), range f ⊆ A.carrier →
      (∀ z : Sphere j, f (boundaryInclusion j z) ∈ B.carrier) →
      {d : Σ m, Cell X m | d.2 ∈ A.cells d.1}.ncard = M →
      ∃ g : C(Disk j, X), range g ⊆ B.carrier ∧
        Nonempty (f.HomotopyRel g (range (boundaryInclusion j))) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro A hA f hfA hfB hM
      let outside := {d : Σ m, Cell X m | d.2 ∈ A.cells d.1 ∧ d.2 ∉ B.cells d.1}
      by_cases hnon : outside.Nonempty
      · have hfinite : outside.Finite := hA.subset (fun _ hd => hd.1)
        obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image hfinite.toFinset Sigma.fst
          (hfinite.toFinset_nonempty.mpr hnon)
        have hd' : d ∈ outside := hfinite.mem_toFinset.mp hd
        have hjk : j < d.1 := by
          by_contra! h
          obtain ⟨z,hz⟩ : (openCell X d.1 d.2).Nonempty :=
            ⟨interiorMap X d.1 d.2 ⟨0,Metric.mem_ball_self (by norm_num)⟩, mem_range_self _⟩
          exact hd'.2 (cell_selected
            (hB (mem_iUnion₂.mpr ⟨d.1, Nat.lt_succ_of_le (h.trans hj), mem_iUnion.mpr ⟨d.2,hz⟩⟩)) hz)
        have htop (k : ℕ) (c : A.cells k) (hc : c.val ∉ B.cells k) : k ≤ d.1 :=
          hmax ⟨k,c.val⟩ (hfinite.mem_toFinset.mpr ⟨c.property,hc⟩)
        let fA : C(Disk j, A) := ⟨fun z => ⟨f z,hfA (mem_range_self z)⟩,
          f.continuous.subtype_mk _⟩
        obtain ⟨g,hg,⟨H⟩⟩ := removeCellFromDisk hjk d.2 hd'.1 hd'.2 htop fA hfB
        let A' := omitCell A d.1 d.2 (disjoint_of_maximal_outside hd'.2 htop)
        have hfinite' : A'.IsFinite := hA.subset (fun _ hmem => hmem.1)
        have hlt : {c : Σ m, Cell X m | c.2 ∈ A'.cells c.1}.ncard < M := by
          rw [← hM]
          have hEq : {c : Σ m, Cell X m | c.2 ∈ A'.cells c.1} =
              {c : Σ m, Cell X m | c.2 ∈ A.cells c.1} \ {d} := by
            ext c
            simp only [A', omitCell, mem_ofPred_eq, mem_sdiff, mem_singleton_iff, Sigma.eta]
          rw [hEq]
          exact Set.ncard_sdiff_singleton_lt_of_mem hd'.1 hA
        let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
        let g' := v.comp g
        let H' : f.HomotopyRel g' (range (boundaryInclusion j)) :=
          { toFun := fun z => (H z).val
            continuous_toFun := continuous_subtype_val.comp H.continuous
            map_zero_left := fun z => congrArg Subtype.val (H.apply_zero z)
            map_one_left := fun z => congrArg Subtype.val (H.apply_one z)
            prop' := fun t z hz => congrArg Subtype.val (H.eq_fst t hz) }
        have hgA' : range g' ⊆ A'.carrier := by
          rintro _ ⟨z,rfl⟩
          rw [omitCell_carrier]
          exact ⟨(g z).property,hg z⟩
        have hgB (z : Sphere j) : g' (boundaryInclusion j z) ∈ B.carrier := by
          rw [← H'.fst_eq_snd (mem_range_self z)]
          exact hfB z
        obtain ⟨l,hl,⟨L⟩⟩ := ih _ hlt A' hfinite' g' hgA' hgB rfl
        exact ⟨l,hl,⟨H'.trans L⟩⟩
      · refine ⟨f, ?_, ⟨ContinuousMap.HomotopyRel.refl f _⟩⟩
        intro x hx
        obtain ⟨k,c,hc⟩ := mem_iUnion₂.mp (hfA hx)
        have hcB : c.val ∈ B.cells k := by
          by_contra h
          exact hnon ⟨⟨k,c.val⟩,c.property,h⟩
        exact mem_iUnion₂.mpr ⟨k,⟨c.val,hcB⟩,hc⟩
  letI : CompactSpace (Disk j) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨A,hA,hfA⟩ := P202.Topology.compactImageFiniteSupport f
  exact compress _ A hA f hfA hf rfl

end RelativeCompression

section Paths

open P202.Topology.CellularApproximation.Cylinder

private instance : Unique (Disk 0) where
  default := RelativeObstructionStageSpec.diskCenter 0
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

private def diskInterval : Disk 1 ≃ₜ Interval :=
  (prismHomeomorph 0).trans (Homeomorph.prodUnique Interval (Disk 0))

private lemma diskInterval_interior (z : Disk 1) :
    ‖z.val‖ < 1 ↔ 0 < ((diskInterval z : Interval) : ℝ) ∧ ((diskInterval z : Interval) : ℝ) < 1 := by
  have h := prismHomeomorph_interior 0 z
  have hzero : ((prismHomeomorph 0 z).2.val : EuclideanSpace ℝ (Fin 0)) = 0 :=
    Subsingleton.elim _ _
  change ‖z.val‖ < 1 ↔ 0 < (((prismHomeomorph 0 z).1 : Interval) : ℝ) ∧
    (((prismHomeomorph 0 z).1 : Interval) : ℝ) < 1
  simpa only [hzero, norm_zero, zero_lt_one, and_true] using h

private lemma diskInterval_endpoints (z : Disk 1) :
    ‖z.val‖ = 1 ↔ diskInterval z = 0 ∨ diskInterval z = 1 := by
  have hint := diskInterval_interior z
  have hz : ‖z.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  have ht := (diskInterval z).property
  constructor
  · intro heq
    by_contra! h
    have h0 : 0 < ((diskInterval z : Interval) : ℝ) :=
      lt_of_le_of_ne ht.1 (fun h0 => h.1 (Subtype.ext h0.symm))
    have h1 : ((diskInterval z : Interval) : ℝ) < 1 :=
      lt_of_le_of_ne ht.2 (fun h1 => h.2 (Subtype.ext h1))
    exact (ne_of_lt (hint.mpr ⟨h0,h1⟩)) heq
  · intro hend
    apply le_antisymm hz
    by_contra! h
    rcases hend with h0 | h1
    · exact (lt_irrefl (0 : ℝ)) (by simpa [h0] using (hint.mp h).1)
    · exact (lt_irrefl (1 : ℝ)) (by simpa [h1] using (hint.mp h).2)

private def diskSquare : Disk 2 ≃ₜ (Interval × Interval) :=
  (prismHomeomorph 1).trans ((Homeomorph.refl Interval).prodCongr diskInterval)

private lemma diskSquare_boundary (z : Disk 2) :
    ‖z.val‖ = 1 ↔ (diskSquare z).1 = 0 ∨ (diskSquare z).1 = 1 ∨
      (diskSquare z).2 = 0 ∨ (diskSquare z).2 = 1 := by
  have hz : ‖z.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  have ht := (diskSquare z).1.property
  have hd : ‖(prismHomeomorph 1 z).2.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (prismHomeomorph 1 z).2.property
  have hint := prismHomeomorph_interior 1 z
  constructor
  · intro heq
    by_contra! h
    have h0 : 0 < (((prismHomeomorph 1 z).1 : Interval) : ℝ) :=
      lt_of_le_of_ne ht.1 (fun he => h.1 (Subtype.ext he.symm))
    have h1 : (((prismHomeomorph 1 z).1 : Interval) : ℝ) < 1 :=
      lt_of_le_of_ne ht.2 (fun he => h.2.1 (Subtype.ext he))
    have h2 : ‖(prismHomeomorph 1 z).2.val‖ < 1 :=
      lt_of_le_of_ne hd (fun he => (diskInterval_endpoints _).mp he |>.elim h.2.2.1 h.2.2.2)
    exact (ne_of_lt (hint.mpr ⟨h0,h1,h2⟩)) heq
  · intro hb
    apply le_antisymm hz
    by_contra! hh
    obtain ⟨h0,h1,h2⟩ := hint.mp hh
    rcases hb with ht | ht | hb | hb
    · change (prismHomeomorph 1 z).1 = 0 at ht
      rw [ht] at h0
      exact (lt_irrefl _) h0
    · change (prismHomeomorph 1 z).1 = 1 at ht
      rw [ht] at h1
      exact (lt_irrefl _) h1
    · exact (ne_of_lt h2) ((diskInterval_endpoints _).mpr (Or.inl hb))
    · exact (ne_of_lt h2) ((diskInterval_endpoints _).mpr (Or.inr hb))

private lemma disk_mem_boundary {j : ℕ} (z : Disk j) (hz : ‖z.val‖ = 1) :
    z ∈ range (boundaryInclusion j) := by
  let w : Sphere j := ⟨z.val, by simpa only [Metric.mem_sphere,dist_zero_right] using hz⟩
  exact ⟨w,Subtype.ext rfl⟩

variable {X : Type u} [TopologicalSpace X] {S : Set X}

private def subspaceInclusion (S : Set X) : C(S,X) := ⟨Subtype.val, continuous_subtype_val⟩

private theorem compressPath (h : CompressesDisksThrough S 2)
    {x y : S} (p : Path x.val y.val) :
    ∃ q : Path x y, p.Homotopic (q.map (subspaceInclusion S).continuous) := by
  let f : C(Disk 1,X) := p.toContinuousMap.comp ⟨diskInterval,diskInterval.continuous⟩
  have hb (z : Sphere 1) : f (boundaryInclusion 1 z) ∈ S := by
    have hz : ‖(boundaryInclusion 1 z).val‖ = 1 := by
      change ‖z.val‖ = 1
      simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    rcases (diskInterval_endpoints _).mp hz with h | h
    · change p (diskInterval (boundaryInclusion 1 z)) ∈ S
      rw [h,p.source]
      exact x.property
    · change p (diskInterval (boundaryInclusion 1 z)) ∈ S
      rw [h,p.target]
      exact y.property
  obtain ⟨g,hg,⟨H⟩⟩ := h 1 (by decide) f hb
  have hd (t : Interval) (ht : t = 0 ∨ t = 1) :
      diskInterval.symm t ∈ range (boundaryInclusion 1) :=
    disk_mem_boundary _ ((diskInterval_endpoints _).mpr (by simpa using ht))
  have hq (t : Interval) (ht : t = 0 ∨ t = 1) : g (diskInterval.symm t) = p t := by
    calc
      _ = f (diskInterval.symm t) := (H.fst_eq_snd (hd t ht)).symm
      _ = _ := congrArg p (diskInterval.apply_symm_apply t)
  let q : Path x y :=
    { toFun := fun t => ⟨g (diskInterval.symm t),hg (mem_range_self _)⟩
      continuous_toFun := (g.continuous.comp diskInterval.symm.continuous).subtype_mk _
      source' := Subtype.ext ((hq 0 (Or.inl rfl)).trans p.source)
      target' := Subtype.ext ((hq 1 (Or.inr rfl)).trans p.target) }
  refine ⟨q, ⟨{
    toFun := fun z => H (z.1,diskInterval.symm z.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (diskInterval.symm.continuous.comp continuous_snd))
    map_zero_left := fun t => (H.apply_zero _).trans
      (congrArg p (diskInterval.apply_symm_apply t))
    map_one_left := fun t => H.apply_one _
    prop' := ?_ }⟩⟩
  intro s t ht
  change H (s,diskInterval.symm t) = p t
  exact (H.eq_fst s (hd t ht)).trans (congrArg p (diskInterval.apply_symm_apply t))

private theorem reflectPathHomotopy (h : CompressesDisksThrough S 2)
    {x y : S} {p q : Path x y}
    (hp : (p.map (subspaceInclusion S).continuous).Homotopic
      (q.map (subspaceInclusion S).continuous)) : p.Homotopic q := by
  obtain ⟨H⟩ := hp
  let f : C(Disk 2,X) := H.toHomotopy.toContinuousMap.comp ⟨diskSquare,diskSquare.continuous⟩
  have hb (z : Sphere 2) : f (boundaryInclusion 2 z) ∈ S := by
    have hz : ‖(boundaryInclusion 2 z).val‖ = 1 := by
      change ‖z.val‖ = 1
      simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    let t := diskSquare (boundaryInclusion 2 z)
    change H t ∈ S
    rcases (diskSquare_boundary _).mp hz with ht | ht | ht | ht
    · change t.1 = 0 at ht
      change H (t.1,t.2) ∈ S
      rw [ht,H.apply_zero]
      exact (p t.2).property
    · change t.1 = 1 at ht
      change H (t.1,t.2) ∈ S
      rw [ht,H.apply_one]
      exact (q t.2).property
    · change t.2 = 0 at ht
      change H (t.1,t.2) ∈ S
      rw [ht,H.source]
      exact x.property
    · change t.2 = 1 at ht
      change H (t.1,t.2) ∈ S
      rw [ht,H.target]
      exact y.property
  obtain ⟨g,hg,⟨K⟩⟩ := h 2 le_rfl f hb
  have hpreserve (z : Interval × Interval)
      (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) :
      g (diskSquare.symm z) = H z := by
    have hb := (diskSquare_boundary (diskSquare.symm z)).mpr (by simpa using hz)
    exact (K.fst_eq_snd (disk_mem_boundary _ hb)).symm.trans
      (congrArg H (diskSquare.apply_symm_apply z))
  refine ⟨{ toFun := fun z => ⟨g (diskSquare.symm z), hg (mem_range_self _)⟩
            continuous_toFun := (g.continuous.comp diskSquare.symm.continuous).subtype_mk _
            map_zero_left := fun z => Subtype.ext ((hpreserve (0,z) (Or.inl rfl)).trans
              (H.apply_zero z))
            map_one_left := fun z => Subtype.ext ((hpreserve (1,z) (Or.inr (Or.inl rfl))).trans
              (H.apply_one z))
            prop' := ?_ }⟩
  intro t z hz
  rcases hz with hz | hz
  · change z = 0 at hz
    subst z
    exact Subtype.ext ((hpreserve (t,0) (Or.inr (Or.inr (Or.inl rfl)))).trans
      ((H.source t).trans (congrArg Subtype.val p.source).symm))
  · change z = 1 at hz
    subst z
    exact Subtype.ext ((hpreserve (t,1) (Or.inr (Or.inr (Or.inr rfl)))).trans
      ((H.target t).trans (congrArg Subtype.val p.target).symm))

private theorem pathConnected_of_compress [PathConnectedSpace X] (hS : S.Nonempty)
    (h : CompressesDisksThrough S 2) : PathConnectedSpace S where
  nonempty := hS.to_subtype
  joined x y := by
    obtain ⟨q,_⟩ := compressPath h (PathConnectedSpace.somePath x.val y.val)
    exact ⟨q⟩

private theorem simplyConnected_of_compress [SimplyConnectedSpace X] (hS : S.Nonempty)
    (h : CompressesDisksThrough S 2) : SimplyConnectedSpace S := by
  refine simply_connected_iff_loops_nullhomotopic.mpr
    ⟨pathConnected_of_compress hS h, fun x p => reflectPathHomotopy h ?_⟩
  exact (simply_connected_iff_paths_homotopic'.mp inferInstance).2 _ _

private theorem fundamentalGroup_bijective_of_compress (h : CompressesDisksThrough S 2)
    (x : S) : Function.Bijective (FundamentalGroup.map (subspaceInclusion S) x) := by
  constructor
  · intro a b hab
    obtain ⟨p,hp⟩ := Quotient.exists_rep a.toPath
    obtain ⟨q,hq⟩ := Quotient.exists_rep b.toPath
    apply congrArg FundamentalGroup.fromPath
    change a.toPath = b.toPath
    rw [← hp, ← hq]
    apply Quotient.sound
    apply reflectPathHomotopy h
    apply Path.Homotopic.Quotient.eq.mp
    have he := congrArg FundamentalGroup.toPath hab
    change a.toPath.map (subspaceInclusion S) = b.toPath.map (subspaceInclusion S) at he
    rw [← hp, ← hq] at he
    exact he
  · intro a
    obtain ⟨p,hp⟩ := Quotient.exists_rep a.toPath
    obtain ⟨q,hq⟩ := compressPath h p
    refine ⟨FundamentalGroup.fromPath ⟦q⟧,?_⟩
    apply congrArg FundamentalGroup.fromPath
    change ⟦q.map (subspaceInclusion S).continuous⟧ = a.toPath
    rw [← hp]
    exact Quotient.sound hq.symm

end Paths

section Connectivity

variable {X : Type u} [TopologicalSpace X] [CWStructure X]

private theorem restrictSubcomplex (B C : Subcomplex X) :
    letI := subcomplexCWStructure C
    ∃ B' : Subcomplex C, B'.carrier = (Subtype.val : C → X) ⁻¹' B.carrier := by
  letI := subcomplexCWStructure C
  apply P202.Topology.CellularApproximation.Cylinder.exists_subcomplex_of_closed_cellUnion
  · exact (P202.Topology.subcomplexClosed B).preimage continuous_subtype_val
  · intro x hx
    obtain ⟨j,c,hc⟩ := mem_iUnion₂.mp x.property
    refine ⟨j,c,?_,?_⟩
    · rwa [subcomplexOpenCell]
    · intro y hy
      rw [subcomplexOpenCell] at hy
      exact mem_iUnion₂.mpr ⟨j,⟨c.val,cell_selected hx hc⟩,hy⟩

private theorem compressesInSubcomplex (B C : Subcomplex X) (n : ℕ)
    (h : skeletonLT X (n + 1) ⊆ B.carrier) :
    CompressesDisksThrough ((Subtype.val : C → X) ⁻¹' B.carrier) n := by
  letI := subcomplexCWStructure C
  obtain ⟨B',hB'⟩ := restrictSubcomplex B C
  rw [← hB']
  apply subcomplexCompressesDisksThrough
  rw [hB', subcomplex_skeleton]
  exact preimage_mono h

private theorem nonempty_of_compress {T : Type u} [TopologicalSpace T] [Nonempty T]
    {S : Set T} (h : CompressesDisksThrough S 2) : S.Nonempty := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  obtain ⟨g,hg,_⟩ := h 0 (by decide) (ContinuousMap.const (Disk 0) t) (fun z => by
    have hz : ‖z.val‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    rw [show z.val = 0 from Subsingleton.elim _ _, norm_zero] at hz
    exact (zero_ne_one hz).elim)
  exact ⟨g default,hg (mem_range_self _)⟩

theorem relativeObstructionStageConnectivity :
    RelativeObstructionStageSpec.relativeObstructionStageConnectivity.{u,v} := by
  intro Z E p hp hE _ A n hn
  letI := hE
  letI : PathConnectedSpace Z := hp.1.pathConnectedSpace p.continuous
  letI := CoverHomology.liftedCWStructure p hp
  let B := liftedStageSubcomplex p hp A n
  let C := liftedStageSubcomplex p hp A (n + 1)
  have hB : skeletonLT E (n + 1) ⊆ B.carrier := by
    rw [liftedStageSubcomplex_carrier, CoverHomology.liftedCellStructure_skeleton p hp]
    exact fun _ h => Or.inr h
  have hcompress := subcomplexCompressesDisksThrough B n hB
  have hcompress₂ : CompressesDisksThrough B.carrier 2 :=
    fun i hi => hcompress i (hi.trans hn)
  have hsimple := simplyConnected_of_compress (nonempty_of_compress hcompress₂) hcompress₂
  have hrel := compressesInSubcomplex B C n hB
  have hdown := subcomplexCompressesDisksThrough (withSkeletonLT A (n + 1)) n
    (by rw [withSkeletonLT_carrier]; exact subset_union_right)
  have hdown₂ : CompressesDisksThrough (stageSet A (n + 1)) 2 := by
    have he := withSkeletonLT_carrier A (n + 1)
    change (withSkeletonLT A (n + 1)).carrier = stageSet A (n + 1) at he
    rw [← he]
    exact fun i hi => hdown i (hi.trans hn)
  refine ⟨?_, ?_,
    pathConnected_of_compress (nonempty_of_compress hdown₂) hdown₂,
    fundamentalGroup_bijective_of_compress hdown₂⟩
  have hb : B.carrier = relativeObstructionStage p A n := liftedStageSubcomplex_carrier p hp A n
  · exact Eq.mp (congrArg (fun S : Set E => SimplyConnectedSpace S) hb) hsimple
  · exact Eq.mp (congrArg₂ (fun (S T : Set E) =>
      CompressesDisksThrough ((Subtype.val : T → E) ⁻¹' S) n)
      (liftedStageSubcomplex_carrier p hp A n)
      (liftedStageSubcomplex_carrier p hp A (n + 1))) hrel

end Connectivity

section LayerChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Z)) [CWStructure Z]
  {Q : Type w} [Group Q] (a : Q →* deck p) (A : Subcomplex Z)

open private stageIntegralIso stageIntegralIso_natural integralChainScalar integralScalar
  integralHomologyIso_comm_scalar stageIntegral_deck absoluteDiskToLayer absoluteDiskToLayer_boundary
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

private abbrev K : TopCat.{v} ⥤ ChainComplex (ModuleCat.{v} ℤ) ℤ := ordinaryFunctor ℤ ℤ

private abbrev stageSkeleton (m : ℕ) := stagePair p (skeletonLT Z m) A.carrier

private abbrev skeletonStep (m : ℕ) : stageSkeleton p A m ⟶ stageSkeleton p A (m + 1) :=
  stageInclusion p (skeletonLT_subset Z (Nat.le_succ m)) A.carrier

private def skeletonLowerToStageLayer (m : ℕ) :
    (stageSkeleton p A m).space ⟶ (stageLayerPair p A m).sub := by
  let f : C((p ⁻¹' skeletonLT Z m : Set E),
      {x : (p ⁻¹' stageSet A (m + 1) : Set E) // p x.val ∈ stageSet A m}) :=
    ⟨fun x => ⟨⟨x.val, Or.inr (skeletonLT_subset Z (Nat.le_succ m) x.property)⟩,
      Or.inr x.property⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  exact TopCat.ofHom f

private lemma stageComparison_kills (m : ℕ) :
    integralRelativeFunctor.map (skeletonStep p A m) ≫
      integralRelativeFunctor.map (skeletonToStageLayer p A m) = 0 := by
  let f := skeletonStep p A m
  let g := skeletonToStageLayer p A m
  let R := stageLayerPair p A m
  have heq : f.map ≫ g.map = skeletonLowerToStageLayer p A m ≫ R.inclusion := rfl
  change relativeMap K f ≫ relativeMap K g = 0
  apply (cancel_epi (projection K (stageSkeleton p A m))).mp
  rw [projection_map_assoc, projection_map, ← Functor.map_comp_assoc, heq,
    Functor.map_comp, Category.assoc]
  change _ ≫ inclusion K R ≫ projection K R = _
  rw [cokernel.condition, comp_zero, comp_zero]

private lemma stageLayerMap_kills (m : ℕ) :
    (forgetChains Q).map (cellularSequence p a A m).f ≫
      (stageIntegralIso p a A (skeletonLT Z (m + 1))).hom ≫
      integralRelativeFunctor.map (skeletonToStageLayer p A m) = 0 := by
  let I := stageIntegralIso p a A (skeletonLT Z m)
  let J := stageIntegralIso p a A (skeletonLT Z (m + 1))
  let f := (forgetChains Q).map (cellularSequence p a A m).f
  have hn : I.inv ≫ f = integralRelativeFunctor.map (skeletonStep p A m) ≫ J.inv :=
    (stageIntegralIso_natural p a A (skeletonLT_subset Z (Nat.le_succ m))).symm
  apply (cancel_epi I.inv).mp
  change I.inv ≫ f ≫ J.hom ≫ _ = _
  rw [← Category.assoc, hn]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_zero]
  exact stageComparison_kills p A m

/-- The chain map induced by the inclusion of the absolute skeleton into the
relative stage. Chains from the preceding skeleton vanish in the relative pair. -/
def stageLayerMap (m : ℕ) :
    (forgetChains Q).obj (layer p a A m) ⟶ ordinary ℤ ℤ (stageLayerPair p A m) :=
  (PreservesCokernel.iso (forgetChains Q) (cellularSequence p a A m).f).hom ≫
    cokernel.desc _ ((stageIntegralIso p a A (skeletonLT Z (m + 1))).hom ≫
      integralRelativeFunctor.map (skeletonToStageLayer p A m)) (stageLayerMap_kills p a A m)

@[reassoc]
theorem stageLayerMap_projection (m : ℕ) :
    (forgetChains Q).map (cellularSequence p a A m).g ≫ stageLayerMap p a A m =
      (stageIntegralIso p a A (skeletonLT Z (m + 1))).hom ≫
        integralRelativeFunctor.map (skeletonToStageLayer p A m) := by
  change (forgetChains Q).map (cokernel.π (cellularSequence p a A m).f) ≫
    stageLayerMap p a A m = _
  rw [stageLayerMap, ← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

theorem stageLayerMap_disk (m : ℕ) (c : Cell Z m) (L : C(Disk m,E))
    (hL : p.comp L = characteristic Z m c) :
    CoverHomology.liftedDiskToLayer p a A m c L hL ≫ stageLayerMap p a A m =
      integralRelativeFunctor.map (diskToStageLayer p A m c L hL) := by
  let D := referenceDiskPair.{v} m
  let f := diskToStageLayer p A m c L hL
  change _ = relativeMap K f
  apply (cancel_epi (projection K D)).mp
  rw [← Category.assoc, projection_map]
  change (projection K D ≫ cokernel.desc _ (absoluteDiskToLayer p a A m c L hL)
    (absoluteDiskToLayer_boundary p a A m c L hL)) ≫ _ = _
  rw [cokernel.π_desc]
  unfold absoluteDiskToLayer
  simp only [Category.assoc, stageLayerMap_projection, Iso.inv_hom_id_assoc]
  change K.map (characteristicToStage p A m c L hL) ≫
      projection K (stageSkeleton p A (m + 1)) ≫
        relativeMap K (skeletonToStageLayer p A m) = _
  rw [projection_map, ← Functor.map_comp_assoc]
  rfl

theorem stageLayerMap_deck (m : ℕ) (q : Q) :
    (integralChainScalar (MonoidAlgebra.of ℤ Q q)).app (layer p a A m) ≫ stageLayerMap p a A m =
      stageLayerMap p a A m ≫ integralRelativeFunctor.map (stageLayerDeck p A m (a q)).asHom := by
  let r := MonoidAlgebra.of ℤ Q q
  let b := (cellularSequence p a A m).g
  let J := stageIntegralIso p a A (skeletonLT Z (m + 1))
  let G := integralRelativeFunctor.map ((stageAction p a (skeletonLT Z (m + 1)) A.carrier q).asHom)
  let f := skeletonToStageLayer p A m
  let d := (stageLayerDeck p A m (a q)).asHom
  have hJ : (integralChainScalar r).app (stageChains p a (skeletonLT Z (m + 1)) A.carrier) ≫
      J.hom = J.hom ≫ G := by
    apply (cancel_epi J.inv).mp
    change J.inv ≫ _ ≫ J.hom = J.inv ≫ J.hom ≫ G
    have hn : G ≫ J.inv = J.inv ≫
        (integralChainScalar r).app (stageChains p a (skeletonLT Z (m + 1)) A.carrier) :=
      stageIntegral_deck p a A (skeletonLT Z (m + 1)) q
    rw [← Category.assoc, ← hn]
    simp
  have hfd : G ≫ integralRelativeFunctor.map f =
      integralRelativeFunctor.map f ≫ integralRelativeFunctor.map d := by
    dsimp only [G]
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  haveI : Epi ((forgetChains Q).map b) := inferInstanceAs
    (Epi ((forgetChains Q).map (cokernel.π (cellularSequence p a A m).f)))
  have hb : (forgetChains Q).map b ≫ (integralChainScalar r).app (layer p a A m) =
      (integralChainScalar r).app (stageChains p a (skeletonLT Z (m + 1)) A.carrier) ≫
        (forgetChains Q).map b := (integralChainScalar r).naturality b
  apply (cancel_epi ((forgetChains Q).map b)).mp
  change (forgetChains Q).map b ≫ _ ≫ _ = (forgetChains Q).map b ≫ _ ≫ _
  rw [← Category.assoc, hb, Category.assoc, stageLayerMap_projection,
    ← Category.assoc, hJ, Category.assoc, hfd, stageLayerMap_projection_assoc]

end LayerChains

section StageExcision

open P202Specs.GoodPairQuotient P202.GoodPairQuotient

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private def inducedCollapseMap {P R : Pair.{v}} (f : P ⟶ R) :
    quotientSpace P ⟶ quotientSpace R :=
  TopCat.ofHom ⟨Quotient.map f.map (fun _ _ h =>
    h.elim (fun h => Or.inl (congrArg f.map h)) (fun ⟨hx,hy⟩ =>
      Or.inr ⟨f.mapsTo hx,f.mapsTo hy⟩)),
    (quotientProjection_isQuotientMap P).continuous_iff.mpr
      ((quotientProjection R).hom.continuous.comp f.map.hom.continuous)⟩

private lemma inducedCollapseMap_apply {P R : Pair.{v}} (f : P ⟶ R) (x : P.space) :
    inducedCollapseMap f (quotientProjection P x) = quotientProjection R (f.map x) := rfl

/-- The quotient inclusion for a CW union collapses the same closed subspace.
The hypotheses specify the inclusion and the overlap of the two terms. -/
private def quotientPairIsoOfClosedCover {P R : Pair.{v}} (f : P ⟶ R)
    (hF : IsClosedEmbedding f.map)
    (hpre : ∀ x, f.map x ∈ R.subspace ↔ x ∈ P.subspace)
    (hR : IsClosed R.subspace)
    (hcover : ∀ x : R.space, x ∈ R.subspace ∨ x ∈ range f.map)
    (x₀ : P.sub) : quotientPair P ≅ quotientPair R := by
  classical
  let q := inducedCollapseMap f
  have hbij : Function.Bijective q := by
    constructor
    · intro x y hxy
      obtain ⟨x,rfl⟩ := quotientProjection_surjective P x
      obtain ⟨y,rfl⟩ := quotientProjection_surjective P y
      change quotientProjection R (f.map x) = quotientProjection R (f.map y) at hxy
      apply (quotient_eq_iff P x y).mpr
      rcases (quotient_eq_iff R _ _).mp hxy with h | ⟨hx,hy⟩
      · exact Or.inl (hF.injective h)
      · exact Or.inr ⟨(hpre x).mp hx,(hpre y).mp hy⟩
    · intro y
      obtain ⟨y,rfl⟩ := quotientProjection_surjective R y
      rcases hcover y with hy | ⟨x,rfl⟩
      · exact ⟨quotientProjection P x₀.val, (quotient_eq_iff R _ _).mpr
          (Or.inr ⟨f.mapsTo x₀.property,hy⟩)⟩
      · exact ⟨quotientProjection P x, rfl⟩
  have hclosed : IsClosedMap q := by
    intro Y hY
    rw [← (quotientProjection_isQuotientMap R).isClosed_preimage]
    let D := if quotientProjection P x₀.val ∈ Y then R.subspace else ∅
    have hD : IsClosed D := by
      dsimp only [D]
      split
      · exact hR
      · exact isClosed_empty
    have he : quotientProjection R ⁻¹' (q '' Y) =
        f.map '' (quotientProjection P ⁻¹' Y) ∪ D := by
      ext y
      constructor
      · rintro ⟨w,hw,hwy⟩
        obtain ⟨x,rfl⟩ := quotientProjection_surjective P w
        change quotientProjection R (f.map x) = quotientProjection R y at hwy
        rcases (quotient_eq_iff R _ _).mp hwy with h | ⟨hx,hy⟩
        · exact Or.inl ⟨x,hw,h⟩
        · have heq := (quotient_eq_iff P x x₀.val).mpr
            (Or.inr ⟨(hpre x).mp hx,x₀.property⟩)
          exact Or.inr (by
            change y ∈ D
            dsimp only [D]
            rw [ite_eq_left (heq ▸ hw)]
            exact hy)
      · rintro (⟨x,hx,rfl⟩ | hy)
        · exact ⟨quotientProjection P x,hx,rfl⟩
        · have hyD : y ∈ D := hy
          dsimp only [D] at hyD
          split at hyD
          · rename_i hx
            exact ⟨quotientProjection P x₀.val,hx,
              (quotient_eq_iff R _ _).mpr (Or.inr ⟨f.mapsTo x₀.property,hyD⟩)⟩
          · exact False.elim hyD
    rw [he]
    exact (hF.isClosedMap _ (hY.preimage (quotientProjection P).hom.continuous)).union hD
  haveI : IsIso q := TopCat.isIso_of_bijective_of_isClosedMap q hbij hclosed
  let e := TopCat.homeoOfIso (asIso q)
  refine pairIsoOfHomeomorph _ _ e (fun x => ?_)
  symm
  change q x ∈ (quotientPair R).subspace ↔ x ∈ (quotientPair P).subspace
  obtain ⟨x,rfl⟩ := quotientProjection_surjective P x
  rw [show q (quotientProjection P x) = quotientProjection R (f.map x) from rfl]
  change f.map x ∈ quotientProjection R ⁻¹' (quotientPair R).subspace ↔
    x ∈ quotientProjection P ⁻¹' (quotientPair P).subspace
  rw [quotient_preimage_subspace, quotient_preimage_subspace]
  exact hpre x

private lemma quotientPairIso_natural {P R : Pair.{v}} (f : P ⟶ R)
    (hF : IsClosedEmbedding f.map)
    (hpre : ∀ x, f.map x ∈ R.subspace ↔ x ∈ P.subspace)
    (hR : IsClosed R.subspace)
    (hcover : ∀ x : R.space, x ∈ R.subspace ∨ x ∈ range f.map)
    (x₀ : P.sub) :
    quotientPairMap P ≫ (quotientPairIsoOfClosedCover f hF hpre hR hcover x₀).hom =
      f ≫ quotientPairMap R := by
  apply PairMap.ext
  ext x
  rfl

private theorem goodPairQuotient_quasiIso (D : Data.{v}) :
    QuasiIso (relativeMap K (quotientPairMap D.pair)) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases i with
  | ofNat n => exact P202.Homology.CellularDegrees.CoefficientAction.goodPairQuotient_relative ℤ ℤ D n
  | negSucc n =>
      exact IsZero.isIso
        (P202.RelativeSingularChains.ordinary_negative ℤ ℤ D.pair _ (by omega)).2
        (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (quotientPair D.pair) _ (by omega)).2 _

private theorem closedCover_quasiIso {P R : Pair.{v}} (f : P ⟶ R)
    (hF : IsClosedEmbedding f.map)
    (hpre : ∀ x, f.map x ∈ R.subspace ↔ x ∈ P.subspace)
    (hR : IsClosed R.subspace)
    (hcover : ∀ x : R.space, x ∈ R.subspace ∨ x ∈ range f.map)
    (x₀ : P.sub)
    (dP dR : Data.{v}) (hP : dP.pair = P) (hR' : dR.pair = R) :
    QuasiIso (relativeMap K f) := by
  let F := relativeFunctor K
  haveI : QuasiIso (F.map (quotientPairMap P)) := hP ▸ goodPairQuotient_quasiIso dP
  haveI : QuasiIso (F.map (quotientPairMap R)) := hR' ▸ goodPairQuotient_quasiIso dR
  let e := quotientPairIsoOfClosedCover f hF hpre hR hcover x₀
  have h : F.map (quotientPairMap P) ≫ F.map e.hom = F.map f ≫ F.map (quotientPairMap R) := by
    rw [← F.map_comp, ← F.map_comp, quotientPairIso_natural]
  haveI : QuasiIso (F.map f ≫ F.map (quotientPairMap R)) := h ▸ inferInstance
  change QuasiIso (F.map f)
  exact quasiIso_of_comp_right (F.map f) (F.map (quotientPairMap R))


private theorem subcomplexGoodPair {X : Type v} [TopologicalSpace X] [CWStructure X]
    (B C : Subcomplex X) (hne : ((Subtype.val : C → X) ⁻¹' B.carrier).Nonempty) :
    ∃ D : Data.{v}, D.pair = ⟨TopCat.of C, (Subtype.val : C → X) ⁻¹' B.carrier⟩ := by
  letI := subcomplexCWStructure C
  obtain ⟨B', hB'⟩ := restrictSubcomplex B C
  obtain ⟨U,hU,hD⟩ := P202.Topology.subcomplexNeighborhood B'
  obtain ⟨H,h0,h1,hfix⟩ := hD.2
  refine ⟨{
    pair := ⟨TopCat.of C,B'.carrier⟩
    nonempty := hB'.symm ▸ hne
    closed := P202.Topology.subcomplexClosed B'
    neighborhood := U
    open_neighborhood := hU
    subset_neighborhood := hD.1
    deformation := H.comp ⟨Prod.swap,continuous_swap⟩
    at_zero := h0
    at_one := h1
    fixes := fun t x hx => hfix x t hx
  }, ?_⟩
  exact congrArg (fun S : Set C => (⟨TopCat.of C,S⟩ : Pair)) hB'

private theorem subcomplex_meets_skeleton {X : Type v} [TopologicalSpace X] [CWStructure X]
    (B : Subcomplex X) (hne : B.carrier.Nonempty) {m : ℕ} (hm : 0 < m) :
    ∃ x, x ∈ B.carrier ∧ x ∈ skeletonLT X m := by
  obtain ⟨x,hx⟩ := hne
  letI := subcomplexCWStructure B
  have hs (z : Sphere 0) : False := by
    have hz : ‖z.val‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    rw [show z.val = 0 from Subsingleton.elim _ _, norm_zero] at hz
    exact zero_ne_one hz
  obtain ⟨H,_,_,hH⟩ := diskCompression 0 (ContinuousMap.const (Disk 0) (⟨x,hx⟩ : B))
    (fun z => (hs z).elim)
  let y := H (default,1)
  have hy := hH default
  change y ∈ skeletonLT B 1 at hy
  rw [subcomplex_skeleton] at hy
  exact ⟨y.val,y.property,skeletonLT_subset X hm hy⟩

variable {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Z)) [CWStructure Z]
  (A : Subcomplex Z)

private abbrev relativeStagePair (k : ℕ) := stagePair p (stageSet A k) A.carrier

private abbrev skeletonToRelativeStage (k : ℕ) :
    stageSkeleton p A k ⟶ relativeStagePair p A k :=
  stageInclusion p subset_union_right A.carrier

private theorem skeletonToRelativeStage_quasiIso (hp : Covering p) (k : ℕ) (hk : 0 < k) :
    QuasiIso (relativeMap K (skeletonToRelativeStage p A k)) := by
  letI := CoverHomology.liftedCWStructure p hp
  let B := CoverHomology.liftedSubcomplex p hp A
  let C := P202.Homology.CellLocalization.skeletalSubcomplex E k
  let T := withSkeletonLT B k
  have hB : B.carrier = p ⁻¹' A.carrier := CoverHomology.liftedSubcomplex_carrier p hp A
  have hC : C.carrier = p ⁻¹' skeletonLT Z k :=
    (P202.Homology.CellLocalization.skeletalSubcomplex_carrier E k).trans
      (CoverHomology.liftedCellStructure_skeleton p hp k)
  have hT : T.carrier = p ⁻¹' stageSet A k := by
    rw [withSkeletonLT_carrier, hB, CoverHomology.liftedCellStructure_skeleton p hp]
    rfl
  let f := skeletonToRelativeStage p A k
  have hF : IsClosedEmbedding f.map := by
    apply IsClosedEmbedding.inclusion (preimage_mono subset_union_right)
    exact ((hC ▸ P202.Topology.subcomplexClosed C) : IsClosed (p ⁻¹' skeletonLT Z k)).preimage
      continuous_subtype_val
  have hpre (x : (stageSkeleton p A k).space) :
      f.map x ∈ (relativeStagePair p A k).subspace ↔ x ∈ (stageSkeleton p A k).subspace := Iff.rfl
  have hclose : IsClosed (relativeStagePair p A k).subspace :=
    (hB ▸ P202.Topology.subcomplexClosed B).preimage continuous_subtype_val
  have hcover (x : (relativeStagePair p A k).space) :
      x ∈ (relativeStagePair p A k).subspace ∨ x ∈ range f.map := by
    rcases x.property with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  change QuasiIso (relativeMap K f)
  by_cases hne : B.carrier.Nonempty
  · obtain ⟨x,hxB,hxC⟩ := subcomplex_meets_skeleton B hne hk
    rw [← P202.Homology.CellLocalization.skeletalSubcomplex_carrier E k,hC] at hxC
    have hxB' : p x ∈ A.carrier := by rwa [hB] at hxB
    let x₀ : (stageSkeleton p A k).sub := ⟨⟨x,hxC⟩,hxB'⟩
    let y₀ : (relativeStagePair p A k).sub := ⟨f.map x₀.val,f.mapsTo x₀.property⟩
    have hD (S : Set E) (D : Subcomplex E) (hD : D.carrier = S)
        (hn : ((Subtype.val : S → E) ⁻¹' (p ⁻¹' A.carrier)).Nonempty) :
        ∃ d : Data.{v}, d.pair = ⟨TopCat.of S, (Subtype.val : S → E) ⁻¹' (p ⁻¹' A.carrier)⟩ := by
      subst S
      rw [← hB] at hn ⊢
      exact subcomplexGoodPair B D hn
    obtain ⟨dP,hdP⟩ := hD _ C hC ⟨x₀.val,x₀.property⟩
    obtain ⟨dR,hdR⟩ := hD _ T hT ⟨y₀.val,y₀.property⟩
    exact closedCover_quasiIso f hF hpre hclose hcover x₀ dP dR hdP hdR
  · have hFbij : Function.Bijective f.map := ⟨hF.injective,fun x => by
      rcases hcover x with hx | hx
      · exact (hne ⟨x.val,hB.symm ▸ hx⟩).elim
      · exact hx⟩
    haveI : IsIso f.map := TopCat.isIso_of_bijective_of_isClosedMap _ hFbij hF.isClosedMap
    let e := pairIsoOfHomeomorph _ _ (TopCat.homeoOfIso (asIso f.map))
      (fun x => (hpre x).symm)
    have he : e.hom = f := PairMap.ext _ _ rfl
    change QuasiIso ((relativeFunctor K).map f)
    rw [← he]
    infer_instance

end StageExcision

section StageTriple

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open private relativeMap_injective from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

variable {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Z)) [CWStructure Z]
  (A : Subcomplex Z)

private abbrev stageStep (m : ℕ) : relativeStagePair p A m ⟶ relativeStagePair p A (m + 1) :=
  stageInclusion p (stageSet_mono A (Nat.le_succ m)) A.carrier

private def stageToLayer (m : ℕ) : relativeStagePair p A (m + 1) ⟶ stageLayerPair p A m :=
  ⟨𝟙 _, fun _ hx => Or.inl hx⟩

private def lowerStageIso (m : ℕ) :
    (stageLayerPair p A m).sub ≅ (relativeStagePair p A m).space := by
  let P := (stageLayerPair p A m).sub
  let R := (relativeStagePair p A m).space
  let f : C(P,R) := ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(R,P) := ⟨fun x => ⟨⟨x.val,stageSet_mono A (Nat.le_succ m) x.property⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  exact TopCat.isoOfHomeo
    { toFun := f
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }

private lemma lowerStageIso_inclusion (m : ℕ) :
    (lowerStageIso p A m).hom ≫ (stageStep p A m).map =
      (stageLayerPair p A m).inclusion := rfl

private lemma stageTriple_zero (m : ℕ) :
    relativeMap K (stageStep p A m) ≫ relativeMap K (stageToLayer p A m) = 0 := by
  let P := relativeStagePair p A m
  let R := stageLayerPair p A m
  apply (cancel_epi (projection K P)).mp
  rw [projection_map_assoc, projection_map, ← Functor.map_comp_assoc]
  have hf : (stageStep p A m).map ≫ (stageToLayer p A m).map =
      (lowerStageIso p A m).inv ≫ R.inclusion := rfl
  rw [hf, Functor.map_comp, Category.assoc]
  change _ ≫ inclusion K R ≫ projection K R = _
  rw [cokernel.condition, comp_zero, comp_zero]

private def stageTriple (m : ℕ) : ShortComplex (ChainComplex (ModuleCat.{v} ℤ) ℤ) :=
  ShortComplex.mk (relativeMap K (stageStep p A m)) (relativeMap K (stageToLayer p A m))
    (stageTriple_zero p A m)

private def cokerToStageLayer (m : ℕ) :
    cokernel (stageTriple p A m).f ⟶ (stageTriple p A m).X₃ :=
  cokernel.desc _ _ (stageTriple p A m).zero

private lemma projection_toStageLayer (m : ℕ) :
    projection K (relativeStagePair p A (m + 1)) ≫ (stageTriple p A m).g =
      projection K (stageLayerPair p A m) := by
  change projection K _ ≫ relativeMap K (stageToLayer p A m) = _
  rw [projection_map]
  change K.map (𝟙 _) ≫ _ = _
  simp

private def stageLayerToCoker (m : ℕ) :
    (stageTriple p A m).X₃ ⟶ cokernel (stageTriple p A m).f := by
  let P := relativeStagePair p A (m + 1)
  let R := stageLayerPair p A m
  let T := stageTriple p A m
  refine cokernel.desc (inclusion K R) (projection K P ≫ cokernel.π T.f) ?_
  change K.map R.inclusion ≫ _ = _
  rw [← lowerStageIso_inclusion p A m, Functor.map_comp, Category.assoc, ← projection_map_assoc]
  change _ ≫ projection K (relativeStagePair p A m) ≫ T.f ≫ cokernel.π T.f = _
  rw [cokernel.condition, comp_zero, comp_zero]

private instance (m : ℕ) : IsIso (cokerToStageLayer p A m) := by
  refine ⟨⟨stageLayerToCoker p A m, ?_, ?_⟩⟩
  · apply (cancel_epi (cokernel.π (stageTriple p A m).f)).mp
    rw [← Category.assoc, cokerToStageLayer, cokernel.π_desc, Category.comp_id]
    apply (cancel_epi (projection K (relativeStagePair p A (m + 1)))).mp
    rw [← Category.assoc, projection_toStageLayer]
    exact cokernel.π_desc _ _ _
  · apply (cancel_epi (projection K (stageLayerPair p A m))).mp
    rw [← Category.assoc, stageLayerToCoker, cokernel.π_desc, Category.assoc,
      cokerToStageLayer, cokernel.π_desc, projection_toStageLayer]
    change projection K (stageLayerPair p A m) = projection K (stageLayerPair p A m) ≫
      𝟙 (ordinary ℤ ℤ (stageLayerPair p A m))
    rw [Category.comp_id]

set_option maxHeartbeats 800000 in
private lemma stageTriple_exact (m : ℕ) : (stageTriple p A m).ShortExact := by
  let T := stageTriple p A m
  let step := stageStep p A m
  have hinj : Function.Injective step.map := by
    change Function.Injective (Set.inclusion (preimage_mono
      (stageSet_mono A (Nat.le_succ m)) : (p ⁻¹' stageSet A m : Set E) ⊆ p ⁻¹' stageSet A (m + 1)))
    exact Set.inclusion_injective _
  have hmono (i : ℤ) : Mono ((relativeMap K step).f i) :=
    (ModuleCat.mono_iff_injective _).mpr (relativeMap_injective step hinj (fun _ => Iff.rfl) i)
  haveI : Mono T.f := HomologicalComplex.mono_of_mono_f _ hmono
  let S := ShortComplex.cokernelSequence T.f
  have h : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := inferInstanceAs (Mono T.f)
      epi_g := inferInstance }
  let e : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (asIso (cokerToStageLayer p A m)) (by
      change 𝟙 T.X₁ ≫ T.f = T.f ≫ 𝟙 T.X₂
      simp) (by
      change 𝟙 _ ≫ T.g = cokernel.π T.f ≫ cokerToStageLayer p A m
      rw [Category.id_comp, cokerToStageLayer, cokernel.π_desc])
  exact ShortComplex.shortExact_of_iso e h

private def absoluteToTriple (m : ℕ) :
    sequence K (stageLayerPair p A m) ⟶ stageTriple p A m where
  τ₁ := K.map (lowerStageIso p A m).hom ≫ projection K (relativeStagePair p A m)
  τ₂ := projection K (relativeStagePair p A (m + 1))
  τ₃ := 𝟙 _
  comm₁₂ := by
    change (K.map (lowerStageIso p A m).hom ≫ projection K (relativeStagePair p A m)) ≫
        relativeMap K (stageStep p A m) =
      inclusion K (stageLayerPair p A m) ≫ projection K (relativeStagePair p A (m + 1))
    rw [Category.assoc, projection_map, ← Functor.map_comp_assoc, lowerStageIso_inclusion]
  comm₂₃ := by
    rw [Category.comp_id]
    exact projection_toStageLayer p A m

end StageTriple

section StageFiltered

open private stageIntegralIso stageIntegralIso_natural from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Z)) [CWStructure Z]
  {Q : Type w} [Group Q] (a : Q →* deck p) (A : Subcomplex Z)

private abbrev restrictedSequence (m : ℕ) :=
  (forgetChains Q).mapShortComplex.obj (cellularSequence p a A m)

private lemma restrictedSequence_exact (m : ℕ) : (restrictedSequence p a A m).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact ((CoverHomology.cellularExact p a A m) i).map_of_exact (restrictIntegral Q)

private def skeletonStageComparison (m : ℕ) :
    (forgetChains Q).obj (filtration p a A m) ⟶ ordinary ℤ ℤ (relativeStagePair p A m) :=
  (stageIntegralIso p a A (skeletonLT Z m)).hom ≫ relativeMap K (skeletonToRelativeStage p A m)

private lemma skeletonStageComparison_step (m : ℕ) :
    skeletonStageComparison p a A m ≫ relativeMap K (stageStep p A m) =
      (forgetChains Q).map (cellularSequence p a A m).f ≫
        skeletonStageComparison p a A (m + 1) := by
  let I := stageIntegralIso p a A (skeletonLT Z m)
  let J := stageIntegralIso p a A (skeletonLT Z (m + 1))
  let f := (forgetChains Q).map (cellularSequence p a A m).f
  have h : I.inv ≫ f = relativeMap K (skeletonStep p A m) ≫ J.inv :=
    (stageIntegralIso_natural p a A (skeletonLT_subset Z (Nat.le_succ m))).symm
  have hs : skeletonToRelativeStage p A m ≫ stageStep p A m =
    skeletonStep p A m ≫ skeletonToRelativeStage p A (m + 1) := rfl
  have hl : I.inv ≫ skeletonStageComparison p a A m =
      relativeMap K (skeletonToRelativeStage p A m) := Iso.inv_hom_id_assoc _ _
  have hr : (I.inv ≫ f) ≫ skeletonStageComparison p a A (m + 1) =
      relativeMap K (skeletonStep p A m) ≫ relativeMap K (skeletonToRelativeStage p A (m + 1)) := by
    rw [h]
    change (_ ≫ J.inv) ≫ (J.hom ≫ relativeMap K _) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi I.inv).mp
  change I.inv ≫ (skeletonStageComparison p a A m ≫ relativeMap K (stageStep p A m)) =
    I.inv ≫ (f ≫ skeletonStageComparison p a A (m + 1))
  rw [← Category.assoc, ← Category.assoc, hl, hr]
  let R := relativeFunctor K
  change R.map (skeletonToRelativeStage p A m) ≫ R.map (stageStep p A m) =
    R.map (skeletonStep p A m) ≫ R.map (skeletonToRelativeStage p A (m + 1))
  rw [← R.map_comp, ← R.map_comp, hs]

private lemma skeletonStageComparison_projection (m : ℕ) :
    skeletonStageComparison p a A (m + 1) ≫ (stageTriple p A m).g =
      (forgetChains Q).map (cellularSequence p a A m).g ≫ stageLayerMap p a A m := by
  rw [stageLayerMap_projection]
  let R := relativeFunctor K
  change (_ ≫ R.map (skeletonToRelativeStage p A (m + 1))) ≫
    R.map (stageToLayer p A m) = _ ≫ R.map (skeletonToStageLayer p A m)
  rw [Category.assoc, ← R.map_comp]
  rfl

private def filteredToTriple (m : ℕ) :
    restrictedSequence p a A m ⟶ stageTriple p A m where
  τ₁ := skeletonStageComparison p a A m
  τ₂ := skeletonStageComparison p a A (m + 1)
  τ₃ := stageLayerMap p a A m
  comm₁₂ := skeletonStageComparison_step p a A m
  comm₂₃ := skeletonStageComparison_projection p a A m

private lemma stageLayerMap_quasiIso (hp : Covering p) (m : ℕ) (hm : 0 < m) :
    QuasiIso (stageLayerMap p a A m) := by
  change QuasiIso (filteredToTriple p a A m).τ₃
  apply HomologySequence.quasiIso_τ₃ _ (restrictedSequence_exact p a A m)
    (stageTriple_exact p A m)
  · change QuasiIso (_ ≫ relativeMap K (skeletonToRelativeStage p A m))
    haveI := skeletonToRelativeStage_quasiIso p A hp m hm
    infer_instance
  · change QuasiIso (_ ≫ relativeMap K (skeletonToRelativeStage p A (m + 1)))
    haveI := skeletonToRelativeStage_quasiIso p A hp (m + 1) (Nat.zero_lt_succ m)
    infer_instance

/-- In positive cellular degrees the inclusion of the absolute skeleton
induces the integral comparison for the two relative stages. -/
def stageLayerHomologyIso (hp : Covering p) (m : ℕ) (hm : 0 < m) :
    (restrictIntegral Q).obj ((cellularChains p a A).X m) ≅
      relativeHomology ℤ ℤ (stageLayerPair p A m) (m : ℤ) := by
  haveI := stageLayerMap_quasiIso p a A hp m hm
  exact (CoverHomology.integralHomologyIso (layer p a A m) (m : ℤ)).symm ≪≫
    asIso (homologyMap (stageLayerMap p a A m) (m : ℤ))

end StageFiltered

section RestrictionAndBoundary

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {Q : Type w} [Group Q]

private abbrev integralH (L : ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ) (i : ℤ) :=
  CoverHomology.integralHomologyIso L i

private lemma integralH_natural {L M : ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ}
    (f : L ⟶ M) (i : ℤ) :
    homologyMap ((forgetChains Q).map f) i ≫ (integralH M i).hom =
      (integralH L i).hom ≫ (restrictIntegral Q).map (homologyMap f i) := by
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ _ i).map f) (restrictIntegral Q)

private lemma integralH_cycleClass
    (L : ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ) (i j : ℤ) (hij : (ComplexShape.down ℤ).next i = j)
    (z : L.X i) (hz : L.d i j z = 0) :
    (integralH L i).hom
      (cycleClass ((forgetChains Q).obj L) j hij z hz) = cycleClass L j hij z hz := by
  let U := restrictIntegral Q
  let S := L.sc i
  let D := S.leftHomologyData.map U
  let c := ((forgetChains Q).obj L).cyclesMk z j hij hz
  let c' := L.cyclesMk z j hij hz
  have hc : D.cyclesIso.hom c = c' := by
    apply (ModuleCat.mono_iff_injective (L.iCycles i)).mp inferInstance
    change U.map (L.iCycles i) (D.cyclesIso.hom c) = L.iCycles i c'
    have h := congrArg (fun f => f c) D.cyclesIso_hom_comp_i
    change U.map (L.iCycles i) (D.cyclesIso.hom c) = ((forgetChains Q).obj L).iCycles i c at h
    rw [h]
    exact (((forgetChains Q).obj L).i_cyclesMk z j hij hz).trans (L.i_cyclesMk z j hij hz).symm
  have h := congrArg (fun f => f c) D.homologyπ_comp_homologyIso_hom
  change D.homologyIso.hom (((forgetChains Q).obj L).homologyπ i c) =
    U.map S.leftHomologyπ (D.cyclesIso.hom c) at h
  rw [hc] at h
  change (S.mapHomologyIso U).hom (((forgetChains Q).obj L).homologyπ i c) = L.homologyπ i c'
  rw [S.leftHomologyData.mapHomologyIso_eq U,
    ShortComplex.LeftHomologyData.homologyIso_leftHomologyData]
  change U.map S.leftHomologyIso.hom (D.homologyIso.hom (((forgetChains Q).obj L).homologyπ i c)) =
    L.homologyπ i c'
  rw [h]
  exact (congrArg (fun f => f c') (U.map_comp S.leftHomologyπ S.leftHomologyIso.hom)).symm

private lemma integralH_connecting
    (S : ShortComplex (ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ))
    (hS : DegreewiseShortExact S) (hT : DegreewiseShortExact (S.map (forgetChains Q)))
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    connecting hT i j hij ≫ (integralH S.X₁ j).hom =
      (integralH S.X₃ i).hom ≫ (restrictIntegral Q).map (connecting hS i j hij) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let C := (forgetChains Q).obj S.X₃
  obtain ⟨s,hs⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ i)).mp inferInstance x
  let z := C.iCycles i s
  have hz : S.X₃.d i j z = 0 := congrArg (fun f : C.cycles i ⟶ C.X j => f s) (C.iCycles_d i j)
  have hrep : cycleClass C j ((ComplexShape.down ℤ).next_eq' hij) z hz = x := by
    have hc : C.cyclesMk z j ((ComplexShape.down ℤ).next_eq' hij) hz = s :=
      (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance (C.i_cyclesMk z j _ hz)
    change C.homologyπ i (C.cyclesMk z j _ hz) = x
    rw [hc,hs]
  obtain ⟨c,hc,y,⟨hy,hycycle⟩,_⟩ := P202.ChainLES.lifts_exist S hS i j hij z hz
  have h₁ := P202.ChainLES.lift_formula S hS i j hij z hz c hc y hy
    (hycycle ((ComplexShape.down ℤ).next j))
  have h₂ := P202.ChainLES.lift_formula (S.map (forgetChains Q)) hT i j hij z hz c hc y hy
    (hycycle ((ComplexShape.down ℤ).next j))
  change connecting hS i j hij (cycleClass S.X₃ j ((ComplexShape.down ℤ).next_eq' hij) z hz) =
    cycleClass S.X₁ ((ComplexShape.down ℤ).next j) rfl y (hycycle _) at h₁
  change connecting hT i j hij (cycleClass C j ((ComplexShape.down ℤ).next_eq' hij) z hz) =
    cycleClass ((forgetChains Q).obj S.X₁) ((ComplexShape.down ℤ).next j) rfl y (hycycle _) at h₂
  change (integralH S.X₁ j).hom (connecting hT i j hij x) =
    connecting hS i j hij ((integralH S.X₃ i).hom x)
  rw [← hrep,h₂,integralH_cycleClass,integralH_cycleClass,h₁]

end RestrictionAndBoundary

section LayerFormulas

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open private stageIntegralIso integralChainScalar integralScalar integralHomologyIso_comm_scalar
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

variable {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Z)) [CWStructure Z]
  {Q : Type w} [Group Q] (a : Q →* deck p) (A : Subcomplex Z)

private theorem stageLayerHomologyIso_hom (hp : Covering p) (m : ℕ) (hm : 0 < m) :
    (stageLayerHomologyIso p a A hp m hm).hom =
      (integralH (layer p a A m) (m : ℤ)).inv ≫ homologyMap (stageLayerMap p a A m) (m : ℤ) :=
  rfl

private theorem stageLayerMap_projection_apply (m : ℕ) (i : ℤ)
    (x : (ordinary ℤ ℤ (stageSkeleton p A (m + 1))).X i) :
    (stageLayerMap p a A m).f i ((cellularSequence p a A m).g.f i x) =
      (integralRelativeFunctor.map (skeletonToStageLayer p A m)).f i x := by
  let J := stageIntegralIso p a A (skeletonLT Z (m + 1))
  have h := congrArg (fun F => F.f i x) (stageLayerMap_projection p a A m)
  change _ = (integralRelativeFunctor.map (skeletonToStageLayer p A m)).f i (J.hom.f i x) at h
  exact h

private theorem characteristicClass_unique (m : ℕ) (c : Cell Z m) (L : C(Disk m,E))
    (hL : p.comp L = characteristic Z m c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} m) (m : ℤ))
    {x y : (cellularChains p a A).X m} (hx : IsCharacteristicClass p a A m c L hL ω x)
    (hy : IsCharacteristicClass p a A m c L hL ω y) : x = y := by
  obtain ⟨F,hF,hFx⟩ := hx
  obtain ⟨G,hG,hGy⟩ := hy
  let D := referenceDiskPair.{v} m
  have hFG : F = G := by
    ext i : 1
    apply (cancel_epi ((projection K D).f i)).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (hF i z).trans (hG i z).symm
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective
    ((ordinary ℤ ℤ D).homologyπ (m : ℤ))).mp inferInstance ω
  obtain ⟨zx,hx',hxx⟩ := hFx z hz
  obtain ⟨zy,hy',hyy⟩ := hGy z hz
  have heq : zx = zy := by
    apply (ModuleCat.mono_iff_injective ((layer p a A m).iCycles (m : ℤ))).mp inferInstance
    exact hx'.trans ((congrArg (fun H => H.f (m : ℤ) ((ordinary ℤ ℤ D).iCycles (m : ℤ) z))
      hFG).trans hy'.symm)
  rw [← hxx, ← hyy, heq]

theorem stageLayerHomologyIso_disk (hp : Covering p) (m : ℕ) (hm : 0 < m)
    (c : Cell Z m) (L : C(Disk m,E)) (hL : p.comp L = characteristic Z m c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} m) (m : ℤ))
    (x : (cellularChains p a A).X m) (hx : IsCharacteristicClass p a A m c L hL ω x) :
    (stageLayerHomologyIso p a A hp m hm).hom x =
      (relativeHomologyFunctor ℤ ℤ (m : ℤ)).map (diskToStageLayer p A m c L hL) ω := by
  rw [characteristicClass_unique p a A m c L hL ω hx
    (CoverHomology.characteristicClass_spec p a A m c L hL ω)]
  let f := CoverHomology.liftedDiskToLayer p a A m c L hL
  let H := integralH (layer p a A m) (m : ℤ)
  change (H.hom ≫ (stageLayerHomologyIso p a A hp m hm).hom) (homologyMap f (m : ℤ) ω) = _
  rw [stageLayerHomologyIso_hom, Iso.hom_inv_id_assoc]
  have h := congrArg (fun F : ordinary ℤ ℤ (referenceDiskPair.{v} m) ⟶
      ordinary ℤ ℤ (stageLayerPair p A m) => homologyMap F (m : ℤ) ω)
    (stageLayerMap_disk p a A m c L hL)
  change homologyMap (f ≫ stageLayerMap p a A m) (m : ℤ) ω = _ at h
  rw [homologyMap_comp] at h
  exact h

theorem stageLayerHomologyIso_deck (hp : Covering p) (m : ℕ) (hm : 0 < m)
    (q : Q) (x : (cellularChains p a A).X m) :
    (stageLayerHomologyIso p a A hp m hm).hom (MonoidAlgebra.of ℤ Q q • x) =
      (relativeHomologyFunctor ℤ ℤ (m : ℤ)).map (stageLayerDeck p A m (a q)).asHom
        ((stageLayerHomologyIso p a A hp m hm).hom x) := by
  let e := stageLayerHomologyIso p a A hp m hm
  let H := integralH (layer p a A m) (m : ℤ)
  let r := MonoidAlgebra.of ℤ Q q
  let s := (integralScalar r).app ((layer p a A m).homology (m : ℤ))
  let s' := homologyMap ((integralChainScalar r).app (layer p a A m)) (m : ℤ)
  let F := homologyMap (stageLayerMap p a A m) (m : ℤ)
  let d := homologyMap (integralRelativeFunctor.map (stageLayerDeck p A m (a q)).asHom) (m : ℤ)
  have hs : s' ≫ H.hom = H.hom ≫ s :=
    integralHomologyIso_comm_scalar (layer p a A m) r (m : ℤ)
  have hs' : s ≫ H.inv = H.inv ≫ s' := by
    apply (cancel_epi H.hom).mp
    rw [← Category.assoc, ← hs, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  have hF : s' ≫ F = F ≫ d := by
    rw [← homologyMap_comp, ← homologyMap_comp, stageLayerMap_deck]
  have h : s ≫ e.hom = e.hom ≫ d := by
    change s ≫ H.inv ≫ F = (H.inv ≫ F) ≫ d
    rw [← Category.assoc,hs',Category.assoc,hF,Category.assoc]
  exact congrArg (fun k => k x) h

private theorem layerPair_exact (m : ℕ) :
    DegreewiseShortExact (sequence K (stageLayerPair p A m)) :=
  P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ (stageLayerPair p A m)

private abbrev toPreviousChains (m : ℕ) :
    K.obj (stageLayerPair p A (m + 1)).sub ⟶ ordinary ℤ ℤ (stageLayerPair p A m) :=
  K.map (lowerStageToPrevious p A m) ≫ projection K (stageLayerPair p A m)

private theorem toPreviousChains_projection (m : ℕ) :
    (absoluteToTriple p A (m + 1)).τ₁ ≫ (stageTriple p A m).g = toPreviousChains p A m := by
  change (K.map (lowerStageToPrevious p A m) ≫ projection K (relativeStagePair p A (m + 1))) ≫
    (stageTriple p A m).g = _
  rw [Category.assoc, projection_toStageLayer]

private theorem stageLayerMap_boundary (m : ℕ) :
    connecting ((shortExact_iff_degreewise_shortExact _).mp
      (restrictedSequence_exact p a A (m + 1))) ((m + 1 : ℕ) : ℤ) (m : ℤ) (by simp) ≫
      homologyMap ((forgetChains Q).map (cellularSequence p a A m).g) (m : ℤ) ≫
        homologyMap (stageLayerMap p a A m) (m : ℤ) =
      homologyMap (stageLayerMap p a A (m + 1)) ((m + 1 : ℕ) : ℤ) ≫
        connecting (layerPair_exact p A (m + 1)) ((m + 1 : ℕ) : ℤ) (m : ℤ) (by simp) ≫
        homologyMap (toPreviousChains p A m) (m : ℤ) := by
  let i := ((m + 1 : ℕ) : ℤ)
  let j := (m : ℤ)
  have hij : (ComplexShape.down ℤ).Rel i j := by simp [i,j]
  let S := restrictedSequence p a A (m + 1)
  let T := stageTriple p A (m + 1)
  let φ := filteredToTriple p a A (m + 1)
  let ψ := absoluteToTriple p A (m + 1)
  let g := (stageTriple p A m).g
  let hS := (shortExact_iff_degreewise_shortExact S).mp (restrictedSequence_exact p a A (m + 1))
  let hT := (shortExact_iff_degreewise_shortExact T).mp (stageTriple_exact p A (m + 1))
  let hU := layerPair_exact p A (m + 1)
  have ht := (P202.ChainLES.naturality φ hS hT).2.2 i j hij
  have hu := (P202.ChainLES.naturality ψ hU hT).2.2 i j hij
  change connecting hU i j hij ≫ homologyMap ψ.τ₁ j =
    homologyMap (𝟙 T.X₃) i ≫ connecting hT i j hij at hu
  rw [homologyMap_id, Category.id_comp] at hu
  change connecting hS i j hij ≫ homologyMap _ j ≫ homologyMap _ j =
    homologyMap φ.τ₃ i ≫ connecting hU i j hij ≫ homologyMap _ j
  rw [← homologyMap_comp, ← skeletonStageComparison_projection p a A m, homologyMap_comp]
  change connecting hS i j hij ≫ homologyMap φ.τ₁ j ≫ homologyMap g j = _
  rw [← Category.assoc, ht, Category.assoc, ← hu]
  have hproj : ψ.τ₁ ≫ g = toPreviousChains p A m := toPreviousChains_projection p A m
  simp only [Category.assoc, ← homologyMap_comp, hproj]

private theorem commute_homology_iso_inv {C : Type*} [Category* C] {a b c d : C}
    (e : a ≅ b) (f : c ≅ d) {g : a ⟶ c} {k : b ⟶ d}
    (h : g ≫ f.hom = e.hom ≫ k) :
    k ≫ f.inv = e.inv ≫ g := by
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

theorem stageLayerHomologyIso_boundary (hp : Covering p) (m : ℕ) (hm : 0 < m) :
    (restrictIntegral Q).map (cellularBoundary p a A m) ≫
      (stageLayerHomologyIso p a A hp m hm).hom =
    (stageLayerHomologyIso p a A hp (m + 1) (Nat.zero_lt_succ m)).hom ≫
      connecting (layerPair_exact p A (m + 1)) ((m + 1 : ℕ) : ℤ) (m : ℤ) (by simp) ≫
      homologyMap (toPreviousChains p A m) (m : ℤ) := by
  let U := restrictIntegral Q
  let i := ((m + 1 : ℕ) : ℤ)
  let j := (m : ℤ)
  have hij : (ComplexShape.down ℤ).Rel i j := by simp [i,j]
  let S := cellularSequence p a A (m + 1)
  let T := cellularSequence p a A m
  let hS := CoverHomology.cellularExact p a A (m + 1)
  let hT := (shortExact_iff_degreewise_shortExact _).mp (restrictedSequence_exact p a A (m + 1))
  have hδ := commute_homology_iso_inv (integralH S.X₃ i) (integralH S.X₁ j)
    (integralH_connecting S hS hT i j hij)
  change U.map (connecting hS i j hij) ≫ (integralH T.X₂ j).inv =
      (integralH S.X₃ i).inv ≫ connecting hT i j hij at hδ
  have hg := commute_homology_iso_inv (integralH T.X₂ j) (integralH T.X₃ j)
    (integralH_natural T.g j)
  rw [cellularBoundary, cellularConnecting, dite_eq_left hS,
    (restrictIntegral Q).map_comp, stageLayerHomologyIso_hom, stageLayerHomologyIso_hom]
  change (U.map (connecting hS i j hij) ≫ U.map (homologyMap T.g j)) ≫
      (integralH T.X₃ j).inv ≫ homologyMap (stageLayerMap p a A m) j =
    ((integralH S.X₃ i).inv ≫ homologyMap (stageLayerMap p a A (m + 1)) i) ≫ _
  simp only [Category.assoc]
  rw [← Category.assoc (U.map (homologyMap T.g j)), hg, Category.assoc,
    ← Category.assoc (U.map (connecting hS i j hij)), hδ, Category.assoc]
  have h := stageLayerMap_boundary p a A m
  change connecting hT i j hij ≫ homologyMap ((forgetChains Q).map T.g) j ≫
      homologyMap (stageLayerMap p a A m) j = _ at h
  rw [h]

theorem relativeStageLayerComparison :
    RelativeObstructionStageSpec.relativeStageLayerComparison.{u,v,w} := by
  intro Z E p Q _ a hp _ A
  refine ⟨stageLayerMap p a A, stageLayerMap_projection_apply p a A,
    (fun m hm => stageLayerHomologyIso p a A hp.1 m (by omega)), ?_,
    (fun m hm => stageLayerHomologyIso_deck p a A hp.1 m (by omega)),
    (fun m hm => stageLayerHomologyIso_disk p a A hp.1 m (by omega)),
    (fun m => layerPair_exact p A (m + 1)),
    (fun m hm => stageLayerHomologyIso_boundary p a A hp.1 m (by omega))⟩
  intro m hm
  rw [stageLayerHomologyIso_hom]
  change (integralH (layer p a A m) (m : ℤ)).hom ≫
    (integralH (layer p a A m) (m : ℤ)).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]

end LayerFormulas

end KTheoryFoundations.RelativeObstructionStages
