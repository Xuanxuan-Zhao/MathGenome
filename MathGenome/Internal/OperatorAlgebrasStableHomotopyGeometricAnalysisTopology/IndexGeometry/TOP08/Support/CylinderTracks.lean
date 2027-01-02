import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CylinderTracks
noncomputable section
namespace IndexGeometry.TOP08.CylinderTracks
open JointTopology.Homotopy HCover.Spec P202.Cellular P202Specs.Topology
open SubgroupCover CoveringSpec DeckSpec P202.Topology.MappingCylinder
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open scoped unitInterval
universe u
open Set CylinderSpec
private def liftAlong {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CWStructure X] [CWStructure Y] {p : C(X,Z)} {b : Z}
    {m n : ℕ} {c : Cell X m} (q : C(Y,Z)) (d : Cell Y n) (l : Lift p b c)
    (e : C(Disk n,Disk m)) (h : ∀ z, q (characteristic Y n d z) = p (characteristic X m c (e z))) :
    Lift q b d :=
  ⟨⟨fun z => ⟨(characteristic Y n d z,(l.val (e z)).val.2), by
      change q (characteristic Y n d z) = _
      rw [h,← l.property (e z)]
      exact (l.val (e z)).property⟩,
    Continuous.subtype_mk ((characteristic Y n d).continuous.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (l.val.continuous.comp e.continuous)))) _⟩,
    fun _ => rfl⟩


section
variable {X Y W : Type u} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace Y] [CWStructure Y] [TopologicalSpace W]
    {ω : ∀ n, DiskOrientation.{u} n}

private def rel {A : Subcomplex X} (h : A.carrier = ∅) {n : ℕ} (c : Cell X n) :
    RelCell A n := ⟨c,by
  intro hc
  let w : OpenDisk n := ⟨0,Metric.mem_ball_self one_pos⟩
  have hx : interiorMap X n c w ∈ A.carrier :=
    mem_iUnion₂.mpr ⟨n,⟨c,hc⟩,w,rfl⟩
  rw [h] at hx
  exact hx.elim⟩

private lemma skeletal {Z : Type u} [TopologicalSpace Z] {p : C(X,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] {A : Subcomplex X} {l : Choices p b A}
    (P : Frame p b A ω l) (d : ℕ) (x : DeckSpec.Space p b) :
    x ∈ skeletonLT (DeckSpec.Space p b) d ↔ x.val.1 ∈ skeletonLT X d := by
  have hx : x ∈ ⋃ (n : ℕ) (c : Cell (DeckSpec.Space p b) n), openCell (DeckSpec.Space p b) n c := by
    rw [CWStructure.cover]; trivial
  obtain ⟨n,i,w,hw⟩ := mem_iUnion₂.mp hx
  obtain ⟨u,rfl⟩ := (P.allCells n).surjective i
  obtain ⟨c,hc⟩ := u.property
  have he : interiorMap X n c w = x.val.1 := by
    unfold interiorMap at hw
    rw [P.charts] at hw
    exact (hc _).symm.trans (congrArg (DeckSpec.projection p b) hw)
  constructor
  · intro h
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have e : (⟨m,j⟩ : Σ k, Cell (DeckSpec.Space p b) k) = ⟨n,P.allCells n u⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ hj ⟨w,hw⟩
    exact mem_iUnion₂.mpr ⟨n,(show m = n from congrArg Sigma.fst e) ▸ hm,mem_iUnion.mpr ⟨c,w,he⟩⟩
  · intro h
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have e : (⟨m,j⟩ : Σ k, Cell X k) = ⟨n,c⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ hj ⟨w,he⟩
    exact mem_iUnion₂.mpr ⟨n,(show m = n from congrArg Sigma.fst e) ▸ hm,mem_iUnion.mpr ⟨_,w,hw⟩⟩

variable {p : C(X,W)} {q : C(Y,W)} {b : W}
  [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
  {A : Subcomplex X} {B : Subcomplex Y} {l : Choices p b A} {k : Choices q b B}
  (P : Frame p b A ω l) (Q : Frame q b B ω k)

private def liftMap (f : C(X,Y)) (h : ∀ x, q (f x) = p x)
    (hf : ∀ n, MapsTo f (skeletonLT X n) (skeletonLT Y n)) :
    CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b) :=
  ⟨⟨fun z => ⟨(f z.val.1,z.val.2),(h _).trans z.property⟩,
    ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩,
    fun n z hz => (skeletal Q n _).mpr (hf n ((skeletal P n z).mp hz))⟩

private def liftTrack (ha : A.carrier = ∅)
    (L : C(I × X,Y)) (h : ∀ t x, q (L (t,x)) = p x)
    (he : ∀ e n x, x ∈ skeletonLT X n →
      L (P202.Topology.CellularApproximation.Cylinder.endpoint e,x) ∈ skeletonLT Y n)
    (hr : ∀ n t x, x ∈ skeletonLT X n → L (t,x) ∈ skeletonLT Y (n+1)) :
    Track P.B Q.B :=
  let H : C(I × DeckSpec.Space p b,DeckSpec.Space q b) :=
    ⟨fun z => ⟨(L (z.1,z.2.val.1),z.2.val.2),(h _ _).trans z.2.property⟩, by
      apply Continuous.subtype_mk
      exact (L.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
  { path := H
    ends := fun e => ⟨⟨fun z => H (P202.Topology.CellularApproximation.Cylinder.endpoint e,z),
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun n z hz => (skeletal Q n _).mpr (he e n _ ((skeletal P n z).mp hz))⟩
    stable := by
      intro e
      rw [P.carrier,ha,preimage_empty]
      exact mapsTo_empty _ _
    endpoint_eq := fun _ _ => rfl
    raises := by
      intro n t z hz
      rcases hz with hz|hz
      · rw [P.carrier,ha,preimage_empty] at hz
        exact hz.elim
      exact Or.inr ((skeletal Q (n+1) _).mpr (hr n t _ ((skeletal P n z).mp hz))) }

end

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem successive : CylinderSpec.successive.{u} := by
  intro X Y Z W _ _ _ _ _ _ _ f hf g hg p b C₀ D₀ E₀ hc hd he
  let := Cells.cwStructure g hg
  let m := (bottom g).comp f
  have hm : IsCellular m := by
    intro n w hw
    have ho := hf n hw
    rw [P202.Topology.skeletonIndexing] at ho ⊢
    exact Cells.bottom_skeletonLT g ho
  refine ⟨hm,?_⟩
  let := Cells.cwStructure m hm
  let A := bottomSubcomplex m hm
  let q := (p.comp (retract g)).comp (retract m)
  let d := p.comp g
  let a := d.comp f
  dsimp only
  intro l k j
  let inc : ∀ n, Cell (P202.Topology.MappingCylinder.Space g) n → RelCell A n :=
    fun _ c => ⟨CellLabel.top c,by rintro ⟨_,h⟩; cases h⟩
  let y : ∀ n, RelCell D₀ n → RelCell A n := fun n c => inc n (CellLabel.bottom c.val)
  let x : ∀ n, RelCell C₀ n → RelCell A (n+1) :=
    fun _ c => ⟨CellLabel.prism c.val,by rintro ⟨_,h⟩; cases h⟩
  let z : ∀ n, RelCell E₀ n → RelCell A n := fun n c => inc n (CellLabel.top c.val)
  let v : ∀ n, RelCell D₀ n → RelCell A (n+1) := fun n c => inc _ (CellLabel.prism c.val)
  let e : ∀ n, C(Disk (n+1),Disk n) := fun n =>
    ⟨fun w => (P202.Topology.DiskCylinder.parametrization n w).1,
      continuous_fst.comp (P202.Topology.DiskCylinder.parametrization n).continuous⟩
  let s : Choices q b A := by
    rintro n ⟨c,h⟩
    change CellLabel X (P202.Topology.MappingCylinder.Space g) n at c
    cases c with
    | bottom r => exact (h ⟨r,rfl⟩).elim
    | prism r => exact liftAlong q (CellLabel.prism r) (l _ (rel hc r)) (e _) (fun _ => rfl)
    | top r =>
      change CellLabel Y Z _ at r
      cases r with
      | bottom i => exact liftAlong q (CellLabel.top (CellLabel.bottom i)) (k _ (rel hd i)) (ContinuousMap.id _) (fun _ => rfl)
      | top i => exact liftAlong q (CellLabel.top (CellLabel.top i)) (j _ (rel he i)) (ContinuousMap.id _) (fun _ => rfl)
      | prism i => exact liftAlong q (CellLabel.top (CellLabel.prism i)) (k _ (rel hd i)) (e _) (fun _ => rfl)
  refine ⟨y,x,z,v,s,⟨?_,?_⟩,fun n => ⟨?_,?_⟩,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
  · rintro (i|i) (r|r) h <;> have hh := CellLabel.top.inj (congrArg Subtype.val h)
    · exact congrArg Sum.inl (Subtype.ext (CellLabel.bottom.inj hh))
    · cases hh
    · cases hh
    · exact congrArg Sum.inr (Subtype.ext (CellLabel.top.inj hh))
  · rintro ⟨c,h⟩
    change CellLabel X (P202.Topology.MappingCylinder.Space g) 0 at c
    cases c with
    | bottom r => exact (h ⟨r,rfl⟩).elim
    | top r =>
      change CellLabel Y Z 0 at r
      cases r with
      | bottom i => exact ⟨.inl (rel hd i),rfl⟩
      | top i => exact ⟨.inr (rel he i),rfl⟩
  · rintro ((i|i)|(i|i)) ((r|r)|(r|r)) h <;> have hh := congrArg Subtype.val h
    all_goals try cases hh
    · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext (CellLabel.bottom.inj (CellLabel.top.inj hh))))
    · exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext (CellLabel.prism.inj hh)))
    · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext (CellLabel.top.inj (CellLabel.top.inj hh))))
    · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (CellLabel.prism.inj (CellLabel.top.inj hh))))
  · rintro ⟨c,h⟩
    change CellLabel X (P202.Topology.MappingCylinder.Space g) (n+1) at c
    cases c with
    | bottom r => exact (h ⟨r,rfl⟩).elim
    | prism i => exact ⟨.inl (.inr (rel hc i)),rfl⟩
    | top r =>
      change CellLabel Y Z (n+1) at r
      cases r with
      | bottom i => exact ⟨.inl (.inl (rel hd i)),rfl⟩
      | top i => exact ⟨.inr (.inl (rel he i)),rfl⟩
      | prism i => exact ⟨.inr (.inr (rel hd i)),rfl⟩
  intro _ _ _ _ ω P R S Q
  let F := liftMap P R f (fun _ => rfl) (fun _ _ hw => Cells.cellular_skeletonLT f hf hw)
  let G := liftMap R S g (fun _ => rfl) (fun _ _ hw => Cells.cellular_skeletonLT g hg hw)
  let J := liftMap R Q ((top m).comp (bottom g)) (fun _ => rfl)
    (fun _ _ hw => Cells.top_skeletonLT m (Cells.bottom_skeletonLT g hw))
  let K := liftMap S Q ((top m).comp (top g)) (fun _ => rfl)
    (fun _ _ hw => Cells.top_skeletonLT m (Cells.top_skeletonLT g hw))
  let T := liftTrack P Q hc ((cylinder m).comp ⟨Prod.swap,continuous_swap⟩)
    (fun _ _ => rfl) (by
      intro u n w hw
      cases u
      · exact Cells.bottom_skeletonLT m hw
      · change cylinder m (w,1) ∈ skeletonLT _ n
        rw [cylinder_one]
        exact Cells.top_skeletonLT m (Cells.cellular_skeletonLT m hm hw))
    (fun _ t _ hw => Cells.cylinder_skeletonLT m hm hw t)
  let U := liftTrack R Q hd ((top m).comp ((cylinder g).comp ⟨Prod.swap,continuous_swap⟩))
    (fun _ _ => rfl) (by
      intro u n w hw
      apply Cells.top_skeletonLT m
      cases u
      · exact Cells.bottom_skeletonLT g hw
      · change cylinder g (w,1) ∈ skeletonLT _ n
        rw [cylinder_one]
        exact Cells.top_skeletonLT g (Cells.cellular_skeletonLT g hg hw))
    (fun _ t _ hw => Cells.top_skeletonLT m (Cells.cylinder_skeletonLT g hg hw t))
  refine ⟨F,G,J,K,T,U,?_,?_,?_,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_,fun _ => rfl,?_,?_,fun _ => rfl,
    ?_,?_,?_,?_,?_⟩
  · rw [P.carrier,hc,preimage_empty]
    exact mapsTo_empty _ _
  · rw [R.carrier,hd,preimage_empty]
    exact mapsTo_empty _ _
  · rw [R.carrier,hd,preimage_empty]
    exact mapsTo_empty _ _
  · rw [S.carrier,he,preimage_empty]
    exact mapsTo_empty _ _
  · intro h t w
    rw [P.acts,Q.acts]
    rfl
  · intro h t w
    rw [R.acts,Q.acts]
    rfl
  · intro w
    rw [Q.carrier,bottomSubcomplex_carrier]
    exact ⟨w.val.1,rfl⟩
  · intro w
    exact Subtype.ext (Prod.ext (cylinder_one m w.val.1) rfl)
  · intro w
    exact Subtype.ext (Prod.ext (congrArg (top m) (cylinder_one g w.val.1)) rfl)
  · intro n c w
    unfold disk
    rw [R.chart,Q.chart]
    exact Subtype.ext (Prod.ext (congrArg ((top m).comp (bottom g)) ((k n c).property w)) rfl)
  · intro n c w
    unfold disk
    rw [S.chart,Q.chart]
    exact Subtype.ext (Prod.ext (congrArg ((top m).comp (top g)) ((j n c).property w)) rfl)
  · intro n c w
    let r := P202.Topology.DiskCylinder.parametrization n w
    unfold disk
    rw [P.chart,Q.chart]
    exact Subtype.ext (Prod.ext (congrArg (fun u => cylinder m (u,r.2)) ((l n c).property r.1)) rfl)
  · intro n c w
    let r := P202.Topology.DiskCylinder.parametrization n w
    unfold disk
    rw [R.chart,Q.chart]
    exact Subtype.ext (Prod.ext (congrArg (fun u => top m (cylinder g (u,r.2)))
      ((k n c).property r.1)) rfl)

end IndexGeometry.TOP08.CylinderTracks
