import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

noncomputable section
open Set Topology P202.Cellular P202.Topology
universe u
namespace JointTopology.Homotopy.HCWCylinder
open HCG HCG.Spec HReplacements.Spec HCWQuotient HCWGlueSpec HCGMaps
open CellularApproximation.Cylinder HomotopyExtension
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Charts [CWStructure X] [CWStructure Y] (i : X → Y) : Prop :=
  ∀ n (c : Cell X n), ∃ d : Cell Y n, ∀ z, characteristic Y n d z = i (characteristic X n c z)

section
variable [CWStructure X] [CWStructure Y] {i : X → Y}

lemma charts (hi : EndMap i) : Charts i := by
  obtain ⟨_,_,A,_,e,h⟩ := hi
  exact fun n c => ⟨_,fun z => DFunLike.congr_fun (h n c) z⟩

lemma endOf (hi : IsClosedEmbedding i) (h : Charts i) : EndMap i := by
  choose j hj using h
  exact ⟨hi.continuous, HCWGlue.subcomplexMap_of_charts _ hi j
    (fun n c => ContinuousMap.ext (hj n c))⟩

lemma compEnd [CWStructure Z] {j : Y → Z} (hj : EndMap j) (hi : EndMap i) :
    EndMap (j ∘ i) := by
  apply endOf (hj.choose_spec.1.comp hi.choose_spec.1)
  intro n c
  obtain ⟨d,hd⟩ := charts hi n c
  obtain ⟨e,he⟩ := charts hj n d
  exact ⟨e, fun z => (he z).trans (congrArg j (hd z))⟩

lemma cellular (hi : EndMap i) : IsCellular i := by
  intro k x hx
  obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp hx
  obtain ⟨c,z,rfl⟩ := mem_iUnion.mp h
  obtain ⟨d,hd⟩ := charts hi n c
  exact mem_iUnion₂.mpr ⟨n,hn,mem_iUnion.mpr ⟨d,z,hd _⟩⟩

lemma closedProj {A : Subcomplex Y} {q : Y → Z} (h : Presents A.carrier q) :
    IsClosedMap q := by
  intro S hs
  apply h.1.isClosed_preimage.mp
  by_cases k : ∃ p ∈ S, p ∈ A.carrier
  · obtain ⟨p,hp,ha⟩ := k
    convert hs.union (CWTopology.closed A) using 1
    ext y
    constructor
    · rintro ⟨b,hb,e⟩
      rcases (h.2 _ _).mp e with rfl|he
      · exact Or.inl hb
      exact Or.inr he.2
    rintro (hy|hy)
    · exact ⟨_,hy,rfl⟩
    exact ⟨p,hp,(h.2 _ _).mpr (.inr ⟨ha,hy⟩)⟩
  convert hs using 1
  ext y
  refine ⟨?_,fun hy => ⟨y,hy,rfl⟩⟩
  rintro ⟨b,hb,e⟩
  rwa [← ((h.2 _ _).mp e).resolve_right (fun he => k ⟨b,hb,he.1⟩)]

lemma vertexDim {x : X} (hx : x ∈ skeleton X 0) {n} {c : Cell X n}
    (h : x ∈ openCell X n c) : n = 0 := by
  obtain ⟨m,hm,h'⟩ := mem_iUnion₂.mp hx
  obtain ⟨d,hd⟩ := mem_iUnion.mp h'
  have e : (⟨n,c⟩ : Σ k, Cell X k) = ⟨m,d⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x h hd
  have : n = m := congrArg Sigma.fst e
  omega

/-- An end meeting the collapsed subcomplex only at a vertex retains every chart.
The selected vertex is represented by the new zero-cell of the quotient. -/
lemma descendEnd [CWStructure Z] {A : Subcomplex Y} {q : Y → Z} (a : A)
    (h : Presents A.carrier q) (e : ∀ n, Index A n ≃ Cell Z n)
    (hv : ∀ z, characteristic Z 0 (e 0 (.inl ⟨rfl⟩)) z = q a.val)
    (he : ∀ n c z, characteristic Z n (e n (.inr c)) z = q (characteristic Y n c.val z))
    (hi : EndMap i) {x : X} (hx : x ∈ skeleton X 0)
    (ht : ∀ b, i b ∈ A.carrier → b = x) : EndMap (q ∘ i) := by
  have emb : IsClosedEmbedding i := hi.choose_spec.1
  apply endOf (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (h.1.continuous.comp emb.continuous) ?_ ((closedProj h).comp emb.isClosedMap))
  · intro n c
    obtain ⟨d,hd⟩ := charts hi n c
    by_cases k : d ∈ A.cells n
    · have ha (z) : i (characteristic X n c z) ∈ A.carrier :=
        hd z ▸ selected_disk_mem closureOpenCell A d k z
      let w : OpenDisk n := ⟨0,Metric.mem_ball_self one_pos⟩
      have hn := vertexDim hx (c := c) ⟨w,ht _ (ha _)⟩
      subst n
      exact ⟨_,fun z => (hv z).trans ((h.2 _ _).mpr (.inr ⟨a.property,ha z⟩))⟩
    exact ⟨_,fun z => (he n ⟨d,k⟩ z).trans (congrArg q (hd z))⟩
  intro b c hbc
  rcases (h.2 _ _).mp hbc with k|k
  · exact emb.injective k
  exact (ht _ k.1).trans (ht _ k.2).symm
end

lemma transfer [CWStructure X] (e : X ≃ₜ Y) : ∃ _ : CWStructure Y, EndMap e := by
  have idm : SubcomplexMap (ContinuousMap.id X) :=
    HCWGlue.subcomplexMap_of_charts _ IsClosedEmbedding.id (fun _ c => c) (fun _ _ => rfl)
  obtain ⟨W,h,_⟩ := HCWGlue.unionCW (fun _ => X) (fun _ => ContinuousMap.id X)
    (fun _ => idm) Y (fun _ => (e : C(X,Y))) (fun _ => e.injective) (fun _ => rfl)
    (fun y => ⟨0,e.surjective y⟩) (fun _ => by rw [forall_const]; exact e.isQuotientMap.isClosed_preimage.symm)
  exact ⟨W,e.continuous,h 0⟩

lemma imagePart [CWStructure X] [CWStructure Y] {i : X → Y} (hi : EndMap i)
    (A : Subcomplex X) : ∃ B : Subcomplex Y, B.carrier = i '' A.carrier := by
  apply exists_subcomplex_of_closed_cellUnion _
    (hi.choose_spec.1.isClosedMap _ (CWTopology.closed A))
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨⟨n,c⟩,hc⟩ := HCells.selectCell b
  obtain ⟨d,hd⟩ := charts hi n c
  obtain ⟨z,hz⟩ := hc
  refine ⟨n,d,⟨z,(hd _).trans (congrArg i hz)⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨_,HCells.whole A (c := c) ⟨z,hz⟩ hb ⟨w,rfl⟩,(hd _).symm⟩

open MappingCylinder hiding cylinder top
variable [CWStructure X] [CWStructure Y] (f : C(X,Y))

lemma kcont : Continuous (forgetK (X := X × Interval)).symm := by
  let := cylinderCWStructure X
  have h : Continuous (fun p : Interval × X => forgetK.symm p.swap) := by
    apply (continuityTest _).mpr
    intro n c
    exact liftContinuous (continuous_swap.comp (characteristic _ n c).continuous)
  exact h.comp continuous_swap

omit [CWStructure Y] in
/-- Compare the ordinary product cylinder with the compactly generated model. -/
def compare : Space f ≃ₜ cylinder f where
  toFun := descend f ⟨fun p => cylinderPoint f (forgetK.symm p),
    continuous_quot_mk.comp (continuous_inl.comp kcont)⟩
    ⟨cylinderTarget f,continuous_quot_mk.comp continuous_inr⟩
    (fun x => Quot.sound (Glue.identify x))
  invFun := Quot.lift (Sum.elim (fun z => MappingCylinder.cylinder f (forgetK z))
    (MappingCylinder.top f)) (by intro a b h; cases h; exact cylinder_one f _)
  left_inv := by rintro ⟨p|y⟩ <;> rfl
  right_inv := by rintro ⟨p|y⟩ <;> rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := continuous_quot_lift _
    (((MappingCylinder.cylinder f).continuous.comp forgetContinuous).sumElim
      (MappingCylinder.top f).continuous)

def track (x : X) := range (fun t : Interval => MappingCylinder.cylinder f (x,t))

section
variable (hf : IsCellular f)

lemma ends : letI := Cells.cwStructure f hf;  EndMap (bottom f) ∧ EndMap (MappingCylinder.top f) := by
  let := Cells.cwStructure f hf
  exact ⟨endOf (bottom_closedEmbedding f) (fun _ c => ⟨CellLabel.bottom c, fun _ => rfl⟩),
   endOf (top_closedEmbedding f) (fun _ c => ⟨CellLabel.top c, fun _ => rfl⟩)⟩

lemma trackPart (x : X) (hx : x ∈ skeleton X 0) :
    let := Cells.cwStructure f hf; ∃ A : Subcomplex (Space f), A.carrier = track f x := by
  let := Cells.cwStructure f hf
  obtain ⟨B,hB⟩ := CellularApproximation.exists_vertexSubcomplex x hx
  obtain ⟨C,hC⟩ := CellularApproximation.exists_vertexSubcomplex (f x) (hf 0 hx)
  obtain ⟨⟨n,c⟩,hc⟩ := HCells.selectCell x
  have sub : openCell X n c ⊆ {x} := hB ▸ HCells.whole B hc (by rw [hB]; rfl)
  apply exists_subcomplex_of_closed_cellUnion _
    (isCompact_range ((MappingCylinder.cylinder f).continuous.comp
      (continuous_const.prodMk continuous_id))).isClosed
  rintro _ ⟨t,rfl⟩
  change ∃ m d, MappingCylinder.cylinder f (x,t) ∈ openCell (Space f) m d ∧ _
  by_cases h0 : t = 0
  · subst t
    refine ⟨n,CellLabel.bottom c,?_⟩
    rw [Cells.openCell_bottom]
    refine ⟨⟨x,hc,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨0,by rw [show b = x from sub hb]; rfl⟩
  by_cases h1 : t = 1
  · subst t
    obtain ⟨⟨m,d⟩,hd⟩ := HCells.selectCell (f x)
    have sd : openCell Y m d ⊆ {f x} := hC ▸ HCells.whole C hd (by rw [hC]; rfl)
    refine ⟨m,CellLabel.top d,?_⟩
    rw [Cells.openCell_top,cylinder_one]
    refine ⟨⟨_,hd,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨1,by rw [show b = f x from sd hb]; exact cylinder_one f x⟩
  refine ⟨n+1,CellLabel.prism c,?_⟩
  rw [Cells.openCell_prism]
  refine ⟨⟨(x,t),⟨hc,lt_of_le_of_ne bot_le (Ne.symm h0),lt_of_le_of_ne le_top h1⟩,rfl⟩,?_⟩
  rintro _ ⟨⟨b,s⟩,hb,rfl⟩
  exact ⟨s,by rw [show b = x from sub hb.1]; rfl⟩
end

theorem ordinary : Spec.ordinary.{u} := by
  intro X Y _ _ _ _ f hf
  let := Cells.cwStructure f hf
  obtain ⟨W,h⟩ := transfer (compare f)
  obtain ⟨h0,h1⟩ := ends f hf
  refine ⟨W,compEnd (j := compare f) h h0,compEnd (j := compare f) h h1,?_⟩
  intro x hx
  obtain ⟨A,ha⟩ := trackPart f hf x hx
  obtain ⟨B,hb⟩ := imagePart h A
  refine ⟨B,?_⟩
  rw [hb,ha,track,← range_comp]
  rfl

omit [CWStructure X] [CWStructure Y] in
lemma topTrack (x : X) (b : Y) (h : MappingCylinder.top f b ∈ track f x) : b = f x := by
  obtain ⟨t,ht⟩ := h
  exact (show f x = b from congrArg (retract f) ht).symm

omit [CWStructure X] [CWStructure Y] in
lemma bottomTrack (x b : X) (h : bottom f b ∈ track f x) : b = x := by
  obtain ⟨t,ht⟩ := h
  exact congrArg Prod.fst (cylinder_injective_below f (p := (b,0)) (q := (x,t))
    zero_ne_one ht.symm)

variable {x : X} {y : Y} (g : HCG.Spec.basedMap x y)

omit [CWStructure Y] in
lemma reducedPres : Presents (track g.val x) (reduceCylinder g ∘ compare g.val) := by
  let S := track g.val x
  let q := reduceCylinder g ∘ compare g.val
  have eq (b : Space g.val) (hb : b ∈ S) : q b = reducedTarget g y := by
    obtain ⟨t,rfl⟩ := hb
    exact Quot.sound ⟨⟨t,rfl⟩,rfl⟩
  let inv : reducedCylinder g → Collapse S := Quot.lift
    (proj S ∘ (compare g.val).symm) (by
      rintro _ _ ⟨⟨t,rfl⟩,rfl⟩
      apply ((presents S).2 _ _).mpr
      exact Or.inr ⟨⟨t,rfl⟩,⟨1,(cylinder_one g.val x).trans (congrArg (MappingCylinder.top g.val) g.property)⟩⟩)
  refine ⟨isQuotientMap_quot_mk.comp (compare g.val).isQuotientMap,fun a b => ⟨?_,?_⟩⟩
  · intro h
    have k : proj S ((compare g.val).symm (compare g.val a)) =
        proj S ((compare g.val).symm (compare g.val b)) := congrArg inv h
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at k
    exact ((presents S).2 _ _).mp k
  rintro (rfl|⟨ha,hb⟩)
  · rfl
  exact (eq a ha).trans (eq b hb).symm

theorem reduced : Spec.reduced.{u} := by
  intro X Y _ _ _ _ x y g hf hx
  let := Cells.cwStructure g.val hf
  obtain ⟨A,ha⟩ := trackPart g.val hf x hx
  have h := reducedPres g
  rw [← ha] at h
  let a : A := ⟨bottom g.val x,by rw [ha]; exact ⟨0,rfl⟩⟩
  obtain ⟨W,e,hv,he⟩ := quotient A a _ h
  obtain ⟨h0,h1⟩ := ends g.val hf
  refine ⟨W,descendEnd (q := reduceCylinder g ∘ compare g.val) a h e hv he h0 hx ?_,descendEnd (q := reduceCylinder g ∘ compare g.val) a h e hv he h1
    (show y ∈ skeleton Y 0 from g.property ▸ hf 0 hx) ?_⟩
  · rw [ha]; exact bottomTrack g.val x
  rw [ha]; exact fun b hb => (topTrack g.val x b hb).trans g.property

lemma unionPart {S T : Set X} (h : ∃ A : Subcomplex X, A.carrier = S)
    (k : ∃ B : Subcomplex X, B.carrier = T) :
    ∃ D : Subcomplex X, D.carrier = S ∪ T := by
  obtain ⟨A,rfl⟩ := h
  obtain ⟨B,rfl⟩ := k
  apply exists_subcomplex_of_closed_cellUnion _ ((CWTopology.closed A).union (CWTopology.closed B))
  intro b hb
  obtain ⟨⟨n,c⟩,hc⟩ := HCells.selectCell b
  refine ⟨n,c,hc,?_⟩
  rcases hb with h|h
  · exact (HCells.whole A hc h).trans subset_union_left
  exact (HCells.whole B hc h).trans subset_union_right

def removed := range (bottom g.val) ∪ track g.val x

open scoped unitInterval

def face (x : X) : C(X × Interval, reducedCone x) :=
  ⟨fun p => conePoint x (forgetK.symm (p.1,σ p.2)),continuous_quot_mk.comp
    (kcont.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))⟩

omit [CWStructure X] [CWStructure Y] in
lemma joinEq (a : X) :
    mappingConeCone g (coneBase x a) = mappingConeTarget g (g.val a) :=
  Quot.sound (Glue.identify a)

/-- The free end becomes the tip. Reversal puts the attached base at cone time zero. -/
def pinch : C(Space g.val,mappingCone g) :=
  descend g.val ((⟨mappingConeCone g,continuous_quot_mk.comp continuous_inl⟩ : C(reducedCone x,mappingCone g)).comp (face x))
    ⟨mappingConeTarget g,continuous_quot_mk.comp continuous_inr⟩ (by
      intro b
      change mappingConeCone g (conePoint x (forgetK.symm (b,σ 1))) = _
      rw [unitInterval.symm_one]
      exact joinEq g b)

omit [CWStructure Y] in
lemma pinchConst (b : Space g.val) (hb : b ∈ removed g) :
    pinch g b = mappingConeCone g (conePoint x (forgetK.symm (x,1))) := by
  rcases hb with ⟨a,rfl⟩|⟨t,rfl⟩
  · apply congrArg (mappingConeCone g) (a₁ := face x (a,0))
    exact Quot.sound ⟨.inl unitInterval.symm_zero,rfl⟩
  apply congrArg (mappingConeCone g) (a₁ := face x (x,t))
  exact Quot.sound ⟨.inr rfl,rfl⟩

/-- Reverse the cone parameter again, now landing in the collapse of the ordinary
cylinder. This will witness that the pinch makes precisely the intended identifications. -/
def coneBack : C(reducedCone x,Collapse (removed g)) := by
  let F : HCG.Spec.kProd X Interval → Collapse (removed g) :=
    fun z => proj (removed g) (MappingCylinder.cylinder g.val ((forgetK z).1,σ (forgetK z).2))
  have hc : Continuous F := continuous_quotient_mk'.comp
    ((MappingCylinder.cylinder g.val).continuous.comp
      (forgetContinuous.fst.prodMk (unitInterval.continuous_symm.comp forgetContinuous.snd)))
  refine ⟨Quot.lift F ?_,continuous_quot_lift _ hc⟩
  rintro a _ ⟨h,rfl⟩
  apply ((presents (removed g)).2 _ _).mpr
  refine Or.inr ⟨?_,Or.inr ⟨_,rfl⟩⟩
  rcases h with h|h
  · left
    exact ⟨(forgetK a).1,by rw [h,unitInterval.symm_one]; rfl⟩
  right
  exact ⟨_,by rw [h]⟩

def back : C(mappingCone g,Collapse (removed g)) := by
  let v : C(Y,Collapse (removed g)) :=
    ⟨proj (removed g) ∘ MappingCylinder.top g.val,
      continuous_quotient_mk'.comp (MappingCylinder.top g.val).continuous⟩
  refine ⟨Quot.lift (Sum.elim (coneBack g) v) ?_,
    continuous_quot_lift _ ((coneBack g).continuous.sumElim v.continuous)⟩
  intro a b h
  cases h with
  | identify t =>
    change proj (removed g) (MappingCylinder.cylinder g.val (t,σ 0)) =
      proj (removed g) (MappingCylinder.top g.val (g.val t))
    rw [unitInterval.symm_zero,cylinder_one]

omit [CWStructure Y] in
lemma backPinch (z : Space g.val) : back g (pinch g z) = proj (removed g) z := by
  rcases z with ⟨⟨b,t⟩|b⟩
  · change proj (removed g) (MappingCylinder.cylinder g.val (b,σ (σ t))) =
      proj (removed g) (MappingCylinder.cylinder g.val (b,t))
    rw [unitInterval.symm_symm]
  rfl

omit [CWStructure Y] in
lemma pinchSurj : Function.Surjective (pinch g) := by
  rintro ⟨⟨⟨p⟩⟩|b⟩
  · refine ⟨MappingCylinder.cylinder g.val ((forgetK p).1,σ (forgetK p).2),?_⟩
    change mappingConeCone g (conePoint x (forgetK.symm ((forgetK p).1,σ (σ (forgetK p).2)))) = _
    rw [unitInterval.symm_symm]
    rfl
  exact ⟨MappingCylinder.top g.val b,rfl⟩

omit [CWStructure Y] in
lemma pinchPres : Presents (removed g) (pinch g) := by
  have eq (a b) (h : pinch g a = pinch g b) : a = b ∨ a ∈ removed g ∧ b ∈ removed g := by
    apply ((presents (removed g)).2 _ _).mp
    rw [← backPinch,← backPinch,h]
  refine ⟨⟨?_,pinchSurj g⟩,fun a b => ⟨eq a b,?_⟩⟩
  · apply isCoinducing_iff.mpr
    intro U
    refine ⟨fun h => ?_,fun h => h.preimage (pinch g).continuous⟩
    have hU : IsOpen (back g ⁻¹' (back g '' U)) := by
      apply IsOpen.preimage (back g).continuous
      apply (presents (removed g)).1.isOpen_preimage.mp
      convert h using 1
      ext a
      constructor
      · rintro ⟨z,hz,e⟩
        obtain ⟨b,rfl⟩ := pinchSurj g z
        rw [backPinch] at e
        rcases ((presents (removed g)).2 _ _).mp e with rfl|⟨hb,ha⟩
        · exact hz
        exact mem_of_eq_of_mem (s := U) ((pinchConst g a ha).trans (pinchConst g b hb).symm) hz
      exact fun ha => ⟨_,ha,backPinch g a⟩
    have inj : Function.Injective (back g) := by
      intro a b he
      obtain ⟨a,rfl⟩ := pinchSurj g a
      obtain ⟨b,rfl⟩ := pinchSurj g b
      rw [backPinch,backPinch] at he
      rcases ((presents (removed g)).2 _ _).mp he with rfl|⟨ha,hb⟩
      · rfl
      exact (pinchConst g a ha).trans (pinchConst g b hb).symm
    rwa [preimage_image_eq _ inj] at hU
  rintro (rfl|⟨ha,hb⟩)
  · rfl
  exact (pinchConst g a ha).trans (pinchConst g b hb).symm

omit [CWStructure Y] in
lemma baseCont : Continuous (coneBase x) :=
  continuous_quot_mk.comp (kcont.comp (continuous_id.prodMk continuous_const))

omit [CWStructure Y] in
lemma coneEmbedding (hg : IsClosedEmbedding g.val) :
    IsClosedEmbedding (mappingConeCone g) := by
  let r := Function.extend g.val (coneBase x) (fun _ => coneBase x x)
  let R : mappingCone g → reducedCone x := Quot.lift (Sum.elim id r) (by
    intro a b h
    cases h with
    | identify a => exact (hg.injective.extend_apply (coneBase x) (fun _ => coneBase x x) a).symm)
  have inj : Function.Injective (mappingConeCone g) :=
    fun a b h => show a = b from congrArg R h
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_quot_mk.comp continuous_inl) inj ?_
  intro S hs
  let T := g.val '' (coneBase x ⁻¹' S)
  let p : mappingCone g → Prop := Quot.lift (Sum.elim (· ∈ S) (· ∈ T)) (by
    intro a b h
    cases h with
    | identify u =>
      change (coneBase x u ∈ S) = (g.val u ∈ T)
      apply propext
      refine ⟨fun h => ⟨u,h,rfl⟩,?_⟩
      rintro ⟨a,ha,e⟩
      rwa [← hg.injective e])
  apply (show IsQuotientMap (Quot.mk (Glue (coneBase x) (⇑g.val))) from
    isQuotientMap_quot_mk).isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  constructor
  · change IsClosed (mappingConeCone g ⁻¹' (mappingConeCone g '' S))
    rwa [preimage_image_eq _ inj]
  change IsClosed (mappingConeTarget g ⁻¹' (mappingConeCone g '' S))
  convert hg.isClosedMap _ (hs.preimage baseCont) using 1
  ext b
  constructor
  · rintro ⟨z,hz,e⟩
    exact Eq.mp (congrArg p e) hz
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,ha,joinEq g a⟩

section
variable {D : Subcomplex X} {q : X → Y}

lemma sendCell (a : D) (h : Presents D.carrier q) (e : ∀ n, Index D n ≃ Cell Y n)
    (hv : ∀ z, characteristic Y 0 (e 0 (.inl ⟨rfl⟩)) z = q a.val)
    (he : ∀ n c z, characteristic Y n (e n (.inr c)) z = q (characteristic X n c.val z))
    {S : Set Y} {b : X} {n} (c : Cell X n)
    (hb : b ∈ openCell X n c) (hs : MapsTo q (openCell X n c) S) :
    ∃ m d, q b ∈ openCell Y m d ∧ openCell Y m d ⊆ S := by
  by_cases k : c ∈ D.cells n
  · have ha : b ∈ D.carrier := mem_iUnion₂.mpr ⟨n,⟨c,k⟩,hb⟩
    have eq (z) := (hv z).trans ((h.2 _ _).mpr (Or.inr ⟨a.property,ha⟩))
    refine ⟨0,_,⟨⟨0,Metric.mem_ball_self one_pos⟩,eq _⟩,?_⟩
    rintro _ ⟨w,rfl⟩
    exact mem_of_eq_of_mem (eq _) (hs hb)
  obtain ⟨z,rfl⟩ := hb
  refine ⟨n,_,⟨z,he n ⟨c,k⟩ _⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  exact mem_of_eq_of_mem (he n ⟨c,k⟩ _) (hs ⟨w,rfl⟩)
end

omit [CWStructure Y] in
lemma inCone (b : X) (t : Interval) :
    pinch g (MappingCylinder.cylinder g.val (b,t)) ∈ range (mappingConeCone g) :=
  ⟨face x (b,t),rfl⟩

/-- For a subcomplex inclusion, each cone point comes from a whole cylinder cell
whose image stays in the cone. At the attached face we use the given subcomplex. -/
lemma coneCells (hf : IsCellular g.val) (hg : Part g.val) (z : reducedCone x) :
    letI := Cells.cwStructure g.val hf
    ∃ (b : Space g.val) (n : ℕ) (c : Cell (Space g.val) n),
      pinch g b = mappingConeCone g z ∧ b ∈ openCell (Space g.val) n c ∧
      MapsTo (pinch g) (openCell (Space g.val) n c) (range (mappingConeCone g)) := by
  let := Cells.cwStructure g.val hf
  obtain ⟨p,rfl⟩ := (show Function.Surjective (conePoint x) from Quot.mk_surjective) z
  obtain ⟨⟨a,t⟩,rfl⟩ := (forgetK (X := X × Interval)).symm.surjective p
  refine ⟨MappingCylinder.cylinder g.val (a,σ t),?_⟩
  have eq : pinch g (MappingCylinder.cylinder g.val (a,σ t)) =
      mappingConeCone g (conePoint x (forgetK.symm (a,t))) := by
    change mappingConeCone g (conePoint x (forgetK.symm (a,σ (σ t)))) = _
    rw [unitInterval.symm_symm]
  obtain ⟨⟨n,c⟩,hc⟩ := HCells.selectCell a
  by_cases h0 : σ t = 0
  · refine ⟨n,CellLabel.bottom c,eq,?_⟩
    rw [h0,Cells.openCell_bottom]
    refine ⟨⟨_,hc,rfl⟩,?_⟩
    rintro _ ⟨b,_,rfl⟩
    exact inCone g b 0
  by_cases h1 : σ t = 1
  · obtain ⟨_,A,hA⟩ := hg
    obtain ⟨⟨m,d⟩,hd⟩ := HCells.selectCell (g.val a)
    refine ⟨m,CellLabel.top d,eq,?_⟩
    rw [h1,cylinder_one,Cells.openCell_top]
    refine ⟨⟨_,hd,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    have hm := HCells.whole A hd (by rw [hA]; exact mem_range_self a) hb
    rw [hA] at hm
    obtain ⟨u,rfl⟩ := hm
    exact ⟨_,joinEq g u⟩
  refine ⟨n+1,CellLabel.prism c,eq,?_⟩
  rw [Cells.openCell_prism]
  refine ⟨⟨(a,σ t),⟨hc,lt_of_le_of_ne bot_le (Ne.symm h0),lt_of_le_of_ne le_top h1⟩,rfl⟩,?_⟩
  rintro _ ⟨⟨b,s⟩,_,rfl⟩
  exact inCone g b s

theorem mapping : Spec.mapping.{u} := by
  intro X Y _ _ _ _ x y g hf hx
  let := Cells.cwStructure g.val hf
  obtain ⟨h0,h1⟩ := ends g.val hf
  obtain ⟨D,hd⟩ : ∃ D : Subcomplex (Space g.val), D.carrier = removed g :=
    unionPart ⟨_,bottomSubcomplex_carrier g.val hf⟩ (trackPart g.val hf x hx)
  let a : D := ⟨bottom g.val x,by rw [hd]; exact Or.inl (mem_range_self x)⟩
  have h := pinchPres g
  rw [← hd] at h
  obtain ⟨W,e,hv,he⟩ := quotient D a _ h
  refine ⟨W,?_,?_⟩
  · apply descendEnd (q := pinch g) a h e hv he h1
      (show y ∈ skeleton Y 0 from g.property ▸ hf 0 hx)
    rw [hd]
    rintro b (⟨c,hc⟩|hb)
    · exact (zero_ne_one (show (0 : Interval) = 1 from congrArg (height g.val) hc)).elim
    exact (topTrack g.val x b hb).trans g.property
  intro hg
  have emb := coneEmbedding g hg.1
  refine ⟨emb,exists_subcomplex_of_closed_cellUnion _ emb.isClosed_range ?_⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨b,n,c,eq,hb,hs⟩ := coneCells g hf hg z
  rw [← eq]
  exact sendCell a h e hv he c hb hs

lemma partOf {i : X → Y} (h : EndMap i) : Part i := by
  obtain ⟨_,emb,A,hA,_⟩ := h
  exact ⟨emb,A,hA⟩

def identityBased (x : X) : HCG.Spec.basedMap x x := ⟨ContinuousMap.id X,rfl⟩

/-- The reduced mapping cone of the identity is the reduced cone itself. -/
def coneEquiv (x : X) : mappingCone (identityBased x) ≃ₜ reducedCone x where
  toFun := Quot.lift (Sum.elim id (coneBase x)) (by intro a b h; cases h; rfl)
  invFun := mappingConeCone (identityBased x)
  left_inv := by
    rintro ⟨z|a⟩
    · rfl
    exact joinEq (identityBased x) a
  right_inv := fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_id.sumElim baseCont)
  continuous_invFun := continuous_quot_mk.comp continuous_inl

theorem cone : Spec.cone.{u} := by
  intro X _ _ x hx
  obtain ⟨W,h,_⟩ := mapping (identityBased x) (fun _ _ ht => ht) hx
  obtain ⟨V,hv⟩ := transfer (coneEquiv x)
  exact ⟨V,compEnd (j := coneEquiv x) (i := mappingConeTarget (identityBased x)) hv h⟩

theorem iterated : Spec.iterated.{u} := by
  intro X Y _ _ _ _ x y g hf hx
  obtain ⟨W,h,_⟩ := mapping g hf hx
  let j : HCG.Spec.basedMap y (mappingConeTarget g y) :=
    ⟨⟨mappingConeTarget g,h.choose⟩,rfl⟩
  have hy : y ∈ skeleton Y 0 := g.property ▸ hf 0 hx
  obtain ⟨V,hj,inc⟩ := mapping j (cellular h) hy
  obtain ⟨emb,A,ha⟩ := inc (partOf h)
  let a : A := ⟨mappingConeCone j (coneBase y y), by rw [ha]; exact mem_range_self _⟩
  exact ⟨W,j,rfl,h.choose_spec,V,A,a,hj,emb,ha,canonical A a⟩

end JointTopology.Homotopy.HCWCylinder
