import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoComponents
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttachBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCoConnected
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains (Pair)
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
namespace JointTopology.Homotopy.HSerreCoComponents
open HSerreCoBasis HAttachBoundary
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open HSerreCoConnected
open Set ConnectedComponents Topology P202.Topology
variable {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y]

def part {X : TopCat.{u}} (i : ConnectedComponents X) : Set X := {x | mk x = i}
abbrev piece {X : TopCat.{u}} (i : ConnectedComponents X) := TopCat.of (part i)

omit [CWStructure X] in
lemma part_eq (x : X) : part (mk x) = connectedComponent x :=
  Set.ext fun _ => coe_eq_coe'

instance conn (i : ConnectedComponents X) : ConnectedSpace (piece i) := by
  obtain ⟨x,rfl⟩ := surjective_coe i
  change ConnectedSpace ↥(part (mk x))
  rw [part_eq]
  exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

lemma same {Z : Type u} [TopologicalSpace Z] {x y : Z} (p : Path x y) :
    mk y = mk x :=
  coe_eq_coe'.mpr ((isConnected_range p.continuous).subset_connectedComponent
    ⟨0,p.source⟩ ⟨1,p.target⟩)

def label {n : ℕ} (c : Cell X n) := mk (center n c)
lemma diskLabel {n : ℕ} (c : Cell X n) (z : Disk n) :
    mk (characteristic X n c z) = label c := same (HLayer.spoke n c z)

@[reducible] def cells (i : ConnectedComponents X) : CellStructure (piece i) where
  Cell n := {c : Cell X n // label c = i}
  characteristic n c := ⟨fun z => ⟨characteristic X n c.val z,
    (diskLabel c.val z).trans c.property⟩,
    (characteristic X n c.val).continuous.subtype_mk _⟩

section
attribute [local instance] cells
variable (i : ConnectedComponents X)

lemma sk (x : piece i) (n : ℕ) :
    x ∈ skeletonLT (piece i) n ↔ x.val ∈ skeletonLT X n := by
  simp only [skeletonLT,mem_iUnion,openCell,mem_range]
  constructor
  · rintro ⟨m,h,c,z,e⟩
    exact ⟨m,h,c.val,z,congrArg Subtype.val e⟩
  · rintro ⟨m,h,c,z,e⟩
    exact ⟨m,h,⟨c,(diskLabel c (interiorInclusion m z)).symm.trans
      ((congrArg mk e).trans x.property)⟩,z,Subtype.ext e⟩

lemma pickCell {n : ℕ} {x : piece i} {c : Cell X n} (hx : x.val ∈ openCell X n c) :
    ∃ d : Cell (piece i) n, d.val = c ∧ x ∈ openCell (piece i) n d := by
  obtain ⟨z,e⟩ := hx
  exact ⟨⟨c,(diskLabel c (interiorInclusion n z)).symm.trans
    ((congrArg mk e).trans x.property)⟩,rfl,z,Subtype.ext e⟩

def forgetCell (p : Σ n, Cell (piece i) n) : Σ n, Cell X n := ⟨p.1,p.2.val⟩
lemma forget_inj : Function.Injective (forgetCell i) := by
  rintro ⟨n,⟨a,h⟩⟩ ⟨m,⟨b,k⟩⟩ e
  change Sigma.mk n a = (⟨m,b⟩ : Σ n, Cell X n) at e
  cases e
  rfl

lemma existsCW : ∃ C : CWStructure (piece i), C.toCellStructure = cells i := by
  classical
  apply weakCWConstructor
  · intro n c
    exact IsEmbedding.of_comp (g := (Subtype.val : piece i → X))
      ((characteristic (piece i) n c).continuous.comp (continuous_subtype_val.subtype_mk _))
      continuous_subtype_val (CWStructure.interior_embedding n c.val)
  · intro a _ b _ ne
    apply disjoint_left.mpr
    rintro x ⟨z,h⟩ ⟨t,k⟩
    apply ne
    apply forget_inj i
    exact CWStructure.disjoint_interiors.elim_set (mem_univ (forgetCell i a))
      (mem_univ (forgetCell i b)) x.val ⟨z,congrArg Subtype.val h⟩ ⟨t,congrArg Subtype.val k⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n,c,h⟩ := mem_iUnion₂.mp ((CWStructure.cover (X := X)).symm ▸
      (mem_univ x.val) : x.val ∈ ⋃ n, ⋃ c, openCell X n c)
    obtain ⟨d,_,hd⟩ := pickCell i h
    exact mem_iUnion₂.mpr ⟨n,d,hd⟩
  · intro n c z _
    exact (sk i _ n).mpr (CWStructure.boundary_lands n c.val (mem_univ z))
  · intro n c
    obtain ⟨F,hF⟩ := CWStructure.closure_finite n c.val
    refine ⟨F.preimage _ (forget_inj i).injOn, ?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨⟨k,b⟩,hb,hx⟩ := mem_iUnion₂.mp (hF ⟨z,rfl⟩)
    obtain ⟨d,e,hd⟩ := pickCell i (x := characteristic (piece i) n c z) (c := b) hx
    subst b
    exact mem_iUnion₂.mpr ⟨⟨k,d⟩,Finset.mem_preimage.mpr hb,hd⟩
  · intro A
    refine ⟨fun h n c => h.preimage (characteristic (piece i) n c).continuous,fun h => ?_⟩
    rw [← preimage_image_eq A (Subtype.val_injective : Function.Injective (Subtype.val : piece i → X))]
    apply IsClosed.preimage continuous_subtype_val
    apply (CWStructure.weak_topology _).mpr
    intro n c
    by_cases e : label c = i
    · change IsClosed ((Subtype.val ∘ characteristic (piece i) n ⟨c,e⟩) ⁻¹' (Subtype.val '' A))
      rw [preimage_comp,preimage_image_eq _ Subtype.val_injective]
      exact h n ⟨c,e⟩
    · suffices characteristic X n c ⁻¹' (Subtype.val '' A) = ∅ by rw [this]; exact isClosed_empty
      apply eq_empty_of_forall_notMem
      rintro z ⟨x,_,hx⟩
      exact e ((diskLabel c z).symm.trans ((congrArg mk hx.symm).trans x.property))
end

@[reducible] def adjust {Z : Type u} [TopologicalSpace Z] (C : CWStructure Z) (S : CellStructure Z)
    (e : C.toCellStructure = S) : CWStructure Z :=
  { C with
    toCellStructure := S
    interior_embedding := by subst S; exact C.interior_embedding
    disjoint_interiors := by subst S; exact C.disjoint_interiors
    cover := by subst S; exact C.cover
    boundary_lands := by subst S; exact C.boundary_lands
    closure_finite := by subst S; exact C.closure_finite
    weak_topology := by subst S; exact C.weak_topology
    attachment_quotient := by subst S; exact C.attachment_quotient }

@[reducible] instance cw (i : ConnectedComponents X) : CWStructure (piece i) :=
  adjust (existsCW i).choose (cells i) (existsCW i).choose_spec

def inc (i : ConnectedComponents X) : piece i ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

variable {p n : ℕ}
def localN {a : Cell X (p+1)} (N : Normalization a n) :
    Normalization (m := p) (B := piece (label a)) (Subtype.mk a (show label a = label a from rfl)) n :=
  let h : ∀ q, mk (N.G q) = label a := fun ⟨x,t⟩ =>
    (isConnected_range (show Continuous (fun s => N.G (x,s)) from
      N.G.continuous.comp (continuous_const.prodMk continuous_id))).subset_connectedComponent
      (show characteristic X (p+1) a (boundaryInclusion _ x) ∈ _ from ⟨0,N.start x⟩)
      ⟨t,rfl⟩ |> coe_eq_coe'.mpr |>.trans (diskLabel _ _)
  { D := N.D
    c := fun j => Subtype.mk (N.c j) (show label (N.c j) = label a from same (route N j))
    G := ⟨fun q => ⟨N.G q,h q⟩,N.G.continuous.subtype_mk _⟩
    start := fun x => Subtype.ext (N.start x)
    stays := fun x => (sk _ _ _).mpr (N.stays x)
    rest := fun x hx => (sk _ _ _).mpr (N.rest x hx)
    piece := fun j z => Subtype.ext (N.piece j z)
    endpoints := fun e => ⟨(N.endpoints e).1,fun x t => Subtype.ext ((N.endpoints e).2 x t)⟩ }

lemma localRoute {a : Cell X (p+1)} (N : Normalization a n) (j : Fin n) (L : integral.{v,u} X) :
    reversePath (pullback (inc (label a)) L) (route (localN N) j) =
    reversePath L (route N j) := by
  change reversePath L ((route (localN N) j).map (inc (label a)).hom.continuous) = _
  unfold route
  dsimp only
  rw [Path.map_trans]
  rfl

set_option linter.checkUnivs false in
abbrev Complex (R : Type) [CommRing R] := CochainComplex (ModuleCat.{max u v} R) ℕ
section
variable {R : Type} [CommRing R] {I : Type u} (D : I → Complex.{u,v} R)
def prodC : Complex.{u,v} R where
  X n := ModuleCat.of R (∀ i, (D i).X n)
  d n m := ModuleCat.ofHom (LinearMap.pi fun i =>
    ((D i).d n m).hom.comp (LinearMap.proj i))
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change (D i).d n m (x i) = 0
    rw [(D i).shape n m h]
    rfl
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change (D i).d m k ((D i).d n m (x i)) = 0
    rw [← ModuleCat.comp_apply,d_comp_d]
    rfl

def pr (i : I) : prodC D ⟶ D i where
  f n := ModuleCat.ofHom (LinearMap.proj i)
  comm' := by intros; rfl

def lift {E : Complex.{u,v} R} (g : ∀ i, E ⟶ D i) : E ⟶ prodC D where
  f n := ModuleCat.ofHom (LinearMap.pi fun i => ((g i).f n).hom)
  comm' n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change (D i).d n m ((g i).f n x) = (g i).f m (E.d n m x)
    rw [← ModuleCat.comp_apply,(g i).comm,ModuleCat.comp_apply]
end
variable {r : pairsType.{0,v,u}} {η : Generators}
abbrev FamilyC (r : pairsType.{0,v,u}) (η : Generators) :=
  ∀ (Z : TopCat.{u}) [CWStructure Z] [ConnectedSpace Z] (L : integral.{v,u} Z), Cellular r η Z L
variable (A : FamilyC r η) (L : integral.{v,u} X) (K : integral.{v,u} Y)
abbrev factor (i : ConnectedComponents X) :=
  A (piece i) (pullback (inc i) L)
abbrev D (i : ConnectedComponents X) := (factor A L i).C

def ev (p : ℕ) : (prodC (D A L)).X p ≃+ Values L p where
  toFun x c := (factor A L (label c)).ev p (x (label c)) (Subtype.mk c (show label c = label c from rfl))
  invFun y i := ((factor A L i).ev p).symm (fun c => y c.val)
  left_inv x := by
    funext i
    apply ((factor A L i).ev p).injective
    rw [AddEquiv.apply_symm_apply]
    funext c
    rcases c with ⟨c,h⟩
    subst i
    rfl
  right_inv y := by
    funext c
    simp only [AddEquiv.apply_symm_apply]
  map_add' x y := by
    funext c
    exact congrFun (map_add ((factor A L (label c)).ev p) (x (label c)) (y (label c))) _

lemma ev_here (p : ℕ) (x : (prodC (D A L)).X p) (i : ConnectedComponents X)
    (c : Cell (piece i) p) :
    ev A L p x c.val = (factor A L i).ev p (x i) c := by
  rcases c with ⟨c,h⟩
  subst i
  rfl

section Maps
variable (f : X ⟶ Y) (b : CellularMap X Y) (J : f.hom.Homotopy b.map)
  (β : pullback f K ⟶ L) (i : ConnectedComponents X)

def dest := f.hom.continuous.connectedComponentsMap
omit [CWStructure X] [CWStructure Y] in
lemma dest_eq (x : piece i) : mk (f x.val) = dest f i :=
  congrArg (dest f) x.property
def lf : piece i ⟶ piece (dest f i) :=
  TopCat.ofHom ⟨fun x => ⟨f x.val,dest_eq f i x⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma track {Z : Type u} [TopologicalSpace Z] (g : C(unitInterval,Z)) (t : unitInterval) :
    mk (g t) = mk (g 0) :=
  coe_eq_coe'.mpr ((isConnected_range g.continuous).subset_connectedComponent ⟨0,rfl⟩ ⟨t,rfl⟩)

lemma jmem (x : piece i) (t : unitInterval) : mk (J (t,x.val)) = dest f i :=
  (track ⟨fun s => J (s,x.val),J.continuous.comp (continuous_id.prodMk continuous_const)⟩ t).trans
    ((congrArg mk (J.apply_zero x.val)).trans (dest_eq f i x))

def lb (J : f.hom.Homotopy b.map) (i : ConnectedComponents X) :
    CellularMap (piece i) (piece (dest f i)) where
  map := ⟨fun x => ⟨b.map x.val,(congrArg mk (J.apply_one x.val)).symm.trans (jmem f b J i x 1)⟩,
    (b.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
  skeletal n _ hx := (sk _ _ _).mpr (b.skeletal n ((sk _ _ _).mp hx))

def lJ : (lf f i).hom.Homotopy (lb f b J i).map where
  toFun q := ⟨J (q.1,q.2.val),jmem f b J i q.2 q.1⟩
  continuous_toFun := (J.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext (J.apply_zero x.val)
  map_one_left x := Subtype.ext (J.apply_one x.val)

def lβ (β : pullback f K ⟶ L) (i : ConnectedComponents X) :
    pullback (lf f i) (pullback (inc (dest f i)) K) ⟶ pullback (inc i) L where
  app x := β.app ⟨x.as.val⟩
  naturality x y g := by
    induction g using Quotient.inductionOn with
    | _ p => exact β.naturality ((FundamentalGroupoid.map (inc i).hom).map
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)))


lemma track_inv (x : piece i) :
    (homotopyIso (f := lf f i) (g := TopCat.ofHom (lb f b J i).map)
      (lJ f b J i) (pullback (inc (dest f i)) K)).inv.app ⟨x⟩ =
    (homotopyIso (f := f) (g := TopCat.ofHom b.map) J K).inv.app ⟨x.val⟩ := by
  let e := homotopyIso (f := f) (g := TopCat.ofHom b.map) J K
  apply (cancel_epi (e.hom.app ⟨x.val⟩)).mp
  rw [show e.hom.app ⟨x.val⟩ ≫ e.inv.app ⟨x.val⟩ = _ from e.hom_inv_id_app _]
  exact (homotopyIso (f := lf f i) (g := TopCat.ofHom (lb f b J i).map)
    (lJ f b J i) (pullback (inc (dest f i)) K)).hom_inv_id_app ⟨x⟩

def smallCell {a : Cell X p} : Cell (piece (label a)) p :=
  Subtype.mk a (show label a = label a from rfl)

def ld {a : Cell X p} (d : HLayerMap.Disks b.map p a) :
    HLayerMap.Disks (lb f b J (label a)).map p (smallCell (a := a)) :=
  let h : ∀ q, mk (d.G q) = dest f (label a) := fun ⟨z,t⟩ =>
    (track ⟨fun s => d.G (z,s),d.G.continuous.comp (continuous_const.prodMk continuous_id)⟩ t).trans
      ((congrArg mk (d.start z)).trans
        ((lb f b J (label a)).map (characteristic _ p (smallCell (a := a)) z)).property)
  { G := ⟨fun q => ⟨d.G q,h q⟩,d.G.continuous.subtype_mk _⟩
    stage := fun q => (sk _ _ _).mpr (d.stage q)
    start := fun z => Subtype.ext (d.start z)
    fixed := fun z hz t => Subtype.ext (d.fixed z hz t)
    n := d.n
    D := d.D
    c := fun j => Subtype.mk (d.c j) (show label (d.c j) = dest f (label a) from
      (same (HLayerMap.route d j)).trans ((lb f b J (label a)).map
        (center p (smallCell (a := a)))).property)
    rest := fun z hz => (sk _ _ _).mpr (d.rest z hz)
    piece := fun j z => Subtype.ext (d.piece j z)
    sign := d.sign
    unit := d.unit
    orientation := d.orientation }

lemma ldRoute {a : Cell X p} (d : HLayerMap.Disks b.map p a) (j : Fin d.n) :
    reversePath (pullback (inc (dest f (label a))) K) (HLayerMap.route (ld f b J d) j) =
    reversePath K (HLayerMap.route d j) := by
  change reversePath K ((HLayerMap.route (ld f b J d) j).map (inc _).hom.continuous) = _
  unfold HLayerMap.route
  dsimp only
  rw [Path.map_trans]
  rfl

abbrev restriction (i : ConnectedComponents X) :=
  contra r (arrow (inc i)) (𝟙 (pullback (inc i) L))

lemma square (r : pairsType.{0,v,u}) (β : pullback f K ⟶ L) (i : ConnectedComponents X) :
    contra r (arrow f) β ≫ restriction (r := r) L i =
    restriction (r := r) K (dest f i) ≫ contra r (arrow (lf f i)) (lβ L K f β i) := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  funext s
  rfl
end Maps

attribute [local instance high] Pi.module
def singularSplit (r : pairsType.{0,v,u}) (p : ℕ) :
    (cochains r (absolute X) L).homology p ≃+
      ∀ i : ConnectedComponents X,
        (cochains r (absolute (piece i)) (pullback (inc i) L)).homology p := by
  letI := CWTopology.localPaths X
  have ho : ∀ i : ConnectedComponents X, IsOpen (part i) := by
    intro i
    obtain ⟨x,rfl⟩ := surjective_coe i
    rw [part_eq]
    exact isOpen_connectedComponent
  have hd : Pairwise (fun i j : ConnectedComponents X => Disjoint (part i) (part j)) :=
    fun _ _ e => disjoint_left.mpr fun _ h k => e (Eq.trans (Eq.symm h) k)
  have hc : (⋃ i : ConnectedComponents X, part i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨mk x,rfl⟩
  exact (LinearEquiv.ofBijective _ (cochain_partition (absolute X) L r part ho hd hc p)).toAddEquiv

def cellularSplit (p : ℕ) : (prodC (D A L)).homology p ≃+
    ∀ i, (D A L i).homology p :=
  (LinearEquiv.ofBijective _ (product_homology (pr (D A L))
    (fun _ => Function.bijective_id) p)).toAddEquiv

def comparison (p : ℕ) : (prodC (D A L)).homology p ≃+
    (cochains r (absolute X) L).homology p :=
  ((cellularSplit A L p).trans (AddEquiv.piCongrRight (fun i => (factor A L i).iso p))).trans
    (singularSplit L r p).symm

lemma comparison_pr (p : ℕ) (z : (prodC (D A L)).homology p) (i : ConnectedComponents X) :
    homologyMap (restriction (r := r) L i) p (comparison A L p z) =
      (factor A L i).iso p (homologyMap (pr (D A L) i) p z) :=
  congrFun ((singularSplit L r p).apply_symm_apply
    (fun j => (factor A L j).iso p (homologyMap (pr (D A L) j) p z))) i

def assemble : Cellular r η X L where
  C := prodC (D A L)
  ev := ev A L
  iso := comparison A L
  incidence := by
    intro p n a N w hs _ z
    have h := (factor A L (label a)).incidence (localN N) w hs
      (lift_normalization _) (z (label a))
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [localRoute,← ev_here]
    rfl

lemma projected {I : Type u} {E : Complex.{u,v} ℤ} (B : I → Complex.{u,v} ℤ)
    (g : ∀ i, E ⟶ B i) (i : I) : lift B g ≫ pr B i = g i := by
  apply HomologicalComplex.Hom.ext
  funext n
  rfl

theorem components_conditional : HSerreCoConnected.Expected.connected.{u,v} →
    Expected.components.{u,v} := by
  intro h r η hη
  obtain ⟨A,nat⟩ := h r η hη
  refine ⟨fun X _ L => assemble A L, ?_⟩
  intro X Y _ _ L K f b J β
  have localMaps (i : ConnectedComponents X) :=
    nat (piece i) (piece (dest f i)) (pullback (inc i) L)
      (pullback (inc (dest f i)) K) (lf f i) (lb f b J i) (lJ f b J i) (lβ L K f β i)
  choose g hg hd using localMaps
  let G : ∀ i, prodC (D (r := r) A K) ⟶ D (r := r) A L i := fun i => pr (D (r := r) A K) (dest f i) ≫ g i
  refine ⟨lift (D (r := r) A L) G, ?_, ?_⟩
  · intro p z
    apply (singularSplit L r p).injective
    funext i
    change homologyMap (restriction (r := r) L i) p
      (comparison (r := r) A L p (homologyMap (lift (D (r := r) A L) G) p z)) =
      homologyMap (restriction (r := r) L i) p
        (homologyMap (contra r (arrow f) β) p (comparison (r := r) A K p z))
    rw [comparison_pr,← ModuleCat.comp_apply,← homologyMap_comp,projected,
      ← ModuleCat.comp_apply,← homologyMap_comp,square,homologyMap_comp,ModuleCat.comp_apply,
      homologyMap_comp,ModuleCat.comp_apply,comparison_pr]
    exact hg i p _
  · intro p a d z
    let i := label a
    have e := hd i p (smallCell (a := a)) (ld f b J d) (z (dest f i))
    refine e.trans ?_
    simp only [NatTrans.comp_app]
    rw [track_inv K f b J i (center p (smallCell (a := a)))]
    unfold lβ
    dsimp only
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    rw [ldRoute,← ev_here]
    rfl

end JointTopology.Homotopy.HSerreCoComponents

universe v8_closure_3b346e37e5f3d88e_u0 v8_closure_3b346e37e5f3d88e_u1
theorem _root_.«JointTopology».«Homotopy».«HSerreCoComponents».«components» : _root_.«JointTopology».«Homotopy».«HSerreCoComponents».«Expected».«components».{v8_closure_3b346e37e5f3d88e_u0, v8_closure_3b346e37e5f3d88e_u1} :=
  @_root_.«JointTopology».«Homotopy».«HSerreCoComponents».«components_conditional».{v8_closure_3b346e37e5f3d88e_u0, v8_closure_3b346e37e5f3d88e_u1} (@_root_.«JointTopology».«Homotopy».«HSerreCoConnected».«connected».{v8_closure_3b346e37e5f3d88e_u0, v8_closure_3b346e37e5f3d88e_u1})
