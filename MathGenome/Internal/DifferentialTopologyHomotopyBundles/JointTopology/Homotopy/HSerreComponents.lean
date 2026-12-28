import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttachBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreComponents
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreConnected
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open JointTopology.LocalSystems JointTopology.LocalHomology Set Topology Classical
open scoped DirectSum
universe u v
namespace JointTopology.Homotopy.HSerreComponents
open HSerreConnected HSerreH HLayer HAttachBoundary HSerreLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B Y : TopCat.{u}} [CWStructure B] [CWStructure Y]
local notation "cc" => ConnectedComponents.mk
abbrev part (i : ConnectedComponents B) : Set B := {x | cc x = i}
abbrev space (i : ConnectedComponents B) := TopCat.of (part (B := B) i)

lemma part_connected (i : ConnectedComponents B) : IsConnected (part (B := B) i) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  change IsConnected (cc ⁻¹' {cc x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

lemma part_open (i : ConnectedComponents B) : IsOpen (part (B := B) i) := by
  let := CWTopology.localPaths B
  exact (isOpen_discrete ({i} : Set (ConnectedComponents B))).preimage ConnectedComponents.continuous_coe

lemma same {x y : B} (γ : Path x y) : cc y = cc x :=
  ConnectedComponents.coe_eq_coe'.mpr (pathComponent_subset_component _ ⟨γ⟩)

variable {p : ℕ}
lemma disk_cc (a : Cell B p) (z : Disk p) :
    cc (characteristic B p a z) = cc (point a) := same (spoke _ a z)

variable (i : ConnectedComponents B)
/-- Keep the original characteristic maps, now valued in the component of the center. -/
@[instance_reducible] def cells : CellStructure (space (B := B) i) where
  Cell n := {a : Cell B n // cc (point a) = i}
  characteristic n a := ⟨fun z => ⟨characteristic B n a.val z, (disk_cc a.val z).trans a.property⟩,
    (characteristic B n a.val).continuous.subtype_mk _⟩

local instance partCells : CellStructure (space (B := B) i) := cells i
lemma label {x : space (B := B) i} {a : Cell B p} (h : x.val ∈ openCell B p a) :
    cc (point a) = i := by
  obtain ⟨z,hz⟩ := h
  exact (disk_cc a (interiorInclusion _ z)).symm.trans ((congrArg cc hz).trans x.property)

lemma skel (n : ℕ) (x : space (B := B) i) :
    x ∈ skeletonLT (space (B := B) i) n ↔ x.val ∈ skeletonLT B n := by
  simp only [skeletonLT,mem_iUnion]
  constructor
  · rintro ⟨m,hm,d,z,hz⟩
    exact ⟨m,hm,d.val,z,congrArg Subtype.val hz⟩
  · rintro ⟨m,hm,d,z,hz⟩
    exact ⟨m,hm,⟨d,label i (x := x) ⟨z,hz⟩⟩,z,Subtype.ext hz⟩

lemma valid : ∃ C : CWStructure (space (B := B) i), C.toCellStructure = cells i := by
  apply P202.Topology.weakCWConstructor
  · intro n a
    exact IsEmbedding.of_comp (f := interiorMap (space (B := B) i) n a) (g := Subtype.val)
      ((characteristic _ n a).continuous.comp (continuous_subtype_val.subtype_mk _))
      continuous_subtype_val (CWStructure.interior_embedding n a.val)
  · rintro ⟨n,⟨a,ha⟩⟩ _ ⟨m,⟨b,hb⟩⟩ _ h
    apply disjoint_left.mpr
    rintro x ⟨z,hz⟩ ⟨w,hw⟩
    have e : (⟨n,a⟩ : Σ k, Cell B k) = ⟨m,b⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x.val
        ⟨z,congrArg Subtype.val hz⟩ ⟨w,congrArg Subtype.val hw⟩
    cases e
    exact h rfl
  · apply eq_univ_of_forall
    intro x
    have h := (show x.val ∈ ⋃ n, ⋃ a : Cell B n, openCell B n a by rw [CWStructure.cover]; trivial)
    simp only [mem_iUnion] at h ⊢
    obtain ⟨n,a,z,hz⟩ := h
    exact ⟨n,⟨a,label i (x := x) ⟨z,hz⟩⟩,z,Subtype.ext hz⟩
  · intro n a x _
    exact (skel i n _).mpr (CWStructure.boundary_lands n a.val (mem_univ x))
  · intro n a
    obtain ⟨F,hF⟩ := CWStructure.closure_finite n a.val
    let j : (Σ n, Cell (space (B := B) i) n) → Σ n, Cell B n := fun d => ⟨d.1,d.2.val⟩
    have hj : Function.Injective j := by
      rintro ⟨k,⟨b,_⟩⟩ ⟨l,⟨d,_⟩⟩ h
      change Sigma.mk k b = (⟨l,d⟩ : Σ n, Cell B n) at h
      cases h
      rfl
    refine ⟨F.preimage j hj.injOn, ?_⟩
    rintro x ⟨z,rfl⟩
    let y := characteristic (space (B := B) i) n a z
    obtain ⟨⟨m,d⟩,hd,hm⟩ := mem_iUnion₂.mp (hF (a := y.val) ⟨z,rfl⟩)
    refine mem_iUnion₂.mpr ⟨⟨m,⟨d,label i (x := y) hm⟩⟩, Finset.mem_preimage.mpr hd,?_⟩
    obtain ⟨w,hw⟩ := hm
    exact ⟨w,Subtype.ext hw⟩
  · intro A
    refine ⟨fun h n a => h.preimage (characteristic _ n a).continuous, fun h => ?_⟩
    suffices IsClosed ((Subtype.val : space (B := B) i → B) '' A) by
      have hh := this.preimage (continuous_subtype_val (p := fun x : B => cc x = i))
      exact (preimage_image_eq A (show Function.Injective (Subtype.val : space (B := B) i → B) from Subtype.val_injective)) ▸ this.preimage continuous_subtype_val
    apply (CWStructure.weak_topology _).mpr
    intro n a
    by_cases ha : cc (point a) = i
    · change IsClosed ((Subtype.val ∘ characteristic (space (B := B) i) n ⟨a,ha⟩) ⁻¹' (Subtype.val '' A))
      rw [preimage_comp, preimage_image_eq _ Subtype.val_injective]
      exact h _ _
    · convert isClosed_empty (X := ↥(Disk n)) using 1
      apply eq_empty_of_forall_notMem
      rintro z ⟨x,_,hx⟩
      exact ha ((disk_cc a z).symm.trans ((congrArg cc hx.symm).trans x.property))

/-- Expose the specified cell structure definitionally after applying the weak CW constructor. -/
@[instance_reducible] def rebuild {X : Type u} [TopologicalSpace X] (S : CellStructure X)
    (C : CWStructure X) (e : C.toCellStructure = S) : CWStructure X where
  toCellStructure := S
  hausdorff := C.hausdorff
  interior_embedding := by subst S; exact C.interior_embedding
  disjoint_interiors := by subst S; exact C.disjoint_interiors
  cover := by subst S; exact C.cover
  boundary_lands := by subst S; exact C.boundary_lands
  closure_finite := by subst S; exact C.closure_finite
  weak_topology := by subst S; exact C.weak_topology
  attachment_quotient := by subst S; exact C.attachment_quotient

local instance cw : CWStructure (space (B := B) i) :=
  rebuild (cells i) (valid i).choose (valid i).choose_spec
local instance conn : ConnectedSpace (space (B := B) i) :=
  Subtype.connectedSpace (part_connected i)

variable {i} {n : ℕ} {a : Cell B (p+1)}
lemma track_cc (f : unitInterval → B) (hf : Continuous f) (t : unitInterval) :
    cc (f t) = cc (f 0) :=
  ConnectedComponents.coe_eq_coe'.mpr
    ((isConnected_range hf).subset_connectedComponent ⟨0,rfl⟩ ⟨t,rfl⟩)

/-- Restrict each homotopy track separately. The spoke in the source disk reaches
both boundary points even when the attaching sphere is disconnected. -/
def normPart (ha : cc (point a) = i) (N : Normalization a n) :
    Normalization (B := space (B := B) i) (m := p) (show {d : Cell B (p+1) // cc (point d) = i} from ⟨a,ha⟩) n where
  D := N.D
  c j := (show {d : Cell B p // cc (point d) = i} from ⟨N.c j,(same (route N j)).trans ha⟩)
  G := ⟨fun q => ⟨N.G q, (track_cc (fun t => N.G (q.1,t))
    (N.G.continuous.comp (continuous_const.prodMk continuous_id)) q.2).trans
    ((congrArg cc (N.start q.1)).trans ((disk_cc a _).trans ha))⟩, N.G.continuous.subtype_mk _⟩
  start x := Subtype.ext (N.start x)
  stays q := (skel i _ _).mpr (N.stays q)
  rest x h := (skel i _ _).mpr (N.rest x h)
  piece j z := Subtype.ext (N.piece j z)
  endpoints e := ⟨(N.endpoints e).1, fun x t => Subtype.ext ((N.endpoints e).2 x t)⟩

attribute [local instance 2000] DirectSum.instModule ModuleCat.isModule
section Sums
variable {I : Type u} (A : I → ModuleCat.{max u v} ℤ)
abbrev total := ModuleCat.of ℤ (⨁ j, ↥(A j))
def inj (j : I) : A j ⟶ total A := ModuleCat.ofHom (DirectSum.lof ℤ I (fun j => ↥(A j)) j)
def desc {Z : ModuleCat.{max u v} ℤ} (f : ∀ j, A j ⟶ Z) : total A ⟶ Z :=
  ModuleCat.ofHom (DirectSum.toModule ℤ I _ (fun j => (f j).hom))
@[reassoc (attr := simp)]
lemma inj_desc {Z : ModuleCat.{max u v} ℤ} (f : ∀ j, A j ⟶ Z) (j : I) :
    inj A j ≫ desc A f = f j :=
  ModuleCat.hom_ext (LinearMap.ext (fun x => DirectSum.toModule_lof ℤ (M := fun j => ↥(A j)) (φ := fun j => (f j).hom) j x))
lemma total_ext {Z : ModuleCat.{max u v} ℤ} {f g : total A ⟶ Z}
    (h : ∀ j, inj A j ≫ f = inj A j ≫ g) : f = g := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro j
  exact congrArg ModuleCat.Hom.hom (h j)

abbrev Ch := ChainComplex (ModuleCat.{max u v} ℤ) ℕ
variable (W : I → Ch.{u,v})
abbrev row (n : ℕ) := fun j => (W j).X n
/-- Degreewise direct sum, with no finiteness condition on the index type. -/
def sumC : Ch.{u,v} :=
  ChainComplex.of (fun n => total (row W n))
    (fun n => desc (row W (n+1)) fun j => (W j).d _ n ≫ inj (row W n) j) (by
      intro n
      apply total_ext
      intro j
      simp)
def put (j : I) : W j ⟶ sumC W :=
  ChainComplex.ofHom (fun n => inj (row W n) j) (by
    intro n
    simp only [sumC,ChainComplex.of_d]
    exact inj_desc _ _ _)
def assemble {Z : Ch.{u,v}} (f : ∀ j, W j ⟶ Z) : sumC W ⟶ Z :=
  ChainComplex.ofHom (fun n => desc (row W n) (fun j => (f j).f n)) (by
    intro n
    simp only [sumC,ChainComplex.of_d]
    apply total_ext
    intro j
    simp [(f j).comm])
@[reassoc (attr := simp)]
lemma put_assemble {Z : Ch.{u,v}} (f : ∀ j, W j ⟶ Z) (j : I) :
    put W j ≫ assemble W f = f j :=
  HomologicalComplex.Hom.ext (funext fun n => inj_desc (row W n) (fun k => (f k).f n) j)

def proj (j : I) : sumC W ⟶ W j :=
  assemble W (fun k => if h : k = j then eqToHom (congrArg W h) else 0)

abbrev hs (n : ℕ) := fun j => (W j).homology n
def toH (n : ℕ) := desc (hs W n) (fun j => homologyMap (put W j) n)
instance isoH (n : ℕ) : IsIso (toH W n) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine sum_homology (put W) (proj W) (fun j => by simp [proj])
    (fun j k h => by simp [proj,h]) ?_ n
  intro m x
  let y : ⨁ j, ↥((W j).X m) := x
  refine ⟨y.support, ?_⟩
  have e (j : I) : (proj W j).f m x = y j := by
    suffices (proj W j).f m = ModuleCat.ofHom (DirectSum.component ℤ I (fun k => ↥((W k).X m)) j) by
      rw [this]
      rfl
    apply total_ext (row W m)
    intro k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (put W k ≫ proj W j).f m z =
      DirectSum.component ℤ I (fun k => ↥((W k).X m)) j (DirectSum.lof ℤ I _ k z)
    rw [DirectSum.component.of]
    by_cases h : k = j
    · subst k
      simp [proj]
    · simp [proj,h]
  simp only [e]
  exact DirectSum.sum_support_of y

def sumIso {D : I → ModuleCat.{max u v} ℤ} (e : ∀ j, A j ≅ D j) : total A ≅ total D where
  hom := desc A (fun j => (e j).hom ≫ inj D j)
  inv := desc D (fun j => (e j).inv ≫ inj A j)
  hom_inv_id := by apply total_ext; intro j; simp
  inv_hom_id := by apply total_ext; intro j; simp
end Sums

variable (r : Rules.{u,v}) (η : ChainsByDim)
abbrev Models := ∀ (X : TopCat.{u}) [CWStructure X] [ConnectedSpace X]
  (F : integral.{max u v,u} X), SignedModel r η X F
variable {r η} (S : Models r η) (L : integral.{max u v,u} B)
abbrev localL (j : ConnectedComponents B) : integral.{max u v,u} (space (B := B) j) := res (emptyPair B) L (part (B := B) j)
abbrev model (j : ConnectedComponents B) := S (space (B := B) j) (localL L j)
abbrev familyW (j : ConnectedComponents B) := (model S L j).W
abbrev singular (r : Rules.{u,v}) (j : ConnectedComponents B) :=
  chains r (emptyPair (space (B := B) j)) (localL L j)
abbrev entry (r : Rules.{u,v}) (j : ConnectedComponents B) :
    singular L r j ⟶ chains r (emptyPair B) L := enter r (emptyPair B) L (part (B := B) j)
/-- The component inclusions induce a bijection by the disjoint open cover theorem. -/
def entryH (r : Rules.{u,v}) (n : ℕ) :=
  desc (hs (singular L r) n) (fun j => homologyMap (entry L r j) n)
instance entryIso (r : Rules.{u,v}) (n : ℕ) : IsIso (entryH L r n) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine (LocalHomology.union r (emptyPair B) L (part (B := B)) (part_open (B := B)) ?_ ?_ n).1
  · intro j k e
    exact disjoint_left.mpr fun x hx hy => e (Eq.trans (Eq.symm hx) hy)
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨cc x,rfl⟩

/-- Compare homology via the direct sum of the chosen connected comparisons. -/
def compareH (n : ℕ) : (sumC (familyW S L)).homology n ≅
    (chains r (emptyPair B) L).homology n :=
  (asIso (toH (familyW S L) n)).symm ≪≫
    sumIso (hs (familyW S L) n) (D := hs (singular L r) n) (fun j => (model S L j).iso n) ≪≫
    asIso (entryH L r n)

@[reassoc]
lemma compare_put (j : ConnectedComponents B) (n : ℕ) :
    homologyMap (put (familyW S L) j) n ≫ (compareH S L n).hom =
      ((model S L j).iso n).hom ≫ homologyMap (entry L r j) n := by
  have e : inj (hs (familyW S L) n) j ≫ toH (familyW S L) n =
      homologyMap (put (familyW S L) j) n := inj_desc _ _ _
  rw [← e]
  simp [compareH,sumIso,entryH]

lemma hom_ext {Z : ModuleCat.{max u v} ℤ} {f g : (sumC (familyW S L)).homology n ⟶ Z}
    (h : ∀ j, homologyMap (put (familyW S L) j) n ≫ f =
      homologyMap (put (familyW S L) j) n ≫ g) : f = g := by
  apply (cancel_epi (toH (familyW S L) n)).mp
  apply total_ext
  intro j
  simp only [toH,inj_desc_assoc,h]

abbrev tagged (d : Cell B p) (h : cc (point d) = i) :
    Cell (space (B := B) i) p := (show {a : Cell B p // cc (point a) = i} from ⟨d,h⟩)
/-- Index the summands by the original cells, each in its unique component. -/
def cellIn (p : ℕ) (d : Cell B p) : L.obj ⟨point d⟩ ⟶ (sumC (familyW S L)).X p :=
  (model S L (cc (point d))).ι p (tagged d rfl) ≫ (put (familyW S L) (cc (point d))).f p

lemma cellIn_eq (d : Cell B p) (h : cc (point d) = i) :
    cellIn S L p d = (model S L i).ι p (tagged d h) ≫ (put (familyW S L) i).f p := by
  subst i
  rfl

lemma coproduct (p : ℕ) : IsIso (Sigma.desc (cellIn S L p)) := by
  let F := fun d : Cell B p => L.obj ⟨point d⟩
  let G := fun j : ConnectedComponents B => fun d : Cell (space (B := B) j) p =>
    (localL L j).obj ⟨point d⟩
  let t := fun j => Sigma.desc ((model S L j).ι p)
  have it (j) : IsIso (t j) := (model S L j).coproduct p
  let b (j : ConnectedComponents B) : (familyW S L j).X p ⟶ ∐ F :=
    inv (t j) ≫ Sigma.desc (f := G j) (fun d => Sigma.ι F d.val)
  have hb (j : ConnectedComponents B) (d : Cell (space (B := B) j) p) :
      (model S L j).ι p d ≫ b j = Sigma.ι F d.val := by
    have e : Sigma.ι (G j) d ≫ t j = (model S L j).ι p d := Sigma.ι_comp_desc _ _
    rw [← e]
    simp [b]
  refine ⟨desc (row (familyW S L) p) b, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro d
    rw [Sigma.ι_comp_desc_assoc,cellIn]
    change (_ ≫ inj (row (familyW S L) p) _) ≫ _ = _
    rw [Category.assoc,inj_desc,hb,Category.comp_id]
  · apply total_ext (row (familyW S L) p)
    intro j
    erw [inj_desc_assoc,Category.comp_id]
    apply (cancel_epi (t j)).mp
    apply Sigma.hom_ext
    intro d
    have e : Sigma.ι (G j) d ≫ t j = (model S L j).ι p d := Sigma.ι_comp_desc _ _
    erw [← Category.assoc,e,← Category.assoc,hb,Sigma.ι_comp_desc,← Category.assoc,e]
    exact cellIn_eq S L d.val d.property


section Maps
variable (b : C(B,Y)) (c : CellularMap B Y) (J : b.Homotopy c.map)
  {j : ConnectedComponents Y} (h : MapsTo b (part (B := B) i) (part (B := Y) j))

lemma target (i : ConnectedComponents B) :
    ∃ j, MapsTo b (part (B := B) i) (part (B := Y) j) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  exact ⟨cc (b x), fun y hy => ConnectedComponents.coe_eq_coe'.mpr
    (b.continuous.mapsTo_connectedComponent x (ConnectedComponents.coe_eq_coe'.mp hy))⟩

def mapPart (h : MapsTo b (part (B := B) i) (part (B := Y) j)) : C(space (B := B) i,space (B := Y) j) :=
  ⟨fun x => ⟨b x.val,h x.property⟩, (b.continuous.comp continuous_subtype_val).subtype_mk _⟩
include h J in
lemma target_c {x : B} (hx : cc x = i) : cc (c.map x) = j :=
  (same (J.evalAt x)).trans (h hx)

def cellPart (h : MapsTo b (part (B := B) i) (part (B := Y) j)) (J : b.Homotopy c.map) :
    CellularMap (space (B := B) i) (space (B := Y) j) where
  map := ⟨fun x => ⟨c.map x.val,target_c b c J h x.property⟩,
    (c.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
  skeletal m _ hx := (skel j _ _).mpr (c.skeletal m ((skel i _ _).mp hx))

def homPart (h : MapsTo b (part (B := B) i) (part (B := Y) j)) (J : b.Homotopy c.map) :
    (mapPart b h).Homotopy (cellPart b c h J).map where
  toFun q := ⟨J (q.1,q.2.val), (track_cc (J.evalAt q.2.val) (J.evalAt q.2.val).continuous q.1).trans (by
    rw [Path.source]; exact h q.2.property)⟩
  continuous_toFun := (J.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext (J.map_zero_left x.val)
  map_one_left x := Subtype.ext (J.map_one_left x.val)

def diskPart (h : MapsTo b (part (B := B) i) (part (B := Y) j)) (J : b.Homotopy c.map)
    {d : Cell B p} (hd : cc (point d) = i) (D : HLayerMap.Disks c.map p d) :
    HLayerMap.Disks (cellPart b c h J).map p (tagged d hd) where
  G := ⟨fun q => ⟨D.G q, (track_cc (fun t => D.G (q.1,t))
    (D.G.continuous.comp (continuous_const.prodMk continuous_id)) q.2).trans
    ((congrArg cc (D.start q.1)).trans (target_c b c J h ((disk_cc d _).trans hd)))⟩,
    D.G.continuous.subtype_mk _⟩
  stage q := (skel j _ _).mpr (D.stage q)
  start z := Subtype.ext (D.start z)
  fixed z hz t := Subtype.ext (D.fixed z hz t)
  n := D.n
  D := D.D
  c k := tagged (D.c k) ((same (HLayerMap.route D k)).trans (target_c b c J h hd))
  rest z hz := (skel j _ _).mpr (D.rest z hz)
  piece k z := Subtype.ext (D.piece k z)
  sign := D.sign
  unit := D.unit
  orientation := D.orientation
end Maps

lemma local_along {x y : space (B := B) i} (γ : Path x y) :
    along (localL L i) γ = along L (γ.map (continuous_subtype_val :
      Continuous (Subtype.val : space (B := B) i → B))) := rfl

lemma cellBoundary (N : Normalization a n) (w : Fin n → ℤ)
    (hw : Signs N (η _) (fun _ => η p) w) (m : L.obj ⟨point a⟩) :
    (sumC (familyW S L)).d (p+1) p (cellIn S L _ a m) =
      ∑ k, w k • cellIn S L p (N.c k) (along L (route N k) m) := by
  let j := cc (point a)
  let M := normPart (i := j) rfl N
  have hM : Signs M (η _) (fun _ => η p) w := hw
  have e := (model S L j).boundary M w hM (lift_normalization M) m
  rw [cellIn_eq S L a (i := j) rfl,ModuleCat.comp_apply,← ModuleCat.comp_apply,
    (put (familyW S L) j).comm,ModuleCat.comp_apply]
  erw [e,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul,cellIn_eq S L (N.c k) (i := j) (same (route N k)),ModuleCat.comp_apply]
  have he : (route M k).map (continuous_subtype_val :
      Continuous (Subtype.val : space (B := B) j → B)) = route N k := by
    unfold route
    rw [Path.map_trans]
    rfl
  erw [local_along L,he]
  rfl

def combined (B : TopCat.{u}) [CWStructure B] (L : integral.{max u v,u} B) :
    SignedModel r η B L where
  W := sumC (familyW S L)
  ι := cellIn S L
  coproduct := coproduct S L
  iso := compareH S L
  boundary N w hw _ m := cellBoundary S L N w hw m

section Naturality
variable (K : integral.{max u v,u} Y) (b : C(B,Y)) (c : CellularMap B Y)
    (J : b.Homotopy c.map) (α : L ⟶ pullback (TopCat.ofHom b) K)
    {j : ConnectedComponents Y} (h : MapsTo b (part (B := B) i) (part (B := Y) j))

def coeffPart (h : MapsTo b (part (B := B) i) (part (B := Y) j)) :
    localL L i ⟶ pullback (TopCat.ofHom (mapPart b h)) (localL K j) :=
  @cutCov ℤ _ (emptyPair B) L (emptyPair Y) K (part (B := B) i) (part (B := Y) j)
    (@baseMap B Y b) h α

include h in
lemma entry_nat (r : Rules.{u,v}) :
    @cov r ℤ _ (emptyPair (space (B := B) i)) (localL L i)
      (emptyPair (space (B := Y) j)) (localL K j)
      (@baseMap (space (B := B) i) (space (B := Y) j) (mapPart b h)) (coeffPart L K b α h) ≫ entry K r j =
    entry L r i ≫ @cov r ℤ _ (emptyPair B) L (emptyPair Y) K (@baseMap B Y b) α :=
  ((@tripleNaturality r ℤ _ (emptyPair B) (emptyPair Y) L K (part (B := B) i)
    (part (B := Y) j) (@baseMap B Y b) h).1 α).1

def NaturalModels : Prop :=
  ∀ (B Y : TopCat.{u}) [CWStructure B] [CWStructure Y] [ConnectedSpace B] [ConnectedSpace Y]
    (L : integral.{max u v,u} B) (K : integral.{max u v,u} Y)
    (b : C(B,Y)) (c : CellularMap B Y) (J : b.Homotopy c.map)
    (α : L ⟶ pullback (TopCat.ofHom b) K), SignedMap (S B L) (S Y K) b c J α

/-- Map one source component into the full target complex. No distinctness of
the receiving components is needed when assembling these maps. -/
lemma single_map (hs : NaturalModels S) (i : ConnectedComponents B) :
    ∃ g : familyW S L i ⟶ sumC (familyW S K),
      (∀ {p : ℕ} {d : Cell B p} (hd : cc (point d) = i)
        (D : HLayerMap.Disks c.map p d) (m : L.obj ⟨point d⟩),
        g.f p ((model S L i).ι p (tagged d hd) m) =
          ∑ k, D.sign k • cellIn S K p (D.c k)
            (along K (HLayerMap.route D k) (along K (J.evalAt (point d)) (α.app ⟨point d⟩ m)))) ∧
      ∀ p, homologyMap g p ≫ (compareH S K p).hom =
        ((model S L i).iso p).hom ≫ homologyMap (entry L r i) p ≫
          homologyMap (@cov r ℤ _ (emptyPair B) L (emptyPair Y) K (@baseMap B Y b) α) p := by
  obtain ⟨j,h⟩ := target b i
  obtain ⟨f,hf,hn⟩ := hs (space (B := B) i) (space (B := Y) j) (localL L i) (localL K j)
    (mapPart b h) (cellPart b c h J) (homPart b c h J) (coeffPart L K b α h)
  refine ⟨f ≫ put (familyW S K) j, ?_, ?_⟩
  · intro p d hd D m
    let E := diskPart b c h J hd D
    rw [comp_f,ModuleCat.comp_apply]
    erw [hf E m,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul,cellIn_eq S K (D.c k) (i := j)
      ((same (HLayerMap.route D k)).trans (target_c b c J h hd)),ModuleCat.comp_apply]
    have he : (HLayerMap.route E k).map (continuous_subtype_val :
        Continuous (Subtype.val : space (B := Y) j → Y)) = HLayerMap.route D k := by
      unfold HLayerMap.route
      rw [Path.map_trans]
      rfl
    erw [local_along K,he]
    rfl
  · intro p
    rw [homologyMap_comp,Category.assoc,compare_put,hn]
    unfold HFilteredNatural.pushH
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    erw [← homologyMap_comp,entry_nat L K b α h r,homologyMap_comp]

lemma combined_map (hs : NaturalModels S) :
    SignedMap (combined S B L) (combined S Y K) b c J α := by
  choose g hg hn using single_map S L K b c J α hs
  refine ⟨assemble (familyW S L) g, ?_, ?_⟩
  · intro p d D m
    let i := cc (point d)
    change (assemble (familyW S L) g).f p (cellIn S L p d m) = _
    rw [cellIn_eq S L d (i := i) rfl,ModuleCat.comp_apply,← ModuleCat.comp_apply,
      ← comp_f,put_assemble]
    exact hg i rfl D m
  · intro p
    change homologyMap (assemble (familyW S L) g) p =
      (compareH S L p).hom ≫ homologyMap (@cov r ℤ _ (emptyPair B) L (emptyPair Y) K (@baseMap B Y b) α) p ≫
        (compareH S K p).inv
    apply (cancel_mono (compareH S K p).hom).mp
    apply hom_ext S L
    intro i
    rw [← Category.assoc,← homologyMap_comp,put_assemble,hn]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,compare_put_assoc]
end Naturality

theorem allModels_conditional (hc : HSerreConnected.Spec.connectedModels.{u,v}) :
    Spec.allModels.{u,v} := by
  intro r η hη
  obtain ⟨S,hs⟩ := hc r η hη
  refine ⟨combined S, ?_⟩
  intro B Y _ _ L K b c J α
  exact combined_map S L K b c J α hs

end JointTopology.Homotopy.HSerreComponents

universe v8_closure_87585ebe8c0a0cc5_u0 v8_closure_87585ebe8c0a0cc5_u1
theorem _root_.«JointTopology».«Homotopy».«HSerreComponents».«allModels» : _root_.«JointTopology».«Homotopy».«HSerreComponents».«Spec».«allModels».{v8_closure_87585ebe8c0a0cc5_u0, v8_closure_87585ebe8c0a0cc5_u1} :=
  @_root_.«JointTopology».«Homotopy».«HSerreComponents».«allModels_conditional».{v8_closure_87585ebe8c0a0cc5_u0, v8_closure_87585ebe8c0a0cc5_u1} (@_root_.«JointTopology».«Homotopy».«HSerreConnected».«connectedModels».{v8_closure_87585ebe8c0a0cc5_u0, v8_closure_87585ebe8c0a0cc5_u1})
