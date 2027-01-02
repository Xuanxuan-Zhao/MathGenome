import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseDoubleExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseDoublePinch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleDegree

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
open CellPages FibreStableCone JointGeometry.Spectra.Specs JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Double
open CategoryTheory.Limits HomologicalComplex P202Specs.RelativeSingularChains
open TOP05.OrdinarySpec (sing)
variable {P Q : Pair.{u}} {Y Z : TopCat.{u}}

/-- Two maps agreeing on the old subspace give an absolute cycle by
subtracting the two images of any relative cycle. -/
def difference (a b : P.space ⟶ Y) (h : P.inclusion ≫ a = P.inclusion ≫ b) :
    ordinary ℤ ℤ P ⟶ sing.obj Y :=
  cokernel.desc (inclusion sing P) (sing.map a - sing.map b) (by
    unfold P202Specs.RelativeSingularChains.inclusion
    rw [Preadditive.comp_sub, ← sing.map_comp, ← sing.map_comp, h, sub_self])

lemma project_difference (a b : P.space ⟶ Y) (h : P.inclusion ≫ a = P.inclusion ≫ b) :
    projection sing P ≫ difference (P := P) a b h = sing.map a - sing.map b :=
  cokernel.π_desc _ _ _

lemma natural (a b : P.space ⟶ Y) (h : P.inclusion ≫ a = P.inclusion ≫ b)
    (c d : Q.space ⟶ Z) (k : Q.inclusion ≫ c = Q.inclusion ≫ d)
    (f : P ⟶ Q) (g : Y ⟶ Z) (ha : a ≫ g = f.map ≫ c) (hb : b ≫ g = f.map ≫ d) :
    relativeMap sing f ≫ difference (P := Q) c d k =
      difference (P := P) a b h ≫ sing.map g := by
  apply (cancel_epi (projection sing P)).mp
  rw [projection_map_assoc,project_difference,← Category.assoc,project_difference,
    Preadditive.comp_sub,Preadditive.sub_comp,← sing.map_comp,← sing.map_comp,
    ← sing.map_comp,← sing.map_comp,ha,hb]

def delta (a b : P.space ⟶ Y) (h : P.inclusion ≫ a = P.inclusion ≫ b) (i : ℤ) :
    relativeHomology ℤ ℤ P i ⟶ ThomFamily.H Y i :=
  homologyMap (difference (P := P) a b h) i

lemma delta_project (a b : P.space ⟶ Y) (h : P.inclusion ≫ a = P.inclusion ≫ b) (i : ℤ) :
    homologyMap (projection sing P) i ≫ delta (P := P) a b h i =
      homologyMap (sing.map a) i - homologyMap (sing.map b) i := by
  unfold delta
  rw [← homologyMap_comp, project_difference, homologyMap_sub]

end Double

namespace Double
open HomologicalComplex P202Specs.RelativeSingularChains
open TOP05.OrdinarySpec (sing)
open ThomFamilies.FibreModel ThomSuspensionGroups
variable {k n l m : ℕ} {P Q : Oriented.{u} k}

abbrev suspended (P : Oriented.{u} k) (n l m : ℕ) :=
  R (iter (iter (space P.proj) l) m) (((n+k+l : ℕ) : ℤ)+m)

def iso (T : CollapseOrientationSpec.Thom.{u} k) (P : Oriented.{u} k) (n l m : ℕ) :
    suspended P n l m ≅ ThomFamily.H P.base n :=
  CollapseOrientationSpec.shift (CollapseOrientation.steps (CollapseOrientation.goodIter (coneGood P.proj) l))
      (n+k+l : ℕ) m ≪≫
    eqToIso (congrArg (R (iter (space P.proj) l))
      (show ((n+k+l : ℕ) : ℤ) = (n : ℤ)+k+l by simp)) ≪≫
    CollapseOrientationSpec.shift (CollapseOrientation.steps (coneGood P.proj)) (n+k : ℤ) l ≪≫
    T.T P n

def send (s : Square P.proj Q.proj) (n l m : ℕ) :
    suspended P n l m ⟶ suspended Q n l m :=
  push (iterMap (iterMap s.map l) m) (((n+k+l : ℕ) : ℤ)+m)

lemma inverse_natural (T : CollapseOrientationSpec.Thom.{u} k)
    (s : Square P.proj Q.proj) (hs : ThomSuspensionSpec.positive P Q s) (n l m : ℕ) :
    ThomFamily.forward s.base n ≫ (iso T Q n l m).inv =
      (iso T P n l m).inv ≫ send (P := P) (Q := Q) s n l m := by
  apply (cancel_mono (iso T Q n l m).hom).mp
  have h : send (P := P) (Q := Q) s n l m ≫ (iso T Q n l m).hom =
      (iso T P n l m).hom ≫ ThomFamily.forward s.base n :=
    readThom_natural T (P := Q) (Q := P) s hs n l m
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,h,
    Iso.inv_hom_id_assoc]

/-- In a double, pull back the Thom family by folding. Inverting the
actual Thom map on the difference cycle makes both copies comparable. -/
def lifted {A : Pair.{u}} (T : CollapseOrientationSpec.Thom.{u} k) (P : Oriented.{u} k)
    (a b : A.space ⟶ P.base) (h : A.inclusion ≫ a = A.inclusion ≫ b)
    (n l m : ℕ) : relativeHomology ℤ ℤ A n ⟶ suspended P n l m :=
  delta (P := A) a b h n ≫ (iso T P n l m).inv

lemma lifted_natural {A B : Pair.{u}} (T : CollapseOrientationSpec.Thom.{u} k)
    (a b : A.space ⟶ P.base) (h : A.inclusion ≫ a = A.inclusion ≫ b)
    (c d : B.space ⟶ Q.base) (e : B.inclusion ≫ c = B.inclusion ≫ d)
    (f : A ⟶ B) (s : Square P.proj Q.proj) (hs : ThomSuspensionSpec.positive P Q s)
    (ha : a ≫ TopCat.ofHom s.base = f.map ≫ c) (hb : b ≫ TopCat.ofHom s.base = f.map ≫ d)
    (n l m : ℕ) :
    homologyMap (relativeMap sing f) (n:ℤ) ≫ lifted (A := B) T Q c d e n l m =
      lifted (A := A) T P a b h n l m ≫ send (P := P) (Q := Q) s n l m := by
  have hn : homologyMap (relativeMap sing f) (n:ℤ) ≫ delta (P := B) c d e n =
      delta (P := A) a b h n ≫ ThomFamily.forward s.base n := by
    unfold delta ThomFamily.forward
    rw [← homologyMap_comp,← homologyMap_comp,natural a b h c d e f _ ha hb]
  unfold lifted
  rw [← Category.assoc,hn,Category.assoc,inverse_natural T s hs,Category.assoc]


lemma lifted_project {A : Pair.{u}} (T : CollapseOrientationSpec.Thom.{u} k)
    (a b : A.space ⟶ Q.base) (h : A.inclusion ≫ a = A.inclusion ≫ b)
    (f : P.base ⟶ A.space)
    (s t : Square P.proj Q.proj) (hs : ThomSuspensionSpec.positive P Q s)
    (ht : ThomSuspensionSpec.positive P Q t)
    (ha : f ≫ a = TopCat.ofHom s.base) (hb : f ≫ b = TopCat.ofHom t.base)
    (n l m : ℕ) :
    readThom T P n l m ≫ homologyMap (sing.map f ≫ projection sing A) (n:ℤ) ≫
      lifted (A := A) T Q a b h n l m =
    send (P := P) (Q := Q) s n l m - send (P := P) (Q := Q) t n l m := by
  apply (cancel_mono (iso T Q n l m).hom).mp
  unfold lifted
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Preadditive.sub_comp]
  rw [homologyMap_comp,Category.assoc,delta_project,Preadditive.comp_sub,
    ← homologyMap_comp,← homologyMap_comp,← sing.map_comp,← sing.map_comp,ha,hb,
    Preadditive.comp_sub]
  exact congrArg₂ (· - ·) (readThom_natural T (P := Q) (Q := P) s hs n l m).symm
    (readThom_natural T (P := Q) (Q := P) t ht n l m).symm

end Double

namespace Double
open ProductSpec P202Specs.RelativeSingularChains P202Specs.CellularChains
open scoped Classical
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a)
  [ConnectedSpace X] (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
  (hp : Spherical p k) (op : Orientation p k)
  (C : Data (bundle n z h p k hp op) n)

/-- Calculate a scalar on the transported collapse by testing the two
copies of each characteristic disk. The seam can be empty in degree zero. -/
lemma read_disks (m : ℕ) (v : Maps (stage (sphere (n+k+l)) m)
    (reducedStage (liftSource p l n) m)) (c : PDSpec.cycles (X := sk X n) ∅ n)
    (hc : (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
          supportedClass G z h hp op C m v)
    (f : C(sk X n,(ProductSpec.layer X n).space)) (hf : Lifted G.model.d₁ G.model.d₂ f)
    (s : Square (pull p (CollapseComparison.inclusion X n)) (pull p G.model.d₂))
    (hs : ThomFamilies.Change.Along G.model.K s)
    (ω : ∀ j, DiskOrientation.{u} j) {j d : ℕ} (e : j+d=n) (u : CellAt X j) (t : CellAt X d)
    (Q : Oriented.{u} k)
    (a b : (ProductSpec.layer X n).space ⟶ Q.base)
    (hab : (ProductSpec.layer X n).inclusion ≫ a = (ProductSpec.layer X n).inclusion ≫ b) :
    let P := ThomFamilies.reindex (bundle n z h p k hp op) (finiteSkeleton X n) G.model.d₂
    let r := n+k+l
    let y := (push ((onSkeleton G m).comp (underlying v)) ((r : ℤ)+m)).hom
      ((canonical C).src.generator r m)
    let w := (push (iterMap (iterMap s.map l) m) ((r : ℤ)+m)).hom y
    ∀ (i₁ i₂ : Square P.proj Q.proj),
    ThomSuspensionSpec.positive P Q i₁ → ThomSuspensionSpec.positive P Q i₂ →
    TopCat.ofHom f ≫ a = TopCat.ofHom i₁.base → TopCat.ofHom f ≫ b = TopCat.ofHom i₂.base →
    ∀ D : suspended Q n l m →+ ℤ,
    (∀ B : Rect X n, ∀ g, Chart B g →
      D ((lifted (A := ProductSpec.layer X n) C.thom Q a b hab n l m).hom
        ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map g (ω n 1))) =
        Finsupp.single B (1 : ℤ) (rect e u t)) →
    D ((send (P := P) (Q := Q) i₁ n l m).hom w) -
      D ((send (P := P) (Q := Q) i₂ n l m).hom w) =
      productDegrees ω e G.model.d₁ G.model.d₂ c u t := by
  intro P r y w i₁ i₂ h₁ h₂ ha hb D hD
  let L := lifted (A := ProductSpec.layer X n) C.thom Q a b hab n l m
  let x := (rectangleImage f).hom ((readThom C.thom P n l m).hom w)
  have eq : L.hom x = (send (P := P) (Q := Q) i₁ n l m).hom w -
      (send (P := P) (Q := Q) i₂ n l m).hom w :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (lifted_project (P := P) (Q := Q) (A := ProductSpec.layer X n) C.thom a b hab
        (TopCat.ofHom f) i₁ i₂ h₁ h₂ ha hb n l m)) w
  rw [← map_sub,← eq]
  exact (detectDisk ω (rect e u t) (D.comp L.hom.toAddMonoidHom) hD x).trans
    (transportedDegree G z h hp op C m v c hc f hf s hs ω e u t)

end Double

namespace Double
open P202Specs.RelativeSingularChains Topology Set
variable (A : Pair.{u})

lemma on_seam (i j : Bool) :
    A.inclusion ≫ TopCat.ofHom (side A i) = A.inclusion ≫ TopCat.ofHom (side A j) := by
  ext x
  exact Quotient.sound (s := seam A) (a := (i,x.val)) (b := (j,x.val)) ⟨rfl,.inr x.property⟩

lemma side_eq (i j : Bool) (x y : A.space) :
    side A i x = side A j y ↔ x = y ∧ (i = j ∨ x ∈ A.subspace) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

lemma exists_side (x : base A) : ∃ i y, side A i y = x := by
  obtain ⟨⟨i,y⟩,rfl⟩ := Quotient.exists_rep x
  exact ⟨i,y,rfl⟩

lemma t2 [T2Space A.space] (hc : IsClosed A.subspace) : T2Space (base A) := by
  let W (i : Bool) := {z : base A | ∃ y, y ∉ A.subspace ∧ side A i y = z}
  have hw (i : Bool) : IsOpen (W i) := by
    apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
    have e : (Quotient.mk (seam A)) ⁻¹' W i =
        Prod.fst ⁻¹' {i} ∩ Prod.snd ⁻¹' A.subspaceᶜ := by
      ext ⟨j,x⟩
      change (∃ y, y ∉ A.subspace ∧ side A i y = side A j x) ↔ j = i ∧ x ∉ A.subspace
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨rfl,h⟩ := (side_eq A i j y x).mp he
        exact ⟨(h.resolve_right hy).symm,hy⟩
      · rintro ⟨rfl,hx⟩
        exact ⟨x,hx,rfl⟩
    change IsOpen (Quotient.mk (seam A) ⁻¹' W i)
    rw [e]
    exact ((isOpen_discrete _).preimage continuous_fst).inter
      (hc.isOpen_compl.preimage continuous_snd)
  constructor
  intro x y ne
  obtain ⟨i,x,rfl⟩ := exists_side A x
  obtain ⟨j,y,rfl⟩ := exists_side A y
  by_cases e : x = y
  · subst y
    have hx : x ∉ A.subspace := fun h => ne ((side_eq A i j x x).mpr ⟨rfl,.inr h⟩)
    refine ⟨W i,W j,hw i,hw j,⟨x,hx,rfl⟩,⟨x,hx,rfl⟩,disjoint_left.mpr ?_⟩
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    have h := ((side_eq A j i b a).mp he).2.resolve_right hb
    exact ne (by rw [h])
  obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation e
  exact ⟨_,_,hU.preimage (fold A).continuous,hV.preimage (fold A).continuous,hx,hy,
    hd.preimage (fold A)⟩

variable {A} {B : Pair.{u}}
def map (f : A ⟶ B) : C(base A,base B) := by
  let F : Bool × A.space → Bool × B.space := fun x => (x.1,f.map x.2)
  have hc : Continuous F := continuous_fst.prodMk (f.map.hom.continuous.comp continuous_snd)
  refine ⟨Quotient.lift (fun x => Quotient.mk (seam B) (F x)) ?_,
    continuous_quot_lift _ (continuous_quotient_mk'.comp hc)⟩
  intro x y h
  exact Quotient.sound (s := seam B) (a := F x) (b := F y)
    ⟨congrArg f.map h.1,h.2.imp_right (fun hx => f.mapsTo hx)⟩

lemma side_map (f : A ⟶ B) (i : Bool) :
    TopCat.ofHom (side A i) ≫ TopCat.ofHom (map f) = f.map ≫ TopCat.ofHom (side B i) := rfl

lemma fold_map (f : A ⟶ B) :
    TopCat.ofHom (map f) ≫ TopCat.ofHom (fold B) = TopCat.ofHom (fold A) ≫ f.map := by
  ext x
  obtain ⟨i,y,rfl⟩ := exists_side A x
  rfl

end Double

namespace Double
open P202Specs.RelativeSingularChains Topology Set
open scoped Classical
variable (A : Pair.{u}) [CWStructure A.space] (n : ℕ)

abbrev Label (j : ℕ) := {z : Cell A.space j × Bool // j < n → z.2 = false}

@[instance_reducible] def cells : CellStructure (base A) where
  Cell := Label A n
  characteristic j c := (side A c.val.2).comp (characteristic A.space j c.val.1)

section
variable {A n}
lemma old_iff (h : A.subspace = skeletonLT A.space n) {j : ℕ} (c : Cell A.space j)
    {x : A.space} (hx : x ∈ openCell A.space j c) : x ∈ A.subspace ↔ j < n := by
  rw [h]
  constructor
  · intro hy
    obtain ⟨i,hi,v⟩ := mem_iUnion₂.mp hy
    obtain ⟨b,hb⟩ := mem_iUnion.mp v
    have e := Product.unique (X := A.space) (a := ⟨j,c⟩) (b := ⟨i,b⟩) hx hb
    exact (show j = i from congrArg Sigma.fst e).symm ▸ hi
  · exact fun hj => mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨c,hx⟩⟩

lemma covers_cell (h : A.subspace = skeletonLT A.space n) {j : ℕ} (c : Cell A.space j)
    {x : A.space} (hx : x ∈ openCell A.space j c) (i : Bool) :
    letI := cells A n
    ∃ d : Cell (base A) j, side A i x ∈ openCell (base A) j d := by
  let := cells A n
  by_cases hj : j < n
  · have he := (side_eq A i false x x).mpr ⟨rfl,.inr ((old_iff h c hx).mpr hj)⟩
    rw [he]
    obtain ⟨v,rfl⟩ := hx
    exact ⟨⟨(c,false),fun _ => rfl⟩,v,rfl⟩
  · obtain ⟨v,rfl⟩ := hx
    exact ⟨⟨(c,i),fun e => (hj e).elim⟩,v,rfl⟩

lemma unique_cell (h : A.subspace = skeletonLT A.space n) :
    letI := cells A n
    (univ : Set (Σ j, Cell (base A) j)).PairwiseDisjoint
      (fun c => openCell (base A) c.1 c.2) := by
  let := cells A n
  rintro ⟨j,⟨⟨c,i⟩,hi⟩⟩ _ ⟨k,⟨⟨d,b⟩,hb⟩⟩ _ ne
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  obtain ⟨ee,he⟩ := (side_eq A b i (interiorMap A.space k d y)
    (interiorMap A.space j c x)).mp e
  have eq := Product.unique (X := A.space) (a := ⟨k,d⟩) (b := ⟨j,c⟩)
    (z := interiorMap A.space k d y) ⟨y,rfl⟩ ⟨x,ee.symm⟩
  cases eq
  have bi : b = i := he.elim id fun ho => by
    have hj := (old_iff h c (x := interiorMap A.space j c y) ⟨y,rfl⟩).mp ho
    exact (hb hj).trans (hi hj).symm
  subst b
  exact ne rfl

lemma finite [Finite (Σ j, Cell A.space j)] (h : A.subspace = skeletonLT A.space n) :
    FiniteCW (base A) := by
  let := cells A n
  let : T2Space (base A) := t2 A (h.symm ▸ (ThomFamilies.Replacement.finiteStage A.space n).1.isClosed)
  let : Finite (Σ j, Cell (base A) j) := Finite.of_injective
    (fun z => ((⟨z.1,z.2.val.1⟩ : Σ j, Cell A.space j),z.2.val.2)) (by
      rintro ⟨j,⟨⟨c,i⟩,hi⟩⟩ ⟨k,⟨⟨d,b⟩,hb⟩⟩ he
      cases he
      rfl)
  let := Fintype.ofFinite (Σ j, Cell (base A) j)
  have cov (x : base A) : ∃ a : Σ j, Cell (base A) j, x ∈ openCell (base A) a.1 a.2 := by
    obtain ⟨i,y,rfl⟩ := exists_side A x
    obtain ⟨c,hc⟩ := Product.locate y
    obtain ⟨d,hd⟩ := covers_cell h c.2 hc i
    exact ⟨⟨_,d⟩,hd⟩
  suffices ∃ cw : CWStructure (base A), cw.toCellStructure = cells A n by
    obtain ⟨cw,e⟩ := this
    refine ⟨cw,?_⟩
    rw [e]
    infer_instance
  have emb (j : ℕ) (c : Cell (base A) j) : IsEmbedding (interiorMap (base A) j c) :=
    (IsEmbedding.of_leftInverse (show Function.LeftInverse (fold A) (side A c.val.2) from
      fun _ => rfl) (fold A).continuous (side A _).continuous).comp
        (CWStructure.interior_embedding j c.val.1)
  have cover : ⋃ j, ⋃ c : Cell (base A) j, openCell (base A) j c = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨c,hc⟩ := cov x
    exact mem_iUnion₂.mpr ⟨_,_,hc⟩
  have lands (j : ℕ) (c : Cell (base A) j) :
      MapsTo (boundaryMap (base A) j c) univ (skeletonLT (base A) j) := by
    intro x hx
    obtain ⟨k,hk,u⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands j c.val.1 hx)
    obtain ⟨d,hd⟩ := mem_iUnion.mp u
    exact mem_iUnion₂.mpr ⟨k,hk,mem_iUnion.mpr (covers_cell h d hd c.val.2)⟩
  refine ⟨P202.Topology.cwStructureOfWeak emb (unique_cell h) cover lands ?_ ?_,rfl⟩
  · intro j c
    refine ⟨Finset.univ,fun x _ => ?_⟩
    obtain ⟨a,ha⟩ := cov x
    exact mem_iUnion₂.mpr ⟨a,Finset.mem_univ _,ha⟩
  · intro B
    refine ⟨fun h j c => h.preimage (characteristic _ j c).continuous,?_⟩
    intro hc
    let piece (a : Σ j, Cell (base A) j) :=
      characteristic (base A) a.1 a.2 '' (characteristic (base A) a.1 a.2 ⁻¹' B)
    have eq : B = ⋃ a, piece a := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,x,rfl⟩ := cov z
        exact mem_iUnion.mpr ⟨a,interiorInclusion _ x,hz,rfl⟩
      · intro hz
        obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp hz
        exact hx
    rw [eq]
    apply isClosed_iUnion_of_finite
    intro a
    let : CompactSpace (Disk a.1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact ((hc a.1 a.2).isCompact.image (characteristic _ _ _).continuous).isClosed
end

open P202Specs.CellularChains
lemma skeletal (X : Type u) [TopologicalSpace X] [CWStructure X]
    [Finite (Σ j, Cell X j)] (n : ℕ) : FiniteCW (base (skeletalPair X n)) := by
  let : CWStructure (skeletalPair X n).space :=
    P202.Topology.skeletalCWStructure (X := X) (n+1)
  let : Finite (Σ j, Cell (skeletalPair X n).space j) := by
    change Finite (Σ j, {c : Cell X j // j < n+1})
    exact Finite.of_injective (fun c => (⟨c.1,c.2.val⟩ : Σ j, Cell X j))
      (by rintro ⟨j,⟨x,h⟩⟩ ⟨i,⟨y,g⟩⟩ he; cases he; rfl)
  apply finite (n := n)
  have e := P202.Topology.skeletal_skeletonLT (X := X) (n+1) n
  rw [min_eq_left (Nat.le_succ n)] at e
  exact e.symm

lemma rectangles (X : TopCat.{u}) [CWStructure X] [Finite (Σ j, Cell X j)] (n : ℕ) :
    FiniteCW (base (ProductSpec.layer X n)) := by
  let := Product.structureOnProduct X
  let : Finite (Σ j, Cell (X × X) j) := Finite.of_injective Product.unpack Product.unpack_injective
  exact skeletal (X × X) n

end Double

namespace Double
open ThomFamilies
variable {X U Y Z : TopCat.{u}} {p : C(U,X)} {k : ℕ}

def change (p : C(U,X)) {f : C(Y,X)} {g : C(Z,X)} (b : C(Y,Z)) (e : g.comp b = f) :
    Square (pull p f) (pull p g) where
  total := ⟨fun z => ⟨(b z.val.1,z.val.2),(DFunLike.congr_fun e z.val.1).trans z.property⟩,
    ((b.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
  base := b
  comm _ := rfl

lemma positive_change (P : Oriented.{u} k) (hY : FiniteCW Y) (hZ : FiniteCW Z)
    {f : C(Y,P.base)} {g : C(Z,P.base)} (b : C(Y,Z)) (e : g.comp b = f) :
    ThomSuspensionSpec.positive (reindex P hY f) (reindex P hZ g) (change P.proj b e) := by
  subst f
  intro x
  change push (OnFibre (change P.proj b (rfl : g.comp b = g.comp b)) x).map k ≫
    push (OnFibre (ThomFamily.comparison P.proj g) (b x)).map k ≫
      (P.orientation.localIso (g (b x))).hom =
    push (OnFibre (ThomFamily.comparison P.proj (g.comp b)) x).map k ≫ _
  rw [← Category.assoc,← Change.compose]
  rfl

open ProductSpec
variable [CWStructure X] [Finite (Σ j, Cell X j)] {n : ℕ}
def first (X : TopCat.{u}) [CWStructure X] (n : ℕ) :
    C(base (ProductSpec.layer X n),X) :=
  ⟨fun x => (fold _ x).val.1, (fold _).continuous.subtype_val.fst⟩

def enter (f : C(sk X n,(ProductSpec.layer X n).space)) (i : Bool) :=
  (side (ProductSpec.layer X n) i).comp f

omit [Finite (Σ j, Cell X j)] in
lemma enter_eq {d₁ d₂ : C(sk X n,X)} {f : C(sk X n,(ProductSpec.layer X n).space)}
    (hf : Lifted d₁ d₂ f) (i : Bool) : (first X n).comp (enter f i) = d₂ :=
  ContinuousMap.ext fun x => congrArg Prod.fst (hf x)

end Double

namespace Double
open ProductSpec P202Specs.RelativeSingularChains P202Specs.CellularChains ThomFamilies
open scoped Classical
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a)
  [ConnectedSpace X] (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
  (hp : Spherical p k) (op : Orientation p k)
  (C : Data (bundle n z h p k hp op) n)

/-- The same comparison with the doubled product skeleton and both
oriented pullback squares instantiated. -/
lemma product_test (m : ℕ) (v : Maps (stage (sphere (n+k+l)) m)
    (reducedStage (liftSource p l n) m)) (c : PDSpec.cycles (X := sk X n) ∅ n)
    (hc : (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
          supportedClass G z h hp op C m v)
    (f : C(sk X n,(ProductSpec.layer X n).space)) (hf : Lifted G.model.d₁ G.model.d₂ f)
    (s : Square (pull p (CollapseComparison.inclusion X n)) (pull p G.model.d₂))
    (hs : Change.Along G.model.K s)
    (ω : ∀ j, DiskOrientation.{u} j) {j d : ℕ} (e : j+d=n) (u : CellAt X j) (t : CellAt X d) :
    let B := bundle n z h p k hp op
    let A := ProductSpec.layer X n
    let P := reindex B (finiteSkeleton X n) G.model.d₂
    let Q := reindex B (rectangles X n) (first X n)
    let r := n+k+l
    let y := (push ((onSkeleton G m).comp (underlying v)) ((r : ℤ)+m)).hom
      ((canonical C).src.generator r m)
    let w := (push (iterMap (iterMap s.map l) m) ((r : ℤ)+m)).hom y
    let j := fun i => change p (enter f i) (enter_eq hf i)
    let L := lifted (A := A) C.thom Q (TopCat.ofHom (side A true))
      (TopCat.ofHom (side A false)) (on_seam A true false) n l m
    ∀ D : suspended Q n l m →+ ℤ,
    (∀ b : Rect X n, ∀ g, Chart b g →
      D (L.hom ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map g (ω n 1))) =
        Finsupp.single b (1 : ℤ) (rect e u t)) →
    D ((send (P := P) (Q := Q) (j true) n l m).hom w) -
      D ((send (P := P) (Q := Q) (j false) n l m).hom w) =
      productDegrees ω e G.model.d₁ G.model.d₂ c u t := by
  intro B A P Q r y w j L D hD
  exact read_disks G z h hp op C m v c hc f hf s hs ω e u t Q _ _ (on_seam A true false)
    (j true) (j false)
    (positive_change B (finiteSkeleton X n) (rectangles X n) _ (enter_eq hf true))
    (positive_change B (finiteSkeleton X n) (rectangles X n) _ (enter_eq hf false))
    rfl rfl D hD

end Double

namespace RectangleSpec
variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ} {m : ℕ}
  {A : RectangleModel G r i} {u : CellAt X r.toNat} {t : CellAt X ((n:ℤ)-r).toNat}

/-- Erasing the compact label leaves a unique map. No compactness of the
total spaces and no surjectivity of the collapse off the section is needed. -/
lemma erase_unique [Finite (Σ j, Cell X j)] {f f' : Maps (LSource p l n i m) (M G i m u t)}
    (hf : incoming A u t f) (hf' : incoming A u t f')
    (π : Maps (M G i m u t) (S n k l i m))
    (hπ : ∀ Z y, π.map (tag (G := G) (r := r) (i := i) (m := m) u t Z y) = y) :
    (comp π f).map = (comp (projection G i m u t) f').map := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (G.model.lift.reduction.e ((-i).toNat+m)).surjective x
  obtain ⟨z,rfl⟩ := Quot.exists_rep x
  cases z with
  | inr z =>
    cases z
    change (comp π f).map (G.model.lift.reduction.e _ (Raw p l n i m).reduced.point) =
      (comp (projection G i m u t) f').map (G.model.lift.reduction.e _ (Raw p l n i m).reduced.point)
    rw [G.model.lift.reduction.based,(comp π f).based,(comp (projection G i m u t) f').based]
  | inl z =>
    change π.map (f.map (liftAt G i m z)) = (projection G i m u t).map (f'.map (liftAt G i m z))
    rcases coverSheet (G := G) (i := i) (m := m) u t z with ho|⟨w,rfl⟩
    · exact ((congrArg π.map ((hf z).1 ho)).trans (π.based _)).trans
        ((congrArg (projection G i m u t).map ((hf' z).1 ho)).trans
          ((projection G i m u t).based _)).symm
    · obtain ⟨h,e⟩ := (hf w.val.2).2 w.val.1 w.property
      obtain ⟨h',e'⟩ := (hf' w.val.2).2 w.val.1 w.property
      exact ((congrArg π.map e).trans (hπ _ _)).trans
        ((congrArg (projection G i m u t).map e').trans (projection_tag _ _)).symm

/-- Specialization of the independent degree statement to the canonical
projection and the representative equality used by Entries.formula. -/
lemma forEntries (hd : degree.{u}) [ConnectedSpace X]
    (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k) (oq : Orientation q l)
    (C : Data (bundle n z h p k hp op) n) (hc : compatible C)
    (w : PDSpec.cycles (X := X) ∅ n) (hw : PDSpec.cls w = z ∨ PDSpec.cls w = -z)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w)) (ha : Normalized C l a (PDSpec.cls w))
    (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n)
    (A : RectangleModel G r i) (ω : ∀ j, DiskOrientation.{u} j) :
    letI : Finite (Σ j, Cell X j) := h.1
    let e : r.toNat + ((n:ℤ)-r).toNat = n := by omega
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ α : ℤˣ,
    ∀ (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)
      (f : Maps (LSource p l n i m) (M G i m u t)), incoming A u t f →
    ∀ (x : G.S.C.E r i) (E : Evaluation G r i x) (hm : E.m = m)
      (c : PDSpec.cycles (X := sk X n) ∅ n),
      (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
        supportedClass G z h hp op C ((-i).toNat+E.m) E.collapseMap →
      let b := n+k+l+(-i).toNat
      let g : Maps (S n k l i m) (S n k l i m) :=
        renameMap (liftSphere (n+k+l) (-i).toNat m) rfl
          (comp (projection G i m u t) (comp f (hm ▸ E.collapseMap)))
      ∀ y : ThomFamily.R (pointed (S n k l i m)) ((b:ℤ)+m),
        (push (underlying g) ((b:ℤ)+m)).hom y =
          (α:ℤ) • productDegrees ω e G.model.d₁ G.model.d₂ c u t • y := by
  let : Finite (Σ j, Cell X j) := h.1
  obtain ⟨N,hN⟩ := hd n z h p q k l hp hq op oq C hc a w hw pd ha G r i hr hs A ω
  refine ⟨N,?_⟩
  intro m hm
  obtain ⟨α,hα⟩ := hN m hm
  refine ⟨α,?_⟩
  intro u t f hf x E he c hC
  subst m
  exact hα u t f hf (projection G i E.m u t) (fun Z y => projection_tag Z y)
    E.collapseMap E.supported c
    (supported_of_class G z h hp op C _ E.collapseMap E.supported c hC)

end RectangleSpec

namespace Double
open P202Specs.RelativeSingularChains P202Specs.CellularChains ThomFamilies
variable {X : TopCat.{u}} {k : ℕ} {A B : Pair.{u}}

def overPair (P : Oriented.{u} k) (hA : FiniteCW (base A)) (f : C(A.space,P.base)) :=
  reindex P hA (f.comp (fold A))

def pairLift (T : CollapseOrientationSpec.Thom.{u} k) (P : Oriented.{u} k) (hA : FiniteCW (base A)) (f : C(A.space,P.base))
    (n l m : ℕ) :=
  lifted (A := A) T (overPair P hA f) (TopCat.ofHom (side A true))
    (TopCat.ofHom (side A false)) (on_seam A true false) n l m

lemma map_eq (P : Oriented.{u} k) (f : C(B.space,P.base)) (g : A ⟶ B) :
    (f.comp (fold B)).comp (map g) = (f.comp g.map.hom).comp (fold A) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨i,z,rfl⟩ := exists_side A x
  rfl

lemma pairLift_map (T : CollapseOrientationSpec.Thom.{u} k) (P : Oriented.{u} k)
    (hA : FiniteCW (base A)) (hB : FiniteCW (base B)) (f : C(B.space,P.base)) (g : A ⟶ B)
    (n l m : ℕ) :
    HomologicalComplex.homologyMap (relativeMap TOP05.OrdinarySpec.sing g) (n:ℤ) ≫
      pairLift T P hB f n l m =
      pairLift T P hA (f.comp g.map.hom) n l m ≫
        send (P := overPair P hA (f.comp g.map.hom)) (Q := overPair P hB f)
          (change P.proj (map g) (map_eq P f g)) n l m :=
  lifted_natural (P := overPair P hA (f.comp g.map.hom)) (Q := overPair P hB f)
    T _ _ (on_seam A true false) _ _ (on_seam B true false) g _
    (positive_change P hA hB (map g) (map_eq P f g)) (side_map g true) (side_map g false) n l m

end Double

namespace Double
open P202Specs.RelativeSingularChains P202Specs.CellularChains ThomFamilies
open scoped unitInterval
variable {k : ℕ} {A : Pair.{u}}

private lemma reassociate {A B C D : ModuleCat.{u} ℤ}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : B ⟶ D) (e : B ⟶ B)
    (h : e ≫ d = b ≫ c) (he : e = 𝟙 _) : (a ≫ b) ≫ c = a ≫ d := by
  rw [Category.assoc,← h,he,Category.id_comp]

private lemma forward_id {Y : TopCat.{u}} (a : C(Y,Y)) (ha : a = .id _) (n : ℕ) :
    ThomFamily.forward a n = 𝟙 _ := by
  subst a
  unfold ThomFamily.forward
  rw [show TopCat.ofHom (.id Y) = 𝟙 Y from rfl,
      CategoryTheory.Functor.map_id,HomologicalComplex.homologyMap_id]

/-- Trivializing over either copy by the same homotopy preserves the
lift of every relative cycle, with no ambiguity of sign. -/
lemma pairLift_along (T : CollapseOrientationSpec.Thom.{u} k) (P : Oriented.{u} k)
    (hA : FiniteCW (base A)) {f g : C(A.space,P.base)} (K : f.Homotopy g)
    (s : Square (pull P.proj (f.comp (fold A))) (pull P.proj (g.comp (fold A))))
    (hs : Change.Along (K.compContinuousMap (fold A)) s) (n l m : ℕ) :
    pairLift T P hA f n l m ≫ send (P := overPair P hA f) (Q := overPair P hA g) s n l m =
      pairLift T P hA g n l m := by
  obtain ⟨hb,L,h₀,hL,h₁⟩ := hs
  have pos : ThomSuspensionSpec.positive (overPair P hA f) (overPair P hA g) s :=
    Change.positiveTransport _ P.orientation (K.compContinuousMap (fold A)) s L hb h₀ hL h₁
  exact reassociate (delta (P := A) _ _ (on_seam A true false) n)
    (iso T (overPair P hA f) n l m).inv
    (send (P := overPair P hA f) (Q := overPair P hA g) s n l m)
    (iso T (overPair P hA g) n l m).inv (ThomFamily.forward s.base n)
    (inverse_natural (P := overPair P hA f) (Q := overPair P hA g) T s pos n l m)
    (forward_id s.base hb n)

lemma constant_model (T : CollapseOrientationSpec.Thom.{u} k) (P : Oriented.{u} k)
    (hA : FiniteCW (base A)) (f : C(A.space,P.base)) (x : P.base)
    (K : f.Homotopy (.const _ x)) :
    let g := ContinuousMap.const A.space x
    ∃ s : Square (pull P.proj (f.comp (fold A))) (pull P.proj (g.comp (fold A))),
      Change.Along (K.compContinuousMap (fold A)) s ∧
      ∀ n l m : ℕ, pairLift T P hA f n l m ≫
        send (P := overPair P hA f) (Q := overPair P hA g) s n l m =
        pairLift T P hA g n l m := by
  obtain ⟨s,L,hb,h₀,hL,h₁,_⟩ := ThomFamilies.transport P.proj P.spherical.1
    (K.compContinuousMap (fold A))
  have hs : Change.Along (K.compContinuousMap (fold A)) s := ⟨hb,L,h₀,hL,h₁⟩
  exact ⟨s,hs,pairLift_along T P hA K s hs⟩

end Double

namespace Double
open ProductSpec P202Specs.RelativeSingularChains P202Specs.CellularChains ThomFamilies
open RectangleSpec
variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}

def front (X : TopCat.{u}) [CWStructure X] (n : ℕ) :
    C((ProductSpec.layer X n).space,X) :=
  ⟨fun x => x.val.1,continuous_subtype_val.fst⟩

def firstParameter {j d : ℕ} (e : j+d=n) (u : CellAt X j) (t : CellAt X d) :
    C((referenceDiskPair.{u} n).space,disk.{u} j) :=
  ⟨fun z => ULift.up (((Product.combine (rect e u t)).symm z.down).1),
    (Homeomorph.ulift.symm.continuous.comp
      (((Product.combine (rect e u t)).symm.continuous.comp Homeomorph.ulift.continuous).fst))⟩

lemma front_chart {j d : ℕ} (e : j+d=n) (u : CellAt X j) (t : CellAt X d)
    (g : referenceDiskPair n ⟶ ProductSpec.layer X n) (hg : Chart (rect e u t) g) :
    (front X n).comp g.map.hom = (chart j u).comp (firstParameter e u t) :=
  ContinuousMap.ext fun x => congrArg Prod.fst (hg x)

/-- Use exactly the radial and centre paths in the given input frame.
After transport the right-hand class has no reference to either cell. -/
lemma chart_transport (A : RectangleModel G r i) (e : r.toNat + ((n:ℤ)-r).toNat = n)
    (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)
    (g : referenceDiskPair n ⟶ ProductSpec.layer X n) (hg : Chart (rect e u t) g)
    (T : CollapseOrientationSpec.Thom.{u} k) (fin : FiniteCW X)
    (hp : Spherical p k) (op : Orientation p k)
    (hD : FiniteCW (base (referenceDiskPair.{u} n))) :
    let P : Oriented k := ⟨_,_,p,fin,hp,op⟩
    let f := (chart _ u).comp (firstParameter e u t)
    let b := ContinuousMap.const (referenceDiskPair.{u} n).space A.base
    let K := ((radial A.charts u).trans (constantPath (A.path u) _)).compContinuousMap
      (firstParameter e u t)
    (front X n).comp g.map.hom = f ∧
    ∃ s : Square (pull p (f.comp (fold (referenceDiskPair n))))
        (pull p (b.comp (fold (referenceDiskPair n)))),
      Change.Along (K.compContinuousMap (fold (referenceDiskPair n))) s ∧
      ∀ l m : ℕ, pairLift T P hD f n l m ≫
        send (P := overPair P hD f) (Q := overPair P hD b) s n l m =
        pairLift T P hD b n l m := by
  intro P f b K
  obtain ⟨s,hs,he⟩ := constant_model T P hD f A.base K
  exact ⟨front_chart e u t g hg,s,hs,he n⟩

end Double

namespace Double
open Topology Set P202Specs.CellularChains
abbrev ballPair (n : ℕ) := referenceDiskPair.{u} n
abbrev globe (n : ℕ) := base (ballPair.{u} n)

namespace Globe
variable {n : ℕ}

def height (b : Bool) (x : Disk n) : ℝ :=
  if b then Real.sqrt (1 - ‖x.val‖ ^ 2) else -Real.sqrt (1 - ‖x.val‖ ^ 2)

def cap (b : Bool) (x : Disk n) : EuclideanSpace ℝ (Fin (n+1)) :=
  WithLp.toLp 2 (Fin.cons (height b x) x.val)

lemma cap_norm (b : Bool) (x : Disk n) : ‖cap b x‖ = 1 := by
  have hx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  have hs : height b x ^ 2 = 1 - ‖x.val‖ ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ 1 - ‖x.val‖ ^ 2 by nlinarith [norm_nonneg x.val])
    cases b <;> simp [height,h]
  have eq : ‖cap b x‖ ^ 2 = height b x ^ 2 + ‖x.val‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
    simp [cap]
  nlinarith [norm_nonneg (cap b x)]

lemma cap_cont (b : Bool) : Continuous (cap (n := n) b) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    change Continuous fun x : Disk n => height b x
    cases b <;> simp only [height,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  | succ i =>
    exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

lemma cap_eq (b c : Bool) (x y : Disk n) :
    cap b x = cap c y ↔ x = y ∧ (b = c ∨ ‖x.val‖ = 1) := by
  constructor
  · intro h
    have e : x = y := by
      apply Subtype.ext
      ext i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (n+1)) => z i.succ) h
    subst y
    refine ⟨rfl,or_iff_not_imp_left.mpr fun hbc => ?_⟩
    have hh : height b x = height c x :=
      congrArg (fun z : EuclideanSpace ℝ (Fin (n+1)) => z 0) h
    have hx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
    have hs := Real.sq_sqrt (show 0 ≤ 1 - ‖x.val‖ ^ 2 by nlinarith [norm_nonneg x.val])
    have hz : Real.sqrt (1 - ‖x.val‖ ^ 2) = 0 := by
      cases b <;> cases c <;> simp [height] at hh hbc <;> linarith
    rw [hz] at hs
    nlinarith [norm_nonneg x.val]
  · rintro ⟨rfl,he|he⟩
    · rw [he]
    · have e : height b x = height c x := by simp [height,he]
      unfold cap
      rw [e]

lemma cap_onto (y : EuclideanSpace ℝ (Fin (n+1))) (hy : ‖y‖ = 1) :
    ∃ (b : Bool) (x : Disk n), cap b x = y := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n => y i.succ)
  have hv : 1 = y 0 ^ 2 + ‖v‖ ^ 2 := by
    have he := EuclideanSpace.real_norm_sq_eq y
    rw [hy,one_pow,Fin.sum_univ_succ] at he
    rw [EuclideanSpace.real_norm_sq_eq]
    exact he
  let x : Disk n := ⟨v,by rw [Metric.mem_closedBall,dist_zero_right]; nlinarith [sq_nonneg (y 0)]⟩
  have hs : Real.sqrt (1 - ‖x.val‖ ^ 2) = |y 0| := by
    rw [show 1 - ‖x.val‖ ^ 2 = y 0 ^ 2 by change 1 - ‖v‖ ^ 2 = _; linarith,
      Real.sqrt_sq_eq_abs]
  obtain ⟨b,hb⟩ : ∃ b, height b x = y 0 := by
    rcases le_total 0 (y 0) with h|h
    · exact ⟨true,hs.trans (abs_of_nonneg h)⟩
    · exact ⟨false,by simp [height,hs,abs_of_nonpos h]⟩
  refine ⟨b,x,?_⟩
  ext i
  cases i using Fin.cases with
  | zero => exact hb
  | succ i => rfl

def rimPoint (b : Bool) (x : (ballPair.{u} n).space) : (ballPair.{u} (n+1)).space :=
  ULift.up ⟨cap b x.down,by simp [Metric.mem_closedBall,cap_norm]⟩

def equator (n : ℕ) : C(globe.{u} n,(ballPair.{u} (n+1)).space) := by
  let f : Bool × (ballPair.{u} n).space → (ballPair.{u} (n+1)).space := fun z => rimPoint z.1 z.2
  have hc : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    exact Homeomorph.ulift.symm.continuous.comp
      (((cap_cont b).comp Homeomorph.ulift.continuous).subtype_mk _)
  refine ⟨Quotient.lift f ?_,continuous_quot_lift _ hc⟩
  intro a b h
  apply ULift.ext
  exact Subtype.ext ((cap_eq _ _ _ _).mpr ⟨congrArg ULift.down h.1,h.2⟩)

lemma equator_inj (n : ℕ) : Function.Injective (equator.{u} n) := by
  intro x y
  obtain ⟨i,x,rfl⟩ := exists_side _ x
  obtain ⟨j,y,rfl⟩ := exists_side _ y
  intro h
  have e := (cap_eq i j x.down y.down).mp
    (congrArg (fun z : (ballPair.{u} (n+1)).space => z.down.val) h)
  exact (side_eq _ i j x y).mpr ⟨ULift.ext e.1,e.2⟩

lemma equator_range (n : ℕ) : range (equator.{u} n) = (ballPair.{u} (n+1)).subspace := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨b,x,rfl⟩ := exists_side _ x
    exact cap_norm b x.down
  · intro h
    obtain ⟨b,x,hx⟩ := cap_onto y.down.val h
    exact ⟨side _ b (ULift.up x),ULift.ext (Subtype.ext hx)⟩

lemma hausdorff (n : ℕ) : T2Space (globe.{u} n) := by
  let : T2Space (ballPair.{u} n).space := inferInstanceAs (T2Space (ULift.{u} (Disk n)))
  apply t2
  exact isClosed_eq (continuous_norm.comp
    (continuous_subtype_val.comp Homeomorph.ulift.continuous)) continuous_const

def diskSide (n : ℕ) (b : Bool) : C(Disk n,globe.{u} n) :=
  (side (ballPair n) b).comp ⟨ULift.up,Homeomorph.ulift.symm.continuous⟩

def inside (n : ℕ) (b : Bool) := diskSide.{u} n b ∘ interiorInclusion n

lemma inside_embedding (n : ℕ) (b : Bool) : IsEmbedding (inside.{u} n b) := by
  have hs : IsEmbedding (side (ballPair.{u} n) b) :=
    IsEmbedding.of_leftInverse (show Function.LeftInverse (fold _) (side (ballPair.{u} n) b)
      from fun _ => rfl) (fold _).continuous (side _ _).continuous
  exact (hs.comp Homeomorph.ulift.symm.isEmbedding).comp
    ((IsEmbedding.of_comp_iff (f := interiorInclusion n)
      (g := (Subtype.val : Disk n → EuclideanSpace ℝ (Fin n))) IsEmbedding.subtypeVal).mp
        IsEmbedding.subtypeVal)

lemma inside_unique {i j : Bool} {x y : OpenDisk n}
    (he : inside.{u} n i x = inside n j y) : i = j :=
  ((side_eq (ballPair.{u} n) i j (ULift.up (interiorInclusion n x))
    (ULift.up (interiorInclusion n y))).mp he).2.resolve_right (Product.interiorNorm x).ne

def bounded (W : TopCat.{u}) (n : ℕ) :=
  ∃ _ : CWStructure W, Finite (Σ j, Cell W j) ∧ ∀ j, Cell W j → j < n

section
variable {W : TopCat.{u}} [CWStructure W] (e : C(W,(ballPair.{u} n).space))

def lower : C(W,globe.{u} n) := (side _ true).comp e

omit [CWStructure W] in
lemma lower_embedding (he : IsEmbedding e) : IsEmbedding (lower e) :=
  (IsEmbedding.of_leftInverse (show Function.LeftInverse (fold _) (side (ballPair.{u} n) true)
    from fun _ => rfl) (fold _).continuous (side _ _).continuous).comp he

omit [CWStructure W] in
lemma apart (hr : range e = (ballPair n).subspace) (w : W) (i : Bool) (x : OpenDisk n) :
    lower e w ≠ inside n i x := by
  intro he
  have hx := ((side_eq (ballPair n) true i (e w) (ULift.up (interiorInclusion n x))).mp he).1
  have hw : e w ∈ (ballPair n).subspace := hr ▸ mem_range_self w
  rw [hx] at hw
  exact (Product.interiorNorm x).ne hw

inductive Face (W : TopCat.{u}) [CWStructure W] (n : ℕ) : ℕ → Type u
  | old {j : ℕ} : Cell W j → Face W n j
  | cap : Bool → Face W n n

@[instance_reducible] def structureOnGlobe : CellStructure (globe.{u} n) where
  Cell := Face W n
  characteristic j
    | .old c => (lower e).comp (characteristic W j c)
    | .cap b => diskSide n b

def index : (Σ j, Face W n j) → (Σ j, Cell W j) ⊕ Bool
  | ⟨j,.old c⟩ => .inl ⟨j,c⟩
  | ⟨_,.cap b⟩ => .inr b

lemma index_injective : Function.Injective (index (W := W) (n := n)) := by
  rintro ⟨j,c⟩ ⟨k,d⟩ h
  cases c <;> cases d <;> simp only [index] at h <;> cases h <;> rfl

lemma distinct (he : IsEmbedding e) (hr : range e = (ballPair n).subspace) :
    letI := structureOnGlobe e
    (univ : Set (Σ j, Cell (globe.{u} n) j)).PairwiseDisjoint
      (fun a => openCell (globe.{u} n) a.1 a.2) := by
  let := structureOnGlobe e
  rintro ⟨j,c⟩ _ ⟨k,d⟩ _ ne
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  cases c with
  | old c =>
    cases d with
    | old d =>
      have eq := (lower_embedding e he).injective
        (show lower e (interiorMap W k d y) = lower e (interiorMap W j c x) from h)
      have g := Product.unique (X := W) (a := ⟨k,d⟩) (b := ⟨j,c⟩)
        (z := interiorMap W k d y) ⟨y,rfl⟩ ⟨x,eq.symm⟩
      cases g
      exact ne rfl
    | cap b => exact apart e hr (interiorMap W j c x) b y h.symm
  | cap b =>
    cases d with
    | old d => exact apart e hr (interiorMap W k d y) b x h
    | cap a =>
      have eq := inside_unique (n := n) (i := a) (j := b) (x := y) (y := x) h
      subst a
      exact ne rfl

end

lemma attach {W : TopCat.{u}} (hw : bounded W n) (e : C(W,(ballPair.{u} n).space))
    (he : IsEmbedding e) (hr : range e = (ballPair n).subspace) :
    bounded (globe.{u} n) (n+1) := by
  classical
  obtain ⟨cw,fin,dim⟩ := hw
  let := structureOnGlobe e
  let := hausdorff.{u} n
  let : Finite (Σ j, Cell (globe.{u} n) j) := Finite.of_injective _ (index_injective (W := W) (n := n))
  let := Fintype.ofFinite (Σ j, Cell (globe.{u} n) j)
  have old (x : (ballPair.{u} n).space) (b : Bool) (hx : x ∈ (ballPair n).subspace) :
      side (ballPair n) b x ∈ skeletonLT (globe.{u} n) n := by
    obtain ⟨w,rfl⟩ := (show x ∈ range e from hr.symm ▸ hx)
    obtain ⟨⟨j,c⟩,hc⟩ := Product.locate w
    obtain ⟨v,rfl⟩ := hc
    refine mem_iUnion₂.mpr ⟨j,dim j c,mem_iUnion.mpr ⟨Face.old c,v,?_⟩⟩
    exact (side_eq _ true b _ _).mpr ⟨rfl,.inr hx⟩
  have cov (x : globe.{u} n) :
      ∃ a : Σ j, Cell (globe.{u} n) j, x ∈ openCell (globe.{u} n) a.1 a.2 := by
    obtain ⟨i,y,rfl⟩ := exists_side _ x
    have hy : ‖y.down.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using y.down.property
    rcases hy.lt_or_eq with h|h
    · exact ⟨⟨n,Face.cap i⟩,Product.inside y.down h,rfl⟩
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp (old y i h)
    obtain ⟨c,hc⟩ := mem_iUnion.mp hj
    exact ⟨⟨j,c⟩,hc⟩
  have emb (j : ℕ) (c : Cell (globe.{u} n) j) :
      IsEmbedding (interiorMap (globe.{u} n) j c) := by
    cases c with
    | old c => exact (lower_embedding e he).comp (CWStructure.interior_embedding j c)
    | cap b => exact inside_embedding n b
  have lands (j : ℕ) (c : Cell (globe.{u} n) j) :
      MapsTo (boundaryMap (globe.{u} n) j c) univ (skeletonLT (globe.{u} n) j) := by
    intro x hx
    cases c with
    | old c =>
      obtain ⟨k,hk,u⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands j c hx)
      obtain ⟨d,y,hy⟩ := mem_iUnion.mp u
      exact mem_iUnion₂.mpr ⟨k,hk,mem_iUnion.mpr ⟨Face.old d,y,congrArg (lower e) hy⟩⟩
    | cap b =>
      refine old (ULift.up (boundaryInclusion n x)) b ?_
      change ‖x.val‖ = 1
      simpa only [Metric.mem_sphere,dist_zero_right] using x.property
  have cover : ⋃ j, ⋃ c : Cell (globe.{u} n) j, openCell (globe.{u} n) j c = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha⟩ := cov x
    exact mem_iUnion₂.mpr ⟨_,_,ha⟩
  refine ⟨P202.Topology.cwStructureOfWeak emb (distinct e he hr) cover lands ?_ ?_,?_,?_⟩
  · intro j c
    refine ⟨Finset.univ,fun z _ => ?_⟩
    obtain ⟨a,ha⟩ := cov z
    exact mem_iUnion₂.mpr ⟨a,Finset.mem_univ _,ha⟩
  · intro B
    refine ⟨fun h j c => h.preimage (characteristic _ j c).continuous,?_⟩
    intro hc
    have eq : B = ⋃ b : Bool, diskSide.{u} n b '' (diskSide n b ⁻¹' B) := by
      ext z
      constructor
      · intro hz
        obtain ⟨b,x,rfl⟩ := exists_side _ z
        exact mem_iUnion.mpr ⟨b,x.down,hz,rfl⟩
      · intro hz
        obtain ⟨b,x,hx,rfl⟩ := mem_iUnion.mp hz
        exact hx
    rw [eq]
    apply isClosed_iUnion_of_finite
    intro b
    let : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (hc n (Face.cap b)).isCompact.image (diskSide n b).continuous |>.isClosed
  · exact inferInstanceAs (Finite (Σ j, Face W n j))
  · intro j c
    change Face W n j at c
    cases c with
    | old c => exact Nat.lt_succ_of_lt (dim j c)
    | cap b => exact Nat.lt_succ_self _

abbrev void := TopCat.of (ULift.{u} Empty)

lemma void_bounded : bounded void.{u} 0 := by
  let : CellStructure void.{u} := ⟨fun _ => ULift.{u} Empty,fun _ c => c.down.elim⟩
  let : T2Space void.{u} := inferInstanceAs (T2Space (ULift.{u} Empty))
  refine ⟨P202.Topology.cwStructureOfWeak (X := void.{u}) (fun _ c => c.down.elim) ?_ ?_
    (fun _ c => c.down.elim) (fun _ c => c.down.elim) ?_,?_,?_⟩
  · exact fun a => a.2.down.elim
  · exact eq_univ_of_forall fun x => x.down.elim
  · intro B
    exact ⟨fun _ _ c => c.down.elim,fun _ => (Set.eq_empty_of_forall_notMem (s := B) (fun x => x.down.elim)).symm ▸ isClosed_empty⟩
  · exact inferInstanceAs (Finite (Σ _ : ℕ, ULift.{u} Empty))
  · exact fun _ c => c.down.elim

lemma bounded_globe (n : ℕ) : bounded (globe.{u} n) (n+1) := by
  induction n with
  | zero =>
    let : T2Space (ballPair.{u} 0).space := inferInstanceAs (T2Space (ULift.{u} (Disk 0)))
    let : IsEmpty void.{u} := ⟨fun x => x.down.elim⟩
    let f : C(void.{u},(ballPair.{u} 0).space) := ⟨fun x => x.down.elim,continuous_of_discreteTopology⟩
    have h : IsEmbedding f := (f.continuous.isClosedEmbedding
      (fun x => x.down.elim)).isEmbedding
    refine attach void_bounded f h ?_
    ext y
    constructor
    · rintro ⟨x,_⟩; exact x.down.elim
    · intro hy
      change ‖y.down.val‖ = 1 at hy
      rw [Subsingleton.elim y.down.val 0,norm_zero] at hy
      exact zero_ne_one hy |>.elim
  | succ n ih =>
    have h : FiniteCW (globe.{u} n) := by
      obtain ⟨c,fin,_⟩ := ih
      exact ⟨c,fin⟩
    let := ThomFamilies.Radial.compactBase _ h
    let : T2Space (ballPair.{u} (n+1)).space :=
      inferInstanceAs (T2Space (ULift.{u} (Disk (n+1))))
    exact attach ih (equator n) ((equator n).continuous.isClosedEmbedding
      (equator_inj n)).isEmbedding (equator_range n)

end Globe

theorem finiteDisk (n : ℕ) : FiniteCW (base (referenceDiskPair.{u} n)) := by
  obtain ⟨cw,fin,_⟩ := Globe.bounded_globe.{u} n
  exact ⟨cw,fin⟩

end Double

namespace Supported
open TOP05 CategoryTheory.Limits HomologicalComplex
variable {U V : BasedSpace.{u}}

lemma boundary_unique {f : BasedMap U V} {a b : BasedMap (mappingCone f) (suspension U)}
    (ha : CofiberSpec.Boundary f a) (hb : CofiberSpec.Boundary f b) : a = b := by
  apply BasedMap.ext
  intro x
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  rcases x with x|⟨t,z⟩
  · exact (ha.1 x).trans (hb.1 x).symm
  · exact (ha.2 t z).trans (hb.2 t z).symm

lemma steps_unique (a b : Steps U) : a = b := by
  have h : a.δ = b.δ := by
    funext j i
    obtain ⟨f,q,s,hf,hq,hi,he⟩ := a.cone j i
    obtain ⟨g,p,t,hg,hp,_,ht⟩ := b.cone j i
    have hfg := boundary_unique hf hg
    subst g
    have eq : p = q := (cancel_epi (OrdinarySpec.coneSeq (BasedMap.id (iter U j))).g).mp
      (hp.trans hq.symm)
    subst p
    apply CategoryTheory.Iso.ext
    exact (cancel_epi (homologyMap q (i+1))).mp (he.trans ht.symm)
  cases a
  cases b
  congr

lemma frame_ext (a b : CollapseOrientationSpec.Frame U V) (h : ∀ x, a.e x = b.e x) :
    a = b := by
  have he : a.e = b.e := Homeomorph.ext h
  cases a
  cases b
  congr

lemma tower_unique {D : Sectioned pt.{u}} (a b : Tower U D)
    (h : ∀ x, (a.frame 0).e x = (b.frame 0).e x) : a = b := by
  have he : a.frame = b.frame := by
    funext j
    induction j with
    | zero => exact frame_ext _ _ h
    | succ j ih =>
      apply frame_ext
      intro x
      obtain ⟨⟨t,y⟩,rfl⟩ := Quot.exists_rep x
      exact (a.lat j t y).trans ((congrArg (fun f : CollapseOrientationSpec.Frame
        (iter U j) (pointed (stage D j)) => (stage D j).latitude (t,f.e y)) ih).trans
          (b.lat j t y).symm)
  have hs := steps_unique a.step b.step
  cases a
  cases b
  congr

lemma source_unique (a b : Source.{u}) (h : a.gen = b.gen) : a = b := by
  have ht := tower_unique a.tower b.tower fun x => (a.start x).trans (b.start x).symm
  have hs : a.stable = b.stable := by
    funext d
    apply tower_unique
    intro x
    rw [a.agree,b.agree,ht]
  cases a
  cases b
  congr

open FibreSectionModel.Layer (lat_ind lat)
variable {X Y Z : TopCat.{u}} {p : C(Y,X)} {n k : ℕ}

lemma target_initial (a b : Target p) : a.e 0 = b.e 0 := by
  apply frame_ext
  intro x
  change space p at x
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  rcases x with (x|⟨⟩)|⟨t,y|⟨⟩⟩
  · exact (a.center x).trans (b.center x).symm
  · exact (a.e 0).base.trans (b.e 0).base.symm
  · exact (a.radial t y).trans (b.radial t y).symm
  · exact ((congrArg (a.e 0).e (coneCylinder_point (plusMap p) t)).trans
      (a.e 0).base).trans (((congrArg (b.e 0).e (coneCylinder_point (plusMap p) t)).trans
        (b.e 0).base).symm)

lemma target_frame (a b : Target p) (j : ℕ) : a.e j = b.e j := by
  induction j with
  | zero => exact target_initial a b
  | succ j ih =>
    apply frame_ext
    intro x
    obtain ⟨⟨t,y⟩,rfl⟩ := Quot.exists_rep x
    change iter (space p) j at y
    obtain ⟨z,rfl⟩ := (a.e j).e.symm.surjective y
    induction z using ThomFamilies.sectionInd (family p j) with
    | pt =>
      have h := (a.e j).e.symm_apply_eq.mpr (a.e j).base.symm
      change (a.e (j+1)).e (suspMk _ t ((a.e j).e.symm _)) =
        (b.e (j+1)).e (suspMk _ t ((a.e j).e.symm _))
      rw [h,Cofiber.susPt]
      exact (a.e (j+1)).base.trans (b.e (j+1)).base.symm
    | mk z =>
      have e := a.lat j t z
      rw [ih] at e
      rw [ih]
      exact e.trans (b.lat j t z).symm

lemma target_unique (a b : Target p) : a = b := by
  have he := funext (target_frame a b)
  have ht : a.stable = b.stable := by
    funext l
    apply tower_unique
    intro x
    rw [a.agree,b.agree,he]
  have hs := steps_unique a.step b.step
  cases a
  cases b
  congr

lemma reduction_eq {D : Sectioned X} (r s : Reduction D) (m : ℕ)
    (x : (stage D m).reduced) : r.e m x = s.e m x := by
  induction m with
  | zero => exact (r.zero x).trans (s.zero x).symm
  | succ m ih =>
    induction x using ThomFamilies.sectionInd (stage D (m+1)) with
    | pt => exact (r.based _).trans (s.based _).symm
    | mk z =>
      refine lat_ind (stage D m) (p := fun z => r.e (m+1) ((stage D (m+1)).collapse z) =
        s.e (m+1) ((stage D (m+1)).collapse z)) ?_ ?_ z
      · intro x
        erw [ThomFamilies.section_mk,r.based,s.based]
      · intro t z
        exact (r.lat m t z).trans ((congrArg (fun y => (reducedStage D m).latitude (t,y))
          (ih ((stage D m).collapse z))).trans (s.lat m t z).symm)

lemma integral_eq (S T : Integral X n) (c : PDSpec.cycles (X := X) ∅ n) :
    S.e (PDSpec.cls c) = T.e (PDSpec.cls c) := by
  obtain ⟨v,hv,hπ⟩ := S.chain c
  obtain ⟨w,hw,hρ⟩ := T.chain c
  have ev : v = w := by
    apply (ModuleCat.mono_iff_injective ((OrdinarySpec.sing.obj X).iCycles n)).mp inferInstance
    apply (P202Specs.SingularChains.ordinaryNonnegativeIso ℤ ℤ X n).toLinearEquiv.injective
    exact hv.trans hw.symm
  exact hπ.symm.trans ((congrArg _ ev).trans hρ)

lemma induced_orientation (f : C(Z,X)) (o : Orientation p k) (t : Orientation (pull p f) k)
    (h : ∀ x, push (OnFibre (ThomFamily.comparison p f) x).map k ≫
      (o.localIso (f x)).hom = (t.localIso x).hom) :
    t = ThomFamilies.Change.orientation f o := by
  have he : t.localIso = (ThomFamilies.Change.orientation f o).localIso := by
    funext x
    exact CategoryTheory.Iso.ext (h x).symm
  generalize ThomFamilies.Change.orientation f o = b at *
  cases t
  cases b
  congr


lemma image_eq {P : Oriented.{u} k} (A B : Data P n) (ht : A.thom = B.thom)
    (hs : A.src.gen = B.src.gen) (l m : ℕ) (v : RepMap P n l m)
    (c : PDSpec.cycles (X := P.base) ∅ n) (he : image A l m v = PDSpec.cls c) :
    image B l m v = PDSpec.cls c := by
  have hs' := source_unique A.src B.src hs
  have hg := target_unique A.tgt B.tgt
  apply B.integral.e.injective
  rw [integral_eq B.integral A.integral c,← he]
  unfold CollapseOrientationSpec.image
  simp only [AddEquiv.apply_symm_apply,ht,hs',hg]

open FibreEvaluation.ReductionMaps
variable [CWStructure X] [Finite (Σ j, Cell X j)] {q : C(Z,X)} {l : ℕ}
    {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)

local instance : CompactSpace (sk X n) := Encoding.compactSkeleton X n
local instance : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))

lemma forget_unique (m : ℕ) (R : Reduction (pulledInput p l n))
    (g : Maps (reducedStage (liftSource p l n) m) (reducedStage (pulledInput p l n) m))
    (hg : ∀ y, ∃ t : (stage (pulledInput p l n) m).total,
      (stage (pulledInput p l n) m).proj t = (stage (liftSource p l n) m).proj y ∧
      (((coneChange p (CollapseComparison.inclusion X n)).iterate l).iterate m).down t =
        (overSkeleton G m).val y ∧
      g.map (G.model.lift.reduction.e m ((stage (liftSource p l n) m).collapse y)) =
        R.e m ((stage (pulledInput p l n) m).collapse t)) :
    g = forgetParameter G m := by
  apply extMap
  intro z
  induction z using reduced_ind G.model.lift.reduction m with
  | base => exact (g.based _).trans ((forgetParameter G m).based _).symm
  | mk y =>
    obtain ⟨t,ht,hd,he⟩ := hg y
    let b := ((coneChange p (CollapseComparison.inclusion X n)).iterate l).iterate m
    have et : t = (removeParameter G m).map y :=
      b.inject (ht.trans ((removeParameter G m).over y).symm)
        (hd.trans ((overSkeleton G m).read_down b (ident _) y).symm)
    subst t
    exact he.trans ((reduction_eq R (reduction _) _ _).trans
      (conjugate_apply G.model.lift.reduction (reduction _) m (removeParameter G m) ((stage (liftSource p l n) m).collapse y)).symm)

variable [ConnectedSpace X] (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)

lemma class_of_supported (m : ℕ) (v : Maps (stage (sphere (n+k+l)) m)
      (reducedStage (liftSource p l n) m))
    (hv : G.model.lift.b = cls (D := sphere (n+k+l))
      (E := FilteredPairing.R (liftSource p l n)) m v)
    (c : PDSpec.cycles (X := sk X n) ∅ n)
    (hc : EvaluationSpec.supported G z h hp op C c) :
    (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
      supportedClass G z h hp op C m v := by
  obtain ⟨lc,fin,sph,o,ho,B,R,j,w,g,ht,hs,hw,hg,he⟩ := hc
  have eo := induced_orientation (CollapseComparison.inclusion X n) op o ho
  subst o
  have eg := forget_unique G j R g hg
  subst g
  have ei := image_eq B (liftData z h hp op C) ht hs l j
    (comp (forgetParameter G j) w) c he
  rw [supportedClass_eq G z h hp op C m j v w hv hw,← lift_image_eq,ei]
  rfl

end Supported

namespace RectangleSpec
open DiskModel (Smash Pointed)
open DiskCoordinates (Charts)
open scoped unitInterval

def coded (C : Charts.{u}) (D : DiskModel.Pointed.{u}) :
    ∀ n, Smash (disk.{u} n) (rim n) D (stage D n)
  | 0 => DiskModel.sphere D 0
  | n+1 => (coded C D n).interval.reparam (C.split n) (C.boundary n)

lemma coded_apply (C : Charts.{u}) (D : DiskModel.Pointed.{u}) (n : ℕ) (x : disk n) (z : D.total) :
    (coded C D n).pair (x,z) = atWord D n (C.word n x) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun y => (stage D n).latitude ((C.split n x).2,y)) (ih (C.split n x).1)

def boxRim (j d : ℕ) : Set (disk.{u} j × disk.{u} d) :=
  {z | z.1 ∈ rim j ∨ z.2 ∈ rim d}

def boxSmash {D E F : DiskModel.Pointed.{u}} {j d : ℕ} (a : Smash (disk.{u} j) (rim j) D E)
    (b : Smash (disk.{u} d) (rim d) E F) :
    Smash (disk.{u} j × disk.{u} d) (boxRim j d) D F where
  pair := ⟨fun w => b.pair (w.1.2,a.pair (w.1.1,w.2)),b.pair.continuous.comp
    (continuous_fst.snd.prodMk (a.pair.continuous.comp
      (continuous_fst.fst.prodMk continuous_snd)))⟩
  left := by
    rintro ⟨x,y⟩ (hx|hy) z
    · exact (congrArg (fun v => b.pair (y,v)) (a.left x hx z)).trans (b.right y)
    · exact b.left y hy _
  right := fun w => (congrArg (fun v => b.pair (w.2,v)) (a.right w.1)).trans (b.right w.2)
  cover := by
    intro z
    rcases b.cover z with h|⟨y,v,rfl⟩
    · exact .inl h
    rcases a.cover v with rfl|⟨x,w,rfl⟩
    · exact .inl (b.right y)
    · exact .inr ⟨(x,y),w,rfl⟩
  extend := by
    intro Z _ z f hl hr
    let : LocallyCompactSpace (disk.{u} d) :=
      inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk d)))
    let k : C((disk.{u} j × D.total) × disk.{u} d,Z) :=
      ⟨fun w => f ((w.1.1,w.2),w.1.2),f.continuous.comp
        ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)⟩
    obtain ⟨g,hg,eg⟩ := a.extend (ContinuousMap.const (disk.{u} d) z) k.curry
      (fun x hx v => ContinuousMap.ext fun y => hl (x,y) (.inl hx) v)
      (fun x => ContinuousMap.ext fun y => hr (x,y))
    let v := g.uncurry.comp (show C(disk.{u} d × E.total,E.total × disk.{u} d) from
      ⟨Prod.swap,continuous_swap⟩)
    have hv (y : disk.{u} d) (hy : y ∈ rim d) (w : E.total) : v (y,w) = z := by
      rcases a.cover w with rfl|⟨x,u,rfl⟩
      · exact DFunLike.congr_fun hg y
      exact (DFunLike.congr_fun (eg x u) y).trans (hl (x,y) (.inr hy) u)
    obtain ⟨t,ht,et⟩ := b.extend z v hv (fun y => DFunLike.congr_fun hg y)
    exact ⟨t,ht,fun w u => (et _ _).trans (DFunLike.congr_fun (eg w.1 u) w.2)⟩

def renameSmash {D E F : DiskModel.Pointed.{u}} {Y : Type u} [TopologicalSpace Y] {B : Set Y}
    (h : E = F) (a : Smash Y B D E) : Smash Y B D F := h ▸ a

lemma renameSmash_apply {D E F : DiskModel.Pointed.{u}} {Y : Type u} [TopologicalSpace Y] {B : Set Y}
    (h : E = F) (a : Smash Y B D E) (x : Y) (z : D.total) :
    HEq ((renameSmash h a).pair (x,z)) (a.pair (x,z)) := by subst F; rfl

variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}
  (A : RectangleModel G r i) (e : r.toNat + ((n:ℤ)-r).toNat = n) (m : ℕ)

def packed (A : RectangleModel G r i) (e : r.toNat + ((n:ℤ)-r).toNat = n) (m : ℕ) :
    Smash (disk r.toNat × disk ((n:ℤ)-r).toNat) (boxRim r.toNat ((n:ℤ)-r).toNat)
      (normal k l ((-i).toNat+m)) (S n k l i m) :=
  renameSmash (orderEq (k := k) (l := l) r i m e)
    (boxSmash (coded A.charts _ _) (coded A.charts _ _))

lemma packed_apply (x y z) : (packed A e m).pair ((x,y),z) = A.pack m x y z := by
  refine eq_of_heq ((renameSmash_apply (orderEq (k := k) (l := l) r i m e)
    (boxSmash (coded A.charts (normal k l ((-i).toNat+m)) r.toNat)
      (coded A.charts _ ((n:ℤ)-r).toNat)) (x,y) z).trans ?_)
  change HEq ((coded A.charts _ _).pair (y,(coded A.charts _ _).pair (x,z))) _
  rw [coded_apply,coded_apply]
  exact (A.order m x y z).symm

end RectangleSpec

namespace Double
open RectangleSpec ProductSpec
variable {j d n : ℕ}

def coordinates (e : j+d=n) : disk.{u} n ≃ₜ disk.{u} j × disk.{u} d :=
  Homeomorph.ulift.trans
    ((JointTopology.Bundles.Grass.Schubert.disk_product e.symm).choose.symm.trans
      (Homeomorph.ulift.symm.prodCongr Homeomorph.ulift.symm))

lemma coordinates_rim (e : j+d=n) (x : disk.{u} n) :
    x ∈ rim n ↔ coordinates e x ∈ boxRim j d := by
  subst n
  change x ∈ rim _ ↔ (coordinates rfl x).1 ∈ rim j ∨ (coordinates rfl x).2 ∈ rim d
  rw [DiskModel.rim_iff, DiskModel.rim_iff, DiskModel.rim_iff]
  have h := join_rim ((joinDisks j d).symm x.down).1 ((joinDisks j d).symm x.down).2
  rw [Prod.mk.eta,Homeomorph.apply_symm_apply] at h
  exact h

variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}

def packedDisk (A : RectangleModel G r i) (e : r.toNat + ((n:ℤ)-r).toNat = n) (m : ℕ) :
    DiskModel.Smash (disk n) (rim n) (normal k l ((-i).toNat+m)) (S n k l i m) :=
  (packed A e m).reparam (coordinates e) (coordinates_rim e)

lemma packedDisk_apply (A : RectangleModel G r i) (e : r.toNat + ((n:ℤ)-r).toNat = n)
    (m : ℕ) (x : disk n) (z : (normal k l ((-i).toNat+m)).total) :
    (packedDisk A e m).pair (x,z) = A.pack m (coordinates e x).1 (coordinates e x).2 z :=
  packed_apply A e m _ _ z

lemma coord_chart (e : j+d=n) (u : CellAt X j) (t : CellAt X d) (x : disk.{u} n) :
    parametrization (rect e u t) x.down =
      (chart j u (coordinates e x).1,chart d t (coordinates e x).2) := rfl

end Double

namespace Double
open ProductSpec RectangleSpec Set
open scoped Classical
variable {X : TopCat.{u}} [CWStructure X] [Finite (Σ i, Cell X i)] {n : ℕ}

abbrev locus (c : Rect X n) : Set (ProductSpec.layer X n).space :=
  {y | y.val.1 ∈ openCell X _ c.val.1.2 ∧ y.val.2 ∈ openCell X _ c.val.2.2}

omit [Finite (Σ i, Cell X i)] in
lemma off_seam (c : Rect X n) {y : (ProductSpec.layer X n).space} (hy : y ∈ locus c) :
    y ∉ (ProductSpec.layer X n).subspace := by
  intro h
  obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp h
  obtain ⟨b,hb⟩ := mem_iUnion.mp hc
  have ha : y.val ∈ @openCell (X × X) _ (Product.cells X) n c := by
    rw [Product.open_eq]
    exact hy
  have ne : (⟨n,c⟩ : Σ m, Product.Index X m) ≠ ⟨m,b⟩ :=
    fun eq => hm.ne (congrArg Sigma.fst eq).symm
  exact disjoint_left.mp (Product.disjointCells (X := X)
    (mem_univ ⟨n,c⟩) (mem_univ ⟨m,b⟩) ne) ha hb

variable {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]

abbrev Patch (c : Rect X n) (π : C(Z,base (ProductSpec.layer X n))) :=
  {z : disk.{u} n × Z // parametrization c z.1.down = (fold _ (π z.2)).val}

lemma paste (c : Rect X n) (π : C(Z,base (ProductSpec.layer X n))) (b : Y)
    (f : C(Patch c π,Y)) (hf : ∀ w, w.val.1 ∈ rim n → f w = b) :
    ∃ g : C(Z,Y),
      (∀ w : Patch c π, π w.val.2 = side _ true (fold _ (π w.val.2)) → g w.val.2 = f w) ∧
      (∀ z, fold _ (π z) ∉ locus c → g z = b) ∧
      (∀ z, π z = side _ false (fold _ (π z)) → g z = b) := by
  let W := TopCat.of (X × X)
  let cw : CWStructure W := Product.structureOnProduct X
  let fin : Finite (Σ j, Cell W j) := Finite.of_injective Product.unpack Product.unpack_injective
  let r : C(Z,W) := ⟨fun z => (fold _ (π z)).val,((fold _).continuous.comp π.continuous).subtype_val⟩
  let u : CellAt W n := ⟨c,fun h => h.elim⟩
  have hr (z : Z) : r z ∈ skeleton W n := by
    rw [P202.Topology.skeletonIndexing]
    exact (fold _ (π z)).property
  obtain ⟨v,hv,hv₀⟩ := onePatch r hr u b f hf
  have zero (z : Z) (hz : fold _ (π z) ∉ locus c) : v z = b := by
    apply hv₀
    change r z ∉ @openCell (X × X) _ (Product.cells X) n c
    rw [Product.open_eq]
    exact hz
  let A := ProductSpec.layer X n
  have ht : T2Space (base A) := by
    obtain ⟨t,_⟩ := rectangles X n
    exact t.hausdorff
  let S (i : Bool) := {z | π z = side A i (fold A (π z))}
  have closed (i) : IsClosed (S i) :=
    isClosed_eq π.continuous ((side A i).continuous.comp ((fold A).continuous.comp π.continuous))
  have cover : S true ∪ S false = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨i,y,he⟩ := exists_side A (π z)
    have mem : z ∈ S i := by
      change π z = side A i (fold A (π z))
      rw [← he]
      rfl
    cases i
    · exact .inr mem
    · exact .inl mem
  let g (z : Z) := if z ∈ S true then v z else b
  have left (z) (hz : z ∈ S true) : g z = v z := ite_eq_left hz
  have right (z) (hz : z ∈ S false) : g z = b := by
    by_cases h : z ∈ S true
    · refine (left z h).trans (zero z ?_)
      have e : side A true (fold A (π z)) = side A false (fold A (π z)) :=
        Eq.trans (Eq.symm h) hz
      exact fun hl => off_seam c hl (((side_eq A true false _ _).mp e).2.resolve_left
        (by decide))
    exact ite_eq_right h
  have hg : Continuous g := by
    apply continuousOn_univ.mp
    rw [← cover]
    exact (v.continuous.continuousOn.congr left).union_of_isClosed
      (continuousOn_const.congr right) (closed true) (closed false)
  refine ⟨⟨g,hg⟩,fun w hw => (left _ hw).trans (hv w),?_,right⟩
  intro z hz
  by_cases h : z ∈ S true
  · exact (left z h).trans (zero z hz)
  exact ite_eq_right h

end Double

namespace Double
open ProductSpec RectangleSpec
variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}
  (A : RectangleModel G r i) (m : ℕ)
  (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)

abbrev inputOver (p : C(U,X)) (l n : ℕ) (i : ℤ) (m : ℕ) :=
  rebase (first X n) (domain p l ((-i).toNat+m))

/-- The sectioned input on the double is still parametrized by the unit.
Read it over the true copy of the cell and send the other copy to the axis. -/
structure Reading (A : RectangleModel G r i) (m : ℕ)
    (e : r.toNat + ((n:ℤ)-r).toNat = n) (u : CellAt X r.toNat)
    (t : CellAt X ((n:ℤ)-r).toNat) where
  val : C((inputOver p l n i m).total,(S n k l i m).total)
  axis : ∀ x, val ((inputOver p l n i m).sec x) = (S n k l i m).sec .unit
  back : ∀ (x : (ProductSpec.layer X n).space) y h,
    val ⟨(side _ false x,y),h⟩ = (S n k l i m).sec .unit
  away : ∀ (x : (ProductSpec.layer X n).space) y h, x ∉ locus (rect e u t) →
    val ⟨(side _ true x,y),h⟩ = (S n k l i m).sec .unit
  atDisk : ∀ (x : (ProductSpec.layer X n).space) y h (s : disk n),
    parametrization (rect e u t) s.down = x.val →
    ∃ h', val ⟨(side _ true x,y),h⟩ =
      (packedDisk A e m).pair (s,(A.ref m).read.map
        ((A.input m u).get (coordinates e s).1 y h'))

lemma reading [Finite (Σ j, Cell X j)] (e : r.toNat + ((n:ℤ)-r).toNat = n) :
    Nonempty (Reading A m e u t) := by
  let D := inputOver p l n i m
  let c := rect e u t
  let W := Patch c D.proj
  let x (w : W) := w.val.1
  let y (w : W) := w.val.2.val.2
  let F := A.input m u
  have h (w : W) : chart _ u (coordinates e (x w)).1 =
      (domain p l ((-i).toNat+m)).proj (y w) :=
    (congrArg Prod.fst w.property).trans w.val.2.property
  let b : C(W,(S n k l i m).total) :=
    ⟨fun w => (packedDisk A e m).pair (x w,(A.ref m).read.map
        (F.get (coordinates e (x w)).1 (y w) (h w))),
      (packedDisk A e m).pair.continuous.comp (continuous_subtype_val.fst.prodMk
        ((A.ref m).read.map.continuous.comp
          (getCont F ((coordinates e).continuous.comp continuous_subtype_val.fst).fst
            continuous_subtype_val.snd.subtype_val.snd h)))⟩
  obtain ⟨g,hg,off,back⟩ := paste c D.proj ((S n k l i m).sec .unit) b
    (fun w hw => (packedDisk A e m).left _ hw _)
  refine ⟨g,?_,fun x y h => back _ rfl,fun x y h hx => off _ hx,?_⟩
  · intro z
    obtain ⟨i',v,rfl⟩ := exists_side _ z
    cases i' with
    | false => exact back _ rfl
    | true =>
      by_cases hv : v ∈ locus c
      · obtain ⟨⟨a,ha⟩,⟨b',hb⟩⟩ := hv
        let s : disk.{u} n := ULift.up ((Product.combine c)
          (interiorInclusion _ a, interiorInclusion _ b'))
        have hs : parametrization c s.down = v.val := by
          change ((characteristic X _ u.val).prodMap (characteristic X _ t.val))
            ((Product.combine c).symm (Product.combine c _)) = v.val
          rw [Homeomorph.symm_apply_apply]
          exact Prod.ext ha hb
        let w : W := ⟨(s,D.sec (side _ true v)),hs⟩
        refine (hg w rfl).trans ?_
        have hy : y w = (domain p l ((-i).toNat+m)).sec (chart _ u (coordinates e (x w)).1) :=
          congrArg (domain p l ((-i).toNat+m)).sec (congrArg Prod.fst hs).symm
        have hz := (congrArg (A.ref m).read.map (getAxis F _ _ (h w) hy)).trans
          ((A.ref m).read.based .unit)
        exact (congrArg (fun z => (packedDisk A e m).pair (s,z)) hz).trans
          ((packedDisk A e m).right s)
      exact off _ hv
  · intro v z hv s hs
    let w : W := ⟨(s,⟨(side _ true v,z),hv⟩),hs⟩
    exact ⟨h w,hg w rfl⟩

end Double

namespace Display
open FibreEvaluation.ReductionMaps
open FibreSectionModel.Layer (lat_ind)
open scoped unitInterval
variable {X Y U V : TopCat.{u}} {p : C(U,X)} {q : C(V,Y)}

def cone (s : Square p q) : OverMap s.base (fibreCone p) (fibreCone q) := by
  let f := (centre q).comp s.base
  let g := (fibreCone q).sec.comp s.base
  let h := (radius q).comp (ContinuousMap.prodMap (ContinuousMap.id I) s.total)
  let v : C((fibreCone p).total,(fibreCone q).total) :=
    ⟨Quot.lift (Sum.elim (Sum.elim f g) h) (by
      intro _ _ e
      cases e with
      | bottom a =>
        exact (show radius q (_,s.total a) = centre q (q (s.total a)) from
          Quot.sound (.bottom _)).trans (congrArg (centre q) (s.comm a))
      | top a =>
        exact (show radius q (_,s.total a) = (fibreCone q).sec (q (s.total a)) from
          Quot.sound (.top _)).trans (congrArg (fibreCone q).sec (s.comm a))),
      continuous_quot_lift _ ((f.continuous.sumElim g.continuous).sumElim h.continuous)⟩
  refine ⟨v,?_,fun _ => rfl⟩
  intro z
  obtain ⟨(x|x)|⟨t,a⟩,rfl⟩ := Quot.exists_rep z
  · rfl
  · rfl
  · exact s.comm a

lemma disk_natural (s : Square p q) (l : ℕ) (z : (family p l).total) :
    iterMap s.map l (diskInput p l z) = diskInput q l (((cone s).iterate l).val z) := by
  induction l with
  | zero =>
    obtain ⟨(x|x)|⟨t,a⟩,rfl⟩ := Quot.exists_rep z <;> rfl
  | succ l ih =>
    revert z
    apply lat_ind
    · intro x
      erw [OverMap.sec,diskInput_sec,diskInput_sec,BasedMap.point_eq]
    · intro t z
      change iterMap _ (l+1) (diskInput p (l+1) ((family p l).latitude (t,z))) =
        diskInput q (l+1) ((family q l).latitude (t,((cone s).iterate l).val z))
      rw [diskInput_lat,diskInput_lat,← ih]
      rfl

abbrev raw (p : C(U,X)) (l m : ℕ) := stage (family p l) m
abbrev model (p : C(U,X)) (l m : ℕ) := iter (iter (space p) l) m
abbrev act (s : Square p q) (l m : ℕ) := ((cone s).iterate l).iterate m
abbrev post (s : Square p q) (l m : ℕ) := iterMap (iterMap s.map l) m
abbrev point (p : C(U,X)) (l m : ℕ) := stableInput p l (reduction (family p l)) m

lemma natural (s : Square p q) (l m : ℕ) (z : (raw p l m).total) :
    post s l m (point p l m z) = point q l m ((act s l m).val z) := by
  induction m with
  | zero => exact disk_natural s l z
  | succ m ih =>
    obtain ⟨t,z,rfl⟩ := CollapseComparison.Column.latSurj (raw p l m) z
    change post s l (m+1) (point p l (m+1) ((raw p l m).latitude (t,z))) =
      point q l (m+1) ((raw q l m).latitude (t,(act s l m).val z))
    unfold point
    rw [stableInput_lat,stableInput_lat]
    exact congrArg (suspMk _ t) (ih z)

def coordinate (p : C(U,X)) (l m : ℕ) :
    CollapseOrientationSpec.Frame (model p l m) (raw p l m).reduced :=
  let r := reduction (family p l)
  let a := ((CollapseOrientation.target p).stable l).frame m
  ⟨a.e.trans (r.e m).symm,(r.e m).symm_apply_eq.mpr (a.base.trans (r.based m).symm)⟩

lemma coordinate_apply (l m : ℕ) (z : (raw p l m).total) :
    (coordinate p l m).e (point p l m z) = (raw p l m).collapse z :=
  (coordinate p l m).e.apply_symm_apply _

lemma point_ind (l m : ℕ) {B : model p l m → Prop} (b : B (model p l m).point)
    (h : ∀ z, B (point p l m z)) (x) : B x := by
  obtain ⟨y,rfl⟩ := (coordinate p l m).e.symm.surjective x
  induction y using ThomFamilies.sectionInd (raw p l m) with
  | pt =>
    rw [(coordinate p l m).e.symm_apply_eq.mpr (coordinate p l m).base.symm]
    exact b
  | mk z => exact h z

variable {D E : Sectioned X}

lemma lift_left (O : Operations.{u}) (v : Maps D E) (w : Maps E D)
    (h : ∀ z, w.map (v.map z) = z) (m : ℕ) :
    ∀ z, (O.liftMap w m).map ((O.liftMap v m).map z) = z := by
  induction m with
  | zero => rw [O.start,O.start]; exact h
  | succ m ih =>
    intro z
    obtain ⟨t,y,rfl⟩ := CollapseComparison.Column.latSurj (stage D m) z
    erw [O.step,O.step,ih]

def add (O : Operations.{u}) (p : C(U,X)) (l m : ℕ) :
    Maps (raw p l m) (domain p l m) :=
  O.liftMap (O.liftMap (CollapseComparison.Column.addUnit (fibreCone p)) l) m

variable [T2Space X] [LocallyCompactSpace Y]

def showOver (O : Operations.{u}) (p : C(U,X)) (f : C(Y,X)) (l m : ℕ) :
    Maps (raw (pull p f) l m) (rebase f (domain p l m)) :=
  (((coneChange p f).iterate l).iterate m).forget.read (rebaseChange f (domain p l m))
    (add O p l m)

lemma showOver_val (O : Operations.{u}) (p : C(U,X)) (f : C(Y,X)) (l m : ℕ)
    (z : (raw (pull p f) l m).total) :
    ((showOver O p f l m).map z).val =
       ((raw (pull p f) l m).proj z,
        (add O p l m).map ((((coneChange p f).iterate l).iterate m).down z)) := rfl


variable {Z : TopCat.{u}} [LocallyCompactSpace Z] {f : C(Y,X)} {g : C(Z,X)}

lemma down_iter {B : Sectioned Y} {C : Sectioned Z} {b : C(Y,Z)}
    (s : OverMap b B C) (c : Change f D B) (d : Change g D C)
    (h : ∀ z, d.down (s.val z) = c.down z) (m : ℕ) (z : (stage B m).total) :
    (d.iterate m).down ((s.iterate m).val z) = (c.iterate m).down z := by
  induction m with
  | zero => exact h z
  | succ m ih =>
    obtain ⟨t,y,rfl⟩ := CollapseComparison.Column.latSurj (stage B m) z
    exact congrArg (fun w => (stage D m).latitude (t,w)) (ih y)

lemma down_change (p : C(U,X)) (b : C(Y,Z)) (e : g.comp b = f) (l m : ℕ)
    (z : (raw (pull p f) l m).total) :
    (((coneChange p g).iterate l).iterate m).down ((act (Double.change p b e) l m).val z) =
      (((coneChange p f).iterate l).iterate m).down z := by
  subst f
  apply down_iter
  apply down_iter
  intro v
  obtain ⟨(x|x)|⟨t,a⟩,rfl⟩ := Quot.exists_rep v <;> rfl

variable {W : BasedSpace.{u}}

def evaluate (O : Operations.{u}) (p : C(U,X)) (f : C(Y,X)) (l m : ℕ)
    (v : C((rebase f (domain p l m)).total,W))
    (h : ∀ y, v ((rebase f (domain p l m)).sec y) = W.point) :
    BasedMap (model (pull p f) l m) W :=
  (ThomFamilies.descend (raw (pull p f) l m) (U := W)
    (v.comp (showOver O p f l m).map)
    (fun y => (congrArg v ((showOver O p f l m).based y)).trans (h y))).comp
    (coordinate _ l m).map

lemma evaluate_point (O : Operations.{u}) (p : C(U,X)) (f : C(Y,X)) (l m : ℕ)
    (v : C((rebase f (domain p l m)).total,W))
    (h : ∀ y, v ((rebase f (domain p l m)).sec y) = W.point)
    (z : (raw (pull p f) l m).total) :
    evaluate O p f l m v h (point _ l m z) = v ((showOver O p f l m).map z) := by
  unfold evaluate
  generalize hd : ThomFamilies.descend _ _ _ = d
  change d ((coordinate _ l m).e (point _ l m z)) = _
  rw [coordinate_apply,← hd]
  rfl

lemma evaluate_change (O : Operations.{u}) (p : C(U,X)) (b : C(Y,Z)) (e : g.comp b = f)
    (l m : ℕ) (v : C((rebase g (domain p l m)).total,W))
    (h : ∀ y, v ((rebase g (domain p l m)).sec y) = W.point)
    (z : (raw (pull p f) l m).total) :
    ∃ h', evaluate O p g l m v h
      (post (Double.change p b e) l m (point _ l m z)) =
      v ⟨(b ((raw (pull p f) l m).proj z),((showOver O p f l m).map z).val.2),h'⟩ := by
  rw [natural,evaluate_point]
  let y := (showOver O p g l m).map ((act (Double.change p b e) l m).val z)
  have he : y.val = (b ((raw (pull p f) l m).proj z),((showOver O p f l m).map z).val.2) :=
    Prod.ext ((act (Double.change p b e) l m).proj z)
      (congrArg (add O p l m).map (down_change p b e l m z))
  exact ⟨he ▸ y.property,congrArg v (Subtype.ext he)⟩

end Display

namespace Double
open ProductSpec RectangleSpec P202Specs.CellularChains
variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}

lemma chart_away {b c : Rect X n} (hne : b ≠ c)
    {g : referenceDiskPair n ⟶ ProductSpec.layer X n} (hg : Chart b g)
    (s : (referenceDiskPair n).space) : g.map s ∉ locus c := by
  intro h
  have hs : ‖s.down.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using s.down.property
  rcases hs.lt_or_eq with hs|hs
  · have ha : (g.map s).val ∈ @openCell (X × X) _ (Product.cells X) n c := by
      rw [Product.open_eq]
      exact h
    have hb : (g.map s).val ∈ @openCell (X × X) _ (Product.cells X) n b :=
      ⟨Product.inside s.down hs,(hg s).symm⟩
    exact Set.disjoint_left.mp (Product.disjointCells (X := X)
      (Set.mem_univ ⟨n,b⟩) (Set.mem_univ ⟨n,c⟩)
      (fun eq => hne (by simpa using eq))) hb ha
  exact off_seam c h (g.mapsTo hs)

local instance t2Globe (j : ℕ) : T2Space (base (referenceDiskPair.{u} j)) := Globe.hausdorff j
local instance compactGlobe (j : ℕ) : CompactSpace (base (referenceDiskPair.{u} j)) :=
  ThomFamilies.Radial.compactBase _ (finiteDisk j)

variable [Finite (Σ j,Cell X j)]
local instance t2Double (X : TopCat.{u}) [CWStructure X] [Finite (Σ j,Cell X j)] (j : ℕ) :
    T2Space (base (ProductSpec.layer X j)) := by
  obtain ⟨c,_⟩ := rectangles X j
  exact c.hausdorff
local instance compactDouble (X : TopCat.{u}) [CWStructure X] [Finite (Σ j,Cell X j)] (j : ℕ) :
    CompactSpace (base (ProductSpec.layer X j)) :=
  ThomFamilies.Radial.compactBase _ (rectangles X j)

variable {A : RectangleModel G r i} {m : ℕ} {e : r.toNat + ((n:ℤ)-r).toNat = n}
  {u : CellAt X r.toNat} {t : CellAt X ((n:ℤ)-r).toNat}

def Reading.sphereMap (H : Reading A m e u t) :
    BasedMap (Display.model (pull p (first X n)) l ((-i).toNat+m)) (pointed (S n k l i m)) :=
  Display.evaluate G.O p (first X n) l ((-i).toNat+m) H.val H.axis

abbrev diskFirst (g : referenceDiskPair n ⟶ ProductSpec.layer X n) :=
  ((front X n).comp g.map.hom).comp (fold (referenceDiskPair n))

omit [Finite (Σ j,Cell X j)] in
lemma diskFirst_eq (g : referenceDiskPair n ⟶ ProductSpec.layer X n) :
    (first X n).comp (map g) = diskFirst g := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨j,z,rfl⟩ := exists_side _ x
  rfl

lemma Reading.other (H : Reading A m e u t) {b : Rect X n} (hne : b ≠ rect e u t)
    {g : referenceDiskPair n ⟶ ProductSpec.layer X n} (hg : Chart b g)
    (x : Display.model (pull p (diskFirst g)) l ((-i).toNat+m)) :
    H.sphereMap (Display.post (change p (map g) (diskFirst_eq g)) l ((-i).toNat+m) x) =
      (pointed (S n k l i m)).point := by
  induction x using Display.point_ind with
  | b => rw [BasedMap.point_eq,BasedMap.point_eq]
  | h z =>
    obtain ⟨h,he⟩ := Display.evaluate_change (W := pointed (S n k l i m)) G.O p
      (map g) (diskFirst_eq g) l ((-i).toNat+m) H.val H.axis z
    refine he.trans ?_
    clear he
    revert h
    obtain ⟨j,s,hs⟩ := exists_side _ ((Display.raw (pull p (diskFirst g)) l ((-i).toNat+m)).proj z)
    rw [← hs]
    intro h
    cases j
    · exact H.back (g.map s) _ h
    · exact H.away (g.map s) _ h (chart_away hne hg s)


lemma Reading.selected (H : Reading A m e u t)
    {g : referenceDiskPair n ⟶ ProductSpec.layer X n} (hg : Chart (rect e u t) g)
    (z : (Display.raw (pull p (diskFirst g)) l ((-i).toNat+m)).total)
    (s : (referenceDiskPair n).space) (j : Bool)
    (hz : (Display.raw (pull p (diskFirst g)) l ((-i).toNat+m)).proj z =
      side (referenceDiskPair n) j s) :
    let y := ((Display.showOver G.O p (diskFirst g) l ((-i).toNat+m)).map z).val.2
    ∃ h, H.sphereMap (Display.post (change p (map g) (diskFirst_eq g)) l ((-i).toNat+m)
        (Display.point _ l ((-i).toNat+m) z)) =
      if j then (packedDisk A e m).pair (s,(A.ref m).read.map
        ((A.input m u).get (coordinates e s).1 y h))
      else (S n k l i m).sec .unit := by
  intro y
  obtain ⟨h,he⟩ := Display.evaluate_change (W := pointed (S n k l i m)) G.O p
    (map g) (diskFirst_eq g) l ((-i).toNat+m) H.val H.axis z
  have hy : chart _ u (coordinates e s).1 = (domain p l ((-i).toNat+m)).proj y :=
    (congrArg Prod.fst (hg s).symm).trans
      ((congrArg (diskFirst g) hz.symm).trans
        ((Display.showOver G.O p (diskFirst g) l ((-i).toNat+m)).map z).property)
  refine ⟨hy,he.trans ?_⟩
  clear he
  revert h
  rw [hz]
  intro h
  cases j
  · exact H.back (g.map s) _ h
  · exact (H.atDisk (g.map s) _ h s (hg s).symm).choose_spec
end Double

namespace Display
open RectangleSpec FibreEvaluation.ReductionMaps
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j,Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)

local instance : CompactSpace (sk X n) := Encoding.compactSkeleton X n
local instance : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))

lemma showOver_remove (m : ℕ) (z : (stage (liftSource p l n) m).total) :
    (showOver G.O p (CollapseComparison.inclusion X n) l m).map ((removeParameter G m).map z) =
      changedInput (CollapseComparison.inclusion X n) (source p l unitParam) m z := by
  let b := ((coneChange p (CollapseComparison.inclusion X n)).iterate l).iterate m
  have h : b.down ((removeParameter G m).map z) = (overSkeleton G m).val z :=
    (overSkeleton G m).read_down b (ident _) z
  apply Subtype.ext
  refine Prod.ext ((removeParameter G m).over z) ((congrArg (add G.O p l m).map h).trans ?_)
  exact lift_left G.O _ _ (lift_left G.O G.model.lift.removeUnit _
    (Column.unitLeft _ G.model.lift.unit) l) m
    (((rebaseChange (CollapseComparison.inclusion X n) (source p l unitParam)).forget.iterate m).val z)

lemma onSkeleton_apply (m : ℕ) (z : (stage (liftSource p l n) m).total) :
    onSkeleton G m (G.model.lift.reduction.e m ((stage (liftSource p l n) m).collapse z)) =
      point (pull p (CollapseComparison.inclusion X n)) l m ((removeParameter G m).map z) := by
  let Q := pull p (CollapseComparison.inclusion X n)
  let B := (((CollapseOrientation.target Q).stable l).frame m).e.symm
  exact congrArg B (conjugate_apply G.model.lift.reduction (reduction _) m (removeParameter G m) ((stage (liftSource p l n) m).collapse z))

end Display

namespace Display
open scoped unitInterval
open RectangleSpec
variable {X Y U : TopCat.{u}} {p : C(U,X)} {f g : C(Y,X)}

lemma over_cont {D : Sectioned Y} {E : Sectioned X} {b : I → C(Y,X)}
    (a : ∀ t, OverMap (b t) D E) (hb : Continuous fun z : I × Y => b z.1 z.2)
    (ha : Continuous fun z : I × D.total => (a z.1).val z.2) (m : ℕ) :
    Continuous fun z : I × (stage D m).total => ((a z.1).iterate m).val z.2 := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    apply (isQuotientMap_quot_mk (r := (stage D m).SuspRel)).continuous_lift_prod_right
    have h₁ := (stage E m).suspend.sec.continuous.comp hb
    have h₂ : Continuous fun z : I × I × (stage D m).total =>
        (stage E m).latitude (z.2.1,((a z.1).iterate m).val z.2.2) :=
      (stage E m).latitude.continuous.comp (continuous_snd.fst.prodMk
        (ih.comp (continuous_fst.prodMk continuous_snd.snd)))
    apply ((continuous_sumElim.2 ⟨h₁,h₂⟩).comp Homeomorph.prodSumDistrib.continuous).congr
    rintro ⟨h,x|⟨t,z⟩⟩ <;> rfl

lemma cone_cont {V : TopCat.{u}} {q : C(V,Y)} (s : I → Square q p)
    (hb : Continuous fun z : I × Y => (s z.1).base z.2)
    (ha : Continuous fun z : I × V => (s z.1).total z.2) :
    Continuous fun z : I × (fibreCone q).total => (cone (s z.1)).val z.2 := by
  apply (isQuotientMap_quot_mk (r := FibreConeRel q)).continuous_lift_prod_right
  have h₁ := (centre p).continuous.comp hb
  have h₂ := (fibreCone p).sec.continuous.comp hb
  have h₃ : Continuous fun z : I × I × V => radius p (z.2.1,(s z.1).total z.2.2) :=
    (radius p).continuous.comp (continuous_snd.fst.prodMk
      (ha.comp (continuous_fst.prodMk continuous_snd.snd)))
  have h₄ := (continuous_sumElim.2 ⟨h₁,h₂⟩).comp Homeomorph.prodSumDistrib.continuous
  apply ((continuous_sumElim.2 ⟨h₄,h₃⟩).comp Homeomorph.prodSumDistrib.continuous).congr
  rintro ⟨h,(x|x)|⟨t,z⟩⟩ <;> rfl

lemma iter_eq {D : Sectioned Y} {E : Sectioned X} {b c : C(Y,X)}
    (a : OverMap b D E) (d : OverMap c D E)
    (h : ∀ z, a.val z = d.val z) (m : ℕ) (z : (stage D m).total) :
    (a.iterate m).val z = (d.iterate m).val z := by
  induction m with
  | zero => exact h z
  | succ m ih =>
    obtain ⟨t,y,rfl⟩ := CollapseComparison.Column.latSurj (stage D m) z
    exact congrArg (fun w => (stage E m).latitude (t,w)) (ih y)

lemma iter_comp {Z : TopCat.{u}} {D : Sectioned Y} {E : Sectioned X} {F : Sectioned Z}
    {b : C(Y,Z)} {c : C(Z,X)} {d : C(Y,X)}
    (a : OverMap b D F) (v : OverMap c F E) (w : OverMap d D E)
    (h : ∀ z, w.val z = v.val (a.val z)) (m : ℕ) (z : (stage D m).total) :
    (w.iterate m).val z = (v.iterate m).val ((a.iterate m).val z) := by
  induction m with
  | zero => exact h z
  | succ m ih =>
    obtain ⟨t,y,rfl⟩ := CollapseComparison.Column.latSurj (stage D m) z
    exact congrArg (fun w => (stage E m).latitude (t,w)) (ih y)

variable [T2Space X] [LocallyCompactSpace Y]
lemma forget_iter {D : Sectioned Y} {E : Sectioned X} (a : Change f E D)
    (m : ℕ) (z : (stage D m).total) :
    (a.forget.iterate m).val z = (a.iterate m).down z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨t,y,rfl⟩ := CollapseComparison.Column.latSurj (stage D m) z
    exact congrArg (fun w => (stage E m).latitude (t,w)) (ih y)

lemma forget_raw (p : C(U,X)) (f : C(Y,X)) (l m : ℕ) (z : (raw (pull p f) l m).total) :
    (((coneChange p f).forget.iterate l).iterate m).val z =
      (((coneChange p f).iterate l).iterate m).down z :=
  (iter_eq _ ((coneChange p f).iterate l).forget (forget_iter _ l) m z).trans (forget_iter _ m z)


lemma run_path (O : Operations.{u}) {K : f.Homotopy g}
    {s : Square (pull p f) (pull p g)} (hs : ThomFamilies.Change.Along K s) (l m : ℕ) :
    ∃ L : C(I × (raw (pull p f) l m).total,(domain p l m).total),
      (∀ z, L (0,z) = ((showOver O p f l m).map z).val.2) ∧
      (∀ z, L (1,z) = ((showOver O p g l m).map ((act s l m).val z)).val.2) ∧
      (∀ i z, (domain p l m).proj (L (i,z)) = K (i,(raw (pull p f) l m).proj z)) ∧
      ∀ i y, L (i,(raw (pull p f) l m).sec y) = (domain p l m).sec (K (i,y)) := by
  obtain ⟨hb,L,h₀,hL,h₁⟩ := hs
  let v : I → Square (pull p f) p := fun t =>
    { base := ⟨fun y => K (t,y), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
      total := ⟨fun z => L (t,z), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
      comm := hL t }
  have hc := over_cont (fun t => (cone (v t)).iterate l) K.continuous
    (over_cont (fun t => cone (v t)) K.continuous (cone_cont v K.continuous L.continuous) l) m
  let a := add O p l m
  refine ⟨a.map.comp ⟨_,hc⟩,?_,?_,?_,?_⟩
  · intro z
    apply congrArg a.map
    refine Eq.trans ?_ (forget_raw p f l m z)
    apply iter_eq
    apply iter_eq
    intro x
    obtain ⟨(y|y)|⟨t,b⟩,rfl⟩ := Quot.exists_rep x
    · exact congrArg (centre p) (K.apply_zero y)
    · exact congrArg (fibreCone p).sec (K.apply_zero y)
    · exact congrArg (fun z => radius p (t,z)) (h₀ b)
  · intro z
    apply congrArg a.map
    refine Eq.trans ?_ (forget_raw p g l m ((act s l m).val z))
    apply iter_comp
    apply iter_comp
    intro x
    obtain ⟨(y|y)|⟨t,b⟩,rfl⟩ := Quot.exists_rep x
    · exact congrArg (centre p) ((K.apply_one y).trans (congrArg g (DFunLike.congr_fun hb y).symm))
    · exact congrArg (fibreCone p).sec ((K.apply_one y).trans (congrArg g (DFunLike.congr_fun hb y).symm))
    · exact congrArg (fun z => radius p (t,z)) (h₁ b)
  · intro i z
    exact (a.over _).trans ((act (v i) l m).proj z)
  · intro i y
    exact (congrArg a.map ((act (v i) l m).sec y)).trans (a.based _)


variable (O : Operations.{u}) (p : C(U,X)) (f : C(Y,X)) (l m : ℕ)
  (v : Maps (tensor (fibreCone p) unitParam) (fibreCone p))
  (hv : ∀ z, v.map (pair _ unitParam (.inl .unit,z)) = z)

def remove : Maps (domain p l m) (raw p l m) := O.liftMap (O.liftMap v l) m

def hideOver : Maps (rebase f (domain p l m)) (raw (pull p f) l m) :=
  (rebaseChange f (domain p l m)).forget.read (((coneChange p f).iterate l).iterate m)
    (remove O p l m v)

include hv in
lemma show_hide (z : (rebase f (domain p l m)).total) :
    (showOver O p f l m).map ((hideOver O p f l m v).map z) = z := by
  let b := ((coneChange p f).iterate l).iterate m
  have h : b.down ((hideOver O p f l m v).map z) = (remove O p l m v).map z.val.2 :=
    (rebaseChange f (domain p l m)).forget.read_down b _ z
  apply Subtype.ext
  refine Prod.ext ((hideOver O p f l m v).over z) ((congrArg (add O p l m).map h).trans ?_)
  exact lift_left O _ _ (lift_left O v _ (Column.unitLeft v hv) l) m z.val.2

include hv in
lemma hide_show (z : (raw (pull p f) l m).total) :
    (hideOver O p f l m v).map ((showOver O p f l m).map z) = z := by
  let b := ((coneChange p f).iterate l).iterate m
  apply b.inject
  · exact ((hideOver O p f l m v).over _).trans ((showOver O p f l m).over z)
  · refine ((rebaseChange f (domain p l m)).forget.read_down b (remove O p l m v)
      ((showOver O p f l m).map z)).trans ?_
    exact lift_left O _ _ (lift_left O (Column.addUnit _) v hv l) m (b.down z)

include hv in
lemma along_leg {K : f.Homotopy g} {s : Square (pull p f) (pull p g)}
    (hs : ThomFamilies.Change.Along K s) :
    ∃ B : Leg (domain p l m) K, ∀ z, B.finish.map ((showOver O p f l m).map z) =
      (showOver O p g l m).map ((act s l m).val z) := by
  obtain ⟨L,h₀,h₁,hL,hsec⟩ := run_path O hs l m
  let w := hideOver O p f l m v
  let B : Leg (domain p l m) K :=
    { run := L.comp (ContinuousMap.prodMap (.id I) w.map)
      start := fun z => (h₀ _).trans (congrArg (fun x : (rebase f (domain p l m)).total =>
        x.val.2) (show_hide O p f l m v hv z))
      along := fun i z => (hL _ _).trans (congrArg (fun x => K (i,x)) (w.over z))
      axis := fun i y => (congrArg (fun x => L (i,x)) (w.based y)).trans (hsec i y) }
  refine ⟨B,fun z => Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact ((DFunLike.congr_fun hs.1 _).symm.trans ((act s l m).proj z).symm)
  · exact (congrArg (fun x => L (1,x)) (hide_show O p f l m v hv z)).trans (h₁ z)

end Display

namespace Display
open scoped unitInterval
open RectangleSpec
variable {X Y U : TopCat.{u}} {p : C(U,X)} {f g : C(Y,X)}
  {W : BasedSpace.{u}} {l m : ℕ}

lemma push_run {a b : BasedMap (model p l m) W}
    (L : C(I × (raw p l m).total,W))
    (h₀ : ∀ z, L (0,z) = a (point p l m z))
    (h₁ : ∀ z, L (1,z) = b (point p l m z))
    (hs : ∀ i x, L (i,(raw p l m).sec x) = W.point) (d : ℤ) :
    push a d = push b d := by
  let D := raw p l m
  let v (i : I) := ThomFamilies.descend D (U := W)
    (L.comp ⟨fun z => (i,z),continuous_const.prodMk continuous_id⟩) (hs i)
  have hc : Continuous fun z : I × D.reduced => v z.1 z.2 := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    have h : Continuous fun _ : I × (PUnit : Type u) => W.point := continuous_const
    apply ((continuous_sumElim.2 ⟨L.continuous,h⟩).comp Homeomorph.prodSumDistrib.continuous).congr
    rintro ⟨i,z|z⟩ <;> rfl
  let H : C(I × model p l m,W) :=
    ⟨fun z => v z.1 ((coordinate p l m).e z.2),
      hc.comp (continuous_fst.prodMk ((coordinate p l m).e.continuous.comp continuous_snd))⟩
  have endpt (i : I) (w : BasedMap (model p l m) W)
      (h : ∀ z, L (i,z) = w (point p l m z)) (x) : H (i,x) = w x := by
    change v i ((coordinate p l m).e x) = w x
    induction x using point_ind with
    | b => rw [(coordinate p l m).base,BasedMap.point_eq,BasedMap.point_eq]
    | h z => rw [coordinate_apply]; exact h z
  apply ThomLocalComparison.pushHomotopic
  refine ⟨⟨⟨H,endpt 0 a h₀,endpt 1 b h₁⟩,?_⟩⟩
  rintro i x (rfl : x = (model p l m).point)
  change v i ((coordinate p l m).e (model p l m).point) = a _
  rw [(coordinate p l m).base,BasedMap.point_eq,BasedMap.point_eq]

variable [T2Space X] [LocallyCompactSpace Y]
lemma along_push (O : Operations.{u})
    (v : Maps (tensor (fibreCone p) unitParam) (fibreCone p))
    (hv : ∀ z, v.map (pair _ unitParam (.inl .unit,z)) = z)
    {K : f.Homotopy g} {s : Square (pull p f) (pull p g)}
    (hs : ThomFamilies.Change.Along K s) (h : Mobile (domain p l m))
    (A : Leg (domain p l m) K)
    (w : C((rebase g (domain p l m)).total,W))
    (hw : ∀ x, w ((rebase g (domain p l m)).sec x) = W.point)
    (a : BasedMap (model (pull p f) l m) W) (b : BasedMap (model (pull p g) l m) W)
    (ha : ∀ z, a (point _ l m z) = w (A.finish.map ((showOver O p f l m).map z)))
    (hb : ∀ z, b (point _ l m z) = w ((showOver O p g l m).map z)) (d : ℤ) :
    push a d = push (post s l m) d ≫ push b d := by
  obtain ⟨B,hB⟩ := along_leg O p f l m v hv hs
  obtain ⟨L,h₀,h₁,_,hsec,_⟩ := uniqueLeg h A B
  rw [← CollapseOrientation.compPush]
  let u := showOver O p f l m
  apply push_run (w.comp (L.comp (ContinuousMap.prodMap (.id I) u.map)))
  · intro z
    exact (congrArg w (h₀ _)).trans (ha z).symm
  · intro z
    exact (congrArg w ((h₁ _).trans (hB z))).trans
      ((hb _).symm.trans (congrArg b (natural s l m z).symm))
  · intro i y
    exact (congrArg w ((congrArg (fun z => L (i,z)) (u.based y)).trans
      (hsec i y))).trans (hw y)

end Display

namespace Double
open ProductSpec RectangleSpec
attribute [local instance] t2Double compactDouble
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j,Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}
  {A : RectangleModel G r i} {m : ℕ} {e : r.toNat + ((n:ℤ)-r).toNat = n}
  {u : CellAt X r.toNat} {t : CellAt X ((n:ℤ)-r).toNat}
  {F : C(sk X n,(ProductSpec.layer X n).space)}
  (H : Reading A m e u t) (hF : Lifted G.model.d₁ G.model.d₂ F)
local instance : CompactSpace (sk X n) := Encoding.compactSkeleton X n
local instance : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))

abbrev initial (G : Geometric p q k l n a) (i : ℤ) (m : ℕ) :=
  rebase G.model.d₂ (domain p l ((-i).toNat+m))

def Reading.entered (j : Bool) : C((initial G i m).total,pointed (S n k l i m)) :=
  H.val.comp ⟨fun z => ⟨(enter F j z.val.1,z.val.2),
    (DFunLike.congr_fun (enter_eq hF j) z.val.1).trans z.property⟩,
    (((enter F j).continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩

omit [Finite (Σ j,Cell X j)] in
lemma Reading.entered_axis (j : Bool) (x : sk X n) :
    H.entered hF j ((initial G i m).sec x) = (pointed (S n k l i m)).point := by
  refine Eq.trans ?_ (H.axis (enter F j x))
  apply congrArg H.val
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact congrArg (domain p l ((-i).toNat+m)).sec (DFunLike.congr_fun (enter_eq hF j) x).symm

lemma Reading.side_apply (j : Bool)
    (z : (Display.raw (pull p G.model.d₂) l ((-i).toNat+m)).total) :
    H.sphereMap (Display.post (change p (enter F j) (enter_eq hF j)) l ((-i).toNat+m)
        (Display.point _ l ((-i).toNat+m) z)) =
      H.entered hF j ((Display.showOver G.O p G.model.d₂ l ((-i).toNat+m)).map z) := by
  obtain ⟨_,he⟩ := Display.evaluate_change (W := pointed (S n k l i m)) G.O p
    (enter F j) (enter_eq hF j) l ((-i).toNat+m) H.val H.axis z
  exact he

lemma Reading.back_apply (x : Display.model (pull p G.model.d₂) l ((-i).toNat+m)) :
    H.sphereMap (Display.post (change p (enter F false) (enter_eq hF false)) l ((-i).toNat+m)
        x) = (pointed (S n k l i m)).point := by
  induction x using Display.point_ind with
  | b => rw [BasedMap.point_eq,BasedMap.point_eq]
  | h z =>
    rw [H.side_apply hF]
    exact H.back _ _ _

def forwardLeg (G : Geometric p q k l n a) (i : ℤ) (m : ℕ) :
    Leg (domain p l ((-i).toNat+m)) G.model.K :=
  let T := G.model.transport.run ((-i).toNat+m) (i.toNat+m)
  ⟨T.forward,T.start,T.along,T.axis⟩

lemma Reading.forward_push (hp : Spherical p k)
    {s : Square (pull p (CollapseComparison.inclusion X n)) (pull p G.model.d₂)}
    (hs : ThomFamilies.Change.Along G.model.K s) (d : ℤ) :
    let c := (-i).toNat+m
    let L := forwardLeg G i m
    let b := Display.evaluate (W := pointed (S n k l i m)) G.O p
      (CollapseComparison.inclusion X n) l c ((H.entered hF true).comp L.finish.map)
      (fun y => (congrArg (H.entered hF true) (L.finish.based y)).trans (H.entered_axis hF true y))
    push b d = push (Display.post s l c) d ≫
      push (Display.post (change p (enter F true) (enter_eq hF true)) l c) d ≫
      push H.sphereMap d := by
  intro c L b
  rw [← CollapseOrientation.compPush H.sphereMap]
  exact Display.along_push G.O G.model.lift.removeUnit G.model.lift.unit hs
    (Mobile.stage (sourceMobile hp.1 l) c) L (H.entered hF true) (H.entered_axis hF true)
    b _ (Display.evaluate_point _ _ _ _ _ _ _) (H.side_apply hF true) d


variable {f : Maps (LSource p l n i m) (M G i m u t)} (hf : incoming A u t f)
    {π : Maps (M G i m u t) (S n k l i m)}
    (hπ : ∀ Z y, π.map (tag (G := G) (r := r) (i := i) (m := m) u t Z y) = y)

include hf hπ in
lemma Reading.lift_apply (z : (Raw p l n i m).total) :
    π.map (f.map (liftAt G i m z)) =
      H.entered hF true ((forwardLeg G i m).finish.map
        (changedInput (CollapseComparison.inclusion X n) (source p l unitParam) ((-i).toNat+m) z)) := by
  rcases coverSheet (G := G) (i := i) (m := m) u t z with ho|⟨w,rfl⟩
  · refine ((congrArg π.map ((hf z).1 ho)).trans (π.based _)).trans ?_
    symm
    apply H.away (F ((Raw p l n i m).proj z))
    intro h
    apply ho
    have hx := hF ((Raw p l n i m).proj z)
    exact ⟨Set.mem_of_eq_of_mem (congrArg Prod.fst hx).symm h.1,
      Set.mem_of_eq_of_mem (congrArg Prod.snd hx).symm h.2⟩
  · let Z := w.val.1
    let x := (Raw p l n i m).proj w.val.2
    obtain ⟨h,he⟩ := (hf w.val.2).2 Z w.property
    refine ((congrArg π.map he).trans (hπ _ _)).trans ?_
    obtain ⟨s,hs⟩ := (coordinates e).surjective Z.val.2
    have hx : parametrization (rect e u t) s.down = (F x).val := by
      rw [coord_chart,hs,hF,← Z.property.1,← Z.property.2]
      rw [show Z.val.1 = x from w.property]
    symm
    refine (H.atDisk (F x) _ _ s hx).choose_spec.trans ?_
    rw [packedDisk_apply]
    clear he
    revert h
    rw [← hs]
    intro h
    rfl


include hf hπ in
lemma Reading.incoming_push (hp : Spherical p k)
    {s : Square (pull p (CollapseComparison.inclusion X n)) (pull p G.model.d₂)}
    (hs : ThomFamilies.Change.Along G.model.K s) (d : ℤ) :
    let c := (-i).toNat+m
    push (underlying (comp π f)) d = push (onSkeleton G c) d ≫
      push (Display.post s l c) d ≫
      push (Display.post (change p (enter F true) (enter_eq hF true)) l c) d ≫
      push H.sphereMap d := by
  intro c
  let L := forwardLeg G i m
  let b := Display.evaluate (W := pointed (S n k l i m)) G.O p
    (CollapseComparison.inclusion X n) l c ((H.entered hF true).comp L.finish.map)
    (fun y => (congrArg (H.entered hF true) (L.finish.based y)).trans (H.entered_axis hF true y))
  have he : underlying (comp π f) = b.comp (onSkeleton G c) := by
    apply BasedMap.ext
    intro x
    induction x using FibreEvaluation.ReductionMaps.reduced_ind G.model.lift.reduction c with
    | base => exact (underlying (comp π f)).point_eq.trans (b.comp (onSkeleton G c)).point_eq.symm
    | mk z =>
      change π.map (f.map (liftAt G i m z)) =
        b (onSkeleton G c (G.model.lift.reduction.e c ((stage (liftSource p l n) c).collapse z)))
      rw [Display.onSkeleton_apply]
      unfold b
      rw [Display.evaluate_point,Display.showOver_remove]
      exact H.lift_apply hF hf hπ z
  rw [he,CollapseOrientation.compPush]
  exact congrArg (fun u => push (onSkeleton G c) d ≫ u) (H.forward_push hF hp hs d)

end Double

namespace Double
open RectangleSpec ProductSpec P202Specs.CellularChains Set
open scoped Classical
attribute [local instance] t2Globe compactGlobe
variable {X U V : TopCat.{u}} [CWStructure X]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}
  (A : RectangleModel G r i) (m : ℕ) (e : r.toNat + ((n:ℤ)-r).toNat = n)


lemma pinch_exists :
    ∃ P : C(globe n × (normal k l ((-i).toNat+m)).total,(S n k l i m).total),
      ∀ j x z, P (side _ j x,z) =
        if j then (packedDisk A e m).pair (x,z) else (S n k l i m).sec .unit := by
  let D := referenceDiskPair.{u} n
  let Z := (normal.{u} k l ((-i).toNat+m)).total
  let b := (S n k l i m).sec .unit
  let g : C(globe n × Z,(S n k l i m).total) :=
    (packedDisk A e m).pair.comp (ContinuousMap.prodMap (fold D) (.id Z))
  let T (j : Bool) := (Prod.fst : globe n × Z → globe n) ⁻¹' range (side D j)
  have ht (j : Bool) : IsClosed (T j) := by
    let : CompactSpace D.space := inferInstanceAs (CompactSpace (disk.{u} n))
    exact (isCompact_range (side D j).continuous).isClosed.preimage continuous_fst
  let P (z : globe n × Z) := if z ∈ T true then g z else b
  have h (j : Bool) (x : D.space) (z : Z) : P (side D j x,z) =
        if j then (packedDisk A e m).pair (x,z) else b := by
    cases j
    · change P _ = b
      unfold P
      split
      · next h =>
          obtain ⟨y,hy⟩ := h
          obtain ⟨rfl,hx⟩ := (side_eq D true false y x).mp hy
          exact (packedDisk A e m).left _ ((DiskModel.rim_iff _ _).mpr
            (hx.resolve_left (by decide))) _
      · rfl
    · exact ite_eq_left (show (side D true x,z) ∈ T true from ⟨x,rfl⟩)
  refine ⟨⟨P,?_⟩,h⟩
  have cov : T true ∪ T false = univ := by
    apply eq_univ_of_forall
    rintro ⟨x,z⟩
    obtain ⟨j,y,rfl⟩ := exists_side D x
    cases j
    · exact .inr ⟨y,rfl⟩
    · exact .inl ⟨y,rfl⟩
  apply continuousOn_univ.mp
  rw [← cov]
  have hc : ContinuousOn P (T true) :=
    g.continuous.continuousOn.congr fun _ h => ite_eq_left h
  refine hc.union_of_isClosed (continuousOn_const (c := b) |>.congr ?_) (ht _) (ht _)
  rintro ⟨x,z⟩ ⟨y,hy⟩
  change side D false y = x at hy
  subst x
  exact h false y z

def pinch := (pinch_exists A m e).choose

lemma pinch_apply (j : Bool) (x : (referenceDiskPair n).space) (z) :
    pinch A m e (side _ j x,z) =
      if j then (packedDisk A e m).pair (x,z) else (S n k l i m).sec .unit :=
  (pinch_exists A m e).choose_spec j x z

def fixed : C(globe.{u} n,X) := .const _ A.base
abbrev fixedDomain := rebase (fixed A) (domain p l ((-i).toNat+m))

def atSite : C((fixedDomain A m).total,(site (domain p l ((-i).toNat+m)) A.base).total) :=
  ⟨fun z => ⟨(.unit,z.val.2),z.property⟩,
    (continuous_const.prodMk continuous_subtype_val.snd).subtype_mk _⟩

def fixedRead : C((fixedDomain A m).total,pointed (S n k l i m)) :=
  (pinch A m e).comp ((fixedDomain A m).proj.prodMk ((A.ref m).read.map.comp (atSite A m)))

lemma fixedAxis (x : globe n) :
    fixedRead A m e ((fixedDomain A m).sec x) = (pointed (S n k l i m)).point := by
  obtain ⟨j,y,rfl⟩ := exists_side _ x
  change pinch A m e (side _ j y, (A.ref m).read.map
    ((site (domain p l ((-i).toNat+m)) A.base).sec .unit)) = _
  rw [(A.ref m).read.based,pinch_apply]
  cases j
  · rfl
  · exact (packedDisk A e m).right y

def fixedMap : BasedMap (Display.model (pull p (fixed A)) l ((-i).toNat+m))
    (pointed (S n k l i m)) :=
  Display.evaluate G.O p (fixed A) l ((-i).toNat+m) (fixedRead A m e) (fixedAxis A m e)


variable {A m e} {u : CellAt X r.toNat} {t : CellAt X ((n:ℤ)-r).toNat}
  {g : referenceDiskPair n ⟶ ProductSpec.layer X n} (hg : Chart (rect e u t) g)

def diskPath (A : RectangleModel G r i) (hg : Chart (rect e u t) g) :
    ((front X n).comp g.map.hom).Homotopy (.const _ A.base) :=
  (((radial A.charts u).trans (constantPath (A.path u) _)).compContinuousMap
    (firstParameter e u t)).cast (front_chart e u t g hg).symm rfl

def chartLeg (A : RectangleModel G r i) (m : ℕ) (hg : Chart (rect e u t) g) :
    Leg (domain p l ((-i).toNat+m)) ((diskPath A hg).compContinuousMap (fold _)) := by
  let D := domain p l ((-i).toNat+m)
  let b := (firstParameter e u t).comp (fold _)
  let v : C((rebase (diskFirst g) D).total,(rebase (chart _ u) D).total) :=
    ⟨fun z => ⟨(b z.val.1,z.val.2),
      (DFunLike.congr_fun (front_chart e u t g hg) (fold _ z.val.1)).symm.trans z.property⟩,
      ((b.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
  let B := (A.input m u).read
  refine ⟨B.run.comp (ContinuousMap.prodMap (.id _) v),fun z => B.start (v z),
    fun j z => B.along j (v z),?_⟩
  intro j y
  have he : v ((rebase (diskFirst g) D).sec y) = (rebase (chart _ u) D).sec (b y) := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact congrArg D.sec (DFunLike.congr_fun (front_chart e u t g hg) (fold _ y))
  exact (congrArg (fun x => B.run (j,x)) he).trans (B.axis j (b y))

lemma chartLeg_value (A : RectangleModel G r i) (m : ℕ)
    (z : (rebase (diskFirst g) (domain p l ((-i).toNat+m))).total)
    (j : Bool) (x : (referenceDiskPair n).space) (hx : z.val.1 = side _ j x)
    (h : chart _ u (coordinates e x).1 = (domain p l ((-i).toNat+m)).proj z.val.2) :
    fixedRead A m e ((chartLeg A m hg).finish.map z) =
      if j then (packedDisk A e m).pair (x,(A.ref m).read.map
        ((A.input m u).get (coordinates e x).1 z.val.2 h))
      else (S n k l i m).sec .unit := by
  rcases z with ⟨⟨y,v⟩,hy⟩
  change y = _ at hx
  subst y
  exact pinch_apply A m e j x _

attribute [local instance] t2Double compactDouble
variable [Finite (Σ j,Cell X j)]

lemma Reading.chart_push (H : Reading A m e u t) (hp : Spherical p k)
    {s : Square (pull p (diskFirst g)) (pull p (fixed A))}
    (hs : ThomFamilies.Change.Along ((diskPath A hg).compContinuousMap (fold _)) s) (d : ℤ) :
    let c := (-i).toNat+m
    push (Display.post (change p (map g) (diskFirst_eq g)) l c) d ≫ push H.sphereMap d =
      push (Display.post s l c) d ≫ push (fixedMap A m e) d := by
  intro c
  rw [← CollapseOrientation.compPush]
  refine Display.along_push G.O G.model.lift.removeUnit G.model.lift.unit hs
    (Mobile.stage (sourceMobile hp.1 l) c) (chartLeg A m hg)
    (fixedRead A m e) (fixedAxis A m e) _ _ ?_
    (Display.evaluate_point _ _ _ _ _ _ _) d
  intro z
  obtain ⟨j,x,hx⟩ := exists_side _ ((Display.raw (pull p (diskFirst g)) l c).proj z)
  obtain ⟨h,he⟩ := H.selected hg z x j hx.symm
  exact he.trans (chartLeg_value hg A m _ j x hx.symm h).symm

end Double

namespace Double
open RectangleSpec ProductSpec P202Specs.CellularChains P202Specs.RelativeSingularChains
open HomologicalComplex ThomFamilies
open scoped Classical
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j,Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}
  {A : RectangleModel G r i} {m : ℕ} {e : r.toNat + ((n:ℤ)-r).toNat = n}
  {u : CellAt X r.toNat} {t : CellAt X ((n:ℤ)-r).toNat}

lemma read_vector {B : ModuleCat.{u} ℤ} (ω : ∀ j, DiskOrientation.{u} j) (a : Rect X n)
    (D : Rel X n ⟶ B) (y : B)
    (h : ∀ b : Rect X n, ∀ g, Chart b g → ∀ m : ℤ,
      D.hom ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map g (ω n m)) =
        Finsupp.single b m a • y) (x : Rel X n) :
    D.hom x = coords ω x a • y := by
  obtain ⟨E,hE,he⟩ := (productDiskCoordinates (X := X) n ω).1
  let M : (Rect X n →₀ ℤ) →ₗ[ℤ] B :=
    { toFun := fun x => x a • y
      map_add' := by intros; rw [Finsupp.add_apply,add_zsmul]
      map_smul' := by intros; rw [Finsupp.smul_apply,smul_eq_mul,mul_smul]; exact (int_smul_eq_zsmul (inferInstance : Module ℤ B) _ _).symm }
  have eq : D.hom.comp E.symm.toLinearMap = M := by
    apply Finsupp.lhom_ext
    intro b m
    obtain ⟨g,hg,hg'⟩ := hE b
    change D.hom (E.symm (Finsupp.single b m)) = Finsupp.single b m a • y
    rw [← hg',LinearEquiv.symm_apply_apply,h b g hg,hg']
  rw [he]
  exact (congrArg D.hom (E.symm_apply_apply x)).symm.trans (DFunLike.congr_fun eq (E x))

lemma push_vanish {B D E : BasedSpace.{u}} (v : BasedMap B D) (w : BasedMap D E)
    (h : ∀ z, w (v z) = E.point) (d : ℤ) : push v d ≫ push w d = 0 := by
  have e : w.comp v = .const _ _ := BasedMap.ext h
  rw [← CollapseOrientation.compPush,e]
  unfold ThomFamily.push
  rw [TOP05.Ordinary.push_const,homologyMap_zero]

variable [ConnectedSpace X] (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)

def common (A : RectangleModel G r i) (m : ℕ) (e : r.toNat + ((n:ℤ)-r).toNat = n)
    (ω : ∀ j, DiskOrientation.{u} j) :=
  let d := ((n+k+l : ℕ) : ℤ) + ((-i).toNat+m : ℕ)
  let P := bundle n z h p k hp op
  let g := ContinuousMap.const (referenceDiskPair.{u} n).space A.base
  (push (fixedMap A m e) d).hom ((pairLift C.thom P (finiteDisk n) g n l ((-i).toNat+m)).hom
    (ω n 1))

omit [ConnectedSpace X] in
lemma Reading.chart_zero (H : Reading A m e u t) {b : Rect X n} (hne : b ≠ rect e u t)
    {g : referenceDiskPair n ⟶ ProductSpec.layer X n} (hg : Chart b g) (d : ℤ) :
    push (Display.post (change p (map g) (diskFirst_eq g)) l ((-i).toNat+m)) d ≫
      push H.sphereMap d = 0 :=
  push_vanish _ _ (H.other hne hg) d


omit [ConnectedSpace X] in
lemma Reading.test (H : Reading A m e u t) (ω : ∀ j, DiskOrientation.{u} j)
    (b : Rect X n) (g : referenceDiskPair n ⟶ ProductSpec.layer X n) (hg : Chart b g) (j : ℤ) :
    let P := bundle n z h p k hp op
    let c := (-i).toNat+m
    let d := ((n+k+l : ℕ) : ℤ) + c
    let L := pairLift C.thom P (rectangles X n) (front X n) n l c
    (L ≫ push H.sphereMap d).hom ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map g (ω n j)) =
      Finsupp.single b j (rect e u t) • common z h hp op C A m e ω := by
  intro P c d L
  let B := (front X n).comp g.map.hom
  let D := pairLift C.thom P (finiteDisk n) B n l c
  let J := Display.post (change p (map g) (diskFirst_eq g)) l c
  have he : homologyMap (relativeMap TOP05.OrdinarySpec.sing g) (n : ℤ) ≫ L =
      D ≫ push J d :=
    pairLift_map C.thom P (finiteDisk n) (rectangles X n) (front X n) g n l c
  change (homologyMap (relativeMap TOP05.OrdinarySpec.sing g) (n : ℤ) ≫ L ≫
    push H.sphereMap d).hom (ω n j) = _
  rw [← Category.assoc,he,Category.assoc]
  by_cases hb : b = rect e u t
  · subst b
    obtain ⟨s,hs,eq⟩ := constant_model (A := referenceDiskPair n) C.thom P
      (finiteDisk n) B A.base (diskPath A hg)
    have hc : push J d ≫ push H.sphereMap d =
        push (Display.post s l c) d ≫ push (fixedMap A m e) d := H.chart_push hg hp hs d
    rw [hc,← Category.assoc]
    have hl : D ≫ push (Display.post s l c) d = pairLift C.thom P (finiteDisk n)
        (.const _ A.base) n l c := eq n l c
    rw [hl,Finsupp.single_eq_same]
    rw [show ω n j = j • ω n 1 by rw [← map_zsmul,smul_eq_mul,mul_one],map_zsmul]
    rfl
  · have hz : push J d ≫ push H.sphereMap d = 0 := H.chart_zero hb hg d
    rw [hz,Limits.comp_zero,Finsupp.single_eq_of_ne (Ne.symm hb),zero_smul]
    rfl


omit [ConnectedSpace X] in
lemma Reading.transport_value (H : Reading A m e u t)
    (ω : ∀ j, DiskOrientation.{u} j)
    (F : C(sk X n,(ProductSpec.layer X n).space)) (hF : Lifted G.model.d₁ G.model.d₂ F)
    (w : R (Display.model (pull p G.model.d₂) l ((-i).toNat+m))
      (((n+k+l : ℕ) : ℤ) + ((-i).toNat+m : ℕ))) :
    let c := (-i).toNat+m
    let d := ((n+k+l : ℕ) : ℤ) + c
    let B := bundle n z h p k hp op
    let P := reindex B (finiteSkeleton X n) G.model.d₂
    let J := Display.post (change p (enter F true) (enter_eq hF true)) l c
    (push J d ≫ push H.sphereMap d).hom w =
      coords ω ((rectangleImage F).hom ((readThom C.thom P n l c).hom w)) (rect e u t) •
        common z h hp op C A m e ω := by
  intro c d B P J
  let Q := reindex B (rectangles X n) (first X n)
  let L := pairLift C.thom B (rectangles X n) (front X n) n l c
  let x := (rectangleImage F).hom ((readThom C.thom P n l c).hom w)
  let j (b : Bool) := change p (enter F b) (enter_eq hF b)
  have eq : readThom C.thom P n l c ≫ rectangleImage F ≫ L =
      send (P := P) (Q := Q) (j true) n l c - send (P := P) (Q := Q) (j false) n l c :=
    lifted_project (P := P) (Q := Q) (A := ProductSpec.layer X n) C.thom _ _
      (on_seam _ true false) (TopCat.ofHom F) (j true) (j false)
      (positive_change B (finiteSkeleton X n) (rectangles X n) _ (enter_eq hF true))
      (positive_change B (finiteSkeleton X n) (rectangles X n) _ (enter_eq hF false)) rfl rfl n l c
  have hz : send (P := P) (Q := Q) (j false) n l c ≫ push H.sphereMap d = 0 :=
    push_vanish _ _ (H.back_apply hF) d
  have ht := congrArg (fun u => u ≫ push H.sphereMap d) eq
  simp only [Category.assoc,Preadditive.sub_comp,hz,sub_zero] at ht
  refine Eq.trans ?_ (read_vector ω (rect e u t) (L ≫ push H.sphereMap d)
    (common z h hp op C A m e ω) (H.test z h hp op C ω) x)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ht.symm) w


/-- The incoming map has one common value per bidegree and height, multiplied by
the ordinary product coefficient. This does not yet assert primitivity. -/
lemma incoming_value (A : RectangleModel G r i) (e : r.toNat + ((n:ℤ)-r).toNat = n)
    (ω : ∀ j, DiskOrientation.{u} j)
    {f : Maps (LSource p l n i m) (M G i m u t)} (hf : incoming A u t f)
    {π : Maps (M G i m u t) (S n k l i m)}
    (hπ : ∀ Z y, π.map (tag (G := G) (r := r) (i := i) (m := m) u t Z y) = y)
    (v : Maps (stage (sphere (n+k+l)) ((-i).toNat+m)) (LSource p l n i m))
    (hv : G.model.lift.b = cls (D := sphere (n+k+l))
      (E := FilteredPairing.R (liftSource p l n)) ((-i).toNat+m) v)
    (c : PDSpec.cycles (X := sk X n) ∅ n) (hc : EvaluationSpec.supported G z h hp op C c) :
    let j := (-i).toNat+m
    let d := ((n+k+l : ℕ) : ℤ) + j
    (push (underlying (comp π (comp f v))) d).hom ((canonical C).src.generator (n+k+l) j) =
      productDegrees ω e G.model.d₁ G.model.d₂ c u t • common z h hp op C A m e ω := by
  intro j d
  obtain ⟨F,hF⟩ := lift_exists _ _ G.model.cellular
  obtain ⟨s,L,hb,h₀,hL,h₁,_⟩ := ThomFamilies.transport p hp.1 G.model.K
  have hs : ThomFamilies.Change.Along G.model.K s := ⟨hb,L,h₀,hL,h₁⟩
  obtain ⟨H⟩ := reading A m u t e
  have hc' := Supported.class_of_supported G z h hp op C j v hv c hc
  have ht := transportedDegree G z h hp op C j v c hc' F hF s hs ω e u t
  let y := (push ((onSkeleton G j).comp (underlying v)) d).hom
      ((canonical C).src.generator (n+k+l) j)
  let w := (push (Display.post s l j) d).hom y
  have hy := H.transport_value z h hp op C ω F hF w
  refine Eq.trans ?_ (hy.trans (congrArg (fun a : ℤ => a • common z h hp op C A m e ω) ht))
  change (push ((underlying (comp π f)).comp (underlying v)) d).hom _ = _
  rw [CollapseOrientation.compPush,H.incoming_push hF hf hπ hp hs]
  unfold w y
  rw [CollapseOrientation.compPush]
  rfl

end Double

namespace Double
open CollapseOrientation

lemma iso_generator {B D : ModuleCat.{u} ℤ} (f : B ≅ D) (x : B)
    (hx : Function.Bijective (fun a : ℤ => a • x)) :
    Function.Bijective (fun a : ℤ => a • f.hom.hom x) := by
  rw [show (fun r : ℤ => r • f.hom.hom x) = f.toLinearEquiv ∘ (fun r : ℤ => r • x) from
    funext fun r => (map_zsmul f.hom.hom r x).symm]
  exact f.toLinearEquiv.bijective.comp hx

lemma generator_bijective (s : Source.{u}) (d m : ℕ) :
    Function.Bijective (fun a : ℤ => a • s.generator d m) := by
  have := (frameIso ((s.stable d).frame m) ((d : ℤ)+m)).1
  exact iso_generator (asIso (push ((s.stable d).frame m).map ((d : ℤ)+m))) _
    (iso_generator (CollapseOrientationSpec.shift (s.stable d).step d m).symm _
      (iso_generator (eqToIso (congrArg (R (iter zeroSphere d)) (zero_add (d : ℤ)))) _
        (iso_generator (CollapseOrientationSpec.shift s.tower.step 0 d).symm _ s.generates)))

lemma uniform_unit {D E : Sectioned pt.{u}} {d j : ℤ} (hd : d = j) (h : D = E)
    (x : R (pointed D) d) (y : R (pointed E) d)
    (hx : Function.Bijective (fun a : ℤ => a • x)) (hy : spans y) :
    ∃ α : ℤˣ, ∀ (f : Maps D E) (t : ℤ), (push (underlying f) d).hom x = t • y →
      ∀ z : R (pointed E) j, (push (underlying (renameMap h rfl f)) j).hom z = (α:ℤ) • t • z := by
  subst j E
  obtain ⟨α,hα⟩ : ∃ α : ℤˣ, y = (α:ℤ) • x := by
    rcases signed x y hx hy with e|e
    · exact ⟨1,by simp [e]⟩
    · exact ⟨-1,by simp [e]⟩
  refine ⟨α,fun f t he z => ?_⟩
  obtain ⟨a,rfl⟩ := hx.2 z
  change (push (underlying f) d).hom (a • x) = _
  rw [map_zsmul,he,hα,← mul_smul,← mul_smul,← mul_smul,← mul_smul]
  congr 1
  ring

open RectangleSpec
def Primitive : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
    {n k l : ℕ} (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    {p : C(U,X)} {q : C(V,X)} (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)
    {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}
    (A : RectangleModel G r i) (e : r.toNat + ((n:ℤ)-r).toNat = n)
    (ω : ∀ j, DiskOrientation.{u} j),
    letI : Finite (Σ j, Cell X j) := h.1
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → spans (common z h hp op C A m e ω)

theorem degree_of_primitive (hpv : Primitive.{u}) : RectangleSpec.degree.{u} := by
  intro X U V _ _ n z h p q k l hp hq op oq D C _ a w _ _ _ G r i hr hs e A ω
  let : Finite (Σ j, Cell X j) := h.1
  obtain ⟨N,hN⟩ := hpv z h hp op C A e ω
  refine ⟨N,fun m hm => ?_⟩
  have hd : ((n+k+l : ℕ) : ℤ) + ((-i).toNat+m : ℕ) =
      ((n+k+l+(-i).toNat : ℕ) : ℤ) + m := by omega
  obtain ⟨α,hα⟩ := uniform_unit hd (liftSphere (n+k+l) (-i).toNat m)
    ((canonical C).src.generator (n+k+l) ((-i).toNat+m)) (common z h hp op C A m e ω)
    (generator_bijective _ _ _) (hN m hm)
  refine ⟨α,fun u t f hf π hπ v hv c hc => ?_⟩
  exact hα (comp π (comp f v)) _ (incoming_value z h hp op C A e ω hf hπ v hv c hc)

end Double

namespace Double
open P202Specs.RelativeSingularChains P202Specs.CellularChains HomologicalComplex
open TOP05.OrdinarySpec (sing)
variable {n : ℕ}

def retract (P : Pair.{u}) : C(base P,base P) := (side P false).comp (fold P)

lemma on_back (P : Pair.{u}) :
    (backPair P).inclusion ≫ 𝟙 (base P) = (backPair P).inclusion ≫ TopCat.ofHom (retract P) := by
  ext x
  obtain ⟨x,⟨y,rfl⟩⟩ := x
  rfl

lemma disk_difference (P : Pair.{u}) (d : ℤ) :
    homologyMap (relativeMap sing (upper P)) d ≫
      delta (P := backPair P) _ _ (on_back P) d =
      delta (P := P) _ _ (on_seam P true false) d := by
  unfold delta
  rw [← homologyMap_comp,natural _ _ (on_seam P true false) _ _ (on_back P)
    (upper P) (𝟙 (base P)) (by rfl) (by rfl),CategoryTheory.Functor.map_id,Category.comp_id]

lemma delta_spans (P : Pair.{u}) (d : ℤ)
    (hu : Function.Surjective (homologyMap (relativeMap sing (upper P)) d).hom)
    {B : ModuleCat.{u} ℤ} (f : ThomFamily.H (base P) d ⟶ B)
    (h : ThomFamily.forward (retract P) d ≫ f = 0) (hf : Function.Surjective f.hom) :
    Function.Surjective (delta (P := P) _ _ (on_seam P true false) d ≫ f).hom := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨w,hw⟩ := hu ((homologyMap (projection sing (backPair P)) d).hom x)
  refine ⟨w,?_⟩
  rw [← disk_difference,Category.assoc]
  let D := delta (P := backPair P) _ _ (on_back P) d
  have e : homologyMap (projection sing (backPair P)) d ≫ D ≫ f = f := by
    unfold D
    erw [← Category.assoc,delta_project,CategoryTheory.Functor.map_id,homologyMap_id,
      Preadditive.sub_comp,Category.id_comp]
    exact (congrArg (fun t => f - t) h).trans (sub_zero f)
  change (D ≫ f).hom ((homologyMap (relativeMap sing (upper P)) d).hom w) = _
  rw [hw]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x

open RectangleSpec ThomFamilies
attribute [local instance] t2Globe compactGlobe
variable {X U V : TopCat.{u}} [CWStructure X]
  {p : C(U,X)} {q : C(V,X)} {k l : ℕ}
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}
  (A : RectangleModel G r i) (m : ℕ) (e : r.toNat + ((n:ℤ)-r).toNat = n)

lemma fixed_back (d : ℤ) :
    let b := retract (referenceDiskPair.{u} n)
    let s := change p b (rfl : (fixed A).comp b = fixed A)
    push (Display.post s l ((-i).toNat+m)) d ≫ push (fixedMap A m e) d = 0 := by
  intro b s
  apply push_vanish
  intro x
  induction x using Display.point_ind with
  | b => rw [BasedMap.point_eq,BasedMap.point_eq]
  | h z =>
    obtain ⟨h,he⟩ := Display.evaluate_change (W := pointed (S n k l i m)) G.O p
      b (rfl : (fixed A).comp b = fixed A) l ((-i).toNat+m)
      (fixedRead A m e) (fixedAxis A m e) z
    refine he.trans ?_
    exact pinch_apply A m e false _ _


lemma common_spans (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)
    (ω : ∀ j, DiskOrientation.{u} j)
    (hu : Function.Surjective (homologyMap (relativeMap sing (upper (referenceDiskPair.{u} n)))
      (n : ℤ)).hom)
    (hf : Function.Surjective (push (fixedMap A m e)
      (((n+k+l : ℕ) : ℤ) + ((-i).toNat+m : ℕ))).hom) :
    CollapseOrientation.spans (common z h hp op C A m e ω) := by
  let c := (-i).toNat+m
  let d := ((n+k+l : ℕ) : ℤ) + c
  let P := bundle n z h p k hp op
  let Q := overPair P (finiteDisk n) (ContinuousMap.const (referenceDiskPair.{u} n).space A.base)
  let J := iso C.thom Q n l c
  let f := J.inv ≫ push (fixedMap A m e) d
  let b := retract (referenceDiskPair.{u} n)
  let s := change p b (rfl : (fixed A).comp b = fixed A)
  have eq : ThomFamily.forward b n ≫ J.inv = J.inv ≫ send (P := Q) (Q := Q) s n l c :=
    inverse_natural (P := Q) (Q := Q) C.thom s
      (positive_change P (finiteDisk n) (finiteDisk n) b
        (rfl : (fixed (X := X) (G := G) A).comp b = fixed (X := X) (G := G) A)) n l c
  have hz : ThomFamily.forward b n ≫ f = 0 := by
    unfold f
    rw [← Category.assoc,eq,Category.assoc]
    exact (congrArg (fun a => J.inv ≫ a) (fixed_back A m e d)).trans Limits.comp_zero
  have hsur : Function.Surjective f.hom := hf.comp J.symm.toLinearEquiv.surjective
  intro y
  obtain ⟨x,hx⟩ := delta_spans _ _ hu f hz hsur y
  obtain ⟨j,rfl⟩ := (ω n).surjective x
  refine ⟨j,?_⟩
  rw [show ω n j = j • ω n 1 by rw [← map_zsmul,smul_eq_mul,mul_one],map_zsmul] at hx
  exact hx


/-- Insert the normal sphere over either copy of the disk using the
given inverse to the fibre reader. -/
def writeFixed : C(globe n × (normal k l ((-i).toNat+m)).total,(fixedDomain A m).total) :=
  ⟨fun z => ⟨(z.1,((A.ref m).write.map z.2).val.2),((A.ref m).write.map z.2).property⟩,
    (continuous_fst.prodMk (((A.ref m).write.map.continuous.comp
      continuous_snd).subtype_val.snd)).subtype_mk _⟩

lemma writeFixed_axis (x : globe n) :
    writeFixed A m (x,(normal k l ((-i).toNat+m)).sec .unit) = (fixedDomain A m).sec x := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact congrArg (fun z => z.val.2) ((A.ref m).write.based .unit)

lemma fixed_surjective (hm : 1 ≤ m) :
    Function.Surjective (push (fixedMap A m e)
      (((n+k+l : ℕ) : ℤ) + ((-i).toNat+m : ℕ))).hom := by
  let c := (-i).toNat+m
  let D := normal.{u} k l c
  let P := pull p (fixed A)
  let B := packedDisk A e m
  let v := Display.hideOver G.O p (fixed A) l c G.model.lift.removeUnit
  let w : C(globe n × D.total,Display.model P l c) :=
    ⟨fun z => Display.point P l c (v.map (writeFixed A m z)),
      (Display.coordinate P l c).e.symm.continuous.comp
        ((Display.raw P l c).collapse.continuous.comp
          (v.map.continuous.comp (writeFixed A m).continuous))⟩
  have hw (x : globe n) : w (x,D.sec .unit) = (Display.model P l c).point := by
    change Display.point P l c (v.map (writeFixed A m (x,D.sec .unit))) = _
    erw [writeFixed_axis,v.based]
    exact stableInput_sec P l _ c x
  have he (x : globe n) (z : D.total) :
      fixedMap A m e (w (x,z)) = pinch A m e (x,(A.ref m).read.map ((A.ref m).write.map z)) := by
    refine (Display.evaluate_point (W := pointed (S n k l i m)) G.O p (fixed A) l c
      (fixedRead A m e) (fixedAxis A m e) (v.map (writeFixed A m (x,z)))).trans ?_
    refine (congrArg (fixedRead A m e) (Display.show_hide G.O p (fixed A) l c
      G.model.lift.removeUnit G.model.lift.unit (writeFixed A m (x,z)))).trans ?_
    have h : atSite A m (writeFixed A m (x,z)) = (A.ref m).write.map z :=
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
    exact congrArg (fun y => pinch A m e (x,(A.ref m).read.map y)) h
  exact pinch_surjective n k l c (by unfold c; omega) (S n k l i m) (Display.model P l c)
    B.pair B.left B.right B.cover B.extend (fixedMap A m e)
    (comp (A.ref m).read (A.ref m).write) (A.ref m).redo w hw
    (fun x z => (he _ z).trans (pinch_apply A m e true x _))
    (fun x z => (he _ z).trans (pinch_apply A m e false x _))

theorem primitive : Primitive.{u} := by
  intro X U V _ _ n k l z h p q hp op C a G r i A e ω
  exact ⟨1,fun m hm => common_spans A m e z h hp op C ω (upper_surjective n)
    (fixed_surjective A m e hm)⟩

end Double

/-- The ordinary degree of the incoming map, with a single orientation
unit for the entire product-cell matrix at each sufficiently large height. -/
theorem rectangleDegree : RectangleSpec.degree.{u} :=
  Double.degree_of_primitive Double.primitive

end IndexGeometry.TOP08.CollapseCap
