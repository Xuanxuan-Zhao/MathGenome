import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomPushoutGluing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SingularCell
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Glue
open JointTopology.Homotopy JointFoundations.FND08
open KTheoryFoundations.TopologyModelSpec
open private mappingPathsSource mappingPathsTarget mappingPaths_factor mappingPathsRetract
  mappingPathsRetract_source mappingPathsDeformation singularMappingPathsTarget_rlp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
open private simplicialHomotopyInverse_of_lifts from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
theorem hp : HPi.Spec.weakEquivalence f.hom ↔ IsWeakEquivalence f.hom :=
  (KTheoryFoundations.Topology.whiteheadCompatibility _).symm
theorem top : TopologicalWeakEquivalence f ↔ IsWeakEquivalence f.hom := by rw [weak_iff,← hp]; rfl

theorem test (h : IsWeakEquivalence f.hom) : KanTest (Singular.map f) := by
  rw [← mappingPaths_factor f,Functor.map_comp]
  apply (kanTestTwoOfThree _ _).1
  · apply CellProof.retractTest _ (mappingPathsRetract f) _ (mappingPathsDeformation f)
    ext x; rfl
  · obtain ⟨s,e,k⟩ := simplicialHomotopyInverse_of_lifts _ (singularMappingPathsTarget_rlp f h)
    apply kanTestOfHomotopyEquivalence
    exact ⟨s,.symm _ _ (.rel _ _ k),by rw [show s ≫ Singular.map (mappingPathsTarget f) = _ from e]; exact .refl _⟩

theorem weak (h : KanTest (Singular.map f)) : IsWeakEquivalence f.hom := by
  let := singularKan X
  let := singularKan Y
  have e := homotopyEquivalenceWeak _ (kanTestDetect _ h)
  have c (T : TopCat.{0}) := (top (sSetTopAdj.counit.app T)).mpr
    (KTheoryFoundations.Homotopy.SingularPathPullback.singularCounit_weakEquivalence T)
  apply (top f).mp
  apply (topTwo (sSetTopAdj.counit.app X) f).2.1 (c X)
  change TopologicalWeakEquivalence (sSetTopAdj.counit.app X ≫ (𝟭 TopCat).map f)
  rw [← sSetTopAdj.counit.naturality f]
  exact (topTwo _ _).1 e (c Y)

structure Cover (T : TopCat.{0}) where
  U : TopCat.{0}
  V : TopCat.{0}
  W : TopCat.{0}
  i : U ⟶ T
  j : V ⟶ T
  a : W ⟶ U
  b : W ⟶ V
  hi : Topology.IsOpenEmbedding i
  hj : Topology.IsOpenEmbedding j
  hb : Topology.IsEmbedding b
  e : a ≫ i = b ≫ j
  inter : ∀ x, j x ∈ Set.range i → x ∈ Set.range b
  all : ∀ t, t ∈ Set.range i ∨ t ∈ Set.range j

/-- Weak equivalences on two open patches and their intersection glue, via small singular simplices. -/
theorem gluing (L : Cover X) (R : Cover Y) (u : L.U ⟶ R.U) (v : L.V ⟶ R.V) (w : L.W ⟶ R.W)
    (ei : L.i ≫ f = u ≫ R.i) (ej : L.j ≫ f = v ≫ R.j)
    (ea : L.a ≫ u = w ≫ R.a) (eb : L.b ≫ v = w ≫ R.b)
    (hu : IsWeakEquivalence u.hom) (hv : IsWeakEquivalence v.hom)
    (hw : IsWeakEquivalence w.hom) : IsWeakEquivalence f.hom := by
  obtain ⟨S,l,r,c,p,il,jl,h⟩ := CellProof.cover L.i L.j L.a L.b L.hi L.hj L.hb L.e L.inter L.all
  obtain ⟨T,m,n,d,q,im,jn,k⟩ := CellProof.cover R.i R.j R.a R.b R.hi R.hj R.hb R.e R.inter R.all
  let F := Singular.{0}
  have a : F.map L.a ≫ F.map u = F.map w ≫ F.map R.a := by rw [← Functor.map_comp,ea,Functor.map_comp]
  have b : F.map L.b ≫ F.map v = F.map w ≫ F.map R.b := by rw [← Functor.map_comp,eb,Functor.map_comp]
  have z : Singular.map L.a ≫ F.map u ≫ m = Singular.map L.b ≫ F.map v ≫ n := by
    dsimp only [F] at *
    rw [← Category.assoc,a,Category.assoc,q.w,← Category.assoc,← b,Category.assoc]
  let g := p.desc _ _ z
  have s : g ≫ d = c ≫ Singular.map f := by
    apply p.hom_ext
    · dsimp only [g,F]; rw [p.inl_desc_assoc,Category.assoc,im,← Category.assoc l,il,← Functor.map_comp,← ei,Functor.map_comp]
    · dsimp only [g,F]; rw [p.inr_desc_assoc,Category.assoc,jn,← Category.assoc r,jl,← Functor.map_comp,← ej,Functor.map_comp]
  have := CellProof.sMono L.b L.hb.injective
  have := CellProof.sMono R.b R.hb.injective
  have wg := kanTestPushout p q _ _ _ g a b (p.inl_desc _ _ z) (p.inr_desc _ _ z)
    (test u hu) (test v hv) (test w hw)
  apply weak
  apply (kanTestTwoOfThree _ _).2.1 h
  rw [← s]
  exact (kanTestTwoOfThree _ _).1 wg k
end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Glue

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Glue
open JointFoundations.FND08 KTheoryFoundations.TopologyModelSpec Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

structure Fork where
  A : TopCat.{0}
  X : TopCat.{0}
  Y : TopCat.{0}
  i : A ⟶ X
  j : A ⟶ Y

namespace Fork
variable (S : Fork)

/-- Double mapping cylinder with endpoints represented by the two summands. -/
inductive Cyl where
  | l : S.X → Cyl
  | r : S.Y → Cyl
  | m : S.A → (t : I) → t ≠ 0 → t ≠ 1 → Cyl

def edge (a : S.A) (t : I) : S.Cyl :=
  if h : t = 0 then .l (S.i a) else if k : t = 1 then .r (S.j a) else .m a t h k

@[simp] theorem e0 (a : S.A) : S.edge a 0 = .l (S.i a) := by simp [edge]
@[simp] theorem e1 (a : S.A) : S.edge a 1 = .r (S.j a) := by simp [edge]

def raw : S.X ⊕ S.Y ⊕ S.A × I → S.Cyl :=
  Sum.elim .l (Sum.elim .r (fun p => S.edge p.1 p.2))

instance : TopologicalSpace S.Cyl := TopologicalSpace.coinduced S.raw inferInstance

theorem qr : IsQuotientMap S.raw := by
  refine ⟨⟨rfl⟩,?_⟩
  intro z; cases z
  · rename_i x; exact ⟨.inl x,rfl⟩
  · rename_i y; exact ⟨.inr (.inl y),rfl⟩
  · rename_i a t h k
    exact ⟨.inr (.inr (a,t)),by change S.edge a t = _; simp [edge,h,k]⟩

theorem cl : Continuous (Cyl.l (S := S)) := S.qr.continuous.comp continuous_inl
theorem cr : Continuous (Cyl.r (S := S)) := S.qr.continuous.comp (continuous_inr.comp continuous_inl)
theorem ce : Continuous (fun p : S.A × I => S.edge p.1 p.2) :=
  S.qr.continuous.comp (continuous_inr.comp continuous_inr)

variable {Z : Type} [TopologicalSpace Z]
theorem cont {f : S.Cyl → Z} (l : Continuous (fun x => f (.l x)))
    (r : Continuous (fun y => f (.r y)))
    (e : Continuous (fun p : S.A × I => f (S.edge p.1 p.2))) : Continuous f :=
  S.qr.continuous_iff.mpr (continuous_sum_dom.mpr ⟨l,continuous_sum_dom.mpr ⟨r,e⟩⟩)

def ht : S.Cyl → I
  | .l _ => 0
  | .r _ => 1
  | .m _ t _ _ => t

@[simp] theorem height (a : S.A) (t : I) : S.ht (S.edge a t) = t := by
  unfold edge
  split
  · exact Eq.symm ‹_›
  split
  · exact Eq.symm ‹_›
  rfl

theorem ch : Continuous S.ht := S.cont continuous_const continuous_const (by simp; fun_prop)

def L := {z : S.Cyl | S.ht z ≠ 1}
def R := {z : S.Cyl | S.ht z ≠ 0}
theorem ol : IsOpen S.L := isOpen_ne_fun S.ch continuous_const
theorem oright : IsOpen S.R := isOpen_ne_fun S.ch continuous_const

def left (x : S.X) : S.L := ⟨.l x,zero_ne_one⟩
def right (y : S.Y) : S.R := ⟨.r y,one_ne_zero⟩
def mid (p : S.A × Set.Ioo (0 : I) 1) : S.Cyl := S.edge p.1 p.2.val

theorem mo : IsOpenEmbedding S.mid := by
  have c : Continuous S.mid := S.ce.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have eq (p : S.A × Set.Ioo (0 : I) 1) :
      S.mid p = .m p.1 p.2.val p.2.property.1.ne' p.2.property.2.ne := by
    simp [mid,edge,p.2.property.1.ne',p.2.property.2.ne]
  refine .of_continuous_injective_isOpenMap c ?_ ?_
  · intro p q h
    rw [eq,eq] at h
    simp at h
    exact Prod.ext h.1 (Subtype.ext h.2)
  intro U hU
  apply S.qr.isOpen_preimage.mp
  rw [isOpen_sum_iff,isOpen_sum_iff]
  constructor
  · convert isOpen_empty using 1
    ext x
    change Cyl.l x ∈ S.mid '' U ↔ _
    simp [Set.mem_image,eq]
  constructor
  · convert isOpen_empty using 1
    ext y
    change Cyl.r y ∈ S.mid '' U ↔ _
    simp [Set.mem_image,eq]
  · convert (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal).isOpenMap U hU using 1
    ext ⟨a,t⟩
    change S.edge a t ∈ S.mid '' U ↔ _
    by_cases h : t = 0
    · subst t; simp [Set.mem_image,eq,Prod.map]
    by_cases k : t = 1
    · subst t; simp [Set.mem_image,eq,Prod.map]
    simp [Set.mem_image,eq,Prod.map,edge,h,k]

abbrev Lo := Set.Iio (1 : I)
abbrev Hi := Set.Ioi (0 : I)

def low (a : S.A) (t : Lo) : S.L :=
  ⟨S.edge a t,by change S.ht _ ≠ _; rw [height]; exact t.property.ne⟩
def high (a : S.A) (t : Hi) : S.R :=
  ⟨S.edge a t,by change S.ht _ ≠ _; rw [height]; exact t.property.ne'⟩

theorem lc {f : S.L → Z} (l : Continuous (fun x => f (S.left x)))
    (e : Continuous (fun p : S.A × Lo => f (S.low p.1 p.2))) : Continuous f := by
  apply continuous_def.mpr
  intro U hU
  apply S.ol.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
  apply S.qr.isOpen_preimage.mp
  rw [isOpen_sum_iff,isOpen_sum_iff]
  refine ⟨?_,?_,?_⟩
  · convert hU.preimage l using 1
    ext x
    exact ⟨fun ⟨p,hp,ep⟩ => (congrArg (fun t => f t ∈ U) (Subtype.ext ep : p = S.left x)).mp hp, fun h => ⟨S.left x,h,rfl⟩⟩
  · convert isOpen_empty using 1
    ext y
    exact ⟨fun ⟨p,_,ep⟩ => (p.property (by rw [ep]; rfl)).elim,fun h => h.elim⟩
  · convert (IsOpenEmbedding.id.prodMap isOpen_Iio.isOpenEmbedding_subtypeVal).isOpenMap _
        (hU.preimage e) using 1
    ext ⟨a,t⟩
    constructor
    · rintro ⟨p,hp,ep⟩
      change p.val = S.edge a t at ep
      have lt : t < 1 := lt_of_le_of_ne (show t ≤ (1 : I) from t.property.2) (fun h => p.property (by rw [ep,height,h]))
      exact ⟨(a,⟨t,lt⟩),(congrArg (fun t => f t ∈ U) (Subtype.ext ep : p = S.low a ⟨t,lt⟩)).mp hp,rfl⟩
    · rintro ⟨⟨x,u⟩,h,k⟩
      exact ⟨S.low x u,h,congrArg (fun p : S.A × I => S.edge p.1 p.2) k⟩

theorem rc {f : S.R → Z} (r : Continuous (fun y => f (S.right y)))
    (e : Continuous (fun p : S.A × Hi => f (S.high p.1 p.2))) : Continuous f := by
  apply continuous_def.mpr
  intro U hU
  apply S.oright.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
  apply S.qr.isOpen_preimage.mp
  rw [isOpen_sum_iff,isOpen_sum_iff]
  refine ⟨?_,?_,?_⟩
  · convert isOpen_empty using 1
    ext x
    exact ⟨fun ⟨p,_,ep⟩ => (p.property (by rw [ep]; rfl)).elim,fun h => h.elim⟩
  · convert hU.preimage r using 1
    ext y
    exact ⟨fun ⟨p,hp,ep⟩ => (congrArg (fun t => f t ∈ U) (Subtype.ext ep : p = S.right y)).mp hp, fun h => ⟨S.right y,h,rfl⟩⟩
  · convert (IsOpenEmbedding.id.prodMap isOpen_Ioi.isOpenEmbedding_subtypeVal).isOpenMap _
        (hU.preimage e) using 1
    ext ⟨a,t⟩
    constructor
    · rintro ⟨p,hp,ep⟩
      change p.val = S.edge a t at ep
      have lt : 0 < t := lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (fun h => p.property (by rw [ep,height,h]))
      exact ⟨(a,⟨t,lt⟩),(congrArg (fun t => f t ∈ U) (Subtype.ext ep : p = S.high a ⟨t,lt⟩)).mp hp,rfl⟩
    · rintro ⟨⟨x,u⟩,h,k⟩
      exact ⟨S.high x u,h,congrArg (fun p : S.A × I => S.edge p.1 p.2) k⟩

def lp : S.L → S.X
  | ⟨.l x,_⟩ => x
  | ⟨.r _,h⟩ => (h rfl).elim
  | ⟨.m a _ _ _,_⟩ => S.i a
def rp : S.R → S.Y
  | ⟨.r y,_⟩ => y
  | ⟨.l _,h⟩ => (h rfl).elim
  | ⟨.m a _ _ _,_⟩ => S.j a
@[simp] theorem lp_low (a : S.A) (t : Lo) : S.lp (S.low a t) = S.i a := by
  unfold low edge
  split
  · rfl
  split
  · exact (t.property.ne ‹_›).elim
  rfl
@[simp] theorem rp_high (a : S.A) (t : Hi) : S.rp (S.high a t) = S.j a := by
  unfold high edge
  split
  · exact (t.property.ne' ‹_›).elim
  split <;> rfl

def projL : TopCat.of S.L ⟶ S.X := TopCat.ofHom ⟨S.lp,S.lc continuous_id
  (by simp only [lp_low]; exact S.i.hom.continuous.comp continuous_fst)⟩
def projR : TopCat.of S.R ⟶ S.Y := TopCat.ofHom ⟨S.rp,S.rc continuous_id
  (by simp only [rp_high]; exact S.j.hom.continuous.comp continuous_fst)⟩

def squeeze : S.L → I → S.L
  | ⟨.l x,_⟩,_ => S.left x
  | ⟨.r _,h⟩,_ => (h rfl).elim
  | ⟨.m a t _ k,_⟩,s => S.low a ⟨min t s,lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_ne (show t ≤ (1 : I) from t.property.2) k)⟩
def stretch : S.R → I → S.R
  | ⟨.r y,_⟩,_ => S.right y
  | ⟨.l _,h⟩,_ => (h rfl).elim
  | ⟨.m a t h _ ,_⟩,s => S.high a ⟨max t (unitInterval.symm s),
      lt_of_lt_of_le (lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (Ne.symm h)) (le_max_left _ _)⟩

theorem squeeze_low (a : S.A) (t : Lo) (s : I) :
    (S.squeeze (S.low a t) s).val = S.edge a (min t.val s) := by
  unfold low edge
  split
  · next h => simp [h,squeeze,left]
  split
  · exact (t.property.ne ‹_›).elim
  rfl
theorem stretch_high (a : S.A) (t : Hi) (s : I) :
    (S.stretch (S.high a t) s).val = S.edge a (max t.val (unitInterval.symm s)) := by
  unfold high edge
  split
  · exact (t.property.ne' ‹_›).elim
  split
  · next h => rw [max_eq_left (show unitInterval.symm s ≤ t.val by rw [h]; exact (unitInterval.symm s).property.2)]; simp [h,stretch,right]
  rfl

theorem weakL : TopologicalWeakEquivalence S.projL := by
  let q : TopCat.of S.L ⟶ S.X := S.projL
  let b : S.X ⟶ TopCat.of S.L := TopCat.ofHom ⟨S.left,S.cl.subtype_mk _⟩
  have ct (p : S.L) : Continuous (S.squeeze p) := by
    obtain ⟨x,h⟩ := p
    cases x with
    | l x => exact continuous_const
    | r y => exact (h rfl).elim
    | m a t _ k => exact (S.ce.comp
        (continuous_const.prodMk (continuous_const.min continuous_id))).subtype_mk _
  let F : S.L → C(I,S.L) := fun p => ⟨_,ct p⟩
  have cf : Continuous F := by
    apply S.lc
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact (S.cl.comp continuous_fst).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun z : (S.A × Lo) × I => (S.squeeze (S.low z.1.1 z.1.2) z.2).val)
    simp only [squeeze_low]
    exact S.ce.comp (continuous_fst.fst.prodMk
      ((continuous_subtype_val.comp continuous_fst.snd).min continuous_snd))
  refine topWeakOfInverse S.projL b ⟨⟨fun z => F z.2 z.1,(cf.comp continuous_snd).eval continuous_fst⟩,?_,?_⟩
    (ContinuousMap.Homotopy.refl _)
  · rintro ⟨x,h⟩
    cases x with
    | l => rfl
    | r => exact (h rfl).elim
    | m a t l k =>
      apply Subtype.ext
      change S.edge a (min t 0) = .l (S.i a)
      simp
  · rintro ⟨x,h⟩
    cases x with
    | l => rfl
    | r => exact (h rfl).elim
    | m a t l k =>
      apply Subtype.ext
      change S.edge a (min t 1) = .m a t l k
      rw [min_eq_left (show t ≤ (1 : I) from t.property.2)]
      simp [edge,l,k]

theorem weakR : TopologicalWeakEquivalence S.projR := by
  let b : S.Y ⟶ TopCat.of S.R := TopCat.ofHom ⟨S.right,S.cr.subtype_mk _⟩
  have ct (p : S.R) : Continuous (S.stretch p) := by
    obtain ⟨x,h⟩ := p
    cases x with
    | r y => exact continuous_const
    | l x => exact (h rfl).elim
    | m a t _ k => exact (S.ce.comp
        (continuous_const.prodMk (continuous_const.max unitInterval.continuous_symm))).subtype_mk _
  let F : S.R → C(I,S.R) := fun p => ⟨_,ct p⟩
  have cf : Continuous F := by
    apply S.rc
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact (S.cr.comp continuous_fst).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun z : (S.A × Hi) × I => (S.stretch (S.high z.1.1 z.1.2) z.2).val)
    simp only [stretch_high]
    exact S.ce.comp (continuous_fst.fst.prodMk
      ((continuous_subtype_val.comp continuous_fst.snd).max (unitInterval.continuous_symm.comp continuous_snd)))
  refine topWeakOfInverse S.projR b ⟨⟨fun z => F z.2 z.1,(cf.comp continuous_snd).eval continuous_fst⟩,?_,?_⟩
    (ContinuousMap.Homotopy.refl _)
  · rintro ⟨x,h⟩
    cases x with
    | r => rfl
    | l => exact (h rfl).elim
    | m a t l k =>
      apply Subtype.ext
      change S.edge a (max t (σ 0)) = .r (S.j a)
      rw [unitInterval.symm_zero,max_eq_right (show t ≤ (1 : I) from t.property.2),e1]
  · rintro ⟨x,h⟩
    cases x with
    | r => rfl
    | l => exact (h rfl).elim
    | m a t l k =>
      apply Subtype.ext
      change S.edge a (max t (σ 1)) = .m a t l k
      rw [unitInterval.symm_one,max_eq_left (show (0 : I) ≤ t from t.property.1)]
      simp [edge,l,k]

abbrev J := Set.Ioo (0 : I) 1
def projM : TopCat.of (S.A × J) ⟶ S.A := TopCat.ofHom ⟨Prod.fst,continuous_fst⟩

theorem weakM : TopologicalWeakEquivalence S.projM := by
  obtain ⟨c,h,k⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  let b : S.A ⟶ TopCat.of (S.A × J) := TopCat.ofHom
    ⟨fun a => (a,⟨c,h,k⟩),continuous_id.prodMk continuous_const⟩
  have aux (s : I) (t : J) : max (min c (σ s)) (min t.val s) ∈ J := by
    refine ⟨?_,max_lt (lt_of_le_of_lt (min_le_left _ _) k)
      (lt_of_le_of_lt (min_le_left _ _) t.property.2)⟩
    by_cases e : s = 0
    · rw [e,unitInterval.symm_zero]
      exact lt_of_lt_of_le (lt_min h zero_lt_one) (le_max_left _ _)
    exact lt_of_lt_of_le (lt_min t.property.1 (lt_of_le_of_ne (show (0 : I) ≤ s from s.property.1) (Ne.symm e)))
      (le_max_right _ _)
  refine topWeakOfInverse S.projM b
    ⟨⟨fun z => (z.2.1,⟨_,aux z.1 z.2.2⟩),?_⟩,?_,?_⟩ (ContinuousMap.Homotopy.refl _)
  · exact continuous_snd.fst.prodMk (((continuous_const.min
      (unitInterval.continuous_symm.comp continuous_fst)).max
      ((continuous_subtype_val.comp continuous_snd.snd).min continuous_fst)).subtype_mk _)
  · intro z
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change max (min c (σ 0)) (min z.2.val 0) = c
    rw [unitInterval.symm_zero,min_eq_left k.le,min_eq_right z.2.property.1.le,max_eq_left h.le]
  · intro z
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change max (min c (σ 1)) (min z.2.val 1) = z.2.val
    rw [unitInterval.symm_one,min_eq_right h.le,min_eq_left z.2.property.2.le,max_eq_right z.2.property.1.le]

def cover : Cover (TopCat.of S.Cyl) where
  U := TopCat.of S.L
  V := TopCat.of S.R
  W := TopCat.of (S.A × J)
  i := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  j := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  a := TopCat.ofHom ⟨fun p => ⟨S.mid p,by change S.ht _ ≠ _; rw [mid,height]; exact p.2.property.2.ne⟩,
    by exact S.mo.continuous.subtype_mk _⟩
  b := TopCat.ofHom ⟨fun p => ⟨S.mid p,by change S.ht _ ≠ _; rw [mid,height]; exact p.2.property.1.ne'⟩,
    by exact S.mo.continuous.subtype_mk _⟩
  hi := S.ol.isOpenEmbedding_subtypeVal
  hj := S.oright.isOpenEmbedding_subtypeVal
  hb := by
    refine IsEmbedding.of_comp (g := @Subtype.val S.Cyl (· ∈ S.R)) ?_ continuous_subtype_val S.mo.isEmbedding
    exact S.mo.continuous.subtype_mk _
  e := rfl
  inter := by
    rintro ⟨z,h⟩ ⟨⟨w,k⟩,e⟩
    change w = z at e
    subst w
    cases z with
    | l => exact (h rfl).elim
    | r => exact (k rfl).elim
    | m a t l r =>
      refine ⟨(a,⟨t,lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) l.symm,
        lt_of_le_of_ne (show t ≤ (1 : I) from t.property.2) r⟩),Subtype.ext ?_⟩
      change S.edge a t = _
      simp [edge,l,r]
  all := by
    intro z
    by_cases h : S.ht z = 1
    · exact .inr ⟨⟨z,by change S.ht z ≠ 0; rw [h]; exact one_ne_zero⟩,rfl⟩
    exact .inl ⟨⟨z,h⟩,rfl⟩

variable (T : Fork) (a : S.A ⟶ T.A) (x : S.X ⟶ T.X) (y : S.Y ⟶ T.Y)

def act : S.Cyl → T.Cyl
  | .l z => .l (x z)
  | .r z => .r (y z)
  | .m b t h k => .m (a b) t h k

theorem act_ht (z : S.Cyl) : T.ht (S.act T a x y z) = S.ht z := by cases z <;> rfl

variable (ex : S.i ≫ x = a ≫ T.i) (ey : S.j ≫ y = a ≫ T.j)
include ex ey in
theorem act_edge (b : S.A) (t : I) : S.act T a x y (S.edge b t) = T.edge (a b) t := by
  by_cases h : t = 0
  · subst t
    rw [e0,e0,act]
    exact congrArg Cyl.l (ConcreteCategory.congr_hom ex b)
  by_cases k : t = 1
  · subst t
    rw [e1,e1,act]
    exact congrArg Cyl.r (ConcreteCategory.congr_hom ey b)
  simp [edge,h,k,act]

def mapCyl (e : S.i ≫ x = a ≫ T.i) (d : S.j ≫ y = a ≫ T.j) :
    TopCat.of S.Cyl ⟶ TopCat.of T.Cyl := TopCat.ofHom ⟨S.act T a x y,by
  apply S.cont (T.cl.comp x.hom.continuous) (T.cr.comp y.hom.continuous)
  simp only [act_edge S T a x y e d]
  exact T.ce.comp ((a.hom.continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem byProj {B C D E : TopCat.{0}} (u : B ⟶ C) (p : B ⟶ D) (q : C ⟶ E) (v : D ⟶ E)
    (hp : TopologicalWeakEquivalence p) (hq : TopologicalWeakEquivalence q)
    (hv : TopologicalWeakEquivalence v) (e : u ≫ q = p ≫ v) : IsWeakEquivalence u.hom := by
  apply (top u).mp
  apply (topTwo u q).2.2 hq
  rw [e]
  exact (topTwo p v).1 hp hv

theorem mapWeak (ha : TopologicalWeakEquivalence a) (hx : TopologicalWeakEquivalence x)
    (hy : TopologicalWeakEquivalence y) : TopologicalWeakEquivalence (S.mapCyl T a x y ex ey) := by
  let f := S.mapCyl T a x y ex ey
  have hl (p : S.L) : S.act T a x y p.val ∈ T.L := by
    change T.ht _ ≠ _
    rw [act_ht]
    exact p.property
  have hr (p : S.R) : S.act T a x y p.val ∈ T.R := by
    change T.ht _ ≠ _
    rw [act_ht]
    exact p.property
  let u : TopCat.of S.L ⟶ TopCat.of T.L := TopCat.ofHom
    ⟨fun p => ⟨_,hl p⟩,(f.hom.continuous.comp continuous_subtype_val).subtype_mk hl⟩
  let v : TopCat.of S.R ⟶ TopCat.of T.R := TopCat.ofHom
    ⟨fun p => ⟨_,hr p⟩,(f.hom.continuous.comp continuous_subtype_val).subtype_mk hr⟩
  let w : TopCat.of (S.A × J) ⟶ TopCat.of (T.A × J) := TopCat.ofHom
    ⟨fun p => (a p.1,p.2),(a.hom.continuous.comp continuous_fst).prodMk continuous_snd⟩
  apply (top f).mpr
  refine gluing f S.cover T.cover u v w rfl rfl ?_ ?_ ?_ ?_ ?_
  · exact TopCat.ext fun p => Subtype.ext (S.act_edge T a x y ex ey p.1 p.2.val)
  · exact TopCat.ext fun p => Subtype.ext (S.act_edge T a x y ex ey p.1 p.2.val)
  · apply byProj u S.projL T.projL x S.weakL T.weakL hx
    apply TopCat.ext
    rintro ⟨z,h⟩
    cases z with
    | l => rfl
    | r => exact (h rfl).elim
    | m b => exact (ConcreteCategory.congr_hom ex b).symm
  · apply byProj v S.projR T.projR y S.weakR T.weakR hy
    apply TopCat.ext
    rintro ⟨z,h⟩
    cases z with
    | r => rfl
    | l => exact (h rfl).elim
    | m b => exact (ConcreteCategory.congr_hom ey b).symm
  · exact byProj w S.projM T.projM a S.weakM T.weakM ha rfl

open IndexGeometry.TOP05.ThomGluing
variable {P : TopCat.{0}} {l : S.X ⟶ P} {r : S.Y ⟶ P}

def project (l : S.X ⟶ P) (r : S.Y ⟶ P) : S.Cyl → P
  | .l z => l z
  | .r z => r z
  | .m b _ _ _ => l (S.i b)

theorem project_edge (p : IsPushout S.i S.j l r) (b : S.A) (t : I) :
    S.project l r (S.edge b t) = l (S.i b) := by
  unfold edge
  split
  · rfl
  split
  · exact (ConcreteCategory.congr_hom p.w b).symm
  rfl

def collapse (p : IsPushout S.i S.j l r) : TopCat.of S.Cyl ⟶ P :=
  TopCat.ofHom ⟨S.project l r,by
    apply S.cont l.hom.continuous r.hom.continuous
    simp only [S.project_edge p]
    exact (S.i ≫ l).hom.continuous.comp continuous_fst⟩

def slide (H : C(S.X × I,S.Cyl)) : S.Cyl → I → S.Cyl
  | .l z, s => H (z,s)
  | .r z, _ => .r z
  | .m b t _ _, s => S.edge b (max t s)

theorem slide_edge (H : C(S.X × I,S.Cyl)) (he : ∀ b t, H (S.i b,t) = S.edge b t)
    (b : S.A) (t s : I) : S.slide H (S.edge b t) s = S.edge b (max t s) := by
  by_cases h : t = 0
  · subst t
    rw [e0,slide,he,max_eq_right (show (0 : I) ≤ s from s.property.1)]
  by_cases k : t = 1
  · subst t
    rw [e1,slide,max_eq_left (show s ≤ (1 : I) from s.property.2),e1]
  rw [show S.edge b t = .m b t h k by simp [edge,h,k]]
  rfl

theorem slide_cont (H : C(S.X × I,S.Cyl)) (he : ∀ b t, H (S.i b,t) = S.edge b t) :
    Continuous (fun z : I × S.Cyl => S.slide H z.2 z.1) := by
  have ct (z : S.Cyl) : Continuous (S.slide H z) := by
    cases z with
    | l => exact H.continuous.comp (continuous_const.prodMk continuous_id)
    | r => exact continuous_const
    | m => exact S.ce.comp (continuous_const.prodMk (continuous_const.max continuous_id))
  let F : S.Cyl → C(I,S.Cyl) := fun z => ⟨_,ct z⟩
  have cf : Continuous F := by
    apply S.cont
    · exact H.curry.continuous
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact S.cr.comp continuous_fst
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (S.A × I) × I => S.slide H (S.edge z.1.1 z.1.2) z.2)
    simp only [S.slide_edge H he]
    exact S.ce.comp (continuous_fst.fst.prodMk (continuous_fst.snd.max continuous_snd))
  exact (cf.comp continuous_snd).eval continuous_fst

theorem homPush (p : IsPushout S.i S.j l r) (g : P ⟶ P)
    (F : C(S.X × I,P)) (h0 : ∀ x, F (x,0) = l x) (h1 : ∀ x, F (x,1) = g (l x))
    (he : ∀ b t, F (S.i b,t) = r (S.j b)) (hy : ∀ y, g (r y) = r y) :
    Nonempty (TopCat.Homotopy g (𝟙 P)) := by
  let L : S.X ⟶ TopCat.of C(I,P) := TopCat.ofHom F.curry
  let R : S.Y ⟶ TopCat.of C(I,P) := TopCat.ofHom
    (⟨fun z : S.Y × I => r z.1,r.hom.continuous.comp continuous_fst⟩ : C(S.Y × I,P)).curry
  have eq : S.i ≫ L = S.j ≫ R := TopCat.ext fun b => ContinuousMap.ext (he b)
  let D := p.desc L R eq
  let ev (t : I) : TopCat.of C(I,P) ⟶ P :=
    TopCat.ofHom ⟨fun f => f t,continuous_id.eval continuous_const⟩
  have d0 : D ≫ ev 0 = 𝟙 P := by
    apply p.hom_ext
    · rw [← Category.assoc,show l ≫ D = L from p.inl_desc _ _ eq]
      exact TopCat.ext h0
    · rw [← Category.assoc,show r ≫ D = R from p.inr_desc _ _ eq]
      rfl
  have d1 : D ≫ ev 1 = g := by
    apply p.hom_ext
    · rw [← Category.assoc,show l ≫ D = L from p.inl_desc _ _ eq]
      exact TopCat.ext h1
    · rw [← Category.assoc,show r ≫ D = R from p.inr_desc _ _ eq]
      exact TopCat.ext fun y => (hy y).symm
  have H : TopCat.Homotopy (𝟙 P) g :=
    ⟨⟨fun z => D z.2 z.1,(D.hom.continuous.comp continuous_snd).eval continuous_fst⟩,
      fun z => ConcreteCategory.congr_hom d0 z,fun z => ConcreteCategory.congr_hom d1 z⟩
  exact ⟨H.symm⟩

/-- Extend the edge along the left leg. The time-one map glues with the right inclusion. -/
theorem collapseWeak (p : IsPushout S.i S.j l r) (hi : HEP S.i) :
    TopologicalWeakEquivalence (S.collapse p) := by
  obtain ⟨H,h0,he⟩ := hi (TopCat.of S.Cyl) ⟨Cyl.l,S.cl⟩
    ⟨fun z => S.edge z.1 z.2,S.ce⟩ S.e0
  change ∀ b t, H (S.i b,t) = S.edge b t at he
  let L : S.X ⟶ TopCat.of S.Cyl := TopCat.ofHom
    ⟨fun z => H (z,1),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let R : S.Y ⟶ TopCat.of S.Cyl := TopCat.ofHom ⟨Cyl.r,S.cr⟩
  have eq : S.i ≫ L = S.j ≫ R := TopCat.ext fun b => (he b 1).trans (S.e1 b)
  let d := p.desc L R eq
  have dl (z : S.X) : d (l z) = H (z,1) := ConcreteCategory.congr_hom (p.inl_desc _ _ eq) z
  have dr (z : S.Y) : d (r z) = .r z := ConcreteCategory.congr_hom (p.inr_desc _ _ eq) z
  have K : TopCat.Homotopy (𝟙 (TopCat.of S.Cyl)) (S.collapse p ≫ d) := by
    refine ⟨⟨_,S.slide_cont H he⟩,?_,?_⟩
    · intro z
      cases z with
      | l z => exact h0 z
      | r => rfl
      | m b t h k =>
        change S.edge b (max t 0) = .m b t h k
        rw [max_eq_left (show (0 : I) ≤ t from t.property.1)]
        simp [edge,h,k]
    · intro z
      cases z with
      | l z => exact (dl z).symm
      | r z => exact (dr z).symm
      | m b t h k =>
        change S.edge b (max t 1) = d (l (S.i b))
        rw [max_eq_right (show t ≤ (1 : I) from t.property.2),dl,he]
  refine topWeakOfInverse _ d K.symm (Classical.choice (S.homPush p _ ((S.collapse p).hom.comp H) ?_ ?_ ?_ ?_))
  · intro z
    change S.project l r (H (z,0)) = l z
    rw [h0]
    rfl
  · intro z
    exact congrArg (S.project l r) (dl z).symm
  · intro b t
    change S.project l r (H (S.i b,t)) = r (S.j b)
    rw [he,S.project_edge p]
    exact ConcreteCategory.congr_hom p.w b
  · intro z
    exact congrArg (S.project l r) (dr z)

theorem pushWeak {Q : TopCat.{0}} {l' : T.X ⟶ Q} {r' : T.Y ⟶ Q}
    (p : IsPushout S.i S.j l r) (q : IsPushout T.i T.j l' r') (hi : HEP S.i) (hi' : HEP T.i)
    (g : P ⟶ Q) (el : l ≫ g = x ≫ l') (er : r ≫ g = y ≫ r')
    (ha : TopologicalWeakEquivalence a) (hx : TopologicalWeakEquivalence x)
    (hy : TopologicalWeakEquivalence y) (e : S.i ≫ x = a ≫ T.i) (d : S.j ≫ y = a ≫ T.j) :
    TopologicalWeakEquivalence g := by
  apply (topTwo (S.collapse p) g).2.1 (S.collapseWeak p hi)
  have E : S.collapse p ≫ g = S.mapCyl T a x y e d ≫ T.collapse q := by
    apply TopCat.ext
    intro z
    cases z with
    | l z => exact ConcreteCategory.congr_hom el z
    | r z => exact ConcreteCategory.congr_hom er z
    | m b =>
      exact (ConcreteCategory.congr_hom el (S.i b)).trans
        (congrArg (fun z => l' z) (ConcreteCategory.congr_hom e b))
  rw [E]
  exact (topTwo _ _).1 (S.mapWeak T a x y e d ha hx hy) (T.collapseWeak q hi')

end Fork
end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Glue

namespace IndexGeometry.TOP05.ThomGluing
open ThomFunctor.Exterior.Interchange.Glue JointFoundations.FND08

/-- Unbased gluing for pushouts along closed embeddings with HEP. -/
theorem pushoutWeak : statement := by
  intro A X Y P A' X' Y' P' i j l r i' j' l' r' p q _ hi _ hi' a x y g e d el er ha hx hy
  let S : Fork := ⟨A,X,Y,i,j⟩
  let T : Fork := ⟨A',X',Y',i',j'⟩
  apply (hp g).mpr
  apply (top g).mp
  exact S.pushWeak T a x y p q hi hi' g el er
    ((top a).mpr ((hp a).mp ha)) ((top x).mpr ((hp x).mp hx)) ((top y).mpr ((hp y).mp hy)) e d

end IndexGeometry.TOP05.ThomGluing
