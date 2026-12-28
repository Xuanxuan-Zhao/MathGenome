import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HUniversal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCellCoh
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRepresentPrisms
noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
open P202Specs.UniversalCoefficientsCohomology P202Specs.CohomologyPairs
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
namespace JointTopology.Homotopy.C3_6
open Spec HUniversal.Spec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {X Y Z A : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [AddCommGroup A] {r : ℕ} {x : X} {y : Y} {z : Z}

def basedPair (f : PointedMap X Y x y) : boundaryPair X {x} ⟶ boundaryPair Y {y} :=
  ⟨TopCat.ofHom f.map,by rintro t (ht : t = x); subst t; exact f.point⟩

lemma pull_comp (k : PointedMap X Y x y) (f : PointedMap Y Z y z) (a : cohom A r z) :
    pull (f.comp k) a = pull k (pull f a) := by
  have e : chain (f.comp k) = chain k ≫ chain f :=
    BCellCoh.rel.map_comp (basedPair k) (basedPair f)
  unfold pull BCellCoh.pull
  rw [e,op_comp,Functor.map_comp,homologyMap_comp]
  rfl

lemma invariant {f g : PointedMap X Y x y} (H : f.map.HomotopicRel g.map {x})
    (a : cohom A r y) : pull f a = pull g a := by
  obtain ⟨H⟩ := H
  let p : P202Specs.PrismHomotopy.PairHomotopy (basedPair f) (basedPair g) :=
    ⟨H.toHomotopy,fun t s => (H.eq_fst t s.property).trans ((basedPair f).mapsTo s.property)⟩
  obtain ⟨_,_,h,_⟩ := P202.PrismHomotopy.relative ℤ ℤ p
  exact (congrArg (fun m => m a) (((dualFunctor ℤ A).mapHomotopy h.op).homologyMap_eq
    ((r+1 : ℕ) : ℤ))).symm

variable [CWStructure X] [CWStructure Y] {L : Subcomplex X}
open HRepresentCells.Spec HRepresentPrisms.Spec

abbrev cochain (L : Subcomplex X) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  (BCellCoh.cells L).X (n : ℤ) →ₗ[ℤ] A
def coords {n : ℕ} (b : cochain L A n) : Data L A n :=
  b.comp (BCellCoh.atNat (CCell L) n).inv.hom

/-- The cellular cochain complex uses integer indices. Transport across the extension
by zero recovers the cellular coboundary, also for cochains of degree zero. -/
lemma coords_d {n : ℕ} (b : cochain L A n) :
    coords (L := L) (n := n+1) (A := A)
      (((BCellCoh.cellular A L).d (n : ℤ) ((n+1 : ℕ) : ℤ)) b) =
      coboundary (coords (L := L) (n := n) (A := A) b) := by
  ext t
  change b (((BCellCoh.cells L).d _ _) ((BCellCoh.atNat (CCell L) (n+1)).inv t)) = _
  unfold BCellCoh.cells
  rw [extend_d_eq _ _ (BCellCoh.embedding_eq (n+1)) (BCellCoh.embedding_eq n)]
  change b ((BCellCoh.atNat (CCell L) n).inv ((CCell L).d (n+1) n
    ((BCellCoh.atNat (CCell L) (n+1)).hom ((BCellCoh.atNat (CCell L) (n+1)).inv t)))) = _
  rw [Iso.inv_hom_id_apply]
  simp only [CellChains.complex, ChainComplex.of_d]
  rfl

abbrev Cy (L : Subcomplex X) (A : Type u) [AddCommGroup A] (r : ℕ) :=
  Algebraic.cycles (BCellCoh.cellular A L) ((r+1 : ℕ) : ℤ)
abbrev values (b : Cy L A r) : Data L A (r+1) :=
  coords (n := r+1) (L := L) (A := A) b.val

lemma closed (b : Cy L A r) : HRepresentCells.Spec.delta (values b) = 0 := by
  have h := b.property
  change b.val ∈ Algebraic.cycles (BCellCoh.cellular A L) ((r+1 : ℕ) : ℤ) at h
  unfold Algebraic.cycles at h
  rw [show (ComplexShape.down ℤ).symm.next ((r+1 : ℕ) : ℤ) =
    ((r+2 : ℕ) : ℤ) by change (ComplexShape.down ℤ).prev _ = _; rw [ChainComplex.prev]; omega] at h
  change coboundary (values b) = 0
  unfold values
  rw [← coords_d, LinearMap.mem_ker.mp h]
  rfl

lemma difference (b c : Cy L A r) (he : cycleClass ℤ _ _ c = cycleClass ℤ _ _ b) :
    ∃ d : Data L A r, values c - values b = coboundary d := by
  have h := (Submodule.Quotient.eq (Algebraic.cycleBoundaries _ _)).mp
    ((quotientHomologyEquiv ℤ _ _).symm.injective he)
  change c.val - b.val ∈ Algebraic.boundaries (BCellCoh.cellular A L) ((r+1 : ℕ) : ℤ) at h
  unfold Algebraic.boundaries at h
  rw [show (ComplexShape.down ℤ).symm.prev ((r+1 : ℕ) : ℤ) = (r : ℤ) by
    change (ComplexShape.down ℤ).next _ = _; rw [ChainComplex.next]; omega] at h
  obtain ⟨d,hd⟩ := h
  refine ⟨coords (L := L) (A := A) (n := r) d,?_⟩
  rw [← coords_d,hd]
  rfl

lemma values_inj (b c : Cy L A r) (h : values b = values c) : b = c := by
  apply Subtype.ext
  change (show cochain L A (r+1) from b.val) = c.val
  apply LinearMap.ext
  intro t
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective
    (BCellCoh.atNat (CCell L) (r+1)).inv).mp inferInstance t
  exact DFunLike.congr_fun h z

abbrev contravariant (A : Type u) [AddCommGroup A] (r : ℕ) :=
  BCellCoh.rel.op ⋙ dualComplexFunctor ℤ A (.down ℤ) ⋙
    HomologicalComplex.homologyFunctor _ _ ((r+1 : ℕ) : ℤ)

def vertexIso (hL : L.carrier = {x}) : total L ≅ boundaryPair X {x} where
  hom := ⟨𝟙 _,fun _ h => hL ▸ (show _ ∈ L.carrier from h)⟩
  inv := ⟨𝟙 _,by intro t ht; change t ∈ L.carrier; rw [hL]; exact ht⟩
  hom_inv_id := by apply PairMap.ext; rfl
  inv_hom_id := by apply PairMap.ext; rfl

abbrev transport (hL : L.carrier = {x}) (m : BCellCoh.Model L)
    (a : cohom A r x) :=
  BCellCoh.comparison A m ((r+1 : ℕ) : ℤ)
    ((contravariant A r).map (vertexIso hL).hom.op a)

omit [CWStructure Y] in
lemma computes (hL : L.carrier = {x}) (m : BCellCoh.Model L)
    (a : cohom A r y) (f : PointedMap X Y x y) (p : PartialMap L (r+1) y)
    (hp : extendsMap p f.map)
    (hs : ∀ F : total L ⟶ boundaryPair Y {y}, extendsMap p F.map.hom →
      HRepresentCells.Spec.represents a (HRepresentCells.Spec.read a p) F) :
    ∃ b : Cy L A r, values b = HRepresentCells.Spec.read a p ∧
      cycleClass ℤ _ _ b = transport hL m (pull f a) := by
  obtain ⟨b,hb,hc⟩ := hs ((vertexIso hL).hom ≫ basedPair f) hp m
  refine ⟨b,LinearMap.ext hb,hc.trans ?_⟩
  have eq := congrArg (fun g => g a)
    ((contravariant A r).map_comp (basedPair f).op (vertexIso hL).hom.op)
  exact congrArg (BCellCoh.comparison A m _) eq

/-- For a sparse model use the same cellular comparison for both maps. In the
injective direction only the implication from a coboundary to a homotopy is
needed, since singular pullback already respects based homotopies. -/
lemma absolute (M : Model A r Y) (a : cohom A r M.point) (hL : L.carrier = {x})
    (s : statement x L M a) (t : test x L a) :
    classifies x (fun f => pull f a) := by
  obtain ⟨m⟩ := BCellCoh.models L
  have := (BCellCoh.isomorphism m).2 A ((r+1 : ℕ) : ℤ)
  have bij : Function.Bijective (fun c : cohom A r x => transport hL m c) :=
    (ConcreteCategory.bijective_of_isIso (BCellCoh.comparison A m ((r+1 : ℕ) : ℤ))).comp
      (ConcreteCategory.bijective_of_isIso ((contravariant A r).map (vertexIso hL).hom.op))
  obtain ⟨normal,_,_,_,glue,ext⟩ := s
  constructor
  · intro c
    obtain ⟨b,hb⟩ := P202.UniversalCoefficientsCohomology.cycleClass_surjective ℤ
      (BCellCoh.cellular A L) ((r+1 : ℕ) : ℤ) (transport hL m c)
    obtain ⟨p,hp,_⟩ := glue (values b)
    obtain ⟨f,hf,he⟩ := (ext p).2.1.mpr (by rw [hp]; exact closed b)
    let F : PointedMap X Y x M.point := ⟨f,hf⟩
    obtain ⟨d,hd,hd'⟩ := computes hL m a F p he (ext p).2.2.2
    refine ⟨F,bij.injective ?_⟩
    exact hd'.symm.trans ((congrArg (cycleClass ℤ _ _) (values_inj d b (hd.trans hp))).trans hb)
  have reduce (f : PointedMap X Y x M.point) :
      ∃ (g : PointedMap X Y x M.point) (p : PartialMap L (r+1) M.point) (b : Cy L A r),
        f.map.HomotopicRel g.map {x} ∧ extendsMap p g.map ∧
        values b = HRepresentCells.Spec.read a p ∧ cycleClass ℤ _ _ b = transport hL m (pull f a) := by
    obtain ⟨g,H,_,hg⟩ := normal f.map f.point
    let G : PointedMap X Y x M.point := ⟨g,hg x (.inl (by rw [hL]; rfl))⟩
    let p : PartialMap L (r+1) M.point :=
      ⟨TopCat.ofHom ⟨fun t => g t.val,g.continuous.comp continuous_subtype_val⟩,
        fun t ht => hg t.val ht⟩
    have he : extendsMap p G.map := fun _ => rfl
    obtain ⟨b,hb,hc⟩ := computes hL m a G p he (ext p).2.2.2
    refine ⟨G,p,b,H,he,hb,?_⟩
    rw [invariant (f := f) (g := G) H a,hc]
  intro f g
  refine ⟨fun h => ?_,fun H => invariant H a⟩
  obtain ⟨F,p,b,H,he,hb,hb'⟩ := reduce f
  obtain ⟨G,q,c,K,hk,hc,hc'⟩ := reduce g
  apply H.trans
  refine ContinuousMap.HomotopicRel.trans ?_ K.symm
  apply (t F.map G.map p q he hk).1.mpr
  rw [← hc,← hb]
  exact difference b c (by dsimp only at h; rw [hb',hc',h])

open P202Specs.SingularChains
/-- Matching the surviving characteristic disks induces an isomorphism on each
relative layer, including when there are infinitely many cells. -/
lemma layerIso (B : Subcomplex Y) (f : CellularMap X Y)
    (hf : Set.MapsTo f.map L.carrier B.carrier) (n : ℕ)
    (e : Index L n ≃ Index B n)
    (he : ∀ i t, f.map (characteristic X n i.val t) = characteristic Y n (e i).val t) :
    IsIso (layerPush L B f hf n) := by
  obtain ⟨s,hs⟩ := CellQuotients.diskSum ℤ ℤ L n n
  obtain ⟨t,ht⟩ := CellQuotients.diskSum ℤ ℤ B n n
  let k := layerPush L B f hf n
  let d := Finsupp.domLCongr (R := ℤ)
    (M := ↑(relativeHomology ℤ ℤ (P202Specs.CellularChains.referenceDiskPair.{u} n) (n : ℤ))) e
  have eq : k ∘ s = t ∘ d := by
    funext z
    simp only [Function.comp_apply]
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | single i a =>
      have h : diskMap L n i ≫ onLayer L B f hf n = diskMap B n (e i) := by
        apply PairMap.ext
        apply TopCat.hom_ext
        exact ContinuousMap.ext (fun z => Subtype.ext (he i _))
      simp only [d,hs,Finsupp.domLCongr_single,ht]
      rw [← h,Functor.map_comp]
      rfl
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (s.bijective.of_comp_iff _).mp
  rw [eq]
  exact t.bijective.comp d.bijective

lemma cellularIso (B : Subcomplex Y) (f : CellularMap X Y)
    (hf : Set.MapsTo f.map L.carrier B.carrier)
    (hi : ∀ n, IsIso (layerPush L B f hf n)) (A : Type u) [AddCommGroup A] (r : ℕ) :
    IsIso ((contravariant A r).map (onTotal L B f hf).op) := by
  obtain ⟨m⟩ := BCellCoh.models L
  obtain ⟨k⟩ := BCellCoh.models B
  obtain ⟨F,hF,h⟩ := BCellCoh.natural m k f hf
  have : ∀ n, IsIso (F.f n) := fun n => by rw [hF]; exact hi n
  have := HomologicalComplex.Hom.isIso_of_components F
  let q := ((r+1 : ℕ) : ℤ)
  have sq := h A A LinearMap.id q
  dsimp only at sq
  have idc (C : ChainComplex (ModuleCat.{u} ℤ) ℤ) :
      coefficientMap ℤ A A C LinearMap.id = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    ext a
    rfl
  erw [idc,idc,Category.comp_id,Category.comp_id] at sq
  have := (BCellCoh.isomorphism m).2 A q
  have := (BCellCoh.isomorphism k).2 A q
  have : IsIso (extendMap F (degreeEmbedding 0)) :=
    ((degreeEmbedding 0).extendFunctor _).map_isIso F
  have : IsIso (homologyMap (BCellCoh.pull A (extendMap F (degreeEmbedding 0))) q) :=
    (HomologicalComplex.homologyFunctor _ _ q).map_isIso _
  exact IsIso.of_isIso_fac_right sq

open P202.Topology.HomotopyExtension Set
/-- The collapse has one extra vertex. Relative to that vertex the other cells
correspond bijectively to the cells outside the collapsed subcomplex. -/
lemma quotientIso (B : Subcomplex X) (b : B) (A : Type u) [AddCommGroup A] (r : ℕ)
    (vertex : ∀ (T : Type u) [TopologicalSpace T] [CWStructure T] (t : T),
      t ∈ skeleton T 0 → ∃ L : Subcomplex T, L.carrier = {t}) :
    IsIso ((contravariant A r).map (collapseMap B b).op) ∧
    ∃ _ : CWStructure (HCWQuotient.Collapse B.carrier),
      HCWQuotient.proj B.carrier b.val ∈ skeleton _ 0 := by
  let T := HCWQuotient.Collapse B.carrier
  let q := HCWQuotient.proj B.carrier
  obtain ⟨pres,C,e,hv,hc⟩ := HCWQuotient.canonical B b
  let v := e 0 (.inl ⟨rfl⟩)
  have hv' : q b.val ∈ openCell T 0 v := ⟨⟨0,by simp⟩,hv _⟩
  have hx : q b.val ∈ skeleton T 0 := by
    simp only [skeleton,mem_iUnion]
    exact ⟨0,by simp,v,hv'⟩
  refine ⟨?_,C,hx⟩
  obtain ⟨D,hD⟩ := vertex T _ hx
  have hd : v ∈ D.cells 0 := selected_of_openCell_mem D v hv' (by rw [hD]; rfl)
  have maps : MapsTo q B.carrier D.carrier := by
    intro a ha
    rw [hD]
    exact (pres.2 _ _).mpr (.inr ⟨ha,b.property⟩)
  have sk : ∀ n, MapsTo q (skeletonLT X n) (skeletonLT T n) := by
    intro n a ha
    simp only [skeletonLT,mem_iUnion] at ha ⊢
    obtain ⟨m,hm,c,h⟩ := ha
    by_cases hB : c ∈ B.cells m
    · have h' : a ∈ B.carrier := mem_iUnion₂.mpr ⟨m,⟨c,hB⟩,h⟩
      rw [show q a = q b.val from (pres.2 _ _).mpr (.inr ⟨h',b.property⟩)]
      exact ⟨0,by omega,v,hv'⟩
    obtain ⟨w,rfl⟩ := h
    exact ⟨m,hm,e m (.inr ⟨c,hB⟩),w,hc m _ _⟩
  let f : CellularMap X T := ⟨⟨q,continuous_quot_mk⟩,sk⟩
  have hi (n : ℕ) : IsIso (layerPush B D f maps n) := by
    have outside (i : Index B n) : e n (.inr i) ∉ D.cells n := by
      intro h
      let w : OpenDisk n := ⟨0,by simp⟩
      let a := interiorMap X n i.val w
      have ha : q a ∈ D.carrier := mem_iUnion₂.mpr ⟨n,⟨_,h⟩,w,hc n i _⟩
      rw [hD,mem_singleton_iff] at ha
      have hB : a ∈ B.carrier := ((pres.2 a b.val).mp ha).elim
        (fun h => h.symm ▸ b.property) And.left
      exact i.property (selected_of_openCell_mem B i.val ⟨w,rfl⟩ hB)
    let j : Index B n → Index D n := fun i => ⟨_,outside i⟩
    have bij : Function.Bijective j := by
      refine ⟨fun i k h => Sum.inr.inj ((e n).injective (congrArg Subtype.val h)),?_⟩
      rintro ⟨d,hd'⟩
      obtain ⟨u,rfl⟩ := (e n).surjective d
      rcases u with ⟨⟨rfl⟩⟩ | i
      · exact (hd' hd).elim
      exact ⟨i,rfl⟩
    exact layerIso D f maps n (Equiv.ofBijective j bij) (fun i t => (hc n i t).symm)
  have := cellularIso D f maps hi A r
  have eq : collapseMap B b = onTotal B D f maps ≫ (vertexIso hD).hom := by
    apply PairMap.ext
    rfl
  rw [eq,op_comp,Functor.map_comp]
  infer_instance

omit [CWStructure Y] in
lemma extendRelative (a : cohom A r y)
    (vertex : ∀ (T : Type u) [TopologicalSpace T] [CWStructure T] (t : T),
      t ∈ skeleton T 0 → ∃ L : Subcomplex T, L.carrier = {t})
    (ha : ∀ (T : Type u) [TopologicalSpace T] [CWStructure T] (t : T),
      t ∈ skeleton T 0 → classifies t (fun f => pull f a)) : Spec.represents a := by
  refine ⟨fun T _ _ t ht => ⟨ha T t ht,fun _ _ _ _ _ k f => pull_comp k f a⟩,?_⟩
  intro T _ _ B b
  obtain ⟨hi,C,hx⟩ := quotientIso B b A r vertex
  have bij := ConcreteCategory.bijective_of_isIso ((contravariant A r).map (collapseMap B b).op)
  obtain ⟨sur,inj⟩ := ha _ _ hx
  exact ⟨bij.surjective.comp sur,fun f g => bij.injective.eq_iff.trans (inj f g)⟩

omit [CWStructure X] in
/-- Two normalized Hurewicz families agree in degree one. In higher degrees
write one volume generator as an integer multiple of the other and evaluate
both on the very same relative cube. -/
lemma scale [PathConnectedSpace X] {h k : Hure.{u}} (hh : normalized h)
    (hk : normalized k) (r : ℕ) (x : X) :
    ∃ m : ℤ, ∀ a, h r X x a = m • k r X x a := by
  cases r with
  | zero =>
    refine ⟨1,fun a => ?_⟩
    obtain ⟨q,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨_,e⟩ := hh.2.1 X x q
    obtain ⟨_,d⟩ := hk.2.1 X x q
    rw [one_smul,e,d]
  | succ n =>
    obtain ⟨z,g,f,_,hg,hf,_,he⟩ := hh.2.2
    obtain ⟨w,j,l,hw,hj,hl,_,ke⟩ := hk.2.2
    obtain ⟨e,ew⟩ := hw n
    refine ⟨e (z n),fun a => ?_⟩
    have ez : z n = e (z n) • w n := by
      apply e.injective
      rw [map_zsmul,ew,smul_eq_mul,mul_one]
    obtain ⟨q,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨t,ht,et⟩ := (hf n X x).2.2 q
    obtain ⟨u,hu,eu⟩ := (hl n X x).2.2 q
    have tu : t = u := Subtype.ext (ContinuousMap.ext (fun p => (ht p).trans (hu p).symm))
    rw [he,ke]
    erw [et,eu,tu,hg,hj,ez,map_zsmul,← ez]


lemma labelMap [PathConnectedSpace X] [PathConnectedSpace Y]
    {h : Hure.{u}} (hn : normalized h) (M : Model A r X) (N : Model A r Y)
    (a : cohom A r M.point) (b : cohom A r N.point) (ha : realizes h M a)
    (hb : realizes h N b) (f : PointedMap X Y M.point N.point) (hf : pull f b = a) :
    ∀ t, N.label (HPi.Spec.induced r f t) = M.label t := by
  intro t
  have he := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ A A
    (chain f) LinearMap.id ((r+1 : ℕ) : ℤ) b (h r X M.point t)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id,LinearMap.id_apply,
    ← hn.1 r X Y M.point N.point f t,hb] at he
  change evaluation ℤ A _ _ (pull f b) _ = _ at he
  rw [hf,ha] at he
  exact congrArg Multiplicative.ofAdd he.symm

omit [CWStructure X] [CWStructure Y] in
lemma pre {f g : PointedMap Y Z y z} (H : f.map.HomotopicRel g.map {y})
    (k : PointedMap X Y x y) : (f.comp k).map.HomotopicRel (g.comp k).map {x} := by
  obtain ⟨H⟩ := H
  exact ⟨⟨H.toHomotopy.compContinuousMap k.map,by
    intro t a ha
    change a = x at ha; subst a
    exact H.eq_fst t (show k.map x ∈ ({y} : Set Y) from k.point)⟩⟩

omit [CWStructure X] [CWStructure Y] in
lemma transfer (a : cohom A r y) (f : PointedMap Z Y z y) (g : PointedMap Y Z y z)
    (H : (g.map.comp f.map).HomotopicRel (ContinuousMap.id Z) {z})
    (K : (f.map.comp g.map).HomotopicRel (ContinuousMap.id Y) {y})
    (ha : classifies x (fun k => pull k a)) :
    classifies x (fun k => pull k (pull f a)) := by
  constructor
  · intro c
    obtain ⟨k,hk⟩ := ha.1 c
    refine ⟨g.comp k,?_⟩
    dsimp only; rw [← pull_comp]
    exact (invariant (f := (f.comp g).comp k) (g := k)
      (pre (f := f.comp g) (g := ⟨ContinuousMap.id _,rfl⟩) K k) a).trans hk
  intro i j
  refine ⟨fun e => ?_,fun h => invariant h _⟩
  have hij := (ha.2 (f.comp i) (f.comp j)).mp
    ((pull_comp i f a).trans (e.trans (pull_comp j f a).symm))
  have h (k : PointedMap X Z x z) :
      (g.map.comp (f.comp k).map).HomotopicRel k.map {x} :=
    pre (f := g.comp f) (g := ⟨ContinuousMap.id _,rfl⟩) H k
  exact (h i).symm.trans ((hij.comp_continuousMap g.map).trans (h j))

omit [CWStructure X] in
/-- Apply the comparison in both directions. The scalars commute, so the two
expressions imply surjectivity as well as injectivity without choosing signs. -/
lemma scaleBij [PathConnectedSpace X] {h k : Hure.{u}} (hh : normalized h)
    (hk : normalized k) (r : ℕ) (x : X) (bij : Function.Bijective (k r X x)) :
    Function.Bijective (h r X x) := by
  obtain ⟨m,hm⟩ := scale hh hk r x
  obtain ⟨n,hn⟩ := scale hk hh r x
  constructor
  · intro a b e
    apply bij.injective
    rw [hn,hn,e]
  intro b
  obtain ⟨a,rfl⟩ := bij.surjective b
  obtain ⟨c,hc⟩ := bij.surjective (n • k r X x a)
  exact ⟨c,by rw [hm,hc,smul_comm,← hm,← hn]⟩

open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

omit [CWStructure X] [CWStructure Y] in
lemma forgetPoint (f : PointedMap X Y x y) (n : ℕ)
    (hf : Function.Bijective (HPi.Spec.induced n f)) :
    Function.Bijective (higherInduced n (⟨f.map,rfl⟩ : PointedMap X Y x (f.map x))) := by
  rcases f with ⟨f,rfl⟩
  exact hf

lemma weak [PathConnectedSpace X] [PathConnectedSpace Y]
    (M : Model A r X) (N : Model A r Y) (f : PointedMap X Y M.point N.point)
    (h : ∀ t, N.label (HPi.Spec.induced r f t) = M.label t) :
    HPi.Spec.weakEquivalence f.map := by
  refine ⟨Function.bijective_of_subsingleton' _,?_⟩
  intro n t
  obtain ⟨p⟩ := PathConnectedSpace.joined M.point t
  apply moveBij f.map n p
  apply forgetPoint f
  by_cases hn : n = r
  · subst n
    have e : ⇑(HPi.Spec.induced r f) = N.label.symm ∘ M.label := by
      funext a
      exact (N.label.symm_apply_eq.mpr (h a).symm).symm
    rw [e]
    exact N.label.symm.bijective.comp M.label.bijective
  have := M.vanishes n hn
  have := N.vanishes n hn
  exact Function.bijective_of_subsingleton' _

lemma identify (wh : C2_3.Spec.whiteheadBased.{u})
    [PathConnectedSpace X] [PathConnectedSpace Y]
    {h : Hure.{u}} (hn : normalized h) (M : Model A r X) (N : Model A r Y)
    (a : cohom A r M.point) (b : cohom A r N.point) (ha : realizes h M a)
    (hb : realizes h N b) (rep : Spec.represents b) :
    ∃ (f : PointedMap X Y M.point N.point) (g : PointedMap Y X N.point M.point),
      pull f b = a ∧ (∀ t, N.label (HPi.Spec.induced r f t) = M.label t) ∧
      (g.map.comp f.map).HomotopicRel (ContinuousMap.id X) {M.point} ∧
      (f.map.comp g.map).HomotopicRel (ContinuousMap.id Y) {N.point} := by
  obtain ⟨f,hf⟩ := (rep.1 X M.point M.vertex).1.1 a
  have hl := labelMap hn M N a b ha hb f hf
  obtain ⟨g,hg,H,K⟩ := wh f.map (weak M N f hl) M.point N.point M.vertex N.vertex f.point
  exact ⟨f,⟨g,hg⟩,hf,hl,H,K⟩

/-- First represent on a sparse model, then pull its class back to the given
model along a label-preserving equivalence. Applying classification once
more produces the required equivalence between any two labelled models. -/
lemma assemble (wh : C2_3.Spec.whiteheadBased.{u}) (em : C3_5.Spec.existence.{u})
    (pr : HRepresentPrisms.Spec.representPrisms.{u,u})
    (classes : ∀ h : Hure.{u}, normalized h →
      ∀ (A : Type u) [AddCommGroup A] (r : ℕ) (T : Type u) [TopologicalSpace T]
        [CWStructure T] (M : Model A r T), PathConnectedSpace T ∧
          ∃! a : cohom A r M.point, realizes h M a) : Spec.representability.{u} := by
  obtain ⟨h,hn,pr⟩ := pr
  refine ⟨h,hn,?_⟩
  intro A _ r
  obtain ⟨T,_,_,P,hs⟩ := em.1 A r
  obtain ⟨hp,b,hb,tests⟩ := pr A r T P hs
  have vertex (Z : Type u) [TopologicalSpace Z] [CWStructure Z] (z : Z)
      (hz : z ∈ skeleton Z 0) := (tests Z z hz).1
  have rb : Spec.represents b := by
    apply extendRelative b vertex
    intro Z _ _ z hz
    obtain ⟨⟨L,hL⟩,test⟩ := tests Z z hz
    exact absolute P b hL (test L hL).1 (test L hL).2
  have all (Z : Type u) [TopologicalSpace Z] [CWStructure Z] (N : Model A r Z) :
      PathConnectedSpace Z ∧ ∃ a : cohom A r N.point, realizes h N a ∧
        (∀ c, realizes h N c → c = a) ∧ Spec.represents a := by
    obtain ⟨hz,a,ha,uniq⟩ := classes h hn A r Z N
    refine ⟨hz,a,ha,uniq,?_⟩
    obtain ⟨f,g,hf,_,H,K⟩ := identify wh hn N P a b ha hb rb
    rw [← hf]
    apply extendRelative _ vertex
    intro U _ _ u hu
    exact transfer b f g H K (rb.1 U u hu).1
  intro Y _ _ M
  obtain ⟨hy,a,ha,hu,ra⟩ := all Y M
  refine ⟨hy,⟨a,ha,hu,ra⟩,?_⟩
  intro Z _ _ N
  obtain ⟨hz,c,hc,_,rc⟩ := all Z N
  obtain ⟨f,g,_,hf⟩ := identify wh hn M N a c ha hc rc
  exact ⟨f,g,hf⟩

private lemma distrib {G : Type u} [AddCommGroup G] (m : ℤ) (a b : G) :
    m • (a + b) = m • a + m • b := smul_add m a b

theorem representability_conditional (pr : HRepresentPrisms.Spec.representPrisms.{u,u}) :
    Spec.representability.{u} := by
  apply assemble C2_3.whiteheadBased C3_5.existence pr
  intro h hn A _ r T _ _ M
  have hp := HUniversal.paths M
  refine ⟨hp,HUniversal.uniqueClass M ?_⟩
  obtain ⟨k,hk,first⟩ := HUniversal.comparison.{u,u}
  obtain ⟨hv,bij,add⟩ := first A r T M
  refine ⟨hv,scaleBij hn hk r M.point bij,?_⟩
  obtain ⟨m,hm⟩ := scale hn hk r M.point
  intro a b
  rw [hm,hm,hm,add]
  exact distrib m (k r T M.point a) (k r T M.point b)

end JointTopology.Homotopy.C3_6

universe v8_closure_9c13e6f3304cca4c_u0
theorem _root_.«JointTopology».«Homotopy».«C3_6».«representability» : _root_.«JointTopology».«Homotopy».«C3_6».«Spec».«representability».{v8_closure_9c13e6f3304cca4c_u0} :=
  @_root_.«JointTopology».«Homotopy».«C3_6».«representability_conditional».{v8_closure_9c13e6f3304cca4c_u0} (@_root_.«JointTopology».«Homotopy».«HRepresentPrisms».«representPrisms».{v8_closure_9c13e6f3304cca4c_u0, v8_closure_9c13e6f3304cca4c_u0})
