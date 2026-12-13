import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInertMappingTests
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInertMappingTests
open GeoVolumeTwo.Mot
abbrev Ambient := Mapping (nerve PointedArity.{u+1}) Categories.{u}
def Realizes {A B : SSet.{u}} (a : Relations.Arrow Categories.{u}) (f : A ⟶ B) : Prop :=
  ∃ (s : (a.ob 0).val = A) (t : (a.ob 1).val = B),
    eqToHom s.symm ≫ edgeFunctor a ≫ eqToHom t = f
namespace StrictEdge
open SSet CartesianMonoidalCategory GeoVolumeTwo.MotMappingCore.Pointwise

def coordinate (K : SSet.{u}) {n : ℕ} (j : Fin n) : power K n ⟶ K where
  app _ := ↾fun x => x j
  naturality _ _ _ := rfl

lemma powerQuasi {K : SSet.{u}} (hK : K.Quasicategory) (n : ℕ) :
    (power K n).Quasicategory := by
  constructor
  intro m i H hi hl
  choose f hf using fun j : Fin n => Quasicategory.hornFilling hi hl (H ≫ coordinate K j)
  let g : Δ[m+2] ⟶ power K n :=
    { app := fun _ => ↾fun x j => (f j).app _ x
      naturality := by
        intro a b t
        ext x
        funext j
        exact NatTrans.naturality_apply (f j) t x }
  refine ⟨g,?_⟩
  ext a x
  funext j
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf j) a) x

variable {X Y : InfinityCategory.{u}}

def endpoint (X Y : InfinityCategory.{u}) : Fin 2 → InfinityCategory.{u}
  | 0 => X
  | 1 => Y

def along (f : X.val ⟶ Y.val) (i j : Fin 2) (h : i ≤ j) :
    (endpoint X Y i).val ⟶ (endpoint X Y j).val :=
  match i,j with
  | 0,0 => 𝟙 _
  | 0,1 => f
  | 1,1 => 𝟙 _
  | 1,0 => False.elim (by revert h; decide)

lemma compose (f : X.val ⟶ Y.val) (i j k : Fin 2) (h : i ≤ j) (g : j ≤ k) :
    along (X := X) (Y := Y) f i j h ≫ along f j k g = along f i k (h.trans g) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | contradiction

def edge (f : X.val ⟶ Y.val) : Relations.Arrow Categories.{u} where
  ob := endpoint X Y
  act i j _ _ h := snd _ _ ≫ along f i j (((h.2 0).2.2 (h.2 0).1).2)
  inv i j _ _ h _ _ x :=
    good_map (along f i j (((h.2 0).2.2 (h.2 0).1).2)) (goodConstant _ x)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i _ _ _ _ x := by fin_cases i <;> rfl
  comp i j k m _ _ _ h g _ _ x := by
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (compose (X := X) (Y := Y) f i j k (((h.2 0).2.2 (h.2 0).1).2)
        (((g.2 0).2.2 (g.2 0).1).2)) (op m)) x).symm

lemma realizes (f : X.val ⟶ Y.val) : Realizes (edge (X := X) (Y := Y) f) f :=
  ⟨rfl,rfl,rfl⟩

def comparison (F : MonoidalDiagram.{u}) (n : ℕ) : Relations.Arrow Categories.{u} :=
  edge (X := ⟨value F n, (F.app (op ⦋0⦌) (nerveEquiv.symm ⟨n⟩) |>.ob 0).property⟩)
    (Y := ⟨power (value F 1) n, powerQuasi
      (K := value F 1) (F.app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩) |>.ob 0).property n⟩) (segalMap F n)

lemma comparison_realizes (F : MonoidalDiagram.{u}) (n : ℕ) :
    Realizes (comparison F n) (segalMap F n) := ⟨rfl,rfl,rfl⟩

end StrictEdge

namespace Inert
open SSet CartesianMonoidalCategory GeoVolumeTwo.MotMappingCore.Pointwise

variable {A B C : Type} (K : InfinityCategory.{u})

def copies (A : Type) : InfinityCategory.{u} :=
  have : K.val.Quasicategory := K.property
  ⟨nerve (Discrete (ULift.{u} A)) ⊗ K.val, productQuasi⟩

def relabel (f : A → B) : (copies K A).val ⟶ (copies K B).val :=
  nerveMap (Discrete.functor (fun x : ULift.{u} A => Discrete.mk (ULift.up.{u} (f x.down)))) ▷ K.val

lemma relabel_id : relabel K (id : A → A) = 𝟙 _ := by
  have eq : Discrete.functor (fun x : ULift.{u} A => Discrete.mk (ULift.up.{u} (id x.down))) = 𝟭 _ :=
    Discrete.functor_ext (fun _ => rfl)
  unfold relabel
  rw [eq]
  rfl

lemma relabel_comp (f : A → B) (g : B → C) :
    relabel K f ≫ relabel K g = relabel K (g ∘ f) := by rfl

abbrev Ar := PointedArity.{u+1}

def labels (n : ℕ) (a : Ar.{u}) : Fin 2 → Type
  | 0 => Fin n × ((⟨1⟩ : Ar) ⟶ a)
  | 1 => (⟨n⟩ : Ar) ⟶ a

def act (n : ℕ) {a b : Ar.{u}} (f : a ⟶ b) (i j : Fin 2) (h : i ≤ j) :
    labels n a i → labels n b j :=
  match i,j with
  | 0,0 => fun z => (z.1,z.2 ≫ f)
  | 0,1 => fun z => inert n z.1 ≫ z.2 ≫ f
  | 1,0 => False.elim (by revert h; decide)
  | 1,1 => fun z => z ≫ f

lemma act_id (n : ℕ) (a : Ar.{u}) (i : Fin 2) : act n (𝟙 a) i i le_rfl = id := by
  fin_cases i <;> funext z <;> simp [act,labels]
  · rfl
  · exact Category.comp_id (X := (⟨n⟩ : Ar)) (Y := a) z

lemma act_comp (n : ℕ) {a b c : Ar.{u}} (f : a ⟶ b) (g : b ⟶ c)
    (i j k : Fin 2) (h : i ≤ j) (e : j ≤ k) :
    act n (f ≫ g) i k (h.trans e) = act n g j k e ∘ act n f i j h := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (funext z; simp [act,labels,Function.comp_def])
  exact (Category.assoc (W := (⟨n⟩ : Ar)) (X := a) z f g).symm

variable {l : SimplexCategory} (n : ℕ) (F : ComposableArrows Ar.{u} l.len) (t : l ⟶ ⦋1⦌)

def step (i j : Index l) (h : i ≤ j) :=
  relabel K (act n (F.map (homOfLE h)) (t.toOrderHom i) (t.toOrderHom j) (t.toOrderHom.monotone h))

lemma step_id (i : Index l) : step K n F t i i le_rfl = 𝟙 _ := by
  unfold step
  rw [show homOfLE (le_refl i) = 𝟙 i from rfl,F.map_id,act_id,relabel_id]

lemma step_comp (i j k : Index l) (h : i ≤ j) (e : j ≤ k) :
    step K n F t i k (h.trans e) = step K n F t i j h ≫ step K n F t j k e := by
  unfold step
  rw [show homOfLE (h.trans e) = homOfLE h ≫ homOfLE e from rfl,F.map_comp,act_comp,relabel_comp]

def simplex : CoherentSimplex Quasicategory true l where
  ob i := copies K (labels n (F.obj i) (t.toOrderHom i))
  act i j _ _ h := snd _ _ ≫ step K n F t i j (((h.2 0).2.2 (h.2 0).1).2)
  inv i j _ _ h _ _ x :=
    good_map (step K n F t i j (((h.2 0).2.2 (h.2 0).1).2)) (goodConstant _ x)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i m _ _ _ x := ConcreteCategory.congr_hom (NatTrans.congr_app (step_id K n F t i) (op m)) x
  comp i j k m _ _ _ h g _ _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (step_comp K n F t i j k
      (((h.2 0).2.2 (h.2 0).1).2) (((g.2 0).2.2 (g.2 0).1).2)) (op m)) x

def prism : nerve Ar.{u} ⊗ Δ[1] ⟶ Categories.{u} where
  app m := ↾fun x => simplex (l := m.unop) K n x.1 (stdSimplex.objEquiv x.2)
  naturality _ _ _ := rfl

def arrow : Relations.Arrow Ambient.{u} := yonedaEquiv (MonoidalClosed.curry (prism K n))

def side (i : Fin 2) : MonoidalDiagram.{u} where
  app m := ↾fun x => simplex (l := m.unop) K n x (m.unop.const ⦋1⦌ i)
  naturality _ _ _ := rfl

open MonoidalClosed
lemma endpoint (i : Fin 2) : Ambient.δ i (arrow K n) =
    Named (side K n ((SimplexCategory.δ i).toOrderHom 0)) := by
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,arrow,Equiv.symm_apply_apply,yonedaEquiv_symm_zero,
    MotMappingCore.constName,name,← curry_natural_left,← curry_natural_left]
  congr 1
  ext m x
  change simplex K n x.1 _ = simplex K n x.1 _
  congr 1
  ext : 2
  funext j
  have : (stdSimplex.objEquiv x.2).toOrderHom j = 0 := Subsingleton.elim (α := Fin 1) _ _
  change (SimplexCategory.δ i).toOrderHom ((stdSimplex.objEquiv x.2).toOrderHom j) = (SimplexCategory.δ i).toOrderHom 0
  rw [this]

lemma source : Ambient.δ 1 (arrow K n) = Named (side K n 0) := endpoint K n 1

lemma target : Ambient.δ 0 (arrow K n) = Named (side K n 1) := endpoint K n 0

def family (d : ℕ → Vertex Categories.{u}) (n m : ℕ) :=
  arrow (d m |>.ob 0) n

open GeoVolumeTwo.MotYonedaFree.Transport

/-- The outstanding mapping-space computation for the explicit prism. -/
def EvaluationTest (d : ℕ → Vertex Categories.{u}) : Prop :=
  ∀ (x : Vertex Ambient.{u}) (n m : ℕ),
    let a := StrictEdge.comparison (unname x) n
    Relations.Orthogonal (family d n m) x ↔
      ∃ (p : mappingSpace (d m) (Categories.δ 1 a) ⟶ mappingSpace (d m) (Categories.δ 0 a))
        (h : mappingSpace (d m) (Categories.δ 1 a) ⟶ Mapping Δ[2] Categories),
        Mot.WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
        h ≫ edgeRestriction _ 0 = SSet.const (Named (yonedaEquiv.symm a)) ∧
        h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

lemma comparisonsOfEvaluation (lev : SmallCategories.Expected.levels.{u})
    (testProof : ∀ d : ℕ → Vertex Categories.{u}, (∀ m, underlying (d m) = Δ[m]) → EvaluationTest d) :
    Mot.InertMappingTests.Expected.comparisons.{u} := by
  obtain ⟨d,hd,_⟩ := lev
  exact ⟨family d,d,hd,fun x n =>
    ⟨_,StrictEdge.comparison_realizes (unname x) n,testProof d hd x n⟩⟩

end Inert
lemma ambientQuasi (pres : SmallCategories.Expected.presentable.{u}) :
    Ambient.{u}.Quasicategory := by
  obtain ⟨κ,h⟩ := pres.1
  have := h.1
  exact MotMappingCore.exponentials.2 _ _

namespace Triangle
open GeoVolumeTwo.MotYonedaFree SSet CartesianMonoidalCategory
lemma catVertex {a b : Vertex Categories.{u}} (e : underlying a = underlying b) : a = b := by
  have h : a.ob = b.ob := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact Subtype.ext e
  cases a with
  | mk o act inv nat unit comp =>
    cases b with
    | mk p act' inv' nat' unit' comp' =>
      change o = p at h
      subst p
      apply CoherentSimplex.ext_act
      · rfl
      apply heq_of_eq
      change act = act'
      funext i j m s hs
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
      ext l z
      let f := SSet.stdSimplex.objEquiv z.1
      have k : Admissible i i (s ∘ f.toOrderHom) :=
        ⟨hs.1.comp f.toOrderHom.monotone,fun _ => hs.2 _⟩
      have v := (unit i _ _ k (MotMappingCore.LongHom.singletonFlag k) z.2).trans
        (unit' i _ _ k (MotMappingCore.LongHom.singletonFlag k) z.2).symm
      rw [nat _ _ _ _ hs _ f k,nat' _ _ _ _ hs _ f k] at v
      change (act i i m s hs).app l (SSet.stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
        (act' i i m s hs).app l (SSet.stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at v
      rw [Category.id_comp,show SSet.stdSimplex.objEquiv.{u}.symm f = z.1 from
        SSet.stdSimplex.objEquiv.symm_apply_apply _] at v
      exact v

open GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.Mot.MappingUniversal
open SSet

lemma constEnd {C T : SSet.{u}} (e : Relations.Arrow C) (i : Fin 2) :
    SSet.const (X := T) (Named (yonedaEquiv.symm e)) ≫ evalAt C 1 i =
      SSet.const (C.δ i.rev e) := by
  rw [SSet.const_comp]
  apply congrArg
  refine (Contraction.evalNamed (J := Δ[1]) (stdSimplex.const 1 i _) (yonedaEquiv.symm e)).trans ?_
  have w : stdSimplex.const 1 i (op ⦋0⦌) = stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ i.rev) := by
    apply stdSimplex.ext
    intro j
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    fin_cases i <;> rfl
  rw [w]
  rfl

/-- Restrict maps along an edge after applying a functor. This construction
keeps all parameters of the mapping space and the witnessing 2-simplex. -/
lemma restriction_exists {C D : SSet.{u}} [D.Quasicategory] (q : C ⟶ D) (x y : Vertex C)
    (a : Relations.Arrow D) (t : D.δ 0 a = q.app _ x) :
    ∃ (p : mappingSpace x y ⟶ mappingSpace (D.δ 1 a) (q.app _ y))
      (h : mappingSpace x y ⟶ Mapping Δ[2] D),
      h ≫ edgeRestriction _ 2 = SSet.const (Named (yonedaEquiv.symm a)) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints x y ≫ (ihom Δ[1]).map q ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  let b := SSet.const (X := mappingSpace x y) (Named (yonedaEquiv.symm a))
  let c := forgetEndpoints x y ≫ act q
  have e := MappingUniversal.mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at e
  have bs : b ≫ src D = SSet.const (D.δ 1 a) := constEnd a 0
  have bt : b ≫ tgt D = SSet.const (D.δ 0 a) := constEnd a 1
  have cs : c ≫ src D = SSet.const (q.app _ x) := by
    rw [show c = forgetEndpoints x y ≫ act q from rfl,src,MappingUniversal.ev]
    rw [show evalAt C 1 0 = src C from rfl,e.1,SSet.const_comp]
  have ct : c ≫ tgt D = SSet.const (q.app _ y) := by
    rw [show c = forgetEndpoints x y ≫ act q from rfl,tgt,MappingUniversal.ev]
    rw [show evalAt C 1 1 = tgt C from rfl,e.2,SSet.const_comp]
  obtain ⟨h,l,r⟩ := compose b c (by rw [bt,cs,t])
  obtain ⟨s,u,_⟩ := faceEnds h
  rw [l,bs] at s
  rw [r,ct] at u
  exact ⟨restrictTo _ s u,h,l,r,rfl⟩

end Triangle
namespace Evaluation
open GeoVolumeTwo.MotMappingCore Pointwise.Comparison
open GeoVolumeTwo.MotYonedaFree.Transport
open GeoVolumeTwo.MotMappingCopowers
open SSet

variable {A B C : SSet.{u}}

lemma weak_comp [A.KanComplex] [B.KanComplex] [C.KanComplex] {a : A ⟶ B} {b : B ⟶ C}
    (ha : Mot.WeakEquivalence a) (hb : Mot.WeakEquivalence b) : Mot.WeakEquivalence (a ≫ b) :=
  (MotKan.weakIso _).mpr (((MotKan.weakIso _).mp ha).comp ((MotKan.weakIso _).mp hb))

lemma cancel_left [A.KanComplex] [B.KanComplex] [C.KanComplex] {a : A ⟶ B} {b : B ⟶ C}
    (ha : Mot.WeakEquivalence a) (h : Mot.WeakEquivalence (a ≫ b)) : Mot.WeakEquivalence b := by
  obtain ⟨r,s,t⟩ := inverse a ha
  have hr := isoOfInverse r a (.symm _ _ (.rel _ _ s)) (.symm _ _ (.rel _ _ t))
  have w := weak_comp hr h
  rw [← Category.assoc] at w
  have e : Rel b ((r ≫ a) ≫ b) := by
    simpa only [Category.id_comp] using post (.rel _ _ s) b
  exact (MotKan.weakIso _).mpr ((moveIso e).mpr ((MotKan.weakIso _).mp w))

/-- A test by postcomposition, written with a parameterized triangle. -/
def Post (a : Relations.Arrow C) (d : Vertex C)
    (f : mappingSpace d (C.δ 1 a) ⟶ mappingSpace d (C.δ 0 a)) : Prop :=
  ∃ t : mappingSpace d (C.δ 1 a) ⟶ Tri C,
    t ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
    t ≫ edgeRestriction _ 0 = SSet.const (Named (yonedaEquiv.symm a)) ∧
    t ≫ edgeRestriction _ 1 = f ≫ forgetEndpoints _ _

lemma post_exists [C.Quasicategory] (a : Relations.Arrow C) (d : Vertex C) :
    ∃ f, Post a d f := by
  let X := mappingSpace d (C.δ 1 a)
  let r := SSet.const (X := X) (Named (yonedaEquiv.symm a))
  have rs : r ≫ src C = SSet.const (C.δ 1 a) := Triangle.constEnd a 0
  have rt : r ≫ tgt C = SSet.const (C.δ 0 a) := Triangle.constEnd a 1
  have e := MappingUniversal.mem (𝟙 (mappingSpace d (C.δ 1 a)))
  rw [Category.id_comp] at e
  obtain ⟨t,l,h⟩ := compose (forgetEndpoints d (C.δ 1 a)) r (e.2.trans rs.symm)
  have k := (faceEnds t).1
  have j := (faceEnds t).2.1
  rw [l,e.1] at k
  rw [h,rt] at j
  exact ⟨MappingUniversal.restrictTo _ k j,t,l,h,rfl⟩

lemma pre_exists [A.Quasicategory] (r : Relations.Arrow A) (z : Vertex A) :
    ∃ f, Relations.Restriction r z f := by
  obtain ⟨f,t,l,h,w⟩ := Triangle.restriction_exists (𝟙 A) (A.δ 0 r) z r rfl
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  exact ⟨f,t,l,h,w⟩

/-- Commutativity up to homotopy suffices. In particular no compatibility
between independent choices of triangle fillers needs to be imposed. -/
lemma test [A.Quasicategory] [C.Quasicategory] (r : Relations.Arrow A) (z : Vertex A)
    (a : Relations.Arrow C) (d : Vertex C)
    (p : mappingSpace (A.δ 0 r) z ⟶ mappingSpace d (C.δ 1 a))
    (q : mappingSpace (A.δ 1 r) z ⟶ mappingSpace d (C.δ 0 a))
    (hp : Mot.WeakEquivalence p) (hq : Mot.WeakEquivalence q)
    (f : mappingSpace (A.δ 0 r) z ⟶ mappingSpace (A.δ 1 r) z)
    (g : mappingSpace d (C.δ 1 a) ⟶ mappingSpace d (C.δ 0 a))
    (hf : Relations.Restriction r z f) (hg : Post a d g) (comm : Rel (f ≫ q) (p ≫ g)) :
    Relations.Orthogonal r z ↔ ∃ b, Mot.WeakEquivalence b ∧ Post a d b := by
  have := Pointwise.mappingKan (A.δ 0 r) z
  have := Pointwise.mappingKan (A.δ 1 r) z
  have := Pointwise.mappingKan d (C.δ 1 a)
  have := Pointwise.mappingKan d (C.δ 0 a)
  have square : Mot.WeakEquivalence (f ≫ q) ↔ Mot.WeakEquivalence (p ≫ g) := by
    rw [MotKan.weakIso,MotKan.weakIso]
    exact moveIso comm
  constructor
  · rintro ⟨b,⟨s,u,v,w⟩,hb⟩
    obtain ⟨t,l,h,k⟩ := hf
    have ef := comparisonWeak hb s t w k (u.trans l.symm) (v.trans h.symm)
    exact ⟨g,cancel_left hp (square.mp (weak_comp ef hq)),hg⟩
  · rintro ⟨b,hb,s,u,v,w⟩
    obtain ⟨t,l,h,k⟩ := hg
    have eg := comparisonWeak hb s t w k (u.trans l.symm) (v.trans h.symm)
    exact ⟨f,hf,cancelWeak hq (square.mpr (weak_comp hp eg))⟩


open CartesianMonoidalCategory GeoVolumeTwo.MotYonedaFree

def arity (j : ℕ) := MappingCore.evaluate (J := nerve PointedArity.{u+1}) Categories.{u}
    (nerveEquiv.symm ⟨j⟩)

/-- The inclusion of one labelled copy as an actual arrow of Cat. -/
def includeCopy (d : Vertex Categories.{u}) {I : Type} (i : I) :
    Relations.Arrow Categories.{u} :=
  StrictEdge.edge (X := d.ob 0) (Y := Inert.copies (d.ob 0) I)
    (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm
      (Discrete.mk (ULift.up.{u} i)))) (𝟙 _))

lemma include_source (d : Vertex Categories.{u}) {I : Type} (i : I) :
    Categories.δ 1 (includeCopy d i) = d := Triangle.catVertex rfl

lemma include_target (d : Vertex Categories.{u}) (n j : ℕ) (b : Fin 2)
    (i : Inert.labels n (⟨j⟩ : Inert.Ar.{u}) b) :
    Categories.δ 0 (includeCopy d i) =
      (arity j).app _ (Named (Inert.side (d.ob 0) n b)) := by
  refine Eq.trans ?_ (Contraction.evalNamed
    (J := nerve PointedArity.{u+1}) (nerveEquiv.symm ⟨j⟩) (Inert.side (d.ob 0) n b)).symm
  exact Triangle.catVertex rfl

lemma eval_at_source (x : Vertex Ambient.{u}) (n : ℕ) :
    (arity n).app _ x = Categories.δ 1 (StrictEdge.comparison (unname x) n) := by
  have h := Contraction.evalNamed (J := nerve PointedArity.{u+1}) (nerveEquiv.symm ⟨n⟩) (unname x)
  rw [namedUnname] at h
  exact h.trans (Triangle.catVertex rfl)

/-- This formulation allows endpoint identifications without changing any
of the three edges in the triangle. -/
lemma restriction_at [C.Quasicategory] (q : A ⟶ C) (x y : Vertex A) (a : Relations.Arrow C)
    (s t : Vertex C) (hs : C.δ 1 a = s) (hx : C.δ 0 a = q.app _ x) (ht : q.app _ y = t) :
    ∃ (p : mappingSpace x y ⟶ mappingSpace s t)
      (h : mappingSpace x y ⟶ Tri C),
      h ≫ edgeRestriction _ 2 = SSet.const (Named (yonedaEquiv.symm a)) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints x y ≫ (ihom Δ[1]).map q ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  subst s t
  exact Triangle.restriction_exists q x y a hx

abbrev identityCopy (d : Vertex Categories.{u}) (n : ℕ) :=
  includeCopy d (𝟙 (⟨n⟩ : Inert.Ar.{u}))

lemma atIdentity [Categories.{u}.Quasicategory] (d : Vertex Categories.{u}) (n : ℕ)
    (x : Vertex Ambient.{u}) :
    let r := Inert.arrow (d.ob 0) n
    let a := StrictEdge.comparison (unname x) n
    ∃ (p : mappingSpace (Ambient.δ 0 r) x ⟶ mappingSpace d (Categories.δ 1 a))
      (h : mappingSpace (Ambient.δ 0 r) x ⟶ Tri Categories),
      h ≫ edgeRestriction _ 2 = SSet.const (Named (yonedaEquiv.symm (identityCopy d n))) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (arity n) ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  apply restriction_at (arity n) _ x (identityCopy d n) _ _ (include_source d _) _ (eval_at_source x n)
  rw [Inert.target]
  exact include_target d n n 1 (𝟙 (⟨n⟩ : Inert.Ar.{u}))

lemma atSummand [Categories.{u}.Quasicategory] (d : Vertex Categories.{u}) (n : ℕ)
    (x : Vertex Ambient.{u}) (i : Fin n) :
    let r := Inert.arrow (d.ob 0) n
    ∃ (p : mappingSpace (Ambient.δ 1 r) x ⟶ mappingSpace d ((arity 1).app _ x))
      (h : mappingSpace (Ambient.δ 1 r) x ⟶ Tri Categories),
      h ≫ edgeRestriction _ 2 = SSet.const (Named (yonedaEquiv.symm
        (includeCopy d (i,𝟙 (⟨1⟩ : Inert.Ar.{u}))))) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (arity 1) ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  apply restriction_at (arity 1) _ x (includeCopy d (i,𝟙 (⟨1⟩ : Inert.Ar.{u}))) _ _
    (include_source d _) _ rfl
  rw [Inert.source]
  exact include_target d n 1 0 (i,𝟙 (⟨1⟩ : Inert.Ar.{u}))


/-- The remaining Yoneda calculation can use arbitrary choices of top
and bottom composites. The left comparison is evaluation at the identity. -/
def Square (pres : SmallCategories.Expected.presentable.{u}) (d : Vertex Categories.{u})
    (n : ℕ) (x : Vertex Ambient.{u}) : Prop :=
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := ambientQuasi pres
  let r := Inert.arrow (d.ob 0) n
  let a := StrictEdge.comparison (unname x) n
  let p := (atIdentity d n x).choose
  let f := (pre_exists r x).choose
  let g := (post_exists a d).choose
  Mot.WeakEquivalence p ∧
    ∃ q : mappingSpace (Ambient.δ 1 r) x ⟶ mappingSpace d (Categories.δ 0 a),
      Mot.WeakEquivalence q ∧ Rel (f ≫ q) (p ≫ g)

lemma comparisons_of_square (pres : SmallCategories.Expected.presentable.{u})
    (lev : SmallCategories.Expected.levels.{u})
    (sq : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}), Square pres d n x) : Mot.InertMappingTests.Expected.comparisons.{u} := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := ambientQuasi pres
  apply Inert.comparisonsOfEvaluation lev
  intro d hd x n m
  obtain ⟨hp,q,hq,comm⟩ := sq (d m) m (hd m) n x
  let r := Inert.arrow ((d m).ob 0) n
  let a := StrictEdge.comparison (unname x) n
  have h := test r x a (d m) _ q hp hq _ _ (pre_exists r x).choose_spec
    (post_exists a (d m)).choose_spec comm
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨b,hb,t,w⟩
    exact ⟨b,t,hb,w⟩
  · rintro ⟨b,t,hb,w⟩
    exact ⟨b,hb,t,w⟩

end Evaluation
end GeoVolumeTwo.MotInertMappingTests

namespace GeoVolumeTwo.MotInertMappingTests.Initial
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.MotMappingPointwise Family MappingUniversal Pointwise Pointwise.Comparison
open GeoVolumeTwo.MotMappingCopowers hiding turn
open MonoidalClosed Diagram
open GeoVolumeTwo.MotMappingPointwise.Border
set_option maxHeartbeats 250000

variable {A C J : SSet.{u}}

/-- A contraction starting at the section gives an equivalence on maps
out of fixed objects. Its inverse extends an arrow by the section and
then composes with the component of the contraction at the target. -/
lemma restrict_weak [A.Quasicategory] [C.Quasicategory] {r : C ⟶ A} {g : A ⟶ C}
    (H : C ⟶ Arr C) (s : H ≫ src C = r ≫ g) (t : H ≫ tgt C = 𝟙 _)
    (rg : g ≫ r = 𝟙 A)
    (x y : Vertex C) (hx : g.app (op ⦋0⦌) (r.app (op ⦋0⦌) x) = x)
    (v : H.app (op ⦋0⦌) x = frozen Δ[1] x)
    (u : (act r).app (op ⦋0⦌) (H.app (op ⦋0⦌) y) = frozen Δ[1] (r.app (op ⦋0⦌) y)) :
    WeakEquivalence (onMaps r x y) := by
  have := mappingKan (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  have := mappingKan x y
  let p := forgetEndpoints x y
  let d := forgetEndpoints (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  have ps : p ≫ src C = SSet.const x := (mem (𝟙 _)).1
  have pt : p ≫ tgt C = SSet.const y := (mem (𝟙 _)).2
  have ds : d ≫ src A = SSet.const (r.app (op ⦋0⦌) x) := (mem (𝟙 _)).1
  have dt : d ≫ tgt A = SSet.const (r.app (op ⦋0⦌) y) := (mem (𝟙 _)).2
  have sy := ConcreteCategory.congr_hom (NatTrans.congr_app s (op ⦋0⦌)) y
  have ty := ConcreteCategory.congr_hom (NatTrans.congr_app t (op ⦋0⦌)) y
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.id_app,ConcreteCategory.id_apply] at sy ty
  obtain ⟨j,l,m⟩ := Pointwise.Comparison.compose (d ≫ act g) (SSet.const (H.app (op ⦋0⦌) y))
    (by rw [const_comp,sy,tgt,ev,dt,const_comp])
  let a := restrictTo (j ≫ edgeRestriction C 1) (x := x) (y := y)
    (by rw [(faceEnds j).1,l,src,ev,ds,const_comp,hx])
    (by rw [(faceEnds j).2.1,m,const_comp,ty])
  apply isoOfInverse (onMaps r x y) a
  · let W := p ≫ act H
    have b : Square.tri W 0 ≫ edgeRestriction C 2 = SSet.const (frozen Δ[1] x) := by
      unfold W; rw [Square.bottom,src,ev,ps,const_comp,v]
    have e : Square.tri W 0 ≫ edgeRestriction C 0 = p := by
      unfold W; rw [Square.right,actComp,t,act,CategoryTheory.Functor.map_id,Category.comp_id]
    have k : Square.tri W 1 ≫ edgeRestriction C 2 = p ≫ act (r ≫ g) := by
      unfold W; rw [Square.left,actComp,s]
    have w : Square.tri W 1 ≫ edgeRestriction C 0 = SSet.const (H.app (op ⦋0⦌) y) := by
      unfold W; rw [Square.top,tgt,ev,pt,const_comp]
    let h := restrictTo (Square.tri W 0 ≫ edgeRestriction C 1) (x := x) (y := y)
      (by rw [(faceEnds _).1,b,← deg0 p _ ps,← (faceEnds _).1,degId 0 p 1 (.inr rfl),ps])
      (by rw [(faceEnds _).2.1,e,pt])
    refine .trans _ h _ (sameComposite (onMaps r x y ≫ j) (Square.tri W 1) ?_
      (Square.seam W).symm ?_ ?_) (sameComposite (Square.tri W 0) (deg 0 p) rfl
        (degId 0 p 1 (.inr rfl)) ?_ ?_)
    · rfl
    · rw [Category.assoc,l,k,← actComp,← Category.assoc]; rfl
    · rw [Category.assoc,m,comp_const,w]
    · rw [b,deg0 p _ ps]
    · rw [e,degId 0 p 0 (.inl rfl)]
  · apply sameComposite (j ≫ (ihom Δ[2]).map r) (deg 1 d)
    · rw [postFace,Category.assoc a,onMaps_eq]; rfl
    · exact degId 1 d 1 (.inl rfl)
    · rw [postFace,l,actComp,rg,act,CategoryTheory.Functor.map_id,Category.comp_id,
        degId 1 d 2 (.inr rfl)]
    · rw [postFace,m,const_comp,u,deg1 d _ dt]

lemma evaluation [C.Quasicategory] (j : Vertex J) (η : J ⟶ Arr J)
    (hs : η ≫ src J = SSet.const j) (ht : η ≫ tgt J = 𝟙 J)
    (hj : η.app (op ⦋0⦌) j = frozen Δ[1] j) (x : Vertex C) (f : J ⟶ C) :
    WeakEquivalence (onMaps (Diagram.evaluate C j) ((diagonal J C).app (op ⦋0⦌) x) (Named f)) := by
  refine restrict_weak (induced C η) ?_ ?_ (diagEval C j) _ _ ?_
    (inducedConstant η x) (evalComponent η j f ?_)
  · rw [src,inducedEnd,show η ≫ evalAt J 1 0 = _ from hs,preConst]
  · rw [tgt,inducedEnd,show η ≫ evalAt J 1 1 = _ from ht,pre_id]; rfl
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (diagEval C j) (op ⦋0⦌)) x
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.id_app,ConcreteCategory.id_apply] at h
    rw [h]
  · rw [NatTrans.comp_app,ConcreteCategory.comp_apply,hj,frozenAct]

section
variable {B : Type u} [Category.{0} B] {o : B} (h : Limits.IsInitial o)

def stage (o b : B) : Fin 2 → B
  | 0 => o
  | 1 => b

def advance {a b : B} (f : a ⟶ b) (i j : Fin 2) (e : i ≤ j) :
    stage o a i ⟶ stage o b j :=
  match i,j with
  | 0,0 => 𝟙 o
  | 0,1 => h.to b
  | 1,0 => False.elim (by revert e; decide)
  | 1,1 => f

lemma advance_id (b : B) (i : Fin 2) :
    advance h (𝟙 b) i i le_rfl = 𝟙 _ := by fin_cases i <;> rfl

lemma advance_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (i j k : Fin 2)
    (e : i ≤ j) (d : j ≤ k) :
    advance h (f ≫ g) i k (e.trans d) = advance h f i j e ≫ advance h g j k d := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | rfl | apply h.hom_ext

def path {l : SimplexCategory} (t : l ⟶ ⦋1⦌) (F : ComposableArrows B l.len) :
    ComposableArrows B l.len where
  obj i := stage o (F.obj i) (t.toOrderHom i)
  map {i j} f := advance h (F.map f) _ _ (t.toOrderHom.monotone (leOfHom f))
  map_id i := by rw [F.map_id,advance_id]
  map_comp f g := by rw [F.map_comp,advance_comp]

def line : Δ[1] ⊗ nerve B ⟶ nerve B where
  app m := ↾fun z => path h (l := m.unop) (stdSimplex.objEquiv z.1) z.2
  naturality _ _ _ := rfl

lemma fixed : (curry (line h)).app (op ⦋0⦌) (nerveEquiv.symm o) = frozen Δ[1] (nerveEquiv.symm o) := by
  let j : Vertex (nerve B) := nerveEquiv.symm o
  have e : SSet.const (X := pt) j ≫ curry (line h) = SSet.const (frozen Δ[1] j) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,frozenEq]
    ext m z
    change path h (l := m.unop) (stdSimplex.objEquiv z.1)
      ((SSet.const (X := pt) j).app m z.2) = (SSet.const (X := Δ[1] ⊗ pt) j).app m z
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro i
      change stage o o ((stdSimplex.objEquiv z.1).toOrderHom i) = o
      generalize (stdSimplex.objEquiv z.1).toOrderHom i = k
      fin_cases k <;> rfl
    · intro i k f
      apply (cancel_epi (eqToHom (show o = stage o o ((stdSimplex.objEquiv z.1).toOrderHom i) by
        generalize (stdSimplex.objEquiv z.1).toOrderHom i = a
        fin_cases a <;> rfl))).mp
      apply h.hom_ext
  rw [const_comp] at e
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at w
  exact w

include h in
lemma nerve_evaluation [C.Quasicategory] (x : Vertex C) (f : nerve B ⟶ C) :
    WeakEquivalence (onMaps (Diagram.evaluate C (J := nerve B) (nerveEquiv.symm o))
      ((diagonal (nerve B) C).app _ x) (Named f)) := by
  apply evaluation _ (curry (line h)) _ _ (fixed h)
  · rw [src,← end_uncurry,uncurry_curry]
    rfl
  · rw [tgt,← end_uncurry,uncurry_curry]
    rfl

end

section
variable {B : Type u} [Category.{0} B] (b : B)

def base : nerve (Under b) ⟶ nerve B := nerveMap (Under.forget b)
def origin : Vertex (nerve (Under b)) := nerveEquiv.symm (Under.mk (𝟙 b))

lemma origin_base : (base b).app _ (origin b) = nerveEquiv.symm b := by
  apply nerveEquiv.injective
  rfl

/-- Evaluation on the category of elements of the covariant representable. -/
theorem under_weak [C.Quasicategory] (x : Vertex C) (f : nerve B ⟶ C) :
    WeakEquivalence (onMaps (Diagram.evaluate C (origin b))
      ((diagonal _ C).app _ x) (Named (base b ≫ f))) :=
  nerve_evaluation Under.mkIdInitial x (base b ≫ f)

end
end GeoVolumeTwo.MotInertMappingTests.Initial

namespace GeoVolumeTwo.MotInertMappingTests.Element
open GeoVolumeTwo.Mot Inert SSet
open CartesianMonoidalCategory MonoidalClosed GeoVolumeTwo.MotMappingCore.Pointwise
open Initial

variable (K : InfinityCategory.{u}) {n : ℕ} {a : Ar.{u}} {b : Fin 2} (z : labels n a b)

def insert {I : Type} (i : I) : K.val ⟶ (copies K I).val :=
  CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm
    (Discrete.mk (ULift.up.{u} i)))) (𝟙 _)

lemma insert_relabel {I R : Type} (i : I) (f : I → R) :
    insert K i ≫ relabel K f = insert K (f i) := by
  change _ ≫ (nerveMap _ ▷ K.val) = _
  unfold insert
  rw [lift_whiskerRight]
  erw [SSet.const_comp]
  rfl

def obj (n : ℕ) (b : Fin 2) (c : Ar.{u}) : Fin 2 → InfinityCategory.{u} :=
  StrictEdge.endpoint K (copies K (labels n c b))

def step {c d : Under a} (f : c ⟶ d) (i j : Fin 2) (h : i ≤ j) :
    (obj K n b c.right i).val ⟶ (obj K n b d.right j).val :=
  match i,j with
  | 0,0 => 𝟙 _
  | 0,1 => insert K (Inert.act n d.hom b b le_rfl z)
  | 1,1 => relabel K (Inert.act n f.right b b le_rfl)
  | 1,0 => False.elim (by revert h; decide)

lemma step_unit (c : Under a) (i : Fin 2) : step K z (𝟙 c) i i le_rfl = 𝟙 _ := by
  fin_cases i
  · rfl
  · change relabel K (Inert.act n (𝟙 c.right) b b le_rfl) = 𝟙 _
    rw [Inert.act_id,relabel_id]

lemma step_comp {c d e : Under a} (f : c ⟶ d) (g : d ⟶ e) (i j k : Fin 2)
    (h : i ≤ j) (l : j ≤ k) :
    step K z (f ≫ g) i k (h.trans l) = step K z f i j h ≫ step K z g j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try first | contradiction | rfl
  · change insert K (Inert.act n e.hom b b le_rfl z) =
      insert K (Inert.act n d.hom b b le_rfl z) ≫ relabel K (Inert.act n g.right b b le_rfl)
    rw [insert_relabel,← Under.w g,Inert.act_comp n _ _ b b b le_rfl le_rfl]
    rfl
  · change relabel K (Inert.act n (f.right ≫ g.right) b b le_rfl) =
      relabel K (Inert.act n f.right b b le_rfl) ≫ relabel K (Inert.act n g.right b b le_rfl)
    rw [Inert.act_comp n _ _ b b b le_rfl le_rfl,relabel_comp]

def cell {l : SimplexCategory} (F : ComposableArrows (Under a) l.len) (t : l ⟶ ⦋1⦌) :
    CoherentSimplex Quasicategory true l where
  ob i := obj K n b (F.obj i).right (t.toOrderHom i)
  act i j _ _ h := snd _ _ ≫ step K z (F.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2)))
    _ _ (t.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2))
  inv i j _ _ h _ _ x := good_map (step K z (F.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2)))
    _ _ (t.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2))) (goodConstant _ x)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i m _ _ _ x := by
    have e := step_unit K z (F.obj i) (t.toOrderHom i)
    rw [← F.map_id] at e
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op m)) x
  comp i j k m _ _ _ h g _ _ x := by
    have e := step_comp K z (F.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2)))
      (F.map (homOfLE (((g.2 0).2.2 (g.2 0).1).2))) _ _ _
      (t.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2))
      (t.toOrderHom.monotone (((g.2 0).2.2 (g.2 0).1).2))
    rw [← F.map_comp] at e
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op m)) x

def cone : nerve (Under a) ⊗ Δ[1] ⟶ Categories.{u} where
  app m := ↾fun x => cell K z (l := m.unop) x.1 (stdSimplex.objEquiv x.2)
  naturality _ _ _ := rfl

abbrev diagrams (a : Ar.{u}) := Mapping (nerve (Under a)) Categories.{u}

def arrow : Relations.Arrow (diagrams a) := yonedaEquiv (curry (cone K z))

lemma endpoint (i : Fin 2) : (diagrams a).δ i (arrow K z) =
    Named (show nerve (Under a) ⟶ Categories from
      { app := fun m => ↾fun F => cell K z (l := m.unop) F
          (m.unop.const ⦋1⦌ ((SimplexCategory.δ i).toOrderHom 0))
        naturality := by intros; rfl }) := by
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,arrow,Equiv.symm_apply_apply,yonedaEquiv_symm_zero,
    MotMappingCore.constName,name,← curry_natural_left,← curry_natural_left]
  congr 1
  ext m x
  change cell K z x.1 _ = cell K z x.1 _
  congr 1
  ext : 2
  funext j
  have : (stdSimplex.objEquiv x.2).toOrderHom j = 0 := Subsingleton.elim (α := Fin 1) _ _
  change (SimplexCategory.δ i).toOrderHom ((stdSimplex.objEquiv x.2).toOrderHom j) = (SimplexCategory.δ i).toOrderHom 0
  rw [this]

lemma target : (diagrams a).δ 0 (arrow K z) = Named (base a ≫ side K n b) := endpoint K z 0

lemma source (d : Vertex Categories.{u}) : (diagrams a).δ 1 (arrow (d.ob 0) z) =
    Named (SSet.const d) := by
  rw [endpoint]
  let e := Categories.δ 1 (Evaluation.includeCopy d z)
  have hd : e = d := Evaluation.include_source d z
  apply congrArg Named
  conv_rhs => rw [← hd]
  rfl

lemma step_origin (i j : Fin 2) (h : i ≤ j) :
    step K z (𝟙 (Under.mk (𝟙 a))) i j h =
      StrictEdge.along (X := K) (Y := copies K (labels n a b)) (insert K z) i j h := by
  fin_cases i <;> fin_cases j
  · rfl
  · change insert K (Inert.act n (𝟙 a) b b le_rfl z) = insert K z
    rw [Inert.act_id]; rfl
  · contradiction
  · exact step_unit K z _ 1

open GeoVolumeTwo.MotMappingPointwise.Family


lemma cell_origin :
    cell K z ((CategoryTheory.Functor.const (Fin 2)).obj (Under.mk (𝟙 a))) (𝟙 ⦋1⦌) =
    StrictEdge.edge (X := K) (Y := copies K (labels n a b)) (insert K z) := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  have w := step_origin K z i j (((h.2 0).2.2 (h.2 0).1).2)
  exact congrArg (fun f => snd Δ[m.len] _ ≫ f) w

lemma at_origin (d : Vertex Categories.{u}) :
    yonedaEquiv.symm (arrow (d.ob 0) z) ≫ Diagram.evaluate Categories (origin a) =
      yonedaEquiv.symm (Evaluation.includeCopy d z) := by
  rw [arrow,Equiv.symm_apply_apply,← atK,uncurry_curry]
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact cell_origin (d.ob 0) z

open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.MotMappingCore Pointwise.Comparison MappingUniversal

def pull (a : Ar.{u}) : Ambient.{u} ⟶ diagrams a :=
  (MonoidalClosed.pre (base a)).app Categories

lemma pull_origin : pull a ≫ Diagram.evaluate Categories (origin a) =
    Diagram.evaluate Categories (J := nerve Ar.{u}) (nerveEquiv.symm a) := by
  rw [← atK,pull,← Category.id_comp ((MonoidalClosed.pre _).app _),uncurry_pre_app]
  rw [← Category.assoc,GeoVolumeTwo.MotMappingPointwise.Family.insert,
    lift_whiskerRight]
  erw [SSet.const_comp,origin_base]
  rfl

lemma restriction [Categories.{u}.Quasicategory] (d : Vertex Categories.{u}) (x : Vertex Ambient.{u}) :
    ∃ (p : mappingSpace (Named (side (d.ob 0) n b)) x ⟶
          mappingSpace ((diagonal (nerve (Under a)) Categories).app _ d) (Named (base a ≫ unname x)))
      (h : mappingSpace (Named (side (d.ob 0) n b)) x ⟶ Tri (diagrams a)),
      h ≫ edgeRestriction _ 2 = SSet.const (Named (yonedaEquiv.symm (arrow (d.ob 0) z))) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ MappingUniversal.act (pull a) ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  apply Evaluation.restriction_at (pull a) _ x (arrow (d.ob 0) z)
  · rw [source,diagonalNamed]
  · rw [target,pull,namedPre]
  · rw [pull,← namedPre,namedUnname]


lemma through_evaluation {C D T : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [T.KanComplex]
    (r : D ⟶ C) (x y : Vertex D) (s t : Vertex C)
    (hs : r.app _ x = s) (ht : r.app _ y = t)
    (e : WeakEquivalence (onMaps r x y))
    (p : T ⟶ mappingSpace x y) (q : T ⟶ mappingSpace s t)
    (a : T ⟶ Tri D) (b : T ⟶ Tri C)
    (ap : a ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _)
    (bq : b ≫ edgeRestriction _ 1 = q ≫ forgetEndpoints _ _)
    (l : (a ≫ edgeRestriction _ 2) ≫ MappingUniversal.act r = b ≫ edgeRestriction _ 2)
    (m : (a ≫ edgeRestriction _ 0) ≫ MappingUniversal.act r = b ≫ edgeRestriction _ 0) :
    WeakEquivalence p ↔ WeakEquivalence q := by
  subst s t
  have := mappingKan x y
  have := mappingKan (r.app _ x) (r.app _ y)
  let c := a ≫ (ihom Δ[2]).map r
  have w : c ≫ edgeRestriction _ 1 = (p ≫ onMaps r x y) ≫ forgetEndpoints _ _ := by
    unfold c
    rw [postFace,ap,Category.assoc,Category.assoc,onMaps_eq]
  have u : c ≫ edgeRestriction _ 2 = b ≫ edgeRestriction _ 2 := (postFace a r 2).trans l
  have v : c ≫ edgeRestriction _ 0 = b ≫ edgeRestriction _ 0 := (postFace a r 0).trans m
  exact ⟨fun h => comparisonWeak (Evaluation.weak_comp h e) c b w bq u v,
    fun h => cancelWeak e (comparisonWeak h b c bq w u.symm v.symm)⟩

lemma restriction_iff [Categories.{u}.Quasicategory] [Ambient.{u}.Quasicategory]
    (d : Vertex Categories.{u}) (x : Vertex Ambient.{u})
    (t : Vertex Categories.{u})
    (ht : (Diagram.evaluate Categories (J := nerve Ar.{u}) (nerveEquiv.symm a)).app _ x = t)
    (q : mappingSpace (Named (side (d.ob 0) n b)) x ⟶ mappingSpace d t)
    (k : mappingSpace (Named (side (d.ob 0) n b)) x ⟶ Tri Categories)
    (l : k ≫ edgeRestriction _ 2 = SSet.const (Named (yonedaEquiv.symm (Evaluation.includeCopy d z))))
    (m : k ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫
      MappingUniversal.act (Diagram.evaluate Categories (J := nerve Ar.{u}) (nerveEquiv.symm a)))
    (r : k ≫ edgeRestriction _ 1 = q ≫ forgetEndpoints _ _) :
    WeakEquivalence (restriction z d x).choose ↔ WeakEquivalence q := by
  have := mappingKan (Named (side (d.ob 0) n b)) x
  obtain ⟨j,u,v,w⟩ := (restriction z d x).choose_spec
  apply through_evaluation _ _ _ d t _ _ (under_weak a d (unname x)) _ q j k w r
  · rw [u,l,SSet.const_comp,GeoVolumeTwo.MotYonedaFree.namedPost,at_origin]
  · rw [v,m,GeoVolumeTwo.MotMappingPointwise.Border.actComp,pull_origin]
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (diagEval Categories (origin a)) (op ⦋0⦌)) d
    exact e
  · rw [evalNamed,NatTrans.comp_app,ConcreteCategory.comp_apply,origin_base,← ht]
    have e := evalNamed (J := nerve Ar.{u}) (nerveEquiv.symm a) (unname x)
    rw [namedUnname] at e
    exact e.symm

end GeoVolumeTwo.MotInertMappingTests.Element

namespace GeoVolumeTwo.MotInertMappingTests.Finite
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCopowers GeoVolumeTwo.MotMappingCore
open GeoVolumeTwo.MotYonedaFree.Transport StrictEdge SSet CartesianMonoidalCategory
variable {A B C D T : SSet.{u}} {n : ℕ}

def pack (f : Fin n → (A ⟶ B)) : A ⟶ power B n where
  app m := ↾fun x i => (f i).app m x
  naturality := by
    intro m k a
    ext x
    funext i
    exact NatTrans.naturality_apply (f i) a x

lemma proj (f : Fin n → (A ⟶ B)) (i : Fin n) : pack f ≫ coordinate B i = f i := rfl

lemma ext_coord {f g : A ⟶ power B n}
    (h : ∀ i : Fin n, f ≫ coordinate B i = g ≫ coordinate B i) : f = g := by
  ext m x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) x

lemma kan [B.KanComplex] : (power B n).KanComplex := by
  apply kanOfExtensions
  intro T U j hj f
  choose g hg using fun i : Fin n => extendKan j hj (f ≫ coordinate B i)
  exact ⟨pack g,ext_coord fun i => by rw [Category.assoc,proj,hg]⟩

lemma change_one (f : Fin n → (A ⟶ B)) (i : Fin n) {a b : A ⟶ B}
    (w : Rel a b) :
    Rel (pack (fun j => if j = i then a else f j))
        (pack (fun j => if j = i then b else f j)) := by
  refine relMap (fun p => pack (fun j => if j = i then p else f j)) ?_ w
  rintro p q ⟨H,rfl,rfl⟩
  refine ⟨pack (fun j => if j = i then H else fst _ _ ≫ f j),?_,?_⟩
  all_goals
    apply ext_coord
    intro j
    rw [Category.assoc,proj,proj]
    by_cases e : j = i
    · simp only [ite_eq_left e]
    · simp only [ite_eq_right e]; rfl

lemma pack_rel (f g : Fin n → (A ⟶ B)) (w : ∀ i, Rel (f i) (g i)) :
    Rel (pack f) (pack g) := by
  let h (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then g j else f j
  have aux (s : Finset (Fin n)) : Rel (pack f) (pack (h s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : h ∅ = f := by funext j; simp [h]
      rw [e]
      exact .refl _
    | @insert i s hi ih =>
      have l : (fun j => if j = i then f i else h s j) = h s := by
        funext j
        by_cases e : j = i <;> simp [e,h,hi]
      have r : (fun j => if j = i then g i else h s j) = h (insert i s) := by
        funext j
        by_cases e : j = i <;> simp [e,h]
      have k := change_one (h s) i (w i)
      rw [l,r] at k
      exact .trans _ _ _ ih k
  have e : h Finset.univ = g := by funext j; simp [h]
  simpa only [e] using aux Finset.univ

/-- The two maps into the product need only commute up to a zigzag in
each factor. The empty product is included. -/
lemma transfer [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex] [T.KanComplex]
    (f : A ⟶ B) (g : C ⟶ D) (p : A ⟶ C)
    (b : Fin n → (B ⟶ T)) (d : Fin n → (D ⟶ T))
    (hb : WeakEquivalence (pack b)) (hd : WeakEquivalence (pack d))
    (w : ∀ i, Rel (f ≫ b i) (p ≫ g ≫ d i)) :
    ∃ q : B ⟶ D, WeakEquivalence q ∧ Rel (f ≫ q) (p ≫ g) := by
  have : (power T n).KanComplex := kan
  obtain ⟨r,l,k⟩ := inverse (pack d) hd
  have hr := isoOfInverse r (pack d) (.symm _ _ (.rel _ _ l)) (.symm _ _ (.rel _ _ k))
  refine ⟨pack b ≫ r,Evaluation.weak_comp hb hr,?_⟩
  have h : Rel (f ≫ pack b) ((p ≫ g) ≫ pack d) := by
    exact pack_rel (fun i => f ≫ b i) (fun i => p ≫ g ≫ d i) w
  have v := post h r
  rw [Category.assoc,Category.assoc (p ≫ g)] at v
  have t := preRel (p ≫ g) (.rel _ _ k)
  rw [Category.comp_id] at t
  exact .trans _ _ _ v (.symm _ _ t)

end GeoVolumeTwo.MotInertMappingTests.Finite

namespace GeoVolumeTwo.MotInertMappingTests.StrictEdge
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet CartesianMonoidalCategory
variable {X Y Z : InfinityCategory.{u}}

lemma ext_rows {n : SimplexCategory} (P Q : CoherentSimplex Quasicategory.{u} true n)
    (e : P.ob = Q.ob) (w : ∀ a b m (s : Flag n m) (h : Admissible a b s),
      HEq (run (P.act a b m s h)) (run (Q.act a b m s h))) : P = Q := by
  cases P with
  | mk ob act inv nat unit comp =>
    cases Q with
    | mk ob' act' inv' nat' unit' comp' =>
      change ob = ob' at e
      subst ob'
      apply CoherentSimplex.ext_act
      · rfl
      apply heq_of_eq
      change act = act'
      funext i j m s h
      ext l z
      let f := stdSimplex.objEquiv z.1
      have k : Admissible i j (s ∘ f.toOrderHom) :=
        ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
      have v := congrFun (eq_of_heq (w i j l.unop _ k)) z.2
      change run (act i j l.unop _ k) z.2 = run (act' i j l.unop _ k) z.2 at v
      rw [nat _ _ _ _ h _ f k,nat' _ _ _ _ h _ f k] at v
      change (act i j m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
        (act' i j m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at v
      rw [Category.id_comp,stdSimplex.objEquiv.symm_apply_apply] at v
      exact v

lemma normal (E : Relations.Arrow Categories.{u}) :
    E = edge (X := E.ob 0) (Y := E.ob 1) (edgeFunctor E) := by
  apply ext_rows
  · funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  intro i j l s h
  change Fin 2 at i j
  fin_cases i <;> fin_cases j
  · apply heq_of_eq
    funext x
    exact E.unit _ _ _ h (LongHom.singletonFlag h) x
  · have hs := MotMappingEnriched.allFlag (m := l) (s := s) h
    subst s
    apply heq_of_eq
    funext x
    have k := E.natural 0 1 _ _ (MotMappingEnriched.edgeFlag ⦋0⦌) l
      (l.const ⦋0⦌ 0) (MotMappingEnriched.edgeFlag l)
    exact congrFun (congrArg run k) x
  · have bad : (1 : Fin 2) ≤ 0 := ((h.2 0).2.2 (h.2 0).1).2
    contradiction
  · apply heq_of_eq
    funext x
    exact E.unit _ _ _ h (LongHom.singletonFlag h) x

def nodes (X Y Z : InfinityCategory.{u}) : Fin 3 → InfinityCategory.{u}
  | 0 => X
  | 1 => Y
  | 2 => Z

def chain (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) (i j : Fin 3) (h : i ≤ j) :
    (nodes X Y Z i).val ⟶ (nodes X Y Z j).val :=
  match i,j with
  | 0,0 | 1,1 | 2,2 => 𝟙 _
  | 0,1 => f
  | 1,2 => g
  | 0,2 => f ≫ g
  | 1,0 | 2,0 | 2,1 => False.elim (by revert h; decide)

open Pointwise
def triangle (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) : Categories.{u} _⦋2⦌ where
  ob := nodes X Y Z
  act i j _ _ h := snd _ _ ≫ chain f g i j (((h.2 0).2.2 (h.2 0).1).2)
  inv i j _ _ h _ _ x :=
    good_map (chain f g i j (((h.2 0).2.2 (h.2 0).1).2)) (goodConstant _ x)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i _ _ _ _ x := by fin_cases i <;> rfl
  comp i j k m _ _ _ h g' _ _ x := by
    have a : i ≤ j := ((h.2 0).2.2 (h.2 0).1).2
    have b : j ≤ k := ((g'.2 0).2.2 (g'.2 0).1).2
    change Fin 3 at i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | rfl

lemma faces (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) :
    let t := triangle (X := X) (Y := Y) (Z := Z) f g
    Categories.δ 2 t = edge (X := X) (Y := Y) f ∧
    Categories.δ 0 t = edge (X := Y) (Y := Z) g ∧
    Categories.δ 1 t = edge (X := X) (Y := Z) (f ≫ g) := by
  exact ⟨normal _, normal _, normal _⟩

end GeoVolumeTwo.MotInertMappingTests.StrictEdge

namespace GeoVolumeTwo.MotInertMappingTests.Evaluation
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise Pointwise.Comparison
open GeoVolumeTwo.MotYonedaFree.Transport GeoVolumeTwo.MotMappingCopowers SSet

section
variable [Categories.{u}.Quasicategory] [Ambient.{u}.Quasicategory]

lemma identity_iff (d : Vertex Categories.{u}) (n : ℕ) (x : Vertex Ambient.{u}) :
    WeakEquivalence (atIdentity d n x).choose ↔
    WeakEquivalence (Element.restriction (n := n) (a := ⟨n⟩) (b := 1)
      (𝟙 (⟨n⟩ : Inert.Ar.{u})) d x).choose := by
  obtain ⟨k,l,m,r⟩ := (atIdentity d n x).choose_spec
  generalize  (atIdentity d n x).choose = p at r ⊢
  revert p
  revert k
  rw [Inert.target]
  intro k l m p r
  exact (Element.restriction_iff (n := n) (a := ⟨n⟩) (b := 1)
    (𝟙 (⟨n⟩ : Inert.Ar.{u})) d x _ (eval_at_source x n) p k l m r).symm
end

def toFactor (F : MonoidalDiagram.{u}) (n : ℕ) (i : Fin n) : Relations.Arrow Categories.{u} :=
  let a := StrictEdge.comparison F n
  StrictEdge.edge (X := a.ob 1)
    (Y := (F.app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩)).ob 0) (StrictEdge.coordinate _ i)

lemma factor_source (F : MonoidalDiagram.{u}) (n : ℕ) (i : Fin n) :
    Categories.δ 1 (toFactor F n i) = Categories.δ 0 (StrictEdge.comparison F n) :=
  Triangle.catVertex rfl

lemma factor_target (x : Vertex Ambient.{u}) (n : ℕ) (i : Fin n) :
    Categories.δ 0 (toFactor (unname x) n i) = (arity 1).app _ x := by
  rw [eval_at_source]
  exact Triangle.catVertex rfl

lemma post_at {C : SSet.{u}} [C.Quasicategory] (a : Relations.Arrow C) (d s t : Vertex C)
    (hs : C.δ 1 a = s) (ht : C.δ 0 a = t) :
    ∃ (p : mappingSpace d s ⟶ mappingSpace d t) (h : mappingSpace d s ⟶ Tri C),
      h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
      h ≫ edgeRestriction _ 0 = SSet.const (Named (yonedaEquiv.symm a)) ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  subst s t
  exact post_exists a d

variable [Categories.{u}.Quasicategory] [Ambient.{u}.Quasicategory]
def factors (d : Vertex Categories.{u}) (n : ℕ) (x : Vertex Ambient.{u}) (i : Fin n) :=
  (post_at (toFactor (unname x) n i) d _ _ (factor_source (unname x) n i) (factor_target x n i)).choose

def summands (d : Vertex Categories.{u}) (n : ℕ) (x : Vertex Ambient.{u}) (i : Fin n) :=
  (atSummand d n x i).choose

lemma square_of_factors (pres : SmallCategories.Expected.presentable.{u})
    (d : Vertex Categories.{u}) (n : ℕ) (x : Vertex Ambient.{u})
    (hy : WeakEquivalence (Element.restriction (n := n) (a := ⟨n⟩) (b := 1)
      (𝟙 (⟨n⟩ : Inert.Ar.{u})) d x).choose)
    (hs : WeakEquivalence (Finite.pack (summands d n x)))
    (ht : WeakEquivalence (Finite.pack (factors d n x)))
    (hw : ∀ i, Rel ((pre_exists (Inert.arrow (d.ob 0) n) x).choose ≫ summands d n x i)
      ((atIdentity d n x).choose ≫ (post_exists (StrictEdge.comparison (unname x) n) d).choose ≫
        factors d n x i)) : Square pres d n x := by
  let a := StrictEdge.comparison (unname x) n
  let r := Inert.arrow (d.ob 0) n
  have := mappingKan (Ambient.δ 0 r) x
  have := mappingKan (Ambient.δ 1 r) x
  have := mappingKan d (Categories.δ 1 a)
  have := mappingKan d (Categories.δ 0 a)
  have := mappingKan d ((arity 1).app _ x)
  have hp := (identity_iff d n x).mpr hy
  exact ⟨hp,Finite.transfer _ _ _ _ _ hs ht hw⟩

end GeoVolumeTwo.MotInertMappingTests.Evaluation

namespace GeoVolumeTwo.MotInertMappingTests.Evaluation
open GeoVolumeTwo.Mot StrictEdge SSet

lemma transportEdge (a : Relations.Arrow Categories.{u}) (X Y : InfinityCategory.{u})
    (s : (a.ob 0).val = X.val) (t : (a.ob 1).val = Y.val) :
    edge (X := X) (Y := Y) (eqToHom s.symm ≫ edgeFunctor a ≫ eqToHom t) = a := by
  have e : a.ob 0 = X := Subtype.ext s
  have k : a.ob 1 = Y := Subtype.ext t
  subst X Y
  exact (normal a).symm

lemma segal_triangle (F : MonoidalDiagram.{u}) (n : ℕ) (i : Fin n) :
    ∃ t : Categories.{u} _⦋2⦌, Categories.δ 2 t = comparison F n ∧
      Categories.δ 0 t = toFactor F n i ∧ Categories.δ 1 t = Mot.arrow F n i := by
  let a := comparison F n
  let b := toFactor F n i
  obtain ⟨l,r,k⟩ := faces (X := a.ob 0) (Y := a.ob 1) (Z := b.ob 1)
    (segalMap F n) (coordinate (value F 1) i)
  refine ⟨_,l,r,k.trans ?_⟩
  exact transportEdge (Mot.arrow F n i) (a.ob 0) (b.ob 1)
    (congrArg underlying ((nerve.edgeMk (inert n i)).map F).src_eq)
    (congrArg underlying ((nerve.edgeMk (inert n i)).map F).tgt_eq)

end GeoVolumeTwo.MotInertMappingTests.Evaluation

namespace GeoVolumeTwo.MotInertMappingTests.Pasting
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise Pointwise.Comparison SSet
open GeoVolumeTwo.MotYonedaFree CartesianMonoidalCategory
variable {T C : SSet.{u}}

def Comp (a b c : T ⟶ Arr C) : Prop :=
  ∃ s : T ⟶ Tri C, s ≫ edgeRestriction _ 2 = a ∧ s ≫ edgeRestriction _ 0 = b ∧
    s ≫ edgeRestriction _ 1 = c

abbrev constEdge (T : SSet.{u}) (a : Relations.Arrow C) : T ⟶ Arr C :=
  SSet.const (Named (yonedaEquiv.symm a))

lemma constant {a b c : Relations.Arrow C} (T : SSet.{u})
    (h : ∃ s : C _⦋2⦌, C.δ 2 s = a ∧ C.δ 0 s = b ∧ C.δ 1 s = c) :
    Comp (constEdge T a) (constEdge T b) (constEdge T c) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := h
  refine ⟨SSet.const (Named (yonedaEquiv.symm s)),?_,?_,?_⟩
  all_goals rw [edgeRestriction,const_comp,namedPre,yonedaEquiv_symm_naturality_left]; rfl

variable {a b c d e f : T ⟶ Arr C}

lemma flip_comp : Comp a b c ↔
    ∃ s : (Mapping T C) _⦋2⦌, (Mapping T C).δ 2 s = (flip T C 1).symm a ∧
      (Mapping T C).δ 0 s = (flip T C 1).symm b ∧
      (Mapping T C).δ 1 s = (flip T C 1).symm c := by
  constructor
  · rintro ⟨s,rfl,rfl,rfl⟩
    exact ⟨_,face_flip s 2,face_flip s 0,face_flip s 1⟩
  · rintro ⟨s,l,m,r⟩
    refine ⟨flip T C 2 s,?_,?_,?_⟩
    all_goals
      apply (flip T C 1).symm.injective
      rwa [← face_flip,Equiv.symm_apply_apply]

lemma assoc [C.Quasicategory] (l : Comp a b d) (r : Comp b c e) :
    Comp a e f ↔ Comp d c f := by
  let M := Mapping T C
  have : M.Quasicategory := exponentials.2 _ _
  have : InnerFibration (toUnit M) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨s,sa,sb,sd⟩ := flip_comp.mp l
  obtain ⟨t,tb,tc,te⟩ := flip_comp.mp r
  rw [flip_comp,flip_comp]
  constructor
  · rintro ⟨v,va,ve,vf⟩
    obtain ⟨z,h,k,j,_⟩ := lift31 (toUnit M) PUnit.unit t v s (te.trans ve.symm)
      (tb.trans sb.symm) (va.trans sa.symm) rfl rfl rfl
    refine ⟨M.δ 1 z,?_,?_,?_⟩
    · exact (δ_comp_δ_apply (i := 1) (j := 2) (by decide) z).symm.trans
        ((congrArg (M.δ 1) j).trans sd)
    · exact (δ_comp_δ_apply (i := 0) (j := 0) (by decide) z).trans
        ((congrArg (M.δ 0) h).trans tc)
    · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).symm.trans
        ((congrArg (M.δ 1) k).trans vf)
  · rintro ⟨v,vd,vc,vf⟩
    obtain ⟨z,h,k,j,_⟩ := lift32 (toUnit M) PUnit.unit t v s (tc.trans vc.symm)
      (tb.trans sb.symm) (vd.trans sd.symm) rfl rfl rfl
    refine ⟨M.δ 2 z,?_,?_,?_⟩
    · exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm.trans
        ((congrArg (M.δ 2) j).trans sa)
    · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) z).trans
        ((congrArg (M.δ 1) h).trans te)
    · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).trans
        ((congrArg (M.δ 1) k).trans vf)

end GeoVolumeTwo.MotInertMappingTests.Pasting

namespace GeoVolumeTwo.MotInertMappingTests.Pasting
open GeoVolumeTwo.Mot SSet Evaluation Inert MonoidalClosed
open GeoVolumeTwo.MotMappingPointwise.Family
variable (d : Vertex Categories.{u}) (n : ℕ) (i : Fin n)

lemma relabel_triangle {A B : Type} (f : A → B) (z : A) (w : B) (e : f z = w) :
    ∃ t : Categories.{u} _⦋2⦌, Categories.δ 2 t = includeCopy d z ∧
      Categories.δ 0 t = StrictEdge.edge (X := copies (d.ob 0) A)
        (Y := copies (d.ob 0) B) (relabel (d.ob 0) f) ∧
      Categories.δ 1 t = includeCopy d w := by
  obtain ⟨l,r,k⟩ := StrictEdge.faces (X := d.ob 0) (Y := copies (d.ob 0) A)
    (Z := copies (d.ob 0) B) (Element.insert (d.ob 0) z) (relabel (d.ob 0) f)
  rw [Element.insert_relabel,e] at k
  exact ⟨_,l,r,k⟩

abbrev atOne := yonedaEquiv (yonedaEquiv.symm (Inert.arrow (d.ob 0) n) ≫ arity 1)

lemma one_formula : atOne d n = StrictEdge.edge
    (X := copies (d.ob 0) (labels n (⟨1⟩ : Ar.{u}) 0))
    (Y := copies (d.ob 0) (labels n (⟨1⟩ : Ar.{u}) 1))
    (relabel (d.ob 0) (Inert.act n (𝟙 (⟨1⟩ : Ar.{u})) 0 1 (by decide))) := by
  unfold atOne Inert.arrow
  rw [Equiv.symm_apply_apply]
  change yonedaEquiv (_ ≫ MappingCore.evaluate Categories
    (J := nerve Ar.{u}) (nerveEquiv.symm ⟨1⟩)) = _
  erw [← atK,uncurry_curry]
  exact StrictEdge.normal _

lemma left_triangle :
    ∃ t : Categories.{u} _⦋2⦌,
      Categories.δ 2 t = includeCopy d (i,𝟙 (⟨1⟩ : Ar.{u})) ∧
      Categories.δ 0 t = atOne d n ∧
      Categories.δ 1 t = includeCopy d (inert.{u+1} n i) := by
  rw [one_formula]
  apply relabel_triangle
  change inert n i ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

lemma right_triangle :
    ∃ t : Categories.{u} _⦋2⦌,
      Categories.δ 2 t = identityCopy d n ∧
      Categories.δ 0 t = Mot.arrow (Inert.side (d.ob 0) n 1) n i ∧
      Categories.δ 1 t = includeCopy d (inert.{u+1} n i) := by
  rw [StrictEdge.normal (Mot.arrow _ _ _)]
  exact relabel_triangle d (A := labels n (⟨n⟩ : Ar.{u}) 1)
    (B := labels n (⟨1⟩ : Ar.{u}) 1) (Inert.act n (inert n i) 1 1 le_rfl)
    (𝟙 (⟨n⟩ : Ar.{u})) (inert n i) (Category.id_comp _)

end GeoVolumeTwo.MotInertMappingTests.Pasting

namespace GeoVolumeTwo.MotInertMappingTests.Pasting
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise Pointwise.Comparison
open GeoVolumeTwo.MotYonedaFree Transport SSet MappingUniversal Evaluation
open GeoVolumeTwo.MotMappingPointwise.Border MonoidalClosed

def along (n : ℕ) (i : Fin n) : Ambient.{u} ⟶ Arr Categories :=
  (MonoidalClosed.pre (SSet.yonedaEquiv.symm (nerve.edgeMk (inert n i)).edge)).app Categories

lemma alongAt (n : ℕ) (i : Fin n) (F : MonoidalDiagram.{u}) :
    (along n i).app _ (Named F) = Named (SSet.yonedaEquiv.symm (Mot.arrow F n i)) := by
  rw [along,namedPre,Mot.arrow]
  apply congrArg Named
  rw [SSet.yonedaEquiv.eq_symm_apply,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]

lemma endsAt (n : ℕ) (i : Fin n) :
    along.{u} n i ≫ src Categories = arity n ∧ along.{u} n i ≫ tgt Categories = arity 1 := by
  let e := nerve.edgeMk (inert.{u+1} n i)
  have k (j : Fin 2) : along.{u} n i ≫ evalAt Categories 1 j =
      MappingCore.evaluate Categories ((nerve Inert.Ar.{u}).δ j.rev e.edge) := by
    let a := stdSimplex.const.{u+1} 1 j (op ⦋0⦌)
    have h : a = stdSimplex.objEquiv.symm (SimplexCategory.δ j.rev) := by
      apply stdSimplex.ext
      intro x
      obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
      fin_cases j <;> rfl
    change (MonoidalClosed.pre (SSet.yonedaEquiv.symm e.edge)).app Categories ≫
      MappingCore.evaluate Categories a = _
    rw [eval_pre,h]
    rfl
  exact ⟨(k 0).trans (congrArg (MappingCore.evaluate Categories) e.src_eq),
    (k 1).trans (congrArg (MappingCore.evaluate Categories) e.tgt_eq)⟩

lemma naturality (d : Vertex Categories.{u}) (n : ℕ) (x : Vertex Ambient.{u}) (i : Fin n) :
    let r := Inert.arrow (d.ob 0) n
    let h := forgetEndpoints (Ambient.δ 0 r) x
    ∃ w, Comp (constEdge _ (Mot.arrow (Inert.side (d.ob 0) n 1) n i))
      (h ≫ act (arity 1)) w ∧ Comp (h ≫ act (arity n))
        (constEdge _ (Mot.arrow (unname x) n i)) w := by
  intro r h
  let W := h ≫ act (along n i)
  have hs : h ≫ src Ambient = SSet.const (Ambient.δ 0 r) := (mem (𝟙 _)).1
  have ht : h ≫ tgt Ambient = SSet.const x := (mem (𝟙 _)).2
  refine ⟨_,⟨Square.tri W 0,?_,?_,rfl⟩,⟨Square.tri W 1,?_,?_,(Square.seam W).symm⟩⟩
  · unfold W
    rw [Square.bottom,src,ev,hs,const_comp,Inert.target,alongAt]
  · unfold W
    rw [Square.right,actComp,(endsAt n i).2]
  · unfold W
    rw [Square.left,actComp,(endsAt n i).1]
  · unfold W
    rw [Square.top,tgt,ev,ht,const_comp,← namedUnname x,alongAt,namedUnname]

end GeoVolumeTwo.MotInertMappingTests.Pasting

namespace GeoVolumeTwo.MotInertMappingTests.Pasting
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise Pointwise.Comparison
open GeoVolumeTwo.MotYonedaFree Transport SSet MappingUniversal Evaluation
open GeoVolumeTwo.MotMappingCopowers

variable {T C D : SSet.{u}} {a b c : T ⟶ Arr C}

lemma restrict {U : SSet.{u}} (p : U ⟶ T) (h : Comp a b c) :
    Comp (p ≫ a) (p ≫ b) (p ≫ c) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := h
  exact ⟨p ≫ s,Category.assoc ..,Category.assoc ..,Category.assoc ..⟩

lemma image (p : C ⟶ D) (h : Comp a b c) :
    Comp (a ≫ act p) (b ≫ act p) (c ≫ act p) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := h
  exact ⟨_,postFace s p 2,postFace s p 0,postFace s p 1⟩

lemma compare [C.Quasicategory] {x y : Vertex C} {p q : T ⟶ mappingSpace x y}
    (h : Comp a b (p ≫ forgetEndpoints _ _)) (k : Comp a b (q ≫ forgetEndpoints _ _)) :
    Rel p q := by
  obtain ⟨s,l,r,w⟩ := h
  obtain ⟨t,l',r',w'⟩ := k
  exact Contraction.sameComposite s t w w' (l.trans l'.symm) (r.trans r'.symm)

variable [Categories.{u}.Quasicategory] [Ambient.{u}.Quasicategory]

lemma compatible (d : Vertex Categories.{u}) (n : ℕ) (x : Vertex Ambient.{u}) (i : Fin n) :
    Rel ((pre_exists (Inert.arrow (d.ob 0) n) x).choose ≫ summands d n x i)
      ((atIdentity d n x).choose ≫ (post_exists (StrictEdge.comparison (unname x) n) d).choose ≫
        factors d n x i) := by
  let r := Inert.arrow (d.ob 0) n
  let a := StrictEdge.comparison (unname x) n
  let M := mappingSpace (Ambient.δ 0 r) x
  let f := (pre_exists r x).choose
  let p := (atIdentity d n x).choose
  let g := (post_exists a d).choose
  let h := forgetEndpoints (Ambient.δ 0 r) x
  have bc : Comp (constEdge _ r) h (f ≫ forgetEndpoints _ _) := (pre_exists r x).choose_spec
  have bc' := image (arity 1) bc
  rw [constEdge,const_comp,act,namedPost] at bc'
  have u : SSet.const (X := M) (Named (SSet.yonedaEquiv.symm r ≫ arity 1)) =
      constEdge M (atOne d n) := by
    unfold constEdge atOne
    rw [Equiv.symm_apply_apply]
  rw [u] at bc'
  have ab := constant M (left_triangle d n i)
  have ef := constant M (right_triangle d n i)
  have ij := constant M (segal_triangle (unname x) n i)
  obtain ⟨w,fc,gh⟩ := naturality d n x i
  have eg : Comp (constEdge M (identityCopy d n)) (h ≫ act (arity n))
      (p ≫ forgetEndpoints _ _) := (atIdentity d n x).choose_spec
  have l : Comp (constEdge _ (includeCopy d (i,𝟙 (⟨1⟩ : Inert.Ar.{u}))))
      (forgetEndpoints (Ambient.δ 1 r) x ≫ act (arity 1))
      (summands d n x i ≫ forgetEndpoints _ _) := (atSummand d n x i).choose_spec
  have l' := restrict f l
  rw [constEdge,comp_const,← Category.assoc f (forgetEndpoints _ _),← Category.assoc f] at l'
  have left := (assoc eg gh).mp ((assoc ef fc).mpr ((assoc ab bc').mp l'))
  have gi : Comp (forgetEndpoints d (Categories.δ 1 a)) (constEdge _ a)
      (g ≫ forgetEndpoints _ _) := (post_exists a d).choose_spec
  have gi' := restrict p gi
  rw [constEdge,comp_const,← Category.assoc p g] at gi'
  have j : Comp (forgetEndpoints d (Categories.δ 0 a)) (constEdge _ (toFactor (unname x) n i))
      (factors d n x i ≫ forgetEndpoints _ _) :=
    (post_at (toFactor (unname x) n i) d _ _ (factor_source (unname x) n i)
      (factor_target x n i)).choose_spec
  have j' := restrict (p ≫ g) j
  rw [constEdge,comp_const,← Category.assoc (p ≫ g) (factors _ _ _ _),Category.assoc p g] at j'
  exact compare left ((assoc gi' ij).mpr j')

end GeoVolumeTwo.MotInertMappingTests.Pasting

namespace GeoVolumeTwo.MotInertMappingTests.Finite
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCopowers GeoVolumeTwo.MotMappingCore
open GeoVolumeTwo.MotYonedaFree.Transport StrictEdge SSet
variable {A B T : SSet.{u}} {n : ℕ}

def each (n : ℕ) (f : A ⟶ B) : power A n ⟶ power B n :=
  pack fun i => coordinate A i ≫ f

lemma weak_each [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (hf : WeakEquivalence f) :
    WeakEquivalence (each n f) := by
  have : (power A n).KanComplex := kan
  have : (power B n).KanComplex := kan
  obtain ⟨r,h,k⟩ := inverse _ hf
  apply isoOfInverse _ (each n r)
  · exact pack_rel (fun i => coordinate A i ≫ f ≫ r) (fun i => coordinate A i)
      (fun i => .symm _ _ (preRel (coordinate A i) (.rel _ _ k)))
  · exact pack_rel (fun i => coordinate B i ≫ r ≫ f) (fun i => coordinate B i)
      (fun i => .symm _ _ (preRel (coordinate B i) (.rel _ _ h)))

open Pointwise Pointwise.Comparison GeoVolumeTwo.MotYonedaFree.Contraction

lemma family_iff {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [T.KanComplex]
    (r : D ⟶ C) (x y : Vertex D) (s t : Vertex C)
    (hs : r.app _ x = s) (ht : r.app _ y = t)
    (e : WeakEquivalence (onMaps r x y))
    (p : Fin n → (T ⟶ mappingSpace x y)) (q : Fin n → (T ⟶ mappingSpace s t))
    (data : ∀ i, ∃ (a : T ⟶ Tri D) (b : T ⟶ Tri C),
      a ≫ edgeRestriction _ 1 = p i ≫ forgetEndpoints _ _ ∧
      b ≫ edgeRestriction _ 1 = q i ≫ forgetEndpoints _ _ ∧
      (a ≫ edgeRestriction _ 2) ≫ MappingUniversal.act r = b ≫ edgeRestriction _ 2 ∧
      (a ≫ edgeRestriction _ 0) ≫ MappingUniversal.act r = b ≫ edgeRestriction _ 0) :
    WeakEquivalence (pack p) ↔ WeakEquivalence (pack q) := by
  subst s t
  have := mappingKan x y
  have := mappingKan (r.app _ x) (r.app _ y)
  have : (power (mappingSpace x y) n).KanComplex := kan
  have : (power (mappingSpace (r.app _ x) (r.app _ y)) n).KanComplex := kan
  have h : Rel (pack p ≫ each n (onMaps r x y)) (pack q) := by
    apply pack_rel (fun i => p i ≫ onMaps r x y) q
    intro i
    obtain ⟨a,b,ap,bq,l,m⟩ := data i
    apply sameComposite (a ≫ (ihom Δ[2]).map r) b _ bq
    · rw [postFace,l]
    · rw [postFace,m]
    · rw [postFace,ap,Category.assoc,Category.assoc,onMaps_eq]
  have k : WeakEquivalence (pack p ≫ each n (onMaps r x y)) ↔ WeakEquivalence (pack q) := by
    rw [MotKan.weakIso,MotKan.weakIso]
    exact moveIso h
  exact ⟨fun w => k.mp (Evaluation.weak_comp w (weak_each _ e)),
    fun w => cancelWeak (weak_each _ e) (k.mpr w)⟩

end GeoVolumeTwo.MotInertMappingTests.Finite

namespace GeoVolumeTwo.MotInertMappingTests.Element
open GeoVolumeTwo.Mot Inert Initial SSet Evaluation
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.MotMappingCore Pointwise Pointwise.Comparison MappingUniversal
variable [Categories.{u}.Quasicategory] [Ambient.{u}.Quasicategory]
variable (d : Vertex Categories.{u}) (n : ℕ) (x : Vertex Ambient.{u})

def parts (i : Fin n) :=
  (restriction (n := n) (a := ⟨1⟩) (b := 0) (i,𝟙 (⟨1⟩ : Ar.{u})) d x).choose

lemma summands_iff :
    WeakEquivalence (Finite.pack (summands d n x)) ↔ WeakEquivalence (Finite.pack (parts d n x)) := by
  have z (i : Fin n) : ∃ k : mappingSpace (Ambient.δ 1 (Inert.arrow (d.ob 0) n)) x ⟶ Tri Categories,
      k ≫ edgeRestriction _ 2 = SSet.const (Named (yonedaEquiv.symm
        (includeCopy d (i,𝟙 (⟨1⟩ : Ar.{u}))))) ∧
      k ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (arity 1) ∧
      k ≫ edgeRestriction _ 1 = summands d n x i ≫ forgetEndpoints _ _ :=
    (atSummand d n x i).choose_spec
  generalize summands d n x = q at z ⊢
  revert q
  rw [Inert.source]
  intro q z
  have := mappingKan (Named (side (d.ob 0) n 0)) x
  let a : Ar.{u} := ⟨1⟩
  symm
  apply Finite.family_iff _ _ _ d _ _ _ (under_weak a d (unname x))
  · intro i
    obtain ⟨j,u,v,w⟩ := (restriction (n := n) (a := a) (b := 0) (i,𝟙 a) d x).choose_spec
    obtain ⟨k,l,m,r⟩ := z i
    refine ⟨j,k,w,r,?_,?_⟩
    · rw [u,l,SSet.const_comp,GeoVolumeTwo.MotYonedaFree.namedPost,at_origin (n := n) (a := a) (b := 0) (i,𝟙 a) d]; rfl
    · rw [v,m,GeoVolumeTwo.MotMappingPointwise.Border.actComp,pull_origin]; rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (diagEval Categories (origin a)) (op ⦋0⦌)) d
  · rw [evalNamed,NatTrans.comp_app,ConcreteCategory.comp_apply,origin_base]
    have e := evalNamed (J := nerve Ar.{u}) (nerveEquiv.symm a) (unname x)
    rw [namedUnname] at e
    exact e.symm

end GeoVolumeTwo.MotInertMappingTests.Element

namespace GeoVolumeTwo.MotInertMappingTests
open GeoVolumeTwo.Mot GeoVolumeTwo.MotYonedaFree.Transport Evaluation

/-- The comparison is reduced to three equivalences. All naturality
and compatibility with composition are internal to the reduction. -/
lemma comparisons_of_equivalences (pres : SmallCategories.Expected.presentable.{u})
    (lev : SmallCategories.Expected.levels.{u})
    (single : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}),
        have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
        WeakEquivalence (Element.restriction (n := n) (a := ⟨n⟩) (b := 1)
          (𝟙 (⟨n⟩ : Inert.Ar.{u})) d x).choose)
    (sum : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}),
        have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
        WeakEquivalence (Finite.pack (Element.parts d n x)))
    (prod : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}),
        have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
        WeakEquivalence (Finite.pack (factors d n x))) :
    Mot.InertMappingTests.Expected.comparisons.{u} := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := ambientQuasi pres
  apply comparisons_of_square pres lev
  intro d m hd n x
  exact square_of_factors pres d n x (single d m hd n x)
    ((Element.summands_iff d n x).mpr (sum d m hd n x)) (prod d m hd n x)
    (Pasting.compatible d n x)

end GeoVolumeTwo.MotInertMappingTests

namespace GeoVolumeTwo.MotInertMappingTests.Empty
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet SmallCategories
variable {X Y : SSet.{u}}

lemma unique_zero (a b : X ⟶ power Y 0) : a = b :=
  Finite.ext_coord fun i => Fin.elim0 i

lemma unique_map (m : ℕ) (l : SimplexCategoryᵒᵖ)
    (a b : (Mapping Δ[m] (power Y 0)).obj l) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  exact unique_zero _ _

lemma unique_level (m : ℕ) (l : SimplexCategoryᵒᵖ)
    (a b : (SSet.uliftFunctor.{u+1,u}.obj (level m (power Y 0))).obj l) : a = b :=
  ULift.ext (Subtype.ext (unique_map m l _ _))

def zero_point (Y : SSet.{u}) (m : ℕ) : Vertex (level m (power Y 0)) := by
  let f := Finite.pack (A := Δ[m]) (B := Y) (n := 0) fun i => Fin.elim0 i
  refine ⟨Named f,?_⟩
  intro a
  let K := Mapping Δ[m] (power Y 0)
  have e : K.map a.op (Named f) = K.σ 0 (Named f) := unique_map _ _ _ _
  change Pointwise.Good (K.map a.op (Named f))
  rw [e]
  exact Pointwise.goodConstant K _

def zero_iso (m : ℕ) (B : SSet.{u+1}) :
    SSet.uliftFunctor.{u+1,u}.obj (level m (power Y 0)) ≅ power B 0 where
  hom := Finite.pack fun i => Fin.elim0 i
  inv := SSet.const (ULift.up (zero_point Y m))
  hom_inv_id := by ext l x; exact unique_level _ l _ _
  inv_hom_id := unique_zero _ _

lemma factors_zero [Categories.{u}.Quasicategory] (lev : SmallCategories.Expected.levels.{u})
    (d : Vertex Categories.{u}) (m : ℕ) (hd : underlying d = Δ[m]) (x : Vertex Ambient.{u}) :
    WeakEquivalence (Finite.pack (Evaluation.factors d 0 x)) := by
  obtain ⟨D,hD,w⟩ := lev
  have h : d = D m := Triangle.catVertex (hd.trans (hD m).symm)
  subst d
  let y := Categories.δ 0 (StrictEdge.comparison (MotYonedaFree.Transport.unname x) 0)
  obtain ⟨p,hp⟩ := (w m y).2
  let B := mappingSpace (D m) ((Evaluation.arity 1).app _ x)
  let Y := value (MotYonedaFree.Transport.unname x) 1
  have eq := unique_zero (Finite.pack (Evaluation.factors (D m) 0 x))
    (p ≫ (zero_iso (Y := Y) m B).hom)
  rw [eq]
  exact weakPostIso hp _

end GeoVolumeTwo.MotInertMappingTests.Empty

namespace GeoVolumeTwo.MotInertMappingTests.Empty
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet CartesianMonoidalCategory
open LongHom MappingCore
abbrev Cell (l : SimplexCategory) := CoherentSimplex Quasicategory.{u} true l
variable {l m k : SimplexCategory}
def Vacant (X : InfinityCategory.{u}) := ∀ m, IsEmpty (X.val.obj m)
def Bottom (D : Cell.{u} l) := ∀ i, Vacant (D.ob i)

def nilMap (X Y : SSet.{u}) (h : ∀ m, IsEmpty (X.obj m)) : X ⟶ Y where
  app m := ↾fun x => (h m).elim x
  naturality := by intro a b f; ext x; exact (h a).elim x

def swap (X Y : InfinityCategory.{u}) : Fin 2 → InfinityCategory.{u}
  | 0 => X
  | 1 => Y

def adapt {A B X Y : InfinityCategory.{u}} (v : Vacant A) (i j : Fin 2) (e : i ≤ j)
    (f : Family m X.val Y.val) : Family m (swap A X i).val (swap B Y j).val :=
  match i,j with
  | 0,0 | 0,1 => snd _ _ ≫ nilMap A.val _ v
  | 1,1 => f
  | 1,0 => False.elim (by revert e; decide)

lemma adapt_inv {A B X Y : InfinityCategory.{u}} (v : Vacant A) (i j : Fin 2) (e : i ≤ j)
    (f : Family m X.val Y.val) (h : CoreFamily f) :
    CoreFamily (adapt (B := B) (X := X) (Y := Y) v i j e f) := by
  fin_cases i <;> fin_cases j
  · intro a x; exact (v _).elim x
  · intro a x; exact (v _).elim x
  · contradiction
  · exact h

lemma adapt_comp {A B D X Y Z : InfinityCategory.{u}} (v : Vacant A) (w : Vacant B)
    (i j k : Fin 2) (e : i ≤ j) (d : j ≤ k)
    (f : Family m X.val Y.val) (g : Family m Y.val Z.val) (r : Family m X.val Z.val)
    (h : ∀ x, run r x = run g (run f x)) :
    ∀ x, run (adapt (B := D) (X := X) (Y := Z) v i k (e.trans d) r) x =
      run (adapt (B := D) (X := Y) (Y := Z) w j k d g)
        (run (adapt (B := B) (X := X) (Y := Y) v i j e f) x) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | exact h | (intro x; exact (v _).elim x)

def extend (D F : Cell.{u} l) (v : Bottom D) (p : l ⟶ ⦋1⦌) : Cell.{u} l where
  ob i := swap (D.ob i) (F.ob i) (p.toOrderHom i)
  act i j m s h := adapt (v i) _ _ (MotMappingEnriched.ordered p h) (F.act i j m s h)
  inv i j m s h e := adapt_inv (v i) _ _ _ _ (F.inv i j m s h e)
  natural i j m s h k a g := by
    rw [F.natural i j m s h k a g]
    generalize MotMappingEnriched.ordered p h = e
    generalize p.toOrderHom i = u at *
    generalize p.toOrderHom j = t at *
    fin_cases u <;> fin_cases t <;> first | contradiction | rfl
  unit i m s h e := by
    generalize MotMappingEnriched.ordered p h = z
    generalize p.toOrderHom i = t at *
    fin_cases t
    · intro x; exact (v i _).elim x
    · exact F.unit i m s h e
  comp i j k m s t r h g d u :=
    adapt_comp (v i) (v j) _ _ _ (MotMappingEnriched.ordered p h)
      (MotMappingEnriched.ordered p g) _ _ _ (F.comp _ _ _ _ _ _ _ h g d u)

variable {J T : SSet.{u+1}} {D F : J ⟶ Categories.{u}}

def VoidDiagram (D : J ⟶ Categories.{u}) :=
  ∀ (l : SimplexCategory) (x : J.obj (op l)), Bottom (D.app _ x)

def prism (v : VoidDiagram D) (F : J ⟶ Categories.{u}) : Prism T D F where
  val :=
    { app := fun l => ↾fun z => extend (D.app _ z.1) (F.app _ z.1) (v _ z.1)
        (stdSimplex.objEquiv z.2.1)
      naturality := by
        intro a b f
        ext z
        have e := D.naturality_apply f z.1
        have k := F.naturality_apply f z.1
        have h : Bottom (Categories.map f (D.app a z.1)) := e ▸ v _ _
        exact (show extend (D.app b (J.map f z.1)) (F.app b (J.map f z.1)) (v _ _)
            (stdSimplex.objEquiv ((Δ[1] : SSet.{u+1}).map f z.2.1)) =
          extend (Categories.map f (D.app a z.1)) (Categories.map f (F.app a z.1)) h
            (stdSimplex.objEquiv ((Δ[1] : SSet.{u+1}).map f z.2.1)) from
          by congr 1) }
  property := by
    constructor
    · ext l z
      apply StrictEdge.ext_rows
      · rfl
      intro i j m s h
      apply heq_of_eq
      funext x
      exact (v _ z.1 i _).elim x
    · rfl

def read (H : Prism T D F) (x : J.obj (op l)) (p : l ⟶ ⦋1⦌) (y : T.obj (op l)) :
    Cell.{u} l := H.val.app _ (x,stdSimplex.objEquiv.symm p,y)

lemma low (H : Prism T D F) (x : J.obj (op l)) (y : T.obj (op l)) :
    read H x (l.const ⦋1⦌ 0) y = D.app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app H.property.1 (op l)) ((x,y) : (J ⊗ T).obj (op l))

lemma high (H : Prism T D F) (x : J.obj (op l)) (y : T.obj (op l)) :
    read H x (l.const ⦋1⦌ 1) y = F.app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app H.property.2 (op l)) ((x,y) : (J ⊗ T).obj (op l))

lemma reindex (H : Prism T D F) (x : J.obj (op l)) (p : l ⟶ ⦋1⦌) (y : T.obj (op l)) (f : k ⟶ l) :
    read H (J.map f.op x) (f ≫ p) (T.map f.op y) = CoherentSimplex.restrict f (read H x p y) :=
  H.val.naturality_apply f.op ((x,stdSimplex.objEquiv.symm p,y) : (J ⊗ (Δ[1] ⊗ T)).obj (op l))


lemma fixed_ob (H K : Prism T D F) (x : J.obj (op l)) (p : l ⟶ ⦋1⦌)
    (y : T.obj (op l)) (i : Index l) :
    (read H x p y).ob i = (read K x p y).ob i := by
  let a := ⦋0⦌.const l i
  change (CoherentSimplex.restrict a (read H x p y)).ob 0 =
    (CoherentSimplex.restrict a (read K x p y)).ob 0
  rw [← reindex,← reindex,show a ≫ p = ⦋0⦌.const ⦋1⦌ (p.toOrderHom i) from rfl]
  generalize p.toOrderHom i = j
  change Fin 2 at j
  fin_cases j
  · erw [low,low]
  · erw [high,high]

lemma empty_row {A B C D : InfinityCategory.{u}} (a : A = C) (b : B = D)
    (v : Vacant A) (f : Family m A.val B.val) (g : Family m C.val D.val) :
    HEq (run f) (run g) := by
  subst C D
  apply heq_of_eq
  funext x
  exact (v _).elim x

lemma unchanged {a b : Index l} {s : Mot.Flag l m} (h : Admissible a b s)
    (H : Prism T D F) (x : J.obj (op l)) (p : l ⟶ ⦋1⦌)
    (y : T.obj (op l)) (hp : p.toOrderHom a = 1) :
    HEq (run ((read H x p y).act a b m s h)) (run ((F.app _ x).act a b m s h)) := by
  obtain ⟨r,u,k⟩ := retractFlag h
  have eq : r ≫ p = l.const ⦋1⦌ 1 := by
    ext i : 3
    obtain ⟨t,hx⟩ := k i
    exact le_antisymm (Fin.le_last _) (hp.symm.trans_le (p.toOrderHom.monotone ((h.2 t).2.2 hx).1))
  have w := reindex H x p y r
  rw [eq,high, NatTrans.naturality_apply] at w
  change CoherentSimplex.restrict r (F.app _ x) = _ at w
  have row (Z : Cell.{u} l) :
      HEq (run ((CoherentSimplex.restrict r Z).act a b m s h)) (run (Z.act a b m s h)) := by
    have aux {i j : Index l} {t : Mot.Flag l m} (g : Admissible i j t)
        (ei : i = a) (ej : j = b) (et : t = s) :
        HEq (run (Z.act _ _ _ _ g)) (run (Z.act a b m s h)) := by subst_vars; rfl
    exact aux (admissible_image r h) (u 0 _ (h.2 0).1) (u 0 _ (h.2 0).2.1) (fix_image u)
  have k := row (F.app _ x)
  rw [w] at k
  exact (row _).symm.trans k

lemma unique_prism (v : VoidDiagram D) (H K : Prism T D F) : H = K := by
  apply Subtype.ext
  ext l z
  let p := stdSimplex.objEquiv z.2.1
  change read H z.1 p z.2.2 = read K z.1 p z.2.2
  apply StrictEdge.ext_rows _ _ (funext (fixed_ob H K _ _ _))
  intro a b m s h
  by_cases hp : p.toOrderHom a = 1
  · exact (unchanged h H _ _ _ hp).trans (unchanged h K _ _ _ hp).symm
  apply empty_row (fixed_ob H K _ _ _ a) (fixed_ob H K _ _ _ b)
  let f := ⦋0⦌.const l.unop a
  have w := reindex H z.1 p z.2.2 f
  have e : p.toOrderHom a = 0 := (show ∀ j : Fin 2, j ≠ 1 → j = 0 by decide) _ hp
  rw [show f ≫ p = ⦋0⦌.const ⦋1⦌ (p.toOrderHom a) from rfl,e,low] at w
  change Vacant ((CoherentSimplex.restrict f (read H z.1 p z.2.2)).ob 0)
  rw [← w]
  exact v _ _ _


lemma void_side (K : InfinityCategory.{u}) : VoidDiagram (Inert.side K 0 0) := by
  intro l x i m
  constructor
  intro z
  let B := Inert.labels 0 (x.obj i) 0
  let a : ComposableArrows (Discrete (ULift.{u} B)) m.unop.len := z.1
  exact Fin.elim0 (a.obj 0).as.down.1

lemma sum_zero [Categories.{u}.Quasicategory] [Ambient.{u}.Quasicategory]
    (d : Vertex Categories.{u}) (x : Vertex Ambient.{u}) :
    WeakEquivalence (Finite.pack (Element.parts d 0 x)) := by
  let D := Inert.side (d.ob 0) 0 0
  let A := mappingSpace (Named D) x
  let a : Inert.Ar.{u} := ⟨1⟩
  let B := mappingSpace ((diagonal (nerve (Under a)) Categories).app _ d)
    (Named (Initial.base a ≫ MotYonedaFree.Transport.unname x))
  have : (Element.diagrams a).Quasicategory := exponentials.2 _ _
  have : A.KanComplex := Pointwise.mappingKan _ _
  have : B.KanComplex := Pointwise.mappingKan _ _
  have : (power B 0).KanComplex := Finite.kan
  have aux : ∃ r : power B 0 ⟶ A, ∀ f g : A ⟶ A, f = g := by
    unfold A
    obtain ⟨F,rfl⟩ : ∃ F, x = Named F :=
      ⟨_,(MotYonedaFree.Transport.namedUnname x).symm⟩
    refine ⟨(prismEquiv _ _ _).symm (prism (void_side _) F),fun f g => ?_⟩
    apply (prismEquiv _ _ _).injective
    exact unique_prism (void_side _) _ _
  obtain ⟨r,w⟩ := aux
  apply MotMappingCopowers.isoOfInverse _ r
  · exact (w (Finite.pack (Element.parts d 0 x) ≫ r) (𝟙 A)).symm ▸ Relation.EqvGen.refl _
  · have e (f g : power B 0 ⟶ power B 0) : f = g := Finite.ext_coord fun i => Fin.elim0 i
    exact (e (r ≫ Finite.pack (Element.parts d 0 x)) (𝟙 _)).symm ▸ Relation.EqvGen.refl _

end GeoVolumeTwo.MotInertMappingTests.Empty

namespace GeoVolumeTwo.MotInertMappingTests
open GeoVolumeTwo.Mot Evaluation

lemma comparisons_of_positive (pres : SmallCategories.Expected.presentable.{u})
    (lev : SmallCategories.Expected.levels.{u})
    (single : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}),
        have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
        WeakEquivalence (Element.restriction (n := n) (a := ⟨n⟩) (b := 1)
          (𝟙 (⟨n⟩ : Inert.Ar.{u})) d x).choose)
    (sum : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}),
        have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
        WeakEquivalence (Finite.pack (Element.parts d (n+1) x)))
    (prod : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}),
        have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
        WeakEquivalence (Finite.pack (factors d (n+1) x))) :
    Mot.InertMappingTests.Expected.comparisons.{u} := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := ambientQuasi pres
  apply comparisons_of_equivalences pres lev single
  · intro d m hd n x
    cases n with
    | zero => exact Empty.sum_zero d x
    | succ n => exact sum d m hd n x
  · intro d m hd n x
    cases n with
    | zero => exact Empty.factors_zero lev d m hd x
    | succ n => exact prod d m hd n x

end GeoVolumeTwo.MotInertMappingTests

namespace GeoVolumeTwo.MotInertMappingTests.Products
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet CartesianMonoidalCategory
open SSet.HomotopyCategory
variable {n : ℕ} {l m : SimplexCategory}

def total (X : Fin n → InfinityCategory.{u}) : SSet.{u} where
  obj m := ∀ i, (X i).val.obj m
  map a := ↾fun x i => (X i).val.map a (x i)
  map_id := by intros; ext x i; simp
  map_comp := by intros; ext x i; simp

def coord (X : Fin n → InfinityCategory.{u}) (i : Fin n) : total X ⟶ (X i).val where
  app _ := ↾fun x => x i
  naturality _ _ _ := rfl

def product (X : Fin n → InfinityCategory.{u}) : InfinityCategory.{u} := by
  refine ⟨total X,⟨?_⟩⟩
  intro m i H hi hl
  have (j : Fin n) : (X j).val.Quasicategory := (X j).property
  choose f hf using fun j : Fin n => Quasicategory.hornFilling hi hl (H ≫ coord X j)
  let g : Δ[m+2] ⟶ total X :=
    { app := fun _ => ↾fun x j => (f j).app _ x
      naturality := by
        intro a b t
        ext x
        funext j
        exact NatTrans.naturality_apply (f j) t x }
  refine ⟨g,?_⟩
  ext a x
  funext j
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf j) a) x

lemma pair_inverse {C : SSet.{u}} [C.Quasicategory] (e : C _⦋1⦌) (h : Good e) :
    ∃ (f : C _⦋1⦌) (s t : C _⦋2⦌), C.δ 1 f = C.δ 0 e ∧ C.δ 0 f = C.δ 1 e ∧
      C.δ 2 s = e ∧ C.δ 0 s = f ∧ C.δ 1 s = C.σ 0 (C.δ 1 e) ∧
      C.δ 2 t = f ∧ C.δ 0 t = e ∧ C.δ 1 t = C.σ 0 (C.δ 0 e) := by
  unfold Good at h
  obtain ⟨a,ha⟩ := representative (inv (homMk (Edge.mk' e)))
  obtain ⟨t⟩ := triangle a (Edge.mk' e) (.id _) (by erw [ha,IsIso.inv_hom_id,homMk_id])
  obtain ⟨s⟩ := triangle (Edge.mk' e) a (.id _) (by erw [ha,IsIso.hom_inv_id,homMk_id])
  exact ⟨a.edge,s.simplex,t.simplex,a.src_eq,a.tgt_eq,s.d₂,s.d₀,s.d₁,t.d₂,t.d₀,t.d₁⟩

lemma good_prod {X : Fin n → InfinityCategory.{u}} (e : (total X) _⦋1⦌)
    (h : ∀ i, Good (C := (X i).val) (e i)) : Good (C := total X) e := by
  have (j : Fin n) : (X j).val.Quasicategory := (X j).property
  choose f s t hf using fun i => pair_inverse _ (h i)
  let a : Edge ((total X).δ 0 e) ((total X).δ 1 e) :=
    Edge.mk f (funext fun i => (hf i).1) (funext fun i => (hf i).2.1)
  have u : (Edge.mk' e).CompStruct a (.id _) :=
    ⟨s,funext fun i => (hf i).2.2.1,funext fun i => (hf i).2.2.2.1,funext fun i => (hf i).2.2.2.2.1⟩
  have v : a.CompStruct (Edge.mk' e) (.id _) :=
    ⟨t,funext fun i => (hf i).2.2.2.2.2.1,funext fun i => (hf i).2.2.2.2.2.2.1,funext fun i => (hf i).2.2.2.2.2.2.2⟩
  exact ⟨homMk a,(homMk_comp_homMk u).trans (homMk_id _),(homMk_comp_homMk v).trans (homMk_id _)⟩


abbrev Cell := Empty.Cell.{u}

def combine (F : Fin n → Cell.{u} l) : Cell.{u} l where
  ob i := product fun j => (F j).ob i
  act a b m s h :=
    { app := fun k => ↾fun x j => ((F j).act a b m s h).app k (x.1,x.2 j)
      naturality := by
        intro i k f
        ext x
        funext j
        exact NatTrans.naturality_apply ((F j).act a b m s h) f ((x.1,x.2 j) : (stdSimplex.obj m ⊗ ((F j).ob a).val).obj i) }
  inv a b m s h e f x := good_prod (X := fun j => (F j).ob b) _
    (fun j => (F j).inv a b m s h e f (x j))
  natural a b m s h k f g := by
    ext i x
    funext j
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((F j).natural a b m s h k f g) i)
      ((x.1,x.2 j) : (stdSimplex.obj k ⊗ ((F j).ob a).val).obj i)
  unit a m s h e x := funext fun j => (F j).unit a m s h e (x j)
  comp a b c m s t r h g d u x := funext fun j => (F j).comp a b c m s t r h g d u (x j)

def P (n : ℕ) : power Categories.{u} n ⟶ Categories.{u} where
  app _ := ↾combine
  naturality _ _ _ := rfl

def diag (n : ℕ) (X : SSet.{u}) : X ⟶ power X n := Finite.pack fun _ => 𝟙 _

def link {A B C D : InfinityCategory.{u}} (f : Family m A.val B.val)
    (g : Family m C.val D.val) (w : A.val ⟶ C.val) (i j : Fin 2) (h : i ≤ j) :
    Family m (StrictEdge.endpoint A C i).val (StrictEdge.endpoint B D j).val :=
  match i,j with
  | 0,0 => f
  | 0,1 => (_ ◁ w) ≫ g
  | 1,1 => g
  | 1,0 => False.elim (by revert h; decide)

lemma link_inv {A B C D : InfinityCategory.{u}} (f : Family m A.val B.val)
    (g : Family m C.val D.val) (w : A.val ⟶ C.val) (i j : Fin 2) (h : i ≤ j)
    (u : CoreFamily f) (v : CoreFamily g) :
    CoreFamily (link (A := A) (B := B) (C := C) (D := D) f g w i j h) := by
  fin_cases i <;> fin_cases j
  · exact u
  · intro e x
    have k := w.naturality_apply (SimplexCategory.σ 0).op x
    exact (show Pointwise.Good (C := D.val) (g.app _ (stdSimplex.objEquiv.symm e,
      w.app _ (A.val.σ 0 x))) from by
      change Good (C := D.val) (g.app _ (_,w.app _ (A.val.map (SimplexCategory.σ 0).op x)))
      rw [k]
      exact v e _)
  · contradiction
  · exact v

lemma link_comp {A B C D E F : InfinityCategory.{u}}
    {f : Family m A.val B.val} {g : Family m B.val C.val} {r : Family m A.val C.val}
    {a : Family m D.val E.val} {b : Family m E.val F.val} {c : Family m D.val F.val}
    (w : A.val ⟶ D.val) (v : B.val ⟶ E.val) (i j k : Fin 2) (h : i ≤ j) (l : j ≤ k)
    (e : ∀ x, run r x = run g (run f x)) (d : ∀ x, run c x = run b (run a x))
    (p : ∀ x, v.app _ (run f x) = run a (w.app _ x)) :
    ∀ x, run (link (A := A) (B := C) (C := D) (D := F) r c w i k (h.trans l)) x =
      run (link (A := B) (B := C) (C := E) (D := F) g b v j k l)
        (run (link (A := A) (B := B) (C := D) (D := E) f a w i j h) x) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try first | contradiction | exact e | exact d
  · intro x
    exact (d (w.app _ x)).trans (congrArg (run b) (p x).symm)
  · exact fun x => d (w.app _ x)


def join (A B : Cell.{u} l) (w : ∀ i, (A.ob i).val ⟶ (B.ob i).val)
    (e : ∀ i j m s h x, (w j).app _ (run (A.act i j m s h) x) =
      run (B.act i j m s h) ((w i).app _ x)) (p : l ⟶ ⦋1⦌) : Cell.{u} l where
  ob i := StrictEdge.endpoint (A.ob i) (B.ob i) (p.toOrderHom i)
  act i j m s h := link (A.act i j m s h) (B.act i j m s h) (w i) _ _
    (MotMappingEnriched.ordered p h)
  inv i j m s h u := link_inv _ _ _ _ _ _ (A.inv _ _ _ _ h u) (B.inv _ _ _ _ h u)
  natural i j m s h k a g := by
    rw [A.natural _ _ _ _ h _ a g,B.natural _ _ _ _ h _ a g]
    generalize MotMappingEnriched.ordered p h = z
    generalize p.toOrderHom i = u at *
    generalize p.toOrderHom j = t at *
    fin_cases u <;> fin_cases t <;> first | contradiction | rfl
  unit i m s h u := by
    generalize MotMappingEnriched.ordered p h = z
    generalize p.toOrderHom i = t at *
    fin_cases t
    · exact A.unit _ _ _ h u
    · exact B.unit _ _ _ h u
  comp i j k m s t r h g d u :=
    link_comp (w i) (w j) _ _ _ (MotMappingEnriched.ordered p h) (MotMappingEnriched.ordered p g)
      (A.comp _ _ _ _ _ _ _ h g d u) (B.comp _ _ _ _ _ _ _ h g d u) (e i j m s h)

open MonoidalClosed Pointwise.Comparison MappingUniversal
def unitMap (n : ℕ) : Categories.{u} ⟶ Arr Categories :=
  curry (show Δ[1] ⊗ Categories.{u} ⟶ Categories from
    { app := fun _ => ↾fun z => join z.2 (combine (fun _ : Fin n => z.2))
        (fun i => diag n (z.2.ob i).val) (by intros; rfl) (stdSimplex.objEquiv z.1)
      naturality := by intros; rfl })

def counitMap (i : Fin n) : power Categories.{u} n ⟶ Arr Categories :=
  curry (show Δ[1] ⊗ power Categories.{u} n ⟶ Categories from
    { app := fun _ => ↾fun z => join (combine z.2) (z.2 i)
        (fun j => coord (fun k => (z.2 k).ob j) i) (by intros; rfl) (stdSimplex.objEquiv z.1)
      naturality := by intros; rfl })

lemma unit_left : unitMap.{u} n ≫ src Categories = 𝟙 _ := by
  rw [src,← end_uncurry,unitMap,uncurry_curry]
  rfl
lemma unit_right : unitMap.{u} n ≫ tgt Categories = diag n Categories ≫ P n := by
  rw [tgt,← end_uncurry,unitMap,uncurry_curry]
  rfl
lemma counit_left (i : Fin n) : counitMap.{u} i ≫ src Categories = P n := by
  rw [src,← end_uncurry,counitMap,uncurry_curry]
  rfl
lemma counit_right (i : Fin n) : counitMap.{u} i ≫ tgt Categories = StrictEdge.coordinate Categories i := by
  rw [tgt,← end_uncurry,counitMap,uncurry_curry]
  rfl

end GeoVolumeTwo.MotInertMappingTests.Products

namespace GeoVolumeTwo.MotInertMappingTests.Products
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise Pointwise.Comparison SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction MappingUniversal Pasting
open GeoVolumeTwo.MotMappingPointwise.Border MonoidalClosed
variable {n : ℕ} {A B T : SSet.{u}}

def bundle {l : ℕ} (f : Fin n → (T ⟶ Mapping Δ[l] A)) :
    T ⟶ Mapping Δ[l] (power A n) := curry (Finite.pack fun i => uncurry (f i))

lemma bundle_proj {l : ℕ} (f : Fin n → (T ⟶ Mapping Δ[l] A)) (i : Fin n) :
    bundle f ≫ (ihom Δ[l]).map (StrictEdge.coordinate A i) = f i := by
  apply uncurry_injective
  rw [uncurry_natural_right,bundle,uncurry_curry,Finite.proj]

lemma bundle_ext {l : ℕ} {a b : T ⟶ Mapping Δ[l] (power A n)}
    (h : ∀ i, a ≫ (ihom Δ[l]).map (StrictEdge.coordinate A i) =
      b ≫ (ihom Δ[l]).map (StrictEdge.coordinate A i)) : a = b := by
  apply uncurry_injective
  apply Finite.ext_coord
  intro i
  rw [← uncurry_natural_right,← uncurry_natural_right,h]

lemma bundle_face (s : Fin n → (T ⟶ Tri A)) (j : Fin 3) (a : Fin n → (T ⟶ Arr A))
    (h : ∀ i, s i ≫ edgeRestriction A j = a i) :
    bundle s ≫ edgeRestriction _ j = bundle a := by
  apply bundle_ext
  intro i
  rw [bundle_proj,← postFace,bundle_proj,h]

lemma bundle_comp {a b c : Fin n → (T ⟶ Arr A)} (h : ∀ i, Comp (a i) (b i) (c i)) :
    Comp (bundle a) (bundle b) (bundle c) := by
  choose s l r k using h
  exact ⟨bundle s,bundle_face s 2 a l,bundle_face s 0 b r,bundle_face s 1 c k⟩

lemma bundle_diag (a : T ⟶ Arr A) :
    bundle (fun _ : Fin n => a) = a ≫ act (diag n A) := by
  apply bundle_ext
  intro i
  rw [bundle_proj,actComp,diag,Finite.proj,act,CategoryTheory.Functor.map_id,Category.comp_id]

lemma bundle_pre {U : SSet.{u}} (p : U ⟶ T) (a : Fin n → (T ⟶ Arr A)) :
    bundle (fun i => p ≫ a i) = p ≫ bundle a := by
  apply bundle_ext
  intro i
  rw [bundle_proj,Category.assoc,bundle_proj]

lemma bundle_end (a : Fin n → (T ⟶ Arr A)) (x : Vertex A) (j : Fin 2)
    (h : ∀ i, a i ≫ evalAt A 1 j = SSet.const x) :
    bundle a ≫ evalAt _ 1 j = SSet.const ((diag n A).app _ x) := by
  apply Finite.ext_coord
  intro i
  rw [← ev,act,bundle_proj,h,const_comp]
  rfl

lemma natural (e : T ⟶ Arr A) (x y : Vertex A)
    (l : e ≫ src A = SSet.const x) (r : e ≫ tgt A = SSet.const y)
    (h : A ⟶ Arr B) (p q : A ⟶ B)
    (s : h ≫ src B = p) (t : h ≫ tgt B = q) :
    ∃ w, Comp (SSet.const (h.app _ x)) (e ≫ act q) w ∧
      Comp (e ≫ act p) (SSet.const (h.app _ y)) w := by
  let W := e ≫ act h
  refine ⟨_,⟨Square.tri W 0,?_,?_,rfl⟩,⟨Square.tri W 1,?_,?_,(Square.seam W).symm⟩⟩
  · unfold W; rw [Square.bottom,src,ev,l,const_comp]
  · unfold W; rw [Square.right,actComp,t]
  · unfold W; rw [Square.left,actComp,s]
  · unfold W; rw [Square.top,tgt,ev,r,const_comp]


def vertex (X : InfinityCategory.{u}) : Vertex Categories.{u} where
  ob _ := X
  act _ _ _ _ _ := CartesianMonoidalCategory.snd _ _
  inv _ _ _ _ _ _ _ x := goodConstant _ x
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

lemma v_eq (x : Vertex Categories.{u}) : vertex (x.ob 0) = x := Triangle.catVertex rfl

def pow (X : InfinityCategory.{u}) (n : ℕ) := product (fun _ : Fin n => X)

abbrev rep (x : Vertex Categories.{u}) (n : ℕ) :=
  (diag n Categories).app _ x
abbrev px (x : Vertex Categories.{u}) (n : ℕ) := (P n).app _ (rep x n)

abbrev unit (x : Vertex Categories.{u}) (n : ℕ) := (unitMap n).app _ x
abbrev counit (x : Vertex Categories.{u}) (i : Fin n) := (counitMap i).app _ (rep x n)

lemma unit_at (X : InfinityCategory.{u}) (n : ℕ) :
    unit (vertex X) n = Named (SSet.yonedaEquiv.symm
      (StrictEdge.edge (X := X) (Y := pow X n) (diag n X.val))) := by
  rw [← namedUnname (unit _ _)]
  apply congrArg Named
  rw [SSet.yonedaEquiv.eq_symm_apply,unname,unit,← const_comp,uncurry_natural_left,
      unitMap,uncurry_curry]
  exact StrictEdge.normal _

lemma counit_at (X : InfinityCategory.{u}) (i : Fin n) :
    counit (vertex X) i = Named (SSet.yonedaEquiv.symm
      (StrictEdge.edge (X := pow X n) (Y := X) (StrictEdge.coordinate X.val i))) := by
  rw [← namedUnname (counit _ _)]
  apply congrArg Named
  rw [SSet.yonedaEquiv.eq_symm_apply,unname,counit,← const_comp,uncurry_natural_left,
      counitMap,uncurry_curry]
  exact StrictEdge.normal _

lemma frozen_at (X : InfinityCategory.{u}) :
    frozen Δ[1] (vertex X) = Named (SSet.yonedaEquiv.symm
      (StrictEdge.edge (X := X) (Y := X) (𝟙 _))) := by
  rw [← namedUnname (frozen _ _)]
  apply congrArg Named
  rw [SSet.yonedaEquiv.eq_symm_apply,unname,frozenEq]
  exact StrictEdge.normal _

lemma tri_one (T : SSet.{u+1}) (x : Vertex Categories.{u}) (i : Fin n) :
    Comp (SSet.const (X := T) (unit x n)) (SSet.const (counit x i))
      (SSet.const (frozen Δ[1] x)) := by
  rw [← v_eq x,unit_at,counit_at,frozen_at]
  obtain ⟨l,r,k⟩ := StrictEdge.faces (X := x.ob 0) (Y := pow (x.ob 0) n) (Z := x.ob 0)
    (diag n _) (StrictEdge.coordinate _ i)
  exact constant T ⟨_,l,r,k⟩


def extract (X : InfinityCategory.{u}) (n : ℕ) :
    (pow (pow X n) n).val ⟶ (pow X n).val where
  app _ := ↾fun x i => x i i
  naturality _ _ _ := rfl

lemma extract_act (X : InfinityCategory.{u}) (n : ℕ) (T : SSet.{u+1}) :
    bundle (fun i : Fin n => SSet.const (X := T) (counit (vertex X) i)) ≫ act (P n) =
      constEdge T (StrictEdge.edge (X := pow (pow X n) n) (Y := pow X n) (extract X n)) := by
  let e : Relations.Arrow (power Categories.{u} n) := fun i =>
    StrictEdge.edge (X := pow X n) (Y := X) (StrictEdge.coordinate X.val i)
  have h : bundle (fun i : Fin n => SSet.const (X := T) (counit (vertex X) i)) =
      constEdge T e := by
    apply bundle_ext
    intro i
    rw [bundle_proj,counit_at,constEdge,const_comp,namedPost]
    congr 2
  rw [h,constEdge,constEdge,act,const_comp,namedPost]
  congr 2
  rw [SSet.yonedaEquiv.eq_symm_apply,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  exact StrictEdge.normal _

lemma tri_two (T : SSet.{u+1}) (x : Vertex Categories.{u}) (n : ℕ) :
    Comp (SSet.const (X := T) (unit (px x n) n))
      (bundle (fun i : Fin n => SSet.const (counit x i)) ≫ act (P n))
      (SSet.const (frozen Δ[1] (px x n))) := by
  rw [← v_eq x,extract_act,show px (vertex (x.ob 0)) n = vertex (pow (x.ob 0) n)
    from Triangle.catVertex rfl,unit_at,frozen_at]
  obtain ⟨l,r,k⟩ := StrictEdge.faces (X := pow (x.ob 0) n) (Y := pow (pow (x.ob 0) n) n)
    (Z := pow (x.ob 0) n) (diag n _) (extract _ n)
  exact constant T ⟨_,l,r,k⟩


variable [Categories.{u}.Quasicategory]
variable {U : SSet.{u+1}} {x y : Vertex Categories.{u}}

lemma from_factors (f : Fin n → (U ⟶ Arr Categories.{u}))
    (s : ∀ i, f i ≫ src Categories = SSet.const x)
    (t : ∀ i, f i ≫ tgt Categories = SSet.const y)
    (g : U ⟶ Arr Categories.{u})
    (h : Comp (SSet.const (unit x n)) (bundle f ≫ act (P n)) g) (i : Fin n) :
    Comp g (SSet.const (counit y i)) (f i) := by
  obtain ⟨w,l,r⟩ := natural (bundle f) (rep x n) (rep y n)
    (bundle_end _ x 0 s) (bundle_end _ y 1 t) (counitMap i) _ _
    (counit_left i) (counit_right i)
  rw [act,bundle_proj] at l
  apply (Pasting.assoc h r).mp
  apply (Pasting.assoc (tri_one U x i) l).mpr
  exact ⟨deg 0 (f i),deg0 _ _ (s i),degId _ _ _ (.inl rfl),degId _ _ _ (.inr rfl)⟩

lemma to_factors (g : U ⟶ Arr Categories.{u}) (s : g ≫ src Categories = SSet.const x)
    (t : g ≫ tgt Categories = SSet.const (px y n))
    (f : Fin n → (U ⟶ Arr Categories.{u})) (h : ∀ i, Comp g (SSet.const (counit y i)) (f i)) :
    Comp (SSet.const (unit x n)) (bundle f ≫ act (P n)) g := by
  obtain ⟨w,l,r⟩ := natural g _ _ s t (unitMap n) _ _ unit_left unit_right
  rw [act,CategoryTheory.Functor.map_id,Category.comp_id] at r
  have k := Pasting.image (P n) (bundle_comp h)
  rw [bundle_diag,actComp] at k
  apply (Pasting.assoc l k).mpr
  apply (Pasting.assoc r (tri_two U y n)).mp
  exact ⟨deg 1 g,degId _ _ _ (.inr rfl),deg1 _ _ t,degId _ _ _ (.inl rfl)⟩


lemma lift_family (f : Fin n → (U ⟶ mappingSpace x y)) :
    ∃ g : U ⟶ mappingSpace x (px y n), ∀ i,
      Comp (g ≫ forgetEndpoints _ _) (SSet.const (counit y i)) (f i ≫ forgetEndpoints _ _) := by
  let a := fun i => f i ≫ forgetEndpoints _ _
  let u := SSet.const (X := U) (unit x n)
  let b := bundle a ≫ act (P n)
  have us : u ≫ src Categories = SSet.const x := by
    unfold u unit
    rw [← const_comp,Category.assoc,unit_left,Category.comp_id]
  have ut : u ≫ tgt Categories = SSet.const (px x n) := by
    unfold u unit
    rw [← const_comp,Category.assoc,unit_right,const_comp]
    rfl
  have as' : ∀ i, a i ≫ src Categories = SSet.const x := fun i => (mem _).1
  have at' : ∀ i, a i ≫ tgt Categories = SSet.const y := fun i => (mem _).2
  have bs : b ≫ src Categories = SSet.const (px x n) := by
    unfold b; rw [src,ev,bundle_end _ x 0 as',const_comp]
  have bt : b ≫ tgt Categories = SSet.const (px y n) := by
    unfold b; rw [tgt,ev,bundle_end _ y 1 at',const_comp]
  obtain ⟨k,l,r⟩ := Pointwise.Comparison.compose u b (ut.trans bs.symm)
  obtain ⟨s,t,_⟩ := faceEnds k
  rw [l,us] at s
  rw [r,bt] at t
  exact ⟨restrictTo _ s t,from_factors a as' at' _ ⟨k,l,r,rfl⟩⟩

lemma weak (p : Fin n → (mappingSpace x (px y n) ⟶ mappingSpace x y))
    (h : ∀ i, Comp (forgetEndpoints x (px y n)) (SSet.const (counit y i))
      (p i ≫ forgetEndpoints _ _)) : WeakEquivalence (Finite.pack p) := by
  let A := mappingSpace x (px y n)
  let B := mappingSpace x y
  have : A.KanComplex := mappingKan _ _
  have : B.KanComplex := mappingKan _ _
  have : (power B n).KanComplex := Finite.kan
  obtain ⟨g,k⟩ := lift_family (fun i : Fin n => StrictEdge.coordinate B i)
  apply MotMappingCopowers.isoOfInverse _ g
  · have w (i : Fin n) := Pasting.restrict (Finite.pack p) (k i)
    have l (i : Fin n) : Comp ((Finite.pack p ≫ g) ≫ forgetEndpoints _ _) (SSet.const (counit y i))
        (p i ≫ forgetEndpoints _ _) := by
      have j := w i
      rw [comp_const,← Category.assoc (Finite.pack p) (StrictEdge.coordinate _ _),Finite.proj,
        ← Category.assoc] at j
      exact j
    have a := to_factors _ (mem (Finite.pack p ≫ g)).1 (mem _).2 _ l
    have b := to_factors _ (mem (𝟙 A)).1 (mem _).2 (fun i => p i ≫ forgetEndpoints _ _)
      (by rw [Category.id_comp]; exact h)
    exact Pasting.compare a b
  · apply Finite.pack_rel (fun i => g ≫ p i) (fun i => StrictEdge.coordinate B i)
    intro i
    have j := Pasting.restrict g (h i)
    rw [comp_const,← Category.assoc g (p i)] at j
    exact Pasting.compare j (k i)


open Evaluation

omit [Categories.{u}.Quasicategory] in
lemma at_value (z : Vertex Ambient.{u}) (i : Fin n) :
    counit ((arity 1).app _ z) i =
      Named (SSet.yonedaEquiv.symm (toFactor (unname z) n i)) := by
  rw [eval_at_source,← v_eq (Categories.δ 1 _),counit_at]
  rfl

lemma weak_of_eq (z : Vertex Categories.{u}) (hz : z = px y n)
    (p : Fin n → (mappingSpace x z ⟶ mappingSpace x y))
    (h : ∀ i, Comp (forgetEndpoints x z) (SSet.const (counit y i))
      (p i ≫ forgetEndpoints _ _)) : WeakEquivalence (Finite.pack p) := by
  subst z
  exact weak p h

lemma factors_weak (d : Vertex Categories.{u}) (n : ℕ) (z : Vertex Ambient.{u}) :
    WeakEquivalence (Finite.pack (factors d n z)) := by
  apply weak_of_eq _ _ (factors d n z)
  · intro i
    rw [at_value]
    exact (post_at (toFactor (unname z) n i) d _ _ (factor_source (unname z) n i)
      (factor_target z n i)).choose_spec
  · rw [eval_at_source]
    exact Triangle.catVertex rfl

end GeoVolumeTwo.MotInertMappingTests.Products

namespace GeoVolumeTwo.MotInertMappingTests
open GeoVolumeTwo.Mot

lemma comparisons_of_yoneda (pres : SmallCategories.Expected.presentable.{u})
    (lev : SmallCategories.Expected.levels.{u})
    (single : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}),
        have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
        WeakEquivalence (Element.restriction (n := n) (a := ⟨n⟩) (b := 1)
          (𝟙 (⟨n⟩ : Inert.Ar.{u})) d x).choose)
    (sum : ∀ (d : Vertex Categories.{u}) (m : ℕ), underlying d = Δ[m] →
      ∀ n (x : Vertex Ambient.{u}),
        have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
        WeakEquivalence (Finite.pack (Element.parts d (n+1) x))) :
    Mot.InertMappingTests.Expected.comparisons.{u} := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  exact comparisons_of_positive pres lev single sum fun d _ _ _ x => Products.factors_weak d _ x

end GeoVolumeTwo.MotInertMappingTests

namespace GeoVolumeTwo.MotInertMappingTests.Tail
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore.LongHom Inert SSet
variable {l m k : SimplexCategory} {a : Ar.{u}}

def cut (i : Index l) : l ⟶ l :=
  SimplexCategory.Hom.mk ⟨fun j => max i j, fun _ _ h => max_le_max_left _ h⟩

lemma fixes {i j : Index l} {s : Mot.Flag l m} (h : Admissible i j s) :
    Fixes (cut i) s :=
  fun t _ e => max_eq_right ((h.2 t).2.2 e).1

def raise (F : ComposableArrows Ar.{u} l.len) (i : Index l) (z : a ⟶ F.obj i) :
    ComposableArrows (Under a) l.len where
  obj j := Under.mk (z ≫ F.map (homOfLE (le_max_left i j)))
  map {j k} f := Under.homMk (F.map (homOfLE (max_le_max_left i (leOfHom f)))) (by
    dsimp
    rw [Category.assoc,← F.map_comp]
    rfl)
  map_id j := by
    ext
    exact F.map_id _
  map_comp {j k t} f g := by
    ext
    exact F.map_comp (homOfLE (max_le_max_left i (leOfHom f)))
      (homOfLE (max_le_max_left i (leOfHom g)))

lemma forget_raise (F : ComposableArrows Ar.{u} l.len) (i : Index l) (z : a ⟶ F.obj i) :
    (Initial.base a).app (op l) (raise F i z) = (nerve Ar.{u}).map (cut i).op F := rfl

def fromStart (F : ComposableArrows Ar.{u} l.len) (z : a ⟶ F.obj 0) :
    ComposableArrows (Under a) l.len where
  obj j := Under.mk (z ≫ F.map (homOfLE (Fin.zero_le j)))
  map {j k} f := Under.homMk (F.map f) (by
    dsimp
    rw [Category.assoc,← F.map_comp]
    rfl)
  map_id j := by ext; exact F.map_id _
  map_comp f g := by ext; exact F.map_comp f g

lemma recover (G : ComposableArrows (Under a) l.len) :
    fromStart (l := l) (G ⋙ Under.forget a) (G.obj 0).hom = G := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro j
    change Under.mk ((G.obj 0).hom ≫ (G.map (homOfLE (Fin.zero_le j))).right) = G.obj j
    rw [Under.w]
    rfl
  · intro i j f
    ext
    simp only [Under.comp_right,Under.eqToHom_right]
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl


lemma recover_tail (G : ComposableArrows (Under a) l.len) (i : Index l) :
    raise (l := l) (G ⋙ Under.forget a) i (G.obj i).hom =
      (nerve (Under a)).map (cut i).op G := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro j
    change Under.mk ((G.obj i).hom ≫ (G.map (homOfLE (le_max_left i j))).right) =
      G.obj (max i j)
    rw [Under.w]
    rfl
  · intro i j f
    ext
    simp only [Under.comp_right,Under.eqToHom_right]
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl

lemma restrict_raise (F : ComposableArrows Ar.{u} l.len) (i : Index l) (z : a ⟶ F.obj i)
    (f : k ⟶ l) (h : ∀ j, i ≤ f.toOrderHom j) :
    (nerve (Under a)).map f.op (raise F i z) =
    fromStart (l := k) ((nerve Ar.{u}).map f.op F)
      (z ≫ F.map (homOfLE (h 0))) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro j
    change Under.mk (z ≫ F.map (homOfLE (le_max_left i (f.toOrderHom j)))) =
      Under.mk ((z ≫ F.map (homOfLE (h 0))) ≫ F.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le j))))
    rw [Category.assoc,← F.map_comp]
    have aux (b c : Index l) (p : i ≤ b) (q : i ≤ c) (e : b = c) :
        Under.mk (z ≫ F.map (homOfLE p)) = Under.mk (z ≫ F.map (homOfLE q)) := by subst c; rfl
    exact aux _ _ _ (h j) (max_eq_right (h j))
  · intro a b g
    ext
    simp only [Under.comp_right,Under.eqToHom_right]
    have aux {u v w x : Index l} (e : u = v) (k : w = x) (a : u ⟶ w) (b : v ⟶ x) :
        F.map a = eqToHom (congrArg F.obj e) ≫ F.map b ≫ eqToHom (congrArg F.obj k.symm) := by
      subst v x
      simp [Subsingleton.elim a b]
    exact aux (max_eq_right (h a)) (max_eq_right (h b)) (homOfLE (max_le_max_left i (f.toOrderHom.monotone (leOfHom g)))) (homOfLE (f.toOrderHom.monotone (leOfHom g)))

end GeoVolumeTwo.MotInertMappingTests.Tail

namespace GeoVolumeTwo.MotInertMappingTests.Mixed
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet MappingCore
open GeoVolumeTwo.MotInertMappingTests.Empty (Cell read reindex low high)
variable {J T : SSet.{u+1}} {D F : J ⟶ Categories.{u}} {l m k : SimplexCategory}
  {i j q : Index l} {s t r : Mot.Flag l m}
abbrev ob (F : J ⟶ Categories.{u}) (x : J.obj (op l)) (i : Index l) := (F.app _ x).ob i
abbrev row (F : J ⟶ Categories.{u}) (x : J.obj (op l)) (h : Admissible i j s) :=
  (F.app _ x).act _ _ _ _ h

structure Rows (T : SSet.{u+1}) (D F : J ⟶ Categories.{u}) where
  get : ∀ {l : SimplexCategory} (x : J.obj (op l)) (p : l ⟶ ⦋1⦌) (_y : T.obj (op l))
    {i j : Index l} {m} {s : Mot.Flag l m} (_ : Admissible i j s),
    p.toOrderHom i = 0 → p.toOrderHom j = 1 → Family m (ob D x i).val (ob F x j).val
  core : ∀ {l} (x : J.obj (op l)) p y {i j m s} (h : Admissible (n := l) (m := m) i j s) e d,
    CoreFamily (get x p y h e d)
  nat : ∀ {l} (x : J.obj (op l)) p y {i j m s} (h : Admissible (n := l) (m := m) i j s) e d
    {k} (f : k ⟶ m) (g : Admissible i j (s ∘ f.toOrderHom)),
    get x p y g e d = (stdSimplex.map f ▷ _) ≫ get x p y h e d
  before : ∀ {l} (x : J.obj (op l)) p y {i j q m s t r}
    (h : Admissible (n := l) (m := m) i j s) (g : Admissible j q t) (w : Admissible i q r),
    (∀ b, r b = s b ∪ t b) → ∀ ei ej eq z, run (get x p y w ei eq) z =
      run (get x p y g ej eq) (run (row D x h) z)
  after : ∀ {l} (x : J.obj (op l)) p y {i j q m s t r}
    (h : Admissible (n := l) (m := m) i j s) (g : Admissible j q t) (w : Admissible i q r),
    (∀ b, r b = s b ∪ t b) → ∀ ei ej eq z, run (get x p y w ei eq) z =
      run (row F x g) (run (get x p y h ei ej) z)
  change : ∀ {l} (x : J.obj (op l)) p y {k} (f : k ⟶ l) {i j m s}
    (h : Admissible (n := k) (m := m) i j s) e d,
    HEq (get (J.map f.op x) (f ≫ p) (T.map f.op y) h e d)
      (get x p y (admissible_image f h) e d)

variable {A B C E X Y : InfinityCategory.{u}}

def transport (f : Family m A.val B.val) (e : A = X) (d : B = Y) : Family m X.val Y.val :=
  by subst X Y; exact f

lemma heq_transport (f : Family m A.val B.val) (e : A = X) (d : B = Y) :
    HEq (transport f e d) f := by subst X Y; rfl

lemma core_of (f : Family m A.val B.val) (g : Family m C.val E.val)
    (a : A = C) (b : B = E) (e : HEq f g) (h : CoreFamily g) : CoreFamily f := by
  subst C E; rwa [eq_of_heq e]

lemma natural_of (f : Family m A.val B.val) (g : Family m C.val E.val)
    (v : Family k A.val B.val) (w : Family k C.val E.val)
    (a : A = C) (b : B = E) (e : HEq f g) (d : HEq v w) (α : k ⟶ m)
    (h : w = (stdSimplex.map α ▷ _) ≫ g) :
    v = (stdSimplex.map α ▷ _) ≫ f := by
  subst C E; rwa [eq_of_heq e,eq_of_heq d]

lemma comp_of (f : Family m A.val B.val) (g : Family m B.val C.val) (r : Family m A.val C.val)
    (v : Family m X.val Y.val) (w : Family m Y.val E.val) (z : Family m X.val E.val)
    (a : A = X) (b : B = Y) (c : C = E) (e : HEq f v) (d : HEq g w) (u : HEq r z)
    (h : ∀ x, run z x = run w (run v x)) : ∀ x, run r x = run g (run f x) := by
  subst X Y E
  rwa [eq_of_heq e,eq_of_heq d,eq_of_heq u]

variable (H : Prism T D F) (x : J.obj (op l)) (p : l ⟶ ⦋1⦌) (y : T.obj (op l))

lemma at_low (e : p.toOrderHom i = 0) : (read H x p y).ob i = ob D x i := by
  let f := ⦋0⦌.const l i
  have w := reindex H x p y f
  rw [show f ≫ p = ⦋0⦌.const ⦋1⦌ (p.toOrderHom i) from rfl,e,low,NatTrans.naturality_apply] at w
  exact congrArg (fun z => z.ob 0) w.symm

lemma at_high (e : p.toOrderHom i = 1) : (read H x p y).ob i = ob F x i := by
  let f := ⦋0⦌.const l i
  have w := reindex H x p y f
  rw [show f ≫ p = ⦋0⦌.const ⦋1⦌ (p.toOrderHom i) from rfl,e,high,NatTrans.naturality_apply] at w
  exact congrArg (fun z => z.ob 0) w.symm

lemma pure (h : Admissible i j s) (e : p.toOrderHom i = p.toOrderHom j) :
    HEq ((read H x p y).act i j m s h)
      ((read H x (l.const ⦋1⦌ (p.toOrderHom i)) y).act i j m s h) := by
  obtain ⟨r,u,k⟩ := LongHom.retractFlag h
  have eq : r ≫ p = r ≫ l.const ⦋1⦌ (p.toOrderHom i) := by
    ext a : 3
    obtain ⟨t,hx⟩ := k a
    exact le_antisymm ((p.toOrderHom.monotone ((h.2 t).2.2 hx).2).trans_eq e.symm)
      (p.toOrderHom.monotone ((h.2 t).2.2 hx).1)
  have aux (q : l ⟶ ⦋1⦌) : HEq ((read H (J.map r.op x) (r ≫ q) (T.map r.op y)).act i j m s h)
      ((read H x q y).act i j m s h) := by
    rw [reindex]
    have a {i' j' : Index l} {s' : Mot.Flag l m} (g : Admissible i' j' s')
        (a : i' = i) (b : j' = j) (c : s' = s) :
        HEq ((read H x q y).act _ _ _ _ g) ((read H x q y).act _ _ _ _ h) := by subst_vars; rfl
    exact a (admissible_image r h) (u 0 _ (h.2 0).1) (u 0 _ (h.2 0).2.1) (LongHom.fix_image u)
  have a := aux p
  rw [eq] at a
  exact a.symm.trans (aux _)


lemma lower (h : Admissible i j s) (e : p.toOrderHom i = 0) (d : p.toOrderHom j = 0) :
    HEq ((read H x p y).act i j m s h) (row D x h) := by
  have w := pure H x p y h (e.trans d.symm)
  rw [e,low] at w
  exact w
lemma upper (h : Admissible i j s) (e : p.toOrderHom i = 1) (d : p.toOrderHom j = 1) :
    HEq ((read H x p y).act i j m s h) (row F x h) := by
  have w := pure H x p y h (e.trans d.symm)
  rw [e,high] at w
  exact w

def takeRows (H : Prism T D F) : Rows T D F where
  get x p y _ _ _ _ h e d := transport ((read H x p y).act _ _ _ _ h)
    (at_low H x p y e) (at_high H x p y d)
  core x p y _ _ _ _ h e d := core_of _ _ (at_low H x p y e).symm (at_high H x p y d).symm
    (heq_transport _ _ _) ((read H x p y).inv _ _ _ _ h rfl)
  nat x p y _ _ _ _ h e d _ f g := natural_of _ _ _ _ (at_low H x p y e).symm (at_high H x p y d).symm
    (heq_transport _ _ _) (heq_transport _ _ _) f ((read H x p y).natural _ _ _ _ h _ f g)
  before x p y _ _ _ _ _ _ _ h g w u ei ej eq := comp_of _ _ _ _
    _ _ (at_low H x p y ei).symm (at_low H x p y ej).symm (at_high H x p y eq).symm
    (lower H x p y h ei ej).symm (heq_transport _ _ _) (heq_transport _ _ _)
    ((read H x p y).comp _ _ _ _ _ _ _ h g w u)
  after x p y _ _ _ _ _ _ _ h g w u ei ej eq := comp_of _ _ _ _
    _ _ (at_low H x p y ei).symm (at_high H x p y ej).symm (at_high H x p y eq).symm
    (heq_transport _ _ _) (upper H x p y g ej eq).symm (heq_transport _ _ _)
    ((read H x p y).comp _ _ _ _ _ _ _ h g w u)
  change x p y _ f _ _ _ _ h e d := by
    refine (heq_transport _ _ _).trans (HEq.trans ?_ (heq_transport _ _ _).symm)
    rw [reindex]; rfl

abbrev Cross (A B : InfinityCategory.{u}) (i j : Fin 2) (m : SimplexCategory) :=
  i = 0 → j = 1 → Family m A.val B.val

def select (a b : Fin 2) (e : a ≤ b) (d : Family m A.val B.val)
    (f : Family m X.val Y.val) (g : Cross A Y a b m) :
    Family m (StrictEdge.endpoint A X a).val (StrictEdge.endpoint B Y b).val :=
  match a,b with
  | 0,0 => d
  | 1,1 => f
  | 0,1 => g rfl rfl
  | 1,0 => False.elim (by revert e; decide)

lemma select_comp {Z : InfinityCategory.{u}} (i j q : Fin 2) (h : i ≤ j) (e : j ≤ q)
    (d : Family m A.val B.val) (d' : Family m B.val C.val) (d'' : Family m A.val C.val)
    (f : Family m X.val Y.val) (f' : Family m Y.val Z.val) (f'' : Family m X.val Z.val)
    (g : Cross A Y i j m) (g' : Cross B Z j q m) (g'' : Cross A Z i q m)
    (dd : ∀ x, run d'' x = run d' (run d x))
    (ff : ∀ x, run f'' x = run f' (run f x))
    (dg : ∀ a b c x, run (g'' a c) x = run (g' b c) (run d x))
    (gf : ∀ a b c x, run (g'' a c) x = run f' (run (g a b) x)) :
    ∀ x, run (select i q (h.trans e) d'' f'' g'') x =
      run (select j q e d' f' g') (run (select i j h d f g) x) := by
  fin_cases i <;> fin_cases j <;> fin_cases q <;> first | contradiction | exact dd | exact ff | exact dg rfl rfl rfl | exact gf rfl rfl rfl


lemma select_nat (i j : Fin 2) (h : i ≤ j) (d : Family m A.val B.val)
    (f : Family m X.val Y.val) (g : Cross A Y i j m)
    (α : k ⟶ m) (v : Cross A Y i j k)
    (e : ∀ a b, v a b = (stdSimplex.map α ▷ _) ≫ g a b) :
    select (A := A) (B := B) (X := X) (Y := Y) i j h ((stdSimplex.map α ▷ _) ≫ d)
      ((stdSimplex.map α ▷ _) ≫ f) v = (stdSimplex.map α ▷ _) ≫ select i j h d f g := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl | exact e rfl rfl

lemma select_inv (i j : Fin 2) (h : i ≤ j) (d : Family m A.val B.val)
    (f : Family m X.val Y.val) (g : Cross A Y i j m)
    (u : CoreFamily d) (v : CoreFamily f) (w : ∀ a b, CoreFamily (g a b)) :
    CoreFamily (select (A := A) (B := B) (X := X) (Y := Y) i j h d f g) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | exact u | exact v | exact w rfl rfl

def tile (R : Rows T D F) (x : J.obj (op l)) (p : l ⟶ ⦋1⦌) (y : T.obj (op l)) : Cell.{u} l where
  ob i := StrictEdge.endpoint (ob D x i) (ob F x i) (p.toOrderHom i)
  act i j m s h := select _ _ (MotMappingEnriched.ordered p h) (row D x h) (row F x h) (R.get x p y h)
  inv i j m s h u := select_inv _ _ _ _ _ _ ((D.app _ x).inv _ _ _ _ h u)
    ((F.app _ x).inv _ _ _ _ h u) (R.core x p y h)
  natural i j m s h k α g := by
    unfold row
    rw [(D.app _ x).natural _ _ _ _ h k α g,(F.app _ x).natural _ _ _ _ h k α g]
    exact select_nat _ _ _ _ _ _ _ _ (fun a b => R.nat x p y h a b α g)
  unit i m s h u := by
    generalize MotMappingEnriched.ordered p h = z
    generalize R.get x p y h = g
    generalize p.toOrderHom i = a at *
    fin_cases a
    · exact (D.app _ x).unit _ _ _ h u
    · exact (F.app _ x).unit _ _ _ h u
  comp i j q m s t r h g w u :=
    select_comp _ _ _ (MotMappingEnriched.ordered p h) (MotMappingEnriched.ordered p g)
      _ _ _ _ _ _ _ _ _ ((D.app _ x).comp _ _ _ _ _ _ _ h g w u)
      ((F.app _ x).comp _ _ _ _ _ _ _ h g w u) (R.before x p y h g w u) (R.after x p y h g w u)

lemma select_heq {A' B' X' Y' : InfinityCategory.{u}} (i j : Fin 2) (h : i ≤ j)
    {d : Family m A.val B.val} {f : Family m X.val Y.val} {g : Cross A Y i j m}
    {d' : Family m A'.val B'.val} {f' : Family m X'.val Y'.val} {g' : Cross A' Y' i j m}
    (u : HEq d d') (v : HEq f f') (w : ∀ a b, HEq (g a b) (g' a b)) :
    HEq (select (A := A) (B := B) (X := X) (Y := Y) i j h d f g)
      (select (A := A') (B := B') (X := X') (Y := Y') i j h d' f' g') := by
  fin_cases i <;> fin_cases j <;> first | contradiction | exact u | exact v | exact w rfl rfl

lemma ob_map (D : J ⟶ Categories.{u}) (f : k ⟶ l) (i : Index k) :
    ob D (J.map f.op x) i = ob D x (f.toOrderHom i) := by
  unfold ob
  rw [NatTrans.naturality_apply]; rfl

lemma row_map (D : J ⟶ Categories.{u}) (f : k ⟶ l) {a b : Index k} {s : Mot.Flag k m}
    (h : Admissible a b s) : HEq (row D (J.map f.op x) h) (row D x (admissible_image f h)) := by
  unfold row
  rw [NatTrans.naturality_apply]; rfl

lemma ext_family (P Q : Cell.{u} l) (e : P.ob = Q.ob)
    (h : ∀ i j m s w, HEq (P.act i j m s w) (Q.act i j m s w)) : P = Q := by
  cases P; cases Q; cases e
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s w
  exact eq_of_heq (h i j m s w)

def build (R : Rows T D F) : Prism T D F where
  val :=
    { app := fun _ => ↾fun z => tile R z.1 (stdSimplex.objEquiv z.2.1) z.2.2
      naturality := by
        intro l k f
        ext z
        apply ext_family
        · funext i
          exact congrArg₂ (fun a b => StrictEdge.endpoint a b
            ((stdSimplex.objEquiv z.2.1).toOrderHom (f.unop.toOrderHom i)))
            (ob_map z.1 D f.unop i) (ob_map z.1 F f.unop i)
        intro i j m s h
        exact select_heq _ _ (MotMappingEnriched.ordered (f.unop ≫ stdSimplex.objEquiv z.2.1) h)
          (row_map z.1 D f.unop h) (row_map z.1 F f.unop h)
          (R.change z.1 (stdSimplex.objEquiv z.2.1) z.2.2 f.unop h) }
  property := ⟨rfl,rfl⟩


lemma take_heq (h : Admissible i j s) (a : p.toOrderHom i = 0) (b : p.toOrderHom j = 1) :
    HEq ((takeRows H).get x p y h a b) ((read H x p y).act i j m s h) :=
  heq_transport _ _ _

lemma select_cross (a b : Fin 2) (h : a ≤ b) (d : Family m A.val B.val)
    (f : Family m X.val Y.val) (g : Cross A Y a b m) (e : a = 0) (w : b = 1) :
    HEq (select (A := A) (B := B) (X := X) (Y := Y) a b h d f g) (g e w) := by
  subst a b; rfl

lemma take_build (R : Rows T D F) (h : Admissible i j s)
    (a : p.toOrderHom i = 0) (b : p.toOrderHom j = 1) :
    (takeRows (build R)).get x p y h a b = R.get x p y h a b :=
  eq_of_heq ((take_heq _ _ _ _ _ _ _).trans (select_cross _ _ (MotMappingEnriched.ordered p h)
    (row D x h) (row F x h) (R.get x p y h) a b))

lemma prism_ext {H K : Prism T D F}
    (w : ∀ {l} (x : J.obj (op l)) p y {i j m s} (h : Admissible (n := l) (m := m) i j s) a b,
      (takeRows H).get x p y h a b = (takeRows K).get x p y h a b) : H = K := by
  apply Subtype.ext
  ext l z
  let p := stdSimplex.objEquiv z.2.1
  change read H z.1 p z.2.2 = read K z.1 p z.2.2
  apply ext_family _ _ (funext (Empty.fixed_ob H K _ _ _))
  intro a b m s h
  have o := MotMappingEnriched.ordered p h
  rcases (show ∀ i j : Fin 2, i ≤ j → i = j ∨ i = 0 ∧ j = 1 by decide) _ _ o with e | ⟨u,v⟩
  · rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (p.toOrderHom a) with u|u
    · exact (lower H _ _ _ h u (e.symm.trans u)).trans (lower K _ _ _ h u (e.symm.trans u)).symm
    · exact (upper H _ _ _ h u (e.symm.trans u)).trans (upper K _ _ _ h u (e.symm.trans u)).symm
  exact (take_heq H _ _ _ h u v).symm.trans
    ((heq_of_eq (w z.1 p z.2.2 h u v)).trans (take_heq K _ _ _ h u v))

end GeoVolumeTwo.MotInertMappingTests.Mixed

namespace GeoVolumeTwo.MotInertMappingTests.Tail
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore.LongHom Inert SSet Mixed
variable {l m k : SimplexCategory} {a : Ar.{u}} {K : InfinityCategory.{u}}
  {i j q : Index l} {s t r : Mot.Flag l m}
  {T : SSet.{u+1}} {F : MonoidalDiagram.{u}}

abbrev chain (l : SimplexCategory) := (nerve Ar.{u}).obj (op l)
abbrev down (a : Ar.{u}) (l : SimplexCategory) := (nerve (Under a)).obj (op l)
abbrev R (T : SSet.{u+1}) (K : InfinityCategory.{u}) (a : Ar.{u}) (F : MonoidalDiagram.{u}) :=
  Rows T (SSet.const (Products.vertex K)) (Initial.base a ≫ F)

lemma fix_ob {J : SSet.{u+1}} (D : J ⟶ Categories.{u}) (x : J.obj (op l))
    (f : l ⟶ l) (e : f.toOrderHom i = i) : ob D (J.map f.op x) i = ob D x i :=
  (ob_map x D f i).trans (congrArg (ob D x) e)

lemma fix_row {J : SSet.{u+1}} (D : J ⟶ Categories.{u}) (x : J.obj (op l))
    (f : l ⟶ l) (h : Admissible i j s) (e : Fixes f s) :
    HEq (row D (J.map f.op x) h) (row D x h) := by
  refine (row_map x D f h).trans ?_
  have aux {a b : Index l} {t : Mot.Flag l m} (g : Admissible a b t)
      (u : a = i) (v : b = j) (w : t = s) : HEq (row D x g) (row D x h) := by subst_vars; rfl
  exact aux _ (e 0 _ (h.2 0).1) (e 0 _ (h.2 0).2.1) (fix_image e)

lemma fix_get {J : SSet.{u+1}} {D E : J ⟶ Categories.{u}} (P : Rows T D E)
    (x : J.obj (op l)) (p : l ⟶ ⦋1⦌) (y : T.obj (op l)) (f : l ⟶ l)
    (h : Admissible i j s) (e : Fixes f s) (u : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    HEq (P.get (J.map f.op x) (f ≫ p) (T.map f.op y) h
      (by exact (congrArg p.toOrderHom (e 0 _ (h.2 0).1)).trans u)
      (by exact (congrArg p.toOrderHom (e 0 _ (h.2 0).2.1)).trans v)) (P.get x p y h u v) := by
  refine (P.change _ _ _ _ _ _ _).trans ?_
  have aux {a b : Index l} {t : Mot.Flag l m} (g : Admissible a b t)
      (u' : a = i) (v' : b = j) (w : t = s) (α β) :
      HEq (P.get x p y g α β) (P.get x p y h u v) := by subst_vars; rfl
  exact aux _ (e 0 _ (h.2 0).1) (e 0 _ (h.2 0).2.1) (fix_image e) _ _

variable (P : R T K a F) (x : chain.{u} l) (p : l ⟶ ⦋1⦌) (y : T.obj (op l))

lemma cut_eq (h : i ≤ j) : (cut i).toOrderHom j = j := max_eq_right h

def get (h : Admissible i j s) (e : p.toOrderHom i = 0) (d : p.toOrderHom j = 1)
    (z : a ⟶ x.obj i) : Family m K.val (ob F x j).val :=
  transport (A := K) (B := ob F ((nerve Ar.{u}).map (cut i).op x) j)
    (X := K) (Y := ob F x j)
    (P.get (raise (l := l) x i z) (cut i ≫ p) (T.map (cut i).op y) h
      ((congrArg p.toOrderHom (cut_eq le_rfl)).trans e)
      ((congrArg p.toOrderHom (cut_eq (((h.2 0).2.2 (h.2 0).1).2))).trans d))
    rfl (fix_ob F x _ (cut_eq (((h.2 0).2.2 (h.2 0).1).2)))

lemma get_eq (h : Admissible i j s) (e : p.toOrderHom i = 0) (d : p.toOrderHom j = 1)
    (z : a ⟶ x.obj i) :
    HEq (get P x p y h e d z)
      (P.get (raise (l := l) x i z) (cut i ≫ p) (T.map (cut i).op y) h
        ((congrArg p.toOrderHom (cut_eq le_rfl)).trans e)
        ((congrArg p.toOrderHom (cut_eq (((h.2 0).2.2 (h.2 0).1).2))).trans d)) :=
  heq_transport _ _ _

lemma get_full (G : down a l) (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (d : p.toOrderHom j = 1) :
    HEq (get P (G ⋙ Under.forget a) p y h e d (G.obj i).hom) (P.get G p y h e d) := by
  refine (get_eq _ _ _ _ _ _ _ _).trans ?_
  erw [recover_tail (l := l) G i]
  exact fix_get P G p y _ h (fixes h) e d


lemma raise_map (f : k ⟶ l) (b : Index k) (z : a ⟶ x.obj (f.toOrderHom b)) :
    (nerve (Under a)).map f.op (raise (l := l) x (f.toOrderHom b) z) =
      raise (l := k) ((nerve Ar.{u}).map f.op x) b z := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro j
    have aux (c d : Index l) (p : f.toOrderHom b ≤ c) (q : f.toOrderHom b ≤ d) (e : c = d) :
        Under.mk (z ≫ x.map (homOfLE p)) = Under.mk (z ≫ x.map (homOfLE q)) := by subst d; rfl
    exact aux _ _ (le_max_left _ (f.toOrderHom j)) (f.toOrderHom.monotone (le_max_left _ j))
      (f.toOrderHom.monotone.map_max).symm
  · intro i j g
    ext
    simp only [Under.comp_right,Under.eqToHom_right]
    try erw [Under.eqToHom_right]
    have aux {u v w r : Index l} (e : u = v) (k : w = r) (a : u ⟶ w) (b : v ⟶ r) :
        x.map a = eqToHom (congrArg x.obj e) ≫ x.map b ≫ eqToHom (congrArg x.obj k.symm) := by
      subst v r
      simp [Subsingleton.elim a b]
    exact aux (f.toOrderHom.monotone.map_max).symm (f.toOrderHom.monotone.map_max).symm
      (homOfLE (max_le_max_left _ (f.toOrderHom.monotone (leOfHom g))))
      (homOfLE (f.toOrderHom.monotone (max_le_max_left b (leOfHom g))))

lemma cut_map (f : k ⟶ l) (b : Index k) : cut b ≫ f = f ≫ cut (f.toOrderHom b) := by
  ext i : 3
  exact f.toOrderHom.monotone.map_max

lemma get_change (f : k ⟶ l) {b c : Index k} {s : Mot.Flag k m}
    (h : Admissible b c s) (e : (f ≫ p).toOrderHom b = 0) (d : (f ≫ p).toOrderHom c = 1)
    (z : a ⟶ x.obj (f.toOrderHom b)) :
    HEq (get P ((nerve Ar.{u}).map f.op x) (f ≫ p) (T.map f.op y) h e d z)
      (get P x p y (admissible_image f h) e d z) := by
  refine (get_eq _ _ _ _ _ _ _ _).trans (HEq.trans ?_ (get_eq _ _ _ _ _ _ _ _).symm)
  have k := P.change (raise (l := l) x (f.toOrderHom b) z) (cut (f.toOrderHom b) ≫ p)
    (T.map (cut (f.toOrderHom b)).op y) f h
    ((congrArg p.toOrderHom (cut_eq le_rfl)).trans e)
    ((congrArg p.toOrderHom (cut_eq (f.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2)))).trans d)
  erw [raise_map x f b z] at k
  have e1 : cut b ≫ f ≫ p = f ≫ cut (f.toOrderHom b) ≫ p := by rw [← Category.assoc,cut_map,Category.assoc]
  have e2 : T.map (cut b).op (T.map f.op y) = T.map f.op (T.map (cut (f.toOrderHom b)).op y) := by
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
      ← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,← op_comp,← op_comp,cut_map]
  exact (show HEq _ _ from by
    have aux (p q : _ ⟶ ⦋1⦌) (u v : T.obj (op _)) (w : p = q) (r : u = v)
        (i j i' j') : HEq (P.get (raise ((nerve Ar.{u}).map f.op x) b z) p u h i j)
          (P.get (raise ((nerve Ar.{u}).map f.op x) b z) q v h i' j') := by subst_vars; rfl
    exact (aux _ _ _ _ e1 e2 _ _ _ _).trans k)


lemma get_core (h : Admissible i j s) e d z : CoreFamily (get P x p y h e d z) :=
  core_of (A := K) (C := K) _ _ rfl (fix_ob F x _ (cut_eq (((h.2 0).2.2 (h.2 0).1).2))).symm
    (get_eq P x p y h e d z) (P.core _ _ _ _ _ _)

lemma get_nat (h : Admissible i j s) e d z (f : k ⟶ m) (g : Admissible i j (s ∘ f.toOrderHom)) :
    get P x p y g e d z = (stdSimplex.map f ▷ _) ≫ get P x p y h e d z :=
  natural_of (A := K) (C := K) _ _ _ _ rfl
    (fix_ob F x _ (cut_eq (((h.2 0).2.2 (h.2 0).1).2))).symm
    (get_eq P x p y h e d z) (get_eq P x p y g e d z) f (P.nat _ _ _ _ _ _ f _)

lemma get_after (h : Admissible i j s) (g : Admissible j q t) (w : Admissible i q r)
    (u : ∀ b, r b = s b ∪ t b) ei ej eq z :
    ∀ v, run (get P x p y w ei eq z) v = run (row F x g) (run (get P x p y h ei ej z) v) := by
  have ef : Fixes (cut i) t := fun b a ha => fixes w b a (by rw [u]; exact Or.inr ha)
  exact comp_of (A := K) (X := K) _ _ _ _ _ _ rfl
    (fix_ob F x _ (cut_eq (((h.2 0).2.2 (h.2 0).1).2))).symm
    (fix_ob F x _ (cut_eq (((w.2 0).2.2 (w.2 0).1).2))).symm
    (get_eq P x p y h ei ej z) (fix_row F x _ g ef).symm (get_eq P x p y w ei eq z)
    (P.after _ _ _ h g w u _ _ _)

lemma later (z : a ⟶ x.obj i) (h : i ≤ j) :
    (nerve (Under a)).map (cut j).op (raise (l := l) x i z) =
      raise (l := l) x j (z ≫ x.map (homOfLE h)) := by
  rw [restrict_raise (l := l) x i z (cut j) (fun b => h.trans (le_max_left j b))]
  have r := restrict_raise (l := l) x j (z ≫ x.map (homOfLE h)) (cut j)
    (fun b => le_max_left j b)
  have u : (nerve (Under a)).map (cut j).op (raise (l := l) x j (z ≫ x.map (homOfLE h))) =
      raise (l := l) x j (z ≫ x.map (homOfLE h)) := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro b
      have aux (c d : Index l) (p : j ≤ c) (q : j ≤ d) (e : c = d) :
          Under.mk ((z ≫ x.map (homOfLE h)) ≫ x.map (homOfLE p)) =
          Under.mk ((z ≫ x.map (homOfLE h)) ≫ x.map (homOfLE q)) := by subst d; rfl
      exact aux _ _ (le_max_left j (max j b)) (le_max_left j b) (max_eq_right (le_max_left j b))
    · intro b c f
      ext
      simp only [Under.comp_right,Under.eqToHom_right]
      try erw [Under.eqToHom_right]
      have aux {u v w r : Index l} (e : u = v) (k : w = r) (a : u ⟶ w) (b : v ⟶ r) :
          x.map a = eqToHom (congrArg x.obj e) ≫ x.map b ≫ eqToHom (congrArg x.obj k.symm) := by
        subst v r; simp [Subsingleton.elim a b]
      exact aux (max_eq_right (le_max_left j b)) (max_eq_right (le_max_left j c))
        (homOfLE (max_le_max_left j (max_le_max_left j (leOfHom f))))
        (homOfLE (max_le_max_left j (leOfHom f)))
  erw [u,Category.assoc,← x.map_comp] at r
  exact r.symm


lemma get_before (h : Admissible i j s) (g : Admissible j q t) (w : Admissible i q r)
    (u : ∀ b, r b = s b ∪ t b) ei ej eq z :
    get P x p y w ei eq z =
      get P x p y g ej eq (z ≫ x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) := by
  have ij := ((h.2 0).2.2 (h.2 0).1).2
  have iq := ((w.2 0).2.2 (w.2 0).1).2
  let G := raise (l := l) x i z
  let pa := cut i ≫ p
  let b := T.map (cut i).op y
  have e : pa.toOrderHom i = 0 := (congrArg p.toOrderHom (cut_eq le_rfl)).trans ei
  have d : pa.toOrderHom j = 0 := (congrArg p.toOrderHom (cut_eq ij)).trans ej
  have f : pa.toOrderHom q = 1 := (congrArg p.toOrderHom (cut_eq iq)).trans eq
  have drop : P.get G pa b w e f = P.get G pa b g d f := by
    ext k v
    let α := stdSimplex.objEquiv v.1
    have h' : Admissible i j (s ∘ α.toOrderHom) := ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩
    have g' : Admissible j q (t ∘ α.toOrderHom) := ⟨g.1.comp α.toOrderHom.monotone,fun _ => g.2 _⟩
    have w' : Admissible i q (r ∘ α.toOrderHom) := ⟨w.1.comp α.toOrderHom.monotone,fun _ => w.2 _⟩
    have c : run (P.get G pa b w' e f) v.2 = run (P.get G pa b g' d f) v.2 :=
      P.before G pa b h' g' w' (fun _ => u _) e d f v.2
    erw [P.nat _ _ _ w _ _ α w',P.nat _ _ _ g _ _ α g'] at c
    change (P.get G pa b w e f).app k (stdSimplex.objEquiv.symm (𝟙 _ ≫ α),v.2) =
      (P.get G pa b g d f).app k (stdSimplex.objEquiv.symm (𝟙 _ ≫ α),v.2) at c
    rw [Category.id_comp,stdSimplex.objEquiv.symm_apply_apply] at c
    exact c
  have co : cut j ≫ cut i = cut j := by
    ext k : 3
    exact max_eq_right (ij.trans (le_max_left _ _))
  have H := fix_get P G pa b (cut j) g (fixes g) d f
  have ep : cut j ≫ pa = cut j ≫ p := by unfold pa; rw [← Category.assoc,co]
  have eb : T.map (cut j).op b = T.map (cut j).op y := by
    unfold b; rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,← op_comp,co]
  have aux (G G' : down a l) (p p' : l ⟶ ⦋1⦌) (v v' : T.obj (op l))
      (l : G = G') (e : p = p') (k : v = v') (u w u' w') :
      HEq (P.get G p v g u w) (P.get G' p' v' g u' w') := by subst_vars; rfl
  apply eq_of_heq
  exact (get_eq P x p y w ei eq z).trans ((heq_of_eq drop).trans (H.symm.trans
    ((aux _ _ _ _ _ _ (later x z ij) ep eb _ _ _ _).trans (get_eq P x p y g ej eq _).symm)))

end GeoVolumeTwo.MotInertMappingTests.Tail

namespace GeoVolumeTwo.MotInertMappingTests.Descent
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Inert SSet Mixed
variable {l m k : SimplexCategory} {a : Ar.{u}} {K : InfinityCategory.{u}}
  {i j q : Index l} {s t r : Mot.Flag l m}
  {T : SSet.{u+1}} {F : MonoidalDiagram.{u}} {I B : Type} {n : ℕ} {b : Fin 2}

structure Basis (n : ℕ) (b : Fin 2) (a : Ar.{u}) (I : Type) where
  gen : I → labels n a b
  bij : ∀ c : Ar.{u}, Function.Bijective (fun z : I × (a ⟶ c) => Inert.act n z.2 b b le_rfl (gen z.1))

def one (n : ℕ) : Basis n 1 (⟨n⟩ : Ar.{u}) Unit where
  gen _ := 𝟙 _
  bij c := by
    let f : ((⟨n⟩ : Ar.{u}) ⟶ c) → Unit × ((⟨n⟩ : Ar.{u}) ⟶ c) := fun z => ((),z)
    apply Function.bijective_iff_has_inverse.mpr
    exact ⟨f,fun ⟨_,z⟩ => Prod.ext rfl (Category.id_comp z),fun z => Category.id_comp z⟩

def many (n : ℕ) : Basis n 0 (⟨1⟩ : Ar.{u}) (Fin n) where
  gen i := (i,𝟙 _)
  bij c := by
    apply Function.bijective_iff_has_inverse.mpr
    exact ⟨id,fun ⟨_,z⟩ => Prod.ext rfl (Category.id_comp z),fun z => Prod.ext rfl (Category.id_comp z.2)⟩

def label (z : (nerve (Discrete (ULift.{u} B))).obj (op l)) := (z.obj 0).as.down
lemma label_map (z : (nerve (Discrete (ULift.{u} B))).obj (op l)) (f : k ⟶ l) :
    label ((nerve (Discrete (ULift.{u} B))).map f.op z) = label z :=
  congrArg ULift.down (Discrete.eq_of_hom (z.map (homOfLE (Fin.zero_le (f.toOrderHom 0))))).symm

lemma all_copies (z : (copies K B).val.obj (op l)) :
    (Element.insert K (label (l := l) z.1)).app _ z.2 = z := by
  apply Prod.ext
  swap; · rfl
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    exact Discrete.ext (Discrete.eq_of_hom (z.1.map (homOfLE (Fin.zero_le i))))
  · intros; apply Subsingleton.elim

def gather {Y : InfinityCategory.{u}} (G : B → Family m K.val Y.val) :
    Family m (copies K B).val Y.val where
  app l := ↾fun z => (G (label (l := l.unop) z.2.1)).app l (z.1,z.2.2)
  naturality := by
    intro l k f
    ext z
    change (G (label ((nerve (Discrete (ULift.{u} B))).map f z.2.1))).app k _ = _
    erw [label_map (l := l.unop) z.2.1 f.unop]
    exact NatTrans.naturality_apply (G (label (l := l.unop) z.2.1)) f ((z.1,z.2.2) : (stdSimplex.obj m ⊗ K.val).obj l)

variable (S : Basis n b a I) (P : I → Tail.R T K a F)
  (x : Tail.chain.{u} l) (p : l ⟶ ⦋1⦌) (y : T.obj (op l))

def index (c : Ar.{u}) : I × (a ⟶ c) ≃ labels n c b :=
  Equiv.ofBijective _ (S.bij c)

def piece (h : Admissible i j s) (e : p.toOrderHom i = 0) (d : p.toOrderHom j = 1)
    (z : labels n (x.obj i) b) : Family m K.val (ob F x j).val :=
  let u := (index S (x.obj i)).symm z
  Tail.get (P u.1) x p y h e d u.2

lemma piece_at (h : Admissible i j s) e d (c : I) (z : a ⟶ x.obj i) :
    piece S P x p y h e d (Inert.act n z b b le_rfl (S.gen c)) = Tail.get (P c) x p y h e d z := by
  change piece _ _ _ _ _ _ _ _ (index S _ (c,z)) = _
  unfold piece
  rw [Equiv.symm_apply_apply]


lemma gather_heq {Y Z : InfinityCategory.{u}} {A : Type} (e : Y = Z)
    (G : A → Family m K.val Y.val) (H : A → Family m K.val Z.val)
    (h : ∀ i, HEq (G i) (H i)) :
    HEq (gather (K := K) (Y := Y) G) (gather (K := K) (Y := Z) H) := by
  subst Z
  rw [show G = H from funext (fun i => eq_of_heq (h i))]

lemma before (h : Admissible i j s) (g : Admissible j q t) (w : Admissible i q r)
    (u : ∀ b, r b = s b ∪ t b) ei ej eq (z : labels n (x.obj i) b) :
    piece S P x p y w ei eq z = piece S P x p y g ej eq
      (Inert.act n (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) b b le_rfl z) := by
  obtain ⟨⟨c,v⟩,rfl⟩ := (index S _).surjective z
  change piece _ _ _ _ _ _ _ _ (Inert.act n v b b le_rfl (S.gen c)) =
    piece _ _ _ _ _ _ _ _ (Inert.act n _ b b le_rfl (Inert.act n v b b le_rfl (S.gen c)))
  rw [piece_at,Tail.get_before _ _ _ _ h g w u,← piece_at, Inert.act_comp n _ _ b b b le_rfl le_rfl]
  rfl

def assemble : Rows T (Inert.side K n b) F where
  get x p y _ _ _ _ h e d := gather (K := K) (Y := ob F x _) (piece S P x p y h e d)
  core x p y i j m s h e d := by
    intro f v
    exact Tail.get_core (P ((index S _).symm (label v.1)).1) x p y h e d
      ((index S _).symm (label v.1)).2 f v.2
  nat x p y i j m s h e d k f g := by
    ext l v
    let a := (index S (x.obj i)).symm (label (l := l.unop) v.2.1)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Tail.get_nat (P a.1) x p y h e d a.2 f g) l)
      ((v.1,v.2.2) : (stdSimplex.obj k ⊗ K.val).obj l)
  before x p y i j q m s t r h g w u ei ej eq v :=
    congrArg (fun f : Family m K.val (ob F x q).val => run f v.2)
      (before S P x p y h g w u ei ej eq (label v.1))
  after x p y i j q m s t r h g w u ei ej eq v :=
    let z := (index S (x.obj i)).symm (label v.1)
    Tail.get_after (P z.1) x p y h g w u ei ej eq z.2 v.2
  change x p y k f i j m s h e d := by
    apply gather_heq (ob_map x F f j)
    intro z
    let v := (index S (x.obj (f.toOrderHom i))).symm z
    exact Tail.get_change (P v.1) x p y f h e d v.2


variable {J : SSet.{u+1}} {D : J ⟶ Categories.{u}} (u : J ⟶ nerve Ar.{u})
  (Q : Rows T (side K n b) F)

structure Inclusion (D : J ⟶ Categories.{u}) (K : InfinityCategory.{u}) (n : ℕ) (b : Fin 2)
    (u : J ⟶ nerve Ar.{u}) where
  atOb : ∀ {l : SimplexCategory} (x : J.obj (op l)) (i : Index l),
    (ob D x i).val ⟶ (ob (side K n b) (u.app _ x) i).val
  comm : ∀ {l} (x : J.obj (op l)) {i j m s} (h : Admissible (n := l) (m := m) i j s) z,
    (atOb x j).app _ (run (row D x h) z) = run (row (u ≫ side K n b) x h) ((atOb x i).app _ z)
  reind : ∀ {l} (x : J.obj (op l)) {k} (f : k ⟶ l) (i : Index k),
    HEq (atOb (J.map f.op x) i) (atOb x (f.toOrderHom i))

lemma core_pre {A B C : SSet.{u}} (w : A ⟶ B) (g : Family m B C)
    (e : CoreFamily g) : CoreFamily ((stdSimplex.obj m ◁ w) ≫ g) := by
  intro f x
  change Pointwise.Good (C := C) (g.app _ (stdSimplex.objEquiv.symm f,w.app _
    (A.map (SimplexCategory.σ 0).op x)))
  rw [NatTrans.naturality_apply]
  exact e f _

lemma heq_pre {A B C A' B' C' : SSet.{u}} {w : A ⟶ B} {w' : A' ⟶ B'}
    {g : Family m B C} {g' : Family m B' C'} (ha : A = A') (hb : B = B') (hc : C = C')
    (e : HEq w w') (d : HEq g g') :
    HEq ((stdSimplex.obj m ◁ w) ≫ g) ((stdSimplex.obj m ◁ w') ≫ g') := by
  subst A' B' C'
  rw [eq_of_heq e,eq_of_heq d]

def pull (w : Inclusion D K n b u) : Rows T D (u ≫ F) where
  get x p y i j m s h e d := (stdSimplex.obj m ◁ w.atOb x i) ≫ Q.get (u.app _ x) p y h e d
  core x p y i j m s h e d := core_pre _ _ (Q.core _ _ _ h e d)
  nat x p y i j m s h e d k f g := by
    rw [Q.nat _ _ _ h e d f g]
    rfl
  before x p y i j q m s t r h g d v ei ej eq z := by
    change run (Q.get _ _ _ d ei eq) ((w.atOb x i).app _ z) =
      run (Q.get _ _ _ g ej eq) ((w.atOb x j).app _ (run (row D x h) z))
    rw [w.comm]
    exact Q.before _ _ _ h g d v ei ej eq _
  after x p y i j q m s t r h g d v ei ej eq z := Q.after (u.app _ x) p y h g d v ei ej eq _
  change x p y k f i j m s h e d := by
    apply heq_pre (congrArg Subtype.val (ob_map x D f i))
      (congrArg Subtype.val (ob_map x (u ≫ side K n b) f i))
      (congrArg Subtype.val (ob_map x (u ≫ F) f j)) (w.reind x f i)
    have aux (v w : Tail.chain.{u} k) (r : v = w) :
        HEq (Q.get v (f ≫ p) (T.map f.op y) h e d) (Q.get w (f ≫ p) (T.map f.op y) h e d) := by subst w; rfl
    exact (aux _ _ (u.naturality_apply f.op x)).trans (Q.change _ _ _ f h e d)

def basic (K : InfinityCategory.{u}) (z : labels n a b) :
    Inclusion (SSet.const (Products.vertex K)) K n b (Initial.base a) where
  atOb G i := Element.insert K (Inert.act n (G.obj i).hom b b le_rfl z)
  comm G i j m s h v := by
    let f := G.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))
    have e := Element.insert_relabel K (Inert.act n (G.obj i).hom b b le_rfl z)
      (Inert.act n f.right b b le_rfl)
    have r : Element.insert K (Inert.act n (G.obj j).hom b b le_rfl z) =
        Element.insert K (Inert.act n (G.obj i).hom b b le_rfl z) ≫ relabel K (Inert.act n f.right b b le_rfl) := by
      rw [e,← Under.w f,Inert.act_comp n _ _ b b b le_rfl le_rfl]; rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app r (op m)) v
  reind _ _ _ _ := HEq.rfl


def project (z : labels n a b) : Tail.R T K a F := pull (Initial.base a) Q (basic K z)

def w (K : InfinityCategory.{u}) (z : labels n a b) (c : Under a) (i : Fin 2) :
    (Element.obj K n b c.right i).val ⟶ (copies K (labels n c.right b)).val :=
  match i with
  | 0 => Element.insert K (Inert.act n c.hom b b le_rfl z)
  | 1 => 𝟙 _

lemma w_step (K : InfinityCategory.{u}) (z : labels n a b) {c d : Under a}
    (f : c ⟶ d) (i j : Fin 2) (h : i ≤ j) :
    Element.step K z f i j h ≫ w K z d j =
      w K z c i ≫ relabel K (Inert.act n f.right b b le_rfl) := by
  fin_cases i <;> fin_cases j <;> try first | contradiction | rfl
  all_goals
    change Element.insert K (Inert.act n d.hom b b le_rfl z) =
      Element.insert K (Inert.act n c.hom b b le_rfl z) ≫ relabel K (Inert.act n f.right b b le_rfl)
    rw [Element.insert_relabel,← Under.w f,Inert.act_comp n _ _ b b b le_rfl le_rfl]
    rfl

abbrev base (a : Ar.{u}) := CartesianMonoidalCategory.fst (nerve (Under a)) Δ[1] ≫ Initial.base a
def bridge (K : InfinityCategory.{u}) (z : labels n a b) :
    Inclusion (Element.cone K z) K n b (base a) where
  atOb G i := w K z (G.1.obj i) ((stdSimplex.objEquiv G.2).toOrderHom i)
  comm G i j m s h v := by
    have l := ((h.2 0).2.2 (h.2 0).1).2
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (w_step K z (G.1.map (homOfLE l)) _ _ ((stdSimplex.objEquiv G.2).toOrderHom.monotone l))
      (op m)) v
  reind _ _ _ _ := HEq.rfl


lemma proj_asm (c : I) (G : Tail.down a l) (h : Admissible i j s) e d :
    (project (assemble S P) (S.gen c)).get G p y h e d = (P c).get G p y h e d := by
  change piece S P (G ⋙ Under.forget a) p y h e d
    (Inert.act n (G.obj i).hom b b le_rfl (S.gen c)) = _
  erw [piece_at]
  exact eq_of_heq (Tail.get_full (P c) p y G h e d)

lemma insert_shift (c : I) (z : a ⟶ x.obj i) :
    HEq (Element.insert K (Inert.act n ((Tail.raise (l := l) x i z).obj i).hom b b le_rfl (S.gen c)))
      (Element.insert K (Inert.act n z b b le_rfl (S.gen c))) := by
  have aux (j : Index l) (h : i ≤ j) (e : j = i) :
      HEq (Element.insert K (Inert.act n (z ≫ x.map (homOfLE h)) b b le_rfl (S.gen c)))
        (Element.insert K (Inert.act n z b b le_rfl (S.gen c))) := by
    subst j
    erw [show homOfLE h = 𝟙 i from rfl,x.map_id,Category.comp_id]
  exact aux _ (le_max_left i i) (max_self _)

lemma piece_proj (h : Admissible i j s) e d (z : labels n (x.obj i) b) :
    piece S (fun c => project Q (S.gen c)) x p y h e d z =
      (stdSimplex.obj m ◁ Element.insert K z) ≫ Q.get x p y h e d := by
  obtain ⟨⟨c,v⟩,rfl⟩ := (index S _).surjective z
  change piece _ _ _ _ _ _ _ _ (Inert.act n v b b le_rfl (S.gen c)) = _
  rw [piece_at]
  apply eq_of_heq
  refine (Tail.get_eq _ _ _ _ _ _ _ _).trans ?_
  exact heq_pre rfl (congrArg Subtype.val (Tail.fix_ob (side K n b) x (Tail.cut i)
    (Tail.cut_eq le_rfl))) (congrArg Subtype.val (Tail.fix_ob F x (Tail.cut i)
    (Tail.cut_eq (((h.2 0).2.2 (h.2 0).1).2)))) (insert_shift (K := K) S x c v)
    (Tail.fix_get Q x p y _ h (Tail.fixes h) e d)

lemma asm_proj (h : Admissible i j s) e d :
    (assemble S (fun c => project Q (S.gen c))).get x p y h e d = Q.get x p y h e d := by
  ext k v
  let z := label (l := k.unop) v.2.1
  change (piece _ _ _ _ _ _ _ _ z).app k (v.1,v.2.2) = _
  erw [piece_proj]
  exact congrArg (fun w => (Q.get x p y h e d).app k (v.1,w))
    (all_copies (l := k.unop) (K := K) (B := labels n (x.obj i) b) v.2)

end GeoVolumeTwo.MotInertMappingTests.Descent

namespace GeoVolumeTwo.MotInertMappingTests.Descent
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Inert SSet Mixed MappingCore
open MonoidalClosed CartesianMonoidalCategory
open GeoVolumeTwo.MotInertMappingTests.Empty (read)
variable {l m k : SimplexCategory} {a : Ar.{u}} {K : InfinityCategory.{u}}
  {i j q : Index l} {s t r : Mot.Flag l m}
  {T : SSet.{u+1}} {F : MonoidalDiagram.{u}} {I : Type} {n : ℕ} {b : Fin 2}
  (z : labels n a b) (H : Prism T (side K n b) F)

abbrev over (z : labels n a b) (H : Prism T (side K n b) F) :=
  pull (base a) (takeRows H) (bridge K z)

def diagPrism (z : labels n a b) (H : Prism T (side K n b) F) :
    Prism T (SSet.const (Products.vertex K)) (Initial.base a ≫ F) where
  val :=
    { app := fun _ => ↾fun v => (build (over z H)).val.app _ ((v.1,v.2.1),v.2)
      naturality := by
        intro l k f
        ext v
        exact NatTrans.naturality_apply (build (over z H)).val f
          (((v.1,v.2.1),v.2) : ((nerve (Under a) ⊗ Δ[1]) ⊗ (Δ[1] ⊗ T)).obj l) }
  property := ⟨rfl,rfl⟩

def topPrism (z : labels n a b) (H : Prism T (side K n b) F) :
    Prism T (Initial.base a ≫ side K n b) (Initial.base a ≫ F) where
  val :=
    { app := fun l => ↾fun v => (build (over z H)).val.app _ ((v.1,stdSimplex.const 1 1 l),v.2)
      naturality := by
        intro l k f
        ext v
        exact NatTrans.naturality_apply (build (over z H)).val f
          (((v.1,stdSimplex.const 1 1 l),v.2) : ((nerve (Under a) ⊗ Δ[1]) ⊗ (Δ[1] ⊗ T)).obj l) }
  property := ⟨rfl,rfl⟩

def prePrism (a : Ar.{u}) (H : Prism T (side K n b) F) :
    Prism T (Initial.base a ≫ side K n b) (Initial.base a ≫ F) where
  val := (Initial.base a ▷ _) ≫ H.val
  property := by
    constructor
    · rw [← Category.assoc,whisker_exchange,Category.assoc,H.property.1]; rfl
    · rw [← Category.assoc,whisker_exchange,Category.assoc,H.property.2]; rfl

lemma top_eq : topPrism z H = prePrism a H := by
  apply prism_ext
  intro l G p y i j m s h e d
  let v : (nerve (Under a) ⊗ Δ[1]).obj (op l) := (G,stdSimplex.const 1 1 _)
  apply eq_of_heq
  refine (take_heq _ _ _ _ _ _ _).trans (HEq.trans ?_ (take_heq _ _ _ _ _ _ _).symm)
  have r := take_heq (build (over z H)) v p y h e d
  rw [take_build] at r
  exact r.symm.trans (take_heq H ((Initial.base a).app _ G) p y h e d)

lemma w_zero (G : Tail.down a l) (p : l ⟶ ⦋1⦌) (e : p.toOrderHom i = 0) :
    HEq (w K z (G.obj i) (p.toOrderHom i)) ((basic K z).atOb G i) := by
  rw [e]; rfl

lemma diag_eq : diagPrism z H = build (project (takeRows H) z) := by
  apply prism_ext
  intro l G p y i j m s h e d
  rw [take_build]
  let v : (nerve (Under a) ⊗ Δ[1]).obj (op l) := (G,stdSimplex.objEquiv.symm p)
  apply eq_of_heq
  refine (take_heq _ _ _ _ _ _ _).trans ?_
  have r := take_heq (build (over z H)) v p y h e d
  rw [take_build] at r
  refine r.symm.trans ?_
  have e' : (Element.obj K n b (G.obj i).right (p.toOrderHom i)).val = K.val := by
    rw [e]; rfl
  exact heq_pre e' rfl rfl (w_zero (K := K) z G p e)
    (HEq.rfl (a := (takeRows H).get ((Initial.base a).app _ G) p y h e d))


def route (a : Ar.{u}) (T : SSet.{u+1}) :
    nerve (Under a) ⊗ (Δ[2] ⊗ T) ⟶ (nerve (Under a) ⊗ Δ[1]) ⊗ (Δ[1] ⊗ T) where
  app _ := ↾fun v => ((v.1,(stdSimplex.σ 1).app _ v.2.1),((stdSimplex.σ 0).app _ v.2.1,v.2.2))
  naturality _ _ _ := rfl

def tri : T ⟶ Mapping Δ[2] (Element.diagrams a) :=
  curry (curry (route a T ≫ (build (over z H)).val))

lemma face (i : Fin 3) : uncurry (uncurry (tri z H ≫ edgeRestriction _ i)) =
    (nerve (Under a) ◁ (stdSimplex.δ i ▷ T)) ≫ route a T ≫ (build (over z H)).val := by
  rw [edgeRestriction,uncurry_pre_app,uncurry_natural_left,tri,uncurry_curry,uncurry_curry]
  rfl

lemma face02 : uncurry (uncurry (tri z H ≫ edgeRestriction _ 1)) =
    (build (project (takeRows H) z)).val := by
  rw [← diag_eq,face]
  have h (j : Fin 2) : stdSimplex.δ 1 ≫ stdSimplex.σ.{u+1} j = 𝟙 Δ[1] := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    fin_cases j <;> decide
  ext l v
  have k (j : Fin 2) : (stdSimplex.σ.{u+1} j).app _ ((stdSimplex.δ 1).app _ v.2.1) = v.2.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (h j) l) v.2.1
  change (build (over z H)).val.app _ ((v.1,(stdSimplex.σ 1).app _ ((stdSimplex.δ 1).app _ v.2.1)),
    ( (stdSimplex.σ 0).app _ ((stdSimplex.δ 1).app _ v.2.1),v.2.2)) = _
  rw [k,k]; rfl

lemma face12 : uncurry (uncurry (tri z H ≫ edgeRestriction _ 0)) = (prePrism a H).val := by
  rw [← top_eq z H,face]
  ext l v
  have e (x : (Δ[1] : SSet.{u+1}).obj l) :
      (stdSimplex.σ 1).app _ ((stdSimplex.δ 0).app _ x) = stdSimplex.const 1 1 _ ∧
      (stdSimplex.σ 0).app _ ((stdSimplex.δ 0).app _ x) = x := by
    constructor
    · apply stdSimplex.ext
      intro j
      change (SimplexCategory.σ 1).toOrderHom ((SimplexCategory.δ 0).toOrderHom
        ((stdSimplex.objEquiv x).toOrderHom j)) = 1
      generalize (stdSimplex.objEquiv x).toOrderHom j = w
      fin_cases w <;> rfl
    · apply stdSimplex.ext
      intro j
      change (SimplexCategory.σ 0).toOrderHom ((SimplexCategory.δ 0).toOrderHom
        ((stdSimplex.objEquiv x).toOrderHom j)) = (stdSimplex.objEquiv x).toOrderHom j
      generalize (stdSimplex.objEquiv x).toOrderHom j = w
      fin_cases w <;> rfl
  change (build (over z H)).val.app _ ((v.1,(stdSimplex.σ 1).app _ ((stdSimplex.δ 0).app _ v.2.1)),
    ((stdSimplex.σ 0).app _ ((stdSimplex.δ 0).app _ v.2.1),v.2.2)) = _
  rw [(e _).1,(e _).2]; rfl


lemma face01 : tri z H ≫ edgeRestriction _ 2 =
    Pasting.constEdge T (Element.arrow K z) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [face,Pasting.constEdge,Element.arrow,Equiv.symm_apply_apply,constName,name,
    uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  ext l v
  have e (x : (Δ[1] : SSet.{u+1}).obj l) :
      (stdSimplex.σ 1).app _ ((stdSimplex.δ 2).app _ x) = x ∧
      (stdSimplex.σ 0).app _ ((stdSimplex.δ 2).app _ x) = stdSimplex.const 1 0 _ := by
    constructor
    · apply stdSimplex.ext
      intro j
      change (SimplexCategory.σ 1).toOrderHom ((SimplexCategory.δ 2).toOrderHom
        ((stdSimplex.objEquiv x).toOrderHom j)) = (stdSimplex.objEquiv x).toOrderHom j
      generalize (stdSimplex.objEquiv x).toOrderHom j = w
      fin_cases w <;> rfl
    · apply stdSimplex.ext
      intro j
      change (SimplexCategory.σ 0).toOrderHom ((SimplexCategory.δ 2).toOrderHom
        ((stdSimplex.objEquiv x).toOrderHom j)) = 0
      generalize (stdSimplex.objEquiv x).toOrderHom j = w
      fin_cases w <;> rfl
  change (build (over z H)).val.app _ ((v.1,(stdSimplex.σ 1).app _ ((stdSimplex.δ 2).app _ v.2.1)),
    ((stdSimplex.σ 0).app _ ((stdSimplex.δ 2).app _ v.2.1),v.2.2)) = _
  rw [(e _).1,(e _).2]; rfl

open MappingUniversal Pasting
abbrev source (K : InfinityCategory.{u}) (n : ℕ) (b : Fin 2) (F : MonoidalDiagram.{u}) :=
  mappingSpace (Named (side K n b)) (Named F)
abbrev target (K : InfinityCategory.{u}) (a : Ar.{u}) (F : MonoidalDiagram.{u}) :=
  mappingSpace (Named (SSet.const (Products.vertex K))) (Named (Initial.base a ≫ F))

def component (z : labels n a b) (f : T ⟶ source K n b F) : T ⟶ target K a F :=
  (prismEquiv _ _ _).symm (build (project (takeRows (prismEquiv _ _ _ f)) z))

lemma triangle (f : T ⟶ source K n b F) :
    Comp (constEdge T (Element.arrow K z))
      ((f ≫ forgetEndpoints _ _) ≫ act (Element.pull a))
      (component z f ≫ forgetEndpoints _ _) := by
  let h := prismEquiv _ _ _ f
  refine ⟨tri z h,face01 _ _,?_,?_⟩
  · apply uncurry_injective; apply uncurry_injective
    rw [face12,MappingUniversal.act,uncurry_natural_right,Element.pull,uncurry_pre_app]
    rfl
  · apply uncurry_injective; apply uncurry_injective
    rw [face02]
    exact congrArg Subtype.val ((prismEquiv _ _ _).apply_symm_apply _).symm

end GeoVolumeTwo.MotInertMappingTests.Descent


namespace GeoVolumeTwo.MotInertMappingTests.Descent
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Inert SSet Mixed MappingCore
open MonoidalClosed CartesianMonoidalCategory
open GeoVolumeTwo.MotInertMappingTests.Empty (read)
variable {l m k : SimplexCategory} {a : Ar.{u}} {K : InfinityCategory.{u}}
  {i j q : Index l} {s t r : Mot.Flag l m}
  {T U : SSet.{u+1}} {F : MonoidalDiagram.{u}} {I : Type} {n : ℕ} {b : Fin 2}
  (S : Basis n b a I) (z : labels n a b)

lemma rows_ext {J : SSet.{u+1}} {D E : J ⟶ Categories.{u}} {P Q : Rows T D E}
    (h : ∀ {l} (x : J.obj (op l)) p y {i j m s} (w : Admissible (n := l) (m := m) i j s) e d,
      P.get x p y w e d = Q.get x p y w e d) : P = Q := by
  cases P; cases Q
  congr 1
  funext l x p y i j m s w e d
  exact h x p y w e d

lemma rows_equiv {J : SSet.{u+1}} {D E : J ⟶ Categories.{u}} (P : Rows T D E) :
    takeRows (build P) = P := by
  apply rows_ext
  intros
  apply take_build

def glue (g : I → (T ⟶ target K a F)) : T ⟶ source K n b F :=
  (prismEquiv _ _ _).symm (build (assemble S fun i => takeRows (prismEquiv _ _ _ (g i))))

lemma component_glue (g : I → (T ⟶ target K a F)) (c : I) :
    component (S.gen c) (glue S g) = g c := by
  apply (prismEquiv _ _ _).injective
  rw [component,Equiv.apply_symm_apply,glue,Equiv.apply_symm_apply]
  apply prism_ext
  intro l G p y i j m s h e d
  rw [take_build]
  let R := assemble S fun i => takeRows (prismEquiv _ _ _ (g i))
  let v := (basic K (S.gen c)).atOb G i
  change (stdSimplex.obj m ◁ v) ≫ (takeRows (build R)).get ((Initial.base a).app _ G) p y h e d = _
  rw [take_build]
  exact proj_asm S _ p y c G h e d

lemma glue_component (f : T ⟶ source K n b F) :
    glue S (fun c => component (S.gen c) f) = f := by
  apply (prismEquiv _ _ _).injective
  rw [glue,Equiv.apply_symm_apply]
  apply prism_ext
  intro l x p y i j m s h e d
  rw [take_build]
  let Q := takeRows (prismEquiv _ _ _ f)
  have r (c : I) : takeRows (prismEquiv _ _ _ (component (S.gen c) f)) = project Q (S.gen c) := by
    rw [component,Equiv.apply_symm_apply]
    exact rows_equiv _
  simp only [r]
  exact asm_proj S x p y _ h e d

lemma get_pre {J : SSet.{u+1}} {D E : J ⟶ Categories.{u}}
    (r : U ⟶ T) (f : T ⟶ mappingSpace (Named D) (Named E)) (x : J.obj (op l))
    (p : l ⟶ ⦋1⦌) (y : U.obj (op l)) (h : Admissible i j s) e d :
    (takeRows (prismEquiv _ _ _ (r ≫ f))).get x p y h e d =
    (takeRows (prismEquiv _ _ _ f)).get x p (r.app _ y) h e d := by
  have w : (prismEquiv _ _ _ (r ≫ f)).val = (J ◁ (Δ[1] ◁ r)) ≫ (prismEquiv _ _ _ f).val := by
    change uncurry (uncurry (r ≫ (f ≫ second _ _))) = _ ≫ uncurry (uncurry (f ≫ second _ _))
    rw [uncurry_natural_left,uncurry_natural_left]
  have k : read (prismEquiv _ _ _ (r ≫ f)) x p y =
      read (prismEquiv _ _ _ f) x p (r.app _ y) := by
    unfold Empty.read
    rw [w]
    rfl
  apply eq_of_heq
  refine (take_heq _ _ _ _ _ _ _).trans (HEq.trans ?_ (take_heq _ _ _ _ _ _ _).symm)
  rw [k]

lemma component_pre (r : U ⟶ T) (f : T ⟶ source K n b F) :
    component z (r ≫ f) = r ≫ component z f := by
  apply (prismEquiv _ _ _).injective
  apply prism_ext
  intro l G p y i j m s h e d
  rw [get_pre r (component z f),component,component,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    take_build,take_build]
  change (stdSimplex.obj m ◁ (basic K z).atOb G i) ≫
    (takeRows (prismEquiv _ _ _ (r ≫ f))).get ((Initial.base a).app _ G) p y h e d = _
  rw [get_pre]; rfl

lemma component_ext (f g : T ⟶ source K n b F)
    (h : ∀ i, component (S.gen i) f = component (S.gen i) g) : f = g := by
  exact (glue_component S f).symm.trans ((congrArg (glue S) (funext h)).trans (glue_component S g))


open Pointwise Pasting GeoVolumeTwo.MotMappingCopowers
variable [Categories.{u}.Quasicategory] [Ambient.{u}.Quasicategory]

lemma single_weak (K : InfinityCategory.{u}) (F : MonoidalDiagram.{u}) (n : ℕ) :
    WeakEquivalence (component ((one.{u} n).gen ()) (𝟙 (source K n 1 F))) := by
  let a : Ar.{u} := ⟨n⟩
  have : (Element.diagrams a).Quasicategory := exponentials.2 _ _
  have : (source K n 1 F).KanComplex := mappingKan _ _
  have : (target K a F).KanComplex := mappingKan _ _
  let g := glue (one.{u} n) (K := K) (F := F) fun _ => 𝟙 (target K a F)
  have r : g ≫ component ((one.{u} n).gen ()) (𝟙 (source K n 1 F)) = 𝟙 _ := by
    rw [← component_pre,Category.comp_id]
    exact component_glue _ _ _
  have l : component ((one.{u} n).gen ()) (𝟙 (source K n 1 F)) ≫ g = 𝟙 _ := by
    apply component_ext (one n)
    rintro ⟨⟩
    rw [component_pre,show component ((one.{u} n).gen ()) g = 𝟙 _ from component_glue _ _ _,
      Category.comp_id]
  apply isoOfInverse _ g
  · rw [l]; exact .refl _
  · rw [r]; exact .refl _

lemma sum_weak (K : InfinityCategory.{u}) (F : MonoidalDiagram.{u}) (n : ℕ) :
    WeakEquivalence (Finite.pack fun i => component ((many.{u} n).gen i) (𝟙 (source K n 0 F))) := by
  let a : Ar.{u} := ⟨1⟩
  let A := source K n 0 F
  let B := target K a F
  have : (Element.diagrams a).Quasicategory := exponentials.2 _ _
  have : A.KanComplex := mappingKan _ _
  have : B.KanComplex := mappingKan _ _
  have : (power B n).KanComplex := Finite.kan
  let g := glue (many.{u} n) (K := K) (F := F) fun i => StrictEdge.coordinate B i
  let f := Finite.pack fun i => component ((many.{u} n).gen i) (𝟙 A)
  have e (i : Fin n) : component ((many.{u} n).gen i) g = StrictEdge.coordinate B i :=
    component_glue (many n) _ i
  have r : g ≫ f = 𝟙 _ := by
    apply Finite.ext_coord
    intro i
    rw [Category.assoc,show f ≫ StrictEdge.coordinate B i = component ((many.{u} n).gen i) (𝟙 A) from rfl,← component_pre,Category.comp_id,e,Category.id_comp]
  have l : f ≫ g = 𝟙 _ := by
    apply component_ext (many n)
    intro i
    rw [component_pre,e]
    rfl
  change WeakEquivalence f
  apply isoOfInverse _ g
  · rw [l]; exact .refl _
  · rw [r]; exact .refl _


open GeoVolumeTwo.MotYonedaFree.Transport
open Pointwise.Comparison MappingUniversal

lemma single_at (K : InfinityCategory.{u}) (F : MonoidalDiagram.{u}) (n : ℕ)
    (s t : Vertex (Element.diagrams (⟨n⟩ : Ar.{u})))
    (hs : s = Named (SSet.const (Products.vertex K))) (ht : t = Named (Initial.base _ ≫ F))
    (p : source K n 1 F ⟶ mappingSpace s t)
    (h : Comp (constEdge _ (Element.arrow K ((one.{u} n).gen ())))
      (forgetEndpoints _ _ ≫ MappingUniversal.act (Element.pull (⟨n⟩ : Ar.{u})))
      (p ≫ forgetEndpoints _ _)) :
    WeakEquivalence p := by
  subst s t
  let a : Ar.{u} := ⟨n⟩
  have : (Element.diagrams a).Quasicategory := exponentials.2 _ _
  have : (source K n 1 F).KanComplex := mappingKan _ _
  obtain ⟨l,hl,kl,wl⟩ := triangle ((one.{u} n).gen ()) (𝟙 (source K n 1 F))
  obtain ⟨r,hr,kr,wr⟩ := h
  rw [Category.id_comp] at kl
  exact comparisonWeak (single_weak K F n) l r wl wr (hl.trans hr.symm) (kl.trans kr.symm)

lemma sum_at (K : InfinityCategory.{u}) (F : MonoidalDiagram.{u}) (n : ℕ)
    (s t : Vertex (Element.diagrams (⟨1⟩ : Ar.{u})))
    (hs : s = Named (SSet.const (Products.vertex K))) (ht : t = Named (Initial.base _ ≫ F))
    (p : Fin n → (source K n 0 F ⟶ mappingSpace s t))
    (h : ∀ i, Comp (constEdge _ (Element.arrow K ((many.{u} n).gen i)))
      (forgetEndpoints _ _ ≫ MappingUniversal.act (Element.pull (⟨1⟩ : Ar.{u})))
      (p i ≫ forgetEndpoints _ _)) :
    WeakEquivalence (Finite.pack p) := by
  subst s t
  let a : Ar.{u} := ⟨1⟩
  have : (Element.diagrams a).Quasicategory := exponentials.2 _ _
  have : (source K n 0 F).KanComplex := mappingKan _ _
  have : (target K a F).KanComplex := mappingKan _ _
  have : (power (target K a F) n).KanComplex := Finite.kan
  have w (i : Fin n) := triangle ((many.{u} n).gen i) (𝟙 (source K n 0 F))
  have e := Finite.pack_rel (fun i => component ((many.{u} n).gen i) (𝟙 (source K n 0 F))) p
    (fun i => Pasting.compare (by simpa only [Category.id_comp] using w i) (h i))
  exact (MotKan.weakIso _).mpr ((moveIso e).mp ((MotKan.weakIso _).mp (sum_weak K F n)))

end GeoVolumeTwo.MotInertMappingTests.Descent

namespace GeoVolumeTwo.MotInertMappingTests
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore
open GeoVolumeTwo.MotYonedaFree.Transport Inert

theorem comparisons_conditional
    (pres : SmallCategories.Expected.presentable.{u})
    (lev : SmallCategories.Expected.levels.{u}) :
    Mot.InertMappingTests.Expected.comparisons.{u} := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have : Ambient.{u}.Quasicategory := ambientQuasi pres
  apply comparisons_of_yoneda pres lev
  · intro d m _ n x
    obtain ⟨F,rfl⟩ : ∃ F, x = Named F := ⟨_,(namedUnname x).symm⟩
    refine Descent.single_at (d.ob 0) F n _ _ ?_ ?_ _ ?_
    · rw [diagonalNamed,Products.v_eq]
    · rw [unnameNamed]
    · exact (Element.restriction (n := n) (a := ⟨n⟩) (b := 1)
        (𝟙 (⟨n⟩ : Ar.{u})) d (Named F)).choose_spec
  · intro d m _ n x
    obtain ⟨F,rfl⟩ : ∃ F, x = Named F := ⟨_,(namedUnname x).symm⟩
    refine Descent.sum_at (d.ob 0) F (n+1) _ _ ?_ ?_ (Element.parts d (n+1) (Named F)) ?_
    · rw [diagonalNamed,Products.v_eq]
    · rw [unnameNamed]
    · intro i
      exact (Element.restriction (n := n+1) (a := ⟨1⟩) (b := 0)
        (i,𝟙 (⟨1⟩ : Ar.{u})) d (Named F)).choose_spec

end GeoVolumeTwo.MotInertMappingTests

universe v8_closure_c0555b7f65e9bda5_u0
theorem _root_.«GeoVolumeTwo».«MotInertMappingTests».«comparisons» : _root_.«GeoVolumeTwo».«Mot».«InertMappingTests».«Expected».«comparisons».{v8_closure_c0555b7f65e9bda5_u0} :=
  @_root_.«GeoVolumeTwo».«MotInertMappingTests».«comparisons_conditional».{v8_closure_c0555b7f65e9bda5_u0} (@_root_.«GeoVolumeTwo».«MotCategories».«presentable».{v8_closure_c0555b7f65e9bda5_u0}) (@_root_.«GeoVolumeTwo».«MotCategories».«levels».{v8_closure_c0555b7f65e9bda5_u0})
