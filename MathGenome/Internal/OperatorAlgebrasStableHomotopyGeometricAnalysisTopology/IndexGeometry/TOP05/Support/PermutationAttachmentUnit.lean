import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanUnit
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationAttachmentUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationFreeUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationUnionUnit
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
namespace IndexGeometry.TOP05.PermutationUnit.Attachments
open PermutationSpec PermutationUnitSpec Unions
open scoped Simplicial
universe u

namespace Probe
variable (X : SimSpec.{u}) (q : Deg)

def level (n : ℕ) : Based.{u} where
  obj := {
    obj := fun p => (p ⟶ q) → (X.level n).obj.obj q
    map := fun f => TypeCat.ofHom fun x g => x (f ≫ g)
    map_id := by intros; ext x g; simp
    map_comp := by intros; ext x g; simp }
  pt _ _ := (X.level n).pt q
  nat _ := rfl

def obj : SimSpec.{u} where
  level := level X q
  act := fun i x f => X.act (pull f i) (x f)
  nat := by
    intro p r m n f i x
    funext g
    change X.act (pull (f ≫ g) i) _ = X.act (pull g (pull f i)) _
    have e : pull (f ≫ g) i = pull g (pull f i) := by
      apply Subtype.ext
      ext t
      change i.val (t.map (f ≫ g).unop) = i.val ((t.map g.unop).map f.unop)
      rw [← Convexity.StdSimplex.map_comp]
      rfl
    rw [e]; rfl
  zero := by intro p m n x; funext f; exact X.zero (x f)
  base := by intro p m n i; funext f; exact X.base (pull f i)
  ident := by intro p n x; funext f; exact X.ident (x f)
  comp := by
    intro p a b c i j k h x
    funext f
    exact X.comp (pull f i) (pull f j) (pull f k) (fun t => h _) (x f)

def diag : X ⟶ obj X q := (show Hom _ _ from {
  app := fun n => {
    app := fun p => TypeCat.ofHom fun x f => (X.level n).obj.map f x
    naturality := by
      intro p r f
      ext x; funext g
      exact (ConcreteCategory.congr_hom ((X.level n).obj.map_comp f g) x).symm }
  pt := by intro n p; funext f; exact (X.level n).nat f
  nat := by intro p m n i x; funext f; exact X.nat f i x })

theorem lift (n : ℕ) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (a : A ⟶ (level X q n).obj) :
    ∃ b : B ⟶ (level X q n).obj, i ≫ b = a := by
  classical
  let d := fun x : A.obj q => a.app q x (𝟙 q)
  let e := Function.extend (i.app q) d (fun _ => (X.level n).pt q)
  refine ⟨{app := fun p => TypeCat.ofHom fun x f => e (B.map f x)
           naturality := ?_}, ?_⟩
  · intro p r f
    ext x; funext g
    exact congrArg e (ConcreteCategory.congr_hom (B.map_comp f g) x).symm
  · ext p x; funext f
    change e (B.map f (i.app p x)) = a.app p x f
    refine (congrArg e (ConcreteCategory.congr_hom (i.naturality f) x).symm).trans ?_
    have hinj := (CategoryTheory.mono_iff_injective (i.app q)).mp inferInstance
    change e (i.app q (A.map f x)) = _
    refine (hinj.extend_apply d (fun _ => (X.level n).pt q) (A.map f x)).trans ?_
    have h := congrFun (ConcreteCategory.congr_hom (a.naturality f) x) (𝟙 q)
    exact h.trans (congrArg (a.app p x) (Category.comp_id f))

end Probe


abbrev Cof := PermutationSpec.trivial.{u}.llp

theorem mono_of_cof {X Y : SimSpec.{u}} {i : X ⟶ Y} (hi : Cof i) (n : ℕ) :
    Mono ((evaluate n).map i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro q
  let p := forgetPoint (Probe.obj X q)
  have hp : PermutationSpec.trivial p := by
    intro m k
    constructor
    intro a b _
    obtain ⟨l,h⟩ := Probe.lift X q m ∂Δ[k].ι a
    refine ⟨⟨⟨l,h,?_⟩⟩⟩
    ext r x
    exact Subsingleton.elim (α := PUnit) _ _
  have := hi _ hp
  have sq : CommSq (Probe.diag X q) i p (forgetPoint Y) :=
    ⟨terminalOne.hom_ext _ _⟩
  rw [CategoryTheory.mono_iff_injective]
  let r := fun x : (Y.level n).obj.obj q => ((evaluate n).map sq.lift).app q x (𝟙 q)
  have h : Function.LeftInverse r (((evaluate n).map i).app q) := by
    intro x
    have e := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f => (evaluate n).map f) sq.fac_left) q) x) (𝟙 q)
    exact e.trans (by change (X.level n).obj.map (𝟙 q) x = x; simp)
  exact h.injective

section Connected
open Pointwise
variable {J : Type u} [SmallCategory J] [IsConnected J] (G : J ⥤ SimSpec.{u})

lemma samePoint (n : ℕ) (q : Deg) (i j : J) : baseAt G n q i = baseAt G n q j := by
  apply constant_of_preserves_morphisms (baseAt G n q) _ i j
  intro a b f
  unfold baseAt incl
  rw [← colimit.w (levels G n) f]
  exact congrArg ((incl G n b).app q) ((show Hom _ _ from G.map f).pt n q)

def connectedLevel (n : ℕ) : Based.{u} where
  obj := L G n
  pt q := baseAt G n q (Classical.arbitrary J)
  nat := by
    intro p q f
    let j := Classical.arbitrary J
    exact (incl_map G f n j _).trans (congrArg ((incl G n j).app q) (((G.obj j).level n).nat f))

def joined : SimSpec.{u} where
  level := connectedLevel G
  act := action G
  nat := by
    intro p q m n f i x
    obtain ⟨j,y,rfl⟩ := reps G m p x
    exact (congrArg ((L G n).map f) (act_incl G i j y)).trans
      ((incl_map G f n j _).trans ((congrArg ((incl G n j).app q) ((G.obj j).nat f i y)).trans
        ((act_incl G (pull f i) j _).symm.trans (congrArg (action G (pull f i))
          (incl_map G f m j y).symm))))
  zero := by
    intro q m n x
    obtain ⟨j,y,rfl⟩ := reps G m q x
    exact (act_incl G _ j y).trans ((congrArg ((incl G n j).app q)
      ((G.obj j).zero (n := n) y)).trans (samePoint G n q j _))
  base := by
    intro q m n i
    let j := Classical.arbitrary J
    exact (act_incl G i j _).trans (congrArg ((incl G n j).app q) ((G.obj j).base i))
  ident := by
    intro q n x
    obtain ⟨j,y,rfl⟩ := reps G n q x
    exact (act_incl G _ j y).trans (congrArg ((incl G n j).app q) ((G.obj j).ident y))
  comp := by
    intro q a b c i j k h x
    obtain ⟨l,y,rfl⟩ := reps G a q x
    erw [act_incl G k l y,act_incl G i l y,act_incl G j l _,(G.obj l).comp i j k h]

def cone : Cocone G where
  pt := joined G
  ι := {
    app := fun j => (show Hom (G.obj j) (joined G) from
      ⟨fun n => incl G n j,fun n q => samePoint G n q j _, fun a x => (act_incl G a j x).symm⟩)
    naturality := by
      intro i j f
      apply Hom.ext
      funext n
      exact colimit.w (levels G n) f }

def universal : IsColimit (cone G) := by
  let d (s : Cocone G) (n : ℕ) := colimit.desc (levels G n) ((evaluate n).mapCocone s)
  have eq (s : Cocone G) (n : ℕ) (j : J) : incl G n j ≫ d s n = (evaluate n).map (s.ι.app j) :=
    colimit.ι_desc ((evaluate n).mapCocone s) j
  have fac (s : Cocone G) (n : ℕ) (j : J) (q : Deg) (x : simplex (G.obj j) n q) :
      (d s n).app q ((incl G n j).app q x) = atSimplex (s.ι.app j) n q x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (eq s n j) q) x
  refine { desc := fun s => (show Hom (joined G) s.pt from ⟨d s,?_,?_⟩)
           fac := fun s j => Hom.ext (funext fun n => eq s n j)
           uniq := ?_ }
  · intro n q
    let j := Classical.arbitrary J
    exact (fac s n j q _).trans ((show Hom _ _ from s.ι.app j).pt n q)
  · intro q m n a x
    obtain ⟨j,y,rfl⟩ := reps G m q x
    change (d s n).app q (action G a ((incl G m j).app q y)) = _
    erw [act_incl G a j y,fac s n j q _,fac s m j q y]
    exact (show Hom _ _ from s.ι.app j).nat a y
  · intro s f hf
    apply Hom.ext
    funext n
    apply (colimit.isColimit (levels G n)).hom_ext
    intro j
    exact (congrArg (fun g => (evaluate n).map g) (hf j)).trans (eq s n j).symm

theorem preserve (n : ℕ) : PreservesColimit G (evaluate n) :=
  preservesColimit_of_preserves_colimit_cocone (universal G) (colimit.isColimit (levels G n))

end Connected

instance evalSpan (n : ℕ) : PreservesColimitsOfShape WalkingSpan (evaluate.{u} n) := by
  let e : WalkingSpan ≌ AsSmall.{u} WalkingSpan := AsSmall.equiv
  have : IsConnected (AsSmall.{u} WalkingSpan) := isConnected_of_equivalent e
  have : PreservesColimitsOfShape (AsSmall.{u} WalkingSpan) (evaluate.{u} n) :=
    ⟨fun {G} => preserve G n⟩
  exact preservesColimitsOfShape_of_equiv e.symm _

open KTheoryFoundations.TopologyModelSpec (realization)
open KTheoryFoundations.Topology (whiteheadCompatibility)
open PermutationRestriction (stableSquare stableOmega)

abbrev Inj : MorphismProperty SimSpec.{u} := fun _ _ i => ∀ n, Mono ((evaluate n).map i)

theorem glueLevel {A B C D A' B' C' D' : SimSpec.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {i' : B' ⟶ D'} {j' : C' ⟶ D'}
    (Q : IsPushout f g i j) (R : IsPushout f' g' i' j')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {d : D ⟶ D'}
    (ef : f ≫ b = a ≫ f') (eg : g ≫ c = a ≫ g')
    (ei : i ≫ d = b ≫ i') (ej : j ≫ d = c ≫ j')
    (mf : Inj f) (mf' : Inj f') (ha : levelWeak a) (hb : levelWeak b)
    (hc : levelWeak c) : levelWeak d := by
  intro n
  let E := evaluate.{u} n
  have := mf n
  have := mf' n
  apply (whiteheadCompatibility (realization.map (E.map d)).hom).mp
  exact KTheoryFoundations.Topology.realizationWeakEquivalenceOfPushout
    (Q.map E) (R.map E) (E.map a) (E.map b) (E.map c) (E.map d)
    (by rw [← E.map_comp, ef, E.map_comp]) (by rw [← E.map_comp, eg, E.map_comp])
    (by rw [← E.map_comp, ei, E.map_comp]) (by rw [← E.map_comp, ej, E.map_comp])
    ((whiteheadCompatibility _).mpr (ha n)) ((whiteheadCompatibility _).mpr (hb n))
    ((whiteheadCompatibility _).mpr (hc n))

theorem cofTarget {X Y : SimSpec.{u}} {i : X ⟶ Y} (hx : cofibrant X) (hi : Cof i) :
    cofibrant Y := by
  intro A B p hp b
  obtain ⟨a,ha⟩ := hx p hp (i ≫ b)
  have := hi p hp
  have sq : CommSq a i p b := ⟨ha⟩
  exact ⟨sq.lift,sq.fac_right⟩


/-- A span together with a chosen pushout. -/
structure Square where
  A : SimSpec.{u}
  B : SimSpec.{u}
  C : SimSpec.{u}
  D : SimSpec.{u}
  f : A ⟶ B
  g : A ⟶ C
  i : B ⟶ D
  j : C ⟶ D
  po : IsPushout f g i j

structure Cube (X Y : Square.{u}) where
  a : X.A ⟶ Y.A
  b : X.B ⟶ Y.B
  c : X.C ⟶ Y.C
  d : X.D ⟶ Y.D
  ef : X.f ≫ b = a ≫ Y.f
  eg : X.g ≫ c = a ≫ Y.g
  ei : X.i ≫ d = b ≫ Y.i
  ej : X.j ≫ d = c ≫ Y.j

variable {X Y Z : Square.{u}}

def cube (a : X.A ⟶ Y.A) (b : X.B ⟶ Y.B) (c : X.C ⟶ Y.C)
    (ef : X.f ≫ b = a ≫ Y.f) (eg : X.g ≫ c = a ≫ Y.g) : Cube X Y where
  a := a
  b := b
  c := c
  ef := ef
  eg := eg
  d := X.po.desc (b ≫ Y.i) (c ≫ Y.j) (by
    rw [← Category.assoc,ef,Category.assoc,Y.po.w,← Category.assoc a,
      ← eg,Category.assoc])
  ei := X.po.inl_desc .. 
  ej := X.po.inr_desc ..

def Cube.good (p : Cube X Y) (W : MorphismProperty SimSpec.{u}) : Prop :=
  W p.a ∧ W p.b ∧ W p.c

def Square.proj (X : Square.{u}) : Prop := cofibrant X.A ∧ Cof X.f ∧ Cof X.g

lemma Square.proj.all (h : X.proj) :
    cofibrant X.A ∧ cofibrant X.B ∧ cofibrant X.C ∧ cofibrant X.D :=
  ⟨h.1,cofTarget h.1 h.2.1,cofTarget h.1 h.2.2,
   cofTarget (cofTarget h.1 h.2.1) (IsStableUnderCobaseChange.of_isPushout X.po h.2.2)⟩

lemma Cube.level (p : Cube X Y) (mx : Inj X.f) (my : Inj Y.f) (h : p.good levelWeak) :
    levelWeak p.d :=
  glueLevel X.po Y.po p.ef p.eg p.ei p.ej mx my h.1 h.2.1 h.2.2

lemma cube_eq {T : Square.{u}} (p : Cube X Y) (q : Cube Y T) (r : Cube X Z) (s : Cube Z T)
    (eb : p.b ≫ q.b = r.b ≫ s.b) (ec : p.c ≫ q.c = r.c ≫ s.c) :
    p.d ≫ q.d = r.d ≫ s.d := by
  apply X.po.hom_ext
  · rw [← Category.assoc,p.ei,Category.assoc,q.ei,← Category.assoc p.b,eb,Category.assoc,
      ← s.ei,← Category.assoc,← r.ei,Category.assoc]
  · rw [← Category.assoc,p.ej,Category.assoc,q.ej,← Category.assoc p.c,ec,Category.assoc,
      ← s.ej,← Category.assoc,← r.ej,Category.assoc]

variable [HasColimitsOfSize.{u,u} SimSpec.{u}]

def build {A B C : SimSpec.{u}} (f : A ⟶ B) (g : A ⟶ C) : Square.{u} :=
  ⟨A,B,C,pushout f g,f,g,_,_,.of_hasPushout f g⟩

lemma cover (W : MorphismProperty SimSpec.{u}) [W.llp.HasFactorization W]
    (e : W = PermutationSpec.trivial) (X : Square.{u}) :
    ∃ Y : Square.{u}, Y.proj ∧ ∃ p : Cube Y X, p.good PermutationSpec.trivial := by
  subst W
  let a := factorizationData Cof PermutationSpec.trivial (initial.to X.A)
  let b := factorizationData Cof PermutationSpec.trivial (a.p ≫ X.f)
  let c := factorizationData Cof PermutationSpec.trivial (a.p ≫ X.g)
  refine ⟨build b.i c.i,⟨cofibrantOfInitial initialIsInitial a.hi,b.hi,c.hi⟩,
    cube (X := build b.i c.i) (Y := X) a.p b.p c.p b.fac c.fac, a.hp,b.hp,c.hp⟩

lemma liftCover (p : Cube X Y) (q : Cube Z Y) (hx : X.proj)
    (hq : q.good PermutationSpec.trivial) :
    ∃ r : Cube X Z, r.a ≫ q.a = p.a ∧ r.b ≫ q.b = p.b ∧ r.c ≫ q.c = p.c := by
  obtain ⟨a,ha⟩ := hx.1 _ hq.1 p.a
  have := hx.2.1 _ hq.2.1
  have := hx.2.2 _ hq.2.2
  have b : CommSq (a ≫ Z.f) X.f q.b p.b :=
    ⟨by rw [Category.assoc,q.ef,← Category.assoc,ha,p.ef]⟩
  have c : CommSq (a ≫ Z.g) X.g q.c p.c :=
    ⟨by rw [Category.assoc,q.eg,← Category.assoc,ha,p.eg]⟩
  exact ⟨cube (X := X) (Y := Z) a b.lift c.lift b.fac_left c.fac_left,
    ha,b.fac_right,c.fac_right⟩


def Cube.comp (p : Cube X Y) (q : Cube Y Z) : Cube X Z where
  a := p.a ≫ q.a
  b := p.b ≫ q.b
  c := p.c ≫ q.c
  d := p.d ≫ q.d
  ef := by rw [← Category.assoc,p.ef,Category.assoc,q.ef,Category.assoc]
  eg := by rw [← Category.assoc,p.eg,Category.assoc,q.eg,Category.assoc]
  ei := by rw [← Category.assoc,p.ei,Category.assoc,q.ei,Category.assoc]
  ej := by rw [← Category.assoc,p.ej,Category.assoc,q.ej,Category.assoc]

section Omega
variable (W : MorphismProperty SimSpec.{u})

structure Extension {A B A' B' : SimSpec.{u}} (f : A ⟶ B) (a : A ⟶ A')
    (b : B ⟶ B') (f' : A' ⟶ B') : Prop where
  eq : f ≫ b = a ≫ f'
  left : W.llp b
  extend : ∀ {T U : SimSpec.{u}} (p : T ⟶ U), W p →
    ∀ (l : B ⟶ T) (r : A' ⟶ T) (z : B' ⟶ U), f ≫ l = a ≫ r →
      l ≫ p = b ≫ z → r ≫ p = f' ≫ z →
      ∃ k : B' ⟶ T, b ≫ k = l ∧ f' ≫ k = r ∧ k ≫ p = z

structure Replace (p : Cube X Y) : Prop where
  a : W.llp p.a
  f : Extension W X.f p.a p.b Y.f
  g : Extension W X.g p.a p.c Y.g
  d : W.llp p.d
  fibA : W (forgetPoint Y.A)
  fibB : W (forgetPoint Y.B)
  fibC : W (forgetPoint Y.C)
  mono : Cof Y.f

lemma colimLeft (p : Cube X Y) (ha : W.llp p.a)
    (hf : Extension W X.f p.a p.b Y.f) (hg : Extension W X.g p.a p.c Y.g) :
    W.llp p.d := by
  intro T U t ht
  constructor
  intro l z sq
  have := ha t ht
  have sa : CommSq (X.f ≫ X.i ≫ l) p.a t (Y.f ≫ Y.i ≫ z) := by
    constructor
    simp only [Category.assoc,sq.w,← reassoc_of% p.ei,← reassoc_of% p.ef]
  obtain ⟨b,hb,eb,zb⟩ := hf.extend t ht (X.i ≫ l) sa.lift (Y.i ≫ z)
    sa.fac_left.symm (by rw [Category.assoc,sq.w,← Category.assoc,p.ei,Category.assoc]) sa.fac_right
  obtain ⟨c,hc,ec,zc⟩ := hg.extend t ht (X.j ≫ l) sa.lift (Y.j ≫ z)
    (by rw [sa.fac_left,← Category.assoc,← X.po.w,Category.assoc])
    (by rw [Category.assoc,sq.w,← Category.assoc,p.ej,Category.assoc])
    (by rw [sa.fac_right,← Category.assoc,Y.po.w,Category.assoc])
  refine ⟨⟨⟨Y.po.desc b c (eb.trans ec.symm),?_,?_⟩⟩⟩
  · apply X.po.hom_ext
    · rw [← Category.assoc,p.ei,Category.assoc,Y.po.inl_desc,hb]
    · rw [← Category.assoc,p.ej,Category.assoc,Y.po.inr_desc,hc]
  · apply Y.po.hom_ext
    · rw [← Category.assoc,Y.po.inl_desc,zb]
    · rw [← Category.assoc,Y.po.inr_desc,zc]

variable [W.llp.HasFactorization W]

lemma extendArm (sub : W.llp ≤ Cof) {A A' B : SimSpec.{u}}
    {a : A ⟶ A'} (ha : W.llp a) {f : A ⟶ B} (hf : Cof f) :
    ∃ (B' : SimSpec.{u}) (b : B ⟶ B') (f' : A' ⟶ B'),
      Extension W f a b f' ∧ W (forgetPoint B') ∧ Cof f' := by
  let t := factorizationData W.llp W (forgetPoint (pushout f a))
  have e : W (forgetPoint t.Z) := by rw [terminalOne.hom_ext (forgetPoint _) t.p]; exact t.hp
  refine ⟨t.Z,pushout.inl f a ≫ t.i,pushout.inr f a ≫ t.i,
    ⟨by rw [← Category.assoc,pushout.condition,Category.assoc],
      W.llp.comp_mem _ _ (MorphismProperty.pushout_inl f a ha) t.hi,?_⟩,e,
      Cof.comp_mem _ _ (MorphismProperty.pushout_inr f a hf) (sub _ t.hi)⟩
  intro T U p hp l r z eq hl hr
  have := t.hi p hp
  have sq : CommSq (pushout.desc l r eq) t.i p z := by
    constructor
    apply pushout.hom_ext
    · rw [← Category.assoc,pushout.inl_desc,hl,Category.assoc]
    · rw [← Category.assoc,pushout.inr_desc,hr,Category.assoc]
  exact ⟨sq.lift,by rw [Category.assoc,sq.fac_left,pushout.inl_desc],
    by rw [Category.assoc,sq.fac_left,pushout.inr_desc],sq.fac_right⟩

lemma replace (sub : W.llp ≤ Cof) (hx : X.proj) :
    ∃ (Y : Square.{u}) (p : Cube X Y), Replace W p := by
  let a := factorizationData W.llp W (forgetPoint X.A)
  obtain ⟨B,b,f,hf,hb,mf⟩ := extendArm W sub a.hi hx.2.1
  obtain ⟨C,c,g,hg,hc,_⟩ := extendArm W sub a.hi hx.2.2
  let p := cube (X := X) (Y := build f g) a.i b c hf.eq hg.eq
  exact ⟨_,p,a.hi,hf,hg,colimLeft W p a.hi hf hg,
    by change W (forgetPoint a.Z); rw [terminalOne.hom_ext (forgetPoint _) a.p]; exact a.hp,
    hb,hc,mf⟩

lemma compare {T : Square.{u}} (p : Cube X Y) (r : Cube X Z) (s : Cube Y T)
    (hr : Replace W r) (hs : Replace W s) :
    ∃ q : Cube Z T, p.a ≫ s.a = r.a ≫ q.a ∧ p.b ≫ s.b = r.b ≫ q.b ∧
      p.c ≫ s.c = r.c ≫ q.c := by
  have := hr.a _ hs.fibA
  have sa : CommSq (p.a ≫ s.a) r.a (forgetPoint T.A) (forgetPoint Z.A) :=
    ⟨terminalOne.hom_ext _ _⟩
  obtain ⟨b,hb,eb,_⟩ := hr.f.extend _ hs.fibB (p.b ≫ s.b) (sa.lift ≫ T.f) (forgetPoint Z.B)
    (by rw [← Category.assoc,p.ef,Category.assoc,s.ef,← Category.assoc r.a,sa.fac_left,
          Category.assoc]) (terminalOne.hom_ext _ _) (terminalOne.hom_ext _ _)
  obtain ⟨c,hc,ec,_⟩ := hr.g.extend _ hs.fibC (p.c ≫ s.c) (sa.lift ≫ T.g) (forgetPoint Z.C)
    (by rw [← Category.assoc,p.eg,Category.assoc,s.eg,← Category.assoc r.a,sa.fac_left,
          Category.assoc]) (terminalOne.hom_ext _ _) (terminalOne.hom_ext _ _)
  exact ⟨cube (X := Z) (Y := T) sa.lift b c eb ec,sa.fac_left.symm,hb.symm,hc.symm⟩

theorem glueProj (sub : W.llp ≤ Cof)
    (fib : ∀ A, W (forgetPoint A) → omega A)
    (acyc : ∀ {A B : SimSpec.{u}} (i : A ⟶ B), cofibrant A → W.llp i → stable i)
    (p : Cube X Y) (hx : X.proj) (hy : Y.proj) (hp : p.good stable) : stable p.d := by
  obtain ⟨Z,r,hr⟩ := replace W sub hx
  obtain ⟨T,s,hs⟩ := replace W sub hy
  obtain ⟨q,ea,eb,ec⟩ := compare W p r s hr hs
  obtain ⟨xa,xb,xc,xd⟩ := hx.all
  obtain ⟨ya,yb,yc,yd⟩ := hy.all
  apply (stableSquare (cube_eq p s r q eb ec) (acyc _ xd hr.d) (acyc _ yd hs.d)).mpr
  apply stableOfLevel
  apply q.level (mono_of_cof hr.mono) (mono_of_cof hs.mono)
  exact ⟨(stableOmega _ (fib _ hr.fibA) (fib _ hs.fibA)).mp
    ((stableSquare ea (acyc _ xa hr.a) (acyc _ ya hs.a)).mp hp.1),
    (stableOmega _ (fib _ hr.fibB) (fib _ hs.fibB)).mp
    ((stableSquare eb (acyc _ xb hr.f.left) (acyc _ yb hs.f.left)).mp hp.2.1),
    (stableOmega _ (fib _ hr.fibC) (fib _ hs.fibC)).mp
    ((stableSquare ec (acyc _ xc hr.g.left) (acyc _ yc hs.g.left)).mp hp.2.2)⟩

end Omega

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

variable (F : ℕ → SSet.{u} ⥤ SimSpec.{u}) (a : ∀ m, F m ⊣ evaluate m)
  [HasSmallObjectArgument.{u} (boundaries F)]
  (hr : (boundaries F).rlp = PermutationSpec.trivial)

include a hr in
theorem glueStable (p : Cube X Y) (mx : Inj X.f) (my : Inj Y.f) (hp : p.good stable) :
    stable p.d := by
  obtain ⟨Z,hz,r,tr⟩ := cover _ hr X
  obtain ⟨T,ht,s,ts⟩ := cover _ hr Y
  obtain ⟨q,ea,eb,ec⟩ := liftCover (r.comp p) s hz ts
  have hq : q.good stable :=
    ⟨(stableSquare (f := q.a) (g := p.a) ea (stableOfLevel (trivialLevel tr.1))
       (stableOfLevel (trivialLevel ts.1))).mpr hp.1,
     (stableSquare (f := q.b) (g := p.b) eb (stableOfLevel (trivialLevel tr.2.1))
       (stableOfLevel (trivialLevel ts.2.1))).mpr hp.2.1,
     (stableSquare (f := q.c) (g := p.c) ec (stableOfLevel (trivialLevel tr.2.2))
       (stableOfLevel (trivialLevel ts.2.2))).mpr hp.2.2⟩
  apply (stableSquare (cube_eq q s r p eb ec)
    (stableOfLevel (r.level (mono_of_cof hz.2.1) mx
      ⟨trivialLevel tr.1,trivialLevel tr.2.1,trivialLevel tr.2.2⟩))
    (stableOfLevel (s.level (mono_of_cof ht.2.1) my
      ⟨trivialLevel ts.1,trivialLevel ts.2.1,trivialLevel ts.2.2⟩))).mp
  obtain ⟨I,A,B,t,ha,eq,sub⟩ := finiteTests F a (freeFinite a)
  have : HasSmallObjectArgument.{u} (ofHoms t) := by
    refine ⟨⟨Cardinal.aleph0.{u}, inferInstance, inferInstance, {
      isSmall := isSmall_ofHoms _
      preservesColimit := ?_ }⟩⟩
    rintro _ _ _ _ _ ⟨i⟩ f hf
    have := ha i
    infer_instance
  have le : (ofHoms t).rlp.llp ≤ Cof := by
    intro A B i hi C D f hf
    exact hi f (fun _ _ j hj => sub j hj f hf)
  exact glueProj (ofHoms t).rlp le (by rw [eq]; exact testOmega)
    (testAcyclic F hr _ sub eq) q hz ht hq

namespace Wedge
variable {J : Type u} (V : J → SimSpec.{u})

abbrev sum (S : Set J) := ∐ fun i : S => V i.val
abbrev inc (S : Set J) (i : J) (hi : i ∈ S) : V i ⟶ sum V S :=
  Sigma.ι (fun j : S => V j.val) ⟨i,hi⟩
def step {S T : Set J} (h : S ⊆ T) : sum V S ⟶ sum V T :=
  Sigma.desc (fun i : S => inc V T i.val (h i.property))

@[reassoc (attr := simp)]
lemma inc_step {S T : Set J} (h : S ⊆ T) (i : J) (hi : i ∈ S) :
    inc V S i hi ≫ step V h = inc V T i (h hi) := Sigma.ι_comp_desc _ _

lemma step_trans {S T R : Set J} (h : S ⊆ T) (k : T ⊆ R) :
    step V h ≫ step V k = step V (h.trans k) := by
  apply Sigma.hom_ext
  rintro ⟨i,hi⟩
  change inc V S i hi ≫ _ = inc V S i hi ≫ _
  rw [inc_step_assoc,inc_step,inc_step]

lemma cofs (hv : ∀ j, cofibrant (V j)) (S : Set J) : cofibrant (sum V S) := by
  intro A B p hp f
  choose l hl using fun i : S => hv i.val p hp (inc V S i.val i.property ≫ f)
  refine ⟨Sigma.desc l,?_⟩
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc_assoc,hl]

lemma cofStep (hv : ∀ j, cofibrant (V j)) {S T : Set J} (h : S ⊆ T) : Cof (step V h) := by
  classical
  intro A B p hp
  constructor
  intro a b sq
  choose l hl using fun i : T => hv i.val p hp (inc V T i.val i.property ≫ b)
  let d := fun i : T => if e : i.val ∈ S then inc V S i.val e ≫ a else l i
  refine ⟨⟨⟨Sigma.desc d,?_,?_⟩⟩⟩
  · apply Sigma.hom_ext
    rintro ⟨i,hi⟩
    change inc V S i hi ≫ _ = inc V S i hi ≫ _
    rw [inc_step_assoc]
    unfold inc
    rw [Sigma.ι_comp_desc]
    exact dite_eq_left hi
  · apply Sigma.hom_ext
    rintro ⟨i,hi⟩
    rw [Sigma.ι_comp_desc_assoc]
    dsimp only [d]
    split
    · rename_i e
      rw [Category.assoc,sq.w,inc_step_assoc]
    · exact hl _

variable [LinearOrder J]
open Set

def tower (S : Set J) : S ⥤ SimSpec.{u} where
  obj i := sum V (Iic i.val)
  map f := step V (Iic_subset_Iic.mpr (show _ ≤ _ from leOfHom f))
  map_id := by
    intro i
    apply Sigma.hom_ext
    rintro ⟨j,hj⟩
    change inc V _ j hj ≫ _ = inc V _ j hj ≫ _
    rw [inc_step,Category.comp_id]
  map_comp := by intros; exact (step_trans V _ _).symm

variable (S : Set J) (hs : IsLowerSet S)
def unionCone (hs : IsLowerSet S) : Cocone (tower V S) where
  pt := sum V S
  ι := {
    app := fun i => step V (show Iic i.val ⊆ S from fun _ h => hs h i.property)
    naturality := by
      intro i j f
      erw [Functor.const_obj_map,Category.comp_id]
      exact step_trans V (Iic_subset_Iic.mpr (show i.val ≤ j.val from leOfHom f)) (show Iic j.val ⊆ S from fun _ h => hs h j.property) }

def unionColim (hs : IsLowerSet S) : IsColimit (unionCone V S hs) where
  desc s := Sigma.desc fun i : S => inc V (Iic i.val) i.val le_rfl ≫ s.ι.app i
  fac s i := by
    apply Sigma.hom_ext
    rintro ⟨j,hj⟩
    let k : S := ⟨j,hs hj i.property⟩
    let f : k ⟶ i := homOfLE hj
    change inc V _ j hj ≫ step V (show Iic i.val ⊆ S from fun _ h => hs h i.property) ≫ _ = inc V _ j hj ≫ _
    rw [inc_step_assoc]
    unfold inc
    rw [Sigma.ι_comp_desc]
    have w := s.w f
    change step V (Iic_subset_Iic.mpr (show j ≤ i.val from hj)) ≫ s.ι.app i = s.ι.app k at w
    exact (congrArg (inc V (Iic j) j le_rfl ≫ ·) w.symm).trans (inc_step_assoc V _ _ _ _)
  uniq s m hm := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc,← hm i]
    exact (inc_step_assoc V (show Iic i.val ⊆ S from fun _ h => hs h i.property)
      i.val le_rfl m).symm


lemma addOne (i : J) :
    IsPushout (initial.to (V i)) (initial.to (sum V (Iio i)))
      (inc V (Iic i) i le_rfl) (step V (Iio_subset_Iic_self (a := i))) := by
  classical
  let d := fun s : PushoutCocone (initial.to (V i)) (initial.to (sum V (Iio i))) =>
    fun j : Iic i => if e : j.val = i then eqToHom (congrArg V e) ≫ s.inl
      else inc V (Iio i) j.val (lt_of_le_of_ne j.property e) ≫ s.inr
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (initialIsInitial.hom_ext _ _)
    (fun s => Sigma.desc (d s)) ?_ ?_ ?_)
  · intro s
    change Sigma.ι (fun j : Iic i => V j.val) ⟨i,le_rfl⟩ ≫ Sigma.desc (d s) = s.inl
    rw [Sigma.ι_comp_desc]
    simp [d]
  · intro s
    apply Sigma.hom_ext
    rintro ⟨j,hj⟩
    change inc V (Iio i) j hj ≫ step V (Iio_subset_Iic_self (a := i)) ≫ _ = inc V (Iio i) j hj ≫ _
    rw [inc_step_assoc]
    unfold inc
    rw [Sigma.ι_comp_desc]
    exact dite_eq_right (ne_of_lt (show j < i from hj))
  · intro s m h k
    apply Sigma.hom_ext
    rintro ⟨j,hj⟩
    rw [Sigma.ι_comp_desc]
    dsimp only [d]
    split
    · rename_i e
      subst j
      simpa using h
    · rename_i e
      rw [← k]
      exact (inc_step_assoc V (Iio_subset_Iic_self (a := i)) j (lt_of_le_of_ne hj e) m).symm
end Wedge

open OrthogonalSpec ConvolutionSpec
variable {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
  (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
  (hp : ∀ X, cofibrant X → ∃ O, Nonempty (IsInitial O) ∧
      ∃ i : O ⟶ P.obj X, LevelSpec.cof LevelSpec.orth i)

def ClosedUnderPushout : Prop :=
  ∀ (X : Square.{u}), Cof X.f → cofibrant X.A → cofibrant X.B → cofibrant X.C →
    stable (adj.unit.app X.A) → stable (adj.unit.app X.B) →
    stable (adj.unit.app X.C) → stable (adj.unit.app X.D)

open Wedge Set

include a hr kan hp in
theorem sumLower {J : Type u} [LinearOrder J] [WellFoundedLT J]
    (V : J → SimSpec.{u}) (hv : ∀ j, cofibrant (V j)) (S : Set J) (hs : IsLowerSet S)
    (h : ∀ j ∈ S, stable (adj.unit.app (sum V (Iic j)))) :
    stable (adj.unit.app (sum V S)) := by
  cases isEmpty_or_nonempty S with
  | inl e =>
    apply initialUnit adj
    exact IsInitial.ofUniqueHom (fun _ => Sigma.desc (fun i : S => isEmptyElim i))
      (fun _ _ => Sigma.hom_ext _ _ (fun i => isEmptyElim i))
  | inr e =>
    letI := WellFoundedLT.toOrderBot S
    exact unionUnit P adj kan hp F a inferInstance inferInstance hr S (tower V S)
      (unionCone V S hs) (unionColim V S hs) (fun i => cofs V hv (Iic i.val))
      (fun {i j} f => cofStep V hv (Iic_subset_Iic.mpr (show i.val ≤ j.val from leOfHom f))) (fun i => h i.val i.property)

include a hr kan hp in
theorem wedgeUnit (cl : ClosedUnderPushout adj) {J : Type u} (V : J → SimSpec.{u})
    (hv : ∀ j, cofibrant (V j)) (hu : ∀ j, stable (adj.unit.app (V j))) :
    stable (adj.unit.app (sum V univ)) := by
  obtain ⟨ord,wf⟩ := exists_wellFoundedLT J
  apply sumLower F a hr adj kan hp V hv univ isLowerSet_univ
  intro j _
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hc : Cof (initial.to (V j)) := by
      intro A B p ht
      constructor
      intro l r _
      obtain ⟨k,hk⟩ := hv j p ht r
      exact ⟨⟨⟨k,initialIsInitial.hom_ext _ _,hk⟩⟩⟩
    have hi : cofibrant (⊥_ SimSpec.{u}) := by
      intro A B p ht f
      exact ⟨initial.to A,initialIsInitial.hom_ext _ _⟩
    exact cl ⟨_,_,_,_,_,_,_,_,addOne V j⟩ hc hi (hv j) (cofs V hv _)
      (initialUnit adj _ initialIsInitial) (hu j)
      (sumLower F a hr adj kan hp V hv (Iio j) (isLowerSet_Iio j) (fun k hk => ih k hk (mem_univ _)))

include a hr kan hp in
lemma discreteUnit (cl : ClosedUnderPushout adj)
    {J : Type u} {G : Discrete J ⥤ SimSpec.{u}} {c : Cocone G} (hc : IsColimit c)
    (h : ∀ j, cofibrant (G.obj j) ∧ stable (adj.unit.app (G.obj j))) :
    cofibrant c.pt ∧ stable (adj.unit.app c.pt) := by
  let V (j : J) := G.obj ⟨j⟩
  let s : Cocone G := {
    pt := sum V univ
    ι := Discrete.natTrans (fun j => inc V univ j.as (mem_univ _)) }
  let r : sum V univ ⟶ c.pt := Sigma.desc fun i : (univ : Set J) => c.ι.app ⟨i.val⟩
  have e : hc.desc s ≫ r = 𝟙 _ := by
    apply hc.hom_ext
    rintro ⟨j⟩
    rw [← Category.assoc,hc.fac,Category.comp_id]
    exact Sigma.ι_comp_desc _ (⟨j,mem_univ _⟩ : (univ : Set J))
  have hv : ∀ j, cofibrant (V j) := fun j => (h ⟨j⟩).1
  refine ⟨?_,retractUnit adj _ _ e (wedgeUnit F a hr adj kan hp cl V hv (fun j => (h ⟨j⟩).2))⟩
  intro A B p ht f
  obtain ⟨g,hg⟩ := cofs V hv univ p ht (r ≫ f)
  exact ⟨hc.desc s ≫ g,by rw [Category.assoc,hg,← Category.assoc,e,Category.id_comp]⟩

include a hr kan hp in
theorem attachmentOfPushout (cl : ClosedUnderPushout adj)
    {X Y : SimSpec.{u}} (i : X ⟶ Y) (hi : (coproducts.{u} (boundaries F)).pushouts i)
    (hx : cofibrant X) (hu : stable (adj.unit.app X)) : stable (adj.unit.app Y) := by
  obtain ⟨A,B,f,g,j,hf,po⟩ := hi
  have cf : Cof f := by
    unfold Cof
    rw [← hr]
    exact coproducts_le_llp_rlp _ _ hf
  have both : (cofibrant A ∧ stable (adj.unit.app A)) ∧
      (cofibrant B ∧ stable (adj.unit.app B)) := by
    obtain ⟨J,h⟩ := (coproducts_iff _ _).mp hf
    cases h with
    | mk G H c d hc hd t ht =>
      have ends (k : Discrete J) :
          (cofibrant (G.obj k) ∧ stable (adj.unit.app (G.obj k))) ∧
          (cofibrant (H.obj k) ∧ stable (adj.unit.app (H.obj k))) := by
        have aux {A B : SimSpec.{u}} (i : A ⟶ B) (hi : boundaries F i) :
            (cofibrant A ∧ stable (adj.unit.app A)) ∧
            (cofibrant B ∧ stable (adj.unit.app B)) := by
          obtain ⟨⟨m,n⟩⟩ := hi
          have hh := freeUnit P adj kan hp F a inferInstance inferInstance hr m
          exact ⟨⟨Pointed.freeCofibrant (freePlus (a m) _),hh _⟩,
            ⟨Pointed.freeCofibrant (freePlus (a m) _),hh _⟩⟩
        exact aux _ (ht k)
      have l := discreteUnit F a hr adj kan hp cl hc (fun k => (ends k).1)
      have r := discreteUnit F a hr adj kan hp cl hd (fun k => (ends k).2)
      exact ⟨l,r⟩
  exact cl ⟨A,B,X,Y,f,g,j,i,po.flip⟩ cf both.1.1 both.2.1 hx both.1.2 both.2.2 hu

abbrev targetSquare (X : Square.{u}) :=
  build ((P ⋙ U).map X.f) ((P ⋙ U).map X.g)

def comparison (X : Square.{u}) : (targetSquare (P := P) X).D ⟶ (P ⋙ U).obj X.D :=
  pushout.desc ((P ⋙ U).map X.i) ((P ⋙ U).map X.j)
    (by rw [← Functor.map_comp,X.po.w,Functor.map_comp])

def unitCube (X : Square.{u}) : Cube X (targetSquare (P := P) X) :=
  cube (X := X) (Y := targetSquare (P := P) X)
    (adj.unit.app X.A) (adj.unit.app X.B) (adj.unit.app X.C)
    (adj.unit.naturality X.f) (adj.unit.naturality X.g)

lemma unitFactor (X : Square.{u}) :
    (unitCube adj X).d ≫ comparison (P := P) X = adj.unit.app X.D := by
  apply X.po.hom_ext
  · rw [← Category.assoc,(unitCube adj X).ei,Category.assoc]
    exact (congrArg (adj.unit.app X.B ≫ ·) (pushout.inl_desc _ _ _)).trans
      (adj.unit.naturality X.i).symm
  · rw [← Category.assoc,(unitCube adj X).ej,Category.assoc]
    exact (congrArg (adj.unit.app X.C ≫ ·) (pushout.inr_desc _ _ _)).trans
      (adj.unit.naturality X.j).symm

include adj kan in
lemma injTarget (X : Square.{u}) (hf : Cof X.f) :
    Inj (targetSquare (P := P) X).f := by
  intro n
  have h := prolongation_closedEmbedding adj kan _ hf n
  rw [NatTrans.mono_iff_mono_app]
  intro q
  rw [CategoryTheory.mono_iff_injective]
  intro x y e
  let A := TopCat.of ((P.obj X.A).val.level n)
  let B := TopCat.of ((P.obj X.B).val.level n)
  apply (TopCat.toSSetObjEquiv A q).injective
  ext t
  exact h.injective (DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv B q) e) t)

/-- The remaining comparison concerns the ordinary singular pushout of a
prolonged span. Only a level equivalence is needed here. -/
def SingularComparison (P : SimSpec.{u} ⥤ Sp.{u}) : Prop :=
  ∀ X : Square.{u}, Cof X.f → cofibrant X.A → cofibrant X.B → cofibrant X.C →
    levelWeak (comparison (P := P) X)

include a hr kan in
lemma pushoutOfComparison (h : SingularComparison P) : ClosedUnderPushout adj := by
  intro X hf ha hb hc sa sb sc
  have e := glueStable F a hr (unitCube adj X) (mono_of_cof hf) (injTarget adj kan X hf)
    ⟨sa,sb,sc⟩
  have b := stableOfLevel (h X hf ha hb hc)
  rw [← unitFactor adj X]
  intro Z hz
  simpa only [Function.comp_def,Functor.map_comp,Category.assoc] using
    (e Z hz).comp (b Z hz)

include a hr kan hp in
theorem attachmentOfComparison (h : SingularComparison P)
    {X Y : SimSpec.{u}} (i : X ⟶ Y) (hi : (coproducts.{u} (boundaries F)).pushouts i)
    (hx : cofibrant X) (hu : stable (adj.unit.app X)) : stable (adj.unit.app Y) :=
  attachmentOfPushout F a hr adj kan hp (pushoutOfComparison F a hr adj kan h) i hi hx hu


namespace Top
open JointGeometry.Spectra.Specs LevelModel LevelSpec Topology
open private collapse_isCGWH eq_collapse from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def ev (n : ℕ) : Sp.{u} ⥤ TopCat.{u} where
  obj A := (orth.obj A n).space
  map f := TopCat.ofHom (orth.map f n).hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R : Type u} [Category.{u} R] {G : R ⥤ Sp.{u}} {c : Cocone G} (hc : IsColimit c)
  (n : ℕ)

include hc in
theorem extendWH (Z : BasedSpace.{u}) (hz : IsCGWH Z)
    (a : ∀ i, BasedMap (orth.obj (G.obj i) n) Z)
    (h : ∀ {i j : R} (f : i ⟶ j) x, a j (orth.map (G.map f) n x) = a i x) :
    ∃ k : BasedMap (orth.obj c.pt n) Z, ∀ i x, k (orth.map (c.ι.app i) n x) = a i x := by
  let d := hc.desc (orthCocone G)
  let r := descend orth G hz a h
  refine ⟨r.comp (orth.map d n),fun i x => ?_⟩
  change r (orth.map (c.ι.app i ≫ d) n x) = _
  rw [show c.ι.app i ≫ d = _ from hc.fac (orthCocone G) i]
  rfl

variable {A B C D : Sp.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
  (po : IsPushout f g i j)

include po in
lemma separate (hf : IsClosedEmbedding (orth.map f n).hom) :
    ∃ (Z : BasedSpace.{u}) (k : BasedMap (orth.obj D n) Z),
      (∀ x y, k (orth.map i n x) = k (orth.map i n y) →
        x = y ∨ x ∈ range (orth.map f n).hom ∧ y ∈ range (orth.map f n).hom) ∧
      ∀ x y, k (orth.map i n x) = k (orth.map j n y) → x ∈ range (orth.map f n).hom := by
  let S : orth.obj B n → Prop := fun x => x ∈ range (orth.map f n).hom
  let b := (orth.obj B n).point
  have hb : S b := ⟨_,(orth.map f n).point_eq⟩
  let Z := based (Quot (collapseRel S)) (Quot.mk _ b)
  have : UCompactlyGeneratedSpace.{u} (B.val.level n) := (B.property.convenient n).1
  have hz : IsCGWH Z := collapse_isCGWH (B.property.convenient n).2 (s := S) hf.isClosed_range
  let v : BasedMap (orth.obj B n) Z := ⟨⟨Quot.mk _,continuous_quot_mk⟩,rfl⟩
  let e : AsSmall.{u} WalkingSpan ≌ WalkingSpan := AsSmall.equiv.symm
  let G := e.functor ⋙ span f g
  let a : ∀ l : WalkingSpan, BasedMap (orth.obj ((span f g).obj l) n) Z := by
    intro l
    cases l with
    | none => exact BasedMap.const _ _
    | some l => cases l
                · exact v
                · exact BasedMap.const _ _
  have ha : ∀ {l m : WalkingSpan} (t : l ⟶ m) x,
      a m (orth.map ((span f g).map t) n x) = a l x := by
    intro l m t x
    change WidePushoutShape.Hom l m at t
    cases t with
    | id => rfl
    | init t => cases t
                · exact Quot.sound (r := collapseRel S) ⟨⟨x,rfl⟩,hb⟩
                · rfl
  obtain ⟨k,hk⟩ := extendWH (po.isColimit.whiskerEquivalence e) n Z hz
    (fun l => a (e.functor.obj l)) (fun {_ _} t => ha (e.functor.map t))
  have h₁ (x) : k (orth.map i n x) = Quot.mk (collapseRel S) x :=
    hk (e.inverse.obj WalkingSpan.left) x
  have h₂ (y) : k (orth.map j n y) = Quot.mk (collapseRel S) b :=
    hk (e.inverse.obj WalkingSpan.right) y
  refine ⟨Z,k,fun x y h => (eq_collapse S x y).mp ((h₁ x).symm.trans (h.trans (h₁ y))),?_⟩
  intro x y h
  rcases (eq_collapse S x b).mp ((h₁ x).symm.trans (h.trans (h₂ y))) with rfl|hh
  · exact hb
  · exact hh.1

include po in
lemma finalLevel :
    (∀ z : orth.obj D n, (∃ x, orth.map i n x = z) ∨ ∃ y, orth.map j n y = z) ∧
    ∀ S : Set (orth.obj D n), IsClosed ((orth.map i n).hom ⁻¹' S) →
      IsClosed ((orth.map j n).hom ⁻¹' S) → IsClosed S := by
  let e : AsSmall.{u} WalkingSpan ≌ WalkingSpan := AsSmall.equiv.symm
  let c := PushoutCocone.mk i j po.w
  have t := Quillen.finalOn (orthFinal _) _ (po.isColimit.whiskerEquivalence e)
  constructor
  · intro z
    rcases t.1 n z with h|⟨l,x,h⟩
    · exact .inl ⟨_,(orth.map i n).point_eq.trans h.symm⟩
    · change orth.map (c.ι.app (e.functor.obj l)) n x = z at h
      have aux (r : WalkingSpan) (y : orth.obj ((span f g).obj r) n)
          (h : orth.map (c.ι.app r) n y = z) :
          (∃ x, orth.map i n x = z) ∨ ∃ y, orth.map j n y = z := by
        rcases r with _|(_|_)
        · exact .inl ⟨orth.map f n y,h⟩
        · exact .inl ⟨y,h⟩
        · exact .inr ⟨y,h⟩
      exact aux _ _ h
  · intro S hi hj
    apply t.2 n S
    intro l
    change IsClosed ((orth.map (c.ι.app (e.functor.obj l)) n).hom ⁻¹' S)
    generalize e.functor.obj l = r
    rcases r with _|(_|_)
    · exact hi.preimage (orth.map f n).hom.continuous
    · exact hi
    · exact hj

include po in
theorem levelPushout (hf : IsClosedEmbedding (orth.map f n).hom)
    (hj : Function.Injective (orth.map j n).hom) :
    IsPushout ((ev n).map f) ((ev n).map g) ((ev n).map i) ((ev n).map j) := by
  classical
  obtain ⟨Z,k,hin,hcross⟩ := separate n po hf
  obtain ⟨cover,fin⟩ := finalLevel n po
  have eq : (ev n).map f ≫ (ev n).map i = (ev n).map g ≫ (ev n).map j := by
    rw [← Functor.map_comp,po.w,Functor.map_comp]
  refine IsPushout.of_isColimit' ⟨eq⟩ (PushoutCocone.isColimitAux' _ ?_)
  intro s
  let R (z : orth.obj D n) (w : s.pt) :=
    (∃ x, orth.map i n x = z ∧ s.inl x = w) ∨ (∃ y, orth.map j n y = z ∧ s.inr y = w)
  have ex (z) : ∃ w, R z w := by
    rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,.inl ⟨x,rfl,rfl⟩⟩
    · exact ⟨_,.inr ⟨y,rfl,rfl⟩⟩
  choose d hd using ex
  have cross (x y) (h : orth.map i n x = orth.map j n y) : s.inl x = s.inr y := by
    obtain ⟨a,rfl⟩ := hcross x y (congrArg k h)
    have he : orth.map g n a = y :=
      hj ((ConcreteCategory.congr_hom eq a).symm.trans h)
    subst y
    exact ConcreteCategory.congr_hom s.condition a
  have right (y) : d (orth.map j n y) = s.inr y := by
    rcases hd (orth.map j n y) with ⟨x,e,r⟩|⟨w,e,r⟩
    · exact r.symm.trans (cross x y e)
    · exact r.symm.trans (congrArg s.inr (hj e))
  have left (x) : d (orth.map i n x) = s.inl x := by
    rcases hd (orth.map i n x) with ⟨w,e,r⟩|⟨y,e,r⟩
    · rcases hin w x (congrArg k e) with rfl|⟨_,a,ha⟩
      · exact r.symm
      · subst x
        exact (congrArg d (ConcreteCategory.congr_hom eq a)).trans
          ((right _).trans (ConcreteCategory.congr_hom s.condition a).symm)
    · exact r.symm.trans (cross x y e.symm).symm
  have cont : Continuous d := by
    rw [continuous_iff_isClosed]
    intro S hS
    apply fin
    · rw [← preimage_comp,show d ∘ (orth.map i n).hom = s.inl from funext left]
      exact hS.preimage s.inl.hom.continuous
    · rw [← preimage_comp,show d ∘ (orth.map j n).hom = s.inr from funext right]
      exact hS.preimage s.inr.hom.continuous
  refine ⟨TopCat.ofHom ⟨d,cont⟩,?_,?_,?_⟩
  · ext x; exact left x
  · ext y; exact right y
  · intro m h l
    ext z
    rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (ConcreteCategory.congr_hom h x).trans (left x).symm
    · exact (ConcreteCategory.congr_hom l y).trans (right y).symm

include adj kan in
theorem prolonged (X : Square.{u}) (hf : Cof X.f) :
    IsPushout ((ev n).map (P.map X.f)) ((ev n).map (P.map X.g))
      ((ev n).map (P.map X.i)) ((ev n).map (P.map X.j)) := by
  have : PreservesColimitsOfSize.{u,u} P := adj.leftAdjoint_preservesColimits
  have : PreservesColimitsOfShape WalkingSpan P :=
    preservesColimitsOfShape_of_equiv (AsSmall.equiv : WalkingSpan ≌ AsSmall.{u} WalkingSpan).symm P
  exact levelPushout n (X.po.map P) (prolongation_closedEmbedding adj kan _ hf n)
    (prolongation_closedEmbedding adj kan X.j
      (IsStableUnderCobaseChange.of_isPushout X.po.flip hf) n).injective

open JointTopology.Homotopy

abbrev realized (X : Square.{u}) (n : ℕ) :=
  SSet.toTop.map ((evaluate n).map (comparison (P := P) X)) ≫
    sSetTopAdj.counit.app ((ev n).obj (P.obj X.D))

theorem comparison_iff (X : Square.{u}) :
    levelWeak (comparison (P := P) X) ↔
      ∀ n, HPi.Spec.weakEquivalence (realized (P := P) X n).hom := by
  apply forall_congr'
  intro m
  have h := (Cellular.singularCounit.1 ((ev m).obj (P.obj X.D))).2
  exact ⟨fun w => (HWeakLaws.twoOfThree _ _).1 w h,
    fun w => (HWeakLaws.twoOfThree _ _).2.1 h w⟩

open KTheoryFoundations.RealizationPushoutSpec

def LevelHEP (P : SimSpec.{u} ⥤ Sp.{u}) : Prop :=
  ∀ {A B : SimSpec.{u}} (f : A ⟶ B), cofibrant A → Cof f →
    ∀ n, HasHomotopyExtension ((ev n).map (P.map f))

end Top
end IndexGeometry.TOP05.PermutationUnit.Attachments

namespace IndexGeometry.TOP05.PermutationUnit.Attachments.Cofree
open JointGeometry.Spectra.Specs OrthogonalSpec ConvolutionSpec PermutationSpec
open TopologicalSpace Topology
open scoped OnePoint unitInterval Simplicial
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_from_kification_id compactlyGenerated_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
universe u
variable {m l n : ℕ} {Y Z : BasedSpace.{u}}

abbrev Raw (n m : ℕ) (Z : BasedSpace.{u}) :=
  {f : C(J m n,Z) // f ∞ = Z.point}

def space (n m : ℕ) (Z : BasedSpace.{u}) : BasedSpace.{u} :=
  letI : TopologicalSpace (Raw n m Z) := compactlyGenerated.{u} (Raw n m Z)
  based (Raw n m Z) ⟨ContinuousMap.const _ Z.point,rfl⟩

def read (f : space n m Z) : C(J m n,Z) := f.val

lemma read_cont : Continuous (read (n := n) (m := m) (Z := Z)) :=
  continuous_subtype_val.comp (@continuous_from_kification_id.{u} (Raw n m Z) _)

lemma cg (hz : IsCGWH Z) : IsCGWH (space n m Z) := by
  refine ⟨@compactlyGenerated_kification.{u} (Raw n m Z) _,?_⟩
  intro K a b
  convert isClosed_iInter (fun k : J m n => hz.2 K
    ⟨_,(read_cont.comp a.continuous).eval_const k⟩
    ⟨_,(read_cont.comp b.continuous).eval_const k⟩) using 1
  ext t
  simp only [Set.mem_ofPred_eq,Set.mem_iInter]
  exact ⟨fun h k => congrArg (fun f : space n m Z => read f k) h,
    fun h => Subtype.ext (ContinuousMap.ext h)⟩

lemma curry {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (f : T → space n m Z) (h : Continuous (fun p : T × J m n => read (f p.1) p.2)) :
    Continuous f :=
  @intoK.{u} T (Raw n m Z) _ _ _ f
    (Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry
      (f := fun x => read (f x)) h) (fun x => (f x).property))

def action (i : J l m) (a : space n l Z) : space n m Z :=
  ⟨⟨fun j => read a (compose j i), (read a).continuous.comp
    (Enriched.compC.comp (continuous_id.prodMk continuous_const))⟩,
    (congrArg (read a) (OrthogonalSpec.infty_compose i)).trans a.property⟩

def obj (n : ℕ) (hz : IsCGWH Z) : Sp.{u} :=
  ⟨{level := fun m => space n m Z
    act := fun i x => action i x},
   {convenient := fun _ => cg hz
    continuous := by
      intro a b
      have : UCompactlyGeneratedSpace.{u} (space n a Z) := (cg hz).1
      have := LevelModel.compactLeft (J a b) (space n a Z)
      apply curry (fun p : J a b × space n a Z => action p.1 p.2)
      exact (read_cont.comp continuous_fst.snd).eval
        (Enriched.compC.comp (continuous_snd.prodMk continuous_fst.fst))
    infinity := by
      intro a b x
      apply Subtype.ext
      exact ContinuousMap.ext fun j =>
        (congrArg (read x) (OrthogonalSpec.compose_infty j)).trans x.property
    based := by intros; rfl
    identity := by
      intro a x
      exact Subtype.ext (ContinuousMap.ext fun j => congrArg (read x) (OrthogonalSpec.compose_unit j))
    composition := by
      intro a b c j i x
      exact Subtype.ext (ContinuousMap.ext fun k => congrArg (read x) (compose_assoc k j i)) }⟩

def post (p : BasedMap Y Z) : space n m Y → space n m Z :=
  fun f => ⟨p.hom.comp (read f),(congrArg p f.property).trans p.point_eq⟩

def map (n : ℕ) (hy : IsCGWH Y) (hz : IsCGWH Z) (p : BasedMap Y Z) :
    obj n hy ⟶ obj n hz := (show Map _ _ from {
  level := fun a => ⟨⟨post p,by
    have : UCompactlyGeneratedSpace.{u} (space n a Y) := (cg hy).1
    apply curry (T := space n a Y)
    exact p.hom.continuous.comp ((read_cont.comp continuous_fst).eval continuous_snd)⟩,
    Subtype.ext (ContinuousMap.ext fun _ => p.point_eq)⟩
  natural := by intros; rfl })

variable {X : Sp.{u}}
def transpose (hz : IsCGWH Z) (f : BasedMap (X.val.level n) Z) :
    X ⟶ obj n hz := (show Map _ _ from {
  level := fun a => ⟨⟨fun x => (show space n a Z from
    ⟨⟨fun i => f (X.val.act i x), f.hom.continuous.comp
        ((X.property.continuous a n).comp (continuous_id.prodMk continuous_const))⟩,
      (congrArg f (X.property.infinity a n x)).trans f.point_eq⟩),by
      have : UCompactlyGeneratedSpace.{u} (X.val.level a) := (X.property.convenient a).1
      apply curry
      exact f.hom.continuous.comp ((X.property.continuous a n).comp continuous_swap)⟩,
    Subtype.ext (ContinuousMap.ext fun j => (congrArg f (X.property.based j)).trans f.point_eq)⟩
  natural := by
    intro a b i x
    exact Subtype.ext (ContinuousMap.ext fun j =>
      congrArg f (X.property.composition j i x).symm) })

def atId {hz : IsCGWH Z} (f : X ⟶ obj n hz) : BasedMap (X.val.level n) Z :=
  ⟨⟨fun x => read ((show Map _ _ from f).level n x) (unit n),
    (read_cont.comp ((show Map _ _ from f).level n).hom.continuous).eval_const _⟩,
   congrArg (fun z : space n n Z => read z (unit n)) ((show Map _ _ from f).level n).point_eq⟩

lemma atId_transpose (hz : IsCGWH Z) (f : BasedMap (X.val.level n) Z) :
    atId (transpose hz f) = f :=
  BasedMap.ext fun x => congrArg f (X.property.identity n x)

open LevelSpec (orth)

theorem lift {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
    {A B : SimSpec.{u}} {i : A ⟶ B} (hi : Cof i)
    (hy : IsCGWH Y) (hz : IsCGWH Z) (p : BasedMap Y Z)
    (ht : PermutationSpec.trivial (U.map (map n hy hz p)))
    (a : BasedMap (orth.obj (P.obj A) n) Y) (b : BasedMap (orth.obj (P.obj B) n) Z)
    (eq : ∀ x, p (a x) = b (orth.map (P.map i) n x)) :
    ∃ l : BasedMap (orth.obj (P.obj B) n) Y,
      (∀ x, l (orth.map (P.map i) n x) = a x) ∧ ∀ x, p (l x) = b x := by
  have := (adj.hasLiftingProperty_iff i (map n hy hz p)).mpr (hi _ ht)
  have sq : CommSq (transpose (X := P.obj A) (n := n) hy a) (P.map i)
      (map n hy hz p) (transpose (X := P.obj B) (n := n) hz b) := by
    constructor
    apply LevelModel.orthConcrete.ext
    intro m x
    apply Subtype.ext
    apply ContinuousMap.ext
    intro j
    exact (eq ((P.obj A).val.act j x)).trans
      (congrArg b ((show Map _ _ from P.map i).natural j x))
  refine ⟨atId sq.lift,fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun f : P.obj A ⟶ obj n hy => atId f x) sq.fac_left |>.trans
      (congrArg (fun f : BasedMap _ _ => f x) (atId_transpose (X := P.obj A) (n := n) hy a))
  · exact congrArg (fun f : P.obj B ⟶ obj n hz => atId f x) sq.fac_right |>.trans
      (congrArg (fun f : BasedMap _ _ => f x) (atId_transpose (X := P.obj B) (n := n) hz b))

end IndexGeometry.TOP05.PermutationUnit.Attachments.Cofree

namespace IndexGeometry.TOP05.PermutationUnit.Attachments.Extension
open JointGeometry.Spectra.Specs OrthogonalSpec ConvolutionSpec PermutationSpec
open TopologicalSpace Topology KTheoryFoundations.RealizationPushoutSpec
open scoped OnePoint unitInterval Simplicial
universe u

variable {m n : ℕ}

open scoped RealInnerProductSpace
def scale (v : Total m n) (a : ℝ) : Total m n :=
  ⟨v.emb, a • v.vec, fun x => by rw [real_inner_smul_left,v.perp,mul_zero]⟩

lemma scale_cont {X : Type*} [TopologicalSpace X] {v : X → Total m n} {a : X → ℝ}
    (hv : Continuous v) (ha : Continuous a) :
    Continuous fun x => scale (v x) (a x) :=
  continuous_induced_rng.mpr (((closed_coords.continuous.comp hv).fst).prodMk
    (ha.smul (closed_coords.continuous.comp hv).snd))

def height (v : J m n) : I :=
  match v with
  | ∞ => 0
  | .some v => ⟨1 / max 1 ‖v.vec‖, by
      have h := le_max_left (1 : ℝ) ‖v.vec‖
      exact ⟨by positivity, (div_le_iff₀ (by linarith : 0 < max 1 ‖v.vec‖)).mpr (by simp)⟩⟩

lemma height_cont : Continuous (height (m := m) (n := n)) := by
  apply continuous_induced_rng.mpr
  rw [OnePoint.continuous_iff]
  constructor
  · change Filter.Tendsto (fun v : Total m n => 1 / max 1 ‖v.vec‖) _ (nhds (0 : ℝ))
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    refine Filter.tendsto_atTop.2 (fun r => ?_)
    filter_upwards [(compact_disk (a := m) (b := n) r).compl_mem_coclosedCompact_of_isClosed (compact_disk r).isClosed] with x hx
    exact le_trans (le_of_not_ge hx) (le_max_right _ _)
  · exact continuous_const.div (continuous_const.max closed_coords.continuous.snd.norm)
      (fun x => by change max (1 : ℝ) ‖x.vec‖ ≠ 0; positivity)

def flow (v : J m n) (t : I) : J m n :=
  match v with
  | ∞ => ∞
  | .some x => if t.val * ‖x.vec‖ < 1 then
      .some (scale x (1 - t.val * ‖x.vec‖)⁻¹) else ∞

lemma flow_zero (v : J m n) : flow v 0 = v := by
  cases v using OnePoint.rec
  · rfl
  · simp [flow,scale]

lemma flow_end (v : J m n) (t : I) (ht : height v < t) : flow v (height v) = ∞ := by
  cases v using OnePoint.rec with
  | infty => rfl
  | coe x =>
    have h : 1 / max 1 ‖x.vec‖ < 1 := lt_of_lt_of_le ht t.property.2
    have e : 1 < ‖x.vec‖ := by
      by_contra! h'
      simp [max_eq_left h'] at h
    change (if (1 / max 1 ‖x.vec‖) * ‖x.vec‖ < 1 then _ else _) = _
    rw [ite_eq_right]
    rw [max_eq_right e.le,div_mul_cancel₀ _ (by linarith : ‖x.vec‖ ≠ 0)]
    exact lt_irrefl _


def back (x : Total m n) (t : I) := scale x (1 + t.val * ‖x.vec‖)⁻¹

lemma scale_cancel (x : Total m n) (a b : ℝ) (h : b * a = 1) :
    scale (scale x a) b = x := by
  apply closed_coords.injective
  apply Prod.ext
  · rfl
  · change b • a • x.vec = _
    rw [smul_smul,h,one_smul]
    rfl

lemma back_cancel (x : Total m n) (t : I) (h : t.val * ‖x.vec‖ < 1) :
    back (scale x (1 - t.val * ‖x.vec‖)⁻¹) t = x := by
  unfold back
  apply scale_cancel
  rw [show (scale x _).vec = (1 - t.val * ‖x.vec‖)⁻¹ • x.vec from rfl,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h.le))]
  have e : 0 < 1 - t.val * ‖x.vec‖ := sub_pos.mpr h
  have eq : 1 + t.val * ((1 - t.val * ‖x.vec‖)⁻¹ * ‖x.vec‖) =
      (1 - t.val * ‖x.vec‖)⁻¹ := by field_simp; ring
  rw [eq,inv_inv,mul_inv_cancel₀ e.ne']

lemma flow_back (x : Total m n) (t : I) :
    flow (OnePoint.some (back x t)) t = OnePoint.some x := by
  have ht := t.property.1
  have e : 0 < 1 + t.val * ‖x.vec‖ := by positivity
  have eq : 1 - t.val * ‖(back x t).vec‖ = (1 + t.val * ‖x.vec‖)⁻¹ := by
    change 1 - t.val * ‖(1 + t.val * ‖x.vec‖)⁻¹ • x.vec‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr e.le)]
    field_simp
    ring
  have h := sub_pos.mp (eq.symm ▸ (inv_pos.mpr e) : 0 < 1 - t.val * ‖(back x t).vec‖)
  simp only [flow,ite_eq_left h,eq,inv_inv]
  exact congrArg OnePoint.some (scale_cancel _ _ _ (mul_inv_cancel₀ e.ne'))

lemma flow_cont : Continuous (fun z : J m n × I => flow z.1 z.2) := by
  apply continuous_def.mpr
  intro S hS
  let F := fun z : J m n × I => flow z.1 z.2
  by_cases h : ∞ ∈ S
  · let B := fun z : Total m n × I => (OnePoint.some (back z.1 z.2),z.2)
    have hc : Continuous B := by
      refine (OnePoint.continuous_coe.comp (scale_cont continuous_fst ?_)).prodMk continuous_snd
      exact (continuous_const.add (continuous_snd.subtype_val.mul
        (closed_coords.continuous.comp continuous_fst).snd.norm)).inv₀
          (fun z => by have := z.2.property.1; dsimp [coords]; positivity)
    apply isClosed_compl_iff.mp
    convert (((hS.1 h).prod isCompact_univ).image hc).isClosed using 1
    ext ⟨v,t⟩
    change flow v t ∉ S ↔ _
    constructor
    · intro hv
      cases v using OnePoint.rec with
      | infty => exact False.elim (hv h)
      | coe x =>
        by_cases he : t.val * ‖x.vec‖ < 1
        · simp only [flow,ite_eq_left he] at hv
          exact ⟨(_,t),⟨hv,Set.mem_univ _⟩,Prod.ext (congrArg OnePoint.some (back_cancel x t he)) rfl⟩
        · simp [flow,he,h] at hv
    · rintro ⟨⟨x,s⟩,⟨hx,_⟩,e⟩
      change (OnePoint.some (back x s),s) = (v,t) at e
      cases e
      rw [flow_back]
      exact hx
  · let W : Set (Total m n × I) := {z | z.2.val * ‖z.1.vec‖ < 1}
    have hw : IsOpen W := isOpen_lt (continuous_snd.subtype_val.mul
      (closed_coords.continuous.comp continuous_fst).snd.norm) continuous_const
    let f := fun z : W => scale z.val.1 (1 - z.val.2.val * ‖z.val.1.vec‖)⁻¹
    have hf : Continuous f := scale_cont continuous_subtype_val.fst
      ((continuous_const.sub (continuous_subtype_val.snd.subtype_val.mul
        (closed_coords.continuous.comp continuous_subtype_val.fst).snd.norm)).inv₀
          fun z => (sub_pos.mpr z.property).ne')
    have ho := ((OnePoint.isOpenEmbedding_coe (X := Total m n)).prodMap (IsOpenEmbedding.id (X := I))).isOpenMap
    convert ho _ (hw.isOpenEmbedding_subtypeVal.isOpenMap _ (hS.2.preimage hf)) using 1
    ext ⟨v,t⟩
    change flow v t ∈ S ↔ _
    constructor
    · intro hv
      cases v using OnePoint.rec with
      | infty => exact False.elim (h hv)
      | coe x =>
        by_cases he : t.val * ‖x.vec‖ < 1
        · simp only [flow,ite_eq_left he] at hv
          exact ⟨(x,t),⟨⟨(x,t),he⟩,hv,rfl⟩,rfl⟩
        · simp [flow,he,h] at hv
    · rintro ⟨_,⟨⟨⟨x,s⟩,hx⟩,hm,rfl⟩,e⟩
      change (OnePoint.some x,s) = (v,t) at e
      cases e
      change t.val * ‖x.vec‖ < 1 at hx
      simp only [flow,ite_eq_left hx]
      exact hm

/-- A retraction onto the bottom and the side of a cylinder. -/
structure Ret {B : TopCat.{u}} (S : Set B) where
  point : C(I × B,B)
  time : C(I × B,I)
  zero : ∀ x, point (0,x) = x
  small : ∀ t x, time (t,x) ≤ t
  side : ∀ t x, x ∈ S → point (t,x) = x ∧ time (t,x) = t
  image : ∀ t x, time (t,x) = 0 ∨ point (t,x) ∈ S

variable {A B : TopCat.{u}} {i : A ⟶ B}

lemma ofHEP (h : HasHomotopyExtension i) : Nonempty (Ret (B := B) (Set.range i)) := by
  let W : Set (I × B) := {p | p.1 = 0 ∨ p.2 ∈ Set.range i}
  let f : C(B,W) := ⟨fun x => ⟨(0,x),.inl rfl⟩,by fun_prop⟩
  let H : ContinuousMap.Homotopy (f.comp i.hom)
      (⟨fun x => ⟨(1,i x),.inr ⟨x,rfl⟩⟩,by fun_prop⟩ : C(A,W)) := {
    toFun := fun p => ⟨(p.1,i p.2),.inr ⟨_,rfl⟩⟩
    continuous_toFun := by fun_prop
    map_zero_left := by intros; rfl
    map_one_left := by intros; rfl }
  obtain ⟨g,R,hr⟩ := h (TopCat.of W) f _ H
  let r : I × B → I × B := fun p => (show W from R p).val
  have hc : Continuous r := continuous_subtype_val.comp R.continuous
  refine ⟨⟨⟨fun p => (r p).2,hc.snd⟩,⟨fun p => min (r p).1 p.1,hc.fst.min continuous_fst⟩,
    fun x => congrArg (fun z : W => z.val.2) (R.apply_zero x),fun t x => min_le_right _ _,?_,?_⟩⟩
  · rintro t _ ⟨x,rfl⟩
    have e : r (t,i x) = (t,i x) := congrArg Subtype.val (hr t x)
    change (r _).2 = _ ∧ min (r _).1 t = t
    simp [e]
  · intro t x
    rcases (show W from R (t,x)).property with e|e
    · left
      change min (r _).1 t = 0
      exact le_antisymm ((min_le_left _ _).trans (le_of_eq e)) (unitInterval.nonneg _)
    · exact .inr e

variable {S : Set B}

def minus (a b : I) : I := Set.projIcc (0 : ℝ) 1 zero_le_one (a.val - b.val)
@[fun_prop] lemma minus_cont : Continuous (fun p : I × I => minus p.1 p.2) := by
  unfold minus
  fun_prop

@[simp] lemma minus_self (t : I) : minus t t = 0 := by
  ext
  simp [minus,Set.projIcc]
@[simp] lemma minus_zero (t : I) : minus t 0 = t := by
  ext
  simp [minus,Set.projIcc,t.property.1,t.property.2]

def Ret.prod (R : Ret (B := B) S) (m n : ℕ) :
    Ret (B := TopCat.of (B × J m n)) {x | x.1 ∈ S ∨ x.2 = ∞} := by
  let T := I × B × J m n
  let u (p : T) := min p.1 (height p.2.2)
  have cu : Continuous u := continuous_fst.min (height_cont.comp continuous_snd.snd)
  let z (p : T) := (u p,p.2.1)
  have cz : Continuous z := cu.prodMk continuous_snd.fst
  let s (p : T) := minus (u p) (R.time (z p))
  have cs : Continuous s := minus_cont.comp (cu.prodMk (R.time.continuous.comp cz))
  refine ⟨⟨fun p => (R.point (z p),flow p.2.2 (s p)),
      (R.point.continuous.comp cz).prodMk (flow_cont.comp (continuous_snd.snd.prodMk cs))⟩,
    ⟨fun p => minus p.1 (s p),
      minus_cont.comp (continuous_fst.prodMk cs)⟩,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩
    have e : R.time (0,x) = 0 := le_antisymm (R.small _ _) (unitInterval.nonneg _)
    change (R.point (z _),flow y (s _)) = _
    simp [z,s,u, e,R.zero,flow_zero]
  · rintro t ⟨x,y⟩
    change max 0 (min 1 (t.val - (s (t,x,y)).val)) ≤ t.val
    exact max_le t.property.1 ((min_le_right _ _).trans (sub_le_self _ (s _).property.1))
  · rintro t ⟨x,y⟩ (h|h)
    · have e := R.side (min t (height y)) x h
      change (R.point (z _),flow y (s _)) = _ ∧ minus t (s _) = t
      simp [z,s,u,e.1,e.2,flow_zero]
    · change y = ∞ at h
      subst y
      have e : R.time (0,x) = 0 := le_antisymm (R.small _ _) (unitInterval.nonneg _)
      change (R.point (z _),flow ∞ (s _)) = _ ∧ minus t (s _) = t
      simp [z,s,u,height,flow,R.zero,e]
  · rintro t ⟨x,y⟩
    rcases R.image (min t (height y)) x with e|e
    · by_cases h : t ≤ height y
      · left
        change minus t (minus (min t (height y)) (R.time (min t (height y),x))) = 0
        rw [e,min_eq_left h,minus_zero,minus_self]
      · right; right
        change flow y (minus (min t (height y)) (R.time (min t (height y),x))) = ∞
        rw [e,minus_zero,min_eq_right (le_of_not_ge h),flow_end y t (lt_of_not_ge h)]
    · exact .inr (.inl e)

open Set

lemma extendProduct (hi : ClosedCofibration i) {Z : Type u} [TopologicalSpace Z]
    (a : C(I × A × J m n,Z)) (b : C(B × J m n,Z)) (c : C(I,Z))
    (hab : ∀ x j, a (0,x,j) = b (i x,j)) (hac : ∀ t x, a (t,x,∞) = c t)
    (hbc : ∀ x, b (x,∞) = c 0) :
    ∃ d : C(I × B × J m n,Z), (∀ t x j, d (t,i x,j) = a (t,x,j)) ∧
      (∀ x j, d (0,x,j) = b (x,j)) ∧ (∀ t x, d (t,x,∞) = c t) := by
  classical
  obtain ⟨R⟩ := ofHEP hi.2
  let Q := R.prod m n
  let r (p : I × B × J m n) := (Q.time p,Q.point p)
  have hr : Continuous r := Q.time.continuous.prodMk Q.point.continuous
  let f (p : I × B × J m n) :=
    if h : p.2.1 ∈ range i then a (p.1,h.choose,p.2.2)
    else if p.1 = 0 then b p.2 else c p.1
  have fa (t x j) : f (t,i x,j) = a (t,x,j) := by
    have h : i x ∈ range i := mem_range_self _
    dsimp only [f]
    rw [dite_eq_left h,hi.1.injective h.choose_spec]
  have fb (x j) : f (0,x,j) = b (x,j) := by
    by_cases h : x ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [fa,hab]
    · simp only [f,dite_eq_right h,ite_true]
  have fc (t x) : f (t,x,∞) = c t := by
    by_cases h : x ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [fa,hac]
    · by_cases e : t = 0
      · subst t; rw [fb,hbc]
      · simp only [f,dite_eq_right h,ite_eq_right e]
  let α := fun p : I × A × J m n => (p.1,i p.2.1,p.2.2)
  let β := fun p : B × J m n => ((0 : I),p)
  let γ := fun p : I × B => (p.1,p.2,(∞ : J m n))
  have ha : IsClosedEmbedding α := IsClosedEmbedding.id.prodMap
    (hi.1.prodMap IsClosedEmbedding.id)
  have hb : IsClosedEmbedding β := by
    refine ⟨isEmbedding_prodMkRight _,?_⟩
    convert (isClosed_singleton (x := (0 : I))).preimage (continuous_fst (Y := B × J m n)) using 1
    ext ⟨t,x⟩
    simp [β,eq_comm]
  have hc : IsClosedEmbedding γ := by
    have e : IsClosedEmbedding (fun b : B => (b,(∞ : J m n))) := by
      refine ⟨isEmbedding_prodMkLeft _,?_⟩
      convert (isClosed_singleton (x := (∞ : J m n))).preimage (continuous_snd (X := B)) using 1
      ext ⟨t,x⟩
      simp [eq_comm]
    exact IsClosedEmbedding.id.prodMap e
  have cont : Continuous (f ∘ r) := by
    rw [continuous_iff_isClosed]
    intro V hV
    have key : (f ∘ r) ⁻¹' V = r ⁻¹' (α '' (a ⁻¹' V) ∪ β '' (b ⁻¹' V) ∪ γ '' (c ∘ Prod.fst ⁻¹' V)) := by
      ext p
      change f (r p) ∈ V ↔ r p ∈ (α '' (a ⁻¹' V) ∪ β '' (b ⁻¹' V) ∪ γ '' (c ∘ Prod.fst ⁻¹' V))
      have h : (r p).1 = 0 ∨ (r p).2.1 ∈ range i ∨ (r p).2.2 = ∞ := Q.image p.1 p.2
      generalize he : r p = q at h ⊢
      rcases q with ⟨t,x,j⟩
      change t = 0 ∨ x ∈ range i ∨ j = ∞ at h
      constructor
      · intro e
        rcases h with rfl|⟨x,rfl⟩|rfl
        · exact .inl (.inr ⟨(x,j),by rw [fb] at e; exact e,rfl⟩)
        · exact .inl (.inl ⟨(t,x,j),by rw [fa] at e; exact e,rfl⟩)
        · exact .inr ⟨(t,x),by rw [fc] at e; exact e,rfl⟩
      · rintro ((⟨⟨s,y,k⟩,h',e⟩|⟨⟨y,k⟩,h',e⟩)|⟨⟨s,y⟩,h',e⟩)
        · rw [← e]; change f (_,i _,_) ∈ V; rw [fa]; exact h'
        · rw [← e]; change f (0,_,_) ∈ V; rw [fb]; exact h'
        · rw [← e]; change f (_,_,∞) ∈ V; rw [fc]; exact h'
    rw [key]
    exact ((ha.isClosedMap _ (hV.preimage a.continuous) |>.union
      (hb.isClosedMap _ (hV.preimage b.continuous))).union
      (hc.isClosedMap _ (hV.preimage (c.continuous.comp continuous_fst)))).preimage hr
  have fix (t : I) (x : B) (j : J m n) (h : x ∈ range i ∨ j = ∞) :
      r (t,x,j) = (t,x,j) := Prod.ext (Q.side t (x,j) h).2 (Q.side t (x,j) h).1
  refine ⟨⟨_,cont⟩,?_,?_,?_⟩
  · intro t x j
    exact (congrArg f (fix _ _ _ (.inl (mem_range_self _)))).trans (fa t x j)
  · intro x j
    have z : r (0,x,j) = (0,x,j) := Prod.ext
      (le_antisymm (Q.small _ _) (unitInterval.nonneg _)) (Q.zero _)
    exact (congrArg f z).trans (fb x j)
  · intro t x
    exact (congrArg f (fix _ _ _ (.inr rfl))).trans (fc t x)

open LevelModel Cofree
open private thinRealizationMap_closedCofibration from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_from_kification_id compactlyGenerated_kification
  weakHausdorff_kification compactlyGenerated_interval_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable {Z : BasedSpace.{u}} (w : C(I,Z)) (hw : w 0 = Z.point)

def paths : BasedSpace.{u} :=
  letI : TopologicalSpace C(I,Z) := compactlyGenerated.{u} C(I,Z)
  based C(I,Z) w

def path (x : paths w) : C(I,Z) := x

lemma path_cont : Continuous (path w) := @continuous_from_kification_id.{u} C(I,Z) _

lemma path_cg (hz : IsCGWH Z) : IsCGWH (paths w) := powerCG (K := I) hz

def start (hw : w 0 = Z.point) : BasedMap (paths w) Z :=
  ⟨⟨fun x => path w x 0,(path_cont w).eval_const _⟩,hw⟩

lemma path_curry {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (f : T → paths w) (h : Continuous (fun p : T × I => path w (f p.1) p.2)) :
    Continuous f :=
  @intoK.{u} T C(I,Z) _ ContinuousMap.compactOpen _ f
    (ContinuousMap.continuous_of_continuous_uncurry (f := fun x => path w (f x)) h)

open LevelSpec (orth)
lemma startLifts (hz : IsCGWH Z) (hw : w 0 = Z.point) (hi : ClosedCofibration i)
    [UCompactlyGeneratedSpace.{u} B] :
    HasLiftingProperty i (TopCat.ofHom (orth.map
      (Cofree.map n (path_cg w hz) hz (start w hw)) m).hom) := by
  constructor
  intro a b sq
  change A ⟶ TopCat.of (Cofree.space n m (paths w)) at a
  change B ⟶ TopCat.of (Cofree.space n m Z) at b
  let l : C(I × A × J m n,Z) := ⟨fun p => path w (Cofree.read (a p.2.1) p.2.2) p.1,
    ((path_cont w).comp (((Cofree.read_cont.comp a.hom.continuous).comp
      continuous_snd.fst).eval continuous_snd.snd)).eval continuous_fst⟩
  let r : C(B × J m n,Z) := ⟨fun p => Cofree.read (b p.1) p.2,
    ((Cofree.read_cont.comp b.hom.continuous).comp continuous_fst).eval continuous_snd⟩
  obtain ⟨d,ha,hb,hc⟩ := extendProduct hi l r w
    (fun x j => congrArg (fun z : Cofree.space n m Z => Cofree.read z j)
      (ConcreteCategory.congr_hom sq.w x))
    (fun t x => congrArg (fun z : paths w => path w z t) (a x).property)
    (fun x => (b x).property.trans hw.symm)
  let e (x : B) (j : J m n) : paths w :=
    (show C(I,Z) from ⟨fun t => d (t,x,j), by fun_prop⟩)
  have he : Continuous (fun p : B × J m n => e p.1 p.2) := by
    have := LevelModel.compactLeft (J m n) B
    have h : Continuous (fun p : J m n × B => e p.2 p.1) := by
      apply path_curry
      exact d.continuous.comp (continuous_snd.prodMk
        (continuous_fst.snd.prodMk continuous_fst.fst))
    exact h.comp continuous_swap
  let k : B → Cofree.space n m (paths w) := fun x =>
    (show Cofree.Raw n m (paths w) from
      ⟨⟨e x,he.comp (continuous_const.prodMk continuous_id)⟩,ContinuousMap.ext (fun t => hc t x)⟩)
  have hk : Continuous k := Cofree.curry k he
  refine ⟨⟨⟨TopCat.ofHom ⟨k,hk⟩,?_,?_⟩⟩⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (ContinuousMap.ext (fun j => ContinuousMap.ext (fun t => ha t x j)))
  · apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (ContinuousMap.ext (fun j => hb x j))

open P202.Cellular JointTopology JointGeometry.CWReplacement.Specs
lemma startTrivial (n : ℕ) (hz : IsCGWH Z) (hw : w 0 = Z.point) :
    PermutationSpec.trivial (U.map (Cofree.map n (path_cg w hz) hz (start w hw))) := by
  intro m k
  let T := SSet.toTop.obj Δ[k]
  let : CWStructure T := KTheoryFoundations.Topology.realizationCWStructure _
  have : UCompactlyGeneratedSpace.{u} T := JointTopology.Homotopy.C1_6.cwGenerated T
  exact (sSetTopAdj.hasLiftingProperty_iff ∂Δ[k].ι (TopCat.ofHom (orth.map
      (Cofree.map n (path_cg w hz) hz (start w hw)) m).hom)).mp
    (startLifts w hz hw (thinRealizationMap_closedCofibration ∂Δ[k].ι))

lemma hepOfRet (hi : IsClosedEmbedding i) (r : C(I × B,I × B))
    (h0 : ∀ x, r (0,x) = (0,x)) (hs : ∀ t x, r (t,i x) = (t,i x))
    (hr : ∀ p, (r p).1 = 0 ∨ (r p).2 ∈ range i) : HasHomotopyExtension i := by
  classical
  intro Y b g a
  let f (p : I × B) := if h : p.2 ∈ range i then a (p.1,h.choose) else b p.2
  have fa (t x) : f (t,i x) = a (t,x) := by
    have h : i x ∈ range i := mem_range_self _
    dsimp only [f]
    rw [dite_eq_left h,hi.injective h.choose_spec]
  have fb (x) : f (0,x) = b x := by
    by_cases h : x ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [fa,a.apply_zero]; rfl
    · simp only [f,dite_eq_right h]
  let α := fun p : I × A => (p.1,i p.2)
  let β := fun p : B => ((0 : I),p)
  have ha : IsClosedEmbedding α := IsClosedEmbedding.id.prodMap hi
  have hb : IsClosedEmbedding β := by
    refine ⟨isEmbedding_prodMkRight _,?_⟩
    convert (isClosed_singleton (x := (0 : I))).preimage (continuous_fst (Y := B)) using 1
    ext ⟨t,x⟩
    simp [β,eq_comm]
  have cont : Continuous (f ∘ r) := by
    rw [continuous_iff_isClosed]
    intro V hV
    have key : (f ∘ r) ⁻¹' V = r ⁻¹' (α '' (a ⁻¹' V) ∪ β '' (b ⁻¹' V)) := by
      ext p
      change f (r p) ∈ V ↔ r p ∈ (α '' (a ⁻¹' V) ∪ β '' (b ⁻¹' V))
      have h := hr p
      generalize he : r p = q at h ⊢
      rcases q with ⟨t,x⟩
      change t = 0 ∨ x ∈ range i at h
      constructor
      · intro e
        rcases h with rfl|⟨x,rfl⟩
        · exact .inr ⟨x,by rw [fb] at e; exact e,rfl⟩
        · exact .inl ⟨(t,x),by rw [fa] at e; exact e,rfl⟩
      · rintro (⟨⟨s,y⟩,h',e⟩|⟨y,h',e⟩)
        · rw [← e]; change f (_,i _) ∈ V; rw [fa]; exact h'
        · rw [← e]; change f (0,_) ∈ V; rw [fb]; exact h'
    rw [key]
    exact ((ha.isClosedMap _ (hV.preimage a.continuous)).union
      (hb.isClosedMap _ (hV.preimage b.continuous))).preimage r.continuous
  exact ⟨⟨fun x => f (r (1,x)),cont.comp (continuous_const.prodMk continuous_id)⟩,
    { toFun := f ∘ r
      continuous_toFun := cont
      map_zero_left := fun x => (congrArg f (h0 x)).trans (fb x)
      map_one_left := fun _ => rfl },fun t x => (congrArg f (hs t x)).trans (fa t x)⟩

lemma hepOfPaths {X Y : BasedSpace.{u}} (i : BasedMap X Y) (hx : IsCGWH X)
    (hy : IsCGWH Y) (hi : IsClosedEmbedding i)
    (hl : ∀ (V : BasedSpace.{u}) (_ : IsCGWH V) (v : C(I,V)) (hv : v 0 = V.point)
      (a : BasedMap X (paths v)) (b : BasedMap Y V),
      (∀ x, start v hv (a x) = b (i x)) →
      ∃ l : BasedMap Y (paths v), (∀ x, l (i x) = a x) ∧ ∀ x, start v hv (l x) = b x) :
    HasHomotopyExtension (TopCat.ofHom i.hom) := by
  let W : Set (I × Y) := {p | p.1 = 0 ∨ p.2 ∈ range i}
  let z : W := ⟨(0,Y.point),.inl rfl⟩
  let V : BasedSpace.{u} :=
    letI : TopologicalSpace W := compactlyGenerated.{u} W
    based W z
  have wh : WeakHausdorff.{u} W := by
    intro K a b
    have ca := continuous_subtype_val.comp a.continuous
    have cb := continuous_subtype_val.comp b.continuous
    convert (isClosed_eq ca.fst cb.fst).inter (hy.2 K ⟨_,ca.snd⟩ ⟨_,cb.snd⟩) using 1
    ext t
    exact ⟨fun e => ⟨congrArg (fun x : W => x.val.1) e,
      congrArg (fun x : W => x.val.2) e⟩, fun e => Subtype.ext (Prod.ext e.1 e.2)⟩
  have hV : IsCGWH V := ⟨@compactlyGenerated_kification.{u} W _,@weakHausdorff_kification.{u} W _ wh⟩
  have : UCompactlyGeneratedSpace.{u} X := hx.1
  have : UCompactlyGeneratedSpace.{u} Y := hy.1
  have : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
  let L : C(I × X,W) := ⟨fun p => ⟨(p.1,i p.2),.inr ⟨_,rfl⟩⟩,
    (continuous_fst.prodMk (i.hom.continuous.comp continuous_snd)).subtype_mk _⟩
  let D : C(I × X,V) := ⟨L,@intoK.{u} (I × X) W _ _ _ L L.continuous⟩
  let u (x : X) : C(I,V) := ⟨fun t => D (t,x),D.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  let v := u X.point
  have hv : v 0 = V.point := Subtype.ext (Prod.ext rfl i.point_eq)
  let a : BasedMap X (paths v) := ⟨⟨u,path_curry v u (D.continuous.comp continuous_swap)⟩,rfl⟩
  let F : C(Y,W) := ⟨fun x => ⟨(0,x),.inl rfl⟩,by fun_prop⟩
  let b : BasedMap Y V := ⟨⟨F,@intoK.{u} Y W _ _ _ F F.continuous⟩,rfl⟩
  obtain ⟨l,ha,hb⟩ := hl V hV v hv a b (fun x => rfl)
  let k : C(V,I × Y) := ⟨fun x => (show W from x).val,
    continuous_subtype_val.comp (@continuous_from_kification_id.{u} W _)⟩
  let r : C(I × Y,I × Y) := ⟨fun p => k (path v (l p.2) p.1),
    k.continuous.comp (((path_cont v).comp (l.hom.continuous.comp continuous_snd)).eval
      continuous_fst)⟩
  exact hepOfRet (i := TopCat.ofHom i.hom) hi r (fun x => congrArg k (hb x))
    (fun t x => congrArg (fun y => k (path v y t)) (ha x))
    (fun p => (show W from path v (l p.2) p.1).property)

theorem levelHEP {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
    (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj) :
    Top.LevelHEP P := by
  intro X Y f _ hf n
  apply hepOfPaths (orth.map (P.map f) n) ((P.obj X).property.convenient n)
    ((P.obj Y).property.convenient n) (Unions.prolongation_closedEmbedding adj kan _ hf n)
  intro V hV v hv a b e
  exact Cofree.lift adj hf (path_cg v hV) hV (start v hv) (startTrivial v n hV hv) a b e

end IndexGeometry.TOP05.PermutationUnit.Attachments.Extension

open CategoryTheory CategoryTheory.Limits Topology
open scoped unitInterval
namespace IndexGeometry.TOP05.PermutationUnit.Attachments.Excision
open JointFoundations.FND08 P202Specs.Topology KTheoryFoundations.RealizationPushoutSpec
open KTheoryFoundations.Topology.DoubleMappingCylinder
open private DoubleMappingCylinder.Relation Space
  DoubleMappingCylinder.left
  DoubleMappingCylinder.right
  middle
  middle_zero
  middle_one
  collapse
  collapse_inverse from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RealizationPushoutComparison
universe u
open JointTopology.Homotopy
open private weakEquivalence_of_homotopyInverse from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

lemma singTest {X Y : TopCat.{u}} (p : X ⟶ Y) (h : HasHomotopyInverse p.hom) :
    KanTest (Singular.map p) := by
  obtain ⟨q,⟨h⟩,⟨k⟩⟩ := h
  apply kanTestOfHomotopyEquivalence
  refine ⟨Singular.map (TopCat.ofHom q),?_,?_⟩
  · rw [← Singular.map_comp,← Singular.map_id X]
    exact .rel _ _ (singularHomotopy h)
  · rw [← Singular.map_comp,← Singular.map_id Y]
    exact .rel _ _ (singularHomotopy k)

lemma testWeak {P : SSet.{u}} {Y : TopCat.{u}} (p : P ⟶ Singular.obj Y)
    (h : KanTest p) : HPi.Spec.weakEquivalence (SSet.toTop.map p ≫ sSetTopAdj.counit.app Y).hom := by
  let q : SSet.toTop.obj P ⟶ Y := SSet.toTop.map p ≫ sSetTopAdj.counit.app Y
  let X := SSet.toTop.obj P
  have hq : KanTest (Singular.map q) := by
    apply (kanTestTwoOfThree _ _).2.1 (unitKanTest P)
    have e : sSetTopAdj.unit.app P ≫ Singular.map q = p := by
      change _ ≫ TopCat.toSSet.map (SSet.toTop.map p ≫ sSetTopAdj.counit.app Y) = p
      rw [Functor.map_comp,← Category.assoc]
      erw [← sSetTopAdj.unit.naturality p,Category.assoc,sSetTopAdj.right_triangle_components]
      simp
    rwa [e]
  have := singularKan X
  have := singularKan Y
  obtain ⟨g,hg,hg'⟩ := @kanTestDetect (Singular.obj X) (Singular.obj Y) (singularKan X) (singularKan Y) (Singular.map q) hq
  obtain ⟨u⟩ := realizationHomotopy hg
  obtain ⟨v⟩ := realizationHomotopy hg'
  rw [Realization.map_comp,Realization.map_id] at u v
  have inv : HasHomotopyInverse (SSet.toTop.map (Singular.map q)).hom :=
    ⟨(SSet.toTop.map g).hom,⟨u⟩,⟨v⟩⟩
  have h₁ := (KTheoryFoundations.Topology.whiteheadCompatibility _).mp (weakEquivalence_of_homotopyInverse _ inv)
  have h₂ := (Cellular.singularCounit.1 Y).2
  have he := Cellular.singularCounit.2 q
  exact (HWeakLaws.twoOfThree _ _).2.2 (Cellular.singularCounit.1 X).2
    (show HPi.Spec.weakEquivalence (sSetTopAdj.counit.app X ≫ q).hom from by
      rw [← he]
      exact (HWeakLaws.twoOfThree _ _).1 h₁ h₂)

variable {A B D : TopCat.{u}} (f : A ⟶ D) (i : A ⟶ B)
abbrev Cyl := Space f.hom i.hom
abbrev L := DoubleMappingCylinder.left f.hom i.hom
abbrev R := DoubleMappingCylinder.right f.hom i.hom
abbrev M := middle f.hom i.hom
def ht : C(Cyl f i,I) := ⟨Quot.lift (Sum.elim (fun _ => (0:I)) (Sum.elim (fun _ => 1) Prod.fst)) (by intro x y e; cases e <;> rfl), continuous_quot_lift _ (continuous_const.sumElim (continuous_const.sumElim continuous_fst))⟩
abbrev zone (s : Set I) := ht f i ⁻¹' s

lemma move {X Z : Type*} {P : X → Prop} {x y : X} (e : x = y) (a : P x → Z) (b : P y → Z)
    (h : ∀ hx hy, a hx = b hy) : e ▸ a = b := by
  subst y
  exact funext fun h' => h h' h'


open Set
lemma partOpen {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {s : Set I} {t : I} (g : t ∈ s → C(X,Z)) (V : Set Z) (hV : IsOpen V) :
    IsOpen {x | ∃ h, g h x ∈ V} := by
  by_cases h : t ∈ s
  · convert hV.preimage (g h).continuous using 1
    ext x; exact ⟨fun ⟨_,e⟩ => e,fun e => ⟨h,e⟩⟩
  · simp [h]

def restrict {Z : Type u} [TopologicalSpace Z] {s : Set I} (hs : IsOpen s)
    (l : (0 : I) ∈ s → C(D,Z)) (r : (1 : I) ∈ s → C(B,Z)) (m : C(I × A,Z))
    (hl : ∀ h a, m (0,a) = l h (f a)) (hr : ∀ h a, m (1,a) = r h (i a)) :
    C(zone f i s,Z) := by
  let g (x : Cyl f i) : ht f i x ∈ s → Z :=
    Quot.rec (motive := fun y : Cyl f i => ht f i y ∈ s → Z)
      (fun p => match p with
        | .inl d => fun h => l h d
        | .inr (.inl b) => fun h => r h b
        | .inr (.inr q) => fun _ => m q)
      (by
        intro a b e
        apply move (P := fun y => ht f i y ∈ s)
        cases e with
        | left x => exact fun _ h => hl h x
        | right x => exact fun _ h => hr h x) x
  refine ⟨fun x => g x.val x.property, continuous_def.mpr ?_⟩
  intro V hV
  let U : Set (Cyl f i) := {x | ∃ h, g x h ∈ V}
  have hu : IsOpen U := by
    apply ((isQuotientMap_quot_mk (r := DoubleMappingCylinder.Relation f.hom i.hom)).isCoinducing.isOpen_preimage).mp
    refine isOpen_sum_iff.mpr ⟨partOpen l V hV,isOpen_sum_iff.mpr ⟨partOpen r V hV,?_⟩⟩
    convert (hs.preimage (continuous_fst (Y := A))).inter (hV.preimage m.continuous) using 1
    ext x
    exact ⟨fun ⟨h,e⟩ => ⟨h,e⟩,fun e => ⟨e.1,e.2⟩⟩
  convert hu.preimage (continuous_subtype_val (p := fun x => x ∈ zone f i s)) using 1
  ext x
  exact ⟨fun e => ⟨x.property,e⟩,fun ⟨_,e⟩ => e⟩

def slide (a t s : I) := max (min a s) (min t (max a (unitInterval.symm s)))
lemma between (a t s : I) : min a t ≤ slide a t s ∧ slide a t s ≤ max a t := by
  unfold slide
  exact ⟨le_max_of_le_right (le_min (min_le_right _ _)
    ((min_le_left _ _).trans (le_max_left _ _))),
    max_le ((min_le_left _ _).trans (le_max_left _ _))
      ((min_le_left _ _).trans (le_max_right _ _))⟩
lemma slide0 (a t : I) : slide a t 0 = t := by
  simp only [unitInterval.symm_zero,slide, min_eq_right (show (0:I) ≤ a from a.property.1), max_eq_right (show a ≤ (1:I) from a.property.2),
    min_eq_left (show t ≤ (1:I) from t.property.2), max_eq_right (show (0:I) ≤ t from t.property.1)]
lemma slide1 (a t : I) : slide a t 1 = a := by
  simp only [unitInterval.symm_one,slide,min_eq_left (show a ≤ (1:I) from a.property.2),max_eq_left (show (0:I) ≤ a from a.property.1),
    max_eq_left (min_le_right t a)]

lemma retract {s : Set I} (hs : IsOpen s) (a : I) (_ha : a ∈ s)
    (h0 : (0 : I) ∈ s → a = 0) (h1 : (1 : I) ∈ s → a = 1)
    (stay : ∀ t ∈ s, ∀ u, slide a t u ∈ s)
    {X : TopCat.{u}} (p : C(zone f i s,X)) (j : C(X,zone f i s))
    (pj : ∀ x, p (j x) = x)
    (jl : ∀ d h, (j (p ⟨L f i d,h⟩)).val = L f i d)
    (jr : ∀ b h, (j (p ⟨R f i b,h⟩)).val = R f i b)
    (jm : ∀ t x h, (j (p ⟨M f i (t,x),h⟩)).val = M f i (a,x)) :
    HasHomotopyInverse p := by
  let l : C(D,C(I,Cyl f i)) := ⟨fun d => ContinuousMap.const _ (L f i d),by fun_prop⟩
  let r : C(B,C(I,Cyl f i)) := ⟨fun b => ContinuousMap.const _ (R f i b),by fun_prop⟩
  let m : C(I × A,C(I,Cyl f i)) := ContinuousMap.curry
    (⟨fun x => M f i (slide a x.1.1 x.2,x.1.2),by unfold slide; fun_prop⟩ :
      C((I × A) × I,Cyl f i))
  let H := restrict f i hs (fun _ => l) (fun _ => r) m (by
    intro h x; ext u
    change M f i (slide a 0 u,x) = L f i (f x)
    have e := between a 0 u
    rw [le_antisymm (by simpa [h0 h] using e.2 : slide a 0 u ≤ 0)
      (unitInterval.nonneg _)]
    exact middle_zero _ _ _) (by
    intro h x; ext u
    change M f i (slide a 1 u,x) = R f i (i x)
    have e := between a 1 u
    rw [le_antisymm (show slide a 1 u ≤ (1:I) from (slide a 1 u).property.2) (by simpa [h1 h] using e.1 : 1 ≤ slide a 1 u)]
    exact middle_one _ _ _)
  have mem (u : I) (x : zone f i s) : H x u ∈ zone f i s := by
    rcases x with ⟨x,h⟩
    induction x using Quot.ind with
    | _ x =>
      rcases x with d|b|⟨t,y⟩
      · exact h
      · exact h
      · exact stay t h u
  refine ⟨j,ContinuousMap.Homotopic.symm ⟨{
    toFun := fun q => ⟨H q.2 q.1,mem _ _⟩
    continuous_toFun := (((H.continuous.comp continuous_snd).eval continuous_fst)).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩,?_⟩
  · rintro ⟨x,h⟩
    apply Subtype.ext
    induction x using Quot.ind with
    | _ x =>
      rcases x with d|b|⟨t,y⟩
      · rfl
      · rfl
      · exact congrArg (fun z => M f i (z,y)) (slide0 a t)
  · rintro ⟨x,h⟩
    apply Subtype.ext
    induction x using Quot.ind with
    | _ x =>
      rcases x with d|b|⟨t,y⟩
      · exact (jl d h).symm
      · exact (jr b h).symm
      · exact (congrArg (fun z => M f i (z,y)) (slide1 a t)).trans (jm t y h).symm
  · rw [show p.comp j = ContinuousMap.id X from ContinuousMap.ext pj]

abbrev low : Set I := Iio 1
abbrev high : Set I := Ioi 0
abbrev mid : Set I := Ioo 0 1
abbrev U := zone f i low
abbrev V := zone f i high
abbrev W := zone f i mid

def pl : C(U f i,D) := restrict f i isOpen_Iio (fun _ => ContinuousMap.id _)
  (fun h => False.elim (lt_irrefl (1:I) h)) (f.hom.comp ⟨Prod.snd,continuous_snd⟩)
  (fun _ _ => rfl) (fun h => False.elim (lt_irrefl (1:I) h))
def pr : C(V f i,B) := restrict f i isOpen_Ioi (fun h => False.elim (lt_irrefl (0:I) h))
  (fun _ => ContinuousMap.id _) (i.hom.comp ⟨Prod.snd,continuous_snd⟩)
  (fun h => False.elim (lt_irrefl (0:I) h)) (fun _ _ => rfl)
def pm : C(W f i,A) := restrict f i isOpen_Ioo (fun h => False.elim (lt_irrefl _ h.1))
  (fun h => False.elim (lt_irrefl _ h.2)) ⟨Prod.snd,continuous_snd⟩
  (fun h => False.elim (lt_irrefl _ h.1)) (fun h => False.elim (lt_irrefl _ h.2))

lemma invL : HasHomotopyInverse (pl f i) := by
  let j : C(D,U f i) := ⟨fun d => ⟨L f i d,show (0:I) < 1 from zero_lt_one⟩,
    (L f i).continuous.subtype_mk _⟩
  exact retract f i isOpen_Iio 0 (show (0:I) < 1 from zero_lt_one) (fun _ => rfl)
    (fun h => False.elim (lt_irrefl (1:I) h))
    (fun t h u => lt_of_le_of_lt (between 0 t u).2 (max_lt zero_lt_one h))
    (X := D) (pl f i) j (fun _ => rfl) (fun _ _ => rfl)
    (fun _ h => False.elim (lt_irrefl (1:I) h)) (fun t x h => (middle_zero f.hom i.hom x).symm)

lemma invR : HasHomotopyInverse (pr f i) := by
  let j : C(B,V f i) := ⟨fun b => ⟨R f i b,show (0:I) < 1 from zero_lt_one⟩,
    (R f i).continuous.subtype_mk _⟩
  exact retract f i isOpen_Ioi 1 (show (0:I) < 1 from zero_lt_one) (fun h => False.elim (lt_irrefl (0:I) h))
    (fun _ => rfl)
    (fun t h u => lt_of_lt_of_le (lt_min zero_lt_one h) (between 1 t u).1)
    (X := B) (pr f i) j (fun _ => rfl)
    (fun _ h => False.elim (lt_irrefl (0:I) h)) (fun _ _ => rfl)
    (fun t x h => (middle_one f.hom i.hom x).symm)

lemma invM : HasHomotopyInverse (pm f i) := by
  let a : I := ⟨1/2,by norm_num⟩
  have ha : a ∈ mid := by
    change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1
    norm_num
  let j : C(A,W f i) := ⟨fun x => ⟨M f i (a,x),ha⟩,
    ((M f i).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  exact retract f i isOpen_Ioo a ha (fun h => False.elim (lt_irrefl _ h.1))
    (fun h => False.elim (lt_irrefl _ h.2))
    (fun t h u => ⟨lt_of_lt_of_le (lt_min ha.1 h.1) (between a t u).1,
      lt_of_le_of_lt (between a t u).2 (max_lt ha.2 h.2)⟩)
    (X := A) (pm f i) j (fun _ => rfl)
    (fun _ h => False.elim (lt_irrefl (0:I) h.1))
    (fun _ h => False.elim (lt_irrefl (1:I) h.2)) (fun _ _ _ => rfl)

abbrev incl {T : Type u} [TopologicalSpace T] (s : Set T) : TopCat.of s ⟶ TopCat.of T :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def wl : TopCat.of (W f i) ⟶ TopCat.of (U f i) :=
  TopCat.ofHom ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtype_val.subtype_mk _⟩
def wr : TopCat.of (W f i) ⟶ TopCat.of (V f i) :=
  TopCat.ofHom ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩

lemma facL : wl f i ≫ TopCat.ofHom (pl f i) = TopCat.ofHom (pm f i) ≫ f := by
  apply ConcreteCategory.hom_ext
  rintro ⟨x,h⟩
  induction x using Quot.ind with
  | _ x =>
    rcases x with d|b|x
    · exact False.elim (lt_irrefl (0:I) h.1)
    · exact False.elim (lt_irrefl (1:I) h.2)
    · rfl

lemma facR : wr f i ≫ TopCat.ofHom (pr f i) = TopCat.ofHom (pm f i) ≫ i := by
  apply ConcreteCategory.hom_ext
  rintro ⟨x,h⟩
  induction x using Quot.ind with
  | _ x =>
    rcases x with d|b|x
    · exact False.elim (lt_irrefl (0:I) h.1)
    · exact False.elim (lt_irrefl (1:I) h.2)
    · rfl

lemma colL : incl (U f i) ≫ TopCat.ofHom (collapse f i) =
    TopCat.ofHom (pl f i) ≫ pushout.inl f i := by
  apply ConcreteCategory.hom_ext
  rintro ⟨x,h⟩
  induction x using Quot.ind with
  | _ x =>
    rcases x with d|b|x
    · rfl
    · exact False.elim (lt_irrefl (1:I) h)
    · rfl

lemma colR : incl (V f i) ≫ TopCat.ofHom (collapse f i) =
    TopCat.ofHom (pr f i) ≫ pushout.inr f i := by
  apply ConcreteCategory.hom_ext
  rintro ⟨x,h⟩
  induction x using Quot.ind with
  | _ x =>
    rcases x with d|b|x
    · exact False.elim (lt_irrefl (0:I) h)
    · rfl
    · exact ConcreteCategory.congr_hom (pushout.condition (f := f) (g := i)) x.2

set_option maxHeartbeats 800000 in
theorem comparisonTest {Y : TopCat.{u}} {l : D ⟶ Y} {r : B ⟶ Y} (po : IsPushout f i l r)
    (hi : ClosedCofibration i) {P : SSet.{u}} {a : Singular.obj D ⟶ P} {b : Singular.obj B ⟶ P}
    (ps : IsPushout (Singular.map f) (Singular.map i) a b)
    (p : P ⟶ Singular.obj Y) (ha : a ≫ p = Singular.map l) (hb : b ≫ p = Singular.map r) :
    KanTest p := by
  have hw : IsEmbedding (wr f i) := IsEmbedding.of_comp (wr f i).hom.continuous
    (incl (V f i)).hom.continuous (show IsEmbedding (fun x : W f i => x.val) from .subtypeVal)
  have inter (x : V f i) (e : (incl (V f i)) x ∈ range (incl (U f i))) :
      x ∈ range (wr f i) := by
    obtain ⟨y,hy⟩ := e
    change y.val = x.val at hy
    exact ⟨⟨x.val,x.property,show x.val ∈ U f i from hy ▸ y.property⟩,rfl⟩
  have cover (x : Cyl f i) : x ∈ range (incl (U f i)) ∨ x ∈ range (incl (V f i)) := by
    rcases lt_or_ge (ht f i x) 1 with h|h
    · exact .inl ⟨⟨x,h⟩,rfl⟩
    · exact .inr ⟨⟨x,lt_of_lt_of_le zero_lt_one h⟩,rfl⟩
  obtain ⟨S,u,v,c,hS,hu,hv,hc⟩ := CellProof.cover (incl (U f i)) (incl (V f i))
    (wl f i) (wr f i) (isOpen_Iio.preimage (ht f i).continuous).isOpenEmbedding_subtypeVal
    (isOpen_Ioi.preimage (ht f i).continuous).isOpenEmbedding_subtypeVal hw rfl inter cover
  let x := Singular.map (TopCat.ofHom (pl f i))
  let y := Singular.map (TopCat.ofHom (pr f i))
  let z := Singular.map (TopCat.ofHom (pm f i))
  have ex : Singular.map (wl f i) ≫ x = z ≫ Singular.map f := by
    unfold x z
    rw [← Singular.map_comp,facL,Singular.map_comp]
  have ey : Singular.map (wr f i) ≫ y = z ≫ Singular.map i := by
    unfold y z
    rw [← Singular.map_comp,facR,Singular.map_comp]
  let k := hS.desc (x ≫ a) (y ≫ b) (by
    rw [← Category.assoc,ex,Category.assoc,ps.w,← Category.assoc,← ey,Category.assoc])
  have ku : u ≫ k = x ≫ a := hS.inl_desc _ _ _
  have kv : v ≫ k = y ≫ b := hS.inr_desc _ _ _
  have := CellProof.sMono (wr f i) hw.injective
  have := CellProof.sMono i hi.1.injective
  have hk := kanTestPushout hS ps x y z k ex ey ku kv
    (singTest _ (invL f i)) (singTest _ (invR f i)) (singTest _ (invM f i))
  let d := TopCat.ofHom (collapse f i) ≫ po.isoPushout.inv
  have hd : HasHomotopyInverse d.hom := by
    apply P202.Topology.homotopyInverse_comp _ _ (collapse_inverse f i hi.2)
    refine ⟨po.isoPushout.hom.hom,?_,?_⟩
    · change (po.isoPushout.inv ≫ po.isoPushout.hom).hom.Homotopic _
      rw [Iso.inv_hom_id]; exact .refl _
    · change (po.isoPushout.hom ≫ po.isoPushout.inv).hom.Homotopic _
      rw [Iso.hom_inv_id]; exact .refl _
  apply (kanTestTwoOfThree _ _).2.1 hk
  have eq : k ≫ p = c ≫ Singular.map d := by
    apply hS.hom_ext
    · rw [← Category.assoc,ku,Category.assoc,ha,← Category.assoc,hu]
      unfold x d
      rw [← Singular.map_comp,← Singular.map_comp,← Category.assoc,colL,Category.assoc,
        po.inl_isoPushout_inv]
    · rw [← Category.assoc,kv,Category.assoc,hb,← Category.assoc,hv]
      unfold y d
      rw [← Singular.map_comp,← Singular.map_comp,← Category.assoc,colR,Category.assoc,
        po.inr_isoPushout_inv]
  rw [eq]
  exact (kanTestTwoOfThree _ _).1 hc (singTest d hd)

end IndexGeometry.TOP05.PermutationUnit.Attachments.Excision

namespace IndexGeometry.TOP05.PermutationUnit
open Attachments PermutationSpec PermutationUnitSpec ConvolutionSpec
universe u
set_option maxHeartbeats 800000 in
theorem attachmentUnit : PermutationAttachmentUnitSpec.attachmentUnit.{u} := by
  intro P adj kan hp F a hc hs hr
  apply attachmentOfComparison F a hr adj kan hp
  intro X hf hx _ _
  apply (Top.comparison_iff X).mpr
  intro n
  apply Excision.testWeak ((evaluate n).map (comparison (P := P) X))
  refine Excision.comparisonTest _ _ (Top.prolonged adj kan n X hf).flip
    ⟨Unions.prolongation_closedEmbedding adj kan _ hf n,Extension.levelHEP adj kan _ hx hf n⟩
    (((targetSquare (P := P) X).po.map (evaluate n)).flip) _ ?_ ?_
  · erw [← Functor.map_comp,pushout.inr_desc]; rfl
  · erw [← Functor.map_comp,pushout.inl_desc]; rfl

end IndexGeometry.TOP05.PermutationUnit
