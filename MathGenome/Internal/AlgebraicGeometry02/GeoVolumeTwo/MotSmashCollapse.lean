import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashCollapse
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashDistribute
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashDistribute
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashCollapse
open MotCompact Mot Motivic Pointed SSet SSet.HomotopyCategory
open MotMappingCore MotMappingCore.Pointwise Mot.MappingUniversal MotMappingPointwise
open MotMappingCore.Pointwise.Comparison

variable {C D : SSet.{u+1}} {t : Vertex C}
abbrev forgetHo (t : Vertex C) := mapHomotopyCategory (Pointed.forget t)

abbrev push (F : C ⟶ D) {x y : Vertex C} (f : mk x ⟶ mk y) :
    mk (F.app _ x) ⟶ mk (F.app _ y) := (mapHomotopyCategory F).map f

lemma push_comp (F : C ⟶ D) {x y z : Vertex C} (f : mk x ⟶ mk y) (g : mk y ⟶ mk z) :
    push F (f ≫ g) = push F f ≫ push F g := (mapHomotopyCategory F).map_comp f g

lemma push_id (F : C ⟶ D) (x : Vertex C) :
    push F (𝟙 (mk x)) = 𝟙 _ := (mapHomotopyCategory F).map_id _

lemma push_push [C.Quasicategory] {B : SSet.{u+1}} (F : C ⟶ D) (G : D ⟶ B)
    {x y : Vertex C} (f : mk x ⟶ mk y) :
    push G (push F f) = push (F ≫ G) f := by
  obtain ⟨e,rfl⟩ := representative f
  rfl

section
variable [C.Quasicategory]
lemma components (x y : Vertex (C ⊗ C)) :
    Function.Bijective (fun f : mk x ⟶ mk y => (push (fst C C) f,push (snd C C) f)) := by
  have : (C ⊗ C).Quasicategory := productQuasi
  constructor
  · intro a b h
    obtain ⟨e,rfl⟩ := representative a
    obtain ⟨g,rfl⟩ := representative b
    have sub (p : C ⊗ C ⟶ C) (k : push p (homMk e) = push p (homMk g)) :
        Nonempty ((e.map p).CompStruct (.id _) (g.map p)) :=
      triangle _ _ _ (by rw [homMk_id,Category.comp_id]; exact k)
    obtain ⟨l⟩ := sub (fst C C) (congrArg Prod.fst h)
    obtain ⟨r⟩ := sub (snd C C) (congrArg Prod.snd h)
    have m : e.CompStruct (.id _) g := ⟨(l.simplex,r.simplex),Prod.ext l.d₂ r.d₂,
      Prod.ext l.d₀ r.d₀,Prod.ext l.d₁ r.d₁⟩
    have eq := homMk_comp_homMk m
    erw [homMk_id,Category.comp_id] at eq; exact eq
  · rintro ⟨a,b⟩
    obtain ⟨e,rfl⟩ := representative a
    obtain ⟨g,rfl⟩ := representative b
    exact ⟨homMk (show Edge x y from ⟨(e.edge,g.edge),Prod.ext e.src_eq g.src_eq,
      Prod.ext e.tgt_eq g.tgt_eq⟩),rfl⟩
end
def IsPair {x y P : Vertex C} (r : mk P ⟶ mk x) (s : mk P ⟶ mk y) : Prop :=
  ∀ (d : Vertex C) (f : mk d ⟶ mk x) (g : mk d ⟶ mk y),
    ∃! h : mk d ⟶ mk P, h ≫ r = f ∧ h ≫ s = g

def IsSum {x y P : Vertex C} (r : mk x ⟶ mk P) (s : mk y ⟶ mk P) : Prop :=
  ∀ (d : Vertex C) (f : mk x ⟶ mk d) (g : mk y ⟶ mk d),
    ∃! h : mk P ⟶ mk d, r ≫ h = f ∧ s ≫ h = g


lemma uniqueHom [C.Quasicategory] {x y : Vertex C} (h : Contractible (mappingSpace x y)) :
    ∃! _f : mk x ⟶ mk y, True := by
  obtain ⟨a,_⟩ := obtainArrow h
  let v := a.app (Opposite.op ⦋0⦌) PUnit.unit
  refine ⟨homMk (edge v),trivial,?_⟩
  intro f _
  obtain ⟨c,rfl⟩ := fullClass f
  obtain ⟨b,rfl⟩ := π₀.mk_surjective c
  obtain ⟨d,s,r⟩ := connect h (SSet.const b) (SSet.const v)
  exact congrArg classOf (arrowComponent d s r)

/-- Passing from the universal mapping-space comparison to a bijection on morphisms. -/
lemma initialHom [C.Quasicategory] [D.Quasicategory] {R : D ⟶ C}
    {x : Vertex C} (c : Vertex (paths (SSet.const x) R)) (hi : Initial c)
    {v : Vertex D} (hv : foot c = v) (e : Edge x (R.app _ v))
    (he : e.edge = readSimplex (SSet.const (bar c))) (y : Vertex D) :
    Function.Bijective (fun f : mk v ⟶ mk y => homMk e ≫ (mapHomotopyCategory R).map f) := by
  subst v
  have h := col x R y c hi
  unfold fiberAt inc at h
  rw [constVertex] at h
  obtain ⟨p,d,hp,h2,h0,h1⟩ := h
  apply homBijection p hp
  intro b
  rw [mapHomotopyCategory_map_homMk]
  apply homMk_comp_homMk
  refine ⟨readSimplex (SSet.const b ≫ d),?_,?_,?_⟩
  · change C.δ 2 _ = _
    rw [readFace,Category.assoc,h2,comp_const]; exact he.symm
  · change C.δ 0 _ = _
    rw [readFace,Category.assoc,h0,← Category.assoc,readAct,SSet.const_comp]; rfl
  · change C.δ 1 _ = _
    rw [readFace,Category.assoc,h1,← Category.assoc,SSet.const_comp,SSet.const_comp]; rfl
lemma adjHom [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (h : Adj L R) (x : Vertex C) :
    ∃ u : mk x ⟶ mk (R.app _ (L.app _ x)), ∀ y : Vertex D,
      Function.Bijective (fun f : mk (L.app _ x) ⟶ mk y => u ≫ (mapHomotopyCategory R).map f) := by
  obtain ⟨_,_,_,a⟩ := h
  obtain ⟨c,hc,_,hi⟩ := a x
  suffices ∀ d : Vertex D, foot c = d →
      ∃ u : mk x ⟶ mk (R.app _ d), ∀ y : Vertex D,
        Function.Bijective (fun f : mk d ⟶ mk y => u ≫ (mapHomotopyCategory R).map f) from
    this _ hc
  rintro _ rfl
  have s := (barEnds c pt).1
  have r := (barEnds c pt).2
  rw [comp_const] at s
  rw [const_comp (g := R)] at r
  refine ⟨homMk (edgeOf _ s r),?_⟩
  exact initialHom c hi rfl _ rfl

section
variable [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}

lemma rightPair (h : Adj L R) {x y P : Vertex D}
    {r : mk P ⟶ mk x} {s : mk P ⟶ mk y} (hp : IsPair r s) :
    IsPair (x := R.app _ x) (y := R.app _ y) (P := R.app _ P)
      ((mapHomotopyCategory R).map r) ((mapHomotopyCategory R).map s) := by
  intro d f g
  obtain ⟨u,hu⟩ := adjHom h d
  obtain ⟨a,rfl⟩ := (hu x).surjective f
  obtain ⟨b,rfl⟩ := (hu y).surjective g
  obtain ⟨c,⟨hc,kc⟩,uniq⟩ := hp _ a b
  refine ⟨u ≫ (mapHomotopyCategory R).map c, ⟨?_,?_⟩,?_⟩
  · dsimp; erw [Category.assoc,← CategoryTheory.Functor.map_comp,hc]
  · dsimp; erw [Category.assoc,← CategoryTheory.Functor.map_comp,kc]
  · rintro v ⟨e,k⟩
    obtain ⟨w,rfl⟩ := (hu P).surjective v
    have : w = c := uniq w ⟨(hu x).injective (by dsimp; erw [CategoryTheory.Functor.map_comp,← Category.assoc]; exact e),
      (hu y).injective (by dsimp; erw [CategoryTheory.Functor.map_comp,← Category.assoc]; exact k)⟩
    rw [this]; rfl

lemma rightTerminal (h : Adj L R) {z : Vertex D} (hz : Terminal z) (x : Vertex C) :
    ∃! _f : mk x ⟶ mk (R.app _ z), True := by
  obtain ⟨u,hu⟩ := adjHom h x
  obtain ⟨a,_,ha⟩ := uniqueHom (hz (L.app _ x))
  refine ⟨u ≫ (mapHomotopyCategory R).map a,trivial,?_⟩
  intro f _
  obtain ⟨b,rfl⟩ := (hu z).surjective f
  rw [ha b trivial]; rfl

end

def pointEdge (x : Vertex (Under t)) : Edge t (U x) :=
  edgeOf (SSet.const x.val.2)
    ((barEnds x pt).1.trans (comp_const _ _))
    ((barEnds x pt).2.trans (Category.comp_id _))

abbrev point (x : Vertex (Under t)) := homMk (pointEdge x)
lemma pointed (x : Vertex (Under t)) : Basepoint x (point x) := ⟨pointEdge x,rfl,rfl⟩

lemma readMono {n : ℕ} : Function.Injective (readSimplex (C := C) (n := n)) := by
  intro a b h
  exact uncurry_injective ((cancel_epi (ρ_ _).inv).mp (SSet.yonedaEquiv.injective h))

def code {n : ℕ} (a : C _⦋n⦌) : pt ⟶ Mapping Δ[n] C :=
  curry ((ρ_ _).hom ≫ SSet.yonedaEquiv.symm a)

lemma decode {n : ℕ} (a : C _⦋n⦌) : readSimplex (code a) = a := by
  rw [readSimplex,code,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]

lemma codeEnds {x y : Vertex C} (e : Edge x y) :
    code e.edge ≫ src C = SSet.const x ∧ code e.edge ≫ tgt C = SSet.const y := by
  have aux (i : Fin 2) : code e.edge ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
    let a := code e.edge ≫ evalAt C 1 i
    have eq : a = SSet.const (a.app _ PUnit.unit) := by
      rw [← SSet.const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
    have h := readEnd _ _ i eq
    rw [decode] at h
    exact eq.trans (congrArg SSet.const h.symm)
  exact ⟨(aux 0).trans (congrArg SSet.const e.src_eq),(aux 1).trans (congrArg SSet.const e.tgt_eq)⟩

/-- A square in the arrow category gives a commuting square of homotopy classes. -/
lemma pointNat [C.Quasicategory] {x y : Vertex (Under t)} (f : mk x ⟶ mk y) :
    point x ≫ (forgetHo t).map f = point y := by
  have : (Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨e,rfl⟩ := representative f
  let d := code e.edge
  let w := d ≫ act (sectionMap t)
  have l : C.δ 2 (readSimplex (Square.tri w 0)) = (pointEdge x).edge := by
    rw [readFace,Square.bottom,src,ev,(codeEnds e).1,const_comp]; rfl
  have r : C.δ 0 (readSimplex (Square.tri w 0)) = (e.map (Pointed.forget t)).edge := by
    rw [readFace,Square.right,(arrSides d).2,readAct,readAct,decode]; rfl
  have s : C.δ 2 (readSimplex (Square.tri w 1)) = (Edge.id t).edge := by
    rw [readFace,Square.left,(arrSides d).1]
    have iden : (d ≫ act (base _ _)) ≫ act (SSet.const t) = ident t := by
      apply uncurry_injective
      rw [act,uncurry_natural_right,comp_const,ident,uncurry_curry]
    rw [iden,readIdent]; rfl
  have k : C.δ 0 (readSimplex (Square.tri w 1)) = (pointEdge y).edge := by
    rw [readFace,Square.top,tgt,ev,(codeEnds e).2,const_comp]; rfl
  let a := readSimplex (Square.tri w 0)
  let b : Edge t (U y) := ⟨C.δ 1 a,
    (δ_comp_δ_apply (i := 1) (j := 1) (by decide) a).symm.trans
      ((congrArg (C.δ 1) l).trans (pointEdge x).src_eq),
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) a).trans
      ((congrArg (C.δ 0) r).trans (e.map (Pointed.forget t)).tgt_eq)⟩
  have m : C.δ 1 (readSimplex (Square.tri w 1)) = b.edge := by
    change _ = C.δ 1 (readSimplex (Square.tri w 0))
    rw [readFace,readFace,Square.seam]
  have q := homMk_comp_homMk (show (Edge.id t).CompStruct (pointEdge y) b from ⟨_,s,k,m⟩)
  rw [homMk_id,Category.id_comp] at q
  erw [mapHomotopyCategory_map_homMk,point,point,q]
  exact homMk_comp_homMk (show (pointEdge x).CompStruct (e.map _) b from ⟨a,l,r,rfl⟩)

/-- Realize the given triangle and glue it to a degenerate triangle at the point. -/
lemma liftPoint [C.Quasicategory] {x y : Vertex (Under t)} (f : mk (U x) ⟶ mk (U y))
    (h : point x ≫ f = point y) :
    ∃ g : mk x ⟶ mk y, (forgetHo t).map g = f := by
  obtain ⟨e,rfl⟩ := representative f
  obtain ⟨a⟩ := triangle (pointEdge x) e (pointEdge y) h
  let m := code a.simplex
  have d2 : m ≫ edgeRestriction C 2 = SSet.const x.val.2 := by
    apply readMono; unfold m; rw [← readFace,decode]; exact a.d₂
  have d1 : m ≫ edgeRestriction C 1 = SSet.const y.val.2 := by
    apply readMono; unfold m; rw [← readFace,decode]; exact a.d₁
  have d0 : m ≫ edgeRestriction C 0 = code e.edge := by
    apply readMono; unfold m; rw [← readFace,decode,decode]; exact a.d₀
  let r : pt ⟶ Arr C := SSet.const y.val.2
  obtain ⟨w,l,k⟩ := Square.glue m (deg 0 r) (d1.trans (degId 0 r 1 (.inr rfl)).symm)
  have s : w ≫ act (src C) = code e.edge ≫ act (SSet.const t) := by
    rw [← Square.left,k]
    exact degConst 0 r _ t 2 ((barEnds y pt).1.trans (comp_const _ _)) (.inl ⟨rfl,rfl⟩)
  have u : w ≫ act (tgt C) = code e.edge ≫ act (𝟙 C) := by
    rw [← Square.right,l,d0,act,CategoryTheory.Functor.map_id,Category.comp_id]
  obtain ⟨p,hp,hw⟩ := bundle (code e.edge) w s u
  have ps : p ≫ src _ = SSet.const x := by
    apply over_ext
    · change (p ≫ evalAt _ 1 0) ≫ base _ _ = _
      erw [← ev,hp,(codeEnds e).1,const_comp]; rfl
    · change (p ≫ evalAt _ 1 0) ≫ leg _ _ = _
      erw [← ev,hw,← Square.bottom,l,d2,const_comp]; rfl
  have pe : p ≫ tgt _ = SSet.const y := by
    apply over_ext
    · change (p ≫ evalAt _ 1 1) ≫ base _ _ = _
      erw [← ev,hp,(codeEnds e).2,const_comp]; rfl
    · change (p ≫ evalAt _ 1 1) ≫ leg _ _ = _
      erw [← ev,hw,← Square.top,k,degId 0 r 0 (.inl rfl),const_comp]; rfl
  refine ⟨homMk (edgeOf p ps pe),?_⟩
  erw [mapHomotopyCategory_map_homMk]
  apply congrArg homMk
  ext
  exact (readAct p (Pointed.forget t)).symm.trans ((congrArg readSimplex hp).trans (decode _))
def FreeAt (y : Vertex (Under t)) (u : mk t ⟶ mk (U y)) : Prop :=
  ∀ d : Vertex (Under t), Function.Bijective
    (fun f : mk y ⟶ mk d => u ≫ (forgetHo t).map f)

/-- Test each possible first component by making it the pointing of the target. -/
lemma freeSum [C.Quasicategory] {y : Vertex (Under t)} {u : mk t ⟶ mk (U y)}
    (hu : FreeAt y u) : IsSum (point y) u := by
  intro d a b
  obtain ⟨e,rfl⟩ := representative a
  let z : Vertex (Under t) := ⟨(d,(code e.edge).app _ PUnit.unit),by
    apply Prod.ext
    · exact congrArg (fun f : pt ⟶ C => f.app _ PUnit.unit) (codeEnds e).1.symm
    · exact (show (SSet.const (X := pt) d).app _ PUnit.unit = d by simp).symm.trans
        (congrArg (fun f : pt ⟶ C => f.app _ PUnit.unit) (codeEnds e).2.symm)⟩
  have eq : point z = homMk e := by
    apply congrArg homMk
    ext
    change readSimplex (SSet.const ((code e.edge).app _ PUnit.unit)) = _
    rw [← SSet.const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,decode]
    rfl
  obtain ⟨g,hg⟩ := (hu z).surjective b
  refine ⟨(forgetHo t).map g,⟨(pointNat g).trans eq,hg⟩,?_⟩
  rintro f ⟨hf,hb⟩
  obtain ⟨k,rfl⟩ := liftPoint (y := z) f (hf.trans eq.symm)
  exact congrArg (forgetHo t).map ((hu z).injective (hb.trans hg.symm))

/-- The two maps into the product obtained by fixing the second coordinate are coproduct inclusions. -/
def TwoCopies (C : SSet.{u+1}) : Prop :=
  ∀ (t X Y P : Vertex C) (v u : mk t ⟶ mk Y) (r : mk P ⟶ mk X) (s : mk P ⟶ mk Y),
    Terminal t → IsSum v u → IsPair r s →
    ∀ (d : mk X ⟶ mk t) (i j : mk X ⟶ mk P),
      i ≫ r = 𝟙 _ → i ≫ s = d ≫ v → j ≫ r = 𝟙 _ → j ≫ s = d ≫ u → IsSum i j

/-- For endomorphisms factoring through zero, the underlying equality suffices. -/
def DetectZero (t : Vertex C) : Prop :=
  ∀ (x z : Vertex (Under t)), Initial z → Terminal z →
    ∀ (f : mk x ⟶ mk x) (b : mk x ⟶ mk z) (r : mk z ⟶ mk x),
      (forgetHo t).map f = (forgetHo t).map (b ≫ r) → f = b ≫ r

lemma pairExt {x y P d : Vertex C} {r : mk P ⟶ mk x} {s : mk P ⟶ mk y}
    (h : IsPair r s) {a b : mk d ⟶ mk P}
    (hr : a ≫ r = b ≫ r) (hs : a ≫ s = b ≫ s) : a = b :=
  (h d _ _).unique ⟨hr,hs⟩ ⟨rfl,rfl⟩

lemma sumExt {x y P d : Vertex C} {r : mk x ⟶ mk P} {s : mk y ⟶ mk P}
    (h : IsSum r s) {a b : mk P ⟶ mk d}
    (hr : r ≫ a = r ≫ b) (hs : s ≫ a = s ≫ b) : a = b :=
  (h d _ _).unique ⟨hr,hs⟩ ⟨rfl,rfl⟩

set_option maxHeartbeats 800000 in
lemma assemble [C.Quasicategory] (ht : Terminal t)
    (term : ∀ d : Vertex C, ∃! _f : mk d ⟶ mk t, True)
    (copies : TwoCopies C) (null : DetectZero t)
    {x y z w P : Vertex (Under t)} {a : Edge w P} {b : Edge w z}
    (hi : Initial z) (hz : Terminal z)
    (zero : ∀ d : Vertex C, ∃! _f : mk d ⟶ mk (U z), True)
    {u : mk t ⟶ mk (U y)} (hu : FreeAt y u)
    (prod : ∀ (r : mk P ⟶ mk x) (s : mk P ⟶ mk y), IsPair r s →
      IsPair (P := U P) (x := U x) (y := U y) ((forgetHo t).map r) ((forgetHo t).map s))
    (h : Matrix x y z w P a b) : Collapse x z w P a b := by
  obtain ⟨i,j,r,s,hw,hp,hr,hs,l,m,ei,ej⟩ := h
  let F := forgetHo t
  obtain ⟨d,_,_⟩ := term (U x)
  have dt : point x ≫ d = 𝟙 _ := (term t).unique trivial trivial
  have zmap {v q : Vertex (Under t)} (f : mk v ⟶ mk z) (g : mk z ⟶ mk q)
      (c : mk (U v) ⟶ mk t) : F.map (f ≫ g) = c ≫ point q := by
    have eq : F.map f = c ≫ point z := (zero (U v)).unique trivial trivial
    erw [F.map_comp,eq,Category.assoc,pointNat]
    rfl
  have hP := prod r s hp
  let I : mk (U x) ⟶ mk (U P) := F.map (i ≫ homMk a)
  have ir : I ≫ F.map r = 𝟙 _ := by
    unfold I; erw [← F.map_comp,Category.assoc,hr,F.map_id]
    rfl
  have is' : I ≫ F.map s = d ≫ point y := by
    unfold I; erw [← F.map_comp,Category.assoc,ei,← Category.assoc]
    exact zmap _ _ d
  obtain ⟨J,⟨jr,js⟩,_⟩ := hP (U x) (𝟙 _) (d ≫ u)
  have sum := copies _ _ _ _ _ _ _ _ ht (freeSum hu) hP d I J ir is' jr js
  obtain ⟨L,⟨il,jl⟩,_⟩ := sum (U x) (d ≫ point x) (𝟙 _)
  have ptL : point P ≫ L = point x := by
    have e : point x ≫ I = point P := pointNat _
    erw [← e,Category.assoc,il,← Category.assoc,dt,Category.id_comp]
  obtain ⟨g,hg⟩ := liftPoint L ptL
  have base : point x ≫ J = u ≫ F.map (j ≫ homMk a) := by
    apply pairExt hP
    · erw [Category.assoc,jr,Category.comp_id,Category.assoc,← F.map_comp,Category.assoc,ej,
        ← Category.assoc]
      obtain ⟨c,_,_⟩ := term (U y)
      erw [zmap _ _ c,← Category.assoc,show u ≫ c = 𝟙 _ from (term t).unique trivial trivial,
        Category.id_comp]
    · erw [Category.assoc,js,← Category.assoc,dt,Category.id_comp,Category.assoc,
        ← F.map_comp,Category.assoc,hs,F.map_id,Category.comp_id]
  refine ⟨g,l,?_,J,u ≫ F.map j,point x,pointed x,?_,?_⟩
  · apply sumExt (r := i) (s := j) hw
    · erw [← Category.assoc i (homMk b)]
      apply null x z hi hz
      erw [← Category.assoc i (homMk a),CategoryTheory.Functor.map_comp,hg]
      exact il.trans (zmap _ _ d).symm
    · apply (hu x).injective
      change u ≫ F.map (j ≫ homMk a ≫ g) = u ≫ F.map (j ≫ homMk b ≫ l)
      erw [← Category.assoc j (homMk a),F.map_comp,hg,← Category.assoc,← base,
        Category.assoc,jl,Category.comp_id,← Category.assoc j (homMk b)]
      obtain ⟨c,_,_⟩ := term (U y)
      erw [zmap _ _ c,← Category.assoc,show u ≫ c = 𝟙 _ from (term t).unique trivial trivial,
        Category.id_comp]
  · erw [hg]; exact jl
  · erw [base,F.map_comp,Category.assoc]
    erw [mapHomotopyCategory_map_homMk]
    rfl

open Prism
/- A triangle with specified first and long edge lifts to the undercategory.
This is the two-dimensional case of HTT 2.4.7.11 at fixed source. -/
set_option maxHeartbeats 700000 in
lemma underTriangle [C.Quasicategory] {x y z : Vertex (Under t)}
    (e : Edge x y) (g : Edge x z) (b : C _⦋2⦌)
    (b2 : C.δ 2 b = (e.map (Pointed.forget t)).edge)
    (b1 : C.δ 1 b = (g.map (Pointed.forget t)).edge) :
    ∃ f : mk y ⟶ mk z, homMk e ≫ f = homMk g := by
  let E := e.edge.val.2
  let G := g.edge.val.2
  have a : C.δ 2 (side G 0) = C.δ 2 (side E 0) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [leftEdge,leftEdge,show (Arr C).δ 1 G = (Arr C).δ 1 E from
      congrArg (fun v => v.val.2) (g.src_eq.trans e.src_eq.symm)]
  have start {v : Vertex (Under t)} (p : Edge x v) :
      C.δ 2 (side p.edge.val.2 1) = C.σ 0 t := by
    rw [eval0]
    exact (congrArg Prod.fst p.edge.property.symm).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op t) (Subsingleton.elim _ _))
  have good : Good (C.δ 2 (side E 1)) := (start e).symm ▸ goodConstant C t
  have : InnerFibration (toUnit C) := (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨p,p0,p2,p3,_⟩ := lift31 (toUnit C) PUnit.unit b (side G 0) (side E 0)
    (by rw [eval1]; exact b1.trans (congrArg Prod.snd g.edge.property)) (by rw [eval1]; exact b2.trans (congrArg Prod.snd e.edge.property)) a rfl rfl rfl
  have dd212 (x : C _⦋2⦌) : C.δ 1 (C.δ 2 x) = C.δ 1 (C.δ 1 x) := δ_comp_δ_apply (i := 1) (j := 1) (by decide) x
  have dd312 : C.δ 1 (C.δ 2 p) = C.δ 1 (C.δ 1 p) := δ_comp_δ_apply (i := 1) (j := 1) (by decide) p
  have dd313 : C.δ 1 (C.δ 3 p) = C.δ 2 (C.δ 1 p) := δ_comp_δ_apply (i := 1) (j := 2) (by decide) p
  obtain ⟨d,d2,d1⟩ := outerTwo (g := C.δ 1 (side G 1)) good (by
    rw [dd212,← diag G,← diag E,← dd212,← dd212 (side E 0),a])
  obtain ⟨q,q1,q2,q3⟩ := outerThree (C.δ 1 p) d (side E 1)
    (by rw [← dd312,p2,diag,d1]) (by rw [← dd313,p3,diag]) d2 good
  let c := (SSet.const (X := C) t).app _ b
  have cd (i : Fin 3) : C.δ i c = C.σ 0 t := by
    unfold c; rw [← SSet.δ_naturality_apply]
    exact
      congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op t) (Subsingleton.elim _ _)
  obtain ⟨r,r1,r2,r3⟩ := outerThree (side G 1) d c d1.symm
    ((start g).trans (cd 1).symm) (d2.trans ((start e).trans (cd 2).symm))
    (by rw [cd]; exact goodConstant C t)
  let v := ![p,q,r]
  have h : Compatible v := ⟨q1.symm,q2.trans r2.symm⟩
  let A := SSet.yonedaEquiv (curry (glue v h))
  have he : un A = glue v h := by rw [un]; unfold A; rw [Equiv.symm_apply_apply,uncurry_curry]
  have endpoint (i : Fin 2) (j : Fin 4) (k : Fin 3)
      (eq : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[2] : SSet.{u+1})) =
        stdSimplex.δ j ≫ piece k) :
      (evalAt C 1 i).app _ A = C.δ j (v k) := by
    change (Mot.MappingCore.evaluate C (stdSimplex.obj₀Equiv.symm i)).app _ A = _
    apply SSet.yonedaEquiv.symm.injective
    rw [evaluate_un,he,eq,Category.assoc,glue_piece,stdSimplex.δ_comp_yonedaEquiv_symm]
  let T : (Under t) _⦋2⦌ := ⟨(b,A),by
    apply Prod.ext
    · exact (endpoint 0 3 2 (by apply SSet.yonedaEquiv.injective
                                apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide)).trans r3 |>.symm
    · exact (endpoint 1 0 0 (by apply SSet.yonedaEquiv.injective
                                apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide)).trans p0 |>.symm⟩
  have te : (Under t).δ 2 T = e.edge := by
    apply Subtype.ext; refine Prod.ext b2 ?_
    change (Arr C).δ 2 A = E
    apply un_inj
    rw [un_face,he]
    apply square_ext
    · rw [glue_restrict v h 0 2 0 3,show C.δ 3 (v 0) = side E 0 from p3,side,Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
    · rw [glue_restrict v h 1 2 1 3,show C.δ 3 (v 1) = side E 1 from q3,side,Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  have tg : (Under t).δ 1 T = g.edge := by
    apply Subtype.ext; refine Prod.ext b1 ?_
    change (Arr C).δ 1 A = G
    apply un_inj
    rw [un_face,he]
    apply square_ext
    · rw [glue_restrict v h 0 1 0 2,show C.δ 2 (v 0) = side G 0 from p2,side,Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
    · rw [glue_restrict v h 1 1 2 1,show C.δ 1 (v 2) = side G 1 from r1,side,Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  let f : Edge y z := ⟨(Under t).δ 0 T,
    (δ_comp_δ_apply (i := 0) (j := 1) (by decide) T).symm.trans
      ((congrArg ((Under t).δ 0) te).trans e.tgt_eq),
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) T).symm.trans
      ((congrArg ((Under t).δ 0) tg).trans g.tgt_eq)⟩
  exact ⟨homMk f,homMk_comp_homMk (show e.CompStruct f g from ⟨T,te,rfl,tg⟩)⟩

/-- Lift the triangle through the zero object. Initiality identifies its new outgoing edge. -/
lemma detect [C.Quasicategory]
    (unique : ∀ {v w : Vertex (Under t)}, Contractible (mappingSpace v w) →
      ∃! _f : mk v ⟶ mk w, True) : DetectZero t := by
  intro x z hi _ f b r h
  have : (Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨e,rfl⟩ := representative b
  obtain ⟨g,rfl⟩ := representative f
  obtain ⟨a,rfl⟩ := representative r
  erw [CategoryTheory.Functor.map_comp,mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk] at h
  obtain ⟨m⟩ := triangle _ _ _ h.symm
  obtain ⟨k,hk⟩ := underTriangle e g m.simplex m.d₂ m.d₁
  rw [← hk,(unique (hi x)).unique (y₁ := k) (y₂ := homMk a) trivial trivial]
  rfl

def unitEdge {L : C ⟶ D} {R : D ⟶ C} (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 C) (r : η ≫ tgt C = L ≫ R) (x : Vertex C) :
    Edge x (R.app _ (L.app _ x)) :=
  edgeOf (SSet.const x ≫ η) (by rw [Category.assoc,s,Category.comp_id])
    (by rw [Category.assoc,r,const_comp]; rfl)

lemma unitNat [C.Quasicategory] {L : C ⟶ D} {R : D ⟶ C} (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 C) (r : η ≫ tgt C = L ≫ R) {x y : Vertex C} (f : mk x ⟶ mk y) :
    homMk (unitEdge η s r x) ≫ push R (push L f) = f ≫ homMk (unitEdge η s r y) := by
  obtain ⟨e,rfl⟩ := representative f
  let w := code e.edge ≫ act η
  let a := readSimplex (Square.tri w 0)
  let b := readSimplex (Square.tri w 1)
  have a2 : C.δ 2 a = (unitEdge η s r x).edge := by
    unfold a w; rw [readFace,Square.bottom,src,ev,(codeEnds e).1]; rfl
  have a0 : C.δ 0 a = ((e.map L).map R).edge := by
    unfold a w; rw [readFace,Square.right,act,act,Category.assoc,
      ← CategoryTheory.Functor.map_comp,r,readAct,decode]; rfl
  have b2 : C.δ 2 b = e.edge := by
    unfold b w; rw [readFace,Square.left,act,act,Category.assoc,
      ← CategoryTheory.Functor.map_comp,s,CategoryTheory.Functor.map_id,Category.comp_id,decode]
  have b0 : C.δ 0 b = (unitEdge η s r y).edge := by
    unfold b w; rw [readFace,Square.top,tgt,ev,(codeEnds e).2]; rfl
  let g : Edge x (R.app _ (L.app _ y)) := ⟨C.δ 1 a,
    (δ_comp_δ_apply (i := 1) (j := 1) (by decide) a).symm.trans
      ((congrArg (C.δ 1) a2).trans (unitEdge η s r x).src_eq),
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) a).trans
      ((congrArg (C.δ 0) a0).trans ((e.map L).map R).tgt_eq)⟩
  have m : C.δ 1 b = g.edge := by
    change C.δ 1 b = C.δ 1 a
    unfold b a; rw [readFace,readFace,Square.seam]
  exact (homMk_comp_homMk (show (unitEdge η s r x).CompStruct ((e.map L).map R) g from
    ⟨a,a2,a0,rfl⟩)).trans (homMk_comp_homMk (show e.CompStruct (unitEdge η s r y) g from
    ⟨b,b2,b0,m⟩)).symm

/-- Naturality of the unit gives universal counits in the homotopy category. -/
lemma counits [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (h : Adj L R) :
    ∃ ε : ∀ y : Vertex D, mk (L.app _ (R.app _ y)) ⟶ mk y,
      (∀ (y : Vertex D) (x : Vertex C), Function.Bijective
        (fun f : mk x ⟶ mk (R.app _ y) => push L f ≫ ε y)) ∧
      ∀ (v w : Vertex D) (f : mk v ⟶ mk w), push L (push R f) ≫ ε w = ε v ≫ f := by
  obtain ⟨η,s,r,k⟩ := h
  let u := fun x => homMk (unitEdge η s r x)
  have bij (x : Vertex C) (y : Vertex D) : Function.Bijective
      (fun f : mk (L.app _ x) ⟶ mk y => u x ≫ push R f) := by
    obtain ⟨c,a,b,hc⟩ := k x
    apply initialHom c hc a
    change readSimplex (SSet.const x ≫ η) = _
    rw [const_comp,← b]
  choose ε he using fun y : Vertex D => (bij (R.app _ y) y).surjective (𝟙 _)
  have law (y : Vertex D) (x : Vertex C) (f : mk x ⟶ mk (R.app _ y)) :
      u x ≫ push R (push L f ≫ ε y) = f := by
    have n : u x ≫ push R (push L f) = f ≫ u _ := unitNat η s r f
    have m : u _ ≫ push R (ε y) = 𝟙 _ := he y
    rw [push_comp,← Category.assoc,n,Category.assoc,m,Category.comp_id]
  refine ⟨ε,?_,?_⟩
  · intro y x
    exact (Function.Bijective.of_comp_iff' (bij x y) _).mp
      (show Function.Bijective _ from (by
        convert Function.bijective_id using 1
        funext f; exact law y x f))
  · intro v w f
    apply (bij _ _).injective
    change u _ ≫ push R (push L (push R f) ≫ ε w) = u _ ≫ push R (ε v ≫ f)
    have m : u _ ≫ push R (ε v) = 𝟙 _ := he v
    rw [law,push_comp,← Category.assoc,m,Category.id_comp]

abbrev diag (C : SSet.{u+1}) := lift (𝟙 C) (𝟙 C)
abbrev fixLeft (x : Vertex C) := lift (SSet.const x) (𝟙 C)

lemma diagPush [C.Quasicategory] {x y : Vertex C} (f : mk x ⟶ mk y) :
    push (fst C C) (push (diag C) f) = f ∧ push (snd C C) (push (diag C) f) = f := by
  obtain ⟨e,rfl⟩ := representative f
  exact ⟨rfl,rfl⟩

abbrev fixed (z : Vertex C) := (SSet.const (X := C) z).app _ z
lemma partialPush [C.Quasicategory] (z : Vertex C) {x y : Vertex C} (f : mk x ⟶ mk y) :
    push (fst C C) (push (fixLeft z) f) = 𝟙 (mk (fixed z)) ∧
    push (snd C C) (push (fixLeft z) f) = f := by
  obtain ⟨e,rfl⟩ := representative f
  refine ⟨?_,rfl⟩
  have k : ((e.map (fixLeft z)).map (fst C C)).edge = (Edge.id (fixed z)).edge := by
    change (SSet.const (X := C) z).app _ (C.σ 0 z) = C.σ 0 ((SSet.const (X := C) z).app _ z)
    exact SSet.σ_naturality_apply _ _ _
  have w : ((e.map (fixLeft z)).map (fst C C)) = Edge.id (fixed z) := by ext; exact k
  exact (congrArg homMk w).trans (homMk_id _)

set_option maxHeartbeats 600000 in
lemma products [C.Quasicategory] {m : C ⊗ C ⟶ C} (h : Adj (diag C) m) (x : Vertex C) :
    let F := fixLeft x ≫ m
    ∃ (r : ∀ y : Vertex C, mk (F.app _ y) ⟶ mk (fixed x))
      (s : ∀ y : Vertex C, mk (F.app _ y) ⟶ mk y),
      (∀ y, IsPair (r y) (s y)) ∧
      ∀ (y z : Vertex C) (f : mk y ⟶ mk z), push F f ≫ r z = r y ∧
        push F f ≫ s z = s y ≫ f := by
  have : (C ⊗ C).Quasicategory := productQuasi
  obtain ⟨ε,b,n⟩ := counits h
  let G := fixLeft x
  let e := fun y : Vertex C => ε (G.app _ y)
  refine ⟨fun y => push (fst C C) (e y),fun y => push (snd C C) (e y),?_,?_⟩
  · intro y d f g
    let Y := G.app _ y
    let D := (diag C).app _ d
    obtain ⟨k,hk⟩ := (components D Y).surjective (f,g)
    obtain ⟨a,ha⟩ := (b Y d).surjective k
    have eq (q : mk d ⟶ mk (m.app _ Y)) :
        (push (fst C C) (push (diag C) q ≫ e y), push (snd C C) (push (diag C) q ≫ e y)) =
        (q ≫ push (fst C C) (e y),q ≫ push (snd C C) (e y)) := by
      rw [push_comp,push_comp,(diagPush q).1,(diagPush q).2]
      rfl
    have l : push (diag C) a ≫ e y = k := ha
    refine ⟨a,?_,?_⟩
    · have w := eq a
      rw [l] at w
      exact Prod.mk.inj (w.symm.trans hk)
    · rintro c ⟨hc,kc⟩
      apply (b Y d).injective
      apply (components D Y).injective
      exact (eq c).trans ((Prod.ext hc kc).trans (hk.symm.trans (congrArg
        (fun j => (push (fst C C) j,push (snd C C) j)) l.symm)))
  · intro y z f
    have eq := n _ _ (push G f)
    have a := congrArg (push (fst C C)) eq
    have c := congrArg (push (snd C C)) eq
    erw [push_comp,push_comp,(diagPush _).1,(partialPush x f).1,Category.comp_id,
      push_push] at a
    erw [push_comp,push_comp,(diagPush _).2,(partialPush x f).2,push_push] at c
    exact ⟨a,c⟩

abbrev two : SSet.{u+1} := (CategoryTheory.Functor.const _).obj (ULift.{u+1} Bool)
def atBit (b : Bool) : Vertex two.{u} := ⟨b⟩

lemma twoSmall : Small.{u} two.{u}.N := by
  apply MotYoneda.smallN
  intro m
  change Small.{u} (ULift.{u+1} Bool)
  infer_instance

abbrev evB (C : SSet.{u+1}) (b : Bool) := Mot.MappingCore.evaluate C (atBit b)
abbrev both (C : SSet.{u+1}) := lift (evB C false) (evB C true)

def merge (C : SSet.{u+1}) : two ⊗ (C ⊗ C) ⟶ C where
  app m := ↾fun x => if x.1.down then x.2.2 else x.2.1
  naturality := by
    intro m n i
    ext x
    change (if x.1.down then C.map i x.2.2 else C.map i x.2.1) =
      C.map i (if x.1.down then x.2.2 else x.2.1)
    split <;> rfl

lemma evalEq {A : SSet.{u+1}} (f : A ⟶ Mapping two C) (b : Bool) :
    f ≫ evB C b = lift (SSet.const (atBit b)) (𝟙 A) ≫ uncurry f := by
  have h := uncurry_natural_left f (𝟙 (Mapping two C))
  rw [Category.comp_id] at h
  rw [h]; rfl

lemma bothInv (C : SSet.{u+1}) : curry (merge C) ≫ both C = 𝟙 _ := by
  rw [both,comp_lift,evalEq,evalEq,uncurry_curry]
  rfl

lemma invBoth (C : SSet.{u+1}) : both C ≫ curry (merge C) = 𝟙 _ := by
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry]
  ext m x
  rcases x with ⟨⟨b⟩,x⟩
  cases b <;> rfl

lemma bothDiag (C : SSet.{u+1}) :
    diagonal two C ≫ both C = lift (𝟙 _) (𝟙 _) := by
  rw [both,comp_lift,evalEq,evalEq,diagonal,uncurry_curry]; rfl

lemma bothPost (F : C ⟶ D) :
    (ihom two).map F ≫ both D = both C ≫ (F ⊗ₘ F) := by
  have h := uncurry_natural_right (𝟙 (Mapping two C)) F
  rw [Category.id_comp] at h
  rw [both,comp_lift,evalEq,evalEq,h]
  rfl

lemma bothBij (x y : Vertex (Mapping two C)) :
    Function.Bijective (push (both C) (x := x) (y := y)) := by
  let e : Mapping two C ≅ C ⊗ C := ⟨both C,curry (merge C),invBoth C,bothInv C⟩
  let d := Cat.equivOfIso (SSet.hoFunctor.mapIso e)
  exact ⟨d.functor.map_injective (X := mk x) (Y := mk y),d.functor.map_surjective (X := mk x) (Y := mk y)⟩

def universal {B : SSet.{u+1}} (R : C ⟶ B) {x : Vertex B} {v : Vertex C}
    (e : Edge x (R.app _ v)) : Prop :=
  ∀ y : Vertex C, Function.Bijective (fun f : mk v ⟶ mk y => homMk e ≫ push R f)

lemma univMap [C.Quasicategory] {B : SSet.{u+1}} [B.Quasicategory]
    (R : C ⟶ B) {x : Vertex B} {v : Vertex C} (e : Edge x (R.app _ v))
    (h : universal R e) (E : B ⟶ D)
    (he : ∀ x y : Vertex B, Function.Bijective (push E (x := x) (y := y)))
    (S : C ⟶ D) (hs : R ≫ E = S) {w : Vertex D} (hw : E.app _ x = w) :
    ∃ a : Edge w (S.app _ v), a.edge = E.app _ e.edge ∧ universal S a := by
  subst S w
  refine ⟨e.map E,rfl,?_⟩
  intro y
  have k := (he x (R.app _ y)).comp (h y)
  convert k using 1 <;> try rfl
  funext f
  exact (show push E (homMk e ≫ push R f) = homMk (e.map E) ≫ push (R ≫ E) f from by
    rw [push_comp,push_push]; rfl).symm

/-- Evaluate the universal arrow of a binary cocone at both indices. -/
lemma binaryLeg [C.Quasicategory] {f : two ⟶ C} (c : Vertex (cocones f))
    (hc : IsColimit f c) (x : Vertex C) (hx : (both C).app _ (Named f) = (x,x)) :
    ∃ e : Edge (X := C ⊗ C) (x,x) (apex f c,apex f c),
      e.edge = (both C).app _ (simplex c.val.2) ∧ universal (v := apex f c) (diag C) e := by
  have hh : fixedDiagram f = SSet.const (X := C) (Named f) := (constName C f).symm
  suffices ∀ (g : C ⟶ Mapping two C) (p : Vertex (paths g (diagonal two C))),
      Initial p → g = SSet.const (Named f) →
      ∃ e : Edge (X := C ⊗ C) (x,x) (p.val.1,p.val.1),
        e.edge = (both C).app _ (simplex p.val.2) ∧ universal (v := p.val.1) (diag C) e from
    this _ c hc hh
  rintro _ p hp rfl
  have l := (barEnds p pt).1
  have r := (barEnds p pt).2
  rw [comp_const] at l
  rw [const_comp (g := diagonal two C)] at r
  let a := edgeOf _ l r
  exact univMap (diagonal two C) a (initialHom p hp rfl a rfl)
    (both C) bothBij (diag C) (bothDiag C) hx

lemma universalSum [C.Quasicategory] {x y : Vertex C}
    {e : Edge (X := C ⊗ C) (x,x) (y,y)} (h : universal (v := y) (diag C) e) :
    IsSum (x := x) (y := x) (P := y)
      (homMk (e.map (fst C C))) (homMk (e.map (snd C C))) := by
  intro d a b
  have k := (components (C := C) (x,x) (d,d)).comp (h d)
  have eq (f : mk y ⟶ mk d) :
      (push (fst C C) (homMk e ≫ push (diag C) f),
       push (snd C C) (homMk e ≫ push (diag C) f)) =
      (homMk (e.map (fst C C)) ≫ f, homMk (e.map (snd C C)) ≫ f) := by
    erw [push_comp,push_comp]
    obtain ⟨v,rfl⟩ := representative f
    rfl
  obtain ⟨f,hf⟩ := k.surjective (a,b)
  refine ⟨f,Prod.mk.inj ((eq f).symm.trans hf),?_⟩
  rintro g ⟨l,r⟩
  exact k.injective ((eq g).trans ((Prod.ext l r).trans hf.symm))

set_option maxHeartbeats 800000 in
lemma imageSum [C.Quasicategory] (F : C ⟶ C) (h : Relations.Preserves.{u+1,u} F)
    (hc : HasSmallColimits.{u+1,u} C) (x : Vertex C) :
    ∃ (y : Vertex C) (a b : mk x ⟶ mk y), IsSum a b ∧ IsSum (push F a) (push F b) := by
  let f := SSet.const (X := two) x
  obtain ⟨c,q⟩ := hc two twoSmall f
  have eval (z : Vertex C) : (both C).app _ (Named (SSet.const z)) = (z,z) := by
    apply Prod.ext
    · change (evB C false).app _ (Named (SSet.const z)) = z
      rw [evB,evaluateNamed,constZero]
    · change (evB C true).app _ (Named (SSet.const z)) = z
      rw [evB,evaluateNamed,constZero]
  obtain ⟨e,he,ue⟩ := binaryLeg c q x (eval x)
  have q' := (imageCocone_iff f F c).mp (h _ twoSmall f c q)
  obtain ⟨d,hd,ud⟩ := binaryLeg _ q' (F.app _ x) (by unfold f; rw [const_comp]; exact eval _)
  let G := (ihom two).map F
  have arrow : d.edge = (F ⊗ₘ F).app _ e.edge := by
    rw [hd,he]
    have r : simplex ((mapCocone f F).app _ c).val.2 = G.app _ (simplex c.val.2) := by
      have p := readAct (SSet.const c.val.2) G
      rw [const_comp] at p
      exact p
    rw [r]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (bothPost F) _) _
  have w : d = e.map (F ⊗ₘ F) := by ext; exact arrow
  refine ⟨_,_,_,universalSum ue,?_⟩
  rw [w] at ud
  exact universalSum ud

lemma moveSum {A B X Y : Vertex C} {a b : mk A ⟶ mk X} {i j : mk B ⟶ mk Y}
    (h : IsSum a b) (e : mk A ≅ mk B) (l : mk X ≅ mk Y)
    (hi : a ≫ l.hom = e.hom ≫ i) (hj : b ≫ l.hom = e.hom ≫ j) :
    IsSum i j := by
  intro d f g
  obtain ⟨p,⟨q,r⟩,k⟩ := h d (e.hom ≫ f) (e.hom ≫ g)
  refine ⟨l.inv ≫ p,⟨?_,?_⟩,?_⟩
  · apply (cancel_epi e.hom).mp
    rw [← Category.assoc,← hi,Category.assoc,Iso.hom_inv_id_assoc,q]
  · apply (cancel_epi e.hom).mp
    rw [← Category.assoc,← hj,Category.assoc,Iso.hom_inv_id_assoc,r]
  · rintro w ⟨u,v⟩
    apply (cancel_epi l.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact k _ ⟨by rw [← Category.assoc,hi,Category.assoc,u],
      by rw [← Category.assoc,hj,Category.assoc,v]⟩

lemma preserveSum [C.Quasicategory] (F : C ⟶ C) (h : Relations.Preserves.{u+1,u} F)
    (hc : HasSmallColimits.{u+1,u} C) {x y : Vertex C} {i j : mk x ⟶ mk y}
    (q : IsSum i j) : IsSum (push F i) (push F j) := by
  obtain ⟨z,a,b,s,g⟩ := imageSum F h hc x
  obtain ⟨l,⟨la,lb⟩,_⟩ := s y i j
  obtain ⟨m,⟨mi,mj⟩,_⟩ := q z a b
  let e : mk z ≅ mk y := ⟨l,m,
    sumExt s (by rw [← Category.assoc,la,mi,Category.comp_id])
      (by rw [← Category.assoc,lb,mj,Category.comp_id]),
    sumExt q (by rw [← Category.assoc,mi,la,Category.comp_id])
      (by rw [← Category.assoc,mj,lb,Category.comp_id])⟩
  apply moveSum g (Iso.refl _) ((mapHomotopyCategory F).mapIso e)
  · change push F a ≫ push F l = 𝟙 _ ≫ push F i
    rw [← push_comp,la,Category.id_comp]
  · change push F b ≫ push F l = 𝟙 _ ≫ push F j
    rw [← push_comp,lb,Category.id_comp]

lemma pairIso {A B X Y : Vertex C} {a : mk X ⟶ mk A} {b : mk X ⟶ mk B}
    {i : mk Y ⟶ mk A} {j : mk Y ⟶ mk B} (h : IsPair a b) (k : IsPair i j) :
    ∃ e : mk X ≅ mk Y, e.hom ≫ i = a ∧ e.hom ≫ j = b := by
  obtain ⟨p,⟨u,v⟩,_⟩ := k X a b
  obtain ⟨q,⟨s,t⟩,_⟩ := h Y i j
  exact ⟨⟨p,q,pairExt h (by rw [Category.assoc,s,u,Category.id_comp])
    (by rw [Category.assoc,t,v,Category.id_comp]),
    pairExt k (by rw [Category.assoc,u,s,Category.id_comp])
      (by rw [Category.assoc,v,t,Category.id_comp])⟩,u,v⟩

/-- Transport the preserved binary coproduct along the product comparisons at the terminal object and its free pointing. -/
lemma splitCopies [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (h : MotSmashDistribute.Cartesian C) : TwoCopies C := by
  intro t X Y P v u r s ht sum hp d i j ir is' jr js
  obtain ⟨m,hm,sep,_⟩ := h
  let F := fixLeft X ≫ m
  have hF : Relations.Preserves.{u+1,u} F := (sep X).1
  have hs := preserveSum F hF hc sum
  have p : ∃ (a : ∀ y : Vertex C, mk (F.app _ y) ⟶ mk X)
      (b : ∀ y : Vertex C, mk (F.app _ y) ⟶ mk y),
      (∀ y, IsPair (a y) (b y)) ∧
      ∀ (y z : Vertex C) (f : mk y ⟶ mk z), push F f ≫ a z = a y ∧
        push F f ≫ b z = b y ≫ f := by
    have w := products hm X
    dsimp only at w
    rw [show fixed X = X from constZero X X] at w
    exact w
  obtain ⟨a,b,k,n⟩ := p
  have unit : IsPair (𝟙 (mk X)) d := by
    intro D f g
    exact ⟨f,⟨Category.comp_id _,(uniqueHom (ht _)).unique trivial trivial⟩,
      fun q hq => (Category.comp_id q).symm.trans hq.1⟩
  obtain ⟨e,ea,eb⟩ := pairIso (k t) unit
  obtain ⟨l,la,lb⟩ := pairIso (k Y) hp
  apply moveSum hs e l
  · apply pairExt hp
    · rw [Category.assoc,la,(n _ _ v).1,Category.assoc,ir,ea]
    · rw [Category.assoc,lb,(n _ _ v).2,Category.assoc,is',← Category.assoc,eb]
  · apply pairExt hp
    · rw [Category.assoc,la,(n _ _ u).1,Category.assoc,jr,ea]
    · rw [Category.assoc,lb,(n _ _ u).2,Category.assoc,js,← Category.assoc,eb]

/-- The construction is an input of the conclusion. Only cartesian distributivity is needed as a conditional premise. -/
theorem collapse_conditional (cart : MotSmashDistribute.Expected.cartesian.{u}) :
    Expected.collapse.{u} := by
  intro k _ M p t x z w P a b hi hz mat
  have : (H M).Quasicategory := M.line.generated.1.1.choose_spec.1
  have : (Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨u,hu⟩ := adjHom p.pointing t
  exact assemble p.reflected (fun d => uniqueHom (p.reflected d))
    (splitCopies M.line.generated.1.2 (cart p)) (detect (fun h => uniqueHom h))
    hi hz (rightTerminal p.pointing hz) (u := u) hu (fun _ _ h => rightPair p.pointing h) mat

end GeoVolumeTwo.MotSmashCollapse

universe v8_closure_1d1ba162e8534ab9_u0
theorem _root_.«GeoVolumeTwo».«MotSmashCollapse».«collapse» : _root_.«GeoVolumeTwo».«MotSmashCollapse».«Expected».«collapse».{v8_closure_1d1ba162e8534ab9_u0} :=
  @_root_.«GeoVolumeTwo».«MotSmashCollapse».«collapse_conditional».{v8_closure_1d1ba162e8534ab9_u0} (@_root_.«GeoVolumeTwo».«MotSmashDistribute».«cartesian».{v8_closure_1d1ba162e8534ab9_u0})
