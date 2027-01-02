import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GInterpret
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GUnivalence
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.IdToEquiv
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CircleRules

open CategoryTheory
universe u
namespace PC2D1.FND04.D03_08
open GContext GCodes GInterpret TheoryT TheoryT.Syntax TheoryT.Judgment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {G H : Context.{u+1}} {κ : Cardinal.{u}} {h : κ.IsInaccessible}
variable {A B : Ty κ G} {ρ : Env κ G} {a b f : Expr}

abbrev Obj (A : Ty κ G) (x : G) := (cats A.fam).obj x
structure Disc (A : Ty κ G) : Prop where
  sep : ∀ x {s t : Obj A x}, (s ⟶ t) → s = t
  thin : ∀ x, Quiver.IsThin (Obj A x)

theorem small (X : Codes κ G) : Disc (.small X) :=
  ⟨fun _ _ _ f => Discrete.ext f.1, fun x => (GUnivalence.decoded (X.obj x)).thin⟩

theorem Disc.sub (d : Disc A) (r : H ⥤ G) : Disc (A.sub r) := by
  cases A <;> exact ⟨fun x => d.sep (r.obj x),fun x => d.thin (r.obj x)⟩

abbrev P (A : Ty κ G) : A.ext ⥤ G := proj A.fam
abbrev K (A B : Ty κ G) := B.sub (P A)
abbrev Arr (h : κ.IsInaccessible) (A B : Ty κ G) := piTy (model h) A (K A B)

theorem wk {v} (d : Eval (model h) ρ a v) (B : Ty κ G) :
    Eval (model h) (bind ρ B) (up 1 a) (v.sub (P B)) :=
  allStable d (P B) [⟨_,generic B⟩]

variable {C : A.Dep}
def prodObj (h : κ.IsInaccessible) (A : Ty κ G) (C : A.Dep) (x : G) :
    Obj (piTy (model h) A C) x ≃ Section (GProducts.Fib C.fam x) := by
  cases A <;> cases C
  · exact Equiv.refl _
  · exact Equiv.refl _
  · exact Equiv.refl _
  · rename_i X Y
    exact (productLabels h X Y x).disc.symm

def sumObj (h : κ.IsInaccessible) (A : Ty κ G) (C : A.Dep) (x : G) :
    Obj (sumTy (model h) A C) x ≃ Σ i : Obj A x, Obj C ⟨x,i⟩ := by
  let e : Ext (GSums.vert A.fam C.fam x) ≃ Σ i : Obj A x, Obj C ⟨x,i⟩ :=
    ⟨fun z => ⟨z.base,z.fiber⟩,fun z => ⟨z.1,z.2⟩,fun _ => rfl,fun _ => rfl⟩
  cases A <;> cases C
  · exact e
  · exact e
  · exact e
  · rename_i X Y
    exact (sigmaLabels h X Y x).disc.symm.trans e

def piObj (h : κ.IsInaccessible) (d : Disc A) (e : Disc C) (x : G) :
    Obj (piTy (model h) A C) x ≃ ∀ i : Obj A x, Obj C ⟨x,i⟩ :=
  (prodObj h A C x).trans (Equiv.ofBijective (fun s i => s.obj i) (by
    constructor
    · intro s t eq
      apply GProducts.sec_ext (congrFun eq)
      intro i j f
      exact @Subsingleton.elim _ (e.thin _ _ _) _ _
    · intro b
      let s : Section (GProducts.Fib C.fam x) := {
        obj := b
        map := by
          intro i j f
          obtain rfl := d.sep x f
          rw [@Subsingleton.elim _ (d.thin x _ _) f (𝟙 _)]
          exact eqToHom (by rw [(cats (GProducts.Fib C.fam x)).map_id]; rfl)
        map_id := fun i => @Subsingleton.elim _ (e.thin _ _ _) _ _
        map_comp := fun _ _ => @Subsingleton.elim _ (e.thin _ _ _) _ _ }
      exact ⟨s,rfl⟩))

theorem discreteForms (h : κ.IsInaccessible) (d : Disc A) (e : Disc C) :
    Disc (sumTy (model h) A C) ∧ Disc (piTy (model h) A C) := by
  have t (x : G) := GUnivalence.verticalForms A.fam C.fam x (d.sep x) (d.thin x)
    (fun i => ⟨C.fam.obj ⟨x,i⟩,e.sep _,e.thin _⟩) (fun _ => rfl) (GSums.laws _ _) GProducts.strict
  have aux {F : Family G} (V : G → GUnivalence.D.{u+1}) (k : ∀ x, F.obj x = (V x).C) :
      Disc (Ty.big (κ := κ) F) := by
    constructor
    · change ∀ x, ∀ {i j : F.obj x}, (i ⟶ j) → i = j
      intro x
      rw [k]
      exact (V x).sep
    · change ∀ x, Quiver.IsThin (F.obj x)
      intro x
      rw [k]
      exact (V x).thin
  have s := aux (F := GSums.S A.fam C.fam)
    (fun x => GUnivalence.sumD ⟨_,d.sep x,d.thin x⟩
      (fun i => ⟨C.fam.obj ⟨x,i⟩,e.sep _,e.thin _⟩)) (fun x => (t x).1)
  have p := aux (F := GProducts.product GProducts.strict (A := A.fam) C.fam)
    (fun x => GUnivalence.piD ⟨_,d.sep x,d.thin x⟩
      (fun i => ⟨C.fam.obj ⟨x,i⟩,e.sep _,e.thin _⟩)) (fun x => (t x).2)
  cases A <;> cases C
  · exact ⟨s,p⟩
  · exact ⟨s,p⟩
  · exact ⟨s,p⟩
  · exact ⟨small _,small _⟩

abbrev Id (h : κ.IsInaccessible) {A : Ty κ G} (s t : Tm A) := ((model h).path A s t).ty
theorem idDisc (h : κ.IsInaccessible) {A : Ty κ G} (s t : Tm A) : Disc (Id h s t) := by
  cases A
  · exact ⟨fun _ _ _ f => Discrete.ext f.1, GIdentity.thin s t⟩
  · exact small _

def idObj (h : κ.IsInaccessible) {A : Ty κ G} (s t : Tm A) (x : G) :
    Obj (Id h s t) x ≃ (s.obj x ⟶ t.obj x) := by
  let e : Discrete (s.obj x ⟶ t.obj x) ≃ (s.obj x ⟶ t.obj x) :=
    ⟨Discrete.as,Discrete.mk,fun _ => rfl,fun _ => rfl⟩
  cases A
  · exact e
  · rename_i X
    exact (idLabel h X s t x).disc.symm.trans e

structure Truth (T : Type*) (p : Prop) : Prop where
  sub : Subsingleton T
  iff : Nonempty T ↔ p

theorem Truth.pi {I : Type*} {F : I → Type*} {T : Type*} {p : I → Prop}
    (r : T ≃ ∀ i, F i) (k : ∀ i, Truth (F i) (p i)) : Truth T (∀ i, p i) := by
  letI : ∀ i, Subsingleton (F i) := fun i => (k i).sub
  exact ⟨r.injective.subsingleton, funextProp r k⟩
where
  funextProp (r : T ≃ ∀ i, F i) (k : ∀ i, Truth (F i) (p i)) : Nonempty T ↔ ∀ i, p i :=
    ⟨fun ⟨t⟩ i => (k i).iff.mp ⟨r t i⟩,
      fun h => ⟨r.symm fun i => Classical.choice ((k i).iff.mpr (h i))⟩⟩

theorem Truth.sigma {I : Type*} {F : I → Type*} {T : Type*} {p : I → Prop}
    (r : T ≃ Σ i, F i) (k : ∀ i, Truth (F i) (p i)) :
    ∃ g : T → I, Function.Injective g ∧ (∀ t, g t = (r t).1) ∧
      ∀ i, (∃ t, g t = i) ↔ p i := by
  refine ⟨fun t => (r t).1, ?_,fun _ => rfl,fun i => ⟨?_,?_⟩⟩
  · intro s t e
    apply r.injective
    apply Sigma.ext e
    letI : ∀ i, Subsingleton (F i) := fun i => (k i).sub
    exact Subsingleton.helim (congrArg F e) _ _
  · rintro ⟨t,rfl⟩
    exact (k _).iff.mp ⟨(r t).2⟩
  · intro h
    obtain ⟨w⟩ := (k i).iff.mpr h
    exact ⟨r.symm ⟨i,w⟩, by simp⟩

theorem contraction {T I : Type*} {F : I → Type*}
    (r : T ≃ Σ i, F i) (k : ∀ i, Truth (F i) (∀ j : I, i = j)) :
    Truth T (Nonempty I ∧ Subsingleton I) := by
  obtain ⟨g,inj,_,l⟩ := Truth.sigma r k
  have e (t : T) := (l (g t)).mp ⟨t,rfl⟩
  exact ⟨⟨fun s t => inj (e s _)⟩,fun ⟨t⟩ => ⟨⟨g t⟩,⟨fun i j => (e t i).symm.trans (e t j)⟩⟩,
    fun ⟨⟨i⟩,d⟩ => ((l i).mpr (d.elim i)).nonempty⟩

theorem idTruth (h : κ.IsInaccessible) (d : Disc A) (s t : Tm A) (x : G) :
    Truth (Obj (Id h s t) x) (s.obj x = t.obj x) := by
  letI := d.thin x (s.obj x) (t.obj x)
  exact ⟨(idObj h s t x).injective.subsingleton,
    fun ⟨v⟩ => d.sep x (idObj h s t x v),fun e => ⟨(idObj h s t x).symm (eqToHom e)⟩⟩

open TheoryT.D03_02 PathOps
theorem contrEval (da : Eval (model h) ρ a (.type A)) (d : Disc A) :
    ∃ T, Eval (model h) ρ (isContr a) (.type T) ∧ Disc T ∧
      ∀ x, Truth (Obj T x) (Nonempty (Obj A x) ∧ Subsingleton (Obj A x)) := by
  have va : Eval (model h) (bind ρ A) (.var 0) (.term _ (generic A)) := .var rfl
  have t := Eval.ident (wk (wk da A) (K A A)) (wk va (K A A))
    (Eval.var (i := 0) (a := generic (K A A)) rfl)
  have i := idDisc h (pull (generic A) (P (K A A))) (generic (K A A))
  have p := (discreteForms h (d.sub (P A)) i).2
  refine ⟨_,.sigma da (.pi (wk da A) t), (discreteForms h d p).1,fun x => ?_⟩
  apply contraction (sumObj h A _ x)
  intro j
  cases A <;> exact Truth.pi (piObj h (d.sub _) i _)
    (fun k => idTruth h ((d.sub _).sub _) _ _ _)

theorem bijCriterion {I J : Type*} (g : I → J) {T : J → Type*}
    (l : ∀ y, ∃ F : I → Type*, Nonempty (T y ≃ Σ i, F i) ∧
      ∀ i, Truth (F i) (g i = y)) :
    (∀ y, Nonempty (T y) ∧ Subsingleton (T y)) ↔ Function.Bijective g := by
  constructor
  · intro k
    constructor
    · intro i j e
      obtain ⟨_,⟨r⟩,t⟩ := l (g j)
      obtain ⟨q,_,_,m⟩ := Truth.sigma r t
      obtain ⟨a,rfl'⟩ := (m i).mpr e
      obtain ⟨b,s⟩ := (m j).mpr rfl
      exact rfl'.symm.trans ((congrArg q ((k _).2.elim a b)).trans s)
    · intro y
      obtain ⟨_,⟨r⟩,t⟩ := l y
      obtain ⟨a⟩ := (k y).1
      exact ⟨_,(t _).iff.mp ⟨(r a).2⟩⟩
  · intro k y
    obtain ⟨_,⟨r⟩,t⟩ := l y
    obtain ⟨q,inj,_,m⟩ := Truth.sigma r t
    obtain ⟨i,e⟩ := k.2 y
    have l' (v : T y) := (m (q v)).mp ⟨v,rfl⟩
    exact ⟨((m i).mpr e).nonempty, ⟨fun s t => inj (k.1 ((l' s).trans (l' t).symm))⟩⟩

abbrev body (A B : Ty κ G) := Section (reindex B.fam (P A))
abbrev curry (h : κ.IsInaccessible) (A B : Ty κ G) (w : body A B) : Tm (Arr h A B) :=
  (model h).curry A (K A B) (retag B (P A) w)

theorem fresh (da : Eval (model h) ρ a (.type A)) (db : Eval (model h) ρ b (.type B))
    {w : body A B} (df : Eval (model h) ρ f (.term _ (curry h A B w))) :
    Eval (model h) (bind ρ A) (ev (up 1 a) (up 1 b) (up 1 f) (.var 0))
      (.term _ (retag B (P A) w)) := by
  have t := etaBody da (wk db A) df
  have e : under 1 1 (up 1 b) = up 1 (up 1 b) := by
    unfold under up
    rw [LiftT.rr,LiftT.rr]
    rfl
  rw [e] at t
  exact t

theorem iseEval (da : Eval (model h) ρ a (.type A)) (db : Eval (model h) ρ b (.type B))
    (d : Disc A) (e : Disc B) {w : body A B}
    (df : Eval (model h) ρ f (.term _ (curry h A B w))) :
    ∃ T, Eval (model h) ρ (isEquiv a b f) (.type T) ∧ Disc T ∧
      ∀ x, Truth (Obj T x) (Function.Bijective (β := Obj B x) (fun i : Obj A x => (w.obj ⟨x,i⟩ : Obj B x))) := by
  let A' := K B A
  let B' := K B B
  have v : Eval (model h) (bind ρ B) (.var 0) (.term _ (generic B)) := .var rfl
  have k := wk df B
  unfold curry at k
  rw [← curry_sub] at k
  let w' : body A' B' := by
    unfold A' B' K
    cases A <;> cases B <;> exact restrict w (along _ (P _))
  have t : Eval (model h) (bind ρ B) (up 1 f) (.term _ (curry h A' B' w')) := by
    unfold w' A' B' K
    cases A <;> cases B <;> exact k
  have m := fresh (wk da B) (wk db B) t
  have j := Eval.ident (wk (wk db B) A') m (wk v A')
  have l := idDisc h (retag B' (P A') w') (pull (generic B) (P A'))
  have F := Eval.sigma (wk da B) j
  obtain ⟨T,c,u,z⟩ := contrEval F (discreteForms h (d.sub (P B)) l).1
  refine ⟨_,.pi db c,(discreteForms h e u).2,fun x => ?_⟩
  have y := Truth.pi (piObj h e u x) (fun i => z ⟨x,i⟩)
  refine ⟨y.sub,y.iff.trans (bijCriterion _ ?_)⟩
  intro i
  let D := Id h (retag B' (P A') w') (pull (generic B) (P A'))
  have k' := idTruth h ((e.sub (P B)).sub (P A')) (retag B' (P A') w') (pull (generic B) (P A'))
  cases A <;> cases B <;>
    exact ⟨fun j => Obj D ⟨⟨x,i⟩,j⟩,⟨sumObj h A' D ⟨x,i⟩⟩,fun j => k' ⟨⟨x,i⟩,j⟩⟩

variable {X Y : Codes κ G}
abbrev Dec (X : Codes κ G) := Ty.small X
abbrev Maps (h : κ.IsInaccessible) (X Y : Codes κ G) := Arr h (Dec X) (Dec Y)
def readMap (h : κ.IsInaccessible) (X Y : Codes κ G) (x : G) :
    Obj (Maps h X Y) x ≃ (Obj (Dec X) x → Obj (Dec Y) x) :=
  piObj h (small X) ((small Y).sub (P (Dec X))) x

theorem readCurry (h : κ.IsInaccessible) (X Y : Codes κ G) (w : body (Dec X) (Dec Y)) (x : G) :
    readMap h X Y x ((curry h _ _ w).obj x) = fun i => w.obj ⟨x,i⟩ := by
  change (fun i => (((productLabels h X (P (Dec X) ⋙ Y) x).disc.symm
    ((productLabels h X (P (Dec X) ⋙ Y) x).disc
      ((GProducts.abstraction.curry (A := El X) _ w).obj x))) : Section _).obj i) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem objHE {T U : Ty κ G} {s : Tm T} {t : Tm U} (e : T = U) (k : HEq s t) (x : G) : HEq (s.obj x) (t.obj x) := by
  cases e; cases k; rfl

theorem equivEval (da : Eval (model h) ρ a (.type (Dec X))) (db : Eval (model h) ρ b (.type (Dec Y))) :
    ∃ C : (Maps h X Y).Dep,
      Eval (model h) ρ (equivTy a b) (.type (sumTy (model h) (Maps h X Y) C)) ∧
      Disc C ∧ ∀ x i, Truth (Obj C ⟨x,i⟩) (Function.Bijective (readMap h X Y x i)) := by
  let M := Maps h X Y
  let R := P M
  let X' := R ⋙ X
  let Y' := R ⋙ Y
  have r : Maps h X' Y' = K M M := pi_sub h (Dec X) (K (Dec X) (Dec Y)) R
  have v : ∃ t : Tm (Maps h X' Y'), Eval (model h) (bind ρ M) (.var 0) (.term _ t) ∧
      HEq t (generic M) := by
    generalize Maps h X' Y' = T at r ⊢
    cases r
    exact ⟨_,.var rfl,HEq.rfl⟩
  obtain ⟨t,vt,ht⟩ := v
  obtain ⟨w,rfl⟩ := ((model h).curry (Dec X') (K (Dec X') (Dec Y'))).surjective t
  obtain ⟨C,k,d,l⟩ := iseEval (wk da M) (wk db M) (small X') (small Y') (w := w) vt
  refine ⟨C,.sigma (.pi da (wk db _)) k,d,fun x i => ?_⟩
  have u := l ⟨x,i⟩
  have he : (curry h (Dec X') (Dec Y') w).obj ⟨x,i⟩ = i := by
    exact eq_of_heq (objHE r ht ⟨x,i⟩)
  have j := readCurry h X' Y' w ⟨x,i⟩
  rw [he] at j
  change Truth _ (Function.Bijective (readMap h X' Y' ⟨x,i⟩ i))
  rw [j]
  exact u

abbrev EqT (h : κ.IsInaccessible) (X Y : Codes κ G) (C : (Maps h X Y).Dep) :=
  sumTy (model h) (Maps h X Y) C

def readEq (h : κ.IsInaccessible) (X Y : Codes κ G) (C : (Maps h X Y).Dep) (x : G)
    (t : Obj (EqT h X Y C) x) :=
  readMap h X Y x (sumObj h _ C x t).1

open GProducts in
def restoreMap {F : Family G} (L : Labels κ F) {x y : G} (f : x ⟶ y)
    {i : Obj (Dec (codes L)) x} {j : Obj (Dec (codes L)) y}
    (m : (act (El (codes L)) f).obj i ⟶ j) :
    (act F f).obj ((L x).disc.symm i) ⟶ (L y).disc.symm j :=
  eqToHom (Functor.congr_obj ((restore L).square f) i) ≫ ((restore L).out y).map m

open GProducts in
def firstMap (h : κ.IsInaccessible) (X Y : Codes κ G) (C : (Maps h X Y).Dep)
    {x y : G} (f : x ⟶ y) {i : Obj (EqT h X Y C) x} {j : Obj (EqT h X Y C) y}
    (m : (act (EqT h X Y C).fam f).obj i ⟶ j) :
    (act (Maps h X Y).fam f).obj (sumObj h _ C x i).1 ⟶ (sumObj h _ C y j).1 := by
  cases C
  · exact m.base
  · rename_i Z
    exact (restoreMap (sigmaLabels h (codes (productLabels h X (P (Dec X) ⋙ Y))) Z) f m).base

open GProducts in
theorem readNatural (h : κ.IsInaccessible) (X Y : Codes κ G) (C : (Maps h X Y).Dep)
    {x y : G} (f : x ⟶ y) {i : Obj (EqT h X Y C) x} {j : Obj (EqT h X Y C) y}
    (m : (act (EqT h X Y C).fam f).obj i ⟶ j) (b : Obj (Dec X) y) :
    (act (El Y) f).obj (readEq h X Y C x i ((act (El X) (inv f)).obj b)) =
      readEq h X Y C y j b := by
  have k := restoreMap (productLabels h X (P (Dec X) ⋙ Y)) f (firstMap h X Y C f m)
  exact (small Y).sep y (Component.app k b)

set_option maxHeartbeats 180000
abbrev One (κ : Cardinal.{u}) := (Ty.U κ empty).ext
abbrev Two (κ : Cardinal.{u}) := (Ty.U κ (One κ)).ext
abbrev left (κ : Cardinal.{u}) : Codes κ (Two κ) :=
  fromTerm (pull (generic (Ty.U κ empty)) (P (Ty.U κ (One κ))))
abbrev right (κ : Cardinal.{u}) : Codes κ (Two κ) :=
  fromTerm (generic (Ty.U κ (One κ)))
abbrev L (κ : Cardinal.{u}) : Ty κ (Two κ) :=
  .big (GIdentity.identity (asTerm (left κ)) (asTerm (right κ)))

def perm (h : κ.IsInaccessible) (X Y : Codes κ G) (C : (Maps h X Y).Dep)
    (l : ∀ x i, Truth (Obj C ⟨x,i⟩) (Function.Bijective (readMap h X Y x i)))
    (x : G) (t : Obj (EqT h X Y C) x) : X.obj x ⟶ Y.obj x :=
  let g := Equiv.ofBijective (readEq h X Y C x t)
    ((l x _).iff.mp ⟨(sumObj h _ C x t).2⟩)
  ((GUnivalence.unbox (X.obj x)).symm.trans g).trans (GUnivalence.unbox (Y.obj x))

theorem perm_inj (h : κ.IsInaccessible) (X Y : Codes κ G) (C : (Maps h X Y).Dep)
    (l : ∀ x i, Truth (Obj C ⟨x,i⟩) (Function.Bijective (readMap h X Y x i)))
    (x : G) : Function.Injective (perm h X Y C l x) := by
  intro i j e
  obtain ⟨g,inj,k,_⟩ := Truth.sigma (sumObj h _ C x) (l x)
  apply inj
  rw [k,k]
  apply (readMap h X Y x).injective
  funext b
  apply (GUnivalence.unbox (Y.obj x)).injective
  exact DFunLike.congr_fun (show (show ↥(X.obj x).set ≃ ↥(Y.obj x).set from perm h X Y C l x i) =
    perm h X Y C l x j from e) (GUnivalence.unbox (X.obj x) b)

section
variable (C : (Maps h (left κ) (right κ)).Dep)
    (l : ∀ x i, Truth (Obj C ⟨x,i⟩) (Function.Bijective (readMap h (left κ) (right κ) x i)))
    (w : body (L κ) (EqT h (left κ) (right κ) C))

def basePoint (x : Two κ) : Two κ := ⟨x.base, (left κ).obj x⟩
def leg (x : Two κ) (p : (left κ).obj x ⟶ (right κ).obj x) : basePoint x ⟶ x := ⟨𝟙 _, p⟩
def liftedLeg (x : Two κ) (p : (left κ).obj x ⟶ (right κ).obj x) :
    (⟨basePoint x,Discrete.mk (𝟙 ((left κ).obj x))⟩ : (L κ).ext) ⟶ ⟨x,Discrete.mk p⟩ where
  base := leg x p
  fiber := by
    refine ⟨(GIdentity.square (asTerm (left κ)) (asTerm (right κ)) (leg x p) _ _).mpr ?_⟩
    change 𝟙 ((left κ).obj x) ≫ p = (asTerm (left κ)).map (leg x p) ≫ p
    have e : (asTerm (left κ)).map (leg x p) = 𝟙 ((left κ).obj x) :=
      (generic (Ty.U κ empty)).map_id x.base
    rw [e]

include l in
theorem imageFormula (x : Two κ) (p : (left κ).obj x ⟶ (right κ).obj x) :
    perm h (left κ) (right κ) C l x (w.obj ⟨x,Discrete.mk p⟩) =
      perm h (left κ) (right κ) C l (basePoint x) (w.obj ⟨basePoint x,Discrete.mk (𝟙 ((left κ).obj x))⟩) ≫ p := by
  apply Equiv.ext
  intro a
  have k := readNatural h (left κ) (right κ) C (leg x p) (w.map (liftedLeg x p)) (Discrete.mk a)
  have e : (left κ).map (inv (leg x p)) = 𝟙 ((left κ).obj x) := by
    have r : (left κ).map (leg x p) = 𝟙 ((left κ).obj x) := (generic (Ty.U κ empty)).map_id x.base
    apply (cancel_epi ((left κ).map (leg x p))).mp
    rw [← Functor.map_comp,IsIso.hom_inv_id, CategoryTheory.Functor.map_id,Category.comp_id]
    exact r.symm
  have u : (GProducts.act (El (left κ)) (inv (leg x p))).obj (Discrete.mk a) = Discrete.mk a := by
    exact congrArg (fun g : (left κ).obj x ⟶ (left κ).obj x =>
      Discrete.mk ((show ↥((left κ).obj x).set ≃ ↥((left κ).obj x).set from g) a)) e
  rw [u] at k
  exact congrArg Discrete.as k.symm

include l in
theorem idBij (x : Two κ) : Function.Bijective (β := Obj (EqT h (left κ) (right κ) C) x)
    (fun i : Obj (L κ) x => w.obj ⟨x,i⟩) := by
  let r : (left κ).obj x ⟶ (left κ).obj x :=
    perm h (left κ) (right κ) C l (basePoint x) (w.obj ⟨basePoint x,Discrete.mk (𝟙 ((left κ).obj x))⟩)
  constructor
  · rintro ⟨p⟩ ⟨q⟩ e
    apply Discrete.ext
    apply (cancel_epi r).mp
    rw [← imageFormula C l w x p,← imageFormula C l w x q]
    exact congrArg (perm h (left κ) (right κ) C l x) e
  · intro y
    refine ⟨Discrete.mk (inv r ≫ perm h (left κ) (right κ) C l x y),perm_inj h (left κ) (right κ) C l x ?_⟩
    rw [imageFormula]
    exact IsIso.hom_inv_id_assoc r _
end

local instance : IdToEquiv.Includes GInterpret.fragment :=
  ⟨by intro i; cases i <;> exact id,by intro i; cases i <;> exact id⟩

local instance : IdToEquiv.Plain GInterpret.fragment := { no := fun _ _ k => k }

abbrev env2 (κ : Cardinal.{u}) : Env κ (Two κ) :=
  bind (bind [] (Ty.U κ empty)) (Ty.U κ (One κ))

theorem deriv :
    Provable fragment (tm [univ,univ] (IdToEquiv.idtoeqv (.var 1) (.var 0))
      (arr (IdToEquiv.codePath (.var 1) (.var 0)) (IdToEquiv.equivCodes (.var 1) (.var 0)))) := by
  have g : Provable fragment (valid [univ,univ]) :=
    ⟨.extend (.extend .empty (.form (h := .univ) trivial .univ .empty (fun i => Fin.elim0 i)))
      (.form (h := .univ) trivial .univ (.extend .empty (.form (h := .univ) trivial .univ .empty (fun i => Fin.elim0 i)))
        (fun i => Fin.elim0 i))⟩
  have t : IdToEquiv.U fragment [] univ := IdToEquiv.univS
  exact IdToEquiv.realize g (IdToEquiv.idS (IdToEquiv.L univ (IdToEquiv.V t))
    (IdToEquiv.V (IdToEquiv.W univ t)))

theorem interpretation (h : κ.IsInaccessible) : Interpretation (model h) :=
  assemble (substitution h) (validate (substitution h) (forms (substitution h)) (computations h))

theorem inner (h : κ.IsInaccessible) :
    ∃ T, Eval (model h) (env2 κ)
      (isEquiv (IdToEquiv.codePath (.var 1) (.var 0)) (IdToEquiv.equivCodes (.var 1) (.var 0))
        (IdToEquiv.idtoeqv (.var 1) (.var 0))) (.type T) ∧ Nonempty (Tm T) := by
  have i : Eval (model h) (env2 κ) (.var 1) (.term _ ((model h).code (left κ))) := .var rfl
  have j : Eval (model h) (env2 κ) (.var 0) (.term _ ((model h).code (right κ))) := .var rfl
  have p : Eval (model h) (env2 κ) (IdToEquiv.codePath (.var 1) (.var 0)) (.type (L κ)) :=
    .ident .univ i j
  obtain ⟨C,k,d,l⟩ := equivEval (Eval.el i) (Eval.el j)
  let B := EqT h (left κ) (right κ) C
  have e : Disc B := (discreteForms h (small _) d).1
  have g : Fits (model h) [univ,univ] (env2 κ) := (interpretation h).genericFits
    (.cons (.cons .nil .univ) .univ)
  obtain ⟨t,dt,_⟩ := tmData g (.pi p (wk k (L κ))) (selfEq ((interpretation h).rules _ deriv))
  obtain ⟨w,rfl⟩ := ((model h).curry (L κ) (K (L κ) B)).surjective t
  let u := untag B (P (L κ)) w
  have df : Eval (model h) (env2 κ) (IdToEquiv.idtoeqv (.var 1) (.var 0)) (.term _ (curry h (L κ) B u)) := by
    unfold curry u
    rw [retag_untag]
    exact dt
  obtain ⟨T,t',s,z⟩ := iseEval p k (idDisc h (A := Ty.U κ (Two κ)) (asTerm (left κ)) (asTerm (right κ))) e df
  obtain ⟨q⟩ := GUnivalence.uniqueSection T.fam
    (fun x => (z x).iff.mpr (idBij C l u x)) (fun x => (z x).sub) s.thin
  exact ⟨T,t',⟨q.default⟩⟩

theorem modelExists : Expected.modelExists.{u} := by
  intro κ h
  obtain ⟨T,k,⟨t⟩⟩ := inner h
  let A := Ty.U κ empty
  let B := Ty.U κ (One κ)
  have v : Eval (model h) [] IdToEquiv.univalence (.type (piTy (model h) A (piTy (model h) B T))) :=
    .pi .univ (.pi .univ k)
  refine ⟨model h,interpretation h,_,v,(model h).curry A _ ((model h).curry B T t),?_⟩
  intro G r
  refine ⟨.cons .nil (res_eval (substitution h) v r),?_⟩
  intro Γ ρ g
  exact ⟨fun _ _ d => (interpretation h).rules _ d _ g,
    fun _ _ _ d => (interpretation h).rules _ d _ g⟩

set_option maxHeartbeats 400000
theorem swap_ne {T : Type*} (e : T ≃ Bool) :
    Equiv.refl T ≠ (e.trans (Equiv.swap false true)).trans e.symm := by
  intro k
  have t := congrArg e (DFunLike.congr_fun k (e.symm false))
  simp at t

theorem ordinary : Expected.ordinary.{u} := by
  intro V D c e
  let s := (e.trans (Equiv.swap false true)).trans e.symm
  have n := swap_ne e
  refine ⟨⟨⟨⟨rfl⟩,fun _ => rfl⟩⟩,n,?_,?_⟩
  · intro f
    let g := (e.symm.trans f).trans e
    have l : g false ≠ g true := g.injective.ne (by decide)
    have k : g = Equiv.refl _ ∨ g = Equiv.swap false true := by
      cases hf : g false <;> cases ht : g true
      · exact (l (hf.trans ht.symm)).elim
      · left; ext x; cases x <;> assumption
      · right; ext x; cases x <;> simp [hf,ht]
      · exact (l (hf.trans ht.symm)).elim
    have m : (e.trans g).trans e.symm = f := by ext x; simp [g]
    rcases k with k|k
    · left; rw [← m,k]; ext; simp
    · right; rw [← m,k]
  · intro k
    obtain ⟨p,hp⟩ := k.2 s
    cases p
    exact n hp

open GUnivalence in
theorem noIntegers : Expected.noIntegers.{u} := by
  intro κ X b
  have d (p : (GUnivalence.paths (decoded X) b b).C) :
      p = Discrete.mk (𝟙 b) := Discrete.ext ((decoded X).thin _ _ |>.elim _ _)
  refine ⟨d,⟨fun e => ?_⟩⟩
  let Z := disc (ULift.{u+1} (ℕ ⊕ ℕ))
  have k := (bijective (GUnivalence.paths (decoded X) b b) Z _ e.fiber).2
  obtain ⟨i,r⟩ := k (Discrete.mk (ULift.up (Sum.inl 0)))
  obtain ⟨j,s⟩ := k (Discrete.mk (ULift.up (Sum.inr 0)))
  rw [d i] at r
  rw [d j] at s
  cases r.symm.trans s

open CircleRules in
theorem recursor : Expected.recursor := by
  have g : CircleRules.Context rules [] := ⟨extension,⟨.empty⟩⟩
  have a : CircleRules.Ty rules [] univ := g.form .univ (fun i => Fin.elim0 i)
  have u := g.ext a
  have d := u.ids (g.wk a a) (g.vz a) (g.vz a)
  exact recursion extension (u.ext d).ok (u.wk d (g.wk a a))
    (u.wm d (g.vz a)) (u.vz d)

theorem twoCode (h : κ.IsInaccessible) : ∃ D : Code κ, Nonempty (↥D.set ≃ Bool) := by
  let a : ZFSet.{u} := ∅
  let b : ZFSet.{u} := {a}
  have n : a ≠ b := by
    intro e
    have m : a ∈ b := ZFSet.mem_singleton.mpr rfl
    rw [← e] at m
    exact ZFSet.notMem_empty _ m
  obtain ⟨_,ha,_,cl⟩ := SmallFamily.closure κ h
  have ins := (cl a ha).2.2.2.2
  have hb : b ∈ ZFSet.vonNeumann κ.ord := (ins a ha).1
  have hc : ({a,b} : ZFSet) ∈ ZFSet.vonNeumann κ.ord :=
    (ins _ (((cl b hb).2.2.2.2 a ha).1)).1
  let D : Code κ := ⟨{a,b},hc⟩
  let f : Bool → ↥D.set := fun i => if i then ⟨b,ZFSet.mem_pair.mpr (.inr rfl)⟩
    else ⟨a,ZFSet.mem_pair.mpr (.inl rfl)⟩
  refine ⟨D,⟨(Equiv.ofBijective f ⟨?_,?_⟩).symm⟩⟩
  · intro i j e
    have v := congrArg Subtype.val e
    cases i <;> cases j <;> simp [f,n,Ne.symm n] at *
  · intro z
    rcases ZFSet.mem_pair.mp z.property with k|k
    · exact ⟨false,Subtype.ext k.symm⟩
    · exact ⟨true,Subtype.ext k.symm⟩

theorem atSwap (h : κ.IsInaccessible) (D : Code κ) (p : D ⟶ D) : AtSwap D p := by
  let d := generic (Ty.U κ empty)
  let A := Id h d d
  let R := bind (bind [] (Ty.U κ empty)) A
  refine ⟨model h,interpretation h,A.ext,R,restrict d (H := A.ext) (P A),
    GIdentity.variableTerm (GIdentity.identity d d),
    ⟨⟨Discrete.mk PUnit.unit,D⟩,Discrete.mk p⟩,?_,.var rfl,.var rfl,rfl,HEq.rfl⟩
  exact .cons (.cons .nil .univ) (.ident .univ (.var rfl) (.var rfl))

theorem noCircle : Expected.noCircle.{u} := by
  intro κ h
  obtain ⟨D,⟨e⟩⟩ := twoCode h
  refine ⟨D,e,?_⟩
  intro swap
  refine ⟨atSwap h D swap,?_⟩
  intro G X b p s x r
  have k : p = GIdentity.reflTerm b := by
    refine GProducts.sec_ext ?_ ?_
    · intro y
      exact Discrete.ext (@Subsingleton.elim _ ((small X).thin y _ _) _ _)
    · intro y z f
      exact @Subsingleton.elim _ (GIdentity.thin _ _ _ _ _) _ _
  subst p
  have j : action b s (GIdentity.reflTerm b) = GIdentity.reflTerm (atBase b s) :=
    GIdentity.computation b (motive b s) (GIdentity.reflTerm (atBase b s))
  refine ⟨rfl,j,?_⟩
  rw [j]
  constructor
  intro m
  have l : 𝟙 ((atBase b s).obj x) = eqToHom r ≫ swap ≫ eqToHom r.symm := m.1
  apply swap_ne e
  change 𝟙 D = swap
  apply (cancel_epi (eqToHom r)).mp
  apply (cancel_mono (eqToHom r.symm)).mp
  simpa using l

end
end PC2D1.FND04.D03_08
