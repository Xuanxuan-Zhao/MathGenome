import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OrdinaryAlgebras
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.TensorOperators
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_03
import Batteries.Tactic.OpenPrivate

open CategoryTheory Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Operators
open Specs.JointFoundations.FND08.Ordinary
noncomputable section
namespace JointFoundations.FND08.Ordinary
open JointFoundations.FND08.Operators
open private ident ident_eval leftUnit rightUnit associative relabel cancel reBij pre flatten
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_02
universe u v w s t
variable {P : ColoredOperad.{u,v,w}} {Q : ColoredOperad.{s,t,w}}
  {m n p : FinStar} {f : m ⟶ n} {g : n ⟶ p}
  {X : Tuple P m} {Y : Tuple P n} {Z : Tuple P p}
  {I J : Type w} [Finite I] [Finite J]

private def vert {X Y : Tuple P m} (a : ∀ j, Unary P (X j) (Y j)) : Over P (𝟙 m) X Y :=
  ((evalBij X Y).2 a).choose

private theorem ev {X Y : Tuple P m} (a : ∀ j, Unary P (X j) (Y j)) :
    evaluate (vert (X := X) (Y := Y) a) = a := ((evalBij X Y).2 a).choose_spec

private theorem vcart {X Y : Tuple P m} (a : Over P (𝟙 m) X Y) :
    Cart a ↔ ∃ b : Over P (𝟙 m) Y X, compose a b = ident X ∧ compose b a = ident Y := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (h (𝟙 m) X).2 (ident X)
    refine ⟨b,hb,(h (𝟙 m) Y).1 ?_⟩
    dsimp only at hb ⊢
    rw [← associative,hb,leftUnit,rightUnit]
  · rintro ⟨b,hb,hc⟩ p g Z
    constructor
    · intro c d he
      have e := congrArg (fun t => compose b t) he
      dsimp only at e
      rwa [← associative,← associative,hc,leftUnit,leftUnit] at e
    · intro c
      exact ⟨compose b c,by dsimp only; erw [← associative,hb,leftUnit]⟩

private theorem vc {X Y : Tuple P m} (a : Over P (𝟙 m) X Y) :
    Cart a ↔ ∀ j, Ordinary.Invertible (evaluate a j) := by
  rw [vcart]
  constructor
  · rintro ⟨b,h,k⟩ j
    have e := congrArg evaluate h
    have d := congrArg evaluate k
    rw [vertical,ident_eval] at e d
    exact ⟨evaluate b j,congrFun e j,congrFun d j⟩
  · intro h
    choose b hb kb using h
    refine ⟨vert (X := Y) (Y := X) b,(evalBij _ _).1 ?_,(evalBij _ _).1 ?_⟩
    · rw [vertical,ev,ident_eval]; exact funext hb
    · rw [vertical,ev,ident_eval]; exact funext kb

private theorem inertEval (h : IsInert f) (a : Over P f X Y)
    {W : Tuple P n} (b : Over P (𝟙 n) Y W) (j : Fin n.size) :
    P.reindex (oneBlock h j) (compose a b j) =
      unaryComp (P := P) (x := push h X j) (y := Y j) (z := W j)
        (P.reindex (oneBlock h j) (a j)) (evaluate b j) := by
  unfold compose unaryComp evaluate
  erw [P.reindex_trans]
  let D := Equiv.sigmaCongr (β₁ := fun _ => PUnit.{w+1})
    (β₂ := fun i : Block.{w} (𝟙 n) j => Block.{w} f (idx i)) (idBlock j)
    (fun _ => oneBlock h j)
  apply eq_of_heq
  refine (relabel _ (d := (Equiv.sigmaPUnit PUnit.{w+1}).symm.trans D) ?_).trans ?_
  · apply Equiv.ext; intro i
    apply (splitBlock f (𝟙 n) j).symm.injective
    exact (oneBlock h j).symm.injective (Subsingleton.elim _ _)
  unfold D
  erw [← P.reindex_trans,P.reindex_subst]
  rfl

theorem inertCriterion : InertCriterion := by
  intro P m n f h X Y a
  obtain ⟨l,hl,cl⟩ := inertLift h X
  obtain ⟨b,rfl⟩ := (cl (𝟙 n) Y).2 a
  have E : Cart (compose l b) ↔ Cart b := by
    have aux {p : FinStar} (g : n ⟶ p) (Z : Tuple P p) :
        (fun t : Over P g Y Z => compose (compose l b) t) =
        (fun t => compose l t) ∘ (fun t => compose b t) :=
      funext fun t => associative l b t
    constructor
    · intro H p g Z
      have B := H g Z
      rw [aux] at B
      exact ⟨fun _ _ he => B.1 (congrArg (fun t => compose l t) he), fun t => by
        obtain ⟨r,hr⟩ := B.2 (compose l t)
        exact ⟨r,(cl g Z).1 hr⟩⟩
    · intro H p g Z
      rw [aux]
      exact (cl g Z).comp (H g Z)
  rw [E,vc]
  apply forall_congr'
  intro j
  erw [inertEval h,hl j]
  have e : unaryComp (P.unit (push h X j)) (evaluate b j) = evaluate b j :=
    (unaryCategory P).id_comp (evaluate b j)
  rw [e]

private lemma block_ext {j : Fin n.size} {i l : Block.{w} f j} (h : idx i = idx l) :
    i = l := ULift.ext (Subtype.ext h)

/-- Compute a component in any labelling of the two levels. -/
private lemma calcComp (a : Over P f X Y) (b : Over P g Y Z) (k : Fin p.size)
    (e : J ≃ Block.{w} g k) {L : J → Type w} [∀ j, Finite (L j)]
    (d : ∀ j, L j ≃ Block.{w} f (idx (e j))) (r : I ≃ Sigma L)
    (l : I ≃ Block.{w} (f ≫ g) k)
    (h : ∀ i, idx (l i) = idx (d (r i).1 (r i).2)) :
    HEq (P.reindex l (compose a b k))
      (P.reindex r (P.subst (I := L) (x := fun j i => X (idx (d j i))) (P.reindex e (b k))
        (fun j => P.reindex (d j) (a (idx (e j)))))) := by
  unfold compose
  erw [P.reindex_trans]
  let D := Equiv.sigmaCongr (β₁ := L)
    (β₂ := fun j : Block.{w} g k => Block.{w} f (idx j)) e d
  refine (relabel _ (d := r.trans D) ?_).trans ?_
  · apply Equiv.ext
    intro i
    apply (splitBlock f g k).symm.injective
    exact block_ext (h i)
  unfold D
  erw [← P.reindex_trans, P.reindex_subst]
  rfl

private abbrev U := FinStar.mk 1
private abbrev sing (P : ColoredOperad.{u,v,w}) (x : P.Color) : Tuple P U := fun _ => x

private def sel (i : Fin m.size) : PUnit.{w+1} ≃ Block.{w} (rho i) 0 where
  toFun _ := ⟨⟨i,ite_eq_left rfl⟩⟩
  invFun _ := .unit
  left_inv _ := rfl
  right_inv j := by
    apply block_ext
    have h := j.down.property
    by_contra he
    change i ≠ j.down.val at he
    simp [rho,he.symm] at h

def tupleProjection (X : Tuple P m) (i : Fin m.size) : Over P (rho i) X (sing P (X i)) :=
  fun j => by
    have e : j = 0 := Subsingleton.elim _ _
    subst j
    exact ((reBij (P := P) (sel i) (fun t => X (idx t)) (X i)).2 (P.unit (X i))).choose

private lemma proj_eval (X : Tuple P m) (i : Fin m.size) :
    P.reindex (sel i) (tupleProjection X i 0) = P.unit (X i) :=
  ((reBij (P := P) (sel i) (fun t => X (idx t)) (X i)).2 (P.unit (X i))).choose_spec

private lemma rhoIn (i : Fin m.size) : IsInert (rho i) := by
  intro j
  have e : j = 0 := Subsingleton.elim _ _
  subst j
  refine ⟨some i,ite_eq_left rfl,fun t ht => ?_⟩
  by_contra hn
  simp [rho,hn] at ht

private lemma projCart (X : Tuple P m) (i : Fin m.size) : Cart (tupleProjection X i) := by
  apply (inertCriterion P (rhoIn i) _).2
  intro j
  have e : j = 0 := Subsingleton.elim _ _
  subst j
  have h : oneBlock.{w} (rhoIn i) 0 = sel i := by
    apply Equiv.ext; intro a
    exact (sel i).symm.injective (Subsingleton.elim _ _)
  unfold push
  rw [h,proj_eval]
  exact ⟨P.unit _,(unaryCategory P).id_comp _,(unaryCategory P).id_comp _⟩

private lemma post (a : Over P f X Y) (b : Over P g Y Z) (k : Fin p.size)
    (e : PUnit.{w+1} ≃ Block.{w} g k) (l : I ≃ Block.{w} (f ≫ g) k)
    (d : I ≃ Block.{w} f (idx (e .unit))) (h : ∀ i, idx (l i) = idx (d i)) :
    HEq (P.reindex l (compose a b k))
      (afterOp (P := P) (x := fun i => X (idx (d i))) (y := Y (idx (e .unit))) (z := Z k)
        (P.reindex d (a (idx (e .unit)))) (P.reindex e (b k))) := by
  exact calcComp a b k e (L := fun _ => I) (fun _ => d)
    ((Equiv.sigmaEquivProd PUnit.{w+1} I).trans (Equiv.punitProd I)).symm l h

private lemma prior (a : Over P f X Y) (b : Over P g Y Z) (k : Fin p.size)
    (d : ∀ j, PUnit.{w+1} ≃ Block.{w} f j) (l : I ≃ Block.{w} (f ≫ g) k)
    (e : I ≃ Block.{w} g k)
    (h : ∀ i, idx (l i) = idx (d (idx (e i)) .unit)) :
    HEq (P.reindex l (compose a b k))
      (beforeOp (P := P) (x := fun i => X (idx (d (idx (e i)) .unit)))
        (y := fun i => Y (idx (e i))) (z := Z k)
        (fun i => P.reindex (d (idx (e i))) (a (idx (e i)))) (P.reindex e (b k))) :=
  calcComp a b k e (L := fun _ => PUnit.{w+1}) (fun j => d (idx (e j)))
    (Equiv.sigmaPUnit I).symm l h

private lemma postUnit {x : I → P.Color} {z} (a : P.Op x z) :
    afterOp a (P.unit z) = a := by
  unfold afterOp
  erw [P.unit_subst]
  exact eq_of_heq (cancel _ _)

private lemma priorUnit {x : I → P.Color} {z} (a : P.Op x z) :
    beforeOp (P := P) (x := x) (y := x) (fun i => P.unit (x i)) a = a := by
  unfold beforeOp
  erw [P.subst_unit]
  exact eq_of_heq (cancel _ _)

omit [Finite I] in
private lemma toOne {f g : m ⟶ U} (e : I ≃ Block.{w} f 0) (d : I ≃ Block.{w} g 0)
    (h : ∀ i, idx (e i) = idx (d i)) : f = g := by
  have aux {a b : m ⟶ U} (u : I ≃ Block.{w} a 0) (v : I ≃ Block.{w} b 0)
      (H : ∀ i, idx (u i) = idx (v i)) (j : pointedSet m) (ha : a.val j = some 0) :
      b.val j = some 0 := by
    cases j with
    | none => rw [a.property] at ha; contradiction
    | some j =>
      obtain ⟨i,hi⟩ := u.surjective ⟨⟨j,ha⟩⟩
      have t := H i
      rw [hi] at t
      change j = _ at t
      rw [t]; exact (v i).down.property
  apply Subtype.ext
  funext j
  cases h₁ : f.val j with
  | some k =>
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact (aux e d h j h₁).symm
  | none =>
    cases h₂ : g.val j with
    | none => rfl
    | some k =>
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      have := aux d e (fun i => (h i).symm) j h₂
      rw [h₁] at this; contradiction

private lemma oneExt {f g : m ⟶ U} {Y : Tuple P U} (a : Over P f X Y) (b : Over P g X Y)
    (e : I ≃ Block.{w} f 0) (d : I ≃ Block.{w} g 0)
    (h : ∀ i, idx (e i) = idx (d i))
    (he : HEq (P.reindex e (a 0)) (P.reindex d (b 0))) : HEq a b := by
  have hf := toOne e d h
  subst g
  have hd : e = d := Equiv.ext fun i => block_ext (h i)
  subst d
  apply heq_of_eq
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact (reBij _ _ _).1 (eq_of_heq he)

private lemma see {f g : m ⟶ U} {Y : Tuple P U} {a : Over P f X Y} {b : Over P g X Y}
    (e : I ≃ Block.{w} f 0) (d : I ≃ Block.{w} g 0)
    (h : ∀ i, idx (e i) = idx (d i)) (he : HEq a b) :
    HEq (P.reindex e (a 0)) (P.reindex d (b 0)) := by
  have hf := toOne e d h
  subst g
  have hd : e = d := Equiv.ext fun i => block_ext (h i)
  subst d
  rw [eq_of_heq he]

private def out (f : m ⟶ n) (j : Fin n.size) :
    Block.{w} f j ≃ Block.{w} (f ≫ rho j) 0 :=
  ((Equiv.sigmaEquivProd PUnit.{w+1} (Block.{w} f j)).trans (Equiv.punitProd _)).symm.trans
    ((Equiv.sigmaCongr (β₁ := fun _ => Block.{w} f j)
      (β₂ := fun i : Block.{w} (rho j) 0 => Block.{w} f (idx i)) (sel j)
      (fun _ => Equiv.refl _)).trans (splitBlock f (rho j) 0).symm)

private lemma outEval (a : Over P f X Y) (j : Fin n.size) (e : I ≃ Block.{w} f j) :
    P.reindex (e.trans (out f j)) (compose a (tupleProjection Y j) 0) = P.reindex e (a j) := by
  have h := post a (tupleProjection Y j) 0 (sel j) (e.trans (out f j)) e (fun _ => rfl)
  erw [proj_eval,postUnit] at h
  exact eq_of_heq h

private lemma projVert {X Y : Tuple P m} (a : Over P (𝟙 m) X Y) (j : Fin m.size) :
    P.reindex (sel j) (compose a (tupleProjection Y j) 0) = evaluate a j := by
  have h := post a (tupleProjection Y j) 0 (sel j) (sel j) (idBlock j) (fun _ => rfl)
  erw [proj_eval,postUnit] at h
  exact eq_of_heq h

private lemma selInv (F : Lift P Q) (X : Tuple P m) (i : Fin m.size) :
    Ordinary.Invertible (P := Q) (x := F.obj X i) (y := F.obj (sing P (X i)) 0)
      (Q.reindex (sel i) (F.map (tupleProjection X i) 0)) := by
  have h := (inertCriterion Q (rhoIn i) _).1 (F.inert _ (rhoIn i) (projCart X i)) 0
  have he : oneBlock.{w} (rhoIn i) 0 = sel i := by
    apply Equiv.ext; intro a
    exact (sel i).symm.injective (Subsingleton.elim _ _)
  unfold push at h
  rwa [he] at h

def colorImage (F : Lift P Q) (x : P.Color) := F.obj (sing P x) 0

private def norm (F : Lift P Q) (X : Tuple P m) :
    Over Q (𝟙 m) (F.obj X) (colorImage F ∘ X) :=
  vert (X := F.obj X) (Y := colorImage F ∘ X) (fun i => Q.reindex (sel i) (F.map (tupleProjection X i) 0))

private lemma normCart (F : Lift P Q) (X : Tuple P m) : Cart (norm F X) := by
  erw [vc,norm,ev]
  exact selInv F X

private lemma normProj (F : Lift P Q) (X : Tuple P m) (j : Fin m.size) :
    HEq (F.map (tupleProjection X j)) (compose (norm F X) (tupleProjection (colorImage F ∘ X) j)) := by
  have hy : F.obj (sing P (X j)) = sing Q (colorImage F (X j)) :=
    funext fun i => congrArg (F.obj (sing P (X j))) (Subsingleton.elim i 0)
  have aux {Y W : Tuple Q U} (h : Y = W) (a : Over Q (rho j) (F.obj X) Y)
      (b : Over Q (rho j) (F.obj X) W) (ha : HEq (Q.reindex (sel j) (a 0))
        (Q.reindex (sel j) (b 0))) : HEq a b := by
    subst W; exact oneExt a b (sel j) (sel j) (fun _ => rfl) ha
  apply aux hy
  erw [projVert,norm,ev]
  rfl

/-- Over each tuple, the projections determine the comparison uniquely.
Its inverse is vertical, including in the empty fiber. -/
theorem normalization (F : Lift P Q) (X : Tuple P m) :
    ∃! a : Over Q (𝟙 m) (F.obj X) (colorImage F ∘ X),
      (∀ j, HEq (F.map (tupleProjection X j)) (compose a (tupleProjection (colorImage F ∘ X) j))) ∧
      ∃ b : Over Q (𝟙 m) (colorImage F ∘ X) (F.obj X),
        Ids (compose a b) ∧ Ids (compose b a) := by
  obtain ⟨b,h,k⟩ := (vcart _).1 (normCart F X)
  refine ⟨norm F X,⟨normProj F X,b,?_,?_⟩,?_⟩
  · rw [h]; exact ident_eval _
  · rw [k]; exact ident_eval _
  · intro a ha
    apply (evalBij _ _).1
    funext j
    have e := eq_of_heq ((ha.1 j).symm.trans (normProj F X j))
    erw [← projVert a j,e,projVert]

/-- Transport the arrow along the two vertical comparisons. -/
private def act (F : Lift P Q) (a : Over P f X Y) : Over Q f (colorImage F ∘ X) (colorImage F ∘ Y) :=
  ((normCart F X f (colorImage F ∘ Y)).2 (compose (f := f) (g := 𝟙 n) (F.map a) (norm F Y))).choose

private lemma square (F : Lift P Q) (a : Over P f X Y) :
    compose (norm F X) (act F a) = compose (F.map a) (norm F Y) :=
  ((normCart F X f (colorImage F ∘ Y)).2 (compose (f := f) (g := 𝟙 n) (F.map a) (norm F Y))).choose_spec

private lemma actComp (F : Lift P Q) (a : Over P f X Y) (b : Over P g Y Z) :
    act F (compose a b) = compose (act F a) (act F b) := by
  apply (normCart F X _ _).1
  dsimp only
  erw [square,F.comp,associative,← square F b,← associative,← square,associative]

private lemma mapHE (F : Lift P Q) {f g : m ⟶ n} {a : Over P f X Y} {b : Over P g X Y}
    (h : f = g) (e : HEq a b) : HEq (F.map a) (F.map b) := by
  subst g; rw [eq_of_heq e]

private lemma actHE (F : Lift P Q) {f g : m ⟶ n} {a : Over P f X Y} {b : Over P g X Y}
    (h : f = g) (e : HEq a b) : HEq (act F a) (act F b) := by
  subst g; rw [eq_of_heq e]

private lemma compHE {g h : n ⟶ p} {Z W : Tuple P p} (a : Over P f X Y)
    {b : Over P g Y Z} {c : Over P h Y W} (hg : g = h) (hz : Z = W) (he : HEq b c) :
    HEq (compose a b) (compose a c) := by
  subst h W; rw [eq_of_heq he]

private lemma canonical (F : Lift P Q)
    (d : ∀ j, PUnit.{w+1} ≃ Block.{w} f j)
    (a : Over P f X (fun j => X (idx (d j .unit))))
    (ha : ∀ j, P.reindex (d j) (a j) = P.unit (X (idx (d j .unit)))) (j : Fin n.size) :
    Q.reindex (d j) (act F a j) = Q.unit (colorImage F (X (idx (d j .unit)))) := by
  let Y := fun j => X (idx (d j .unit))
  let i := idx (d j .unit)
  let l := (d j).trans (out f j)
  have h : ∀ t, idx (l t) = idx (sel i t) := by intro t; cases t; rfl
  have hf := toOne l (sel i) h
  have e : HEq (compose a (tupleProjection Y j)) (tupleProjection X i) := by
    apply oneExt _ _ l (sel i) h
    unfold l
    erw [outEval,ha,proj_eval]
    rfl
  have h₁ := mapHE F hf e
  rw [F.comp] at h₁
  have hy : F.obj (sing P (Y j)) = sing Q (colorImage F (Y j)) :=
    funext fun t => congrArg (F.obj (sing P (Y j))) (Subsingleton.elim t 0)
  have h₂ := (compHE (F.map a) rfl hy (normProj F Y j)).symm.trans
    (h₁.trans (normProj F X i))
  erw [← associative,← square,associative] at h₂
  have cancelN {g k : m ⟶ U} {b : Over Q g (colorImage F ∘ X) (sing Q (colorImage F (X i)))}
      {c : Over Q k (colorImage F ∘ X) (sing Q (colorImage F (X i)))} (hg : g = k)
      (he : HEq (compose (norm F X) b) (compose (norm F X) c)) : HEq b c := by
    subst k
    exact heq_of_eq ((normCart F X _ _).1 (eq_of_heq he))
  have h₃ := see l (sel i) h (cancelN hf h₂)
  unfold l at h₃
  erw [outEval,proj_eval] at h₃
  exact eq_of_heq h₃

private lemma actProj (F : Lift P Q) (X : Tuple P m) (j : Fin m.size) :
    act F (tupleProjection X j) = tupleProjection (colorImage F ∘ X) j := by
  let d : ∀ k, PUnit.{w+1} ≃ Block.{w} (rho j) k := fun k => by
    have e : k = 0 := Subsingleton.elim _ _
    subst k; exact sel j
  have aux (Y : Tuple P U) (a : Over P (rho j) X Y)
      (hy : Y = fun k => X (idx (d k .unit)))
      (ha : ∀ k, HEq (P.reindex (d k) (a k)) (P.unit (Y k))) :
      HEq (Q.reindex (sel j) (act F a 0)) (Q.unit (colorImage F (Y 0))) := by
    subst Y
    exact heq_of_eq (canonical F d a (fun k => eq_of_heq (ha k)) 0)
  have H := aux _ (tupleProjection X j) (funext fun k => by
    have e : k = 0 := Subsingleton.elim _ _
    subst k; rfl) (fun k => by
      have e : k = 0 := Subsingleton.elim _ _
      subst k; exact heq_of_eq (proj_eval X j))
  apply eq_of_heq
  apply oneExt _ _ (sel j) (sel j) (fun _ => rfl)
  erw [proj_eval]
  exact H

private def num (I : Type w) [Finite I] : FinStar := by letI := Fintype.ofFinite I; exact ⟨Fintype.card I⟩
private def en (I : Type w) [Finite I] : Fin (num I).size ≃ I :=
  by letI := Fintype.ofFinite I; exact (Fintype.equivFin I).symm
private def fold (m : FinStar) : m ⟶ U := ⟨Option.map (fun _ => 0),rfl⟩
private def labels (I : Type w) [Finite I] (j : Fin U.size) :
    Block.{w} (fold (num I)) j ≃ I where
  toFun i := en I (idx i)
  invFun a := ⟨⟨(en I).symm a,congrArg some (Subsingleton.elim 0 j)⟩⟩
  left_inv _ := block_ext ((en I).symm_apply_apply _)
  right_inv _ := (en I).apply_symm_apply _

private def encode {x : I → P.Color} {z} (a : P.Op x z) :
    Over P (fold (num I)) (x ∘ en I) (sing P z) :=
  fun j => P.reindex (labels I j) a

private def recover (F : Lift P Q) {x : I → P.Color} {z} (a : P.Op x z) :
    Q.Op (colorImage F ∘ x) (colorImage F z) :=
  ((reBij (P := Q) (labels I 0) (colorImage F ∘ x) (colorImage F z)).2 (act F (encode a) 0)).choose

private lemma recoverEq (F : Lift P Q) {x : I → P.Color} {z} (a : P.Op x z) :
    Q.reindex (labels I 0) (recover F a) = act F (encode a) 0 :=
  ((reBij (P := Q) (labels I 0) (colorImage F ∘ x) (colorImage F z)).2 (act F (encode a) 0)).choose_spec

private lemma cut (v : Fin n.size → Fin m.size) (hv : Function.Injective v) :
    ∃ (f : m ⟶ n) (d : ∀ j, PUnit.{w+1} ≃ Block.{w} f j),
      ∀ j, idx (d j .unit) = v j := by
  classical
  let f : m ⟶ n := ⟨fun i => if h : ∃ j, some (v j) = i then some h.choose else none,
    by simp⟩
  have H (i : Fin m.size) (j : Fin n.size) : f.val (some i) = some j ↔ i = v j := by
    dsimp only [f]
    by_cases h : ∃ j, some (v j) = some i
    · rw [dite_eq_left h]
      have e := Option.some.inj h.choose_spec
      exact ⟨fun t => e.symm.trans (congrArg v (Option.some.inj t)),fun t => congrArg some (hv (e.trans t))⟩
    · rw [dite_eq_right h]
      exact iff_of_false (by simp) (fun e => h ⟨j,congrArg some e.symm⟩)
  exact ⟨f,fun j => ⟨fun _ => ⟨⟨v j,(H _ _).2 rfl⟩⟩, fun _ => .unit,
    fun _ => rfl,fun i => block_ext ((H _ _).1 i.down.property).symm⟩, fun _ => rfl⟩

/-- Project to output j and discard the inputs outside its fiber.
The resulting active operation computes the normalized component. -/
private lemma locality (F : Lift P Q) (a : Over P f X Y) (j : Fin n.size)
    (e : I ≃ Block.{w} f j) :
    recover F (P.reindex e (a j)) = Q.reindex e (act F a j) := by
  let x := fun i => X (idx (e i))
  let b := encode (P.reindex e (a j))
  let v := fun i => idx (e (en I i))
  obtain ⟨k,d,hd⟩ := cut (m := m) (n := num I) v
    (fun _ _ h => (en I).injective (e.injective (block_ext h)))
  have hy : (fun i => X (idx (d i .unit))) = x ∘ en I := funext fun i => congrArg X (hd i)
  have H (W : Tuple P (num I)) (hw : W = fun i => X (idx (d i .unit))) :
      ∃ c : Over P k X W, (∀ i, HEq (P.reindex (d i) (c i)) (P.unit (W i))) ∧
        ∀ i, HEq (Q.reindex (d i) (act F c i)) (Q.unit (colorImage F (W i))) := by
    subst W
    choose c hc using fun i => (reBij (P := P) (d i) (fun t => X (idx t))
      (X (idx (d i .unit)))).2 (P.unit (X (idx (d i .unit))))
    exact ⟨c,fun i => heq_of_eq (hc i),fun i => heq_of_eq (canonical F d c hc i)⟩
  obtain ⟨c,hc,hc'⟩ := H _ hy.symm
  let L := (labels I 0).trans e
  let r := L.trans (out f j)
  let l := flatten k (fold (num I)) 0 d
  have hr : ∀ i, idx (l i) = idx (r i) := fun i => hd (idx i)
  have he : HEq (compose c b) (compose a (tupleProjection Y j)) := by
    apply oneExt _ _ l r hr
    refine (pre c b d hc (fun i => congrFun hy i) 0).trans ?_
    unfold r
    erw [outEval]
    exact heq_of_eq (P.reindex_trans e (labels I 0) (a j))
  have h := actHE F (toOne l r hr) he
  erw [actComp,actComp,actProj] at h
  have h' := see l r hr h
  have t := (pre (act F c) (act F b) d hc'
    (fun i => congrArg (colorImage F) (congrFun hy i)) 0).symm.trans h'
  unfold r at t
  erw [outEval] at t
  apply (reBij (labels I 0) _ _).1
  erw [recoverEq,Q.reindex_trans]
  exact eq_of_heq t

private lemma local0 (F : Lift P Q) (a : Over P f X Y) (j : Fin n.size) :
    recover F (a j) = act F a j := by
  have h := locality F a j (Equiv.refl _)
  erw [P.reindex_refl,Q.reindex_refl] at h
  exact h

private lemma recHE (F : Lift P Q) {x y : I → P.Color} {z}
    {a : P.Op x z} {b : P.Op y z} (h : x = y) (e : HEq a b) :
    HEq (recover F a) (recover F b) := by subst y; rw [eq_of_heq e]

private lemma recLabel (F : Lift P Q) (e : J ≃ I) {x : I → P.Color} {z} (a : P.Op x z) :
    recover F (P.reindex e a) = Q.reindex e (recover F a) := by
  let l := labels I 0
  let k := e.trans l.symm
  have h := locality F (encode a) 0 k
  erw [← recoverEq] at h
  change recover F (P.reindex k (P.reindex l a)) = Q.reindex k (Q.reindex l (recover F a)) at h
  erw [P.reindex_trans,Q.reindex_trans] at h
  have he : k.trans l = e := Equiv.ext fun i => l.apply_symm_apply _
  exact eq_of_heq ((recHE F (congrArg (fun d : J ≃ I => x ∘ d) he)
    (relabel a he)).symm.trans ((heq_of_eq h).trans (relabel _ he)))

private lemma recUnit (F : Lift P Q) (z : P.Color) :
    recover F (P.unit z) = Q.unit (colorImage F z) := by
  have h := locality F (tupleProjection (sing P z) 0) 0 (sel 0)
  erw [proj_eval,actProj,proj_eval] at h
  exact h

/-- Realize a family of operations on actual fibers as a single operator.
The extension assigns the output color to any discarded inputs. -/
private lemma recBlocks (F : Lift P Q) (f : m ⟶ n)
    {y : Tuple P n} {z} (x : ∀ j, Block.{w} f j → P.Color)
    (b : P.Op (fun j : Block.{w} (fold n) 0 => y (idx j)) z)
    (a : ∀ j, P.Op (x j) (y j)) :
    recover F (P.subst (I := fun j : Block.{w} (fold n) 0 => Block.{w} f (idx j))
      (x := fun j => x (idx j)) b (fun j => a (idx j))) =
    Q.subst (I := fun j : Block.{w} (fold n) 0 => Block.{w} f (idx j))
      (x := fun j => colorImage F ∘ x (idx j)) (recover F b) (fun j => recover F (a (idx j))) := by
  classical
  let r : (Σ j, Block.{w} f j) → Fin m.size := fun i => idx i.2
  have hr : Function.Injective r := by
    rintro ⟨j,i⟩ ⟨k,l⟩ h
    change idx i = idx l at h
    have hj : j = k := Option.some.inj (i.down.property.symm.trans
      ((congrArg (fun t => f.val (some t)) h).trans l.down.property))
    subst k
    exact congrArg (Sigma.mk j) (block_ext h)
  let XX := Function.extend r (fun i => x i.1 i.2) (fun _ => z)
  have aux (X : Tuple P m) (h : x = fun j i => X (idx i)) :
      recover F (P.subst (I := fun j : Block.{w} (fold n) 0 => Block.{w} f (idx j))
        (x := fun j => x (idx j)) b (fun j => a (idx j))) =
      Q.subst (I := fun j : Block.{w} (fold n) 0 => Block.{w} f (idx j))
        (x := fun j => colorImage F ∘ x (idx j)) (recover F b) (fun j => recover F (a (idx j))) := by
    subst x
    let B : Over P (fold n) y (sing P z) := fun j => by
      have hj : j = 0 := Subsingleton.elim _ _
      subst j; exact b
    have t := local0 F (compose (show Over P f X y from a) B) 0
    rw [actComp] at t
    unfold compose at t
    erw [recLabel] at t
    apply (reBij (splitBlock f (fold n) 0) _ _).1
    have ea : act F (show Over P f X y from a) = fun j => recover F (a j) :=
      funext fun j => (local0 F (show Over P f X y from a) j).symm
    erw [ea,← local0 F B] at t
    exact t
  exact aux XX (funext fun j => funext fun i => (hr.extend_apply (fun i => x i.1 i.2) (fun _ => z) ⟨j,i⟩).symm)

private lemma partition (L : Fin n.size → Type w) [∀ j, Finite (L j)] :
    ∃ (m : FinStar) (f : m ⟶ n), Nonempty (∀ j, Block.{w} f j ≃ L j) := by
  let E := en (Sigma L)
  let f : num (Sigma L) ⟶ n := ⟨Option.map (fun i => (E i).1),rfl⟩
  refine ⟨_,f,⟨fun j => ?_⟩⟩
  let d : L j → Block.{w} f j := fun i => ⟨⟨E.symm ⟨j,i⟩,
    congrArg some (congrArg Sigma.fst (E.apply_symm_apply ⟨j,i⟩))⟩⟩
  refine (Equiv.ofBijective d ⟨fun i k h => ?_,fun i => ?_⟩).symm
  · exact Sigma.mk.inj_iff.mp (E.symm.injective (congrArg idx h)) |>.2 |> eq_of_heq
  · have h : (E (idx i)).1 = j := Option.some.inj i.down.property
    have aux (p : Sigma L) (hp : p.1 = j) : ∃ t : L j, Sigma.mk j t = p := by
      cases p; subst_vars; exact ⟨_,rfl⟩
    obtain ⟨t,ht⟩ := aux _ h
    exact ⟨t,block_ext ((congrArg E.symm ht).trans (E.symm_apply_apply _))⟩

private lemma recSubst (F : Lift P Q) {L : J → Type w} [∀ j, Finite (L j)]
    {y : J → P.Color} {z} {x : ∀ j, L j → P.Color}
    (b : P.Op y z) (a : ∀ j, P.Op (x j) (y j)) :
    recover F (P.subst b a) =
      Q.subst (I := L) (x := fun j => colorImage F ∘ x j) (recover F b) (fun j => recover F (a j)) := by
  obtain ⟨m,f,⟨d⟩⟩ := partition (n := num J) (fun i => L (en J i))
  let e := labels J 0
  let K := fun j : Block.{w} (fold (num J)) 0 => Block.{w} f (idx j)
  let D : ∀ j, K j ≃ L (e j) := fun j => d (idx j)
  apply (reBij (Equiv.sigmaCongr (β₁ := K) (β₂ := L) e D) _ _).1
  erw [← recLabel,P.reindex_subst,Q.reindex_subst]
  have h := recBlocks F f (y := y ∘ en J) (fun i => x (en J i) ∘ d i)
    (P.reindex e b) (fun i => P.reindex (d i) (a (en J i)))
  have hh : (fun j : Block.{w} (fold (num J)) 0 =>
      recover F (P.reindex (D j) (a (e j)))) =
      fun j => Q.reindex (D j) (recover F (a (e j))) := funext fun j => recLabel _ _ _
  erw [recLabel F e,hh] at h
  exact h

private def algebra (F : Lift P Q) : P.Hom Q where
  color := colorImage F
  map := recover F
  map_reindex := recLabel F
  map_unit := recUnit F
  map_subst := recSubst F

private lemma mapUnary (A : P.Hom Q) {x y z} (a : Unary P x y) (b : Unary P y z) :
    A.map (unaryComp a b) = unaryComp (P := Q) (x := A.color x) (y := A.color y)
      (z := A.color z) (A.map a) (A.map b) := by
  unfold unaryComp
  erw [A.map_reindex,A.map_subst]

private def lift (A : P.Hom Q) : Lift P Q where
  obj X := A.color ∘ X
  map a j := A.map (a j)
  ids := by
    intro m X a ha
    funext j
    have h := congrFun ha j
    unfold evaluate at *
    erw [← A.map_reindex,h,A.map_unit]
    rfl
  comp := by
    intro m n p f g X Y Z a b
    funext j
    unfold compose
    erw [A.map_reindex,A.map_subst]
  inert := by
    intro m n f X Y a h ha
    apply (inertCriterion Q h _).2
    intro j
    obtain ⟨b,hb,hc⟩ := (inertCriterion P h a).1 ha j
    erw [← A.map_reindex]
    refine ⟨A.map b,?_,?_⟩
    · exact (mapUnary A (x := push h X j) (P.reindex (oneBlock h j) (a j)) b).symm.trans
        ((congrArg A.map hb).trans (A.map_unit _))
    · exact (mapUnary A (z := Y j) b (P.reindex (oneBlock h j) (a j))).symm.trans
        ((congrArg A.map hc).trans (A.map_unit _))

private def ntCat (P : ColoredOperad.{u,v,w}) (Q : ColoredOperad.{s,t,w}) :
    Cat (Lift P Q) NT where
  id F := ⟨fun X => ident (F.obj X),fun a => by rw [rightUnit,leftUnit]⟩
  comp a b := ⟨fun X => compose (a.val X) (b.val X),by
    intro m n f X Y c
    erw [← associative,a.property c,associative,b.property c,← associative]⟩
  left a := Subtype.ext (by funext m X; exact leftUnit _)
  right a := Subtype.ext (by funext m X; exact rightUnit _)
  assoc a b c := Subtype.ext (by funext m X; exact associative (a.val X) (b.val X) (c.val X))

variable {A B D : P.Hom Q}

private lemma natComp
    (r : ∀ {m} (X : Tuple P m), Over Q (𝟙 m) (A.color ∘ X) (B.color ∘ X))
    (a : Over P f X Y) (j : Fin n.size) (e : I ≃ Block.{w} f j) :
    Q.reindex e (compose ((lift A).map a) (r Y) j) =
      afterOp (A.map (P.reindex e (a j))) (evaluate (r Y) j) ∧
    Q.reindex e (compose (r X) ((lift B).map a) j) =
      beforeOp (P := Q) (x := fun i => A.color (X (idx (e i))))
        (y := fun i => B.color (X (idx (e i)))) (fun i => evaluate (r X) (idx (e i)))
        (B.map (P.reindex e (a j))) := by
  erw [A.map_reindex,B.map_reindex]
  exact ⟨eq_of_heq (post ((lift A).map a) (r Y) j (idBlock j) e e (fun _ => rfl)),
    eq_of_heq (prior (r X) ((lift B).map a) j idBlock e e (fun _ => rfl))⟩

private def send (a : AH A B) : NT (lift A) (lift B) :=
  ⟨fun X => vert (X := A.color ∘ X) (Y := B.color ∘ X) (fun i => a.val (X i)), by
    intro m n f X Y b
    funext j
    let r := fun {m} (X : Tuple P m) =>
      vert (X := A.color ∘ X) (Y := B.color ∘ X) (fun i => a.val (X i))
    obtain ⟨h,k⟩ := natComp (A := A) (B := B) r b j (Equiv.refl _)
    erw [Q.reindex_refl,P.reindex_refl] at h k
    refine h.trans (Eq.trans ?_ k.symm)
    unfold r
    erw [ev,ev]
    exact a.property (b j)⟩

private def col (a : NT (lift A) (lift B)) (x : P.Color) : Unary Q (A.color x) (B.color x) :=
  evaluate (a.val (sing P x)) 0

private lemma projNat (a : NT (lift A) (lift B)) (X : Tuple P m) (i : Fin m.size) :
    evaluate (a.val X) i = col a (X i) := by
  obtain ⟨l,r⟩ := natComp (A := A) (B := B) a.val (tupleProjection X i) 0 (sel i)
  have h := l.symm.trans ((congrArg (fun t => Q.reindex (sel i) (t 0))
    (a.property (tupleProjection X i))).trans r)
  erw [proj_eval,A.map_unit,B.map_unit] at h
  have h₁ : afterOp (Q.unit (A.color (X i))) (col a (X i)) = col a (X i) :=
    (unaryCategory Q).id_comp _
  have h₂ : beforeOp (P := Q) (x := fun _ : PUnit.{w+1} => A.color (X i))
      (y := fun _ => B.color (X i)) (fun _ => evaluate (a.val X) i)
      (Q.unit (B.color (X i))) = evaluate (a.val X) i := (unaryCategory Q).comp_id _
  exact h₂.symm.trans (h.symm.trans h₁)

private def readNT (a : NT (lift A) (lift B)) : AH A B := by
  refine ⟨col a,?_⟩
  intro I _ x z b
  let e := (labels I 0).symm
  let c := encode b
  let y := fun i => (x ∘ en I) (idx (e i))
  have hy : y = x := funext fun i => congrArg x ((en I).apply_symm_apply i)
  have aux (y : I → P.Color) (hy : y = x) (d : P.Op y z) (hd : HEq d b)
      (h : afterOp (A.map d) (col a z) =
        beforeOp (x := A.color ∘ y) (y := B.color ∘ y) (fun i => col a (y i)) (B.map d)) :
      afterOp (A.map b) (col a z) =
        beforeOp (x := A.color ∘ x) (y := B.color ∘ x) (fun i => col a (x i)) (B.map b) := by
    subst y; rw [eq_of_heq hd] at h; exact h
  apply aux y hy (P.reindex e (c 0)) (cancel _ b)
  obtain ⟨l,r⟩ := natComp (A := A) (B := B) a.val c 0 e
  have h := l.symm.trans ((congrArg (fun t => Q.reindex e (t 0)) (a.property c)).trans r)
  have eq : (fun i => evaluate (a.val (x ∘ en I)) (idx (e i))) = fun i => col a (y i) :=
    funext fun i => projNat a _ _
  erw [eq] at h
  exact h

private lemma sendEval (a : AH A B) (X : Tuple P m) (i : Fin m.size) :
    evaluate ((send a).val X) i = a.val (X i) :=
  congrFun (ev (X := A.color ∘ X) (Y := B.color ∘ X) (fun j => a.val (X j))) i

private lemma readSend (a : AH A B) : readNT (send a) = a :=
  Subtype.ext (funext fun x => sendEval a (sing P x) 0)

private lemma sendRead (a : NT (lift A) (lift B)) : send (readNT a) = a := by
  apply Subtype.ext
  funext m X
  apply (evalBij _ _).1
  funext i
  exact (sendEval _ X i).trans (projNat a X i).symm

/-- Transport composition along the bijection on morphisms. -/
private def algCat (P : ColoredOperad.{u,v,w}) (Q : ColoredOperad.{s,t,w}) :
    Cat (P.Hom Q) AH where
  id A := readNT ((ntCat P Q).id (lift A))
  comp a b := readNT ((ntCat P Q).comp (send a) (send b))
  left a := by rw [sendRead,Cat.left,readSend]
  right a := by rw [sendRead,Cat.right,readSend]
  assoc a b c := by rw [sendRead,sendRead,Cat.assoc]

private def normNT (F : Lift P Q) : NT F (lift (algebra F)) := by
  refine ⟨fun X => norm F X,?_⟩
  intro m n f X Y a
  have h : (lift (algebra F)).map a = act F a := funext (local0 F a)
  erw [h]
  exact (square F a).symm

private lemma essential (F : Lift P Q) :
    ∃ b : NT (lift (algebra F)) F, (ntCat P Q).comp (normNT F) b = (ntCat P Q).id F ∧
      (ntCat P Q).comp b (normNT F) = (ntCat P Q).id (lift (algebra F)) := by
  choose b h k using fun {m} (X : Tuple P m) => (vcart _).1 (normCart F X)
  have hb : ∀ {m n} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n} (a : Over P f X Y),
      compose ((lift (algebra F)).map a) (b Y) = compose (b X) (F.map a) := by
    intro m n f X Y a
    apply (normCart F X f (F.obj Y)).1
    dsimp only
    have H := (normNT F).property a
    change compose (F.map a) (norm F Y) = compose (norm F X) ((lift (algebra F)).map a) at H
    erw [← associative,← H,associative,h,rightUnit,← associative,h,leftUnit]
  exact ⟨⟨fun X => b X,hb⟩,Subtype.ext (by funext m X; exact h X),
    Subtype.ext (by funext m X; exact k X)⟩

theorem comparison : Theorem := by
  intro P Q
  refine ⟨algCat P Q,ntCat P Q,?_,?_,fun F _ X => ident_eval _,fun a b _ X => rfl,?_⟩
  · intro A x
    exact congrFun (ident_eval ((lift A).obj (sing P x))) 0
  · intro A B C a b x
    change evaluate (compose ((send a).val (sing P x)) ((send b).val (sing P x))) 0 = _
    erw [vertical]
    dsimp only
    erw [sendEval a,sendEval b]
    rfl
  · let := (algCat P Q).toCat
    let := (ntCat P Q).toCat
    let E : P.Hom Q ⥤ Lift P Q := {
      obj := lift
      map := fun a => send a
      map_id := fun _ => sendRead _
      map_comp := fun _ _ => sendRead _ }
    refine ⟨E,?_,fun _ _ _ => rfl,fun _ _ _ _ _ _ _ _ => HEq.rfl,
      fun a _ X i => heq_of_eq (sendEval a X i)⟩
    apply (hasQuasiInverse_iff E).2
    refine ⟨⟨fun b => ⟨readNT b,sendRead _⟩⟩,⟨?_⟩,⟨?_⟩⟩
    · intro A B a b h
      exact (readSend a).symm.trans ((congrArg readNT h).trans (readSend b))
    · intro F
      obtain ⟨b,h,k⟩ := essential F
      exact ⟨algebra F,⟨⟨b,normNT F,k,h⟩⟩⟩

section Tensor
variable {C : Type s} [Category.{t} C] [MonoidalCategory C]
  (T : Specs.JointFoundations.FND08.D04.Tensors.{w,s,t} C)
  (h : Specs.JointFoundations.FND08.D04.Laws T (id : C → C))
open Specs.JointFoundations.FND08.D04

private lemma postTensor {x : I → C} {y z : C} (a : T.obj x ⟶ y) (b : y ⟶ z) :
    afterOp (P := endo T id h) (x := x) (y := y) (z := z) a ((T.one y).hom ≫ b) = a ≫ b := by
  have e := postUnit (P := endo T id h) (x := x) (z := y) a
  refine Eq.trans ?_ (congrArg (fun r : T.obj x ⟶ y => r ≫ b) e)
  simp only [afterOp,endo,rename,Specs.JointFoundations.FND08.D04.compose,identityOp]
  erw [Category.assoc,Category.assoc,Category.assoc]
  rfl

private lemma priorTensor (hc : Coherent T) {x y : I → C} {z : C}
    (a : ∀ i, x i ⟶ y i) (b : T.obj y ⟶ z) :
    beforeOp (P := endo T id h) (x := x) (y := y) (z := z)
      (fun i => (T.one (x i)).hom ≫ a i) b = T.map a ≫ b := by
  refine Eq.trans ?_ (priorUnit (P := endo T id h) (x := x) (z := z) (T.map a ≫ b))
  simp only [beforeOp,endo,rename,Specs.JointFoundations.FND08.D04.compose,identityOp]
  erw [← hc.comp (X := fun i => T.obj (fun _ : PUnit.{w+1} => x i))
    (Y := x) (Z := y) (fun i => (T.one (x i)).hom) a,Category.assoc]
  rfl

theorem tensorComparison : TensorComparison := by
  intro P C _ _ _ T hc
  let h := JointFoundations.FND08.D04.endomorphism C T hc C id
  refine ⟨h,?_⟩
  intro Q U
  refine ⟨comparison P Q,?_,?_,?_,?_⟩
  · intro x y
    change Function.Bijective (fun a : x ⟶ y => (T.one x).hom ≫ a)
    exact ⟨fun _ _ e => (cancel_epi _).mp e,fun a =>
      ⟨(T.one x).inv ≫ a,(T.one x).hom_inv_id_assoc _⟩⟩
  · intro x
    exact Category.comp_id _
  · intro x y z f g
    exact (Category.assoc (T.one x).hom f g).symm.trans
      (postTensor T h (x := fun _ : PUnit => x) ((T.one x).hom ≫ f) g).symm
  · intro A B r
    constructor
    · rintro ⟨a,ha⟩ I _ x z b
      have h₁ := a.property b
      have h₂ : (fun i => a.val (x i)) = fun i => U (r (x i)) := funext fun i => ha (x i)
      erw [ha z,h₂] at h₁
      exact (postTensor T h (x := A.color ∘ x) (A.map b) (r z)).symm.trans
        (h₁.trans (priorTensor T h hc (x := A.color ∘ x) (y := B.color ∘ x)
          (fun i => r (x i)) (B.map b)))
    · intro H
      refine ⟨⟨fun i => U (r i),?_⟩,fun _ => rfl⟩
      intro I _ x z b
      exact (postTensor T h (x := A.color ∘ x) (A.map b) (r z)).trans
        ((H b).trans (priorTensor T h hc (x := A.color ∘ x) (y := B.color ∘ x)
          (fun i => r (x i)) (B.map b)).symm)

/-- The accepted choice of finite tensors makes the comparison available
without any extra data on the symmetric monoidal category. -/
theorem standardComparison (P : ColoredOperad.{u,v,w}) (C : Type s)
    [Category.{t} C] [MonoidalCategory C] [SymmetricCategory C] :
    let T := Specs.JointFoundations.FND08.TensorOperators.tensors
      JointFoundations.FND08.TensorOperators.choices.{w} C
    ∃ h : Laws T (id : C → C), Comparison P (endo T id h) := by
  intro T
  obtain ⟨h,H⟩ := tensorComparison P C T
    (JointFoundations.FND08.TensorOperators.tensor_coherent _)
  exact ⟨h,H.1⟩

end Tensor
end JointFoundations.FND08.Ordinary
