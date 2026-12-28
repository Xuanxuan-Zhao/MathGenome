import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SimplicialOperators
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SpaceOperads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Coherent
import Batteries.Tactic.OpenPrivate

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08.SOp
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.SOp
open Specs.JointFoundations.FND08.Operators JointFoundations.FND08.Operators
open private ident ident_eval leftUnit rightUnit associative reBij from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_02
universe u v w s t
variable (P : SimplicialOperad.{u,v,w}) {m n p : FinStar}
  {d e : SimplexCategoryᵒᵖ} {f : m ⟶ n} {g : n ⟶ p}
  {X : Family P m} {Y : Family P n} {Z : Family P p}

theorem comp_nat (θ : d ⟶ e) (a : (part P f X Y).obj d) (b : (part P g Y Z).obj d) :
    (part P (f ≫ g) X Z).map θ (compose (P := level P d) (f := f) (g := g)
      (X := X) (Y := Y) (Z := Z) a b) =
    compose (P := level P e) (f := f) (g := g) (X := X) (Y := Y) (Z := Z)
      ((part P f X Y).map θ a) ((part P g Y Z).map θ b) := by
  funext k
  let I := fun j : Block.{w} g k => Block.{w} f (idx j)
  let x := fun (j : Block.{w} g k) (i : I j) => X (idx i)
  have h := P.subst_natural θ (I := I) (x := x) (y := fun j => Y (idx j)) (z := Z k)
    (b k) (fun j => a (idx j))
  exact (P.reindex_natural θ (splitBlock f g k) (x := fun t : Sigma I => x t.1 t.2)
    (z := Z k) _).trans (congrArg (P.reindex (splitBlock f g k)
      (x := fun t : Sigma I => x t.1 t.2) (z := Z k)) h)

def one (X : Obj P) : 𝟙_ SSet.{v} ⟶ hom P X X where
  app d := ↾fun _ => ⟨𝟙 _, ident (P := level P d) X.2⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro _
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply (evalBij (P := level P e) X.2 X.2).1
    refine (ident_eval (P := level P e) X.2).trans ?_
    funext j
    have h := congrFun (ident_eval (P := level P d) X.2) j
    exact (P.reindex_natural θ (idBlock j) (x := fun i => X.2 (idx i)) (z := X.2 j)
      (ident (P := level P d) X.2 j)).symm.trans
        ((congrArg ((P.Op (fun _ : PUnit.{w+1} => X.2 j) (X.2 j)).map θ) h).trans
          (P.unit_natural θ _)) |>.symm

def mul (X Y Z : Obj P) : hom P Y Z ⊗ hom P X Y ⟶ hom P X Z where
  app d := ↾fun a => ⟨a.2.1 ≫ a.1.1, compose (P := level P d) (X := X.2) (Y := Y.2)
    (Z := Z.2) (f := a.2.1) (g := a.1.1) a.2.2 a.1.2⟩
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Sigma.ext rfl (heq_of_eq (comp_nat P (X := X.2) (Y := Y.2) (Z := Z.2)
      (f := a.2.1) (g := a.1.1) θ a.2.2 a.1.2).symm)

instance category : SimplicialCategory.{v} (Obj P) where
  Hom := hom P
  id := one P
  comp := mul P
  left_unit X Y := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    exact Sigma.ext rfl (heq_of_eq (rightUnit (P := level P d) (X := X.2) (Y := Y.2)
      (f := a.1) a.2))
  right_unit X Y := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    exact Sigma.ext rfl (heq_of_eq (leftUnit (P := level P d) (X := X.2) (Y := Y.2)
      (f := a.1) a.2))
  assoc X Y Z W := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    exact Sigma.ext rfl (heq_of_eq (associative (P := level P d) (X := X.2) (Y := Y.2)
      (Z := Z.2) (W := W.2) (f := a.2.2.1) (g := a.2.1.1) (h := a.1.1)
      a.2.2.2 a.2.1.2 a.1.2).symm)

attribute [local instance] base

def projection : SimplicialFunctor (Obj P) FinStar where
  obj := Sigma.fst
  map _ _ := { app := fun _ => ↾fun a => ⟨a.1⟩, naturality := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem realizes : Realizes P (category P) :=
  ⟨rfl, fun X d => ⟨_, ident_eval (P := level P d) X.2, HEq.rfl⟩,
    fun _ _ _ _ => HEq.rfl, projection P, rfl, fun _ _ _ => HEq.rfl⟩

theorem construction : Construction.{u,v,w} := fun P => ⟨_, realizes P⟩

theorem discrete : Specs.JointFoundations.FND08.SOp.Discrete.{u,v,w} := fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩

variable {P} {Q : SimplicialOperad.{s,v,w}} (F : P.Hom Q)

def onHom (X Y : Obj P) :
    hom P X Y ⟶ hom Q ⟨X.1,F.color ∘ X.2⟩ ⟨Y.1,F.color ∘ Y.2⟩ where
  app d := ↾fun a => ⟨a.1, fun j => F.map (n := d)
    (x := fun i : Block.{w} a.1 j => X.2 (idx i)) (z := Y.2 j) (a.2 j)⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    exact (F.natural θ (x := fun i : Block.{w} a.1 j => X.2 (idx i))
      (z := Y.2 j) (a.2 j)).symm

def induced : SimplicialFunctor (Obj P) (Obj Q) where
  obj X := ⟨X.1,F.color ∘ X.2⟩
  map := onHom F
  map_id X := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro _
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply (evalBij (P := level Q d) (F.color ∘ X.2) (F.color ∘ X.2)).1
    refine Eq.trans ?_ (ident_eval (P := level Q d) (F.color ∘ X.2)).symm
    funext j
    have h := congrFun (ident_eval (P := level P d) X.2) j
    exact (F.map_reindex (n := d) (idBlock j) (x := fun i => X.2 (idx i)) (z := X.2 j)
      (ident (P := level P d) X.2 j)).symm.trans
        ((congrArg (F.map (n := d) (x := fun _ : PUnit.{w+1} => X.2 j) (z := X.2 j)) h).trans
          (F.map_unit _))
  map_comp X Y Z := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext k
    let f := a.2.1
    let g := a.1.1
    let I := fun j : Block.{w} g k => Block.{w} f (idx j)
    let x := fun (j : Block.{w} g k) (i : I j) => X.2 (idx i)
    have h := F.map_subst (n := d) (I := I) (x := x) (y := fun j => Y.2 (idx j))
      (z := Z.2 k) (a.1.2 k) (fun j => a.2.2 (idx j))
    exact (F.map_reindex (n := d) (splitBlock f g k)
      (x := fun t : Sigma I => x t.1 t.2) (z := Z.2 k) _).trans
        (congrArg (Q.reindex (n := d) (splitBlock f g k)
          (x := fun t : Sigma I => F.color (x t.1 t.2)) (z := F.color (Z.2 k))) h)

theorem overBase : HC.comp (induced F) (projection Q) = projection P := rfl

def identityMap (P : SimplicialOperad.{u,v,w}) : P.Hom P where
  color := id
  map a := a
  natural := by intros; rfl
  map_reindex := by intros; rfl
  map_unit := by intros; rfl
  map_subst := by intros; rfl

def compositeMap {R : SimplicialOperad.{t,v,w}} (G : Q.Hom R) : P.Hom R where
  color := G.color ∘ F.color
  map a := G.map (F.map a)
  natural θ _ _ _ _ a := (G.natural θ (F.map a)).trans (congrArg G.map (F.natural θ a))
  map_reindex e _ _ a := by rw [F.map_reindex, G.map_reindex]
  map_unit z := by rw [F.map_unit, G.map_unit]; rfl
  map_subst b a := by rw [F.map_subst, G.map_subst]

theorem induced_id (P : SimplicialOperad.{u,v,w}) :
    induced (identityMap P) = HC.identity (Obj P) := rfl

theorem induced_comp {R : SimplicialOperad.{t,v,w}} (G : Q.Hom R) :
    induced (compositeMap F G) = HC.comp (induced F) (induced G) := rfl

theorem functorial : Functorial.{u,v,w,s} :=
  fun P Q F => ⟨_,_,realizes P,realizes Q,induced F,rfl,fun _ _ _ => HEq.rfl⟩


theorem fibers : Fibers.{u,v,w} := by
  intro P m
  refine ⟨?_, fun _ _ _ _ a b => vertical a b⟩
  intro X Y
  refine ⟨NatIso.ofComponents (fun d =>
    (Equiv.ofBijective _ (evalBij (P := level P d) X Y)).toIso) ?_, fun _ _ => rfl⟩
  intro d e θ
  apply ConcreteCategory.hom_ext
  intro a
  funext j
  exact (P.reindex_natural θ (idBlock j) (x := fun i => X (idx i)) (z := Y j) (a j)).symm

theorem inert : Inert.{u,v,w} := by
  intro P m n f hf X
  let Y := imageTuple P hf X
  choose a ha hb using fun d => inertLift (P := level P d) hf X
  have nat {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) :
      (part P f X Y).map θ (a d) = a e := by
    funext j
    apply (reBij (P := level P e) (oneBlock hf j) (fun i => X (idx i)) (Y j)).1
    refine Eq.trans ?_ (ha e j).symm
    exact (P.reindex_natural θ (oneBlock hf j) (x := fun i => X (idx i)) (z := Y j)
      (a d j)).symm.trans ((congrArg ((P.Op (fun _ : PUnit.{w+1} => Y j) (Y j)).map θ)
        (ha d j)).trans (P.unit_natural θ _))
  refine ⟨{ app := fun d => ↾fun _ => a d
            naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ (fun _ => (nat θ).symm) },
    ha, ?_⟩
  intro p g Z
  refine ⟨NatIso.ofComponents (fun d =>
    (Equiv.ofBijective _ (hb d g Z)).toIso) ?_, fun _ _ => rfl⟩
  intro d e θ
  apply ConcreteCategory.hom_ext
  intro b
  have h := comp_nat P (f := f) (g := g) (X := X) (Y := Y) (Z := Z) θ (a d) b
  rw [nat θ] at h
  exact h.symm

open SSet
variable (P) (A B : Obj P)

def includePart (f : A.1 ⟶ B.1) : part P f A.2 B.2 ⟶ hom P A B where
  app _ := ↾fun a => ⟨f,a⟩
  naturality _ _ _ := rfl

theorem cancelPart (f : A.1 ⟶ B.1) {T : SSet.{v}} {a b : T ⟶ part P f A.2 B.2}
    (h : a ≫ includePart P A B f = b ≫ includePart P A B f) : a = b := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact Sigma.mk.inj_iff.mp (show (⟨f,a.app d x⟩ : (hom P A B).obj d) =
    ⟨f,b.app d x⟩ from ConcreteCategory.congr_hom (NatTrans.congr_app h d) x) |>.2 |>
      eq_of_heq

def coord (f : m ⟶ n) (X : Family P m) (Y : Family P n) (j : Fin n.size) :
    part P f X Y ⟶ P.Op (fun i : Block.{w} f j => X (idx i)) (Y j) where
  app _ := ↾fun a => a j
  naturality _ _ _ := rfl

theorem partKan (hP : ∀ {I : Type w} [Finite I] (x : I → P.Color) z,
    IsKanComplex (P.Op x z)) (f : m ⟶ n) (X : Family P m) (Y : Family P n) :
    IsKanComplex (part P f X Y) := by
  apply KanComplex.iff.mpr
  intro r i a ha
  have hc (j : Fin n.size) : horn.IsCompatible (i := i)
      (fun k hk => a k hk ≫ coord P f X Y j) := by
    cases r with
    | zero => trivial
    | succ r =>
      rw [horn.isCompatible_iff]
      intro l k hl hk h
      rw [← Category.assoc, ← Category.assoc, ha.δ_pred_comp l k hl hk h]
  choose b hb using fun j => @horn.IsCompatible.exists_lift_of_kanComplex _ _ _ _
    (hP _ _) (hc j)
  refine ⟨{ app := fun d => ↾fun x j => (b j).app d x
            naturality := ?_ }, ?_⟩
  · intro d e θ
    apply ConcreteCategory.hom_ext
    intro x
    funext j
    exact ConcreteCategory.congr_hom ((b j).naturality θ) x
  · intro k hk
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    funext j
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hb j k hk) d) x


/-- A face has the same pointed map as the simplex it bounds. -/
def label {r : ℕ} (a : Δ[r] ⟶ hom P A B) : A.1 ⟶ B.1 :=
  (SSet.yonedaEquiv a).1

lemma label_face {r : ℕ} (a : Δ[r+1] ⟶ hom P A B) (k : Fin (r+2)) :
    label P A B (stdSimplex.δ k ≫ a) = label P A B a := by
  unfold label
  rw [stdSimplex.yonedaEquiv_δ_comp]
  rfl

lemma sharedLabel {r : ℕ} {i : Fin (r+2)}
    {a : ∀ j : Fin (r+2), j ≠ i → (Δ[r] ⟶ hom P A B)} (ha : horn.IsCompatible a)
    (j k : Fin (r+2)) (hj : j ≠ i) (hk : k ≠ i) :
    label P A B (a j hj) = label P A B (a k hk) := by
  cases r with
  | zero =>
    have : j = k := by omega
    subst k
    rfl
  | succ r =>
    have aux (l t : Fin (r+3)) (hl : l ≠ i) (ht : t ≠ i) (h : l < t) :
        label P A B (a l hl) = label P A B (a t ht) := by
      have E := congrArg (label P A B) (ha.δ_pred_comp l t hl ht h)
      rwa [label_face, label_face] at E
    rcases lt_trichotomy j k with h|h|h
    · exact aux j k hj hk h
    · subst k; rfl
    · exact (aux k j hk hj h).symm

lemma factorSimplex {r : ℕ} (a : Δ[r] ⟶ hom P A B)
    (f : A.1 ⟶ B.1) (h : label P A B a = f) :
    ∃ b : Δ[r] ⟶ part P f A.2 B.2, b ≫ includePart P A B f = a := by
  subst f
  refine ⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv a).2, ?_⟩
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

theorem kan : Kan.{u,v,w} := by
  intro P hP A B
  apply KanComplex.iff.mpr
  intro r i a ha
  obtain ⟨k,hk⟩ : ∃ k : Fin (r+2), k ≠ i := by
    by_cases h : i = 0
    · subst i; exact ⟨⟨1,by omega⟩, by simp⟩
    · exact ⟨0, Ne.symm h⟩
  let f := label P A B (a k hk)
  choose b hb using fun j hj => factorSimplex P A B (a j hj) f
    (sharedLabel P A B ha j k hj hk)
  have hc : horn.IsCompatible b := by
    cases r with
    | zero => trivial
    | succ r =>
      rw [horn.isCompatible_iff]
      intro l t hl ht h
      apply cancelPart P A B f
      rw [Category.assoc, Category.assoc, hb, hb]
      exact ha.δ_pred_comp l t hl ht h
  have := partKan P hP f A.2 B.2
  obtain ⟨c,hc'⟩ := hc.exists_lift_of_kanComplex
  refine ⟨c ≫ includePart P A B f, fun j hj => ?_⟩
  rw [← Category.assoc, hc' j hj, hb]

end JointFoundations.FND08.SOp
