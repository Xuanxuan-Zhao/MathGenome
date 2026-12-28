import Mathlib.CategoryTheory.Pi.Basic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_02

open CategoryTheory Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Operators
namespace JointFoundations.FND08.Operators
universe u v w
noncomputable section
variable {m n r s p q : FinStar}

private theorem onto {a : m ⟶ r} (ha : IsInert a) : Function.Surjective a.val := by
  rintro (_ | j)
  · exact ⟨none,a.property⟩
  · exact (ha j).exists

private theorem descend {a : m ⟶ r} {b : r ⟶ n} {c : m ⟶ s} {d : s ⟶ n}
    (ha : IsInert a) (hd : IsActive d) (eq : a ≫ b = c ≫ d) :
    ∃ e : pointedSet r → pointedSet s, ∀ i, e (a.val i) = c.val i := by
  choose t ht using onto ha
  refine ⟨fun j => c.val (t j), fun i => ?_⟩
  have zero (l : pointedSet m) (hl : a.val l = none) : c.val l = none := by
    apply (hd _).mp
    have he : b.val (a.val l) = d.val (c.val l) := congrArg (fun z : m ⟶ n => z.val l) eq
    rw [← he, hl, b.property]
  have h := ht (a.val i)
  cases e : a.val i with
  | none => rw [e] at h; exact (zero _ h).trans (zero _ e).symm
  | some j =>
    rw [e] at h
    exact congrArg c.val ((ha j).unique h e)

theorem factorization : Factorization := by
  classical
  constructor
  · intro m n f
    let K := {i : Fin m.size // f.val (some i) ≠ none}
    let := Fintype.ofFinite K
    let r : FinStar := ⟨Fintype.card K⟩
    let e : K ≃ Fin r.size := Fintype.equivFin K
    let a : m ⟶ r := ⟨fun
      | none => none
      | some i => if hi : f.val (some i) ≠ none then some (e ⟨i,hi⟩) else none, rfl⟩
    let b : r ⟶ n := ⟨fun
      | none => none
      | some j => f.val (some (e.symm j).val), rfl⟩
    refine ⟨r,a,b,?_,?_,?_⟩
    · intro j
      refine ⟨some (e.symm j).val, ?_, ?_⟩
      · simp [a, (e.symm j).property]
      rintro (_ | i) hi
      · contradiction
      · change (if h : f.val (some i) ≠ none then some (e ⟨i,h⟩) else none) = some j at hi
        split at hi
        · rw [← Option.some.inj hi, e.symm_apply_apply]
        · contradiction
    · rintro (_ | j)
      · exact iff_of_true rfl rfl
      · exact iff_of_false (e.symm j).property (by simp)
    · apply Subtype.ext
      funext i
      change b.val (a.val i) = f.val i
      cases i with
      | none => exact f.property.symm
      | some i =>
        by_cases hi : f.val (some i) ≠ none
        · simp [a,b,hi]
        · simp [a,b,not_ne_iff.mp hi]
  · intro m n r s a b c d ha hb hc hd eq
    obtain ⟨e,he⟩ := descend ha hd eq
    obtain ⟨t,ht⟩ := descend hc hb eq.symm
    let E : pointedSet r ≃ pointedSet s := ⟨e,t,by
      intro j; obtain ⟨i,rfl⟩ := onto ha j; rw [he, ht], by
      intro j; obtain ⟨i,rfl⟩ := onto hc j; rw [ht, he]⟩
    refine ⟨E, ⟨?_,he,?_⟩, ?_⟩
    · exact (congrArg e a.property.symm).trans ((he none).trans c.property)
    · intro j
      obtain ⟨i,rfl⟩ := onto ha j
      change d.val (e _) = _
      rw [he]
      exact congrArg (fun z : m ⟶ n => z.val i) eq.symm
    · intro E' h
      apply Equiv.ext
      intro j
      obtain ⟨i,rfl⟩ := onto ha j
      exact (h.2.1 i).trans (he i).symm

variable {P : ColoredOperad.{u,v,w}} {I J : Type w} [Finite I] [Finite J]
  {x : I → P.Color} {z : P.Color}

private theorem relabel {e d : J ≃ I} (a : P.Op x z) (h : e = d) :
    HEq (P.reindex e a) (P.reindex d a) := by cases h; rfl

private theorem cancel (e : J ≃ I) (a : P.Op x z) :
    HEq (P.reindex e.symm (P.reindex e a)) a := by
  rw [P.reindex_trans]
  exact (relabel a (Equiv.symm_trans_self e)).trans (heq_of_eq (P.reindex_refl a))

private theorem reBij (e : J ≃ I) (x : I → P.Color) (z : P.Color) :
    Function.Bijective (P.reindex e (x := x) (z := z)) := by
  constructor
  · intro a b h
    exact eq_of_heq ((cancel e a).symm.trans (by rw [h]; exact cancel e b))
  · intro b
    have aux (y : I → P.Color) (hy : y = x) (c : P.Op y z)
        (hc : HEq (P.reindex e c) b) :
        ∃ a : P.Op x z, P.reindex e a = b := by
      subst y
      exact ⟨c,eq_of_heq hc⟩
    exact aux _ (by funext i; simp) (P.reindex e.symm b) (cancel e.symm b)

variable {X : Tuple P m} {Y : Tuple P n} {Z : Tuple P p} {W : Tuple P q}
  {f : m ⟶ n} {g : n ⟶ p} {h : p ⟶ q}

theorem evalBij (X Y : Tuple P m) :
    Function.Bijective (evaluate (X := X) (A := Y)) :=
  Function.Bijective.piMap (f := fun j => P.reindex (idBlock j)
    (x := fun i => X (idx i)) (z := Y j)) (fun _ => reBij _ _ _)

private def ident (X : Tuple P m) : Over P (𝟙 m) X X :=
  ((evalBij X X).2 (fun j => P.unit (X j))).choose

private theorem ident_eval (X : Tuple P m) :
    evaluate (ident X) = fun j => P.unit (X j) :=
  ((evalBij X X).2 (fun j => P.unit (X j))).choose_spec

/-- Pull back through the block decomposition after choosing a singleton in each block. -/
private def flatten (f : m ⟶ n) (g : n ⟶ p) (k : Fin p.size)
    (e : ∀ j, PUnit.{w+1} ≃ Block.{w} f j) :
    Block.{w} g k ≃ Block.{w} (f ≫ g) k :=
  (Equiv.sigmaPUnit _).symm.trans
    ((Equiv.sigmaCongr (Equiv.refl _) (fun j => e (idx j))).trans (splitBlock f g k).symm)

private theorem pre (a : Over P f X Y) (b : Over P g Y Z)
    (e : ∀ j, PUnit.{w+1} ≃ Block.{w} f j)
    (ha : ∀ j, HEq (P.reindex (e j) (a j)) (P.unit (Y j)))
    (hx : ∀ j, X (idx (e j .unit)) = Y j)
    (k : Fin p.size) :
    HEq (P.reindex (flatten f g k e) (compose a b k)) (b k) := by
  have hy : Y = fun j => X (idx (e j .unit)) := funext fun j => (hx j).symm
  subst Y
  unfold compose
  erw [P.reindex_trans]
  let d : ∀ j : Block.{w} g k, PUnit.{w+1} ≃ Block.{w} f (idx j) := fun j => e (idx j)
  let D := Equiv.sigmaCongr (β₁ := fun _ => PUnit.{w+1})
    (β₂ := fun j : Block.{w} g k => Block.{w} f (idx j)) (Equiv.refl _) d
  refine (relabel _ (d := (Equiv.sigmaPUnit _).symm.trans D) ?_).trans ?_
  · apply Equiv.ext; intro i
    exact (splitBlock f g k).apply_symm_apply _
  unfold D
  erw [← P.reindex_trans, P.reindex_subst, P.reindex_refl]
  have hh : (fun j : Block.{w} g k => P.reindex (d j) (a (idx j))) =
      (fun j => P.unit (X (idx (e (idx j) .unit)))) :=
    funext fun j => eq_of_heq (ha (idx j))
  erw [hh, P.subst_unit]
  exact cancel _ _

private theorem leftUnit (a : Over P f X Y) : compose (ident X) a = a := by
  funext j
  have H := pre (ident X) a idBlock (fun i => heq_of_eq (congrFun (ident_eval X) i))
    (fun _ => rfl) j
  have E : flatten.{w} (𝟙 m) f j idBlock = Equiv.refl (Block.{w} f j) := by
    apply Equiv.ext
    intro i
    rfl
  exact eq_of_heq ((heq_of_eq (P.reindex_refl (compose (ident X) a j))).symm.trans
    ((relabel _ E.symm).trans H))

private theorem rightUnit (a : Over P f X Y) : compose a (ident Y) = a := by
  funext k
  unfold compose
  let D := Equiv.sigmaCongr (β₁ := fun _ => Block.{w} f k)
    (β₂ := fun j : Block.{w} (𝟙 n) k => Block.{w} f (idx j)) (idBlock k)
    (fun _ => Equiv.refl _)
  let E := (Equiv.sigmaEquivProd PUnit.{w+1} (Block.{w} f k)).trans (Equiv.punitProd _)
  apply eq_of_heq
  refine (relabel _ (d := E.symm.trans D) ?_).trans ?_
  · apply Equiv.ext
    intro i
    apply (splitBlock f (𝟙 n) k).symm.injective
    exact (splitBlock f (𝟙 n) k).symm_apply_apply _
  unfold D
  have hu := congrFun (ident_eval Y) k
  unfold evaluate at hu
  erw [← P.reindex_trans, P.reindex_subst, hu]
  have hh : (fun _ : PUnit.{w+1} => P.reindex (Equiv.refl _) (a k)) = fun _ => a k :=
    funext fun _ => P.reindex_refl _
  erw [hh]
  erw [P.unit_subst]
  exact cancel _ _

theorem vertical {X Y Z : Tuple P m} (a : Over P (𝟙 m) X Y)
    (b : Over P (𝟙 m) Y Z) :
    evaluate (compose a b) = fun j => unaryComp (evaluate a j) (evaluate b j) := by
  funext k
  unfold evaluate compose unaryComp
  erw [P.reindex_trans]
  let D := Equiv.sigmaCongr (β₁ := fun _ => PUnit.{w+1})
    (β₂ := fun j : Block.{w} (𝟙 m) k => Block.{w} (𝟙 m) (idx j)) (idBlock k)
    (fun _ => idBlock k)
  apply eq_of_heq
  refine (relabel _ (d := (Equiv.sigmaPUnit PUnit.{w+1}).symm.trans D) ?_).trans ?_
  · apply Equiv.ext; intro i; rfl
  unfold D
  erw [← P.reindex_trans, P.reindex_subst]
  rfl

private theorem associative (a : Over P f X Y) (b : Over P g Y Z) (c : Over P h Z W) :
    compose (compose a b) c = compose a (compose b c) := by
  funext l
  let J := Block.{w} h l
  let I := fun j : J => Block.{w} g (idx j)
  let K := fun (j : J) (i : I j) => Block.{w} f (idx i)
  have left := P.reindex_subst (I := fun j => Sigma (K j))
    (I' := fun j : J => Block.{w} (f ≫ g) (idx j))
    (Equiv.refl J) (fun j => splitBlock f g (idx j))
    (x := fun _ t => X (idx t.2)) (c l)
    (fun j => P.subst (I := K j) (x := fun _ i => X (idx i))
      (b (idx j)) (fun i => a (idx i)))
  rw [P.reindex_refl] at left
  have right := P.reindex_subst (I := fun ji : Sigma I => K ji.1 ji.2)
    (I' := fun i : Block.{w} (g ≫ h) l => Block.{w} f (idx i))
    (splitBlock g h l) (fun _ => Equiv.refl _)
    (x := fun _ i => X (idx i))
    (P.subst (I := I) (x := fun _ i => Y (idx i)) (c l) (fun j => b (idx j)))
    (fun ji => a (idx ji.2))
  have hh : (fun i : Block.{w} (g ≫ h) l => P.reindex (Equiv.refl _) (a (idx i))) =
      fun i => a (idx i) := funext fun _ => P.reindex_refl _
  erw [hh] at right
  unfold compose
  have assoc := P.subst_assoc (I := I) (K := K) (x := fun _ i => Y (idx i))
    (a := fun _ _ i => X (idx i)) (c l) (fun j => b (idx j)) (fun _ i => a (idx i))
  erw [← left, ← right, assoc, P.reindex_trans, P.reindex_trans, P.reindex_trans]
  apply eq_of_heq
  apply relabel
  apply Equiv.ext
  intro i
  suffices ∀ t u : (Σ j : J, Sigma (K j)), idx t.2.2 = idx u.2.2 → t = u from this _ _ rfl
  rintro ⟨j,i₁,x⟩ ⟨j₂,i₂,y⟩ he
  have hi : idx i₁ = idx i₂ := Option.some.inj (x.down.property.symm.trans
    ((congrArg (fun t => f.val (some t)) he).trans y.down.property))
  have hj : j = j₂ := ULift.ext (Subtype.ext (Option.some.inj (i₁.down.property.symm.trans
    ((congrArg (fun t => g.val (some t)) hi).trans i₂.down.property))))
  subst j₂
  have ei : i₁ = i₂ := ULift.ext (Subtype.ext hi)
  subst i₂
  have ex : x = y := ULift.ext (Subtype.ext he)
  subst y
  rfl

theorem inertLift (hf : IsInert f) (X : Tuple P m) :
    ∃ a : Over P f X (push hf X),
      (∀ j, P.reindex (oneBlock hf j) (a j) = P.unit (push hf X j)) ∧
      ∀ {p : FinStar} (g : n ⟶ p) (Z : Tuple P p),
        Function.Bijective (fun b : Over P g (push hf X) Z => compose a b) := by
  choose a ha using fun j => (reBij (P := P) (oneBlock hf j) (fun i => X (idx i))
    (push hf X j)).2 (P.unit (push hf X j))
  refine ⟨a,ha,?_⟩
  intro p g Z
  let back : Over P (f ≫ g) X Z → Over P g (push hf X) Z :=
    fun c k => P.reindex (flatten f g k (oneBlock hf)) (c k)
  have hb : Function.Bijective back :=
    Function.Bijective.piMap (f := fun k => P.reindex (flatten f g k (oneBlock hf))
      (x := fun i => X (idx i)) (z := Z k)) (fun _ => reBij _ _ _)
  have inv : Function.LeftInverse back (fun b => compose a b) :=
    fun b => funext fun k => eq_of_heq (pre a b (oneBlock hf)
      (fun j => heq_of_eq (ha j)) (fun _ => rfl) k)
  exact ⟨inv.injective, fun c => ⟨back c, hb.1 (inv _)⟩⟩

@[instance_reducible] def category (P : ColoredOperad.{u,v,w}) : Category.{v} (Objects P) where
  toCategoryStruct := total P ident
  id_comp a := Sigma.ext rfl (heq_of_eq (leftUnit a.2))
  comp_id a := Sigma.ext rfl (heq_of_eq (rightUnit a.2))
  assoc a b c := Sigma.ext rfl (heq_of_eq (associative a.2 b.2 c.2))

def projection (P : ColoredOperad.{u,v,w}) :
    letI := category P
    Objects P ⥤ FinStar := by
  letI := category P
  exact { obj := Sigma.fst, map := fun a => a.1, map_id := fun _ => rfl,
          map_comp := fun _ _ => rfl }

theorem operatorLaws : OperatorLaws.{u,v,w} := by
  intro P
  refine ⟨ident, ⟨category P,rfl⟩, fun _ => ident_eval _, fun a => ⟨leftUnit a,rightUnit a⟩,
    fun a b c => associative a b c, fun hf X => inertLift hf X, fun X Y => evalBij X Y,
    fun a b => vertical a b, ?_, ?_⟩
  · exact ⟨⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext fun i => Fin.elim0 i⟩⟩
  · intro X Y
    exact ⟨⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext fun i => Fin.elim0 i⟩⟩

/-- The strict fiber, using the second components of the total arrows. -/
@[instance_reducible] def fiberCategory (P : ColoredOperad.{u,v,w}) (m : FinStar) :
    Category.{v} (Tuple P m) where
  Hom := Over P (𝟙 m)
  id := ident
  comp := compose
  id_comp := leftUnit
  comp_id := rightUnit
  assoc := associative

private abbrev single (P : ColoredOperad.{u,v,w}) (x : P.Color) : Tuple P ⟨1⟩ := fun _ => x

private theorem realize {x y : P.Color} (a : Unary P x y) :
    ∃ t : Over P (𝟙 _) (single P x) (single P y), evaluate t 0 = a := by
  obtain ⟨t,ht⟩ := (evalBij (single P x) (single P y)).2 (fun _ => a)
  exact ⟨t,congrFun ht 0⟩

/-- Transfer the laws from the singleton fiber along evaluation. -/
@[instance_reducible] def unaryCategory (P : ColoredOperad.{u,v,w}) :
    Category.{v} P.Color where
  Hom := Unary P
  id := P.unit
  comp := unaryComp
  id_comp := by
    intro x y a
    obtain ⟨t,rfl⟩ := realize a
    have h := congrFun (vertical (ident (single P x)) t) 0
    rw [leftUnit, ident_eval] at h
    exact h.symm
  comp_id := by
    intro x y a
    obtain ⟨t,rfl⟩ := realize a
    have h := congrFun (vertical t (ident (single P y))) 0
    rw [rightUnit, ident_eval] at h
    exact h.symm
  assoc := by
    intro x y z d a b c
    obtain ⟨t,rfl⟩ := realize a
    obtain ⟨s,rfl⟩ := realize b
    obtain ⟨r,rfl⟩ := realize c
    have h := congrArg (fun a => evaluate a 0) (associative t s r)
    simp only [vertical] at h
    exact h

/-- Identity on tuples and bijective on each hom by evalBij. -/
def fiberToProduct (P : ColoredOperad.{u,v,w}) (m : FinStar) :
    @Functor (Tuple P m) (fiberCategory P m) (Fin m.size → P.Color)
      (@CategoryTheory.pi _ (fun _ => P.Color) (fun _ => unaryCategory P)) :=
  @CategoryTheory.Functor.mk _ (fiberCategory P m) _
    (@CategoryTheory.pi (Fin m.size) (fun _ => P.Color) (fun _ => unaryCategory P))
    (fun X => X) (fun {_ _} a => evaluate a) ident_eval (fun a b => vertical a b)

end
end JointFoundations.FND08.Operators
