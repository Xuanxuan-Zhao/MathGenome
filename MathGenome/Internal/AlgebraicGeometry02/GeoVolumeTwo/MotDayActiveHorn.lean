import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayActiveHorn
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMixedTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOperations

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveRestriction
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.FlagAction
open Mot Mot.SmallCategories MotMappingCore MotMappingCore.Pointwise SSet Opposite
variable {A B : SSet.{v}} {n m l : SimplexCategory} {i j k : Index n}

private lemma coreEncode [B.Quasicategory] (a : Mot.Family ⦋1⦌ A B) (h : CoreFamily a) :
    Good (Core.encode a) := by
  apply detect
  intro x
  have w := Prism.evaluate_un (Core.encode a) x
  rw [Prism.un,Core.encode,Equiv.symm_apply_apply,uncurry_curry] at w
  have z := congrArg SSet.yonedaEquiv w
  rw [Equiv.apply_symm_apply] at z
  rw [Core.encode,z]
  change Good (a.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), A.map (⦋1⦌.const ⦋0⦌ 0).op x))
  rw [show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  exact h _ _

abbrev Simplex (n : SimplexCategory) := CoherentSimplex SSet.Quasicategory.{v} true n
variable (X : Simplex.{v} n)

lemma act_map (s : Flag n m) (h : Admissible i j s) (α : l ⟶ m)
    (h' : Admissible i j (s ∘ α.toOrderHom)) :
    (Mapping _ _).map α.op (Core.encode (X.act i j m s h)) =
      Core.encode (X.act i j l _ h') := by
  apply Function.LeftInverse.injective (@Core.encode_family _ _ l)
  rw [Core.family_natural,Core.family_encode,Core.family_encode,X.natural _ _ _ _ h]

def actions (i j : Index n) :
    Core.flags i j ⟶ (core (Mapping (X.ob i).val (X.ob j).val)).toSSet where
  app m := ↾fun s => ⟨Core.encode (X.act i j _ s.down.val s.down.property),by
    intro α
    let h : Admissible i j (s.down.val ∘ α.toOrderHom) :=
      ⟨s.down.property.1.comp α.toOrderHom.monotone,fun t => s.down.property.2 _⟩
    rw [act_map X _ _ α h]
    have : (X.ob j).val.Quasicategory := (X.ob j).property
    exact coreEncode _ (X.inv _ _ _ _ h rfl)⟩
  naturality := by
    intro m l α
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact (act_map X _ s.down.property α.unop
      (((Core.flags i j).map α s).down.property)).symm

lemma recover (s : Flag n m) (h : Admissible i j s) :
    Core.action (actions X i j) h = X.act i j _ s h :=
  Core.family_encode _

def add (k : Index n) (s : Flag n m) (t : Index m →o Fin 2) : Flag n m :=
  fun a => s a ∪ {x | x = k ∧ t a = 1}

lemma add_ok (p : i ≤ k) (q : k ≤ j) {s : Flag n m} (h : Admissible i j s)
    (t : Index m →o Fin 2) : Admissible i j (add k s t) := by
  constructor
  · intro a b e x hx
    rcases hx with hx | ⟨rfl,ht⟩
    · exact Or.inl (h.1 e hx)
    · have w := t.monotone e
      exact Or.inr ⟨rfl,by omega⟩
  · intro a
    refine ⟨Or.inl (h.2 a).1,Or.inl (h.2 a).2.1,?_⟩
    rintro x (hx | ⟨rfl,_⟩)
    · exact (h.2 a).2.2 hx
    · exact ⟨p,q⟩

def insertAt (p : i ≤ k) (q : k ≤ j) : Core.flags.{v} i j ⊗ Δ[1] ⟶ Core.flags i j where
  app _ := ↾fun x => ⟨⟨_,add_ok p q x.1.down.property (stdSimplex.asOrderHom x.2)⟩⟩
  naturality _ _ _ := rfl

lemma insert_zero (p : i ≤ k) (q : k ≤ j) : ι₀ ≫ insertAt.{v} p q = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  apply Subtype.ext
  funext a
  change s.down.val a ∪ {x | x = k ∧ (0 : Fin 2) = 1} = s.down.val a
  simp

def through (p : i ≤ k) (q : k ≤ j) := ι₁ ≫ insertAt.{v} p q

lemma through_apply (p : i ≤ k) (q : k ≤ j) (s : (Core.flags.{v} i j).obj (op m)) (a : Index m) :
    ((through p q).app _ s).down.val a = s.down.val a ∪ {k} := by
  change s.down.val a ∪ {x | x = k ∧ (1 : Fin 2) = 1} = _
  simp

lemma insert_fixed (p : i ≤ k) (q : k ≤ j) (s : (Core.flags.{v} i j).obj (op m))
    (h : ∀ a, k ∈ s.down.val a) (t : Δ[1].obj (op m)) :
    (insertAt p q).app _ (s,t) = s := by
  apply ULift.ext
  apply Subtype.ext
  funext a
  exact Set.union_eq_self_of_subset_right (by rintro x ⟨rfl,_⟩; exact h a)

open MotMappingCore.LongHom (part part_ok part_join)

lemma split_run (p : i ≤ k) (q : k ≤ j) (s : Flag n m) (h : Admissible i j s)
    (w : ∀ a, k ∈ s a) (x : (X.ob i).val.obj (op m)) :
    run (X.act i j m s h) x =
      run (X.act k j m (part s k j) (part_ok h.1 w (fun t => (h.2 t).2.1) q))
        (run (X.act i k m (part s i k) (part_ok h.1 (fun t => (h.2 t).1) w p)) x) := by
  apply X.comp
  intro a
  rw [← part_join s p q,part,Set.inter_eq_self_of_subset_left (h.2 a).2.2]

def homotopy (p : i ≤ k) (q : k ≤ j) :=
  insertAt p q ≫ actions X i j

lemma start (p : i ≤ k) (q : k ≤ j) :
    ι₀ ≫ homotopy X p q = actions X i j := by
  rw [homotopy,← Category.assoc,insert_zero,Category.id_comp]

lemma stop (p : i ≤ k) (q : k ≤ j) :
    ι₁ ≫ homotopy X p q = through p q ≫ actions X i j := rfl

lemma through_mem (p : i ≤ k) (q : k ≤ j) (s : (Core.flags.{v} i j).obj (op m))
    (a : Index m) : k ∈ ((through p q).app _ s).down.val a := by
  rw [through_apply]
  exact Or.inr rfl

theorem stop_run (p : i ≤ k) (q : k ≤ j) (s : (Core.flags.{v} i j).obj (op m))
    (x : (X.ob i).val.obj (op m)) :
    let z := ((through p q).app _ s).down
    let h := z.property
    let w := through_mem p q s
    run (Core.family (((ι₁ ≫ homotopy X p q).app _ s).val)) x =
      run (X.act k j m (part z.val k j) (part_ok h.1 w (fun t => (h.2 t).2.1) q))
        (run (X.act i k m (part z.val i k) (part_ok h.1 (fun t => (h.2 t).1) w p)) x) := by
  let z := ((through p q).app _ s).down
  change run (Core.family (Core.encode (X.act i j m z.val z.property))) x = _
  rw [Core.family_encode]
  exact split_run X p q _ z.property (through_mem p q s) x

def reindex (α : n ⟶ l) (i j : Index n) :
    Core.flags.{v} i j ⟶ Core.flags (α.toOrderHom i) (α.toOrderHom j) where
  app _ := ↾fun s => ⟨⟨_,admissible_image α s.down.property⟩⟩
  naturality _ _ _ := rfl

lemma insert_reindex (α : n ⟶ l) (p : i ≤ k) (q : k ≤ j) :
    insertAt.{v} p q ≫ reindex α i j =
      (reindex α i j ▷ Δ[1]) ≫ insertAt (α.toOrderHom.monotone p) (α.toOrderHom.monotone q) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply ULift.ext
  apply Subtype.ext
  funext a
  change α.toOrderHom '' (z.1.down.val a ∪ {x | x = k ∧ stdSimplex.asOrderHom z.2 a = 1}) =
    α.toOrderHom '' z.1.down.val a ∪ {x | x = α.toOrderHom k ∧ stdSimplex.asOrderHom z.2 a = 1}
  rw [Set.image_union]
  by_cases h : stdSimplex.asOrderHom z.2 a = 1 <;> simp [h]

lemma actions_restrict (α : l ⟶ n) (a b : Index l) :
    actions (X.restrict α) a b =
      reindex α a b ≫ actions X (α.toOrderHom a) (α.toOrderHom b) := rfl

lemma homotopy_restrict (α : l ⟶ n) {a b c : Index l} (p : a ≤ b) (q : b ≤ c) :
    homotopy (X.restrict α) p q =
      (reindex α a c ▷ Δ[1]) ≫ homotopy X (α.toOrderHom.monotone p) (α.toOrderHom.monotone q) := by
  rw [homotopy,actions_restrict]
  erw [← Category.assoc,insert_reindex,Category.assoc]

end GeoVolumeTwo.MotDay.Restriction.FlagAction
namespace GeoVolumeTwo.MotDay.Restriction.FlagAction
open Mot SSet Opposite
universe w
variable {n m l : SimplexCategory} {i j k : Index n} {T U : SSet.{v}}
    {I : Type w}

def augment (s : Flag n m) (r : I → Set.Icc i j) (t : I → Index m →o Fin 2) : Flag n m :=
  fun a => s a ∪ {x | ∃ d, (r d).val = x ∧ t d a = 1}

lemma augment_ok {s : Flag n m} (h : Admissible i j s)
    (r : I → Set.Icc i j) (t : I → Index m →o Fin 2) :
    Admissible i j (augment s r t) := by
  constructor
  · intro a b e x hx
    rcases hx with hx | ⟨d,rfl,ht⟩
    · exact Or.inl (h.1 e hx)
    · have w := (t d).monotone e
      exact Or.inr ⟨d,rfl,by omega⟩
  · intro a
    refine ⟨Or.inl (h.2 a).1,Or.inl (h.2 a).2.1,?_⟩
    rintro x (hx | ⟨d,rfl,_⟩)
    · exact (h.2 a).2.2 hx
    · exact (r d).property

/-- All cuts can vary simultaneously. Repetitions are allowed, which
matters when passing a family of cuts through a degeneracy. -/
def insertMany (r : I → Set.Icc i j) (t : I → (T ⟶ Δ[1])) :
    Core.flags i j ⊗ T ⟶ Core.flags i j where
  app m := ↾fun z => ⟨⟨_,augment_ok z.1.down.property r
    (fun d => stdSimplex.asOrderHom ((t d).app m z.2))⟩⟩
  naturality := by
    intro m l α
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    funext a
    change augment (z.1.down.val ∘ α.unop.toOrderHom) r
      (fun d => stdSimplex.asOrderHom ((t d).app l (T.map α z.2))) a = _
    simp only [NatTrans.naturality_apply]
    rfl

def moveCuts (α : n ⟶ l) (r : I → Set.Icc i j) :
    I → Set.Icc (α.toOrderHom i) (α.toOrderHom j) :=
  fun d => ⟨α.toOrderHom (r d).val,α.toOrderHom.monotone (r d).property.1,
    α.toOrderHom.monotone (r d).property.2⟩

lemma insertMany_reindex (α : n ⟶ l) (r : I → Set.Icc i j) (t : I → (T ⟶ Δ[1])) :
    insertMany r t ≫ reindex α i j =
      (reindex α i j ▷ T) ≫ insertMany (moveCuts α r) t := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply ULift.ext
  apply Subtype.ext
  funext a
  let u := fun d => stdSimplex.asOrderHom ((t d).app m z.2)
  change α.toOrderHom '' (z.1.down.val a ∪ {x | ∃ d, (r d).val = x ∧ u d a = 1}) =
    α.toOrderHom '' z.1.down.val a ∪ {x | ∃ d, α.toOrderHom (r d).val = x ∧ u d a = 1}
  rw [Set.image_union]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨d,rfl,h⟩,rfl⟩
    exact ⟨d,rfl,h⟩
  · rintro ⟨d,rfl,h⟩
    exact ⟨_,⟨d,rfl,h⟩,rfl⟩

lemma insertMany_pre (r : I → Set.Icc i j) (t : I → (T ⟶ Δ[1])) (g : U ⟶ T) :
    (Core.flags i j ◁ g) ≫ insertMany r t = insertMany r (fun d => g ≫ t d) := rfl

lemma insertMany_zero (r : I → Set.Icc i j) :
    insertMany r (fun _ => SSet.const (X := T) (stdSimplex.const 1 0 _)) = fst _ _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply ULift.ext
  apply Subtype.ext
  funext a
  change z.1.down.val a ∪ {x | ∃ d, (r d).val = x ∧ (0 : Fin 2) = 1} = _
  simp
  rfl

open MotMappingCore.LongHom (part part_ok)

/-- On the overlap of any number of composition faces the same action
is a composite at every forced cut. -/
theorem simultaneous (X : Simplex.{v} n) (r : I → Set.Icc i j) (t : I → (T ⟶ Δ[1]))
    (s : (Core.flags.{v} i j).obj (op m)) (z : T.obj (op m)) (d : I)
    (hd : ∀ a, stdSimplex.asOrderHom ((t d).app _ z) a = 1) :
    let y := ((insertMany r t).app _ (s,z)).down
    let h := y.property
    ∃ w : ∀ a, (r d).val ∈ y.val a, ∀ x,
      run (Core.family (((insertMany r t ≫ actions X i j).app _ (s,z)).val)) x =
        run (X.act _ j m (part y.val (r d).val j)
          (part_ok h.1 w (fun a => (h.2 a).2.1) (r d).property.2))
          (run (X.act i _ m (part y.val i (r d).val)
            (part_ok h.1 (fun a => (h.2 a).1) w (r d).property.1)) x) := by
  let y := ((insertMany r t).app _ (s,z)).down
  have w : ∀ a, (r d).val ∈ y.val a := fun a => Or.inr ⟨d,rfl,hd a⟩
  refine ⟨w, fun x => ?_⟩
  change run (Core.family (Core.encode (X.act i j m y.val y.property))) x = _
  rw [Core.family_encode]
  exact split_run X (r d).property.1 (r d).property.2 _ y.property w x

end GeoVolumeTwo.MotDay.Restriction.FlagAction
namespace GeoVolumeTwo.MotDay.Restriction.Boundary
open Mot Mot.SmallCategories MotMappingCore MotMappingCore.Pointwise
open FlagAction Opposite SSet
open MotMappingCore.LongHom (singletonFlag part part_ok part_join Fixes retractFlag
  shortVisible Known Visible Missing adapted)
open MotCategoriesQuasi (diagram_ext evaluateFlag fixedAction moveComp moveNat)
variable {n m l : SimplexCategory} {a b c i : Index n} {s : Flag n m}
abbrev last (n : SimplexCategory) : Index n := Fin.last n.len
abbrev SpaceOf (A B : InfinityCategory.{v}) :=
  (core (Mapping A.val B.val)).toSSet
variable (X : Simplex.{v} n)
abbrev Long := Core.flags (0 : Index n) (last n) ⟶ SpaceOf (X.ob 0) (X.ob (last n))

def replace (d : Long X) (a b : Index n) :
    Core.flags a b ⟶ SpaceOf (X.ob a) (X.ob b) :=
  if h : a = 0 ∧ b = last n then
    by obtain ⟨rfl,rfl⟩ := h; exact d
  else actions X a b

lemma short (d : Long X) (e : a ≠ 0 ∨ b ≠ last n) :
    replace X d a b = actions X a b := by
  rw [replace,dite_eq_right (by tauto)]

lemma long (d : Long X) : replace X d 0 (last n) = d := by
  rw [replace,dite_eq_left ⟨rfl,rfl⟩]

def Retains (d : Long X) : Prop :=
  ∀ (m : SimplexCategory) (s : Flag n m) (h : Admissible 0 (last n) s),
    (∃ j, 0 < j ∧ j < last n ∧ ∀ t, j ∈ s t) →
    Core.action d h = X.act _ _ _ _ h

lemma actionGood {A B : SSet.{v}} {p : Core.flags a b ⟶ (core (Mapping A B)).toSSet}
    (h : Admissible a b s) : CoreFamily (Core.action p h) := by
  let x := (p.app _ (ULift.up (⟨s,h⟩ : {s : Flag n m // Admissible a b s})))
  intro α y
  have k := x.property α
  let e := Edge.mk' ((Mapping A B).map α.op x.val)
  have : IsIso (HomotopyCategory.homMk e) := k
  have w := good_map (MappingCore.evaluate B y) (show Good e.edge from k)
  change Good ((MappingCore.evaluate B y).app _ ((Mapping A B).map α.op x.val)) at w
  rw [NatTrans.naturality_apply] at w
  have r := Prism.evaluate_un x.val y
  have u := ConcreteCategory.congr_hom (NatTrans.congr_app r (op ⦋1⦌)) (stdSimplex.objEquiv.symm α)
  exact (show Good ((Core.family x.val).app _ (stdSimplex.objEquiv.symm α,A.σ 0 y)) from by
    rw [← show (SSet.const (X := stdSimplex.obj m) y).app _ (stdSimplex.objEquiv.symm α) = A.σ 0 y from
      congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => A.map f.op y) (Subsingleton.elim _ _)]
    exact (congrArg Good u).mp w)

lemma actionNat {A B : SSet.{v}} (p : Core.flags a b ⟶ (core (Mapping A B)).toSSet)
    (h : Admissible a b s) (α : l ⟶ m) (g : Admissible a b (s ∘ α.toOrderHom)) :
    Core.action p g = (stdSimplex.map α ▷ A) ≫ Core.action p h := by
  let z : (Core.flags.{v} a b).obj (op m) := ⟨⟨s,h⟩⟩
  change Core.family (p.app _ ((Core.flags a b).map α.op z)).val = _
  rw [NatTrans.naturality_apply]
  exact Core.family_natural (p.app _ z).val α

variable (d : Long X)
lemma retain_all (hd : Retains X d) (h : Admissible a b s)
    (k : ∃ j, a < j ∧ j < b ∧ ∀ t, j ∈ s t) :
    Core.action (replace X d a b) h = X.act _ _ _ _ h := by
  by_cases e : a = 0 ∧ b = last n
  · obtain ⟨rfl,rfl⟩ := e
    rw [long]
    exact hd m s h k
  · rw [short _ _ (by tauto : a ≠ 0 ∨ b ≠ last n),recover]

lemma retain_unit (pos : 0 < last n) (h : Admissible a a s)
    (x : (X.ob a).val.obj (op m)) : run (Core.action (replace X d a a) h) x = x := by
  have e : a ≠ 0 ∨ a ≠ last n := by
    by_cases ha : a = 0
    · exact Or.inr (ha ▸ pos.ne)
    · exact Or.inl ha
  rw [short _ _ e,recover]
  exact X.unit _ _ _ h (singletonFlag h) x

def rebuild (pos : 0 < last n) (hd : Retains X d) : Simplex.{v} n where
  ob := X.ob
  act a b _ _ h := Core.action (replace X d a b) h
  inv _ _ _ _ h _ := actionGood h
  natural _ _ _ _ h _ α g := actionNat _ h α g
  unit _ _ _ h _ := retain_unit X d pos h
  comp := by
    intro a b c m s t r h g u e x
    by_cases l : a = b
    · subst b
      have hr : r = t := by
        funext j
        rw [e,singletonFlag h j,Set.union_eq_self_of_subset_left
          (Set.singleton_subset_iff.mpr (g.2 j).1)]
      subst r
      rw [retain_unit X d pos h]
    by_cases w : b = c
    · subst c
      have hr : r = s := by
        funext j
        rw [e,singletonFlag g j,Set.union_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
      subst r
      rw [retain_unit X d pos g]
    have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 l
    have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 w
    have cut : ∃ j, a < j ∧ j < c ∧ ∀ t, j ∈ r t :=
      ⟨b,ab,bc,fun j => by rw [e]; exact Or.inl (h.2 j).2.1⟩
    rw [retain_all _ _ hd u cut,
      short X d (.inr (bc.trans_le (Fin.le_last _)).ne : a ≠ 0 ∨ b ≠ last n),
      short X d (.inl ((Fin.zero_le _).trans_lt ab).ne' : b ≠ 0 ∨ c ≠ last n),recover,recover]
    exact X.comp _ _ _ _ _ _ _ h g u e x

abbrev Shell (n : SimplexCategory) := (∂Δ[n.len] : SSet) ⟶ Categories.{v}
def Avoids (i : Index n) (f : l ⟶ n) := ∀ x, f.toOrderHom x ≠ i
abbrev Miss (f : l ⟶ n) := ¬ Function.Surjective f.toOrderHom
def face (H : Shell.{v} n) (f : l ⟶ n) (e : Miss f) : Simplex.{v} l :=
  H.app _ ⟨stdSimplex.objEquiv.symm f,e⟩

def OnHorn (H : Shell.{v} n) (i : Index n) (X : Simplex.{v} n) :=
  ∀ (l : SimplexCategory) (f : l ⟶ n) (e : Miss f),
    (∃ j, j ≠ i ∧ Avoids j f) → X.restrict f = face H f e

def OnFace (H : Shell.{v} n) (i : Index n) (Y : Simplex.{v} n) :=
  ∀ (l : SimplexCategory) (f : l ⟶ n) (e : Miss f), Avoids i f → Y.restrict f = face H f e

lemma hornReference (H : Shell.{v} n) (hi : 0 < i) (hl : i < last n) :
    ∃ X, OnHorn H i X := by
  have le : horn.{v+1} n.len i ≤ boundary n.len := by
    intro m x hx sur
    apply hx
    exact Set.eq_univ_of_forall fun j => Or.inl (sur j)
  obtain ⟨p,hp⟩ := MotCategoriesQuasi.extendHorn hi hl (Subcomplex.homOfLE le ≫ H)
  refine ⟨SSet.yonedaEquiv p,?_⟩
  rintro l f e ⟨j,w,k⟩
  have h : stdSimplex.objEquiv.{v+1}.symm f ∈ (horn n.len i).obj (op l) := by
    rw [mem_horn_iff]
    intro a
    have r := Set.eq_univ_iff_forall.mp a j
    rcases r with ⟨x,hx⟩|hx
    · exact k x hx
    · exact w hx
  let z : (horn.{v+1} n.len i : SSet).obj (op l) := ⟨_,h⟩
  have t := ConcreteCategory.congr_hom (NatTrans.congr_app hp (op l)) z
  have u := (NatTrans.naturality_apply p f.op (stdSimplex.objEquiv.symm (𝟙 n))).symm
  have g : (stdSimplex.obj n : SSet.{v+1}).map f.op (stdSimplex.objEquiv.symm (𝟙 n)) = z.val :=
    congrArg stdSimplex.objEquiv.symm (Category.comp_id f)
  rw [g] at u
  exact u.trans t.symm

lemma faceReference (H : Shell.{v} n) (hi : 0 < i) (hl : i < last n) :
    ∃ Y, OnFace H i Y := by
  let s : Flag n ⦋0⦌ := fun _ => {i}ᶜ
  have h : Admissible 0 (last n) s :=
    ⟨monotone_const,fun _ => ⟨hi.ne,hl.ne',fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  obtain ⟨r,fix,ran⟩ := retractFlag h
  have miss : Miss r := by
    intro u
    obtain ⟨j,hj⟩ := u i
    obtain ⟨t,w⟩ := ran j
    exact w hj
  refine ⟨face H r miss,?_⟩
  intro l f e hf
  let z : (∂Δ[n.len] : SSet.{v+1}).obj (op n) := ⟨stdSimplex.objEquiv.symm r,miss⟩
  have w : (∂Δ[n.len] : SSet.{v+1}).map f.op z = ⟨stdSimplex.objEquiv.symm f,e⟩ := by
    apply Subtype.ext
    have k : f ≫ r = f := by
      ext : 2
      exact funext fun j => fix 0 _ (hf j)
    exact congrArg stdSimplex.objEquiv.symm k
  exact (NatTrans.naturality_apply H f.op z).symm.trans (congrArg (H.app _) w)

structure Pair (i : Index n) (X Y : Simplex.{v} n) : Prop where
  left : 0 < i
  right : i < last n
  common : ∀ (l : SimplexCategory) (f : l ⟶ n), Avoids i f →
    (∃ j, j ≠ i ∧ Avoids j f) → X.restrict f = Y.restrict f

variable {X} {Y : Simplex.{v} n}

lemma pair_of (H : Shell.{v} n) (hi : 0 < i) (hl : i < last n)
    (hx : OnHorn H i X) (hy : OnFace H i Y) : Pair i X Y := by
  refine ⟨hi,hl,?_⟩
  intro l f e w
  have k : Miss f := fun u => by obtain ⟨j,h⟩ := u i; exact e j h
  exact (hx l f k w).trans (hy l f k e).symm

def Skips (i : Index n) (s : Flag n m) := ∀ t, i ∉ s t

variable (P : Pair i X Y)
include P
lemma ob_eq (ha : a ≠ i) : X.ob a = Y.ob a := by
  have w : ∃ j, j ≠ i ∧ Avoids j (⦋0⦌.const n a) := by
    by_cases h : a = 0
    · exact ⟨last n,P.right.ne',fun _ => h.symm ▸ (P.left.trans P.right).ne⟩
    · exact ⟨0,P.left.ne,fun _ => h⟩
  exact congrArg (fun Z : Simplex.{v} ⦋0⦌ => Z.ob 0)
    (P.common _ (⦋0⦌.const n a) (fun _ => ha) w)

lemma same (h : Admissible a b s) (sk : Skips i s) (vis : Visible i s) :
    HEq (evaluateFlag X h) (evaluateFlag Y h) := by
  obtain ⟨p,f,k⟩ := retractFlag h
  have avoid (j : Index n) (hj : ∀ t, j ∉ s t) : Avoids j p := by
    intro x he
    obtain ⟨t,ht⟩ := k x
    exact hj t (he ▸ ht)
  obtain ⟨j,e,hj⟩ := vis
  have eq := P.common _ p (avoid i sk) ⟨j,e,avoid j hj⟩
  refine (fixedAction X h f).symm.trans ?_
  rw [eq]
  exact fixedAction Y h f

lemma same_short (h : Admissible a b s) (sk : Skips i s)
    (e : a ≠ 0 ∨ b ≠ last n) : HEq (evaluateFlag X h) (evaluateFlag Y h) :=
  same P h sk (shortVisible P.left P.right h e)

lemma same_cut (h : Admissible 0 (last n) s) (sk : Skips i s)
    (cut : ∃ j, 0 < j ∧ j < last n ∧ ∀ t, j ∈ s t) :
    HEq (evaluateFlag X h) (evaluateFlag Y h) := by
  obtain ⟨j,l,r,w⟩ := cut
  have e : j ≠ i := fun z => sk 0 (z ▸ w 0)
  let u := part_ok h.1 (fun a => (h.2 a).1) w l.le
  let v' := part_ok h.1 w (fun a => (h.2 a).2.1) r.le
  have lft := same_short P u (fun a z => sk a z.1) (.inr r.ne)
  have rgt := same_short P v' (fun a z => sk a z.1) (.inl l.ne')
  have eq (Z : Simplex.{v} n) :
      evaluateFlag Z h = (evaluateFlag Z v') ∘ (evaluateFlag Z u) :=
    funext (split_run Z l.le r.le s h w)
  rw [eq X,eq Y]
  have comp {A B C A' B' C' : Type v} {f : A → B} {g : B → C}
      {f' : A' → B'} {g' : B' → C'} (ha : A = A') (hb : B = B') (hc : C = C')
      (hf : HEq f f') (hg : HEq g g') : HEq (g ∘ f) (g' ∘ f') := by
    subst_vars
    rfl
  exact comp (congrArg (fun Z : InfinityCategory.{v} => Z.val.obj (op m)) (ob_eq P P.left.ne))
    (congrArg (fun Z : InfinityCategory.{v} => Z.val.obj (op m)) (ob_eq P e))
    (congrArg (fun Z : InfinityCategory.{v} => Z.val.obj (op m)) (ob_eq P P.right.ne')) lft rgt

omit P in
lemma point_ext {A B : InfinityCategory.{v}}
    (f g : Core.flags a b ⟶ SpaceOf A B) (h : Admissible a b s)
    (he : ∀ (l : SimplexCategory) (α : l ⟶ m) (k : Admissible a b (s ∘ α.toOrderHom)),
      run (Core.action f k) = run (Core.action g k)) :
    f.app (op m) ⟨⟨s,h⟩⟩ = g.app (op m) ⟨⟨s,h⟩⟩ := by
  apply Subtype.ext
  apply Function.LeftInverse.injective (@Core.encode_family A.val B.val m)
  change Core.action f h = Core.action g h
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro z
  let α := stdSimplex.objEquiv z.1
  let k : Admissible a b (s ∘ α.toOrderHom) :=
    ⟨h.1.comp α.toOrderHom.monotone,fun _ => h.2 _⟩
  have e := he _ α k
  rw [actionNat f h α k, actionNat g h α k] at e
  have w := congrFun e z.2
  change (Core.action f h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ α),z.2) =
    (Core.action g h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ α),z.2) at w
  rw [Category.id_comp,show stdSimplex.objEquiv.symm α = z.1 from
    stdSimplex.objEquiv.symm_apply_apply _] at w
  exact w

omit P in
def changeEnds {A B C D : InfinityCategory.{v}} (e : A = C) (k : B = D)
    (f : Core.flags a b ⟶ SpaceOf C D) : Core.flags a b ⟶ SpaceOf A B :=
  by subst C D; exact f

omit P in
lemma changeEnds_run {A B C D : InfinityCategory.{v}} (e : A = C) (k : B = D)
    (f : Core.flags a b ⟶ SpaceOf C D) (h : Admissible a b s) :
    HEq (run (Core.action (changeEnds e k f) h)) (run (Core.action f h)) := by
  subst C D; rfl

def other (P : Pair i X Y) : Long X :=
  changeEnds (ob_eq P P.left.ne) (ob_eq P P.right.ne') (actions Y 0 (last n))

lemma other_run (h : Admissible 0 (last n) s) :
    HEq (run (Core.action (other P) h)) (evaluateFlag Y h) := by
  unfold evaluateFlag
  rw [← recover Y s h]
  exact changeEnds_run _ _ _ _

lemma overlap (h : Admissible 0 (last n) s) (sk : Skips i s)
    (vis : LongHom.Known 0 (last n) i s) :
    (actions X 0 (last n)).app (op m) ⟨⟨s,h⟩⟩ = (other P).app (op m) ⟨⟨s,h⟩⟩ := by
  apply point_ext
  intro l α k
  rw [recover]
  have u : Skips i (s ∘ α.toOrderHom) := fun _ => sk _
  apply eq_of_heq
  refine HEq.trans ?_ (other_run P k).symm
  rcases vis with ⟨j,p,q,w|⟨e,w⟩⟩
  · exact same_cut P k u ⟨j,p,q,fun _ => w _⟩
  · exact same P k u ⟨j,e,fun _ => w _⟩

omit P in
lemma dichotomy (pos : 0 < last n) (h : Core.Fixed 0 (last n) s) :
    Skips i s ∨ Known 0 (last n) i s := by
  rcases h with e|⟨j,hj⟩|⟨j,hj⟩|⟨j,p,q,u|u⟩
  · exact (pos.ne e).elim
  · exact (not_lt_of_ge (Fin.zero_le _) hj).elim
  · exact (not_lt_of_ge (Fin.le_last _) hj).elim
  · by_cases e : j = i
    · subst j; exact Or.inl u
    exact Or.inr ⟨j,p,q,.inr ⟨e,u⟩⟩
  · exact Or.inr ⟨j,p,q,.inl u⟩

open Classical in
def rim (P : Pair i X Y) :
    (Core.fixedFlags 0 (last n)).toSSet ⟶ SpaceOf (X.ob 0) (X.ob (last n)) where
  app m := ↾fun s => if Skips i s.val.down.val then (other P).app m s.val
    else (actions X 0 (last n)).app m s.val
  naturality := by
    intro m l α
    apply ConcreteCategory.hom_ext
    intro z
    let F := Core.flags.{v} 0 (last n)
    let s := z.val.down.val
    change (if Skips i (s ∘ α.unop.toOrderHom) then (other P).app l (F.map α z.val)
      else (actions X 0 (last n)).app l (F.map α z.val)) =
      (SpaceOf _ _).map α (if Skips i s then (other P).app m z.val
        else (actions X 0 (last n)).app m z.val)
    split_ifs with e u u
    · exact NatTrans.naturality_apply _ _ _
    · rw [← NatTrans.naturality_apply]
      have k := (dichotomy (i := i) (P.left.trans P.right) z.property).resolve_left u
      have w : Known 0 (last n) i (s ∘ α.unop.toOrderHom) := by
        rcases k with ⟨j,p,q,w|⟨a,w⟩⟩
        · exact ⟨j,p,q,.inl fun _ => w _⟩
        · exact ⟨j,p,q,.inr ⟨a,fun _ => w _⟩⟩
      exact (overlap P (F.map α z.val).down.property e w).symm
    · exact (e (fun _ => u _)).elim
    · exact NatTrans.naturality_apply _ _ _

variable {d : Long X}
def Extends (P : Pair i X Y) (d : Long X) := (Core.fixedFlags 0 (last n)).ι ≫ d = rim P

omit P in
lemma pointCongr {A B : InfinityCategory.{v}} {f g : Core.flags a b ⟶ SpaceOf A B}
    (h : Admissible a b s) (e : f.app (op m) ⟨⟨s,h⟩⟩ = g.app (op m) ⟨⟨s,h⟩⟩) :
    Core.action f h = Core.action g h := by
  unfold Core.action
  rw [e]

open Classical in
lemma prescribed (ed : Extends P d) (h : Admissible 0 (last n) s)
    (w : Core.Fixed 0 (last n) s) :
    Core.action d h = if Skips i s then Core.action (other P) h else X.act _ _ _ _ h := by
  let z : (Core.flags.{v} 0 (last n)).obj (op m) := ⟨⟨s,h⟩⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app ed (op m)) ⟨z,w⟩
  change d.app _ z = if Skips i s then (other P).app _ z else
    (actions X 0 (last n)).app _ z at e
  split_ifs at e ⊢
  · exact pointCongr (A := X.ob 0) (B := X.ob (last n)) h e
  · rw [← recover X s h]
    exact pointCongr (A := X.ob 0) (B := X.ob (last n)) h e

lemma onKnown (ed : Extends P d) (h : Admissible 0 (last n) s)
    (w : Known 0 (last n) i s) : Core.action d h = X.act _ _ _ _ h := by
  have u : Core.Fixed 0 (last n) s := by
    rcases w with ⟨j,p,q,r|⟨_,r⟩⟩
    · exact .inr (.inr (.inr ⟨j,p,q,.inr r⟩))
    · exact .inr (.inr (.inr ⟨j,p,q,.inl r⟩))
  rw [prescribed P ed h u]
  split
  · rename_i sk
    rw [← recover X s h]
    exact pointCongr (A := X.ob 0) (B := X.ob (last n)) h (overlap P h sk w).symm
  · rfl

lemma retains (ed : Extends P d) : Retains X d := by
  rintro m s h ⟨j,l,r,w⟩
  exact onKnown P ed h ⟨j,l,r,.inl w⟩

def updated (P : Pair i X Y) (d : Long X) (ed : Extends P d) :=
  rebuild X d (P.left.trans P.right) (retains P ed)

lemma update_horn (ed : Extends P d) (h : Admissible a b s) (w : Visible i s) :
    evaluateFlag (updated P d ed) h = evaluateFlag X h := by
  change run (Core.action (replace X d a b) h) = _
  by_cases k : a = 0 ∧ b = last n
  · obtain ⟨rfl,rfl⟩ := k
    obtain ⟨j,e,l⟩ := w
    have t : 0 < j := lt_of_le_of_ne (Fin.zero_le _) (by
      rintro rfl; exact l 0 (h.2 0).1)
    have u : j < last n := lt_of_le_of_ne (Fin.le_last _) (by
      intro z; exact l 0 (z.symm ▸ (h.2 0).2.1))
    rw [long,onKnown P ed h ⟨j,t,u,.inr ⟨e,l⟩⟩]
    rfl
  · rw [short _ _ (by tauto : a ≠ 0 ∨ b ≠ last n),recover]
    rfl

lemma update_face (ed : Extends P d) (h : Admissible a b s) (w : Skips i s) :
    HEq (evaluateFlag (updated P d ed) h) (evaluateFlag Y h) := by
  by_cases k : a = 0 ∧ b = last n
  · obtain ⟨rfl,rfl⟩ := k
    change HEq (run (Core.action (replace X d 0 (last n)) h)) _
    rw [long,prescribed P ed h (.inr (.inr (.inr ⟨i,P.left,P.right,.inl w⟩))),ite_eq_left w]
    exact other_run P h
  · have v := shortVisible P.left P.right h (show a ≠ 0 ∨ b ≠ last n by tauto)
    rw [update_horn P ed h v]
    exact same P h w v

lemma update_restrict (ed : Extends P d) (f : l ⟶ n) (w : ∃ j, j ≠ i ∧ Avoids j f) :
    (updated P d ed).restrict f = X.restrict f := by
  apply diagram_ext
  · rfl
  intro a b m s h
  rcases w with ⟨j,e,u⟩
  exact heq_of_eq (update_horn P ed (admissible_image f h)
    ⟨j,e,by rintro _ ⟨x,_,hx⟩; exact u x hx⟩)

lemma update_missing (ed : Extends P d) (f : l ⟶ n) (w : Avoids i f) :
    (updated P d ed).restrict f = Y.restrict f := by
  apply diagram_ext
  · change (fun x => X.ob (f.toOrderHom x)) = (fun x => Y.ob (f.toOrderHom x))
    exact funext fun x => ob_eq P (w x)
  · intro a b m s h
    exact update_face P ed (admissible_image f h) (by rintro _ ⟨x,_,hx⟩; exact w x hx)

lemma realize {H : Shell.{v} n} (hx : OnHorn H i X) (hy : OnFace H i Y)
    (ed : Extends P d) :
    ∃ z : stdSimplex.obj n ⟶ Categories.{v}, ∂Δ[n.len].ι ≫ z = H ∧
      SSet.yonedaEquiv z = updated P d ed := by
  refine ⟨SSet.yonedaEquiv.symm (show Categories.obj (op n) from updated P d ed),?_,
    Equiv.apply_symm_apply _ _⟩
  apply NatTrans.ext
  funext l
  apply ConcreteCategory.hom_ext
  intro z
  let f := stdSimplex.objEquiv z.val
  have e : Miss f := z.property
  change (updated P d ed).restrict f = H.app l z
  have hz : face H f e = H.app l z := by
    apply congrArg (H.app l)
    exact Subtype.ext (stdSimplex.objEquiv.symm_apply_apply _)
  refine Eq.trans ?_ hz
  obtain ⟨j,u⟩ := not_forall.mp e
  have w : Avoids j f := fun x eq => u ⟨x,eq⟩
  by_cases k : j = i
  · subst j
    exact (update_missing P ed f w).trans (hy _ _ e w)
  · exact (update_restrict P ed f ⟨_,k,w⟩).trans (hx _ _ e ⟨_,k,w⟩)

omit P in
theorem attach (H : Shell.{v} n) (hi : 0 < i) (hl : i < last n)
    (K : Simplex.{v} n → Prop)
    (solve : ∀ X Y (p : Pair i X Y), OnHorn H i X → OnFace H i Y →
      ∃ (d : Long X) (ed : Extends p d), K (updated p d ed)) :
    ∃ z : stdSimplex.obj n ⟶ Categories.{v}, ∂Δ[n.len].ι ≫ z = H ∧ K (SSet.yonedaEquiv z) := by
  obtain ⟨X,hx⟩ := hornReference H hi hl
  obtain ⟨Y,hy⟩ := faceReference H hi hl
  let p := pair_of H hi hl hx hy
  obtain ⟨d,ed,k⟩ := solve X Y p hx hy
  obtain ⟨z,hz,w⟩ := realize p hx hy ed
  exact ⟨z,hz,w.symm ▸ k⟩

lemma deform (L : Long X)
    (W : (Core.fixedFlags 0 (last n)).toSSet ⊗ Δ[1] ⟶ SpaceOf (X.ob 0) (X.ob (last n)))
    (s : ι₀ ≫ W = rim P) (t : ι₁ ≫ W = (Core.fixedFlags 0 (last n)).ι ≫ L) :
    ∃ (d : Long X) (_ : Extends P d)
      (K : Core.flags 0 (last n) ⊗ Δ[1] ⟶ SpaceOf (X.ob 0) (X.ob (last n))),
      ι₀ ≫ K = d ∧ ι₁ ≫ K = L ∧ ((Core.fixedFlags 0 (last n)).ι ▷ Δ[1]) ≫ K = W := by
  have : (X.ob (last n)).val.Quasicategory := (X.ob _).property
  have : (Mapping (X.ob 0).val (X.ob (last n)).val).Quasicategory := inferInstance
  have : (SpaceOf (X.ob 0) (X.ob (last n))).KanComplex := MotCategoriesQuasi.coreKan
  obtain ⟨K,k,h⟩ := MotKan.extendHomotopy (Core.fixedFlags 0 (last n)).ι L W t
  refine ⟨ι₀ ≫ K,?_,K,rfl,k,h⟩
  exact (congrArg (ι₀ ≫ ·) h).trans s

end GeoVolumeTwo.MotDay.Restriction.Boundary
namespace GeoVolumeTwo.MotDay.Restriction.Boundary
open Mot Mot.SmallCategories Operations Invariance FlagAction SSet
open MotMappingCore.Pointwise.Comparison
variable {n : SimplexCategory} {i : Index n} {X Y : Simplex.{v} n}
  {A B D : SSet.{v}} {r k : ℕ}

/-- The original long action only needs a deformation to its realization
on the rim. Extend that deformation relative to the entire prescribed rim
while retaining each output comparison, including empty input blocks. -/
theorem deformCompared [D.Quasicategory] (P : Pair i X Y)
    (φ : Fin r → Option (Fin k)) (f : A ⟶ B)
    (hy : ∀ m, CategoricalEquivalence (restriction.{u,v} f D m))
    (s : (X.ob 0).val ⟶ power B r) (t : power D k ⟶ (X.ob (last n)).val)
    (a : ∀ o, (Core.fixedFlags 0 (last n)).toSSet ⟶ Core.slots.{u,v} B D φ o)
    (b : ∀ o, Core.flags 0 (last n) ⟶ target A D (Core.arity φ o))
    (H : ∀ o, (Core.fixedFlags 0 (last n)).toSSet ⟶ Arr (target A D (Core.arity φ o)))
    (hs : ∀ o, H o ≫ src _ = a o ≫ Mixed.onSlot.{u,v} f D φ o)
    (ht : ∀ o, H o ≫ tgt _ = (Core.fixedFlags 0 (last n)).ι ≫ b o)
    (W : (Core.fixedFlags 0 (last n)).toSSet ⊗ Δ[1] ⟶ SpaceOf (X.ob 0) (X.ob (last n)))
    (w₀ : ι₀ ≫ W = rim P)
    (w₁ : ι₁ ≫ W = Flags.realize φ a ≫ Core.induced ((pre s).app _ ≫ (ihom _).map t)) :
    ∃ (d : ∀ o, Core.flags 0 (last n) ⟶ Core.slots.{u,v} B D φ o)
      (K : ∀ o, Core.flags 0 (last n) ⟶ Arr (target A D (Core.arity φ o)))
      (l : Long X) (_ : Extends P l)
      (Z : Core.flags 0 (last n) ⊗ Δ[1] ⟶ SpaceOf (X.ob 0) (X.ob (last n))),
      (∀ o, (Core.fixedFlags 0 (last n)).ι ≫ d o = a o) ∧
      (∀ o, (Core.fixedFlags 0 (last n)).ι ≫ K o = H o) ∧
      (∀ o, K o ≫ src _ = d o ≫ Mixed.onSlot.{u,v} f D φ o) ∧
      (∀ o, K o ≫ tgt _ = b o) ∧
      ι₀ ≫ Z = l ∧
      ι₁ ≫ Z = Flags.realize φ d ≫ Core.induced ((pre s).app _ ≫ (ihom _).map t) ∧
      ((Core.fixedFlags 0 (last n)).ι ▷ Δ[1]) ≫ Z = W := by
  obtain ⟨d,K,da,kh,u,v⟩ := Invariance.compareOutputs f hy
    (Core.fixedFlags 0 (last n)).ι φ a b H hs ht
  have e : (Core.fixedFlags 0 (last n)).ι ≫ Flags.realize φ d = Flags.realize φ a := by
    apply (cancel_mono (core _).ι).mp
    rw [Category.assoc,Flags.realize_eq,Flags.realize_eq,← Substitution.realizePre,funext da]
  obtain ⟨l,hl,Z,z⟩ := deform P
    (Flags.realize φ d ≫ Core.induced ((pre s).app _ ≫ (ihom _).map t)) W w₀
    (by rw [← Category.assoc,e,w₁])
  exact ⟨d,K,l,hl,Z,da,kh,u,v,z⟩
end GeoVolumeTwo.MotDay.Restriction.Boundary

namespace GeoVolumeTwo.MotDay.Restriction.Active
open Mot Mot.SmallCategories MotMappingCore MotMappingCore.Pointwise SSet Opposite
open MotMappingCore.LongHom (Visible Cut Missing Fixes inHorn adapted atStart part_ok
  part_join parts_of_union singletonFlag coverRange)
open MotCategoriesQuasi (Panel chart chartFixed evaluateFlag fixedAction moveNat moveUnit
  moveComp transportGood runGood via via_visible via_nat via_eq diagram_ext)
open Boundary (last)
variable {n m l : SimplexCategory} {a b c i : Index n} {s : Flag n m}

lemma visibleLeft (h : Admissible a b s) (hb : b < last n) :
    Visible 0 s :=
  ⟨last n, (lt_of_le_of_lt (Fin.zero_le _) hb).ne',
    fun t ht => hb.not_ge ((h.2 t).2.2 ht).2⟩

lemma visibleRight (hi : i.val = 1) (h : Admissible a b s) (ha : i < a) :
    Visible 0 s :=
  ⟨i, fun e => by subst i; simp at hi, fun t ht => ha.not_ge ((h.2 t).2.2 ht).1⟩

variable (P : Panel.{v} (0 : Index n))

def readCut (h : Admissible a b s) (w : Nonempty (Cut 0 a b s)) :=
  via P h w.some

lemma read_visible (h : Admissible a b s) (w : Nonempty (Cut 0 a b s))
    (z : Visible 0 s) : readCut P h w = P.act _ _ _ _ h z :=
  funext (via_visible P h z _)

lemma read_split {t r : Flag n m} (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (e : ∀ j, r j = s j ∪ t j)
    (u : Visible 0 s) (v : Visible 0 t) (w : Nonempty (Cut 0 a c r)) x :
    readCut P d w x = P.act _ _ _ _ g v (P.act _ _ _ _ h u x) := by
  obtain ⟨ls,rt⟩ := parts_of_union h g e
  subst s t
  let cut : Cut 0 a c r := ⟨b,fun j => ((h.2 j).2.1).1,u,v⟩
  exact via_eq P d _ cut x

/-- The sides of the prism can be evaluated by cutting at a common
interior vertex, even when the entire flag is absent from the horn. -/
def Side (i : Index n) (s : Flag n m) : Prop :=
  ∃ j, i < j ∧ j < last n ∧ ((∀ t, j ∉ s t) ∨ (∀ t, j ∈ s t))

lemma sideCut (hi : i.val = 1) (h : Admissible a (last n) s) (w : Side i s) :
    Nonempty (Cut 0 a (last n) s) := by
  obtain ⟨j,l,r,z|z⟩ := w
  · exact ⟨atStart h ⟨j, (lt_of_le_of_lt (Fin.zero_le _) l).ne',z⟩⟩
  exact ⟨⟨j,z,visibleLeft (part_ok h.1 (fun t => (h.2 t).1) z
    ((h.2 0).2.2 (z 0)).1) r, visibleRight hi (part_ok h.1 z
    (fun t => (h.2 t).2.1) r.le) l⟩⟩

def rim (i : Index n) : (Core.flags.{v} i (last n)).Subcomplex where
  obj _ := {x | Side i x.down.val}
  map := by
    rintro _ _ f x ⟨j,l,r,z|z⟩
    · exact ⟨j,l,r,Or.inl fun _ => z _⟩
    · exact ⟨j,l,r,Or.inr fun _ => z _⟩

def pairFlag (a b : Index n) (m : SimplexCategory) : Flag n m := fun _ => {a,b}

lemma pairOK (hab : a ≤ b) (m : SimplexCategory) : Admissible a b (pairFlag a b m) := by
  refine ⟨monotone_const, fun _ => ⟨by simp [pairFlag], by simp [pairFlag], ?_⟩⟩
  rintro x (rfl|hx)
  · exact ⟨le_rfl,hab⟩
  have : x = b := hx
  exact this.symm ▸ ⟨hab,le_rfl⟩

def cone (i : Index n) (s : Flag n m) (time : Index m →o Fin 2) : Flag n m :=
  fun t => {0} ∪ {x | x ∈ s t ∧ (x ≠ i ∨ time t = 1)}

lemma coneOK (hl : i < last n) (h : Admissible i (last n) s)
    (time : Index m →o Fin 2) : Admissible 0 (last n) (cone i s time) := by
  constructor
  · rintro p q e x (hx|⟨hx,k⟩)
    · exact Or.inl hx
    exact Or.inr ⟨h.1 e hx,k.imp_right (fun z => by have := time.monotone e; omega)⟩
  · intro p
    exact ⟨Or.inl rfl,Or.inr ⟨(h.2 p).2.1,Or.inl hl.ne'⟩,fun x _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩

lemma coneSide (w : Side i s) (time : Index m →o Fin 2) : Side i (cone i s time) := by
  obtain ⟨j,l,r,z|z⟩ := w
  · exact ⟨j,l,r,Or.inl (fun t e => z t ((e.resolve_left
      (show j ∉ ({0} : Set (Index n)) from (lt_of_le_of_lt (Fin.zero_le _) l).ne')).1))⟩
  exact ⟨j,l,r,Or.inr (fun t => Or.inr ⟨z t,Or.inl l.ne'⟩)⟩

lemma coneZero (hi : i.val = 1) (s : Flag n m) :
    Visible 0 (cone i s (OrderHom.const _ 0)) := by
  refine ⟨i, fun e => by subst i; simp at hi, ?_⟩
  rintro t (e|⟨_,e|e⟩)
  · exact (show i ≠ 0 by intro u; subst i; simp at hi) e
  · exact e rfl
  · exact (by decide : (0 : Fin 2) ≠ 1) e

variable {A B T : SSet.{v}}
def ev (f : T ⟶ space A B) := uncurry (f ≫ (core _).ι)

lemma ev_ext {f g : T ⟶ space A B} (h : ∀ (m : SimplexCategory)
    (z : T.obj (op m)) (x : A.obj (op m)), (ev f).app _ (x,z) = (ev g).app _ (x,z)) :
    f = g := by
  apply (cancel_mono (core (Mapping A B)).ι).mp
  have w : ev f = ev g := by
    ext m x
    exact h m.unop x.2 x.1
  simpa only [ev,curry_uncurry] using congrArg curry w

lemma ev_pre {U : SSet.{v}} (f : T ⟶ space A B) (g : U ⟶ T) :
    ev (g ≫ f) = (A ◁ g) ≫ ev f := by
  rw [ev,Category.assoc,uncurry_natural_left,ev]

lemma ev_run (f : T ⟶ space A B) (z : T.obj (op m)) (x : A.obj (op m)) :
    run (Core.family (f.app _ z).val) x = (ev f).app _ (x,z) := by
  change run (Core.family ((f ≫ (core _).ι).app _ z)) x = _
  rw [Core.family,← SSet.yonedaEquiv_symm_comp,uncurry_natural_left]
  exact congrArg (fun w => (ev f).app _ (x,w)) (SSet.yonedaEquiv.apply_symm_apply z)

lemma ev_pull {U : SSet.{v}} (f : T ⟶ space A B) (a : U ⟶ A)
    (z : T.obj (op m)) (x : U.obj (op m)) :
    (ev (f ≫ pull B a)).app _ (x,z) = (ev f).app _ (a.app _ x,z) := by
  change (uncurry ((f ≫ (core _).ι) ≫ (pre a).app B)).app _ (x,z) = _
  rw [uncurry_pre_app]
  rfl

abbrev MapAt (a b : Index n) := space (P.ob a).val (P.ob b).val

def knownEval (f : T ⟶ Core.flags a b)
    (k : ∀ (m : SimplexCategory) (z : T.obj (op m)),
      Nonempty (Cut 0 a b (f.app _ z).down.val)) :
    (P.ob a).val ⊗ T ⟶ (P.ob b).val where
  app m := ↾fun z => readCut P (f.app _ z.2).down.property (k _ z.2) z.1
  naturality := by
    intro m l α
    apply ConcreteCategory.hom_ext
    intro z
    have w := NatTrans.naturality_apply f α z.2
    suffices ∀ (y : (Core.flags.{v} a b).obj l) (h : Nonempty (Cut 0 a b y.down.val)),
        y = (Core.flags a b).map α (f.app _ z.2) →
        readCut P y.down.property h ((P.ob a).val.map α z.1) =
        (P.ob b).val.map α (readCut P (f.app _ z.2).down.property (k _ z.2) z.1) from
      this _ (k _ _) w
    rintro _ h rfl
    exact via_nat P (f.app _ z.2).down.property _ α.unop _ _ _

def known (f : T ⟶ Core.flags a b)
    (k : ∀ (m : SimplexCategory) (z : T.obj (op m)),
      Nonempty (Cut 0 a b (f.app _ z).down.val)) : T ⟶ MapAt P a b :=
  MotCategoriesQuasi.toCore (curry (knownEval P f k)) (by
    intro z
    have : (P.ob b).val.Quasicategory := (P.ob b).property
    apply detect
    intro x
    rw [MotCategoriesQuasi.evalParam,uncurry_curry]
    let d := (k _ z).some
    let h := (f.app _ z).down.property
    exact P.good _ _ _ (d.rhs h) d.right _ (P.good _ _ _ (d.lhs h) d.left _ (goodConstant _ x)))

lemma ev_known (f : T ⟶ Core.flags a b)
    (k : ∀ (m : SimplexCategory) (z : T.obj (op m)),
      Nonempty (Cut 0 a b (f.app _ z).down.val)) :
    ev (known P f k) = knownEval P f k :=
  uncurry_curry _

section
variable (hi : i.val = 1) (hl : i < last n)
def bottom (hl : i < last n) : Core.flags.{v} i (last n) ⟶ Core.flags 0 (last n) where
  app _ := ↾fun z => ⟨⟨_,coneOK hl z.down.property (OrderHom.const _ 0)⟩⟩
  naturality _ _ _ := rfl

def wall (hl : i < last n) : (rim.{v} i).toSSet ⊗ Δ[1] ⟶ Core.flags 0 (last n) where
  app _ := ↾fun z => ⟨⟨_,coneOK hl z.1.val.down.property (stdSimplex.asOrderHom z.2)⟩⟩
  naturality _ _ _ := rfl

def baseMap (hi : i.val = 1) (hl : i < last n) :=
  known P (bottom hl) (fun _ z => ⟨atStart (coneOK hl z.down.property _) (coneZero hi _)⟩)

def wallMap (hi : i.val = 1) (hl : i < last n) :=
  known P (wall hl) (fun _ z => sideCut hi (coneOK hl z.1.val.down.property _)
    (coneSide z.1.property (stdSimplex.asOrderHom z.2)))

def rimMap (hi : i.val = 1) :=
  known P (rim i).ι (fun _ z => sideCut hi z.val.down.property z.property)

lemma wall_zero : ι₀ ≫ wallMap P hi hl = (rim i).ι ≫ baseMap P hi hl := by
  apply ev_ext
  intro m z x
  rw [ev_pre,ev_pre,wallMap,baseMap,ev_known,ev_known]
  rfl

def headMap (hl : i < last n) : (P.ob 0).val ⟶ (P.ob i).val where
  app m := ↾P.act _ _ _ _ (pairOK (Fin.zero_le i) m.unop)
    (visibleLeft (pairOK (Fin.zero_le i) _) hl)
  naturality := by
    intro m l f
    apply ConcreteCategory.hom_ext
    intro x
    exact P.nat _ _ _ _ (pairOK (Fin.zero_le i) _) (visibleLeft (pairOK (Fin.zero_le i) _) hl)
      _ f.unop (pairOK (Fin.zero_le i) _) (visibleLeft (pairOK (Fin.zero_le i) _) hl) x

lemma coneOne (h : Admissible i (last n) s) (t : Index m) :
    cone i s (OrderHom.const _ 1) t = pairFlag 0 i m t ∪ s t := by
  ext j
  have := (h.2 t).1
  simp only [cone,pairFlag,Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,
    show (OrderHom.const (Index m) (1 : Fin 2)) t = 1 from rfl,Set.mem_insert_iff]
  grind

include hi hl in
lemma wall_read (h : Admissible i (last n) s) (w : Side i s) (x : (P.ob 0).val.obj (op m)) :
    readCut P (coneOK hl h (OrderHom.const _ 1)) (sideCut hi (coneOK hl h (OrderHom.const _ 1)) (coneSide w _)) x =
      readCut P h (sideCut hi h w) ((headMap P hl).app _ x) := by
  let h₀ := pairOK (Fin.zero_le i) m
  let d := coneOK hl h (OrderHom.const _ 1)
  by_cases v : Visible 0 s
  · rw [read_visible P h _ v]
    exact read_split P h₀ h d (coneOne h) (visibleLeft h₀ hl) v _ _
  obtain ⟨j,l,r,u|u⟩ := w
  · exact (v ⟨j,(lt_of_le_of_lt (Fin.zero_le _) l).ne',u⟩).elim
  let f := part_ok h.1 (fun t => (h.2 t).1) u l.le
  let g := part_ok h.1 u (fun t => (h.2 t).2.1) r.le
  have e (t : Index m) : s t = MotMappingCore.LongHom.part s i j t ∪ MotMappingCore.LongHom.part s j (last n) t := by
    rw [← part_join s l.le r.le]
    exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm
  have p : Admissible 0 j (fun t => pairFlag 0 i m t ∪ MotMappingCore.LongHom.part s i j t) := by
    refine ⟨fun _ _ le => Set.union_subset_union (h₀.1 le) (f.1 le),fun t =>
      ⟨Or.inl (h₀.2 t).1, Or.inr (f.2 t).2.1,?_⟩⟩
    rintro k (hk|hk)
    · exact ⟨Fin.zero_le _,le_trans ((h₀.2 t).2.2 hk).2 l.le⟩
    exact ⟨Fin.zero_le _,((f.2 t).2.2 hk).2⟩
  have ep (t : Index m) : cone i s (OrderHom.const _ 1) t =
      (pairFlag 0 i m t ∪ MotMappingCore.LongHom.part s i j t) ∪ MotMappingCore.LongHom.part s j (last n) t := by
    rw [coneOne h,Set.union_assoc,← e]
  rw [read_split P p g d ep (visibleLeft p r) (visibleRight hi g l),
    read_split P f g h e (visibleLeft f r) (visibleRight hi g l),
    P.comp _ _ _ _ _ _ _ h₀ f p (visibleLeft h₀ hl) (visibleLeft f r) (visibleLeft p r)
      (fun _ => rfl)]
  rfl

lemma wall_one : ι₁ ≫ wallMap P hi hl = rimMap P hi ≫ pull _ (headMap P hl) := by
  apply ev_ext
  intro m z x
  rw [ev_pull,ev_pre,wallMap,rimMap,ev_known,ev_known]
  exact wall_read P hi hl z.val.down.property z.property x

def tailFlag (i : Index n) (s : Flag n m) : Flag n m :=
  fun t => insert i (s t ∩ Set.Ici i)

lemma tailOK (hl : i < last n) (h : Admissible 0 (last n) s) :
    Admissible i (last n) (tailFlag i s) := by
  refine ⟨fun _ _ e => Set.insert_subset_insert (Set.inter_subset_inter_left _ (h.1 e)),
    fun t => ⟨Set.mem_insert _ _, Or.inr ⟨(h.2 t).2.1,hl.le⟩,?_⟩⟩
  rintro j (rfl|w)
  · exact ⟨le_rfl,hl.le⟩
  exact ⟨w.2,Fin.le_last _⟩

open Classical in
def stamp (i : Index n) (s : Flag n m) (h : Monotone s) : Index m →o Fin 2 where
  toFun t := if i ∈ s t then 1 else 0
  monotone' := by
    intro t u e
    dsimp only
    split
    · next g => rw [ite_eq_left (h e g)]
    · exact Fin.zero_le _

def split (hl : i < last n) : Core.flags.{v} 0 (last n) ⟶ Core.flags i (last n) ⊗ Δ[1] where
  app _ := ↾fun z => (⟨⟨_,tailOK hl z.down.property⟩⟩,
    stdSimplex.objEquiv.symm (SimplexCategory.mkHom (stamp i _ z.down.property.1)))
  naturality _ _ _ := rfl

open Classical in
include hi in
lemma cone_tail (h : Admissible 0 (last n) s) :
    cone i (tailFlag i s) (stamp i s h.1) = s := by
  funext t
  ext j
  by_cases e : j = 0
  · subst j
    exact iff_of_true (Or.inl rfl) (h.2 t).1
  have l : i ≤ j := by
    have : j.val ≠ 0 := fun k => e (Fin.ext k)
    change i.val ≤ j.val
    omega
  by_cases d : j = i
  · subst j
    simp [cone,tailFlag,e]
    change (if i ∈ s t then (1 : Fin 2) else 0) = 1 ↔ _
    simp
  simp [cone,tailFlag,l,d,e]

lemma tail_side (w : Side i s) : Side i (tailFlag i s) := by
  obtain ⟨j,l,r,z|z⟩ := w
  · exact ⟨j,l,r,Or.inl (fun t ht => z t (Or.resolve_left ht l.ne').1)⟩
  exact ⟨j,l,r,Or.inr fun t => Or.inr ⟨z t,l.le⟩⟩

include hi in
lemma seenSide (h : Admissible i (last n) s) (v : Visible 0 s) : Side i s := by
  obtain ⟨j,e,k⟩ := v
  have e₁ : j ≠ i := by rintro rfl; exact k 0 (h.2 0).1
  have e₂ : j ≠ last n := by rintro rfl; exact k 0 (h.2 0).2.1
  have : j.val ≠ 0 := fun h => e (Fin.ext h)
  exact ⟨j, by apply lt_of_le_of_ne _ (Ne.symm ‹j ≠ i›); change i.val ≤ j.val; omega,lt_of_le_of_ne (Fin.le_last _) e₂,Or.inl k⟩

include hi in
lemma seenCone (h : Admissible 0 (last n) s) (v : Visible 0 s) :
    Side i s ∨ (∀ t, i ∉ s t) := by
  obtain ⟨j,e,k⟩ := v
  by_cases d : j = i
  · exact Or.inr (d ▸ k)
  have e₂ : j ≠ last n := by rintro rfl; exact k 0 (h.2 0).2.1
  have : j.val ≠ 0 := fun h => e (Fin.ext h)
  exact Or.inl ⟨j,by apply lt_of_le_of_ne _ (Ne.symm ‹j ≠ i›); change i.val ≤ j.val; omega,lt_of_le_of_ne (Fin.le_last _) e₂,Or.inl k⟩

structure Solution (hi : i.val = 1) (hl : i < last n) where
  d : Core.flags i (last n) ⟶ MapAt P i (last n)
  K : Core.flags i (last n) ⊗ Δ[1] ⟶ MapAt P 0 (last n)
  rimEq : (rim i).ι ≫ d = rimMap P hi
  wallEq : ((rim i).ι ▷ Δ[1]) ≫ K = wallMap P hi hl
  startEq : ι₀ ≫ K = baseMap P hi hl
  endEq : ι₁ ≫ K = d ≫ pull _ (headMap P hl)

variable {P hi hl} (L : Solution P hi hl)

def Other (i a b : Index n) := ¬ ((a = 0 ∨ a = i) ∧ b = last n)

include hi in
lemma otherVisible (o : Other i a b) (h : Admissible a b s) : Visible 0 s := by
  by_cases e : b = last n
  · have ha : a.val ≠ 0 := fun u => o ⟨Or.inl (Fin.ext u),e⟩
    have ne : a.val ≠ i.val := fun u => o ⟨Or.inr (Fin.ext u),e⟩
    exact visibleRight hi h (by change i.val < a.val; omega)
  exact visibleLeft h (lt_of_le_of_ne (Fin.le_last _) e)

open Classical in
def Solution.maps (a b : Index n) :
    Core.flags a b ⟶ MapAt P a b :=
  if h : Other i a b then
    known P (𝟙 _) (fun _ z => ⟨atStart z.down.property (otherVisible (hi := hi) h z.down.property)⟩)
  else if e : a = 0 ∧ b = last n then by
    obtain ⟨rfl,rfl⟩ := e
    exact split hl ≫ L.K
  else by
    have w := not_not.mp (show ¬ ¬ ((a = 0 ∨ a = i) ∧ b = last n) from h)
    obtain ⟨z,rfl⟩ := w
    obtain rfl := z.resolve_left (fun h => e ⟨h,rfl⟩)
    exact L.d

lemma maps₀ : L.maps 0 (last n) = split hl ≫ L.K := by
  rw [Solution.maps,dite_eq_right (fun h => h ⟨Or.inl rfl,rfl⟩),dite_eq_left ⟨rfl,rfl⟩]

lemma maps₁ : L.maps i (last n) = L.d := by
  have h : i ≠ 0 := by intro e; subst i; simp at hi
  rw [Solution.maps,dite_eq_right (fun h => h ⟨Or.inr rfl,rfl⟩),dite_eq_right (fun e => h e.1)]

def act (a b : Index n) {m} {s : Flag n m} (h : Admissible a b s) :=
  run (Core.action (L.maps a b) h)

lemma evalAct (h : Admissible a b s) (x : (P.ob a).val.obj (op m)) :
    act L a b h x = (ev (L.maps a b)).app (op m) (x,⟨⟨s,h⟩⟩) :=
  ev_run _ _ _

lemma evalEq {f g : A ⊗ T ⟶ B} (e : f = g) (x : A.obj (op m)) (z : T.obj (op m)) :
    f.app _ (x,z) = g.app _ (x,z) := by rw [e]

lemma actSide (h : Admissible a (last n) s) (w : Side i s) (ha : a = 0 ∨ a = i) :
    act L a (last n) h = readCut P h (sideCut hi h w) := by
  funext x
  rw [evalAct]
  rcases ha with rfl|rfl
  · rw [maps₀,ev_pre]
    let z : (rim.{v} i).toSSet.obj (op m) := ⟨⟨⟨_,tailOK hl h⟩⟩,tail_side w⟩
    let t : Δ[1].obj (op m) := stdSimplex.objEquiv.symm (SimplexCategory.mkHom (stamp i s h.1))
    have e := congrArg ev L.wallEq
    rw [ev_pre,wallMap,ev_known] at e
    have u := evalEq e x (z,t)
    refine u.trans ?_
    suffices ∀ (r : Flag n m) (d : Admissible 0 (last n) r) (k : Nonempty (Cut 0 0 (last n) r)),
        r = s → readCut P d k x = readCut P h (sideCut hi h w) x from
      this _ (coneOK hl (tailOK hl h) _) (sideCut hi (coneOK hl (tailOK hl h) _) (coneSide (tail_side w) _)) (cone_tail hi h)
    rintro _ _ _ rfl
    rfl
  · rw [maps₁]
    have e := congrArg ev L.rimEq
    rw [ev_pre,rimMap,ev_known] at e
    exact evalEq e x ⟨⟨⟨_,h⟩⟩,w⟩

lemma actVisible (h : Admissible a b s) (v : Visible 0 s) :
    act L a b h = P.act _ _ _ _ h v := by
  by_cases o : Other i a b
  · funext x
    rw [evalAct,Solution.maps,dite_eq_left o,ev_known]
    exact via_visible P h v _ _
  obtain ⟨ha,rfl⟩ := not_not.mp (show ¬ ¬ ((a = 0 ∨ a = i) ∧ b = last n) from o)
  rcases ha with rfl|rfl
  · rcases seenCone hi h v with w|w
    · rw [actSide L h w (Or.inl rfl),read_visible P h _ v]
    have et : stamp i s h.1 = OrderHom.const _ 0 := by
      apply OrderHom.ext; funext t
      exact ite_eq_right (w t)
    funext x
    rw [evalAct,maps₀,ev_pre]
    have e := congrArg ev L.startEq
    rw [ev_pre,baseMap,ev_known] at e
    let z : (Core.flags.{v} i (last n)).obj (op m) := ⟨⟨_,tailOK hl h⟩⟩
    change (ev L.K).app _ (x,z,stdSimplex.objEquiv.symm (SimplexCategory.mkHom (stamp i s h.1))) = _
    rw [et]
    refine (evalEq e x z).trans ?_
    have u := cone_tail hi h
    rw [et] at u
    suffices ∀ (r : Flag n m) (d : Admissible 0 (last n) r) (k : Nonempty (Cut 0 0 (last n) r)),
        r = s → readCut P d k x = P.act _ _ _ _ h v x from this _ (coneOK hl (tailOK hl h) _) ⟨atStart (coneOK hl (tailOK hl h) _) (coneZero hi _)⟩ u
    rintro _ _ _ rfl
    exact via_visible P _ v _ _
  · rw [actSide L h (seenSide hi h v) (Or.inr rfl),read_visible P h _ v]

lemma actHead {t r : Flag n m} (h : Admissible 0 i s) (g : Admissible i (last n) t)
    (d : Admissible 0 (last n) r) (e : ∀ j, r j = s j ∪ t j) x :
    act L _ _ d x = act L _ _ g (act L _ _ h x) := by
  have hs : s = pairFlag 0 i m := by
    funext j
    ext k
    constructor
    · intro hk
      have u : k.val ≤ i.val := ((h.2 j).2.2 hk).2
      exact show k = 0 ∨ k = i from (by
        by_cases w : k.val = 0
        · exact Or.inl (Fin.ext w)
        exact Or.inr (Fin.ext (by omega)))
    rintro (rfl|w)
    · exact (h.2 j).1
    have : k = i := w
    exact this.symm ▸ (h.2 j).2.1
  subst s
  have ht : tailFlag i r = t := by
    funext j
    ext k
    change k = i ∨ k ∈ r j ∧ i ≤ k ↔ _
    rw [e j]
    constructor
    · rintro (rfl|⟨hk|hk,l⟩)
      · exact (g.2 j).1
      · have : k = i := le_antisymm ((h.2 j).2.2 hk).2 l
        exact this.symm ▸ (g.2 j).1
      exact hk
    exact fun hk => Or.inr ⟨Or.inr hk, ((g.2 j).2.2 hk).1⟩
  have et : stamp i r d.1 = OrderHom.const _ 1 := by
    apply OrderHom.ext
    funext j
    exact ite_eq_left (show i ∈ r j by rw [e]; exact Or.inr (g.2 j).1)
  rw [actVisible L h (visibleLeft h hl),evalAct,evalAct,maps₀,maps₁,ev_pre]
  let z : (Core.flags.{v} i (last n)).obj (op m) := ⟨⟨_,tailOK hl d⟩⟩
  have ez : z = ⟨⟨t,g⟩⟩ := ULift.ext (Subtype.ext ht)
  change (ev L.K).app _ (x,z,stdSimplex.objEquiv.symm (SimplexCategory.mkHom (stamp i r d.1))) = _
  rw [et,ez]
  have w := congrArg ev L.endEq
  rw [ev_pre] at w
  exact (evalEq w x ⟨⟨_,g⟩⟩).trans (ev_pull _ _ _ _)

lemma actUnit (h : Admissible a a s) x : act L _ _ h x = x := by
  have o : Other i a a := by
    rintro ⟨e,rfl⟩
    exact e.elim (lt_of_le_of_lt (Fin.zero_le _) hl).ne' hl.ne'
  rw [actVisible L h (otherVisible (hi := hi) o h),P.unit]

lemma actComp {t r : Flag n m} (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (e : ∀ j, r j = s j ∪ t j) x :
    act L _ _ d x = act L _ _ g (act L _ _ h x) := by
  by_cases u : a = b
  · subst b
    have er : r = t := by
      funext j
      rw [e j,singletonFlag h j,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (g.2 j).1)]
    subst r
    rw [actUnit]
  by_cases v : b = c
  · subst c
    have er : r = s := by
      funext j
      rw [e j,singletonFlag g j,Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
    subst r
    rw [actUnit]
  by_cases w : Visible 0 r
  · obtain ⟨j,k,sk⟩ := w
    have vs : Visible 0 s := ⟨j,k,fun t z => sk t (by rw [e]; exact Or.inl z)⟩
    have vt : Visible 0 t := ⟨j,k,fun p z => sk p (by rw [e]; exact Or.inr z)⟩
    rw [actVisible L h vs,actVisible L g vt,actVisible L d ⟨j,k,sk⟩]
    exact P.comp _ _ _ _ _ _ _ _ _ _ _ _ _ e x
  have na := not_not.mp (show ¬ ¬ ((a = 0 ∨ a = i) ∧ c = last n) from
    fun o => w (otherVisible (hi := hi) o d))
  obtain ⟨ha,rfl⟩ := na
  have l : a.val < b.val := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 (fun e => u (Fin.ext e))
  have k := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 v
  by_cases ib : i < b
  · have side : Side i r := ⟨b,ib,k,Or.inr fun j => by rw [e]; exact Or.inl (h.2 j).2.1⟩
    rw [actSide L d side ha,actVisible L h (visibleLeft h k),actVisible L g (visibleRight hi g ib)]
    exact read_split P h g d e _ _ _ _
  have le : b.val ≤ i.val := le_of_not_gt ib
  have ea : a = 0 := Fin.ext (by change a.val = 0; omega)
  have eb : b = i := Fin.ext (by omega)
  subst a b
  exact actHead L h g d e x

abbrev Outer (n : SimplexCategory) := MotCategoriesQuasi.Boundary.{v} (0 : Index n)
variable (H : Outer.{v} n) (hn : 3 ≤ n.len)

structure Reads (H : Outer.{v} n) (P : Panel.{v} (0 : Index n)) : Prop where
  obj : ∀ {r} (d : Missing 0 r) (a : Index n), r.toOrderHom a = a →
    P.ob a = (chart H r d).ob a
  rows : ∀ {a b m} {s : Flag n m} (h : Admissible a b s) (k : Visible 0 s)
    {r} (d : Missing 0 r), Fixes r s →
    HEq (P.act _ _ _ _ h k) (evaluateFlag (chart H r d) h)

include hn in
lemma missPoint (a : Index n) : Missing 0 (n.const n a) := by
  let j : Index n := ⟨1,by omega⟩
  let k : Index n := ⟨2,by omega⟩
  by_cases e : a = j
  · exact ⟨k,by intro h; have := congrArg Fin.val h; simp [k] at this,
      fun _ => show a ≠ k from e.symm ▸ (show j ≠ k by intro h; have := congrArg Fin.val h; simp [j,k] at this)⟩
  exact ⟨j,by intro h; have := congrArg Fin.val h; simp [j] at this,fun _ => e⟩

include hn in
lemma panelExists : ∃ P : Panel.{v} (0 : Index n), Reads H P := by
  let O := fun a => (chart H _ (missPoint hn a)).ob a
  have obj {r : n ⟶ n} (d : Missing 0 r) (a : Index n) (w : r.toOrderHom a = a) :
      O a = (chart H r d).ob a := by
    have e : n.const n a ≫ r = n.const n a := by ext : 2; exact funext fun _ => w
    exact congrArg (fun X => X.ob a) (chartFixed H (missPoint hn a) d e)
  have glue (a b : Index n) m (s : Flag n m) (h : Admissible a b s) (v : Visible 0 s) :
      ∃ g : MotCategoriesQuasi.Action (O a) (O b) m,
        ∀ r (d : Missing 0 r), Fixes r s → HEq g (evaluateFlag (chart H r d) h) := by
    obtain ⟨p,e,f,w⟩ := adapted h v
    have eq : MotCategoriesQuasi.Action (O a) (O b) m =
        MotCategoriesQuasi.Action ((chart H p e).ob a) ((chart H p e).ob b) m := by
      rw [obj e a (f 0 _ (h.2 0).1),obj e b (f 0 _ (h.2 0).2.1)]
    refine ⟨cast eq.symm (evaluateFlag (chart H p e) h),fun r d k => (cast_heq _ _).trans ?_⟩
    rw [chartFixed H e d (w r k)]
    exact fixedAction _ h f
  choose R W using glue
  refine ⟨⟨O,R,?_,?_,?_,?_⟩,obj,fun h v r d k => W _ _ _ _ h v r d k⟩
  · intro a b m s h k l f g u
    obtain ⟨r,d,w,_⟩ := adapted h k
    refine moveNat f (obj d a (w 0 _ (h.2 0).1)) (obj d b (w 0 _ (h.2 0).2.1))
      (W _ _ _ _ h k r d w) (W _ _ _ _ g u r d (fun _ => w _)) ?_
    intro x
    unfold evaluateFlag
    rw [(chart H r d).natural _ _ _ _ h _ f g]
    exact NatTrans.naturality_apply ((chart H r d).act _ _ _ _ h) f.op
      (show (stdSimplex.obj m ⊗ ((chart H r d).ob a).val).obj (op m) from
        (stdSimplex.objEquiv.symm (𝟙 m),x))
  · intro a m s h k
    obtain ⟨r,d,w,_⟩ := adapted h k
    exact moveUnit (obj d a (w 0 _ (h.2 0).1)) (W _ _ _ _ h k r d w)
      ((chart H r d).unit _ _ _ h (singletonFlag h))
  · intro a b c m s t z h g j u v w e
    obtain ⟨r,d,l,_⟩ := adapted j w
    have ls : Fixes r s := fun p x hx => l p x (by rw [e]; exact Or.inl hx)
    have lt : Fixes r t := fun p x hx => l p x (by rw [e]; exact Or.inr hx)
    exact moveComp (obj d a (ls 0 _ (h.2 0).1)) (obj d b (lt 0 _ (g.2 0).1))
      (obj d c (lt 0 _ (g.2 0).2.1)) (W _ _ _ _ h u r d ls)
      (W _ _ _ _ g v r d lt) (W _ _ _ _ j w r d l) ((chart H r d).comp _ _ _ _ _ _ _ h g j e)
  · intro a b s h k
    obtain ⟨r,d,w,_⟩ := adapted h k
    exact transportGood (obj d a (w 0 _ (h.2 0).1)) (obj d b (w 0 _ (h.2 0).2.1))
      (W _ _ _ _ h k r d w) (runGood _ ((chart H r d).inv _ _ _ _ h rfl))

variable {H hn}
lemma chartAt (z : (horn n.len (0 : Index n) : SSet.{v+1}).obj (op l)) (H : Outer.{v} n) :
    ∃ (p : n ⟶ n) (d : Missing 0 p),
      (∀ x, p.toOrderHom ((stdSimplex.objEquiv z.val).toOrderHom x) =
        (stdSimplex.objEquiv z.val).toOrderHom x) ∧
      H.app _ z = (chart H p d).restrict (stdSimplex.objEquiv z.val) := by
  let f : l ⟶ n := stdSimplex.objEquiv z.val
  have vis : ∃ j, j ≠ 0 ∧ ∀ x, f.toOrderHom x ≠ j := by
    have hz := z.property
    rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall,not_forall] at hz
    obtain ⟨j,hj⟩ := hz
    exact ⟨j,fun h => hj (Or.inr h),fun x h => hj (Or.inl ⟨x,h⟩)⟩
  obtain ⟨p,d,k⟩ := coverRange f vis
  have ze : (horn n.len 0 : SSet.{v+1}).map f.op (inHorn p d) = z := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext : 2
    exact funext k
  exact ⟨p,d,k,(congrArg (H.app _) ze.symm).trans (NatTrans.naturality_apply H f.op _)⟩

lemma chartEdge (X : MotCategoriesQuasi.Diagram.{v} n) (hab : a ≤ b) :
    let f := stdSimplex.objEquiv (stdSimplex.edge.{v+1} n.len a b hab)
    ∀ (m : SimplexCategory), (edgeFunctor (X.restrict f)).app (op m) =
      ↾(evaluateFlag X (pairOK hab m)) := by
  intro f m
  let h := pairOK hab ⦋0⦌
  have w : imageFlag f (fun _ : Index ⦋0⦌ => Set.univ) = pairFlag a b ⦋0⦌ := by
    funext t
    ext x
    constructor
    · rintro ⟨j,_,rfl⟩
      change Fin 2 at j
      fin_cases j
      · exact Or.inl rfl
      exact Or.inr rfl
    rintro (rfl|e)
    · exact ⟨0,Set.mem_univ _,rfl⟩
    exact ⟨1,Set.mem_univ _,(show x = b from e).symm⟩
  have u : (X.restrict f).act 0 1 ⦋0⦌ (fun _ => Set.univ)
      (by exact ⟨monotone_const, fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ => ⟨Fin.zero_le _, Fin.le_last _⟩⟩⟩) = X.act a b _ _ h := by
    dsimp only [CoherentSimplex.restrict]
    congr 1
  apply ConcreteCategory.hom_ext
  intro x
  unfold edgeFunctor evaluateFlag
  erw [u,X.natural _ _ _ _ h _ (m.const ⦋0⦌ 0) (pairOK hab m)]
  rfl

def edgeOf (P : Panel.{v} (0 : Index n)) (hab : a ≤ b)
    (v : Visible 0 (pairFlag a b ⦋0⦌)) : (P.ob a).val ⟶ (P.ob b).val where
  app m := ↾P.act _ _ _ _ (pairOK hab m.unop)
    (by obtain ⟨j,e,k⟩ := v; exact ⟨j,e,fun _ => k 0⟩)
  naturality := by
    intro m l f
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨j,e,k⟩ := v
    exact P.nat _ _ _ _ (pairOK hab _) ⟨j,e,fun _ => k 0⟩
      _ f.unop (pairOK hab _) ⟨j,e,fun _ => k 0⟩ x

lemma transportMap {A B C D : SSet.{v}} (e : A = C) (k : B = D) (f : A ⟶ B) (g : C ⟶ D)
    (w : ∀ m, HEq (fun x => f.app (op m) x) (fun x => g.app (op m) x)) :
    eqToHom e.symm ≫ f ≫ eqToHom k = g := by
  subst C D
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  ext m x
  exact congrFun (eq_of_heq (w m.unop)) x

lemma Reads.edge (W : Reads H P) (hn : 3 ≤ n.len) (hab : a ≤ b)
    (v : Visible 0 (pairFlag a b ⦋0⦌)) :
    Monoidal.Realizes (hornEdge hn H a b hab) (edgeOf P hab v) := by
  obtain ⟨p,d,k,e⟩ := chartAt (horn.edge₃ n.len 0 a b hab hn) H
  unfold hornEdge
  rw [e]
  have ka : p.toOrderHom a = a := k 0
  have kb : p.toOrderHom b = b := k 1
  refine ⟨congrArg Subtype.val (W.obj d a ka).symm,congrArg Subtype.val (W.obj d b kb).symm,
    ?_⟩
  refine transportMap (congrArg Subtype.val (W.obj d a ka).symm) (congrArg Subtype.val (W.obj d b kb).symm) _ _ ?_
  intro m
  have vf : Visible 0 (pairFlag a b m) := by
    obtain ⟨j,h,t⟩ := v
    exact ⟨j,h,fun _ => t 0⟩
  have fx : Fixes p (pairFlag a b m) := by
    rintro t x (rfl|h)
    · exact ka
    exact (show x = b from h).symm ▸ kb
  have he := W.rows (pairOK hab m) vf d fx
  have eq := chartEdge (chart H p d) hab m
  dsimp only at eq
  erw [eq]
  exact he.symm

open MotYonedaFree.Transport
lemma sample (f : T ⟶ space A B) (z : Vertex T) (x : A.obj (op m)) :
    (unname (f.app _ z).val).app _ x =
    (ev f).app _ (x,T.map (m.const ⦋0⦌ 0).op z) := by
  have e : SSet.const (X := 𝟙_ SSet) (f.app _ z).val =
      SSet.const z ≫ f ≫ (core _).ι := by rw [SSet.const_comp]; rfl
  rw [unname,e,uncurry_natural_left]
  rfl

lemma step (f : T ⟶ space A B) {x y : Vertex T} (e : Edge x y) :
    NaturallyEquivalent (unname (f.app _ x).val) (unname (f.app _ y).val) := by
  rw [NaturallyEquivalent,namedUnname,namedUnname]
  let d := (e.map f).map (core (Mapping A B)).ι
  have : IsIso (HomotopyCategory.homMk d) := (good_iff d).mp (MotCategoriesQuasi.coreEdge (f.app _ e.edge))
  exact ⟨@asIso _ _ _ _ (HomotopyCategory.homMk d) this⟩

end
variable {k : Index n}
abbrev topV (i : Index n) := Vertex (rim.{v} i).toSSet
def low (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) : topV.{v} i :=
  ⟨⟨⟨_,pairOK (Fin.le_last i) _⟩⟩,k,show i.val < k.val by omega,show k.val < n.len by omega,
    Or.inl (fun _ e => by
      have u : k = i ∨ k = last n := e
      rcases u with h|h
      · have := congrArg Fin.val h; omega
      · have : k.val = n.len := congrArg Fin.val h; omega)⟩

def triple (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) : topV.{v} i := by
  have ik : i < k := show i.val < k.val by omega
  have kl : k < last n := show k.val < n.len by omega
  refine ⟨⟨⟨fun _ => {i,k,last n},monotone_const,fun _ =>
    ⟨by simp,by simp,?_⟩⟩⟩,k,ik,kl,Or.inr fun _ => by simp⟩
  intro j hj
  simp at hj
  rcases hj with rfl|rfl|rfl
  · exact ⟨le_rfl,Fin.le_last _⟩
  · exact ⟨ik.le,kl.le⟩
  exact ⟨Fin.le_last _,le_rfl⟩

abbrev support (z : topV.{v} i) := z.val.down.val 0

lemma link (x y : topV.{v} i) (le : support x ⊆ support y)
    (w : ∃ j, i < j ∧ j < last n ∧ (j ∉ support y ∨ j ∈ support x)) :
    Nonempty (Edge x y) := by
  let s : Flag n ⦋1⦌ := fun t => if t = 0 then support x else support y
  have h : Admissible i (last n) s := by
    constructor
    · intro t u e
      change Fin 2 at t u
      fin_cases t <;> fin_cases u
      · exact le_rfl
      · exact le
      · contradiction
      exact le_rfl
    intro t
    change Fin 2 at t
    fin_cases t
    · exact x.val.down.property.2 0
    exact y.val.down.property.2 0
  have side : Side i s := by
    obtain ⟨j,a,b,u|u⟩ := w
    · refine ⟨j,a,b,Or.inl ?_⟩
      intro t
      change Fin 2 at t
      fin_cases t
      · exact fun z => u (le z)
      exact u
    refine ⟨j,a,b,Or.inr ?_⟩
    intro t
    change Fin 2 at t
    fin_cases t
    · exact u
    exact le u
  refine ⟨Edge.mk ⟨⟨⟨s,h⟩⟩,side⟩ ?_ ?_⟩ <;>
    apply Subtype.ext <;> apply ULift.ext <;> apply Subtype.ext <;> funext t <;>
    change Fin 1 at t <;> fin_cases t <;> rfl

lemma rim_induction (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len)
    (R : topV.{v} i → Prop) (step : ∀ x y, Edge x y → R x → R y)
    (p : R (low hi hk hn)) (q : n.len = 3 → R (triple hi hk hn)) (x : topV.{v} i) : R x := by
  have ik : i < k := show i.val < k.val by omega
  have kl : k < last n := show k.val < n.len by omega
  have le : support (low hi hk hn) ⊆ support x := by
    rintro z (rfl|e)
    · exact (x.val.down.property.2 0).1
    exact (show z = last n from e).symm ▸ (x.val.down.property.2 0).2.1
  by_cases miss : ∃ j, i < j ∧ j < last n ∧ j ∉ support x
  · obtain ⟨j,l,r,e⟩ := miss
    exact step _ _ (link _ _ le ⟨j,l,r,Or.inl e⟩).some p
  have mid : k ∈ support x := by_contra fun e => miss ⟨k,ik,kl,e⟩
  have le' : support (triple hi hk hn) ⊆ support x := by
    intro z hz
    change z ∈ ({i,k,last n} : Set (Index n)) at hz
    simp at hz
    rcases hz with rfl|rfl|rfl
    · exact (x.val.down.property.2 0).1
    · exact mid
    exact (x.val.down.property.2 0).2.1
  apply step _ _ (link _ _ le' ⟨k,ik,kl,Or.inr (by change k ∈ ({i,k,last n} : Set _); simp)⟩).some
  by_cases e : n.len = 3
  · exact q e
  let j : Index n := ⟨3,by omega⟩
  have l : i < j := show i.val < 3 by omega
  have r : j < last n := show 3 < n.len by omega
  have d : j ∉ support (triple hi hk hn) := by
    change j ∉ ({i,k,last n} : Set _)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (u|u|u)
    · exact l.ne' u
    · exact (show k < j from show k.val < 3 by omega).ne' u
    exact r.ne u
  exact step _ _ (link _ _ (by
    change ({i,last n} : Set _) ⊆ {i,k,last n}
    intro z hz; simp at hz ⊢; tauto) ⟨j,l,r,Or.inl d⟩).some p

open MotYonedaFree.Transport
variable (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len)
include hi hk hn in
lemma pairSeen : Visible 0 (pairFlag i (last n) ⦋0⦌) := by
  refine ⟨k, by intro e; subst k; simp at hk, ?_⟩
  intro t e
  rcases (show k = i ∨ k = last n from e) with h|h
  · have := congrArg Fin.val h; omega
  · have : k.val = n.len := congrArg Fin.val h; omega

lemma lowValue :
    unname ((rimMap P hi).app _ (low hi hk hn)).val =
      edgeOf P (Fin.le_last i) (pairSeen hi hk hn) := by
  ext m x
  refine (sample (m := m.unop) (rimMap P hi) (low hi hk hn) x).trans ?_
  rw [rimMap,ev_known]
  have v : Visible 0 (pairFlag i (last n) m.unop) := by
    obtain ⟨j,e,w⟩ := pairSeen hi hk hn
    exact ⟨j,e,fun _ => w 0⟩
  exact via_visible P (pairOK (Fin.le_last i) m.unop) v _ x

lemma tripleValue (l : i < k) (r : k < last n) :
    unname ((rimMap P hi).app _ (triple hi hk hn)).val =
      edgeOf P l.le (visibleLeft (pairOK l.le _) r) ≫
      edgeOf P r.le (visibleRight hi (pairOK r.le _) l) := by
  ext m x
  refine (sample (m := m.unop) (rimMap P hi) (triple hi hk hn) x).trans ?_
  rw [rimMap,ev_known]
  let z := (rim.{v} i).toSSet.map (m.unop.const ⦋0⦌ 0).op (triple hi hk hn)
  refine read_split P (pairOK l.le m.unop) (pairOK r.le m.unop) z.val.down.property ?_
    (visibleLeft (pairOK l.le _) r) (visibleRight hi (pairOK r.le _) l)
    (sideCut hi z.val.down.property z.property) x
  intro t
  change ({i,k,last n} : Set _) = {i,k} ∪ {k,last n}
  ext j
  simp
  tauto

lemma realizesEq {C D : SSet.{v}} {z : Relations.Arrow Categories.{v}}
    {a : A ⟶ B} {b : C ⟶ D} (x : Monoidal.Realizes z a) (y : Monoidal.Realizes z b) :
    ∃ (e : A = C) (k : B = D), eqToHom e.symm ≫ a ≫ eqToHom k = b := by
  obtain ⟨rfl,rfl,rfl⟩ := x
  exact y

lemma realizesComposite {C D U V : SSet.{v}} {z w : Relations.Arrow Categories.{v}}
    {a : A ⟶ B} {b : B ⟶ C} {f : D ⟶ U} {g : U ⟶ V}
    (xa : Monoidal.Realizes z a) (xb : Monoidal.Realizes w b)
    (xf : Monoidal.Realizes z f) (xg : Monoidal.Realizes w g) (e : A = D) (t : C = V) :
    eqToHom e.symm ≫ (a ≫ b) ≫ eqToHom t = f ≫ g := by
  obtain ⟨_,rfl,rfl⟩ := realizesEq xa xf
  obtain ⟨_,_,rfl⟩ := realizesEq xb xg
  subst D V
  simp

variable {P} {H : Outer.{v} n}
lemma rimTest (W : Reads H P) (R : ((P.ob i).val ⟶ (P.ob (last n)).val) → Prop)
    (mv : ∀ {a b}, NaturallyEquivalent a b → R a → R b)
    (p : ∀ p : (P.ob i).val ⟶ (P.ob (last n)).val,
      Monoidal.Realizes (hornEdge hn H i (last n) (Fin.le_last _)) p → R p)
    (q : n.len = 3 → ∀ (B : SSet.{v}) (f : (P.ob i).val ⟶ B) (g : B ⟶ (P.ob (last n)).val),
      Monoidal.Realizes (hornEdge hn H i k (show i.val ≤ k.val by omega)) f →
      Monoidal.Realizes (hornEdge hn H k (last n) (Fin.le_last _)) g → R (f ≫ g))
    (x : topV.{v} i) : R (unname ((rimMap P hi).app _ x).val) := by
  refine rim_induction hi hk hn (fun z => R (unname ((rimMap P hi).app _ z).val))
    (fun _ _ e => mv (step _ e)) ?_ ?_ x
  · rw [lowValue P hi hk hn]
    exact p _ (W.edge hn _ _)
  intro dim
  have l : i < k := show i.val < k.val by omega
  have r : k < last n := show k.val < n.len by omega
  rw [tripleValue P hi hk hn l r]
  exact q dim _ _ _ (W.edge hn _ _) (W.edge hn _ _)

lemma fill {hl : i < last n} (L : Solution P hi hl) (W : Reads H P) :
    ∃ σ : stdSimplex.obj n ⟶ Categories.{v}, H = (horn n.len 0).ι ≫ σ := by
  let X := Core.assemble P.ob (fun a => (P.ob a).property) L.maps
    (fun _ _ _ h _ => actUnit L h) (fun _ _ _ _ _ _ _ h g d e => actComp L h g d e)
  refine ⟨SSet.yonedaEquiv.symm (show Categories.obj (op n) from X),?_⟩
  ext l z
  let f : l.unop ⟶ n := stdSimplex.objEquiv z.val
  obtain ⟨p,d,k,e⟩ := chartAt z H
  change H.app l z = X.restrict f
  refine e.trans ?_
  symm
  apply diagram_ext
  · exact funext fun a => W.obj d _ (k a)
  intro a b m s h
  have fx : Fixes p (imageFlag f s) := by rintro _ _ ⟨x,_,rfl⟩; exact k x
  have v : Visible 0 (imageFlag f s) := by
    obtain ⟨j,hj,u⟩ := d
    exact ⟨j,hj,fun t ht => u j (fx t j ht)⟩
  exact (heq_of_eq (actVisible L (admissible_image f h) v)).trans (W.rows _ v d fx)

def CanLift (T A B D : SSet.{v}) (a : A ⟶ B) (R : (B ⟶ D) → Prop) :=
  ∀ (S : T.Subcomplex) (r : S.toSSet ⟶ space B D)
    (_ : ∀ x : Vertex S.toSSet, R (unname (r.app _ x).val))
    (b : T ⟶ space A D) (h : S.toSSet ⊗ Δ[1] ⟶ space A D)
    (_ : ι₀ ≫ h = S.ι ≫ b) (_ : ι₁ ≫ h = r ≫ pull D a),
    ∃ (d : T ⟶ space B D) (K : T ⊗ Δ[1] ⟶ space A D),
      S.ι ≫ d = r ∧ (S.ι ▷ Δ[1]) ≫ K = h ∧ ι₀ ≫ K = b ∧ ι₁ ≫ K = d ≫ pull D a

lemma solve {D : SSet.{v}} (W : Reads H P)
    (a : A ⟶ B) (R : (B ⟶ D) → Prop)
    (mv : ∀ {a b}, NaturallyEquivalent a b → R a → R b)
    (can : CanLift (Core.flags i (last n)) A B D a R)
    (ea : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) a)
    (p : B ⟶ D) (ep : Monoidal.Realizes (hornEdge hn H i (last n) (Fin.le_last _)) p)
    (hp : R p)
    (comp : n.len = 3 → ∃ (U : SSet.{v}) (q : B ⟶ U) (r : U ⟶ D),
      Monoidal.Realizes (hornEdge hn H i k (show i.val ≤ k.val by omega)) q ∧
      Monoidal.Realizes (hornEdge hn H k (last n) (Fin.le_last _)) r ∧ R (q ≫ r)) :
    ∃ σ : stdSimplex.obj n ⟶ Categories.{v}, H = (horn n.len 0).ι ≫ σ := by
  have hl : i < last n := show i.val < n.len by omega
  have e₀ : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) (headMap P hl) :=
    W.edge hn _ (visibleLeft (pairOK (Fin.zero_le i) _) hl)
  obtain ⟨hA,hB,w⟩ := realizesEq e₀ ea
  obtain ⟨_,hD,_⟩ := realizesEq (W.edge hn _ (pairSeen hi hk hn)) ep
  subst A B D
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at w
  subst a
  have test : ∀ x : topV.{v} i, R (unname ((rimMap P hi).app _ x).val) := by
    refine rimTest hi hk hn W R mv ?_ ?_
    · intro y hy
      obtain ⟨_,_,e⟩ := realizesEq ep hy
      simp at e
      exact e ▸ hp
    intro dim U f g hf hg
    obtain ⟨U',q,r,hq,hr,h⟩ := comp dim
    have e := realizesComposite hq hr hf hg rfl rfl
    simp at e
    exact e ▸ h
  obtain ⟨d,K,u,v,s,t⟩ := can (rim i) (rimMap P hi) test (baseMap P hi hl)
    (wallMap P hi hl) (wall_zero P hi hl) (wall_one P hi hl)
  exact fill hi (hl := hl) ⟨d,K,u,v,s,t⟩ W

open Mot.Day Operations Transitions
/-- Conditional on the relative restriction theorem, the two missing
actions can be filled simultaneously, with no choice of a missing face. -/
theorem pairedHorn_conditional (extend : Expected.extend.{u,v}) : Expected.pairedHorn.{u,v} := by
  intro G F D n inst j f hj hy a ha m hm H i k hi hk ea _ p ep hp comp
  obtain ⟨P,W⟩ := panelExists (n := ⦋m⦌) H hm
  let R : (value G.val n ⟶ D) → Prop :=
    fun q => Linear.{u,v} (Transitions.chart G n ≫ q)
  refine solve (n := ⦋m⦌) hi hk hm W a R ?_ ?_ ea p ep ?_ ?_
  · intro q r h hq b c hc w
    exact Invariance.preservesNatural (specialize (specialize h (Transitions.chart G n)) c)
      (hq b c hc w)
  · intro S r hr b h s t
    obtain ⟨d,K,u,v,w,z,_⟩ := extend hj hy ha S r hr b h s t
    exact ⟨d,K,u,v,w,z⟩
  · rw [condition,unnameNamed] at hp
    exact hp
  · intro e
    obtain ⟨B,q,r,x,y,h⟩ := comp e
    rw [condition,unnameNamed] at h
    exact ⟨B,q,r,x,y,h⟩

theorem pairedHorn : Expected.pairedHorn.{u,v} :=
  pairedHorn_conditional.{u,v} (@extend.{u,v})

end GeoVolumeTwo.MotDay.Restriction.Active
