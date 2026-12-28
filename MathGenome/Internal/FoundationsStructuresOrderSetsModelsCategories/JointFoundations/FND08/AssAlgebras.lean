import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FiniteTensor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.AssAlgebras
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.OrderedOperads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_01
import Mathlib.Data.Fintype.Card

noncomputable section
open CategoryTheory MonoidalCategory
open Specs.JointFoundations.FND08.AssAlg Specs.JointFoundations.FND08.D04
namespace JointFoundations.FND08.AssAlg
universe w u v
variable {I J K L : Type w}
def pull (e : I ≃ J) (p : O J) : O I := Ordered.pull e p

lemma consEquiv {o : O I} {p : O J} (e : U.{w} ⊕ I ≃ U.{w} ⊕ J)
    (h : append single o = pull e (append single p)) :
    ∃ d : I ≃ J, e = Equiv.sumCongr (.refl _) d ∧ o = pull d p := by
  have lt {x y} (l : (append single o).lt x y) : Sum.Lex single.lt p.lt (e x) (e y) := by
    rw [h] at l
    exact l
  have h0 : e (.inl .unit) = .inl .unit := by
    obtain ⟨x,hx⟩ := e.surjective (.inl .unit)
    cases x with
    | inl => exact hx
    | inr i =>
      have a := lt (.sep .unit i)
      rw [hx] at a
      cases he : e (.inl .unit) <;> rw [he] at a
      · cases a
  have ex (i : I) : ∃ j, e (.inr i) = .inr j := by
    cases hi : e (.inr i) with
    | inr j => exact ⟨j,rfl⟩
    | inl x => cases e.injective (hi.trans h0.symm)
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro i j hij
      exact Sum.inr.inj (e.injective ((hf i).trans (by rw [hij, hf])))
    · intro j
      obtain ⟨x,hx⟩ := e.surjective (.inr j)
      cases x with
      | inl x => rw [show x = .unit from rfl,h0] at hx; contradiction
      | inr i => exact ⟨i,Sum.inr.inj ((hf i).symm.trans hx)⟩
  refine ⟨Equiv.ofBijective f bij, Equiv.ext ?_, Ordered.Operation.ext _ _ ?_⟩
  · rintro (x|i)
    · exact h0
    · exact hf i
  · intro i j a
    have b := lt (.inr a)
    rw [hf,hf] at b
    change p.lt (f i) (f j)
    exact Sum.lex_inr_inr.mp b

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : Tensors.{w,u,v} C} (H : Cuts T) {A B : C} [Finite I] [Finite J] [Finite K] [Finite L]
def re (e : I ≃ J) (f : Op T A J) : Op T A I := (perm T A e).hom ≫ f
def unitOp (η : 𝟙_ C ⟶ A) : Op T A E := (empty T A).hom ≫ η
def wire (T : Tensors.{w,u,v} C) (A : C) : Op T A U := (T.one A).hom
def join (μ : A ⊗ A ⟶ A) (f : Op T A I) (g : Op T A J) : Op T A (I ⊕ J) :=
  (H.cut A I J).hom ≫ (f ⊗ₘ g) ≫ μ

/-- A product built from the first input and the product of the remaining
inputs. The equivalence records the actual labels at each step. -/
inductive Word (M : MonObj A) : {I : Type w} → [Finite I] → O I → Op T A I → Prop
  | nil {I : Type w} [Finite I] (e : I ≃ E) :
    Word M (pull e zero) (re e (unitOp M.one))
  | cons {I J : Type w} [Finite I] [Finite J] (e : I ≃ U.{w} ⊕ J)
    {o : O J} {f : Op T A J} (a : Word M o f) :
    Word M (pull e (append single o)) (re e (join H M.mul (wire T A) f))

variable (h : Coherent T) {M : MonObj A} {o : O I} {f : Op T A I}
include h
lemma re_id (f : Op T A I) : re (.refl I) f = f := by
  unfold re perm
  erw [h.refl, Category.id_comp]
lemma re_re (e : I ≃ J) (d : J ≃ K) (g : Op T A K) :
    re e (re d g) = re (e.trans d) g := by
  unfold re perm
  erw [← Category.assoc, h.trans d e (fun _ => A)]
lemma Word.rename (a : Word H M o f) (e : J ≃ I) : Word H M (pull e o) (re e f) := by
  cases a with
  | nil d => rw [re_re h]; exact .nil (e.trans d)
  | cons d b => rw [re_re h]; exact .cons (e.trans d) b

omit h in
lemma re_join (μ : A ⊗ A ⟶ A) (e : I ≃ J) (d : K ≃ L) (f : Op T A J) (g : Op T A L) :
    re (Equiv.sumCongr e d) (join H μ f g) = join H μ (re e f) (re d g) := by
  unfold join re
  rw [← Category.assoc, H.permute, Category.assoc, tensorHom_comp_tensorHom_assoc]

lemma Word.unique (a : Word H M o f) {p : O I} {g : Op T A I} (b : Word H M p g)
    (eq : o = p) : f = g := by
  induction a with
  | nil e =>
    cases b with
    | nil d => rw [show e = d from Equiv.ext fun i => nomatch e i]
    | cons d _ => exact (e (d.symm (.inl .unit))).elim
  | @cons I J _ _ e r x a ih =>
    cases b with
    | nil d => exact (d (e.symm (.inl .unit))).elim
    | @cons _ K _ _ d s y b =>
      have q : append single r = pull (e.symm.trans d) (append single s) := by
        apply Ordered.Operation.ext
        intro i j l
        have t : (pull e (append single r)).lt (e.symm i) (e.symm j) := by
          change (append single r).lt (e (e.symm i)) (e (e.symm j))
          simpa using l
        rw [eq] at t
        exact t
      obtain ⟨k,hk,hr⟩ := consEquiv _ q
      have hd : d = e.trans (Equiv.sumCongr (.refl _) k) := by
        rw [← hk]; ext i; simp
      rw [hd, ← re_re h, re_join, re_id h, ih (Word.rename H h b k) hr]

omit h in
lemma total {I : Type w} [Finite I] (M : MonObj A) (o : O I) : ∃ f, Word H M o f := by
  classical
  let := Fintype.ofFinite I
  cases isEmpty_or_nonempty I with
  | inl he =>
    let e := Equiv.equivOfIsEmpty I E.{w}
    rw [show o = pull e zero from Ordered.Operation.ext _ _ fun i => isEmptyElim i]
    exact ⟨_, .nil e⟩
  | inr hn =>
    let : IsTrans I o.lt := ⟨fun _ _ _ => o.trans⟩
    let : Std.Irrefl o.lt := ⟨o.irrefl⟩
    obtain ⟨i,_,hi⟩ := (Finite.wellFounded_of_trans_of_irrefl o.lt).has_min Set.univ
      Set.univ_nonempty
    let J := {j : I // ¬ j = i}
    let e : U.{w} ⊕ J ≃ I :=
      (Equiv.sumCongr (Equiv.ofUnique _ {j : I // j = i}) (.refl J)).trans
        (Equiv.sumCompl (· = i))
    let p : O J :=
      { lt := fun x y => o.lt x.val y.val
        irrefl := fun _ => o.irrefl _
        trans := o.trans
        tri := fun x y => (o.tri x y).imp_right (Or.imp_left Subtype.ext)
        output := by simp
        extreme := fun _ => id }
    have he : append single p = pull e o := by
      apply Ordered.Operation.ext
      intro x y l
      cases l with
      | inl l => exact False.elim l
      | inr l => exact l
      | sep a b =>
        change o.lt i b.val
        exact (o.tri i b).resolve_right (fun h => h.elim (Ne.symm b.property) (hi b trivial))
    have eq : o = pull e.symm (append single p) := by
      rw [he]
      apply Ordered.Operation.ext
      intro x y l
      change o.lt (e (e.symm x)) (e (e.symm y))
      simpa using l
    obtain ⟨f,hf⟩ := total M p
    rw [eq]
    exact ⟨_, .cons e.symm hf⟩
termination_by @Fintype.card I (Fintype.ofFinite I)
decreasing_by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  exact Fintype.card_subtype_lt (p := fun j : I => ¬ j = i) (x := i) (by simp)

section
omit h
variable (η : 𝟙_ C ⟶ A) (μ : A ⊗ A ⟶ A) (x : Op T A I) (y : Op T A J) (z : Op T A K)
lemma left_eq :
    join H μ (unitOp η) x = re (Equiv.emptySum E I) x ↔
    ((empty T A).hom ⊗ₘ x) ≫ η ▷ A ≫ μ = ((empty T A).hom ⊗ₘ x) ≫ (λ_ A).hom := by
  unfold join unitOp re
  rw [← H.left, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
    cancel_epi, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
lemma right_eq :
    join H μ x (unitOp η) = re (Equiv.sumEmpty I E) x ↔
    (x ⊗ₘ (empty T A).hom) ≫ A ◁ η ≫ μ = (x ⊗ₘ (empty T A).hom) ≫ (ρ_ A).hom := by
  unfold join unitOp re
  rw [← H.right, Category.assoc, Category.assoc, ← rightUnitor_naturality,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
    cancel_epi, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

lemma assoc_eq :
    join H μ (join H μ x y) z = re (Equiv.sumAssoc I J K) (join H μ x (join H μ y z)) ↔
    ((x ⊗ₘ y) ⊗ₘ z) ≫ μ ▷ A ≫ μ =
    ((x ⊗ₘ y) ⊗ₘ z) ≫ (α_ A A A).hom ≫ A ◁ μ ≫ μ := by
  let b := (H.cut A (I ⊕ J) K).hom ≫ ((H.cut A I J).hom ⊗ₘ 𝟙 (pow T A K))
  have : IsIso b := by unfold b; infer_instance
  rw [← cancel_epi b]
  unfold b join re
  simp only [Category.assoc, ← tensorHom_id, ← id_tensorHom,
    associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp]
  have a := H.assoc A I J K
  have r := congrArg (fun q => q ≫ (x ⊗ₘ (y ⊗ₘ z)) ≫ (𝟙 A ⊗ₘ μ) ≫ μ) a
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp] at r
  rw [r]

omit [Finite I] [Finite J] [Finite K] [Finite L]
lemma pull_append (e : I ≃ J) (d : K ≃ L) (p : O J) (q : O L) :
    pull (Equiv.sumCongr e d) (append p q) = append (pull e p) (pull d q) := by
  symm
  apply Ordered.Operation.ext
  intro i j l
  cases l with
  | inl h => exact .inl h
  | inr h => exact .inr h
  | sep => exact .sep _ _

lemma append_assoc (o : O I) (p : O J) (q : O K) :
    append (append o p) q = pull (Equiv.sumAssoc I J K) (append o (append p q)) := by
  apply Ordered.Operation.ext
  intro i j l
  cases l with
  | inl l =>
    cases l with
    | inl h => exact .inl h
    | inr h => exact .inr (.inl h)
    | sep => exact .sep _ _
  | inr h => exact .inr (.inr h)
  | sep a b =>
    cases a
    · exact .sep _ _
    · exact .inr (.sep _ _)
lemma zero_append (p : O J) : append zero p = pull (Equiv.emptySum E J) p := by
  apply Ordered.Operation.ext
  intro i j l
  cases l with
  | inl h => exact False.elim h
  | inr h => exact h
  | sep a => cases a
lemma append_zero (p : O J) : append p zero = pull (Equiv.sumEmpty J E) p := by
  apply Ordered.Operation.ext
  intro i j l
  cases l with
  | inl h => exact h
  | inr h => exact False.elim h
  | sep _ a => cases a
end

lemma extend (a : Word H M o f) :
    Word H M (append single o) (join H M.mul (wire T A) f) := by
  have b := Word.cons (.refl _) a
  rw [re_id h] at b
  exact b

lemma nilWord (M : MonObj A) : Word H M zero (unitOp M.one) := by
  have b := Word.nil (H := H) (M := M) (.refl _)
  rw [re_id h] at b
  exact b

lemma oneWord (M : MonObj A) : Word H M single (wire T A) := by
  have b := extend H h (nilWord H h M)
  rw [append_zero, (right_eq H M.one M.mul _).mpr (by rw [M.mul_one])] at b
  have a := Word.rename H h b (Equiv.sumEmpty U E).symm
  rw [re_re h, Equiv.symm_trans_self, re_id h] at a
  exact a

/-- Regroup consecutive factors, allowing either interval to be empty. -/
lemma Word.add (a : Word H M o f) {p : O J} {g : Op T A J} (b : Word H M p g) :
    Word H M (append o p) (join H M.mul f g) := by
  induction a with
  | nil e =>
    have c := Word.rename H h b (Equiv.emptySum E J)
    rw [← zero_append, ← (left_eq H M.one M.mul _).mpr (by rw [M.one_mul])] at c
    have d := Word.rename H h c (Equiv.sumCongr e (.refl J))
    rw [pull_append, re_join, re_id h] at d
    exact d
  | cons e _ ih =>
    have c := Word.rename H h (extend H h ih) (Equiv.sumAssoc _ _ _)
    rw [← append_assoc, ← (assoc_eq H M.mul _ _ _).mpr (by rw [M.mul_assoc])] at c
    have d := Word.rename H h c (Equiv.sumCongr e (.refl J))
    rw [pull_append, re_join, re_id h] at d
    exact d

lemma unrename (e : J ≃ I) (a : Word H M (pull e o) (re e f)) : Word H M o f := by
  have b := Word.rename H h a e.symm
  rw [re_re h, Equiv.symm_trans_self, re_id h] at b
  have q : pull e.symm (pull e o) = o := by
    apply Ordered.Operation.ext
    intro i j t
    change o.lt (e (e.symm i)) (e (e.symm j)) at t
    simpa using t
  rwa [q] at b

def catOrd (o : O I) {D : I → Type w} (p : ∀ i, O (D i)) : O (Sigma D) :=
  Ordered.concat (B := D) (a := fun _ _ => ()) o p
def Sub (H : Cuts T) (M : MonObj A) (o : O I) (f : Op T A I) : Prop :=
  ∀ {D : I → Type w} [∀ i, Finite (D i)] {p : ∀ i, O (D i)} {g : ∀ i, Op T A (D i)},
    (∀ i, Word H M (p i) (g i)) → Word H M (catOrd o p) (blocks T g ≫ f)

variable [SymmetricCategory C]
lemma re_blocks (e : J ≃ I) {D : I → Type w} [∀ i, Finite (D i)]
    (g : ∀ i, Op T A (D i)) (f : Op T A I) :
    re (Equiv.sigmaCongr e (fun j => Equiv.refl (D (e j)))) (blocks T g ≫ f) =
    blocks T (D := fun j => D (e j)) (fun j => g (e j)) ≫ re e f := by
  have a := (D04.endomorphism C T h Unit (fun _ => A)).reindex_subst
    (I := D) (I' := fun j => D (e j)) (y := fun _ => ()) (z := ())
    (x := fun _ _ => ()) e (fun _ => .refl _) f g
  unfold rename compose at a
  unfold Op pow at g
  simp only [h.refl, Function.comp_def, Category.id_comp] at a
  unfold re blocks
  rw [Category.assoc, Category.assoc]
  exact a

lemma sub_re (e : J ≃ I) (a : Sub H M o f) : Sub H M (pull e o) (re e f) := by
  intro D _ p g b
  apply unrename H h (Equiv.sigmaCongr e.symm (fun i => Equiv.refl (D (e.symm i))))
  rw [re_blocks h, re_re h, Equiv.symm_trans_self, re_id h]
  have q : pull e.symm (pull e o) = o := by
    apply Ordered.Operation.ext
    intro i j t
    change o.lt (e (e.symm i)) (e (e.symm j)) at t
    simpa using t
  have r : pull (Equiv.sigmaCongr e.symm (fun i => Equiv.refl (D (e.symm i))))
      (catOrd (pull e o) p) =
      catOrd (pull e.symm (pull e o)) (D := fun i => D (e.symm i)) (fun i => p (e.symm i)) := by
    symm
    apply Ordered.Operation.ext
    rintro _ _ (⟨_,_,t⟩ | ⟨_,_,t⟩)
    · exact .left _ _ t
    · exact .right _ _ t
  rw [r,q]
  exact a (D := fun i => D (e.symm i)) (fun i => b (e.symm i))

omit h in
omit [Finite I] [Finite J] in
lemma cat_append (o : O I) (p : O J) {D : I ⊕ J → Type w} (q : ∀ i, O (D i)) :
    catOrd (append o p) q = pull (Equiv.sumSigmaDistrib D)
      (append (catOrd o (D := fun i => D (.inl i)) (fun i => q (.inl i)))
        (catOrd p (D := fun i => D (.inr i)) (fun i => q (.inr i)))) := by
  apply Ordered.Operation.ext
  rintro _ _ (⟨_,_,t⟩ | ⟨_,_,t⟩)
  · cases t with
    | inl l => exact .inl (.left _ _ l)
    | inr l => exact .inr (.left _ _ l)
    | sep => exact .sep _ _
  · rename_i j _ _
    cases j
    · exact .inl (.right _ _ t)
    · exact .inr (.right _ _ t)

omit [SymmetricCategory C] in
lemma sub_add {p : O J} {g : Op T A J} (a : Sub H M o f) (b : Sub H M p g) :
    Sub H M (append o p) (join H M.mul f g) := by
  intro D _ q k c
  have l := a (D := fun i => D (.inl i)) (p := fun i => q (.inl i))
    (g := fun i => k (.inl i)) (fun i => c (.inl i))
  have r := b (D := fun i => D (.inr i)) (p := fun i => q (.inr i))
    (g := fun i => k (.inr i)) (fun i => c (.inr i))
  rw [cat_append]
  unfold join
  rw [← Category.assoc, H.distribute, Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc]
  exact Word.rename H h (Word.add H h l r) (Equiv.sumSigmaDistrib D)

def drop (I : Type w) : (Σ _ : U.{w}, I) ≃ I :=
  (Equiv.sigmaEquivProd U I).trans (Equiv.punitProd I)
omit h in
omit [Finite I] in
lemma cat_single (o : O I) :
    catOrd single (D := fun _ => I) (fun _ => o) = pull (drop I) o := by
  apply Ordered.Operation.ext
  rintro _ _ (⟨_,_,t⟩ | ⟨_,_,t⟩)
  · exact False.elim t
  · exact t

omit [SymmetricCategory C] in
lemma blocks_single (f : Op T A I) :
    blocks T (D := fun _ : U => I) (fun _ => f) ≫ wire T A = re (drop I) f := by
  unfold blocks wire
  erw [Category.assoc, h.unary f, ← Category.assoc, h.left]
  rfl

lemma sub_single (M : MonObj A) : Sub H M single (wire T A) := by
  intro D
  obtain ⟨I,rfl⟩ : ∃ I, D = fun _ => I := ⟨D .unit, rfl⟩
  intro fin p g b
  let : Finite I := fin .unit
  change Word H M (catOrd single (D := fun _ => I) (fun _ => p .unit))
    (blocks T (D := fun _ : U => I) (fun _ => g .unit) ≫ wire T A)
  rw [cat_single,blocks_single h]
  exact Word.rename H h (b .unit) _

/-- Induction on the outer order distributes a substitution over its
first block and the remaining blocks. No block has to be inhabited. -/
lemma substitution (a : Word H M o f) : Sub H M o f := by
  induction a with
  | nil e =>
    apply sub_re H h e
    intro D _ p g b
    rw [H.nullary]
    have eq : catOrd zero p = pull (Equiv.equivOfIsEmpty _ _) zero :=
      Ordered.Operation.ext _ _ (fun i => nomatch i.1)
    rw [eq]
    exact .nil _
  | cons e _ ih => exact sub_re H h e (sub_add H h (sub_single H h M) ih)

def product (M : MonObj A) (o : O I) : Op T A I := (total H M o).choose
omit h in
omit [SymmetricCategory C] in
lemma spec (M : MonObj A) (o : O I) : Word H M o (product H M o) := (total H M o).choose_spec

def action (H : Cuts T) (h : Coherent T) (M : MonObj A) : Act T A where
  map := fun {_} _ {_ _} o => product H M o
  map_reindex := by
    intro I J _ _ e x z o
    exact Word.unique H h (spec H M (pull e o)) (Word.rename H h (spec H M o) e) rfl
  map_unit := fun _ => Word.unique H h (spec H M single) (oneWord H h M) rfl
  map_subst := by
    intro J _ I _ y z x g f
    have a := substitution H h (spec H M g) (D := I) (p := f)
      (g := fun j => product H M (f j)) (fun j => spec H M (f j))
    have eq := Word.unique H h (spec H M (catOrd g f)) a rfl
    unfold blocks at eq
    rw [Category.assoc] at eq
    exact eq

omit h
variable (a : Act T A)
omit [SymmetricCategory C] in
lemma val_re (e : J ≃ I) (o : O I) :
    value T a (pull e o) = re e (value T a o) :=
  a.map_reindex e (x := fun _ => ()) (z := ()) o
omit [SymmetricCategory C] in
lemma val_single : value T a single = wire T A := a.map_unit ()
omit [SymmetricCategory C] in
lemma val_cat {D : I → Type w} [∀ i, Finite (D i)] (o : O I) (p : ∀ i, O (D i)) :
    value T a (catOrd o p) = blocks T (D := D) (fun i => value T a (p i)) ≫ value T a o := by
  unfold blocks
  rw [Category.assoc]
  exact a.map_subst (I := D) (y := fun _ => ()) (x := fun _ _ => ()) (z := ()) o p

def eta := (empty T A).inv ≫ value T a zero
def mul := (binary T H A).inv ≫ value T a (append single single)

omit [SymmetricCategory C] in
lemma val_zero : value T a zero = unitOp (eta a) := by
  unfold eta unitOp
  rw [Iso.hom_inv_id_assoc]
omit [SymmetricCategory C] in
lemma val_two : value T a (append single single) = join H (mul H a) (wire T A) (wire T A) := by
  change _ = (H.cut A U U).hom ≫ ((T.one A ⊗ᵢ T.one A).hom) ≫ _
  rw [← Category.assoc]
  exact (Iso.hom_inv_id_assoc (binary T H A) _).symm

include h in
/-- Substitute two arbitrary orders into the ordered binary operation,
then remove the two singleton indices. -/
lemma val_add (o : O I) (p : O J) :
    value T a (append o p) = join H (mul H a) (value T a o) (value T a p) := by
  let D : U.{w} ⊕ U.{w} → Type w := Sum.elim (fun _ => I) (fun _ => J)
  let : ∀ i, Finite (D i) := by rintro (_|_) <;> dsimp [D] <;> infer_instance
  let q : ∀ i, O (D i) := Sum.rec (fun _ => o) (fun _ => p)
  let e := Equiv.sumSigmaDistrib D
  let d := Equiv.sumCongr (drop I) (drop J)
  have v := val_cat a (append single single) (D := D) q
  rw [cat_append] at v
  change value T a (pull e
    (append (catOrd single (D := fun _ => I) (fun _ => o))
      (catOrd single (D := fun _ => J) (fun _ => p)))) = _ at v
  erw [cat_single,cat_single, ← pull_append, val_re, val_re, val_two H] at v
  unfold join at v
  erw [← Category.assoc, H.distribute, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom_assoc] at v
  apply (cancel_epi (perm T A d).hom).mp
  apply (cancel_epi (perm T A e).hom).mp
  change re e (re d (value T a (append o p))) =
    re e (re (Equiv.sumCongr (drop I) (drop J)) (join H _ _ _))
  erw [v, re_join, ← blocks_single h, ← blocks_single h]
  rfl

include h
@[instance_reducible]
def extract (H : Cuts T) (h : Coherent T) (a : Act T A) : MonObj A where
  one := eta a
  mul := mul H a
  one_mul := by
    have e := val_add H h a zero single
    rw [zero_append, val_re, val_single, val_zero] at e
    have t := (left_eq H _ _ _).mp e.symm
    unfold wire at t
    exact (cancel_epi _).mp t
  mul_one := by
    have e := val_add H h a single zero
    rw [append_zero, val_re, val_single, val_zero] at e
    have t := (right_eq H _ _ _).mp e.symm
    unfold wire at t
    exact (cancel_epi _).mp t
  mul_assoc := by
    have e := val_add H h a (append single single) single
    rw [append_assoc, val_re, val_add H h, val_two H, val_single] at e
    have t := (assoc_eq H _ _ _ _).mp e.symm
    unfold wire at t
    exact (cancel_epi _).mp t

lemma determined (b : Word H (extract H h a) o f) : value T a o = f := by
  induction b with
  | nil => rw [val_re,val_zero]; rfl
  | cons _ _ ih => rw [val_re,val_add H h,val_single,ih]; rfl

omit h in
omit [SymmetricCategory C] in
lemma ext {a b : Act T A} (eq : ∀ {I : Type w} [Finite I] (o : O I),
    value T a o = value T b o) : a = b := by
  cases a with | mk m _ _ _ =>
    cases b with | mk n _ _ _ =>
      have e : @m = @n := by
        funext I i x z o
        exact eq o
      cases e
      rfl

def equiv (H : Cuts T) (h : Coherent T) (A : C) : Act T A ≃ MonObj A where
  toFun := extract H h
  invFun := action H h
  left_inv a := by
    apply ext
    intro I _ o
    exact (determined H h a (spec H (extract H h a) o)).symm
  right_inv M := by
    have m : mul H (action H h M) = M.mul := by
      change (binary T H A).inv ≫ product H M (append single single) = _
      rw [Word.unique H h (spec H M _) (extend H h (oneWord H h M)) rfl]
      unfold join
      rw [← Category.assoc (H.cut A U U).hom]
      exact Iso.inv_hom_id_assoc (binary T H A) _
    exact MonObj.ext _ _ m

variable (b : Act T B) (k : A ⟶ B)
def respects (o : O I) := value T a o ≫ k = tensorMap T k I ≫ value T b o

omit h in
include H in
lemma respects_zero : respects a b k zero ↔ eta a ≫ k = eta b := by
  unfold respects
  rw [val_zero,val_zero]
  unfold unitOp
  rw [Category.assoc, ← Category.assoc (tensorMap T k E), H.emptyNat, cancel_epi]

lemma respects_single : respects a b k single := by
  unfold respects
  rw [val_single,val_single]
  exact (h.unary k).symm

lemma respects_re (e : J ≃ I) (r : respects a b k o) : respects a b k (pull e o) := by
  have nat : (perm T A e).hom ≫ tensorMap T k I =
      tensorMap T k J ≫ (perm T B e).hom :=
    h.natural e (X := fun _ => A) (Y := fun _ => B) (fun _ => k)
  unfold respects at *
  rw [val_re,val_re]
  unfold re
  rw [Category.assoc,r,← Category.assoc,nat,Category.assoc]

lemma respects_add {p : O J} (r : respects a b k o) (s : respects a b k p) :
    respects a b k (append o p) ↔
    (value T a o ⊗ₘ value T a p) ≫ mul H a ≫ k =
    (value T a o ⊗ₘ value T a p) ≫ (k ⊗ₘ k) ≫ mul H b := by
  unfold respects at *
  rw [val_add H h,val_add H h]
  unfold join
  rw [Category.assoc, Category.assoc, ← Category.assoc (tensorMap T k _), H.natural,
    Category.assoc, cancel_epi, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,r,s]

theorem morphism : Preserves T a b k ↔
    eta a ≫ k = eta b ∧ mul H a ≫ k = (k ⊗ₘ k) ≫ mul H b := by
  constructor
  · intro r
    refine ⟨(respects_zero H a b k).mp (r zero), ?_⟩
    have u := respects_single h a b k
    have t := (respects_add H h a b k u u).mp (r (append single single))
    rw [val_single] at t
    unfold wire at t
    exact (cancel_epi _).mp t
  · rintro ⟨e,m⟩ I _ o
    change respects a b k o
    obtain ⟨_,t⟩ := total H (extract H h a) o
    induction t with
    | nil d => exact respects_re h a b k d ((respects_zero H a b k).mpr e)
    | cons d _ ih =>
      apply respects_re h a b k d
      apply (respects_add H h a b k (respects_single h a b k) ih).mpr
      rw [m]

omit h in
theorem classification : Classification := by
  intro C _ _ _ T h H
  exact ⟨equiv H h, fun _ _ => ⟨rfl,rfl⟩, fun a b k => morphism H h a b k⟩

end JointFoundations.FND08.AssAlg

namespace JointFoundations.FND08.AssAlg.Model
open Specs.JointFoundations.FND08.FiniteTensor
open Specs.JointFoundations.FND08.FiniteTensor.Tree
universe w u v
variable {I J K : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] {X Y : I → C} {A B D F : C}

/-- A tensor expression evaluated at X, with the resulting object recorded
so that comparisons compose directly in C. -/
structure Mark (X : I → C) (A : C) where
  tree : Tree I
  eq : tree.obj X = A

def bare (X : I → C) (t : Tree I) : Mark X (t.obj X) := ⟨t,rfl⟩
def point (X : I → C) (i : I) : Mark X (X i) := bare X (.leaf i)
def emp (X : I → C) : Mark X (𝟙_ C) := bare X .nil
def prod (a : Mark X A) (b : Mark X B) : Mark X (A ⊗ B) :=
  ⟨.pair a.tree b.tree, congrArg₂ (· ⊗ ·) a.eq b.eq⟩

def fold {Z : J → C} (d : ∀ j, Mark X (Z j)) : (t : Tree J) → Mark X (t.obj Z)
  | .nil => emp X
  | .leaf i => d i
  | .pair l r => prod (fold d l) (fold d r)

lemma fold_tree {Z : J → C} (d : ∀ j, Mark X (Z j)) (t : Tree J) :
    (fold d t).tree = t.bind (fun i => (d i).tree) := by
  induction t <;> simp_all [fold, prod, emp, bare, Tree.bind]

/-- A structural map is witnessed by a path on the common input labels. -/
def Str (a : Mark X A) (b : Mark X B) (f : A ⟶ B) : Prop :=
  ∃ p : Path a.tree b.tree, eqToHom a.eq ≫ f = (p.iso X).hom ≫ eqToHom b.eq

lemma uniq {a : Mark X A} {b : Mark X B} {f g : A ⟶ B}
    (h : a.tree.Full) (p : Str a b f) (q : Str a b g) : f = g := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  apply (cancel_epi (eqToHom a.eq)).mp
  rw [hp,hq,FiniteTensor.coherent I C p q X h.1]

lemma Str.id (a : Mark X A) : Str a a (𝟙 A) :=
  ⟨.refl _,by simp [Path.iso]⟩

lemma Str.seq {a : Mark X A} {b : Mark X B} {c : Mark X D} {f : A ⟶ B} {g : B ⟶ D}
    (h : Str a b f) (k : Str b c g) : Str a c (f ≫ g) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨.seq p q, by rw [← Category.assoc,h,Category.assoc,k]; simp [Path.iso]⟩

lemma Str.tensor {a : Mark X A} {b : Mark X B} {c : Mark X D} {d : Mark X F}
    {f : A ⟶ B} {g : D ⟶ F} (h : Str a b f) (k : Str c d g) :
    Str (prod a c) (prod b d) (f ⊗ₘ g) := by
  rcases a with ⟨a,rfl⟩
  rcases b with ⟨b,rfl⟩
  rcases c with ⟨c,rfl⟩
  rcases d with ⟨d,rfl⟩
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  simp at h k
  exact ⟨.both p q,by simp [prod,obj,Path.iso,h,k]; erw [eqToHom_refl, Category.id_comp]⟩

lemma Str.map {Z W : J → C} {a : ∀ i, Mark X (Z i)} {b : ∀ i, Mark X (W i)}
    {f : ∀ i, Z i ⟶ W i} (h : ∀ i, Str (a i) (b i) (f i)) (t : Tree J) :
    Str (fold a t) (fold b t) (t.map f) := by
  induction t with
  | nil => exact .id _
  | leaf i => exact h i
  | pair _ _ l r => exact l.tensor r

lemma pathFold {Z : J → C} (d : ∀ i, Mark X (Z i)) {s t : Tree J} (p : Path s t) :
    Str (fold d s) (fold d t) (p.iso Z).hom := by
  induction p with
  | refl => exact .id _
  | seq _ _ l r => exact l.seq r
  | both _ _ l r => exact l.tensor r
  | rev p ih =>
    obtain ⟨q,h⟩ := ih
    refine ⟨q.rev, ?_⟩
    simp only [Path.iso,Iso.symm_hom]
    rw [Iso.comp_inv_eq,Category.assoc,h,Iso.inv_hom_id_assoc]
  | unit t =>
    suffices ∀ {A : C} (a : Mark X A), Str (prod (emp X) a) a (λ_ A).hom from this (fold d t)
    rintro _ ⟨a,rfl⟩
    exact ⟨.unit a,by simp [prod,obj,emp,bare,Path.iso]; erw [eqToHom_refl, Category.id_comp]⟩
  | assoc s t u =>
    suffices ∀ {A B D : C} (a : Mark X A) (b : Mark X B) (c : Mark X D),
      Str (prod (prod a b) c) (prod a (prod b c)) (α_ A B D).hom from
        this (fold d s) (fold d t) (fold d u)
    rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    exact ⟨.assoc a b c,by simp [prod,obj,Path.iso]; erw [eqToHom_refl, Category.id_comp]⟩
  | swap s t =>
    suffices ∀ {A B : C} (a : Mark X A) (b : Mark X B),
      Str (prod a b) (prod b a) (β_ A B).hom from this (fold d s) (fold d t)
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.swap a b,by simp [prod,obj,Path.iso]; erw [eqToHom_refl, Category.id_comp]⟩

variable {Z W : J → C}
/-- Substitute marked expressions at every leaf of a marked tree. -/
def liftMark (d : ∀ i, Mark X (Z i)) (a : Mark Z A) : Mark X A :=
  a.eq ▸ fold d a.tree

lemma lift_prod (d : ∀ i, Mark X (Z i)) (a : Mark Z A) (b : Mark Z B) :
    liftMark d (prod a b) = prod (liftMark d a) (liftMark d b) := by
  rcases a with ⟨a,rfl⟩
  rcases b with ⟨b,rfl⟩
  rfl

lemma lift_fold (d : ∀ i, Mark X (Z i)) {V : K → C} (a : ∀ k, Mark Z (V k)) (t : Tree K) :
    liftMark d (fold a t) = fold (fun k => liftMark d (a k)) t := by
  induction t with
  | nil | leaf => rfl
  | pair _ _ l r => erw [fold,lift_prod,l,r,fold]; rfl

lemma Str.lift (d : ∀ i, Mark X (Z i)) {a : Mark Z A} {b : Mark Z B}
    {f : A ⟶ B} (h : Str a b f) : Str (liftMark d a) (liftMark d b) f := by
  rcases a with ⟨a,rfl⟩
  rcases b with ⟨b,rfl⟩
  obtain ⟨p,h⟩ := h
  simp at h
  rw [h]
  exact pathFold d p

def cmp (a : Mark X A) (b : Mark X B) (ha : a.tree.Full) (hb : b.tree.Full) : A ≅ B :=
  (eqToIso a.eq).symm ≪≫ ((FiniteTensor.comparison I ha hb).some.iso X) ≪≫ eqToIso b.eq

lemma cmp_str (a : Mark X A) (b : Mark X B) (ha : a.tree.Full) (hb : b.tree.Full) :
    Str a b (cmp a b ha hb).hom :=
  ⟨(FiniteTensor.comparison I ha hb).some, by simp [cmp]⟩

/-- The same tree evaluated on the source and target of a family of maps. -/
inductive Sq (f : ∀ i, X i ⟶ Y i) : {A B : C} → Mark X A → Mark Y B → (A ⟶ B) → Prop
  | mk (t : Tree I) : Sq f (bare X t) (bare Y t) (t.map f)

variable {f : ∀ i, X i ⟶ Y i}
lemma Sq.tensor {a : Mark X A} {b : Mark Y B} {c : Mark X D} {d : Mark Y F}
    {g : A ⟶ B} {k : D ⟶ F} (h : Sq f a b g) (l : Sq f c d k) :
    Sq f (prod a c) (prod b d) (g ⊗ₘ k) := by
  cases h with
  | mk t => cases l with
    | mk s => exact .mk (.pair t s)

lemma Sq.map {a : ∀ i, Mark X (Z i)} {b : ∀ i, Mark Y (W i)}
    {g : ∀ i, Z i ⟶ W i} (h : ∀ i, Sq f (a i) (b i) (g i)) (t : Tree J) :
    Sq f (fold a t) (fold b t) (t.map g) := by
  induction t with
  | nil => exact .mk .nil
  | leaf i => exact h i
  | pair _ _ l r => exact l.tensor r

lemma square {a : Mark X A} {b : Mark Y B} {c : Mark X D} {d : Mark Y F}
    {g : A ⟶ B} {k : D ⟶ F} {p : A ⟶ D} {q : B ⟶ F}
    (h : Sq f a b g) (l : Sq f c d k) (n : a.tree.Full)
    (u : Str a c p) (v : Str b d q) : g ≫ q = p ≫ k := by
  cases h with
  | mk t => cases l with
    | mk s =>
      obtain ⟨r,u⟩ := u
      obtain ⟨w,v⟩ := v
      simp [bare] at u v
      erw [eqToHom_refl, Category.id_comp] at u v
      erw [u,v,FiniteTensor.coherent I C w r Y n.1]
      exact FiniteTensor.natural I C r X Y f

def shape (I : Type w) [Finite I] := (FiniteTensor.presentation I).choose
lemma full (I : Type w) [Finite I] : (shape I).Full := (FiniteTensor.presentation I).choose_spec
variable [Finite I] [Finite J] [Finite K]
abbrev pack {Z : J → C} (a : ∀ j, Mark X (Z j)) := fold a (shape J)
lemma allFull (X : I → C) : (pack (point X)).tree.Full := by
  rw [pack,fold_tree]
  exact FiniteTensor.relabel I I (.refl _) (full I)

lemma splitFull {D : J → Type w} [∀ j, Finite (D j)] (X : Sigma D → C) :
    (pack (Z := fun j => (shape (D j)).obj (fun i => X ⟨j,i⟩))
      (fun j => pack (Z := fun i => X ⟨j,i⟩) (fun i => point X ⟨j,i⟩))).tree.Full := by
  simp only [pack,fold_tree]
  exact FiniteTensor.partition J (B := D) (fun j => shape (D j)) (full J) (fun j => full _)

lemma perFull (e : J ≃ I) (X : I → C) :
    (pack (Z := X ∘ e) (fun j => point X (e j))).tree.Full := by
  rw [pack,fold_tree]
  exact FiniteTensor.relabel J I e (full J)

lemma nilFull [IsEmpty I] (X : I → C) : (emp X).tree.Full :=
  ⟨List.nodup_nil,fun i => isEmptyElim i⟩

lemma oneFull (X : U.{w} → C) : (point X .unit).tree.Full :=
  ⟨by simp [point,bare,inputs],fun i => by cases i; exact List.mem_singleton_self _⟩

def tensors (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    Tensors.{w,u,v} C where
  obj := fun {I} _ X => (shape I).obj X
  map := fun {I} _ {_ _} f => (shape I).map f
  empty := fun X => cmp _ _ (allFull X) (nilFull X)
  one := fun A => cmp _ _ (allFull (fun _ : U => A)) (oneFull (fun _ => A))
  perm := fun e X => cmp _ _ (perFull e X) (allFull X)
  split := fun {J} _ {D} _ X =>
    cmp _ _ (allFull (fun p : Sigma D => X p.1 p.2)) (splitFull (fun p => X p.1 p.2))

lemma per (d : ∀ j, Mark X (Z j)) (e : K ≃ J) :
    Str (pack (Z := Z ∘ e) (fun k => d (e k))) (pack d) (((tensors C).perm e Z).hom) := by
  have h := (cmp_str _ _ (perFull e Z) (allFull Z)).lift d
  simp only [pack,lift_fold] at h
  exact h

lemma split {D : J → Type w} [∀ j, Finite (D j)] {V : ∀ j, D j → C}
    (d : ∀ j i, Mark X (V j i)) :
    Str (pack (Z := fun p : Sigma D => V p.1 p.2) (fun p => d p.1 p.2))
      (pack (Z := fun j => (tensors C).obj (V j)) (fun j => pack (d j)))
      ((tensors C).split V).hom := by
  have h := (cmp_str _ _ (allFull (fun p : Sigma D => V p.1 p.2))
    (splitFull (fun p : Sigma D => V p.1 p.2))).lift (fun p : Sigma D => d p.1 p.2)
  simp only [pack,lift_fold] at h
  exact h

lemma unary (a : Mark X A) :
    Str (pack (Z := fun _ : U.{w} => A) (fun _ => a)) a ((tensors C).one A).hom := by
  have h := (cmp_str _ _ (allFull (fun _ : U.{w} => A)) (oneFull (fun _ => A))).lift
    (fun _ => a)
  simp only [pack,lift_fold] at h
  exact h

lemma pts (f : ∀ i, X i ⟶ Y i) (i : I) : Sq f (point X i) (point Y i) (f i) :=
  .mk (.leaf i)

def flat {D : J → Type w} [∀ j, Finite (D j)] (V : ∀ j, D j → C) :=
  split (V := V) (fun j i => point (fun p : Sigma D => V p.1 p.2) ⟨j,i⟩)

set_option maxHeartbeats 1500000 in
theorem coh : Coherent (tensors.{w} C) where
  comp := by
    intro I _ X Y Z f g
    exact (FiniteTensor.functorial I C (shape I) X Y Z f g).2.symm
  refl := by
    intro I _ X
    exact uniq (allFull X) (per (point X) (.refl _)) (.id _)
  trans := by
    intro I L M _ _ _ e d X
    exact uniq (perFull (d.trans e) X)
      ((per (Z := X ∘ e) (fun l => point X (e l)) d).seq (per (point X) e))
      (per (point X) (d.trans e))
  natural := by
    intro I L _ _ e X Y f
    exact (square (Sq.map (Z := X ∘ e) (W := Y ∘ e)
      (a := fun l => point X (e l)) (b := fun l => point Y (e l))
      (g := fun l => f (e l)) (fun l => pts f (e l)) (shape L))
      (Sq.map (pts f) (shape I)) (perFull e X) (per (point X) e) (per (point Y) e)).symm
  unary := by
    intro A B f
    let g : ∀ _ : U.{w}, A ⟶ B := fun _ => f
    exact square (Sq.map (pts (X := fun _ => A) (Y := fun _ => B) g) (shape U))
      (pts (X := fun _ => A) (Y := fun _ => B) g .unit) (allFull _)
      (cmp_str _ _ (allFull _) (oneFull _)) (cmp_str _ _ (allFull _) (oneFull _))
  left := by
    intro I _ X
    let e := (Equiv.sigmaEquivProd U.{w} I).trans (Equiv.punitProd I)
    exact uniq (perFull e X)
      ((split (D := fun _ : U.{w} => I) (V := fun _ => X) (fun _ => point X)).seq
        (unary (pack (point X)))) (per (point X) e)
  right := by
    intro J _ Y
    exact uniq (perFull (Equiv.sigmaPUnit J) Y)
      ((split (D := fun _ : J => U.{w}) (V := fun j _ => Y j) (fun j _ => point Y j)).seq
        (Str.map (Z := fun j => (tensors C).obj (fun _ : U.{w} => Y j)) (W := Y)
          (a := fun j => pack (Z := fun _ : U.{w} => Y j) (fun _ => point Y j))
          (b := point Y) (f := fun j => ((tensors C).one (Y j)).hom)
          (fun j => unary (point Y j)) (shape J))) (per (point Y) _)
  blocks := by
    intro J _ D _ V W f
    let X := fun p : Sigma D => V p.1 p.2
    let Y := fun p : Sigma D => W p.1 p.2
    let g : ∀ p, X p ⟶ Y p := fun p => f p.1 p.2
    exact square (Sq.map (pts g) (shape _))
      (Sq.map (Z := fun j => (tensors C).obj (V j)) (W := fun j => (tensors C).obj (W j))
        (a := fun j => pack (Z := V j) (fun i => point X ⟨j,i⟩))
        (b := fun j => pack (Z := W j) (fun i => point Y ⟨j,i⟩))
        (g := fun j => (tensors C).map (f j))
        (fun j => Sq.map (Z := V j) (W := W j) (g := f j)
          (a := fun i => point X ⟨j,i⟩) (b := fun i => point Y ⟨j,i⟩)
          (fun i => pts g ⟨j,i⟩) (shape _)) (shape J))
      (allFull X) (flat V) (flat W)
  equivariant := by
    intro J L _ _ I B _ _ e d V
    let X := fun p : Sigma I => V p.1 p.2
    let a := fun j => pack (Z := V j) (fun i => point X ⟨j,i⟩)
    let W := fun l => V (e l) ∘ d l
    let b := fun l => pack (Z := W l) (fun i => point X ⟨e l,d l i⟩)
    exact uniq (perFull (Equiv.sigmaCongr e d) X)
      ((per (point X) _).seq (flat V))
      ((split (V := W) (fun l i => point X ⟨e l,d l i⟩)).seq
        ((Str.map (Z := fun l => (tensors C).obj (W l))
          (W := fun l => (tensors C).obj (V (e l))) (a := b) (b := fun l => a (e l))
          (f := fun l => ((tensors C).perm (d l) (V (e l))).hom)
          (fun l => per (Z := V (e l)) (fun i => point X ⟨e l,i⟩) (d l)) (shape L)).seq
          (per (Z := fun j => (tensors C).obj (V j)) a e)))
  nested := by
    intro J _ I _ K _ V
    let X := fun p : Σ j, Sigma (K j) => V p.1 p.2.1 p.2.2
    let a := fun j i => pack (Z := V j i) (fun k => point X ⟨j,i,k⟩)
    let W := fun j (p : Sigma (K j)) => V j p.1 p.2
    let b := fun j => pack (Z := W j) (fun p => point X ⟨j,p⟩)
    let R := fun j i => (tensors C).obj (V j i)
    exact uniq (perFull (Equiv.sigmaAssoc K) X)
      ((split (D := fun p : Sigma I => K p.1 p.2) (V := fun p => V p.1 p.2)
        (fun p k => point X ⟨p.1,p.2,k⟩)).seq (split (V := R) a))
      ((per (point X) _).seq ((flat W).seq
        (Str.map (Z := fun j => (tensors C).obj (W j))
          (W := fun j => (tensors C).obj (R j)) (a := b)
          (b := fun j => pack (Z := R j) (a j))
          (f := fun j => ((tensors C).split (V j)).hom)
          (fun j => split (V := V j) (fun i k => point X ⟨j,i,k⟩)) (shape J))))

lemma renameList (g : I → J) (t : Tree I) :
    (t.bind (leaf ∘ g)).inputs = t.inputs.map g := by
  induction t <;> simp_all [Tree.bind,inputs]

abbrev side {L : Type w} (Z : L → C) (d : ∀ i, Mark X (Z i)) (e : J → L) :=
  pack (Z := Z ∘ e) (fun j => d (e j))

lemma sumFull (Z : I ⊕ J → C) :
    (prod (side Z (point Z) Sum.inl) (side Z (point Z) Sum.inr)).tree.Full := by
  change ((pair _ _ : Tree (I ⊕ J))).Full
  simp only [Full,inputs,side,pack,fold_tree]
  simp only [point,bare]
  rw [show (fun i : I => leaf (Sum.inl i : I ⊕ J)) = leaf ∘ Sum.inl from rfl,
      show (fun j : J => leaf (Sum.inr j : I ⊕ J)) = leaf ∘ Sum.inr from rfl,
      renameList,renameList,List.nodup_append]
  refine ⟨⟨(full I).1.map Sum.inl_injective, (full J).1.map Sum.inr_injective, ?_⟩, ?_⟩
  · intro x h y k
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,he⟩ := List.mem_map.mp k
    subst y
    exact Sum.inl_ne_inr
  · rintro (i|j)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,(full I).2 i,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j,(full J).2 j,rfl⟩)

def cutIso (Z : I ⊕ J → C) :=
  cmp _ _ (allFull Z) (sumFull Z)

lemma cutStr {V : J ⊕ K → C} (d : ∀ i, Mark X (V i)) :
    Str (pack d) (prod (side (X := X) V d Sum.inl) (side (X := X) V d Sum.inr)) (cutIso V).hom := by
  have h := (cmp_str _ _ (allFull V) (sumFull V)).lift d
  simp only [side,pack,lift_prod,lift_fold] at h
  exact h

lemma cutNat {V W : I ⊕ J → C} (g : ∀ i, V i ⟶ W i) :
    (tensors C).map g ≫ (cutIso W).hom =
    (cutIso V).hom ≫ ((tensors C).map (X := V ∘ Sum.inl) (Y := W ∘ Sum.inl) (fun i => g (.inl i)) ⊗ₘ
      (tensors C).map (X := V ∘ Sum.inr) (Y := W ∘ Sum.inr) (fun j => g (.inr j))) := by
  have s {L : Type w} [Finite L] (e : L → I ⊕ J) :=
    Sq.map (Z := V ∘ e) (W := W ∘ e) (a := fun i => point V (e i))
      (b := fun i => point W (e i)) (g := fun i => g (e i)) (fun i => pts g (e i)) (shape L)
  exact square (Sq.map (pts g) (shape _)) ((s Sum.inl).tensor (s Sum.inr))
    (allFull V) (cutStr (point V)) (cutStr (point W))

lemma emptyStr [IsEmpty J] (d : ∀ j, Mark X (Z j)) :
    Str (pack d) (emp X) ((tensors C).empty Z).hom := by
  have h := (cmp_str _ _ (allFull Z) (nilFull Z)).lift d
  simp only [pack,lift_fold] at h
  exact h

lemma leftStr (a : Mark X A) : Str (prod (emp X) a) a (λ_ A).hom := by
  rcases a with ⟨a,rfl⟩
  exact ⟨.unit a,by simp [prod,obj,emp,bare,Path.iso]; erw [eqToHom_refl, Category.id_comp]⟩

lemma rightStr (a : Mark X A) : Str (prod a (emp X)) a (ρ_ A).hom := by
  rcases a with ⟨a,rfl⟩
  refine ⟨(Path.swap a nil).seq (.unit a),?_⟩
  erw [FiniteTensor.rightUnit I C a X, eqToHom_refl, Category.id_comp,eqToHom_refl,Category.comp_id]

lemma assocStr (a : Mark X A) (b : Mark X B) (c : Mark X D) :
    Str (prod (prod a b) c) (prod a (prod b c)) (α_ A B D).hom := by
  rcases a with ⟨a,rfl⟩
  rcases b with ⟨b,rfl⟩
  rcases c with ⟨c,rfl⟩
  exact ⟨.assoc a b c,by simp [prod,obj,Path.iso]; erw [eqToHom_refl, Category.id_comp]⟩

abbrev const (A : C) (I : Type w) := fun _ : I => A
abbrev label (A : C) {L : Type w} (e : J → L) := fun j => point (const A L) (e j)
abbrev group (A : C) {L : Type w} (e : J → L) := pack (Z := const A J) (label A e)

set_option maxHeartbeats 1500000 in
def cuts : Cuts (tensors.{w} C) where
  cut := fun A I J _ _ => cutIso (const A (I ⊕ J))
  natural := by
    intro A B f I J _ _
    exact cutNat (V := const A (I ⊕ J)) (W := const B _) (fun _ => f)
  emptyNat := by
    intro A B f
    let X := const A E.{w}
    let Y := const B E.{w}
    let g : ∀ i, X i ⟶ Y i := fun _ => f
    have h := square (Sq.map (pts g) (shape _)) (Sq.mk (f := g) nil)
      (allFull X) (emptyStr (point X)) (emptyStr (point Y))
    erw [Tree.map,Category.comp_id] at h
    exact h
  permute := by
    intro A I J L M _ _ _ _ e d
    let X := const A (L ⊕ M)
    let r := Equiv.sumCongr e d
    exact uniq (perFull r X)
      ((per (point X) r).seq (cutStr (point X)))
      ((cutStr (V := const A (I ⊕ J)) (label A r)).seq
        ((per (Z := const A L) (label A (Sum.inl : L → L ⊕ M)) e).tensor
         (per (Z := const A M) (label A (Sum.inr : M → L ⊕ M)) d)))
  left := by
    intro A I _
    let X := const A I
    let r := Equiv.emptySum E.{w} I
    exact uniq (perFull r X)
      ((cutStr (V := const A _) (label A r)).seq
        (((emptyStr (Z := const A E) (label A (fun i => r (.inl i)))).tensor
          (.id (pack (point X)))).seq (leftStr _))) (per (point X) r)
  right := by
    intro A I _
    let X := const A I
    let r := Equiv.sumEmpty I E.{w}
    exact uniq (perFull r X)
      ((cutStr (V := const A _) (label A r)).seq
        (((Str.id (pack (point X))).tensor
          (emptyStr (Z := const A E) (label A (fun i => r (.inr i))))).seq (rightStr _)))
      (per (point X) r)
  assoc := by
    intro A I J K _ _ _
    let X := const A (I ⊕ J ⊕ K)
    let r := Equiv.sumAssoc I J K
    let a := group A (Sum.inl : I → I ⊕ J ⊕ K)
    let c := group A (fun k : K => (Sum.inr (Sum.inr k) : I ⊕ J ⊕ K))
    exact uniq (perFull r X)
      ((cutStr (V := const A _) (label A r)).seq
        (((cutStr (V := const A (I ⊕ J)) (label A (fun i => r (.inl i)))).tensor
          (.id c)).seq (assocStr _ _ _)))
      ((per (point X) r).seq ((cutStr (point X)).seq
        ((Str.id a).tensor (cutStr (V := const A (J ⊕ K))
          (label A (Sum.inr : J ⊕ K → I ⊕ J ⊕ K))))))
  distribute := by
    intro A I J _ _ D _ f
    let L := fun i : I => D (.inl i)
    let R := fun j : J => D (.inr j)
    let r := Equiv.sumSigmaDistrib D
    let X := const A (Sigma L ⊕ Sigma R)
    let V := fun i => (tensors C).obj (const A (D i))
    let a := fun i => group A (fun k : D i => r ⟨i,k⟩)
    -- Compare the two structural paths before applying the arbitrary block maps.
    have h := uniq (perFull r X)
      ((split (D := D) (V := fun i => const A (D i)) (fun i k => point X (r ⟨i,k⟩))).seq
        (cutStr (V := V) a))
      ((per (point X) r).seq ((cutStr (point X)).seq
        ((split (D := L) (V := fun i => const A (L i))
          (fun i k => point X (.inl ⟨i,k⟩))).tensor
         (split (D := R) (V := fun j => const A (R j))
          (fun j k => point X (.inr ⟨j,k⟩))))))
    unfold Specs.JointFoundations.FND08.AssAlg.blocks
    rw [Category.assoc]
    erw [cutNat (V := V) (W := const A _) f, ← Category.assoc, h]
    erw [Category.assoc, Category.assoc (cutIso X).hom, tensorHom_comp_tensorHom]
    rfl
  nullary := by
    intro A D _ f
    let X := const A E.{w}
    let r := Equiv.equivOfIsEmpty (Sigma D) E.{w}
    let V := fun i => (tensors C).obj (const A (D i))
    exact uniq (perFull r X)
      ((split (D := D) (V := fun i => const A (D i)) (fun i k => point X (r ⟨i,k⟩))).seq
        (Str.map (Z := V) (W := X) (f := f)
          (a := fun i => group A (fun k : D i => r ⟨i,k⟩)) (b := point X)
          (fun i => isEmptyElim i) (shape E))) (per (point X) r)

end JointFoundations.FND08.AssAlg.Model

namespace JointFoundations.FND08.AssAlg
theorem specialization : Specialization := by
  intro C _ _ _
  exact ⟨Model.tensors C, Model.coh, Model.cuts, classification C _ Model.coh Model.cuts⟩
end JointFoundations.FND08.AssAlg
