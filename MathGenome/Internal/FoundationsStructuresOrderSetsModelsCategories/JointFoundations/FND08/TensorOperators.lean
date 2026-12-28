import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.TensorOperators
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FiniteTensor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_01

open CategoryTheory MonoidalCategory BraidedCategory
open Specs.JointFoundations.FND08
open Specs.JointFoundations.FND08.FiniteTensor Tree
open Specs.JointFoundations.FND08.TensorOperators
noncomputable section
namespace JointFoundations.FND08.TensorOperators
open JointFoundations.FND08.FiniteTensor
universe w u v
variable {I J K : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

def choices : Choices.{w} where
  tree I _ := (presentation I).choose
  full I _ := (presentation I).choose_spec
  empty I _ _ := Classical.choice (comparison I (presentation I).choose_spec
    ⟨by simp [inputs], fun i => isEmptyElim i⟩)
  one := Classical.choice (comparison _ (presentation _).choose_spec
    ⟨by simp [inputs], by intro i; cases i; simp [inputs]⟩)
  perm e := Classical.choice (comparison _ (relabel _ _ e (presentation _).choose_spec)
    (presentation _).choose_spec)
  split I := Classical.choice (comparison _ (presentation _).choose_spec
    (partition _ (fun j => (presentation (I j)).choose)
      (presentation _).choose_spec (fun _ => (presentation _).choose_spec)))

structure Rep (X : K → C) (A : C) where
  t : Tree K
  e : t.obj X ≅ A

variable {X : K → C} {A B D E : C}
def Good (a : Rep X A) (b : Rep X B) (f : A ⟶ B) :=
  ∃ p : Path a.t b.t, a.e.hom ≫ f = (p.iso X).hom ≫ b.e.hom

variable {a : Rep X A} {b : Rep X B} {d : Rep X D} {r : Rep X E}
lemma gid (a : Rep X A) : Good a a (𝟙 _) :=
  ⟨.refl _, by simp [Path.iso]⟩

lemma Good.comp {f : A ⟶ B} {g : B ⟶ D} (h : Good a b f) (k : Good b d g) :
    Good a d (f ≫ g) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p.seq q, by rw [← Category.assoc, h, Category.assoc, k, ← Category.assoc]; rfl⟩

lemma Good.inv {f : A ≅ B} (h : Good a b f.hom) : Good b a f.inv := by
  obtain ⟨p,h⟩ := h
  refine ⟨p.rev, ?_⟩
  change _ = (p.iso X).inv ≫ _
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

lemma Good.unique {f g : A ⟶ B} (h : Good a b f) (k : Good a b g)
    (hn : a.t.inputs.Nodup) : f = g := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  rw [← cancel_epi a.e.hom, h, k, coherent _ C p q X hn]

def join (a : Rep X A) (b : Rep X B) : Rep X (A ⊗ B) :=
  ⟨pair a.t b.t, a.e ⊗ᵢ b.e⟩

lemma Good.tensor {f : A ⟶ B} {g : D ⟶ E} (h : Good a b f) (k : Good d r g) :
    Good (join a d) (join b r) (f ⊗ₘ g) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p.both q, by simp only [join, Path.iso, obj, tensorIso_hom, tensorHom_comp_tensorHom, h, k]⟩

variable {Y Z : I → C}
def fold (R : ∀ i, Rep X (Y i)) : (t : Tree I) → Rep X (t.obj Y)
  | nil => ⟨nil, Iso.refl _⟩
  | leaf i => R i
  | pair l m => join (fold R l) (fold R m)

lemma gmap {R : ∀ i, Rep X (Y i)} {S : ∀ i, Rep X (Z i)}
    {f : ∀ i, Y i ⟶ Z i} (h : ∀ i, Good (R i) (S i) (f i)) (t : Tree I) :
    Good (fold R t) (fold S t) (t.map f) := by
  induction t with
  | nil => exact gid _
  | leaf i => exact h i
  | pair _ _ l m => exact l.tensor m

lemma gpath (R : ∀ i, Rep X (Y i)) {s t : Tree I} (p : Path s t) :
    Good (fold R s) (fold R t) (p.iso Y).hom := by
  induction p with
  | refl => exact gid _
  | rev _ h => exact h.inv
  | seq _ _ h k => exact h.comp k
  | both _ _ h k => exact h.tensor k
  | unit t => exact ⟨.unit (fold R t).t, by simp [fold, join, Path.iso, obj]⟩
  | assoc l m n => exact ⟨.assoc (fold R l).t (fold R m).t (fold R n).t,
      associator_naturality (fold R l).e.hom (fold R m).e.hom (fold R n).e.hom⟩
  | swap l m => exact ⟨.swap (fold R l).t (fold R m).t,
      braiding_naturality (fold R l).e.hom (fold R m).e.hom⟩

lemma gblocks (R : ∀ i, Rep X (Y i)) (b : J → Tree I) (s : Tree J) :
    Good (fold R (s.bind b))
      (fold (Y := fun j => (b j).obj Y) (fun j => fold R (b j)) s) (s.blocks b Y).hom := by
  induction s with
  | nil | leaf => exact gid _
  | pair _ _ l m => exact l.tensor m

omit [SymmetricCategory C] in
lemma iso_map {f : ∀ i, Y i ≅ Z i} (t : Tree I) :
    (treeIso f t).hom = t.map (X := Y) (Y := Z) (fun i => (f i).hom) := by
  induction t <;> simp_all [treeIso, Tree.map, obj]

variable (c : Choices.{w})
abbrev pack [Finite I] (R : ∀ i, Rep X (Y i)) : Rep X ((tensors c C).obj Y) :=
  fold R (c.tree I)

lemma gperm [Finite I] [Finite J] (R : ∀ i, Rep X (Y i)) (e : J ≃ I) :
    Good (pack c (Y := Y ∘ e) (fun j => R (e j))) (pack c R)
      ((tensors c C).perm e Y).hom :=
  (gblocks R (leaf ∘ e) (c.tree J)).inv.comp (gpath R (c.perm e))

lemma gone (a : Rep X A) :
    Good (pack c (Y := fun _ : PUnit.{w+1} => A) (fun _ => a)) a
      ((tensors c C).one A).hom :=
  gpath (Y := fun _ => A) (fun _ => a) c.one

lemma gsplit [Finite J] {L : J → Type w} [∀ j, Finite (L j)]
    {U : ∀ j, L j → C} (R : ∀ j i, Rep X (U j i)) :
    Good (pack c (Y := fun p : Sigma L => U p.1 p.2) (fun p => R p.1 p.2))
      (pack c (Y := fun j => (tensors c C).obj (U j)) (fun j => pack c (R j)))
      ((tensors c C).split U).hom := by
  let V := fun p : Sigma L => U p.1 p.2
  let S : ∀ p, Rep X (V p) := fun p => R p.1 p.2
  let b := fun j => (c.tree (L j)).bind (leaf ∘ Sigma.mk j)
  simp only [tensors, Iso.trans_hom]
  refine (gpath S (c.split L)).comp ((gblocks S b (c.tree J)).comp ?_)
  erw [iso_map]
  exact gmap (Y := fun j => (b j).obj V) (Z := fun j => (c.tree (L j)).obj (U j))
    (R := fun j => fold S (b j)) (S := fun j => pack c (R j))
    (f := fun j => ((c.tree (L j)).blocks (leaf ∘ Sigma.mk j) V).hom)
    (fun j => gblocks S (leaf ∘ Sigma.mk j) (c.tree (L j))) (c.tree J)

def atom (X : K → C) (i : K) : Rep X (X i) := ⟨leaf i, Iso.refl _⟩

lemma distinct [Finite I] (X : K → C) (e : I ≃ K) :
    (pack c (Y := X ∘ e) (fun i => atom X (e i))).t.inputs.Nodup := by
  have h (t : Tree I) : (fold (Y := X ∘ e) (fun i => atom X (e i)) t).t =
      t.bind (leaf ∘ e) := by induction t <;> simp_all [fold, join, atom, Tree.bind, obj]
  unfold pack
  rw [h]
  exact (relabel _ _ e (c.full I)).1

omit [SymmetricCategory C] in
lemma map_square {U V : I → C} (t : Tree I)
    (f : ∀ i, Y i ⟶ Z i) (g : ∀ i, U i ⟶ V i)
    (p : ∀ i, Y i ⟶ U i) (q : ∀ i, Z i ⟶ V i)
    (h : ∀ i, f i ≫ q i = p i ≫ g i) :
    t.map f ≫ t.map q = t.map p ≫ t.map g := by
  rw [← (functorial I C t Y Z V f q).2, ← (functorial I C t Y U V p g).2]
  exact congrArg (Tree.map (X := Y) (Y := V) · t) (funext h)

lemma split_nat [Finite J] {L : J → Type w} [∀ j, Finite (L j)]
    {U V : ∀ j, L j → C} (f : ∀ j i, U j i ⟶ V j i) :
    (tensors c C).map (X := fun p : Sigma L => U p.1 p.2) (Y := fun p => V p.1 p.2)
      (fun p => f p.1 p.2) ≫ ((tensors c C).split V).hom =
    ((tensors c C).split U).hom ≫
      (tensors c C).map (X := fun j => (tensors c C).obj (U j))
        (Y := fun j => (tensors c C).obj (V j)) (fun j => (tensors c C).map (f j)) := by
  let A := fun p : Sigma L => U p.1 p.2
  let B := fun p : Sigma L => V p.1 p.2
  let b := fun j => (c.tree (L j)).bind (leaf ∘ Sigma.mk j)
  let F : ∀ p, A p ⟶ B p := fun p => f p.1 p.2
  simp only [tensors, Iso.trans_hom]
  erw [iso_map, iso_map, ← Category.assoc, natural _ C (c.split L) A B F,
    Category.assoc, ← Category.assoc _ ((c.tree J).blocks b B).hom,
    blockMaps _ _ C (c.tree J) b A B F]
  simp only [Category.assoc]
  congr 1
  congr 1
  exact map_square (Y := fun j => (b j).obj A) (Z := fun j => (b j).obj B)
    (U := fun j => (c.tree (L j)).obj (U j)) (V := fun j => (c.tree (L j)).obj (V j))
    (c.tree J) _ _ _ _ (fun j => blockMaps _ _ C (c.tree (L j)) (leaf ∘ Sigma.mk j) A B F)

lemma tensor_coherent : D04.Coherent (tensors c C) := by
  constructor
  · intro I _ X Y Z f g
    exact (functorial I C (c.tree I) X Y Z f g).2.symm
  · intro I _ X
    exact (gperm c (atom X) (.refl I)).unique (gid _) (distinct c X (.refl I))
  · intro I L M _ _ _ e d X
    exact ((gperm c (Y := X ∘ e) (fun i => atom X (e i)) d).comp
      (gperm c (atom X) e)).unique (gperm c (atom X) (d.trans e)) (distinct c X (d.trans e))
  · intro I L _ _ e X Y f
    unfold tensors
    erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
      ← natural _ C (c.perm e) X Y f, Iso.inv_comp_eq, ← Category.assoc,
      ← blockMaps _ _ C (c.tree L) (leaf ∘ e) X Y f, Category.assoc, Iso.hom_inv_id_assoc]
  · intro X Y f
    exact natural _ C c.one (fun _ => X) (fun _ => Y) (fun _ => f)
  · intro I _ X
    let e := (Equiv.sigmaEquivProd PUnit.{w+1} I).trans (Equiv.punitProd I)
    exact ((gsplit c (L := fun _ : PUnit.{w+1} => I) (U := fun _ => X)
      (fun _ => atom X)).comp (gone c (pack c (atom X)))).unique
        (gperm c (atom X) e) (distinct c X e)
  · intro J _ Y
    let e := Equiv.sigmaPUnit J
    refine ((gsplit c (L := fun _ : J => PUnit.{w+1}) (U := fun j _ => Y j)
      (fun j _ => atom Y j)).comp ?_).unique (gperm c (atom Y) e) (distinct c Y e)
    exact gmap (Y := fun j => (tensors c C).obj (fun _ : PUnit.{w+1} => Y j)) (Z := Y)
      (f := fun j => ((tensors c C).one (Y j)).hom)
      (R := fun j => pack c (Y := fun _ : PUnit.{w+1} => Y j) (fun _ => atom Y j))
      (S := atom Y) (fun j => gone c (atom Y j)) (c.tree J)
  · intro J L _ _ I B _ _ e d X
    let A := fun p : Sigma I => X p.1 p.2
    let R : ∀ j i, Rep A (X j i) := fun j i => atom A ⟨j,i⟩
    let U := fun l => X (e l) ∘ d l
    let S : ∀ l i, Rep A (U l i) := fun l i => R (e l) (d l i)
    let V := fun j => (tensors c C).obj (X j)
    refine ((gperm c (atom A) (Equiv.sigmaCongr e d)).comp (gsplit c R)).unique
      ((gsplit c S).comp (Good.comp ?_ (gperm c (Y := V) (fun j => pack c (R j)) e)))
      (distinct c A (Equiv.sigmaCongr e d))
    exact gmap (Y := fun l => (tensors c C).obj (U l)) (Z := V ∘ e)
      (R := fun l => pack c (S l)) (S := fun l => pack c (R (e l)))
      (f := fun l => ((tensors c C).perm (d l) (X (e l))).hom)
      (fun l => gperm c (R (e l)) (d l)) (c.tree L)
  · intro J _ I _ X Y f
    exact split_nat c f
  · intro J _ I _ K _ A
    let X := fun p : Σ j, Sigma (K j) => A p.1 p.2.1 p.2.2
    let R : ∀ j i k, Rep X (A j i k) := fun j i k => atom X ⟨j,i,k⟩
    let U := fun j i => (tensors c C).obj (A j i)
    let V := fun j (p : Sigma (K j)) => A j p.1 p.2
    let S : ∀ j p, Rep X (V j p) := fun j p => R j p.1 p.2
    let T : ∀ j i, Rep X (U j i) := fun j i => pack c (R j i)
    refine ((gsplit c (L := fun p : Sigma I => K p.1 p.2)
      (U := fun p => A p.1 p.2) (fun p => R p.1 p.2)).comp (gsplit c T)).unique
      ((gperm c (atom X) (Equiv.sigmaAssoc K)).comp ((gsplit c S).comp ?_))
      (distinct c X (Equiv.sigmaAssoc K))
    exact gmap (Y := fun j => (tensors c C).obj (V j)) (Z := fun j => (tensors c C).obj (U j))
      (R := fun j => pack c (S j)) (S := fun j => pack c (T j))
      (f := fun j => ((tensors c C).split (A j)).hom)
      (fun j => gsplit c (R j)) (c.tree J)

open Operators

omit [MonoidalCategory C] [SymmetricCategory C] in
private lemma precomp {L : Type} {U V W : L → C} (e : ∀ i, U i ≅ V i) :
    Function.Bijective (fun b : ∀ i, V i ⟶ W i => fun i => (e i).hom ≫ b i) := by
  constructor
  · intro a b h
    funext i
    exact (cancel_epi (e i).hom).mp (congrFun h i)
  · intro a
    exact ⟨fun i => (e i).inv ≫ a i, funext fun i => (e i).hom_inv_id_assoc _⟩

lemma universal (h : D04.Laws (tensors c C) (id : C → C)) :
    Universal (tensors c C) h := by
  let T := tensors c C
  let P := D04.endo T id h
  intro m n f X Y a p g Z
  let B := fun k (j : Block.{w} g k) (i : Block.{w} f (idx j)) => (show C from X (idx i))
  let A := fun k (x : Σ j : Block.{w} g k, Block.{w} f (idx j)) => B k x.1 x.2
  let U := fun k => T.obj (fun i : Block.{w} (f ≫ g) k => (show C from X (idx i)))
  let D := fun k (j : Block.{w} g k) => T.obj (B k j)
  let V := fun k => T.obj (D k)
  let W := fun k => (show C from Z k)
  let e : ∀ k, U k ≅ V k := fun k =>
    T.perm (splitBlock f g k) (A k) ≪≫ T.split (B k)
  suffices he : (fun b : Over P g Y Z => Operators.compose a b) =
      (fun b : ∀ k, V k ⟶ W k => fun k => (e k).hom ≫ b k) by
    rw [he]
    exact precomp (W := W) e
  funext b k
  change (T.perm (splitBlock f g k) (A k)).hom ≫ (T.split (B k)).hom ≫
      T.map (X := D k) (Y := D k) (fun j => 𝟙 (D k j)) ≫ b k =
    ((T.perm (splitBlock f g k) (A k)).hom ≫ (T.split (B k)).hom) ≫ b k
  have hi : T.map (X := D k) (Y := D k) (fun j => 𝟙 (D k j)) = 𝟙 _ :=
    (functorial _ C (c.tree _) (D k) (D k) (D k) (fun _ => 𝟙 _) (fun _ => 𝟙 _)).1
  erw [hi, Category.id_comp]
  exact (Category.assoc _ _ _).symm

theorem construction : Construction := by
  refine ⟨choices, ?_⟩
  intro D _ _ _
  have hc := tensor_coherent (C := D) choices
  exact ⟨hc, D04.endomorphism D _ hc D id, universal choices _⟩

end JointFoundations.FND08.TensorOperators
