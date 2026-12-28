import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.AssAlgebras

noncomputable section
open CategoryTheory MonoidalCategory
open JointFoundations.FND08 ModuleColor
namespace Specs.JointFoundations.FND08.OneSided
open D04 AssAlg
universe w u v
variable {I J K L : Type w}

abbrev P (b : Bool) := Ordered.operad (· = m) b
abbrev Ord (b : Bool) (x : K → ModuleColor) (z : ModuleColor) :=
  Ordered.Operation (· = m) b x z

/-- A labeling of the algebra positions and the distinguished position. -/
structure Frame (x : K → ModuleColor) (I : Type w) where
  idx : I → K
  pt : K
  alg : ∀ i, x (idx i) = a
  mod : x pt = m
  bij : Function.Bijective (Sum.elim idx (fun _ : U.{w} => pt))

def profile (I : Type w) : I ⊕ U.{w} → ModuleColor := Sum.elim (fun _ => a) (fun _ => m)
def std (I : Type w) : Frame (profile I) I where
  idx := Sum.inl
  pt := .inr .unit
  alg _ := rfl
  mod := rfl
  bij := by
    have h : Sum.elim (@Sum.inl I U) (fun _ : U.{w} => Sum.inr PUnit.unit) = id := by
      funext i; cases i <;> rfl
    rw [h]; exact Function.bijective_id

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
def pair (b : Bool) (X Y : C) : C := if b then Y ⊗ X else X ⊗ Y
def times (b : Bool) {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    pair b X Z ⟶ pair b Y W := by
  cases b
  · exact f ⊗ₘ g
  · exact g ⊗ₘ f
def assoc (b : Bool) (X Y Z : C) : pair b (pair b X Y) Z ≅ pair b X (pair b Y Z) := by
  cases b
  · exact α_ X Y Z
  · exact (α_ Z Y X).symm
def unitor (b : Bool) (X : C) : pair b (𝟙_ C) X ≅ X := by
  cases b
  · exact λ_ X
  · exact ρ_ X

variable (T : Tensors.{w,u,v} C)
def cut (H : Cuts T) (b : Bool) (A : C) (I J : Type w) [Finite I] [Finite J] :
    pow T A (I ⊕ J) ≅ pair b (pow T A I) (pow T A J) := by
  cases b
  · exact H.cut A I J
  · exact perm T A (Equiv.sumComm I J) ≪≫ H.cut A J I

abbrev Family (B : ModuleColor → C) {K : Type w} [Finite K] (x : K → ModuleColor) :=
  T.obj (B ∘ x)
abbrev Arrow (B : ModuleColor → C) {K : Type w} [Finite K] (x : K → ModuleColor)
    (z : ModuleColor) := Family T B x ⟶ B z
def bundle {B B' : ModuleColor → C} (f : ∀ z, B z ⟶ B' z)
    {K : Type w} [Finite K] (x : K → ModuleColor) : Family T B x ⟶ Family T B' x :=
  T.map (X := B ∘ x) (Y := B' ∘ x) (fun i => f (x i))
def group {B : ModuleColor → C} {K : Type w} [Finite K] {D : K → Type w}
    [∀ k, Finite (D k)] {y : K → ModuleColor} {x : ∀ k, D k → ModuleColor}
    (f : ∀ k, Arrow T B (x k) (y k)) :
    Family T B (fun p : Sigma D => x p.1 p.2) ⟶ Family T B y :=
  (T.split (I := D) (fun k => B ∘ x k)).hom ≫
    T.map (X := fun k => Family T B (x k)) (Y := B ∘ y) f

/-- Structural comparisons for isolating one factor. The last diagram
groups an indexed tensor, with one distinguished block and factor.
All arrows in the blocks are arbitrary. -/
structure Mixed (H : Cuts T) (b : Bool) where
  split : ∀ (B : ModuleColor → C) {K I : Type w} [Finite K] [Finite I]
    {x : K → ModuleColor}, Frame x I → (Family T B x ≅ pair b (pow T (B a) I) (B m))
  permute : ∀ (B : ModuleColor → C) {K L I J : Type w}
    [Finite K] [Finite L] [Finite I] [Finite J] {x : K → ModuleColor}
    (e : L ≃ K) (r : Frame x I) (s : Frame (x ∘ e) J) (d : J ≃ I),
    (∀ j, e (s.idx j) = r.idx (d j)) →
    (T.perm e (B ∘ x)).hom ≫ (split B r).hom =
      (split B s).hom ≫ times b (perm T (B a) d).hom (𝟙 (B m))
  natural : ∀ {B B' : ModuleColor → C} (f : ∀ z, B z ⟶ B' z)
    {K I : Type w} [Finite K] [Finite I] {x : K → ModuleColor} (r : Frame x I),
    bundle T f x ≫ (split B' r).hom =
      (split B r).hom ≫ times b (tensorMap T (f a) I) (f m)
  unary : ∀ (B : ModuleColor → C) (r : Frame (fun _ : U.{w} => m) E.{w}),
    (split B r).hom ≫ times b (empty T (B a)).hom (𝟙 (B m)) ≫ (unitor b (B m)).hom =
      (T.one (B m)).hom
  distribute : ∀ (B : ModuleColor → C) {K I J : Type w} [Finite K] [Finite I] [Finite J]
    {D : K → Type w} [∀ k, Finite (D k)] {y : K → ModuleColor}
    {x : ∀ k, D k → ModuleColor} (r : Frame y I) (s : Frame (x r.pt) J)
    (t : Frame (fun p : Sigma D => x p.1 p.2) ((Σ i, D (r.idx i)) ⊕ J)),
    (∀ i k, t.idx (.inl ⟨i,k⟩) = ⟨r.idx i,k⟩) →
    (∀ j, t.idx (.inr j) = ⟨r.pt,s.idx j⟩) →
    ∀ (f : ∀ k, Arrow T B (x k) (y k)) (g : ∀ i, Op T (B a) (D (r.idx i)))
      (l : pair b (pow T (B a) J) (B m) ⟶ B m),
    (∀ i k, x (r.idx i) k = a) →
    (∀ i, HEq (f (r.idx i)) (g i)) → HEq (f r.pt) ((split B s).hom ≫ l) →
    group T (D := D) (B := B) (x := x) (y := y) f ≫ (split B r).hom =
      (split B t).hom ≫ times b (cut T H b (B a) (Σ i, D (r.idx i)) J).hom (𝟙 (B m)) ≫
      (assoc b _ _ _).hom ≫ times b (blocks T (D := fun i => D (r.idx i)) g) l

def twice (b : Bool) (A : C) : pair b A A ≅ A ⊗ A := by cases b <;> exact Iso.refl _

structure Data (b : Bool) (B : ModuleColor → C) where
  mon : MonObj (B a)
  act : pair b (B a) (B m) ⟶ B m
  unit : times b mon.one (𝟙 (B m)) ≫ act = (unitor b (B m)).hom
  mult : times b ((twice b (B a)).hom ≫ mon.mul) (𝟙 (B m)) ≫ act =
    (assoc b _ _ _).hom ≫ times b (𝟙 (B a)) act ≫ act

abbrev Model (b : Bool) (B : ModuleColor → C) := Action T (P b) B
def readOrder {b : Bool} {x : K → ModuleColor} {z} (o : Ord b x z) (i : I → K)
    (h : Function.Injective i) : O I where
  lt j k := o.lt (i j) (i k)
  irrefl _ := o.irrefl _
  trans := o.trans
  tri j k := (o.tri _ _).imp_right (Or.imp_left (fun e => h e))
  output := by simp
  extreme _ := id

theorem Frame.inj {x : K → ModuleColor} (r : Frame x I) : Function.Injective r.idx :=
  fun _ _ h => Sum.inl.inj (r.bij.1 (a₁ := .inl _) (a₂ := .inl _) h)

def Classification : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (T : Tensors.{w,u,v} C), Coherent T → ∀ (H : Cuts T) (b : Bool) (S : Mixed T H b),
    ∃ F : ∀ B : ModuleColor → C, Model T b B ≃ Data b B,
      (∀ (B : ModuleColor → C) (R : Model T b B),
        ∃ A : Act T (B a),
          (F B R).mon.one = (empty T (B a)).inv ≫ value T A zero ∧
          (F B R).mon.mul = (binary T H (B a)).inv ≫ value T A (append single single) ∧
          (∀ {K : Type w} [Finite K] (o : Ord b (fun _ : K => a) a),
            R.map (x := fun _ => a) (z := a) o = value T A (readOrder o id Function.injective_id)) ∧
          ∀ {K I : Type w} [Finite K] [Finite I] {x : K → ModuleColor}
            (r : Frame x I) (o : Ord b x m),
            R.map (x := x) (z := m) o =
              (S.split B r).hom ≫ times b (value T A (readOrder o r.idx r.inj)) (𝟙 (B m)) ≫
                (F B R).act) ∧
      ∀ {B B' : ModuleColor → C} (R : Model T b B) (R' : Model T b B')
        (f : ∀ z, B z ⟶ B' z),
        (∀ {K : Type w} [Finite K] {x : K → ModuleColor} {z} (o : Ord b x z),
          R.map (x := x) (z := z) o ≫ f z =
            bundle T f x ≫ R'.map (x := x) (z := z) o) ↔
        ((F B R).mon.one ≫ f a = (F B' R').mon.one ∧
         (F B R).mon.mul ≫ f a = (f a ⊗ₘ f a) ≫ (F B' R').mon.mul ∧
         (F B R).act ≫ f m = times b (f a) (f m) ≫ (F B' R').act)
 
/-- Both sides for the same coherent finite tensor in every symmetric monoidal category. -/
def Specialization : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
    ∃ T : Tensors.{w,u,v} C, Coherent T ∧ ∃ H : Cuts T, ∀ b : Bool, ∃ S : Mixed T H b,
    ∃ F : ∀ B : ModuleColor → C, Model T b B ≃ Data b B,
      (∀ (B : ModuleColor → C) (R : Model T b B),
        ∃ A : Act T (B a),
          (F B R).mon.one = (empty T (B a)).inv ≫ value T A zero ∧
          (F B R).mon.mul = (binary T H (B a)).inv ≫ value T A (append single single) ∧
          (∀ {K : Type w} [Finite K] (o : Ord b (fun _ : K => a) a),
            R.map (x := fun _ => a) (z := a) o = value T A (readOrder o id Function.injective_id)) ∧
          ∀ {K I : Type w} [Finite K] [Finite I] {x : K → ModuleColor}
            (r : Frame x I) (o : Ord b x m),
            R.map (x := x) (z := m) o =
              (S.split B r).hom ≫ times b (value T A (readOrder o r.idx r.inj)) (𝟙 (B m)) ≫
                (F B R).act) ∧
      ∀ {B B' : ModuleColor → C} (R : Model T b B) (R' : Model T b B')
        (f : ∀ z, B z ⟶ B' z),
        (∀ {K : Type w} [Finite K] {x : K → ModuleColor} {z} (o : Ord b x z),
          R.map (x := x) (z := z) o ≫ f z =
            bundle T f x ≫ R'.map (x := x) (z := z) o) ↔
        ((F B R).mon.one ≫ f a = (F B' R').mon.one ∧
         (F B R).mon.mul ≫ f a = (f a ⊗ₘ f a) ≫ (F B' R').mon.mul ∧
         (F B R).act ≫ f m = times b (f a) (f m) ≫ (F B' R').act)
end Specs.JointFoundations.FND08.OneSided
