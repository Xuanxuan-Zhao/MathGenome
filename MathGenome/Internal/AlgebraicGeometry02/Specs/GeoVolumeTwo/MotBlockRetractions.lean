import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks

/-- Each input labels at most one block. Blocks with no input represent
copies of the unit. The empty list represents the terminal object. -/
structure Listing (n : PointedArity.{u+1}) : Type u where
  count : ℕ
  route : Fin n.size → Option (Fin count)

variable {m n r : PointedArity.{u+1}}

def mask {k : ℕ} (j : Option (Fin k)) (s : Set (Fin k)) : Set (Fin k) :=
  {a | a ∈ s ∧ some a ≠ j}

lemma mask_none {k : ℕ} (s : Set (Fin k)) : mask none s = s := by
  ext; simp [mask]

/-- A component is either zero or the product of selected blocks.
Binary meet preservation implements this on Boolean inputs, while
commutation with masks tracks exactly the labels needed by every
nonzero component. Morphisms include empty products. -/
structure Operation (X Y : Listing n) where
  run : Set (Fin X.count) → Set (Fin Y.count)
  meet : ∀ a b, run (a ∩ b) = run a ∩ run b
  equivariant : ∀ i a, run (mask (X.route i) a) = mask (Y.route i) (run a)

lemma Operation.ext {X Y : Listing n} {a b : Operation X Y} (e : a.run = b.run) : a = b := by
  cases a; cases b; congr

instance : Category.{0} (Listing n) where
  Hom X Y := Operation X Y
  id X := ⟨id,fun _ _ => rfl,fun _ _ => rfl⟩
  comp f g := ⟨g.run ∘ f.run,fun a b => by simp only [Function.comp_apply,f.meet,g.meet],
    fun i a => by simp only [Function.comp_apply,f.equivariant,g.equivariant]⟩
  id_comp _ := Operation.ext rfl
  comp_id _ := Operation.ext rfl
  assoc _ _ _ := Operation.ext rfl

def reindex (a : m ⟶ n) : Listing n ⥤ Listing m where
  obj X := ⟨X.count, fun i => (a i).bind X.route⟩
  map {X Y} f := ⟨f.run,f.meet,fun i s => by
    change f.run (mask ((a i).bind X.route) s) = mask ((a i).bind Y.route) (f.run s)
    cases a i with
    | none => simp [mask_none]
    | some j => exact f.equivariant j s⟩
  map_id _ := Operation.ext rfl
  map_comp _ _ := Operation.ext rfl

lemma reindex_id (n : PointedArity.{u+1}) : reindex (𝟙 n) = 𝟭 (Listing n) := by
  rfl


lemma eqOperation {p q : ℕ} {a a' : Fin n.size → Option (Fin p)}
    {b b' : Fin n.size → Option (Fin q)}
    {f : Operation (⟨p,a⟩ : Listing n) ⟨q,b⟩}
    {g : Operation (⟨p,a'⟩ : Listing n) ⟨q,b'⟩}
    (s : a = a') (t : b = b') (e : f.run = g.run) : HEq f g := by
  subst a' b'
  exact heq_of_eq (Operation.ext e)

lemma reindex_comp (a : m ⟶ n) (b : n ⟶ r) :
    reindex (a ≫ b) = reindex b ⋙ reindex a := by
  have assoc (X : Listing r) :
      (fun i => ((a ≫ b) i).bind X.route) =
        (fun i => (a i).bind fun j => (b j).bind X.route) := by
    funext i
    exact Option.bind_assoc _ _ _
  apply Functor.hext
  · intro X
    exact congrArg (Listing.mk X.count) (assoc X)
  · intro X Y f
    exact eqOperation (f := (reindex (a ≫ b)).map f) (g := (reindex a).map ((reindex b).map f))
      (assoc X) (assoc Y) rfl

def index : PointedArity.{u+1}ᵒᵖ ⥤ Cat.{0,u} where
  obj n := Cat.of (Listing n.unop)
  map a := (reindex a.unop).toCatHom
  map_id _ := Cat.Hom.ext (reindex_id _)
  map_comp a b := Cat.Hom.ext (reindex_comp b.unop a.unop)

def shape : PointedArity.{u+1}ᵒᵖ ⥤ SSet.{u} := index ⋙ nerveFunctor

def nil (n : PointedArity.{u+1}) : Listing n := ⟨0,fun _ => none⟩
def single (a : n ⟶ (⟨1⟩ : PointedArity.{u+1})) : Listing n := ⟨1,a⟩

def zero (X Y : Listing n) : X ⟶ Y :=
  ⟨fun _ => ∅,fun _ _ => (Set.inter_self _).symm,by intros; ext; simp [mask]⟩

def base (a : n ⟶ (⟨1⟩ : PointedArity.{u+1})) : Δ[1] ⟶ shape.obj (op n) :=
  SSet.yonedaEquiv.symm (nerve.edgeMk (zero (nil n) (single a))).edge

def origin (n : PointedArity.{u+1}) : Vertex (shape.obj (op n)) := nerveEquiv.symm (nil n)
/-- One singleton block for every variable. -/
abbrev atoms (n : PointedArity.{u+1}) : Listing n := ⟨n.size,some⟩
open SSet MonoidalClosed GeoVolumeTwo.MotYonedaFree
variable {A B C : SSet.{u+1}} {n : ℕ}
abbrev K (n : ℕ) := shape.{u+1}.obj (op ⟨n⟩)
abbrev root (n : ℕ) : Vertex (K.{u} n) := origin ⟨n⟩
abbrev input (i : Fin n) : Δ[1] ⟶ K.{u} n := base (inert.{u+2} n i)

def legAt : Option (Fin n) → (Δ[1] ⟶ K.{u} n)
  | none => SSet.const (root n)
  | some i => input i

def star (n : ℕ) : (K.{u} n).Subcomplex where
  obj m := {x | ∃ (i : Option (Fin n)), ∃ a, (legAt i).app m a = x}
  map := by
    rintro m l f _ ⟨i,a,rfl⟩
    exact ⟨i,_,NatTrans.naturality_apply _ _ _⟩

/-- The full subcategory on the empty product, singleton variables and
the product of all variables. -/
def elementary (n : ℕ) (v : Vertex (K.{u} n)) :=
  v = root n ∨ (∃ i : Fin n, v = nerveEquiv.symm (single (inert.{u+2} n i))) ∨
    v = nerveEquiv.symm (atoms (⟨n⟩ : PointedArity.{u+2}))

abbrev Basic (n : ℕ) := fullPart (K.{u} n) (elementary n)
def lastPoint {m : SimplexCategoryᵒᵖ} (x : A.obj m) : Vertex A :=
  A.map (SimplexCategory.const ⦋0⦌ m.unop (Fin.last _)).op x
def weak (n : ℕ) : (K.{u} n).Subcomplex where
  obj m := {x | ∀ {l : SimplexCategoryᵒᵖ} (f : m ⟶ l),
    (K n).map f x ∉ (star n).obj l → lastPoint ((K n).map f x) = root n}
  map := by
    intro m l f x hx j g
    rw [← Functor.map_comp_apply]
    exact hx _

lemma lastOutsideStar {m : SimplexCategoryᵒᵖ} (x : (weak.{u} n : SSet).obj m)
    (hx : x.val ∉ (star n).obj m) : lastPoint x.val = root n := by
  have h := x.property (𝟙 _)
  rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at h
  exact h hx

lemma weakVertexMem (x : Vertex (weak.{u} n : SSet)) : x.val ∈ (star n).obj _ := by
  by_contra h
  have e := lastOutsideStar x h
  unfold lastPoint at e
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0)).op (𝟙 (op ⦋0⦌)),CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
  exact h ⟨none,SSet.stdSimplex.const 1 0 _,by rw [e]; rfl⟩

def smallObjects (n : ℕ) := fullPart (K.{u} n) (fun x => x ∈ (star n).obj _)

lemma weak_le_small (n : ℕ) : weak.{u} n ≤ smallObjects n :=
  fun _ x hx f => weakVertexMem (n := n) ⟨(K n).map f x,(weak n).map f hx⟩

lemma small_le_basic (n : ℕ) : smallObjects.{u} n ≤ Basic n := by
  intro m x hx f
  obtain ⟨i,a,e⟩ := hx f
  rw [← e]
  cases i with
  | none => exact .inl rfl
  | some i =>
    obtain ⟨a,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases a
    · exact .inl rfl
    · exact .inr (.inl ⟨i,rfl⟩)
abbrev toSmall (n : ℕ) := Subcomplex.homOfLE (weak_le_small.{u} n)
abbrev toBasic (n : ℕ) := Subcomplex.homOfLE (small_le_basic.{u} n)

def coneLegs {J D : SSet.{u}} (f : J ⟶ D) (c : Vertex (cones f)) : J ⟶ Mapping Δ[1] D :=
  let h : Δ[1] ⟶ Mapping J D :=
    (ρ_ _).inv ≫ MonoidalClosed.uncurry (SSet.const (X := 𝟙_ SSet) c.val.2)
  MonoidalClosed.curry ((β_ _ _).hom ≫ MonoidalClosed.uncurry h)

def RightExtension {A B C : SSet.{u}} (i : A ⟶ B) (p : B ⟶ C) : Prop :=
  ∀ x : Vertex B,
    ∃ c : Vertex (cones ((first (ends (SSet.const x) i)
      (ends (evalAt B 1 0) (evalAt B 1 1)) ≫ i) ≫ p)),
      c.val.1 = p.app _ x ∧ coneLegs _ c = second (ends (SSet.const x) i)
        (ends (evalAt B 1 0) (evalAt B 1 1)) ≫ (ihom Δ[1]).map p ∧ IsLimit _ c

def Calculated (n : ℕ) (p : K n ⟶ C) : Prop :=
  Transport.PointwiseExtension (Basic n).ι p ∧ RightExtension (toBasic n) ((Basic n).ι ≫ p)

namespace Expected
def retractions : Prop := ∀ n : ℕ, SSet.innerAnodyneExtensions (toSmall.{u} n)
end Expected
end GeoVolumeTwo.Mot.Based.Blocks
