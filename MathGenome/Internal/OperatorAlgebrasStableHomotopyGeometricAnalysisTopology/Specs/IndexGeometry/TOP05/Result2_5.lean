import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Barratt
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.EInfinity
open OrthogonalSpec ConvolutionSpec EMSpec Barratt LinearizeSpec TopologicalSpace
universe u v

/-- Parenthesizations of smash powers, allowing empty blocks. -/
inductive Tree
  | nil
  | leaf
  | node (l r : Tree)

open IndexGeometry.TOP05.EInfinity.Tree
def slots : Tree → Type
  | nil => Empty
  | leaf => Unit
  | node l r => slots l ⊕ slots r

instance finiteSlots (t : Tree) : Finite (slots t) := by
  induction t with
  | nil | leaf => simp only [slots]; infer_instance
  | node l r hl hr => simp only [slots]; infer_instance

def graft : (t : Tree) → (slots t → Tree) → Tree
  | nil, _ => nil
  | leaf, b => b ()
  | node l r, b => node (graft l (b ∘ Sum.inl)) (graft r (b ∘ Sum.inr))

def flatten : (t : Tree) → (b : slots t → Tree) →
    (Σ i, slots (b i)) ≃ slots (graft t b)
  | nil, _ => ⟨fun p => Empty.elim p.1, fun i => Empty.elim i,
      fun p => Empty.elim p.1, fun i => Empty.elim i⟩
  | leaf, _ => ⟨fun p => by cases p with | mk i x => cases i; exact x,
      fun x => ⟨(), x⟩, by rintro ⟨⟨⟩,x⟩; rfl, fun _ => rfl⟩
  | node l r, b => (Equiv.sumSigmaDistrib (fun i => slots (b i))).trans
      (Equiv.sumCongr (flatten l (b ∘ Sum.inl)) (flatten r (b ∘ Sum.inr)))

section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (R : C)
def power : Tree → C
  | nil => 𝟙_ C
  | leaf => R
  | node l r => power l ⊗ power r

def blocks : (t : Tree) → (b : slots t → Tree) →
    (∀ i, power R (b i) ⟶ R) → (power R (graft t b) ⟶ power R t)
  | nil, _, _ => 𝟙 _
  | leaf, _, f => f ()
  | node l r, b, f => blocks l (b ∘ Sum.inl) (fun i => f (.inl i)) ⊗ₘ
      blocks r (b ∘ Sum.inr) (fun i => f (.inr i))

variable [SymmetricCategory C]
/-- All canonical changes of order and parentheses, generated inside any context. -/
inductive Structural : ∀ {s t : Tree}, (power R s ⟶ power R t) → Prop
  | refl (s) : Structural (s := s) (t := s) (𝟙 _)
  | assoc (a b c) : Structural (s := node (node a b) c) (t := node a (node b c))
      (α_ (power R a) (power R b) (power R c)).hom
  | swap (a b) : Structural (s := node a b) (t := node b a)
      (β_ (power R a) (power R b)).hom
  | left (a) : Structural (s := node nil a) (t := a) (λ_ (power R a)).hom
  | right (a) : Structural (s := node a nil) (t := a) (ρ_ (power R a)).hom
  | tensor {a b c d} {f : power R a ⟶ power R b} {g : power R c ⟶ power R d} :
      Structural f → Structural g → Structural (s := node a c) (t := node b d) (f ⊗ₘ g)
  | comp {a b c} {f : power R a ⟶ power R b} {g : power R b ⟶ power R c} :
      Structural f → Structural g → Structural (f ≫ g)
  | inverse {a b} {f : power R a ⟶ power R b} {g : power R b ⟶ power R a} :
      Structural f → g ≫ f = 𝟙 _ → f ≫ g = 𝟙 _ → Structural g
end

/-- The constant pullback action. Joint continuity with the spectrum input
expresses the parameterized map in adjoint form (the added basepoint acts by zero).
Equivariance is stated in stronger form allowing any parameters on either side. -/
structure Action [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    (o : Operations) (R : Sp.{u}) (η : 𝟙_ Sp.{u} ⟶ R) (μ : R ⊗ R ⟶ R) where
  op : ∀ t, E (slots t) → (power R t ⟶ R)
  continuous : ∀ t n, Continuous (fun z : E (slots t) × (power R t).val.level n =>
    (show Map _ _ from op t z.1).level n z.2)
  zero : ∀ x, op nil x = η
  one : op leaf Barratt.unit = 𝟙 R
  two : ∀ x, op (node leaf leaf) x = μ
  equivariant : ∀ {s t} (f : power R s ⟶ power R t), Structural R f →
    ∀ x y, f ≫ op t y = op s x
  substitution : ∀ t (b : slots t → Tree) (x : E (slots t)) (y : ∀ i, E (slots (b i))),
    op (graft t b) (o.rename (flatten t b) (o.sub x y)) =
      blocks R t b (fun i => op (b i) (y i)) ≫ op t x

def expected : Prop :=
  (∀ r, ∃ t, Nonempty (slots t ≃ Fin r)) ∧
  (∃ o : Operations, Laws o ∧
    (∀ I : Type, UCompactlyGeneratedSpace.{0} (E I) ∧ T2Space (E I)) ∧
    (∀ I : Type, Finite I → ContractibleSpace (E I)) ∧
    Nonempty (Unique (E (Fin 0))) ∧
    (∀ r, Nonempty (Word (Fin r) ≃ Equiv.Perm (Fin r))) ∧
  ∃ (_ : MonoidalCategory Sp.{u}) (_ : SymmetricCategory Sp.{u})
    (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
    (s : ∀ n, homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n),
    (∀ n, s n (homSpace 0 n).point = ((𝟙_ Sp.{u}).val.level n).point) ∧
    (∀ m n (j : J m n) v, (𝟙_ Sp.{u}).val.act j (s m ⟨v⟩) = s n ⟨compose j v⟩) ∧
    (∀ (X Y Z W : Sp.{u}) (f : Map X Z) (g : Map Y W) a b x y,
      (show Map _ _ from (show X ⟶ Z from f) ⊗ₘ (show Y ⟶ W from g)).level _
        ((d X Y).p a b x y) = (d Z W).p a b (f.level a x) (g.level b y)) ∧
    ∀ (A : Type u) [CommRing A], ∃ h : IsSpectrum (HB A),
    let R := HSp h
    ∃ (η : 𝟙_ Sp.{u} ⟶ R) (μ : R ⊗ R ⟶ R) (p : Pairing R R R),
      groups h ∧ represents h h (· * ·) p ∧
      (∀ n v, (show Map _ _ from η).level n (s n ⟨v⟩) = gen n v (1 : A)) ∧
      (∀ a b x y, (show Map _ _ from μ).level _ ((d R R).p a b x y) = p.pair a b x y) ∧
      Nonempty (Action o R η μ))
end IndexGeometry.TOP05.EInfinity
