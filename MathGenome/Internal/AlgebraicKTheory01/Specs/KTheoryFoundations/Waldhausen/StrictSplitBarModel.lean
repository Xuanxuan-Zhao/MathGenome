import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.FlagAdditivity
import Mathlib.CategoryTheory.InducedCategory

open CategoryTheory CategoryTheory.Limits
open KTheoryFoundations.Waldhausen.SConstructionSpec
open KTheoryFoundations.Waldhausen.RelativeCofibrationSpec
open KTheoryFoundations.Waldhausen.FlagAdditivitySpec (successiveInterval successiveQuotients)

universe u v

namespace KTheoryFoundations.Waldhausen.StrictSplitBarSpec

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

def StrictlyExact {C : Type u} {D : Type v} [Category.{u} C] [Category.{v} D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D) (F : C ⥤ D) : Prop :=
  Exact W V F ∧ F.obj W.zero = V.zero

def IsTransport {C : Type u} {D : Type v} [Category.{u} C] [Category.{v} D]
    (E : C ≌ D) (W : WaldhausenStructure D) (z : C) (V : WaldhausenStructure C) : Prop :=
  V.zero = z ∧ V.cofibrations = W.cofibrations.inverseImage E.functor ∧
    V.weakEquivalences = W.weakEquivalences.inverseImage E.functor ∧
    StrictlyExact V W E.functor

def WaldhausenTransport : Prop :=
  ∀ {C : Type u} {D : Type v} [Category.{u} C] [Category.{v} D]
    (E : C ≌ D) (W : WaldhausenStructure D) (z : C), E.functor.obj z = W.zero →
    ∃ V, IsTransport E W z V

/-- Concatenate the words at the consecutive positions of a half-open interval. -/
def concatenateWords {C : Type u} (X : ℕ → List C) (a b : ℕ) : List C :=
  (List.range' a (b - a)).flatMap X

/-- Extend a finite family of words by empty words. -/
def wordAt {C : Type u} {n : ℕ} (X : Fin n → List C) (t : ℕ) : List C :=
  if h : t < n then X ⟨t, h⟩ else []

section Split

variable {D : Type u} [Category.{u} D]

/-- The family of interval evaluations for a simplex operator. -/
def blockEvaluations (V : WaldhausenStructure D) {m n : SimplexCategory}
    (α : m ⟶ n) (F : (Fin n.len → D) ⥤ S V n.len) :
    (Fin n.len → D) ⥤ (Fin m.len → D) :=
  Functor.pi' fun i => F ⋙ eval V (arMap α (successiveInterval i))

/-- The maps use the actual product categories and actual quotient diagrams.
The two comparisons apply in particular to the split flag supplied by
relative cofibrations, using its interval coproduct data. -/
structure Diagram (V : WaldhausenStructure D)
    (b : ∀ {m n : SimplexCategory}, (m ⟶ n) → (Fin n.len → D) ⥤ (Fin m.len → D))
    (s : ∀ n : SimplexCategory, (Fin n.len → D) ⥤ S V n.len) : Prop where
  blockExact : ∀ {m n : SimplexCategory} (α : m ⟶ n)
    (U : WaldhausenStructure (Fin n.len → D)) (U' : WaldhausenStructure (Fin m.len → D)),
    pointwiseFamily V n.len U → pointwiseFamily V m.len U' → StrictlyExact U U' (b α)
  splitExact : ∀ (n : SimplexCategory) (U : WaldhausenStructure (Fin n.len → D))
    (Q : WaldhausenStructure (S V n.len)),
    pointwiseFamily V n.len U → IsRelativeStructure V n.len Q → StrictlyExact U Q (s n)
  blockId : ∀ n : SimplexCategory, b (𝟙 n) = 𝟭 (Fin n.len → D)
  blockComp : ∀ {l m n : SimplexCategory} (α : l ⟶ m) (β : m ⟶ n),
    b (α ≫ β) = b β ⋙ b α
  blockIso : ∀ {m n : SimplexCategory} (α : m ⟶ n) (F : (Fin n.len → D) ⥤ S V n.len),
    SplitFlagData V n.len F → Nonempty (b α ≅ blockEvaluations V α F)
  splitIso : ∀ (n : SimplexCategory) (F : (Fin n.len → D) ⥤ S V n.len),
    SplitFlagData V n.len F → Nonempty (s n ≅ F)
  splitData : ∀ n : SimplexCategory, Nonempty (SplitFlagData V n.len (s n))
  splitSection : ∀ n : SimplexCategory, s n ⋙ successiveQuotients V n.len = 𝟭 _
  restrict_eq : ∀ {m n : SimplexCategory} (α : m ⟶ n),
    b α ⋙ s m = s n ⋙ restrict V α

def StrictSplitFlagDiagram : Prop :=
  ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C),
    ∃ (_ : Category.{u} (List C)) (V : WaldhausenStructure (List C))
      (l : C ⥤ List C) (p : List C ⥤ C),
      V.zero = [] ∧
      (∀ L : List C, ∃ ι : ∀ i : Fin L.length, L.get i ⟶ p.obj L,
        Nonempty (IsColimit (Cofan.mk (p.obj L) ι))) ∧
      StrictlyExact W V l ∧ StrictlyExact V W p ∧
      Nonempty (l ⋙ p ≅ 𝟭 C) ∧ Nonempty (p ⋙ l ≅ 𝟭 (List C)) ∧
      ∃ (b : ∀ {m n : SimplexCategory}, (m ⟶ n) →
          (Fin n.len → List C) ⥤ (Fin m.len → List C))
        (s : ∀ n : SimplexCategory, (Fin n.len → List C) ⥤ S V n.len),
        Diagram V b s ∧
          (∀ n (X : Fin n.len → List C) (p : Ar n.len),
            ((s n).obj X).obj.obj p =
              concatenateWords (wordAt X) p.val.1.val p.val.2.val) ∧
          ∀ {m n : SimplexCategory} (α : m ⟶ n) (X : Fin n.len → List C) (i : Fin m.len),
            (b α).obj X i =
              concatenateWords (wordAt X) (arMap α (successiveInterval i)).val.1.val
                (arMap α (successiveInterval i)).val.2.val

end Split

section IsoArrows

variable {D : Type u} [Category.{u} D]

/-- An isomorphism arrow with its two endpoints. -/
structure IsoArrow (D : Type u) [Category.{u} D] where
  source : D
  target : D
  iso : source ≅ target

/-- A square between isomorphism arrows is determined by its source map. -/
abbrev IsoArrows (D : Type u) [Category.{u} D] :=
  InducedCategory D (IsoArrow.source (D := D))


abbrev isoSource : IsoArrows D ⥤ D :=
  inducedFunctor (IsoArrow.source (D := D))

def isoTarget : IsoArrows D ⥤ D where
  obj A := A.target
  map {A B} f := A.iso.inv ≫ f.hom ≫ B.iso.hom
  map_id A := by
    change A.iso.inv ≫ 𝟙 A.source ≫ A.iso.hom = 𝟙 A.target
    simp
  map_comp {A B C} f g := by
    change A.iso.inv ≫ (f.hom ≫ g.hom) ≫ C.iso.hom =
      (A.iso.inv ≫ f.hom ≫ B.iso.hom) ≫ (B.iso.inv ≫ g.hom ≫ C.iso.hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

def identityArrow : D ⥤ IsoArrows D where
  obj X := (show IsoArrow D from ⟨X, X, Iso.refl X⟩)
  map f := InducedCategory.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

def FactorStrictExactNaturalIso : Prop :=
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (f g : C ⥤ D), StrictlyExact W V f → StrictlyExact W V g →
    (f ≅ g) → ∃ (U : WaldhausenStructure (IsoArrows D)) (H : C ⥤ IsoArrows D),
      StrictlyExact W U H ∧ StrictlyExact U V isoSource ∧
      StrictlyExact U V isoTarget ∧ StrictlyExact V U identityArrow ∧
      H ⋙ isoSource = f ∧ H ⋙ isoTarget = g ∧
      identityArrow ⋙ isoSource = 𝟭 D ∧ identityArrow ⋙ isoTarget = 𝟭 D ∧
      Nonempty (isoSource ⋙ identityArrow ≅ 𝟭 (IsoArrows D))

end IsoArrows

end KTheoryFoundations.Waldhausen.StrictSplitBarSpec
