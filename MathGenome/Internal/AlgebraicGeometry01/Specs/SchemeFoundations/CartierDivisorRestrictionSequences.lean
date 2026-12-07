import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.CartierDivisorRestrictionSequences

open _root_.SchemeFoundations.DivisorSpecs _root_.SchemeFoundations.LineBundleSpecs
open RepresentableProjectivePoints (pullSection)
open _root_.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)

noncomputable section

/-- The Cartier divisor given by the local regular generators of the ideal. -/
def RepresentsEffective {X : Scheme.{u}} [IsIntegral X] (I : EffectiveCartier X)
    (D : CartierDiv X) : Prop :=
  ∀ (U : X.affineOpens) [Nonempty U.1] (a : Γ(X, U.1))
    (ha : a ∈ nonZeroDivisors Γ(X, U.1)),
    I.val.ideal U = Ideal.span {a} →
    HasEquation D U.1 (Units.mk0 (X.germToFunctionField U.1 a)
      (fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
        (X.germToFunctionField_injective U.1 (h.trans (map_zero _).symm))))

/-- The canonical section is the image of the constant rational section one. -/
def effectiveDivisorSectionType : Prop :=
  ∀ {X E : Scheme.{u}} [IsIntegral X] (i : E ⟶ X) [IsClosedImmersion i]
    (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
    RepresentsEffective ⟨i.ker, hI⟩ D →
    ∃ s : FractionalSection D ⊤, (∀ x, fractionalValue s x = 1) ∧
      (nonvanishing (M := associatedModule D) (U := ⊤)
        ((toAssociatedModule D).app (op (⊤ : X.Opens)) s) : Set X) =
        (Set.range i)ᶜ

/-- Tensor powers of a global section, starting with one in the structure module. -/
def sectionPower {X : Scheme.{u}} {B : X.Modules} (t : Section B ⊤) :
    (m : ℕ) → Section (tensorPower B m) ⊤
  | 0 => (1 : Γ(X, ⊤))
  | m + 1 => tensorSection _ _ ⊤ (sectionPower t m) t

def sectionPowerType := {X : Scheme.{u}} → {B : X.Modules} → (t : Section B ⊤) →
  (m : ℕ) → Section (tensorPower B m) ⊤

def sectionPower_nonvanishingType : Prop :=
  ∀ {X : Scheme.{u}} {B : X.Modules}, IsLineBundle B →
    ∀ (t : Section B ⊤) (m : ℕ), 0 < m → nonvanishing (sectionPower t m) = nonvanishing t

/-- All restriction sequences use these same tensor powers of the divisor line. -/
def twist {X : Scheme.{u}} [IsIntegral X] (L : X.Modules) (D : CartierDiv X) (j : ℕ) :
    X.Modules :=
  tensor L (tensorPower (associatedModule D) j)

def twistType := {X : Scheme.{u}} → [IsIntegral X] → X.Modules → CartierDiv X → ℕ → X.Modules

def twist_lineType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (L : X.Modules) (D : CartierDiv X),
    IsLineBundle L → ∀ j, IsLineBundle (twist L D j)

def twist_zeroType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (L : X.Modules) (D : CartierDiv X),
    Nonempty (twist L D 0 ≅ L)

/-- Local exactness uses the actual restriction map and a chosen generator of the line. -/
def affineRestriction_exactType : Prop :=
  ∀ {X E : Scheme.{u}} (i : E ⟶ X) [IsClosedImmersion i]
    (U : X.affineOpens) (a : Γ(X, U.1)) (ha : a ∈ nonZeroDivisors Γ(X, U.1)),
    i.ker.ideal U = Ideal.span {a} →
    ∀ {M : X.Modules} (t : Section M U.1), IsIso (sectionMap t) →
    Function.Injective (fun b : Γ(X, U.1) ↦ (a * b) • t) ∧
      (∀ s : Section M U.1, pullSection i s = 0 ↔ ∃ b : Γ(X, U.1), (a * b) • t = s) ∧
      Function.Surjective (pullSection i (M := M) (V := U.1))

/-- Multiplication appends the effective section to the tensor power, and
restriction is the unit to the pushforward of the pullback. -/
def restrictionSequenceType : Prop :=
  ∀ {X E : Scheme.{u}} [IsIntegral X] (i : E ⟶ X) [IsClosedImmersion i]
    (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
    RepresentsEffective ⟨i.ker, hI⟩ D →
    ∀ (s : FractionalSection D ⊤), (∀ x, fractionalValue s x = 1) →
    ∀ (L : X.Modules), IsLineBundle L → ∀ j,
    let B := associatedModule D
    let t : Section B ⊤ := (toAssociatedModule D).app (op ⊤) s
    let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (twist L D (j + 1))
    ∃ (f : twist L D j ⟶ twist L D (j + 1)) (w : f ≫ g = 0),
      (∀ (U : X.Opens) (l : Section L U) (b : Section (tensorPower B j) U),
        f.app U (tensorSection L (tensorPower B j) U l b) =
          tensorSection L (tensorPower B (j + 1)) U l
            (tensorSection (tensorPower B j) B U b (restrictSection (homOfLE le_top) t))) ∧
      (ShortComplex.mk f g w).ShortExact ∧
      (∀ s : Section (twist L D (j + 1)) ⊤, g.app ⊤ s = pullSection i s)

/-- For a closed immersion the first cohomology of the pushed module vanishes
if its first cohomology on the closed subscheme vanishes, over the same field. -/
def pushedRestriction_H1Type : Prop :=
  ∀ {k : Type u} [Field k] {X E : Scheme.{u}} [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) (i : E ⟶ X) [IsClosedImmersion i] (N : E.Modules),
    IsZero ((baseCohomologyValue (i ≫ p) ⊤ 1).obj N) →
    IsZero ((baseCohomologyValue p ⊤ 1).obj ((Scheme.Modules.pushforward i).obj N))

end

end Specs.SchemeFoundations.CartierDivisorRestrictionSequences
