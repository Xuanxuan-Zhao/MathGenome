import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.CochainComplex

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe u v u' v'

namespace KTheoryFoundations.BoundedComplexes.CycleSpec

open Waldhausen Waldhausen.ConnectiveSpectrumSpec HomologicalComplex

local notation "WExact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact
local notation "WExactFunctor" => _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor
local notation "WExactSequence" =>
  _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence

private theorem adjacent (j : ℤ) : (ComplexShape.up ℤ).Rel (j - 1) j := by
  change j - 1 + 1 = j
  omega

/-- The identity complex in degrees `j-1,j`. -/
def identityDisk (E : Type u) [Category.{v} E] [Preadditive E] [HasZeroObject E]
    (j : ℤ) : E ⥤ CochainComplex E ℤ where
  obj X := double (𝟙 X) (adjacent j)
  map {X Y} f :=
    mkHomFromDouble (adjacent j) (by omega)
      (f ≫ (doubleXIso₀ (𝟙 Y) (adjacent j)).inv)
      (f ≫ (doubleXIso₁ (𝟙 Y) (adjacent j) (by omega)).inv)
      (by simp [double_d (𝟙 Y) (adjacent j) (by omega : j - 1 ≠ j)])
      (by intro k hk; rw [double_d_eq_zero₀ _ _ _ _ (show j ≠ j - 1 by omega), comp_zero])
  map_id X := by
    apply from_double_hom_ext (hi₀₁ := adjacent j) <;> simp
  map_comp f g := by
    apply from_double_hom_ext (hi₀₁ := adjacent j) <;> simp

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} [i.Additive]

/-- Lifts of the ambient cycle functors to the exact category. -/
structure CycleFunctors (i : E ⥤ A) [i.Additive] (a b : ℤ) where
  cycle (j : ℤ) : IntervalAcyclic i a b ⥤ E
  ambientIso (j : ℤ) : cycle j ⋙ i ≅
    inclusion i (some (a, b)) true ⋙ cyclesFunctor A (ComplexShape.up ℤ) j

/-- Cycle functors are exact, and the canonical maps into and out of a term
of the complex form a conflation. -/
def CycleFunctors.ExactData {D : ExactStructureData E} {a b : ℤ}
    (Z : CycleFunctors i a b) : Prop :=
  (∀ j, ∃ hZ : (Z.cycle j).Additive,
    letI := hZ
    ∀ S : ShortComplex (IntervalAcyclic i a b), conflations D S →
      D.IsConflation (S.map (Z.cycle j))) ∧
  (∀ X : IntervalAcyclic i a b, IsZero ((Z.cycle a).obj X) ∧
    IsZero ((Z.cycle (b + 1)).obj X)) ∧
  ∀ (X : IntervalAcyclic i a b) (j : ℤ),
    let K := (ambient i).obj X.obj
    ∃ (f : (Z.cycle j).obj X ⟶ X.obj.X j)
      (g : X.obj.X j ⟶ (Z.cycle (j + 1)).obj X) (hz : f ≫ g = 0),
      D.IsConflation (ShortComplex.mk f g hz) ∧
      i.map f = (Z.ambientIso j).hom.app X ≫ K.iCycles j ∧
      i.map g = K.toCycles j (j + 1) ≫ (Z.ambientIso (j + 1)).inv.app X

def ExactCycles : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i)
    (a b : ℤ), a ≤ b →
    letI := h.additive
    ∃ Z : CycleFunctors i a b, Z.ExactData (D := D)

/-- Inclusion into a larger interval uses the same underlying complexes and maps. -/
def extendInterval {a b c d : ℤ} (ha : c ≤ a) (hb : b ≤ d) :
    IntervalAcyclic i a b ⥤ IntervalAcyclic i c d :=
  (objects i (some (c, d)) true).lift (objects i (some (a, b)) true).ι
    (fun X => ⟨fun j hj => X.property.1 j (hj.imp
      (fun hj => lt_of_lt_of_le hj ha) (fun hj => lt_of_le_of_lt hb hj)),
      X.property.2⟩)

/-- The interval has the inherited cofibrations and isomorphism weak equivalences. -/
def IsIntervalStructure (D : ExactStructureData E) {a b : ℤ}
    (W : WaldhausenStructure (IntervalAcyclic i a b)) : Prop :=
  W.cofibrations = cofibrations D ∧ W.weakEquivalences = BoundedComplexes.v

/-- Natural cofibration sequence for the top cycle, with the canonical good
truncation inclusion after passing to the ambient category. -/
def TopSequence {a b : ℤ} (Z : CycleFunctors i a b)
    (W : WaldhausenStructure (IntervalAcyclic i a b))
    (W' : WaldhausenStructure (IntervalAcyclic i a (b - 1))) : Prop :=
  ∃ (T : WExactFunctor W W') (_ : WExact W' W
      (extendInterval (i := i) (a := a) (c := a) (b := b - 1) (d := b) le_rfl (by omega)))
    (F G H : WExactFunctor W W) (hG : G.val = 𝟭 _),
    F.val = T.val ⋙ extendInterval le_rfl (by omega) ∧
    (∃ (s : F.val ⟶ G.val) (p : G.val ⟶ H.val),
      WExactSequence W W s p ∧
      ∀ X : IntervalAcyclic i a b,
        ∃ (e : (inclusion i (some (a, b)) true).obj (F.val.obj X) ≅
          ((ambient i).obj X.obj).truncLE (b - 1)),
          (inclusion i (some (a, b)) true).map (s.app X) ≫
            (inclusion i (some (a, b)) true).map (eqToHom (congrArg (fun G => G.obj X) hG)) =
            e.hom ≫ ((ambient i).obj X.obj).ιTruncLE (b - 1)) ∧
    Nonempty (H.val ⋙ (objects i (some (a, b)) true).ι ≅ Z.cycle b ⋙ identityDisk E b)

def RecursiveCycleSequence : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i)
    (a b : ℤ), a < b →
    letI := h.additive
    ∀ (Z : CycleFunctors i a b)
      (W : WaldhausenStructure (IntervalAcyclic i a b))
      (W' : WaldhausenStructure (IntervalAcyclic i a (b - 1))),
      IsIntervalStructure D W → IsIntervalStructure D W' → TopSequence Z W W'

/-- The degree indexed by a coordinate of the cycle family. -/
def cycleDegree (a b : ℤ) (t : Fin (b - a).toNat) : ℤ := a + (t : ℕ) + 1

def cycleFamily {a b : ℤ} (Z : CycleFunctors i a b) :
    IntervalAcyclic i a b ⥤ (Fin (b - a).toNat → E) :=
  Functor.pi' (fun t => Z.cycle (cycleDegree a b t))

/-- The direct sum of the identity complexes in consecutive degrees. -/
def IsDiskSum {a b : ℤ} (S : (Fin (b - a).toNat → E) ⥤ IntervalAcyclic i a b) : Prop :=
  ∃ incl : ∀ t : Fin (b - a).toNat,
      CategoryTheory.Pi.eval (fun _ : Fin (b - a).toNat => E) t ⋙ identityDisk E (cycleDegree a b t) ⟶
        S ⋙ (objects i (some (a, b)) true).ι,
    ∀ X : Fin (b - a).toNat → E,
      Nonempty (IsColimit (Cofan.mk (S.obj X).obj (fun t => (incl t).app X)))

/-- Insert zero in each newly available degree of the larger interval. -/
def extendFamily (E : Type u) [Category.{u} E] (zero : E)
    (a b c d : ℤ) :
    (Fin (b - a).toNat → E) ⥤ (Fin (d - c).toNat → E) := by
  classical
  exact Functor.pi' fun t =>
    if h : ∃ s : Fin (b - a).toNat, cycleDegree a b s = cycleDegree c d t then
      CategoryTheory.Pi.eval (fun _ : Fin (b - a).toNat => E) h.choose
    else (Functor.const _).obj zero

/-- The actual cycle map and disk sum are inverse on spectra. The family
model is a finite product, with interval extension acting by zero insertion. -/
def CycleSpectrumProduct : Prop :=
  ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i),
    letI := h.additive
    ∀ (V : WaldhausenStructure E), V.cofibrations = (fun _ _ f =>
      ExactStructureData.IsFirstLeg D.IsConflation f) →
      V.weakEquivalences = MorphismProperty.isomorphisms E →
    ∀ (W : ∀ a b : ℤ, WaldhausenStructure (IntervalAcyclic i a b)),
      (∀ a b, IsIntervalStructure D (W a b)) →
    ∃ (M : RelativeSModels.{u}) (K : WaldhausenSpectrumStructure.{u}),
    letI := M
    let C (a b : ℤ) := WaldhausenCat.of (W a b)
    let P (a b : ℤ) := family (WaldhausenCat.of V) (b - a).toNat
    StableSpectrumLaws K ∧
    ∃ (Z : ∀ a b : ℤ, CycleFunctors i a b)
      (S : ∀ a b : ℤ, (Fin (b - a).toNat → E) ⥤ IntervalAcyclic i a b)
      (hq : ∀ a b, WExact (W a b) (P a b).waldhausen (cycleFamily (Z a b)))
      (hs : ∀ a b, WExact (P a b).waldhausen (W a b) (S a b)),
      (∀ a b, a ≤ b → (Z a b).ExactData (D := D) ∧ IsDiskSum (S a b)) ∧
      (∀ a b, a ≤ b →
        let q := stableMap K (C := C a b) (D := P a b) (cycleFamily (Z a b)) (hq a b)
        let s := stableMap K (C := P a b) (D := C a b) (S a b) (hs a b)
        q ≫ s = 𝟙 _ ∧ s ≫ q = 𝟙 _) ∧
      (∀ a b, ∃ hp : ∀ t : Fin (b - a).toNat, WExact (P a b).waldhausen V
          (CategoryTheory.Pi.eval (fun _ : Fin (b - a).toNat => E) t),
        Nonempty (IsLimit (Fan.mk
          (spectrumWeakEquivalences.Q.obj (waldhausenSpectrum K (P a b)))
          (fun t => stableMap K (C := P a b) (D := WaldhausenCat.of V)
            (CategoryTheory.Pi.eval (fun _ : Fin (b - a).toNat => E) t) (hp t))))) ∧
      ∀ (a b c d : ℤ) (ha : c ≤ a) (hb : b ≤ d), a ≤ b →
        ∃ (hJ : WExact (W a b) (W c d) (extendInterval ha hb))
          (hI : WExact (P a b).waldhausen (P c d).waldhausen (extendFamily E V.zero a b c d)),
          stableMap K (C := C a b) (D := C c d) (extendInterval ha hb) hJ ≫
              stableMap K (C := C c d) (D := P c d) (cycleFamily (Z c d)) (hq c d) =
            stableMap K (C := C a b) (D := P a b) (cycleFamily (Z a b)) (hq a b) ≫
              stableMap K (C := P a b) (D := P c d) (extendFamily E V.zero a b c d) hI

end KTheoryFoundations.BoundedComplexes.CycleSpec
