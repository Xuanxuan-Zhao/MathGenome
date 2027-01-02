import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Nat.Prime.Int

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open HomotopicalAlgebra MonoidalCategory
open scoped nonZeroDivisors TensorProduct
universe u
namespace IndexGeometry.TOP05.LocalizationSpec
open TriangleSpec TelescopeSpec OrthogonalComparison ConvolutionSpec LevelSpec

def away (p : ℕ) (hp : p.Prime) : Submonoid ℤ where
  carrier := {z | ¬ (p : ℤ) ∣ z}
  one_mem' := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  mul_mem' := fun a b h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim a b

variable (S : Submonoid ℤ)
open Classical in
def degree (n : ℕ) := if ((n+2 : ℕ) : ℤ) ∈ S then n+2 else 1

def down : J.{u} ⥤ ℕ where
  obj i := i.down
  map {i j} f := homOfLE (show i ≤ j from leOfHom f)

variable [Preadditive H.{u}]
def diagram (X : H.{u}) : J.{u} ⥤ H.{u} :=
  down ⋙ Functor.ofSequence (X := fun _ => X) (fun n => degree S n • 𝟙 X)

def Local (Y : H.{u}) : Prop :=
  ∀ n : ℕ, (n : ℤ) ∈ S → IsIso (n • 𝟙 Y)

def Inverts {X A : H.{u}} (i : X ⟶ A) : Prop :=
  ∃ c : Cocone (diagram S X), Tel _ c ∧
    ∃ e : c.pt ≅ A, c.ι.app ⟨0⟩ ≫ e.hom = i

def Universal {X A : H.{u}} (i : X ⟶ A) : Prop :=
  Local S A ∧ ∀ Y, Local S Y → Function.Bijective (fun f : A ⟶ Y => i ≫ f)

def basic : Prop :=
  (∀ X : H.{u}, ∃ A : H, ∃ i : X ⟶ A, Inverts S i) ∧
  ∀ {X A : H.{u}} (i : X ⟶ A), Inverts S i → Universal S i

def groups (R : Type) [CommRing R] : Prop :=
  ∀ j : ℤ, ∃ P : H.{u} ⥤ AddCommGrpCat.{u},
    Nonempty (L ⋙ P ≅ Sequential.stableGroupFunctor j) ∧
    (∀ {X A : H} (i : X ⟶ A), Inverts S i →
      ∃ e : (P.obj X ⊗[ℤ] R) ≃+ P.obj A, ∀ x, e (x ⊗ₜ[ℤ] 1) = P.map i x) ∧
    ∀ (Y : H), Local S Y → ∀ n : ℕ, (n : ℤ) ∈ S →
      Function.Bijective (fun x : P.obj Y => n • x)

def detection : Prop :=
  ∀ P : ℤ → H.{u} ⥤ AddCommGrpCat.{u},
    (∀ j, Nonempty (L ⋙ P j ≅ Sequential.stableGroupFunctor j)) →
    ∀ Y, (∀ j (n : ℕ), (n : ℤ) ∈ S →
      Function.Bijective (fun x : (P j).obj Y => n • x)) → Local S Y

abbrev O := orthWeak.{u}.Localization
abbrev smashBy [MonoidalCategory O.{u}] (e : O.{u} ≌ H.{u}) (Z : O.{u}) :=
  e.inverse ⋙ tensorLeft Z ⋙ e.functor

/-- Testing restriction against every Z via smash is the Yoneda criterion
for equivalence of derived function spectra, including their infinite loop spaces.
The last composite localizes both entries, swapping factors in between. -/
def smashing : Prop :=
  ∀ [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B)),
    (∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)) →
    weakEquivalences Sp.{u} = orthWeak → cofibrations Sp.{u} = cof orth →
    ∀ [MonoidalCategory O.{u}] [SymmetricCategory O.{u}]
      [(CofibrantObject.ι ⋙ orthQ.{u}).Monoidal]
      (e : O.{u} ≌ H.{u}),
      Nonempty (orthQ ⋙ e.functor ≅ OrthogonalSpec.restriction ⋙ L) →
      (∀ Z : O.{u}, (tensorLeft Z).IsLeftAdjoint) →
      ∀ {X A : H} (i : X ⟶ A), Inverts S i →
        (∀ Z, Inverts S ((smashBy e Z).map i) ∧ Universal S ((smashBy e Z).map i)) ∧
        ∀ {Y B : H} (k : Y ⟶ B), Inverts S k →
          Universal S ((smashBy e (e.inverse.obj Y)).map i ≫
            e.functor.map (β_ (e.inverse.obj Y) (e.inverse.obj A)).hom ≫
            (smashBy e (e.inverse.obj A)).map k)

def result : Prop :=
  ∀ [_p : Preadditive H.{u}],
    (∀ n, degree ℤ⁰ n = n+2) ∧
    (basic.{u} ℤ⁰ ∧ groups.{u} ℤ⁰ ℚ ∧ detection.{u} ℤ⁰ ∧ smashing.{u} ℤ⁰) ∧
    ∀ (q : ℕ) (hq : q.Prime), let T := away q hq
      basic.{u} T ∧ groups.{u} T (Localization T) ∧ detection.{u} T ∧ smashing.{u} T
end IndexGeometry.TOP05.LocalizationSpec
