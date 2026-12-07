import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedSubschemes
import Mathlib.RingTheory.Polynomial.Ideal

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Specs.SchemeFoundations.ReducedClosedSubschemes

noncomputable section

def reducedClosedSubschemeType :=
  ∀ (X : Scheme.{u}), Closeds X → Scheme.{u}

/-- The closed set with its reduced induced scheme structure. -/
def reducedClosedSubscheme : reducedClosedSubschemeType.{u} :=
  fun _ W => (Scheme.IdealSheafData.vanishingIdeal W).subscheme

def reducedClosedImmersionType :=
  ∀ (X : Scheme.{u}) (W : Closeds X), reducedClosedSubscheme X W ⟶ X

def reducedClosedImmersion : reducedClosedImmersionType.{u} :=
  fun _ W => (Scheme.IdealSheafData.vanishingIdeal W).subschemeι

def reductionType := Scheme.{u} → Scheme.{u}

/-- The reduction of a scheme is the closed subscheme of its nilradical. -/
def reduction : reductionType.{u} := fun X => X.nilradical.subscheme

def reductionιType := ∀ X : Scheme.{u}, reduction X ⟶ X

def reductionι : reductionιType.{u} := fun X => X.nilradical.subschemeι

def isReduced_iff_stalks : Prop :=
  ∀ X : Scheme.{u}, IsReduced X ↔ ∀ x : X, _root_.IsReduced (X.presheaf.stalk x)

def isReduced_iff_affine_sections : Prop :=
  ∀ X : Scheme.{u}, IsReduced X ↔ ∀ U : X.affineOpens, _root_.IsReduced Γ(X, U)

def vanishingIdeal_on_affine : Prop :=
  ∀ {X : Scheme.{u}} (W : Closeds X) (U : X.affineOpens) (I : Ideal Γ(X, U)),
    U.2.fromSpec ⁻¹' (W : Set X) = PrimeSpectrum.zeroLocus (I : Set Γ(X, U)) →
    (Scheme.IdealSheafData.vanishingIdeal W).ideal U = I.radical

/-- Each chart ideal restricts on a principal open by extension along the localization map. -/
def vanishingIdeal_on_basic_open : Prop :=
  ∀ {X : Scheme.{u}} (W : Closeds X) (U : X.affineOpens) (s : Γ(X, U)),
    ((Scheme.IdealSheafData.vanishingIdeal W).ideal U).map
        (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom =
      (Scheme.IdealSheafData.vanishingIdeal W).ideal (X.affineBasicOpen s)

/-- The canonical immersion has the prescribed point image and affine quotient charts. -/
def reduced_closed_structure : Prop :=
  ∀ (X : Scheme.{u}) (W : Closeds X),
    IsReduced (reducedClosedSubscheme X W) ∧ IsClosedImmersion (reducedClosedImmersion X W) ∧
    Set.range (reducedClosedImmersion X W) = (W : Set X) ∧
    ∀ U : X.affineOpens, ClosedSubschemes.HasQuotientChart (reducedClosedImmersion X W) U
      ((Scheme.IdealSheafData.vanishingIdeal W).ideal U)

/-- The unique isomorphism from any reduced closed structure with the same image. -/
def reduced_closed_structure_unique : Prop :=
  ∀ {Z X : Scheme.{u}} (W : Closeds X) (i : Z ⟶ X) [IsClosedImmersion i] [IsReduced Z],
    Set.range i = (W : Set X) →
    ∃! e : Z ≅ reducedClosedSubscheme X W, e.hom ≫ reducedClosedImmersion X W = i

def reduction_properties : Prop :=
  ∀ X : Scheme.{u}, IsReduced (reduction X) ∧ IsClosedImmersion (reductionι X) ∧
    ∃ e : reduction X ≃ₜ X, ∀ x : reduction X, e x = reductionι X x

def reduction_universal : Prop :=
  ∀ {Y X : Scheme.{u}} [IsReduced Y] (f : Y ⟶ X),
    ∃! g : Y ⟶ reduction X, g ≫ reductionι X = f

/-- The literal polynomial quotient by the square of the variable. -/
abbrev DualNumbers (k : Type u) [Field k] :=
  Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 2}

abbrev epsilon (k : Type u) [Field k] : DualNumbers k :=
  Ideal.Quotient.mk _ Polynomial.X

def dual_numbers_example : Prop :=
  ∀ (k : Type u) [Field k],
    (∃! _p : Spec (CommRingCat.of (DualNumbers k)), True) ∧
    Nonempty (Spec (CommRingCat.of (DualNumbers k)) ≃ₜ Spec (CommRingCat.of k)) ∧
    epsilon k ≠ 0 ∧ epsilon k ^ 2 = 0 ∧
    ¬ Nonempty (Γ(Spec (CommRingCat.of (DualNumbers k)), ⊤) ≃+*
      Γ(Spec (CommRingCat.of k), ⊤))

end

end Specs.SchemeFoundations.ReducedClosedSubschemes
