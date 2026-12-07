import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Noetherian.Basic

open CategoryTheory Limits
open scoped TensorProduct ChangeOfRings

namespace SchemeFoundations.LocalMinimalFreeComplex

universe u v

abbrev Complex (R : Type u) [CommRing R] := CochainComplex (ModuleCat.{max u v} R) ℤ

noncomputable section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

instance extendScalarsAdditive (f : R →+* S) :
    (ModuleCat.extendScalars.{u, v, max u v} f).Additive where
  map_add {M N} a b := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change ((1 : S) ⊗ₜ[R,f] (a m + b m)) = ((1 : S) ⊗ₜ[R,f] (a m)) +
      ((1 : S) ⊗ₜ[R,f] (b m))
    let _ : Module R S := Module.compHom S f
    exact TensorProduct.tmul_add _ _ _

/-- Termwise tensor product along the given ring map. -/
abbrev tensorFunctor (f : R →+* S) :
    CochainComplex (ModuleCat.{max u v} R) ℤ ⥤ CochainComplex (ModuleCat.{max u v} S) ℤ :=
  (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)

/-- The canonical cohomology comparison. The adjunction unit sends each cycle to
its tensor with one. Restriction of scalars preserves its cohomology class. -/
def comparison (f : R →+* S) (K : Complex.{u,v} R) (j : ℤ) :
    (ModuleCat.extendScalars f).obj (K.homology j) ⟶ ((tensorFunctor f).obj K).homology j :=
  let adj := ModuleCat.extendRestrictScalarsAdj.{max u v,u,v} f
  let T := ((tensorFunctor f).obj K).sc j
  let η : K.sc j ⟶ T.map (ModuleCat.restrictScalars f) :=
    (K.sc j).mapNatTrans (F := 𝟭 _) (G := ModuleCat.extendScalars f ⋙
      ModuleCat.restrictScalars f) adj.unit
  (adj.homEquiv _ _).symm
    (ShortComplex.homologyMap η ≫
      (T.mapHomologyIso (ModuleCat.restrictScalars f)).hom)

def Bounded {A : Type u} [CommRing A] (K : Complex.{u,v} A) : Prop :=
  ∃ lo hi : ℤ, ∀ j, j < lo ∨ hi < j → IsZero (K.X j)

def FiniteProjective {A : Type u} [CommRing A] (K : Complex.{u,v} A) : Prop :=
  ∀ j, Module.Finite A (K.X j) ∧ Module.Projective A (K.X j)

def FiniteFree {A : Type u} [CommRing A] (K : Complex.{u,v} A) : Prop :=
  ∀ j, Module.Finite A (K.X j) ∧ Module.Free A (K.X j)

/-- The cohomology comparisons form a natural transformation in the complex. -/
def ComparisonNatural : Prop :=
  ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) {K L : Complex.{u,v} R} (g : K ⟶ L) (j : ℤ),
    (ModuleCat.extendScalars f).map (HomologicalComplex.homologyMap g j) ≫ comparison f L j =
      comparison f K j ≫ HomologicalComplex.homologyMap ((tensorFunctor f).map g) j

def Minimal {A : Type u} {k : Type v} [CommRing A] [Field k]
    (f : A →+* k) (K : Complex.{u,v} A) : Prop :=
  ∀ i j, ((tensorFunctor f).obj K).d i j = 0

/-- A homotopy equivalence over the principal open gives the same cohomology
over that open and after every further scalar extension. -/
def ExistsMinimalModel : Prop :=
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (K : CochainComplex (ModuleCat.{u} A) ℤ),
    Bounded K → FiniteProjective K →
    ∃ (a : A) (_ : a ∉ p) (B : Type u) (_ : CommRing B) (_ : Algebra A B),
      IsLocalization.Away a B ∧
      ∃ (ρ : B →+* Localization.AtPrime p)
        (_ : ρ.comp (algebraMap A B) = algebraMap A (Localization.AtPrime p))
        (L : CochainComplex (ModuleCat.{u} B) ℤ),
        Bounded L ∧ FiniteFree L ∧
        Minimal ((IsLocalRing.residue (Localization.AtPrime p)).comp ρ) L ∧
        Nonempty (HomotopyEquiv ((tensorFunctor (algebraMap A B)).obj K) L)

variable (A : Type u) [CommRing A] [IsLocalRing A]

def SurjectivityCriterionAt : Prop :=
  ∀ (K : CochainComplex (ModuleCat.{u} A) ℤ),
    FiniteFree K → Minimal (IsLocalRing.residue A) K → ∀ j : ℤ,
      Function.Surjective (comparison (IsLocalRing.residue A) K j) ↔ K.d j (j + 1) = 0

def FreenessCriterionAt : Prop :=
  ∀ (K : CochainComplex (ModuleCat.{u} A) ℤ),
    FiniteFree K → Minimal (IsLocalRing.residue A) K → ∀ j : ℤ,
      Function.Surjective (comparison (IsLocalRing.residue A) K j) →
      (Module.Free A (K.homology j) ↔ K.d (j - 1) j = 0)

def NegativeVanishingAt : Prop :=
  ∀ (K : CochainComplex (ModuleCat.{u} A) ℤ),
    FiniteFree K → Minimal (IsLocalRing.residue A) K →
    (∀ j : ℤ, j < 0 → IsZero (((tensorFunctor (IsLocalRing.residue A)).obj K).homology j)) →
    ∀ j : ℤ, j < 0 → IsZero (K.X j)

def SurjectivityCriterion : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R], SurjectivityCriterionAt R

def FreenessCriterion : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R], FreenessCriterionAt R

def NegativeVanishing : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R], NegativeVanishingAt R

end

end SchemeFoundations.LocalMinimalFreeComplex
