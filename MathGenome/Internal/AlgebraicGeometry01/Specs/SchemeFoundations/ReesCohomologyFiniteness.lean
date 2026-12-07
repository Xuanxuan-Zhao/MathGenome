import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperCohomologyFiniteness
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AcyclicPushforwardCohomology
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.TransferInstance

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry DirectSum

universe u

namespace Specs.SchemeFoundations.ReesCohomologyFiniteness

open CoherentModules (IsCoherent)
open _root_.SchemeFoundations.DerivedSchemeSections
open DerivedSchemeSections
open AcyclicPushforwardCohomology (rowEdgeValue)

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)
  (F : X.Modules)

/-- Sections of the structure sheaf induced by an element of the affine base. -/
def baseSection (U : X.Opens) : A ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ U le_top

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by an element of the affine base on a sheaf of modules. -/
def baseMul (a : A) : F ⟶ F where
  val :=
    { app := fun U => by
        letI : CommRing (X.ringCatSheaf.obj.obj U) :=
          inferInstanceAs (CommRing (X.presheaf.obj U))
        exact ModuleCat.ofHom
          (LinearMap.lsmul (X.ringCatSheaf.obj.obj U) (F.val.obj U)
            (baseSection f U.unop a))
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have h : baseSection f U.unop ≫ X.presheaf.map i = baseSection f V.unop := by
          simp [baseSection, Category.assoc]
        have h' := congrArg (fun k : A ⟶ Γ(X, V.unop) => k a) h
        have h'' := F.val.map_smul i (baseSection f U.unop a) x
        rw [CommRingCat.comp_apply] at h'
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          LinearMap.lsmul_apply]
        exact (h''.trans (congrArg (fun b : X.ringCatSheaf.obj.obj V =>
          b • (F.val.map i x : F.val.obj V)) h')).symm }

/-- The action map whose image is the product with the extended ideal power.
On a stalk the image consists of finite sums of multiples by elements of
the base ideal power, which generate its extension to the stalk ring. -/
def powerAction (m : ℕ) : (∐ fun _ : (I ^ m : Ideal A) => F) ⟶ F :=
  Sigma.desc (fun a : (I ^ m : Ideal A) => baseMul f F a.1)

/-- The sheaf \(I^m\mathcal F\), as a subobject of \(\mathcal F\). -/
abbrev power (m : ℕ) : X.Modules := image (powerAction f I F m)

abbrev powerι (m : ℕ) : power f I F m ⟶ F := image.ι (powerAction f I F m)

/-- A homogeneous element of the actual polynomial Rees ring. -/
def monomial (r : ℕ) (a : (I ^ r : Ideal A)) : reesAlgebra I :=
  ⟨Polynomial.monomial r a.1, reesAlgebra.monomial_mem.mpr a.2⟩

abbrev ring : CommRingCat.{u} := CommRingCat.of (reesAlgebra I)

abbrev ringMap : A ⟶ ring I :=
  CommRingCat.ofHom (algebraMap A (reesAlgebra I))

abbrev baseChange : Scheme.{u} := pullback f (Spec.map (ringMap I))

abbrev projection : baseChange f I ⟶ X := pullback.fst f (Spec.map (ringMap I))

abbrev structureMap : baseChange f I ⟶ Spec (ring I) :=
  pullback.snd f (Spec.map (ringMap I))

/-- Multiplication by an element of degree r, characterized inside the
original sheaf by ordinary multiplication by its coefficient. -/
structure Multiplication where
  map (r m : ℕ) (a : (I ^ r : Ideal A)) : power f I F m ⟶ power f I F (r + m)
  factors (r m : ℕ) (a : (I ^ r : Ideal A)) :
    map r m a ≫ powerι f I F (r + m) = powerι f I F m ≫ baseMul f F a.1

def multiplicationType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)
    (F : X.Modules), Nonempty (Multiplication f I F)

/-- Data for the coherent quotient on the Rees base change. The adjoint of
the quotient is the degree-zero inclusion, composed with multiplication by
the unit in degree zero. The summands give the actual coproduct on X. -/
structure ReesSheaf (μ : Multiplication f I F) where
  obj : (baseChange f I).Modules
  coherent : IsCoherent obj
  quotient : (Scheme.Modules.pullback (projection f I)).obj F ⟶ obj
  quotient_epi : Epi quotient
  ι (m : ℕ) : power f I F m ⟶ (Scheme.Modules.pushforward (projection f I)).obj obj
  directSum : IsColimit (Cofan.mk _ ι)
  degreeZero :
    (Scheme.Modules.pullbackPushforwardAdjunction (projection f I)).homEquiv F obj quotient =
      Sigma.ι (fun _ : (I ^ 0 : Ideal A) => F) (⟨1, by simp⟩) ≫
        factorThruImage (powerAction f I F 0) ≫ ι 0
  homogeneous (r m : ℕ) (a : (I ^ r : Ideal A)) :
    ι m ≫ (Scheme.Modules.pushforward (projection f I)).map
      (baseMul (structureMap f I) obj (monomial I r a)) = μ.map r m a ≫ ι (r + m)

def reesSheafType : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] (I : Ideal A) (F : X.Modules),
    IsCoherent F → ∀ μ : Multiplication f I F, Nonempty (ReesSheaf f I F μ)

abbrev cohomologyPiece (q m : ℕ) : ModuleCat.{u} A :=
  (baseCohomologyValue f ⊤ q).obj (power f I F m)

abbrev gradedCohomology (q : ℕ) : Type u :=
  ⨁ m : ℕ, cohomologyPiece f I F q m

abbrev reesCohomology {μ : Multiplication f I F} (G : ReesSheaf f I F μ)
    (q : ℕ) : ModuleCat.{u} (ring I) :=
  (baseCohomologyValue (structureMap f I) ((projection f I) ⁻¹ᵁ ⊤) q).obj G.obj

/-- The finite Rees module, with the comparison induced by the coproduct
inclusions and the Leray edge of the affine projection. The Rees action
is transported from the target and verified on all homogeneous elements. -/
def finiteCohomologyType : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] (I : Ideal A) (F : X.Modules),
    IsCoherent F → ∀ (μ : Multiplication f I F) (G : ReesSheaf f I F μ) (q : ℕ),
    ∃ L, ∃ e : gradedCohomology f I F q ≃+ reesCohomology f I F G q,
      (∀ (m : ℕ) (x : cohomologyPiece f I F q m),
        e (DirectSum.of (fun m => cohomologyPiece f I F q m) m x) =
          ((rowEdgeValue (projection f I) ⊤ L q).app G.obj).hom
            (((cohomologyValue (⊤ : X.Opens) q).map (G.ι m)).hom x)) ∧
      letI := e.module (ring I)
      Module.Finite (ring I) (gradedCohomology f I F q) ∧
        ∀ (r m : ℕ) (a : (I ^ r : Ideal A)) (x : cohomologyPiece f I F q m),
          monomial I r a • DirectSum.of (fun m => cohomologyPiece f I F q m) m x =
            DirectSum.of (fun m => cohomologyPiece f I F q m) (r + m)
              (((baseCohomologyValue f ⊤ q).map (μ.map r m a)).hom x)

end Specs.SchemeFoundations.ReesCohomologyFiniteness
