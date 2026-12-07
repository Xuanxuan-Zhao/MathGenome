import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open _root_.SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.OrderedCechSource

variable {X : Scheme.{u}} {J : Type u} [LinearOrder J]

abbrev single (M : X.Modules) := (CochainComplex.singleFunctor X.Modules 0).obj M

/-- Postcomposition of a local linear map by the restriction of a global map. -/
def postcompose {M N N' : X.Modules} {V : X.Opens} (f : N ⟶ N')
    (g : HomOn M N V) : HomOn M N' V :=
  ⟨g.val ≫ Functor.whiskerLeft (Over.forget V).op f.mapPresheaf,
    fun W r s ↦ by
      change f.app _ (g.val.apply W (r • s)) = r • f.app _ (g.val.apply W s)
      rw [g.map_smul, f.app_smul]⟩

/-- Precomposition by the restriction of a global map. -/
def precompose {M M' N : X.Modules} {V : X.Opens} (f : M' ⟶ M)
    (g : HomOn M N V) : HomOn M' N V :=
  ⟨Functor.whiskerLeft (Over.forget V).op f.mapPresheaf ≫ g.val,
    fun W r s ↦ by
      change g.val.apply W (f.app _ (r • s)) = r • g.val.apply W (f.app _ s)
      rw [f.app_smul, g.map_smul]⟩

/-- The restriction of a global map, expressed in the local Hom presheaf. -/
def restrictMap {M N : X.Modules} (f : M ⟶ N) (V : X.Opens) : HomOn M N V :=
  ⟨Functor.whiskerLeft (Over.forget V).op f.mapPresheaf,
    fun _ r s ↦ f.app_smul r s⟩

/-- The augmented sheaf Čech chain of a coefficient M, specified by its
coproduct universal property. Its n-th term represents the product of
the local Hom functors over the increasing tuples. By extension by zero
this is the coproduct of the extensions of M restricted to those opens. -/
structure CechSource (U : J → X.Opens) (M : X.Modules) where
  chain : ChainComplex X.Modules ℕ
  localize (n : ℕ) (N : X.Modules) :
    (chain.X n ⟶ N) ≃+ (∀ t : Fin (n + 1) ↪o J, HomOn M N (tupleOpen U t))
  naturality (n : ℕ) {N N' : X.Modules} (f : N ⟶ N') (g : chain.X n ⟶ N)
      (t : Fin (n + 1) ↪o J) :
    localize n N' (g ≫ f) t = postcompose f (localize n N g t)
  boundary (n : ℕ) {N : X.Modules} (f : chain.X n ⟶ N) (t : Fin (n + 2) ↪o J) :
    localize (n + 1) N (chain.d (n + 1) n ≫ f) t =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (localize n N f (i.succAboveOrderEmb.trans t)).restrict
          (homOfLE (tupleOpen_le U t i.succAboveOrderEmb))
  augment : chain.extend ComplexShape.embeddingDownNat ⟶ single M
  quasiIso : QuasiIso augment
  augment_component (t : Fin 1 ↪o J) :
    localize 0 M (((chain.extendXIso ComplexShape.embeddingDownNat (by simp :
      ComplexShape.embeddingDownNat.f 0 = (0 : ℤ))).inv ≫ augment.f 0) ≫
        (singleObjXSelf (.up ℤ) 0 M).hom) t = restrictMap (𝟙 M) (tupleOpen U t)

/-- Extension by zero of the coefficient restricted to a tuple intersection. -/
abbrev extensionTerm (U : J → X.Opens) (M : X.Modules)
    (n : ℕ) (t : Fin (n + 1) ↪o J) : X.Modules :=
  let restriction := SheafOfModules.overFunctor.{u} X.ringCatSheaf (tupleOpen U t)
  restriction.leftAdjoint.obj (restriction.obj M)

set_option backward.isDefEq.respectTransparency false in
/-- The augmented resolution has the indicated coproduct terms, and its local
coordinates are the adjunctions applied to the actual coproduct inclusions. -/
def orderedSourceType : Prop :=
  ∀ {X : Scheme.{u}} {J : Type u} [LinearOrder J] [Fintype J]
      (U : J → X.Opens) (hU : (⨆ i, U i) = ⊤) (M : X.Modules),
    ∃ K : CechSource U M,
      ∃ e : ∀ n, (∐ extensionTerm U M n) ≅ K.chain.X n,
        ∀ (n : ℕ) (N : X.Modules) (f : K.chain.X n ⟶ N)
          (t : Fin (n + 1) ↪o J) (W : Over (tupleOpen U t)),
          (K.localize n N f t).val.app (op W) =
            ((PresheafOfModules.toPresheaf _).map
              (((Adjunction.ofIsRightAdjoint
                (SheafOfModules.overFunctor.{u} X.ringCatSheaf (tupleOpen U t))).homEquiv _ _
                  (Sigma.ι (extensionTerm U M n) t ≫ (e n).hom ≫ f)).val)).app (op W)

end Specs.SchemeFoundations.OrderedCechSource
