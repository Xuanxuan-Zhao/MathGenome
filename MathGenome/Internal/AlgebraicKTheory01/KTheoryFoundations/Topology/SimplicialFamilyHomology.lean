import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialFamilyHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import Batteries.Tactic.OpenPrivate

/-! The normalized homology of a disjoint family of simplicial sets. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial DirectSum

universe u r

namespace KTheoryFoundations.SimplicialFamilyHomology

abbrev disjointUnion := @SimplicialFamilyHomologySpec.disjointUnion
abbrev inclusion := @SimplicialFamilyHomologySpec.inclusion
abbrev disjointUnionMap := @SimplicialFamilyHomologySpec.disjointUnionMap
abbrev homologyComparison := @SimplicialFamilyHomologySpec.homologyComparison.{u,r}
abbrev finsuppComparison := @SimplicialFamilyHomologySpec.finsuppComparison.{u,r}

@[reassoc (attr := simp)]
theorem inclusion_disjointUnionMap {I J : Type u} {X : I → SSet.{u}} {Y : J → SSet.{u}}
    (a : I → J) (f : ∀ i, X i ⟶ Y (a i)) (i : I) :
    inclusion X i ≫ disjointUnionMap a f = f i ≫ inclusion Y (a i) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The cofan of the degreewise disjoint union is colimiting. -/
def disjointUnionIsColimit {I : Type u} (X : I → SSet.{u}) :
    IsColimit (Cofan.mk (disjointUnion X) (inclusion X)) := by
  apply evaluationJointlyReflectsColimits
  intro n
  let E := (evaluation _ (Type u)).obj n
  apply (isColimitMapCoconeCofanMkEquiv E X (inclusion X)).symm.toFun
  apply Classical.choice
  apply (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mpr
  exact Function.bijective_id

variable {R : Type r} [CommRing R]

attribute [local instance] Classical.decEq

set_option quotPrecheck false

local notation "H[" A "," q "]" => (SimplicialHomologySpec.simplicialHomology R q).obj A

open private normalized_preservesColimits from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology

/-- The homology inclusions themselves form a coproduct cofan. -/
def homologyIsColimit {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ) :
    IsColimit (Cofan.mk (H[A, q].obj (disjointUnion X))
      (fun i => H[A, q].map (inclusion X i))) := by
  letI : HasExactColimitsOfShape (Discrete I) (ModuleCat.{u} R) :=
    P202.OrdinaryHomologyAxioms.moduleExactCoproducts (I := I) (R := R)
  let N := (SimplicialHomologySpec.normalizedChains R).obj A
  letI : PreservesColimits N := normalized_preservesColimits A
  apply (isColimitMapCoconeCofanMkEquiv H[A, q] X (inclusion X)).toFun
  exact P202.OrdinaryHomologyAxioms.complexHomologyIsColimit _ _
    (isColimitOfPreserves N (disjointUnionIsColimit X)) q

theorem homologyComparisonIsIso : SimplicialFamilyHomologySpec.homologyComparisonIsIso.{u,r}
    (R := R) := by
  intro I X A q
  let c := ModuleCat.coproductCoconeIsColimit (fun i => H[A, q].obj (X i))
  change IsIso (c.coconePointUniqueUpToIso (homologyIsColimit X A q)).hom
  infer_instance

/-- The isomorphism from the direct sum to homology, in the direction of the
homology maps of the inclusions. -/
def homologyIso {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ) :
    ModuleCat.of R (⨁ i, H[A, q].obj (X i)) ≅ H[A, q].obj (disjointUnion X) :=
  letI := homologyComparisonIsIso X A q
  asIso (homologyComparison X A q)

@[simp]
theorem homologyIso_hom {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ) :
    (homologyIso X A q).hom = homologyComparison X A q :=
  rfl

@[reassoc (attr := simp)]
theorem lof_homologyComparison {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R)
    (q : ℕ) (i : I) :
    ModuleCat.ofHom (DirectSum.lof R I (fun k => H[A, q].obj (X k)) i) ≫
      homologyComparison X A q = H[A, q].map (inclusion X i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact DirectSum.toModule_lof (M := fun k => H[A, q].obj (X k))
    (N := H[A, q].obj (disjointUnion X))
    (φ := fun k => (H[A, q].map (inclusion X k)).hom) R i x

theorem homologyMapOnSummand : SimplicialFamilyHomologySpec.homologyMapOnSummand.{u,r}
    (R := R) := by
  intro I J X Y a f A q i
  calc
    _ = H[A, q].map (inclusion X i) ≫ H[A, q].map (disjointUnionMap a f) :=
      lof_homologyComparison_assoc X A q i _
    _ = H[A, q].map (f i) ≫ H[A, q].map (inclusion Y (a i)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, inclusion_disjointUnionMap]
    _ = _ := congrArg (fun g => H[A, q].map (f i) ≫ g)
      (lof_homologyComparison Y A q (a i)).symm

theorem finsuppComparisonIsIso : SimplicialFamilyHomologySpec.finsuppComparisonIsIso.{u,r}
    (R := R) := by
  intro I X A q B e
  let c := ModuleCat.finsuppCoconeIsColimit R B I
  let d := Cofan.mk (H[A, q].obj (disjointUnion X)) (fun i => H[A, q].map (inclusion X i))
  let E : Discrete.functor (fun _ : I => B) ≅
      Discrete.functor (fun i => H[A, q].obj (X i)) := Discrete.natIso fun i => e i.as
  let h := (IsColimit.precomposeHomEquiv E d).symm (homologyIsColimit X A q)
  change IsIso (c.coconePointUniqueUpToIso h).hom
  infer_instance

/-- The isomorphism in finite-support coordinates. -/
def finsuppIso {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ)
    (B : ModuleCat.{u} R) (e : ∀ i, B ≅ H[A, q].obj (X i)) :
    ModuleCat.of R (I →₀ B) ≅ H[A, q].obj (disjointUnion X) :=
  letI := finsuppComparisonIsIso X A q B e
  asIso (finsuppComparison X A q B e)

@[simp]
theorem finsuppIso_hom {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ)
    (B : ModuleCat.{u} R) (e : ∀ i, B ≅ H[A, q].obj (X i)) :
    (finsuppIso X A q B e).hom = finsuppComparison X A q B e :=
  rfl

@[simp]
theorem finsuppComparison_single {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R)
    (q : ℕ) (B : ModuleCat.{u} R) (e : ∀ i, B ≅ H[A, q].obj (X i)) (i : I) (b : B) :
    finsuppComparison X A q B e (Finsupp.single i b) =
      ((e i).hom ≫ H[A, q].map (inclusion X i)) b :=
  Finsupp.lsum_single (N := H[A, q].obj (disjointUnion X)) R
    (fun k => ((e k).hom ≫ H[A, q].map (inclusion X k)).hom) i b

theorem homologyMapOnSingleton : SimplicialFamilyHomologySpec.homologyMapOnSingleton.{u,r}
    (R := R) := by
  intro I J X Y a f A q B C e e' i b
  rw [finsuppComparison_single, finsuppComparison_single]
  have h : ((e i).hom ≫ H[A, q].map (inclusion X i)) ≫ H[A, q].map (disjointUnionMap a f) =
      ((e i).hom ≫ H[A, q].map (f i) ≫ (e' (a i)).inv) ≫
        ((e' (a i)).hom ≫ H[A, q].map (inclusion Y (a i))) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
      inclusion_disjointUnionMap]
  exact ConcreteCategory.congr_hom h b

end KTheoryFoundations.SimplicialFamilyHomology
