import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.QuillenLocalization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.ModuleSerreQuotient
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.PrincipalTorsionDevissage
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.RegularNoetherianModules
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.ShortResolutionComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ModuleGZero
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! D05 on small exact models of finite right modules. -/

open CategoryTheory CategoryTheory.Limits
open scoped Topology unitInterval

noncomputable section

universe u

namespace KTheoryFoundations.Specs.D05Localized

open C02SmallModels C04 D04Serre D04Marked D04 TopologyModelSpec
open D05Principal (QuotientRing)
open P202Specs.Topology (HasHomotopyInverse)

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev moduleModel (R : Type u) [Ring R] := moduleComparison.{u, 0} R

abbrev projectiveModel (R : Type u) [Ring R] := projectiveComparison.{u, 0} R

abbrev projectiveInclusion (R : Type u) [Ring R] :
    SmallFiniteProjective R ⥤ SmallFiniteModule R := (projectiveProperty R).ι

abbrev torsionProperty (R : Type u) [CommRing R] (S : Submonoid R) :
    ObjectProperty (SmallFiniteModule R) :=
  (D05Torsion.torsionPropertyValue R S).inverseImage (moduleModel R)

abbrev torsionModel {R : Type u} [CommRing R] (S : Submonoid R) :
    subcategory (torsionProperty R S) ⥤ D05Torsion.torsionCategoryValue.{u,u} R S :=
  (D05Torsion.torsionPropertyValue R S).lift
    (D04Serre.inclusion (torsionProperty R S) ⋙ moduleModel R) (fun X => X.property)

/-- The quotient itself can serve as the small exact model for the localized ring.
The realization identifies its projection with localization of right modules. -/
structure ModuleSequence {R : Type u} [CommRing R]
    [ab : Abelian (SmallFiniteModule R)] (S : Submonoid R)
    [h : (torsionProperty R S).IsSerreClass]
    [b : @HasFiniteBiproducts (subcategory (torsionProperty R S)) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (@Preadditive.fullSubcategory _ _ ab.toPreadditive (torsionProperty R S)))] where
  serre : @SerreModel _ _ ab (torsionProperty R S) h b
  torsion_equivalence : (torsionModel S).IsEquivalence
  torsion_exact : PreservesFiniteLimits (torsionModel S) ∧
    PreservesFiniteColimits (torsionModel S)
  localized : quotient (torsionProperty R S) ≌ D05Torsion.FiniteModules.{u,u} (Localization S)
  localized_exact : PreservesFiniteLimits localized.functor ∧
    PreservesFiniteColimits localized.functor ∧ PreservesFiniteLimits localized.inverse ∧
    PreservesFiniteColimits localized.inverse
  localization_iso : quotientFunctor (torsionProperty R S) ⋙ localized.functor ≅
    moduleModel R ⋙ D05Torsion.localizationValue R S

/-- The inclusion and localization have the specified Q-space homotopy fiber sequence. -/
def LocalizationSequence : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (S : Submonoid R),
    ∃ ab : Abelian (SmallFiniteModule R),
      letI := ab
      letI := ab.toPreadditive
      ∃ h : (torsionProperty R S).IsSerreClass,
        letI := h
        ∃ b : HasFiniteBiproducts (subcategory (torsionProperty R S)),
          letI := b
          Nonempty (ModuleSequence S)

/-- For a principal multiplicative set the fiber term is the G-space of the
quotient ring, with composite given by restriction of scalars. -/
def PrincipalSequence : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (s : R),
    ∃ ab : Abelian (SmallFiniteModule R),
      letI := ab
      letI := ab.toPreadditive
      ∃ h : (torsionProperty R (Submonoid.powers s)).IsSerreClass,
        letI := h
        ∃ b : HasFiniteBiproducts (subcategory (torsionProperty R (Submonoid.powers s))),
          letI := b
          ∃ (M : ModuleSequence (Submonoid.powers s))
            (ab' : Abelian (SmallFiniteModule (QuotientRing s))),
            letI := ab'
            letI := ab'.toPreadditive
            letI : HasFiniteBiproducts (SmallFiniteModule (QuotientRing s)) :=
              Abelian.hasFiniteBiproducts
            ∃ (A : ExactStructureData (SmallFiniteModule (QuotientRing s)))
              (F : SmallFiniteModule (QuotientRing s) ⥤ subcategory (torsionProperty R (Submonoid.powers s))),
              Usual A ∧
              Nonempty (F ⋙ D04Serre.inclusion (torsionProperty R (Submonoid.powers s)) ⋙
                D05Principal.realizeSmallModule R ≅
                D05Principal.realizeSmallModule (QuotientRing s) ⋙ D05Principal.ambientRestriction s) ∧
              ∃ (hF : C01.isExactFunctorValue A M.serre.sub F)
                (hFI : C01.isExactFunctorValue A M.serre.ambient
                  (F ⋙ D04Serre.inclusion (torsionProperty R (Submonoid.powers s))))
                (f : ExactMaps hF) (g : ExactMaps hFI),
                HasHomotopyInverse f.space.map ∧
                IsWeakEquivalence (M.serre.data.comparison.comp f.space).map ∧
                g.space.map.HomotopicRel
                  ((fiberProjection M.serre.proj.space.map (KBasepoint M.serre.quot)).comp
                    (M.serre.data.comparison.comp f.space).map) {KBasepoint A}

/-- The ambient finite-projective-resolution hypothesis, using finite right
modules and their usual short exact sequences. -/
def HasFiniteProjectiveResolutions (R : Type u) [Ring R] : Prop :=
  ∀ [HasFiniteBiproducts (D05Torsion.FiniteModules.{u,u} R)]
    (A : ExactStructureData (D05Torsion.FiniteModules.{u,u} R)),
    (∀ S : ShortComplex (D05Torsion.FiniteModules.{u,u} R),
      A.IsConflation S ↔ (S.map (C02Modules.inclusionValue R)).ShortExact) →
    ∀ M : D05Torsion.FiniteModules.{u,u} R,
      D02Def.hasFiniteAdmissibleResolutionValue A (fun X => IsFiniteProjective R X.obj) M

/-- The comparison uses the actual inclusion, with the split exact structure on
finite projectives inherited from the usual structure on finite modules. -/
structure Comparison (R : Type u) [Ring R] [HasFiniteBiproducts (SmallFiniteModule R)]
    [HasFiniteBiproducts (SmallFiniteProjective R)] where
  projectives : ExactStructureData (SmallFiniteProjective R)
  modules : ExactStructureData (SmallFiniteModule R)
  split : ∀ T : ShortComplex (SmallFiniteProjective R),
    projectives.IsConflation T ↔ Nonempty T.Splitting
  usual : Usual modules
  inclusion_exact : C01.isExactFunctorValue projectives modules (projectiveInclusion R)
  inherited : D02Short.ReflectsConflations inclusion_exact
  inclusion_maps : ExactMaps inclusion_exact
  equivalence : HasHomotopyInverse inclusion_maps.space.map
  groups : ∀ n, Function.Bijective (inclusion_maps.group n)

/-- The two comparison maps for a regular ring and its localization form the
base-change square of Q-spaces. -/
def RegularComparison : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularRing R] (S : Submonoid R),
    ∃ (bM : HasFiniteBiproducts (SmallFiniteModule R))
      (bM' : HasFiniteBiproducts (SmallFiniteModule (Localization S)))
      (b : HasFiniteBiproducts (SmallFiniteProjective R))
      (b' : HasFiniteBiproducts (SmallFiniteProjective (Localization S))),
      letI := bM
      letI := bM'
      letI := b
      letI := b'
      ∃ (M : Comparison R) (N : Comparison (Localization S))
        (L : SmallFiniteModule R ⥤ SmallFiniteModule (Localization S))
        (P : SmallFiniteProjective R ⥤ SmallFiniteProjective (Localization S)),
        Nonempty (L ⋙ moduleModel (Localization S) ≅
          moduleModel R ⋙ D05Torsion.localizationValue R S) ∧
        Nonempty (projectiveInclusion R ⋙ L ≅ P ⋙ projectiveInclusion (Localization S)) ∧
        ∃ (hL : C01.isExactFunctorValue M.modules N.modules L)
          (hP : C01.isExactFunctorValue M.projectives N.projectives P)
          (l : ExactMaps hL) (p : ExactMaps hP),
          (l.space.map.comp M.inclusion_maps.space.map).HomotopicRel
            (N.inclusion_maps.space.map.comp p.space.map) {KBasepoint M.projectives}

/-- The quotient-ring comparison has its own resolution hypothesis, independently
of regularity of the original ring. -/
def QuotientComparison : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (s : R),
    HasFiniteProjectiveResolutions (QuotientRing s) →
    ∃ (bM : HasFiniteBiproducts (SmallFiniteModule (QuotientRing s)))
      (b : HasFiniteBiproducts (SmallFiniteProjective (QuotientRing s))),
      letI := bM
      letI := b
      Nonempty (Comparison (QuotientRing s))

section DegreeZero

attribute [local instance] C03.categoryValue

/-- The class of the object edge followed by the reverse zero-middle edge
in the Quillen nerve. -/
def RepresentsObject {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (X : E) (a : KGroup A 0) : Prop :=
  ∃ p q : Path (zeroVertex A) (classifyingVertex (⟨X⟩ : QuillenObject A)),
    (∀ t : I, p t = edgePathMap (nerve.edgeMk (objectArrow A ⟨X⟩)) (ULift.up t)) ∧
    (∀ t : I, q t = edgePathMap (nerve.edgeMk (treeArrow A ⟨X⟩)) (ULift.up t)) ∧
    piOneIso (zeroVertex A) a =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm))

/-- The degree-zero Q-space comparison is the map on the algebraic classes of
finite projectives and finite modules used in A07. -/
def DegreeZeroComparison : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    [HasFiniteBiproducts (SmallFiniteProjective R)]
    [HasFiniteBiproducts (SmallFiniteModule R)]
    (A : ExactStructureData (SmallFiniteProjective R))
    (B : ExactStructureData (SmallFiniteModule R)),
    (∀ T : ShortComplex (SmallFiniteProjective R), A.IsConflation T ↔ Nonempty T.Splitting) →
    Usual B →
    ∀ (h : C01.isExactFunctorValue A B (projectiveInclusion R)) (M : ExactMaps h),
      ∃ (k : Multiplicative (KZero R) ≃* KGroup A 0)
        (g : Multiplicative (A07.gZeroValue.{u,u} R) ≃* KGroup B 0),
        (∀ X : SmallFiniteProjective R, RepresentsObject A X
          (k (Multiplicative.ofAdd (KZero.of ((projectiveModel R).obj X))))) ∧
        (∀ X : SmallFiniteModule R, RepresentsObject B X
          (g (Multiplicative.ofAdd (A07.ofValue ((moduleModel R).obj X))))) ∧
        ∀ x : Multiplicative (KZero R),
          M.group 0 (k x) = g (Multiplicative.ofAdd (A07.comparisonValue.{u,u} R x.toAdd))

end DegreeZero

end KTheoryFoundations.Specs.D05Localized
