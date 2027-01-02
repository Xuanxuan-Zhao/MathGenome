import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Quillen

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.OrthogonalComparison
open LevelSpec OrthogonalSpec StableModelSpec IndexGeometry.TOP05.Sequential QuillenSpec
open Enriched LevelModel
universe u

local instance : HasColimitsOfSize.{u,u} Seq.{u} := seqColimits

theorem cofibrantTarget {X Y : Seq.{u}} {f : X ⟶ Y}
    (hx : cofibrant X) (hf : cof seq f) : cofibrant Y := by
  obtain ⟨Z,hz,i,hi⟩ := hx
  exact ⟨Z,hz,i ≫ f,(fib seq ⊓ weak seq).llp.comp_mem _ _ hi hf⟩

theorem colimits : cofibrantColimits.{u} := by
  constructor
  · intro A B C D i j g h sq ha hi hj
    exact cofibrantTarget (f := g) (cofibrantTarget (f := i) ha hi)
      (MorphismProperty.of_isPushout (P := (fib seq ⊓ weak seq).llp) sq hj)
  intro I F c hc hf
  refine ⟨_,⟨initialIsInitial⟩,initial.to c.pt,?_⟩
  intro X Y p hp
  constructor
  intro a b sq
  have lifts (i : Discrete I) : ∃ l : F.obj i ⟶ X, l ≫ p = c.ι.app i ≫ b := by
    obtain ⟨Z,⟨hz⟩,j,hj⟩ := hf i
    have := hj p hp
    have s : CommSq (hz.to X) j p (c.ι.app i ≫ b) := ⟨hz.hom_ext _ _⟩
    exact ⟨s.lift,s.fac_right⟩
  let t : Cocone F := ⟨X,Discrete.natTrans fun i => (lifts i).choose⟩
  refine ⟨⟨⟨hc.desc t,initialIsInitial.hom_ext _ _,?_⟩⟩⟩
  apply hc.hom_ext
  intro i
  rw [← Category.assoc,hc.fac]
  exact (lifts i).choose_spec

def factor : MorphismProperty.FunctorialFactorizationData (cof seq.{u}) (fib seq ⊓ weak seq) := by
  apply Nonempty.some
  obtain ⟨G,J,h,_⟩ := LevelModel.both.{u}.1.2.2.2.1
  exact ⟨h.2.1.nonempty_functorialFactorizationData.some.ofLE (cellsLift h) le_rfl⟩

theorem legResolution : resolveLegs.{u} := by
  intro A B f ha
  let d := factor.factorizationData f
  exact ⟨d.Z,d.i,d.p,d.hi,cofibrantTarget ha d.hi,
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      d.p.hom d.hp.2,d.fac⟩

def initialArrows : Seq.{u} ⥤ Arrow Seq.{u} where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initialIsInitial.hom_ext _ _)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> simp

def replacement : Seq.{u} ⥤ Seq.{u} := initialArrows ⋙ factor.Z

def projection : replacement.{u} ⟶ 𝟭 _ :=
  Functor.whiskerLeft initialArrows factor.p

theorem replaced (X : Seq.{u}) :
    cofibrant (replacement.obj X) ∧ stableEquivalences (projection.app X) :=
  ⟨⟨_,⟨initialIsInitial⟩,factor.i.app (initialArrows.obj X),factor.hi _⟩,
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      (projection.app X).hom (factor.hp (initialArrows.obj X)).2⟩

local instance : stableEquivalences.{u}.HasTwoOutOfThreeProperty :=
  StableModel.stableTwo (𝟭 Seq.{u})

local instance : prolongFunctor.{u}.IsLeftAdjoint := kanAdjunction.isLeftAdjoint

theorem prolongWeak {A B : Seq.{u}} (f : A ⟶ B) (ha : cofibrant A) (hb : cofibrant B)
    (hf : stableEquivalences f) : orthWeak (prolongFunctor.map f) := by
  apply stableEquivalences.of_precomp (kanAdjunction.unit.app A)
    ((prolongFunctor ⋙ restriction).map f) (Quillen.unitStable A ha)
  rw [← kanAdjunction.unit.naturality f]
  exact stableEquivalences.comp_mem f _ hf (Quillen.unitStable B hb)

theorem models : preservesModels prolongFunctor.{u} := by
  refine ⟨?_,fun i hi => (Quillen.quillen i hi).1,prolongWeak,
    fun sq => sq.map prolongFunctor,fun I => inferInstance,
    fun {Z} h => ⟨IsInitial.isInitialObj prolongFunctor Z h⟩⟩
  rintro X ⟨Z,⟨hz⟩,i,hi⟩
  exact ⟨_,⟨IsInitial.isInitialObj prolongFunctor Z hz⟩,_,(Quillen.quillen i hi).1⟩

abbrev derived := replacement.{u} ⋙ prolongFunctor

theorem derivedWeak {X Y : Seq.{u}} (f : X ⟶ Y) (hf : stableEquivalences f) :
    orthWeak (derived.map f) := by
  apply prolongWeak (replacement.map f) (replaced X).1 (replaced Y).1
  apply stableEquivalences.of_postcomp _ (projection.app Y) (replaced Y).2
  rw [projection.naturality]
  exact stableEquivalences.comp_mem _ f (replaced X).2 hf

/-- The adjunct of the cofibrant replacement map is a stable equivalence
even at nonfibrant orthogonal spectra, since restriction detects stability. -/
def counit : restriction.{u} ⋙ derived ⟶ 𝟭 _ :=
  Functor.whiskerRight (Functor.whiskerLeft restriction projection) prolongFunctor ≫
    kanAdjunction.counit

theorem counitWeak (Y : OrthogonalSpectrum.{u}) : orthWeak (counit.app Y) := by
  let X := restriction.obj Y
  apply stableEquivalences.of_precomp (kanAdjunction.unit.app (replacement.obj X))
    (restriction.map (counit.app Y)) (Quillen.unitStable _ (replaced X).1)
  change stableEquivalences (kanAdjunction.homEquiv _ Y
    ((kanAdjunction.homEquiv _ Y).symm (projection.app (restriction.obj Y))))
  rw [Equiv.apply_symm_apply]
  exact (replaced _).2

open Localization

local instance : localizeSpectrum.{u}.IsLocalization stableEquivalences :=
  inferInstanceAs (stableEquivalences.{u}.Q.IsLocalization stableEquivalences)

theorem invertDerived : stableEquivalences.{u}.IsInvertedBy (derived ⋙ orthQ) :=
  fun _ _ f hf => inverts orthQ orthWeak _ (derivedWeak f hf)

theorem invertRestriction : orthWeak.{u}.IsInvertedBy (restriction ⋙ localizeSpectrum) :=
  fun _ _ f hf => inverts localizeSpectrum stableEquivalences (restriction.map f) hf

def localizedIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (Q : D ⥤ E) (W : MorphismProperty D) [Q.IsLocalization W]
    {F G : C ⥤ D} (t : F ⟶ G) (ht : ∀ X, W (t.app X)) : F ⋙ Q ≅ G ⋙ Q := by
  have : IsIso (Functor.whiskerRight t Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun X => inverts Q W _ (ht X)
  exact asIso (Functor.whiskerRight t Q)

def roundTrip : derived.{u} ⋙ restriction ⋙ localizeSpectrum ≅ localizeSpectrum :=
  (localizedIso localizeSpectrum stableEquivalences
    (Functor.whiskerLeft replacement kanAdjunction.unit)
    (fun X => Quillen.unitStable _ (replaced X).1)).symm ≪≫
  localizedIso localizeSpectrum stableEquivalences projection (fun X => (replaced X).2)

def stableComparison : StableHomotopyCategory.{u} ≌ orthWeak.{u}.Localization :=
  Localization.equivalence localizeSpectrum stableEquivalences orthQ orthWeak
    (derived ⋙ orthQ) (lift _ invertDerived localizeSpectrum)
    (restriction ⋙ localizeSpectrum) (lift _ invertRestriction orthQ)
    (Functor.isoWhiskerLeft derived (fac _ invertRestriction orthQ) ≪≫ roundTrip)
    (Functor.isoWhiskerLeft restriction (fac _ invertDerived localizeSpectrum) ≪≫
      localizedIso orthQ orthWeak counit counitWeak)

/-- Use this twice with the same A to resolve a span in both models.
For a cofiber the second leg goes to zero, and for suspension both do.
The orthogonal outer replacements map to the original endpoints, even
if these endpoints are not cofibrant. -/
theorem simultaneousLeg {A B : OrthogonalSpectrum.{u}} (f : A ⟶ B) :
    ∃ (T : Seq) (i : replacement.obj (restriction.obj A) ⟶ T)
      (p : T ⟶ restriction.obj B) (q : prolongFunctor.obj T ⟶ B),
      cofibrant T ∧ cof seq i ∧ stableEquivalences p ∧
      i ≫ p = projection.app (restriction.obj A) ≫ restriction.map f ∧
      cof orth (prolongFunctor.map i) ∧ orthWeak q ∧
      prolongFunctor.map i ≫ q = counit.app A ≫ f := by
  obtain ⟨T,i,p,hi,ht,hp,w⟩ := legResolution
    (projection.app (restriction.obj A) ≫ restriction.map f) (replaced _).1
  refine ⟨T,i,p,(kanAdjunction.homEquiv T B).symm p,ht,hi,hp,w,
    (Quillen.quillen i hi).1,?_,kanAdjunction.homEquiv_naturality_right_square i p _ f w⟩
  apply stableEquivalences.of_precomp (kanAdjunction.unit.app T)
    (restriction.map ((kanAdjunction.homEquiv T B).symm p)) (Quillen.unitStable T ht)
  change stableEquivalences (kanAdjunction.homEquiv T B ((kanAdjunction.homEquiv T B).symm p))
  rwa [Equiv.apply_symm_apply]

/-- A single natural transformation identifies the entire localized
cocone, so the identifications respect all inclusion maps. -/
def toProlongation : localizeSpectrum.{u} ⋙ stableComparison.functor ⟶
    prolongFunctor ⋙ orthQ :=
  (fac _ invertDerived localizeSpectrum).hom ≫
    Functor.whiskerRight projection (prolongFunctor ⋙ orthQ)

theorem comparisonIso {X : Seq.{u}} (hx : cofibrant X) :
    IsIso (toProlongation.app X) := by
  have : IsIso ((Functor.whiskerRight projection (prolongFunctor ⋙ orthQ)).app X) :=
    inverts orthQ orthWeak _ (prolongWeak (projection.app X) (replaced X).1 hx (replaced X).2)
  have h : IsIso (orthQ.map (prolongFunctor.map (projection.app X))) := this
  change IsIso ((fac _ invertDerived localizeSpectrum).hom.app X ≫
    orthQ.map (prolongFunctor.map (projection.app X)))
  infer_instance

theorem homotopyPushout {A B C D : Seq.{u}} {i : A ⟶ B} {j : A ⟶ C}
    {g : B ⟶ D} {h : C ⟶ D} (sq : IsPushout i j g h) (ha : cofibrant A)
    (hi : cof seq i) (hj : cof seq j) :
    IsPushout (prolongFunctor.map i) (prolongFunctor.map j)
      (prolongFunctor.map g) (prolongFunctor.map h) ∧
    IsIso (toProlongation.app A) ∧ IsIso (toProlongation.app B) ∧
    IsIso (toProlongation.app C) ∧ IsIso (toProlongation.app D) :=
  ⟨sq.map prolongFunctor,comparisonIso ha,comparisonIso (cofibrantTarget ha hi),
    comparisonIso (cofibrantTarget ha hj),comparisonIso (colimits.1 sq ha hi hj)⟩

theorem homotopyWedge {I : Type u} {F : Discrete I ⥤ Seq.{u}}
    (c : Cocone F) (hc : IsColimit c) (hf : ∀ i, cofibrant (F.obj i)) :
    Nonempty (IsColimit (prolongFunctor.mapCocone c)) ∧
    (∀ i, IsIso (toProlongation.app (F.obj i))) ∧ IsIso (toProlongation.app c.pt) :=
  ⟨⟨isColimitOfPreserves prolongFunctor hc⟩,fun i => comparisonIso (hf i),
    comparisonIso (colimits.2 c hc hf)⟩

theorem theorem1_8 : comparison.{u} := by
  refine ⟨prolongFunctor,kanAdjunction,stableComparison,replacement,projection,
    fun _ => rfl,?_,⟨fac _ invertRestriction orthQ⟩,replaced,
    ⟨fac _ invertDerived localizeSpectrum⟩,?_,legResolution,colimits,models⟩
  · intro K
    exact ⟨freeSpec K 0,proFree (seqZero K),suspensionIso K,Quillen.unitZero K⟩
  · intro X hx
    exact inverts orthQ orthWeak _ (prolongWeak (projection.app X)
      (replaced X).1 hx (replaced X).2)

end IndexGeometry.TOP05.OrthogonalComparison
