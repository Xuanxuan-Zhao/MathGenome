import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Additive
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Complexes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ExactCohomology

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe v u v' u'

variable {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (F : A ⥤ B) [F.Additive]

theorem exactBoundaries (h : IsExactFunctor F) (X : Cochains A) (n : ℤ) :
    let d := X.d (n - 1) n
    ∃ b : F.obj (Abelian.image d) ≅ Abelian.image (F.map d),
      b.hom ≫ Abelian.image.ι (F.map d) = F.map (Abelian.image.ι d) ∧
      F.map (Abelian.factorThruImage d) ≫ b.hom = Abelian.factorThruImage (F.map d) := by
  intro d
  have := h.2 d
  have := h.1 (cokernel.π d)
  exact ⟨Abelian.PreservesImage.iso F d, Abelian.PreservesImage.iso_hom_ι F d,
    Abelian.PreservesImage.factorThruImage_iso_hom F d⟩

theorem exactCohomology (h : IsExactFunctor F) (n : ℤ) :
    letI : F.PreservesHomology := ⟨h.1, h.2⟩
    let c := ComplexShape.up ℤ
    let T := F.mapHomologicalComplex c
    ∃ z : T ⋙ HomologicalComplex.cyclesFunctor B c n ≅
        HomologicalComplex.cyclesFunctor A c n ⋙ F,
    ∃ e : T ⋙ cohomology B n ≅ cohomology A n ⋙ F,
      ∀ X : Cochains A, z.app X = (X.sc n).mapCyclesIso F ∧
        e.app X = (X.sc n).mapHomologyIso F := by
  intro c T
  have : F.PreservesHomology := ⟨h.1, h.2⟩
  let S := HomologicalComplex.shortComplexFunctor A c n
  refine ⟨NatIso.ofComponents (fun X => (X.sc n).mapCyclesIso F) ?_,
    NatIso.ofComponents (fun X => (X.sc n).mapHomologyIso F) ?_, fun X => ⟨rfl, rfl⟩⟩
  · intro X Y f
    exact ShortComplex.mapCyclesIso_hom_naturality (S.map f) F
  · intro X Y f
    exact ShortComplex.mapHomologyIso_hom_naturality (S.map f) F

theorem exactQuasiIso (h : IsExactFunctor F) :
    let c := ComplexShape.up ℤ
    (∀ {X Y : Cochains A} (f : X ⟶ Y), IsQuasiIsomorphism f →
      IsQuasiIsomorphism ((F.mapHomologicalComplex c).map f)) ∧
    (∀ {X Y : CochainHomotopyCategory A} (f : X ⟶ Y),
      HomotopyCategory.quasiIso A c f →
      HomotopyCategory.quasiIso B c ((F.mapHomotopyCategory c).map f)) := by
  intro c
  have preserves {X Y : Cochains A} (f : X ⟶ Y) (hf : IsQuasiIsomorphism f) :
      IsQuasiIsomorphism ((F.mapHomologicalComplex c).map f) := by
    apply (isQuasiIsomorphism_iff _).2
    intro n
    obtain ⟨_, e, _⟩ := exactCohomology F h n
    have := (isQuasiIsomorphism_iff f).1 hf n
    exact (NatIso.isIso_map_iff e f).2 (F.map_isIso _)
  refine ⟨fun f hf => preserves f hf, ?_⟩
  rintro ⟨X⟩ ⟨Y⟩ f
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A c).map_surjective f
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff, Functor.mapHomotopyCategory_map,
    HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact preserves g

end JointFoundations.FND08
