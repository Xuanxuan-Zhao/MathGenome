import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentAlgebras
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.InfinityOperads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_03

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet Opposite
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08.Operadic
universe v u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
attribute [local instance] uliftCategory

theorem innerOverNerve : Specs.JointFoundations.FND08.Operadic.innerOverNerveType.{v,u} := by
  intro A c X h p
  constructor
  rintro _ _ _ ⟨i, hi, hj⟩
  constructor
  intro f g sq
  obtain ⟨d, hd⟩ := Quasicategory.hornFilling hi hj f
  have e := Ordinary.inner A _ i hi hj (f ≫ p)
  exact ⟨⟨d, hd.symm, e.unique (by rw [← Category.assoc, ← hd]) sq.w.symm⟩⟩

abbrev CoherentAlgebras := @Specs.JointFoundations.FND08.Operadic.CoherentAlgebras.{u}

open Specs.JointFoundations.FND08.Operadic (funTests)
variable {P V T : SSet.{u}} (p : P ⟶ Base) (q : V ⟶ Base) (R : (P ⟶ V) → Prop)

private def forgetTests : (funTests p q R).space ⟶ SimplicialExponential P V where
  app _ := ↾fun d => d.val
  naturality _ _ _ := rfl

private def encode (f : T ⟶ (funTests p q R).space) : T ⟶ (ihom P).obj V :=
  f ≫ forgetTests p q R ≫ (exponentialIso P V).inv

private lemma evaluate {n : ℕ} (f : T ⟶ (funTests p q R).space) (s : Δ[n] ⟶ T) :
    uncurry (s ≫ encode p q R f) = (yonedaEquiv (s ≫ f)).val := by
  have h : (s ≫ encode p q R f) ≫ (exponentialIso P V).hom =
      s ≫ f ≫ forgetTests p q R := by simp [encode]
  have e := congrArg yonedaEquiv h
  change uncurry (yonedaEquiv.symm (yonedaEquiv (s ≫ encode p q R f))) =
    (yonedaEquiv (s ≫ f)).val at e
  rwa [Equiv.symm_apply_apply] at e

private lemma overBase (f : T ⟶ (funTests p q R).space) :
    encode p q R f ≫ (ihom P).map q = curry (fst P T ≫ p) := by
  ext ⟨⟨n⟩⟩ x
  let s : Δ[n] ⟶ T := yonedaEquiv.symm x
  have e : s ≫ encode p q R f ≫ (ihom P).map q = s ≫ curry (fst P T ≫ p) := by
    apply uncurry_injective
    rw [← Category.assoc, uncurry_natural_right, evaluate, uncurry_natural_left,
      uncurry_curry, whiskerLeft_fst_assoc]
    exact (yonedaEquiv (s ≫ f)).property.1
  simpa only [yonedaEquiv_comp,s,Equiv.apply_symm_apply] using! congrArg yonedaEquiv e

private lemma funTestsQuasi (hq : SymmetricMonoidal q) :
    Quasicategory (funTests p q R).space := by
  have : InnerFibration q := innerOverNerve _ hq.1.1 q
  constructor
  intro n i f hi hj
  let j := Λ[n+2,i].ι
  let b := curry (fst P Δ[n+2] ≫ p)
  have sq : CommSq (encode p q R f) j ((ihom P).map q) b := by
    constructor
    rw [overBase]
    simp [b, ← curry_natural_left]
  have := (mem_innerFibrations ((ihom P).map q)) _ (horn_ι_mem_innerHornInclusions hi hj)
  let d := uncurry sq.lift
  have hd : d ≫ q = fst _ _ ≫ p := by
    unfold d
    rw [← uncurry_natural_right, sq.fac_right]
    exact uncurry_curry _
  have res {m : ℕ} (s : Δ[m] ⟶ (Λ[n+2,i] : SSet)) :
      P ◁ (s ≫ j) ≫ d = (yonedaEquiv (s ≫ f)).val := by
    unfold d
    rw [← uncurry_natural_left, Category.assoc, sq.fac_left, evaluate]
  have hv (t : Δ[n+2] _⦋0⦌) : R (lift (𝟙 P) (SSet.const t) ≫ d) := by
    let a : (Λ[n+2,i] : SSet) _⦋0⦌ := ⟨t, by rw [horn_obj_zero]; trivial⟩
    let s : Δ[0] ⟶ (Λ[n+2,i] : SSet) := SSet.const a
    let z := yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
    have h : R (lift (𝟙 P) (SSet.const z) ≫ (yonedaEquiv (s ≫ f)).val) :=
      (yonedaEquiv (s ≫ f)).property.2 z
    rw [← res, ← Category.assoc] at h
    simpa [s, a, j] using h
  let y : (funTests p q R).space _⦋n+2⦌ := ⟨d, hd, hv⟩
  let g := yonedaEquiv.symm y
  have eg : encode p q R g = sq.lift := by
    apply uncurry_injective
    have w := evaluate p q R g (𝟙 _)
    rw [Category.id_comp, Category.id_comp, show yonedaEquiv g = y from
      Equiv.apply_symm_apply _ _] at w
    exact w
  refine ⟨g, ?_⟩
  have w : f ≫ forgetTests p q R = j ≫ g ≫ forgetTests p q R := by
    apply (cancel_mono (exponentialIso P V).inv).mp
    simp only [Category.assoc]
    change encode p q R f = j ≫ encode p q R g
    rw [eg, sq.fac_left]
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w k) x

theorem funOverQuasicategory :
    Specs.JointFoundations.FND08.Operadic.funOverQuasicategoryType.{u} := by
  intro P V p q h
  exact funTestsQuasi p q (fun _ => True) h

theorem coherentAlgebrasQuasicategory :
    Specs.JointFoundations.FND08.Operadic.coherentAlgebrasQuasicategoryType.{u} := by
  intro P V p q h
  exact funTestsQuasi p q (PreservesInert p q) h

end JointFoundations.FND08.Operadic
