import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.MonadAlgebraCoequalizers
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LocallyFinitelyPresentableSubobjects
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraLimitsAndFilteredColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraRegularImages
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.Logic.Small.Set

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- A factorization between the underlying inclusions of two subalgebras
commutes with the algebra structures by monicity of the second inclusion. -/
private theorem subalgebra_le_of_underlying_le {T : Monad C}
    [T.forget.PreservesMonomorphisms] {X : T.Algebra} (S R : Subobject X)
    (h : Subobject.mk (T.forget.map S.arrow) ≤ Subobject.mk (T.forget.map R.arrow)) :
    S ≤ R := by
  let baseFactor := Subobject.ofMkLEMk _ _ h
  let k : (S : T.Algebra).A ⟶ (R : T.Algebra).A := baseFactor
  have hk : k ≫ R.arrow.f = S.arrow.f := by
    change baseFactor ≫ T.forget.map R.arrow = T.forget.map S.arrow
    exact Subobject.ofMkLEMk_comp h
  have hAlg : T.map k ≫ (R : T.Algebra).a = (S : T.Algebra).a ≫ k := by
    let : Mono R.arrow.f := T.forget.map_mono R.arrow
    apply (cancel_mono R.arrow.f).1
    calc
      (T.map k ≫ (R : T.Algebra).a) ≫ R.arrow.f =
          T.map k ≫ T.map R.arrow.f ≫ X.a := by rw [Category.assoc, ← R.arrow.h]
      _ = T.map S.arrow.f ≫ X.a := by rw [← T.toFunctor.map_comp_assoc, hk]
      _ = (S : T.Algebra).a ≫ S.arrow.f := S.arrow.h
      _ = ((S : T.Algebra).a ≫ k) ≫ R.arrow.f := by rw [Category.assoc, hk]
  exact Subobject.le_of_comm ⟨k, hAlg⟩ (Monad.Algebra.Hom.ext hk)

private theorem small_algebraSubobject [IsLocallyFinitelyPresentable.{w} C]
    (T : Monad C) [T.forget.PreservesMonomorphisms] (X : T.Algebra) :
    Small.{w} (Subobject X) := by
  let := smallSubobjectOfLocallyFinitelyPresentable.{w, v, u} C X.A
  let underlying (S : Subobject X) : Subobject X.A :=
    @Subobject.mk _ _ _ _ (T.forget.map S.arrow) (T.forget.map_mono S.arrow)
  apply small_of_injective (f := underlying)
  intro S R h
  exact le_antisymm (subalgebra_le_of_underlying_le S R h.le)
    (subalgebra_le_of_underlying_le R S h.ge)

private noncomputable def kernelPairArrow [HasFiniteLimits C] {X Y : C}
    (q : X ⟶ Y) : pullback q q ⟶ X ⨯ X :=
  prod.lift (pullback.fst q q) (pullback.snd q q)

private instance kernelPairArrow_mono [HasFiniteLimits C] {X Y : C}
    (q : X ⟶ Y) : Mono (kernelPairArrow q) where
  right_cancellation {Z} a b h := by
    apply (IsKernelPair.of_hasPullback q).hom_ext
    · simpa [kernelPairArrow] using congrArg (fun k => k ≫ prod.fst) h
    · simpa [kernelPairArrow] using congrArg (fun k => k ≫ prod.snd) h

/-- Inclusion of kernel-pair subobjects gives a factorization out of a
quotient that coequalizes its kernel pair. -/
private theorem factors_of_kernelPair_le [HasFiniteLimits C] {X Y Z : C}
    (q : X ⟶ Y) (r : X ⟶ Z)
    (h : Subobject.mk (kernelPairArrow q) ≤ Subobject.mk (kernelPairArrow r))
    (hq : IsColimit (Cofork.ofπ q (IsKernelPair.of_hasPullback q).w)) :
    ∃ k : Y ⟶ Z, q ≫ k = r := by
  let i := Subobject.ofMkLEMk _ _ h
  have hi : i ≫ kernelPairArrow r = kernelPairArrow q := Subobject.ofMkLEMk_comp h
  have h₁ : i ≫ pullback.fst r r = pullback.fst q q := by
    simpa [kernelPairArrow] using congrArg (fun k => k ≫ prod.fst) hi
  have h₂ : i ≫ pullback.snd r r = pullback.snd q q := by
    simpa [kernelPairArrow] using congrArg (fun k => k ≫ prod.snd) hi
  have hr : pullback.fst q q ≫ r = pullback.snd q q ≫ r := by
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]
  exact ⟨Cofork.IsColimit.desc hq r hr, Cofork.IsColimit.π_desc' hq r hr⟩

private structure EqualizingQuotient {T : Monad C} {A B : T.Algebra} (f g : A ⟶ B) where
  pt : T.Algebra
  arrow : B ⟶ pt
  regular : IsRegularEpi (T.forget.map arrow)
  condition : f ≫ arrow = g ≫ arrow

theorem exists_coequalizer_with_underlyingRegularEpi :
    Specs.UniversalAlgebra.exists_coequalizer_with_underlyingRegularEpi.{w, v, u} := by
  classical
  intro C _ _ _ T _ hT A B f g
  let : HasLimitsOfSize.{w, w} T.Algebra := hasLimitsOfSize_monadAlgebra.{w, v, u} T
  let : HasFiniteLimits T.Algebra := hasFiniteLimits_of_hasLimitsOfSize.{w, w} T.Algebra
  let : T.forget.PreservesMonomorphisms := forget_preservesMonomorphisms.{w, v, u} T hT
  let : Small.{w} (Subobject (B ⨯ B)) := small_algebraSubobject.{w, v, u} T _
  let := hasFactorization_monadAlgebra.{w, v, u} T hT
  let regular := (MorphismProperty.regularEpi C).inverseImage T.forget
  let mono := (MorphismProperty.monomorphisms C).inverseImage T.forget
  let relation (p : EqualizingQuotient f g) : Subobject (B ⨯ B) :=
    Subobject.mk (kernelPairArrow p.arrow)
  -- Index by the realized kernel pairs. A representative is chosen for each one.
  let index : Set.range relation ≃ Shrink.{w} (Set.range relation) := equivShrink _
  let quotient (j : Shrink.{w} (Set.range relation)) : EqualizingQuotient f g :=
    Classical.choose (index.symm j).property
  have representative (p : EqualizingQuotient f g) :
      ∃ j, relation (quotient j) = relation p := by
    let x : Set.range relation := ⟨relation p, ⟨p, rfl⟩⟩
    refine ⟨index x, ?_⟩
    exact (Classical.choose_spec (index.symm (index x)).property).trans
      (congrArg Subtype.val (index.symm_apply_apply x))
  let objects := fun j => (quotient j).pt
  -- The product construction also applies to an empty index type.
  let diagonal : B ⟶ ∏ᶜ objects := Pi.lift (fun j => (quotient j).arrow)
  let image := MorphismProperty.factorizationData regular mono diagonal
  let : Mono image.p := T.forget.mono_of_mono_map image.hp
  let : IsRegularEpi image.i.f := image.hi
  let : Epi image.i := Monad.algebra_epi_of_epi T image.i
  have diagonal_condition : f ≫ diagonal = g ≫ diagonal := by
    apply Pi.hom_ext
    intro j
    simpa only [diagonal, Category.assoc, Pi.lift_comp_π] using (quotient j).condition
  have h : f ≫ image.i = g ≫ image.i := by
    apply (cancel_mono image.p).1
    simpa only [Category.assoc, image.fac] using diagonal_condition
  have factors (t : Cofork f g) : ∃ desc : image.Z ⟶ t.pt, image.i ≫ desc = t.π := by
    let fac := MorphismProperty.factorizationData regular mono t.π
    let : Mono fac.p := T.forget.mono_of_mono_map fac.hp
    have hfac : f ≫ fac.i = g ≫ fac.i := by
      apply (cancel_mono fac.p).1
      simpa only [Category.assoc, fac.fac] using t.condition
    let p : EqualizingQuotient f g := ⟨fac.Z, fac.i, fac.hi, hfac⟩
    obtain ⟨j, hj⟩ := representative p
    let d := image.p ≫ Pi.π objects j
    have hd : image.i ≫ d = (quotient j).arrow := by
      rw [← Category.assoc, image.fac]
      exact Pi.lift_comp_π _ j
    -- The image quotient coequalizes the representative’s kernel pair, so it
    -- factors through the representative.
    obtain ⟨coeq⟩ := isColimit_kernelPair_of_underlyingRegularEpi.{w, v, u} T hT
      (quotient j).arrow _ _ (IsKernelPair.of_hasPullback (quotient j).arrow) (quotient j).regular
    obtain ⟨l, hl⟩ := factors_of_kernelPair_le (quotient j).arrow p.arrow hj.le coeq
    let desc := d ≫ l ≫ fac.p
    have hdesc : image.i ≫ desc = t.π := by
      calc
        image.i ≫ desc = (image.i ≫ d) ≫ l ≫ fac.p := (Category.assoc _ _ _).symm
        _ = (quotient j).arrow ≫ l ≫ fac.p := by rw [hd]
        _ = t.π := by
          rw [← Category.assoc, hl]
          exact fac.fac
    exact ⟨desc, hdesc⟩
  refine ⟨image.Z, image.i, h, image.hi, ⟨Cofork.IsColimit.mk' _ (fun t => ?_)⟩⟩
  let desc := Classical.choose (factors t)
  have hdesc : image.i ≫ desc = t.π := Classical.choose_spec (factors t)
  exact ⟨desc, hdesc, fun {m} hm => (cancel_epi image.i).1 (hm.trans hdesc.symm)⟩

end UniversalAlgebra
