import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.MonadAlgebraAsFilteredUnionOfFiniteImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FilteredMonadSubalgebraColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FreeMonadAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraRegularImages

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

private theorem desc_through_regular_image
    {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    [MorphismProperty.HasFactorization (MorphismProperty.regularEpi C)
      (MorphismProperty.monomorphisms C)]
    (T : Monad C) [PreservesFilteredColimitsOfSize.{w, w} T.toFunctor]
    (hT : ∀ ⦃A B : C⦄ (f : A ⟶ B), IsRegularEpi f → IsRegularEpi (T.map f))
    {A B D X : T.Algebra} {e : A ⟶ B} [HasPullback e e]
    (he : IsRegularEpi (T.forget.map e)) (m : D ⟶ X) [Mono m]
    {g : A ⟶ D} {k : B ⟶ X} (h : g ≫ m = e ≫ k) :
    ∃ t : B ⟶ D, e ≫ t = g := by
  let kp := IsKernelPair.of_hasPullback e
  obtain ⟨coequalizer⟩ := isColimit_kernelPair_of_underlyingRegularEpi.{w, v, u}
    T hT e _ _ kp he
  have condition : pullback.fst e e ≫ g = pullback.snd e e ≫ g := by
    apply (cancel_mono m).1
    simpa only [Category.assoc, h] using congrArg (fun a => a ≫ k) kp.w
  exact ⟨Cofork.IsColimit.desc coequalizer g condition,
    Cofork.IsColimit.π_desc' coequalizer g condition⟩

theorem hasFreeImagePresentation_of_isColimit :
    Specs.UniversalAlgebra.hasFreeImagePresentation_of_isColimit.{w, v, u} := by
  classical
  intro C _ _ _ T _ hT X J _ _ P p hp
  let : HasLimitsOfSize.{w, w} T.Algebra := hasLimitsOfSize_monadAlgebra.{w, v, u} T
  let : MorphismProperty.HasFactorization
      ((MorphismProperty.regularEpi C).inverseImage T.forget)
      ((MorphismProperty.monomorphisms C).inverseImage T.forget) :=
    hasFactorization_monadAlgebra.{w, v, u} T hT
  let extend (i : J) : T.free.obj (P.obj i) ⟶ X :=
    (FreeMonadAlgebra.homEquiv T (P.obj i) X).symm (p.app i)
  have base_natural {i j : J} (f : i ⟶ j) : P.map f ≫ p.app j = p.app i :=
    (p.naturality f).trans (Category.comp_id _)
  have extend_natural {i j : J} (f : i ⟶ j) :
      T.free.map (P.map f) ≫ extend j = extend i := by
    dsimp only [extend]
    rw [← FreeMonadAlgebra.homEquiv_naturality_left_symm, base_natural f]
  let image (i : J) := MorphismProperty.factorizationData
    ((MorphismProperty.regularEpi C).inverseImage T.forget)
    ((MorphismProperty.monomorphisms C).inverseImage T.forget) (extend i)
  let stage_epi (i : J) : Epi (image i).i := by
    let : IsRegularEpi (image i).i.f := (image i).hi
    exact Monad.algebra_epi_of_epi T _
  have underlying_mono (i : J) : Mono (T.forget.map (image i).p) := (image i).hp
  let stage_mono (i : J) : Mono (image i).p :=
    T.forget.mono_of_mono_map (underlying_mono i)
  have has_transition (i j : J) (f : i ⟶ j) :
      ∃ t : (image i).Z ⟶ (image j).Z,
        (image i).i ≫ t = T.free.map (P.map f) ≫ (image j).i := by
    apply desc_through_regular_image T hT (image i).hi (image j).p
    rw [Category.assoc, (image j).fac, extend_natural f, (image i).fac]
  choose transition transition_fac using has_transition
  have transition_inclusion {i j : J} (f : i ⟶ j) :
      transition i j f ≫ (image j).p = (image i).p := by
    apply (cancel_epi (image i).i).1
    rw [← Category.assoc, transition_fac, Category.assoc, (image j).fac,
      extend_natural f, (image i).fac]
  let I : J ⥤ T.Algebra :=
    { obj := fun i => (image i).Z
      map := fun f => transition _ _ f
      map_id := by
        intro i
        apply (cancel_mono (image i).p).1
        rw [transition_inclusion, Category.id_comp]
      map_comp := by
        intro i j k f g
        apply (cancel_mono (image k).p).1
        simp only [Category.assoc, transition_inclusion] }
  let e : P ⋙ T.free ⟶ I :=
    { app := fun i => (image i).i
      naturality := fun i j f => (transition_fac i j f).symm }
  let m : I ⟶ (Functor.const J).obj X :=
    { app := fun i => (image i).p
      naturality := fun _ _ f => (transition_inclusion f).trans (Category.comp_id _).symm }
  have transition_mono ⦃i j : J⦄ (f : i ⟶ j) : Mono (I.map f) :=
    mono_of_mono_fac (transition_inclusion f)

  let : HasFilteredColimitsOfSize.{w, w} T.Algebra :=
    hasFilteredColimitsOfSize_monadAlgebra.{w, v, u} T
  let : T.forget.PreservesMonomorphisms := forget_preservesMonomorphisms.{w, v, u} T hT
  let c := Cocone.mk X m
  let L := colimit.isColimit I
  let : Mono (L.desc c) := mono_desc_of_isColimit_filtered_monadAlgebra.{w, v, u}
    T hT L c stage_mono
  let q : (colimit I).A ⟶ X.A := T.forget.map (L.desc c)
  let : Mono q := T.forget.map_mono (L.desc c)
  have colimit_fac (i : J) : (colimit.ι I i).f ≫ q = (image i).p.f :=
    congrArg (fun a => a.f) (L.fac c i)

  -- Restrict the factorizations to the original generators to split the comparison.
  let lift (i : J) : P.obj i ⟶ (colimit I).A :=
    T.η.app (P.obj i) ≫ (image i).i.f ≫ (colimit.ι I i).f
  have lift_fac (i : J) : lift i ≫ q = p.app i := by
    calc
      lift i ≫ q = T.η.app (P.obj i) ≫ (image i).i.f ≫ ((colimit.ι I i).f ≫ q) := by
        exact (Category.assoc _ _ _).trans
          (congrArg (fun a => T.η.app (P.obj i) ≫ a) (Category.assoc _ _ _))
      _ = T.η.app (P.obj i) ≫ (extend i).f := by
        rw [colimit_fac]
        exact congrArg (fun a : T.free.obj (P.obj i) ⟶ X => T.η.app (P.obj i) ≫ a.f)
          (image i).fac
      _ = p.app i := (FreeMonadAlgebra.homEquiv_apply T (extend i)).symm.trans
        ((FreeMonadAlgebra.homEquiv T (P.obj i) X).apply_symm_apply (p.app i))
  let lifted : Cocone P :=
    { pt := (colimit I).A
      ι :=
        { app := lift
          naturality := by
            intro i j f
            change P.map f ≫ lift j = lift i ≫ 𝟙 _
            rw [Category.comp_id]
            apply (cancel_mono q).1
            rw [Category.assoc, lift_fac, lift_fac]
            exact base_natural f } }
  have section_fac : hp.desc lifted ≫ q = 𝟙 X.A := by
    apply hp.hom_ext
    intro i
    calc
      p.app i ≫ (hp.desc lifted ≫ q) = lift i ≫ q :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun a => a ≫ q) (hp.fac lifted i))
      _ = p.app i ≫ 𝟙 X.A := (lift_fac i).trans (Category.comp_id _).symm
  let : IsSplitEpi q := IsSplitEpi.mk' ⟨hp.desc lifted, section_fac⟩
  let : IsIso (T.forget.map (L.desc c)) := isIso_of_mono_of_isSplitEpi q
  let : IsIso (L.desc c) := isIso_of_reflects_iso (L.desc c) T.forget
  exact ⟨I, e, m, fun i => (image i).hi, underlying_mono, stage_mono,
    transition_mono, fun i => (image i).fac, ⟨L.ofPointIso⟩⟩

theorem exists_filtered_freeImagePresentation :
    Specs.UniversalAlgebra.exists_filtered_freeImagePresentation.{w, v, u} := by
  intro C _ _ _ T _ hT X
  obtain ⟨G, _, hG⟩ := HasCardinalFilteredGenerator.exists_generator C Cardinal.aleph0.{w}
  obtain ⟨J, _, hJ, ⟨pres⟩⟩ := hG.exists_colimitsOfShape X.A
  let : IsFiltered J := (isCardinalFiltered_aleph0_iff.{w} J).1 hJ
  exact ⟨J, inferInstance, inferInstance, pres.diag, pres.ι,
    fun i => hG.le_isCardinalPresentable _ (pres.prop_diag_obj i), ⟨pres.isColimit⟩,
    hasFreeImagePresentation_of_isColimit.{w, v, u} T hT X pres.diag pres.ι pres.isColimit⟩

end UniversalAlgebra
