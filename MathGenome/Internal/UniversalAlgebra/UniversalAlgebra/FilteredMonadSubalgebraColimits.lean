import Mathlib.CategoryTheory.Presentable.Finite
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FilteredMonadSubalgebraColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraRegularImages

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

private theorem mono_of_finitelyPresentable_tests
    {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    {X Y : C} (f : X ⟶ Y)
    (tests : ∀ (P : C) [IsFinitelyPresentable.{w} P] (p q : P ⟶ X),
      p ≫ f = q ≫ f → p = q) : Mono f := by
  obtain ⟨G, _, hG⟩ := HasCardinalFilteredGenerator.exists_generator C Cardinal.aleph0.{w}
  apply (hG.isStrongGenerator.isSeparating.mono_iff f).2
  intro P hP p q h
  let : IsFinitelyPresentable.{w} P := hG.le_isCardinalPresentable P hP
  exact tests P p q h

theorem mono_ι_of_isColimit_filtered_monadAlgebra :
    Specs.UniversalAlgebra.mono_ι_of_isColimit_filtered_monadAlgebra.{w, v, u} := by
  intro C _ _ _ T _ hT J _ _ D c hc hD i
  let : PreservesFilteredColimitsOfSize.{w, w} T.forget :=
    forget_preservesFilteredColimitsOfSize.{w, v, u} T
  let : T.forget.PreservesMonomorphisms := forget_preservesMonomorphisms.{w, v, u} T hT
  apply T.forget.mono_of_mono_map
  apply mono_of_finitelyPresentable_tests.{w, v, u}
  intro P _ p q h
  have hc' := isColimitOfPreserves T.forget hc
  -- The same-stage comparison equalizes the two witnessing transitions.
  obtain ⟨j, a, ha⟩ := exists_eq_of_preservesColimit_coyoneda_self hc' p q h
  let : Mono (D.map a) := hD a
  let : Mono ((D ⋙ T.forget).map a) := T.forget.map_mono (D.map a)
  exact (cancel_mono ((D ⋙ T.forget).map a)).1 ha

theorem mono_desc_of_isColimit_filtered_monadAlgebra :
    Specs.UniversalAlgebra.mono_desc_of_isColimit_filtered_monadAlgebra.{w, v, u} := by
  intro C _ _ _ T _ hT J _ _ D c hc d hd
  let : PreservesFilteredColimitsOfSize.{w, w} T.forget :=
    forget_preservesFilteredColimitsOfSize.{w, v, u} T
  let : T.forget.PreservesMonomorphisms := forget_preservesMonomorphisms.{w, v, u} T hT
  apply T.forget.mono_of_mono_map
  apply mono_of_finitelyPresentable_tests.{w, v, u}
  intro P _ p q h
  have hc' := isColimitOfPreserves T.forget hc
  obtain ⟨j, p', q', hp, hq⟩ := exists_hom₂_of_preservesColimit_coyoneda hc' p q
  have hfac : (T.forget.mapCocone c).ι.app j ≫ T.forget.map (hc.desc d) =
      T.forget.map (d.ι.app j) := by
    change T.forget.map (c.ι.app j) ≫ _ = _
    rw [← T.forget.map_comp, hc.fac]
  have hstage : p' ≫ T.forget.map (d.ι.app j) = q' ≫ T.forget.map (d.ι.app j) := by
    simpa only [← hfac, ← Category.assoc, hp, hq] using h
  let : Mono (d.ι.app j) := hd j
  have hpq : p' = q' := (cancel_mono (T.forget.map (d.ι.app j))).1 hstage
  rw [← hp, ← hq, hpq]

end UniversalAlgebra
