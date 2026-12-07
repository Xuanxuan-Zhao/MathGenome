import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.OpenImmersionFactorization

/-! Open subschemes and factorization of scheme morphisms through them. -/

open AlgebraicGeometry CategoryTheory

namespace SchemeFoundations.OpenImmersionFactorization

theorem inclusion_is_open_immersion :
    Specs.SchemeFoundations.OpenImmersionFactorization.inclusion_is_open_immersion := by
  intro X U
  infer_instance

theorem unique_iso_to_open_image :
    Specs.SchemeFoundations.OpenImmersionFactorization.unique_iso_to_open_image := by
  intro Z X i _
  refine ⟨i.isoOpensRange, i.isoOpensRange_hom_ι, ?_⟩
  intro e he
  apply Iso.ext
  exact (cancel_mono i.opensRange.ι).mp (he.trans i.isoOpensRange_hom_ι.symm)

theorem factorization_unique :
    Specs.SchemeFoundations.OpenImmersionFactorization.factorization_unique := by
  intro Y X h U hh
  have hr : Set.range h ⊆ Set.range U.ι := by
    simpa only [U.range_ι] using hh
  exact ⟨IsOpenImmersion.lift U.ι h hr, IsOpenImmersion.lift_fac U.ι h hr,
    fun k hk => IsOpenImmersion.lift_uniq U.ι h hr k hk⟩

theorem factorization_iff :
    Specs.SchemeFoundations.OpenImmersionFactorization.factorization_iff := by
  intro Y X h U
  constructor
  · rintro ⟨k, rfl⟩
    rw [← U.range_ι]
    rintro _ ⟨y, rfl⟩
    exact ⟨k y, rfl⟩
  · intro hh
    exact (factorization_unique Y X h U hh).exists

theorem composition_is_open_immersion :
    Specs.SchemeFoundations.OpenImmersionFactorization.composition_is_open_immersion := by
  intro Z Y X i j hi hj
  exact IsOpenImmersion.comp i j

end SchemeFoundations.OpenImmersionFactorization
