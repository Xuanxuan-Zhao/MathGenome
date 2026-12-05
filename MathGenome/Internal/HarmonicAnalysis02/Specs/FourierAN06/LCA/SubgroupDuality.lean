import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.QuotientDual

namespace Specs.FourierAN06.LCA

open _root_.FourierAN06.LCA.QuotientDualSpec (annihilator quotientProjection)

universe u

/-- The annihilator and quotient dual, and the properties of actual character restriction. -/
def subgroupDualityProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (H : Subgroup G),
    IsClosed (H : Set G) →
      IsClosed (annihilator H : Set (PontryaginDual G)) ∧
      (∃ e : PontryaginDual (G ⧸ H) ≃ₜ* annihilator H,
        ∀ χ, (e χ : PontryaginDual G) = PontryaginDual.map (quotientProjection H) χ) ∧
      (let inclusion : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩
       let restriction := PontryaginDual.map inclusion
       Continuous restriction ∧ IsOpenMap restriction ∧ Function.Surjective restriction ∧
         restriction.toMonoidHom.ker = annihilator H)

end Specs.FourierAN06.LCA
