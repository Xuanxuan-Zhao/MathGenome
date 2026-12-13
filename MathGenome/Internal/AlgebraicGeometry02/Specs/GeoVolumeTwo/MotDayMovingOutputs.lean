import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOutputDescent

open CategoryTheory MonoidalCategory SSet
open scoped Simplicial
universe v

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.SmallCategories Active RimTransport

def Expected.outputPaths : Prop :=
  ∀ {T A B : SSet.{v}} (a : A ⟶ B) (E : SymmetricMonoidal.{v}) (l : ℕ)
    (S : T.Subcomplex) (Q : Comparison (pull (value E.val l) a) S.toSSet)
    (b : T ⟶ space A (value E.val l)) (e : Q.b = S.ι ≫ b)
    (C : Fin l → Comparison (pull (value E.val 1) a) T)
    (L : Fin l → (T ⊗ Δ[1] ⟶ space A (value E.val 1)))
    (R : Fin l → Comparison (pull (value E.val 1) a) (S.toSSet ⊗ Δ[1]))
    (l₀ : ∀ o, ι₀ ≫ L o = b ≫ postCore A (projection E.val l o))
    (l₁ : ∀ o, ι₁ ≫ L o = (C o).b)
    (rb : ∀ o, (R o).b = (S.ι ▷ Δ[1]) ≫ L o)
    (r₀ : ∀ o, (R o).restrict ι₀ = postComparison Q (projection E.val l o))
    (r₁ : ∀ o, (R o).restrict ι₁ = (C o).restrict S.ι),
    ∃ (D : Comparison (pull (value E.val l) a) T)
      (J : Fin l → Comparison (pull (value E.val 1) a) (T ⊗ Δ[1])),
      D.b = b ∧ D.restrict S.ι = Q ∧
      ∀ o, (J o).b = L o ∧ (J o).restrict ι₀ = postComparison D (projection E.val l o) ∧
        (J o).restrict ι₁ = C o ∧ (J o).restrict (S.ι ▷ Δ[1]) = R o

end GeoVolumeTwo.MotDay.Restriction.PanelStages
