import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.PairQuotient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.D02_05

universe u v
namespace JointFoundations.FND01.D02_06
open Polynomial AdjoinRoot PairQuotientSpecs PairQuotient

theorem model (F : Type u) [Field F] : Specs.model F :=
  ⟨PairQuotient.uniqueComparison F, PairQuotient.conjugation F⟩

section
variable {F : Type u} {G : Type v} [Field F] [Field G] (σ : F ≃+* G)

def pairTransport : Pair F ≃+* Pair G where
  toFun z := ⟨σ z.re, σ z.im⟩
  invFun z := ⟨σ.symm z.re, σ.symm z.im⟩
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by apply QuadraticAlgebra.ext <;> simp
  map_mul' z w := by apply QuadraticAlgebra.ext <;> simp

theorem transport_eval (p : F[X]) :
    pairTransport σ (aeval (Pair.i F) p) = aeval (Pair.i G) (p.map σ.toRingHom) := by
  have hc (a : F) : pairTransport σ (algebraMap F (Pair F) a) =
      algebraMap G (Pair G) (σ a) := by
    apply QuadraticAlgebra.ext <;> simp [pairTransport]
  have hi : pairTransport σ (Pair.i F) = Pair.i G := by
    apply QuadraticAlgebra.ext <;> simp [pairTransport, Pair.i]
  induction p using Polynomial.induction_on with
  | C a => simp [hc]
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a _ => simp [hc, hi]

/-- Conjugate the coordinate equivalence by evaluation. This gives both directions
on the quotient before identifying its action on representatives. -/
theorem square : Specs.square σ := by
  let q := ((comparison F).toRingEquiv.trans (pairTransport σ)).trans
    (comparison G).symm.toRingEquiv
  have comm (z) : comparison G (q z) = pairTransport σ (comparison F z) :=
    (comparison G).apply_symm_apply _
  refine ⟨q, pairTransport σ, ?_, fun _ => rfl, ?_⟩
  · intro p
    apply (comparison G).injective
    rw [comm, apply_mk F _ (comparison_root F), apply_mk G _ (comparison_root G)]
    exact transport_eval σ p
  · intro e d he hd z
    rw [(PairQuotient.uniqueComparison F).unique he (comparison_root F),
        (PairQuotient.uniqueComparison G).unique hd (comparison_root G)]
    exact comm z
end

theorem naturality : Specs.naturality.{u,v} := by
  intro F G _ _ _ _ _ _ hf hg
  obtain ⟨σ, hσ⟩ := D02_05.uniqueComparison F G hf hg
  exact ⟨model F, model G, σ, hσ, square σ.toRingEquiv⟩

theorem cauchyDedekind : Specs.cauchyDedekind := by
  obtain ⟨hr, f, o, h, ord, hs, _, _, _, _, _, _, _, _, _, σ, cuts, props⟩ :=
    D02_05.cauchyDedekind
  let : LE D := o.toLE
  exact ⟨hr, model ℝ, f, o, h, ord, hs, @model D f, σ, cuts, props,
    @square ℝ D _ f σ.toRingEquiv⟩

end JointFoundations.FND01.D02_06
