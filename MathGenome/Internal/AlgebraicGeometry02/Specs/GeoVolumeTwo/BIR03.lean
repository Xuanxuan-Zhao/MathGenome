import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FranciaCanonical

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Birational
open SchemeFoundations.DivisorSpecs (functionFieldPullback)
open Specs.GeoVolumeTwo.FranciaGrading Specs.GeoVolumeTwo.FranciaCharts
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.BIR03

/-- Specify the flip by its representative on the punctured base and the
two canonical divisors computed from the same rational differential.
Only the divisors on the two models enter the canonical signs. -/
def flipOver {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of (A k))) (g : Y ⟶ Spec (.of (A k)))
    (φ : X.RationalMap Y) : Prop :=
  let Z := Spec (CommRingCat.of (A k))
  NormalVariety (baseMap k) ∧ NormalVariety (f ≫ baseMap k) ∧ NormalVariety (g ≫ baseMap k) ∧
  ∃ U : Z.Opens, (U : Set Z) = (Set.range (vertex k))ᶜ ∧
    SmallContraction f U ∧ SmallContraction g U ∧
    ∃ (h : Dense (↑(f ⁻¹ᵁ U) : Set X)) (_ : IsIso (g ∣_ U)),
      φ = (Scheme.PartialMap.mk (f ⁻¹ᵁ U) h
        ((f ∣_ U) ≫ inv (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι)).toRationalMap ∧
      ∃ (_ : IsIntegral Z) (_ : IsIntegral X) (_ : IsIntegral Y)
        (_ : IsLocallyNoetherian X) (_ : IsLocallyNoetherian Y)
        (_ : IsDominant f) (_ : IsDominant g)
        (a : Z.functionField) (t : Fin 3 → Z.functionField)
        (D : QDiv X) (E : QDiv Y),
        FormDivisor (f ≫ baseMap k) 3 (functionFieldPullback f a)
          (fun j => functionFieldPullback f (t j)) D ∧
        FormDivisor (g ≫ baseMap k) 3 (functionFieldPullback g a)
          (fun j => functionFieldPullback g (t j)) E ∧
        IsQAmple f (-D) ∧ IsQAmple g E

def result : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    IsDomain (A k) ∧ IsIntegrallyClosed (A k) ∧ Algebra.FiniteType k (A k) ∧
    (∀ s, Nonempty (Side k s)) ∧ (∀ s (S : Side k s), S.base) ∧
    ∀ (M : Side k true) (P : Side k false)
      (e : M.gr 0 ≃+* A k) (d : P.gr 0 ≃+* A k),
      (∀ f, (e f : R k) = (f.val : R k)) →
      (∀ f, (d f : R k) = (f.val : R k)) →
      geometry M e ∧ geometry P d ∧ negativeCharts M e ∧
      ∃ φ, flipOver (contraction M e) (contraction P d) φ
end Specs.GeoVolumeTwo.BIR03
