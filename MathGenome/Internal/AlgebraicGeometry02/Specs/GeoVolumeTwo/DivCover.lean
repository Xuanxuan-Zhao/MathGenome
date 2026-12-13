import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA03

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.Hilb
universe u
noncomputable section
namespace GeoVolumeTwo.OrderedDivisors
variable {B : Scheme.{u}} {X T : Over B}

def graph (a : T ⟶ X) : T.left ⟶ space X T :=
  pullback.lift a.left (𝟙 _) (by simp)

def graphs : (d : ℕ) → (Fin d → (T ⟶ X)) → (space X T).IdealSheafData
  | 0, _ => ⊤
  | d+1, a => (graph (a 0)).ker * graphs d (fun i => a i.succ)

def Product {d : ℕ} (π : Fin d → (T ⟶ X)) : Prop :=
  ∀ (S : Over B) (a : Fin d → (S ⟶ X)), ∃! f : S ⟶ T, ∀ i, f ≫ π i = a i

end GeoVolumeTwo.OrderedDivisors
namespace Specs.GeoVolumeTwo.DivCover
open _root_.GeoVolumeTwo.OrderedDivisors

def cover : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : SchemeOverRing k),
    IsCurve X.hom → Smooth X.hom → ClassicallyProjective X.hom →
    GeometricallyIntegral X.hom → ∀ (d : ℕ) (h : Laws X d)
    (H : SchemeOverRing k) (r : (presheaf X d h).RepresentableBy H),
    (∃ (P : SchemeOverRing k) (π : Fin d → (P ⟶ X)) (q : P ⟶ H),
      Product π ∧ (show Family X d P from r.homEquiv q).val = graphs d π ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
        (z : Over.mk b ⟶ H), ∃ a : Over.mk b ⟶ P, a ≫ q = z) ∧
      ∀ {Y : Scheme.{u}} (g : Y ⟶ H.left), Surjective (pullback.snd q.left g)) ∧
    UniversallyClosed H.hom ∧ GeometricallyIrreducible H.hom
end Specs.GeoVolumeTwo.DivCover
