import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.KunnethAW

open CategoryTheory LinearAlgebraicGroups.Specs.OrderedCechComparison
open GeoVolumeTwo.KunnethAW
universe u

def GeoVolumeTwo.KunnethAWQuasi.Expected.quasi : Prop :=
  ∀ {k D E I : Type u} [Field k] [CompleteLattice D] [CompleteLattice E]
    [LinearOrder I] [Finite I] (U : I → D) (V : I → E)
    (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (Q : Eᵒᵖ ⥤ ModuleCat.{u} k),
    (∀ i j, ∃ t, U i ≤ U t ∧ V j ≤ V t) →
    let f := aw U V P Q
    let d := dTensor (cechComplex U P) (cechComplex V Q)
    let b := δ (joint U V P Q)
    (∀ y, b y = 0 → ∃ x z, d x = 0 ∧ y = f x + b z) ∧
    (∀ x, d x = 0 → ∀ z, f x = b z → ∃ w, d w = x)
