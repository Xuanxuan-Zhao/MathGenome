import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specification for CS18. -/

namespace TopicsUA.CSP.ProductsWithoutBinaryAbsorbersSpec

open UniversalAlgebra

universe s u v

/-- A finite product, including the empty product, has no proper binary absorber
if each factor has none. The factors share a designated special WNU symbol. -/
def noProperBinaryAbsorberPi : Prop :=
  ∀ {S : Signature.{s}} {I : Type v} [Finite I] {A : I → Type u}
      [∀ i, Nonempty (A i)] (M : ∀ i, Algebra S (A i)) (w : S.Symbol),
    (∀ i (σ : S.Symbol) (a : A i), (M i).op σ (fun _ => a) = a) →
    (∀ i, OperationIdentitiesSpec.specialWNU ((M i).op w)) →
    (∀ i, CentersSpec.noProperBinaryAbsorber (M i)) →
    CentersSpec.noProperBinaryAbsorber (Algebra.pi M)

end TopicsUA.CSP.ProductsWithoutBinaryAbsorbersSpec
