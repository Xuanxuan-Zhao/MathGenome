import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subuniverses
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.QuasiIdentitySemantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Ultraproduct

universe s u v w x

namespace UniversalAlgebra.QuasiIdentityPreservationSpec

open Filter
open QuasiIdentitySemanticsSpec (satisfiesQuasiIdentityValue)

def IsoPreservation : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (_e : AlgIso M N) (q : QuasiIdentity S),
    satisfiesQuasiIdentityValue M q ↔ satisfiesQuasiIdentityValue N q

def SubalgebraPreservation : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (B : Subalgebra M) {q : QuasiIdentity S},
    satisfiesQuasiIdentityValue M q →
      satisfiesQuasiIdentityValue (SubuniverseSpec.toNonemptyAlgValue B).val.algebra q

def ProductPreservation : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} (M : I → NonemptyAlg.{s, u} S)
    {q : QuasiIdentity S},
    (∀ i, satisfiesQuasiIdentityValue (M i).val.algebra q) →
      satisfiesQuasiIdentityValue (ProductSpec.nonemptyProductValue M).val.algebra q

def EmptyProductSatisfaction : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} [IsEmpty I] (M : I → NonemptyAlg.{s, u} S)
    (q : QuasiIdentity S),
    satisfiesQuasiIdentityValue (ProductSpec.nonemptyProductValue M).val.algebra q

def UltraproductEquation : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u} {X : Type x}
    (M : ∀ i, Algebra S (A i)) (U : Ultrafilter I) (v : X → ∀ i, A i)
    (p q : Term S X),
    TermSyntaxSpec.evalValue (UltraproductSpec.algebraValue M U)
          (UltraproductSpec.projectionValue M U ∘ v) p =
        TermSyntaxSpec.evalValue (UltraproductSpec.algebraValue M U)
          (UltraproductSpec.projectionValue M U ∘ v) q ↔
      {i | TermSyntaxSpec.evalValue (M i) (fun a => v a i) p =
        TermSyntaxSpec.evalValue (M i) (fun a => v a i) q} ∈ U

def UltraproductPreservation : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} (M : I → NonemptyAlg.{s, u} S)
    (U : Ultrafilter I) {q : QuasiIdentity S},
    (∀ i, satisfiesQuasiIdentityValue (M i).val.algebra q) →
      satisfiesQuasiIdentityValue (UltraproductSpec.nonemptyAlgebraValue M U).val.algebra q

end UniversalAlgebra.QuasiIdentityPreservationSpec
