import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ComplexPoints
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Analytification

def Specs.GeoVolumeTwo.BettiEtaleRank.genericRank : Prop :=
  ∀ {X Y V U : Variety} {f : X ⟶ Y} {n : ℕ}
    (i : V ⟶ X) (j : U ⟶ Y) (p : V ⟶ U)
    [IsIntegral X.left] [IsIntegral Y.left]
    (h : f.left (genericPoint X.left) = genericPoint Y.left),
    (let φ : Y.left.functionField ⟶ X.left.functionField :=
       eqToHom (congrArg Y.left.presheaf.stalk h.symm) ≫ f.left.stalkMap _
     letI := φ.hom.toAlgebra
     Module.Finite Y.left.functionField X.left.functionField ∧
       Module.finrank Y.left.functionField X.left.functionField = n) →
    IsOpenImmersion i.left → IsOpenImmersion j.left → DenseRange j.left →
    IsPullback i.left p.left f.left j.left → IsAffine U.left → IsFinite p.left →
    Etale p.left →
    let := p.left.appTop.hom.toAlgebra
    ∀ a : PrimeSpectrum Γ(U.left,⊤), Module.rankAtStalk (R := Γ(U.left,⊤)) Γ(V.left,⊤) a = n
