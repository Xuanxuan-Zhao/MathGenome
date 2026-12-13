import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatCharts

open AlgebraicGeometry CategoryTheory
open Specs.GeoVolumeTwo.EtaTorsorParam Specs.GeoVolumeTwo.EtaFlatCharts
open GeoVolumeTwo.EtaFlatLift GeoVolumeTwo.EtaBundleMatrix
universe u
namespace Specs.GeoVolumeTwo.EtaFlatPresentation

def presents : Prop :=
  ∀ {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
    {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) [IsFinite W.hom] (e : ℤ)
    (E : Evaluation G W e) {r s : ℕ} (a : Coeff r s (test R A).left)
    (v : Fin r → Γ(twisted G W e, ⊤)),
    Presents (P (.of A)).hom G.q v (pencil (R := R) a) ↔
      ∃ Q : Quotients W e a C, ∀ D t j,
        Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) = E.read D t (v j)

end Specs.GeoVolumeTwo.EtaFlatPresentation
