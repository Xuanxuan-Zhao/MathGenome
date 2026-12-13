import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalCylinders
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalEncoding
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalLocality

universe u

namespace GeoVolumeTwo.MotSegalLocality

/-- The coherent comparison gives locality at the endpoint and all spine
inclusions once the two resolution properties hold. -/
theorem locality_conditional (hCylinders : Expected.cylinders.{u})
    (hEncoding : Expected.encoding.{u}) : Mot.SegalLocality.Expected.locality.{u} :=
  comparison.{u} hEncoding hCylinders

/-- For every small quasicategory C, the realization of Γ(C) is local
for the endpoint inclusion and every spine inclusion in simplicial spaces. -/
theorem locality : Mot.SegalLocality.Expected.locality.{u} :=
  locality_conditional.{u} cylinders.{u} encoding.{u}

end GeoVolumeTwo.MotSegalLocality
