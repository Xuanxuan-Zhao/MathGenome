import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockBinary
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockBinaryProduct
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockBinaryFold

universe u

namespace GeoVolumeTwo.Mot.Based.Blocks

/-- The binary block is smash. Both universal properties and the pushout
refer to the same family of pointed diagrams over the two inputs. -/
theorem binary : Expected.binary.{u} := by
  intro k _ M t ht hit y hy L R hsection hforget hadj hfull F hF sm hsm hsep
    b hroot hcalc s hfst hsnd hfold
  obtain ⟨hi, hz, hp⟩ :=
    Binary.product M t ht hit hy L R hsection hforget hadj hfull F hF sm hsm hsep b hroot hcalc
  obtain ⟨w⟩ :=
    Binary.Pointed.fold M t ht hit hy L R hsection hforget hadj hfull F hF sm hsm hsep b hroot hcalc
  exact Binary.Pointed.smash_of_pushout b hroot s hfst hsnd hfold hi hz hp w

end GeoVolumeTwo.Mot.Based.Blocks
