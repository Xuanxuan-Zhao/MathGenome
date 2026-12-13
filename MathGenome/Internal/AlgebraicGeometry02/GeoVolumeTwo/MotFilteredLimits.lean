import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredLimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredTails
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredStageCocone
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredUniversalFactor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredBoundaryExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredBoundaryDescent

open CategoryTheory
universe u

namespace GeoVolumeTwo.MotFilteredLimits
open GeoVolumeTwo.Mot

/-- The apex over the empty subcomplex supplies the vertex at which evaluation
retracts the diagonal in the universal factorization. -/
private lemma filteredVertex {κ : Cardinal.{u}} (reg : κ.IsRegular)
    {J : SSet.{u+1}} (fil : FilteredAt κ J) : Nonempty (Vertex J) := by
  let E : J.Subcomplex := ⊥
  have : IsEmpty E.toSSet.N := ⟨fun x => x.simplex.property⟩
  have small : HasCardinalLT E.toSSet.N κ := hasCardinalLT_of_finite _ _ reg.aleph0_le
  obtain ⟨c⟩ := fil.2 E.toSSet small E.ι
  exact ⟨apex E.ι c⟩

/-- Every coherent choice of κ-filtered colimits of spaces preserves κ-small
limits. The reduced evaluation at the tips of stage cocones preserves the
limit by simultaneous realization and equality of sections. The comparison
triangle transfers boundary tests to the reduced power, where they descend
to tests for the original image cone. -/
theorem preservation : Expected.preservation.{u} := by
  rintro κ reg J s fil P ⟨H,h₀,h₁,univ⟩ K size D d hd
  have : Fact κ.IsRegular := ⟨reg⟩
  have small : HasCardinalLT K.N κ := size
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : (Mapping J Spaces.{u}).Quasicategory := MotMapping.exponentials.2 _ _
  let I := Tails.Index κ J
  let R := Tails.evaluate (Tails.tip fil)
  obtain ⟨L,l₀,l₁,constant⟩ := stageCoconeDelta fil
  obtain ⟨δ₀,δ₁⟩ := Tails.deltaEndpoints I
  obtain ⟨W,middle,long⟩ := MotFilteredUniversalFactor.factor J s (filteredVertex reg fil)
    P R (Tails.power I) (Tails.delta I) δ₀ δ₁ L H l₀ l₁ h₀ h₁ constant univ
  have hr := Tails.evaluationPreserves small s (Tails.tip fil) D d hd
  apply (MotMappingPointwise.imageCone_iff D P d).mpr
  exact Tails.descent I small _ _
    (Boundary.boundaryExtension I small D d hd P R W middle long hr)

end GeoVolumeTwo.MotFilteredLimits
