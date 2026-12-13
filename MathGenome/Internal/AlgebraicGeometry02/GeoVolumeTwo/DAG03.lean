import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DAG03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgZero
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgSelf

universe u
namespace GeoVolumeTwo.DAG03

theorem zeroLocus : Specs.GeoVolumeTwo.DAG03.zeroLocus.{u} := by
  intro k _ _
  obtain ⟨T, S, F, h⟩ := DgZero.globalModel k
  refine ⟨T, S, F, ?_⟩
  intro X E hE s
  obtain ⟨A, hA⟩ := (h X).1 E hE s
  obtain ⟨desc, charts, _⟩ := (h X).2 A
  refine ⟨A, hA, desc, charts, ?_⟩
  intro hs x
  obtain ⟨i, hx, hi⟩ := hA.2 hs x
  exact ⟨i, hx, hi, (A.c i).resolution hi⟩

theorem selfIntersection : Specs.GeoVolumeTwo.DAG03.selfIntersection.{u} := by
  refine ⟨DgSelf.calculationThm, DgSelf.comparisonThm, ?_⟩
  intro Z X i _ h
  refine ⟨DgSelf.localizationThm i h, ?_⟩
  intro F
  obtain ⟨e, he, iso⟩ := DgSelf.identificationThm i F
  refine ⟨e, ?_, iso⟩
  intro z
  exact ⟨(he z).1, (he z).2, fun _ hf =>
    (DgSelf.boundary_unique (F z)).unique hf (he z).1⟩

end GeoVolumeTwo.DAG03
