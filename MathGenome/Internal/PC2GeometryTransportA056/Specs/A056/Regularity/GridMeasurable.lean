import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridSweep
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.OrderedPrism

noncomputable section
open TopologicalSpace A056.GridSweep
namespace A056.GridMeasurable.Spec

/-- Use the Borel structure of the integer flat distance in each degree. -/
def separation : Prop :=
  ∀ {N : ℕ} {m : ℤ} (p : AddGroupNorm (PolyhedralChain N m)),
    letI G := p.toNormedAddCommGroup
    letI : TopologicalSpace (PolyhedralChain N m) := G.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (∀ A B : PolyhedralChain N m, dist A B = (polyhedralFlat (A-B)).toReal) →
    SigmaCompactSpace (PolyhedralChain N m) ∧ SeparableSpace (PolyhedralChain N m)

def outputs : Prop :=
  ∀ {N : ℕ} {δ η : ℝ}, 0 < δ → gridWidthOK η →
    ∃ (P : ↥(gridShifts N δ) → Pushes N) (S : ↥(gridShifts N δ) → Fin N → Step N),
      (∀ v, IsSweep δ η v.val (P v) (S v)) ∧
      ∀ (p : ∀ m : ℤ, AddGroupNorm (PolyhedralChain N m)),
        letI inst (m : ℤ) := (p m).toNormedAddCommGroup
        letI _top (m : ℤ) : TopologicalSpace (PolyhedralChain N m) :=
          (inst m).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (∀ m : ℤ, ∀ A B : PolyhedralChain N m, dist A B = (polyhedralFlat (A-B)).toReal) →
        ∀ (m : ℤ) (A : PolyhedralChain N m),
          (∀ r ≤ N, @Measurable _ _ _ (borel (PolyhedralChain N m)) (fun v => P v r m A)) ∧
          (∀ i : Fin N, @Measurable _ _ _ (borel (PolyhedralChain N (m+1)))
            (fun v => S v i m A)) ∧
          (∀ i : Fin N, @Measurable _ _ _ (borel (PolyhedralChain N (m+1)))
            (fun v => S v i m (P v i.val m A))) ∧
          @Measurable _ _ _ (borel (PolyhedralChain N (m+1)))
            (fun v => total (P v) (S v) m A)

end A056.GridMeasurable.Spec
