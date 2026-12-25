import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompletedLift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AffineCharts

open Set JointGeometry.Nash
open Specs.GEO13_ChartTaylor Specs.GEO13_CompletedLift
open Specs.JointGeometry.RealAffine

namespace Specs.GEO13_LocalLift

/-- In any finite polynomial presentation of the normalization, the selected
base coordinates give a centered local analytic chart. Its inverse projects
to the original parametrization on an open neighborhood of the origin. -/
def LocalLift : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifoldOfDim M d →
    IsConnected M → ∀ (p : M) (c : CenteredChart (d := d) M p),
    let W := zariskiClosure (coordinates n '' M)
    let A := coordRing W
    let mk : Poly n →+* A := Ideal.Quotient.mk (vanishingIdeal W)
    let wp : W := ⟨coordinates n p.val, fun _P hP =>
      (Ideal.mem_iInf.mp hP) ⟨coordinates n p.val, mem_image_of_mem _ p.property⟩⟩
    let t : Fin d → A := fun i =>
      mk (MvPolynomial.X (c.indices i) - MvPolynomial.C (coordinates n p.val (c.indices i)))
    ∃ hA : IsDomain A, letI := hA
    ∃ T : A →ₐ[ℝ] Series d,
      Function.Injective T ∧
      (∀ P : Poly n, IsTaylorSeries
        (fun x => MvPolynomial.eval (coordinates n (c.param x)) P) (T (mk P))) ∧
      (∀ i, T (t i) = MvPowerSeries.X i) ∧
      ∃ l : Lift (evalPoint wp) T t,
        ∀ (m : ℕ) (π : Poly m →ₐ[ℝ] normalization A), Function.Surjective π →
          let X := zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))
          let Y := coordinates m ⁻¹' X
          let q : Euclidean m := (coordinates m).symm (fun j => l.point (π (MvPolynomial.X j)))
          ∃ (ν : Euclidean m → Euclidean n) (U : Set (Euclidean m)) (V : Set (Euclidean d))
            (g : Euclidean d → Euclidean m),
            (∀ j, ∃ P : Poly m, π P = normalizationMap A (mk (MvPolynomial.X j)) ∧
              ∀ y, coordinates n (ν y) j = MvPolynomial.eval (coordinates m y) P) ∧
            IsOpen U ∧ q ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ V ⊆ c.image ∧
            (∀ y : (Y ∩ U : Set (Euclidean m)), isNonsingularAt (⟨coordinates m y.val, y.property.1⟩ : X)) ∧
            AnalyticOnNhd ℝ g V ∧ g 0 = q ∧
            let proj : Euclidean m → Euclidean d := fun y => (coordinates d).symm
              (fun i => coordinates n (ν y) (c.indices i) -
                coordinates n p.val (c.indices i))
            AnalyticOnNhd ℝ proj U ∧
            MapsTo proj (Y ∩ U) V ∧ MapsTo g V (Y ∩ U) ∧
            LeftInvOn g proj (Y ∩ U) ∧ RightInvOn g proj V ∧
            ∀ x ∈ V, ν (g x) = c.param x

end Specs.GEO13_LocalLift
