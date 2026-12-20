import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularForm

/-! Restriction to a supplied unit fibre in an adapted pulled-back frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Specs.Geo0702.Euler.AngularFibreFrameRestriction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.ExteriorData (evaluate)
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.ConnectionData
open P202.Geometry.PullbackConnections (pullFrame)
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.ExteriorCalculus
  Specs.Geo0702.Euler.Pfaffian Specs.Geo0702.Euler.PfaffianVariation

universe u v

/-- The first-row correction, transverse curvature, and angular area in a given
pulled-back frame, at points where the first frame vector is the outward unit vector. -/
def angularFibreFrameRestrictionType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hU : IsOpen (nonzeroSet (2*m) E)),
    let T := (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold
    let π : Punctured (r := 2*m) (E := E) → M := projection
    ∀ (hp : IsSmoothMap T S π),
      let P := P202.PullbackData.bundle B T π hp
      letI := P.space.topology
      let D := P202.Geometry.PullbackConnections.pullback B π hp P C
      ∀ (g' : SmoothFiberMetric P.space.bundle) (o' : BundleOrientation P.space.bundle)
        (s : Section P.space.bundle) (D₁ : Connection P.space.bundle)
        (Ψ : smoothFormValue T (2*m-1)),
        (∀ z, g'.form z = g.form (π z)) →
        (∀ z, o'.fiber z = o.fiber (π z)) →
        (∀ z, s.val z = normalizedVector g z) →
        (∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
          correction g' D s X z (f.val z)) →
        (∀ U hV (c : LocalFrame P.space.bundle U hV),
          isPositiveOrthonormalValue g' o' c →
          IsPolynomialIntegral (2*m-1) (fun t =>
            let A₀ := connectionMatrixValue D c
            let A₁ := connectionMatrixValue D₁ c
            angularIntegrand hm (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t)))
            (pullbackValue Subtype.val
              (frameDomainValue T U hV).smooth_inclusion (2*m-1) Ψ)) →
        ∀ p : M, letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
        ∀ (Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p))
          (hi : IsSmoothMap Q T (fibreInclusion g p))
          (e : Module.Basis (Fin (2*m)) ℝ (E p)),
          (∀ i j, g.form p (e i) (e j) = if i = j then 1 else 0) →
          e.orientation = o.fiber p →
          (∀ i, SmoothOnBase Q (unitCoordinate e i) Set.univ) →
          ∀ (W : Set M) (hW : IsOpen W) (hpW : p ∈ W) (b : LocalFrame B W hW),
            b.basis ⟨p, hpW⟩ = e →
            let U := π ⁻¹' W
            let hV : IsOpen U := hW.preimage (continuous_iff_continuousAt.mpr
              (fun z => (hp z).1))
            let c := pullFrame B π hp P hW b
            let T_U := (frameDomainValue T U hV).manifold
            let j : UnitFibre g p → U := fun x => ⟨fibreInclusion g p x, hpW⟩
            ∀ (hj : IsSmoothMap Q T_U j),
              isPositiveOrthonormalValue g' o' c →
              (∀ x i, c.basis (j x) i = e i) →
              let first : Fin (2*m) := ⟨0, by omega⟩
              let A₀ := connectionMatrixValue D c
              let A₁ := connectionMatrixValue D₁ c
              ∀ (x : UnitFibre g p), x.val = e first →
                (∀ i : Fin (2*m), i ≠ first → ∀ v : TangentSpace Q x,
                  evaluate (TangentSpace Q x) 1
                    ((pullbackValue j hj 1 ((A₁ - A₀) first i)).val x)
                    (fun _ => v) = scalarDerivative Q (unitCoordinate e i) x v) ∧
                (∀ (t : ℝ) (i k : Fin (2*m)), i ≠ first → k ≠ first →
                  ∀ V : Fin 2 → TangentSpace Q x,
                    evaluate (TangentSpace Q x) 2
                      ((pullbackValue j hj 2
                        (curvatureMatrixValue (affineMatrix A₀ A₁ t) i k)).val x) V =
                      (2*t-t^2) * (scalarDerivative Q (unitCoordinate e i) x (V 0) *
                        scalarDerivative Q (unitCoordinate e k) x (V 1) -
                        scalarDerivative Q (unitCoordinate e i) x (V 1) *
                        scalarDerivative Q (unitCoordinate e k) x (V 0))) ∧
                ∀ V : Fin (2*m-1) → TangentSpace Q x,
                  evaluate (TangentSpace Q x) (2*m-1)
                    ((pullbackValue (fibreInclusion g p) hi (2*m-1) Ψ).val x) V =
                    angularCoefficient m * sphericalArea hm Q e x V

end Specs.Geo0702.Euler.AngularFibreFrameRestriction
