import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceFrames
noncomputable section
namespace JointTopology.Surgery.TraceCharts
open SmoothManifolds HandleData SurgeryData TraceData Set ModelData OrientationData
open OrientationProductData TangentData DifferentialData BoundaryOrientationData
universe u
variable {d k q : ℕ}
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} (A : Prepared.Atlas D)
def BottomRays (o : Orientation L.smooth)
    (l : ∀ x, DeterminantRay A.S (P.old x)) : Prop :=
  ∀ x, ∃ i : TangentSpace L.smooth x →ₗ[ℝ] TangentSpace A.S (P.bottom x),
    DifferentialData.IsDifferential L.smooth A.S P.bottom x i ∧
    ∀ v, (¬ ∃ γ, CurveRepresentsDerivation A.S (P.bottom x) .forward γ v) → ∀ η, IsPositive (-o.val x) η →
      IsPositive (l (x,0)) (normalWedge i v η)

abbrev Clock (d : ℕ) := ℝ × ModelData.Euclidean d

def lateral {U : Type u} [AddCommGroup U] [Module ℝ U]
    (E : U ≃ₗ[ℝ] ModelData.Euclidean d) : U →ₗ[ℝ] Clock d :=
  (LinearMap.inr ℝ ℝ _).comp E.toLinearMap

def clockEndFrameType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} {A : Prepared.Atlas D}
    {o : Orientation L.smooth} {l : ∀ p, DeterminantRay A.S (P.old p)}
    (hl : Along A.S P.old l) (low : BottomRays A o l)
    (hs : IsSmooth L.smooth A.S P.bottom)
    (p : Wall k q) (hp : p.2.val = 0)
    (c : ModelData.ModelChart d L.kind L.X) (hc : c ∈ L.smooth.smoothStructure.val)
    (hx : a.a p ∈ c.source)
    (E : TangentData.TangentSpace L.smooth (a.a p) ≃ₗ[ℝ] ModelData.Euclidean d)
    (hE : IsChartCoordinates L.smooth (a.a p) c E),
    ∃ R, IsParamFrame A.S (clockVal c) (oldChart P c) (1,⟨a.a p,hx⟩) R ∧
      ∃ r : Module.Ray ℝ (⋀[ℝ]^(d+1) (Clock d)),
        l (topFoot a p) = readFrame A.S (P.old (topFoot a p)) R r ∧
        ∀ η, IsPositive (o.val (a.a p)) η → IsPositive r (normalWedge (lateral E) (1,0) η)

end JointTopology.Surgery.TraceCharts
