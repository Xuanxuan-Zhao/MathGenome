import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRim

noncomputable section
namespace JointTopology.TraceData
open HandleData SurgeryData SmoothManifolds ModelData TangentData TangentBundleData
  OrientationData BoundaryOrientationData Topology Filter Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}

abbrev HandleRay (d k q : ℕ) := Module.Ray ℝ (⋀[ℝ]^(d+1) (V k × V q))

/-- Express the inverse of the framing in a chart on L, differentiating
an ambient extension also at the rim. Outward radial vector first,
followed by a positive generator on L, gives the negative handle ray. -/
def Reversing (a : Framing L k q) (o : Orientation L.smooth)
    (h : HandleRay d k q) : Prop :=
  ∀ p, ∃ c ∈ L.smooth.smoothStructure.val, ∃ hp : a.a p ∈ c.source,
    ∃ E : TangentSpace L.smooth (a.a p) ≃ₗ[ℝ] Euclidean d,
      DifferentialData.IsChartCoordinates L.smooth (a.a p) c E ∧
      ∃ b : Euclidean d → V k × V q, DifferentiableAt ℝ b (c (a.a p)).val ∧
        (∀ᶠ z in 𝓝 p, b (c (a.a z)).val = (z.1.val,z.2.val)) ∧
        ∀ η, IsPositive (o.val (a.a p)) η →
          IsPositive (-h) (normalWedge
            ((fderiv ℝ b (c (a.a p)).val).toLinearMap.comp E.toLinearMap)
            (p.1.val,0) η)

def origin (k q : ℕ) : Handle k q :=
  (⟨0, by simp⟩,⟨0, by simp⟩)

/-- The constant orientation of the connected handle is specified at
its center, which is retained outside the rounding. -/
def CenterSign {a : Framing L k q} {C : Cobordism L M} (T : Trace a C)
    (w : Orientation C.W.smooth) (h : HandleRay d k q) : Prop :=
  let j := T.step.glue.block
  let x := j (origin k q)
  x ∉ T.step.glue.rounding.zone ∧
  ∃ c ∈ C.W.smooth.smoothStructure.val, ∃ hx : x ∈ c.source,
    ∃ E : TangentSpace C.W.smooth x ≃ₗ[ℝ] Euclidean (d+1),
      DifferentialData.IsChartCoordinates C.W.smooth x c E ∧
      ∃ b : V k × V q → Euclidean (d+1), DifferentiableAt ℝ b 0 ∧
        (∀ᶠ p in 𝓝 (origin k q), b (p.1.val,p.2.val) = (c (j p)).val) ∧
        ∀ η, IsPositive h η →
          IsPositive (w.val x) (exteriorPower.map (d+1)
            (E.symm.toLinearMap.comp (fderiv ℝ b 0).toLinearMap) η)

def traceType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} (a : Framing L k q),
    ∃ (M : Closed.{u} d) (C : Cobordism L M) (T : Trace a C),
      Disjoint (range C.incoming.map) T.step.glue.rounding.zone ∧
      Disjoint (T.step.glue.block '' core k q) T.step.glue.rounding.zone ∧
      Disjoint (T.step.glue.block '' cocore k q) T.step.glue.rounding.zone ∧
      ∀ o h, Reversing a o h → ∃ (w : Orientation C.W.smooth) (b : Orientation M.smooth),
        compatible (A := ⟨L,o⟩) (B := ⟨M,b⟩) C w ∧ CenterSign T w h

def endpointsType : Prop :=
  (∀ {d q : ℕ} {L : Closed.{u} d} (a : Framing L 0 q),
    complement a = univ ∧ IsEmpty (Rim 0 q)) ∧
  (∀ {d k : ℕ} {L : Closed.{u} d} (a : Framing L k 0),
    IsClopen (range a.a) ∧ complement a = (range a.a)ᶜ ∧ IsEmpty (Rim k 0)) ∧
  (∀ {L : Closed.{u} 0} (a : Framing L 1 0),
    ∃ x y : L.X, x ≠ y ∧ range a.a = {x,y} ∧ IsClopen ({x} : Set L.X) ∧ IsClopen ({y} : Set L.X))

end JointTopology.TraceData
