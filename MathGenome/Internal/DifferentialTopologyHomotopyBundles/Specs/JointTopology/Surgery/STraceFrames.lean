import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceOrient

noncomputable section
namespace JointTopology.Surgery.TraceCharts
open SmoothManifolds HandleData SurgeryData TraceData Set ModelData OrientationData
open OrientationProductData DifferentialData TangentData
universe u
variable {d k q : ℕ}
open TangentBundleData Filter Topology
universe v w
section Along
variable {X : Type u} [TopologicalSpace X] {n : ℕ} {b : ModelKind}
    (S : Manifold n b X) {Y : Type v} [TopologicalSpace Y]

/-- Local constancy of determinant coordinates along a parametrization.
The parameter space may have smaller universe than the trace. -/
def Along (f : Y → X) (r : ∀ y, DeterminantRay S (f y)) : Prop :=
  ∀ (K : FiberCoordinates S) (c : ModelData.ModelChart n b X) (hc : c ∈ S.smoothStructure.val)
    (y : Y) (hy : f y ∈ c.source), ∀ᶠ z in 𝓝 y, ∃ hz : f z ∈ c.source,
      Module.Ray.map (determinantCoordinates K c hc ⟨f z,hz⟩) (r z) =
      Module.Ray.map (determinantCoordinates K c hc ⟨f y,hy⟩) (r y)

end Along

def handleVal (p : Handle k q) : V k × V q := (p.1.val,p.2.val)

section PathFrames
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {b : ModelKind} {S : Manifold n b X}
  {i : Y → E} {j : Y → X} {y : Y}
/-- The ambient derivative in any chart, expressed as an intrinsic frame. -/
def IsParamFrame (S : Manifold n b X) (i : Y → E) (j : Y → X) (y : Y)
    (L : E ≃ₗ[ℝ] TangentSpace S (j y)) : Prop :=
  ∀ (c : ModelData.ModelChart n b X), c ∈ S.smoothStructure.val → j y ∈ c.source →
    ∀ C : TangentSpace S (j y) ≃ₗ[ℝ] ModelData.Euclidean n,
    IsChartCoordinates S (j y) c C → ∀ F : E → ModelData.Euclidean n,
    DifferentiableAt ℝ F (i y) →
    (∀ᶠ t in 𝓝 y, F (i t) = (c (j t)).val) →
    ∀ z, C (L z) = fderiv ℝ F (i y) z

def readFrame (S : Manifold n b X) (x : X) (R : E ≃ₗ[ℝ] TangentSpace S x) :
    Module.Ray ℝ (⋀[ℝ]^n E) ≃ DeterminantRay S x :=
  Module.Ray.map (determinantMap n R)

end PathFrames
section ParamDomains
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
  {D : Prepared P} {X : Type u} [TopologicalSpace X] {b : ModelKind}

def clockVal (c : ModelData.ModelChart d b X) (z : unitInterval × c.source) :
    ℝ × ModelData.Euclidean d := (z.1.val,(c z.2.val).val)

def oldChart (P : Joined (topFoot a)) (c : ModelData.ModelChart d L.kind L.X)
    (z : unitInterval × c.source) : P.Z := P.old (z.2.val,z.1)

end ParamDomains

def transferReadType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {b : ModelKind} {S : Manifold n b X}
  {i : Y → E} {j : Y → X} [FiniteDimensional ℝ E]
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hu : UniqueDiffOn ℝ (range i)) (dim : Module.finrank ℝ E = n)
    {s : ∀ y, DeterminantRay S (j y)} (hs : Along S j s)
    {x y : Y} (p : unitInterval → Y) (hp : Continuous p)
    (e0 : p 0 = x) (e1 : p 1 = y)
    (hm : ∀ t, matchesAt (ambient i) (charts S) j (p t))
    (Q : Module.Ray ℝ (⋀[ℝ]^n E) → Prop)
    (start : ∀ R, IsParamFrame S i j x R → ∀ r,
      s x = readFrame S (j x) R r → Q r),
    ∃ R, IsParamFrame S i j y R ∧ ∃ r, s y = readFrame S (j y) R r ∧ Q r

def transferFixedType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {b : ModelKind} {S : Manifold n b X}
  {i : Y → E} {j : Y → X} [FiniteDimensional ℝ E]
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hu : UniqueDiffOn ℝ (range i)) (dim : Module.finrank ℝ E = n)
    {s : ∀ y, DeterminantRay S (j y)} (hs : Along S j s)
    {x y : Y} (p : unitInterval → Y) (hp : Continuous p)
    (e0 : p 0 = x) (e1 : p 1 = y)
    (hm : ∀ t, matchesAt (ambient i) (charts S) j (p t))
    (h : Module.Ray ℝ (⋀[ℝ]^n E))
    (start : ∀ R, IsParamFrame S i j x R →
      s x = readFrame S (j x) R h),
    ∃ R, IsParamFrame S i j y R ∧ s y = readFrame S (j y) R h

def cylinderMatchType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
    {P : Joined (topFoot a)} {D : Prepared P} (A : Prepared.Atlas D)
    (p : Wall k q) (hp : p.2.val = 0) (t : unitInterval),
    matchesAt (cyl L) (charts A.S) P.old (a.a p,t)

def wallMatchType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
    {P : Joined (topFoot a)} {D : Prepared P} (A : Prepared.Atlas D)
    (p : Wall k q) (hp : p.2.val = 0),
    matchesAt (handlePlots k q) (charts A.S) P.block (wall p)

def oldMatchType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
    {P : Joined (topFoot a)} {D : Prepared P}
    (A : Prepared.Atlas D) (p : Wall k q) (hp : p.2.val = 0)
    (c : ModelData.ModelChart d L.kind L.X) (hc : c ∈ L.smooth.smoothStructure.val)
    (hx : a.a p ∈ c.source) (t : unitInterval),
    matchesAt (ambient (clockVal c)) (charts A.S) (oldChart P c) (t,⟨a.a p,hx⟩)

def oldEmbType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
    (P : Joined (topFoot a)) (c : ModelData.ModelChart d L.kind L.X),
    IsEmbedding (oldChart P c)

def spaceEmbType : Prop :=
  ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] {b : ModelKind}
    (c : ModelData.ModelChart d b X),
    IsEmbedding (fun z : c.source => (c z.val).val)

def clockEmbType : Prop :=
  ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] {b : ModelKind}
    (c : ModelData.ModelChart d b X), IsEmbedding (clockVal c)

def clockUniqueType : Prop :=
  ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] {b : ModelKind}
    (c : ModelData.ModelChart d b X),
    UniqueDiffOn ℝ (range (clockVal c))

def handleEmbType : Prop :=
  ∀ {k q : ℕ}, IsEmbedding (@handleVal k q)

def handleUniqueType : Prop :=
  ∀ {k q : ℕ}, UniqueDiffOn ℝ (range (@handleVal k q))

end JointTopology.Surgery.TraceCharts
