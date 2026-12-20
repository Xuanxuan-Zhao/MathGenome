import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCalculus

set_option autoImplicit false

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData
open P202.ConnectionData Geo0702.BundleData

namespace Geo0702.ConnectionGluing

universe u v w t

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]

/-- Smooth frames and smooth one-form matrices on an arbitrary open cover.
On overlaps the columns transform by the gauge law with the convention
`e_j = e_i g`. The reverse frame transition supplies the inverse matrix. -/
structure LocalConnectionData (B : SmoothVectorBundle S r ι E) (α : Type t) where
  domain : α → Set M
  isOpen : ∀ i, IsOpen (domain i)
  covers : ∀ p, ∃ i, p ∈ domain i
  frame : ∀ i, LocalFrame B (domain i) (isOpen i)
  form : ∀ (i) (p : domain i) (_j _l : Fin r), TangentSpace S p.val →ₗ[ℝ] ℝ
  smooth : ∀ i j l,
    ManifoldSmoothOn S.smoothStructure.val (cotangentBundle S).totalManifold.smoothStructure.val
      (fun q => (⟨q, SmoothManifolds.SectionExtension.totalSection
        (E := fun p => Module.Dual ℝ (TangentSpace S p))
        (fun p : domain i => form i p j l) q⟩ :
        Bundle.TotalSpace (Euclidean n) (fun p => Module.Dual ℝ (TangentSpace S p)))) (domain i)
  gauge : ∀ i j (p : (domain i ∩ domain j : Set M)) (v : TangentSpace S p.val),
    let ei := restrictFrame (hU := (isOpen i).inter (isOpen j)) (frame i) Set.inter_subset_left
    let ej := restrictFrame (hU := (isOpen i).inter (isOpen j)) (frame j) Set.inter_subset_right
    let g := localTransition ei ej p
    let gInv := localTransition ej ei p
    let Ai : Matrix (Fin r) (Fin r) ℝ := fun b c => form i ⟨p.val, p.property.1⟩ b c v
    let Aj : Matrix (Fin r) (Fin r) ℝ := fun b c => form j ⟨p.val, p.property.2⟩ b c v
    Aj = gInv * Ai * g + gInv * localTransitionDerivative ei ej p v

variable {B : SmoothVectorBundle S r ι E} {α : Type t}

def LocalConnectionData.matrix (D : LocalConnectionData B α) (i : α) (p : D.domain i)
    (v : TangentSpace S p.val) : Matrix (Fin r) (Fin r) ℝ :=
  fun j l => D.form i p j l v

/-- The glued connection has the prescribed evaluated one-forms in each frame. -/
def LocalConnectionData.Realizes (D : LocalConnectionData B α) (C : Connection B) : Prop :=
  ∀ i p v, connectionMatrix C (D.frame i) p v = D.matrix i p v

/-- In orthonormal coordinates this is skew symmetry of the matrix. -/
def LocalConnectionData.IsSkew (D : LocalConnectionData B α) : Prop :=
  ∀ i p v (x y : Euclidean r),
    dotProduct ((D.matrix i p v).mulVec x) y + dotProduct x ((D.matrix i p v).mulVec y) = 0

end Geo0702.ConnectionGluing

namespace Specs.Geo0702.Core.ConnectionGluing

open _root_.Geo0702.ConnectionGluing

universe u v w t

variable {n r k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  {α : Type t}

section Real

variable [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- Existence and uniqueness among connections with the given local matrices. -/
def exists_uniqueOn (D : LocalConnectionData B α) : Prop :=
  ∃! C : Connection B, D.Realizes C

/-- Skew matrices in orthonormal frames give the metric Leibniz identity. -/
def metric_compatibleOn (D : LocalConnectionData B α) (C : Connection B)
    (g : (p : M) → LinearMap.BilinForm ℝ (E p)) : Prop :=
  D.Realizes C → D.IsSkew →
  (∀ i p (x y : E p.val),
    g p.val x y = dotProduct (((D.frame i).basis p).equivFun x)
      (((D.frame i).basis p).equivFun y)) →
  IsMetricCompatible C g

end Real

section Complex

variable [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}

/-- The realified frames identify fiberwise multiplication by i with the
standard constant matrix. The realified connection matrices commute with it. -/
def complex_compatibleOn (D : LocalConnectionData B α) (C : Connection B)
    (J : ComplexStructure B) : Prop :=
  D.Realizes C →
  (∀ i p (x : E p.val),
    ((D.frame i).basis p).equivFun (J.mulI p.val x) =
      modelI k (((D.frame i).basis p).equivFun x)) →
  (∀ i p v (x : Euclidean (k + k)),
    (D.matrix i p v).mulVec (modelI k x) = modelI k ((D.matrix i p v).mulVec x)) →
  IsComplexConnection J C

/-- A unitary frame is expressed on the realification by orthonormality for
the real part and by the standard action of i. For complex-linear matrices,
skew symmetry for the real part is exactly Hermitian skew adjointness. -/
def hermitian_compatibleOn (D : LocalConnectionData B α) (C : Connection B)
    (J : ComplexStructure B) (g : HermitianMetric J) : Prop :=
  D.Realizes C → D.IsSkew →
  (∀ i p (x y : E p.val),
    (g.form p.val x y).re = dotProduct (((D.frame i).basis p).equivFun x)
      (((D.frame i).basis p).equivFun y)) →
  (∀ i p (x : E p.val),
    ((D.frame i).basis p).equivFun (J.mulI p.val x) =
      modelI k (((D.frame i).basis p).equivFun x)) →
  (∀ i p v (x : Euclidean (k + k)),
    (D.matrix i p v).mulVec (modelI k x) = modelI k ((D.matrix i p v).mulVec x)) →
  IsHermitianConnection J g C

end Complex

def exists_uniqueType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {α : Type t}
    (D : LocalConnectionData B α),
      exists_uniqueOn D

def metric_compatibleType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {α : Type t}
    (D : LocalConnectionData B α) (C : Connection B)
    (g : (p : M) → LinearMap.BilinForm ℝ (E p)),
      metric_compatibleOn D C g

def complex_compatibleType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] {α : Type t} {k : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E}
    (D : LocalConnectionData B α) (C : Connection B) (J : ComplexStructure B),
      complex_compatibleOn D C J

def hermitian_compatibleType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] {α : Type t} {k : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E}
    (D : LocalConnectionData B α) (C : Connection B) (J : ComplexStructure B)
    (g : HermitianMetric J),
      hermitian_compatibleOn D C J g

end Specs.Geo0702.Core.ConnectionGluing
