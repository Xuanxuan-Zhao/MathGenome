import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseNormalModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_11
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Tube
import Mathlib.Analysis.Calculus.Deriv.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpace
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Basic

noncomputable section
open Set Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.CollapseSpec

variable {X Y : Type*}

/- Invert a tube on its image and send everything else to infinity. -/
open Classical in
def inverse (e : X → Y) (y : Y) : OnePoint X :=
  if h : ∃ x, e x = y then ↑h.choose else ∞

def collapse (e : X → Y) : OnePoint Y → OnePoint X :=
  fun p => p.elim ∞ (inverse e)

variable [TopologicalSpace X] [TopologicalSpace Y]

def family (e : I → X → Y) (p : I × OnePoint Y) : OnePoint X :=
  collapse (e p.1) p.2

def familyContinuous : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B]
    (e : I → A → B), IsOpenEmbedding (fun p : I × A => (p.1, e p.1 p.2)) →
      Continuous (family e)

open JointGeometry.Spectra.Specs Thom
variable {B L : Type} [TopologicalSpace B] [TopologicalSpace L]
  (P : PlaneBundle ℝ B) (m : P.Metric) (Q : PlaneBundle ℝ L) (n : Q.Metric)

abbrev InteriorDisk := {x : Disk P m // x ∉ boundary P m}

def chart (x : InteriorDisk P m) := mk P m x.val

/-- The pointwise specification determines the map even in rank zero. -/
def Law (e : InteriorDisk Q n → InteriorDisk P m)
    (f : BasedMap (space P m) (space Q n)) : Prop :=
  (∀ x, f (chart P m (e x)) = chart Q n x) ∧
    ∀ y ∉ range e, f (chart P m y) = (space Q n).point

def quotientCollapse : Prop :=
  ∀ {B L : Type} [TopologicalSpace B] [TopologicalSpace L]
    [T2Space B] [T2Space L] [CompactSpace B] [CompactSpace L]
    (P : PlaneBundle ℝ B) (m : P.Metric) (Q : PlaneBundle ℝ L) (n : Q.Metric)
    (e : InteriorDisk Q n → InteriorDisk P m), IsOpenEmbedding e →
      ∃! f, Law P m Q n e f

def diskCompact : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (P : PlaneBundle ℝ B) (m : P.Metric), CompactSpace (Disk P m)

def slab : Prop :=
  ∀ {W V Y : Type} [TopologicalSpace W] [CompactSpace W] [TopologicalSpace V]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    (b : W × V → I × Y), IsOpenEmbedding b →
    ∃ H : C(I × OnePoint Y, OnePoint V), (∀ t, H (t,∞) = ∞) ∧
      ∀ {M : Type} (t : I) (a : M × V → Y), Function.Injective a →
      ∀ i : M → W, (∀ z : M × V, (t,a z) = b (i z.1,z.2)) →
        (∀ y, (t,y) ∈ range b → y ∈ range a) →
          ∀ p, H (t,p) = OnePoint.map Prod.snd (collapse a p)

def framed_comparison : Prop :=
  ∀ {A : Type*} [TopologicalSpace A] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [ProperSpace V] [CompactSpace A]
    (p : A) (f g : C(A,OnePoint V)) (hf : f p = ∞) (hg : g p = ∞)
    (U : Set A) (hU : IsClosed U) (hp : p ∉ U)
    (ofF : ∀ x ∉ interior U, f x ≠ ↑(0 : V))
    (ofG : ∀ x ∉ interior U, g x ≠ ↑(0 : V))
    (F J : U → ℝ → V) (hz : ∀ x, F x 0 = 0)
    (hd : ∀ x s, s ∈ I → HasDerivAt (F x) (J x s) s)
    (hc : Continuous (fun z : U × I => J z.1 z.2))
    (h0 : ∀ x : U, f x = ↑(J x 0)) (h1 : ∀ x : U, g x = ↑(F x 1))
    (hn : ∀ x : U, x.val ∈ frontier U → ∀ t : I, t ≠ 0 → F x t ≠ 0),
    f.HomotopicRel g {p}

def rescale : Prop :=
  ∀ {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F J : A → ℝ → E)
    (hz : ∀ x, F x 0 = 0)
    (hd : ∀ x s, s ∈ I → HasDerivAt (F x) (J x s) s)
    (hc : Continuous (fun z : A × I => J z.1 z.2)),
    ∃ H : C(I × A,E), (∀ x, H (0,x) = J x 0) ∧
      (∀ (t : I) x, (t : ℝ) • H (t,x) = F x t) ∧
      (∀ x, H (1,x) = F x 1) ∧
      ∀ x, J x 0 ≠ 0 → (∀ t : I, t ≠ 0 → F x t ≠ 0) →
        ∀ t : I, H (t,x) ≠ 0

def radialPoint (V : PlaneBundle ℝ B) (m : V.Metric) (x : V.Total) : V.Total :=
  ⟨x.1,⟨x.2.proj,(1 + Real.sqrt (normSq V m x))⁻¹ • x.2.snd⟩⟩

/-- The Thom space of a sum in total space coordinates is the one-point
compactification of the twisting bundle pulled back along the normal projection. -/
def Along (V : PlaneBundle ℝ B) {Z : Type} [TopologicalSpace Z]
    (a b : C(Z,B)) (K : Set Z) : Prop :=
  ∃ (T : ∀ z, V.Fiber (a z) ≃ₗ[ℝ] V.Fiber (b z))
    (E : (V.pullback a).Total → V.Total),
    IsOpenEmbedding E ∧
    (∀ z v, E ((V.pullback a).point z v) = V.point (b z) (T z v)) ∧
    (∀ z ∈ K, ∀ v, V.point (b z) (T z v) = V.point (a z) v) ∧
    range E = V.proj ⁻¹' range b ∧
    ∃ C : C(OnePoint V.Total, OnePoint (V.pullback a).Total),
      ⇑C = collapse E ∧ C ∞ = ∞ ∧
      (∀ z, C ↑(E z) = ↑z) ∧ (∀ y, V.proj y ∉ range b → C ↑y = ∞) ∧
      ∀ m : V.Metric, ∃ F : C(space V m, OnePoint (V.pullback a).Total),
        F (space V m).point = ∞ ∧ ∀ x : V.Total,
          ∃ h : normSq V m (radialPoint V m x) ≤ 1,
            F (mk V m ⟨radialPoint V m x,h⟩) = C ↑x

def thomCompactification : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (V : PlaneBundle ℝ B) (m : V.Metric),
    ∃ e : OnePoint V.Total ≃ₜ space V m, e ∞ = (space V m).point ∧
      ∀ x : V.Total, ∃ h : normSq V m (radialPoint V m x) ≤ 1,
        e ↑x = mk V m ⟨radialPoint V m x,h⟩

def transportCollapse : Prop :=
  ∀ {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z] [T2Space B] [CompactSpace B]
    (V : PlaneBundle ℝ B) (a b : C(Z,B)) (K : Set Z) (H : C(Z × I,B)),
    (∀ z, H (z,0) = a z) → (∀ z, H (z,1) = b z) →
    (∀ z ∈ K, ∀ s t, H (z,s) = H (z,t)) → IsOpenEmbedding b → Along V a b K

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.PartitionData P202.MetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential

set_option backward.isDefEq.respectTransparency false in
def smoothTwist : Prop :=
  ∀ {n m : ℕ} {L B : Type} [TopologicalSpace L] [TopologicalSpace B]
    [CompactSpace L] [CompactSpace B]
    (S : SmoothManifold n .euclidean L) (T : SmoothManifold m .euclidean B)
    (i : L → B), IsSmoothEmbedding S T i → n < m →
    ∃ (h : RiemannianMetric T) (g : RiemannianMetric S)
      (D : EmbeddedSubmanifold S T i g h),
      SplittingExists D ∧ ExpZeroDifferential D ∧
      letI := (normalBundle D).topology
      ∀ U : Set B, IsOpen U → range i ⊆ U →
      ∃ (r : L → ℝ) (c : ℝ) (a b : C(NormalVector D,B)),
        ScalarSmooth S.smoothStructure.val r ∧ 0 < c ∧ (∀ x, c < r x) ∧
        (∀ z, a z = i z.proj) ∧ IsOpenEmbedding b ∧ range b ⊆ U ∧
        (∀ z, b z = normalExp D ⟨z.proj, (r z.proj /
          Real.sqrt (r z.proj ^ 2 + squaredLength D z)) • z.snd⟩) ∧
        (∀ x, b (zeroNormal D x) = i x) ∧
        ∀ V : PlaneBundle ℝ B, Along V a b (range (zeroNormal D))

def codimZeroTwist : Prop :=
  ∀ {n m : ℕ} {L B : Type} [TopologicalSpace L] [TopologicalSpace B]
    [CompactSpace B] (S : SmoothManifold n .euclidean L)
    (T : SmoothManifold m .euclidean B) (i : C(L,B)),
    IsSmoothEmbedding S T i → m ≤ n →
    ∀ V : PlaneBundle ℝ B, Along V i i univ

open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData

def addTube {n q : ℕ} {M : Type} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (j : M → Euclidean q)
    (c : ℝ) (z : NormalTotal S j) : Euclidean q :=
  j z.val.1 + (1 + c * ‖z.val.2‖)⁻¹ • z.val.2

def boundedEuclidean : Prop :=
  ∀ {n q : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M)
    (T : SmoothManifold q .euclidean (Euclidean q)),
    euclideanChart q ∈ T.smoothStructure.val →
    ∀ j : M → Euclidean q, IsSmoothEmbedding S T j →
    ∀ U : Set (Euclidean q), IsOpen U → range j ⊆ U →
      ∃ c R : ℝ, 0 < c ∧ IsOpenEmbedding (addTube S j c) ∧
        range (addTube S j c) ⊆ U ∧ (∀ z, ‖addTube S j c z‖ < R) ∧
        ∃ F : C(OnePoint (Euclidean q),OnePoint (NormalTotal S j)),
          ⇑F = collapse (addTube S j c) ∧ F ∞ = ∞ ∧
          (∀ z, F ↑(addTube S j c z) = ↑z) ∧
          (∀ y ∉ range (addTube S j c), F ↑y = ∞) ∧
          ∀ d : ℝ, 0 ≤ d → IsOpenEmbedding (addTube S j d) →
          ∀ G : C(OnePoint (Euclidean q),OnePoint (NormalTotal S j)),
            ⇑G = collapse (addTube S j d) → F.HomotopicRel G {∞}

namespace Relative
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData Specs.Geo06.TubularParametrizations

/-- The actual normal quotient framing is given in the direction from the
standard coordinates. -/
def framedTube : Prop :=
  ∀ {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} [CompactSpace s] (S : SmoothManifold n a s) (T : SmoothManifold m b Y)
    (C : SmoothCollar S) (B : SmoothCollar T)
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S),
    IsSmoothEmbedding S T Subtype.val →
    (∀ p t, (C.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (⟨p.val.val, show p.val ∈ Subtype.val ⁻¹' intrinsicBoundary T from
        h.symm ▸ p.property⟩,t)).val) →
    ∀ N : NormalBundle S T Subtype.val,
    letI := normalTopology N
    ∀ φ : ∀ x : s, Euclidean (m-n) ≃ₗ[ℝ] NormalFiber N x,
    let Φ : s × Euclidean (m-n) → NormalTotal N := fun z => ⟨z.1,φ z.1 z.2⟩
    IsHomeomorph Φ →
    ∃ (τ : NormalizedTube N) (c δ : ℝ), 0 < c ∧ 0 < δ ∧
      (∀ p : intrinsicBoundary S, ∀ t : CollarTime, t.val < δ →
        ∃ L : NormalFiber N p.val ≃ₗ[ℝ] NormalFiber N (C.toHomeomorph (p,t)).val,
        ∀ v, (⟨p.val,v⟩ ∈ τ.tube.source ↔
          ⟨(C.toHomeomorph (p,t)).val,L v⟩ ∈ τ.tube.source) ∧
          (⟨p.val,v⟩ ∈ τ.tube.source →
            ∃ hy : τ.tube.map ⟨p.val,v⟩ ∈ intrinsicBoundary T,
              τ.tube.map ⟨(C.toHomeomorph (p,t)).val,L v⟩ =
                (B.toHomeomorph (⟨_,hy⟩,t)).val)) ∧
      let d := fun z : s × Euclidean (m-n) => Φ (z.1,(1+c*‖z.2‖)⁻¹ • z.2)
      (∀ z, d z ∈ τ.tube.source) ∧ IsOpenEmbedding (τ.tube.map ∘ d) ∧
      (∀ x, τ.tube.map (d (x,0)) = x.val) ∧
      (∀ z, τ.tube.map (d z) ∈ intrinsicBoundary T ↔ z.1.val ∈ intrinsicBoundary T)

def ends : Prop :=
  ∀ {Y V : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set (I × Y)} [CompactSpace s] (b : s × V → I × Y),
    IsOpenEmbedding b → (∀ x, b (x,0) = x.val) →
    (∀ z, (b z).1 ∈ ({0,1} : Set I) ↔ z.1.val.1 ∈ ({0,1} : Set I)) →
    ∃ H : C(I × OnePoint Y,OnePoint V), (∀ t, H (t,∞) = ∞) ∧
      ∀ t ∈ ({0,1} : Set I),
        let a := fun z : {x : s // x.val.1 = t} × V => (b (z.1.val,z.2)).2
        IsOpenEmbedding a ∧
        (∀ z, b (z.1.val,z.2) = (t,a z)) ∧
        ∀ y, H (t,y) = OnePoint.map Prod.snd (collapse a y)

end Relative

/-- The core is the image of the zero section in the compactified total space. -/
def coreImage (P : PlaneBundle ℝ B) (m : P.Metric) : Set (OnePoint P.Total) :=
  OnePoint.some '' {x | Real.sqrt (normSq P m x) = 0}

/-- Test the first-order normal term in local linear frames. The frame
is allowed to vary with both the ray and its parameter. -/
def RayTerm {Z : Type} [TopologicalSpace Z] (P : PlaneBundle ℝ B)
    (f : Z → OnePoint P.Total) (g : I × Z → OnePoint P.Total) : Prop :=
  ∀ x : Z, ∃ W : Set Z, IsOpen W ∧ x ∈ W ∧
    ∃ (n : ℕ) (b : I × W → B)
      (frame : ∀ y : I × W, Euclidean n ≃ₗ[ℝ] P.Fiber (b y))
      (F J : W → ℝ → Euclidean n),
      Continuous (fun z : (I × W) × Euclidean n => P.point (b z.1) (frame z.1 z.2)) ∧
      (∀ w, F w 0 = 0) ∧ (∀ w t, t ∈ I → HasDerivAt (F w) (J w t) t) ∧
      Continuous (fun z : W × I => J z.1 z.2) ∧
      (∀ w, f w.val = ↑(P.point (b (0,w)) (frame (0,w) (J w 0)))) ∧
      (∀ t w, g (t,w.val) = ↑(P.point (b (t,w)) (frame (t,w) (F w t))))

def NormalTerm {A : Type} [TopologicalSpace A] (P : PlaneBundle ℝ B)
    (U : Set A) (ray : I × U → A) (f g : C(A,OnePoint P.Total)) : Prop :=
  RayTerm P (fun x : U => f x.val) (g ∘ ray)

def bundleComparison : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B]
    [T2Space B] [CompactSpace B] (P : PlaneBundle ℝ B) (m : P.Metric)
    (p : A) (f g : C(A,OnePoint P.Total)), f p = ∞ → g p = ∞ →
    ∀ U : Set A, IsClosed U → p ∉ U →
    (∀ x ∉ interior U, f x ∉ coreImage P m) →
    (∀ x ∉ interior U, g x ∉ coreImage P m) →
    ∀ ray : I × U → A, (∀ x, ray (1,x) = x.val) →
    (∀ x : U, x.val ∈ frontier U → ∀ t : I, t ≠ 0 → g (ray (t,x)) ∉ coreImage P m) →
    NormalTerm P U ray f g → f.HomotopicRel g {p}

def fiberScale (V : PlaneBundle ℝ B) (r : ℝ) (x : V.Total) : V.Total :=
  ⟨x.1,⟨x.2.proj,r • x.2.snd⟩⟩

def zeros (V : PlaneBundle ℝ B) (m : V.Metric) : Set V.Total :=
  {z | Real.sqrt (normSq V m z) = 0}

/-- On a neighborhood of the source zero section the target tubular
coordinates along each source ray have the specified vertical derivative. -/
def InCharts {X Y : Type} (N : PlaneBundle ℝ L) (n : N.Metric)
    (P : PlaneBundle ℝ B) (j : N.Total → X) (e : P.Total → Y)
    (u : OnePoint X → OnePoint Y) (l : OnePoint N.Total → OnePoint P.Total) :=
  ∃ W : Set N.Total, IsOpen W ∧ zeros N n ⊆ W ∧
    RayTerm P (fun z : W => l ↑z.val) (fun z =>
      collapse e (u ↑(j (fiberScale N z.1.val z.2.val))))

def transverseChartComparison : Prop :=
  ∀ {X Y L B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace L]
    [T2Space L] [CompactSpace L]
    (N : PlaneBundle ℝ L) (n : N.Metric) (P : PlaneBundle ℝ B) (m : P.Metric)
    (j : N.Total → X) (e : P.Total → Y), IsOpenEmbedding j → IsOpenEmbedding e →
    ∀ (u : C(OnePoint X,OnePoint Y)) (l : C(OnePoint N.Total,OnePoint P.Total)),
    u ∞ = ∞ → l ∞ = ∞ →
    u ⁻¹' (OnePoint.some '' (e '' zeros P m)) = OnePoint.some '' (j '' zeros N n) →
    l ⁻¹' coreImage P m = coreImage N n →
    InCharts N n P j e u l →
    ∃ F G : C(OnePoint X,OnePoint P.Total),
      ⇑F = l ∘ collapse j ∧ ⇑G = collapse e ∘ u ∧ F.HomotopicRel G {∞}

def tubeIndependence : Prop :=
  ∀ {X L : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace L] [T2Space L] [CompactSpace L]
    (N : PlaneBundle ℝ L) (n : N.Metric) (j e : N.Total → X),
    IsOpenEmbedding j → IsOpenEmbedding e →
    (∀ z ∈ zeros N n, j z = e z) →
    InCharts N n N j e id id →
    ∃ F G : C(OnePoint X,OnePoint N.Total),
      ⇑F = collapse j ∧ ⇑G = collapse e ∧ F.HomotopicRel G {∞}

/-- The common parameter space Z gives the identification of normal
coordinates over an isotopy. The twisting fiber starts at a fixed base
map a and follows the given homotopy to the ambient tube at each time. -/
def familyTwist : Prop :=
  ∀ {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    [T2Space B] [CompactSpace B] (V : PlaneBundle ℝ B)
    (a : C(Z,B)) (b : C(I × Z,B)) (H : C((I × Z) × I,B)),
    (∀ y, H (y,0) = a y.2) → (∀ y, H (y,1) = b y) →
    IsOpenEmbedding (fun y : I × Z => (y.1,b y)) →
    ∃ (T : ∀ y : I × Z, V.Fiber (a y.2) ≃ₗ[ℝ] V.Fiber (b y))
      (E : I → (V.pullback a).Total → V.Total),
      (∀ t z v, E t ((V.pullback a).point z v) = V.point (b (t,z)) (T (t,z) v)) ∧
      (∀ y, (∀ s t, H (y,s) = H (y,t)) → ∀ v, V.point (b y) (T y v) = V.point (a y.2) v) ∧
      IsOpenEmbedding (fun z : I × (V.pullback a).Total => (z.1,E z.1 z.2)) ∧
      Continuous (family E) ∧
      ∃ F G : C(OnePoint V.Total,OnePoint (V.pullback a).Total),
        ⇑F = collapse (E 0) ∧ ⇑G = collapse (E 1) ∧ F.HomotopicRel G {∞}

/-- In sum coordinates k inserts the two successive normal variables
into the first tube, and d is a second choice of composite tube. -/
def nestedComparison : Prop :=
  ∀ {X Z L : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Z] [TopologicalSpace L] [T2Space L] [CompactSpace L]
    (N Q : PlaneBundle ℝ L) (n : (N.sum Q).Metric)
    (j : Z → X) (k : (N.sum Q).Total → Z) (d : (N.sum Q).Total → X),
    IsOpenEmbedding j → IsOpenEmbedding k → IsOpenEmbedding d →
    (∀ z ∈ zeros (N.sum Q) n, j (k z) = d z) →
    InCharts (N.sum Q) n (N.sum Q) (j ∘ k) d id id →
    ∃ F G : C(OnePoint X,OnePoint (N.sum Q).Total),
      ⇑F = collapse k ∘ collapse j ∧ ⇑G = collapse d ∧ F.HomotopicRel G {∞}

end IndexGeometry.TOP05.CollapseSpec
end

noncomputable section
open Set Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.CollapseSpec
open JointGeometry.Spectra.Specs Thom
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open SmoothManifolds.BundleData P202.CurveConnectionData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Geometry
variable {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] {n m k d : ℕ}

/-- A presentation indexed by the given manifolds and embedding. The plane
coordinates present the actual cokernel of the differential. -/
structure Coordinates (S : SmoothManifold n .euclidean L)
    (T : SmoothManifold m .euclidean X) (i : C(L,X)) where
  emb : IsSmoothEmbedding S T i
  E : L → Type
  [group : ∀ x, AddCommGroup (E x)]
  [moduleE : ∀ x, Module ℝ (E x)]
  [top : TopologicalSpace (Bundle.TotalSpace (Euclidean (m-n)) E)]
  ι : Type
  bundle : SmoothVectorBundle S (m-n) ι E
  model : NormalModel (m-n) E
  di : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (i x)
  diff : ∀ x, IsDifferential S T i x (di x)
  q : ∀ x, TangentSpace T (i x) →ₗ[ℝ] model.plane.Fiber x
  onto : ∀ x, Function.Surjective (q x)
  ker : ∀ x, LinearMap.ker (q x) = LinearMap.range (di x)

attribute [instance] Coordinates.group Coordinates.moduleE Coordinates.top
variable {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
  {i : C(L,X)}
abbrev Coordinates.N (A : Coordinates S T i) := A.model.plane
abbrev Coordinates.Z (A : Coordinates S T i) := Bundle.TotalSpace (Euclidean (m-n)) A.E

def Vertical (A : Coordinates S T i) (x : L) (c : ℝ → X) (v : A.N.Fiber x) : Prop :=
  ∃ (h : c 0 = i x) (w : TangentSpace T (c 0)),
    HasVelocityWithinAt T c univ 0 w ∧ A.q x (h ▸ w) = v

def Tubular (A : Coordinates S T i) (j : C(A.N.Total,X)) : Prop :=
  IsOpenEmbedding j ∧ (∀ x, j (A.N.point x 0) = i x) ∧
  IsSmoothMap A.bundle.totalManifold T (j ∘ A.model.total) ∧
  (∀ x : L, ∃ r : X → A.Z,
    ManifoldSmoothAt T.smoothStructure.val A.bundle.totalManifold.smoothStructure.val r (i x) ∧
    ∀ᶠ z in 𝓝 (A.N.point x 0), r (j z) = A.model.total.symm z) ∧
  ∀ x (v : A.N.Fiber x), Vertical A x (fun t => j (A.N.point x (t • v))) v

abbrev SumAt (N : PlaneBundle ℝ L) (V : PlaneBundle ℝ X) (i : C(L,X)) :=
  N.sum (V.pullback i)

def pairAt (N : PlaneBundle ℝ L) (V : PlaneBundle ℝ X) (i : C(L,X))
    (x : L) (u : N.Fiber x) (v : V.Fiber (i x)) : (SumAt N V i).Total :=
  let W := V.pullback i
  (SumAt N V i).point x (PlaneBundle.Assembly.fiberEquiv (N.rank.prodMk W.rank)
    (fun a => (N.jointLeft W a).sum (N.jointRight W a)) x (u,v))

/-- A twisted tube is fiber-linear on the twist, with the given
identification at the zero section. -/
def Inserts (N : PlaneBundle ℝ L) (V : PlaneBundle ℝ X) (i : C(L,X))
    (j : C(N.Total,X)) (k : (SumAt N V i).Total → V.Total) : Prop :=
  IsOpenEmbedding k ∧
  (∀ z : N.Total, ∃ e : V.Fiber (i (N.proj z)) ≃ₗ[ℝ] V.Fiber (j z),
    ∀ v, k (pairAt N V i (N.proj z) (N.vector z) v) = V.point (j z) (e v)) ∧
  ∀ x v, k (pairAt N V i x 0 v) = V.point (i x) v

/- Radial coordinates in the actual quotient. The exceptional branch
is excluded by the radial inequality in the proof. -/
open Classical in
def radialClass (V : PlaneBundle ℝ X) (g : V.Metric) (p : OnePoint V.Total) : space V g :=
  p.elim (space V g).point fun x =>
    if h : normSq V g (radialPoint V g x) ≤ 1 then mk V g ⟨radialPoint V g x,h⟩
    else (space V g).point

def Represents {V : PlaneBundle ℝ X} {W : PlaneBundle ℝ L} {g : V.Metric} {h : W.Metric}
    (a : OnePoint V.Total → OnePoint W.Total) (F : BasedMap (space V g) (space W h)) :=
  ∀ p, F (radialClass V g p) = radialClass W h (a p)

def Twisted (N : PlaneBundle ℝ L) (V : PlaneBundle ℝ X) (i : C(L,X))
    (j : C(N.Total,X)) : Prop :=
  Nonempty (SumAt N V i).Metric ∧ Nonempty V.Metric ∧
  (∃ k, Inserts N V i j k) ∧
  ∀ k, Inserts N V i j k → ∀ (g : V.Metric) (h : (SumAt N V i).Metric),
    ∃! F : BasedMap (space V g) (space (SumAt N V i) h), Represents (collapse k) F

def construction : Prop :=
  ∀ {n m : ℕ} {L X : Type} [TopologicalSpace L] [TopologicalSpace X]
    [CompactSpace L] [CompactSpace X]
    (S : SmoothManifold n .euclidean L) (T : SmoothManifold m .euclidean X)
    (i : C(L,X)), IsSmoothEmbedding S T i →
    ∃ A : Coordinates S T i, (∀ U : Set X, IsOpen U → range i ⊆ U →
      ∃ j, Tubular A j ∧ range j ⊆ U) ∧
      ∀ j, Tubular A j → ∀ V : PlaneBundle ℝ X, Twisted A.N V i j

def independence : Prop :=
  ∀ {n m : ℕ} {L X : Type} [TopologicalSpace L] [TopologicalSpace X]
    [CompactSpace L] [CompactSpace X]
    {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
    {i : C(L,X)} (A : Coordinates S T i) (j j' : C(A.N.Total,X)),
    Tubular A j → Tubular A j' →
    ∀ (V : PlaneBundle ℝ X) (k k' : (SumAt A.N V i).Total → V.Total),
    Inserts A.N V i j k → Inserts A.N V i j' k' →
    ∀ (g : V.Metric) (h : (SumAt A.N V i).Metric)
      (F G : BasedMap (space V g) (space (SumAt A.N V i) h)),
    Represents (collapse k) F → Represents (collapse k') G →
    F.hom.HomotopicRel G.hom {(space V g).point}

def rebase {k : ℕ} (R : SmoothManifold k .euclidean Y) {y z : Y} (e : y = z)
    (u : TangentSpace R y) : TangentSpace R z := e ▸ u

/-- Exactness of the transverse tangent square. The ambient differential
surjects onto the target normal space and its kernel there is the
tangent space of the inverse image. -/
def transverse : Prop :=
  ∀ {n m k d : ℕ} {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace L] [CompactSpace B]
    [CompactSpace X] [CompactSpace Y]
    {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
    {R : SmoothManifold k .euclidean B} {U : SmoothManifold d .euclidean Y}
    {i : C(L,X)} {b : C(B,Y)} (A : Coordinates S T i) (D : Coordinates R U b)
    (f : C(X,Y)) (g : C(L,B)) (e : ∀ x, f (i x) = b (g x)),
    IsSmoothMap T U f → IsSmoothMap S R g → f ⁻¹' range b = range i →
    ∀ df : ∀ y, TangentSpace T y →ₗ[ℝ] TangentSpace U (f y),
    (∀ y, IsDifferential T U f y (df y)) →
    let r := fun x w => D.q (g x) (rebase U (e x) (df (i x) w))
    (∀ x, Function.Surjective (r x) ∧ ∀ w, r x w = 0 ↔ w ∈ LinearMap.range (A.di x)) →
    ∃ νmap : ∀ x, A.N.Fiber x ≃ₗ[ℝ] D.N.Fiber (g x),
    (∀ x w, νmap x (A.q x w) = r x w) ∧
    ∀ (j : C(A.N.Total,X)) (j' : C(D.N.Total,Y)), Tubular A j → Tubular D j' →
    (∃ l : A.N.Total → D.N.Total,
      (∀ x u, l (A.N.point x u) = D.N.point (g x) (νmap x u)) ∧
      Continuous (OnePoint.map l) ∧
      ∃ F G : C(OnePoint X,OnePoint D.N.Total),
        ⇑F = OnePoint.map l ∘ collapse j ∧ ⇑G = collapse j' ∘ OnePoint.map f ∧
        F.HomotopicRel G {∞}) ∧
    ∀ V : PlaneBundle ℝ Y, ∀ p t, Inserts A.N (V.pullback f) i j p → Inserts D.N V b j' t →
    ∃ l : (SumAt A.N (V.pullback f) i).Total → (SumAt D.N V b).Total,
      (∀ x u v, l (pairAt A.N (V.pullback f) i x u v) =
        pairAt D.N V b (g x) (νmap x u) (Eq.ndrec (motive := V.Fiber) v (e x))) ∧
      ∀ (mV : V.Metric) (mA : (SumAt A.N (V.pullback f) i).Metric)
        (mD : (SumAt D.N V b).Metric),
      ∃ (P : BasedMap (space (V.pullback f) (pullbackMetric V mV f))
           (space (SumAt A.N (V.pullback f) i) mA))
        (Q : BasedMap (space V mV) (space (SumAt D.N V b) mD))
        (H : BasedMap (space (SumAt A.N (V.pullback f) i) mA) (space (SumAt D.N V b) mD)),
        Represents (collapse p) P ∧ Represents (collapse t) Q ∧ Represents (OnePoint.map l) H ∧
        (H.comp P).hom.HomotopicRel (Q.comp (pullbackMap V mV f)).hom
          {(space (V.pullback f) (pullbackMetric V mV f)).point}

/-- The maximum of the radii of the two normal coordinates. -/
def productRadius (P Q : PlaneBundle ℝ L) (m : P.Metric) (n : Q.Metric) (z : (P.sum Q).Total) :=
  let x := (P.sum Q).proj z
  let pair := (PlaneBundle.Assembly.fiberEquiv (P.rank.prodMk Q.rank)
    (fun i => (P.jointLeft Q i).sum (P.jointRight Q i)) x).symm ((P.sum Q).vector z)
  max (Real.sqrt (normSq P m (P.point x pair.1))) (Real.sqrt (normSq Q n (Q.point x pair.2)))

/-- A product of open normal disks can be used in the two successive
collapses. In round coordinates this gives the same map on the quotient. -/
def productDisks : Prop :=
  ∀ {L X Y : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace Y]
    (P Q : PlaneBundle ℝ L) (m : P.Metric) (n : Q.Metric) (r : (P.sum Q).Metric)
    (j : Y → X) (k : (P.sum Q).Total → Y), IsOpenEmbedding j → IsOpenEmbedding k →
    let S := P.sum Q
    let B := {z // productRadius P Q m n z < 1}
    ∃ (p : S.Total ≃ₜ B) (e : B ≃ₜ InteriorDisk S r) (F : C(OnePoint X,space S r)),
      (∀ z, (p z).val = fiberScale S (1 + productRadius P Q m n z)⁻¹ z ∧
        (e (p z)).val.val = radialPoint S r z) ∧
      (∀ x, F x = radialClass S r (collapse k (collapse j x))) ∧
      (∀ u, F ↑(j (k (p.symm u))) = chart S r (e u)) ∧
      (∀ x ∉ range (j ∘ k), F ↑x = (space S r).point) ∧ F ∞ = (space S r).point

/-- The splitting is specified on the two vertical families. The outer
normal is the second coordinate, followed by the original twist. -/
def composition : Prop :=
  ∀ {n m d : ℕ} {L B X : Type} [TopologicalSpace L] [TopologicalSpace B]
    [TopologicalSpace X] [CompactSpace L] [CompactSpace B] [CompactSpace X]
    {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean B}
    {U : SmoothManifold d .euclidean X} {i : C(L,B)} {b : C(B,X)}
    (A : Coordinates S T i) (D : Coordinates T U b) (C : Coordinates S U (b.comp i))
    (a : C(A.N.Total,B)) (j : C(D.N.Total,X)) (c : C(C.N.Total,X)),
    Tubular A a → Tubular D j → Tubular C c →
    ∃ s : ∀ x, C.N.Fiber x ≃ₗ[ℝ] (A.N.Fiber x × D.N.Fiber (i x)),
      (∀ x, (∀ u, Vertical C x (fun t => b (a (A.N.point x (t • u)))) ((s x).symm (u,0))) ∧
        ∀ v, Vertical C x (fun t => j (D.N.point (i x) (t • v))) ((s x).symm (0,v))) ∧
    (∀ t, Inserts A.N D.N i a t →
      ∃ l : C.N.Total ≃ₜ (SumAt A.N D.N i).Total,
        (∀ x w, l (C.N.point x w) = pairAt A.N D.N i x (s x w).1 (s x w).2) ∧
        ∃ F G : C(OnePoint X, OnePoint (SumAt A.N D.N i).Total),
          ⇑F = OnePoint.map l ∘ collapse c ∧ ⇑G = collapse t ∘ collapse j ∧
          F.HomotopicRel G {∞}) ∧
    ∀ V : PlaneBundle ℝ X, ∀ p t r,
      Inserts D.N V b j p → Inserts A.N (SumAt D.N V b) i a t → Inserts C.N V (b.comp i) c r →
    ∃ l : (SumAt C.N V (b.comp i)).Total ≃ₜ (SumAt A.N (SumAt D.N V b) i).Total,
      (∀ x u v, l (pairAt C.N V (b.comp i) x u v) =
        pairAt A.N (SumAt D.N V b) i x (s x u).1
          ((PlaneBundle.Assembly.fiberEquiv (D.N.rank.prodMk (V.pullback b).rank)
            (fun a => (D.N.jointLeft (V.pullback b) a).sum
              (D.N.jointRight (V.pullback b) a)) (i x)) ((s x u).2,v))) ∧
      ∀ (mV : V.Metric) (mD : (SumAt D.N V b).Metric)
        (mA : (SumAt A.N (SumAt D.N V b) i).Metric) (mC : (SumAt C.N V (b.comp i)).Metric),
      ∃ (P : BasedMap (space V mV) (space (SumAt D.N V b) mD))
        (Q : BasedMap (space (SumAt D.N V b) mD) (space (SumAt A.N (SumAt D.N V b) i) mA))
        (R : BasedMap (space V mV) (space (SumAt C.N V (b.comp i)) mC))
        (H : BasedMap (space (SumAt C.N V (b.comp i)) mC) (space (SumAt A.N (SumAt D.N V b) i) mA)),
        Represents (collapse p) P ∧ Represents (collapse t) Q ∧ Represents (collapse r) R ∧
        Represents (OnePoint.map l) H ∧
        (H.comp R).hom.HomotopicRel (Q.comp P).hom {(space V mV).point}

/-- For the actual inverse image the tangent-square hypotheses follow
from transversality alone, including when the inverse image is empty. -/
def inverseImage : Prop :=
  ∀ {m d k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (T : SmoothManifold m .euclidean X)
    (U : SmoothManifold d .euclidean Y) {s : Set Y} [CompactSpace s]
    (R : SmoothManifold k .euclidean s) (f : C(X,Y)),
    IsSmoothEmbedding R U Subtype.val → IsSmoothMap T U f →
    SmoothManifolds.TransversePreimageData.IsTransverse T U R f →
    let i : C(↥(f ⁻¹' s),X) := ⟨Subtype.val,continuous_subtype_val⟩
    let b : C(s,Y) := ⟨Subtype.val,continuous_subtype_val⟩
    let g : C(↥(f ⁻¹' s),s) := ⟨fun z => ⟨f z.val,z.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    CompactSpace ↥(f ⁻¹' s) ∧ f ⁻¹' range b = range i ∧
    ∃ (P : SmoothManifold (m - (d-k)) .euclidean (f ⁻¹' s))
      (df : ∀ y, TangentSpace T y →ₗ[ℝ] TangentSpace U (f y)),
      IsSmoothEmbedding P T i ∧ IsSmoothMap P R g ∧
      (∀ y, IsDifferential T U f y (df y)) ∧
      ∀ (A : Coordinates P T i) (D : Coordinates R U b) (x : ↥(f ⁻¹' s)),
        let r := fun w => D.q (g x) (df (i x) w)
        Function.Surjective r ∧ ∀ w, r w = 0 ↔ w ∈ LinearMap.range (A.di x)

def NormalAt (S : SmoothManifold n .euclidean L) (T : SmoothManifold m .euclidean X)
    (N : PlaneBundle ℝ L) (f : L → X) (b : N.Total → X) : Prop :=
  ∃ (i : C(L,X)) (A : Coordinates S T i) (j : C(A.N.Total,X)),
    ⇑i = f ∧ Tubular A j ∧ ∃ e : A.N = N, ∀ z, b (e ▸ z) = j z

/-- A common normal space and the twist transported from time zero.
The linear maps at u = 0 identify the twisting fibers along the isotopy. -/
def TransportedFamily (N : PlaneBundle ℝ L) (i : C(L,X)) (b : I × N.Total → X)
    (V : PlaneBundle ℝ X) : Prop :=
  let W := SumAt N V i
  ∃ (k : I → W.Total → V.Total)
    (τ : ∀ (t : I) (x : L) (u : N.Fiber x), V.Fiber (i x) ≃ₗ[ℝ] V.Fiber (b (t,N.point x u))),
    IsOpenEmbedding (fun z : I × W.Total => (z.1,k z.1 z.2)) ∧
    (∀ t x u v, k t (pairAt N V i x u v) = V.point (b (t,N.point x u)) (τ t x u v)) ∧
    (∀ x v, k 0 (pairAt N V i x 0 v) = V.point (i x) v) ∧
    ∀ (g : V.Metric) (h : W.Metric),
      ∃ H : C(I × space V g,space W h),
        (∀ t, H (t,(space V g).point) = (space W h).point) ∧
        ∀ t z, H (t,radialClass V g z) = radialClass W h (collapse (k t) z)

def FramedFamily (N : PlaneBundle ℝ L) (b : I × N.Total → X) : Prop :=
  ∀ {k : ℕ} (φ : ∀ _t : I, ∀ x, Euclidean k ≃ₗ[ℝ] N.Fiber x),
    IsHomeomorph (fun z : I × (L × Euclidean k) =>
      (z.1,N.point z.2.1 (φ z.1 z.2.1 z.2.2))) →
    let a := fun (t : I) (z : L × Euclidean k) => b (t,N.point z.1 (φ t z.1 z.2))
    (∀ t, IsOpenEmbedding (a t)) ∧
      ∃ H : C(I × OnePoint X,OnePoint (Euclidean k)), (∀ t, H (t,∞) = ∞) ∧
        ∀ t y, H (t,y) = OnePoint.map Prod.snd (collapse (a t) y)

def smoothIsotopy : Prop :=
  ∀ {n m : ℕ} {L X : Type} [TopologicalSpace L] [TopologicalSpace X] [CompactSpace L]
    (S : SmoothManifold n .euclidean L) (T : SmoothManifold m .euclidean X)
    (i : I × L → X), JointTopology.IsEmbeddingIsotopy S T i →
    ∀ U : Set X, IsOpen U → range i ⊆ U →
    ∃ (N : PlaneBundle ℝ L) (b : I × N.Total → X) (i₀ : C(L,X)),
      (∀ x, i₀ x = i (0,x)) ∧ IsOpenEmbedding (fun z => (z.1,b z)) ∧
      range b ⊆ U ∧ (∀ t x, b (t,N.point x 0) = i (t,x)) ∧
      (∀ t, NormalAt S T N (fun x => i (t,x)) (fun z => b (t,z))) ∧
      Continuous (family (fun t z => b (t,z))) ∧ FramedFamily N b ∧
      (CompactSpace X → ∀ V : PlaneBundle ℝ X, TransportedFamily N i₀ b V)

/-- If the two tube choices use different bundle models, compare them by
the unique identification induced by the ambient tangent quotient. -/
def normalChange : Prop :=
  ∀ {n m : ℕ} {L X : Type} [TopologicalSpace L] [TopologicalSpace X] [CompactSpace L]
    {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
    {i : C(L,X)} (A D : Coordinates S T i) (j : C(A.N.Total,X)) (d : C(D.N.Total,X)),
    Tubular A j → Tubular D d →
    ∃ (l : ∀ x, A.N.Fiber x ≃ₗ[ℝ] D.N.Fiber x) (E : A.N.Total ≃ₜ D.N.Total),
      (∀ x w, l x (A.q x w) = D.q x w) ∧
      (∀ x u, E (A.N.point x u) = D.N.point x (l x u)) ∧
      ∃ F G : C(OnePoint X,OnePoint D.N.Total),
        ⇑F = OnePoint.map E ∘ collapse j ∧ ⇑G = collapse d ∧
        F.HomotopicRel G {∞} ∧
        ∀ {k : ℕ} (φ : L × Euclidean k ≃ₜ A.N.Total),
          ∃ f g : C(OnePoint X,OnePoint (Euclidean k)),
            ⇑f = OnePoint.map Prod.snd ∘ collapse (j ∘ φ) ∧
            ⇑g = OnePoint.map Prod.snd ∘ collapse (d ∘ E ∘ φ) ∧ f.HomotopicRel g {∞}

/-- The untwisted collapse comparison also holds in a noncompact ambient
chart. A fixed framing gives the same comparison after projection. -/
def plainIndependence : Prop :=
  ∀ {n m : ℕ} {L X : Type} [TopologicalSpace L] [TopologicalSpace X] [CompactSpace L]
    {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
    {i : C(L,X)} (A : Coordinates S T i) (j d : C(A.N.Total,X)),
    Tubular A j → Tubular A d →
    ∃ F G : C(OnePoint X,OnePoint A.N.Total),
      ⇑F = collapse j ∧ ⇑G = collapse d ∧ F.HomotopicRel G {∞} ∧
      ∀ {k : ℕ} (φ : L × Euclidean k ≃ₜ A.N.Total),
        ∃ f g : C(OnePoint X,OnePoint (Euclidean k)),
          ⇑f = OnePoint.map Prod.snd ∘ collapse (j ∘ φ) ∧
          ⇑g = OnePoint.map Prod.snd ∘ collapse (d ∘ φ) ∧ f.HomotopicRel g {∞}

open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData Specs.Geo06.TubularParametrizations
open Specs.Geo06.NeatNormalBundle
open scoped QuotientGroup

def BoundaryFrame {V W E F : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]
    (J : V →ₗ[ℝ] W) (onBoundary : W → E)
    (vertical : E → F → Prop) (sameClass : W → F → Prop) : Prop :=
  ∃ ψ : E ≃ₗ[ℝ] (W ⧸ J.range), (∀ u, ψ.symm (J.range.mkQ u) = onBoundary u) ∧
    ∀ v, ∃ w, vertical v w ∧ ∀ u, J.range.mkQ u = ψ v ↔ sameClass u w

/-- A single collared tube gives the two induced quotient framings
and a based homotopy whose restrictions use precisely those slices. -/
def bordism : Prop :=
  ∀ {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] {s : Set (I × Y)} [CompactSpace s]
    (S : SmoothManifold n a s) (T : SmoothManifold m b (I × Y))
    (C : SmoothCollar S) (B : SmoothCollar T)
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S),
    intrinsicBoundary T = Prod.fst ⁻¹' ({0,1} : Set I) →
    IsSmoothEmbedding S T Subtype.val →
    (∀ p t, (C.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (boundaryInclusion h p,t)).val) →
    ∀ N : NormalBundle S T Subtype.val,
    letI := normalTopology N
    ∀ φ : ∀ x : s, Euclidean (m-n) ≃ₗ[ℝ] NormalFiber N x,
    IsHomeomorph (fun z : s × Euclidean (m-n) => (⟨z.1,φ z.1 z.2⟩ : NormalTotal N)) →
    ∃ (τ : NormalizedTube N) (c δ : ℝ), 0 < c ∧ 0 < δ ∧
      (∀ p : intrinsicBoundary S, ∀ t : CollarTime, t.val < δ →
        ∃ L : NormalFiber N p.val ≃ₗ[ℝ] NormalFiber N (C.toHomeomorph (p,t)).val,
        ∀ v, (⟨p.val,v⟩ ∈ τ.tube.source ↔
          ⟨(C.toHomeomorph (p,t)).val,L v⟩ ∈ τ.tube.source) ∧
          (⟨p.val,v⟩ ∈ τ.tube.source →
            ∃ hy : τ.tube.map ⟨p.val,v⟩ ∈ intrinsicBoundary T,
              τ.tube.map ⟨(C.toHomeomorph (p,t)).val,L v⟩ =
                (B.toHomeomorph (⟨_,hy⟩,t)).val)) ∧
      let d := fun z : s × Euclidean (m-n) =>
        (⟨z.1,φ z.1 ((1+c*‖z.2‖)⁻¹ • z.2)⟩ : NormalTotal N)
      let j := τ.tube.map ∘ d
      (∀ z, d z ∈ τ.tube.source) ∧ IsOpenEmbedding j ∧
      (∃ (BS : InducedBoundary S) (BT : InducedBoundary T)
         (NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h)),
        HasCanonicalNormalComparison BS BT h N NB ∧
        ∀ p : intrinsicBoundary S,
          @BoundaryFrame (TangentSpace BS.manifold p)
            (TangentSpace BT.manifold (boundaryInclusion h p)) (Euclidean (m-n))
            (TangentSpace T p.val.val) inferInstance inferInstance inferInstance
            inferInstance inferInstance inferInstance (NB.differential p)
            (fun u => (φ p.val).symm (normalProjection N p.val (ambientBoundaryDifferential BT h p u)))
            (fun v w => τ.tube.IsVerticalImage p.val (φ p.val v) w)
            (fun u w => normalProjection N p.val (ambientBoundaryDifferential BT h p u) =
              normalProjection N p.val w)) ∧
      ∃ H : C(I × OnePoint Y,OnePoint (Euclidean (m-n))), (∀ t, H (t,∞) = ∞) ∧
        ∀ t ∈ ({0,1} : Set I),
          let e := fun z : {x : s // x.val.1 = t} × Euclidean (m-n) => (j (z.1.val,z.2)).2
          IsOpenEmbedding e ∧ (∀ z, j (z.1.val,z.2) = (t,e z)) ∧
            ∀ y, H (t,y) = OnePoint.map Prod.snd (collapse e y)

end Geometry
end IndexGeometry.TOP05.CollapseSpec
end
