import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Quantize

noncomputable section
open JointExpansions.AN19
namespace IndexGeometry.GEO12.Psi
open Sobolev.Scale
variable {M : Manifold} {D T : SmoothBundle M ℂ} {d : IndexGeometry.GEO12.PositiveDensity M}

/-- Graph of the continuous extension on the union of Sobolev spaces. -/
def DistributionGraph (ν : Sobolev.DensityMeasure d) (A : Sobolev.Partition D Set.univ)
    (B : Sobolev.Partition T Set.univ) (m : ℝ) (P : Action D T)
    (u : Distn D d) (v : Distn T d) : Prop :=
  ∃ (r : ℝ) (X : Sobolev.Scale.Model d A r) (Y : Sobolev.Scale.Model d B (r-m))
    (L : X.V →L[ℂ] Y.V) (x : X.V), ExtendsAction ν X Y P L ∧
      (X.e.symm x).val = u ∧ (Y.e.symm (L x)).val = v

def HasOrder (m : ℝ) (P : Action D T) : Prop :=
  ∃ (C : Presentation D T) (K : BundleKernel C.src C.dst), Acts C K P ∧ BundleCalculus.Proper m K
end IndexGeometry.GEO12.Psi

namespace Specs.IndexGeometry.GEO12.EllipticRegularity
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi
open _root_.IndexGeometry.GEO12.Sobolev.Scale

def kernel : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {P : Action D T}, Elliptic m P → ∀ C : Presentation D T,
  ∃ K : BundleKernel C.src C.dst, Acts C K P ∧ ClassicalKernel m K ∧ BundleCalculus.Proper m K ∧
    ∀ z : PuncturedCotangent C.atlas, ∃ h : T.rank = D.rank, squareElliptic m K h z

def inverse : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {P : Action D T}, Elliptic m P →
  ∃ Q : Action T D, HasOrder (-m) Q ∧
    _root_.IndexGeometry.GEO12.Psi.Smoothing (Q.comp P - LinearMap.id) ∧ _root_.IndexGeometry.GEO12.Psi.Smoothing (P.comp Q - LinearMap.id)

def graph : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {P : Action D T}, IsClassical m P →
  ∀ {d : _root_.IndexGeometry.GEO12.PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    (A : Sobolev.Partition D Set.univ) (B : Sobolev.Partition T Set.univ) (u : Distn D d),
    ∃! v, DistributionGraph ν A B m P u v

def estimate : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {P : Action D T}, Elliptic m P →
  ∀ {d : _root_.IndexGeometry.GEO12.PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    (A : Sobolev.Partition D Set.univ) (B : Sobolev.Partition T Set.univ) (s : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ u v, DistributionGraph ν A B m P u v → v ∈ Sobolev.H B s →
      u ∈ Sobolev.H A (s+m) ∧ (Sobolev.hNorm A (s+m) u).toReal ≤
        C * ((Sobolev.hNorm B s v).toReal + (Sobolev.hNorm A (s+m-1) u).toReal)
end Specs.IndexGeometry.GEO12.EllipticRegularity

namespace IndexGeometry.GEO12.Blocks
open Psi Sobolev.Scale
variable {ι : Type} [Fintype ι] {N : ι → Manifold}
structure Base (N : ι → Manifold) where
  d : ∀ i, IndexGeometry.GEO12.PositiveDensity (N i)
  ν : ∀ i, Sobolev.DensityMeasure (d i)
structure Family (b : Base N) where
  E : ∀ i, SmoothBundle (N i) ℂ
  A : ∀ i, Sobolev.Partition (E i) Set.univ

variable {b : Base N}
abbrev Sec (D : Family b) := ∀ i, (D.E i).sections
abbrev Op (D T : Family b) := Sec D →ₗ[ℂ] Sec T
abbrev Dis (D : Family b) := ∀ i, Distn (D.E i) (b.d i)
abbrev Models (D : Family b) (r : ℝ) := ∀ i, Sobolev.Scale.Model (b.d i) (D.A i) r
variable {D T : Family b} {r t : ℝ}
abbrev Vec (X : Models D r) := ∀ i, (X i).V
def dist (X : Models D r) (x : Vec X) : Dis D := fun i => ((X i).e.symm (x i)).val
def Mem (D : Family b) (r : ℝ) (u : Dis D) := ∀ i, u i ∈ Sobolev.H (D.A i) r
def size (D : Family b) (r : ℝ) (u : Dis D) :=
  ∑ i, (Sobolev.hNorm (D.A i) r (u i)).toReal
def diag (P : ∀ i, Action (D.E i) (T.E i)) : Op D T :=
  LinearMap.pi fun i => (P i).comp (LinearMap.proj i)
def Ext (X : Models D r) (Y : Models T t) (P : Op D T) (L : Vec X →L[ℂ] Vec Y) :=
  ∀ (f : Sec D) (x : Vec X), (∀ i, Regular (b.ν i) (f i).val (dist X x i)) →
    ∀ i, Regular (b.ν i) (P f i).val (dist Y (L x) i)
/-- Sobolev characterization of smoothing on the finite disjoint union.
The map can mix all input and output components. -/
def Residual (P : Op D T) := ∀ {r t : ℝ} (X : Models D r) (Y : Models T t),
  ∃ L, Ext X Y P L
def Graph (m : ℝ) (P : Op D T) (u : Dis D) (v : Dis T) :=
  ∃ (r : ℝ) (X : Models D r) (Y : Models T (r-m)) (L : Vec X →L[ℂ] Vec Y)
    (x : Vec X), Ext X Y P L ∧ dist X x = u ∧ dist Y (L x) = v
end IndexGeometry.GEO12.Blocks

namespace Specs.IndexGeometry.GEO12.EllipticRegularity
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi _root_.IndexGeometry.GEO12.Blocks
def coupledInverse : Prop := ∀ {ι : Type} [Fintype ι] {N : ι → Manifold},
  (∀ i, Closed (N i)) → ∀ {b : Base N} {D T : Family b} {m : ℝ}
  (P : ∀ i, Action (D.E i) (T.E i)), (∀ i, Elliptic m (P i)) →
  ∀ R : Op D T, Residual R →
  ∃ Q : ∀ i, Action (T.E i) (D.E i), (∀ i, HasOrder (-m) (Q i)) ∧
    Residual ((diag Q).comp (diag P + R) - LinearMap.id) ∧
    Residual ((diag P + R).comp (diag Q) - LinearMap.id)

def coupledEstimate : Prop := ∀ {ι : Type} [Fintype ι] {N : ι → Manifold},
  (∀ i, Closed (N i)) → ∀ {b : Base N} {D T : Family b} {m : ℝ}
  (P : ∀ i, Action (D.E i) (T.E i)), (∀ i, Elliptic m (P i)) →
  ∀ R : Op D T, Residual R →
  (∀ u, ∃! v, Graph m (diag P + R) u v) ∧
  ∀ s : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ u v, Graph m (diag P + R) u v → Mem T s v →
    Mem D (s+m) u ∧ size D (s+m) u ≤ C * (size T s v + size D (s+m-1) u)
end Specs.IndexGeometry.GEO12.EllipticRegularity

namespace IndexGeometry.GEO12.Blocks
open Psi
open P102.U4 (WholeTests coefficientTestProduct)
open scoped ContDiff
variable {M N : Manifold} {D U : SmoothBundle M ℂ} {V T : SmoothBundle N ℂ}

/-- Local kernel criterion with the density absorbed in the input variable.
After multiplication by two arbitrary chart cutoffs the coefficient is smooth
on the entire Euclidean product (extension by zero). -/
def LocalSmooth (C : Presentation D U) (B : Presentation V T)
    (R : D.sections →ₗ[ℂ] T.sections) : Prop :=
  ∀ (i : B.atlas.Index) (j : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank)
    (χ : TestSpace (patch B.atlas i)) (η : TestSpace (patch C.atlas j)),
    ∃ g : E N.dim × E M.dim → ℂ, ContDiff ℝ ∞ g ∧
    ∀ (u : WholeTests M.dim ℂ) (v : WholeTests N.dim ℂ) (f : D.sections),
      sectionSupport f ⊆ C.base ⁻¹' (C.atlas.chart j).source →
      (∀ x, C.base x ∈ (C.atlas.chart j).source → ∀ c,
        (if c = b then coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ η else 0)
          (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (f.val x) c) →
      (∑ c, testPairing (fun t =>
        let y := B.base.symm ((B.atlas.chart i).symm t)
        T.coord (B.center i) y ((R f).val y) c)
        (if c = a then coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ else 0 : TestSpace (patch B.atlas i))) =
      ∫ z, g z * (v z.1 * u z.2) ∂(euclideanVolume N.dim).prod (euclideanVolume M.dim)

variable {ι : Type} [Fintype ι] {L : ι → Manifold} {b : Base L} {F G : Family b}
abbrev Entries (F G : Family b) := ∀ i j, (F.E j).sections →ₗ[ℂ] (G.E i).sections
def matrix (R : Entries F G) : Op F G :=
  LinearMap.pi fun i => ∑ j, (R i j).comp (LinearMap.proj j)

def SmoothError (P : Op F F) : Prop :=
  ∃ (A : ∀ i, Action (F.E i) (F.E i)) (R : Entries F F),
    P = diag A + matrix R ∧ (∀ i, Psi.Smoothing (A i)) ∧
    ∀ i j, ∃ (U : SmoothBundle (L j) ℂ) (V : SmoothBundle (L i) ℂ)
      (C : Presentation (F.E j) U) (B : Presentation V (F.E i)), LocalSmooth C B (R i j)
end IndexGeometry.GEO12.Blocks

namespace Specs.IndexGeometry.GEO12.EllipticRegularity
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi _root_.IndexGeometry.GEO12.Blocks

def smoothMatrix : Prop := ∀ {ι : Type} [Fintype ι] {N : ι → Manifold},
  (∀ i, Closed (N i)) → (∀ i j, (N i).dim = (N j).dim) →
  ∀ {b : Base N} {D T : Family b} (C : ∀ i, Presentation (D.E i) (T.E i))
    (R : Entries D T), (∀ i j, LocalSmooth (C j) (C i) (R i j)) →
    Residual (matrix R)

def smoothInverse : Prop := ∀ {ι : Type} [Fintype ι] {N : ι → Manifold},
  (∀ i, Closed (N i)) → (∀ i j, (N i).dim = (N j).dim) →
  ∀ {b : Base N} {D T : Family b} {m : ℝ} (C : ∀ i, Presentation (D.E i) (T.E i))
    (P : ∀ i, Action (D.E i) (T.E i)), (∀ i, Elliptic m (P i)) →
    ∀ R : Entries D T, (∀ i j, LocalSmooth (C j) (C i) (R i j)) →
    ∃ Q : ∀ i, Action (T.E i) (D.E i), (∀ i, HasOrder (-m) (Q i)) ∧
      SmoothError ((diag Q).comp (diag P + matrix R) - LinearMap.id) ∧
      SmoothError ((diag P + matrix R).comp (diag Q) - LinearMap.id)
end Specs.IndexGeometry.GEO12.EllipticRegularity
