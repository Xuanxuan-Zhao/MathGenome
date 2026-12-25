import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealAffine
import Mathlib.RingTheory.MvPowerSeries.Trunc

namespace Specs.GEO13_ChartTaylor

open Set Filter JointGeometry.Nash
open Specs.JointGeometry.RealAffine
open scoped Topology

noncomputable section

abbrev Series (d : ℕ) := MvPowerSeries (Fin d) ℝ

/-- The homogeneous polynomial formed by the coefficients of total degree `k`. -/
def homogeneousPart {d : ℕ} (k : ℕ) (s : Series d) : Poly d :=
  MvPowerSeries.truncFinset ℝ (Finsupp.finite_of_degree_eq (σ := Fin d) k).toFinset s

/-- The degree-by-degree relation between scalar multivariate series and analytic
multilinear series, evaluated on the diagonal in standard coordinates. -/
def IsTaylorSeries {d : ℕ} (f : Euclidean d → ℝ) (s : Series d) : Prop :=
  ∃ q : FormalMultilinearSeries ℝ (Euclidean d) ℝ, HasFPowerSeriesAt f q 0 ∧
    ∀ k (v : Euclidean d),
      MvPolynomial.eval (coordinates d v) (homogeneousPart k s) = q k (fun _ => v)

/-- A Nash chart given by selected ambient coordinates, centered at `p`.
The inverse is represented by an analytic ambient-valued function on its open image. -/
structure CenteredChart {n d : ℕ} (M : Set (Euclidean n)) (p : M) where
  indices : Fin d ↪ Fin n
  neighborhood : Set (Euclidean n)
  image : Set (Euclidean d)
  neighborhood_open : IsOpen neighborhood
  point_mem : p.val ∈ neighborhood
  image_open : IsOpen image
  zero_mem : 0 ∈ image
  equiv : (M ∩ neighborhood : Set (Euclidean n)) ≃ image
  nash : IsNashDiffeomorphism equiv
  coordinates_eq : ∀ (x : (M ∩ neighborhood : Set (Euclidean n))) (i : Fin d),
    coordinates d (equiv x).val i =
      coordinates n x.val (indices i) - coordinates n p.val (indices i)
  param : Euclidean d → Euclidean n
  param_analytic : AnalyticOnNhd ℝ param image
  param_eq : ∀ t : image, param t.val = (equiv.symm t).val

def PolynomialContinuation : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifoldOfDim M d →
    IsConnected M → ∀ (p : M) (P : Poly n),
    (∀ᶠ x : M in 𝓝 p, MvPolynomial.eval (coordinates n x.val) P = 0) →
    ∀ x ∈ M, MvPolynomial.eval (coordinates n x) P = 0

def CenteredCharts : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifoldOfDim M d →
    ∀ p : M, Nonempty (CenteredChart (d := d) M p)

def ChartTaylor : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifoldOfDim M d →
    IsConnected M → ∀ (p : M) (c : CenteredChart (d := d) M p),
    let W := zariskiClosure (coordinates n '' M)
    let A := coordRing W
    let mk : Poly n →+* A := Ideal.Quotient.mk (vanishingIdeal W)
    let wp : W := ⟨coordinates n p.val, fun _P hP =>
      (Ideal.mem_iInf.mp hP ⟨coordinates n p.val, mem_image_of_mem _ p.property⟩)⟩
    ∃ T : A →ₐ[ℝ] Series d, Function.Injective T ∧
      (∀ P : Poly n, IsTaylorSeries
        (fun t => MvPolynomial.eval (coordinates n (c.param t)) P) (T (mk P))) ∧
      (∀ a : A, MvPowerSeries.constantCoeff (T a) = evalPoint wp a) ∧
      (∀ i : Fin d, T (mk (MvPolynomial.X (c.indices i) -
        MvPolynomial.C (coordinates n p.val (c.indices i)))) = MvPowerSeries.X i) ∧
      (∀ P : Poly n, T (mk P) = 0 ↔
        ∀ᶠ x : M in 𝓝 p, MvPolynomial.eval (coordinates n x.val) P = 0)

end

end Specs.GEO13_ChartTaylor
