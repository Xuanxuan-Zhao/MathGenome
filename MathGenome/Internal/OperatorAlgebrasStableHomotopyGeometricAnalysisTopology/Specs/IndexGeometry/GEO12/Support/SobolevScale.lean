import Mathlib.Analysis.Normed.Operator.Compact.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ClosedDuality

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.Sobolev.Scale
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M}

abbrev Distn (E : SmoothBundle M K) (d : PositiveDensity M) := Distribution E d univ
abbrev Space (d : PositiveDensity M) (P : Partition E univ) (s : ℝ) :=
  ↥(H (d := d) P s)
def Regular (ν : DensityMeasure d) (v : Field E) (u : Distn E d) :=
  ∀ f, Test E univ f → u.act f = regularAction ν univ v f

/-- Coordinates on an actual complete inner product space. -/
structure Model (d : PositiveDensity M) (P : Partition E univ) (s : ℝ) where
  V : Type
  [group : NormedAddCommGroup V]
  [ip : InnerProductSpace K V]
  [complete : CompleteSpace V]
  e : Space d P s ≃ V
  action : ∀ x y : V, ∀ a : K, ∀ f,
    (e.symm (x + a • y)).val.act f = (e.symm x).val.act f + a * (e.symm y).val.act f
  norm : ∀ u, hNorm P s u.val = ENNReal.ofReal ‖e u‖

attribute [instance] Model.group Model.ip Model.complete

def Equivalent (S : Set (Distn E d)) (f g : Distn E d → ℝ≥0∞) :=
  ∃ C : ℝ, 0 < C ∧ ∀ u ∈ S, f u ≤ ENNReal.ofReal C * g u ∧ g u ≤ ENNReal.ofReal C * f u

open JointExpansions.AN19 in
/-- The atlas and frames are the ones used to define the GEO-12 distributions. -/
structure Comparison (P : Partition E univ) where
  A : SmoothAtlas M.dim
  [compact : CompactSpace A.Base]
  base : M.carrier ≃ₜ A.Base
  idx : M.carrier ≃ A.Index
  B : FrameBundle A E.rank
  L : FiniteLocalization A
  enum : Fin P.count ≃ Fin L.count
  source : ∀ a x, base x ∈ (A.chart (idx a)).source ↔ x ∈ Sobolev.patch E a
  chartEq : ∀ a x, x ∈ Sobolev.patch E a →
    A.chart (idx a) (base x) = WithLp.toLp 2 (chart a x)
  frame : ∀ a b x, x ∈ Sobolev.patch E a → x ∈ Sobolev.patch E b → ∀ v,
    (B.S (idx a) (idx b) (A.chart (idx b) (base x))).mulVec
      (fun i => complexify (E.coord b x v i)) = fun i => complexify (E.coord a x v i)
  center : ∀ j, L.idx (enum j) = idx (P.center j)
  cutoff : ∀ j x, x ∈ Sobolev.patch E (P.center j) →
    L.cut (enum j) (WithLp.toLp 2 (chart (P.center j) x)) = (P.cut j x : ℂ)

attribute [instance] Comparison.compact
open JointExpansions.AN19
variable {P : Partition E univ}

def Matches (C : Comparison P) (u : Distn E d) (w : DistributionSection C.B) :=
  ∀ a i (φ : TestSpace (JointExpansions.AN19.patch C.A (C.idx a))),
    let T := fun (f : ℂ → ℝ) => complexify (u.act
      (liftTest E d a i (fun _ => 1) (fun y => (f (φ (WithLp.toLp 2 y)) : K))))
    w.val (C.idx a) i φ = T Complex.re + Complex.I * T Complex.im

/-- For real bundles take the real form inside the complexified frame bundle. -/
def ScalarRange (C : Comparison P) (w : DistributionSection C.B) :=
  ∀ i j (φ : TestSpace (JointExpansions.AN19.patch C.A i)),
    (∀ x, (φ x).im = 0) → w.val i j φ ∈ range (complexify (K := K))

def Identifies (d : IndexGeometry.GEO12.PositiveDensity M) (C : Comparison P) :=
  ∃ F : Distn E d ≃ {w : DistributionSection C.B // ScalarRange C w},
    (∀ u, Matches C u (F u).val) ∧
    ∀ s : ℝ, (∀ u, u ∈ H P s ↔ memManifoldLocalSobolev s (F u).val) ∧
      ∀ u : Space d P s, ∀ w : ClosedSobolev C.B s, (F u.val).val = w.val →
        ‖ClosedDuality.coords C.L w‖ = SobolevCore.factor M.dim * (hNorm P s u.val).toReal

end IndexGeometry.GEO12.Sobolev.Scale

namespace Specs.IndexGeometry.GEO12.SobolevScale
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Sobolev
open _root_.IndexGeometry.GEO12.Sobolev.Scale

def comparison : Prop := ∀ (M : Manifold), Closed M → ∀ (K : Type) [RCLike K]
    (E : SmoothBundle M K) (d : PositiveDensity M),
    Nonempty (Partition E univ) ∧ ∀ P : Partition E univ, ∃ C : Comparison P, Identifies d C

def norms : Prop := ∀ (M : Manifold), Closed M → ∀ (K : Type) [RCLike K]
    (E : SmoothBundle M K) (d : PositiveDensity M) (P Q : Partition E univ) (s : ℝ),
    H (d := d) P s = H Q s ∧ Equivalent (H (d := d) P s) (hNorm P s) (hNorm Q s)

def integers : Prop := ∀ (M : Manifold), Closed M → ∀ (K : Type) [RCLike K]
    (E : SmoothBundle M K) (d : PositiveDensity M) (P : Partition E univ) (k : ℕ),
    H (d := d) P k = W P k 2 ∧ Equivalent (H (d := d) P k)
      (hNorm P k) (fun u => wNorm d P k 2 u.act)

def inclusion : Prop := ∀ {M : Manifold} {K : Type} [RCLike K]
    {E : SmoothBundle M K} {d : PositiveDensity M} {U : Set M} (P : Partition E U)
    {s t : ℝ}, s ≤ t → H (d := d) P t ⊆ H P s ∧
      ∀ u : Distribution E d U, u ∈ H P t → hNorm P s u ≤ hNorm P t u

def realization : Prop := ∀ (M : Manifold), Closed M → ∀ (K : Type) [RCLike K]
    (E : SmoothBundle M K) (d : PositiveDensity M) (P : Partition E univ),
    ∃ R : ∀ s, Model d P s,
      (∀ s t : ℝ, s < t → ∃ T : (R t).V →L[K] (R s).V, IsCompactOperator T ∧
        ∀ x, ((R s).e.symm (T x)).val = ((R t).e.symm x).val) ∧
      ∀ (ν : DensityMeasure d) (s : ℝ),
        Dense {x : (R s).V | ∃ v : E.Section, Regular ν v.val ((R s).e.symm x).val} ∧
        ∀ h : E.Metric, ∃ D : (R (-s)).V ≃L[K] (R s).V,
          ∀ (u : Space d P s) (v : Space d P (-s)) (f g : E.Section),
            Regular ν f.val u.val → Regular ν g.val v.val →
            inner K (D ((R (-s)).e v)) ((R s).e u) = l2Pair ν h univ f.val g.val

def regularity : Prop := ∀ (M : Manifold), Closed M → ∀ (K : Type) [RCLike K]
    (E : SmoothBundle M K) (d : PositiveDensity M) (ν : DensityMeasure d) (P : Partition E univ),
    (∀ f : E.Section, ∃ u : Distn E d, Regular ν f.val u ∧ ∀ s, u ∈ H P s) ∧
    (∀ u : Distn E d, (∀ k : ℕ, u ∈ H P k) ↔ ∃ f : E.Section, Regular ν f.val u) ∧
    ∀ (k : ℕ) (s : ℝ), (k : ℝ) + M.dim / 2 < s →
      ∃ C : ℝ, 0 < C ∧ ∀ u : Space d P s, ∃ v : Field E, Regular ν v u.val ∧
        (∀ a i, ContMDiffOn M.model 𝓘(ℝ, K) k
          (fun x => E.coord a x (v x) i) (E.patch a)) ∧
        ∀ j i n, n ≤ k → ∀ y ∈ domain E (P.center j) univ,
          ‖iteratedFDeriv ℝ n (component P v j i) y‖ ≤ C * (hNorm P s u.val).toReal

end Specs.IndexGeometry.GEO12.SobolevScale

namespace Specs.IndexGeometry.GEO12.SobolevScale
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Sobolev
open _root_.IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 JointExpansions.AN19.ClosedDuality

def transport : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} {P : Partition E univ}
    (d : _root_.IndexGeometry.GEO12.PositiveDensity M) (C : Comparison P), Identifies d C →
    ∃ e : ∀ s, Space d P s ≃ ClosedSobolev C.B s,
      (∀ s u, Matches C u.val (e s u).val ∧
        ‖coords C.L (e s u)‖ = SobolevCore.factor M.dim * (hNorm P s u.val).toReal) ∧
      ∀ s : ℝ,
        let c := fun u => coords C.L (e s u)
        Function.Injective c ∧
        (∃ V : Submodule ℂ (Ambient C.L E.rank), IsClosed (V : Set (Ambient C.L E.rank)) ∧
          (V : Set (Ambient C.L E.rank)) = range c) ∧
        (∀ u ε, 0 < ε → ∃ v, SmoothMember (e s v) ∧ ‖c u - c v‖ < ε) ∧
        ∀ (G : HermitianMetric C.B) (μ : JointExpansions.AN19.PositiveDensity C.A),
          ∃ D : Space d P (-s) ≃ ↥(range c),
            (∃ b : ℝ, 0 < b ∧ ∀ v, ‖(D v).val‖ ≤ b * ‖coords C.L (e (-s) v)‖ ∧
              ‖coords C.L (e (-s) v)‖ ≤ b * ‖(D v).val‖) ∧
            (∀ v w z (a : ℂ), coords C.L (e (-s) z) =
                coords C.L (e (-s) v) + a • coords C.L (e (-s) w) →
              (D z).val = (D v).val + a • (D w).val) ∧
            ∀ u v f g, SmoothSection f → SmoothSection g →
              RepresentsSection f (e s u).val → RepresentsSection g (e (-s) v).val →
              inner ℂ (D v).val (c u) = hermitianPairing C.L G μ f g
end Specs.IndexGeometry.GEO12.SobolevScale
