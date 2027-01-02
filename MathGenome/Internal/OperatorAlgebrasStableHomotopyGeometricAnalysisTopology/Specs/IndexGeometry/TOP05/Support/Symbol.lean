import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SymbolRules
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ForgetBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Support
import Mathlib.Topology.VectorBundle.Hom

noncomputable section
namespace IndexGeometry.TOP05.SymbolSpec
open GEO12 RelativeKSpec GluingSpec BundleKSpec Forget
open scoped OnePoint unitInterval
open Bundle
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold}
abbrev CoT (M : Manifold) := TotalSpace (Model M →L[ℝ] ℝ)
  (fun x : M => Tangent M x →L[ℝ] Bundle.Trivial M ℝ x)
def base (M : Manifold) : C(CoT M,M) := ⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩
def origin (M : Manifold) : C(M,CoT M) :=
  ⟨fun x => ⟨x,0⟩, Trivialization.continuous_zeroSection ℝ⟩
def flip (y : CoT M) : CoT M := ⟨y.proj,-y.snd⟩
def phase (m : ℕ) (t : I) := Complex.exp (Real.pi * Complex.I * m * (t.val : ℂ))

structure Cut (M : Manifold) where
  K : Set (CoT M)
  compact : IsCompact K
  U : Set (CoT M)
  opened : IsOpen U
  sub : U ⊆ K
  contains : ∀ x, origin M x ∈ U

instance (D : Cut M) : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
def edge (D : Cut M) : Set D.K := {x | x.val ∉ D.U}
theorem closedEdge (D : Cut M) : IsClosed (edge D) :=
  (D.opened.preimage (continuous_subtype_val (p := (· ∈ D.K)))).isClosed_compl

abbrev foot (D : Cut M) := (base M).comp (inc D.K)
def Collapses (D : Cut M) (c : C(OnePoint (CoT M),pairSpace (edge D) (closedEdge D))) :=
  (∀ x : D.K, c ↑x.val = collapse _ (closedEdge D) x) ∧
  (∀ y, y ∉ Set.range (fun x : D.K => (↑x.val : OnePoint (CoT M))) →
    c y = (pairSpace _ (closedEdge D)).point)

variable {E F : SmoothBundle M ℂ} {m : ℕ} {V W : PlaneBundle ℂ M}
abbrev Link (D : Cut M) (V W : PlaneBundle ℂ M) :=
  Identification (single (V.pullback (foot D))) (single (W.pullback (foot D)))
    (inc (edge D)) (inc (edge D))

def Matches (P : DifferentialOperator E F m) (h : Underlying E V) (k : Underlying F W)
    (D : Cut M) (s : Link D V W) :=
  ∀ (y : edge D) v, s.e y (h.identify y.val.val.proj v) =
    k.identify y.val.val.proj (P.symbol _ y.val.val.snd.toLinearMap v)

variable [T2Space (CoT M)] [LocallyCompactSpace (CoT M)]
abbrev KC (M : Manifold) [T2Space (CoT M)] [LocallyCompactSpace (CoT M)] :=
  compactSupport 0 (CoT M)

/-- Extend the relative disk class by zero through its open interior.
The same definition permits arbitrary compact neighborhoods. -/
def Realizes (P : DifferentialOperator E F m) (h : Underlying E V) (k : Underlying F W)
    (D : Cut M) (z : KC M) :=
  ∃ (s : Link D V W), ∃ c G r, Matches P h k D s ∧ Collapses D c ∧
    Descends (closedEdge D) (ofBundles _ _ s) G r ∧
    z.val = ofBundle (G.pullback c) - ofBundle (.trivial ℂ (OnePoint (CoT M)) r)

def construction : Prop :=
  ∀ {M : Manifold} (hc : Closed M) {E F : SmoothBundle M ℂ} {m : ℕ}
    (P : DifferentialOperator E F m), P.Elliptic →
    letI := hc.1
    ∃ (_ : T2Space (CoT M)) (_ : LocallyCompactSpace (CoT M)),
    Nonempty (Cut M) ∧
    Continuous (phase m) ∧ phase m 0 = 1 ∧ (∀ t, phase m t ≠ 0) ∧
    (∀ x ξ, P.symbol x (-ξ) = phase m 1 • P.symbol x ξ) ∧
    ∃ (z : KC M) (a : CoT M ≃ₜ CoT M), (∀ x, a x = flip x) ∧
      (∀ p, BundleGroup.Pulls ⟨a.onePointCongr,a.onePointCongr.continuous⟩ p → p z.val = z.val) ∧
      ∀ {V W : PlaneBundle ℂ M} (h : Underlying E V) (k : Underlying F W),
      (∀ D w, Realizes P h k D w ↔ w = z) ∧
      (M.dim = 0 → ∀ p, BundleGroup.Pulls
        (⟨fun x => ↑(origin M x),OnePoint.continuous_coe.comp (origin M).continuous⟩ :
          C(M,OnePoint (CoT M))) p → p z.val = ofBundle V - ofBundle W)

/- A closed manifold presented as the finite disjoint union of its joint
rank strata. Arbitrary finite clopen refinements are allowed. -/
section Pieces
variable {J : Type} (N : J → Manifold)
abbrev BaseSum := Σ i, (N i).carrier
abbrev CotSum := Σ i, CoT (N i)
def sumOrigin : C(BaseSum N, OnePoint (CotSum N)) :=
  ⟨fun x => ↑(⟨x.1,origin (N x.1) x.2⟩ : CotSum N),
    continuous_sigma_iff.mpr fun i =>
      OnePoint.continuous_coe.comp (continuous_sigmaMk.comp (origin (N i)).continuous)⟩

/-- On a zero dimensional base this is a coordinate presentation of
the whole bundle, with the specified rank on each piece. -/
def coordinateBundle (E : ∀ i, SmoothBundle (N i) ℂ) : PlaneBundle ℂ (BaseSum N) where
  rank := ⟨fun x => (E x.1).rank, continuous_sigma_iff.mpr fun i => continuous_const (y := (E i).rank)⟩
  part n := JointTopology.VBundle.trivial ℂ _ n
  dimension n := Module.finrank_fin_fun ℂ

variable [∀ i, T2Space (CoT (N i))] [∀ i, LocallyCompactSpace (CoT (N i))]
  [T2Space (CotSum N)] [LocallyCompactSpace (CotSum N)]

def Extends (i : J) (w : KC (N i)) (v : compactSupport 0 (CotSum N)) : Prop :=
  ∃ (c : C(OnePoint (CotSum N),OnePoint (CoT (N i)))), ∃ p,
    (∀ y, c ↑(Sigma.mk i y : CotSum N) = ↑y) ∧
    (∀ x, x ∉ Set.range (fun y => (↑(Sigma.mk i y : CotSum N) : OnePoint (CotSum N))) →
      c x = ∞) ∧ BundleGroup.Pulls c p ∧ v.val = p w.val

def assembly : Prop :=
  ∀ {J : Type} [Fintype J] (N : J → Manifold) (hc : ∀ i, Closed (N i))
    (E F : ∀ i, SmoothBundle (N i) ℂ) {m : ℕ}
    (P : ∀ i, DifferentialOperator (E i) (F i) m), (∀ i, (P i).Elliptic) →
    letI : ∀ i, CompactSpace (N i) := fun i => (hc i).1
    ∃ (_ : ∀ i, T2Space (CoT (N i))) (_ : ∀ i, LocallyCompactSpace (CoT (N i)))
      (_ : T2Space (CotSum N)) (_ : LocallyCompactSpace (CotSum N))
      (z : compactSupport 0 (CotSum N)) (a : CotSum N ≃ₜ CotSum N),
    (∀ i x, a ⟨i,x⟩ = ⟨i,flip x⟩) ∧
    (∀ p, BundleGroup.Pulls ⟨a.onePointCongr,a.onePointCongr.continuous⟩ p → p z.val = z.val) ∧
    ((∀ i, (N i).dim = 0) → ∀ p, BundleGroup.Pulls (sumOrigin N) p →
      p z.val = ofBundle (coordinateBundle N E) - ofBundle (coordinateBundle N F)) ∧
    ∃ (w : ∀ i, KC (N i)) (v : J → compactSupport 0 (CotSum N)),
      z = ∑ i, v i ∧ ∀ i, Nonempty (Cut (N i)) ∧
      (∀ u, Extends N i (w i) u ↔ u = v i) ∧
      ∀ {V W : PlaneBundle ℂ (N i)} (h : Underlying (E i) V) (k : Underlying (F i) W),
        ∀ D u, Realizes (P i) h k D u ↔ u = w i
end Pieces
end IndexGeometry.TOP05.SymbolSpec
