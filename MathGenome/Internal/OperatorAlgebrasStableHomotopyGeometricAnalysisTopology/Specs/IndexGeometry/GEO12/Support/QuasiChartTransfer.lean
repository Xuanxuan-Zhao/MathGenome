import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.QuasilinearLocal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SchauderCharts

noncomputable section
open Set
namespace IndexGeometry.GEO12.Parabolic.QuasiChartTransfer
open Sobolev hiding Holder holderNorm
open Systems IndexGeometry.GEO12.Localization QuasilinearLocal
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

def chartJet (G : Background E) (a : M) (v : Path E) (p : X M × ℝ) :=
  jet G.conn a p.2 (v p.2) ((chart a).symm p.1)

def chartSecond (G : Background E) (a : M) (v : Path E) (i j : Ix M)
    (u : Fin E.rank) (p : X M × ℝ) :=
  let x := (chart a).symm p.1
  E.coord a x (second G.metric G.conn a (v p.2) x i j) u

def frozen (G : Background E) (Q : QuasilinearData E) (p : Path E) : LinearData E where
  A a := Q.A a ∘ chartJet G a p
  B _ _ := 0
  C _ _ := 0

def lin (G : Background E) (A : LinearData E) (I : Set ℝ) (w : Path E) :=
  timeDerivative I w - linearOperator G A w

def localError (G : Background E) (Q : QuasilinearData E) (p : Path E) (I : Set ℝ)
    (u v : Path E) := lin G (frozen G Q p) I (u-v) -
      (residual G Q 0 I u - residual G Q 0 I v)

def coordinateIdentity : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    {G : Background E} {Q : QuasilinearData E} {α l L T : ℝ}
    {p u v : Path E} (P : SchauderCover G) (j : Fin P.count),
    QuasilinearSystem G Q → 0 < α → α < 1 → 0 < T →
    SmoothPath univ p → (∀ t ∈ Icc 0 T, admissible G Q t (p t)) →
    p ∈ Holder G.atlas (Icc 0 T) 2 α →
    LinearSystem G (Icc 0 T) α l L (frozen G Q p) →
    u ∈ Holder G.atlas (Icc 0 T) 2 α → v ∈ Holder G.atlas (Icc 0 T) 2 α →
    ∀ y ∈ Metric.ball (P.center j) (P.R j) ×ˢ Icc 0 T,
    let a := G.atlas.center (P.index j)
    chartJet G a u y ∈ Q.allowed a → chartJet G a v y ∈ Q.allowed a →
    ∀ i : Fin E.rank,
    let A := fun r => Q.A a (chartJet G a r y)
    let B := fun r => Q.B a (chartJet G a r y)
    let H := fun r k m => chartSecond G a r k m i y
    rawComponents P (localError G Q p (Icc 0 T) u v) j i y =
      (∑ k, ∑ m, (((A u k m - A p k m : ℝ) : K) * (H u k m - H v k m) +
        ((A u k m - A v k m : ℝ) : K) * H v k m)) + (B u i - B v i)

def bounds (S : Set (X M × ℝ)) (α B : ℝ) (g : X M × ℝ → K) : Prop :=
  0 ≤ B ∧ (∀ z ∈ S, ‖g z‖ ≤ B) ∧
    ∀ z ∈ S, ∀ z' ∈ S, ‖g z - g z'‖ ≤ B * Systems.distance z z' ^ α

def comparison : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    {G : Background E} (P : SchauderCover G) {α : ℝ}, 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (B : ℝ) (w : Path E), 0 ≤ B →
      (∀ j i, bounds (Metric.ball (P.center j) (P.R j) ×ˢ I) α B
        (rawComponents P w j i)) →
      ∀ j i, bounds (domain E (G.atlas.center j) univ ×ˢ I) α (C*B)
        (fun z => component G.atlas (w z.2) j i z.1)

end IndexGeometry.GEO12.Parabolic.QuasiChartTransfer
