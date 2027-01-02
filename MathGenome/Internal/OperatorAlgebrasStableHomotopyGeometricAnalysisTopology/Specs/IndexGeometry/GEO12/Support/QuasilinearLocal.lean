import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_04

noncomputable section
open Set
open scoped ENNReal
namespace IndexGeometry.GEO12.Parabolic.QuasilinearLocal
open Sobolev hiding Holder holderNorm
open Systems
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

def interpolation : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
    (G : Background F) (α : ℝ), 0 < α → α < 1 →
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ ∀ T ∈ Ioc (0:ℝ) 1,
      ∀ w ∈ Holder G.atlas (Icc 0 T) 2 α, w 0 = 0 →
        w ∈ Holder G.atlas (Icc 0 T) 0 α ∧
        scaleNorm G.atlas (Icc 0 T) 0 α w ≤
          C * T ^ θ * scaleNorm G.atlas (Icc 0 T) 2 α w

variable (G : Background E) (Q : QuasilinearData E) (F : Slice E)

def predictor (z : Field E) : Path E :=
  fun t => z + (t : K) • evolution G Q F (fun _ => z) 0

def residual (I : Set ℝ) (v : Path E) := timeDerivative I v - evolution G Q F v

/-- Real directional differentiation also covers non-holomorphic coefficients. -/
def differential (I : Set ℝ) (v w : Path E) : Path E :=
  fun t x => (E.coord x x).symm (deriv (fun s : ℝ =>
    E.coord x x (residual G Q F I (v + (s : K) • w) t x)) 0)

def localResult : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {B : SmoothBundle N V}
    (g : Background B) (q : QuasilinearData B) (f : Slice B) (α : ℝ),
    QuasilinearSystem g q → SliceHypotheses g q α f →
    ∀ z : Field B, B.SectionOn univ z → admissible g q 0 z →
    let p := predictor g q f z
    ∃ C r τ : ℝ, 0 < C ∧ 0 < r ∧ 0 < τ ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ Ioc 0 δ,
      holderNorm g.atlas (Icc 0 T) 0 α (residual g q f (Icc 0 T) p) < ENNReal.ofReal ε) ∧
    ∀ T ∈ Ioc 0 τ,
      let I := Icc 0 T
      let H := Holder g.atlas I 2 α
      let Y := Holder g.atlas I 0 α
      let L := differential g q f I p
      let R := residual g q f I
      let ball := {u ∈ H | u 0 = z ∧ holderNorm g.atlas I 2 α (u-p) ≤ ENNReal.ofReal r}
      p ∈ ball ∧ (∀ u ∈ ball, (∀ t ∈ I, admissible g q t (u t)) ∧ R u ∈ Y) ∧
      (∀ w ∈ H, w 0 = 0 → L w ∈ Y ∧ ∀ t ∈ I, ∀ x,
        HasDerivAt (fun s : ℝ => B.coord x x (R (p + (s : V) • w) t x))
          (B.coord x x (L w t x)) 0) ∧
      (∀ h ∈ Y, ∃ w ∈ H, w 0 = 0 ∧ EqOn (L w) h I ∧
        holderNorm g.atlas I 2 α w ≤ ENNReal.ofReal C * holderNorm g.atlas I 0 α h ∧
        ∀ u ∈ H, u 0 = 0 → EqOn (L u) h I → EqOn u w I) ∧
      (∃ u ∈ ball, EqOn (R u) 0 I ∧ ∀ v ∈ ball, EqOn (R v) 0 I → EqOn v u I)

end IndexGeometry.GEO12.Parabolic.QuasilinearLocal
