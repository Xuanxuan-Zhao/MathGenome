import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.QuasilinearLocal

noncomputable section
open Set
open scoped ENNReal
namespace IndexGeometry.GEO12.Parabolic.QuasiDirectional
open Sobolev hiding Holder holderNorm
open Systems

def directionalType : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (α T l L ε r : ℝ) (p : Path E),
    QuasilinearSystem G Q → 0 < α → α < 1 → 0 < T → 0 < ε → 0 < r →
    let I := Icc 0 T
    let H := Holder G.atlas I 2 α
    let N := scaleNorm G.atlas I 2 α
    let A : LinearData E := ⟨fun a z =>
      Q.A a (jet G.conn a z.2 (p z.2) ((chart a).symm z.1)), 0, 0⟩
    let lin := fun w : Path E => timeDerivative I w - linearOperator G A w
    let R := QuasilinearLocal.residual G Q 0 I
    let ball := {u ∈ H | u 0 = p 0 ∧ holderNorm G.atlas I 2 α (u-p) ≤ ENNReal.ofReal r}
    let FB := fun (B : ℝ) (f : Path E) => ∀ j i,
      let S := domain E (G.atlas.center j) univ ×ˢ I
      let g := fun z : X M × ℝ => component G.atlas (f z.2) j i z.1
      0 ≤ B ∧ (∀ z ∈ S, ‖g z‖ ≤ B) ∧
        ∀ z ∈ S, ∀ y ∈ S, ‖g z - g y‖ ≤ B * Systems.distance z y ^ α
    SmoothPath univ p → (∀ t ∈ I, admissible G Q t (p t)) → p ∈ H →
    LinearSystem G I α l L A →
    (∀ u ∈ H, ∀ v ∈ H, u + v ∈ H) →
    (∀ w ∈ H, ∀ s : ℝ, (s : K) • w ∈ H ∧ N ((s : K) • w) ≤ ‖s‖ * N w) →
    (∀ u ∈ ball, ∀ v ∈ ball, FB (ε * N (u-v)) (lin (u-v) - (R u-R v))) →
    ∃ D : Path E → Path E,
      (∀ u ∈ H, ∀ v ∈ H, EqOn (D u-D v) (D (u-v)) I) ∧
      ∀ w ∈ H, w 0 = 0 → FB (ε * N w) (D w) ∧
        ∀ t ∈ I, ∀ x, HasDerivAt (fun s : ℝ => E.coord x x (R (p + (s : K) • w) t x))
          (E.coord x x ((lin w-D w) t x)) 0

end IndexGeometry.GEO12.Parabolic.QuasiDirectional
