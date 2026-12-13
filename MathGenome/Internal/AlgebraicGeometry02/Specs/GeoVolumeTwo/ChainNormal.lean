import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ChainFan
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveDegree
import Mathlib.RingTheory.Ideal.Cotangent

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs (nonvanishing tensorSection IsLineBundle)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple IsUniversal HasChartCoordinates)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)

namespace GeoVolumeTwo.Chain
open Toric
universe u

/-- The equation gives a basis of the conormal module over the axis. -/
def AxisFrame {A : Type u} [CommRing A] (b : A) : Prop :=
  let I : Ideal A := Ideal.span {b}
  let e := I.toCotangent ⟨b, Ideal.mem_span_singleton_self b⟩
  Function.Bijective (fun x : A ⧸ I => x • e)

variable {k : Type u} [Field k]

/-- Affine descent data for I/I². The parameter on the left axis is a,
and the right axis has inverse parameter. The right basis vector in
the left basis is a^n, including after passing to I/I². -/
def AxisChange {i : ℕ} (c : Coordinates k i) (d : Coordinates k (i+1)) (n : ℕ) : Prop :=
  let l : plane.{u} i ∩ plane (i+1) ⊆ plane i := Set.inter_subset_left
  let h : plane.{u} i ∩ plane (i+1) ⊆ plane (i+1) := Set.inter_subset_right
  let t := restrictRing k l c.a
  let b := restrictRing k l c.b
  let a := restrictRing k h d.a
  let I := Ideal.span {b}
  AxisFrame c.b ∧ AxisFrame d.a ∧
  (∃ q : U k i →ₐ[k] Polynomial k, Function.Surjective q ∧
    q c.a = Polynomial.X ∧ RingHom.ker q = Ideal.span {c.b}) ∧
  (∃ q : U k (i+1) →ₐ[k] Polynomial k, Function.Surjective q ∧
    q d.b = Polynomial.X ∧ RingHom.ker q = Ideal.span {d.a}) ∧
  t * restrictRing k h d.b = 1 ∧ a = t^n*b ∧
  ∃ ha : a ∈ I, I.toCotangent ⟨a, ha⟩ =
    t^n • I.toCotangent ⟨b, Ideal.mem_span_singleton_self b⟩

/-- Match the two conormal bases to frames of L on the standard line
by the same change of basis in the standard affine coordinate. -/
def MatchingFrames (C : StandardCharts (Spec (.of k)) 1)
    (L : LineBundle (projectiveSpace (Spec (.of k)) 1).left) (n : ℕ) : Prop :=
  ∃ s : Fin 2 → Γ(L.val, ⊤), (∀ j, nonvanishing (s j) = C.opens j) ∧
    restrictModule (show C.opens 0 ≤ ⊤ from le_top) (s 1) =
      C.coord 0 1 ^ n • restrictModule (show C.opens 0 ≤ ⊤ from le_top) (s 0)
end GeoVolumeTwo.Chain

namespace Specs.GeoVolumeTwo.ChainNormal
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Chain
universe u
def normalDegree : Prop :=
  ∀ (k : Type u) [Field k] (r : ℕ), 2 ≤ r →
    ∃ f, Presentation k r f ∧ Resolution r f ∧ ∃ c, AxisCharts r f c ∧
    ∀ i, i+1 < r →
      let P := projectiveSpace (Spec (.of k)) 1
      IsProper P.hom ∧
      ∃ (C : StandardCharts (Spec (.of k)) 1) (q : Tuple P.left 1),
        IsUniversal C q ∧ HasChartCoordinates C q (𝟙 P) ∧
        ∃ (h : IsLineBundle (tensor q.line.val q.line.val))
          (hd : IsLineBundle (dual (tensor q.line.val q.line.val))),
          let L : LineBundle P.left := ⟨_, h⟩
          let N : LineBundle P.left := ⟨_, hd⟩
          AxisChange (c i) (c (i+1)) 2 ∧ MatchingFrames C L 2 ∧
          lineBundleDegree P.hom L = 2 ∧ lineBundleDegree P.hom N = -2
end Specs.GeoVolumeTwo.ChainNormal
