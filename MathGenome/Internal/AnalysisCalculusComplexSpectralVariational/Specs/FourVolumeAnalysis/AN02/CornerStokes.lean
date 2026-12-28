import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Corners.Stokes

namespace Specs.FourVolumeAnalysis.AN02
open _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerOrientationData
  _root_.SmoothManifolds.CornerStokesData
universe u

/-- AN02-C05-07, corner case. The resolved space is the sigma type of points
and face germs. Its prescribed atlas and outward-first sign are both part of
IsResolvedOrientation. IsFaceRestriction pulls back along the first projection
by inserting zero in the omitted coordinate. The entire boundary contribution
is this single integral, including when n = 0. -/
def resolvedStokesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold (n+1) M) (o : CornerOrientation S)
    (ω : Form S n), IsRegularForm 1 ω → IsCompact (formSupport ω) →
    ∃ (T : CornerManifold n (ResolvedFaceSpace S)) (b : CornerOrientation T),
      IsResolvedOrientation o b ∧
      ∃ (I : CompactTopForm S → ℝ) (J : CompactTopForm T → ℝ),
        IsIntegral o I ∧ IsIntegral b J ∧
        ∃ (η : CompactTopForm S) (β : CompactTopForm T),
          HasDerivative ω η.form ∧ formSupport η.form ⊆ formSupport ω ∧
          IsFaceRestriction ω β.form ∧
          formSupport β.form ⊆ faceProjection S ⁻¹' formSupport ω ∧ I η = J β

/-- Depth can be computed in any atlas chart through the point. -/
def depthTwoFiberType : Prop :=
  ∀ {k : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold k M)
    (c : CornerChart k M), c ∈ S.atlas → ∀ p : M, p ∈ c.2.source →
    modelDepth (c.2 p) = 2 →
    Nat.card (LocalFaceGerm S p) = 2 ∧
    Nat.card {q : ResolvedFaceSpace S // faceProjection S q = p} = 2

end Specs.FourVolumeAnalysis.AN02
