import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.CornerStokes
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.Stokes

namespace FourVolumeAnalysis.AN02
open SmoothManifolds.CornerData
universe u

theorem resolvedStokes : Specs.FourVolumeAnalysis.AN02.resolvedStokesType.{u} :=
  SmoothManifolds.CornerStokesResults.canonical_stokes.{u}

/-- Pairing a germ with its base point enumerates precisely the projection fiber. -/
def germFiberEquiv {k : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold k M) (p : M) :
    LocalFaceGerm S p ≃ {q : ResolvedFaceSpace S // faceProjection S q = p} where
  toFun g := ⟨⟨p, g⟩, rfl⟩
  invFun q := (show q.val.1 = p from q.property) ▸ q.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨x, g⟩, h⟩
    change x = p at h
    subst x
    rfl

theorem depthTwoFiber : Specs.FourVolumeAnalysis.AN02.depthTwoFiberType.{u} := by
  intro k M _ S c hc p hp hd
  have h := (SmoothManifolds.Corners.local_face_cardinality S c hc p hp).2.trans hd
  exact ⟨h, (Nat.card_congr (germFiberEquiv S p).symm).trans h⟩

end FourVolumeAnalysis.AN02
