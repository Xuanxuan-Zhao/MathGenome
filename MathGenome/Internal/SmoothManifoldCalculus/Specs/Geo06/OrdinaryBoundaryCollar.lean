import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Collar

/-! The collar existence clause of GEO-06 D01.01. The canonical collar data
use the intrinsic boundary with its subspace topology. In positive dimension
the source coordinates consist of the induced face coordinates and time.
The two ambient extension tests express smoothness up to time zero. -/

namespace Specs.Geo06.OrdinaryBoundaryCollar

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.CollarData

universe u

def CollarTimeType := type_of% CollarTime
abbrev CollarTimeValue : CollarTimeType := CollarTime

def CollarSourceType := type_of% @CollarSource.{u}
abbrev CollarSourceValue : CollarSourceType.{u} := @CollarSource.{u}

def timeZeroType := type_of% timeZero
def timeZeroValue : timeZeroType := timeZero

def collarCoordinatesType := type_of% @collarCoordinates.{u}
def collarCoordinatesValue : collarCoordinatesType.{u} := @collarCoordinates.{u}

def SmoothCollarType := type_of% @SmoothCollar.{u}
abbrev SmoothCollarValue : SmoothCollarType.{u} := @SmoothCollar.{u}

/-- Every ordinary smooth manifold has a smooth collar onto an open
neighborhood of its entire intrinsic boundary. -/
def collar_existsType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n kind M), Nonempty (SmoothCollarValue S)

end Specs.Geo06.OrdinaryBoundaryCollar
