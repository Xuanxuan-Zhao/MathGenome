import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding

noncomputable section
open scoped Manifold ContDiff
open JointTopology.HandleData IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.Surgery.Normal
open NormalSpec NormalMapSpec PDSpec
set_option maxHeartbeats 1800000
variable {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
  (R : PairMap Y n z) (A : Datum R.rep.M p r)

abbrev DiskSpace := JointTopology.HandleData.V
abbrev Coord := IndexGeometry.TOP05.BordismSpec.V
abbrev Handle (p r : ℕ) := D p × D r
abbrev Directions (p r : ℕ) := DiskSpace (p+1) × DiskSpace (r+1)

def wall (u : Foot p r) : Handle p r := (edge u.1,u.2)

/-- Increasing cylinder time points radially inward in the first disk. -/
def wallVector (u : Foot p r) (t : ℝ) (v : DiskSpace p × DiskSpace (r+1)) :
    Directions p r :=
  (@id (DiskSpace (p+1)) (mfderiv 𝓘(ℝ,DiskSpace p) 𝓘(ℝ,DiskSpace (p+1))
    (fun a : S p => a.val) u.1 v.1) - t • u.1.val, v.2)

/-- The stable normal comparison is recorded by its inverse together with
the tangent columns in the trivial ambient bundle. Only a trivialization
over the disk product is required here. No trace is part of the input. -/
structure Extension where
  g : C(Handle p r,X)
  agrees : ∀ u, g (wall u) = R.rep.f (A.a u)
  pad : ℕ
  even : Even pad
  frame : ∀ h : Handle p r,
    (Directions p r × (stabilized R.ξ R.rep.b.extra).Fiber (g h) × Coord pad)
      ≃ₗ[ℝ] (Ambient R.rep.b.ambient × Coord pad)
  varies : Continuous (fun a : Directions p r ×
      ((stabilized R.ξ R.rep.b.extra).pullback g).Total × Coord pad =>
    let B := (stabilized R.ξ R.rep.b.extra).pullback g
    frame (B.proj a.2.1) (a.1, B.vector a.2.1, a.2.2))
  restricts : ∀ (u : Foot p r) t v
      (b : (stabilized R.ξ R.rep.b.extra).Fiber (R.rep.f (A.a u))) (c : Coord pad),
    ∃ a, HEq a b ∧ frame (wall u) (wallVector u t v,a,c) =
      ((t,derivative R.rep.M R.rep.b.emb (A.a u)
        (differential (M := R.rep.M) A.a (u.1,u.2.val) v) +
          ((R.rep.b.iso (A.a u)).symm b).val), c)

variable (E : Extension R A)

def Glued (f : C(Surgery.Trace A,X)) : Prop :=
  (∀ x t, f (Surgery.cylinder A (x,t)) = R.rep.f x) ∧
  ∀ h, f (Surgery.block A h) = E.g h

/-- The reverse attaching map is the parametrized belt, on a second
presentation of the same pair. Indices are p+1 and r+1. -/
def Indices {M : Geometry.Space} (a : Datum M p r) {G : Germs a}
    (P : Presentation a G) : Prop :=
  Nonempty (P202.Attachments.RelativeEquivalence (start a) (base a)) ∧
  ∃ (b : Datum P.N r p) (e : Surgery.Trace b ≃ₜ Surgery.Trace a),
    (∀ x, core b x = P.level (beltSphere a x)) ∧
    (∀ x, e (incoming b (P.level x)) = outgoingMap a x) ∧
    Nonempty (P202.Attachments.RelativeEquivalence (start b) (base b))

def atEnd {B : Oriented X} {T : NormalMapSpec.Trace n B} {L : Representative n B}
    {t : ℝ} (c : NormalMapSpec.Collar T L t) (x : L.M) : Ambient T.d :=
  (t, resize c.spatial (Fin.append (L.b.emb x) (0 : Coord c.pad)))

/-- Product side and both marked ends of the embedded trace. Flattening
the label on end collars preserves its homotopy class relative to all faces. -/
def Realizes {G : Germs A} (P : Presentation A G) (f : C(Surgery.Trace A,X))
    (L : Representative n R.ξ) (w : FixedBordism R.rep L) : Prop :=
  StationarySide w ∧
  ∃ (j : Geometry.Diffeo P.N L.M) (e : Surgery.Trace A ≃ₜ w.T.W),
    (∀ x, (e (incoming A x)).val = atEnd w.bottom x) ∧
    (∀ x, (e (outgoingMap A x)).val = atEnd w.top (j (P.level x))) ∧
    (∀ x, L.f (j (P.level x)) = f (outgoingMap A x)) ∧
    (∀ x ∈ bd R.rep.M, ∀ t : unitInterval,
      (e (Surgery.cylinder A (x,t))).val = (t.val,(atEnd w.bottom x).2)) ∧
    e ⁻¹' w.T.side = Surgery.cylinder A '' {u | u.1 ∈ bd R.rep.M} ∧
    Nonempty (f.HomotopyRel (w.T.label.comp ⟨e,e.continuous⟩)
      (Set.range (incoming A) ∪ Set.range (outgoingMap A) ∪ e ⁻¹' w.T.side))

def surgeryType : Prop :=
  ∀ {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
    (R : PairMap Y n z) (A : Datum R.rep.M p r), p+1 ≤ n-1 →
    ∀ E : Extension R A, ∃ (G : Germs A) (P : Presentation A G),
      Nonempty (Rounding.Ends G P) ∧ Indices A P ∧
      ∃ f : C(Surgery.Trace A,X), Glued R A E f ∧
      ∃ (L : Representative n R.ξ) (w : FixedBordism R.rep L),
        Realizes R A P f L w ∧
        pairDegreeOne (X := space L.M) (Y := X) (A := bd L.M) (B := Y)
          (TopCat.ofHom L.f) L.z z

end IndexGeometry.TOP08.Surgery.Normal
