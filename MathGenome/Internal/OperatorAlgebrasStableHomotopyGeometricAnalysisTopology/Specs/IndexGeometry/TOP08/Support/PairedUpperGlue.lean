import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedLowerLinks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedCrossSigns

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace IndexGeometry.TOP08.PairedUpperSpec
open Geometry JointTopology Set PairedLowerSpec
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks

variable {d k q n : ℕ} {L N : HandleData.Closed.{0} d}

def sphereCast {p q : ℕ} (h : p = q) : HandleData.Sphere p → HandleData.Sphere q :=
  fun x => h ▸ x

def diskCast {p q : ℕ} (h : p = q) : Disk p → Disk q := fun x => h ▸ x

def att (a : Framing L (k+1) q) (x : Surface k) :=
  a.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)

variable {B : IncomingManifold} (P : LowerData B n)

/-- Extend the given presentation without changing the lower cut or its strip. -/
structure BodyData where
  D : MarkedCobordism B
  Z : HandleData.Closed.{0} B.M.dim
  C : Cobordism P.L Z
  endLevel : D.M₁ ≃ₜ Z.X
  f : D.W ≃ₜ C.W.X
  smoothB : IsDiffeomorphism D.M₁.presentation Z.smooth endLevel
  smoothF : IsDiffeomorphism D.W.presentation C.W.smooth f
  incoming : f ∘ D.incoming.incl = C.incoming.map ∘ P.a
  outgoing : f ∘ D.outgoing.incl = C.outgoing.map ∘ endLevel
  collars : Collared C
  upper : HandleLayer P.C.outgoing C.outgoing 3 (B.M.dim-2)
  base : upper.old ∘ P.C.incoming.map = C.incoming.map
  germ : ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < collars.left.width ∧
    ∀ a (t : unitInterval) (s : Ico (0 : ℝ) collars.left.width), t.val ≤ δ →
      s.val = r * t.val →
      upper.old (P.P.old (P.cylinder.j (a,t))) = collars.left.j (a,s)
  U : TwoLayer (DualData.turn C) (B.M.dim-2)
  level : U.middle.X ≃ₜ P.M
  smoothLevel : IsDiffeomorphism U.middle.smooth P.M.presentation level
  common : ∀ x : P.M, upper.old (P.C.outgoing.map (P.level x)) =
    U.upper.old (U.intermediate.outgoing.map (level.symm x))

abbrev BodyData.T {P : LowerData B n} (E : BodyData P) : TwoLayer E.C 2 :=
  ⟨E.collars,P.initialLevel,P.N,P.initial,P.cylinder,P.C,P.P,E.upper,P.lowerBase,E.base,E.germ⟩

structure Data (hd : 5 ≤ B.M.dim) (b : Fin n → Surgery.Datum P.M 2 (B.M.dim-3))
    extends BodyData P where
  hi : Fin n ≃ {m // m ∈ blocks upper}
  loR : Fin n ≃ {m // m ∈ U.lower.marks}
  hiR : Fin n ≃ {m // m ∈ blocks U.upper}
  wallA : ∀ i z, U.lower.outgoing.map (level.symm (P.level.symm ((hi i).val.1.a z))) =
    (loR i).val.2 (free (sphereCast (show 3 = B.M.dim+1-(B.M.dim-2) by omega) z.1,z.2))
  wallB : ∀ j z, P.P.outgoing.map (P.level (level ((hiR j).val.1.a z))) =
    (P.lo j).val.2 (free (sphereCast (show B.M.dim-2+1 = B.M.dim+1-2 by omega) z.1,diskCast (show B.M.dim-(B.M.dim-2) = 2 by omega) z.2))
  ab : Fin n → Surface 2 ≃ₜ belt (B.M.dim-2) (B.M.dim+1-(B.M.dim-2))
  ba : Fin n → Surface (B.M.dim-2) ≃ₜ belt 2 (B.M.dim+1-2)
  faceA : ∀ i x, U.lower.outgoing.map (level.symm (P.level.symm (att (hi i).val.1 x))) =
    (loR i).val.2 (ab i x).val
  faceB : ∀ j y, P.P.outgoing.map (P.level (level (att (hiR j).val.1 y))) =
    (P.lo j).val.2 (ba j y).val
  motion : ∀ i, ∃ H : C(unitInterval × Surgery.S 2,P.M),
    (∀ u, H (0,u) = Surgery.core (b i) u) ∧
    ∀ x, H (1,P202.SpheresDisks.diskBoundaryHomeomorph 3 x) = P.level.symm (att (hi i).val.1 x)
  front : Fin n → Fin n → Surface 2 → E 2
  back : Fin n → Fin n → Surface (B.M.dim-2) → E (B.M.dim-2)
  normalF : ∀ i j x r, P.P.outgoing.map (att (hi i).val.1 x) = (P.lo j).val.2 r →
    front i j x = r.1.val
  normalR : ∀ j i y r, U.lower.outgoing.map (att (hiR j).val.1 y) = (loR i).val.2 r →
    back j i y = r.1.val
  transverse : PairedSignSpec.TransversePair (M := P.M) (d := B.M.dim)
    (fun i => P.level.symm ∘ att (hi i).val.1) (fun j => level ∘ att (hiR j).val.1)
    front back

def statement : Prop := ∀ {B : IncomingManifold} {n : ℕ} (P : LowerData B n)
    (hd : 5 ≤ B.M.dim) (b : Fin n → Surgery.Datum P.M 2 (B.M.dim-3)),
  Pairwise (fun i j => Disjoint (range (b i).a) (range (b j).a)) →
  Nonempty (Data P hd b)

end IndexGeometry.TOP08.PairedUpperSpec
