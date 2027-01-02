import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddCoreUniqueness

noncomputable section
namespace IndexGeometry.TOP08.OddTrackCylinderSpec
open Geometry GEO12 IntersectionSpec FramedSumSpec OddCoreUniquenessSpec Set Filter
open scoped Manifold Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev Inside (M : Space) := ↥(M.model.interior M)
abbrev TB (M : Space) := TangentBundle M.model M

def clock (t : unitInterval) (s : ℝ) := if t = 1 then 1 - s else s
def speed (t : unitInterval) (v : ℝ) := if t = 1 then -v else v

def coords {M : Space} {n : ℕ} (d : M.dim = n) (x y : M) : E n :=
  fun i => extChartAt M.model x y (Fin.cast d.symm i)

/-- The spatial base X is P or the interior of M. The chart and tangent
identities use the same ordering, spatial variables followed by time. -/
structure Cylinder (M : Space) {X : Type} [TopologicalSpace X] (i : X → M) where
  Z : Space
  dim : Z.dim = M.dim + 1
  base : Z ≃ₜ unitInterval × X
  boundary : ∀ z, z ∈ Z.model.boundary Z ↔ (base z).1 = 0 ∨ (base z).1 = 1
  chart : ∀ z, ∀ᶠ w in 𝓝 z, coords dim z w =
    Fin.snoc (α := fun _ => ℝ)
      (extChartAt M.model (i (base z).2) (i (base w).2))
      (clock (base z).1 (base w).1.val)
  ori : GEO12.Orientation Z

def velocity {M : Space} {X : Type} [TopologicalSpace X] {i : X → M}
    (C : Cylinder M i) (v : TB C.Z) : unitInterval × ℝ × TB M :=
  let t := (C.base v.1).1
  let u : E (M.dim + 1) := fun k => (@id (E C.Z.dim) v.2) (Fin.cast C.dim.symm k)
  (t, speed t (u (Fin.last M.dim)), ⟨i (C.base v.1).2, fun k => u k.castSucc⟩)

/-- Both boundary components are parametrized in their original charts. -/
structure Ends {M : Space} {X : Type} [TopologicalSpace X] {i : X → M}
    (C : Cylinder M i) {Y : Type} [TopologicalSpace Y] (r : Y → X) where
  Q : Space
  dim : Q.dim = M.dim
  face : Q ≃ₜ X ⊕ Y
  mark : BoundaryMarking Q C.Z
  full : range mark.incl = C.Z.model.boundary C.Z
  ori : GEO12.Orientation Q
  induced : BoundaryOrientation mark C.ori ori
  left : ∀ x, C.base (mark.incl (face.symm (.inl x))) = (0,x)
  right : ∀ y, C.base (mark.incl (face.symm (.inr y))) = (1,r y)

def FaceChart {M Q : Space} {Y : Type} [TopologicalSpace Y] (d : Q.dim = M.dim)
    (o : GEO12.Orientation Q) (u : GEO12.Orientation M) (σ : ℤ)
    (f : Y → Q) (i : Y → M) : Prop :=
  ∀ x, chartSign o (f x) = σ * chartSign u (i x) ∧
    ∀ᶠ y in 𝓝 x, coords d (f x) (f y) = extChartAt M.model (i x) (i y)

structure Source {P P' : Space} (S : Sphere P) (S' : Sphere P')
    (e : P.dim = P'.dim) (j : P ≃ₜ P') where
  C : Cylinder P (id : P → P)
  compact : CompactSpace C.Z
  split : TB C.Z ≃ₜ unitInterval × ℝ × TB P
  split_eq : ∀ v, split v = velocity C v
  D : Ends C j.symm
  incoming : FaceChart D.dim D.ori S.u (-1) (D.face.symm ∘ Sum.inl) id
  outgoing : FaceChart (D.dim.trans e) D.ori S'.u 1 (D.face.symm ∘ Sum.inr) id

abbrev InsideTB (M : Space) := {v : TB M // v.1 ∈ M.model.interior M}

structure Target (M : Space) (u : GEO12.Orientation M) where
  C : Cylinder M (Subtype.val : Inside M → M)
  split : TB C.Z ≃ₜ unitInterval × ℝ × InsideTB M
  split_eq : ∀ v, ((split v).1, (split v).2.1, (split v).2.2.val) = velocity C v
  D : Ends C (id : Inside M → Inside M)
  incoming : FaceChart D.dim D.ori u (-1) (D.face.symm ∘ Sum.inl) Subtype.val
  outgoing : FaceChart D.dim D.ori u 1 (D.face.symm ∘ Sum.inr) Subtype.val

def sourceStatement : Prop :=
  ∀ {P P' : Space} (S : Sphere P) (S' : Sphere P') (e : P.dim = P'.dim)
    (j : P ≃ₜ P'), (∀ x, S'.radial (j x) = radialTransport e (S.radial x)) →
    GEO12.Smooth P P' j → GEO12.Smooth P' P j.symm → Nonempty (Source S S' e j)

def targetStatement : Prop :=
  ∀ (M : Space) (u : GEO12.Orientation M), Nonempty (Target M u)

end IndexGeometry.TOP08.OddTrackCylinderSpec
