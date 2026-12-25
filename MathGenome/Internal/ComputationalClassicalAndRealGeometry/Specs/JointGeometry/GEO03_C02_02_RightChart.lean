import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod

open MulOpposite

namespace JointGeometry.RightChartSpec

open ProjectiveSpec

section Chart

variable {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T]

/-- The vector hyperplane with first coordinate zero. -/
def infinity : Submodule K (K × T) := LinearMap.ker (LinearMap.fst K K T)

/-- The homogeneous point with representative `(1, x)`. -/
def finitePoint (x : T) : Projectivization K (K × T) :=
  Projectivization.mk K (1, x) (fun h => one_ne_zero (congrArg Prod.fst h))

/-- The homogeneous point with representative `(0, v)`. -/
def idealPoint (v : T) (hv : v ≠ 0) : Projectivization K (K × T) :=
  Projectivization.mk K (0, v) (fun h => hv (congrArg Prod.snd h))

/-- The projective closure of an affine line with base point `x` and direction `v`. -/
def lineClosure (x v : T) : Submodule K (K × T) :=
  Submodule.span K ({(1, x), (0, v)} : Set (K × T))

/-- Vector coordinates of a translate of the one-dimensional direction. -/
def affineLine (x v : T) : Set T := {y | ∃ a : K, y = x + a • v}

/-- The finite part of a projective subspace in affine coordinates. -/
def trace (L : Submodule K (K × T)) : Set T := {x | finitePoint x ∈ pointSet L}

def infinityHyperplane : Prop := ∀ (K T : Type*) [DivisionRing K] [AddCommGroup T]
    [Module K T], IsHyperplane (infinity : Submodule K (K × T))

def finiteChart : Prop := ∀ (K T : Type*) [DivisionRing K] [AddCommGroup T]
    [Module K T], Function.Injective (finitePoint (K := K) (T := T)) ∧
    Set.range (finitePoint (K := K) (T := T)) = (pointSet (infinity (K := K) (T := T)))ᶜ

def normalize : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T]
    (c : K) (x : T) (hc : c ≠ 0),
    Projectivization.mk K (c, x) (fun h => hc (congrArg Prod.fst h)) =
      finitePoint (c⁻¹ • x)

def lineClosureLine : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T]
    [Module K T] (x v : T), v ≠ 0 → IsLine (lineClosure (K := K) x v)

def traceLineClosure : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T]
    [Module K T] (x v : T), trace (lineClosure (K := K) x v) = affineLine (K := K) x v

def lineClosureIdeal : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T]
    [Module K T] (x v : T) (hv : v ≠ 0),
    pointSet (lineClosure (K := K) x v) ∩ pointSet infinity = {idealPoint v hv}

def lineMeetingChart : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T]
    [Module K T] (L : Submodule K (K × T)), IsLine L →
    (¬ L ≤ infinity ↔ ∃ x v : T, v ≠ 0 ∧ L = lineClosure x v)

def traceEmpty : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T]
    [Module K T] (L : Submodule K (K × T)), trace L = ∅ ↔ L ≤ infinity

def idealDirection : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T]
    [Module K T] (v w : T) (hv : v ≠ 0) (hw : w ≠ 0),
    idealPoint (K := K) v hv = idealPoint w hw ↔
      Submodule.span K {v} = Submodule.span K {w}

def idealExhaustion : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T]
    [Module K T] (p : Projectivization K (K × T)),
    p ∈ pointSet infinity ↔ ∃ (v : T) (hv : v ≠ 0), p = idealPoint v hv

def closureUnique : Prop := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T]
    [Module K T] (x v : T), v ≠ 0 →
    ∃! L : Submodule K (K × T), IsLine L ∧ trace L = affineLine (K := K) x v

end Chart

/-- Incidence, including line rank, is transported by changes of homogeneous coordinates. -/
def coordinateIncidence : Prop := ∀ {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (L : Submodule K V),
    (IsLine (L.map e.toLinearMap) ↔ IsLine L) ∧
    ∀ p, projectivity e p ∈ pointSet (L.map e.toLinearMap) ↔ p ∈ pointSet L

/-- A hyperplane of ordinary projective coordinate space can be made `X₀ = 0`. -/
def hyperplaneCoordinates : Prop := ∀ (F : Type*) [Field F] (n : ℕ)
    (H : Submodule F (Fin (n + 1) → F)), IsHyperplane H →
    ∃ e : (Fin (n + 1) → F) ≃ₗ[F] (F × (Fin n → F)),
      H.map e.toLinearMap = infinity

section Right

variable {D T : Type*} [DivisionRing D] [AddCommGroup T] [Module Dᵐᵒᵖ T]

/-- Coordinates on the right regular module expressed in the acting scalar ring. -/
def rightCoordinates : (D × T) ≃ₗ[Dᵐᵒᵖ] (Dᵐᵒᵖ × T) where
  toFun z := (op z.1, z.2)
  invFun z := (unop z.1, z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rightNormalize : Prop := ∀ {D T : Type*} [DivisionRing D] [AddCommGroup T]
    [Module Dᵐᵒᵖ T] (c : D) (x : T) (hc : c ≠ 0),
    Projectivization.mk Dᵐᵒᵖ (c, x) (fun h => hc (congrArg Prod.fst h)) =
      Projectivization.mk Dᵐᵒᵖ (1, rightSMul x c⁻¹)
        (fun h => one_ne_zero (congrArg Prod.fst h))

def rightTrace : Prop := ∀ {D T : Type*} [DivisionRing D] [AddCommGroup T]
    [Module Dᵐᵒᵖ T] (x v : T),
    trace (lineClosure (K := Dᵐᵒᵖ) x v) = {y | ∃ a : D, y = x + rightSMul v a}

/-- The right regular coordinates preserve the chart, its closures, and their representatives. -/
def rightCompatibility : Prop := ∀ (D T : Type*) [DivisionRing D] [AddCommGroup T]
    [Module Dᵐᵒᵖ T],
  let e := rightCoordinates (D := D) (T := T)
  Function.Bijective (projectivity e) ∧
    (LinearMap.ker (LinearMap.fst Dᵐᵒᵖ D T)).map e.toLinearMap = infinity ∧
    (∀ x v : T, (Submodule.span Dᵐᵒᵖ ({((1 : D), x), (0, v)} : Set (D × T))).map
      e.toLinearMap = lineClosure x v) ∧
    (∀ x : T, projectivity e
      (Projectivization.mk Dᵐᵒᵖ ((1 : D), x) (fun h => one_ne_zero (congrArg Prod.fst h))) =
        finitePoint x) ∧
    ∀ (v : T) (hv : v ≠ 0), projectivity e
      (Projectivization.mk Dᵐᵒᵖ ((0 : D), v) (fun h => hv (congrArg Prod.snd h))) =
        idealPoint v hv

end Right

section Field

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).toRingHom
      (RingEquiv.toOpposite F).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite F)

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).symm.toRingHom
      (RingEquiv.toOpposite F).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite F)

/-- The field-to-right scalar equivalence in split homogeneous coordinates. -/
def fieldCoordinates (F ι : Type*) [Field F] :
    (F × (ι → F)) ≃ₛₗ[(RingEquiv.toOpposite F).toRingHom] (Fᵐᵒᵖ × (ι → F)) where
  toFun z := (op z.1, z.2)
  invFun z := (unop z.1, z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a z := Prod.ext ((RingEquiv.toOpposite F).map_mul a z.1)
    ((fieldCoordinateEquiv F ι).map_smulₛₗ a z.2)

def fieldCompatibility : Prop := ∀ (F ι : Type*) [Field F],
  let e := fieldCoordinates F ι
  let f := Projectivization.map e.toLinearMap e.injective
  Function.Bijective f ∧
    (infinity (K := F) (T := ι → F)).map e.toLinearMap = infinity ∧
    (∀ x v : ι → F, (lineClosure (K := F) x v).map e.toLinearMap = lineClosure x v) ∧
    (∀ x : ι → F, f (finitePoint (K := F) x) = finitePoint x) ∧
    (∀ (v : ι → F) (hv : v ≠ 0), f (idealPoint (K := F) v hv) = idealPoint v hv) ∧
    ∀ (L : Submodule F (F × (ι → F))) (p : Projectivization F (F × (ι → F))),
      f p ∈ pointSet (L.map e.toLinearMap) ↔ p ∈ pointSet L

end Field

set_option linter.checkUnivs false
/-- Types of the canonical chart constructions. -/
def infinityType := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T],
  Submodule K (K × T)
def finitePointType := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T],
  T → Projectivization K (K × T)
def idealPointType := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T],
  (v : T) → v ≠ 0 → Projectivization K (K × T)
def lineClosureType := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T],
  T → T → Submodule K (K × T)
def affineLineType := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T],
  T → T → Set T
def traceType := ∀ {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T],
  Submodule K (K × T) → Set T
def rightCoordinatesType := ∀ {D T : Type*} [DivisionRing D] [AddCommGroup T]
    [Module Dᵐᵒᵖ T], (D × T) ≃ₗ[Dᵐᵒᵖ] (Dᵐᵒᵖ × T)
local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).toRingHom
      (RingEquiv.toOpposite F).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite F)

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).symm.toRingHom
      (RingEquiv.toOpposite F).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite F)

def fieldCoordinatesType := ∀ (F ι : Type*) [Field F],
  (F × (ι → F)) ≃ₛₗ[(RingEquiv.toOpposite F).toRingHom] (Fᵐᵒᵖ × (ι → F))

end JointGeometry.RightChartSpec
