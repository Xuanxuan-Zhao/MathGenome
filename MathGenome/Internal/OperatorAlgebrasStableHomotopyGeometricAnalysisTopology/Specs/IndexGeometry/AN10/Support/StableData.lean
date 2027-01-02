import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.UnitInterval

/-! Matrix representatives and relations for AN-10 §7.1.
All dimensions include zero. The intrinsic projection theory takes C
as given. Relative representatives always use the forced unitization. -/
noncomputable section
namespace IndexGeometry.AN10.StableData.Spec
universe u v

def MatType := Type u → ℕ → Type u
abbrev Mat : MatType.{u} :=
  fun C n => CStarMatrix (Fin n) (Fin n) C

def amplifyType := ∀ {C : Type u} {D : Type v} {n : ℕ}, (C → D) → Mat C n → Mat D n
abbrev amplify : amplifyType.{u,v} :=
  fun f x => x.map f

def blocksType := ∀ {C : Type u} {m n : ℕ}, Mat C m →
  CStarMatrix (Fin m) (Fin n) C → CStarMatrix (Fin n) (Fin m) C →
  Mat C n → Mat C (m+n)
abbrev blocks : blocksType.{u} :=
  fun {_} {m n} a b c d =>
    let e := (finSumFinEquiv (m := m) (n := n)).symm
    CStarMatrix.ofMatrix ((Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a)
      (CStarMatrix.ofMatrix.symm b) (CStarMatrix.ofMatrix.symm c)
      (CStarMatrix.ofMatrix.symm d)).submatrix e e)

def blockSumType := ∀ {C : Type u} [Zero C] {m n : ℕ}, Mat C m → Mat C n → Mat C (m+n)
abbrev blockSum : blockSumType.{u} :=
  fun x y => blocks x 0 0 y

def flattenType := ∀ {C : Type u} {m n : ℕ}, Mat (Mat C n) m → Mat C (m*n)
abbrev flatten : flattenType.{u} :=
  fun {_} {m n} x =>
    let e := (finProdFinEquiv (m := m) (n := n)).symm
    CStarMatrix.ofMatrix fun i j => x (e i).1 (e j).1 (e i).2 (e j).2

def AugMatType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], ℕ → Type u
abbrev AugMat : AugMatType.{u} :=
  fun A _ => Mat (Star.Spec.ForcedUnitization A)

def scalarPartType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], ∀ {n : ℕ}, AugMat A n → Mat ℂ n
abbrev scalarPart : scalarPartType.{u} :=
  fun A _ => amplify (Star.Spec.augmentation A)

def scalarLiftType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], ∀ {n : ℕ}, Mat ℂ n → AugMat A n
abbrev scalarLift : scalarLiftType.{u} :=
  fun A _ => amplify (algebraMap ℂ (Star.Spec.ForcedUnitization A))

def ProjectionType := ∀ (C : Type u) [CStarAlgebra C], ∀ {n : ℕ}, Mat C n → Prop
abbrev Projection : ProjectionType.{u} :=
  fun _ _ {_} p => star p = p ∧ p * p = p

def PartialIsometryType := ∀ (C : Type u) [CStarAlgebra C], ∀ {n : ℕ}, Mat C n → Prop
abbrev PartialIsometry : PartialIsometryType.{u} :=
  fun C _ {_} v => Projection C (star v * v) ∧ Projection C (v * star v)

def EquivalentType := ∀ (C : Type u) [CStarAlgebra C], ∀ {n : ℕ}, Mat C n → Mat C n → Prop
abbrev Equivalent : EquivalentType.{u} :=
  fun C _ {n} p q =>
    ∃ v : Mat C n, PartialIsometry C v ∧ star v * v = p ∧ v * star v = q

def PathInType := ∀ {X : Type u} [TopologicalSpace X], (X → Prop) → X → X → Prop
abbrev PathIn : PathInType.{u} :=
  fun {X} _ P x y => ∃ f : unitInterval → X,
    Continuous f ∧ f 0 = x ∧ f 1 = y ∧ ∀ t, P (f t)

def RelativeUnitaryType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], ∀ {n : ℕ}, AugMat A n → Prop
abbrev RelativeUnitary : RelativeUnitaryType.{u} :=
  fun A _ {n} x => x ∈ unitary (AugMat A n) ∧ scalarPart A x = 1

def RelativeInvertibleType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], ∀ {n : ℕ}, AugMat A n → Prop
abbrev RelativeInvertible : RelativeInvertibleType.{u} :=
  fun A _ {_} x => IsUnit x ∧ scalarPart A x = 1

def zeroPadType := ∀ (C : Type u) [CStarAlgebra C], ∀ {n N : ℕ}, n ≤ N → Mat C n → Mat C N
abbrev zeroPad : zeroPadType.{u} :=
  fun C _ {n N} h x =>
    let e := Fin.cast (Nat.add_sub_of_le h).symm
    CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm
      (blockSum x (0 : Mat C (N-n)))).submatrix e e)

def identityPadType := ∀ (C : Type u) [CStarAlgebra C], ∀ {n N : ℕ}, n ≤ N → Mat C n → Mat C N
abbrev identityPad : identityPadType.{u} :=
  fun C _ {n N} h x =>
    let e := Fin.cast (Nat.add_sub_of_le h).symm
    CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm
      (blockSum x (1 : Mat C (N-n)))).submatrix e e)

def ProjectionsType := ∀ (C : Type u) [CStarAlgebra C], Type u
abbrev Projections : ProjectionsType.{u} :=
  fun C _ => Σ n : ℕ, {x : Mat C n // Projection C x}

def StableEquivalentType := ∀ (C : Type u) [CStarAlgebra C], Projections C → Projections C → Prop
abbrev StableEquivalent : StableEquivalentType.{u} :=
  fun C _ x y =>
    ∃ (N : ℕ) (hx : x.1 ≤ N) (hy : y.1 ≤ N),
      Equivalent C
        (zeroPad C hx x.2.val)
        (zeroPad C hy y.2.val)

def StableProjectionPathType := ∀ (C : Type u) [CStarAlgebra C], Projections C → Projections C → Prop
abbrev StableProjectionPath : StableProjectionPathType.{u} :=
  fun C _ x y =>
    ∃ (N : ℕ) (hx : x.1 ≤ N) (hy : y.1 ≤ N),
      PathIn (Projection C)
        (zeroPad C hx x.2.val)
        (zeroPad C hy y.2.val)

def UnitariesType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Type u
abbrev Unitaries : UnitariesType.{u} :=
  fun A _ => Σ n : ℕ, {x : AugMat A n // RelativeUnitary A x}

def StableUnitaryPathType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Unitaries A → Unitaries A → Prop
abbrev StableUnitaryPath : StableUnitaryPathType.{u} :=
  fun A _ x y =>
    ∃ (N : ℕ) (hx : x.1 ≤ N) (hy : y.1 ≤ N),
      PathIn (RelativeUnitary A)
        (identityPad (Star.Spec.ForcedUnitization A) hx x.2.val)
        (identityPad (Star.Spec.ForcedUnitization A) hy y.2.val)

def InvertiblesType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Type u
abbrev Invertibles : InvertiblesType.{u} :=
  fun A _ => Σ n : ℕ, {x : AugMat A n // RelativeInvertible A x}

def StableInvertiblePathType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Invertibles A → Invertibles A → Prop
abbrev StableInvertiblePath : StableInvertiblePathType.{u} :=
  fun A _ x y =>
    ∃ (N : ℕ) (hx : x.1 ≤ N) (hy : y.1 ≤ N),
      PathIn (RelativeInvertible A)
        (identityPad (Star.Spec.ForcedUnitization A) hx x.2.val)
        (identityPad (Star.Spec.ForcedUnitization A) hy y.2.val)

end IndexGeometry.AN10.StableData.Spec
