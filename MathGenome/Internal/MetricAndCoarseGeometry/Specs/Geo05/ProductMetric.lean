import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! The square-sum products underlying C04.04, C04.10 and D02.03. -/

namespace Specs.Geo05.ProductMetric

universe u v w

abbrev finiteProductType := {ι : Type u} → (ι → Type v) → Type (max u v)

abbrev finiteProductValue : finiteProductType.{u, v} :=
  fun X => PiLp 2 X

abbrev binaryProductType := Type v → Type w → Type (max v w)

abbrev binaryProductValue : binaryProductType.{v, w} :=
  fun A B => WithLp 2 (A × B)

abbrev finitePointType :=
  {ι : Type u} → {X : ι → Type v} → ((i : ι) → X i) → finiteProductValue X

def finitePointValue : finitePointType.{u, v} :=
  fun x => WithLp.toLp 2 x

abbrev coordinateType :=
  {ι : Type u} → {X : ι → Type v} → finiteProductValue X → (i : ι) → X i

def coordinateValue : coordinateType.{u, v} :=
  fun p => WithLp.ofLp p

abbrev binaryPointType :=
  {A : Type v} → {B : Type w} → A → B → binaryProductValue A B

def binaryPointValue : binaryPointType.{v, w} :=
  fun a b => WithLp.toLp 2 (a, b)

abbrev firstType := {A : Type v} → {B : Type w} → binaryProductValue A B → A

def firstValue : firstType.{v, w} :=
  fun p => (WithLp.ofLp p).1

abbrev secondType := {A : Type v} → {B : Type w} → binaryProductValue A B → B

def secondValue : secondType.{v, w} :=
  fun p => (WithLp.ofLp p).2

def finiteDistType : Prop :=
  ∀ {ι : Type u} {X : ι → Type v} [Fintype ι] [∀ i, MetricSpace (X i)]
    (p q : finiteProductValue X),
    dist p q = Real.sqrt (∑ i, dist (p i) (q i) ^ (2 : ℕ))

def binaryDistType : Prop :=
  ∀ {A : Type v} {B : Type w} [MetricSpace A] [MetricSpace B]
    (p q : binaryProductValue A B),
    dist p q = Real.sqrt (dist (firstValue p) (firstValue q) ^ (2 : ℕ) +
      dist (secondValue p) (secondValue q) ^ (2 : ℕ))

def emptyProductType : Prop :=
  ∀ {ι : Type u} {X : ι → Type v} [IsEmpty ι],
    ∃ o : finiteProductValue X, ∀ p : finiteProductValue X, p = o

abbrev twoFactorsEquivType :=
  {Y : Fin 2 → Type v} → finiteProductValue Y ≃ binaryProductValue (Y 0) (Y 1)

def twoFactorsEquivValue : twoFactorsEquivType.{v} :=
  fun {Y} =>
    ((WithLp.equiv 2 ((i : Fin 2) → Y i)).trans (piFinTwoEquiv Y)).trans
      (WithLp.equiv 2 (Y 0 × Y 1)).symm

def twoFactorsIsometryType : Prop :=
  ∀ {Y : Fin 2 → Type v} [∀ i, MetricSpace (Y i)],
    Isometry (twoFactorsEquivValue (Y := Y))

-- Use the common universe for the two-coordinate family when the factors
-- are supplied in different universes.
abbrev liftedFactorsType := Type v → Type w → Fin 2 → Type (max v w)

abbrev liftedFactorsValue : liftedFactorsType.{v, w} :=
  fun A B => ![ULift.{w} A, ULift.{v} B]

instance liftedFactorsMetric (A : Type v) (B : Type w) [MetricSpace A] [MetricSpace B] :
    ∀ i, MetricSpace (liftedFactorsValue A B i) :=
  Fin.cons (α := fun i => MetricSpace (liftedFactorsValue A B i))
    (inferInstance : MetricSpace (ULift.{w} A))
    (Fin.cons (inferInstance : MetricSpace (ULift.{v} B)) (fun i => isEmptyElim i))

abbrev liftedFactorsEquivType :=
  {A : Type v} → {B : Type w} →
    finiteProductValue (liftedFactorsValue A B) ≃ binaryProductValue A B

def liftedFactorsEquivValue : liftedFactorsEquivType.{v, w} :=
  fun {A B} =>
    ((WithLp.equiv 2 ((i : Fin 2) → liftedFactorsValue A B i)).trans
      (piFinTwoEquiv (liftedFactorsValue A B))).trans
        ((Equiv.prodCongr Equiv.ulift Equiv.ulift).trans (WithLp.equiv 2 (A × B)).symm)

def liftedFactorsIsometryType : Prop :=
  ∀ {A : Type v} {B : Type w} [MetricSpace A] [MetricSpace B],
    Isometry (liftedFactorsEquivValue (A := A) (B := B))

end Specs.Geo05.ProductMetric
