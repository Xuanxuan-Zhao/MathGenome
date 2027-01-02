import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open Set
open scoped ContDiff ENNReal Manifold
namespace IndexGeometry.GEO12.Parabolic.Systems
open Sobolev Geometry
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

abbrev Path (E : SmoothBundle M K) := ℝ → Field E
abbrev Ix (M : Manifold) := Fin M.dim
abbrev Vec (E : SmoothBundle M K) := Fin E.rank → K
abbrev Mat (M : Manifold) := Ix M → Ix M → ℝ

def distance (p q : X M × ℝ) : ℝ := dist p.1 q.1 + Real.sqrt |p.2 - q.2|

variable {V : Type} [NormedAddCommGroup V]

def seminorm (S : Set (X M × ℝ)) (α : ℝ) (f : X M × ℝ → V) : ℝ≥0∞ :=
  ⨆ p ∈ S, ⨆ q ∈ S, ⨆ _ : p ≠ q,
    ENNReal.ofReal (‖f p - f q‖ / distance p q ^ α)

def supCost (S : Set (X M × ℝ)) (f : X M × ℝ → V) : ℝ≥0∞ :=
  ⨆ p ∈ S, ENNReal.ofReal ‖f p‖

def mixed (D : Set (X M)) (I : Set ℝ) (r s : ℕ)
    (f : X M × ℝ → K) (p : X M × ℝ) :=
  iteratedFDerivWithin ℝ r (fun x =>
    iteratedFDerivWithin ℝ s (fun t => f (x,t)) I p.2) D p.1

/-- Time has weight two. At weight k-1 include the usual time
exponent (1+α)/2. At weight k use the joint parabolic seminorm. -/
def localNorm (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α : ℝ)
    (f : X M × ℝ → K) : ℝ≥0∞ :=
  let S := D ×ˢ I
  ∑ s ∈ Finset.range (k / 2 + 1), ∑ r ∈ Finset.range (k - 2*s + 1),
    let F := mixed D I r s f
    supCost S F + (if r + 2*s = k then seminorm S α F else 0) +
      (if r + 2*s + 1 = k then
        ⨆ x ∈ D, ⨆ t ∈ I, ⨆ u ∈ I, ⨆ _ : t ≠ u,
          ENNReal.ofReal (‖F (x,t) - F (x,u)‖ / |t-u| ^ ((1+α)/2))
       else 0)

def Regular (D : Set (X M)) (I : Set ℝ) (k : ℕ) (f : X M × ℝ → K) : Prop :=
  ∀ s : ℕ, 2*s ≤ k →
    (∀ x ∈ D, ContDiffOn ℝ s (fun t => f (x,t)) I) ∧
    (∀ t ∈ I, ContDiffOn ℝ (k-2*s : ℕ)
      (fun x => iteratedFDerivWithin ℝ s (fun u => f (x,u)) I t) D) ∧
    ∀ r : ℕ, r + 2*s ≤ k → ContinuousOn (mixed D I r s f) (D ×ˢ I)

variable (P : Partition E univ)
def holderNorm (I : Set ℝ) (k : ℕ) (α : ℝ) (v : Path E) : ℝ≥0∞ :=
  ∑ j, ∑ i, localNorm (domain E (P.center j) univ) I k α
    (fun p => component P (v p.2) j i p.1)

def Holder (I : Set ℝ) (k : ℕ) (α : ℝ) : Set (Path E) :=
  {v | Closed M ∧ 0 < α ∧ α < 1 ∧ holderNorm P I k α v < ⊤ ∧
    ∀ j i, Regular (domain E (P.center j) univ) I k
      (fun p => component P (v p.2) j i p.1)}

def timeDerivative (I : Set ℝ) (v : Path E) : Path E := fun t x =>
  (E.coord x x).symm (derivWithin (fun u => E.coord x x (v u x)) I t)

def axis (a x : M) (i : Ix M) : Tangent M x := coordField a i x

/-- Use the connection only on smooth local frame sections. -/
def first (D : E.Connection) (v : Field E) (x : M) (w : Tangent M x) : E.fiber x :=
  (E.coord x x).symm (mfderiv M.model 𝓘(ℝ, Vec E)
    (fun y => E.coord x y (v y)) x w : Vec E) +
  ∑ i, E.coord x x (v x) i • covD D
    (fun y => (E.coord x y).symm (Pi.single i 1)) x w

abbrev Jet (E : SmoothBundle M K) := X M × ℝ × Vec E × (Ix M → Vec E)

def jet (D : E.Connection) (a : M) (t : ℝ) (v : Field E) (x : M) : Jet E :=
  (chart a x, t, E.coord a x (v x), fun i => E.coord a x (first D v x (axis a x i)))

def second (g : RiemannianMetric M) (D : E.Connection) (a : M) (v : Field E)
    (x : M) (i j : Ix M) : E.fiber x :=
  first D (fun y => first D v y (axis a y j)) x (axis a x i) -
    first D v x (leviCivita g (coordField a j) x (axis a x i))

def quad (A : Mat M) (ξ : X M) := ∑ i, ∑ j, A i j * ξ i * ξ j

def Positive (A : Mat M) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ ξ, ξ ≠ 0 → 0 < quad A ξ

def principal (g : RiemannianMetric M) (D : E.Connection) (a : M)
    (A : Mat M) (v : Field E) (x : M) : E.fiber x :=
  ∑ i, ∑ j, (A i j : K) • second g D a v x i j

structure Background (E : SmoothBundle M K) where
  closed : Closed M
  metric : RiemannianMetric M
  conn : E.Connection
  atlas : Partition E univ

abbrev EndMat (E : SmoothBundle M K) := Fin E.rank → Fin E.rank → K
def act (A : EndMat E) (v : Vec E) : Vec E := fun i => ∑ j, A i j * v j

structure LinearData (E : SmoothBundle M K) where
  A : M → X M × ℝ → Mat M
  B : M → X M × ℝ → Ix M → EndMat E
  C : M → X M × ℝ → EndMat E

variable (G : Background E)
def linearAt (L : LinearData E) (a : M) (t : ℝ) (v : Field E) (x : M) : E.fiber x :=
  let p := (chart a x,t)
  principal G.metric G.conn a (L.A a p) v x +
    (E.coord a x).symm ((∑ i, act (E := E) (L.B a p i)
      (E.coord a x (first G.conn v x (axis a x i)))) + act (E := E) (L.C a p) (E.coord a x (v x)))

def linearOperator (L : LinearData E) (v : Path E) : Path E :=
  fun t x => linearAt G L x t (v t) x

def core (j : Fin P.count) := chart (P.center j) '' tsupport (P.cut j)

def coefficientNorm (I : Set ℝ) (α : ℝ) (L : LinearData E) : ℝ≥0∞ :=
  ∑ j, let a := P.center j
       let S := core P j ×ˢ I
       supCost S (L.A a) + seminorm S α (L.A a) +
       supCost S (L.B a) + seminorm S α (L.B a) +
       supCost S (L.C a) + seminorm S α (L.C a)

/-- Agreement tested on arbitrary smooth germs enforces descent of the
whole differential expression, including its lower coefficients. -/
def LinearSystem (I : Set ℝ) (α lam Λ : ℝ) (L : LinearData E) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < lam ∧ lam ≤ Λ ∧ coefficientNorm G.atlas I α L < ⊤ ∧
  (∀ j, ∀ p ∈ core G.atlas j ×ˢ I,
    let A := L.A (G.atlas.center j) p
    Positive A ∧ ∀ ξ : X M, lam * (∑ i, ξ i ^ 2) ≤ quad A ξ ∧
      quad A ξ ≤ Λ * (∑ i, ξ i ^ 2)) ∧
  ∀ a x, x ∈ patch E a → ∀ t ∈ I, ∀ v : Field E, ∀ U, IsOpen U → x ∈ U →
    E.SectionOn U v → linearAt G L a t v x = linearAt G L x t v x

structure QuasilinearData (E : SmoothBundle M K) where
  allowed : M → Set (Jet E)
  A : M → Jet E → Mat M
  B : M → Jet E → Vec E

def quasiAt (Q : QuasilinearData E) (a : M) (t : ℝ) (v : Field E) (x : M) : E.fiber x :=
  let z := jet G.conn a t v x
  principal G.metric G.conn a (Q.A a z) v x + (E.coord a x).symm (Q.B a z)

def QuasilinearSystem (Q : QuasilinearData E) : Prop :=
  (∀ a, IsOpen (Q.allowed a) ∧
    (∀ z ∈ Q.allowed a, z.1 ∈ domain E a univ ∧ Positive (Q.A a z)) ∧
    ContDiffOn ℝ ∞ (Q.A a) (Q.allowed a) ∧ ContDiffOn ℝ ∞ (Q.B a) (Q.allowed a)) ∧
  ∀ a x, x ∈ patch E a → ∀ t (v : Field E), ∀ U, IsOpen U → x ∈ U →
    E.SectionOn U v →
    ((jet G.conn a t v x ∈ Q.allowed a ↔ jet G.conn x t v x ∈ Q.allowed x) ∧
    (jet G.conn a t v x ∈ Q.allowed a → quasiAt G Q a t v x = quasiAt G Q x t v x))

def admissible (Q : QuasilinearData E) (t : ℝ) (v : Field E) : Prop :=
  ∀ x, jet G.conn x t v x ∈ Q.allowed x

def SmoothPath (I : Set ℝ) (v : Path E) : Prop :=
  ∀ a : M, ContDiffOn ℝ ∞ (fun p : X M × ℝ =>
    let x := (chart a).symm p.1
    E.coord a x (v p.2 x)) (domain E a univ ×ˢ I)

abbrev Slice (E : SmoothBundle M K) := ℝ → Field E → Field E

def evolution (Q : QuasilinearData E) (F : Slice E) (v : Path E) : Path E :=
  fun t x => quasiAt G Q x t (v t) x + F t (v t) x

/-- Mixed partials, indexed by explicit time order and a list of
section directions. All evaluations take place on a single slice. -/
abbrev Tower (E : SmoothBundle M K) := ℕ → ℝ → Field E → List (Field E) → Field E

def liftTower (J : Tower E) (m : ℕ) (v : Path E) (h : List (Path E)) : Path E :=
  fun t => J m t (v t) (h.map (fun w => w t))

def Multilinear (J : Tower E) (Q : QuasilinearData E) : Prop :=
  ∀ m t v, admissible G Q t v → ∀ l r : List (Field E), ∀ u w : Field E, ∀ c : ℝ,
    J m t v (l ++ (u + (c : K) • w) :: r) =
      J m t v (l ++ u :: r) + (c : K) • J m t v (l ++ w :: r)

def scaleNorm (I : Set ℝ) (k : ℕ) (α : ℝ) (v : Path E) :=
  (holderNorm P I k α v).toReal

/-- Bounded multilinear derivatives with quadratic Fréchet remainders
at every order, uniformly on restrictions of a local ball. Base paths
have two additional degrees of regularity. The first differential
extends to directions at the output regularity itself. -/
def ScaleSmooth (Q : QuasilinearData E) (J : Tower E) (α : ℝ) : Prop :=
  ∀ (k n : ℕ) (a b : ℝ), a < b →
  ∀ v ∈ Holder G.atlas (Icc a b) (k+2) α, (∀ t ∈ Icc a b, admissible G Q t (v t)) →
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
  ∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
  let I := Icc c d
  let H := Holder G.atlas I (k+2) α
  let N := scaleNorm G.atlas I (k+2) α
  let Y := Holder G.atlas I k α
  let R := scaleNorm G.atlas I k α
  ∀ u ∈ H, N (u-v) < δ →
    (∀ t ∈ I, admissible G Q t (u t)) ∧
    (∀ h ∈ Y, liftTower J 0 u [h] ∈ Y ∧ R (liftTower J 0 u [h]) ≤ C * R h) ∧
    ∀ h : List (Path E), h.length = n → (∀ w ∈ h, w ∈ H) →
      let B := C * (h.map N).prod
      liftTower J 0 u h ∈ Y ∧ R (liftTower J 0 u h) ≤ B ∧
      ∀ w ∈ H, N (u+w-v) < δ →
        R (liftTower J 0 (u+w) h - liftTower J 0 u h - liftTower J 0 u (w :: h)) ≤
          B * (N w)^2

/-- Differentiate along smooth paths, including varying arguments of
the multilinear differential. Empty directions test explicit time
dependence by taking the base path constant. -/
def TimeCompatible (Q : QuasilinearData E) (J : Tower E) : Prop :=
  ∀ a b : ℝ, a < b →
  let I := Icc a b
  ∀ v : Path E, SmoothPath I v → (∀ t ∈ I, admissible G Q t (v t)) →
  ∀ m (h : List (Path E)), (∀ w ∈ h, SmoothPath I w) →
    SmoothPath I (liftTower J m v h) ∧
    ∀ t ∈ I, timeDerivative I (liftTower J m v h) t =
      liftTower J (m+1) v h t + liftTower J m v (timeDerivative I v :: h) t +
        ∑ i : Fin h.length,
          liftTower J m v (h.set i.val (timeDerivative I (h.get i))) t

def SliceHypotheses (Q : QuasilinearData E) (α : ℝ) (F : Slice E) : Prop :=
  0 < α ∧ α < 1 ∧ ∃ J : Tower E, (∀ t v, J 0 t v [] = F t v) ∧
    Multilinear G J Q ∧ ScaleSmooth G Q J α ∧ TimeCompatible G Q J

end IndexGeometry.GEO12.Parabolic.Systems

namespace Specs.IndexGeometry.GEO12.Parabolic
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Sobolev _root_.IndexGeometry.GEO12.Parabolic.Systems
def distanceType := {M : Manifold} → X M × ℝ → X M × ℝ → ℝ
def distanceValue : distanceType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.distance
def localNormType := {M : Manifold} → {K : Type} → [RCLike K] → Set (X M) → Set ℝ → ℕ → ℝ → (X M × ℝ → K) → ℝ≥0∞
def localNormValue : localNormType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.localNorm
def BackgroundType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Type
def BackgroundValue : BackgroundType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.Background
def LinearDataType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Type
def LinearDataValue : LinearDataType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.LinearData
def QuasilinearDataType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Type
def QuasilinearDataValue : QuasilinearDataType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.QuasilinearData
def JetType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Type
def JetValue : JetType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.Jet
def SliceType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Type
def SliceValue : SliceType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.Slice
def TowerType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Type
def TowerValue : TowerType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.Tower
def PathType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Type
def PathValue : PathType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.Path
def holderNormType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Partition E univ → Set ℝ → ℕ → ℝ → Path E → ℝ≥0∞
def holderNormValue : holderNormType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.holderNorm
def HolderType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Partition E univ → Set ℝ → ℕ → ℝ → Set (Path E)
def HolderValue : HolderType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.Holder
def timeDerivativeType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Set ℝ → Path E → Path E
def timeDerivativeValue : timeDerivativeType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.timeDerivative
def firstType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → E.Connection → Field E → (x : M) → Tangent M x → E.fiber x
def firstValue : firstType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.first
def secondType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → RiemannianMetric M → E.Connection → M → Field E → (x : M) → Ix M → Ix M → E.fiber x
def secondValue : secondType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.second
def jetType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → E.Connection → M → ℝ → Field E → M → Jet E
def jetValue : jetType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.jet
def PositiveType := {M : Manifold} → Mat M → Prop
def PositiveValue : PositiveType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.Positive
def linearOperatorType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Background E → LinearData E → Path E → Path E
def linearOperatorValue : linearOperatorType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.linearOperator
def coefficientNormType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Partition E univ → Set ℝ → ℝ → LinearData E → ℝ≥0∞
def coefficientNormValue : coefficientNormType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.coefficientNorm
def LinearSystemType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Background E → Set ℝ → ℝ → ℝ → ℝ → LinearData E → Prop
def LinearSystemValue : LinearSystemType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.LinearSystem
def SmoothPathType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Set ℝ → Path E → Prop
def SmoothPathValue : SmoothPathType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.SmoothPath
def QuasilinearSystemType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Background E → QuasilinearData E → Prop
def QuasilinearSystemValue : QuasilinearSystemType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.QuasilinearSystem
def admissibleType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Background E → QuasilinearData E → ℝ → Field E → Prop
def admissibleValue : admissibleType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.admissible
def evolutionType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Background E → QuasilinearData E → Slice E → Path E → Path E
def evolutionValue : evolutionType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.evolution
def ScaleSmoothType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Background E → QuasilinearData E → Tower E → ℝ → Prop
def ScaleSmoothValue : ScaleSmoothType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.ScaleSmooth
def TimeCompatibleType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Background E → QuasilinearData E → Tower E → Prop
def TimeCompatibleValue : TimeCompatibleType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.TimeCompatible
def SliceHypothesesType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → Background E → QuasilinearData E → ℝ → Slice E → Prop
def SliceHypothesesValue : SliceHypothesesType := @_root_.IndexGeometry.GEO12.Parabolic.Systems.SliceHypotheses
end Specs.IndexGeometry.GEO12.Parabolic
