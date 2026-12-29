import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerSignature
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_01

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker
open Conversion
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

abbrev Axis (n : ℕ) := E n × (E n →L[ℝ] ℝ)
abbrev Rel (l n : ℕ) := Axis l × Axis n
abbrev Param (l n : ℕ) := (E n × E n) × E (l-n)
variable {l n N r i k : ℕ} {X : Opens (E n)} {Y : Opens (E l)}

def object (z : E n × E n) : Axis n := (z.1, InnerProductSpace.toDual ℝ (E n) z.2)

def lift (P : FioLimits.Patch Y X N) (q : Space l n N) : Rel l n :=
  ((q.1.1, fderiv ℝ (fun y => P.φ ((y,q.1.2),q.2)) q.1.1),
   (q.1.2, -fderiv ℝ (fun x => P.φ ((q.1.1,x),q.2)) q.1.2))

/-- Finite phase sum in local half-density coordinates. A smooth summand
can be included using zero frequency variables. -/
structure Family (Y : Opens (E l)) (X : Opens (E n)) (r : ℕ) where
  N : Fin r → ℕ
  P : ∀ j, FioLimits.Patch Y X (N j)

variable (F : Family Y X r)
def active (j : Fin r) :=
  criticalSet (F.P j).Ω (F.P j).φ ∩ phaseEssentialSupport (F.P j).a

def relevant := ⋃ j, lift (F.P j) '' active F j

/-- C is the localized canonical patch. Require the phase germs to
parametrize it only near the essential critical supports. Immersion is
tested on the phase critical tangent with dy = 0. -/
structure Hyp (C : Set (Rel l n)) (m : ℝ) : Prop where
  order : ∀ j, (F.P j).order = m
  inj : Set.InjOn Prod.fst (relevant F)
  immersed : ∀ j, ∀ q ∈ active F j, Immersion (F.P j).φ q
  germs : ∀ j, ∀ q ∈ active F j,
    ∀ᶠ p in 𝓝[criticalSet (F.P j).Ω (F.P j).φ] q, lift (F.P j) p ∈ C
  embedded : ∀ c ∈ relevant F, ∃ T, EmbeddedPatchAt C c (l+n) T
  compact : ∀ z, z.2 ≠ 0 → IsCompact {c ∈ relevant F | c.2 = object z}

def Normal (K : Kernel X) : Prop :=
  ∃ T : FioLimits.Op Y X, ∀ u,
    (∀ f, FioLimits.pair f (T u) = ∑ j, phaseAction (F.P j).K u f) ∧
    ∀ v w : TestSpace X, (∀ x, w x = star (v x)) →
      kernelAction K u w = ∫ y, star (T v y) * T u y

structure SplitBase (l n : ℕ) where
  i : ℕ
  k : ℕ
  B : (E i × E k) ≃L[ℝ] (E l × E n)
  vol : MeasurePreserving B

def project (A : SplitBase l n) (c : Rel l n) : E A.i × E A.k :=
  ((A.B.symm (c.1.1,c.2.1)).1,
   (InnerProductSpace.toDual ℝ (E A.k)).symm
     (((c.1.2.coprod (-c.2.2)).comp A.B.toContinuousLinearMap).comp
       (ContinuousLinearMap.inr ℝ (E A.i) (E A.k))))

def branches (c : Rel l n) (j : Fin r) := {q ∈ active F j | lift (F.P j) q = c}

/-- Use one mixed frame for all branches at c. The finite sets enumerate
all supported critical preimages, including coincident phase sheets. -/
def Total (A : SplitBase l n) (c : Rel l n) (s : ℂ) : Prop :=
  ∃ b : Fin r → ℂ, s = ∑ j, b j ∧ ∀ j,
    let P := F.P j
    let φ := fun q : Space A.i A.k (F.N j) => P.φ (A.B q.1,q.2)
    let Q := fun q : Space l n (F.N j) => (A.B.symm q.1,q.2)
    ∃ (S : Finset (Space l n (F.N j))) (a : Space l n (F.N j) → ℂ),
      (S : Set _) = branches F c j ∧
      (∀ q ∈ S, (jac φ (Q q)).det ≠ 0 ∧
        Tendsto (fun R : ℝ => (R ^ (-phaseOrder (l+n) (F.N j) P.order) : ℝ) •
          P.a (q.1,R • q.2)) atTop (𝓝 (a q))) ∧
      b j = ∑ q ∈ S, Conversion.transition φ (Q q) (a q)

def Visible (z : E n × E n) : Prop :=
  ∃ c ∈ relevant F, c.2 = object z ∧ ∃ A s, Total F A c s ∧ s ≠ 0

/-- Coordinates (x,ξ,t) on the relation. D converts the mixed symbol
density into these coordinates before division by |dx dξ|. -/
structure Piece (l n : ℕ) where
  A : SplitBase l n
  g : Param l n → Rel l n
  inv : Rel l n → E (l-n)
  U : Set (E (l-n))
  weight : E (l-n) → ℝ
  D : E (l-n) → ℝ
  s : E (l-n) → ℂ

namespace Piece
variable (P : Piece l n) (z : E n × E n)
def point (t : E (l-n)) := P.g (z,t)
open Classical in
def share (c : Rel l n) :=
  if P.inv c ∈ P.U ∧ P.point z (P.inv c) = c then P.weight (P.inv c) else 0

def value (t : E (l-n)) :=
  P.weight t * ((2 * π : ℝ) ^ (-((l-n : ℕ) : ℝ) / 2) * P.D t) * ‖P.s t‖^2

structure Valid (C : Set (Rel l n)) : Prop where
  op : IsOpen P.U
  smooth : ContDiff ℝ ∞ P.weight
  supp : HasCompactSupport P.weight
  inside : tsupport P.weight ⊆ P.U
  nonneg : ∀ t, 0 ≤ P.weight t
  density : ContDiffOn ℝ ∞ P.D P.U
  positive : ∀ t ∈ P.U, 0 < P.D t
  symbol : ContDiffOn ℝ ∞ P.s P.U
  chart : ∀ t ∈ P.U, ContDiffAt ℝ ∞ P.g (z,t) ∧ ContDiffAt ℝ ∞ P.inv (P.point z t) ∧
    ∀ᶠ p in 𝓝 (z,t), P.g p ∈ C ∧ (P.g p).2 = object p.1 ∧ P.inv (P.g p) = p.2
  jacobian : ∀ t ∈ P.U,
    Measure.map (fderiv ℝ (project P.A ∘ P.g) (z,t)) volume =
      ENNReal.ofReal (P.D t)⁻¹ • volume
  total : ∀ t ∈ P.U, Total F P.A (P.point z t) (P.s t)
  compatible : ∀ t ∈ P.U, ∀ A a, Total F A (P.point z t) a → a ≠ 0 → P.s t ≠ 0
end Piece

def FiberIntegral (C : Set (Rel l n)) (z : E n × E n) (v : ℝ) : Prop :=
  ∃ d : ℕ, ∃ P : Fin d → Piece l n,
    (∀ j, Piece.Valid F (P j) z C) ∧
    (∀ c ∈ relevant F, c.2 = object z → ∑ j, (P j).share z c = 1) ∧
    v = ∑ j, ∫ t in (P j).U, (P j).value t

def Result (C : Set (Rel l n)) (m : ℝ) (K : Kernel X) : Prop :=
  let μ := 2*m + ((l : ℝ)-n)/2
  Normal F K ∧ IsClassicalPsi μ K ∧
    ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 →
      ∃ v : ℝ, FiberIntegral F C z v ∧ Change.PrincipalAt K μ z.1 z.2 v ∧
        (Visible F z → 0 < v ∧ KernelEllipticAt μ K z)

def Expected.normal : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)} (F : Family Y X r)
    (C : Set (Rel l n)) (m : ℝ), Hyp F C m → ∃ K, Result F C m K
end JointExpansions.AN19.Bolker
