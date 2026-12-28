import Mathlib.LinearAlgebra.ExteriorPower.Basis
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMetric
import Mathlib.LinearAlgebra.Determinant

noncomputable section
namespace JointTopology.Bundles.Reductions
open Frames Reduction Specs.Geo0702.Core.Principal
variable {K X P : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace P] {n k : ℕ}

def metrics : Prop := ∀ {K X : Type} [RCLike K] [TopologicalSpace X]
    (V : VBundle K X) (B : PrincipalBundle (GeneralLinear K V.rank) X (Frame V)),
    B.proj = Frame.base → B.action.act = right V →
    ∃ e : V.Metric ≃ Subbundles B (isometryGroup K V.rank),
      ∀ m p, p ∈ (e m).val ↔ orthonormal V m p

abbrev UnitScalars (K : Type) [RCLike K] := {z : K // star z * z = 1}
def det (g : isometryGroup K n) : K := ↑(LinearEquiv.det g.val)
def special (K : Type) [RCLike K] (n : ℕ) :=
  (LinearEquiv.det.comp (isometryGroup K n).subtype).ker

def determinant : Prop :=
  ∀ (K : Type) [RCLike K] (n : ℕ) (i : Fin n),
    ∃ (e : (isometryGroup K n ⧸ special K n) ≃ₜ UnitScalars K)
      (d : C(UnitScalars K,isometryGroup K n)),
      (∀ g, (e (QuotientGroup.mk g)).val = det g) ∧
      (∀ z v j, (d z).val v j = (if j = i then z.val else 1) * v j) ∧
      ∀ z, e.symm z = QuotientGroup.mk (d z)

variable (B : PrincipalBundle (isometryGroup K n) X P)

/-- Unit top wedges in orthonormal coordinates. Over the reals the two
coefficients are the signs of the ordered orthonormal bases. -/
abbrev Volumes := {f : C(P,K) // (∀ p, star (f p) * f p = 1) ∧
  ∀ p g, det g * f (B.action.act p g) = f p}

/-- Coordinate expressions of a unitary map from the trivial line.
Continuity is joint in the frame and the scalar. -/
abbrev Trivs := {t : P → (K ≃ₗ[K] K) // Continuous (fun a : P × K => t a.1 a.2) ∧
  (∀ p z w, star (t p z) * t p w = star z * w) ∧
  ∀ p g z, det g * t (B.action.act p g) z = t p z}

def volumes : Prop :=
  ∀ {K X P : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace P]
    {n : ℕ} (_ : 0 < n) (B : PrincipalBundle (isometryGroup K n) X P),
    (∃ E : Sections B (special K n) ≃ Volumes B,
      ∀ s p g, s.val (B.proj p) = Quotient.mk _ (B.action.act p g) ↔
        (E s).val p = det g) ∧
    ∃ T : Trivs B ≃ Volumes B, ∀ t p, (T t).val p = t.val p 1

/-- The determinant coordinate of the wedge of the columns. -/
def wedge (v : Fin n → Std K n) := (Pi.basisFun K (Fin n)).det v

def wedges : Prop := ∀ (K : Type) [RCLike K] (n : ℕ),
  (∀ (g : isometryGroup K n) (v : Fin n → Std K n),
    wedge (g.val ∘ v) = det g * wedge v) ∧
  (∀ g : isometryGroup K n, wedge (g.val ∘ Pi.basisFun K (Fin n)) = det g) ∧
  ∀ f : (Std K n) [⋀^Fin n]→ₗ[K] K, ∃! c : K, ∀ v, f v = c * wedge v

def fixFirst (K : Type) [RCLike K] {k n : ℕ} (h : k ≤ n) :
    Subgroup (isometryGroup K n) where
  carrier := {g | ∀ i : Fin k, g.val (Pi.single (i.castLE h) 1) = Pi.single (i.castLE h) 1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb i
    change a.val (b.val _) = _
    rw [hb,ha]
  inv_mem' := by
    intro a ha i
    exact a.val.symm_apply_eq.mpr (ha i).symm

abbrev Stiefel (K : Type) [RCLike K] (k n : ℕ) :=
  {v : Fin k → Std K n // ∀ i j, pairing (v i) (v j) = if i = j then 1 else 0}

def finiteFrames : Prop :=
  ∀ (K : Type) [RCLike K] {k n : ℕ} (h : k ≤ n),
    ∃ e : (isometryGroup K n ⧸ fixFirst K h) ≃ₜ Stiefel K k n,
      ∀ g i, (e (QuotientGroup.mk g)).val i = g.val (Pi.single (i.castLE h) 1)

structure Tuple (V : VBundle K X) (m : V.Metric) (k : ℕ) where
  x : X
  v : Fin k → V.E x
  ortho : ∀ i j, m.inner x (v i) (v j) = if i = j then 1 else 0

instance (V : VBundle K X) (m : V.Metric) (k : ℕ) : TopologicalSpace (Tuple V m k) :=
  TopologicalSpace.induced (fun t => (t.x, fun i => (⟨t.x,t.v i⟩ : V.Total))) inferInstance

def bundles : Prop :=
  ∀ {K X P : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace P]
    {n : ℕ} (B : PrincipalBundle (isometryGroup K n) X P)
    (V : VBundle K X) (m : V.Metric)
    (L : FrameEquivalence.Link (isometryGroup K n).subtype B V (some m)),
    (∀ {k : ℕ} (h : k ≤ n), ∃ e : Space B (fixFirst K h) ≃ₜ Tuple V m k,
      (∀ z, (e z).x = proj B _ z) ∧ ∀ p i,
        let t := e (Quotient.mk _ p)
        (⟨t.x,t.v i⟩ : V.Total) = L.ev p (Pi.single (i.castLE h) 1)) ∧
    ∀ h : 1 ≤ n, ∃ e : Space B (fixFirst K h) ≃ₜ Sphere V m,
      ∀ p, (e (Quotient.mk _ p)).val = L.ev p (Pi.single ((0 : Fin 1).castLE h) 1)

/-- The simultaneous chart over all frames, restricting along any local section. -/
def volumeCharts : Prop :=
  ∀ {K X P : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace P]
    {n : ℕ} (_ : 0 < n) (B : PrincipalBundle (isometryGroup K n) X P),
    ∃ e : {a : P × Space B (special K n) // B.proj a.1 = proj B _ a.2} ≃ₜ
        P × UnitScalars K,
      (∀ a, (e a).1 = a.val.1) ∧ ∀ p g,
        (e ⟨(p,Quotient.mk _ (B.action.act p g)),(B.proj_act p g).symm⟩).2.val = det g

/-- In each associated fiber, the chart of the actual top exterior power
takes the wedge of a changed frame to its determinant. -/
def exteriorCharts : Prop :=
  (∀ (K E : Type) [RCLike K] [AddCommGroup E] [Module K E]
    (n : ℕ) (a : Std K n ≃ₗ[K] E),
    ∃ c : (⋀[K]^n E) ≃ₗ[K] K,
      (∀ v, c (exteriorPower.ιMulti K n (a ∘ v)) = wedge v) ∧
      ∀ g : isometryGroup K n,
        c (exteriorPower.ιMulti K n (a ∘ g.val ∘ Pi.basisFun K (Fin n))) = det g) ∧
  (∀ z : ℝ, star z * z = 1 ↔ z = 1 ∨ z = -1) ∧
  ∀ (n : ℕ) (g : isometryGroup ℝ n), g ∈ special ℝ n ↔ 0 < det g

end JointTopology.Bundles.Reductions
