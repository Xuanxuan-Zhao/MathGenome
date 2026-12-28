import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrtho

noncomputable section
open Module
namespace JointTopology.Bundles.FlagTower
open Frames
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]
  {Y : Type v} [TopologicalSpace Y] {V : VBundle 𝕜 X} (m : V.Metric)
  (f : C(Y,X)) {k : ℕ}

def perp (x : X) (S : Submodule 𝕜 (V.E x)) : Submodule 𝕜 (V.E x) where
  carrier := {v | ∀ w ∈ S, m.inner x w v = 0}
  zero_mem' := by
    intro w _
    simpa using m.smul x w 0 0
  add_mem' := fun a b w hw => by rw [m.add, a w hw, b w hw, add_zero]
  smul_mem' := fun c _ a w hw => by rw [m.smul, a w hw, mul_zero]

def initial {A : Type} [AddCommGroup A] [Module 𝕜 A]
    (L : Fin k → Line 𝕜 A) (j : ℕ) : Submodule 𝕜 A :=
  ⨆ i : Fin k, ⨆ (_ : i.val < j), (L i).val

/-- The iterated projectivization in incidence coordinates over Y.
At each step the new line belongs to the complement of the preceding sum. -/
structure Stage (k : ℕ) where
  base : Y
  lines : Fin k → Line 𝕜 (V.E (f base))
  allowed : ∀ i, (lines i).val ≤ perp m (f base) (initial lines i.val)

instance stageTopology (k : ℕ) : TopologicalSpace (Stage m f k) :=
  TopologicalSpace.induced (fun a => (a.base,
    fun i => (⟨f a.base,a.lines i⟩ : Projective V))) inferInstance

structure Flags where
  base : Y
  flag : FullFlag 𝕜 (V.E (f base)) V.rank

instance flagsTopology : TopologicalSpace (Flags (V := V) f) :=
  TopologicalSpace.induced (fun a => (a.base,(⟨f a.base,a.flag⟩ : Flag V))) inferInstance

def Remaining (k : ℕ) : Prop :=
  ∃ c : Continuous (fun a : Stage m f k => f a.base),
    Projection.Subbundle (V.pullback ⟨_,c⟩)
      (fun a => perp m (f a.base) (initial a.lines k)) ∧
    ∀ a : Stage m f k, finrank 𝕜 (perp m (f a.base) (initial a.lines k)) + k = V.rank

def Statement : Prop :=
  ∀ {K : Type} [RCLike K] {B : Type u} [TopologicalSpace B]
    {Z : Type v} [TopologicalSpace Z] {W : VBundle K B} (g : W.Metric) (q : C(Z,B)),
    (∃ e : Stage g q 0 ≃ₜ Z, ∀ a, e a = a.base) ∧
    (∀ n, n ≤ W.rank → Remaining g q n) ∧
    ∃ (H : Flags (V := W) q ≃ₜ Stage g q W.rank)
      (L : ∀ a : Flags (V := W) q, Fin W.rank → Line K (W.E (q a.base)))
      (c : Continuous (fun a : Flags (V := W) q => q a.base)),
      (∀ a, ∃ h, H a = ⟨a.base,L a,h⟩) ∧
      (∀ a j, a.flag.spaces j = initial (L a) j.val) ∧
      (∀ a i, (L a i).val = a.flag.spaces i.succ ⊓
        perp g (q a.base) (a.flag.spaces i.castSucc)) ∧
      (∀ a, initial (L a) W.rank = ⊤) ∧
      ∀ i, Projection.Subbundle (W.pullback ⟨_,c⟩) (fun a => (L a i).val)
end JointTopology.Bundles.FlagTower
