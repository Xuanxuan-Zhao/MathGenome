import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DLinearSign
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
open CategoryTheory Filter Topology
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains P202Specs.PrismHomotopy
open JointTopology.DiskSpec JointTopology.LinearSignSpec
namespace JointTopology.ChartSignSpec
universe u
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

structure Patch (V : Type) [NormedAddCommGroup V] where
  carrier : Set V
  isOpen : IsOpen carrier
  origin : (0 : V) ∈ carrier

def Patch.cut (U : Patch V) : P202Specs.Excision.Data.{0} where
  pair := localPair V 0
  removed := U.carrierᶜ
  subset := fun _ h e => h (e.symm ▸ U.origin)
  closure_subset := by
    change closure (U.carrierᶜ) ⊆ interior {x : V | x ≠ 0}
    have ho : IsOpen {x : V | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
    rw [U.isOpen.isClosed_compl.closure_eq, ho.interior_eq]
    exact fun _ h e => h (e.symm ▸ U.origin)

def ballPatch (V : Type) [NormedAddCommGroup V] (r : ℝ) (hr : 0 < r) : Patch V :=
  ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr⟩

def Germ (f : V → W) (A : V ≃L[ℝ] W) : Prop :=
  f 0 = 0 ∧ ContDiffAt ℝ 1 f 0 ∧ HasFDerivAt f A.toContinuousLinearMap 0

def scaling_type : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (A : V ≃L[ℝ] W),
    Germ f A → ∀ U ∈ 𝓝 (0 : V), ∃ (r : ℝ) (hr : 0 < r) (ε : ℝ), 0 < ε ∧
    ‖A.symm.toContinuousLinearMap‖ * ε < 1 ∧ Metric.ball (0 : V) r ⊆ U ∧
    (∀ z ∈ Metric.ball (0 : V) r, ‖fderiv ℝ f z - A.toContinuousLinearMap‖ < ε) ∧
    let D := (ballPatch V r hr).cut
    ∃ (g : D.excised ⟶ localPair W 0) (H : PairHomotopy (D.inclusion ≫ induced A) g),
      (∀ z, g.map z = f z.val) ∧
      (∀ (t : unitInterval) (z : D.excised.space), t.val ≠ 0 →
        H.homotopy (t,z) = t.val⁻¹ • f (t.val • (id (α := V) z.val))) ∧
      ∀ (t : unitInterval) (z : D.excised.space), z.val ≠ (0 : V) →
        ‖(id (α := W) (H.homotopy (t,z))) - A z.val‖ < ε * ‖(id (α := V) z.val)‖

def linearization_type : Prop :=
  ∀ (R : Type u) [CommRing R] (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (A : V ≃L[ℝ] W),
    Germ f A → ∀ (U : Patch V) (g : U.cut.excised ⟶ localPair W 0),
    (∀ z, g.map z = f z.val) → ∀ k : ℤ,
    let F := relativeHomologyFunctor R R k
    IsIso (F.map U.cut.inclusion) ∧ F.map g = F.map U.cut.inclusion ≫ F.map (induced A)

/-- Inverse charts p and q on open model neighborhoods, with transition f.
The classes x and y lift the signed coordinate generators by excision. -/
def transition_type : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (A : V ≃L[ℝ] W),
    Germ f A → ∀ (U : Patch V) (T : Patch W) (M : Type) [TopologicalSpace M] (m : M)
    (p : U.cut.excised ⟶ localPair M m) (q : T.cut.excised ⟶ localPair M m),
    (∀ᶠ z in 𝓝 (0 : V), ∀ a : U.cut.excised.space, a.val = z →
      ∀ b : T.cut.excised.space, b.val = f z → p.map a = q.map b) →
    ∀ (b : E n ≃L[ℝ] V) (c : E n ≃L[ℝ] W) (s t : ℤˣ)
      (x : relativeHomology R R U.cut.excised n) (y : relativeHomology R R T.cut.excised n),
    let F := relativeHomologyFunctor R R n
    Oriented R b s (F.map U.cut.inclusion x) →
    Oriented R c t (F.map T.cut.inclusion y) →
    F.map p x = (s.val * t.val * sign ((b.trans A).trans c.symm)) • F.map q y ∧
    (CharP R 2 → F.map p x = F.map q y)
end JointTopology.ChartSignSpec
