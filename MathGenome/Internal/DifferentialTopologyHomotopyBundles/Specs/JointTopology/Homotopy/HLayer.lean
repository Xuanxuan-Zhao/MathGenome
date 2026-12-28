import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.EZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_2
import Mathlib.Algebra.Homology.HomologicalComplexLimits

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.AlexanderWhitney P202Specs.ShuffleModel P202.Cellular
open scoped TensorProduct
universe u
namespace JointTopology.Homotopy.HLayer
open HCG HReplacements.Spec C4_2.Spec
set_option maxHeartbeats 800000

abbrev Cplx := ChainComplex (ModuleCat.{u} ℤ) ℤ
abbrev absC (X : TopCat.{u}) := ordinaryComplex ℤ ℤ X
abbrev relC (P : Pair.{u}) := ordinary ℤ ℤ P

def shifted (p : ℕ) (X : TopCat.{u}) : Cplx.{u} where
  X i := (absC X).X (i-p)
  d i j := (-1 : ℤ)^p • (absC X).d (i-p) (j-p)
  shape i j h := by
    rw [(absC X).shape _ _ (by simp at h ⊢; omega), smul_zero]
  d_comp_d' i j k _ _ := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, d_comp_d, smul_zero, smul_zero]

def insertChain {X : TopCat.{u}} {q : ℕ} (z : Chains ℤ X q) : (absC X).X (q : ℤ) :=
  (ordinaryNonnegativeIso ℤ ℤ X q).inv z

def projectChain (P : Pair.{u}) {q : ℕ} (z : Chains ℤ P.space q) :
    (relC P).X (q : ℤ) :=
  (projection (ordinaryFunctor ℤ ℤ) P).f _ (insertChain z)

def Fundamental (p : ℕ) (η : Chains ℤ (disk p) p) : Prop :=
  let K := relC (diskPair p)
  ∃ x : K.cycles (p : ℤ), K.iCycles _ x = projectChain (diskPair p) η ∧
    ∃ e : K.homology (p : ℤ) ≃ₗ[ℤ] ℤ, e (K.homologyπ _ x) = 1

abbrev bigDisk (p : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (Disk p))

def raiseChain (p : ℕ) (η : Chains ℤ (disk p) p) : Chains ℤ (bigDisk.{u} p) p :=
  η.mapDomain fun σ => (simplexEquiv (bigDisk p) p).symm
    ⟨fun x => ULift.up (simplexEquiv (disk p) p σ x),
      continuous_uliftUp.comp (simplexEquiv (disk p) p σ).continuous⟩

def diskProduct (p : ℕ) (X : TopCat.{u}) : Pair.{u} :=
  ⟨productSpace (bigDisk p) X, {z | ‖z.1.down.val‖ = 1}⟩

def CrossFormula (p : ℕ) (X : TopCat.{u}) (η : Chains ℤ (disk p) p)
    (f : shifted p X ⟶ relC (diskProduct p X)) : Prop :=
  ∀ (q : ℕ) (z : Chains ℤ X q),
    f.f ((p+q : ℕ) : ℤ) (((absC X).XIsoOfEq
      (show (q : ℤ) = ((p+q : ℕ) : ℤ) - p by omega)).hom (insertChain z)) =
      projectChain (diskProduct p X) (shuffleComponent ℤ (bigDisk p) X p q
        (raiseChain p η ⊗ₜ[ℤ] z))

def origin (p : ℕ) : Disk p := ⟨0, by simp⟩
def radialPoint {p : ℕ} (z : Disk p) (t : unitInterval) : Disk p :=
  ⟨(t : ℝ) • z.val, by
    have hz : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans hz⟩

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (p : ℕ)

def layer : Pair.{u} :=
  ⟨TopCat.of {x : mappingPath s // pathProj s x ∈ skeletonLT B (p+1)},
    {x | pathProj s x.val ∈ skeletonLT B p}⟩

abbrev fiber (a : Cell B p) := TopCat.of (hofib s (characteristic B p a (origin p)))

def spoke (a : Cell B p) (z : Disk p) :
    Path (characteristic B p a (origin p)) (characteristic B p a z) where
  toFun t := characteristic B p a (radialPoint z t)
  continuous_toFun := (characteristic B p a).continuous.comp
    ((continuous_subtype_val.smul continuous_const).subtype_mk _)
  source' := congrArg (characteristic B p a) (Subtype.ext (by simp [radialPoint, origin]))
  target' := congrArg (characteristic B p a) (Subtype.ext (by simp [radialPoint]))

def TransportFormula (a : Cell B p) (g : diskProduct p (fiber s p a) ⟶ layer s p) : Prop :=
  ∀ z x, (g.map (z,x)).val = (forgetK (move s (spoke p a z.down) x)).val

namespace Spec

def generators : Prop := ∀ p, ∃ η, Fundamental p η

def products : Prop := ∀ (p : ℕ) (X : TopCat.{u}) (η : Chains ℤ (disk p) p),
  Fundamental p η → ∃ e : HomotopyEquiv (shifted p X) (relC (diskProduct p X)),
    CrossFormula p X η e.hom

/-- The comparison is local to one skeleton, so no dimension bound or lifting
hypothesis on the original map is needed after endpoint replacement. -/
def comparison : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
    (s : C(E,B)) (p : ℕ) (η : Cell B p → Chains ℤ (disk p) p),
    (∀ a, Fundamental p (η a)) →
    ∃ (g : ∀ a, diskProduct p (fiber s p a) ⟶ layer s p)
      (f : ∀ a, shifted p (fiber s p a) ⟶ relC (diskProduct p (fiber s p a))),
      (∀ a, TransportFormula s p a (g a) ∧ CrossFormula p (fiber s p a) (η a) (f a)) ∧
      homotopyEquivalences _ _ (Sigma.desc (fun a =>
        f a ≫ relativeMap (ordinaryFunctor ℤ ℤ) (g a)))

end Spec
end JointTopology.Homotopy.HLayer
