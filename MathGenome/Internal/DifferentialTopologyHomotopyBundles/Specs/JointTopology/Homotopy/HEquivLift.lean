import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_21
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPathFib
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8

noncomputable section
universe u
open scoped unitInterval
namespace JointTopology.Homotopy.HEquivLift
open Equivariant Equivariant.Spec HCG HReplacements.Spec P202.Cellular P202Specs.Topology
variable {G X Y : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y]

structure RelativeOrbits {A : Set X} (R : RelativeCWAttachment X A) (G : Type u)
    [Group G] [MulAction G X] where
  stable : ∀ n (g : G) x, x ∈ R.stage n → g • x ∈ R.stage n
  Index : ℕ → Type u
  stab : ∀ n, Index n → Subgroup G
  label : ∀ n, (Σ i, Coset (stab n i)) ≃ (R.layer n).Index
  action : ∀ n i (q : Coset (stab n i)) (g : G) d,
    ((R.layer n).disk (label n ⟨i,g • q⟩) d).val =
      g • ((R.layer n).disk (label n ⟨i,q⟩) d).val

abbrev run {f : C(X,Y)} (z : mappingPath f) := forgetK (forgetK z).val.2

variable [ContinuousConstSMul G Y] (f : rawMap G X Y)

def act (g : G) (z : mappingPath f.val) : mappingPath f.val :=
  forgetK.symm ⟨(g • pathSource f.val z,
    forgetK.symm (⟨fun t => g • run z t, (run z).continuous.const_smul g⟩ : C(I,Y))),
    (congrArg (g • ·) (forgetK z).property).trans (f.property g _).symm⟩

theorem extPath {p : C(X,Y)} {z w : mappingPath p}
    (h : pathSource p z = pathSource p w) (k : ∀ t, run z t = run w t) : z = w :=
  forgetK.injective (Subtype.ext (Prod.ext h (forgetK.injective (ContinuousMap.ext k))))

def action : MulAction G (mappingPath f.val) where
  smul := act f
  one_smul z := extPath (one_smul G _) fun t => one_smul G _
  mul_smul g h z := extPath (mul_smul g h _) fun t => mul_smul g h _

def WeaklyContractible (F : Type u) [TopologicalSpace F] : Prop :=
  Nonempty F ∧ Subsingleton (PathComponents F) ∧ ∀ n x, Subsingleton (HigherPi (n+1) F x)

namespace Spec
def result : Prop :=
  ∀ {G X Y : Type u} [Group G] [Finite G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [CompactlyGeneratedSpace X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] [CompactlyGeneratedSpace Y]
    (f : rawMap G X Y), hasCellOrbits G X → hasCellOrbits G Y → weakOnFixed f →
    letI := action f
    ContinuousConstSMul G (mappingPath f.val) ∧
    (∀ g z, pathProj f.val (act f g z) = g • pathProj f.val z) ∧
    (∀ H : Subgroup G,
      (∃ e : fixed (mappingPath f.val) H ≃ₜ mappingPath (restrictFixed f H),
        ∀ z, (forgetK (pathSource _ (e z))).val = pathSource f.val (forgetK z).val ∧
          ∀ t, (forgetK (run (e z) t)).val = run (forgetK z).val t) ∧
      (∃ hg : CompactlyGeneratedSpace (mappingPath (restrictFixed f H)),
       ∃ hb : CompactlyGeneratedSpace (fixed Y H),
       ∃ hc : Continuous (pathProj (restrictFixed f H)),
         @C1_5.Spec.IsHurewiczFibration.{u,u,u} _ _ _ _ hg hb ⟨_,hc⟩) ∧
      ∀ b : fixed Y H, WeaklyContractible (hofib (restrictFixed f H) b)) ∧
    ∀ {W : Type u} [TopologicalSpace W] [MulAction G W] [ContinuousConstSMul G W]
      {A : Set W} (R : RelativeCWAttachment W A), RelativeOrbits R G →
      ∀ (b : rawMap G W Y) (a : C(A,mappingPath f.val)),
      (∀ g (x y : A), y.val = g • x.val → a y = act f g (a x)) →
      (∀ x, pathProj f.val (a x) = b.val x.val) →
      ∃ l : rawMap G W (mappingPath f.val), (∀ x : A, l.val x.val = a x) ∧
        ∀ x, pathProj f.val (l.val x) = b.val x
end Spec
end JointTopology.Homotopy.HEquivLift
