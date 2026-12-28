import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_11

noncomputable section
namespace JointTopology.Bundles.C4_12
open Geo0702 Geo0702.SpinCoverSpec Geo0702.SpinCSpec Geo0702.Bockstein.Spec
open Specs.Geo0702.Core.Principal P202.Cellular P202Specs.CupProduct Characteristic Marked C4_11
open Frames FrameEquivalence
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

abbrev H (X : Type) [TopologicalSpace X] := LineClass.H ℤ 2 X

def twoTorsion (X : Type) [TopologicalSpace X] : AddSubgroup (H X) where
  carrier := {a | a + a = 0}
  zero_mem' := zero_add _
  add_mem' := by
    intro a b ha hb
    change a + a = 0 at ha
    change b + b = 0 at hb
    change a + b + (a + b) = 0
    rw [add_add_add_comm, ha, hb, zero_add]
  neg_mem' := by
    intro a ha
    change a + a = 0 at ha
    change -a + -a = 0
    rw [← neg_add, ha, neg_zero]

variable {n : ℕ} {hn : 2 ≤ n} {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n}
  {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  {B : PrincipalBundle (MatrixGroup.SO n) X P}

/-- The unit frame bundle of L, with its action written in kernel coordinates. -/
def FramesOf (k : (frameMap hn e).ker ≃* Circle)
    (M : PrincipalObject (frameMap hn e).ker X) (L : VBundle ℂ X) : Prop :=
  ∃ (u : isometryGroup ℂ 1 ≃* Circle), (∀ g, (u g : ℂ) = g.val 1 0) ∧
    ∃ (A : PrincipalBundle (isometryGroup ℂ 1) X M.total) (m : L.Metric),
      A.proj = M.bundle.proj ∧
      (∀ p g, A.action.act p g = M.bundle.action.act p (k.symm (u g))) ∧
      Nonempty (Link (isometryGroup ℂ 1).subtype A L (some m))

/-- Extension described by its equivariant map on product frames. -/
def ExtensionTwist (k : (frameMap hn e).ker ≃* Circle)
    (Q R : Lift (frameMap hn e) B) (M : PrincipalObject (frameMap hn e).ker X) : Prop :=
  ∃ i : TwistIso Q M.bundle R, ∀ (p : TwistPairs Q M.bundle) (a : SpinC n) (z : Circle),
    i.identify (twistMk Q M.bundle
      ⟨(Q.source.bundle.action.act p.val.1 a,M.bundle.action.act p.val.2 (k.symm z)),
        (Q.source.bundle.proj_act _ _).trans (p.property.trans (M.bundle.proj_act _ _).symm)⟩) =
      R.source.bundle.action.act (i.identify (twistMk Q M.bundle p)) (a * circle n z)

def fiber (μ : NaturalCohomologyRing.{0,0} ℤ)
    (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n)
    (B : PrincipalBundle (MatrixGroup.SO n) X P) (d : H X) :=
  {x : LiftClasses (frameMap hn e) B // ∃ Q W, cls Q = x ∧ DetLine Q W ∧ chern μ W 1 = d}

def determinantTwistType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} (ZMod 2))
    (n : ℕ) (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n), IsFrameEquiv e →
    ∀ {X P : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace P]
      (B : PrincipalBundle (MatrixGroup.SO n) X P) (V : VBundle ℝ X) (m : V.Metric),
      C4_10.PositiveFrames B V m →
      (∀ d : H X, rho₂ (TopCat.of X) d = sw ν V 2 →
        ∃ Q : Lift (frameMap hn e) B, ∃ W, DetLine Q W ∧ chern μ W 1 = d) ∧
      (Nonempty (Lift (frameMap hn e) B) →
        ∃ k : (frameMap hn e).ker ≃* Circle, Continuous k ∧ Continuous k.symm ∧
          (∀ z, (k.symm z).val = circle n z ∧ determinant n (circle n z) = z ^ 2) ∧
          (∀ L : VBundle ℂ X, L.rank = 1 → ∃ M, FramesOf k M L) ∧
          ∃ _ : AddAction (H X) (LiftClasses (frameMap hn e) B),
            IsAddTorsor (H X) (LiftClasses (frameMap hn e) B) ∧
            (∀ (Q R : Lift (frameMap hn e) B) M L, FramesOf k M L →
              ((show H X from chern μ L 1) +ᵥ cls Q = cls R ↔ ExtensionTwist k Q R M) ∧
              (ExtensionTwist k Q R M → ∀ D F, DetLine Q D → DetLine R F →
                Nonempty (F.Iso (D.tensor (L.tensor L))) ∧
                chern μ F 1 = chern μ D 1 + (2 : ℤ) • chern μ L 1)) ∧
            ∀ d : H X, rho₂ (TopCat.of X) d = sw ν V 2 →
              ∃ _ : AddAction (twoTorsion X) (fiber μ hn e B d),
                IsAddTorsor (twoTorsion X) (fiber μ hn e B d) ∧
                ∀ a : twoTorsion X, ∀ x : fiber μ hn e B d, (a +ᵥ x).val = a.val +ᵥ x.val)

end JointTopology.Bundles.C4_12
