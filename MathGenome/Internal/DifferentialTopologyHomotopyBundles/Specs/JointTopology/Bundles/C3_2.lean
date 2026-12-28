import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReductions

noncomputable section
namespace JointTopology.Bundles.UniversalRings
open TorusLines Frames Specs.Geo0702.Core.Principal P202Specs.CupProduct
open JointTopology.Characteristic Reduction Reductions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- In rank zero use the same Grassmann point for both trivial groups.
In rank n+1 take the quotient of the universal frame space by SO(n+1).
The generator indexed by i : Fin n restricts from w_(i+2). -/
def orientedType : Prop :=
  ∀ μ : NaturalCohomologyRing.{0,0} (ZMod 2),
    (letI := (μ.ring (TopCat.of (B ℝ 0))).gradedRing
     letI := (μ.ring (TopCat.of (B ℝ 0))).algebra
     Nonempty (MvPolynomial (Fin 0) (ZMod 2) ≃ₐ[ZMod 2] HStar (ZMod 2) (TopCat.of (B ℝ 0)))) ∧
    ∀ n : ℕ, ∃ (U : PrincipalBundle (isometryGroup ℝ (n+1)) (B ℝ (n+1)) (E ℝ (n+1)))
      (V : VBundle ℝ (B ℝ (n+1))) (m : V.Metric)
      (p : C(Space U (special ℝ (n+1)), B ℝ (n+1))),
      Standard U ∧ Nonempty (FrameEquivalence.Link (isometryGroup ℝ (n+1)).subtype U V (some m)) ∧
      ⇑p = proj U (special ℝ (n+1)) ∧
      let Y := TopCat.of (Space U (special ℝ (n+1)))
      letI := (μ.ring Y).gradedRing
      letI := (μ.ring Y).algebra
      let f := μ.pullback (TopCat.ofHom p)
      f (DirectSum.of _ (1*1) (sw μ V 1)) = 0 ∧
      ∃ e : MvPolynomial (Fin n) (ZMod 2) ≃ₐ[ZMod 2] HStar (ZMod 2) Y,
        ∀ i : Fin n, e (MvPolynomial.X i) =
          f (DirectSum.of _ (1*(i.val+2)) (sw μ V (i.val+2)))

end JointTopology.Bundles.UniversalRings
