import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelParity
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelSphereEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelSquare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelClutch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelParity
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelSphereEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelSquare
noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerOb
open private joinCube joined from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Transport the given cube presentation to the disk. The collapsed set
is precisely the rim, including both the constant faces and the free face. -/
theorem diskPresentation {n : ℕ} {p : S (n+3)}
    (q : CubeMap (n+2) p) (hq : C2_6.Spec.presentation q)
    (D : Chart (n+1)) (hD : good D) :
    ∃ χ : C(Disk (n+2), S (n+3)), (∀ z, χ (D z) = q.val (snoc z)) ∧
      Topology.IsQuotientMap χ ∧ (∀ y, χ y = p ↔ y ∈ HMarkedDisk.Spec.rim (n+1)) ∧
      ∀ y z, χ y = χ z → y = z ∨ χ y = p := by
  let e := D.symm.trans (joinCube (n+1))
  let χ := q.val.comp (⟨e, e.continuous⟩ : C(Disk (n+2), UnitCube (n+2)))
  refine ⟨χ, ?_, hq.1.comp e.isQuotientMap, ?_, ?_⟩
  · intro z
    change q.val (joinCube _ (D.symm (D z))) = _
    rw [D.symm_apply_apply]
    rfl
  · intro y
    exact (hq.2.1 (e y)).trans ((joined (D.symm y)).trans
      (by simpa only [D.apply_symm_apply] using (hD (D.symm y)).symm))
  · intro y z h
    exact (hq.2.2 (e y) (e z) h).imp_left (fun he => e.injective he)

/-- Use one lift for all disk charts. Its top face represents the connecting
class, and its full boundary in the corner frame has degree minus the Euler
value in the moving disk frame. -/
theorem assemble (compute : sphereEulerType) (compare : clutchingComparisonType)
    (parity : stableParityStatement) (square : faceSquareType) : statement := by
  intro N j n hN x L hl p q hq f
  let a := cubeMap f q
  obtain ⟨u, hu, he⟩ := hl (n+1) a
  have hδ : delta drop x L n (cubeClass a) = cubeClass (topFace u) := by
    change HRel.Spec.boundary n ((L (n+1)).symm (cubeClass a)) = _
    rw [he]
    rfl
  have disk (D : Chart (n+1)) (hD : good D) :
      ∃ (χ : C(Disk (n+2), S (n+3))) (A : Family (n+2) N)
        (b : C(S (n+2), S (n+2))) (d : ℤ),
        (∀ z, χ (D z) = q.val (snoc z)) ∧ DiskFrame f.map χ A ∧
        Obstruction x A b ∧ Degree b d ∧ LiftDegree x D A u d ∧
        EulerValue f.map p χ A d ∧ Even d ∧ Spans (drop x) (A (D 0)) := by
    obtain ⟨χ, hχ, hquot, hrim, hsep⟩ := diskPresentation q hq D hD
    obtain ⟨A, b, d, hA, hb, hd, hE⟩ := compute N j n hN x p f χ hquot hrim hsep
    have hspan (z) : Spans (drop (u.val z)) (A (D z)) := by
      have h := hA.2 (D z)
      rw [hχ] at h
      rw [hu]
      exact h
    have hc := hspan 0
    rw [u.property.1 0 (Or.inr rfl)] at hc
    exact ⟨χ, A, b, d, hχ, hA, hb, hd, compare N j n x D hD u A b d hA.1 hspan hb hd,
      hE, parity N j n p f.map χ A d hE, hc⟩
  constructor
  · obtain ⟨D, hD⟩ := HMarkedDisk.charts (n+1)
    obtain ⟨_, A, _, d, _, _, _, _, hg, _, hd, hc⟩ := disk D hD
    obtain ⟨w, hw⟩ := square N j n x D hD u A d hc hg hd
    exact ⟨w, hδ.trans hw⟩
  · intro D hD
    obtain ⟨χ, A, b, d, hχ, hA, hb, hd, hg, hE, hev, _⟩ := disk D hD
    exact ⟨χ, A, u, b, d, hχ, hA, hu, hδ, hb, hd, hg, hE, hev⟩

theorem boundaryTheorem_conditional (parity : stableParityStatement)
    (compute : sphereEulerType) (square : faceSquareType) : statement :=
  assemble compute clutchingComparisonTheorem parity square

end JointTopology.Bundles.Stages.Connecting

theorem _root_.«JointTopology».«Bundles».«Stages».«Connecting».«boundaryTheorem» : _root_.«JointTopology».«Bundles».«Stages».«Connecting».«statement» :=
  @_root_.«JointTopology».«Bundles».«Stages».«Connecting».«boundaryTheorem_conditional» (@_root_.«JointTopology».«Bundles».«Stages».«Connecting».«stableParityTheorem») (@_root_.«JointTopology».«Bundles».«Stages».«Connecting».«sphereComputationTheorem») (@_root_.«JointTopology».«Bundles».«Stages».«Connecting».«faceSquareTheorem»)
