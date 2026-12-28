import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SPanelMotion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLevelIsotopy

noncomputable section
namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u

def wallThinType : Prop := ∀ {k q : ℕ} (z : Wall k q), range (@wall k q) ∉ 𝓝 (wall z)

def wallInRightType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
    {F : Face W L} {G : Face Y M} {a : Framing L k q} (S : Step F G a) (z : Wall k q),
    F.map (a.a z) ∈ range S.glue.rounding.left ↔ wall z ∈ range S.glue.rounding.right

def panelTraceType : Prop :=
  ∀ {d k q : ℕ}, 1 ≤ k → k < d → k + q = d+1 →
  ∀ {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
    {F : Face W L} {G : Face Y M} {a : Framing L k q} (S : Step F G a),
  let R := S.glue.rounding
  ∀ {r δ : ℝ}, 0 < δ → δ < R.support → R.support < r → r < R.radius →
  ∀ (m : PanelMotion k q R.radius r δ), PanelPath m →
  ∃ φ : LevelPath M,
    let Rel := fun u v => ∃ y : M.X, G.map y = u ∧ G.map (φ.act 1 y) = v
    (∀ x : SurgeryData.complement a, ∀ p, R.left p = F.map x.val →
      Rel (S.glue.old (R.left (m.l.symm p))) (S.glue.old (R.left p))) ∧
    (∀ x : SurgeryData.complement a, F.map x.val ∉ range R.left →
      Rel (S.glue.old (F.map x.val)) (S.glue.old (F.map x.val))) ∧
    (∀ x : Wall q k, ∀ p, R.right p = free x →
      Rel (S.glue.block (R.right (m.h.symm p))) (S.glue.block (R.right p))) ∧
    (∀ x : Wall q k, free x ∉ range R.right →
      Rel (S.glue.block (free x)) (S.glue.block (free x)))

end JointTopology.ReorderData.Lower
