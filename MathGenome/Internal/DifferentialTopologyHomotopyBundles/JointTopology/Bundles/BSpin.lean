import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSpin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSOFundamental
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.BSpin
open Geo0702 Geo0702.CliffordSpec Geo0702.SpinCoverSpec
open Rotations P202Specs.Topology
open scoped Matrix Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
open private mat matEmb matInj orth make transportTwo from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSOFundamental

private def matrixHomeo (n : ℕ) : Rot n ≃ₜ MatrixGroup.SO n where
  toFun g := ⟨mat g, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr (orth g).1, (orth g).2⟩⟩
  invFun g := make g.val ((Matrix.mem_orthogonalGroup_iff' _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1)
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2
  left_inv _ := matInj rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := matEmb.continuous.subtype_mk _
  continuous_invFun := matEmb.continuous_iff.mpr continuous_subtype_val

open Path.Homotopic.Quotient in
private theorem universal {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (sheets : ∀ x, IsEvenlyCovered p x (Fin 2))
    (h : ∀ x, Nat.card (FundamentalGroup X x) = 2) : SimplyConnectedSpace E := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, ?_⟩
  intro x γ
  let F := p ⁻¹' {p x}
  let L := Path.Homotopic.Quotient (p x) (p x)
  -- Every sheet is reached by projecting a path from x. Since both sets
  -- have order two, the endpoint determines the projected loop class.
  let m : L → F := fun a => hp.monodromy a ⟨x,rfl⟩
  have sur : Function.Surjective m := by
    intro y
    have hy : p y.val = p x := y.property
    let b : Path.Homotopic.Quotient x y.val := ⟦PathConnectedSpace.somePath x y.val⟧
    refine ⟨(b.map ⟨p,hp.continuous⟩).cast rfl hy.symm, ?_⟩
    apply hp.monodromy_eq_of_map_eq (ex := ⟨x,rfl⟩) (ey := y) b
    exact ((Path.Homotopic.Quotient.cast_cast _ rfl hy.symm rfl hy).trans (cast_rfl_rfl _)).symm
  have hl : Nat.card L = 2 := by
    let e : L ≃ FundamentalGroup X (p x) :=
      ⟨FundamentalGroup.fromPath, FundamentalGroup.toPath, fun _ => rfl, fun _ => rfl⟩
    exact (Nat.card_congr e).trans (h (p x))
  have hf : Nat.card F = 2 :=
    (Nat.card_congr (sheets (p x)).fiberHomeomorph.symm.toEquiv).trans (Nat.card_fin 2)
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [hl]; decide)
  have inj := ((Nat.bijective_iff_surjective_and_card m).mpr ⟨sur,hl.trans hf.symm⟩).1
  rw [← Path.Homotopic.Quotient.eq]
  apply hp.injective_path_homotopic_map x x
  apply inj
  exact (hp.monodromy_map _).trans (hp.monodromy_map _).symm

private theorem loopCard {n : ℕ} (hn : 3 ≤ n) (x : MatrixGroup.SO n) :
    Nat.card (FundamentalGroup (MatrixGroup.SO n) x) = 2 := by
  obtain ⟨hc,ht⟩ := fundamental n hn
  have : PathConnectedSpace (MatrixGroup.SO n) := (matrixHomeo n).pathConnectedSpace
  have he : matrixHomeo n 1 = 1 := Subtype.ext rfl
  let e := (transportTwo (matrixHomeo n) he ht).some
  let f := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x 1
  refine (Nat.card_congr (f.toEquiv.trans (MulOpposite.opEquiv.trans e.toEquiv))).trans ?_
  change Nat.card (ZMod 2) = 2
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem spin : spinType := by
  refine ⟨Spin.frameIdentification, Spin.circleDoubleCover, Spin.smoothDoubleCover, ?_⟩
  intro n hn e he
  obtain ⟨_,_,hs,hc⟩ := Spin.smoothDoubleCover n hn e he
  let p := frameCover hn e
  have hp : IsCoveringMap p := fun x => (hs x).to_isEvenlyCovered_preimage
  have hk (s : SpinGroup n) : p s = 1 ↔ spinVal s = 1 ∨ spinVal s = -1 := by
    change e (SpinActionSpec.q n hn s) = 1 ↔ _
    rw [← e.map_one, e.injective.eq_iff, Spin.q_kernel n hn s]
  refine ⟨hp, e.surjective.comp (Spin.q_surjective n hn), ?_, hk, ?_, ?_⟩
  · exact (Nat.card_congr (hs 1).fiberHomeomorph.symm.toEquiv).trans (Nat.card_fin 2)
  · intro s h t
    apply Subtype.ext
    apply Units.ext
    change spinVal s * spinVal t = spinVal t * spinVal s
    rcases (hk s).mp h with h|h <;> simp [h]
  · intro hn'
    exact universal hp hs (loopCard hn')

end JointTopology.Bundles.BSpin
