import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DeckChains

noncomputable section
namespace IndexGeometry.TOP08.CylinderSpec
open JointTopology.Homotopy HCover.Spec P202.Cellular P202Specs.Topology
open SubgroupCover CoveringSpec DeckSpec P202.Topology.MappingCylinder
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open scoped unitInterval
universe u

abbrev disk {X W : Type u} [TopologicalSpace X] [CWStructure X] [TopologicalSpace W]
    {p : C(X,W)} {b : W} {A : Subcomplex X} {ω : ∀ n, DiskOrientation.{u} n}
    {l : Choices p b A} [CWStructure (DeckSpec.Space p b)] (P : Frame p b A ω l)
    (n : ℕ) (c : RelCell A n) :=
  characteristic (DeckSpec.Space p b) n (P.idx n ⟨c,l n c⟩).val

set_option maxHeartbeats 3000000 in
def successive : Prop :=
  ∀ {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [CWStructure X] [CWStructure Y] [CWStructure Z]
    (f : C(X,Y)) (_ : IsCellular f) (g : C(Y,Z)) (hg : IsCellular g)
    (p : C(Z,W)) (b : W) (C₀ : Subcomplex X) (D₀ : Subcomplex Y) (E₀ : Subcomplex Z),
    C₀.carrier = ∅ → D₀.carrier = ∅ → E₀.carrier = ∅ →
    letI := Cells.cwStructure g hg
    let m := (bottom g).comp f
    ∃ hm : IsCellular m,
    letI := Cells.cwStructure m hm
    let A := bottomSubcomplex m hm
    let q := (p.comp (retract g)).comp (retract m)
    let d := p.comp g
    let a := d.comp f
    ∀ (l : Choices a b C₀) (k : Choices d b D₀) (j : Choices p b E₀),
    ∃ (y : ∀ n, RelCell D₀ n → RelCell A n) (x : ∀ n, RelCell C₀ n → RelCell A (n+1))
      (z : ∀ n, RelCell E₀ n → RelCell A n) (v : ∀ n, RelCell D₀ n → RelCell A (n+1))
      (s : Choices q b A),
      Function.Bijective (Sum.elim (y 0) (z 0)) ∧
      (∀ n, Function.Bijective (Sum.elim (Sum.elim (y (n+1)) (x n))
        (Sum.elim (z (n+1)) (v n)))) ∧
      (∀ n c, (y n c).val = CellLabel.top (CellLabel.bottom c.val)) ∧
      (∀ n c, (x n c).val = CellLabel.prism c.val) ∧
      (∀ n c, (z n c).val = CellLabel.top (CellLabel.top c.val)) ∧
      (∀ n c, (v n c).val = CellLabel.top (CellLabel.prism c.val)) ∧
      (∀ n c w, ((s n (y n c)).val w).val.2 = ((k n c).val w).val.2) ∧
      (∀ n c w, ((s n (z n c)).val w).val.2 = ((j n c).val w).val.2) ∧
      (∀ n c w, ((s (n+1) (x n c)).val w).val.2 =
        ((l n c).val (P202.Topology.DiskCylinder.parametrization n w).1).val.2) ∧
      (∀ n c w, ((s (n+1) (v n c)).val w).val.2 =
        ((k n c).val (P202.Topology.DiskCylinder.parametrization n w).1).val.2) ∧
      ∀ [CWStructure (DeckSpec.Space a b)] [CWStructure (DeckSpec.Space d b)]
        [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
        (ω : ∀ n, DiskOrientation.{u} n)
        (P : Frame a b C₀ ω l) (R : Frame d b D₀ ω k)
        (S : Frame p b E₀ ω j) (Q : Frame q b A ω s),
      ∃ (F : CellularMap (DeckSpec.Space a b) (DeckSpec.Space d b))
        (G : CellularMap (DeckSpec.Space d b) (DeckSpec.Space p b))
        (J : CellularMap (DeckSpec.Space d b) (DeckSpec.Space q b))
        (K : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
        (T : Track P.B Q.B) (U : Track R.B Q.B),
        Set.MapsTo F.map P.B.carrier R.B.carrier ∧
        Set.MapsTo G.map R.B.carrier S.B.carrier ∧
        Set.MapsTo J.map R.B.carrier Q.B.carrier ∧
        Set.MapsTo K.map S.B.carrier Q.B.carrier ∧
        (∀ w, (F.map w).val = (f w.val.1,w.val.2)) ∧
        (∀ w, (G.map w).val = (g w.val.1,w.val.2)) ∧
        (∀ w, (J.map w).val = (top m (bottom g w.val.1),w.val.2)) ∧
        (∀ w, (K.map w).val = (top m (top g w.val.1),w.val.2)) ∧
        (∀ t w, (T.path (t,w)).val = (cylinder m (w.val.1,t),w.val.2)) ∧
        (∀ t w, (U.path (t,w)).val = (top m (cylinder g (w.val.1,t)),w.val.2)) ∧
        (∀ h t w, T.path (t,(P.action.act h).map w) = (Q.action.act h).map (T.path (t,w))) ∧
        (∀ h t w, U.path (t,(R.action.act h).map w) = (Q.action.act h).map (U.path (t,w))) ∧
        (∀ w, ((T.ends false).map w).val = (bottom m w.val.1,w.val.2)) ∧
        (∀ w, (T.ends false).map w ∈ Q.B.carrier) ∧
        (∀ w, (T.ends true).map w = J.map (F.map w)) ∧
        (∀ w, (U.ends false).map w = J.map w) ∧
        (∀ w, (U.ends true).map w = K.map (G.map w)) ∧
        (∀ n c w, J.map (disk R n c w) = disk Q n (y n c) w) ∧
        (∀ n c w, K.map (disk S n c w) = disk Q n (z n c) w) ∧
        (∀ n c w, let e := P202.Topology.DiskCylinder.parametrization n w
                  T.path (e.2,disk P n c e.1) = disk Q (n+1) (x n c) w) ∧
        ∀ n c w, let e := P202.Topology.DiskCylinder.parametrization n w
                 U.path (e.2,disk R n c e.1) = disk Q (n+1) (v n c) w

end IndexGeometry.TOP08.CylinderSpec
