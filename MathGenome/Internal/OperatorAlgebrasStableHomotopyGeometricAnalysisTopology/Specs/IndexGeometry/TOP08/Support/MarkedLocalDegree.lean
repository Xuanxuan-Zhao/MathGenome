import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_5

noncomputable section
namespace IndexGeometry.TOP08.MarkedLocalDegreeSpec
open GEO12 TOP05.BordismSpec NormalSpec NormalMapSpec PDSpec
open scoped Manifold

def orient : Prop :=
  ∀ {n : ℕ} (S : Marking.Base n),
    ∃ (o : GEO12.Orientation S.m) (d : ℕ) (u : S.m → V d)
      (z : H (X := space S.m) (bd S.m) n),
      Embedded S.m u ∧ HEq z S.z ∧ Fundamental S.m o u S.dim z

def naturality : Prop :=
  ∀ {n : ℕ} {X : TopCat.{0}} {A B : Oriented X}
    (R : Representative n A) (Q : Representative n B),
    GEO12.Closed R.M → ConnectedSpace R.M → GEO12.Closed Q.M → ConnectedSpace Q.M →
    ∀ D : Q.M ≃ₜ R.M, Smooth Q.M R.M D → Smooth R.M Q.M D.symm →
    pairDegreeOne (X := space Q.M) (Y := space R.M) (A := bd Q.M) (B := bd R.M)
      (TopCat.ofHom (⟨D,D.continuous⟩ : C(Q.M,R.M))) Q.z R.z →
    (∃ c : cycles (X := space R.M) (bd R.M) n,
      cls c = R.z ∧ DualCells.fundamental (bd R.M) c.val) →
    (∃ c : cycles (X := space Q.M) (bd Q.M) n,
      cls c = Q.z ∧ DualCells.fundamental (bd Q.M) c.val) →
    ∀ (y : Q.M) (b : Frame Q.M y), ∃ a : Frame R.M (D y),
      (∀ i, a (Fin.cast (Q.dim.trans R.dim.symm) i) =
        mfderiv Q.M.model R.M.model D y (b i)) ∧ R.o.sign (D y) a = Q.o.sign y b
end IndexGeometry.TOP08.MarkedLocalDegreeSpec
