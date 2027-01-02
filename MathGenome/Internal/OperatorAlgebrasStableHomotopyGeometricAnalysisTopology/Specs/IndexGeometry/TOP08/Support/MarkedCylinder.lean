import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.VectorPaths
import Mathlib.Topology.Homotopy.Equiv

noncomputable section
namespace IndexGeometry.TOP08.MarkedCylinder
open GEO12 NormalMapSpec JointTopology VectorSpec ContinuousMap unitInterval

def Descent : Prop :=
  ∀ {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    (e : M ≃ₕ X) {g : C(M,X)} (m : Path e.toFun g)
    (W : VBundle ℝ (I × M)) (a b : C(X,G W)) (j : Maps W Unit)
    (valid : ValidOn W {z | z.2.1 = 0 ∨ z.2.1 = 1} j)
    (hj : ∀ x, LinearMap.range (j () (0,x)) = (a (e x)).space)
    (hk : ∀ x, LinearMap.range (j () (1,x)) = (b (g x)).space),
    ∃ (p : C(I × X,G W)) (c : Family W Unit),
      (∀ x, p (0,x) = a x) ∧ (∀ x, p (1,x) = b x) ∧
      (∀ x, c.j () (0,x) = j () (0,x)) ∧ (∀ x, c.j () (1,x) = j () (1,x)) ∧
      ∀ t x, LinearMap.range (c.j () (t,x)) = (p (t,m t x)).space

def compareType : Prop :=
  Descent → ∀ {n : ℕ} {X : TopCat.{0}} [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {z : PDSpec.Absolute X n} (R S : ClosedMap X n z)
    [ConnectedSpace R.rep.M] [ConnectedSpace S.rep.M],
    bd R.rep.M = ∅ → bd S.rep.M = ∅ →
    (∃ e : S.rep.M ≃ₕ X, e.toFun = S.rep.f) →
    ∀ D : S.rep.M ≃ₜ R.rep.M, Smooth S.rep.M R.rep.M D → Smooth R.rep.M S.rep.M D.symm →
    Homotopic (R.rep.f.comp (⟨D,D.continuous⟩ : C(S.rep.M,R.rep.M))) S.rep.f →
    (∀ y (b : Frame S.rep.M y), ∃ a : Frame R.rep.M (D y),
      (∀ i, a (Fin.cast (S.rep.dim.trans R.rep.dim.symm) i) =
        mfderiv S.rep.M.model R.rep.M.model D y (b i)) ∧
      R.rep.o.sign (D y) a = S.rep.o.sign y b) →
    Nonempty (Gluing (@PairBordism n X ∅ z) R S)

end IndexGeometry.TOP08.MarkedCylinder
