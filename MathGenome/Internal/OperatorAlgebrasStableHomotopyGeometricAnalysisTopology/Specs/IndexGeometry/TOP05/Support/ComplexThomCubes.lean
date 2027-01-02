import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexThomTransition

open JointGeometry.Spectra.Specs
open scoped Topology.Homotopy
namespace IndexGeometry.TOP05.ComplexThomCubesSpec
open ThomLevels ComplexThomTransitionSpec

/-- The least predicate containing P and closed under taking a cube
whose suspended structure-map image already satisfies the predicate. -/
def Eventual (E : Spectrum.{0}) (P : ∀ n d, CubicalLoop d (E.stage n) → Prop)
    {n d : ℕ} (a : CubicalLoop d (E.stage n)) : Prop :=
  ∀ Q : ∀ m j, CubicalLoop j (E.stage m) → Prop,
    (∀ m j b, P m j b → Q m j b) →
    (∀ m j b, Q (m+1) (j+1) (mapLoop (E.structureMap m) (suspendLoop b)) → Q m j b) →
    Q n d a

/-- The ring action has the frame formula required by ThomRing.Action. -/
def FrameAction (D : Data) : Prop :=
  ∀ n (e : Equiv.Perm (Fin n)) {N M : ℕ} {a : Frame ℂ n N} {b : Frame ℂ n M},
    (∀ v d (i : Fin n), b.eval v ((e i).val+n*d) = a.eval (v ∘ e) (i.val+n*d)) →
    ∀ v, D.R.act e (D.A.rep a v) = D.A.rep b (v ∘ e.symm)

def result : Prop :=
  ∀ D : Data, FrameAction D →
  ∀ f : ∀ n, BasedMap (D.E.obj.stage n) (D.F.obj.stage n),
    (∀ r, f (2*r) = D.k r) →
    (∀ r d (a : CubicalLoop d (D.F.obj.stage (2*r))), 2 ≤ d →
      Eventual D.F.obj (fun m j c => ∃ b : CubicalLoop j (D.E.obj.stage m),
        GenLoop.Homotopic (mapLoop (f m) b) c) a) ∧
    (∀ r d (a : CubicalLoop d (D.E.obj.stage (2*r))), 2 ≤ d →
      GenLoop.Homotopic (mapLoop (f (2*r)) a) GenLoop.const →
      Eventual D.E.obj (fun _ _ b => GenLoop.Homotopic b GenLoop.const) a)

end IndexGeometry.TOP05.ComplexThomCubesSpec
