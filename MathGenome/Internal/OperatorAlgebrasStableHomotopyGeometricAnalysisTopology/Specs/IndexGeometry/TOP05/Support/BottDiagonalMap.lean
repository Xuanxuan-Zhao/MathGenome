import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CentralLocalization

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped Simplicial unitInterval OnePoint
open KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
namespace IndexGeometry.TOP05.BottDiagonalMapSpec
open ConvolutionSpec OrthogonalSpec ConfigurationSpec PermutationSpec SymmetricSpec DiagonalSpec
open CentralSpec ConnectiveSpec

abbrev A (a : Action) (v : IsSpectrum (diagram a)) : Sp.{0} := ⟨diagram a,v⟩

structure Model where
  a : Action
  v : IsSpectrum (diagram a)
  B : Test
  assembly : AssemblySpec.Models a
  comparison : Comparison B
  pos : ∀ i, 0 < i → P202Specs.Topology.IsWeakHomotopyEquivalence
    (adjoint ((spectrum a v).obj.structureMap i)).hom
  positiveSim : positive (model a v)
  m : OrthRing (A a v)
  labels : ∀ i j x y, atLabel (m.pair i j x y) = productAt x y
  r : SymRing (model a v)
  negative : ∀ j : ℤ, j < 0 → Subsingleton (PiK a v j)
  c : ∀ n : ℕ, PiK a v n →+ ℤ
  coeff : ∀ n, Function.Injective (c n) ∧ ∀ z, z ∈ Set.range (c n) ↔ Even n ∨ z = 0
  sur : ∀ n z, ∃ g, Lift a v n g z
  unique : ∀ n g, ∃! z, Lift a v n g z
  g : C(BottSpec.S2,ConnectiveSpec.D)
  beta : B _ BottSpec.beta g
  based : g ∞ = ConnectiveSpec.D.point
  u : PiK a v 2
  b : Rep 2
  lift : Lift a v 2 b u
  norm : c 2 u = 1
  form : ∀ w, b w = asPath (g (square (w 0) (w 1))) (w 2)
  product : ∀ i j g k x y, Lift a v i g x → Lift a v j k y →
      ∃ (b : CubicalLoop (i+j+2) (level 2)), ∃ z, Stage a v (i+j) b z ∧
        c (i+j) z = c i x * c j y ∧
        ∀ w : Fin (i+j) → I, ∀ s t : I,
          b (Fin.snoc (Fin.snoc w t) s) = m.pair 1 1
            (g (Fin.snoc (fun r => w (Fin.castAdd j r)) s))
            (k (Fin.snoc (fun r => w (Fin.natAdd i r)) t))
  ε : ℤ
  sign : ε = 1 ∨ ε = -1
  f : Rep 2
  signed : Lift a v 2 f (ε • u)
  x : ClassMap (model a v)
  L : DiagonalSpec.Data (model a v)
  laws : Laws r x L
  agree : agrees m r (fun t => f t) x
  w : ∀ k, BasedMap (topLevel (model a v) k) (space (A a v) k)
  formula : Formula m (fun t => f t) L w
  computes : ∀ k, 0 < k → Computes (A a v) k (w k)
  F : Sim ⥤ Seq.{0}
  realizes : realizesLevels F
  e : ∀ k, SSet.toTop.obj ((model a v).level k).obj ≃ₜ (F.obj (model a v)).obj.stage k
  ept : ∀ k, e k (vertex (((model a v).level k).pt (op ⦋0⦌))) =
    ((F.obj (model a v)).obj.stage k).point
  estep : ∀ k q (y : ((model a v).level k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q),
    asPath (adjoint ((F.obj (model a v)).obj.structureMap k) (e k (realizationChart y t))) (time s t) =
      e (k+1) (realizationChart ((model a v).act ⟨_,.susp s⟩ y) t)
  Z : Seq.{0}
  j : F.obj (model a v) ⟶ Z
  chart : ∀ k, SSet.toTop.obj (diagonalLevel (model a v) k).obj ≃ₜ Z.obj.stage k
  pt : ∀ k, chart k (vertex ((diagonalLevel (model a v) k).pt (op ⦋0⦌))) = (Z.obj.stage k).point
  step : ∀ k q (y : (diagonalLevel (model a v) k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q),
    asPath (adjoint (Z.obj.structureMap k) (chart k (realizationChart y t))) (time s t) =
      chart (k+1) (realizationChart (X := (diagonalLevel (model a v) (k+1)).obj) (advance L y s) t)
  loc : ∀ k q (y : ((model a v).level k).obj.obj q) (t : PermutationSpec.D q),
    j.hom.level k (e k (realizationChart y t)) =
      chart k (realizationChart (X := (diagonalLevel (model a v) k).obj) (L.loc y) t)
  transitions : ∀ k d : ℕ, 0 < k → Function.Bijective
    ((piMap (Z.obj.structureMap k) (d+1)).comp (suspendPi (Z.obj.stage k) d))
  inclusions : ∀ j i, 0 < tailStart j + i → IsIso (colimit.ι (stablePiDiagram Z.obj j) i)
  ranges : ∀ j, ∃ c : ↥(Sequential.stableGroup Z j) →+ ℤ, Function.Injective c ∧
    ∀ z, z ∈ Set.range c ↔ Even j ∨ z = 0

abbrev Model.Y (M : Model) := M.F.obj (model M.a M.v)
abbrev P := Sequential.stableGroupFunctor.{0}

def MapCalculation (M : Model) : Prop :=
  ∃ h : M.Y ⟶ spectrum M.a M.v,
    (∀ k q (y : ((model M.a M.v).level k).obj.obj q) (t : PermutationSpec.D q),
      h.hom.level k (M.e k (realizationChart y t)) = ev (A := level k) y t) ∧
    (∀ d, IsIso ((P d).map h)) ∧
    (∀ d : ℤ, d < 0 → Subsingleton ((P d).obj M.Y) ∧ (P d).map M.j = 0) ∧
    ∀ n : ℕ, IsIso ((P n).map M.j) ∧
      ∃ c : ↥((P n).obj M.Z) →+ ℤ, Function.Injective c ∧
        (∀ z, z ∈ Set.range c ↔ Even n ∨ z = 0) ∧
        ∀ y, c ((P n).map M.j y) = M.c n ((P n).map h y)

def calculation : Prop := ∀ M : Model, MapCalculation M
end IndexGeometry.TOP05.BottDiagonalMapSpec
