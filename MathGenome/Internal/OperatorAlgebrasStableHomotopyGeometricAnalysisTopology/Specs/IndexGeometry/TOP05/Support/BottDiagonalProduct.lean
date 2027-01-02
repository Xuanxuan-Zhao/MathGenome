import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottDiagonalMap

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.BottDiagonalProductSpec
open OrthogonalSpec ConvolutionSpec PermutationSpec BottDiagonalMapSpec ConnectiveSpec CentralSpec ConfigurationSpec
open KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

abbrev G (M : Model) (d : ℤ) := ↥((P d).obj M.Z)
abbrev Coordinates (M : Model) := ∀ d, G M d →+ ℤ
abbrev Product (M : Model) := ∀ d e, G M d → G M e → G M (d+e)
abbrev CubeAt (X : Seq.{0}) (k n : ℕ) := CubicalLoop (n+2) (X.obj.stage k)

/-- Canonical stable class of a cube at any level in the abelian tail. -/
def cls (X : Seq.{0}) (d : ℤ) {k n : ℕ} (h : d + k = (n : ℤ) + 2)
    (x : CubeAt X k n) : ↥((P d).obj X) := by
  let i := k - tailStart d
  have hk : k = tailStart d + i := by unfold i tailStart; omega
  have hn : n = excessDegree d + i := by unfold i tailStart excessDegree; omega
  exact colimit.ι (stablePiDiagram X.obj d) i
    (Additive.ofMul (Quotient.mk' (cast (congrArg₂ (fun a b => ↥(CubeAt X a b)) hk hn) x)))

def backChart (M : Model) (k : ℕ) :
    BasedMap (M.Z.obj.stage k) (topLevel (model M.a M.v) k) :=
  ⟨⟨_, (M.chart k).symm.continuous⟩,(M.chart k).symm_apply_eq.mpr (M.pt k).symm⟩

/-- The loop adjunction in expandCube appends the 3k arguments in reverse order. -/
def raw (M : Model) {k n : ℕ} (x : CubeAt M.Z k n) : ℤ :=
  M.c (n+k+2) (cls (spectrum M.a M.v) (n+k+2 : ℕ) (k := k+k) (n := n+k*3)
    (by omega) (expandCube n (k*3) (level (k+k))
      (mapLoop (M.w k) (mapLoop (backChart M k) x))))

def Fractions (M : Model) (c : Coordinates M) : Prop :=
  ∀ d k n (h : d + (k : ℕ) = (n : ℕ) + (2 : ℤ)) (x : CubeAt M.Z k n),
    c d (cls M.Z d h x) = (-M.ε)^k * raw M x

abbrev Pair (M : Model) := ∀ i j, M.Z.obj.stage i → M.Z.obj.stage j → M.Z.obj.stage (i+j)

def Realizes (M : Model) (p : Pair M) : Prop :=
  ∀ i j q (y : (diagonalLevel (model M.a M.v) i).obj.obj q)
    (z : (diagonalLevel (model M.a M.v) j).obj.obj q) (t : PermutationSpec.D q),
    p i j (M.chart i (realizationChart y t)) (M.chart j (realizationChart z t)) =
      M.chart (i+j) (realizationChart (X := (diagonalLevel (model M.a M.v) (i+j)).obj)
        (M.L.mul y z) t)

def Paired (M : Model) (p : Pair M) {i j n m : ℕ}
    (x : CubeAt M.Z i n) (y : CubeAt M.Z j m) (z : CubeAt M.Z (i+j) (n+2+m)) : Prop :=
  ∀ (s : Fin (n+2) → I) (t : Fin (m+2) → I), z (show Fin ((n+2)+(m+2)) → I from Fin.append s t) = p i j (x s) (y t)

/-- On the nonzero (even) degrees the reversal of level blocks contributes (-1)^(ij).
Odd inputs vanish. -/
def Induced (M : Model) (mul : Product M) : Prop :=
  ∃ p : Pair M, Realizes M p ∧
  ∀ (d e : ℤ) (i j n m : ℕ) (h : d + i = n + (2 : ℤ)) (l : e + j = m + (2 : ℤ))
    (x : CubeAt M.Z i n) (y : CubeAt M.Z j m),
    ∃ z : CubeAt M.Z (i+j) (n+2+m), Paired M p x y z ∧
      mul d e (cls M.Z d h x) (cls M.Z e l y) =
        ((-1 : ℤ)^(i*j)) • cls M.Z (d+e) (by omega) z

def Normalized (M : Model) (c : Coordinates M) : Prop :=
  (∀ d, Function.Injective (c d) ∧ ∀ z, z ∈ Set.range (c d) ↔ Even d ∨ z = 0) ∧
  ∃ h : M.Y ⟶ spectrum M.a M.v,
    (∀ k q (y : ((model M.a M.v).level k).obj.obj q) (t : PermutationSpec.D q),
      h.hom.level k (M.e k (realizationChart y t)) = PermutationSpec.ev (A := level k) y t) ∧
    (∀ d, IsIso ((P d).map h)) ∧
    ∀ n : ℕ, ∀ y, c n ((P n).map M.j y) = M.c n ((P n).map h y)

def Laws (M : Model) (c : Coordinates M) (mul : Product M) : Prop :=
  (∀ d e x y, c _ (mul d e x y) = c d x * c e y) ∧
  (∀ d e x y z, mul d e (x+y) z = mul d e x z + mul d e y z) ∧
  (∀ d e x y z, mul d e x (y+z) = mul d e x y + mul d e x z) ∧
  (∀ d e f x y z, HEq (mul (d+e) f (mul d e x y) z) (mul d (e+f) x (mul e f y z))) ∧
  (∀ d e x y, HEq (mul d e x y) (((-1 : ℤ)^(d*e).natAbs) • mul e d y x)) ∧
  ∃ (one : G M 0) (u : G M 2) (v : G M (-2)),
    c 0 one = 1 ∧ c 2 u = M.ε ∧ c (-2) v = M.ε ∧
    (∀ d x, HEq (mul 0 d one x) x ∧ HEq (mul d 0 x one) x) ∧
    HEq (mul 2 (-2) u v) one ∧ HEq (mul (-2) 2 v u) one ∧
    ∀ d, Function.Bijective (mul 2 d u) ∧ Function.Bijective (mul (-2) d v)

def RingCalculation (M : Model) : Prop :=
  ∃ (c : Coordinates M) (mul : Product M), Normalized M c ∧ Fractions M c ∧
    Induced M mul ∧ Laws M c mul

def calculation : Prop := ∀ M : Model, MapCalculation M → RingCalculation M
end IndexGeometry.TOP05.BottDiagonalProductSpec
