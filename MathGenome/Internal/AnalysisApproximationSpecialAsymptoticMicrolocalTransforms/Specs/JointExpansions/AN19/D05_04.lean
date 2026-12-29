import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HorizontalFrames
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SolutionComplex

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology Opposite
universe u
namespace JointExpansions.AN19.Connection
open Horizontal AnalyticSpec FiltrationSpec SolutionSpec

set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
  (D : LocalConnection B)

/-- The usual bundle identities on overlaps. In particular the two changes
on a double intersection are mutually inverse. -/
def Bundle : Prop :=
  (∀ i x, x ∈ D.dom i → ∀ v, D.tr i i x v = v) ∧
  ∀ i j k x, x ∈ D.dom i → x ∈ D.dom j → x ∈ D.dom k →
    ∀ v, D.tr i j x (D.tr j k x v) = D.tr i k x v

structure Reduction where
  V : X → Opens X
  F : Gauge D
  valid : ∀ i, i ∈ V i ∧ V i ≤ D.dom i ∧
    Frame (D.coeff i) ((D.chart i).val '' (V i : Set X)) (F i)
  lc : ∀ i j x, x ∈ V i → x ∈ V j → ∀ᶠ y in 𝓝 x, entry D F i j y = entry D F i j x

abbrev cover (R : Reduction D) := flatCover D R.V R.F (fun i => (R.valid i).1) R.lc

/-- Identify the left module with all matching holomorphic sections in
the reduced frames, including restrictions and the differential action. -/
def Realizes (C : Cover X) (M : Modules (OperatorSpec.operatorSheaf O)) : Prop :=
  ∃ a : ∀ U, FourVolumes.AN05.Sections M U →+ Data O C U,
    (∀ U, Function.Injective (a U) ∧ Set.range (a U) = {s | Horizontal.Sections O C U s}) ∧
    (∀ (U V : Opens X) (i : V ⟶ U) s, a V (restrict M i.le s) = Horizontal.res O C i (a U s)) ∧
    ∀ U (P : OperatorSpec.operators O U) s, a U (P • s) = act O C U P (a U s)

abbrev DualData (C : Cover X) (U : Opens X) :=
  (i : C.I) → (x : U) → PLift (x.val ∈ C.dom i) → Fin (C.rank i) → ℂ

/-- Row covectors in parallel frames are locally constant and transform
by precomposition with the change of vector coordinates. -/
def Dual (C : Cover X) (U : Opens X) (s : DualData C U) : Prop :=
  (∀ i (x : U) h, ∃ W : Opens X, x.val ∈ W ∧ ∀ (y : U) g, y.val ∈ W → s i y g = s i x h) ∧
  ∀ i j x h g l, s j x g l = ∑ k, s i x h k * C.change i j x.val k l

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def IsDual (C : Cover X) (L : SheafSpec.VectorSheaf X) : Prop :=
  ∃ a : ∀ U : Opens X, L.obj.obj (op U) →ₗ[ℂ] DualData C U,
    (∀ U, Function.Injective (a U) ∧ Set.range (a U) = {s | Dual C U s}) ∧
    ∀ (U V : Opens X) (i : V ⟶ U) s j x h, a V (L.obj.map i.op s) j x h = a U s j (i x) h

def moduleType : Prop :=
  ∀ {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
    (D : LocalConnection B), ∃ R : Reduction D, ∃ M, Realizes O (cover D R) M

attribute [local instance] SolutionSpec.vecFiltered
def connectionType : Prop :=
  ∀ {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
    (D : LocalConnection B), Bundle D →
    ∃ R : Reduction D, ∃ M, Realizes O (cover D R) M ∧ coherent M ∧
      (∀ (F : Pieces O M) (U : Opens X), goodOn O F U →
        ∀ {n} (e : coordinateChart B n), characteristicSet O F e U =
          {z | z.1.val ∈ U ∧ D.rank z.1.val ≠ 0 ∧ z.2 = 0}) ∧
      ∀ (T : Target O) (I : InjectiveResolution T.obj),
        (∀ k : ℕ, (sol O T I M).ExactAt (k+1)) ∧
        IsDual (cover D R) ((sol O T I M).homology 0)

end JointExpansions.AN19.Connection
