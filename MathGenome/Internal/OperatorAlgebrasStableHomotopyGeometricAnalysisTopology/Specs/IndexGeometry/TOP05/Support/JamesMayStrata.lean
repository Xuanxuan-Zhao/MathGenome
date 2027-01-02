import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesMayGeometry

noncomputable section
open Set Topology KTheoryFoundations.QuasifibrationExcisionSpec
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesApproximation.May.StrataSpec
open Layout Whisker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def ends (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) : Span :=
  let x := interiorLine.symm ⟨⟨a,ha.le,(hab.trans hb).le⟩,ha,hab.trans hb⟩
  let y := interiorLine.symm ⟨⟨b,(ha.trans hab).le,hb.le⟩,ha.trans hab,hb⟩
  have h : x < y := interiorLine.symm.strictMono hab
  ((x+y)/2,⟨(y-x)/2,by change 0 < (y-x)/2; linarith⟩)

def leftSpan (s : Span) : Span :=
  ends ((horizontal.lo s).val/2) ((horizontal.hi s).val/2)
    (half_pos (show 0 < (horizontal.lo s).val from (interiorLine (low s)).property.1))
    (div_lt_div_of_pos_right (show (horizontal.lo s).val < (horizontal.hi s).val from horizontal.width s) (by norm_num))
    (by linarith [(horizontal.hi s).property.2])

def rightSpan : Span := ends (5/8) (7/8) (by norm_num) (by norm_num) (by norm_num)

variable {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B] {r : ℕ}
  {L : Layout Z}

def particles (L : Layout Z) (r : ℕ) : L.Total (pole r) → Set (Particle Z (Sph r)) :=
  Quotient.lift (L.graph (pole r)) (fun _ _ h => h)

def tops (x : L.Total (pole r)) := {u ∈ particles L r x | u.2.2 = 1}
def moving (x : L.Total (pole r)) := {u ∈ particles L r x | u.2.2 ≠ 1}

def strata (p : C(L.Total (pole r),B)) (b : B) (F : ℕ → Set B) : Prop :=
  ∀ (n : ℕ) (W : Set (F (n+1))), IsOpen W → (∀ z ∈ W, z.val ∉ F n) →
    ∃ T : Trivialization (restrictProjection (restrictProjection p (F (n+1))) W)
        (StrictFiber p b), ∀ x, particles L r (T.coord x).val = tops x.val.val

def fibers (p : C(L.Total (pole r),B)) (b : B) (l d : Z → Z) : Prop :=
  ∀ y : B, ∃ e : ContinuousMap.HomotopyEquiv (StrictFiber p y) (StrictFiber p b),
    (∀ x, particles L r (e x).val = tops x.val) ∧
    (∀ (x : StrictFiber p y) (a : StrictFiber p b),
      particles L r (e.invFun a).val =
        Prod.map l id '' particles L r a.val ∪ Prod.map d id '' moving x.val)

def firstStrata : Prop := ∀ r : ℕ, 1 ≤ r →
  strata (first (r+1)) (pole (r+1+1)) (firstStage (r+1))
def secondStrata : Prop := ∀ r : ℕ, 1 ≤ r →
  strata (second r) (origin (r+1)) (secondStage r)
def firstFibers : Prop := ∀ r : ℕ, 1 ≤ r →
  fibers (first (r+1)) (pole (r+1+1)) leftSpan (fun _ => rightSpan)
def secondFibers : Prop := ∀ r : ℕ, 1 ≤ r →
  fibers (second r) (origin (r+1)) (Prod.map leftSpan id) (Prod.map (fun _ => rightSpan) id)

end IndexGeometry.TOP05.JamesApproximation.May.StrataSpec
