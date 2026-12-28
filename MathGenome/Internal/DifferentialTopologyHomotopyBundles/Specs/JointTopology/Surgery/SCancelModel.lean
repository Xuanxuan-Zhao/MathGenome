import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRound
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

/-! Local cancellation coordinates for TOP02-6-A1 (paper.tex 4861–4899,
4919–4923 and 5019–5045). Widths are free positive parameters so later
estimates can shrink them in order, with the second small relative to δ². -/
noncomputable section
namespace JointTopology.CancelData

abbrev Point (k q : ℕ) := HandleData.V k × ℝ × HandleData.V q
abbrev Width := {e : ℝ // 0 < e}
abbrev Radius := {δ : ℝ // 0 < δ ∧ δ < 1 / 4}

/-- Use the witness of the upstream rounding theorem at each width. -/
def M (r : DRound.Rounding) (e : Width) : ℝ → ℝ → ℝ :=
  DRound.smoothMax (r e.val e.property).choose



def Y {k q : ℕ} [NeZero k] [NeZero q] (p : Point k q) : ℝ := ‖p.1‖ ^ 2 + p.2.1

def P {k q : ℕ} [NeZero k] [NeZero q] (p : Point k q) : ℝ := 1 - (Y p - 3) ^ 2 - ‖p.2.2‖ ^ 2

def H {k q : ℕ} [NeZero k] [NeZero q] (r : DRound.Rounding) (e : Width) (p : Point k q) : ℝ :=
  M r e (-p.2.1) (P p)

def Q {k q : ℕ} [NeZero k] [NeZero q] (δ : Radius) (p : Point k q) : ℝ := δ.val ^ 2 - ‖p.2.2‖ ^ 2

/-- Slice in (X,h) coordinates. The formula extends past the label disk. -/
def B {k q : ℕ} [NeZero k] [NeZero q] (r : DRound.Rounding) (e : Width) (z : HandleData.V q) :
    Set (HandleData.V k × ℝ) :=
  {x | Y (x.1, x.2, z) ≤ 3 ∧ H r e (x.1, x.2, z) ≤ 0}

def firstRegion {k q : ℕ} [NeZero k] [NeZero q] (r : DRound.Rounding) (e : Width) : Set (Point k q) :=
  {p | 0 ≤ H r e p}

/-- On the inner side the maximum fills the slices with Q ≥ 0 and
rounds their rim. On the outer side keep the first rounding alone. -/
def secondRegion {k q : ℕ} [NeZero k] [NeZero q] (r : DRound.Rounding) (e e' : Width) (δ : Radius) :
    Set (Point k q) :=
  {p | if Y p ≤ 3 then 0 ≤ M r e' (H r e p) (Q δ p)
       else p ∈ firstRegion r e}

def V {k q : ℕ} [NeZero k] [NeZero q] (lam : ℝ) (p : Point k q) : Point k q :=
  ((1 / 2 : ℝ) • p.1, p.2.1 + 1, lam • p.2.2)

def PointType := ℕ → ℕ → Type
def PointValue : PointType := @Point

def WidthType := Type
def WidthValue : WidthType := @Width

def RadiusType := Type
def RadiusValue : RadiusType := @Radius

def MType := DRound.Rounding → Width → ℝ → ℝ → ℝ
def MValue : MType := @M

def YType := ∀ {k q : ℕ} [NeZero k] [NeZero q], Point k q → ℝ
def YValue : YType := @Y

def PType := ∀ {k q : ℕ} [NeZero k] [NeZero q], Point k q → ℝ
def PValue : PType := @P

def HType := ∀ {k q : ℕ} [NeZero k] [NeZero q], DRound.Rounding → Width → Point k q → ℝ
def HValue : HType := @H

def QType := ∀ {k q : ℕ} [NeZero k] [NeZero q], Radius → Point k q → ℝ
def QValue : QType := @Q

def BType := ∀ {k q : ℕ} [NeZero k] [NeZero q], DRound.Rounding → Width → HandleData.V q → Set (HandleData.V k × ℝ)
def BValue : BType := @B

def firstRegionType := ∀ {k q : ℕ} [NeZero k] [NeZero q], DRound.Rounding → Width → Set (Point k q)
def firstRegionValue : firstRegionType := @firstRegion

def secondRegionType := ∀ {k q : ℕ} [NeZero k] [NeZero q], DRound.Rounding → Width → Width → Radius → Set (Point k q)
def secondRegionValue : secondRegionType := @secondRegion

def VType := ∀ {k q : ℕ} [NeZero k] [NeZero q], ℝ → Point k q → Point k q
def VValue : VType := @V

end JointTopology.CancelData
