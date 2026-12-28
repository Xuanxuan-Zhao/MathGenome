import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace JointTopology.QuadraticData
open HandleData SurgeryData Set Topology
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}

abbrev Plane (k q : ℕ) := V k × V q
def f (z : Plane k q) : ℝ := ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2
def r (z : Plane k q) : ℝ := ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2
def block (k q : ℕ) (b : ℝ) : Set (Plane k q) :=
  {z | f z ∈ Icc (-1 : ℝ) 1 ∧ r z ≤ b}

def radius (t s : ℝ) : ℝ := Real.sqrt ((Real.sqrt (t^2 + 4*s) + t)/2)
def bottom (b : ℝ) (p : Wall k q) : Plane k q :=
  let y := radius (-1) b • p.2.val
  (Real.sqrt (1 + ‖y‖^2) • p.1.val, y)

def coords (z : Plane k q) : Plane k q × ℝ × ℝ :=
  ((‖z.1‖⁻¹ • z.1, ‖z.2‖⁻¹ • z.2), f z, r z)
def recover (p : Plane k q × ℝ × ℝ) : Plane k q :=
  (radius (-p.2.1) p.2.2 • p.1.1, radius p.2.1 p.2.2 • p.1.2)
def dirs (p : Rim k q) : Plane k q := (p.1.val,p.2.val)

def modelType : Prop :=
  ∀ k q : ℕ, (∀ b : ℝ, IsCompact (block k q b)) ∧
    ContDiffOn ℝ ∞ (@coords k q) {z | 0 < r z} ∧
    ContDiffOn ℝ ∞ (@recover k q) {p | 0 < p.2.2} ∧
    (∀ z : Plane k q, 0 < r z →
      ‖(coords z).1.1‖ = 1 ∧ ‖(coords z).1.2‖ = 1 ∧ recover (coords z) = z) ∧
    ∀ (p : Rim k q) (t s : ℝ), 0 < s →
      coords (recover (dirs p,t,s)) = (dirs p,t,s)

abbrev Time := Icc (-1 : ℝ) 1
abbrev Side (k q : ℕ) (w : ℝ) := Rim k q × Time × Ioo (-w) w

structure Gluing (a : Framing L k q) (b : ℝ) (C : Cobordism L M) where
  replacement : Replacement a M
  inside : block k q b → C.W.X
  outside : complement a × Time → C.W.X
  innerEmb : IsEmbedding inside
  outerEmb : IsEmbedding outside
  innerSmooth : ∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) inside z
  outerSmooth : ∀ z, matchesAt (pair
    (fun s g x => charts L.smooth s (Subtype.val ∘ g) x) (ambient Subtype.val))
    (charts C.W.smooth) outside z
  quotient : IsQuotientMap (Sum.elim inside outside)
  meet : ∀ z p, inside z = outside p ↔ ∃ u : Rim k q,
    z.val = recover (dirs u,p.2.val,b) ∧ p.1.val = a.a (rim u)
  width : ℝ
  small : 0 < width ∧ width < b
  seam : Side k q width → C.W.X
  smooth : openProduct (ambient (fun p => (dirs p.1,p.2.1.val,p.2.2.val)))
    (charts C.W.smooth) seam
  minus : ∀ p, p.2.2.val ≤ 0 → ∃ z, inside z = seam p ∧
    z.val = recover (dirs p.1,p.2.1.val,b + p.2.2.val)
  collar : Rim k q × Ico (0 : ℝ) width → complement a
  product : openProduct (ambient (fun p => (dirs p.1,p.2.val)))
    (fun s g x => charts L.smooth s (Subtype.val ∘ g) x) collar
  plus : ∀ p (h : 0 ≤ p.2.2.val), seam p =
    outside (collar (p.1,⟨p.2.2.val,h,p.2.2.property.2⟩),p.2.1)
  low : ∀ p, ∃ z, z.val = bottom b p ∧ inside z = C.incoming.map (a.a p)
  high : ∀ p, ∃ z, z.val = (bottom b p).swap ∧ inside z = C.outgoing.map (replacement.insert p)
  left : ∀ x, outside (x,⟨-1,le_rfl,by norm_num⟩) = C.incoming.map x.val
  right : ∀ x, outside (x,⟨1,by norm_num,le_rfl⟩) = C.outgoing.map (replacement.keep x)
  ends : Collared C
  height : C.W.X → ℝ
  onBlock : ∀ z, height (inside z) = f z.val
  onCylinder : ∀ p, height (outside p) = p.2.val
  incoming : ∀ p, height (ends.left.j p) = -1 + p.2.val
  outgoing : ∀ p, height (ends.right.j p) = 1 - p.2.val
  morse : MorseData.IsMorse C.W.smooth height
  critical : ∃ z, z.val = 0 ∧ MorseData.HasIndex C.W.smooth height (inside z) k ∧
    ∀ x, MorseData.IsCritical C.W.smooth height x ↔ x = inside z

def traceType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d}, 0 < k → 0 < q → ∀ a : Framing L k q,
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ Ioo 0 δ, ∃ (M : Closed.{u} d) (C : Cobordism L M),
      Nonempty (Gluing a b C)

end JointTopology.QuadraticData
