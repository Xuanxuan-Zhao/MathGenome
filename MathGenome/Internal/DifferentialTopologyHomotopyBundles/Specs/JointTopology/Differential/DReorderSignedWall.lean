import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
noncomputable section
namespace JointTopology.Reorder.Mixed
open HandleData SmoothManifolds Set Filter Topology
universe u

variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} (R : Rounding P)

def marked : Rim k q × angle R.radius → Y.X :=
  R.chart ∘ (Homeomorph.refl _ |>.prodCongr R.change)

variable {Z : Body.{u} n} {P' : Pushout W Z a} 
def Aligned (R : Rounding P) (S : Rounding P') (H : Y.X ≃ Z.X) (b : ℝ) :=
  ∀ (z : Rim k q) (p : Plane) (_ : p ∈ angle b)
    (hR : p ∈ angle R.radius) (hS : p ∈ angle S.radius),
    H (marked R (z,⟨p,hR⟩)) = marked S (z,⟨p,hS⟩)

def straight (R : Rounding P) : Plots Y.X := fun D g p =>
  ContinuousAt g p ∧
    ((g p ∉ range (marked R) ∧ charts Y.smooth D g p) ∨
     ∃ l : D → Rim k q × angle R.radius, marked R ∘ l =ᶠ[𝓝 p] g ∧
       seamPlots k q (angle R.radius) D l p)

section Reduction
variable {d : ℕ} {A L : Closed.{u} d} (C : Cobordism A L)
  {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
  (s : Attachment C.W Y a) (t : Attachment C.W Z a)

/-- A single comparison on the unrounded angle works for all sufficiently
small common profiles and all choices of homeomorphisms marking them. -/
def StraightComparison : Prop :=
  ∃ (H : Y.X ≃ₜ Z.X) (b : ℝ), 0 < b ∧
    b ≤ s.rounding.radius ∧ b ≤ t.rounding.radius ∧
    Aligned s.rounding t.rounding H.toEquiv b ∧
    (∀ y, matchesAt (straight s.rounding) (straight t.rounding) H y) ∧
    EqOn (H ∘ s.old) t.old (range C.incoming.map)

end Reduction

def correctWallType : Prop :=
  ∀ {d k q : ℕ}, 0 < k → 0 < q →
  ∀ {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a),
    Disjoint (range C.incoming.map) (range a) →
    Disjoint (s.old '' range C.incoming.map) s.rounding.zone →
    Disjoint (t.old '' range C.incoming.map) t.rounding.zone →
    ∀ (F : C.W.X ≃ₜ C.W.X) (G : Handle k q ≃ₜ Handle k q) (b : ℝ),
    0 < b → b ≤ s.rounding.radius → b ≤ t.rounding.radius →
    (∀ x, matchesAt (charts C.W.smooth) (charts C.W.smooth) F x) →
    (∀ y, matchesAt (handlePlots k q) (handlePlots k q) G y) →
    EqOn F id (range C.incoming.map) →
    (∀ x y, s.old x = s.block y ↔ t.old (F x) = t.block (G y)) →
    (∀ (z : Rim k q) (w : Plane), w ∈ square b →
      ∀ (hs : w ∈ leftHalf s.rounding.radius) (ht : w ∈ leftHalf t.rounding.radius),
        F (s.rounding.left (z,⟨w,hs⟩)) = t.rounding.left (z,⟨w,ht⟩)) →
    (∀ (z : Rim k q) (w : Plane), w ∈ square b →
      ∀ (hs : w ∈ quadrant s.rounding.radius) (ht : w ∈ quadrant t.rounding.radius),
        G (s.rounding.right (z,⟨w,hs⟩)) = t.rounding.right (z,⟨w,ht⟩)) →
    StraightComparison C s t

end JointTopology.Reorder.Mixed
