import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BirthCylinder

namespace IndexGeometry.TOP08.BirthPathFlow
open JointTopology HandleData MorseData SideMorse Set Filter Topology SmoothManifolds QuadraticData
universe u

def nearby (δ x y : ℝ) := x - y < δ ∧ y - x < δ

structure LocalWindow {d : ℕ} (C : Region.{u} d) (f : C.W.X → ℝ) (m : C.W.X → ℝ → C.W.X)
    (δ : ℝ) (x : C.W.X) : Prop where
  time : ∀ t ∈ Icc (0:ℝ) 1, nearby δ (f x) t → f (m x t) = t
  comp : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, nearby δ (f x) t →
    nearby δ (f x) s → nearby δ t s → m (m x t) s = m x s
  cont : ∀ {Y : Type u} [TopologicalSpace Y] (g : Y → C.W.X) (t : Y → ℝ) (z : Y),
    g z = x → ContinuousAt g z → ContinuousAt t z → (∀ᶠ y in 𝓝 z, t y ∈ Icc (0:ℝ) 1) →
      nearby δ (f x) (t z) → ContinuousAt (fun y => m (g y) (t y)) z
  plot : ∀ {n : ℕ} {s : Set (ModelData.Euclidean n)} (g : s → C.W.X) (t : s → ℝ) (z : s),
    g z = x → charts C.W.smooth s g z → ambient id s t z →
    (∀ᶠ y in 𝓝 z, t y ∈ Icc (0:ℝ) 1) → nearby δ (f x) (t z) →
      charts C.W.smooth s (fun y => m (g y) (t y)) z

def prescribed {d i q : ℕ} {C : Region.{u} d} (H : Height C) (p : C.W.X)
    (M : HandleBlock.LocalModel C.W.smooth H.h p i q) (t s : ℝ)
    (F : Set (ℝ → C.W.X)) (m : C.W.X → ℝ → C.W.X) : Prop :=
  let I := Icc (H.h p - t^2) (H.h p + t^2)
  (∀ x, m x (H.h x) = x) ∧
  (∀ x ∈ ({x | ¬ IsCritical C.W.smooth H.h x} \ boundary C.W.smooth),
    ∃ ε : Radius, ∀ᶠ y in 𝓝 x, LocalWindow C H.h m ε.val y) ∧
  (∃ w : Radius, ∀ y, y.1.2.val < w.val → ∀ v : unitInterval, m (C.side y) v.val = C.side (y.1,v)) ∧
  (∀ f ∈ F, ∀ v ∈ I, ∀ w ∈ I, m (f v) w = f w) ∧
  (∀ r : Rim i q, ∀ v ∈ I, ∀ w ∈ I,
    m (M.e.symm (recover (dirs r,v-H.h p,s*t^4))) w =
      M.e.symm (recover (dirs r,w-H.h p,s*t^4)))

def existsType : Prop :=
  ∀ {d i q : ℕ} {C : Region.{u} d} (H : Height C) (p : C.W.X),
    i + q = d + 1 → HasIndex C.W.smooth H.h p i →
    ∀ (M : HandleBlock.LocalModel C.W.smooth H.h p i q) (t s A B : ℝ),
    0 < t → 0 < s →
    let l := H.h p - t^2
    let u := H.h p + t^2
    0 < A → A < l → l < u → u < B → B < 1 →
    (∀ x ∈ slab H.h A B, IsCritical C.W.smooth H.h x → x = p) →
    (∀ z ∈ block i q s, t • z ∈ M.e.target) →
    ∀ F : Set (ℝ → C.W.X),
    let T : Set C.W.X := {x | ∃ f ∈ F, ∃ v ∈ Icc l u, f v = x}
    let Y : Set C.W.X := {x | ∃ z ∈ block i q s, M.e.symm (t • z) = x}
    Disjoint T Y →
    (∀ f ∈ F, ∀ v ∈ Icc l u, H.h (f v) = v) →
    IsCompact T →
    ∀ (O : Set C.W.X) (g : C.W.X → ℝ → C.W.X), IsOpen O →
    (∀ x ∈ O, g x 0 = x) →
    (∀ {n : ℕ} {S : Set (ModelData.Euclidean n)} (h : S → C.W.X) (τ : S → ℝ) (z : S),
      charts C.W.smooth S h z → ambient id S τ z → h z ∈ O → τ z = 0 →
      charts C.W.smooth S (fun y => g (h y) (τ y)) z) →
    (∀ f ∈ F, ∀ v ∈ Icc l u, ∀ᶠ w in 𝓝 v,
      ContinuousAt f w ∧ f w ∈ O ∧ H.h (f w) = w ∧ ∀ e : ℝ, g (f w) e = f (w+e)) →
    ∃ m, prescribed H p M t s F m

end IndexGeometry.TOP08.BirthPathFlow
