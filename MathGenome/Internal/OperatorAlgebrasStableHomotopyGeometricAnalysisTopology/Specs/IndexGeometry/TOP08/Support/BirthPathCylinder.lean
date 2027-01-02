import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BirthPathFlow

namespace IndexGeometry.TOP08.BirthPathCylinder
open JointTopology MorseData SideMorse QuadraticData Set
universe u

def trackedType : Prop :=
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
    ∀ m : C.W.X → ℝ → C.W.X, BirthPathFlow.prescribed H p M t s F m →
    ∃ P : Piece H l u i q, P.size = s ∧
      (∀ z, P.inner z = M.e.symm (t • z.val)) ∧
      (∀ w, P.foot w = M.e.symm (t • QuadraticData.bottom s w)) ∧
      (∀ w, P.free w = M.e.symm (t • (QuadraticData.bottom s w).swap)) ∧
      ∀ f ∈ F, ∃ x : ↥(level H.h l \ P.foot '' {w | ‖w.2.val‖ < 1}),
        ∀ v : Icc l u, P.outer (x,v) = f v.val

end IndexGeometry.TOP08.BirthPathCylinder
