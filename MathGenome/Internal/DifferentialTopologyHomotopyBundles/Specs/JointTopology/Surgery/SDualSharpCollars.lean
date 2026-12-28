import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.RelativeTrace.Sharp
open HandleData SurgeryData SmoothManifolds SmoothManifolds.ModelData Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C D : Cobordism L M}

structure Motion (R : Replacement a M) where
  path : ℝ → M.X ≃ₜ M.X
  start : ∀ x, path 0 x = x
  cont : Continuous (fun p : ℝ × M.X => path p.1 p.2)
  back : Continuous (fun p : ℝ × M.X => (path p.1).symm p.2)
  keep : ∀ t x, path t x ∈ range R.keep ↔ x ∈ range R.keep
  insert : ∀ t x, path t x ∈ range R.insert ↔ x ∈ range R.insert
  fixed : ∀ t (z : Rim k q), path t (R.insert (rim z.swap)) = R.insert (rim z.swap)
  plots : ∀ S : Set M.X, S = range R.keep ∨ S = range R.insert →
    ∀ {m : ℕ} {s : Set (Euclidean m)} (p : s → M.X), (∀ y, p y ∈ S) →
    ∀ (τ : s → ℝ) (x : s), ambient id s τ x →
      (charts M.smooth s p x ↔ charts M.smooth s (fun y => path (τ y) (p y)) x)

structure Alignment (T : Trace a C) (Z : Trace a D) where
  r : ℝ
  pos : 0 < r
  cylinder : T.cylinder.X ≃ₜ Z.cylinder.X
  handle : Handle k q ≃ₜ Handle k q
  face : Wall k q ≃ₜ Wall k q
  cylinderSmooth : ∀ x, matchesAt (charts T.cylinder.smooth) (charts Z.cylinder.smooth) cylinder x
  handleSmooth : ∀ x, matchesAt (handlePlots k q) (handlePlots k q) handle x
  boundary_iff : ∀ x, x ∈ boundary T.cylinder.smooth ↔ cylinder x ∈ boundary Z.cylinder.smooth
  free_iff : ∀ x, x ∈ freeFace k q ↔ handle x ∈ freeFace k q
  bottom : ∀ x, cylinder (T.parametrization (x,0)) = Z.parametrization (x,0)
  attach : ∀ z, cylinder (T.top.map (a.a z)) = Z.top.map (a.a (face z))
  wall_eq : ∀ z, handle (wall z) = wall (face z)
  center : ∀ z : Rim k q, face (rim z) = rim z
  left : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    cylinder (T.step.glue.rounding.left (z,p)) = Z.step.glue.rounding.left (z,t)
  right : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    handle (T.step.glue.rounding.right (z,p)) = Z.step.glue.rounding.right (z,t)
  motion : Motion T.step.endMap
  oldEnd : ∀ x : complement a, ∃ y : complement a,
    cylinder (T.top.map x.val) = Z.top.map y.val ∧
    motion.path 1 (T.step.endMap.keep x) = Z.step.endMap.keep y
  newEnd : ∀ x : Wall q k, ∃ y : Wall q k,
    handle (free x) = free y ∧ motion.path 1 (T.step.endMap.insert x) = Z.step.endMap.insert y

def alignType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C D : Cobordism L M},
    0 < k → 0 < q → ∀ (T : Trace a C) (Z : Trace a D),
    T.step.endMap.keep = Z.step.endMap.keep →
    T.step.endMap.insert = Z.step.endMap.insert → Nonempty (Alignment T Z)

end JointTopology.RelativeTrace.Sharp
