import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimAlignment

noncomputable section
namespace JointTopology.RelativeTrace
open HandleData SurgeryData Topology Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C : Cobordism L M}
variable {D : Cobordism L M}
open Filter SmoothManifolds
open scoped ContDiff
namespace Graph
variable {n : ℕ} {W Y : Body.{u} n} {i : Wall k q → W.X}
  {P : Pushout W Y i} (R : HandleData.Rounding P)

def slice (w s : ℝ) : Plane := ((s+w)/2,(s-w)/2)

theorem squareIff (w s r : ℝ) : slice w s ∈ square r ↔ |s| + |w| < 2*r := by
  change |(s+w)/2| < r ∧ |(s-w)/2| < r ↔ _
  rw [abs_lt,abs_lt]
  rcases le_total 0 s with hs|hs <;> rcases le_total 0 w with hw|hw <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hs,hw] <;> constructor <;> intro h <;>
    first | linarith | exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem angleIff {w s : ℝ} (h : slice w s ∈ square R.radius) :
    slice w s ∈ angle R.radius ↔ -|w| ≤ s := by
  change (_ ∧ (0 ≤ (s+w)/2 ∨ 0 ≤ (s-w)/2)) ↔ _
  rw [and_iff_right h]
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw]
    constructor
    · rintro (h'|h') <;> linarith
    · intro; left; linarith
  · rw [abs_of_nonpos hw]
    constructor
    · rintro (h'|h') <;> linarith
    · intro; right; linarith

def sumDiff : Plane ≃ₜ Plane where
  toFun p := (p.1-p.2,p.1+p.2)
  invFun p := slice p.1 p.2
  left_inv p := by ext <;> simp [slice]
  right_inv p := by ext <;> simp [slice] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold slice; fun_prop

def sharp (w : ℝ) (hw : |w| < R.radius) : angle R.radius :=
  ⟨slice w (-|w|), (angleIff R ((squareIff _ _ _).mpr (by
    rw [abs_neg, abs_abs]; linarith))).mpr le_rfl⟩

def boundaryCoord (w : ℝ) : ℝ :=
  if h : |w| < R.radius then (sumDiff (R.change (sharp R w h)).val).1 else w

abbrev Edge (k q : ℕ) (r : ℝ) := Rim k q × Ioo (-r) r

def edge (p : Edge k q R.radius) : Y.X :=
  R.chart (p.1,R.change (sharp R p.2.val (abs_lt.mpr p.2.property)))

/-- Changes of the summand coordinates may act nontrivially along
the gluing face, provided the same face map is used on both sides. -/
structure Coordinates (T : Trace a C) (Z : Trace a D) where
  cylinder : T.cylinder.X ≃ₜ Z.cylinder.X
  handle : Handle k q ≃ₜ Handle k q
  face : Wall k q ≃ₜ Wall k q
  body : D.W.X ≃ₜ D.W.X
  cylinderSmooth : ∀ x, matchesAt (charts T.cylinder.smooth) (charts Z.cylinder.smooth) cylinder x
  handleSmooth : ∀ x, matchesAt (handlePlots k q) (handlePlots k q) handle x
  bodySmooth : ∀ x, matchesAt (charts D.W.smooth) (charts D.W.smooth) body x
  boundary_iff : ∀ x, x ∈ boundary T.cylinder.smooth ↔ cylinder x ∈ boundary Z.cylinder.smooth
  free_iff : ∀ x, x ∈ freeFace k q ↔ handle x ∈ freeFace k q
  attach : ∀ z, cylinder (T.top.map (a.a z)) = Z.top.map (a.a (face z))
  wall_eq : ∀ z, handle (wall z) = wall (face z)
  center : ∀ z : Rim k q, face (rim z) = rim z

/-- Boundary normalization determined by the original sharp chart.
It is independent of the width of the new rounding. -/
structure Corrects (T : Trace a C) (K : M.X ≃ₜ M.X) : Prop where
  away : ∀ y, C.outgoing.map y ∉ range T.step.glue.rounding.chart → K y = y
  along : ∀ y (p q : Edge k q T.step.glue.rounding.radius),
    C.outgoing.map y = edge T.step.glue.rounding p →
    p.1 = q.1 → p.2.val = boundaryCoord T.step.glue.rounding q.2.val →
    C.outgoing.map (K y) = edge T.step.glue.rounding q

/-- Purely sharp-coordinate and end conditions. No choice of common
rounding width has to precede the construction of these maps. -/
structure Compatible {T : Trace a C} {Z : Trace a D} (H : Coordinates T Z)
    (K J : M.X ≃ₜ M.X) (r : ℝ) : Prop where
  bottom : ∀ x, H.cylinder (T.parametrization (x,0)) = Z.parametrization (x,0)
  incoming : ∀ x, H.body (D.incoming.map x) = D.incoming.map x
  keep : ∀ x : complement a, ∃ y : complement a,
    H.cylinder (T.top.map x.val) = Z.top.map y.val ∧
    H.body (D.outgoing.map (J (Z.step.endMap.keep y))) = D.outgoing.map (K (T.step.endMap.keep x))
  insert : ∀ x : Wall q k, ∃ y : Wall q k, H.handle (free x) = free y ∧
    H.body (D.outgoing.map (J (Z.step.endMap.insert y))) = D.outgoing.map (K (T.step.endMap.insert x))
  left : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    H.cylinder (T.step.glue.rounding.left (z,p)) = Z.step.glue.rounding.left (z,t)
  right : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    H.handle (T.step.glue.rounding.right (z,p)) = Z.step.glue.rounding.right (z,t)

/-- An isotopy in plot coordinates. The plot equivalence allows varying
time, which is needed when time is replaced by a collar height function. -/
structure EndIsotopy (M : Closed.{u} d) where
  path : ℝ → M.X ≃ₜ M.X
  start : ∀ x, path 0 x = x
  cont : Continuous (fun p : ℝ × M.X => path p.1 p.2)
  back : Continuous (fun p : ℝ × M.X => (path p.1).symm p.2)
  plots : ∀ {m : ℕ} {s : Set (ModelData.Euclidean m)} (t : s → ℝ) (p : s → M.X) (x : s),
    ambient id s t x →
    (charts M.smooth s p x ↔ charts M.smooth s (fun y => path (t y) (p y)) x)

def alignmentPremise : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C D : Cobordism L M},
      0 < k → 0 < q → ∀ (T : Trace a C) (Z : Trace a D),
      T.step.endMap.keep = Z.step.endMap.keep → T.step.endMap.insert = Z.step.endMap.insert →
      ∀ K J : M.X ≃ₜ M.X, Corrects T K → Corrects Z J →
      ∃ (H : Coordinates T Z) (r : ℝ), 0 < r ∧ Compatible H K J r

def reductionType : Prop := alignmentPremise.{u} → rimAlignmentType.{u}

end Graph
end JointTopology.RelativeTrace
