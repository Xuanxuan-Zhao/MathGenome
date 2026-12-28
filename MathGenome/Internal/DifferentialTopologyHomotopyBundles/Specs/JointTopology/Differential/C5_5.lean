import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DKinkZeros

noncomputable section
namespace JointTopology.Kink
open DoubleData Filter
open scoped Topology ContDiff
universe u v
variable {m : ℕ} [NeZero m]

/-- Closed coordinate disk in units of the insertion scale. -/
def disk (m : ℕ) : Set (X m) := {x | radiusSq x ≤ 3600}

/-- Normal sections in the rescaled charts. The old quotient is the
second factor. The new section is given by a smooth ambient lift.
The quotient frame and derivative at its zeros are those in normalModel. -/
def extendsNormal (θ : ℝ → ℝ) (w : X m) : Prop :=
  normalModel θ 3 w ∧
  ∀ s : X m → X m, (∀ x ∈ disk m, ContDiffAt ℝ ∞ s x ∧ s x ≠ 0) →
    ∃ n : X m → X m × X m, ∀ x ∈ disk m,
      ContDiffAt ℝ ∞ n x ∧
      (2500 < radiusSq x → n x = (0, s x)) ∧
      (radiusSq x < 40 → n x = normalE m) ∧
      ((tangentRange (F θ 3 w) x).mkQ (n x) = 0 ↔
        x = axis m (Real.sqrt rootSq) ∨ x = axis m (-Real.sqrt rootSq))

/-- u and v parametrize the sheet and ambient chart. No assumptions on
the exterior are needed. Both charts are dilated by the same positive
factor, so F and its frames are in actual local coordinates. -/
def insertion {M : Type u} {N : Type v} (f : M → N) (u : X m → M)
    (v : X m × X m → N) (V : Set (X m × X m)) (θ : ℝ → ℝ) (w : X m) : Prop :=
  model θ 3 w ∧ extendsNormal θ w ∧
  ∃ d : ℝ, 0 < d ∧
    let U := fun x : X m => u (d • x)
    let a := U (axis m 1)
    let b := U (axis m (-1))
    ∃ g : M → N,
      (∀ x ∈ disk m, d • (x, (0 : X m)) ∈ V ∧ d • F θ 3 w x ∈ V ∧
        g (U x) = v (d • F θ 3 w x) ∧
        (36 < radiusSq x → g (U x) = f (U x))) ∧
      (∀ p, p ∉ U '' disk m → g p = f p) ∧
      a ≠ b ∧ f a ≠ f b ∧
      ∀ p q, DoublePair g p q ↔ DoublePair f p q ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a)

/-- An isolated embedded sheet in flattening coordinates is precisely
the horizontal slice with one preimage per point. V can be shrunk
arbitrarily. Either choice works for every section on its disk.
Signs are relative to the ambient chart orientation. -/
def localKinkType : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 ≤ m → ∀ {M : Type u} {N : Type v}
    (f : M → N) (u : X m → M) (v : X m × X m → N)
    (V : Set (X m × X m)), V ∈ 𝓝 0 → Set.InjOn v V →
    (∀ z ∈ V, ∀ p, f p = v z ↔ z.2 = 0 ∧ p = u z.1) →
    0 < rootSq ∧ rootSq < 1 ∧
    ∃ (θ : ℝ → ℝ) (w : X m), Cutoff θ ∧
      insertion f u v V θ 1 ∧ insertion f u v V θ w ∧
      crossing θ 3 (1 : X m) ∈ ({-1, 1} : Set ℝ) ∧
      crossing θ 3 w = -crossing θ 3 (1 : X m) ∧
      (Even m → ∀ t : ℝ, t^2 = rootSq →
        indexE θ 3 (1 : X m) (axis m t) = 1 ∧ indexE θ 3 w (axis m t) = -1)
end JointTopology.Kink

namespace JointTopology.Kink
open DoubleData Filter Set
open scoped Topology ContDiff
universe u v

/-- Boundaryless smooth atlas, with charts directed from coordinates to points.
Only local data are needed, so no maximality or countability is required. -/
structure SmoothAtlas (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] where
  charts : Set (OpenPartialHomeomorph E M)
  cover : ∀ p, ∃ e ∈ charts, p ∈ e.target
  transition : ∀ e ∈ charts, ∀ c ∈ charts, ∀ x ∈ e.source, e x ∈ c.target →
    ContDiffAt ℝ ∞ (fun y => c.symm (e y)) x

variable {m : ℕ} [NeZero m] {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
abbrev Y (m : ℕ) := X m × X m

/-- Write the actual map in the two charts, both in units of d. -/
def written (e : OpenPartialHomeomorph (X m) M) (c : OpenPartialHomeomorph (Y m) N)
    (d : ℝ) (g : M → N) (x : X m) := d⁻¹ • c.symm (g (e (d • x)))

/-- Local chart criterion for smooth immersion. A common positive
change of units in the two coordinate spaces is allowed. -/
def immerses (A : SmoothAtlas (X m) M) (B : SmoothAtlas (Y m) N) (g : M → N) : Prop :=
  ∀ p, ∃ e ∈ A.charts, ∃ c ∈ B.charts, ∃ (d : ℝ) (x : X m),
    0 < d ∧ d • x ∈ e.source ∧ e (d • x) = p ∧
    (∀ᶠ y in 𝓝 x, g (e (d • y)) ∈ c.target) ∧
    ContDiffAt ℝ ∞ (written e c d g) x ∧ Function.Injective (fderiv ℝ (written e c d g) x)

/-- Tangent first, then the quotient derivative lifted in the fixed
complement. Nonzero determinants test the frame and transversality.
The germ condition identifies the quotient coordinates of the section. -/
def signedZero (G n : X m → Y m) (x : X m) (s : ℝ) : Prop :=
  ∃ h : X m → X m, ContDiffAt ℝ ∞ h x ∧ h x = 0 ∧
    (∀ᶠ y in 𝓝 x, basisDet G y ≠ 0 ∧
      (tangentRange G y).mkQ (n y) = (tangentRange G y).mkQ (liftQ (h y))) ∧
    let J : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j => fderiv ℝ h x (Pi.single j 1) i
    J.det ≠ 0 ∧ orderedSign (frame G x) (qFrame m * J) = s

/-- Sections are given by representatives in the rescaled ambient chart.
Only the normal component of the old representative needs to be smooth.
The output and collar equations are tested modulo the actual differential. -/
def normalChange (H G : X m → Y m) (s : ℝ) : Prop :=
  ∀ r : X m → Y m, (∀ x ∈ disk m, ContDiffAt ℝ ∞ (fun y => (r y).2) x ∧
      (tangentRange H x).mkQ (r x) ≠ 0) →
    ∃ n : X m → Y m, (∀ x ∈ disk m, ContDiffAt ℝ ∞ n x ∧
      (2500 < radiusSq x → H =ᶠ[𝓝 x] G ∧
        (tangentRange G x).mkQ (n x) = (tangentRange G x).mkQ (r x)) ∧
      ((tangentRange G x).mkQ (n x) = 0 ↔
        x = axis m (Real.sqrt rootSq) ∨ x = axis m (-Real.sqrt rootSq))) ∧
    ∀ t : ℝ, t^2 = rootSq → ∃ z, signedZero G n (axis m t) z ∧ (Even m → z = s)

/-- Signs in the orientation of the ambient chart. Reversing the chosen
ambient orientation reverses both. The two domain frames come from one
disk chart, so simultaneous reversal preserves the crossing sign. -/
def surgery (A : SmoothAtlas (X m) M) (B : SmoothAtlas (Y m) N)
    (f : M → N) (e : OpenPartialHomeomorph (X m) M)
    (c : OpenPartialHomeomorph (Y m) N) (V : Set (Y m)) (b s : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ g : M → N, immerses A B g ∧
    let U := fun x : X m => e (d • x)
    let G := written e c d g
    let i := axis m 1
    let j := axis m (-1)
    (∀ x ∈ disk m, d • x ∈ e.source ∧ g (U x) ∈ c '' V ∧
      (d • x, (0 : X m)) ∈ V ∧
      (written e c d f =ᶠ[𝓝 x] fun y => (y,0)) ∧
      (36 < radiusSq x → g =ᶠ[𝓝 (U x)] f)) ∧
    (∀ p, p ∉ U '' disk m → g =ᶠ[𝓝 p] f) ∧
    f (U i) ≠ f (U j) ∧ DoublePair g (U i) (U j) ∧
    (∀ p q, DoublePair g p q ↔ DoublePair f p q ∨
      (p = U i ∧ q = U j) ∨ (p = U j ∧ q = U i)) ∧
    (joinFrames (frame G i) (frame G j)).det ≠ 0 ∧
    orderedSign (frame G i) (frame G j) = b ∧
    normalChange (written e c d f) G s

/-- A single embedded sheet in its local normal form. The source chart
parametrizes the horizontal slice, and the fiber condition excludes all
other sheets. V is any sufficiently small open neighborhood. -/
def smoothKinkType : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 ≤ m → ∀ {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    (A : SmoothAtlas (X m) M) (B : SmoothAtlas (Y m) N) (f : M → N),
    immerses A B f → ∀ e ∈ A.charts, ∀ c ∈ B.charts, ∀ V : Set (Y m),
    IsOpen V → (0 : Y m) ∈ V → V ⊆ c.source →
    (∀ x : X m, (x,0) ∈ V → x ∈ e.source) →
    (∀ z ∈ V, ∀ p, f p = c z ↔ z.2 = 0 ∧ p = e z.1) →
    ∃ b ∈ ({-1,1} : Set ℝ), surgery A B f e c V b 1 ∧ surgery A B f e c V (-b) (-1)
end JointTopology.Kink
