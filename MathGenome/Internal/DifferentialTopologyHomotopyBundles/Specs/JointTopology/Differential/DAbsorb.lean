import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

noncomputable section
namespace JointTopology.Absorption
open HandleData SmoothManifolds SmoothManifolds.MapData Set Filter Topology
universe u
variable {n : ℕ}

abbrev Germ (X Y : Body.{u} n) (f : X.X → Y.X) (x : X.X) :=
  ManifoldContDiffAt (⊤ : ℕ∞) X.smooth.smoothStructure.val Y.smooth.smoothStructure.val f x

def Scalar (X : Body.{u} n) (t : X.X → ℝ) (x : X.X) : Prop :=
  ∀ c ∈ X.smooth.smoothStructure.val, x ∈ c.source →
    ∃ U, IsOpen U ∧ (c x).val ∈ U ∧
      ∃ T : ModelData.Euclidean n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) T U ∧
        (fun y => T (c y).val) =ᶠ[𝓝 x] t

variable (B : Closed.{u} (n-1)) (W Y : Body.{u} n)

def BaseGerm (X : Body.{u} n) (b : X.X → B.X) (x : X.X) :=
  ManifoldContDiffAt (⊤ : ℕ∞) X.smooth.smoothStructure.val B.smooth.smoothStructure.val b x

/-- Open collar in signed height coordinates. Smoothness in both directions
is expressed by the local product test for maps into the patch. Values of j
outside the indicated intervals are unused. -/
structure Patch (d : ℝ) (top : B.X → ℝ) where
  j : B.X → ℝ → W.X
  inj : ∀ b t c s, t ∈ Ioc (-d) (top b) → s ∈ Ioc (-d) (top c) →
    j b t = j c s → b = c ∧ t = s
  face : ∀ b t, t ∈ Ioc (-d) (top b) → (j b t ∈ boundary W.smooth ↔ t = top b)
  test : ∀ (X : Body.{u} n) (f : X.X → W.X) (x : X.X),
    (∃ b t, t ∈ Ioc (-d) (top b) ∧ f x = j b t) →
    (Germ X W f x ↔ ∃ (b : X.X → B.X) (t : X.X → ℝ),
      BaseGerm B X b x ∧ Scalar X t x ∧
      ∀ᶠ y in 𝓝 x, t y ∈ Ioc (-d) (top (b y)) ∧ f y = j (b y) (t y))

/-- Signed collar gluing. U is the unchanged open part overlapping the
deep end of the collar. The inclusion is a smooth identification there. -/
structure Extension where
  d : ℝ
  pos : 0 < d
  len : B.X → ℝ
  nonneg : ∀ b, 0 ≤ len b
  smooth : ∀ (X : Body.{u} n) (b : X.X → B.X) x, BaseGerm B X b x → Scalar X (len ∘ b) x
  inner : Patch B W d (fun _ => 0)
  full : Patch B Y d len
  old : W.X → Y.X
  injective : Function.Injective old
  glue : ∀ b t, t ∈ Ioc (-d) 0 → old (inner.j b t) = full.j b t
  U : Set W.X
  opened : IsOpen U
  imageOpen : IsOpen (old '' U)
  unchanged : ∀ (X : Body.{u} n) (f : X.X → W.X) x, f x ∈ U →
    (Germ X W f x ↔ Germ X Y (old ∘ f) x)
  deep : ∀ b t, t ∈ Ioc (-d) 0 → (inner.j b t ∈ U ↔ t < -d/2)
  overlap : ∀ b t, t ∈ Ioc (-d) (len b) → full.j b t ∈ old '' U → t < -d/2
  cover : ∀ x, x ∈ U ∨ ∃ b t, t ∈ Ioc (-d) 0 ∧ x = inner.j b t
  enlarged : ∀ y, y ∈ old '' U ∨ ∃ b t, t ∈ Ioc (-d) (len b) ∧ y = full.j b t

def absorbType : Prop :=
  ∀ {n : ℕ} (B : Closed.{u} (n-1)) (W Y : Body.{u} n) (E : Extension B W Y),
    ∃ (f : W.X → Y.X) (ρ : ℝ → ℝ), IsDiffeomorphism W.smooth Y.smooth f ∧
      EqOn f E.old E.U ∧ ContDiff ℝ (⊤ : ℕ∞) ρ ∧ Monotone ρ ∧
      (∀ t, t ≤ -E.d/2 → ρ t = 0) ∧ (∀ t, -E.d/4 ≤ t → ρ t = 1) ∧
      ∀ b, StrictMono (fun t => t + E.len b * ρ t) ∧
        ∀ t ∈ Ioc (-E.d) 0, f (E.inner.j b t) = E.full.j b (t + E.len b * ρ t)
end JointTopology.Absorption
