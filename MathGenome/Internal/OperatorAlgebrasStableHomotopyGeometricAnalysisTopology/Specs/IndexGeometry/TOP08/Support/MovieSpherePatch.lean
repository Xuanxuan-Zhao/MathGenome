import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieInsertion

noncomputable section
open scoped ContDiff InnerProductSpace Topology
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieSpherePatchSpec
open CoreMovieSpec JointTopology.Homotopy
variable {k : ℕ}

abbrev Spatial (k : ℕ) := CoreSpec.E (k-1) × ℝ
abbrev Sheet (k : ℕ) := CoreSpec.E (k-1) × Col k

def flat (v : Col k) : Spatial k →L[ℝ] Sheet k :=
  (ContinuousLinearMap.fst ℝ (CoreSpec.E (k-1)) ℝ).prod
    ((ContinuousLinearMap.snd ℝ _ ℝ).smulRight v)

def EndZone (δ : ℝ) : Set Time := {s | s.val ≤ δ ∨ 1-δ ≤ s.val}

abbrev SheetOp (k : ℕ) := {f : Spatial k →L[ℝ] Sheet k // Function.Injective f}

def sheetBase (k : ℕ) : SheetOp k :=
  ⟨flat (axis k), by
    intro x y e
    have h := congrArg (fun z : Sheet k => z.2.1) e
    change x.2 * 1 = y.2 * 1 at h
    exact Prod.ext (congrArg (fun z : Sheet k => z.1) e) (by simpa using h)⟩

abbrev Patch (k : ℕ) := ℝ → Spatial k → Sheet k

def Euclidean (k : ℕ) : Prop :=
  ∀ {ε δ R : ℝ}, 0 < ε → 0 < δ → ε ≤ R →
  ∀ (D : C(Time × Spatial k,SheetOp k)),
    (∀ s x, R ≤ ‖x‖ → D (s,x) = sheetBase k) →
    (∀ s x, s ∈ EndZone δ → D (s,x) = sheetBase k) →
    ∃ (a : ℝ) (p : Patch k) (H : C(Time × Time × Spatial k,SheetOp k)),
      0 < a ∧ a ≤ δ ∧ a ≤ 1/4 ∧
      ContDiff ℝ ∞ (Function.uncurry p) ∧
      (∀ s x, ‖p s x - flat (axis k) x‖ < ε) ∧
      (∀ s x, 3*ε/4 < ‖x‖ → p s x = flat (axis k) x) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ s, s ≤ d ∨ 1-d ≤ s → p s = flat (axis k)) ∧
      (∀ s x, Function.Injective (fderiv ℝ (p s) x)) ∧
      (∀ s x, H (1,s,x) = sheetBase k) ∧
      (∀ t s x, R ≤ ‖x‖ ∨ s ∈ EndZone (a/2) → H (t,s,x) = sheetBase k) ∧
      (∀ (s : Time) x, s.val ≤ a → (H (0,s,x)).val = fderiv ℝ (p (2*s.val/a-1)) x) ∧
      ∀ (s : Time) x, a ≤ s.val → H (0,s,x) = D (s,x)

def PatchData (k : ℕ) (δ : ℝ) (D : C(Time × S k,N k →L[ℝ] T k)) : Prop :=
  ∃ (a b c : ℝ) (h : ℝ × N k → T k) (G : C(Time × Time × S k,T k))
      (J : C(Time × Time × S k,N k →L[ℝ] T k)),
    0 < b ∧ b < a ∧ a ≤ δ ∧ a ≤ 1/4 ∧ 0 < c ∧ c < a-b ∧
    (∀ (s : Time) (y : S k), ContDiffAt ℝ ∞ h (s.val,y.val)) ∧
    (∀ (s : Time) (y : S k), s.val ≤ b ∨ a-c ≤ s.val → h (s.val,y.val) = pt y) ∧
    (∀ t s y, ‖(G (t,s,y)).1‖ = 1 ∧ ‖(G (t,s,y)).2‖ ≤ 1) ∧
    (∀ s y, G (0,s,y) = pt y) ∧
    (∀ s y, G (1,s,y) = h (s.val,y.val)) ∧
    (∀ t s y, s.val ≤ b ∨ a ≤ s.val → G (t,s,y) = pt y) ∧
    (∀ t s y u, inner ℝ (G (t,s,y)).1 (J (t,s,y) u).1 = 0) ∧
    (∀ t s y u, inner ℝ y.val u = 0 → J (t,s,y) u = 0 → u = 0) ∧
    (∀ s y u, J (0,s,y) u = (u - inner ℝ y.val u • y.val,0)) ∧
    (∀ t s y u, s.val ≤ b ∨ 1-b ≤ s.val → J (t,s,y) u = (u - inner ℝ y.val u • y.val,0)) ∧
    (∀ s y u, inner ℝ y.val u = 0 → s.val ≤ a →
      J (1,s,y) u = fderiv ℝ h (s.val,y.val) (0,u)) ∧
    ∀ s y u, inner ℝ y.val u = 0 → a ≤ s.val → J (1,s,y) u = D (s,y) u

def spherePatch : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → Euclidean k → ∀ {δ : ℝ}, 0 < δ →
  ∀ (p : S k) (K : C(Time × Time × S k,N k →L[ℝ] T k)),
    (∀ t s y u, inner ℝ y.val (K (t,s,y) u).1 = 0) →
    (∀ t s y u, inner ℝ y.val u = 0 → K (t,s,y) u = 0 → u = 0) →
    (∀ t s, s ∈ EndZone δ → ∀ y u, K (t,s,y) u = (u - inner ℝ y.val u • y.val,0)) →
    (∀ᶠ y in 𝓝 p, ∀ s u, K (1,s,y) u = (u - inner ℝ y.val u • y.val,0)) →
    PatchData k δ ⟨fun z => K (0,z), K.continuous.comp (continuous_const.prodMk continuous_id)⟩

end IndexGeometry.TOP08.MovieSpherePatchSpec
