import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDComplex

noncomputable section
namespace IndexGeometry.GEO12.ASD
open Geometry Gauge
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r}

def hermitianExtension {A : Type} (p : A → A → ℝ) (z w : A × A) : ℂ :=
  ↑(p z.1 w.1 + p z.2 w.2) + Complex.I * ↑(p z.2 w.1 - p z.1 w.2)

structure Doubling (A C : Type) [AddCommGroup A] [Module ℝ A]
    [AddCommGroup C] [Module ℂ C] where
  equiv : (A × A) ≃+ C
  scale : ∀ (t : ℝ) z, equiv (t • z) = (t : ℂ) • equiv z
  rotate : ∀ a b, equiv (-b,a) = Complex.I • equiv (a,b)

def Stable (S : Submodule ℝ (Loc M r k)) :=
  ∀ f : M → ℝ, ScalarOn M Set.univ f → ∀ u : S, (fun a x => f x • u.val a x) ∈ S

def mulSection {S : Submodule ℝ (Loc M r k)} (h : Stable S) (f : M → ℝ)
    (hf : ScalarOn M Set.univ f) (u : S) : S := ⟨_, h f hf u⟩

def diagPair (g : RiemannianMetric M) (G : StructureGroup r)
    {S : Submodule ℝ (Loc M r k)} (x : M) (u v : S) :=
  formPair g (fun a b => G.inner a b) (u.val x) (v.val x) x

structure BundleModels (P : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
    (W : Submodule ℝ (Loc M r 2)) where
  E : SmoothBundle M ℂ
  F : SmoothBundle M ℂ
  e : Doubling V E.sections
  j : Doubling (U × W) F.sections
  Ux : ∀ x : M, Submodule ℝ (FormAt x (Mat r) 0)
  Vx : ∀ x : M, Submodule ℝ (FormAt x (Mat r) 1)
  Wx : ∀ x : M, Submodule ℝ (FormAt x (Mat r) 2)
  fiberU : ∀ x, Fiber (Ux x) G
  fiberV : ∀ x, Fiber (Vx x) G
  fiberW : ∀ x b, b ∈ Wx x ↔ (∀ v, b v ∈ G.lie) ∧ SD g o dim b
  ex : ∀ x, Doubling (Vx x) (E.fiber x)
  jx : ∀ x, Doubling (Ux x × Wx x) (F.fiber x)
  evalU : ∀ (x : M) (u : U), u.val x x ∈ Ux x
  evalV : ∀ (x : M) (v : V), v.val x x ∈ Vx x
  evalW : ∀ (x : M) (w : W), w.val x x ∈ Wx x
  evalE : ∀ x a b, (e.equiv (a,b)).val x =
    (ex x).equiv (⟨_,evalV x a⟩,⟨_,evalV x b⟩)
  evalF : ∀ x a b c d, (j.equiv ((a,b),(c,d))).val x =
    (jx x).equiv ((⟨_,evalU x a⟩,⟨_,evalW x b⟩),(⟨_,evalU x c⟩,⟨_,evalW x d⟩))
  stableU : Stable U
  stableV : Stable V
  stableW : Stable W
  mulE : ∀ f hf a b x,
    (e.equiv (mulSection stableV f hf a, mulSection stableV f hf b)).val x =
      (f x : ℂ) • (e.equiv (a,b)).val x
  mulF : ∀ f hf a b c d x,
    (j.equiv ((mulSection stableU f hf a, mulSection stableW f hf b),
      (mulSection stableU f hf c, mulSection stableW f hf d))).val x =
      (f x : ℂ) • (j.equiv ((a,b),(c,d))).val x
  hE : E.Metric
  hF : F.Metric
  metricE : ∀ x z w, hE.h x ((e.equiv z).val x) ((e.equiv w).val x) =
    hermitianExtension (diagPair g G x) z w
  metricF : ∀ x z w, hF.h x ((j.equiv z).val x) ((j.equiv w).val x) =
    hermitianExtension (fun a b => diagPair g G x a.1 b.1 + diagPair g G x a.2 b.2) z w
  continuousU : ∀ a b : U, Continuous (fun x => diagPair g G x a b)
  continuousV : ∀ a b : V, Continuous (fun x => diagPair g G x a b)
  continuousW : ∀ a b : W, Continuous (fun x => diagPair g G x a b)

def bundleModelsSpec : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (P : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
    (W : Submodule ℝ (Loc M r 2)), Sections P U → Sections P V → PlusSections P g o dim W →
    Nonempty (BundleModels P g o dim U V W)
end IndexGeometry.GEO12.ASD
