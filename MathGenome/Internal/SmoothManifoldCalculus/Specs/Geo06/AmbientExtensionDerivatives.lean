import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldModels

/-! The ambient extension assertion of GEO-06 C01.03. -/

namespace Specs.Geo06.AmbientExtensionDerivatives

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData

universe v

/-- A relatively open domain in either ordinary model supports unique derivatives. -/
def uniqueDiffOn_modelDomainType :=
  ∀ {n : ℕ} {kind : ModelKind} {s : Set (ModelSpace n kind)}, IsOpen s →
    UniqueDiffOn ℝ (Subtype.val '' s : Set (Euclidean n))

/-- Compare the ambient derivatives at a model point in both extension neighborhoods.
The natural order k includes zero and ranges over all finite orders when r = ⊤. -/
def iteratedFDeriv_eq_of_model_extensionsType :=
  ∀ {n : ℕ} {kind : ModelKind} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞} {s : Set (ModelSpace n kind)} (hs : IsOpen s)
    {U V : Set (Euclidean n)} (hU : IsOpen U) (hV : IsOpen V)
    {f g : Euclidean n → F} (hf : ContDiffOn ℝ r f U) (hg : ContDiffOn ℝ r g V)
    (hfg : ∀ y ∈ s, (y : Euclidean n) ∈ U → (y : Euclidean n) ∈ V → f y = g y)
    {x : ModelSpace n kind} (hx : x ∈ s) (hxU : (x : Euclidean n) ∈ U)
    (hxV : (x : Euclidean n) ∈ V) (k : ℕ) (hk : (k : ℕ∞) ≤ r),
    iteratedFDeriv ℝ k f (x : Euclidean n) = iteratedFDeriv ℝ k g (x : Euclidean n)

end Specs.Geo06.AmbientExtensionDerivatives
