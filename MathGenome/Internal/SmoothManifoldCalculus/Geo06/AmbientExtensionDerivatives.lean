import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.AmbientExtensionDerivatives
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real

namespace Geo06.AmbientExtensionDerivatives

open Set
open SmoothManifolds SmoothManifolds.ModelData
open Specs.Geo06.AmbientExtensionDerivatives
open scoped ContDiff

universe v

private theorem uniqueDiffOn_modelSet (n : ℕ) (kind : ModelKind) :
    UniqueDiffOn ℝ (modelSet n kind) := by
  cases kind with
  | euclidean => exact uniqueDiffOn_univ
  | halfSpace =>
    cases n with
    | zero => exact uniqueDiffOn_univ
    | succ n =>
      have heq : modelSet (n + 1) .halfSpace =
          Set.pi {Fin.last n} (fun _ : Fin (n + 1) => Set.Ici (0 : ℝ)) := by
        ext x
        simp [modelSet, halfSpaceSet]
      rw [heq]
      exact UniqueDiffOn.pi (fun _ _ => uniqueDiffOn_Ici 0)

theorem uniqueDiffOn_modelDomain_conditional : uniqueDiffOn_modelDomainType := by
  intro n kind s hs
  obtain ⟨W, hW, hImage⟩ := hs.image_val
  rw [hImage, inter_comm]
  exact (uniqueDiffOn_modelSet n kind).inter hW

theorem iteratedFDeriv_eq_of_model_extensions_conditional :
    iteratedFDeriv_eq_of_model_extensionsType.{v} := by
  intro n kind F _ _ r s hs U V hU hV f g hf hg hfg x hx hxU hxV k hk
  let T : Set (Euclidean n) := (Subtype.val '' s) ∩ U ∩ V
  have hT : UniqueDiffOn ℝ T :=
    ((uniqueDiffOn_modelDomain_conditional hs).inter hU).inter hV
  have hxT : x.val ∈ T := ⟨⟨mem_image_of_mem Subtype.val hx, hxU⟩, hxV⟩
  have hEq : EqOn f g T := by
    rintro _ ⟨⟨⟨y, hy, rfl⟩, hyU⟩, hyV⟩
    exact hfg y hy hyU hyV
  have hk' : (k : ℕ∞ω) ≤ r := by exact_mod_cast hk
  have hfAt : ContDiffAt ℝ k f x.val := (hf.contDiffAt (hU.mem_nhds hxU)).of_le hk'
  have hgAt : ContDiffAt ℝ k g x.val := (hg.contDiffAt (hV.mem_nhds hxV)).of_le hk'
  calc
    iteratedFDeriv ℝ k f x.val = iteratedFDerivWithin ℝ k f T x.val :=
      (iteratedFDerivWithin_eq_iteratedFDeriv hT hfAt hxT).symm
    _ = iteratedFDerivWithin ℝ k g T x.val := iteratedFDerivWithin_congr hEq hxT k
    _ = iteratedFDeriv ℝ k g x.val := iteratedFDerivWithin_eq_iteratedFDeriv hT hgAt hxT

end Geo06.AmbientExtensionDerivatives

universe v8_closure_306ead96f6e944a1_u0
theorem _root_.«Geo06».«AmbientExtensionDerivatives».«iteratedFDeriv_eq_of_model_extensions» : _root_.«Specs».«Geo06».«AmbientExtensionDerivatives».«iteratedFDeriv_eq_of_model_extensionsType».{v8_closure_306ead96f6e944a1_u0} :=
  @_root_.«Geo06».«AmbientExtensionDerivatives».«iteratedFDeriv_eq_of_model_extensions_conditional».{v8_closure_306ead96f6e944a1_u0}
theorem _root_.«Geo06».«AmbientExtensionDerivatives».«uniqueDiffOn_modelDomain» : _root_.«Specs».«Geo06».«AmbientExtensionDerivatives».«uniqueDiffOn_modelDomainType» :=
  @_root_.«Geo06».«AmbientExtensionDerivatives».«uniqueDiffOn_modelDomain_conditional»
