import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDifferential
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
namespace Geo06.TangentDifferential

open SmoothManifolds (ModelKind SmoothManifold)
open SmoothManifolds.ModelData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData
open Specs.Geo06.TangentDifferential
open Specs.Geo06.TangentDerivations (mem_smoothGermAlgebra_iffType
  coordinate_tangent_modelType coordinate_tangent_model_of_compatible_chartType
  ChartGermExtension ChartChangeExtension)
open Filter Set
open scoped Topology

universe u

open private smoothGermPullback smoothGermPullback_rep differential_unique
  differential_exists_proof differential_id_proof differential_comp_proof
  differential_curve_proof differential_diffeomorph_proof
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

def differential_conditional : differentialType.{u} := @differentialValue.{u}

theorem differential_spec_conditional : differential_specType.{u} :=
  @SmoothManifolds.differential_spec.{u}

theorem differential_germ_formula_conditional (hmem : mem_smoothGermAlgebra_iffType.{u}) :
    differential_germ_formulaType.{u} := by
  intro n m a b M N _ _ S T f hf p h r hr
  let k := smoothGermPullback hmem S T f hf p h
  have hk := (smoothGermPullback_rep hmem S T f hf p h r hr).symm
  exact ⟨k, hk, fun v => SmoothManifolds.differential_spec S T f hf p v h k r hr hk⟩

theorem differential_exists_conditional (hmem : mem_smoothGermAlgebra_iffType.{u}) :
    differential_existsType.{u} :=
  differential_exists_proof hmem

theorem differential_id_conditional : differential_idType.{u} :=
  differential_id_proof

theorem differential_comp_conditional (hmem : mem_smoothGermAlgebra_iffType.{u}) :
    differential_compType.{u} :=
  differential_comp_proof hmem

theorem differential_curve_conditional (hmem : mem_smoothGermAlgebra_iffType.{u}) :
    differential_curveType.{u} :=
  differential_curve_proof hmem

theorem differential_diffeomorph_conditional (hmem : mem_smoothGermAlgebra_iffType.{u}) :
    differential_diffeomorphType.{u} :=
  differential_diffeomorph_proof hmem

theorem differential_id_eq_conditional (hmem : mem_smoothGermAlgebra_iffType.{u}) :
    differential_id_eqType.{u} := by
  intro n a M _ S p
  have hf : IsSmoothMap S S id :=
    Geo06.ManifoldMaps.manifoldContDiff_id _ _ S.smoothStructure.property.1
  exact ⟨hf, differential_unique hmem S S id hf p _ _
    (SmoothManifolds.differential_spec S S id hf p) (differential_id_conditional S p)⟩

theorem differential_comp_eq_conditional (hmem : mem_smoothGermAlgebra_iffType.{u}) :
    differential_comp_eqType.{u} := by
  intro n m l a b c M N Q _ _ _ S T U f g hf hg p
  have hgf : IsSmoothMap S U (g ∘ f) :=
    Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 f g hf hg
  exact ⟨hgf, differential_unique hmem S U (g ∘ f) hgf p _ _
    (SmoothManifolds.differential_spec S U (g ∘ f) hgf p)
    (differential_comp_conditional hmem S T U f g hf hg p _ _
      (SmoothManifolds.differential_spec S T f hf p)
      (SmoothManifolds.differential_spec T U g hg (f p)))⟩

/-- Evaluate the differential on each target coordinate germ. Its pullback
is represented by the corresponding component of the ambient map. -/
private theorem jacobian_in_coordinates
    (hmem : mem_smoothGermAlgebra_iffType.{u})
    {n m : ℕ} {a b a' b' : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {f : M → N} (hf : IsSmoothMap S T f) {p : M}
    {L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p)} (hL : IsDifferential S T f p L)
    {e : ModelChart n a' M} {d : ModelChart m b' N}
    {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n}
    {F : TangentSpace T (f p) ≃ₗ[ℝ] Euclidean m}
    (hE : ∀ (w : Euclidean n) (k : SmoothGerm S p) (G : Euclidean n → ℝ),
      ChartGermExtension S p e k G → (E.symm w).val k = fderiv ℝ G (e p).val w)
    {ys : Fin m → SmoothGerm T (f p)}
    (hys : ∀ j, (ys j).val = Germ.ofFun (fun q => (d q).val j))
    (hF : ∀ w j, F w j = w.val (ys j))
    {V : Set (Euclidean n)} {H : Euclidean n → Euclidean m}
    (hV : IsOpen V) (hpV : (e p).val ∈ V) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H V)
    (heH : (fun q => H (e q).val) =ᶠ[𝓝 p] (fun q => (d (f q)).val))
    (v : TangentSpace S p) : F (L v) = fderiv ℝ H (e p).val (E v) := by
  have hHd : DifferentiableAt ℝ H (e p).val :=
    (hH.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
  ext j
  let r : N → ℝ := fun q => (d q).val j
  let k := smoothGermPullback hmem S T f hf p (ys j)
  have hk : Germ.ofFun (r ∘ f) = k.val :=
    (smoothGermPullback_rep hmem S T f hf p (ys j) r (hys j).symm).symm
  have hkH : ChartGermExtension S p e k (fun z => H z j) :=
    ⟨⟨V, hV, hpV, (contDiffOn_pi.mp hH) j⟩,
      (Germ.coe_eq.mpr (heH.mono (fun _ hy => congrFun hy j))).trans hk⟩
  calc
    F (L v) j = (L v).val (ys j) := hF _ _
    _ = v.val k := hL v (ys j) k r (hys j).symm hk
    _ = fderiv ℝ (fun z => H z j) (e p).val (E v) := by
      simpa only [E.symm_apply_apply] using hE (E v) k _ hkH
    _ = (fderiv ℝ H (e p).val (E v)) j := by
      rw [fderiv_apply hHd]
      rfl

theorem differential_jacobian_conditional (hmem : mem_smoothGermAlgebra_iffType.{u})
    (hcoord : coordinate_tangent_modelType.{u}) : differential_jacobianType.{u} := by
  intro n m a b M N _ _ S T f hf p L hL e d he _ hp _ E F hE hF V H hV hpV hH heH v
  obtain ⟨xs, _, ES, hxs, hES, _, hformula⟩ := hcoord S p e he hp
  obtain ⟨zs, hzs, hEz⟩ := hE
  obtain ⟨ys, hys, hFy⟩ := hF
  have hEeq : E = ES := by
    ext w i
    rw [hEz, hES, show zs i = xs i from Subtype.ext ((hzs i).trans (hxs i).symm)]
  subst E
  exact jacobian_in_coordinates hmem hf hL hformula hys hFy hV hpV hH heH v

/-- A chart-change extension is a coordinate extension even when the two
charts use different model kinds. -/
private theorem chartChange_localExtension
    {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {p : M}
    {e : ModelChart n a M} {d : ModelChart n b M} {H : Euclidean n → Euclidean n}
    (h : ChartChangeExtension p e d H) :
    LocalCoordinateExtension (⊤ : ℕ∞) (fun q => (e q).val) (fun q => (d q).val) p := by
  obtain ⟨⟨V, hV, hpV, hH⟩, heH⟩ := h
  exact ⟨V, hV, hpV, H, hH, heH⟩

theorem differential_jacobian_of_compatible_charts_conditional
    (hmem : mem_smoothGermAlgebra_iffType.{u})
    (hcoord : coordinate_tangent_model_of_compatible_chartType.{u}) :
    differential_jacobian_of_compatible_chartsType.{u} := by
  intro n m a b a' b' M N _ _ S T f hf p e d he hd
  obtain ⟨xs, _, E, hxs, hE, _, hformula⟩ := hcoord S p e he
  obtain ⟨ys, _, F, hys, hF, _, _⟩ := hcoord T (f p) d hd
  refine ⟨?_, xs, ys, E, F, hxs, hys, hE, hF, ?_⟩
  · obtain ⟨_, e₀, he₀, hpe₀, ⟨_, he_to_e₀⟩, _⟩ := he
    obtain ⟨_, d₀, hd₀, hfpd₀, _, ⟨_, hd₀_to_d⟩⟩ := hd
    have hmid := (hf p).2 e₀ he₀ d₀ hd₀ hpe₀ hfpd₀
    have hright := SmoothManifolds.LocalCoordinateExtension.precomp
      (chartChange_localExtension hd₀_to_d) (hf p).1 rfl
    exact SmoothManifolds.LocalCoordinateExtension.comp hright
      (SmoothManifolds.LocalCoordinateExtension.comp hmid (chartChange_localExtension he_to_e₀))
  · intro V H hV hpV hH heH v
    exact jacobian_in_coordinates hmem hf (SmoothManifolds.differential_spec S T f hf p)
      hformula hys hF hV hpV hH heH v

end Geo06.TangentDifferential

universe v8_closure_0029d4910c593bbb_u0
def _root_.«Geo06».«TangentDifferential».«differential» : _root_.«Specs».«Geo06».«TangentDifferential».«differentialType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_conditional».{v8_closure_0029d4910c593bbb_u0}
theorem _root_.«Geo06».«TangentDifferential».«differential_comp» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_compType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_comp_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_comp_eq» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_comp_eqType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_comp_eq_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_curve» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_curveType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_curve_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_diffeomorph» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_diffeomorphType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_diffeomorph_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_exists» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_existsType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_exists_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_germ_formula» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_germ_formulaType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_germ_formula_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_id» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_idType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_id_conditional».{v8_closure_0029d4910c593bbb_u0}
theorem _root_.«Geo06».«TangentDifferential».«differential_id_eq» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_id_eqType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_id_eq_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_jacobian» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_jacobianType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_jacobian_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0}) (@_root_.«Geo06».«TangentDerivations».«coordinate_tangent_model».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_jacobian_of_compatible_charts» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_jacobian_of_compatible_chartsType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_jacobian_of_compatible_charts_conditional».{v8_closure_0029d4910c593bbb_u0} (@_root_.«Geo06».«TangentDerivations».«mem_smoothGermAlgebra_iff».{v8_closure_0029d4910c593bbb_u0}) (@_root_.«Geo06».«TangentDerivations».«coordinate_tangent_model_of_compatible_chart».{v8_closure_0029d4910c593bbb_u0})
theorem _root_.«Geo06».«TangentDifferential».«differential_spec» : _root_.«Specs».«Geo06».«TangentDifferential».«differential_specType».{v8_closure_0029d4910c593bbb_u0} :=
  @_root_.«Geo06».«TangentDifferential».«differential_spec_conditional».{v8_closure_0029d4910c593bbb_u0}
