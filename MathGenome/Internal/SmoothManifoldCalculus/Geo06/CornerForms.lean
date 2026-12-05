import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerForms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerManifolds
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DifferentialForms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.CornerNaturality
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Batteries.Tactic.OpenPrivate

/-! Chart, tangent and pullback comparisons for corner exterior fields. -/
set_option autoImplicit false
noncomputable section

namespace Geo06.CornerForms

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.CovectorData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.CornerData
  _root_.SmoothManifolds.CornerProductData _root_.SmoothManifolds.CornerStokesData
  _root_.SmoothManifolds.CornerStokesResults _root_.SmoothManifolds.CornerProducts
  _root_.SmoothManifolds.CornerFaceOrientations
open Specs.Geo06.CornerManifolds (orthantDerivative transitionDerivative tangentFiber CornerChartAt)
open Specs.Geo06.CornerForms Set Filter
open scoped Topology
universe u v

variable {n m l k : ℕ} {M N P : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

def coordinateDerivative : coordinateDerivativeType.{u} := @coordinateDerivativeValue

private abbrev Covectors (n k : ℕ) := (Euclidean n) [⋀^Fin k]→L[ℝ] ℝ

private theorem continuous_alternating (a : (Euclidean n) [⋀^Fin k]→ₗ[ℝ] ℝ) :
    Continuous a := by
  classical
  let b := Pi.basisFun ℝ (Fin n)
  have heq (v : Fin k → Euclidean n) :
      a v = ∑ s : Fin k → Fin n, (∏ i, v i (s i)) * a (fun i => b (s i)) := by
    have hv : (fun i => ∑ j, b.repr (v i) j • b j) = v := funext fun i => b.sum_repr (v i)
    conv_lhs => rw [← hv]
    clear hv
    change a.toMultilinearMap (fun i => ∑ j, b.repr (v i) j • b j) = _
    rw [a.toMultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul, Pi.basisFun_repr, b]
    rfl
  rw [show (⇑a) = _ from funext heq]
  exact continuous_finsetSum _ fun s _ =>
    (continuous_finsetProd _ fun i _ => (continuous_apply (s i)).comp
      (continuous_apply i)).mul continuous_const

private def continuousEquiv (n k : ℕ) :
    Covectors n k ≃ₗ[ℝ] ((Euclidean n) [⋀^Fin k]→ₗ[ℝ] ℝ) :=
  LinearEquiv.ofBijective (ContinuousAlternatingMap.toAlternatingMapLinear (R := ℝ))
    ⟨ContinuousAlternatingMap.toAlternatingMap_injective, fun a =>
      ⟨{ a with cont := continuous_alternating a }, rfl⟩⟩

private def rawCoefficients (n k : ℕ) :
    Covectors n k ≃ₗ[ℝ] (Index n k → ℝ) :=
  ((continuousEquiv n k).trans exteriorPower.alternatingMapLinearEquiv).trans
    ((Pi.basisFun ℝ (Fin n)).exteriorPower k).dualBasis.equivFun

private theorem rawCoefficients_apply (a : Covectors n k) (I : Index n k) :
    rawCoefficients n k a I =
      a (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1) := by
  classical
  change (((Pi.basisFun ℝ (Fin n)).exteriorPower k).dualBasis.equivFun
    (exteriorPower.alternatingMapLinearEquiv a.toAlternatingMap)) I = _
  rw [Module.Basis.dualBasis_equivFun, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change a (fun j => (Pi.basisFun ℝ (Fin n)) (Set.powersetCard.ofFinEmbEquiv.symm I j)) = _
  simp only [Pi.basisFun_apply]

private def coefficientEquiv (n k : ℕ) :
    Covectors n k ≃L[ℝ] (Index n k → ℝ) := by
  let e := rawCoefficients n k
  letI : FiniteDimensional ℝ (Covectors n k) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  exact e.toContinuousLinearEquiv

private theorem coefficientEquiv_apply (a : Covectors n k) (I : Index n k) :
    coefficientEquiv n k a I =
      a (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1) :=
  rawCoefficients_apply a I

private theorem regular_congr {X : Type*} {F G : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} (L : Euclidean n ≃L[ℝ] Euclidean n) (K : F ≃L[ℝ] G)
    (s : ℕ∞) (x : X → Euclidean n) (a : X → F) :
    LocallyContDiffAlong s (L ∘ x) (K ∘ a) ↔ LocallyContDiffAlong s x a := by
  have forward (L' : Euclidean n ≃L[ℝ] Euclidean n) {F' G' : Type v}
      [NormedAddCommGroup F'] [NormedSpace ℝ F']
      [NormedAddCommGroup G'] [NormedSpace ℝ G']
      (K' : F' ≃L[ℝ] G') (a' : X → F') (x' : X → Euclidean n) :
      LocallyContDiffAlong s x' a' → LocallyContDiffAlong s (L' ∘ x') (K' ∘ a') := by
    intro h p
    obtain ⟨U, hU, hpU, F, hF, he⟩ := h p
    refine ⟨L'.symm ⁻¹' U, hU.preimage L'.symm.continuous, ?_,
      K' ∘ F ∘ L'.symm, ?_, ?_⟩
    · simpa using hpU
    · exact K'.contDiff.comp_contDiffOn
        (hF.comp L'.symm.contDiff.contDiffOn (fun _ h => h))
    · intro q hq
      change L'.symm (L' (x' q)) ∈ U at hq
      rw [L'.symm_apply_apply] at hq
      simp only [Function.comp_apply, L'.symm_apply_apply, he q hq]
  refine ⟨fun h => ?_, forward L K a x⟩
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    forward L.symm K.symm (K ∘ a) (L ∘ x) h

theorem continuous_coefficients : continuous_coefficientsType.{u} := by
  intro n M _ S k a
  constructor
  · intro h c hc
    have h' : Continuous (coefficientEquiv n k ∘ a.field c hc) := by
      apply continuous_pi
      intro I
      simpa only [Function.comp_def, coefficientEquiv_apply] using h c hc I
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      (coefficientEquiv n k).symm.continuous.comp h'
  · intro h c hc I
    simpa only [Function.comp_def, coefficientEquiv_apply] using
      (continuous_apply I).comp ((coefficientEquiv n k).continuous.comp (h c hc))

theorem regular_coefficients : regular_coefficientsType.{u} := by
  intro n M _ S k s a
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  have heq : (fun p : c.2.source => coefficientEquiv n k (a.field c hc p)) =
      (fun p I => a.field c hc p
        (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1)) :=
    funext fun p => funext fun I => coefficientEquiv_apply _ I
  rw [← heq]
  simpa only [Function.comp_def, ContinuousLinearEquiv.refl_apply] using
    (regular_congr (ContinuousLinearEquiv.refl ℝ (Euclidean n))
      (coefficientEquiv n k) s (fun p : c.2.source => (c.2 p.val).val) (a.field c hc)).symm

private theorem form_ext {S : CornerManifold n M} {a b : Form S k}
    (h : ∀ c hc p, a.field c hc p = b.field c hc p) : a = b := by
  have hh : a.field = b.field := funext fun c => funext fun hc => funext fun p => h c hc p
  cases a
  cases b
  cases hh
  rfl

private theorem transition_eq (c d : CornerChart n M) (p : M)
    (hp : p ∈ c.2.source) (hq : p ∈ d.2.source)
    (H : OrthantExtension (c.2.symm.trans d.2).source (c.2.symm.trans d.2) (c.2 p)) :
    transitionDerivative c d p = fderiv ℝ H.map (c.2 p).val := by
  unfold transitionDerivative
  dsimp only
  apply Geo06.CornerManifolds.orthantDerivative_eq_fderiv (c.2.symm.trans d.2).open_source
  · refine ⟨c.2.map_source hp, ?_⟩
    change c.2.symm (c.2 p) ∈ d.2.source
    rwa [c.2.left_inv hp]
  · exact H.isOpen_domain
  · exact H.mem_domain
  · exact (H.smooth.contDiffAt (H.isOpen_domain.mem_nhds H.mem_domain)).differentiableAt
      (by simp)
  · exact H.agrees

private def tangentCoords (S : CornerManifold n M) (p : M) (c : CornerChartAt S.atlas p) :
    ↥(tangentFiber S.atlas p) ≃ₗ[ℝ] Euclidean n :=
  ((Geo06.CornerManifolds.tangentFiber_coordinates (r := (⊤ : ℕ∞))
     (by simp) S.maximal.1 p).2 c).choose

private theorem tangentCoords_apply (S : CornerManifold n M) (p : M)
    (c : CornerChartAt S.atlas p) (v : ↥(tangentFiber S.atlas p)) :
    tangentCoords S p c v = v.val c :=
  ((Geo06.CornerManifolds.tangentFiber_coordinates (r := (⊤ : ℕ∞))
     (by simp) S.maximal.1 p).2 c).choose_spec.1 v

theorem tangent_field : tangent_fieldType.{u} := by
  intro n M _ S k
  classical
  have cover : ∀ p, Nonempty (CornerChartAt S.atlas p) := fun p => by
    obtain ⟨c, hc, hp⟩ := S.maximal.1.1 p
    exact ⟨⟨c,hc,hp⟩⟩
  let anchor (p : M) := Classical.choice (cover p)
  constructor
  · intro a
    let η : TangentField S k := fun p =>
      (a.field (anchor p).val (anchor p).property.1 ⟨p,(anchor p).property.2⟩).toAlternatingMap
        |>.compLinearMap (tangentCoords S p (anchor p)).toLinearMap
    have he : EvaluatesAs a η := by
      intro p c v
      let d := anchor p
      let H := cornerTransitionExtension d.val c.val
        (S.maximal.1.2 _ d.property.1 _ c.property.1) p d.property.2 c.property.2
      change a.field d.val d.property.1 ⟨p,d.property.2⟩
        (fun i => tangentCoords S p d (v i)) = _
      rw [a.compatible _ _ d.property.1 c.property.1 p d.property.2 c.property.2 H]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1
      funext i
      rw [Function.comp_apply, tangentCoords_apply, ← transition_eq _ _ _ d.property.2 c.property.2 H]
      exact (v i).property d c
    exact ⟨η, he, fun θ hθ => funext fun p => AlternatingMap.ext fun v =>
      (hθ p (anchor p) v).trans (he p (anchor p) v).symm⟩
  · intro η
    let field : ChartField S k := fun c hc p =>
      (continuousEquiv n k).symm ((η p.val).compLinearMap
        (tangentCoords S p.val ⟨c,hc,p.property⟩).symm.toLinearMap)
    have eval (c : CornerChart n M) (hc : c ∈ S.atlas) (p : c.2.source)
        (w : Fin k → Euclidean n) :
        field c hc p w = η p.val (fun i => (tangentCoords S p.val ⟨c,hc,p.property⟩).symm (w i)) := by
      change (continuousEquiv n k ((continuousEquiv n k).symm _)) w = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    let a : Form S k := ⟨field, by
      intro c d hc hd p hp hq H
      ext w
      change field c hc ⟨p,hp⟩ w = field d hd ⟨p,hq⟩
        (fun i => fderiv ℝ H.map (c.2 p).val (w i))
      rw [eval c hc, eval d hd, ← transition_eq _ _ _ hp hq H]
      congr 1
      funext i
      apply (tangentCoords S p ⟨d,hd,hq⟩).injective
      rw [LinearEquiv.apply_symm_apply, tangentCoords_apply]
      have hv := ((tangentCoords S p ⟨c,hc,hp⟩).symm (w i)).property
        (⟨c,hc,hp⟩ : CornerChartAt S.atlas p) (⟨d,hd,hq⟩ : CornerChartAt S.atlas p)
      rw [← tangentCoords_apply S p ⟨c,hc,hp⟩, LinearEquiv.apply_symm_apply] at hv
      exact hv.symm⟩
    have he : EvaluatesAs a η := by
      intro p c v
      change _ = field c.val c.property.1 ⟨p,c.property.2⟩ _
      rw [eval c.val c.property.1]
      congr 1
      funext i
      rw [← tangentCoords_apply, LinearEquiv.symm_apply_apply]
    refine ⟨a, he, fun b hb => form_ext fun c hc p => ?_⟩
    ext w
    let e := tangentCoords S p.val ⟨c,hc,p.property⟩
    let v (i : Fin k) := e.symm (w i)
    have hv : (fun i => (v i).val (⟨c,hc,p.property⟩ : CornerChartAt S.atlas p.val)) = w := by
      funext i
      rw [← tangentCoords_apply]
      exact e.apply_symm_apply _
    exact (congrArg (b.field c hc p) hv).symm.trans
      ((hb p.val ⟨c,hc,p.property⟩ v).symm.trans
        ((he p.val ⟨c,hc,p.property⟩ v).trans (congrArg (a.field c hc p) hv)))


section CoordinateMaps

private theorem mem_mapDomain {f : M → N} {c : CornerChart n M} {d : CornerChart m N}
    {p : M} (hp : p ∈ c.2.source) (hq : f p ∈ d.2.source) :
    c.2 p ∈ mapDomain f c d :=
  ⟨c.2.map_source hp, by simpa only [c.2.left_inv hp] using hq⟩

private theorem isOpen_mapDomain {f : M → N} (hf : Continuous f) (c : CornerChart n M)
    (d : CornerChart m N) : IsOpen (mapDomain f c d) :=
  (hf.comp_continuousOn c.2.symm.continuousOn).isOpen_inter_preimage c.2.open_target d.2.open_source

/-- A coordinate expression represented on a neighborhood in the base. -/
private abbrev Expression (s : ℕ∞) (f : M → N) (c : CornerChart n M)
    (d : CornerChart m N) (p : M) :=
  LocalCoordinateExtension s (fun q => (c.2 q).val) (fun q => (d.2 (f q)).val) p

private theorem expression_of_orthant {s : ℕ∞} {f : M → N}
    {c : CornerChart n M} {d : CornerChart m N} {p : M}
    (hp : p ∈ c.2.source) (hq : f p ∈ d.2.source) (hf : Continuous f)
    (h : OrthantMapContDiffOn s (mapDomain f c d) (fun x => d.2 (f (c.2.symm x)))) :
    Expression s f c d p := by
  obtain ⟨U, hU, hx, F, hF, he⟩ := h ⟨c.2 p, mem_mapDomain hp hq⟩
  refine ⟨U, hU, hx, F, hF, ?_⟩
  have hcoord := (continuous_subtype_val.continuousAt.comp (c.2.continuousAt hp)).eventually
    (hU.mem_nhds hx)
  have htarget := hf.continuousAt.eventually (d.2.open_source.mem_nhds hq)
  filter_upwards [c.2.open_source.mem_nhds hp, htarget, hcoord] with q hqc hqd hqU
  simpa only [c.2.left_inv hqc] using he ⟨c.2 q, mem_mapDomain hqc hqd⟩ hqU

private theorem expression_localize {f : M → N} {c : CornerChart n M}
    {d : CornerChart m N} {p : M} (hp : p ∈ c.2.source)
    {F : Euclidean n → Euclidean m}
    (he : (fun q => F (c.2 q).val) =ᶠ[𝓝 p] (fun q => (d.2 (f q)).val)) :
    ∃ W : Set (Euclidean n), IsOpen W ∧ (c.2 p).val ∈ W ∧
      ∀ x : Orthant n c.1, x ∈ c.2.target → x.val ∈ W →
        F x.val = (d.2 (f (c.2.symm x))).val := by
  have hct := c.2.map_source hp
  have hev := (c.2.symm.continuousAt hct).eventually
    (by simpa only [c.2.left_inv hp] using he.eventually :
      ∀ᶠ q in 𝓝 (c.2.symm (c.2 p)), F (c.2 q).val = (d.2 (f q)).val)
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hev
  obtain ⟨W, hW, hWO⟩ := isOpen_induced_iff.mp hO
  refine ⟨W, hW, ?_, ?_⟩
  · change c.2 p ∈ Subtype.val ⁻¹' W
    rwa [hWO]
  · intro x hxt hxW
    have hxO' : x ∈ O := by rw [← hWO]; exact hxW
    have heq := hOsub hxO'
    change F (c.2 (c.2.symm x)).val = _ at heq
    simpa only [c.2.right_inv hxt] using heq

private theorem orthant_of_expression {s : ℕ∞} {f : M → N}
    {c : CornerChart n M} {d : CornerChart m N}
    (h : ∀ p ∈ c.2.source, f p ∈ d.2.source → Expression s f c d p) :
    OrthantMapContDiffOn s (mapDomain f c d) (fun x => d.2 (f (c.2.symm x))) := by
  intro x
  have hx := x.property
  have ht : x.val ∈ c.2.target := hx.1
  obtain ⟨U, hU, hpt, F, hF, he⟩ := h (c.2.symm x.val) (c.2.map_target ht) hx.2
  obtain ⟨W,hW,hpW,heW⟩ := expression_localize (c.2.map_target ht) he
  dsimp only at hpt
  rw [c.2.right_inv ht] at hpt hpW
  exact ⟨U ∩ W, hU.inter hW, ⟨hpt,hpW⟩, F, hF.mono inter_subset_left,
    fun y hy => heW y.val y.property.1 hy.2⟩

private theorem derivative_of_expression {f : M → N} {c : CornerChart n M}
    {d : CornerChart m N} {p : M}
    (hp : p ∈ c.2.source) (hq : f p ∈ d.2.source) (hf : Continuous f)
    {F : Euclidean n → Euclidean m} (hF : DifferentiableAt ℝ F (c.2 p).val)
    (he : (fun q => F (c.2 q).val) =ᶠ[𝓝 p] (fun q => (d.2 (f q)).val)) :
    coordinateDerivative f c d p = fderiv ℝ F (c.2 p).val := by
  obtain ⟨W,hW,hpW,heW⟩ := expression_localize hp he
  exact Geo06.CornerManifolds.orthantDerivative_eq_fderiv (isOpen_mapDomain hf c d)
    (mem_mapDomain hp hq) hW hpW hF (fun x hx hxW => heW x hx.1 hxW)

private theorem transition_expression {c d : CornerChart n M}
    {p : M} (hp : p ∈ c.2.source) (hq : p ∈ d.2.source)
    (H : OrthantExtension (c.2.symm.trans d.2).source (c.2.symm.trans d.2) (c.2 p)) :
    (fun q => H.map (c.2 q).val) =ᶠ[𝓝 p] (fun q => (d.2 q).val) := by
  have hcoord := (continuous_subtype_val.continuousAt.comp (c.2.continuousAt hp)).eventually
    (H.isOpen_domain.mem_nhds H.mem_domain)
  filter_upwards [c.2.open_source.mem_nhds hp, d.2.open_source.mem_nhds hq, hcoord]
    with q hqc hqd hqU
  have ht : c.2 q ∈ (c.2.symm.trans d.2).source :=
    ⟨c.2.map_source hqc, by simpa only [OpenPartialHomeomorph.symm_symm,
      mem_preimage, c.2.left_inv hqc] using hqd⟩
  simpa only [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_symm,
    c.2.left_inv hqc] using H.agrees (c.2 q) ht hqU

private theorem transition_expr {S : CornerManifold n M} {c d : CornerChart n M}
    (hc : c ∈ S.atlas) (hd : d ∈ S.atlas) {p : M}
    (hp : p ∈ c.2.source) (hq : p ∈ d.2.source) :
    Expression (⊤ : ℕ∞) id c d p := by
  let H := cornerTransitionExtension c d (S.maximal.1.2 c hc d hd) p hp hq
  exact ⟨H.domain,H.isOpen_domain,H.mem_domain,H.map,H.smooth,transition_expression hp hq H⟩

private theorem expression_comp {s : ℕ∞} {f : M → N} {g : N → P}
    {c : CornerChart n M} {d : CornerChart m N} {e : CornerChart l P}
    {p : M} (hf : Continuous f) (h₁ : Expression s f c d p)
    (h₂ : Expression s g d e (f p)) :
    Expression s (g ∘ f) c e p := by
  obtain ⟨U,hU,hpU,F,hF,heF⟩ := h₁
  obtain ⟨V,hV,hqV,G,hG,heG⟩ := h₂
  have hOpen : IsOpen (U ∩ F ⁻¹' V) := hF.continuousOn.isOpen_inter_preimage hU hV
  refine ⟨U ∩ F ⁻¹' V,hOpen,⟨hpU,?_⟩,G ∘ F,
    hG.comp (hF.mono inter_subset_left) (fun _ hx => hx.2),?_⟩
  · change F (c.2 p).val ∈ V
    rwa [heF.eq_of_nhds]
  · filter_upwards [heF, hf.continuousAt.eventually heG] with q hq hq'
    exact (congrArg G hq).trans hq'

private theorem coord_chain {s : ℕ∞} (hs : 1 ≤ s) {f : M → N} {g : N → P}
    {c : CornerChart n M} {d : CornerChart m N} {e : CornerChart l P}
    {p : M} (hp : p ∈ c.2.source) (hq : f p ∈ d.2.source)
    (hr : g (f p) ∈ e.2.source) (hf : Continuous f) (hg : Continuous g)
    (h₁ : Expression s f c d p) (h₂ : Expression s g d e (f p)) :
    coordinateDerivative (g ∘ f) c e p =
      (coordinateDerivative g d e (f p)).comp (coordinateDerivative f c d p) := by
  obtain ⟨U,hU,hpU,F,hF,heF⟩ := h₁
  obtain ⟨V,hV,hqV,G,hG,heG⟩ := h₂
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have dF := (hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simpa using hs0)
  have dG := (hG.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simpa using hs0)
  have dG' : DifferentiableAt ℝ G (F (c.2 p).val) := heF.eq_of_nhds.symm ▸ dG
  have he : (fun q => (G ∘ F) (c.2 q).val) =ᶠ[𝓝 p] (fun q => (e.2 ((g ∘ f) q)).val) := by
    filter_upwards [heF, hf.continuousAt.eventually heG] with q hq hq'
    exact (congrArg G hq).trans hq'
  rw [derivative_of_expression hp hr (hg.comp hf) (dG'.comp _ dF) he,
    derivative_of_expression hp hq hf dF heF, derivative_of_expression hq hr hg dG heG,
    fderiv_comp _ dG' dF, heF.eq_of_nhds]

private theorem coord_transition (c d : CornerChart n M) (p : M)
    (hp : p ∈ c.2.source) (hq : p ∈ d.2.source)
    (H : OrthantExtension (c.2.symm.trans d.2).source (c.2.symm.trans d.2) (c.2 p)) :
    coordinateDerivative id c d p = fderiv ℝ H.map (c.2 p).val :=
  derivative_of_expression hp hq continuous_id
    ((H.smooth.contDiffAt (H.isOpen_domain.mem_nhds H.mem_domain)).differentiableAt (by simp))
    (transition_expression hp hq H)

private theorem map_expr {s : ℕ∞} {S : CornerManifold n M} {T : CornerManifold m N}
    {f : M → N} (hf : CornerMapContDiff s S T f) {c : CornerChart n M}
    {d : CornerChart m N} (hc : c ∈ S.atlas) (hd : d ∈ T.atlas)
    {p : M} (hp : p ∈ c.2.source) (hq : f p ∈ d.2.source) :
    Expression s f c d p :=
  expression_of_orthant hp hq hf.1 (hf.2 c hc d hd)

private theorem expr_mono {r s : ℕ∞} {f : M → N} {c : CornerChart n M}
    {d : CornerChart m N} {p : M} (hrs : r ≤ s) (h : Expression s f c d p) :
    Expression r f c d p := by
  obtain ⟨U,hU,hp,F,hF,he⟩ := h
  exact ⟨U,hU,hp,F,hF.of_le (by exact_mod_cast hrs),he⟩

end CoordinateMaps

section Pullback

variable {S : CornerManifold n M} {T : CornerManifold m N} {f : M → N}

private theorem pullback_unique {a : Form T k} {b b' : Form S k}
    (h : IsPullback f a b) (h' : IsPullback f a b') : b = b' := by
  apply form_ext
  intro c hc p
  obtain ⟨d, hd, hp⟩ := T.maximal.1.1 (f p.val)
  exact (h c hc d hd p hp).trans (h' c hc d hd p hp).symm

theorem pullback_exists : pullback_existsType.{u} := by
  intro n m M N _ _ S T k f hf a
  classical
  choose d hd hpd using T.maximal.1.1
  let value (c : CornerChart n M) (p : M) (e : CornerChart m N) (he : e ∈ T.atlas)
      (hp : f p ∈ e.2.source) : Covectors n k :=
    (a.field e he ⟨f p,hp⟩).compContinuousLinearMap (coordinateDerivative f c e p)
  let field : ChartField S k := fun c _ p => value c p.val (d (f p.val)) (hd _) (hpd _)
  have field_eq (c : CornerChart n M) (hc : c ∈ S.atlas) (e : CornerChart m N)
      (he : e ∈ T.atlas) (p : c.2.source) (hq : f p.val ∈ e.2.source) :
      field c hc p = value c p.val e he hq := by
    let H := cornerTransitionExtension (d (f p.val)) e
      (T.maximal.1.2 _ (hd _) _ he) (f p.val) (hpd _) hq
    have hchain := coord_chain (s := (1 : ℕ∞)) le_rfl p.property (hpd _) hq hf.1 continuous_id
      (map_expr hf hc (hd _) p.property (hpd _))
      (expr_mono le_top (transition_expr (hd _) he (hpd _) hq))
    change coordinateDerivative f c e p.val =
      (coordinateDerivative id (d (f p.val)) e (f p.val)).comp
        (coordinateDerivative f c (d (f p.val)) p.val) at hchain
    rw [coord_transition _ _ _ (hpd _) hq H] at hchain
    change value c p.val (d (f p.val)) (hd _) (hpd _) = _
    unfold value
    rw [a.compatible _ _ (hd _) he (f p.val) (hpd _) hq H,hchain]
    ext v
    rfl
  let b : Form S k := ⟨field, by
    intro c e hc he p hp hq H
    change value c p (d (f p)) (hd _) (hpd _) =
      (value e p (d (f p)) (hd _) (hpd _)).compContinuousLinearMap (fderiv ℝ H.map (c.2 p).val)
    have hchain := coord_chain (s := (1 : ℕ∞)) le_rfl hp hq (hpd _)
      continuous_id hf.1 (expr_mono le_top (transition_expr hc he hp hq))
      (map_expr hf he (hd _) hq (hpd _))
    change coordinateDerivative f c (d (f p)) p =
      (coordinateDerivative f e (d (f p)) p).comp (coordinateDerivative id c e p) at hchain
    rw [coord_transition c e p hp hq H] at hchain
    unfold value
    rw [hchain]
    ext v
    rfl⟩
  exact ⟨b, field_eq, fun b' h => pullback_unique h field_eq⟩

theorem differential_exists : differential_existsType.{u} := by
  intro n m M N _ _ S T f hf p
  obtain ⟨c,hc,hp⟩ := S.maximal.1.1 p
  obtain ⟨d,hd,hq⟩ := T.maximal.1.1 (f p)
  let c₀ : CornerChartAt S.atlas p := ⟨c,hc,hp⟩
  let d₀ : CornerChartAt T.atlas (f p) := ⟨d,hd,hq⟩
  let L := (tangentCoords T (f p) d₀).symm.toLinearMap.comp
    ((coordinateDerivative f c d p).toLinearMap.comp (tangentCoords S p c₀).toLinearMap)
  have hL (v : ↥(tangentFiber S.atlas p)) :
      (L v).val d₀ = coordinateDerivative f c d p (v.val c₀) := by
    rw [← tangentCoords_apply T (f p) d₀]
    change tangentCoords T (f p) d₀ ((tangentCoords T (f p) d₀).symm
      (coordinateDerivative f c d p (tangentCoords S p c₀ v))) = _
    rw [LinearEquiv.apply_symm_apply,tangentCoords_apply]
  have he : IsTangentDifferential f p L := by
    intro x y v
    let H := cornerTransitionExtension d y.val (T.maximal.1.2 d hd _ y.property.1)
      (f p) hq y.property.2
    let G := cornerTransitionExtension x.val c (S.maximal.1.2 _ x.property.1 c hc)
      p x.property.2 hp
    have htarget := coord_chain (s := (1 : ℕ∞)) le_rfl hp hq y.property.2 hf.1 continuous_id
      (map_expr hf hc hd hp hq)
      (expr_mono le_top (transition_expr hd y.property.1 hq y.property.2))
    have hsource := coord_chain (s := (1 : ℕ∞)) le_rfl x.property.2 hp y.property.2 continuous_id
      hf.1 (expr_mono le_top (transition_expr x.property.1 hc x.property.2 hp))
      (map_expr hf hc y.property.1 hp y.property.2)
    change coordinateDerivative f c y.val p =
      (coordinateDerivative id d y.val (f p)).comp (coordinateDerivative f c d p) at htarget
    change coordinateDerivative f x.val y.val p =
      (coordinateDerivative f c y.val p).comp (coordinateDerivative id x.val c p) at hsource
    change (L v).val y = coordinateDerivative f x.val y.val p (v.val x)
    rw [← (L v).property d₀ y,hL,hsource,ContinuousLinearMap.comp_apply,
      coord_transition _ _ _ x.property.2 hp G,← transition_eq _ _ _ x.property.2 hp G]
    have hv := v.property x c₀
    change transitionDerivative x.val c p (v.val x) = v.val c₀ at hv
    rw [hv,htarget,ContinuousLinearMap.comp_apply,coord_transition _ _ _ hq y.property.2 H,
      ← transition_eq _ _ _ hq y.property.2 H]
  refine ⟨L,he,?_⟩
  intro K hK
  ext v : 1
  apply (tangentCoords T (f p) d₀).injective
  rw [tangentCoords_apply T (f p) d₀,tangentCoords_apply T (f p) d₀]
  exact (hK c₀ d₀ v).trans (hL v).symm

theorem pullback_evaluation : pullback_evaluationType.{u} := by
  intro n m M N _ _ S T f k α β η θ h hη hθ p L hL v
  obtain ⟨c,hc,hp⟩ := S.maximal.1.1 p
  obtain ⟨d,hd,hq⟩ := T.maximal.1.1 (f p)
  let x : CornerChartAt S.atlas p := ⟨c,hc,hp⟩
  let y : CornerChartAt T.atlas (f p) := ⟨d,hd,hq⟩
  rw [hθ p x v,hη (f p) y]
  change β.field c hc ⟨p,hp⟩ (fun j => (v j).val x) =
    α.field d hd ⟨f p,hq⟩ (fun j => (L (v j)).val y)
  rw [h c hc d hd ⟨p,hp⟩ hq,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  exact (hL x y (v j)).symm

theorem pullback_id : pullback_idType.{u} := by
  intro n M _ S k α c hc d hd p hp
  let H := cornerTransitionExtension c d (S.maximal.1.2 c hc d hd) p.val p.property hp
  change α.field c hc p = (α.field d hd ⟨p.val,hp⟩).compContinuousLinearMap
    (coordinateDerivative id c d p.val)
  rw [coord_transition c d p.val p.property hp H]
  exact α.compatible c d hc hd p.val p.property hp H

theorem pullback_comp : pullback_compType.{u} := by
  intro n m l M N P _ _ _ S T R k f g hf hg α β γ hβ hγ
  refine ⟨⟨hg.1.comp hf.1, fun c hc e he => orthant_of_expression ?_⟩,?_⟩
  · intro p hp hq
    obtain ⟨d,hd,hpd⟩ := T.maximal.1.1 (f p)
    exact expression_comp hf.1 (map_expr hf hc hd hp hpd) (map_expr hg hd he hpd hq)
  · intro c hc e he p hq
    obtain ⟨d,hd,hpd⟩ := T.maximal.1.1 (f p.val)
    have hchain := coord_chain le_rfl p.property hpd hq hf.1 hg.1
      (map_expr hf hc hd p.property hpd) (map_expr hg hd he hpd hq)
    rw [hγ c hc d hd p hpd, hβ d hd e he ⟨f p.val,hpd⟩ hq]
    change _ = (α.field e he ⟨g (f p.val),hq⟩).compContinuousLinearMap
      (coordinateDerivative (g ∘ f) c e p.val)
    rw [hchain]
    ext v
    rfl

theorem pullback_degree_zero : pullback_degree_zeroType.{u} := by
  intro n m M N _ _ S T f α β h c hc d hd p hp
  rw [h c hc d hd p hp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem pullback_top_degree : pullback_top_degreeType.{u} := by
  intro n M N _ _ S T f α β h c hc d hd p hp
  rw [h c hc d hd p hp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let b := Pi.basisFun ℝ (Fin n)
  let J := (coordinateDerivativeValue f c d p.val).toLinearMap
  let ξ := (α.field d hd ⟨f p.val,hp⟩).toAlternatingMap
  change ξ (J ∘ b) = J.det * ξ b
  have hb := congrArg (fun a : (Euclidean n) [⋀^Fin n]→ₗ[ℝ] ℝ => a (J ∘ b))
    (ξ.eq_smul_basis_det b)
  simpa only [smul_apply, smul_eq_mul, Module.Basis.det_comp,
    Module.Basis.det_self, mul_one, one_mul, mul_comm] using hb

/-- Pullback in the shared corner form representation for a smooth map. -/
abbrev pullback (hf : CornerMapContDiff ⊤ S T f) (a : Form T k) := cornerPullback hf a

theorem pullback_in_chart (hf : CornerMapContDiff ⊤ S T f) (a : Form T k) :
    IsPullback f a (pullback hf a) :=
  fun c hc d hd p hp => cornerPullback_in_chart hf a c hc d hd p hp

end Pullback


section Regularity

private theorem continuous_chartCoordinates (c : CornerChart n M) :
    Continuous (fun p : c.2.source => (c.2 p.val).val) :=
  continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp c.2.continuousOn)

private theorem regular_continuous {S : CornerManifold n M} {a : Form S k} {s : ℕ∞}
    (ha : IsRegularForm s a) (c : CornerChart n M) (hc : c ∈ S.atlas) :
    Continuous (a.field c hc) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨U,hU,hp,F,hF,he⟩ := ha c hc p
  have hc' := (continuous_chartCoordinates c).continuousAt (x := p)
  have he' := hc'.eventually (hU.mem_nhds hp)
  exact ((hF.continuousOn.continuousAt (hU.mem_nhds hp)).comp
    (f := fun q : c.2.source => (c.2 q.val).val) hc').congr
    (he'.mono he)

private def retract (n : ℕ) (j : Fin (n+1)) (x : Euclidean n) : Orthant n j :=
  ⟨fun i => if i.val < j.val then max 0 (x i) else x i, by
    intro i hi
    simp [hi]⟩

private theorem continuous_retract (n : ℕ) (j : Fin (n+1)) : Continuous (retract n j) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hi : i.val < j.val
  · simpa [retract, hi] using continuous_const.max
      (continuous_apply i : Continuous fun x : Euclidean n => x i)
  · simpa [retract, hi] using (continuous_apply i : Continuous fun x : Euclidean n => x i)

private theorem retract_val {j : Fin (n+1)} (x : Orthant n j) : retract n j x.val = x := by
  ext i
  by_cases hi : i.val < j.val
  · simp [retract, hi, max_eq_right (x.property i hi)]
  · simp [retract, hi]

private theorem continuous_regular_zero {S : CornerManifold n M} {a : Form S k}
    (ha : ∀ c (hc : c ∈ S.atlas), Continuous (a.field c hc)) : IsRegularForm 0 a := by
  classical
  intro c hc p
  let U := retract n c.1 ⁻¹' c.2.target
  have hU : IsOpen U := c.2.open_target.preimage (continuous_retract n c.1)
  let inv (x : c.2.target) : c.2.source := ⟨c.2.symm x.val,c.2.map_target x.property⟩
  have hinv : Continuous inv :=
    (continuousOn_iff_continuous_domRestrict.mp c.2.symm.continuousOn).subtype_mk _
  let F (x : Euclidean n) : Covectors n k :=
    if h : x ∈ U then a.field c hc (inv ⟨retract n c.1 x,h⟩) else 0
  have hF : ContinuousOn F U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hR : Continuous (fun x : U => (⟨retract n c.1 x.val,x.property⟩ : c.2.target)) :=
      ((continuous_retract n c.1).comp continuous_subtype_val).subtype_mk _
    have heq : U.domRestrict F = fun x : U => a.field c hc (inv ⟨retract n c.1 x.val,x.property⟩) :=
      funext fun x => dite_eq_left x.property
    rw [heq]
    exact (ha c hc).comp (hinv.comp hR)
  refine ⟨U,hU,?_,F,contDiffOn_zero.mpr hF,?_⟩
  · change retract n c.1 (c.2 p.val).val ∈ c.2.target
    rw [retract_val]
    exact c.2.map_source p.property
  · intro q hq
    rw [show F (c.2 q.val).val = a.field c hc
      (inv ⟨retract n c.1 (c.2 q.val).val,hq⟩) from dite_eq_left hq]
    congr 1
    exact Subtype.ext (by dsimp only [inv]; rw [retract_val, c.2.left_inv q.property])

private theorem pullback_regular_at {f : M → N} {c : CornerChart n M} {d : CornerChart m N}
    (hf : Continuous f) (p : c.2.source) (hp : f p.val ∈ d.2.source)
    (s t : ℕ∞) (hst : (s : WithTop ℕ∞) + 1 ≤ t)
    (hMap : Expression t f c d p.val)
    (a : d.2.source → Covectors m k) (b : c.2.source → Covectors n k)
    (ha : LocallyContDiffAlong s (fun q : d.2.source => (d.2 q.val).val) a)
    (he : ∀ (q : c.2.source) (hq : f q.val ∈ d.2.source),
      b q = (a ⟨f q.val,hq⟩).compContinuousLinearMap (coordinateDerivative f c d q.val)) :
    HasLocalContDiffExtensionAt s (fun q : c.2.source => (c.2 q.val).val) b p := by
  obtain ⟨U,hU,hpU,F,hF,heF⟩ := hMap
  obtain ⟨V,hV,hpV,G,hG,heG⟩ := ha ⟨f p.val,hp⟩
  obtain ⟨O,hO,heO⟩ := isOpen_induced_iff.mp (isOpen_mapDomain hf c d)
  obtain ⟨W,hW,hpW,heW⟩ := expression_localize p.property heF
  have hpO : (c.2 p.val).val ∈ O := by
    change c.2 p.val ∈ Subtype.val ⁻¹' O
    rw [heO]
    exact mem_mapDomain p.property hp
  let Z := ((U ∩ W) ∩ O) ∩ F ⁻¹' V
  have hZ : IsOpen Z :=
    (hF.mono (fun _ hx => hx.1.1)).continuousOn.isOpen_inter_preimage
      ((hU.inter hW).inter hO) hV
  have hpZ : (c.2 p.val).val ∈ Z := by
    refine ⟨⟨⟨hpU,hpW⟩,hpO⟩,?_⟩
    change F (c.2 p.val).val ∈ V
    rw [heF.eq_of_nhds]
    exact hpV
  let Φ (x : Euclidean n) : Covectors n k := (G (F x)).compContinuousLinearMap (fderiv ℝ F x)
  have hΦ : ContDiffOn ℝ s Φ Z := by
    have hFG : ContDiffOn ℝ s (G ∘ F) Z :=
      hG.comp ((hF.of_le (le_trans le_self_add hst)).mono (fun _ h => h.1.1.1))
        (fun _ h => h.2)
    have hDF : ContDiffOn ℝ s (fderiv ℝ F) Z :=
      (hF.fderiv_of_isOpen hU hst).mono (fun _ h => h.1.1.1)
    have hcomp : ContDiff ℝ s (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (Euclidean n →L[ℝ] Euclidean m) → Covectors m k →L[ℝ] Covectors n k) :=
      AnalyticOnNhd.contDiff (ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM univ)
    exact (hcomp.comp_contDiffOn hDF).clm_apply hFG
  refine ⟨Z,hZ,hpZ,Φ,hΦ,?_⟩
  intro q hqZ
  have hcoord : c.2 q.val ∈ mapDomain f c d := by rw [← heO]; exact hqZ.1.2
  have hq : f q.val ∈ d.2.source := by simpa only [c.2.left_inv q.property] using hcoord.2
  have hFq : F (c.2 q.val).val = (d.2 (f q.val)).val := by
    simpa only [c.2.left_inv q.property] using heW _ hcoord.1 hqZ.1.1.2
  have heFq : (fun y => F (c.2 y).val) =ᶠ[𝓝 q.val] (fun y => (d.2 (f y)).val) := by
    have hh := (continuous_subtype_val.continuousAt.comp (c.2.continuousAt q.property)).eventually
      (hW.mem_nhds hqZ.1.1.2)
    filter_upwards [c.2.open_source.mem_nhds q.property, hh] with y hy hyW
    simpa only [c.2.left_inv hy] using heW _ (c.2.map_source hy) hyW
  have ht : (1 : WithTop ℕ∞) ≤ t := le_trans (by simp) hst
  have hd := (hF.contDiffAt (hU.mem_nhds hqZ.1.1.1)).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
  have hqV : (d.2 (f q.val)).val ∈ V := hFq ▸ hqZ.2
  rw [he q hq, derivative_of_expression q.property hq hf hd heFq]
  dsimp only [Φ]
  rw [hFq, heG ⟨f q.val,hq⟩ hqV]

theorem pullback_regular : pullback_regularType.{u} := by
  intro n m M N _ _ S T k f hf s a b h ha c hc p
  obtain ⟨d,hd,hp⟩ := T.maximal.1.1 (f p.val)
  exact pullback_regular_at hf.1 p hp s ⊤ (by simp)
    (map_expr hf hc hd p.property hp) (a.field d hd) (b.field c hc) (ha d hd)
    (fun q hq => h c hc d hd q hq)

theorem pullback_continuous : pullback_continuousType.{u} := by
  intro n m M N _ _ S T k f hf a b he ha
  have hreg := continuous_regular_zero ((continuous_coefficients T k a).mp ha)
  have hb : IsRegularForm 0 b := by
    intro c hc p
    obtain ⟨d,hd,hp⟩ := T.maximal.1.1 (f p.val)
    exact pullback_regular_at hf.1 p hp 0 1 (by simp)
      (map_expr hf hc hd p.property hp) (a.field d hd) (b.field c hc) (hreg d hd)
      (fun q hq => he c hc d hd q hq)
  exact (continuous_coefficients S k b).mpr (regular_continuous hb)

end Regularity


section Wedge

open _root_.SmoothManifolds.FormPullbackData _root_.SmoothManifolds.FormPullbackResults
variable {S : CornerManifold n M}

private def exteriorCoordinates (n k : ℕ) : Fiber (Euclidean n) k ≃ₗ[ℝ] Covectors n k :=
  (LinearEquiv.ofBijective (evaluate (Euclidean n) k)
    (Geo06.ExteriorAlgebra.alternating_interpretation (Euclidean n) k)).trans
    (continuousEquiv n k).symm

private theorem exteriorCoordinates_eval (x : Fiber (Euclidean n) k) :
    (exteriorCoordinates n k x).toAlternatingMap = evaluate (Euclidean n) k x :=
  (continuousEquiv n k).apply_symm_apply _

private theorem exteriorCoordinates_comp (L : Euclidean n →L[ℝ] Euclidean m)
    (x : Fiber (Euclidean m) k) :
    exteriorCoordinates n k (fiberPullback k L.toLinearMap x) =
      (exteriorCoordinates m k x).compContinuousLinearMap L := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change (exteriorCoordinates n k (fiberPullback k L.toLinearMap x)).toAlternatingMap v =
    (exteriorCoordinates m k x).toAlternatingMap _
  rw [exteriorCoordinates_eval,exteriorCoordinates_eval,evaluate_fiberPullback]
  rfl

private def chartWedge (n k l : ℕ) :
    Covectors n k →L[ℝ] Covectors n l →L[ℝ] Covectors n (k+l) := by
  letI : FiniteDimensional ℝ (Covectors n k) :=
    FiniteDimensional.of_injective (rawCoefficients n k).toLinearMap (rawCoefficients n k).injective
  letI : FiniteDimensional ℝ (Covectors n l) :=
    FiniteDimensional.of_injective (rawCoefficients n l).toLinearMap (rawCoefficients n l).injective
  exact ((((wedge (V := Euclidean n) (k := k) (l := l)).comp
    (exteriorCoordinates n k).symm.toLinearMap).compl₂
    (exteriorCoordinates n l).symm.toLinearMap).compr₂ₛₗ
    (exteriorCoordinates n (k+l)).toLinearMap).toContinuousBilinearMap

private theorem chartWedge_eval {l : ℕ} (u : Covectors n k) (v : Covectors n l) :
    chartWedge n k l u v = exteriorCoordinates n (k+l)
      (wedge ((exteriorCoordinates n k).symm u) ((exteriorCoordinates n l).symm v)) := rfl

private theorem chartWedge_comp {l : ℕ} (L : Euclidean n →L[ℝ] Euclidean m)
    (u : Covectors m k) (v : Covectors m l) :
    chartWedge n k l (u.compContinuousLinearMap L) (v.compContinuousLinearMap L) =
      (chartWedge m k l u v).compContinuousLinearMap L := by
  obtain ⟨x,rfl⟩ := (exteriorCoordinates m k).surjective u
  obtain ⟨y,rfl⟩ := (exteriorCoordinates m l).surjective v
  rw [← exteriorCoordinates_comp L x,← exteriorCoordinates_comp L y,
    chartWedge_eval,chartWedge_eval]
  simp only [LinearEquiv.symm_apply_apply,← exteriorCoordinates_comp,fiberPullback_wedge]

private theorem isWedge_iff {l : ℕ} {α : Form S k} {β : Form S l} {γ : Form S (k+l)} :
    IsWedge α β γ ↔ ∀ c hc p, γ.field c hc p = chartWedge n k l (α.field c hc p) (β.field c hc p) := by
  constructor
  · intro h c hc p
    obtain ⟨x,y,hx,hy,hxy⟩ := h c hc p
    have hx' : exteriorCoordinates n k x = α.field c hc p := by
      apply ContinuousAlternatingMap.toAlternatingMap_injective
      rwa [exteriorCoordinates_eval]
    have hy' : exteriorCoordinates n l y = β.field c hc p := by
      apply ContinuousAlternatingMap.toAlternatingMap_injective
      rwa [exteriorCoordinates_eval]
    rw [← hx',← hy',chartWedge_eval,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [exteriorCoordinates_eval,hxy]
  · intro h c hc p
    let x := (exteriorCoordinates n k).symm (α.field c hc p)
    let y := (exteriorCoordinates n l).symm (β.field c hc p)
    refine ⟨x,y,?_,?_,?_⟩
    · rw [← exteriorCoordinates_eval, LinearEquiv.apply_symm_apply]
    · rw [← exteriorCoordinates_eval, LinearEquiv.apply_symm_apply]
    · rw [h c hc p, chartWedge_eval,exteriorCoordinates_eval]

theorem wedge_exists : wedge_existsType.{u} := by
  intro n M _ S k l α β
  let γ : Form S (k+l) := ⟨fun c hc p => chartWedge n k l (α.field c hc p) (β.field c hc p), by
    intro c d hc hd p hp hq H
    change chartWedge n k l (α.field c hc ⟨p,hp⟩) (β.field c hc ⟨p,hp⟩) = _
    rw [α.compatible _ _ hc hd p hp hq H,β.compatible _ _ hc hd p hp hq H,chartWedge_comp]⟩
  exact ⟨γ,isWedge_iff.mpr (fun _ _ _ => rfl),
    fun δ hδ => form_ext (isWedge_iff.mp hδ)⟩

theorem wedge_regular : wedge_regularType.{u} := by
  intro n M _ S k l α β γ h
  have he := isWedge_iff.mp h
  constructor
  · intro hα hβ
    apply (continuous_coefficients S (k+l) γ).mpr
    intro c hc
    rw [show γ.field c hc = (fun p => chartWedge n k l (α.field c hc p) (β.field c hc p))
      from funext (he c hc)]
    exact ((chartWedge n k l).continuous.comp ((continuous_coefficients S k α).mp hα c hc)).clm_apply
      ((continuous_coefficients S l β).mp hβ c hc)
  · intro s hα hβ c hc p
    obtain ⟨U,hU,hpU,F,hF,heF⟩ := hα c hc p
    obtain ⟨V,hV,hpV,G,hG,heG⟩ := hβ c hc p
    refine ⟨U ∩ V,hU.inter hV,⟨hpU,hpV⟩,fun x => chartWedge n k l (F x) (G x),?_,?_⟩
    · exact ((chartWedge n k l).contDiff.comp_contDiffOn (hF.mono inter_subset_left)).clm_apply
        (hG.mono inter_subset_right)
    · intro q hq
      change chartWedge n k l (F (c.2 q.val).val) (G (c.2 q.val).val) = _
      rw [heF q hq.1,heG q hq.2,he c hc q]

theorem pullback_wedge : pullback_wedgeType.{u} := by
  intro n m M N _ _ S T f k l α β γ α' β' γ' h hα hβ hγ
  apply isWedge_iff.mpr
  intro c hc p
  obtain ⟨d,hd,hp⟩ := T.maximal.1.1 (f p.val)
  rw [hα c hc d hd p hp,hβ c hc d hd p hp,hγ c hc d hd p hp, isWedge_iff.mp h d hd,
    chartWedge_comp]

end Wedge

section Ordinary

variable {a b : ModelKind} {A : SmoothManifold n a M} {B : SmoothManifold m b N}
  {S : CornerManifold n M} {T : CornerManifold m N}

private theorem ordinary_mem (E : ModelOrthantCoordinates n a)
    (hS : IsOrdinaryRealization A E S) (c : ModelChart n a M)
    (hc : c ∈ A.smoothStructure.val) :
    ordinaryCornerChart E c ∈ S.atlas := by
  rw [hS]
  exact _root_.SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension
    (ordinary_atlas E A.smoothStructure.property.1) ⟨c,hc,rfl⟩

private theorem ordinary_source (E : ModelOrthantCoordinates n a) (c : ModelChart n a M)
    {p : M} : p ∈ (ordinaryCornerChart E c).2.source ↔ p ∈ c.source := by
  rw [ordinaryCornerChart_source]

private def ordinaryChartAt (E : ModelOrthantCoordinates n a) (hS : IsOrdinaryRealization A E S)
    (p : M) (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val) (hp : p ∈ c.source) :
    CornerChartAt S.atlas p :=
  ⟨ordinaryCornerChart E c, ordinary_mem E hS c hc, (ordinary_source E c).mpr hp⟩

private def ordinaryCoordinates (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (p : M) (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val) (hp : p ∈ c.source) :
    TangentSpace A p ≃ₗ[ℝ] Euclidean n :=
  (C.tangent.fiberCoordinates.equiv c hc p hp).trans E.linearEquiv.toLinearEquiv

private theorem ordinary_transition (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (c d : ModelChart n a M) (hc : c ∈ A.smoothStructure.val) (hd : d ∈ A.smoothStructure.val)
    (p : M) (hp : p ∈ c.source) (hq : p ∈ d.source) (v : TangentSpace A p) :
    transitionDerivative (ordinaryCornerChart E c) (ordinaryCornerChart E d) p
      (ordinaryCoordinates C E p c hc hp v) = ordinaryCoordinates C E p d hd hq v := by
  let x := ordinaryCornerChart E c
  let y := ordinaryCornerChart E d
  have hx : p ∈ x.2.source := (ordinary_source E c).mpr hp
  have hy : p ∈ y.2.source := (ordinary_source E d).mpr hq
  have hcompat := (ordinary_atlas E A.smoothStructure.property.1).2 x ⟨c,hc,rfl⟩ y ⟨d,hd,rfl⟩
  let H := cornerTransitionExtension x y hcompat p hx hy
  let L := E.linearEquiv
  let F : Euclidean n → Euclidean n := L.symm ∘ H.map ∘ L
  let U := L ⁻¹' H.domain
  have hU : IsOpen U := H.isOpen_domain.preimage L.continuous
  have hpU : (c p).val ∈ U := H.mem_domain
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F U :=
    L.symm.contDiff.comp_contDiffOn (H.smooth.comp L.contDiff.contDiffOn (fun _ hz => hz))
  have he : (fun q => F (c q).val) =ᶠ[𝓝 p] (fun q => (d q).val) := by
    filter_upwards [transition_expression hx hy H] with q hq
    exact (congrArg L.symm hq).trans (L.symm_apply_apply _)
  have hj := Geo06.TangentBundleStructure.transition_jacobian A C.tangent.fiberCoordinates
    c d hc hd p hp hq U F hU hpU hF he v
  have hH := (H.smooth.contDiffAt (H.isOpen_domain.mem_nhds H.mem_domain)).differentiableAt
    (by simp)
  have hDF := (L.symm.hasFDerivAt.comp (c p).val
    (hH.hasFDerivAt.comp (c p).val L.hasFDerivAt)).fderiv
  change fderiv ℝ F (c p).val = _ at hDF
  rw [hDF] at hj
  rw [transition_eq _ _ _ hx hy H]
  exact (L.apply_symm_apply _).symm.trans (congrArg L hj).symm

private def preferredChart (A : SmoothManifold n a M) (p : M) : ModelChart n a M :=
  (A.smoothStructure.property.1.1 p).choose

private theorem preferred_mem (A : SmoothManifold n a M) (p : M) :
    preferredChart A p ∈ A.smoothStructure.val :=
  (A.smoothStructure.property.1.1 p).choose_spec.1

private theorem preferred_source (A : SmoothManifold n a M) (p : M) :
    p ∈ (preferredChart A p).source :=
  (A.smoothStructure.property.1.1 p).choose_spec.2

private def ordinaryTangentEquiv (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (hS : IsOrdinaryRealization A E S) (p : M) :
    TangentSpace A p ≃ₗ[ℝ] ↥(tangentFiber S.atlas p) :=
  let c := preferredChart A p
  let hc := preferred_mem A p
  let hp := preferred_source A p
  (ordinaryCoordinates C E p c hc hp).trans (tangentCoords S p (ordinaryChartAt E hS p c hc hp)).symm

private theorem ordinaryTangentEquiv_coord (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (hS : IsOrdinaryRealization A E S) (p : M) (c : ModelChart n a M)
    (hc : c ∈ A.smoothStructure.val) (hp : p ∈ c.source) (v : TangentSpace A p) :
    (ordinaryTangentEquiv C E hS p v).val (ordinaryChartAt E hS p c hc hp) =
      ordinaryCoordinates C E p c hc hp v := by
  let d := preferredChart A p
  let hd := preferred_mem A p
  let hq := preferred_source A p
  let cd := ordinaryChartAt E hS p d hd hq
  have hv := (ordinaryTangentEquiv C E hS p v).property cd (ordinaryChartAt E hS p c hc hp)
  rw [← hv, ← tangentCoords_apply S p cd]
  change transitionDerivative (ordinaryCornerChart E d) (ordinaryCornerChart E c) p
    (tangentCoords S p cd ((tangentCoords S p cd).symm (ordinaryCoordinates C E p d hd hq v))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact ordinary_transition C E d c hd hc p hq hp v

private def transportOrdinary (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (hS : IsOrdinaryRealization A E S) (k : ℕ) : Field A k ≃ TangentField S k :=
  Equiv.piCongrRight fun p =>
    (Equiv.ofBijective (evaluate (TangentSpace A p) k)
      (Geo06.DifferentialForms.fiber_evaluation_bijective C p k)).trans
      (AlternatingMap.domLCongr ℝ ℝ (Fin k) ℝ (ordinaryTangentEquiv C E hS p)).toEquiv

private theorem ordinary_agrees_iff (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (hS : IsOrdinaryRealization A E S) (α : Field A k) (β : Form S k) :
    AgreesWithOrdinary A C E α β ↔ EvaluatesAs β (transportOrdinary C E hS k α) := by
  let e := ordinaryTangentEquiv C E hS
  have val (p : M) (v : Fin k → ↥(tangentFiber S.atlas p)) :
      transportOrdinary C E hS k α p v =
        evaluate (TangentSpace A p) k (α p) (fun j => (e p).symm (v j)) := rfl
  constructor
  · intro h p c v
    let d := preferredChart A p
    let hd := preferred_mem A p
    let hp := preferred_source A p
    let cd := ordinaryChartAt E hS p d hd hp
    let H := cornerTransitionExtension c.val cd.val
      (S.maximal.1.2 _ c.property.1 _ cd.property.1) p c.property.2 cd.property.2
    rw [β.compatible _ _ c.property.1 cd.property.1 p c.property.2 cd.property.2 H,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← transition_eq _ _ _ c.property.2 cd.property.2 H]
    change _ = β.field (ordinaryCornerChart E d) cd.property.1 ⟨p,cd.property.2⟩ _
    rw [h d hd cd.property.1 p hp cd.property.2, val]
    congr 1
    funext j
    rw [Function.comp_apply,(v j).property c cd]
    have hv := ordinaryTangentEquiv_coord C E hS p d hd hp ((e p).symm (v j))
    change ((e p) ((e p).symm (v j))).val cd = _ at hv
    rw [LinearEquiv.apply_symm_apply] at hv
    rw [hv]
    exact ((ordinaryCoordinates C E p d hd hp).symm_apply_apply ((e p).symm (v j))).symm
  · intro h c hc he p hp hq w
    let cd := ordinaryChartAt E hS p c hc hp
    let K := ordinaryCoordinates C E p c hc hp
    let v (j : Fin k) := e p (K.symm (w j))
    have hw : (fun j => (v j).val cd) = w := by
      funext j
      rw [ordinaryTangentEquiv_coord]
      exact K.apply_symm_apply _
    have hval := h p cd v
    rw [hw, val] at hval
    refine hval.symm.trans ?_
    congr 1
    funext j
    exact (e p).symm_apply_apply _

theorem ordinary_fields : ordinary_fieldsType.{u} := by
  intro n M _ a A C E S hS k
  constructor
  · intro α
    obtain ⟨β,hβ,huniq⟩ := (tangent_field S k).2 (transportOrdinary C E hS k α)
    exact ⟨β,(ordinary_agrees_iff C E hS α β).mpr hβ,
      fun β' hb' => huniq β' ((ordinary_agrees_iff C E hS α β').mp hb')⟩
  · intro β
    obtain ⟨η,hη,huniq⟩ := (tangent_field S k).1 β
    let e := transportOrdinary C E hS k
    refine ⟨e.symm η,(ordinary_agrees_iff C E hS _ β).mpr ?_,?_⟩
    · change EvaluatesAs β (e (e.symm η))
      rwa [e.apply_symm_apply]
    · intro α hα
      apply e.injective
      rw [e.apply_symm_apply]
      exact huniq _ ((ordinary_agrees_iff C E hS α β).mp hα)


private theorem locally_along_equiv {X Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : X ≃ Y) (s : ℕ∞) (x : Y → Euclidean n) (g : Y → V) :
    LocallyContDiffAlong s (x ∘ i) (g ∘ i) ↔ LocallyContDiffAlong s x g := by
  constructor
  · intro h p
    obtain ⟨U,hU,hp,F,hF,he⟩ := h (i.symm p)
    refine ⟨U,hU,by simpa using hp,F,hF,?_⟩
    intro q hq
    simpa using he (i.symm q) (by simpa using hq)
  · intro h p
    obtain ⟨U,hU,hp,F,hF,he⟩ := h (i p)
    exact ⟨U,hU,hp,F,hF,fun q hq => he (i q) hq⟩

private theorem ordinary_chart_regular (C : CotangentBundle A)
    (E : ModelOrthantCoordinates n a) (α : Field A k) (β : Form S k)
    (h : AgreesWithOrdinary A C E α β)
    (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val)
    (he : ordinaryCornerChart E c ∈ S.atlas) (s : ℕ∞) :
    LocallyContDiffAlong s (fun p : c.source => (c p.val).val) (coefficients C k c hc α) ↔
    LocallyContDiffAlong s (fun p : (ordinaryCornerChart E c).2.source =>
      ((ordinaryCornerChart E c).2 p.val).val) (β.field (ordinaryCornerChart E c) he) := by
  let d := ordinaryCornerChart E c
  let i : d.2.source ≃ c.source :=
    ⟨fun q => ⟨q.val,(ordinary_source E c).mp q.property⟩,
     fun q => ⟨q.val,(ordinary_source E c).mpr q.property⟩,fun _ => rfl,fun _ => rfl⟩
  let K : Covectors n k ≃L[ℝ] (Index n k → ℝ) :=
    (E.linearEquiv.symm.continuousAlternatingMapCongrLeft).trans (coefficientEquiv n k)
  have hin : E.linearEquiv.symm ∘ (fun p : d.2.source => (d.2 p.val).val) =
      (fun p : c.source => (c p.val).val) ∘ i := by
    funext p
    exact E.linearEquiv.symm_apply_apply _
  have hout : K ∘ β.field d he = coefficients C k c hc α ∘ i := by
    funext p I
    change coefficientEquiv n k
      (E.linearEquiv.symm.continuousAlternatingMapCongrLeft (β.field d he p)) I =
      coefficients C k c hc α (i p) I
    rw [coefficientEquiv_apply, Geo06.DifferentialForms.coefficients_evaluate C k c hc α (i p) I]
    change β.field d he p (fun j => E.linearEquiv
      (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1)) = _
    have hh := h c hc he p.val (i p).property p.property
      (fun j => E.linearEquiv (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1))
    dsimp only [i, d, Equiv.coe_fn_mk]
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  have hh := regular_congr E.linearEquiv.symm K s
    (fun p : d.2.source => (d.2 p.val).val) (β.field d he)
  rw [hin,hout,locally_along_equiv i] at hh
  exact hh

private theorem regularity_ordinary (C : CotangentBundle A)
    (E : ModelOrthantCoordinates n a) (hS : IsOrdinaryRealization A E S)
    (α : Field A k) (β : Form S k) (h : AgreesWithOrdinary A C E α β) (s : ℕ∞) :
    IsRegularField C s k α ↔ IsRegularForm s β := by
  constructor
  · intro ha c hc p
    let c₀ := preferredChart A p.val
    let hd₀ := preferred_mem A p.val
    let hp₀ := preferred_source A p.val
    let d := ordinaryCornerChart E c₀
    have hd : d ∈ S.atlas := ordinary_mem E hS c₀ hd₀
    have hpd : p.val ∈ d.2.source := (ordinary_source E c₀).mpr hp₀
    have hlocal := (ordinary_chart_regular C E α β h c₀ hd₀ hd s).mp (ha c₀ hd₀)
    apply pullback_regular_at (f := id) continuous_id p hpd s ⊤ (by simp)
      (transition_expr hc hd p.property hpd) (β.field d hd) (β.field c hc) hlocal
    intro q hq
    let H := cornerTransitionExtension c d (S.maximal.1.2 c hc d hd) q.val q.property hq
    rw [coord_transition c d q.val q.property hq H]
    exact β.compatible c d hc hd q.val q.property hq H
  · intro hb c hc
    have he := ordinary_mem E hS c hc
    exact (ordinary_chart_regular C E α β h c hc he s).mpr (hb _ he)

theorem ordinary_regularity : ordinary_regularityType.{u} := by
  intro n M _ a A C E S hS k α β h
  have hr := regularity_ordinary C E hS α β h
  refine ⟨?_,hr⟩
  rw [← Geo06.DifferentialForms.regular_iff_continuous C k α, hr 0, continuous_coefficients S k β]
  exact ⟨regular_continuous, continuous_regular_zero⟩

private theorem ordinary_expression {s : ℕ∞} {f : M → N}
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
    {c : ModelChart n a M} {d : ModelChart m b N} {p : M}
    {U : Set (Euclidean n)} {G : Euclidean n → Euclidean m}
    (hU : IsOpen U) (hpU : (c p).val ∈ U) (hG : ContDiffOn ℝ s G U)
    (he : (fun q => G (c q).val) =ᶠ[𝓝 p] (fun q => (d (f q)).val)) :
    let V := E.linearEquiv.symm ⁻¹' U
    let H := F.linearEquiv ∘ G ∘ E.linearEquiv.symm
    IsOpen V ∧ ((ordinaryCornerChart E c).2 p).val ∈ V ∧ ContDiffOn ℝ s H V ∧
      (fun q => H ((ordinaryCornerChart E c).2 q).val) =ᶠ[𝓝 p]
        (fun q => ((ordinaryCornerChart F d).2 (f q)).val) := by
  dsimp only
  refine ⟨hU.preimage E.linearEquiv.symm.continuous, ?_, ?_, ?_⟩
  · change E.linearEquiv.symm (E.linearEquiv (c p).val) ∈ U
    rwa [E.linearEquiv.symm_apply_apply]
  · exact F.linearEquiv.contDiff.comp_contDiffOn
      (hG.comp E.linearEquiv.symm.contDiff.contDiffOn (fun _ h => h))
  · filter_upwards [he] with q hq
    change F.linearEquiv (G (E.linearEquiv.symm (E.linearEquiv (c q).val))) =
      F.linearEquiv (d (f q)).val
    rw [E.linearEquiv.symm_apply_apply,hq]

theorem mixed_map : mixed_mapType.{u} := by
  intro n m M N _ _ b S B F T hT s f
  constructor
  · rintro ⟨hf,h⟩
    refine ⟨hf,fun c hc e he => orthant_of_expression ?_⟩
    intro p hp hq
    let d := preferredChart B (f p)
    let hd := preferred_mem B (f p)
    let hpd := preferred_source B (f p)
    let e₀ := ordinaryCornerChart F d
    have he₀ := ordinary_mem F hT d hd
    have hp₀ : f p ∈ e₀.2.source := (ordinary_source F d).mpr hpd
    obtain ⟨U,hU,hpU,G,hG,heG⟩ := h c hc d hd p hp hpd
    have hG' : Expression s f c e₀ p :=
      ⟨U,hU,hpU,F.linearEquiv ∘ G,F.linearEquiv.contDiff.comp_contDiffOn hG, by
        filter_upwards [heG] with q hq
        exact congrArg F.linearEquiv hq⟩
    exact expression_comp (f := f) (g := id) hf hG'
      (expr_mono le_top (transition_expr he₀ he hp₀ hq))
  · intro hf
    refine ⟨hf.1,?_⟩
    intro c hc d hd p hp hq
    have hq' := (ordinary_source F d).mpr hq
    obtain ⟨U,hU,hpU,G,hG,heG⟩ := map_expr hf hc (ordinary_mem F hT d hd) hp hq'
    refine ⟨U,hU,hpU,F.linearEquiv.symm ∘ G,F.linearEquiv.symm.contDiff.comp_contDiffOn hG,?_⟩
    filter_upwards [heG] with q hq
    exact (congrArg F.linearEquiv.symm hq).trans (F.linearEquiv.symm_apply_apply _)

private theorem ordinary_map_contDiff {s : ℕ∞} (E : ModelOrthantCoordinates n a)
    (F : ModelOrthantCoordinates m b) (hS : IsOrdinaryRealization A E S)
    (hT : IsOrdinaryRealization B F T) {f : M → N}
    (hf : ManifoldContDiff s A.smoothStructure.val B.smoothStructure.val f) :
    CornerMapContDiff s S T f := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun p => (hf p).1)
  refine ⟨hcont, fun c hc d hd => orthant_of_expression ?_⟩
  intro p hp hq
  let c₀ := preferredChart A p
  let d₀ := preferredChart B (f p)
  let e := ordinaryCornerChart E c₀
  let e' := ordinaryCornerChart F d₀
  have he := ordinary_mem E hS c₀ (preferred_mem A p)
  have he' := ordinary_mem F hT d₀ (preferred_mem B (f p))
  have hp₀ := preferred_source A p
  have hq₀ := preferred_source B (f p)
  have hpe : p ∈ e.2.source := (ordinary_source E c₀).mpr hp₀
  have hqe : f p ∈ e'.2.source := (ordinary_source F d₀).mpr hq₀
  obtain ⟨U,hU,hpU,G,hG,hge⟩ := (hf p).2 c₀ (preferred_mem A p) d₀
    (preferred_mem B (f p)) hp₀ hq₀
  obtain ⟨hV,hpV,hH,hHe⟩ := ordinary_expression E F hU hpU hG hge
  have hmid : Expression s f e e' p :=
    ⟨_,hV,hpV,_,hH,hHe⟩
  exact expression_comp (f := f) (g := id) hcont
    (expression_comp (f := id) (g := f) continuous_id (expr_mono le_top (transition_expr hc he hp hpe)) hmid)
    (expr_mono le_top (transition_expr he' hd hqe hq))

private theorem converted_map_jacobian (E : ModelOrthantCoordinates n a)
    (F : ModelOrthantCoordinates m b) {f : M → N} (hf : Continuous f)
    (p : M) (c : ModelChart n a M) (d : ModelChart m b N)
    (hp : p ∈ c.source) (hq : f p ∈ d.source) {G : Euclidean n → Euclidean m}
    (hG : DifferentiableAt ℝ G (c p).val)
    (he : (fun q => G (c q).val) =ᶠ[𝓝 p] (fun q => (d (f q)).val))
    (w : Euclidean n) :
    coordinateDerivative f (ordinaryCornerChart E c) (ordinaryCornerChart F d) p
      (E.linearEquiv w) = F.linearEquiv (fderiv ℝ G (c p).val w) := by
  let H := F.linearEquiv ∘ G ∘ E.linearEquiv.symm
  have heH : (fun q => H ((ordinaryCornerChart E c).2 q).val) =ᶠ[𝓝 p]
      (fun q => ((ordinaryCornerChart F d).2 (f q)).val) := by
    filter_upwards [he] with q hq
    change F.linearEquiv (G (E.linearEquiv.symm (E.linearEquiv (c q).val))) =
      F.linearEquiv (d (f q)).val
    rw [E.linearEquiv.symm_apply_apply,hq]
  have hdif : DifferentiableAt ℝ G
      (E.linearEquiv.symm ((ordinaryCornerChart E c).2 p).val) := by
    rw [ordinaryCornerChart_val,E.linearEquiv.symm_apply_apply]
    exact hG
  have hF := F.linearEquiv.hasFDerivAt.comp ((ordinaryCornerChart E c).2 p).val
    (hdif.hasFDerivAt.comp _ E.linearEquiv.symm.hasFDerivAt)
  rw [derivative_of_expression ((ordinary_source E c).mpr hp)
    ((ordinary_source F d).mpr hq) hf hF.differentiableAt heH, hF.fderiv]
  change F.linearEquiv (fderiv ℝ G (E.linearEquiv.symm (E.linearEquiv (c p).val))
    (E.linearEquiv.symm (E.linearEquiv w))) = _
  rw [E.linearEquiv.symm_apply_apply,E.linearEquiv.symm_apply_apply]

private theorem ordinary_pullback_of_jacobian (C : CotangentBundle A) (D : CotangentBundle B)
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
    (hT : IsOrdinaryRealization B F T) {f : M → N}
    (L : ∀ p, TangentSpace A p →ₗ[ℝ] TangentSpace B (f p))
    (hL : ∀ (p : M) (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val)
      (d : ModelChart m b N) (hd : d ∈ B.smoothStructure.val) (hp : p ∈ c.source)
      (hq : f p ∈ d.source) (v : TangentSpace A p),
      coordinateDerivative f (ordinaryCornerChart E c) (ordinaryCornerChart F d) p
        (ordinaryCoordinates C E p c hc hp v) = ordinaryCoordinates D F (f p) d hd hq (L p v))
    (α : Field B k) (β : Form T k) (γ : Form S k)
    (h : AgreesWithOrdinary B D F α β) (hγ : IsPullback f β γ) :
    AgreesWithOrdinary A C E (_root_.SmoothManifolds.FormPullbackData.pullbackField A B f L α) γ := by
  intro c hc he p hp hpe v
  let d := preferredChart B (f p)
  let hd := preferred_mem B (f p)
  let hq := preferred_source B (f p)
  let hd' := ordinary_mem F hT d hd
  let hq' := (ordinary_source F d).mpr hq
  rw [hγ (ordinaryCornerChart E c) he (ordinaryCornerChart F d) hd' ⟨p,hpe⟩ hq',
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    h d hd hd' (f p) hq hq', Geo06.FormPullback.pullback_apply]
  simp only [Function.comp_apply]
  congr 1
  funext j
  let X := ordinaryCoordinates C E p c hc hp
  let Y := ordinaryCoordinates D F (f p) d hd hq
  change Y.symm (coordinateDerivative f (ordinaryCornerChart E c) (ordinaryCornerChart F d) p (v j)) =
      L p (X.symm (v j))
  apply Y.injective
  rw [Y.apply_symm_apply]
  have heq := hL p c hc d hd hp hq (X.symm (v j))
  change coordinateDerivative f (ordinaryCornerChart E c) (ordinaryCornerChart F d) p
    (X (X.symm (v j))) = _ at heq
  rw [X.apply_symm_apply] at heq
  exact heq

theorem ordinary_pullback : ordinary_pullbackType.{u} := by
  intro n m M N _ _ a b A B C D E F S T hS hT f hf k α β h
  have hm := ordinary_map_contDiff E F hS hT hf
  refine ⟨hm,?_⟩
  intro γ hγ
  apply ordinary_pullback_of_jacobian C D E F hT
    (Geo06.TangentDifferential.differential A B f hf) _ α β γ h hγ
  intro p c hc d hd hp hq v
  obtain ⟨U,hU,hpU,G,hG,hge⟩ := (hf p).2 c hc d hd hp hq
  have hj := Geo06.TangentDifferential.differential_jacobian A B f hf p
    (Geo06.TangentDifferential.differential A B f hf p)
    (Geo06.TangentDifferential.differential_spec A B f hf p)
    c d hc hd hp hq _ _ (C.tangent.fiberCoordinates.isCoordinates c hc p hp)
    (D.tangent.fiberCoordinates.isCoordinates d hd (f p) hq) U G hU hpU hG hge v
  exact (converted_map_jacobian E F hm.1 p c d hp hq
    ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)) hge _).trans
      (congrArg F.linearEquiv hj).symm

open private finite_coordinates from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CotangentBundles

theorem ordinary_finite_pullback : ordinary_finite_pullbackType.{u} := by
  intro n m M N _ _ a b A B C D E F S T hS hT f hf k α β h
  have hm := ordinary_map_contDiff E F hS hT hf
  refine ⟨hm,?_⟩
  intro X Y γ hγ
  let L p := Specs.Geo06.FormPullback.finiteDifferential A B f p (X p) (Y (f p))
  apply ordinary_pullback_of_jacobian C D E F hT L _ α β γ h hγ
  intro p c hc d hd hp hq v
  obtain ⟨U,hU,hpU,G,hG,hge⟩ := (hf p).2 c hc d hd hp hq
  have hg := (hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by decide)
  have hj := finite_coordinates D C f hf p (X p).fiber (Y (f p)).fiber (X p).equiv (Y (f p)).equiv
    (X p).compatible (Y (f p)).compatible ⟨c,hc⟩ ⟨d,hd⟩ hp hq v
  have heq := _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq
    c (fun q => (d (f q)).val) p hp (fderiv ℝ G (c p).val) ⟨G,hg.hasFDerivAt,hge⟩
  change _root_.SmoothManifolds.FiniteRegularityData.chartDerivative c d f p = _ at heq
  rw [heq] at hj
  exact (converted_map_jacobian E F hm.1 p c d hp hq hg hge _).trans
    (congrArg F.linearEquiv hj).symm

end Ordinary

end Geo06.CornerForms
