import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerForms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import Batteries.Tactic.OpenPrivate

/-! The exterior differential on corner forms, with the ordinary comparison
and the graded derivative laws. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Geo06.CornerExteriorDerivative

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.CovectorData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerStokesData
  _root_.SmoothManifolds.CornerStokesResults _root_.SmoothManifolds.CornerProductData
  _root_.SmoothManifolds.ExteriorDerivativeResults
open Specs.Geo06.CornerForms Specs.Geo06.CornerExteriorDerivative
open Set Filter Module
open scoped Topology

universe u

variable {n m k l : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : CornerManifold n M} {T : CornerManifold m N}

open private form_ext ordinary_source from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerForms

theorem calculus : calculusType.{u} := Geo06.ExteriorDerivative.corner_calculus
theorem formula : formulaType.{u} := Geo06.ExteriorDerivative.corner_formula

theorem extension_independence : extension_independenceType :=
  Geo06.ExteriorDerivative.orthant_extension

private theorem regular_mono {r s : ℕ∞} {ω : Form S k} (hrs : r ≤ s)
    (hω : IsRegularForm s ω) : IsRegularForm r ω := by
  intro c hc p
  obtain ⟨U, hU, hp, F, hF, he⟩ := hω c hc p
  exact ⟨U, hU, hp, F, hF.of_le (by exact_mod_cast hrs), he⟩

private theorem regular_one {ω : Form S k} (hω : IsRegularForm ⊤ ω) :
    IsRegularForm 1 ω := regular_mono le_top hω

private theorem derivative_unique {ω : Form S k} {η β : Form S (k+1)}
    (hη : HasDerivative ω η) (hβ : HasDerivative ω β) : η = β :=
  form_ext fun c hc p => (hη c hc p).trans (hβ c hc p).symm

private theorem derivative_regular {ω : Form S k} {η : Form S (k+1)}
    (hω : IsRegularForm ⊤ ω) (hη : HasDerivative ω η) : IsRegularForm ⊤ η := by
  obtain ⟨β, ⟨hβ, _, _, hreg⟩, _⟩ := calculus ω (regular_one hω)
  rw [derivative_unique hη hβ]
  exact hreg ⊤ ⊤ (by simp) hω

theorem locality : localityType.{u} := by
  intro n k M _ S ω α η β hη hβ c hc p he
  let x := c.2 p.val
  have hpt : x ∈ c.2.target := c.2.map_source p.property
  have hInv : Tendsto c.2.symm (𝓝 x) (𝓝 p.val) := by
    simpa only [ContinuousAt, x, c.2.left_inv p.property] using c.2.symm.continuousAt hpt
  have he' : ∀ᶠ q in 𝓝 p.val, ∀ a : c.2.source, a.val = q → ω.field c hc a = α.field c hc a := by
    rcases p with ⟨p, hp⟩
    change ∀ᶠ a : c.2.source in 𝓝 ⟨p,hp⟩, ω.field c hc a = α.field c hc a at he
    rwa [nhds_subtype_eq_comap, eventually_comap] at he
  have hm : ∀ᶠ y : Orthant n c.1 in 𝓝 x, ambientForm ω c hc y.val = ambientForm α c hc y.val := by
    filter_upwards [c.2.open_target.mem_nhds hpt, hInv.eventually he'] with y hy hy'
    simp only [ambientForm, y.property, dite_true, hy]
    exact hy' ⟨c.2.symm y, c.2.map_target hy⟩ rfl
  have heAmb : ambientForm ω c hc =ᶠ[𝓝[orthantSet n c.1] x.val] ambientForm α c hc := by
    rw [← map_nhds_subtype_val x]
    exact hm
  have hsub : (Subtype.val '' c.2.target : Set (Euclidean n)) ⊆ orthantSet n c.1 := by
    rintro z ⟨y, _, rfl⟩
    exact y.property
  rw [hη c hc p, hβ c hc p]
  exact (heAmb.filter_mono (nhdsWithin_mono _ hsub)).extDerivWithin_eq_of_mem ⟨x,hpt,rfl⟩

theorem naturality : naturalityType.{u} := by
  intro n m k M N _ _ S T f hf ω η α β hω hη hα hβ
  have eqη : η = derivativeForm ω hω :=
    derivative_unique hη (fun _ _ _ => rfl)
  have hf₁ : CornerMapContDiff 1 S T f := by
    refine ⟨hf.1, ?_⟩
    intro c hc d hd p
    obtain ⟨U, hU, hx, F, hF, he⟩ := hf.2 c hc d hd p
    exact ⟨U, hU, hx, F, hF.of_le (by simp), he⟩
  have eqα : α = Geo06.CornerForms.pullback hf ω := by
    obtain ⟨γ, _, hγ⟩ := Geo06.CornerForms.pullback_exists S T k f hf₁ ω
    exact (hγ _ hα).trans (hγ _ (Geo06.CornerForms.pullback_in_chart hf ω)).symm
  have eqβ : β = Geo06.CornerForms.pullback hf η := by
    obtain ⟨γ, _, hγ⟩ := Geo06.CornerForms.pullback_exists S T (k+1) f hf₁ η
    exact (hγ _ hβ).trans (hγ _ (Geo06.CornerForms.pullback_in_chart hf η)).symm
  have hreg := Geo06.CornerForms.pullback_regular S T k f hf 1 ω α hα hω
  have hd : HasDerivative α β := by
    rw [eqβ, eqη, eqα]
    change HasDerivative (cornerPullback hf ω) (cornerPullback hf (derivativeForm ω hω))
    rw [cornerPullback_exteriorDerivative hf ω hω]
    intro c hc p
    rfl
  exact ⟨hreg, hd, fun hs =>
    ⟨Geo06.CornerForms.pullback_regular S T k f hf ⊤ ω α hα hs,
      Geo06.CornerForms.pullback_regular S T (k+1) f hf ⊤ η β hβ (derivative_regular hs hη)⟩⟩

theorem ordinary_agreement : ordinary_agreementType.{u} := by
  intro n k M _ a A C E S hS ω α β hα hα₁ hβ c hc hd p hp hp' v
  have hω := ((Geo06.CornerForms.ordinary_regularity A C E S hS k ω α hα).2 1).mpr hα₁
  have ho := Geo06.ExteriorDerivative.chart_formula C k ω hω c hc p hp
  let d := ordinaryCornerChart E c
  let L := E.linearEquiv.symm
  let x := (d.2 p).val
  have hcoord (q : M) : L (d.2 q).val = (c q).val := E.linearEquiv.symm_apply_apply _
  obtain ⟨U, hU, hpU, G, hG, heG⟩ := hω c hc ⟨p,hp⟩
  let F (z : Euclidean n) := Euclidean.coefficientAlternatingEquiv n k (G z)
  have hF : ContDiffOn ℝ 1 F U :=
    (Euclidean.coefficientAlternatingEquiv n k).toContinuousLinearMap.contDiff.comp_contDiffOn hG
  let V := L ⁻¹' U
  have hV : IsOpen V := hU.preimage L.continuous
  have hxV : x ∈ V := by change L x ∈ U; rwa [hcoord p]
  let H (z : Euclidean n) := (F (L z)).compContinuousLinearMap L.toContinuousLinearMap
  let K : ((Euclidean n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ((Euclidean n) [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L.toContinuousLinearMap
  have hH : ContDiffOn ℝ 1 H V := by
    change ContDiffOn ℝ 1 (K ∘ F ∘ L) V
    exact K.contDiff.comp_contDiffOn (hF.comp L.contDiff.contDiffOn (fun _ hz => hz))
  have heH (q : d.2.source) (hq : (d.2 q.val).val ∈ V) :
      H (d.2 q.val).val = α.field d hd q := by
    have hq' : q.val ∈ c.source := (ordinary_source E c).mp q.property
    have hqU : (c q.val).val ∈ U := by
      change L (d.2 q.val).val ∈ U at hq
      rwa [hcoord] at hq
    ext w
    change Euclidean.coefficientAlternatingEquiv n k (G (L (d.2 q.val).val))
      (fun i => L (w i)) = _
    rw [hcoord, heG ⟨q.val,hq'⟩ hqU]
    let J := C.tangent.fiberCoordinates.equiv c hc q.val hq'
    have heval := @coefficientAlternating_evaluate.{u}
      (TangentSpace A q.val) _ _ n k J (ω q.val) (fun i => L (w i))
    have hcoef :
        (((Pi.basisFun ℝ (Fin n)).map J.symm).dualBasis.exteriorPower k).equivFun (ω q.val) =
          (fun I => coefficients C k c hc ω ⟨q.val,hq'⟩ I) := by
      funext I
      rw [Basis.equivFun_apply]
      rfl
    calc
      _ = Euclidean.coefficientAlternatingEquiv n k
            ((((Pi.basisFun ℝ (Fin n)).map J.symm).dualBasis.exteriorPower k).equivFun
              (ω q.val)) (fun i => L (w i)) :=
        congrArg (fun a : Index n k → ℝ =>
          Euclidean.coefficientAlternatingEquiv n k a (fun i => L (w i))) hcoef.symm
      _ = _ := heval
      _ = _ := (hα c hc hd q.val hq' q.property w).symm
  have hnat : extDeriv H x = (extDeriv F (L x)).compContinuousLinearMap L.toContinuousLinearMap := by
    have hdiff := (hF.contDiffAt (hU.mem_nhds (show L x ∈ U from hxV))).differentiableAt
      (by norm_num)
    have hL : ContDiffAt ℝ (⊤ : ℕ∞) (⇑L.toContinuousLinearMap) x := L.contDiff.contDiffAt
    have hpb := extDeriv_pullback (ω := F) (f := ⇑L.toContinuousLinearMap) hdiff hL (by simp)
    simp only [ContinuousLinearMap.fderiv] at hpb
    exact hpb
  rw [hβ d hd ⟨p,hp'⟩, ambientForm_extension_derivative α d hd ⟨p,hp'⟩ V hV hxV H hH heH, hnat]
  change extDeriv F (L x) (fun i => L (v i)) = _
  rw [hcoord p, ho]
  exact (coordinateDerivative_evaluate_extension C k c hc ω p hp U hU hpU G hG heG
    (fun i => L (v i))).symm

theorem ordinary_target : ordinary_targetType.{u} := by
  intro n m k M N _ _ b S B C E T hT f hf ω hω
  have hf' := (Geo06.CornerForms.mixed_map S B E T hT ⊤ f).mp hf
  obtain ⟨α, hα, _⟩ := (Geo06.CornerForms.ordinary_fields B C E T hT k).1 ω
  have hα₁ := ((Geo06.CornerForms.ordinary_regularity B C E T hT k ω α hα).2 1).mp hω
  obtain ⟨β, ⟨hβ, _, _, _⟩, _⟩ := calculus α hα₁
  have hβ' := ordinary_agreement B C E T hT ω α β hα hα₁ hβ
  let γ := Geo06.CornerForms.pullback hf' α
  let δ := Geo06.CornerForms.pullback hf' β
  have hγ := Geo06.CornerForms.pullback_in_chart hf' α
  have hδ := Geo06.CornerForms.pullback_in_chart hf' β
  obtain ⟨hreg, hd, hs⟩ := naturality f hf' α β γ δ hα₁ hβ hγ hδ
  exact ⟨α, β, γ, δ, hα, hβ', hγ, hδ, hreg, hd, fun hω' =>
    hs (((Geo06.CornerForms.ordinary_regularity B C E T hT k ω α hα).2 ⊤).mp hω')⟩

theorem boundary_restriction : boundary_restrictionType.{u} := by
  intro n k M _ S T hT ω η hω hη
  let hf := _root_.SmoothManifolds.Corners.face_projection_smooth S T hT
  let α := Geo06.CornerForms.pullback hf ω
  let β := Geo06.CornerForms.pullback hf η
  have hα := Geo06.CornerForms.pullback_in_chart hf ω
  have hβ := Geo06.CornerForms.pullback_in_chart hf η
  obtain ⟨hreg, hd, _⟩ := naturality (faceProjection S) hf ω η α β hω hη hα hβ
  exact ⟨α, β, hα, hβ, hreg, hd⟩

theorem zero_dimension : zero_dimensionType.{u} := by
  intro k M _ S ω η hη c hc p
  ext v
  exact (η.field c hc p).toAlternatingMap.map_coord_zero 0 (Subsingleton.elim _ _)

theorem degree_zero : degree_zeroType.{u} := by
  intro n M _ S ω η hη c hc p v
  let s := (Subtype.val '' c.2.target : Set (Euclidean n))
  have hs : UniqueDiffWithinAt ℝ s (c.2 p.val).val :=
    _root_.SmoothManifolds.CornerStokesResults.uniqueDiffOn_orthantDomain c.2.open_target _ ⟨c.2 p.val, c.2.map_source p.property, rfl⟩
  have he : ambientForm ω c hc = fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Euclidean n) (Fin 0)
        (ambientForm ω c hc x Fin.elim0) := by
    funext x
    ext w
    exact congrArg (ambientForm ω c hc x) (Subsingleton.elim w Fin.elim0)
  rw [hη c hc p]
  conv_lhs => rw [he]
  rw [extDerivWithin_constOfIsEmpty _ hs]
  rfl

theorem linearity : linearityType.{u} := by
  intro n k M _ S ω α γ η β δ t hω hα hη hβ hδ hγ c hc p
  let s := (Subtype.val '' c.2.target : Set (Euclidean n))
  let x := (c.2 p.val).val
  have hx : x ∈ s := ⟨c.2 p.val, c.2.map_source p.property, rfl⟩
  have hs : UniqueDiffWithinAt ℝ s x := _root_.SmoothManifolds.CornerStokesResults.uniqueDiffOn_orthantDomain c.2.open_target _ hx
  have he : ambientForm γ c hc = fun x => ambientForm ω c hc x + t • ambientForm α c hc x := by
    funext y
    classical
    by_cases hy : y ∈ orthantSet n c.1
    · by_cases ht : (⟨y, hy⟩ : Orthant n c.1) ∈ c.2.target
      · simpa only [ambientForm, hy, ht, dite_true] using
          hγ c hc ⟨c.2.symm ⟨y,hy⟩, c.2.map_target ht⟩
      · simp [ambientForm, hy, ht]
    · simp [ambientForm, hy]
  have hF := (ambientForm_contDiffOn ω 1 hω c hc).differentiableOn (by simp) x hx
  have hG := (ambientForm_contDiffOn α 1 hα c hc).differentiableOn (by simp) x hx
  have hK : DifferentiableWithinAt ℝ (fun y => t • ambientForm α c hc y) s x :=
    hG.const_smul t
  rw [hδ c hc p, hη c hc p, hβ c hc p, he, extDerivWithin_fun_add hs hF hK,
    extDerivWithin_fun_smul t _ hs]

theorem linear_combination : linear_combinationType.{u} := by
  intro n k M _ S r ω α η β t hr hω hα hη hβ
  let γ : Form S k :=
    { field := fun c hc p => ω.field c hc p + t • α.field c hc p
      compatible := by
        intro c d hc hd p hp hq H
        rw [ω.compatible c d hc hd p hp hq H, α.compatible c d hc hd p hp hq H]
        ext v
        simp }
  have hγ : IsRegularForm r γ := by
    intro c hc p
    obtain ⟨U,hU,hpU,F,hF,heF⟩ := hω c hc p
    obtain ⟨V,hV,hpV,G,hG,heG⟩ := hα c hc p
    refine ⟨U ∩ V,hU.inter hV,⟨hpU,hpV⟩,fun x => F x + t • G x,
      (hF.mono inter_subset_left).add ((hG.mono inter_subset_right).const_smul t),?_⟩
    intro q hq
    change F (c.2 q.val).val + t • G (c.2 q.val).val = ω.field c hc q + t • α.field c hc q
    rw [heF q hq.1, heG q hq.2]
  obtain ⟨δ, ⟨hδ, _, _, _⟩, _⟩ := calculus γ (regular_mono hr hγ)
  refine ⟨γ,δ,hγ,hδ, fun c hc p => ⟨rfl,?_⟩⟩
  exact linearity ω α γ η β δ t (regular_mono hr hω) (regular_mono hr hα)
    hη hβ hδ (fun _ _ _ => rfl) c hc p

theorem square : squareType.{u} := by
  intro n k M _ S ω η β hω hη hβ c hc p
  obtain ⟨U, hU, hp, F, hF, he⟩ := hω c hc p
  have hF₁ : ContDiffOn ℝ 1 F U := hF.of_le (by simp)
  have hD : ContDiffOn ℝ 1 (extDeriv F) U :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euclidean n) ℝ).contDiff.comp_contDiffOn
      (hF.fderiv_of_isOpen hU (by simp))
  have heD (q : c.2.source) (hq : (c.2 q.val).val ∈ U) :
      extDeriv F (c.2 q.val).val = η.field c hc q :=
    (ambientForm_extension_derivative ω c hc q U hU hq F hF₁ he).symm.trans (hη c hc q).symm
  rw [hβ c hc p, ambientForm_extension_derivative η c hc p U hU hp _ hD heD]
  exact extDeriv_extDeriv_apply (hF.contDiffAt (hU.mem_nhds hp)) (by simp)

abbrev coordinateExterior : coordinateExteriorType := @coordinateExteriorValue

open CoefficientCalculus (coefficientSynthesis coefficientWedge)
open private dual_exterior_basis_evaluate from MathGenome.Internal.SmoothManifoldCalculus.Geo06.DifferentialForms

private theorem coordinateExterior_of_coefficients (a : Index n k → ℝ) :
    coordinateExteriorValue (Euclidean.coefficientAlternatingEquiv n k a) = coefficientSynthesis n k a := by
  unfold coordinateExteriorValue coefficientSynthesis CoefficientCalculus.coefficientBasis
  apply congrArg ((Pi.basisFun ℝ (Fin n)).exteriorPower k).equivFun.symm
  funext I
  let b := (Pi.basisFun ℝ (Fin n)).dualBasis.exteriorPower k
  have he := dual_exterior_basis_evaluate (Pi.basisFun ℝ (Fin n)) k (b.equivFun.symm a) I
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at he
  change evaluate (Euclidean n) k (b.equivFun.symm a)
    (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1) = a I
  simpa only [Pi.basisFun_apply] using he.symm

private theorem coordinateExterior_extDeriv (F : Euclidean n → Index n k → ℝ)
    (x : Euclidean n) (hF : DifferentiableAt ℝ F x) :
    coordinateExteriorValue (extDeriv ((Euclidean.coefficientAlternatingEquiv n k).toContinuousLinearMap ∘ F) x) =
      standardDerivativeExpression n k (fun I => fderiv ℝ (fun z => F z I) x) := by
  change coordinateExteriorValue (extDeriv (fun z => Euclidean.coefficientAlternatingEquiv n k (F z)) x) = _
  rw [Euclidean.extDeriv_coefficientAlternatingEquiv F x hF, coordinateExterior_of_coefficients]
  exact ((Pi.basisFun ℝ (Fin n)).exteriorPower (k+1)).equivFun.symm_apply_apply _

private theorem wedge_coefficients {ω : Form S k} {α : Form S l} {γ : Form S (k+l)}
    (hw : IsWedge ω α γ) (c : CornerChart n M) (hc : c ∈ S.atlas) (p : c.2.source)
    (a : Index n k → ℝ) (b : Index n l → ℝ)
    (ha : Euclidean.coefficientAlternatingEquiv n k a = ω.field c hc p)
    (hb : Euclidean.coefficientAlternatingEquiv n l b = α.field c hc p) :
    Euclidean.coefficientAlternatingEquiv n (k+l) (coefficientWedge n k l a b) =
      γ.field c hc p := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hw c hc p
  let b₀ := (Pi.basisFun ℝ (Fin n)).dualBasis
  have he (j : ℕ) (ξ : Fiber (Euclidean n) j) :
      (Euclidean.coefficientAlternatingEquiv n j
        ((b₀.exteriorPower j).equivFun ξ)).toAlternatingMap = evaluate (Euclidean n) j ξ := by
    change evaluate (Euclidean n) j
      ((b₀.exteriorPower j).equivFun.symm ((b₀.exteriorPower j).equivFun ξ)) = _
    rw [LinearEquiv.symm_apply_apply]
  have ha' : (b₀.exteriorPower k).equivFun x = a := by
    apply (Euclidean.coefficientAlternatingEquiv n k).injective
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [he, hx, ha]
  have hb' : (b₀.exteriorPower l).equivFun y = b := by
    apply (Euclidean.coefficientAlternatingEquiv n l).injective
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [he, hy, hb]
  rw [← ha', ← hb', ← CoefficientCalculus.exterior_coefficients_wedge b₀ x y]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [he, hxy]

theorem leibniz : leibnizType.{u} := by
  intro n k l M _ S ω α γ η β δ hω hα hw hη hβ hδ c hc p
  obtain ⟨U,hU,hpU,f,hf,hef⟩ := regular_one hω c hc p
  obtain ⟨V,hV,hpV,g,hg,heg⟩ := regular_one hα c hc p
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  let x := (c.2 p.val).val
  have hx : x ∈ W := ⟨hpU,hpV⟩
  let F (z : Euclidean n) := (Euclidean.coefficientAlternatingEquiv n k).symm (f z)
  let G (z : Euclidean n) := (Euclidean.coefficientAlternatingEquiv n l).symm (g z)
  have hF : ContDiffOn ℝ 1 F W :=
    (Euclidean.coefficientAlternatingEquiv n k).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hf.mono inter_subset_left)
  have hG : ContDiffOn ℝ 1 G W :=
    (Euclidean.coefficientAlternatingEquiv n l).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hg.mono inter_subset_right)
  let H (z : Euclidean n) := coefficientWedge n k l (F z) (G z)
  have hH : ContDiffOn ℝ 1 H W :=
    ((coefficientWedge n k l).contDiff.comp_contDiffOn hF).clm_apply hG
  have heF (q : c.2.source) (hq : (c.2 q.val).val ∈ W) :
      Euclidean.coefficientAlternatingEquiv n k (F (c.2 q.val).val) = ω.field c hc q := by
    dsimp only [F]
    rw [ContinuousLinearEquiv.apply_symm_apply, hef q hq.1]
  have heG (q : c.2.source) (hq : (c.2 q.val).val ∈ W) :
      Euclidean.coefficientAlternatingEquiv n l (G (c.2 q.val).val) = α.field c hc q := by
    dsimp only [G]
    rw [ContinuousLinearEquiv.apply_symm_apply, heg q hq.2]
  have heH (q : c.2.source) (hq : (c.2 q.val).val ∈ W) :
      Euclidean.coefficientAlternatingEquiv n (k+l) (H (c.2 q.val).val) = γ.field c hc q :=
    wedge_coefficients hw c hc q _ _ (heF q hq) (heG q hq)
  have hdiffF := (hF.contDiffAt (hW.mem_nhds hx)).differentiableAt (by norm_num)
  have hdiffG := (hG.contDiffAt (hW.mem_nhds hx)).differentiableAt (by norm_num)
  have hdiffH := (hH.contDiffAt (hW.mem_nhds hx)).differentiableAt (by norm_num)
  rw [hδ c hc p, hη c hc p, hβ c hc p,
    ambientForm_extension_derivative γ c hc p W hW hx _
      ((Euclidean.coefficientAlternatingEquiv n (k+l)).toContinuousLinearMap.contDiff.comp_contDiffOn hH) heH,
    ambientForm_extension_derivative ω c hc p W hW hx _
      ((Euclidean.coefficientAlternatingEquiv n k).toContinuousLinearMap.contDiff.comp_contDiffOn hF) heF,
    ambientForm_extension_derivative α c hc p W hW hx _
      ((Euclidean.coefficientAlternatingEquiv n l).toContinuousLinearMap.contDiff.comp_contDiffOn hG) heG,
    ← heF p hx, ← heG p hx,
    coordinateExterior_extDeriv H x hdiffH, coordinateExterior_extDeriv F x hdiffF,
    coordinateExterior_extDeriv G x hdiffG, coordinateExterior_of_coefficients,
    coordinateExterior_of_coefficients]
  simpa only [H, exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul] using
    CoefficientCalculus.coordinate_derivative_leibniz F G x hdiffF hdiffG

section OpenRestriction

open _root_.SmoothManifolds.Corners

abbrev openSubsetAtlas : openSubsetAtlasType.{u} := @openSubsetAtlasValue.{u}

private theorem restrict_coordinate {i : Fin (n+1)} {j : Fin (m+1)}
    {s t : Set (Orthant n i)} {f g : Orthant n i → Orthant m j}
    (h : OrthantMapContDiffOn ⊤ s (fun x => f x.val))
    (hst : t ⊆ s) (he : EqOn f g t) :
    OrthantMapContDiffOn ⊤ t (fun x => g x.val) := by
  intro p
  obtain ⟨U,hU,hp,F,hF,hEq⟩ := h ⟨p.val, hst p.property⟩
  refine ⟨U,hU,hp,F,hF,?_⟩
  intro q hq
  exact (hEq ⟨q.val,hst q.property⟩ hq).trans (congrArg Subtype.val (he q.property))

private def restrictChart (s : Set M) (hs : IsOpen s) (hne : Nonempty s)
    (c : CornerChart n M) : CornerChart n s :=
  ⟨c.1, c.2.subtypeRestr (s := ⟨s,hs⟩) hne⟩

private theorem restricted_transition {s : Set M} (hs : IsOpen s) (hne : Nonempty s)
    {c d : CornerChart n M} (h : CornerCompatible c d) :
    let a := restrictChart s hs hne c
    let b := restrictChart s hs hne d
    OrthantMapContDiffOn ⊤ (a.2.symm.trans b.2).source
      (fun x => (a.2.symm.trans b.2) x.val) := by
  dsimp only
  let a := restrictChart s hs hne c
  let b := restrictChart s hs hne d
  have heq (x : Orthant n c.1) (hx : x ∈ a.2.target) :
      (a.2.symm x).val = c.2.symm x :=
    c.2.subtypeRestr_symm_apply hne hx
  refine restrict_coordinate h.1 (t := (a.2.symm.trans b.2).source) ?_ ?_
  · intro x hx
    change x ∈ a.2.target ∧ a.2.symm x ∈ b.2.source at hx
    refine ⟨c.2.subtypeRestr_target_subset hne hx.1, ?_⟩
    have hdx := hx.2
    change a.2.symm x ∈ (d.2.subtypeRestr (s := ⟨s,hs⟩) hne).source at hdx
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hdx
    change c.2.symm x ∈ d.2.source
    simpa only [mem_preimage, heq x hx.1] using hdx
  · intro x hx
    change x ∈ a.2.target ∧ a.2.symm x ∈ b.2.source at hx
    change d.2 (c.2.symm x) = d.2 ((a.2.symm x).val)
    rw [heq x hx.1]

private theorem restricted_atlas (S : CornerManifold n M) (s : Set M) (hs : IsOpen s) :
    IsSmoothCornerAtlas (openSubsetAtlasValue S s hs) := by
  constructor
  · intro p
    obtain ⟨c,hc,hp⟩ := S.maximal.1.1 p.val
    refine ⟨restrictChart s hs ⟨p⟩ c, ⟨⟨p⟩,c,hc,rfl⟩, ?_⟩
    change p ∈ (c.2.subtypeRestr (s := ⟨s,hs⟩) ⟨p⟩).source
    simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  · rintro _ ⟨hne,c,hc,rfl⟩ _ ⟨hne',d,hd,rfl⟩
    have h := S.maximal.1.2 c hc d hd
    refine ⟨restricted_transition hs hne h, ?_⟩
    let e := (c.2.subtypeRestr (s := ⟨s,hs⟩) hne).symm.trans
      (d.2.subtypeRestr (s := ⟨s,hs⟩) hne')
    change OrthantMapContDiffOn ⊤ e.symm.source (fun x => e.symm x.val)
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    exact restricted_transition hs hne (cornerCompatible_symm h)

theorem open_restriction : open_restrictionType.{u} := by
  intro n M _ S s hs
  let : T2Space M := S.hausdorff
  let : SecondCountableTopology M := S.secondCountable
  let A := openSubsetAtlasValue S s hs
  have hA : IsSmoothCornerAtlas A := restricted_atlas S s hs
  let R : CornerManifold n s :=
    ⟨inferInstance, inferInstance, cornerMaximalExtension A, cornerMaximalExtension_isMaximal hA⟩
  have hi : CornerMapContDiff ⊤ R S Subtype.val := by
    refine ⟨continuous_subtype_val, ?_⟩
    intro c hc d hd
    apply cornerCoordinateSmooth_of_cover hA.1 c hc d Subtype.val
    rintro _ ⟨hne,a,ha,rfl⟩
    let a' := restrictChart s hs hne a
    refine restrict_coordinate (S.maximal.1.2 a ha d hd).1 (f := a.2.symm.trans d.2)
      (g := fun x => d.2 (a'.2.symm x).val) ?_ ?_
    · intro x hx
      have he := a.2.subtypeRestr_symm_apply (U := ⟨s,hs⟩) hne hx.1
      refine ⟨a.2.subtypeRestr_target_subset hne hx.1, ?_⟩
      change a.2.symm x ∈ d.2.source
      rw [← he]
      exact hx.2
    · intro x hx
      exact congrArg d.2 (a.2.subtypeRestr_symm_apply (U := ⟨s,hs⟩) hne hx.1).symm
  refine ⟨R,rfl,hi,?_⟩
  intro k ω η hω hη
  let α := Geo06.CornerForms.pullback hi ω
  let β := Geo06.CornerForms.pullback hi η
  have hα := Geo06.CornerForms.pullback_in_chart hi ω
  have hβ := Geo06.CornerForms.pullback_in_chart hi η
  obtain ⟨hreg,hd,_⟩ := naturality Subtype.val hi ω η α β hω hη hα hβ
  exact ⟨α,β,hα,hβ,hreg,hd⟩

end OpenRestriction

end Geo06.CornerExteriorDerivative
