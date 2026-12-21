import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantMetrics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.CompactInner
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.DotProduct

open Function Set Bundle FiberBundle

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open scoped ContDiff Manifold BigOperators

namespace GeoEleven

open Specs.GeoEleven.InvariantMetrics
open Specs.GeoEleven.InvariantTensors
open Specs.GeoEleven.TensorFields
open Specs.GeoEleven.RiemannianDefs

noncomputable section

private def twoSlots {V : Type*} [AddCommGroup V] [Module ℝ V] (v w : V) :
    ∀ i, TensorSlotValue 0 2 V i
  | .inl i => Fin.elim0 i
  | .inr i => if i = 0 then v else w

private def tensorOfBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) : TensorValue 0 2 V := by
  classical
  refine MultilinearMap.mk' (fun a => b (a (.inr 0)) (a (.inr 1))) ?_ ?_
  · intro a i v w
    rcases i with i | i
    · exact Fin.elim0 i
    · fin_cases i <;> simp [Function.update]
      · exact LinearMap.congr_fun (map_add b (v : V) (w : V)) (a (.inr 1))
      · exact map_add (b (a (.inr 0))) (v : V) (w : V)
  · intro a i c v
    rcases i with i | i
    · exact Fin.elim0 i
    · fin_cases i <;> simp [Function.update]
      · exact LinearMap.congr_fun (map_smul b c (v : V)) (a (.inr 1))
      · exact map_smul (b (a (.inr 0))) c (v : V)

private theorem tensorOfBilin_injective {V : Type*} [AddCommGroup V] [Module ℝ V] :
    Injective (tensorOfBilin (V := V)) := by
  intro b c h
  ext v w
  have := congrArg (fun T : TensorValue 0 2 V => T (twoSlots v w)) h
  simpa [tensorOfBilin, twoSlots] using this

private theorem slots_update_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DecidableEq (Fin 0 ⊕ Fin 2)] (v w u : V) :
    Function.update (twoSlots v w) (.inr 0) u = twoSlots u w := by
  classical
  funext i
  rcases i with i | i
  · exact Fin.elim0 i
  · fin_cases i <;> simp [twoSlots, Function.update] <;> rfl

private theorem slots_update_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DecidableEq (Fin 0 ⊕ Fin 2)] (v w u : V) :
    Function.update (twoSlots v w) (.inr 1) u = twoSlots v u := by
  classical
  funext i
  rcases i with i | i
  · exact Fin.elim0 i
  · fin_cases i <;> simp [twoSlots, Function.update] <;> rfl

private theorem tensorOfBilin_surjective {V : Type*} [AddCommGroup V] [Module ℝ V] :
    Surjective (tensorOfBilin (V := V)) := by
  classical
  intro T
  let b : LinearMap.BilinForm ℝ V :=
    LinearMap.mk₂ ℝ (fun v w => T (twoSlots v w))
      (fun v w u => (congrArg T (slots_update_left v u (v + w))).symm.trans <|
        (T.map_update_add (twoSlots v u) (.inr 0) v w).trans <|
          congrArg₂ (· + ·) (congrArg T (slots_update_left v u v))
            (congrArg T (slots_update_left v u w)))
      (fun c v w => (congrArg T (slots_update_left v w (c • v))).symm.trans <|
        (T.map_update_smul (twoSlots v w) (.inr 0) c v).trans <|
          congrArg (c • ·) (congrArg T (slots_update_left v w v)))
      (fun v w u => (congrArg T (slots_update_right v w (w + u))).symm.trans <|
        (T.map_update_add (twoSlots v w) (.inr 1) w u).trans <|
          congrArg₂ (· + ·) (congrArg T (slots_update_right v w w))
            (congrArg T (slots_update_right v w u)))
      (fun c v w => (congrArg T (slots_update_right v w (c • w))).symm.trans <|
        (T.map_update_smul (twoSlots v w) (.inr 1) c w).trans <|
          congrArg (c • ·) (congrArg T (slots_update_right v w w)))
  refine ⟨b, MultilinearMap.ext fun a => ?_⟩
  change T (twoSlots (a (.inr 0)) (a (.inr 1))) = T a
  congr 1
  funext i
  rcases i with i | i
  · exact Fin.elim0 i
  · fin_cases i <;> simp [twoSlots]

private theorem tensorOfBilin_congr {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (b : LinearMap.BilinForm ℝ V) :
    tensorTransportValue e (tensorOfBilin b) = tensorOfBilin (LinearMap.BilinForm.congr e b) := by
  ext a
  rfl

private theorem fixed_iff_transport {K V : Type*} [Group K] [AddCommGroup V] [Module ℝ V]
    (ρ : K →* (V ≃ₗ[ℝ] V)) (b : LinearMap.BilinForm ℝ V) :
    Fixed ρ b ↔ ∀ h, tensorTransportValue (ρ h) (tensorOfBilin b) = tensorOfBilin b := by
  constructor
  · intro hb h
    rw [tensorOfBilin_congr]
    congr 1
    ext v w
    change b ((ρ h).symm v) ((ρ h).symm w) = b v w
    simpa only [LinearEquiv.apply_symm_apply] using (hb h ((ρ h).symm v) ((ρ h).symm w)).symm
  · intro hb h v w
    have he := hb h
    rw [tensorOfBilin_congr] at he
    have he' := tensorOfBilin_injective he
    have hval := LinearMap.congr_fun (LinearMap.congr_fun he' (ρ h v)) (ρ h w)
    simpa only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply] using hval.symm

private theorem positive_congr {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (b : LinearMap.BilinForm ℝ V) :
    Positive (LinearMap.BilinForm.congr e b) ↔ Positive b := by
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨⟨fun v w => ?_⟩, fun v hv => ?_⟩
    · simpa only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply]
        using hs.eq (e v) (e w)
    · simpa only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply]
        using hp (e v) (by simpa using hv)
  · rintro ⟨hs, hp⟩
    exact ⟨⟨fun v w => hs.eq (e.symm v) (e.symm w)⟩,
      fun v hv => hp (e.symm v) (by simpa using hv)⟩

private theorem signature_congr {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (b : LinearMap.BilinForm ℝ V) (p q : ℕ) :
    Signature p q (LinearMap.BilinForm.congr e b) ↔ Signature p q b := by
  unfold Signature
  rw [LinearMap.BilinForm.nondegenerate_congr_iff, hasTensorInertia_congr e b]
  apply and_congr_left'
  constructor
  · intro h
    exact ⟨fun v w => by
      simpa only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply] using h.eq (e v) (e w)⟩
  · intro h
    exact ⟨fun v w => h.eq (e.symm v) (e.symm w)⟩

section Quotient

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (H : Subgroup G) [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

local notation "Q" => (G ⧸ H)
local notation "IG" => 𝓘(ℝ, E)
local notation "IQ" => 𝓘(ℝ, F)
local notation "o" => (QuotientGroup.mk (1 : G) : Q)
local notation "Form" => TangentBilinearForm (M := Q) IQ

/-- Linear forms on each finite-dimensional tangent fiber are automatically continuous. -/
private def continuousForm (x : Q) (b : LinearMap.BilinForm ℝ (TangentSpace IQ x)) :
    TangentSpace IQ x →L[ℝ] TangentSpace IQ x →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (TangentSpace IQ x) :=
    inferInstanceAs (FiniteDimensional ℝ F)
  let lift : (TangentSpace IQ x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace IQ x →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
  exact LinearMap.toContinuousLinearMap (lift.toLinearMap.comp b)

private theorem algebraic_continuousForm (x : Q)
    (b : LinearMap.BilinForm ℝ (TangentSpace IQ x)) :
    algebraicForm (continuousForm H x b) = b := by
  ext v w
  rfl

private theorem algebraicForm_injective (x : Q) :
    Injective (algebraicForm (V := TangentSpace IQ x)) := by
  intro b c h
  ext v w
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

private def tensorOfField (b : Form) : TensorFieldValue 0 2 F Q :=
  fun x => tensorOfBilin (algebraicForm (b x))

private theorem tensorOfField_injective : Injective (tensorOfField (F := F) H) := by
  intro b c h
  funext x
  exact algebraicForm_injective H x (tensorOfBilin_injective (congrFun h x))

private theorem tensorOfField_surjective : Surjective (tensorOfField (F := F) H) := by
  intro T
  choose b hb using fun x : Q => tensorOfBilin_surjective (T x)
  exact ⟨fun x => continuousForm H x (b x), funext fun x => by
    simpa only [tensorOfField, algebraic_continuousForm] using hb x⟩

open private contMDiffAt_pullbackBilinear from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs

private theorem tensorOfField_smooth (b : Form) :
    TensorFieldSmoothValue (tensorOfField (F := F) H b) ↔ b.Smooth := by
  constructor
  · intro h
    apply (TangentBilinearForm.smooth_iff_coefficients (Module.finBasis ℝ F) b).2
    intro p i j
    have hc := h p (twoSlots (Module.finBasis ℝ F i) (Module.finBasis ℝ F j))
      p (mem_chart_source F p)
    apply (hc.contMDiffAt ((chartAt F p).open_source.mem_nhds (mem_chart_source F p))).congr_of_eventuallyEq
    filter_upwards [((chartAt F p).open_source.mem_nhds (mem_chart_source F p))] with x hx
    rfl
  · intro h p a x hx
    let τ := trivializationAt F (TangentSpace IQ) p
    have hx' : x ∈ τ.baseSet := hx
    have hcoeff : ContMDiffAt IQ 𝓘(ℝ) ∞
        (fun y => tensorInTangentChartValue (tensorOfField (F := F) H b) p y a) x := by
      have hs : ContMDiffAt IQ 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
          (TangentBilinearForm.inFrame b p) x := by
        let τ' := trivializationAt F (TangentSpace IQ) x
        have hx'' : x ∈ τ'.baseSet := mem_baseSet_trivializationAt F _ x
        have hA : ContMDiffAt IQ 𝓘(ℝ, F →L[ℝ] F) ∞
            (fun y => (τ.coordChangeL ℝ τ' y : F →L[ℝ] F)) x :=
          contMDiffAt_coordChangeL hx' hx''
        apply (contMDiffAt_pullbackBilinear hA (h x)).congr_of_eventuallyEq
        filter_upwards [τ.open_baseSet.mem_nhds hx', τ'.open_baseSet.mem_nhds hx''] with y hy hy'
        ext v w
        have hcoord (u : F) : τ'.symmL ℝ y (τ.coordChangeL ℝ τ' y u) = τ.symmL ℝ y u := by
          rw [τ.coordChangeL_apply (R := ℝ) τ' ⟨hy, hy'⟩, ← τ.symmL_apply (R := ℝ) hy]
          rw [← τ'.continuousLinearMapAt_apply_of_mem ℝ hy',
            τ'.symmL_continuousLinearMapAt hy']
        change b y (τ.symmL ℝ y v) (τ.symmL ℝ y w) =
          b y (τ'.symmL ℝ y (τ.coordChangeL ℝ τ' y v))
            (τ'.symmL ℝ y (τ.coordChangeL ℝ τ' y w))
        rw [hcoord, hcoord]
      exact (hs.clm_apply contMDiffAt_const).clm_apply contMDiffAt_const
    exact hcoeff.contMDiffWithinAt

private theorem tensorOfField_invariant (hs : ContMDiffSMul IG IQ ∞ G Q) (b : Form) :
    (∀ g, TensorFieldInvariantUnderValue (cosetLeftValue (E := E) (F := F) H hs g) (tensorOfField (F := F) H b)) ↔
      Invariant (E := E) H hs b := by
  have h (g : G) (x : Q) :
      tensorPullbackValue (cosetLeftValue (E := E) (F := F) H hs g) (tensorOfField (F := F) H b) x =
        tensorOfField (F := F) H (pullbackTangentFormValue (I := IQ) (J := IQ) (cosetLeftValue (E := E) (F := F) H hs g) b) x := by
    ext a
    rfl
  constructor
  · intro hb g
    apply tensorOfField_injective (F := F) H
    exact (funext (h g)).symm.trans (hb g)
  · intro hb g
    exact (funext (h g)).trans (congrArg (tensorOfField (F := F) H) (hb g))

private theorem form_at_coset (hs : ContMDiffSMul IG IQ ∞ G Q) (b : Form) (hb : Invariant (E := E) H hs b) (g : G) :
    algebraicForm (b (QuotientGroup.mk g : Q)) =
      LinearMap.BilinForm.congr (cosetLeftDerivativeValue (E := E) H hs g o) (algebraicForm (b o)) := by
  apply tensorOfBilin_injective
  have h := (tensorFieldInvariantUnder_iff_transport (cosetLeftValue (E := E) (F := F) H hs g)
    (tensorOfField (F := F) H b)).1 ((tensorOfField_invariant (E := E) H hs b).2 hb g) o
  change tensorTransportValue (cosetLeftDerivativeValue (E := E) H hs g o) (tensorOfField (F := F) H b o) =
    tensorOfField (F := F) H b (QuotientGroup.mk (g * 1)) at h
  let T : G → TensorValue 0 2 F := fun k => by
    exact tensorOfField (F := F) H b (QuotientGroup.mk k)
  have ht : T g = T (g * 1) := congrArg T (mul_one g).symm
  exact ht.trans (h.symm.trans (tensorOfBilin_congr _ _))

private theorem bilinearCorrespondence (hs : ContMDiffSMul IG IQ ∞ G Q) (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace IQ o) (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
    (hc : Correspondence (E := E) H 0 2 hs A e ρ) :
    ∃ L : {b : Form // b.Smooth ∧ Invariant (E := E) H hs b} ≃
        {b : LinearMap.BilinForm ℝ (E ⧸ A) // Fixed ρ b},
      ∀ b, (L b).val = LinearMap.BilinForm.congr e.symm (algebraicForm (b.val o)) := by
  obtain ⟨fields, fixed, eval, hfields, hfixed, heval, _⟩ := hc
  let fieldEquiv := Equiv.ofBijective (tensorOfField (F := F) H)
    ⟨tensorOfField_injective (F := F) H, tensorOfField_surjective (F := F) H⟩
  let fixedEquiv := Equiv.ofBijective (tensorOfBilin (V := E ⧸ A))
    ⟨tensorOfBilin_injective, tensorOfBilin_surjective⟩
  let L₁ : {b : Form // b.Smooth ∧ Invariant (E := E) H hs b} ≃ fields :=
    fieldEquiv.subtypeEquiv fun b =>
      (and_congr (tensorOfField_smooth H b).symm
        (tensorOfField_invariant H hs b).symm).trans (hfields (tensorOfField H b)).symm
  let L₂ : {b : LinearMap.BilinForm ℝ (E ⧸ A) // Fixed ρ b} ≃ fixed :=
    fixedEquiv.subtypeEquiv fun b => (fixed_iff_transport ρ b).trans (hfixed _).symm
  let L := L₁.trans (eval.toEquiv.trans L₂.symm)
  refine ⟨L, fun b => tensorOfBilin_injective ?_⟩
  have h := congrArg Subtype.val (L₂.apply_symm_apply (eval (L₁ b)))
  change tensorOfBilin (L b).val = (eval (L₁ b)).val at h
  exact h.trans ((heval (L₁ b)).trans (tensorOfBilin_congr e.symm (algebraicForm (b.val o))))

private theorem form_at_coset_eval (hs : ContMDiffSMul IG IQ ∞ G Q) (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace IQ o) (b : Form) (hb : Invariant (E := E) H hs b) (g : G) :
    algebraicForm (b (QuotientGroup.mk g : Q)) =
      LinearMap.BilinForm.congr (e.trans (cosetLeftDerivativeValue (E := E) H hs g o))
        (LinearMap.BilinForm.congr e.symm (algebraicForm (b o))) := by
  rw [form_at_coset (E := E) H hs b hb g]
  symm
  rw [LinearMap.BilinForm.congr_congr, ← LinearEquiv.trans_assoc,
    LinearEquiv.symm_trans_self, LinearEquiv.refl_trans]

private def riemannianEquiv (hs : ContMDiffSMul IG IQ ∞ G Q) :
    {g : RiemannianMetricData (M := Q) IQ // Invariant (E := E) H hs g.inner} ≃
      {b : Form // (b.Smooth ∧ Invariant (E := E) H hs b) ∧ ∀ x, Positive (algebraicForm (b x))} where
  toFun g := ⟨g.val.inner, ⟨g.val.smooth, g.property⟩, fun x => ⟨⟨g.val.symm x⟩, g.val.pos x⟩⟩
  invFun b := ⟨⟨b.val, fun x => (b.property.2 x).1.eq,
    fun x => (b.property.2 x).2, b.property.1.1⟩, b.property.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Quotient

private theorem exists_fixed_positive
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G) (hH : IsCompact (H : Set G))
    (A : Submodule ℝ E) (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
    (hρ : ∀ (h : H) (v : E), ρ h (A.mkQ v) =
      A.mkQ (Specs.GeoEleven.Adjoint.adjointLinearValue (h : G) v)) :
    ∃ b : LinearMap.BilinForm ℝ (E ⧸ A), Fixed ρ b ∧ Positive b := by
  classical
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : TopologicalSpace (E ⧸ A) := moduleTopology ℝ (E ⧸ A)
  letI : IsModuleTopology ℝ (E ⧸ A) := ⟨rfl⟩
  letI : ContinuousAdd (E ⧸ A) := IsModuleTopology.toContinuousAdd ℝ (E ⧸ A)
  letI := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  obtain ⟨lift, hlift⟩ := A.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.mkQ_surjective)
  have hl (v : E ⧸ A) : A.mkQ (lift v) = v := LinearMap.congr_fun hlift v
  -- A linear section of the quotient projection gives a continuous lift of the vectors.
  have hcont : Continuous (fun p : H × (E ⧸ A) => ρ p.1 p.2) := by
    have ha : Continuous (fun h : H => adjointLinear (E := E) (h : G)) :=
      (contMDiff_adjointLinear (E := E) (G := G)).continuous.comp continuous_subtype_val
    have hc := (IsModuleTopology.continuous_of_linearMap A.mkQ).comp
      ((ha.comp continuous_fst).clm_apply
        ((IsModuleTopology.continuous_of_linearMap lift).comp continuous_snd))
    convert hc using 1
    ext ⟨h, v⟩
    exact (congrArg (ρ h) (hl v)).symm.trans (hρ h (lift v))
  let basis := Module.finBasis ℝ (E ⧸ A)
  let b := LinearMap.BilinForm.congr basis.equivFun.symm (dotProductBilin ℝ ℝ)
  have hb : b.IsSymm := ⟨fun v w => dotProduct_comm (basis.equivFun v) (basis.equivFun w)⟩
  have hp (v : E ⧸ A) (hv : v ≠ 0) : 0 < b v v := by
    change 0 < basis.equivFun v ⬝ᵥ basis.equivFun v
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    intro hz
    exact hv (basis.equivFun.injective ((dotProduct_self_eq_zero.mp hz.symm).trans
      (map_zero basis.equivFun).symm))
  obtain ⟨B, _, hB, hpos, hfix⟩ :=
    C06.CompactInner.exists_invariant_inner_product ρ hcont b hb hp
  exact ⟨B, hfix, hB, hpos⟩

/-- Restrict the covariant two-tensor correspondence on a smooth homogeneous quotient
to positive definite forms and to forms of each nondegenerate signature. -/
theorem invariantMetricCorrespondences
    {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (H : Subgroup G) [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]
    (hs : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G (G ⧸ H)) (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) (QuotientGroup.mk (1 : G) : G ⧸ H))
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
    (hρ : ∀ (h : H) (v : E), ρ h (A.mkQ v) =
      A.mkQ (Specs.GeoEleven.Adjoint.adjointLinearValue (h : G) v))
    (hcorr : Correspondence H 0 2 hs A e ρ) : MetricCorrespondences H hs A e ρ := by
  obtain ⟨L, hL⟩ := bilinearCorrespondence (E := E) H hs A e ρ hcorr
  have atCoset (b : {b : TangentBilinearForm (M := G ⧸ H) 𝓘(ℝ, F) //
        b.Smooth ∧ Invariant (E := E) H hs b}) (g : G) :
      algebraicForm (b.val (QuotientGroup.mk g : G ⧸ H)) =
        LinearMap.BilinForm.congr
          (e.trans (cosetLeftDerivativeValue (E := E) H hs g (QuotientGroup.mk (1 : G) : G ⧸ H)))
          (L b).val := by
    rw [hL]
    exact form_at_coset_eval H hs A e b.val b.prop.2 g
  have positiveEval (b : {b : TangentBilinearForm (M := G ⧸ H) 𝓘(ℝ, F) //
        b.Smooth ∧ Invariant (E := E) H hs b}) :
      (∀ x, Positive (algebraicForm (b.val x))) ↔ Positive (L b).val := by
    constructor
    · intro h
      rw [hL]
      exact (positive_congr _ _).2 (h _)
    · intro h x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [atCoset]
      exact (positive_congr _ _).2 h
  let positiveCorrespondence :=
    Equiv.trans (riemannianEquiv (E := E) (F := F) H hs)
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
        ((L.subtypeEquiv positiveEval).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)))
  refine ⟨⟨positiveCorrespondence, fun g => hL (⟨g.val.inner, g.val.smooth, g.prop⟩)⟩,
    ?_, ?_, ?_⟩
  · intro p q
    have signatureEval (b : {b : TangentBilinearForm (M := G ⧸ H) 𝓘(ℝ, F) //
          b.Smooth ∧ Invariant (E := E) H hs b}) :
        (∀ x, Signature p q (algebraicForm (b.val x))) ↔ Signature p q (L b).val := by
      constructor
      · intro h
        rw [hL]
        exact (signature_congr _ _ p q).2 (h _)
      · intro h x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        rw [atCoset]
        exact (signature_congr _ _ p q).2 h
    let assoc := Equiv.subtypeEquivRight
      (p := fun b : TangentBilinearForm (M := G ⧸ H) 𝓘(ℝ, F) =>
        b.Smooth ∧ Invariant H hs b ∧ ∀ x, Signature p q (algebraicForm (b x)))
      (q := fun b => (b.Smooth ∧ Invariant H hs b) ∧ ∀ x, Signature p q (algebraicForm (b x)))
      (fun _ => and_assoc.symm)
    let sig := assoc.trans ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
      ((L.subtypeEquiv signatureEval).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)))
    exact ⟨sig, fun b => hL ⟨b.val, b.property.1, b.property.2.1⟩⟩
  · intro b hb g p q z
    rw [form_at_coset_eval H hs A e b hb g]
    exact hasTensorInertia_congr _ _ _ _ _
  · intro hcompact
    obtain ⟨b, hb, hpos⟩ := exists_fixed_positive H hcompact A ρ hρ
    exact ⟨positiveCorrespondence.symm ⟨b, hb, hpos⟩⟩


/-- The invariant metric correspondences on the canonical smooth coset space. -/
theorem exists_invariantMetricCorrespondences : exists_invariantMetricCorrespondencesType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, s, A, B, hA, hAB, c, m, hp, hs, e, ρ, he, hρ, hcorr⟩ :=
    exists_invariantTensorCorrespondence (E := E) H hH
  letI := t
  letI := s
  letI := c
  letI := m
  refine ⟨t, s, A, B, hA, hAB, c, m, hp, hs, e, ρ, he, hρ, ?_⟩
  exact invariantMetricCorrespondences H hs A e ρ hρ (hcorr 0 2)

end

end GeoEleven
