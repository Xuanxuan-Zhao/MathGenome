import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerForms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.Stokes
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators Topology

namespace Geo06.CornerIntegration

open Specs.Geo06.CornerIntegration
open SmoothManifolds.ModelData SmoothManifolds.CornerData
  SmoothManifolds.CornerOrientationData SmoothManifolds.CornerStokesData
  SmoothManifolds.LocalStokesData SmoothManifolds.OrientationData
  SmoothManifolds.AtlasData SmoothManifolds.CornerProductData
  SmoothManifolds.ExteriorData SmoothManifolds.BundleOperationsData
  SmoothManifolds.TangentBundleData
  Set MeasureTheory Filter
open SmoothManifolds.CornerStokesResults
  (weightForm weightTopForm weightForm_support chartCoefficient_at evaluate_frame_comp
    chartIntegral_congr_on_chart regularScalar_const regularScalar_sub
    regularScalar_prod regularScalar_mul exists_corner_bump)
open private continuousEquiv form_ext from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerForms

universe u

def integral : integralType.{u} := @integralValue
def sectorInterior : sectorInteriorType := sectorInteriorValue
def IsSmoothScalar : IsSmoothScalarType.{u} := @IsSmoothScalarValue
def IsAbsoluteForm : IsAbsoluteFormType.{u} := @IsAbsoluteFormValue
def IsDiffeomorphismSign : IsDiffeomorphismSignType.{u} := @IsDiffeomorphismSignValue

theorem exists_integral : exists_integralType.{u} :=
  SmoothManifolds.CornerStokesResults.exists_integral

theorem unique_integral : unique_integralType.{u} :=
  SmoothManifolds.CornerStokesResults.unique_integral

theorem chart_independence : chart_independenceType.{u} :=
  SmoothManifolds.CornerStokesResults.chart_independence

theorem coordinate_integrable : coordinate_integrableType.{u} :=
  SmoothManifolds.CornerStokesResults.coordinate_integrable

theorem finite_localization : finite_localizationType.{u} :=
  SmoothManifolds.CornerStokesResults.finite_localization

theorem integral_spec : integral_specType.{u} := by
  intro n M _ S o
  exact Classical.epsilon_spec (exists_integral S o).exists

theorem coordinate_face_null : coordinate_face_nullType := by
  intro n i
  exact Measure.pi_hyperplane (fun _ : Fin n => volume) i 0

private theorem isOpen_sectorInterior (n : ℕ) (k : Fin (n+1)) :
    IsOpen (sectorInteriorValue n k) := by
  change IsOpen {x : Euclidean n | ∀ i : Fin n, i.val < k.val → 0 < x i}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const (continuous_apply i)))

theorem coordinate_interior : coordinate_interiorType.{u} := by
  intro n M _ S o c hc ω
  have ha : ∀ᵐ x : Euclidean n, ∀ i : Fin n, x i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    simpa only [volume_pi] using Measure.ae_eval_ne (fun _ : Fin n => volume) i 0
  unfold chartIntegral
  rw [← integral_indicator (isOpen_sectorInterior n c.1).measurableSet]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  by_cases h : x ∈ sectorInteriorValue n c.1
  · rw [indicator_of_mem h]
  · have hn : x ∉ orthantSet n c.1 := fun hm => h fun i hi =>
      lt_of_le_of_ne (hm i hi) (hx i).symm
    rw [indicator_of_notMem h]
    simp [chartCoefficient, hn]

theorem smooth_localizers : smooth_localizersType.{u} := by
  intro n M _ S K hK
  letI := S.hausdorff
  choose c hc hpc using S.maximal.1.1
  choose f hfc hfs hI h1 hsub hcomp using fun p : M =>
    exists_corner_bump S (c p) (hc p) p (hpc p) (c p).2.source (c p).2.open_source (hpc p)
  have hW (p : M) : ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ Set.EqOn (f p) 1 W := by
    obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.mp (h1 p)
    exact ⟨W, hWo, hpW, fun q hq => hW hq⟩
  choose W hWo hpW hW1 using hW
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hWo
    (fun p _ => mem_iUnion.mpr ⟨p, hpW p⟩)
  let m := Fintype.card t
  let e : Fin m ≃ t := (Fintype.equivFin t).symm
  let V : Set M := ⋃ p ∈ t, W p
  let B : BumpCovering (Fin m) M V :=
    { toFun := fun i => ⟨f (e i).val, hfc _⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun i p => (hI (e i).val p).1
      le_one' := fun i p => (hI (e i).val p).2
      eventuallyEq_one' := by
        intro q hq
        obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.mp hq
        refine ⟨e.symm ⟨p,hpt⟩, ?_⟩
        filter_upwards [(hWo p).mem_nhds hqp] with y hy
        change f (e (e.symm ⟨p,hpt⟩)).val y = 1
        rw [e.apply_symm_apply]
        exact hW1 p hy }
  let ρ : Fin m → M → ℝ := fun i => B.toPartitionOfUnity i
  have hρsup (i : Fin m) : sectionSupport (ρ i) ⊆ sectionSupport (f (e i).val) :=
    closure_mono (B.support_toPartitionOfUnity_subset i)
  refine ⟨m, fun i => c (e i).val, fun i => hc _, ρ,
    fun i => (B.toPartitionOfUnity i).continuous, ?_, ?_, ?_, ?_, V,
    isOpen_iUnion (fun p => isOpen_iUnion (fun _ => hWo p)), ht, ?_⟩
  · intro i
    have h := regularScalar_mul (hfs (e i).val)
      (regularScalar_prod (Finset.univ.filter (fun j => WellOrderingRel j i))
        (fun j p => 1 - f (e j).val p)
        (fun j _ => regularScalar_sub (regularScalar_const S ⊤ 1) (hfs (e j).val)))
    change SmoothManifolds.CornerStokesResults.RegularScalar S ⊤ (ρ i)
    convert h using 1
    funext p
    exact B.toPartitionOfUnity_eq_mul_prod i p Finset.univ (by simp)
  · exact fun i p => B.toPartitionOfUnity.nonneg i p
  · exact fun i _ hp => (hsub _ (hρsup i hp)).2
  · exact fun i => (hcomp _).of_isClosed_subset isClosed_closure (hρsup i)
  · intro p hp
    simpa [ρ, finsum_eq_sum_of_fintype] using B.toPartitionOfUnity.sum_eq_one hp

private theorem sign_square (b : Bool) : signValue b * signValue b = 1 := by
  cases b <;> norm_num [signValue]

private theorem sign_ne_zero (b : Bool) : signValue b ≠ 0 := by
  cases b <;> norm_num [signValue]

private theorem abs_sign (b : Bool) : |signValue b| = 1 := by
  cases b <;> norm_num [signValue]

private theorem opposite_sign (b : Bool) : signValue (!b) = -signValue b := by
  cases b <;> norm_num [signValue]

private theorem frame_eq_basis (n : ℕ) : frame n = Pi.basisFun ℝ (Fin n) := by
  funext i
  simp [frame, Pi.basisFun_apply]

private theorem frame_ext {n : ℕ}
    {α β : (Euclidean n) [⋀^Fin n]→L[ℝ] ℝ}
    (h : α (frame n) = β (frame n)) : α = β := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [α.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n)),
    β.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n))]
  change α (Pi.basisFun ℝ (Fin n)) • _ = β (Pi.basisFun ℝ (Fin n)) • _
  rw [← frame_eq_basis, h]

private def frameVolume (n : ℕ) : (Euclidean n) [⋀^Fin n]→L[ℝ] ℝ :=
  (continuousEquiv n n).symm (Pi.basisFun ℝ (Fin n)).det

private theorem frameVolume_apply (n : ℕ) : frameVolume n (frame n) = 1 := by
  rw [frame_eq_basis]
  change (continuousEquiv n n (frameVolume n)) (Pi.basisFun ℝ (Fin n)) = 1
  rw [frameVolume, LinearEquiv.apply_symm_apply, Module.Basis.det_self]

private theorem absolute_support {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} {o : CornerOrientation S} {ω η : Form S n}
    (h : IsAbsoluteFormValue o ω η) : formSupport η = formSupport ω := by
  unfold formSupport
  congr 1
  ext p
  constructor <;> rintro ⟨c, hc, hp, hn⟩ <;> refine ⟨c, hc, hp, ?_⟩ <;> intro hz <;> apply hn
  · apply frame_ext
    simpa [hz, sign_ne_zero] using h c hc ⟨p,hp⟩
  · apply frame_ext
    have hh : |ω.field c hc ⟨p,hp⟩ (frame n)| = 0 := by simpa [hz] using (h c hc ⟨p,hp⟩).symm
    simpa using abs_eq_zero.mp hh

private theorem compactTopForm_ext {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} {α β : CompactTopForm S} (h : α.form = β.form) : α = β := by
  cases α
  cases β
  cases h
  rfl

theorem absolute_form : absolute_formType.{u} := by
  intro n M _ S o ω
  let α : ChartField S n := fun c hc p =>
    (signValue (o.sign c hc p) * |ω.form.field c hc p (frame n)|) • frameVolume n
  have hv (c : CornerChart n M) (hc : c ∈ S.atlas) (p : c.2.source) :
      α c hc p (frame n) = signValue (o.sign c hc p) * |ω.form.field c hc p (frame n)| := by
    simp [α, frameVolume_apply]
  let η : Form S n :=
    { field := α
      compatible := by
        intro c d hc hd p hp hq H
        apply frame_ext
        change α c hc ⟨p,hp⟩ (frame n) =
          α d hd ⟨p,hq⟩ (fun i => fderiv ℝ H.map (c.2 p).val (frame n i))
        rw [evaluate_frame_comp, hv, hv]
        have hω := congrArg (fun a : (Euclidean n) [⋀^Fin n]→L[ℝ] ℝ => a (frame n))
          (ω.form.compatible c d hc hd p hp hq H)
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] at hω
        rw [evaluate_frame_comp] at hω
        rw [hω, abs_mul, o.compatible c d hc hd p hp hq H,
          SmoothManifolds.CornerFaceOrientations.real_sign_eq_signType]
        let t := (fderiv ℝ H.map (c.2 p).val).det
        have hs : (SignType.sign t : ℝ) * t = |t| := sign_mul_self t
        change _ = signValue (o.sign c hc ⟨p,hp⟩) * (SignType.sign t : ℝ) *
          |ω.form.field d hd ⟨p,hq⟩ (frame n)| * t
        rw [← hs]
        ring }
  have hη : IsAbsoluteFormValue o ω.form η := by
    intro c hc p
    change signValue (o.sign c hc p) * α c hc p (frame n) = _
    rw [hv, ← mul_assoc, sign_square, one_mul]
  have hs := absolute_support hη
  let β : CompactTopForm S :=
    { form := η
      continuous := by
        intro c hc
        exact (((o.locallyConstant c hc).comp signValue).continuous.mul
          (((ContinuousAlternatingMap.apply ℝ (Euclidean n) ℝ (frame n)).continuous.comp
            (ω.continuous c hc)).abs)).smul continuous_const
      compact_support := hs.symm ▸ ω.compact_support }
  refine ⟨β, ⟨hη, hs⟩, ?_⟩
  intro γ hγ
  have hf : γ.form = β.form := by
    apply form_ext
    intro c hc p
    apply frame_ext
    exact mul_left_cancel₀ (sign_ne_zero _) ((hγ.1 c hc p).trans (hη c hc p).symm)
  exact compactTopForm_ext hf

private theorem coefficient_abs_of_weight {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} {o : CornerOrientation S} {ω η : Form S n}
    (h : IsAbsoluteFormValue o ω η) (ρ : M → ℝ) (hρ : ∀ p, 0 ≤ ρ p)
    (c : CornerChart n M) (hc : c ∈ S.atlas) (x : Euclidean n) :
    chartCoefficient o c hc (weightForm ρ η) x =
      |chartCoefficient o c hc (weightForm ρ ω) x| := by
  unfold chartCoefficient
  split_ifs with hm ht
  · let p : c.2.source := ⟨c.2.symm ⟨x,hm⟩, c.2.map_target ht⟩
    change signValue (o.sign c hc p) * (ρ p.val * η.field c hc p (frame n)) =
      |signValue (o.sign c hc p) * (ρ p.val * ω.field c hc p (frame n))|
    rw [abs_mul, abs_sign, one_mul, abs_mul, abs_of_nonneg (hρ _), ← h c hc p]
    ring
  all_goals simp

theorem interior_localization : interior_localizationType.{u} := by
  intro n M _ S o ω η h m c hc ρ hρ hn hsub hsum
  let α (i : Fin m) := weightTopForm (ρ i) (hρ i) ω
  have hα (i : Fin m) : formSupport (α i).form ⊆ (c i).2.source :=
    fun _ hp => hsub i (weightForm_support _ _ hp).1
  have hl (ξ : CompactTopForm S) (hξ : ∀ p ∈ formSupport ξ.form, ∑ i, ρ i p = 1) :
      integralValue o ξ = ∑ i, ∫ x in sectorInteriorValue n (c i).1,
        chartCoefficient o (c i) (hc i) (weightTopForm (ρ i) (hρ i) ξ).form x := by
    obtain ⟨δ, hδ, _, hf⟩ :=
      finite_localization S o (integralValue o) (integral_spec o) m c hc ρ hρ hsub ξ hξ
    rw [hf]
    exact Finset.sum_congr rfl fun i _ => (chartIntegral_congr_on_chart o (c i) (hc i)
      (δ i).form (weightTopForm (ρ i) (hρ i) ξ).form (hδ i (c i) (hc i))).trans
      (coordinate_interior o (c i) (hc i) _)
  refine ⟨α, fun _ _ _ _ => rfl, hα, ?_, hl ω hsum, ?_⟩
  · intro i
    have hi := (coordinate_integrable S o (c i) (hc i) (α i) (hα i)).integrableOn
      (s := sectorInteriorValue n (c i).1)
    exact ⟨hi, by simpa only [IntegrableOn, Real.norm_eq_abs] using hi.norm⟩
  · rw [hl η (fun p hp => hsum p (absolute_support h ▸ hp))]
    exact Finset.sum_congr rfl fun i _ =>
      integral_congr_ae (Eventually.of_forall (coefficient_abs_of_weight h _ (hn i) _ _))

theorem reversal : reversalType.{u} := by
  intro n M _ S o
  let b : CornerOrientation S :=
    { sign := fun c hc p => !(o.sign c hc p)
      locallyConstant := fun c hc => (o.locallyConstant c hc).comp Bool.not
      compatible := by
        intro c d hc hd p hp hq H
        rw [opposite_sign, opposite_sign, o.compatible c d hc hd p hp hq H, neg_mul] }
  have hchart (c : CornerChart n M) (hc : c ∈ S.atlas) (ω : Form S n) :
      chartIntegral b c hc ω = -chartIntegral o c hc ω := by
    have he (x : Euclidean n) : chartCoefficient b c hc ω x = -chartCoefficient o c hc ω x := by
      unfold chartCoefficient
      split_ifs
      all_goals simp [b, opposite_sign]
    simp only [chartIntegral, he, integral_neg]
  have h : IsIntegral b (fun ω => -integralValue o ω) := by
    refine ⟨?_, ?_, ?_⟩
    · intro α β γ hγ
      dsimp only
      rw [(integral_spec o).1 α β γ hγ, neg_add]
    · intro a α β hβ
      dsimp only
      rw [(integral_spec o).2.1 a α β hβ, mul_neg]
    · intro c hc ω hω
      dsimp only
      rw [(integral_spec o).2.2 c hc ω hω, hchart]
  exact ⟨b, fun _ _ _ => rfl,
    congrFun (unique_integral S b _ _ (integral_spec b) h)⟩

section Ordinary

open SmoothManifolds (ModelKind)
open SmoothManifolds.FormPullbackData (topCoefficient)
open SmoothManifolds.LocalIntegrationData
  (signedCoordinateCoefficient modelSignedCoefficient extendModel coordinateIntegral)
open SmoothManifolds.CornerFaceOrientations (cornerTransitionExtension real_sign_eq_signType)
open SmoothManifolds.CornerProducts (ordinaryCornerChart_source ordinaryCornerChart_val)
open Specs.Geo06.CornerForms (AgreesWithOrdinary)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
variable {A : SmoothManifold n a M} {R : CornerManifold n M}
variable {C : CotangentBundle A} {E : ModelOrthantCoordinates n a}

private theorem ordinary_support
    (hR : ordinaryCornerAtlas E A.smoothStructure.val ⊆ R.atlas)
    {α : Field A n} {β : Form R n} (h : AgreesWithOrdinary A C E α β) :
    formSupport β = sectionSupport α := by
  unfold formSupport sectionSupport
  congr 1
  ext p
  obtain ⟨d, hd, hpd⟩ := A.smoothStructure.property.1.1 p
  let e := ordinaryCornerChart E d
  have he : e ∈ R.atlas := hR ⟨d,hd,rfl⟩
  have hpe : p ∈ e.2.source := by simpa [e] using hpd
  constructor
  · rintro ⟨c,hc,hpc,hn⟩
    change α p ≠ 0
    intro hz
    have hez : β.field e he ⟨p,hpe⟩ = 0 := by
      ext v
      rw [h d hd he p hpd hpe v, hz, map_zero]
      rfl
    let H := cornerTransitionExtension c e (R.maximal.1.2 c hc e he) p hpc hpe
    apply hn
    rw [β.compatible c e hc he p hpc hpe H, hez]
    ext v
    simp
  · intro hp
    change α p ≠ 0 at hp
    refine ⟨e,he,hpe,?_⟩
    intro hz
    apply hp
    apply (Geo06.DifferentialForms.fiber_evaluation_bijective C p n).1
    rw [map_zero]
    ext v
    have hv := h d hd he p hpd hpe
      (fun j => E.linearEquiv (C.tangent.fiberCoordinates.equiv d hd p hpd (v j)))
    simpa [e, hz] using hv.symm

private theorem ordinary_frame (s : SignedCharts A) (b : CornerOrientation R)
    (hR : ordinaryCornerAtlas E A.smoothStructure.val ⊆ R.atlas)
    (hsign : ∀ (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val) (p : c.source),
      signValue (s.sign c hc p) =
        signValue (b.sign (ordinaryCornerChart E c) (hR ⟨c,hc,rfl⟩) (ordinaryPoint E c p)) *
          Real.sign E.linearEquiv.toLinearMap.det)
    {α : Field A n} {β : Form R n} (h : AgreesWithOrdinary A C E α β)
    (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val) (p : c.source) :
    signValue (s.sign c hc p) * topCoefficient C.tangent.fiberCoordinates c hc
      p.val p.property α =
      |E.linearEquiv.toLinearMap.det| *
        signValue (b.sign (ordinaryCornerChart E c) (hR ⟨c,hc,rfl⟩) (ordinaryPoint E c p)) *
          β.field (ordinaryCornerChart E c) (hR ⟨c,hc,rfl⟩) (ordinaryPoint E c p) (frame n) := by
  let e := ordinaryCornerChart E c
  let he : e ∈ R.atlas := hR ⟨c,hc,rfl⟩
  let q := ordinaryPoint E c p
  have htop : topCoefficient C.tangent.fiberCoordinates c hc p.val p.property α =
      β.field e he q (frame n) * E.linearEquiv.toLinearMap.det := by
    change _ = β.field e he q (frame n) * E.linearEquiv.toContinuousLinearMap.det
    rw [← evaluate_frame_comp]
    change _ = β.field e he q (fun i => E.linearEquiv (frame n i))
    change evaluate _ n (α p.val)
      (fun j => (C.tangent.fiberCoordinates.equiv c hc p.val p.property).symm (frame n j)) =
      β.field (ordinaryCornerChart E c) he ⟨p.val,q.property⟩ (fun i => E.linearEquiv (frame n i))
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (h c hc he p.val p.property q.property (fun i => E.linearEquiv (frame n i))).symm
  rw [hsign, htop, real_sign_eq_signType]
  have hd := sign_mul_self E.linearEquiv.toLinearMap.det
  have hm : (SignType.sign E.linearEquiv.toLinearMap.det : ℝ) *
      E.linearEquiv.toLinearMap.det = |E.linearEquiv.toLinearMap.det| := hd
  rw [← hm]
  ring

private theorem ordinary_chartIntegral (s : SignedCharts A) (b : CornerOrientation R)
    (hR : ordinaryCornerAtlas E A.smoothStructure.val ⊆ R.atlas)
    (hsign : ∀ (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val) (p : c.source),
      signValue (s.sign c hc p) =
        signValue (b.sign (ordinaryCornerChart E c) (hR ⟨c,hc,rfl⟩) (ordinaryPoint E c p)) *
          Real.sign E.linearEquiv.toLinearMap.det)
    {α : Field A n} {β : Form R n} (h : AgreesWithOrdinary A C E α β)
    (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val) :
    coordinateIntegral s C.tangent.fiberCoordinates c hc α =
      chartIntegral b (ordinaryCornerChart E c) (hR ⟨c,hc,rfl⟩) β := by
  let e := ordinaryCornerChart E c
  let he : e ∈ R.atlas := hR ⟨c,hc,rfl⟩
  let L := E.linearEquiv
  let g := chartCoefficient b e he β
  have hcoeff (x : Euclidean n) :
      signedCoordinateCoefficient s C.tangent.fiberCoordinates c hc α x =
        |L.toLinearMap.det| * g (L x) := by
    by_cases hm : x ∈ modelSet n a
    · let y : ModelSpace n a := ⟨x,hm⟩
      by_cases ht : y ∈ c.target
      · let p : c.source := ⟨c.symm y, c.map_target ht⟩
        have hp : c p.val = y := c.right_inv ht
        have hq : (e.2 p.val).val = L x := by
          rw [ordinaryCornerChart_val, hp]
        dsimp only [g]
        rw [← hq, chartCoefficient_at b e he β p.val (ordinaryPoint E c p).property]
        simp only [signedCoordinateCoefficient, extendModel, hm, dite_true,
          modelSignedCoefficient, show (⟨x,hm⟩ : ModelSpace n a) ∈ c.target from ht]
        change signValue (s.sign c hc p) * topCoefficient C.tangent.fiberCoordinates c hc
          p.val p.property α = _
        rw [ordinary_frame s b hR hsign h c hc p, mul_assoc]
        rfl
      · have hl : L x ∈ orthantSet n e.1 := (E.mem_model x).mpr hm
        have hlt : (⟨L x,hl⟩ : Orthant n e.1) ∉ e.2.target := by
          change E.homeomorph y ∉ (c.trans E.homeomorph.toOpenPartialHomeomorph).target
          simpa [OpenPartialHomeomorph.trans_target] using ht
        simp [signedCoordinateCoefficient, extendModel, modelSignedCoefficient, hm, ht,
          g, chartCoefficient, hl, hlt, y]
    · have hl : L x ∉ orthantSet n e.1 := fun h => hm ((E.mem_model x).mp h)
      simp [signedCoordinateCoefficient, extendModel, hm, g, chartCoefficient, hl]
  unfold coordinateIntegral chartIntegral
  simp_rw [hcoeff]
  change (∫ x, |L.toLinearMap.det| • g (L x)) = ∫ x, g x
  have hv := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (Euclidean n)) (s := Set.univ) MeasurableSet.univ
    (fun x _ => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt (x := x))
    L.injective.injOn g
  rw [Set.image_univ, Set.range_eq_univ.mpr (show Function.Surjective
    L.toContinuousLinearMap from L.surjective)] at hv
  simpa [ContinuousLinearMap.det, L] using hv.symm

theorem ordinary_agreement : ordinary_agreementType.{u} := by
  intro n M _ a A C E R hR o b ho ω η h
  obtain ⟨s, hs, hsign⟩ := ho
  let J := {c : ModelChart n a M // c ∈ A.smoothStructure.val}
  obtain ⟨ρ, hρ, hlf, hsub, hsum⟩ :=
    SmoothManifolds.GlobalConstructionResults.chart_partition A
  have hK := ordinary_support hR h
  have hfin := hlf.finite_nonempty_inter_compact ω.compact_support
  let t := hfin.toFinset
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let c (i : Fin t.card) : J := (e i).val
  have hsumt (p : M) (hp : p ∈ formSupport η.form) : ∑ i, ρ (c i) p = 1 := by
    have hsup : Function.support (fun j => ρ j p) ⊆ t := fun j hj =>
      hfin.mem_toFinset.mpr ⟨p, subset_closure hj, hK ▸ hp⟩
    rw [← hsum p, finsum_eq_sum_of_support_subset _ hsup, ← Finset.sum_coe_sort t]
    exact e.sum_comp (fun j : t => ρ j.val p)
  have hord : SmoothManifolds.GlobalIntegrationData.IsLocalization (fun j : J => j.val) ρ ω :=
    ⟨hρ, hlf, hsub, Set.univ, isOpen_univ, subset_univ _, fun p _ => hsum p⟩
  rw [Geo06.OrientedIntegration.localization A o _ (Geo06.OrientedIntegration.integral_spec o)
    s hs C.tangent.fiberCoordinates (fun j : J => j.val) (fun j => j.property) ρ ω hord]
  let term (j : J) := coordinateIntegral s C.tangent.fiberCoordinates j.val j.property
    (fun p => ρ j p • ω.field p)
  change ∑ᶠ j, term j = _
  have ht : Function.support term ⊆ t := by
    intro j hj
    by_contra hn
    have hz : (fun p => ρ j p • ω.field p) = 0 := by
      funext p
      have hn' : ¬ (sectionSupport (ρ j) ∩ sectionSupport ω.field).Nonempty :=
        fun hmem => hn (hfin.mem_toFinset.mpr hmem)
      by_cases hω : ω.field p = 0
      · simp [hω]
      · have hp : ρ j p = 0 := by
          by_contra hp
          exact hn' ⟨p, subset_closure hp, subset_closure hω⟩
        simp [hp]
    exact hj (by
      unfold term
      rw [hz]
      exact SmoothManifolds.GlobalConstructionResults.coordinate_zero _ _ _ _)
  rw [finsum_eq_sum_of_support_subset _ ht, ← Finset.sum_coe_sort t,
    ← e.sum_comp (fun j : t => term j.val)]
  let d (i : Fin t.card) := ordinaryCornerChart E (c i).val
  have hd (i : Fin t.card) : d i ∈ R.atlas := hR ⟨(c i).val, (c i).property, rfl⟩
  obtain ⟨δ,hδ,_,heq⟩ := finite_localization R b (integralValue b) (integral_spec b)
    t.card d hd (fun i => ρ (c i)) (fun i => hρ (c i))
    (fun i => by simpa [d] using hsub (c i)) η hsumt
  rw [heq]
  apply Finset.sum_congr rfl
  intro i _
  apply ordinary_chartIntegral s b hR hsign (c := (c i).val) (hc := (c i).property)
  intro c' hc' he' p hp hq v
  rw [hδ i, ContinuousAlternatingMap.smul_apply, h c' hc' he' p hp hq v, map_smul]
  rfl

theorem ordinary_compact_forms : ordinary_compact_formsType.{u} := by
  intro n M _ a A C E R hR
  have hsub : ordinaryCornerAtlas E A.smoothStructure.val ⊆ R.atlas := by
    rw [hR]
    exact SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension
      (SmoothManifolds.CornerProducts.ordinary_atlas E A.smoothStructure.property.1)
  obtain ⟨toCorner, toOrdinary⟩ := Geo06.CornerForms.ordinary_fields A C E R hR n
  constructor
  · intro ω
    obtain ⟨η,hη,_⟩ := toCorner ω.field
    have hcont := (Geo06.OrientedIntegration.continuous_top_form_iff C ω.field).mp ω.continuous
    have hchart := ((Geo06.CornerForms.ordinary_regularity A C E R hR n ω.field η hη).1).mp hcont
    exact ⟨⟨η, (Geo06.CornerForms.continuous_coefficients R n η).mp hchart,
      (ordinary_support hsub hη).symm ▸ ω.compact_support⟩, hη⟩
  · intro η
    obtain ⟨ω,hω,_⟩ := toOrdinary η.form
    have hchart := (Geo06.CornerForms.continuous_coefficients R n η.form).mpr η.continuous
    have hcont := ((Geo06.CornerForms.ordinary_regularity A C E R hR n ω η.form hω).1).mpr hchart
    exact ⟨⟨ω, (Geo06.OrientedIntegration.continuous_top_form_iff C ω).mpr hcont,
      ordinary_support hsub hω ▸ η.compact_support⟩, hω⟩

end Ordinary

section Substitution

open Specs.Geo06.CornerForms (IsPullback coordinateDerivativeValue)
open SmoothManifolds.CornerFaceOrientations (cornerTransitionExtension)
open private coord_transition transition_eq from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerForms

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
variable {S : CornerManifold n M} {T : CornerManifold n N}

private def pullChart (F : M ≃ₜ N) (d : CornerChart n N) : CornerChart n M :=
  ⟨d.1, F.transOpenPartialHomeomorph d.2⟩

private theorem pullChart_mem (F : M ≃ₜ N)
    (hF : CornerMapContDiff ⊤ S T F) (hG : CornerMapContDiff ⊤ T S F.symm)
    (d : CornerChart n N) (hd : d ∈ T.atlas) : pullChart F d ∈ S.atlas := by
  have hmax : cornerMaximalExtension S.atlas = S.atlas :=
    S.maximal.2 _ (SmoothManifolds.Corners.cornerMaximalExtension_isSmoothAtlas S.maximal.1)
      (SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension S.maximal.1)
  rw [← hmax]
  intro c hc
  constructor
  · exact hG.2 d hd c hc
  · rw [← OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    exact hF.2 c hc d hd

private theorem pullChart_derivative (F : M ≃ₜ N)
    (hF : CornerMapContDiff ⊤ S T F) (hG : CornerMapContDiff ⊤ T S F.symm)
    (d : CornerChart n N) (hd : d ∈ T.atlas)
    (q : M) (hq : F q ∈ d.2.source) :
    coordinateDerivativeValue F (pullChart F d) d q =
      ContinuousLinearMap.id ℝ (Euclidean n) := by
  let c := pullChart F d
  have hc := pullChart_mem F hF hG d hd
  have hp : q ∈ c.2.source := hq
  let H := cornerTransitionExtension c c (S.maximal.1.2 c hc c hc) q hp hp
  change coordinateDerivativeValue id c c q = _
  have h := coord_transition c c q hp hp H
  change coordinateDerivativeValue id c c q = _ at h
  rw [h, ← transition_eq c c q hp hp H]
  exact Geo06.CornerManifolds.transitionDerivative_id c q hp

private theorem signValue_injective : Function.Injective signValue := by
  intro x y h
  cases x <;> cases y <;> first | rfl | (simp [signValue] at h; linarith)

private theorem signValue_agreement (a b : Bool) :
    signValue (decide (a = b)) = signValue a * signValue b := by
  cases a <;> cases b <;> norm_num [signValue]

private theorem sign_ratio (s t s' t' : Bool) (r : ℝ)
    (hs : signValue s' = signValue s * r) (ht : signValue t' = signValue t * r) :
    signValue (decide (s' = t')) = signValue (decide (s = t)) := by
  have hrr : r * r = 1 := by
    calc
      r * r = (signValue s * r) * (signValue s * r) := by
        calc
          r * r = (signValue s * signValue s) * (r * r) := by rw [sign_square, one_mul]
          _ = _ := by ring
      _ = 1 := by rw [← hs, sign_square]
  rw [signValue_agreement, signValue_agreement, hs, ht]
  calc
    _ = (signValue s * signValue t) * (r * r) := by ring
    _ = _ := by rw [hrr, mul_one]

private theorem diffeomorphismSign (o : CornerOrientation S) (b : CornerOrientation T)
    (F : M ≃ₜ N) (hF : CornerMapContDiff ⊤ S T F) (hG : CornerMapContDiff ⊤ T S F.symm) :
    ∃ ε : N → Bool, IsDiffeomorphismSignValue o b F ε := by
  let c := pullChart (n := n) F
  have hc := pullChart_mem F hF hG
  let toSource (d : CornerChart n N) (q : d.2.source) : (c d).2.source :=
    ⟨F.symm q.val, by change F (F.symm q.val) ∈ d.2.source; simp⟩
  let ratio (d : CornerChart n N) (hd : d ∈ T.atlas) (q : d.2.source) : Bool :=
    decide (o.sign (c d) (hc d hd) (toSource d q) = b.sign d hd q)
  have hratio (d e : CornerChart n N) (hd : d ∈ T.atlas) (he : e ∈ T.atlas)
      (q : N) (hqd : q ∈ d.2.source) (hqe : q ∈ e.2.source) :
      ratio d hd ⟨q,hqd⟩ = ratio e he ⟨q,hqe⟩ := by
    let H := cornerTransitionExtension d e (T.maximal.1.2 d hd e he) q hqd hqe
    let p := F.symm q
    have hp : p ∈ (c d).2.source := (toSource d ⟨q,hqd⟩).property
    have hp' : p ∈ (c e).2.source := (toSource e ⟨q,hqe⟩).property
    have hcp : (c d).2 p = d.2 q := by change d.2 (F (F.symm q)) = d.2 q; simp
    have htrans : (c d).2.symm.trans (c e).2 = d.2.symm.trans e.2 := by
      change (F.transOpenPartialHomeomorph d.2).symm.trans
        (F.transOpenPartialHomeomorph e.2) = _
      simp [Homeomorph.transOpenPartialHomeomorph_eq_trans,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc F.toOpenPartialHomeomorph.symm]
    let H' : OrthantExtension ((c d).2.symm.trans (c e).2).source
        ((c d).2.symm.trans (c e).2) ((c d).2 p) :=
      { domain := H.domain
        isOpen_domain := H.isOpen_domain
        mem_domain := by rw [hcp]; exact H.mem_domain
        map := H.map
        smooth := H.smooth
        agrees := by
          intro y hy hyU
          let z : Orthant n d.1 := y
          have hm := congrArg (fun k : OpenPartialHomeomorph (Orthant n d.1) (Orthant n e.1) =>
            z ∈ k.source) htrans
          have hy' : z ∈ (d.2.symm.trans e.2).source := Eq.mp hm hy
          have heq := congrArg (fun k : OpenPartialHomeomorph (Orthant n d.1) (Orthant n e.1) =>
            (k z).val) htrans
          exact (H.agrees z hy' hyU).trans heq.symm }
    have hso := o.compatible (c d) (c e) (hc d hd) (hc e he) p hp hp' H'
    have hsb := b.compatible d e hd he q hqd hqe H
    apply signValue_injective
    symm
    dsimp only [ratio]
    apply sign_ratio _ _ _ _
      (Real.sign (LinearMap.det (fderiv ℝ H.map (d.2 q).val).toLinearMap))
    · change _ = _ at hso
      simpa only [H', hcp] using hso
    · exact hsb
  choose chart hchart hqchart using T.maximal.1.1
  let ε (q : N) := ratio (chart q) (hchart q) ⟨q,hqchart q⟩
  have hε (d : CornerChart n N) (hd : d ∈ T.atlas) (q : d.2.source) :
      ε q.val = ratio d hd q :=
    hratio (chart q.val) d (hchart q.val) hd q.val (hqchart q.val) q.property
  refine ⟨ε, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_continuous]
    apply continuous_iff_continuousAt.mpr
    intro q
    let d := chart q
    have hd := hchart q
    have hq := hqchart q
    apply ContinuousWithinAt.continuousAt _ (d.2.open_source.mem_nhds hq)
    rw [continuousWithinAt_iff_continuousAt_domRestrict ε hq]
    have ht : Continuous (toSource d) :=
      (F.symm.continuous.comp continuous_subtype_val).subtype_mk _
    have hr : IsLocallyConstant (ratio d hd) :=
      ((o.locallyConstant (c d) (hc d hd)).comp_continuous ht).comp₂
        (b.locallyConstant d hd) (fun x y => decide (x = y))
    rw [show d.2.source.domRestrict ε = ratio d hd from funext (hε d hd)]
    exact hr.continuous.continuousAt
  · intro e he d hd p hq
    rw [hε d hd ⟨F p.val,hq⟩]
    have hp : p.val ∈ (c d).2.source := hq
    let H := cornerTransitionExtension e (c d) (S.maximal.1.2 e he (c d) (hc d hd))
      p.val p.property hp
    have hj := coord_transition e (c d) p.val p.property hp H
    change coordinateDerivativeValue F e d p.val = _ at hj
    rw [hj]
    have hos := o.compatible e (c d) he (hc d hd) p.val p.property hp H
    have hpoint : toSource d ⟨F p.val,hq⟩ = ⟨p.val,hp⟩ :=
      Subtype.ext (F.symm_apply_apply p.val)
    dsimp only [ratio]
    rw [hpoint, signValue_agreement, hos]
    simp only [ContinuousLinearMap.det, mul_right_comm]

private theorem localized_integral {o : CornerOrientation S} (ω : CompactTopForm S)
    {m : ℕ} (c : Fin m → CornerChart n M) (hc : ∀ i, c i ∈ S.atlas)
    (ρ : Fin m → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hs : ∀ i, sectionSupport (ρ i) ⊆ (c i).2.source)
    (h1 : ∀ p ∈ formSupport ω.form, ∑ i, ρ i p = 1) :
    integralValue o ω = ∑ i, chartIntegral o (c i) (hc i)
      (weightForm (ρ i) ω.form) := by
  obtain ⟨δ,hδ,_,hi⟩ :=
    finite_localization S o (integralValue o) (integral_spec o) m c hc ρ hρ hs ω h1
  rw [hi]
  exact Finset.sum_congr rfl fun i _ => chartIntegral_congr_on_chart o (c i) (hc i)
    (δ i).form (weightForm (ρ i) ω.form) (hδ i (c i) (hc i))

private theorem pullback_support (F : M ≃ₜ N) {η : Form T n} {α : Form S n}
    (hα : IsPullback F η α) :
    formSupport α ⊆ F ⁻¹' formSupport η := by
  apply closure_minimal _ (isClosed_closure.preimage F.continuous)
  rintro p ⟨c,hc,hp,hne⟩
  obtain ⟨d,hd,hq⟩ := T.maximal.1.1 (F p)
  apply subset_closure
  refine ⟨d, hd, hq, ?_⟩
  intro hz
  apply hne
  rw [hα c hc d hd ⟨p,hp⟩ hq, hz]
  ext v
  simp

private theorem transported_coefficient (o : CornerOrientation S) (b : CornerOrientation T)
    (F : M ≃ₜ N) (hF : CornerMapContDiff ⊤ S T F) (hG : CornerMapContDiff ⊤ T S F.symm)
    {ε : N → Bool} (hε : IsDiffeomorphismSignValue o b F ε)
    {η : Form T n} {α : Form S n} (hα : IsPullback F η α)
    (d : CornerChart n N) (hd : d ∈ T.atlas) (ρ : N → ℝ) (x : Euclidean n) :
    chartCoefficient o (pullChart F d) (pullChart_mem F hF hG d hd)
      (weightForm (ρ ∘ F) α) x =
    chartCoefficient b d hd (weightForm ρ (weightForm (fun q => signValue (ε q)) η)) x := by
  let c := pullChart F d
  let hc := pullChart_mem F hF hG d hd
  unfold chartCoefficient
  change (if hx : x ∈ orthantSet n d.1 then _ else 0) = _
  split_ifs with hx ht htd
  · let z : Orthant n d.1 := ⟨x,hx⟩
    let q := d.2.symm z
    let p := F.symm q
    have hq : q ∈ d.2.source := d.2.map_target ht
    have hFp : F p = q := F.apply_symm_apply q
    have hp : p ∈ c.2.source := by change F p ∈ d.2.source; rwa [hFp]
    have hv : α.field c hc ⟨p,hp⟩ (frame n) = η.field d hd ⟨q,hq⟩ (frame n) := by
      have hpt : F p ∈ d.2.source := hFp ▸ hq
      rw [hα c hc d hd ⟨p,hp⟩ hpt]
      change (_ : (Euclidean n) [⋀^Fin n]→L[ℝ] ℝ) (frame n) = _
      rw [pullChart_derivative F hF hG d hd p hpt,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      simp [hFp]
    have hs := hε.2 c hc d hd ⟨p,hp⟩ (show F p ∈ d.2.source from hFp ▸ hq)
    rw [pullChart_derivative F hF hG d hd p (hFp ▸ hq)] at hs
    have hs' : signValue (ε q) = signValue (o.sign c hc ⟨p,hp⟩) *
        signValue (b.sign d hd ⟨q,hq⟩) := by
      simpa [hFp, ContinuousLinearMap.det] using hs
    change signValue (o.sign c hc ⟨p,hp⟩) * (ρ (F p) * α.field c hc ⟨p,hp⟩ (frame n)) =
      signValue (b.sign d hd ⟨q,hq⟩) *
        (ρ q * (signValue (ε q) * η.field d hd ⟨q,hq⟩ (frame n)))
    rw [hv, hFp, hs']
    calc
      _ = _ * (signValue (b.sign d hd ⟨q,hq⟩) * signValue (b.sign d hd ⟨q,hq⟩)) := by
        rw [sign_square, mul_one]
      _ = _ := by ring
  all_goals first | contradiction | rfl

theorem substitution : substitutionType.{u} := by
  intro n M N _ _ S T o b F hF hG
  obtain ⟨ε,hε⟩ := diffeomorphismSign o b F hF hG
  refine ⟨ε,hε,?_⟩
  intro η
  have hF1 : CornerMapContDiff 1 S T F :=
    ⟨hF.1, fun c hc d hd p => by
      obtain ⟨U,hU,hp,H,hH,he⟩ := hF.2 c hc d hd p
      exact ⟨U,hU,hp,H,hH.of_le (by simp),he⟩⟩
  obtain ⟨α,hα,_⟩ := Geo06.CornerForms.pullback_exists S T n F hF1 η.form
  have ha := pullback_support F hα
  letI := S.hausdorff
  let A : CompactTopForm S :=
    { form := α
      continuous := (Geo06.CornerForms.continuous_coefficients S n α).mp
        (Geo06.CornerForms.pullback_continuous S T n F hF1 η.form α hα
          ((Geo06.CornerForms.continuous_coefficients T n η.form).mpr η.continuous))
      compact_support := (F.isCompact_preimage.mpr η.compact_support).of_isClosed_subset
        isClosed_closure ha }
  let σ : N → ℝ := fun q => signValue (ε q)
  let B := weightTopForm σ (hε.1.comp signValue).continuous η
  refine ⟨A, B, hα, fun _ _ _ => rfl, ?_⟩
  obtain ⟨m,d,hd,ρ,hρ,_,_,hs,_,V,_,hV,h1⟩ :=
    smooth_localizers T (formSupport η.form) η.compact_support
  let c := fun i => pullChart F (d i)
  have hc : ∀ i, c i ∈ S.atlas := fun i => pullChart_mem F hF hG _ (hd i)
  have hsub (i : Fin m) : sectionSupport (ρ i ∘ F) ⊆ (c i).2.source := by
    change closure (F ⁻¹' {q | ρ i q ≠ 0}) ⊆ F ⁻¹' (d i).2.source
    rw [← F.preimage_closure]
    exact Set.preimage_mono (hs i)
  rw [localized_integral A c hc (fun i => ρ i ∘ F) (fun i => (hρ i).comp F.continuous)
      hsub (fun p hp => h1 (F p) (hV (ha hp))),
    localized_integral B d hd ρ hρ hs (fun q hq =>
      h1 q (hV (weightForm_support σ η.form hq).2))]
  exact Finset.sum_congr rfl fun i _ =>
    integral_congr_ae (Eventually.of_forall (transported_coefficient o b F hF hG hε hα
      (d i) (hd i) (ρ i)))

end Substitution

section DimensionZero

open SmoothManifolds.CornerFaceOrientations (cornerTransitionExtension)
open SmoothManifolds.CornerStokesResults (chartCoefficient_transition chartCoefficient_support)

variable {M : Type u} [TopologicalSpace M] {S : CornerManifold 0 M}

private theorem zero_chart_unique (c : CornerChart 0 M) {p q : M}
    (hp : p ∈ c.2.source) (hq : q ∈ c.2.source) : p = q :=
  c.2.injOn hp hq (Subtype.ext (Subsingleton.elim _ _))

private theorem zero_coefficient_agrees (o : CornerOrientation S) (ω : Form S 0)
    (c d : CornerChart 0 M) (hc : c ∈ S.atlas) (hd : d ∈ S.atlas)
    (p : M) (hp : p ∈ c.2.source) (hq : p ∈ d.2.source) :
    chartCoefficient o c hc ω (c.2 p).val = chartCoefficient o d hd ω (d.2 p).val := by
  let H := cornerTransitionExtension c d (S.maximal.1.2 c hc d hd) p hp hq
  have h := chartCoefficient_transition o c d hc hd ω p hp hq H
  have hD : fderiv ℝ H.map (c.2 p).val = ContinuousLinearMap.id ℝ (Euclidean 0) := by
    ext x i
    exact i.elim0
  rw [hD] at h
  simpa [ContinuousLinearMap.det] using h.symm

theorem zero_finite_sum : zero_finite_sumType.{u} := by
  intro M _ S o ω
  choose d hd hpd using S.maximal.1.1
  let a (p : M) := chartCoefficient o (d p) (hd p) ω.form ((d p).2 p).val
  have ha (c : CornerChart 0 M) (hc : c ∈ S.atlas) (p : c.2.source) :
      a p.val = signValue (o.sign c hc p) * ω.form.field c hc p (frame 0) :=
    (zero_coefficient_agrees o ω.form (d p.val) c (hd p.val) hc p.val
      (hpd p.val) p.property).trans (chartCoefficient_at o c hc ω.form p.val p.property)
  have hzero (p : M) (hp : p ∉ formSupport ω.form) : a p = 0 := by
    have hz : ω.form.field (d p) (hd p) ⟨p,hpd p⟩ = 0 := by
      by_contra hne
      exact hp (subset_closure ⟨d p, hd p, hpd p, hne⟩)
    rw [ha (d p) (hd p) ⟨p,hpd p⟩, hz]
    simp
  letI : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.mpr (fun p => by
    have he : (d p).2.source = {p} := by
      ext q
      exact ⟨fun hq => mem_singleton_iff.mpr (zero_chart_unique (d p) hq (hpd p)),
        fun hq => (mem_singleton_iff.mp hq).symm ▸ hpd p⟩
    rw [← he]
    exact (d p).2.open_source)
  let hfin := ω.compact_support.finite_of_discrete
  refine ⟨a, hfin, ha, ?_⟩
  obtain ⟨m,c,hc,ρ,hρ,_,_,hs,_,V,_,hV,h1⟩ :=
    smooth_localizers S (formSupport ω.form) ω.compact_support
  rw [localized_integral ω c hc ρ hρ hs (fun p hp => h1 p (hV hp))]
  have terms (i : Fin m) : chartIntegral o (c i) (hc i) (weightForm (ρ i) ω.form) =
      ∑ p ∈ hfin.toFinset, ρ i p * a p := by
    by_cases hne : ((c i).2.source).Nonempty
    · obtain ⟨p,hp⟩ := hne
      have hρz (q : M) (hq : q ≠ p) : ρ i q = 0 := by
        by_contra h
        exact hq (zero_chart_unique (c i) (hs i (subset_closure h)) hp)
      rw [Finset.sum_eq_single p
        (fun q _ hq => by rw [hρz q hq, zero_mul])
        (fun hp' => by rw [hzero p (fun h => hp' (hfin.mem_toFinset.mpr h)), mul_zero])]
      rw [chartIntegral, SmoothManifolds.LocalIntegrationResults.zero_euclidean_integral _
        ((c i).2 p).val, chartCoefficient_at o (c i) (hc i) (weightForm (ρ i) ω.form) p hp,
        ha (c i) (hc i) ⟨p,hp⟩]
      let s := signValue (o.sign (c i) (hc i) ⟨p,hp⟩)
      let w := ω.form.field (c i) (hc i) ⟨p,hp⟩ (frame 0)
      change s * (ρ i p * w) = ρ i p * (s * w)
      exact mul_left_comm s (ρ i p) w
    · have hρz (q : M) : ρ i q = 0 := by
        by_contra h
        exact hne ⟨q, hs i (subset_closure h)⟩
      have hcz (x : Euclidean 0) :
          chartCoefficient o (c i) (hc i) (weightForm (ρ i) ω.form) x = 0 := by
        by_contra h
        obtain ⟨p,hp,_⟩ := chartCoefficient_support o (c i) (hc i) (weightForm (ρ i) ω.form) h
        exact hne ⟨p, hs i (weightForm_support _ _ hp).1⟩
      simp [chartIntegral, hcz, hρz]
  simp_rw [terms]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_mul, h1 p (hV (hfin.mem_toFinset.mp hp)), one_mul]

end DimensionZero
end Geo06.CornerIntegration
