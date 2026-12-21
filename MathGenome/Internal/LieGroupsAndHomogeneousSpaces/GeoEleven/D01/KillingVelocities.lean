import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.KillingVelocities
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.KillingComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameCharts
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff Topology
open Set Filter ContinuousLinearMap
open SmoothManifolds.MaximalFlowData
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.KillingVelocities

noncomputable section

namespace GeoEleven.KillingVelocities

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I[" E "]" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "B[" E "]" => frameModel E
local notation "L[" E "]" => E →L[ℝ] E
local notation "C[" E "]" => 𝓘(ℝ, E × L[E])

open Specs.GeoEleven.KillingFlow (lieMetricValue)
open Specs.GeoEleven.Fields (fieldBracketValue)

def killingSubmodule [FiniteDimensional ℝ E] (g : RiemannianMetricData (M := M) I[E]) : KillingSubmodule g := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨{ carrier := {V | Specs.GeoEleven.KillingFlow.isKillingValue g V}
            zero_mem' := ?_
            add_mem' := ?_
            smul_mem' := ?_ }, fun _ => Iff.rfl⟩
  · intro V W hV hW
    refine ⟨(V + W).contMDiff, ?_⟩
    intro X Y hX hY p
    have hv := hV.2 X Y hX hY p
    have hw := hW.2 X Y hX hY p
    simp only [lieMetricValue, fieldBracketValue, ContMDiffSection.coe_add, Pi.add_apply,
      VectorField.mlieBracket_add_left V.mdifferentiableAt W.mdifferentiableAt,
      map_add, add_apply] at hv hw ⊢
    let d : TangentSpace I[E] p →L[ℝ] ℝ :=
      mfderiv I[E] R (fun q => g.inner q (X q) (Y q)) p
    change d (V p) - _ - _ = 0 at hv
    change d (W p) - _ - _ = 0 at hw
    change d (V p) + d (W p) - _ - _ = 0
    linarith
  · refine ⟨(0 : SmoothFields E M).contMDiff, ?_⟩
    intro X Y _ _ p
    simp [lieMetricValue, fieldBracketValue, VectorField.mlieBracket_zero_left]
    change (0 : ℝ) - 0 = 0
    exact sub_zero _
  · intro a V hV
    refine ⟨(a • V).contMDiff, ?_⟩
    intro X Y hX hY p
    have hv := hV.2 X Y hX hY p
    simp only [lieMetricValue, fieldBracketValue, ContMDiffSection.coe_smul, Pi.smul_apply,
      VectorField.mlieBracket_const_smul_left V.mdifferentiableAt,
      map_smul, smul_apply, smul_eq_mul] at hv ⊢
    let d : TangentSpace I[E] p →L[ℝ] ℝ :=
      mfderiv I[E] R (fun q => g.inner q (X q) (Y q)) p
    change d (V p) - _ - _ = 0 at hv
    change a * d (V p) - _ - _ = 0
    rw [← mul_sub, ← mul_sub, hv, mul_zero]

theorem killingSubmodule_exists : killingSubmodule_existsType :=
  fun g => ⟨killingSubmodule g⟩

variable [FiniteDimensional ℝ E] {h : IsOpen (frameSet E M)} (u : frameOpen h)

open private contMDiffAt_inverseChart chartField_apply differentiableAt_chartField
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FieldBracket

private theorem coordinateField_differentiable (V : SmoothFields E M) :
    DifferentiableAt ℝ (coordinateField u V) (extChartAt I[E] u.val.1 u.val.1) := by
  let p := u.val.1
  let c := extChartAt I[E] p
  apply (differentiableAt_chartField (x := p) (V.contMDiff p)).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with z hz
  exact (chartField_apply hz (⇑V)).symm

def velocityLinearMap : VelocityLinearMap u := by
  refine ⟨{ toFun := frameVelocity u, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro V W
    have hAdd : coordinateField u (V + W) = coordinateField u V + coordinateField u W :=
      funext fun z => map_add _ _ _
    simp only [frameVelocity, velocityCoordinates, hAdd, Pi.add_apply,
      fderiv_add (coordinateField_differentiable u V) (coordinateField_differentiable u W),
      add_comp, ← Prod.mk_add_mk]
    exact map_add _ _ _
  · intro a V
    have hSmul : coordinateField u (a • V) = a • coordinateField u V :=
      funext fun z => map_smul _ _ _
    simp only [frameVelocity, velocityCoordinates, hSmul, Pi.smul_apply,
      fderiv_const_smul (coordinateField_differentiable u V),
      smul_comp, ← Prod.smul_mk, RingHom.id_apply]
    exact map_smul _ _ _

theorem velocityLinearMap_exists : velocityLinearMap_existsType :=
  fun u => ⟨velocityLinearMap u⟩

theorem frameVelocity_inChart : frameVelocity_inChartType := by
  intro E M _ _ _ _ _ _ h u V
  have hc := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm'
    («I» := B[E]) (mem_extChartAt_source u)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hc
  exact congrArg (fun D : (E × L[E]) →L[ℝ] (E × L[E]) => D (velocityCoordinates u V)) hc

omit [FiniteDimensional ℝ E] in
private theorem spatialJacobian_hasDerivAt
    {G : ℝ × E → E} {z : E} {X : E → E}
    (hG : ContDiffAt ℝ 2 G (0, z))
    (hX : (fun w => fderiv ℝ G (0, w) (1, 0)) =ᶠ[𝓝 z] X) :
    HasDerivAt (fun t : ℝ => (fderiv ℝ G (t, z)).comp (inr ℝ ℝ E))
      (fderiv ℝ X z) 0 := by
  let D := fderiv ℝ (fderiv ℝ G) (0, z)
  let S := inr ℝ ℝ E
  let J := (compL ℝ E (ℝ × E) E).flip S
  have hd : HasFDerivAt (fderiv ℝ G) D (0, z) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have ht := hd.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z))
  have hs : HasFDerivAt (fun w : E => fderiv ℝ G (0, w)) (D.comp S) z :=
    hd.comp z ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z))
  have hv := (hs.clm_apply (hasFDerivAt_const (1, (0 : E)) z)).congr_of_eventuallyEq hX.symm
  have heq : J (D (1, 0)) = fderiv ℝ X z := by
    ext v
    have hv' := congrArg (fun A : L[E] => A v) hv.fderiv
    have hs' := (hG.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, v)
    change D (1, 0) (0, v) = D (0, v) (1, 0) at hs'
    change D (1, 0) (0, v) = fderiv ℝ X z v
    simpa only [hs', comp_apply, add_apply, flip_apply, zero_apply, map_zero, zero_add,
      add_zero, inr_apply, S] using hv'.symm
  have hj := J.hasFDerivAt.comp_hasDerivAt 0 ht
  change HasDerivAt (fun t : ℝ => (fderiv ℝ G (t, z)).comp (inr ℝ ℝ E))
    (J (D (1, 0))) 0 at hj
  rwa [heq] at hj

open private hom_coordinates from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameCharts

omit [FiniteDimensional ℝ E] in
private theorem frameChart_apply (w : frameOpen h)
    (hw : w.val.1 ∈ (extChartAt I[E] u.val.1).source) :
    extChartAt B[E] u w =
      (extChartAt I[E] u.val.1 w.val.1, (mfderiv I[E] I[E] (extChartAt I[E] u.val.1) w.val.1).comp w.val.2) := by
  change extChartAt B[E] u.val w.val = _
  rw [FiberBundle.extChartAt]
  apply Prod.ext
  · rfl
  · change (trivializationAt L[E] _ u.val.1 w.val).2 = _
    have hs : w.val.1 ∈ (chartAt E u.val.1).source := by
      rwa [← extChartAt_source (I[E]) u.val.1]
    rw [hom_trivializationAt_apply, hom_coordinates,
      TangentBundle.continuousLinearMapAt_trivializationAt hs]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem liftedFlow_val (g : RiemannianMetricData (M := M) I[E])
    (φ : ℝ → Specs.GeoEleven.IsometryFrames.isometryGroupValue g) (t : ℝ) :
    (liftedFlow g u φ t).val =
      ⟨(φ t).val u.val.1, (mfderiv I[E] I[E] (φ t).val u.val.1).comp u.val.2⟩ := by
  have he : (show u.val.2.IsInvertible from u.property).choose.toContinuousLinearMap =
      u.val.2 := (show u.val.2.IsInvertible from u.property).choose_spec
  change (⟨(φ t).val u.val.1,
    (mfderiv I[E] I[E] (φ t).val u.val.1).comp
      (show u.val.2.IsInvertible from u.property).choose.toContinuousLinearMap⟩ : FrameHom E M) = _
  rw [he]

set_option maxHeartbeats 1000000 in
theorem liftedFlow_hasVelocity : liftedFlow_hasVelocityType := by
  intro E M _ _ _ _ _ _ g h u V F φ hF
  obtain ⟨hMax, _, hSmooth, hφ⟩ := hF
  let p := u.val.1
  let c := extChartAt I[E] p
  let z := c p
  let f : ℝ × M → M := fun q => (φ q.1).val q.2
  let G : ℝ × E → E := fun q => c (f (q.1, c.symm q.2))
  let X := coordinateField u V
  let α := liftedFlow g u φ
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hz : z ∈ c.target := c.map_source hp
  have hcz : c.symm z = p := c.left_inv hp
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I[E]) I[E] ∞ f := by
    have he : f = flow F := funext fun q => hφ q.1 q.2
    rwa [he]
  have h0 (q : M) : f (0, q) = q := (hφ 0 q).trans (hMax q).2.1
  have hG {t : ℝ} {w : E} (hw : w ∈ c.target) (hs : f (t, c.symm w) ∈ c.source) :
      ContDiffAt ℝ ∞ G (t, w) := by
    have hInput : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I[E]) ∞
        (fun q : ℝ × E => (q.1, c.symm q.2)) (t, w) :=
      (contDiff_fst.contMDiff.contMDiffAt).prodMk
        ((contMDiffAt_inverseChart hw).comp (t,w) contDiff_snd.contMDiff.contMDiffAt)
    have hc : ContMDiffAt I[E] I[E] ∞ c (f (t, c.symm w)) :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I[E]) p])
    exact (hc.comp (t,w) ((hf _).comp (t,w) hInput)).contDiffAt
  have hG0 : ContDiffAt ℝ ∞ G (0, z) := hG hz (by rwa [h0, hcz])
  have hTime {w : E} (hw : w ∈ c.target) :
      HasDerivAt (fun t => G (t, w)) (X w) 0 := by
    let q := c.symm w
    have hmem := (hMax q).1
    have ht := ((hMax q).2.2.1 0 hmem).hasMFDerivAt ((F.interval q).isOpen.mem_nhds hmem)
    have hInit : F.curve q 0 = q := (hMax q).2.1
    have hc : MDifferentiableAt I[E] I[E] c (F.curve q 0) := by
      rw [hInit]
      exact (contMDiffAt_extChartAt' (n := ∞) (by
        rw [← extChartAt_source (I[E]) p]
        exact c.map_target hw)).mdifferentiableAt (by simp)
    have hd' : HasFDerivAt (fun t => c (F.curve q t))
        ((mfderiv I[E] I[E] c (F.curve q 0)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.curve q 0)))) 0 :=
      (hc.hasMFDerivAt.comp 0 ht).hasFDerivAt
    have hd := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := E) hd'
    change HasDerivAt (fun t => c (F.curve q t))
      ((mfderiv I[E] I[E] c (F.curve q 0)) (((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.curve q 0))) 1)) 0 at hd
    have he : (fun t => G (t, w)) = (fun t => c (F.curve q t)) :=
      funext fun t => congrArg c (hφ t q)
    rw [he]
    have hOne : ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.curve q 0))) 1 = V (F.curve q 0) := by
      rw [smulRight_apply, one_apply_eq_self, one_smul]
    rw [hOne, hInit] at hd
    exact hd
  have hX : (fun w => fderiv ℝ G (0, w) (1, 0)) =ᶠ[𝓝 z] X := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with w hw
    have hd : HasFDerivAt G (fderiv ℝ G (0, w)) (0, w) :=
      (hG hw (by rw [h0]; exact c.map_target hw)).differentiableAt (by simp) |>.hasFDerivAt
    have ht : HasDerivAt (fun t => G (t, w)) (fderiv ℝ G (0, w) (1, 0)) 0 :=
      hd.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 w)) rfl
    exact ht.unique (hTime hw)
  have hsmoothSlice (t : ℝ) : ContMDiff I[E] I[E] ∞ (fun x => f (t, x)) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hspatial {t : ℝ} (hs : f (t, p) ∈ c.source) :
      ((fderiv ℝ G (t, z)).comp (inr ℝ ℝ E)).comp (coordinateFrame u) =
        (mfderiv I[E] I[E] c (f (t, p))).comp
          ((mfderiv I[E] I[E] (fun x => f (t, x)) p).comp u.val.2) := by
    have hsrc : f (t, c.symm z) ∈ c.source := by rwa [hcz]
    have hd := (hG hz hsrc).differentiableAt (by simp) |>.hasFDerivAt.comp z
      ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
    have hc : MDifferentiableAt I[E] I[E] c (f (t, c.symm z)) :=
      (contMDiffAt_extChartAt' (n := ∞) (by
        rwa [← extChartAt_source (I[E]) p])).mdifferentiableAt (by simp)
    have hi := ((contMDiffAt_inverseChart hz).mdifferentiableAt (by simp)).hasMFDerivAt
    have hm := hc.hasMFDerivAt.comp z
      ((((hsmoothSlice t) (c.symm z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z hi)
    have he := hd.unique hm.hasFDerivAt
    change (fderiv ℝ G (t, z)).comp (inr ℝ ℝ E) =
      (mfderiv I[E] I[E] c (f (t, c.symm z))).comp
        ((mfderiv I[E] I[E] (fun x => f (t, x)) (c.symm z)).comp (mfderiv I[E] I[E] c.symm z)) at he
    rw [hcz] at he
    have hInv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hp
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hInv
    rw [he]
    let A := mfderiv I[E] I[E] c (f (t, p))
    let D := mfderiv I[E] I[E] (fun x => f (t, x)) p
    let K := mfderiv I[E] I[E] c.symm z
    let C := mfderiv I[E] I[E] c p
    change K.comp C = ContinuousLinearMap.id ℝ _ at hInv
    change (A.comp (D.comp K)).comp (C.comp u.val.2) = A.comp (D.comp u.val.2)
    ext v
    change A (D (K (C (u.val.2 v)))) = A (D (u.val.2 v))
    exact congrArg (fun x => A (D x))
      (congrArg (fun Q : TangentSpace I[E] p →L[ℝ] TangentSpace I[E] p => Q (u.val.2 v)) hInv)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f (t, p) ∈ c.source := by
    have ht : ContinuousAt (fun t : ℝ => f (t, p)) 0 :=
      (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    apply ht.preimage_mem_nhds
    rw [h0]
    exact (isOpen_extChartAt_source p).mem_nhds hp
  have hα0 : α 0 = u := by
    apply Subtype.ext
    rw [liftedFlow_val]
    have he : ((φ 0).val : M → M) = id := funext h0
    rw [he, mfderiv_id, id_comp]
    cases u.val
    rfl
  let k := extChartAt B[E] u
  have hChart : HasDerivAt (fun t => k (α t)) (velocityCoordinates u V) 0 := by
    have hJ := spatialJacobian_hasDerivAt (hG0.of_le (by simp)) hX
    let C := (compL ℝ E E E).flip (coordinateFrame u)
    have hPair := (hTime hz).prodMk (C.hasFDerivAt.comp_hasDerivAt 0 hJ)
    apply hPair.congr_of_eventuallyEq
    filter_upwards [hnear] with t ht
    have hbase : (α t).val.1 ∈ c.source := by
      rw [liftedFlow_val]
      exact ht
    change extChartAt B[E] u (α t) = (G (t, z), C ((fderiv ℝ G (t, z)).comp (inr ℝ ℝ E)))
    rw [frameChart_apply u _ hbase, liftedFlow_val]
    exact Prod.ext (by rw [show G (t, z) = c (f (t, p)) by simp only [G, hcz]]) (hspatial ht).symm
  -- Recover the frame curve by the inverse chart on its open target.
  have hk : MDifferentiableAt C[E] B[E] k.symm (k u) :=
    (mdifferentiableOn_extChartAt_symm («I» := B[E]) _ (mem_extChartAt_target u)).mdifferentiableAt
      ((isOpen_extChartAt_target u).mem_nhds (mem_extChartAt_target u))
  let A := mfderiv C[E] B[E] k.symm (k u)
  have hk' : HasMFDerivAt C[E] B[E] k.symm (k (α 0)) A := by
    rw [hα0]
    exact hk.hasMFDerivAt
  have hcoord : HasMFDerivAt R C[E] (fun t => k (α t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (velocityCoordinates u V)) :=
    hChart.hasFDerivAt.hasMFDerivAt
  have hComp : HasMFDerivAt R B[E] (k.symm ∘ fun t => k (α t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (frameVelocity u V)) := by
    refine (hk'.comp 0 hcoord).congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro r
    let t : ℝ := r
    change A (t • velocityCoordinates u V) = t • A (velocityCoordinates u V)
    exact map_smul A t _
  apply hComp.congr_of_eventuallyEq_abuse
  -- A lifted frame is in this chart whenever its base is in the base chart.
  filter_upwards [hnear] with t ht
  symm
  apply k.left_inv
  change α t ∈ (extChartAt B[E] u).source
  rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage, ← extChartAt_source B[E]]
  rw [FiberBundle.extChartAt, PartialEquiv.trans_source]
  have hbase : (α t).val.1 ∈ c.source := by
    rw [liftedFlow_val]
    exact ht
  have htriv : (α t).val ∈ (trivializationAt L[E] _ p).source := by
    rw [Bundle.Trivialization.mem_source, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I[E]) p]
    exact ⟨Set.mem_univ _, hbase⟩
  refine ⟨htriv, ?_⟩
  change (trivializationAt L[E] _ p (α t).val).1 ∈ c.source ∧ _ ∈ Set.univ
  exact ⟨(Bundle.Trivialization.coe_fst _ htriv).symm ▸ hbase, Set.mem_univ _⟩

theorem velocityRange_eq : velocityRange_eqType := by
  intro E M _ _ _ _ _ _ _ _ _ g h u S J hg w
  constructor
  · rintro ⟨V, hV, rfl⟩
    have hKill := (S.property V).mp hV
    obtain ⟨F, φ, hF, htime, hs, hφ, _, _⟩ :=
      KillingComplete.globalIsometricFlow_exists g hg (⇑V) hKill
    exact ⟨V, F, φ, hKill, ⟨hF, htime, hs, hφ⟩,
      (liftedFlow_hasVelocity g u V F φ ⟨hF, htime, hs, hφ⟩).congr_mfderiv
        (congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight) (J.property V).symm)⟩
  · rintro ⟨V, F, φ, hV, hF, hw⟩
    refine ⟨V, (S.property V).mpr hV, (J.property V).trans ?_⟩
    have hEq := (liftedFlow_hasVelocity g u V F φ hF).mfderiv.symm.trans hw.mfderiv
    have hEval := congrArg (fun D : ℝ →L[ℝ] TangentSpace B[E] (liftedFlow g u φ 0) => D 1) hEq
    change (1 : ℝ) • frameVelocity u V = (1 : ℝ) • w at hEval
    simpa only [one_smul] using hEval

end GeoEleven.KillingVelocities
