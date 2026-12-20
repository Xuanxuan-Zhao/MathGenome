import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.ShortJacobi
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.IndexParts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.Index.ShortJacobi

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData
open P202.ConnectionData P202.CurvatureData P202.GeodesicData P202.LeviCivitaData
  P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.ParallelReduction Specs.Geo0702.Index.ShortJacobi
open Geo0702.Index.ParallelReduction
open P202.Geometry

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)}
  {a b : ℝ}

section CoordinateSolutions

variable {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
  (hq : IsGeodesicOn S C I.carrier q) (hab : a < b) (hs : Icc a b ⊆ I.carrier)
  {g : RiemannianMetric S} (hC : IsLeviCivita g C)
  (F : Frame g C I q) (R : CurvatureTensor S)

local notation "γ" => restrictSegmentValue C I q hq hab hs
local notation "P" => F.atTime

include hC in
private theorem coordinateRestriction_jet (f : ℝ → Euclidean n)
    (hd : ∀ t ∈ I.carrier, HasDerivAt f (deriv f t) t)
    (hdd : ∀ t ∈ I.carrier, HasDerivAt (deriv f) (-(radial R q P t (f t))) t) :
    (γ).IsJacobiJet R (fun t => P t.val (f t.val)) (fun t => P t.val (deriv f t.val)) := by
  rw [jacobi_jet_iff g hq hab hs F hC R]
  have hEq (v : ℝ → Euclidean n) :
      EqOn (fun s => (P (projIcc a b hab.le s).val).symm
        ((γ).fieldRepresentative (fun t => P t.val (v t.val)) s)) v (Icc a b) := by
    intro s hs'
    simp [Segment.fieldRepresentative, projIcc_of_mem hab.le hs']
  intro t ht
  exact ⟨(hd t (hs ht)).hasDerivWithinAt.congr (hEq f) (hEq f ht) |>.congr_deriv
      (hEq (deriv f) ht).symm,
    (hdd t (hs ht)).hasDerivWithinAt.congr (hEq (deriv f)) (hEq (deriv f) ht)
      |>.congr_deriv (congrArg (fun x => -(radial R q P t x)) (hEq f ht).symm)⟩

include hC in
private def coordinateSolution (f : ℝ → Euclidean n)
    (hd : ∀ t ∈ I.carrier, HasDerivAt f (deriv f t) t)
    (hdd : ∀ t ∈ I.carrier, HasDerivAt (deriv f) (-(radial R q P t (f t))) t) :
    jacobiFields γ R :=
  ⟨fun t => P t.val (f t.val), _, coordinateRestriction_jet hq hab hs hC F R f hd hdd⟩

end CoordinateSolutions

open private smooth_radial_operator radial_eq_operator from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction
open private singlePartition fieldRegular_mono from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData

private theorem jacobi_piecewiseSmooth (g : RiemannianMetric S)
    (hC : IsLeviCivita g C) (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (γ : Segment C a b) (J : jacobiFields γ R) : J.val ∈ piecewiseSmoothFields γ := by
  obtain ⟨I, q, hs, hq, heq⟩ := γ.extends_geodesic
  have hab := γ.ordered
  have hγ : γ = restrictSegmentValue C I q hq hab hs := by
    cases γ with
    | mk ordered phase _ =>
      dsimp [restrictSegmentValue] at heq ⊢
      congr 1
      exact funext fun t => (heq t).symm
  subst γ
  let γ := restrictSegmentValue C I q hq hab hs
  have ha : a ∈ I.carrier := hs γ.left.property
  obtain ⟨F, _⟩ := exists_adaptedFrame g hC I q hq ha
  obtain ⟨U, hU, hsol⟩ := smooth_coordinate_solutions I
    (JacobiIVP.radialCoordinateOperator R q F.atTime) (smooth_radial_operator g hq F R) ha
  obtain ⟨e, he⟩ := jacobiInitialData g C hC R hR γ
  let d := ((F.atTime a).symm (e J).1, (F.atTime a).symm (e J).2)
  have hu : ContDiffOn ℝ ∞ (U d) I.carrier :=
    hU.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, mem_univ _⟩)
  have hd t (ht : t ∈ I.carrier) : HasDerivAt (U d) (deriv (U d) t) t :=
    ((hu.contDiffAt (I.isOpen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hdd t (ht : t ∈ I.carrier) :
      HasDerivAt (deriv (U d)) (-(radial R q F.atTime t (U d t))) t := by
    rw [radial_eq_operator]
    exact (hsol d).2.2 t ht
  let K := coordinateSolution hq hab hs hC F R (U d) hd hdd
  have hKe : e K = e J := by
    rw [he K _ (coordinateRestriction_jet hq hab hs hC F R (U d) hd hdd)]
    change (F.atTime a (U d a), F.atTime a (deriv (U d) a)) = e J
    rw [(hsol d).1, (hsol d).2.1]
    exact Prod.ext ((F.atTime a).apply_symm_apply _) ((F.atTime a).apply_symm_apply _)
  rw [← e.injective hKe]
  have hreg : FieldRegularOn ⊤ γ K.val (Icc a b) := by
    apply (field_regular_iff g hq hab hs F ⊤ K.val Subset.rfl).mpr
    intro t ht
    refine ⟨U d, hu.contDiffAt (I.isOpen.mem_nhds (hs ht)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hmem
    simp [K, coordinateSolution, Segment.fieldRepresentative, projIcc_of_mem hab.le hmem]
  exact ⟨singlePartition hab, fun i => fieldRegular_mono hreg ((singlePartition hab).piece_subset i)⟩

private def endpointValues (γ : Segment C a b) (R : CurvatureTensor S) :
    jacobiFields γ R →ₗ[ℝ]
      (TangentSpace S (γ.phase γ.left).1 × TangentSpace S (γ.phase γ.right).1) where
  toFun J := (J.val γ.left, J.val γ.right)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem endpointValues_injective (γ : Segment C a b) (R : CurvatureTensor S)
    (hnc : ∀ J : fixedEndpoints γ (jacobiFields γ R), J = 0) :
    Function.Injective (endpointValues γ R) := by
  let (t : Icc a b) : AddCommGroup (TangentSpace S (γ.phase t).1) :=
    Submodule.addCommGroup (pointDerivations (germEvaluation S (γ.phase t).1))
  let : AddCommGroup (jacobiFields γ R) := Submodule.addCommGroup _
  intro J K h
  have hm : endpointValues γ R (J - K) = 0 := by rw [map_sub, h, sub_self]
  have hh : (J - K).val γ.left = 0 ∧ (J - K).val γ.right = 0 :=
    ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩
  exact sub_eq_zero.mp (congrArg Subtype.val (hnc ⟨J - K, hh⟩))

theorem endpointInterpolation : EndpointInterpolation.{u} := by
  intro n M _ S g C hC R hR a b γ hpos
  have hnc (J : fixedEndpoints γ (jacobiFields γ R)) : J = 0 := by
    let V : fixedEndpoints γ (piecewiseSmoothFields γ) :=
      ⟨⟨J.val.val, jacobi_piecewiseSmooth g hC R hR γ J.val⟩, J.property⟩
    obtain ⟨D, hD⟩ := J.val.property
    have hzero := Geo0702.Index.IndexParts.jacobiGreenFixed g hC R hR (m := ⊤)
      (by simp) V V D hD
    have hV : V = 0 := by
      by_contra hn
      exact (ne_of_gt (hpos V hn)) hzero
    exact Subtype.ext (Subtype.ext (congrArg (fun W => W.val.val) hV))
  refine ⟨hnc, ?_⟩
  obtain ⟨e, _⟩ := jacobiInitialData g C hC R hR γ
  obtain ⟨O, hO, hp, ⟨f⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) (γ.phase γ.left).1
  obtain ⟨O', hO', hp', ⟨f'⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) (γ.phase γ.right).1
  let B := (f'.basis ⟨_, hp'⟩).equiv (f.basis ⟨_, hp⟩) (Equiv.refl _)
  let A := (LinearEquiv.refl ℝ (TangentSpace S (γ.phase γ.left).1)).prodCongr B
  let L := A.toLinearMap ∘ₗ endpointValues γ R ∘ₗ e.symm.toLinearMap
  have hL : Function.Injective L := A.injective.comp
    ((endpointValues_injective γ R hnc).comp e.symm.injective)
  let : FiniteDimensional ℝ (TangentSpace S (γ.phase γ.left).1) :=
    (f.basis ⟨_, hp⟩).finiteDimensional_of_finite
  have hsurj : Function.Surjective (endpointValues γ R) := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hL (A y)
    exact ⟨e.symm x, A.injective hx⟩
  exact ⟨LinearEquiv.ofBijective _ ⟨endpointValues_injective γ R hnc, hsurj⟩, fun _ => rfl⟩


section PiecewiseCalculus

open intervalIntegral

private theorem piecewise_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (P : Partition a b)
    (hf : ∀ i : Fin (P.interiorNodes + 1), IntervalIntegrable f volume (P.node i.castSucc) (P.node i.succ)) :
    IntervalIntegrable f volume a b := by
  have h (i : Fin (P.interiorNodes + 2)) : IntervalIntegrable f volume a (P.node i) := by
    induction i using Fin.induction with
    | zero => simp [P.first]
    | succ i hi => exact hi.trans (hf i)
  simpa only [P.last] using h (Fin.last (P.interiorNodes + 1))

private theorem deriv_agrees_on_interior (P : Partition a b) {f : ℝ → Euclidean n}
    (i : Fin (P.interiorNodes + 1)) :
    EqOn (deriv f) (derivWithin f (P.piece i))
      (Ioo (P.node i.castSucc) (P.node i.succ)) := by
  intro t ht
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm

private theorem piecewise_deriv_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → Euclidean n} (P : Partition a b) (hf : ∀ i, ContDiffOn ℝ 1 f (P.piece i))
    {G : Euclidean n → E} (hG : Continuous G) :
    ∀ i : Fin (P.interiorNodes + 1), IntervalIntegrable (fun t => G (deriv f t)) volume (P.node i.castSucc) (P.node i.succ) := by
  intro i
  have hi := P.strictMono (Fin.castSucc_lt_succ (i := i))
  have hcont := (hf i).continuousOn_derivWithin (uniqueDiffOn_Icc hi) (by norm_num)
  apply (intervalIntegrable_congr_uIoo (g := fun t => G (derivWithin f (P.piece i) t)) ?_).mpr
  swap
  · rw [uIoo_of_le hi.le]
    intro t ht
    exact congrArg G (deriv_agrees_on_interior P i ht)
  exact (hG.comp_continuousOn hcont).intervalIntegrable_of_Icc hi.le

private theorem piecewise_ftc {f : ℝ → Euclidean n} (P : Partition a b)
    (hf : ∀ i, ContDiffOn ℝ 1 f (P.piece i)) {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ s in a..t, deriv f s) = f t - f a := by
  have hpiece := piecewise_deriv_integrable P hf continuous_id
  have hsub (i : Fin (P.interiorNodes + 1)) (s : ℝ) (hs : s ∈ P.piece i) :
      IntervalIntegrable (deriv f) volume (P.node i.castSucc) s ∧
      (∫ u in P.node i.castSucc..s, deriv f u) = f s - f (P.node i.castSucc) := by
    have hi := P.strictMono (Fin.castSucc_lt_succ (i := i))
    have hInt : IntervalIntegrable (deriv f) volume (P.node i.castSucc) s := by
      apply (hpiece i).mono_set
      rw [uIcc_of_le hs.1, uIcc_of_le hi.le]
      exact Icc_subset_Icc le_rfl hs.2
    refine ⟨hInt, integral_eq_sub_of_hasDerivAt_of_le hs.1
      ((hf i).continuousOn.mono (Icc_subset_Icc le_rfl hs.2)) ?_ hInt⟩
    intro x hx
    have hmem : P.piece i ∈ 𝓝 x := Icc_mem_nhds hx.1 (hx.2.trans_le hs.2)
    exact (((hf i).contDiffAt hmem).differentiableAt one_ne_zero).hasDerivAt
  have hprefix (i : Fin (P.interiorNodes + 2)) :
      IntervalIntegrable (deriv f) volume a (P.node i) ∧
      (∫ u in a..P.node i, deriv f u) = f (P.node i) - f a := by
    induction i using Fin.induction with
    | zero => simp [P.first]
    | succ i ih =>
      have hi := P.strictMono (Fin.castSucc_lt_succ (i := i))
      have h := hsub i _ (right_mem_Icc.mpr hi.le)
      refine ⟨ih.1.trans h.1, ?_⟩
      rw [← integral_add_adjacent_intervals ih.1 h.1, ih.2, h.2]
      abel
  obtain ⟨i, hi⟩ := IndexLemma.exists_closed_piece P.node P.strictMono.monotone
    (by simpa only [P.first, P.last] using ht)
  have h := hsub i t hi
  rw [← integral_add_adjacent_intervals (hprefix i.castSucc).1 h.1,
    (hprefix i.castSucc).2, h.2]
  abel

private theorem integral_square_bound {w : ℝ → ℝ} {a t : ℝ}
    (hat : a ≤ t) (hw : IntervalIntegrable w volume a t)
    (hsq : IntervalIntegrable (fun s => w s ^ 2) volume a t) :
    (∫ s in a..t, w s) ^ 2 ≤ (t - a) * ∫ s in a..t, w s ^ 2 := by
  rcases hat.eq_or_lt with rfl | hlt
  · simp
  let c := (∫ s in a..t, w s) / (t - a)
  have hpos := integral_nonneg_of_forall (μ := volume) (f := fun s => (w s - c) ^ 2)
    hat (fun _ => sq_nonneg _)
  have hlinear : IntervalIntegrable (fun s => (2 * c) * w s) volume a t :=
    hw.const_mul _
  have heq (s : ℝ) : (w s - c) ^ 2 = (w s ^ 2 - (2 * c) * w s) + c ^ 2 := by ring
  simp_rw [heq] at hpos
  rw [integral_add (hsq.sub hlinear) (intervalIntegrable_const (c := c ^ 2)),
    integral_sub hsq hlinear, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hpos
  have hc : (t - a) * c = ∫ s in a..t, w s := by
    dsimp [c]
    field_simp [ne_of_gt (sub_pos.mpr hlt)]
  have H := mul_nonneg (sub_nonneg.mpr hat) hpos
  rw [← hc] at H ⊢
  ring_nf at H ⊢
  linarith only [H]

private theorem pointwise_poincare {f : ℝ → Euclidean n} (P : Partition a b)
    (hf : ∀ i, ContDiffOn ℝ 1 f (P.piece i)) (hzero : f a = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖f t‖ ^ 2 ≤ (b - a) * ∫ s in a..b, ‖deriv f s‖ ^ 2 := by
  have hab := ht.1.trans ht.2
  have hd : IntervalIntegrable (deriv f) volume a b :=
    piecewise_integrable P (piecewise_deriv_integrable P hf continuous_id)
  have hsq : IntervalIntegrable (fun t => ‖deriv f t‖ ^ 2) volume a b := piecewise_integrable P
    (piecewise_deriv_integrable P hf (continuous_norm.pow 2))
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl ht.2
  have hftc := piecewise_ftc P hf ht
  rw [hzero, sub_zero] at hftc
  have hnorm := norm_integral_le_integral_norm (μ := volume) (f := deriv f) ht.1
  rw [hftc] at hnorm
  have hs := integral_square_bound ht.1 (hd.norm.mono_set hsub) (hsq.mono_set hsub)
  have hp := integral_nonneg_of_forall (μ := volume) (f := fun s => ‖deriv f s‖ ^ 2)
    ht.1 (fun _ => sq_nonneg _)
  have hpt := integral_nonneg_of_forall (μ := volume) (f := fun s => ‖deriv f s‖ ^ 2)
    ht.2 (fun _ => sq_nonneg _)
  have hintr := hsq.mono_set (show uIcc t b ⊆ uIcc a b by
    rw [uIcc_of_le ht.2, uIcc_of_le hab]
    exact Icc_subset_Icc ht.1 le_rfl)
  have hle : (∫ s in a..t, ‖deriv f s‖ ^ 2) ≤ ∫ s in a..b, ‖deriv f s‖ ^ 2 := by
    rw [← integral_add_adjacent_intervals (hsq.mono_set hsub) hintr]
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (hs.trans (mul_le_mul (by linarith [ht.2]) hle hp (sub_nonneg.mpr hab)))

end PiecewiseCalculus


private theorem norm_sq_le_dot (x : Euclidean n) : ‖x‖ ^ 2 ≤ dot x x := by
  have hnon : 0 ≤ dot x x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h : ‖x‖ ≤ Real.sqrt (dot x x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnon, Real.norm_eq_abs, sq_abs, sq]
    exact Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hnon)

private theorem dot_apply_le (A : Euclidean n →L[ℝ] Euclidean n) (x : Euclidean n) :
    dot (A x) x ≤ ((n : ℝ) * ‖A‖) * ‖x‖ ^ 2 := by
  have h (i : Fin n) : A x i * x i ≤ ‖A‖ * ‖x‖ * ‖x‖ := calc
    _ ≤ |A x i * x i| := le_abs_self _
    _ = ‖A x i‖ * ‖x i‖ := by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := mul_le_mul ((norm_le_pi_norm (A x) i).trans (A.le_opNorm x))
      (norm_le_pi_norm x i) (norm_nonneg _) (by positivity)
  calc
    dot (A x) x ≤ ∑ _ : Fin n, ‖A‖ * ‖x‖ * ‖x‖ := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp; ring

private theorem continuous_dot : Continuous (fun p : Euclidean n × Euclidean n => dot p.1 p.2) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

private theorem coordinate_integral_pos
    {f : ℝ → Euclidean n} (P : Partition a b) (hf : ∀ i, ContDiffOn ℝ 1 f (P.piece i))
    (hab : a < b) (hzero : f a = 0) (hne : ∃ t ∈ Icc a b, f t ≠ 0)
    {A : ℝ → Euclidean n →L[ℝ] Euclidean n} (hA : ContinuousOn A (Icc a b))
    {K : ℝ} (hK : 0 ≤ K) (hsmall : K * (b - a) ^ 2 < 1)
    (hbound : ∀ t ∈ Icc a b, ∀ x, dot (A t x) x ≤ K * ‖x‖ ^ 2) :
    0 < ∫ t in a..b, (dot (deriv f t) (deriv f t) - dot (A t (f t)) (f t)) := by
  have hd : IntervalIntegrable (fun t => dot (deriv f t) (deriv f t)) volume a b :=
    piecewise_integrable P (piecewise_deriv_integrable P hf (continuous_dot.comp (continuous_id.prodMk continuous_id)))
  have hsq : IntervalIntegrable (fun t => ‖deriv f t‖ ^ 2) volume a b := piecewise_integrable P
    (piecewise_deriv_integrable P hf (continuous_norm.pow 2))
  have hfun (i : Fin (P.interiorNodes + 1)) := (hf i).continuousOn
  have hpos := piecewise_integrable P (f := fun t => ‖f t‖ ^ 2) fun i =>
    ((hfun i).norm.pow 2).intervalIntegrable_of_Icc (P.strictMono (Fin.castSucc_lt_succ (i := i))).le
  have hcurv := piecewise_integrable P (f := fun t => dot (A t (f t)) (f t)) fun i =>
    (continuous_dot.comp_continuousOn (((hA.mono (P.piece_subset i)).clm_apply (hfun i)).prodMk
      (hfun i))).intervalIntegrable_of_Icc (P.strictMono (Fin.castSucc_lt_succ (i := i))).le
  let E := ∫ t in a..b, ‖deriv f t‖ ^ 2
  have hPoincare t (ht : t ∈ Icc a b) : ‖f t‖ ^ 2 ≤ (b - a) * E :=
    pointwise_poincare P hf hzero ht
  obtain ⟨t, ht, hft⟩ := hne
  have hE : 0 < E := pos_of_mul_pos_right
    ((sq_pos_of_pos (norm_pos_iff.mpr hft)).trans_le (hPoincare t ht))
    (sub_nonneg.mpr hab.le)
  have hD : E ≤ ∫ t in a..b, dot (deriv f t) (deriv f t) :=
    intervalIntegral.integral_mono_on hab.le hsq hd fun _ _ => norm_sq_le_dot _
  have hP : (∫ t in a..b, ‖f t‖ ^ 2) ≤ (b - a) ^ 2 * E := by
    have h := intervalIntegral.integral_mono_on hab.le hpos
      (intervalIntegrable_const (c := (b - a) * E)) hPoincare
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    convert h using 1
    ring
  have hR : (∫ t in a..b, dot (A t (f t)) (f t)) ≤ K * ((b - a) ^ 2 * E) := by
    have h := intervalIntegral.integral_mono_on hab.le hcurv (hpos.const_mul K)
      (fun t ht => hbound t ht (f t))
    rw [intervalIntegral.integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hP hK)
  have h := mul_lt_mul_of_pos_right hsmall hE
  rw [intervalIntegral.integral_sub hd hcurv]
  nlinarith only [hD, hR, h]

theorem uniformPositivity : UniformPositivity.{u} := by
  intro n M _ S g C hC R hR a b γ
  obtain ⟨I, q, hs, hq, heq⟩ := γ.extends_geodesic
  have hab := γ.ordered
  have hγ : γ = restrictSegmentValue C I q hq hab hs := by
    cases γ with
    | mk ordered phase _ =>
      dsimp [restrictSegmentValue] at heq ⊢
      congr 1
      exact funext fun t => (heq t).symm
  subst γ
  obtain ⟨F, _⟩ := exists_adaptedFrame g hC I q hq (hs (left_mem_Icc.mpr hab.le))
  let A := JacobiIVP.radialCoordinateOperator R q F.atTime
  have hA : ContinuousOn A (Icc a b) := (smooth_radial_operator g hq F R).continuousOn.mono hs
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K := (n : ℝ) * max N 0
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  let h := (K + 1)⁻¹
  have hpos : 0 < h := inv_pos.mpr (by linarith)
  have hh : (K + 1) * h = 1 := mul_inv_cancel₀ (ne_of_gt (by linarith : 0 < K + 1))
  have hle : h ≤ 1 := by nlinarith [mul_nonneg hK hpos.le]
  refine ⟨h, hpos, ?_⟩
  intro l r hlr hr hshort
  change PositiveFixedIndex g R (restrictSegmentValue C I q hq hlr (hr.trans hs))
  let δ := restrictSegmentValue C I q hq hlr (hr.trans hs)
  intro V hV
  let f := clampCoordinates δ (coordinates δ (fun t => F.atTime t.val) V.val.val)
  obtain ⟨P, hP⟩ := V.val.property
  have hf (i : Fin (P.interiorNodes + 1)) : ContDiffOn ℝ 1 f (P.piece i) := by
    intro t ht
    obtain ⟨z, hz, he⟩ := (field_regular_iff g hq hlr (hr.trans hs) F ⊤ V.val.val
      (P.piece_subset i)).mp (hP i) t ht
    exact (((hz.of_le (by simp)).contDiffWithinAt).congr_of_eventuallyEq_of_mem he ht)
  have hclamp (t : Icc l r) : f t = (F.atTime t.val).symm (V.val.val t) := by
    have hp : projIcc l r hlr.le ↑t = t := projIcc_of_mem hlr.le t.property
    change (F.atTime (projIcc l r hlr.le ↑t).val).symm (V.val.val (projIcc l r hlr.le ↑t)) = _
    rw [hp]
  have hzero : f l = 0 := by
    change f δ.left.val = 0
    rw [hclamp δ.left, V.property.1, map_zero]
  have hne : ∃ t ∈ Icc l r, f t ≠ 0 := by
    by_contra! h
    apply hV
    apply Subtype.ext
    apply Subtype.ext
    funext t
    exact (F.atTime t.val).symm.injective ((hclamp t).symm.trans ((h t t.property).trans (map_zero _).symm))
  have hsmall : K * (r - l) ^ 2 < 1 := by
    have hlen : 0 ≤ r - l := sub_nonneg.mpr hlr.le
    have hlen1 : r - l ≤ 1 := hshort.trans hle
    have hsq : (r - l) ^ 2 ≤ h := by nlinarith [mul_nonneg hlen (sub_nonneg.mpr hlen1)]
    have := mul_le_mul_of_nonneg_left hsq hK
    nlinarith only [this, hh, hpos]
  change 0 < indexIntegral g R δ V.val.val V.val.val
  rw [index_integral_coordinates g hq hlr (hr.trans hs) F hC R _ _ (m := ⊤) (by simp) ⟨P, hP⟩ ⟨P, hP⟩]
  simp_rw [radial_eq_operator R q F.atTime]
  exact coordinate_integral_pos P hf hlr hzero hne (hA.mono hr) hK hsmall fun t ht x =>
    (dot_apply_le (A t) x).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hN t (hr ht)).trans (le_max_left _ _)) (Nat.cast_nonneg _))
        (sq_nonneg _))


private theorem coordinate_solution_initial
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q) (hab : a < b) (hs : Icc a b ⊆ I.carrier)
    {g : RiemannianMetric S} (hC : IsLeviCivita g C)
    (F : Frame g C I q) (R : CurvatureTensor S)
    {U : (Euclidean n × Euclidean n) → ℝ → Euclidean n}
    (hd : ∀ d t, t ∈ I.carrier → HasDerivAt (U d) (deriv (U d) t) t)
    (hdd : ∀ d t, t ∈ I.carrier →
      HasDerivAt (deriv (U d)) (-(radial R q F.atTime t (U d t))) t)
    (hinit : ∀ d, U d a = d.1 ∧ deriv (U d) a = d.2)
    (e : jacobiFields (restrictSegmentValue C I q hq hab hs) R ≃ₗ[ℝ]
      (TangentSpace S (q a).1 × TangentSpace S (q a).1))
    (he : ∀ (J : jacobiFields (restrictSegmentValue C I q hq hab hs) R)
      (V : (restrictSegmentValue C I q hq hab hs).Field),
      (restrictSegmentValue C I q hq hab hs).IsJacobiJet R J.val V →
        e J = (J.val (restrictSegmentValue C I q hq hab hs).left,
          V (restrictSegmentValue C I q hq hab hs).left))
    (d : Euclidean n × Euclidean n) :
    e (coordinateSolution hq hab hs hC F R (U d) (hd d) (hdd d)) =
      (F.atTime a d.1, F.atTime a d.2) := by
  rw [he _ _ (coordinateRestriction_jet hq hab hs hC F R (U d) (hd d) (hdd d))]
  change (F.atTime a (U d a), F.atTime a (deriv (U d) a)) = _
  rw [(hinit d).1, (hinit d).2]

theorem smoothInterpolation : SmoothInterpolation.{u} := by
  intro n M _ S g C hC R hR I q hq l r hlr hs hnc
  let E := Euclidean n
  have hl : l ∈ I.carrier := hs (left_mem_Icc.mpr hlr.le)
  have hr : r ∈ I.carrier := hs (right_mem_Icc.mpr hlr.le)
  obtain ⟨F, _⟩ := exists_adaptedFrame g hC I q hq hl
  obtain ⟨U, hU, hsol⟩ := smooth_coordinate_solutions I
    (JacobiIVP.radialCoordinateOperator R q F.atTime) (smooth_radial_operator g hq F R) hl
  have hu (d : E × E) : ContDiffOn ℝ ∞ (U d) I.carrier :=
    hU.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, mem_univ _⟩)
  have hd (d : E × E) t (ht : t ∈ I.carrier) : HasDerivAt (U d) (deriv (U d) t) t :=
    (((hu d).contDiffAt (I.isOpen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hdd (d : E × E) t (ht : t ∈ I.carrier) :
      HasDerivAt (deriv (U d)) (-(radial R q F.atTime t (U d t))) t := by
    rw [radial_eq_operator]
    exact (hsol d).2.2 t ht
  have hi (d : E × E) : U d l = d.1 ∧ deriv (U d) l = d.2 := ⟨(hsol d).1, (hsol d).2.1⟩
  let B (t : ℝ) : E →L[ℝ] E :=
    JacobiIVP.columnOperator (fun i => U (0, Pi.single i 1) t)
  have hB : ContDiffOn ℝ ∞ B I.carrier := by
    unfold B JacobiIVP.columnOperator
    apply ContDiffOn.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ E E
      (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn (hu _)
  have hlinear (s : ℝ) (hls : l < s) (hsi : Icc l s ⊆ I.carrier) :
      ∃ L : E × E →ₗ[ℝ] E, ∀ d, U d s = L d := by
    let δ := restrictSegmentValue C I q hq hls hsi
    obtain ⟨e, he⟩ := jacobiInitialData g C hC R hR δ
    let P := F.atTime l
    let ev : jacobiFields δ R →ₗ[ℝ] E :=
      (F.atTime s).symm.toLinearMap ∘ₗ (LinearMap.snd ℝ _ _) ∘ₗ endpointValues δ R
    refine ⟨ev ∘ₗ e.symm.toLinearMap ∘ₗ (P.prodCongr P).toLinearMap, fun d => ?_⟩
    let J : jacobiFields δ R := coordinateSolution hq hls hsi hC F R (U d) (hd d) (hdd d)
    have hh : e J = (P d.1, P d.2) :=
      coordinate_solution_initial hq hls hsi hC F R hd hdd hi e he d
    change U d s = ev (e.symm (P d.1, P d.2))
    calc
      U d s = ev J := ((F.atTime s).symm_apply_apply _).symm
      _ = _ := congrArg ev ((e.symm_apply_apply J).symm.trans (congrArg e.symm hh))
  have hBx (s : ℝ) (hls : l < s) (hsi : Icc l s ⊆ I.carrier) (w : E) :
      B s w = U (0, w) s := by
    obtain ⟨L, hL⟩ := hlinear s hls hsi
    let L₀ := L.comp (LinearMap.inr ℝ E E)
    have hsum : ∑ j : Fin n, w j • (Pi.single j 1 : E) = w := by
      funext i
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    change JacobiIVP.columnOperator (fun i => U (0, Pi.single i 1) s) w = U (0, w) s
    rw [JacobiIVP.columnOperator_apply]
    simp_rw [hL]
    change ∑ i : Fin n, w i • L₀ (Pi.single i 1) = L₀ w
    simp_rw [← map_smul]
    rw [← map_sum, hsum]
  have hBu : IsUnit (B r) := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (B r).toLinearMap := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro w hw
      change B r w = 0 at hw
      let γ := restrictSegmentValue C I q hq hlr hs
      let J := coordinateSolution hq hlr hs hC F R (U (0, w)) (hd _) (hdd _)
      have hJ0 : J = 0 := by
        have hleft : J.val γ.left = 0 := by
          change F.atTime l (U (0, w) l) = 0
          simp [(hi (0, w)).1]
        have hright : J.val γ.right = 0 := by
          change F.atTime r (U (0, w) r) = 0
          rw [← hBx r hlr hs, hw, map_zero]
        exact congrArg Subtype.val (hnc ⟨J, hleft, hright⟩)
      obtain ⟨e, he⟩ := jacobiInitialData g C hC R hR γ
      have h := coordinate_solution_initial hq hlr hs hC F R hd hdd hi e he (0, w)
      change e J = _ at h
      have he0 : e (0 : jacobiFields γ R) = 0 := e.toLinearMap.map_zero
      rw [hJ0, he0] at h
      exact (F.atTime l).injective
        ((congrArg Prod.snd h).symm.trans (F.atTime l).toLinearMap.map_zero.symm)
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let O : Set ℝ := (I.carrier ∩ B ⁻¹' {T | IsUnit T}) ∩ Ioi l
  have hO : IsOpen O :=
    (hB.continuousOn.isOpen_inter_preimage I.isOpen Units.isOpen).inter isOpen_Ioi
  have hsub (s : ℝ) (hsO : s ∈ O) : l < s ∧ Icc l s ⊆ I.carrier :=
    ⟨hsO.2, I.ordConnected.out hl hsO.1.1⟩
  let inv (s : ℝ) := Ring.inverse (B s)
  have hinv : ContDiffOn ℝ ∞ inv O := by
    intro s hsO
    have hunit : IsUnit (B s) := hsO.1.2
    have hInv : ContDiffAt ℝ ∞ Ring.inverse (B s) := by
      simpa only [IsUnit.unit_spec] using (contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) hunit.unit)
    exact (hInv.comp s (hB.contDiffAt (I.isOpen.mem_nhds hsO.1.1))).contDiffWithinAt
  let W (t s : ℝ) (p : E × E) := U (p.1, inv s (p.2 - U (p.1, 0) s)) t
  refine ⟨F, O, hO, ⟨⟨hr, hBu⟩, hlr⟩, hsub, W, ?_, ?_⟩
  · let Q := I.carrier ×ˢ O ×ˢ (univ : Set (E × E))
    have ht : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (E × E) => z.1) Q := contDiff_fst.contDiffOn
    have hs' : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (E × E) => z.2.1) Q :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have hx : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (E × E) => z.2.2.1) Q :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hy : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (E × E) => z.2.2.2) Q :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hUs := hU.comp (hs'.prodMk (hx.prodMk (contDiffOn_const (c := (0 : E)))))
      (fun z hz => ⟨hz.2.1.1.1, mem_univ _⟩)
    have hi' := hinv.comp hs' (fun _ hz => hz.2.1)
    exact hU.comp (ht.prodMk (hx.prodMk (hi'.clm_apply (hy.sub hUs))))
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  · intro s hsO hls hsi x y
    let γ := restrictSegmentValue C I q hq hls hsi
    let w := inv s (y - U (x, 0) s)
    let J := coordinateSolution hq hls hsi hC F R (U (x, w)) (hd _) (hdd _)
    have hw : B s w = y - U (x, 0) s :=
      congrArg (fun T : E →L[ℝ] E => T (y - U (x, 0) s))
        (Ring.mul_inverse_cancel (B s) hsO.1.2)
    obtain ⟨L, hL⟩ := hlinear s hls hsi
    have hadd (x' w' : E) : U (x', w') s = U (x', 0) s + B s w' := by
      rw [hBx s hls hsi, hL, hL, hL, ← map_add]
      exact congrArg L (Prod.ext (add_zero x').symm (zero_add w').symm)
    have hJs : J.val γ.right = F.atTime s y := by
      change F.atTime s (U (x, w) s) = F.atTime s y
      rw [hadd, hw]
      congr 1
      abel
    refine ⟨J, ?_, hJs, fun _ => rfl, ?_⟩
    · change F.atTime l (U (x, w) l) = F.atTime l x
      rw [(hi (x, w)).1]
    · intro K hKl hKs
      obtain ⟨e, he⟩ := jacobiInitialData g C hC R hR γ
      let w' := (F.atTime l).symm (e K).2
      have hleft : (e K).1 = F.atTime l x := by
        obtain ⟨D, hD⟩ := K.property
        exact (congrArg Prod.fst (he K D hD)).trans hKl
      let J' := coordinateSolution hq hls hsi hC F R (U (x, w')) (hd _) (hdd _)
      have heJ' : e J' = e K := by
        exact (coordinate_solution_initial hq hls hsi hC F R hd hdd hi e he (x, w')).trans
          (Prod.ext hleft.symm ((F.atTime l).apply_symm_apply _))
      have hv : F.atTime s (U (x, w') s) = F.atTime s y := by
        exact (congrArg (fun V : jacobiFields γ R => V.val γ.right) (e.injective heJ')).trans hKs
      have hweq : w' = w := by
        apply (ContinuousLinearMap.isUnit_iff_bijective.mp hsO.1.2).1
        rw [hw]
        have h := (F.atTime s).injective hv
        rw [hadd] at h
        rw [← h]
        abel
      have hJK := e.injective heJ'
      rw [show J' = J by simp [J', J, hweq]] at hJK
      exact hJK.symm

end Geo0702.Index.ShortJacobi
