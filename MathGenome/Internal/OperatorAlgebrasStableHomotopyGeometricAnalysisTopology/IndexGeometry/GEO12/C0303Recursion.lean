import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Leading
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Recursion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev
set_option maxHeartbeats 800000
section Moments
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Radial integral in the parallel frame after multiplication by √J.
Here j is the predecessor of the transport order. -/
def moment (j : ℕ) (F : ℝ → V) (r : ℝ) : V :=
  ∫ s in (0:ℝ)..1, s^j • F (r*s)

omit [CompleteSpace V] in
theorem moment_rescale (j : ℕ) (F : ℝ → V) (r : ℝ) :
    r^(j+1) • moment j F r = ∫ u in (0:ℝ)..r, u^j • F u := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun u : ℝ => u^j • F u) r
  simp only [mul_zero, mul_one, mul_pow, mul_smul, intervalIntegral.integral_smul] at h
  rw [pow_succ', mul_smul]
  exact h

end Moments

open MeasureTheory
section Parameters
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {U : Set X}

private abbrev I := Icc (0 : ℝ) 1

private def partialX (F : X × ℝ → V) (p : X × ℝ) :=
  fderiv ℝ (fun x => F (x,p.2)) p.1

omit [CompleteSpace V] [LocallyCompactSpace X] in
private theorem partial_smooth {F : X × ℝ → V} {p : X × ℝ}
    (h : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (partialX F) p := by
  apply ContDiffAt.fderiv (n := ∞) (f := fun q : X × ℝ => fun x => F (x,q.2))
    (g := Prod.fst) _ contDiffAt_fst (by simp)
  exact h.comp (p,p.1) (f := fun q : (X × ℝ) × X => (q.2,q.1.2)) (by fun_prop)

omit [CompleteSpace V] in
private theorem param_deriv {F : X × ℝ → V} (ho : IsOpen U)
    (h : ∀ p ∈ U ×ˢ I, ContDiffAt ℝ ∞ F p) (x : X) (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ s in I, F (y,s)) (∫ s in I, partialX F (x,s)) x := by
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset ho hx
  have hc : ContinuousOn (partialX F) (K ×ˢ I) :=
    fun p hp => (partial_smooth (h p ⟨hKU hp.1,hp.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hi (y : X) (hy : y ∈ U) : IntegrableOn (fun s => F (y,s)) I := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro s hs
    exact ((h (y,s) ⟨hy,hs⟩).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => F (y,s)) (F' := fun y s => partialX F (y,s))
    (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hxK)
    ((eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun y hy => (hi y hy).aestronglyMeasurable)
    (hi x hx) ?_ ?_ (integrableOn_const (by simp : volume I ≠ ⊤)) ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => ⟨interior_subset hxK,hs⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs y hy
    exact hC (y,s) ⟨hy,hs⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs y hy
    have hd : DifferentiableAt ℝ (fun z => F (z,s)) y :=
      ((h (y,s) ⟨hKU hy,hs⟩).differentiableAt (by simp)).comp y
        (differentiableAt_id.prodMk (differentiableAt_const s))
    exact hd.hasFDerivAt

theorem smooth_parameter_integral {F : X × ℝ → V} (ho : IsOpen U)
    (h : ∀ p ∈ U ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F p) :
    ContDiffOn ℝ ∞ (fun y => ∫ s in Icc (0:ℝ) 1, F (y,s)) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (param_deriv ho h x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (param_deriv ho h x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (F := partialX F) (fun p hp => partial_smooth (h p hp))).congr
      fun x hx => (param_deriv ho h x hx).fderiv

end Parameters

variable {M : Manifold} {E : SmoothBundle M ℂ}
  {A : Data E} {r₀ : ℝ} (N : Normal A.g r₀)
open scoped Classical
local notation "J" => Geometry.unitInterval

abbrev Center (E : SmoothBundle M ℂ) := M → ∀ y : M, Module.End ℂ (E.fiber y)

def matrixAt (a b x y : M) (T : E.fiber y →ₗ[ℂ] E.fiber x) : MatrixEnd E.rank :=
  ((E.coord a x).toLinearMap.comp
    (T.comp (E.coord b y).symm.toLinearMap)).toContinuousLinearMap

theorem matrixAt_apply (a b x y : M) (T : E.fiber y →ₗ[ℂ] E.fiber x)
    (w : Fin E.rank → ℂ) :
    matrixAt (E := E) a b x y T w = E.coord a x (T ((E.coord b y).symm w)) := rfl

def centralChart (B : Center E) (d a : M) (p : Flat M) :=
  let y := (chart a).symm p.2
  matrixAt (E := E) a a y y (B ((chart d).symm p.1) y)

def centerDomain (d a : M) : Set (Flat M) :=
  {p | p.1 ∈ (chart d).target ∧ p.2 ∈ domain E a univ ∧
    tube A N ((chart d).symm p.1) ((chart a).symm p.2)}

def CenterSmooth (B : Center E) : Prop :=
  ∀ d a p, p ∈ centerDomain N d a → ContDiffAt ℝ ∞ (centralChart B d a) p

theorem domain_patch (a : M) {v : X M} (hv : v ∈ domain E a univ) :
    (chart a).symm v ∈ patch E a := by
  obtain ⟨x,hx,rfl⟩ := hv
  rw [(chart a).left_inv hx.1.1]
  exact hx.1

theorem target_open_at (cl : Closed M) (a : M) {v : X M} (hv : v ∈ (chart a).target) :
    (chart a).target ∈ 𝓝 v := by
  simpa only [(chart a).right_inv hv] using target_nhds cl a _ ((chart a).map_target hv)

theorem domain_open (cl : Closed M) (a : M) : IsOpen (domain E a univ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have ht := target_domain a hv
  filter_upwards [target_open_at cl a ht, (continuousAt_extChartAt_symm'' ht)
    ((E.opened a).mem_nhds (domain_patch a hv).2)] with u hu he
  exact ⟨_,⟨⟨(chart a).map_target hu,he⟩,trivial⟩,(chart a).right_inv hu⟩

theorem centerOpen (d a : M) : IsOpen (centerDomain N d a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hx := hp.1
  have hy := target_domain a hp.2.1
  obtain ⟨b,hb,ho⟩ := chart_orthonormal_frame A.g a
  have he := (inverse_of_joint N (joint_exp N) a d b hb ho _ _ hp.2.2
    ((chart a).map_target hy) ((chart d).map_target hx)).2
  rw [(chart d).right_inv hx,(chart a).right_inv hy,Prod.mk.eta] at he
  filter_upwards [he,continuousAt_fst (target_open_at A.closed d hx),
    continuousAt_snd ((domain_open A.closed a).mem_nhds hp.2.1)] with q hq h1 h2
  exact ⟨h1,h2,hq⟩

def along (B : Center E) (a x y : M) (t : ℝ) :=
  matrixAt (E := E) a a y y (B (ray N x y t) y)

theorem along_smooth {B : Center E} (hb : CenterSmooth N B) (d a : M)
    {p : Flat M} (hp : p ∈ centerDomain N d a) {t : ℝ} (ht : t ∈ J) :
    ContDiffAt ℝ ∞ (fun q : Flat M × ℝ =>
      along N B a ((chart d).symm q.1.1) ((chart a).symm q.1.2) q.2) (p,t) := by
  let C := Function.uncurry (paths N d a)
  let z := C (p,t)
  have hc : ContMDiffAt 𝓘(ℝ,Flat M × ℝ) M.model ∞ C (p,t) :=
    (paths_regular N d a hp.1 (target_domain a hp.2.1) hp.2.2 t ht).self_of_nhds
  have hz : z ∈ (chart z).source := mem_extChartAt_source _
  have hg := contMDiffAt_extChartAt' (I := M.model) (x := z) (n := ∞)
    (x' := z) (by simpa only [extChartAt_source] using hz)
  have hf : ContDiffAt ℝ ∞ (fun q => chart z (C q)) (p,t) :=
    contMDiffAt_iff_contDiffAt.mp (hg.comp (f := C) (p,t) hc)
  have hm : (chart z z,p.2) ∈ centerDomain N z a := by
    refine ⟨(chart z).map_source hz,hp.2.1,?_⟩
    dsimp only
    rw [(chart z).left_inv hz]
    exact (ray_at N hp.2.2 ht).1
  apply ((hb z a _ hm).comp (p,t) (f := fun q : Flat M × ℝ =>
    (chart z (C q),q.1.2)) (hf.prodMk contDiffAt_fst.snd)).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt ((isOpen_extChartAt_source z).mem_nhds hz)] with q hq
  dsimp only [Function.comp_apply,centralChart]
  rw [(chart z).left_inv hq]
  rfl

theorem along_diff {B : Center E} (hb : CenterSmooth N B) {x y : M}
    (h : tube A N x y) {t : ℝ} (ht : t ∈ J) :
    ContDiffAt ℝ ∞ (along N B y x y) t := by
  have hx : x ∈ (chart x).source := mem_extChartAt_source _
  have hy : y ∈ (chart y).source := mem_extChartAt_source _
  let p := (chart x x,chart y y)
  have hp : p ∈ centerDomain N x y := by
    refine ⟨(chart x).map_source hx,⟨y,⟨⟨hy,E.covers y⟩,trivial⟩,rfl⟩,?_⟩
    simpa only [p,(chart x).left_inv hx,(chart y).left_inv hy]
  have H := (along_smooth N hb x y hp ht).comp
    (f := fun s => (p,s)) t (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [Function.comp_def,p,(chart x).left_inv hx,(chart y).left_inv hy] using H

def avg (j : ℕ) (B : Center E) : Center E := fun x y =>
  let T := ∫ s in (0:ℝ)..1, s^j • along N B y x y s
  (E.coord y y).symm.toLinearMap.comp (T.toLinearMap.comp (E.coord y y).toLinearMap)

theorem avg_matrix (j : ℕ) {B : Center E} (hb : CenterSmooth N B) (a : M)
    {x y : M} (h : tube A N x y) :
    matrixAt (E := E) a a y y (avg N j B x y) =
      ∫ s in (0:ℝ)..1, s^j • along N B a x y s := by
  let P := matrixAt (E := E) a y y y LinearMap.id
  let Q := matrixAt (E := E) y a y y LinearMap.id
  let R : MatrixEnd E.rank →ₗ[ℂ] MatrixEnd E.rank :=
    { toFun := fun T => P.comp (T.comp Q)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let S := R.toContinuousLinearMap
  have hi : IntervalIntegrable (fun s : ℝ => s^j • along N B y x y s) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_id.pow j).smul (fun t ht => (along_diff N hb h ht).continuousAt.continuousWithinAt)
  have e (T : MatrixEnd E.rank) (w : Fin E.rank → ℂ) :
      S T w = P (T (Q w)) := rfl
  have he (s : ℝ) : S (s^j • along N B y x y s) = s^j • along N B a x y s := by
    ext w
    simp [e,P,Q,along,matrixAt_apply]
  rw [← show (∫ s in (0:ℝ)..1, S (s^j • along N B y x y s)) =
      ∫ s in (0:ℝ)..1, s^j • along N B a x y s from by simp_rw [he],
    S.intervalIntegral_comp_comm hi]
  ext w
  simp [e,P,Q,matrixAt_apply,avg]

theorem avg_smooth (j : ℕ) {B : Center E} (hb : CenterSmooth N B) :
    CenterSmooth N (avg N j B) := by
  intro d a p hp
  have H := smooth_parameter_integral (F := fun q : Flat M × ℝ =>
    q.2^j • along N B a ((chart d).symm q.1.1) ((chart a).symm q.1.2) q.2)
    (centerOpen N d a) (fun q hq => (contDiffAt_snd.pow j).smul
      (along_smooth N hb d a hq.1 hq.2))
  apply (H.contDiffAt ((centerOpen N d a).mem_nhds hp)).congr_of_eventuallyEq
  filter_upwards [(centerOpen N d a).mem_nhds hp] with q hq
  unfold centralChart
  rw [avg_matrix N j hb a hq.2.2,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

theorem ray_near_one {x y : M} (h : tube A N x y) :
    ∀ᶠ t in 𝓝 (1:ℝ), tube A N (ray N x y t) y ∧
      ray N (ray N x y t) y = fun s => ray N x y (t*s) := by
  let v := (N.e y).symm x
  have hc : Continuous (fun t : ℝ => radius A.g y (t • v)) := by
    have H (w : Tangent M y) (t : ℝ) :
        Real.sqrt (A.g.g y (t • w) (t • w)) = Real.sqrt (t * (t * A.g.g y w w)) := by
      simp [map_smul]
    have he : (fun t : ℝ => radius A.g y (t • v)) = fun t : ℝ => Real.sqrt (t * (t * A.g.g y v v)) := funext (H v)
    rw [he]
    fun_prop
  have h1 : radius A.g y ((1:ℝ) • v) < r₀ := by rw [one_smul]; exact h.2
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with t ht
  have hv : radius A.g y (t • v) < r₀ := ht
  refine ⟨normal_tube N hv,?_⟩
  funext s
  unfold ray
  rw [(N.e y).left_inv (normal_mem N hv),smul_smul,mul_comm]

theorem avg_transport (j : ℕ) {B : Center E} (hb : CenterSmooth N B)
    {x y : M} (h : tube A N x y) :
    HasDerivAt (along N (avg N j B) y x y)
      (along N B y x y 1 - ((j:ℝ)+1) • along N (avg N j B) y x y 1) 1 := by
  let F := along N B y x y
  let G := along N (avg N j B) y x y
  let f := fun t : ℝ => t^j • F t
  have hf (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ ∞ f t :=
    (contDiffAt_id.pow j).smul (along_diff N hb h ht)
  have hi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have h1 := hf 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp
    ((h1.of_le (by simp : (0:WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  have hu' : ContinuousOn f U := fun t ht =>
    (show ContDiffAt ℝ 0 f t from hU ht).continuousAt.continuousWithinAt
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hu'.stronglyMeasurableAtFilter ho _ hu) h1.continuousAt
  have H : HasDerivAt (fun t : ℝ => t^(j+1) • G t) (f 1) 1 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [ray_near_one N h] with t ht
    rw [← moment_rescale j F t]
    unfold G along
    rw [avg_matrix N j hb y ht.1]
    simp only [along,ht.2,moment,F]
  have ha := (along_diff N (avg_smooth N j hb) h
    (show (1:ℝ) ∈ J from right_mem_Icc.mpr zero_le_one)).differentiableAt (by simp)
  have he := ((hasDerivAt_pow (j+1) (1:ℝ)).smul ha.hasDerivAt).unique H
  simp [f,F] at he
  exact (eq_sub_of_add_eq he) ▸ ha.hasDerivAt

def coeffChart (c : Coeff E) (d a : M) (p : Flat M) :=
  let x := (chart d).symm p.1
  let y := (chart a).symm p.2
  matrixAt (E := E) d a x y (c x y)

def coeffDomain (d a : M) := centerDomain N d a ∩
  {p : Flat M | p.1 ∈ domain E d univ}

theorem coeffOpen (d a : M) : IsOpen (coeffDomain N d a) :=
  (centerOpen N d a).inter ((domain_open (E := E) A.closed d).preimage continuous_fst)

theorem matrix_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {p : P} {F : P → MatrixEnd n}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun q => F q (Pi.single j 1) i) p) :
    ContDiffAt ℝ ∞ F p := by
  let L := fun j : Fin n => (ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) (Fin n → ℂ)
    (ContinuousLinearMap.proj j)).restrictScalars ℝ
  have e : F = fun q => ∑ j, L j (F q (Pi.single j 1)) := by
    funext q
    ext w i
    have hw : ∑ j, w j • (Pi.single j 1 : Fin n → ℂ) = w := by
      ext k
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [← hw]
    simp [L,Finset.sum_apply]
  rw [e]
  exact ContDiffAt.sum fun j _ => (L j).contDiff.contDiffAt.comp p
    (f := fun q => F q (Pi.single j 1)) (contDiffAt_pi.mpr fun i => h i j)

theorem coeff_smooth_iff {c : Coeff E} :
    smoothCoeff A N c ↔ ∀ d a p, p ∈ coeffDomain N d a →
      ContDiffAt ℝ ∞ (coeffChart c d a) p := by
  constructor
  · intro hc d a p hp
    apply matrix_smooth
    intro i j
    apply (hc d a i j).contDiffAt
    exact mem_of_superset ((coeffOpen N d a).mem_nhds hp)
      (fun q hq => ⟨hq.2,hq.1.2⟩)
  intro hc d a i j p hp
  have H := hc d a p ⟨⟨target_domain d hp.1,hp.2⟩,hp.1⟩
  exact (contDiffAt_pi.mp (eval_smooth H (contDiffAt_const (c := Pi.single j 1))) i).contDiffWithinAt

def restore (c : Coeff E) (B : Center E) : Coeff E := fun x y => (c x y).comp (B x y)

theorem restore_smooth {c : Coeff E} {B : Center E} (hc : smoothCoeff A N c)
    (hb : CenterSmooth N B) : smoothCoeff A N (restore c B) := by
  rw [coeff_smooth_iff N]
  intro d a p hp
  have h := (coeff_smooth_iff N).mp hc d a p hp
  have k := hb d a p hp.1
  apply matrix_smooth
  intro i j
  have H := eval_smooth h (eval_smooth k (contDiffAt_const (c := Pi.single j 1)))
  apply (contDiffAt_pi.mp H i).congr_of_eventuallyEq
  filter_upwards with q
  simp [coeffChart,centralChart,restore,matrixAt_apply]

theorem center_of_local {B : Center E}
    (H : ∀ d a p, p ∈ coeffDomain N d a → ContDiffAt ℝ ∞ (centralChart B d a) p) :
    CenterSmooth N B := by
  intro d a p hp
  let x := (chart d).symm p.1
  have hx : x ∈ (chart x).source := mem_extChartAt_source _
  let F := fun q : Flat M => (chart x ((chart d).symm q.1),q.2)
  have hi := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) d).contMDiffAt
    (target_open_at A.closed d hp.1)
  have hg : ContMDiffAt M.model 𝓘(ℝ,X M) ∞ (chart x) x :=
    contMDiffAt_extChartAt (I := M.model) (x := x)
  have hf : ContDiffAt ℝ ∞ F p :=
    ((contMDiffAt_iff_contDiffAt.mp (hg.comp (f := (chart d).symm) p.1 hi)).comp p
      contDiffAt_fst).prodMk contDiffAt_snd
  have hm : F p ∈ coeffDomain N x a := by
    refine ⟨⟨(chart x).map_source hx,hp.2.1,?_⟩,⟨x,⟨⟨hx,E.covers x⟩,trivial⟩,rfl⟩⟩
    change tube A N ((chart x).symm (chart x x)) _
    rw [(chart x).left_inv hx]
    exact hp.2.2
  apply ((H x a _ hm).comp p hf).congr_of_eventuallyEq
  filter_upwards [(hi.continuousAt.comp (f := Prod.fst) (x := p) continuousAt_fst)
    ((isOpen_extChartAt_source x).mem_nhds hx)] with q hq
  dsimp only [Function.comp_apply,centralChart,F]
  change (chart d).symm q.1 ∈ (chart x).source at hq
  rw [(chart x).left_inv hq]

def conjugateForce (c f : Coeff E) : Center E := fun x y =>
  if h : Function.Bijective (c x y) then
    -((LinearEquiv.ofBijective (c x y) h).symm.toLinearMap.comp (f x y))
  else 0

theorem force_eq {c f : Coeff E} {x y : M} (h : Function.Bijective (c x y))
    (w : E.fiber y) : c x y (conjugateForce c f x y w) = -f x y w := by
  rw [conjugateForce,dite_eq_left h,LinearMap.neg_apply,map_neg]
  exact congrArg Neg.neg ((LinearEquiv.ofBijective (c x y) h).apply_symm_apply (f x y w))

theorem coeff_invertible {c : Coeff E} (hc : ∀ x y, tube A N x y →
    Function.Bijective (c x y)) (d a : M) {p : Flat M} (hp : p ∈ coeffDomain N d a) :
    (coeffChart c d a p).IsInvertible := by
  let x := (chart d).symm p.1
  let y := (chart a).symm p.2
  let e := LinearEquiv.ofBijective (c x y) (hc x y hp.1.2.2)
  exact ⟨((E.coord a y).symm.trans (e.trans (E.coord d x))).toContinuousLinearEquiv,rfl⟩

theorem force_smooth {c f : Coeff E} (hc : smoothCoeff A N c)
    (hi : ∀ x y, tube A N x y → Function.Bijective (c x y)) (hf : smoothCoeff A N f) :
    CenterSmooth N (conjugateForce c f) := by
  apply center_of_local
  intro d a p hp
  have hinv : ContDiffAt ℂ ∞ ContinuousLinearMap.inverse (coeffChart c d a p) :=
    (coeff_invertible N hi d a hp).contDiffAt_map_inverse
  have H := (hinv.restrict_scalars ℝ).comp p ((coeff_smooth_iff N).mp hc d a p hp)
  apply matrix_smooth
  intro i j
  have K := eval_smooth H (eval_smooth ((coeff_smooth_iff N).mp hf d a p hp)
    (contDiffAt_const (c := Pi.single j 1)))
  apply (contDiffAt_pi.mp K i).neg.congr_of_eventuallyEq
  filter_upwards [(coeffOpen N d a).mem_nhds hp] with q hq
  let y := (chart a).symm q.2
  let w : Fin E.rank → ℂ := Pi.single j 1
  have e : coeffChart c d a q (centralChart (conjugateForce c f) d a q w) =
      -(coeffChart f d a q w) := by
    simp only [coeffChart,centralChart,matrixAt_apply,LinearEquiv.symm_apply_apply,
      force_eq (hi _ _ hq.1.2.2),map_neg]
  have k := (coeff_invertible N hi d a hq).inverse_apply_self
    (centralChart (conjugateForce c f) d a q w)
  rw [e,map_neg] at k
  exact congrFun k.symm i

def component (B : Center E) (y : M) (w : E.fiber y) (i : Fin E.rank) (x : M) :=
  E.coord y y (B x y w) i

theorem component_smooth {B : Center E} (hb : CenterSmooth N B)
    (y : M) (w : E.fiber y) (i : Fin E.rank) :
    ScalarOn M {z | tube A N z y} (component B y w i) := by
  intro x h
  have hx : x ∈ (chart x).source := mem_extChartAt_source _
  have hy : y ∈ (chart y).source := mem_extChartAt_source _
  have hp : (chart x x,chart y y) ∈ centerDomain N x y := by
    refine ⟨(chart x).map_source hx,⟨y,⟨⟨hy,E.covers y⟩,trivial⟩,rfl⟩,?_⟩
    simpa only [Set.mem_ofPred_eq,(chart x).left_inv hx,(chart y).left_inv hy] using h
  have hc : ContMDiffAt M.model 𝓘(ℝ,Flat M) ∞ (fun z => (chart x z,chart y y)) x :=
    (contMDiffAt_extChartAt (I := M.model) (x := x)).prodMk_space contMDiffAt_const
  have H := contDiffAt_pi.mp (eval_smooth (hb x y _ hp)
    (contDiffAt_const (c := E.coord y y w))) i
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_iff_contDiffAt.mpr H).comp x hc).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds hx] with z hz
  dsimp only [Function.comp_apply,centralChart]
  rw [(chart x).left_inv hz,(chart y).left_inv hy,matrixAt_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem component_deriv (j : ℕ) {B : Center E} (hb : CenterSmooth N B)
    {x y : M} (h : tube A N x y) (w : E.fiber y) (i : Fin E.rank) :
    HasDerivAt (fun t => component (avg N j B) y w i (ray N x y t))
      (component B y w i x - ((j+1 : ℕ) : ℂ) * component (avg N j B) y w i x) 1 := by
  let ev := (ContinuousLinearMap.apply ℂ (Fin E.rank → ℂ) (E.coord y y w)).restrictScalars ℝ
  let pr := (ContinuousLinearMap.proj i : (Fin E.rank → ℂ) →L[ℂ] ℂ).restrictScalars ℝ
  have he := (pr.comp ev).hasFDerivAt.comp_hasDerivAt 1 (avg_transport N j hb h)
  simpa [Function.comp_def,pr,ev,along,matrixAt_apply,ray_one N h,component,
    Complex.real_smul] using he

theorem ray_deriv {x y : M} (h : tube A N x y) {f : M → ℂ}
    (hf : MDifferentiableAt M.model 𝓘(ℝ,ℂ) f x) :
    HasDerivAt (fun t => f (ray N x y t))
      (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x (radialVector A N h))) 1 := by
  have aux (v : X M) (hv : radius A.g y v < r₀)
      (hd : MDifferentiableAt M.model 𝓘(ℝ,ℂ) f (N.e y v)) :
      ∀ k : tube A N (N.e y v) y, HasDerivAt (fun t => f (ray N (N.e y v) y t))
        (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f (N.e y v) (radialVector A N k))) 1 := by
    intro k
    simp only [ray,(N.e y).left_inv (normal_mem N hv),radialVector_exp N hv]
    exact radial_derivative N (normal_mem N hv) hd
  have he := (N.e y).right_inv h.1
  have H := aux _ h.2 (by rwa [he])
  rw [he] at H
  exact H h

theorem restore_transport (μ : Volume A.g) (j : ℕ) {B : Center E} (hb : CenterSmooth N B)
    {c : Coeff E} (hc : smoothCoeff A N c)
    (ht : ∀ x y, tube A N x y → ∀ w : E.fiber y,
      radialOp A N y (fun z => c z y w) x = 0)
    {x y : M} (h : tube A N x y) (w : E.fiber y) :
    radialOp A N y (fun z => restore c (avg N j B) z y w) x +
      ((j+1 : ℕ) : ℂ) • restore c (avg N j B) x y w = c x y (B x y w) := by
  let U := {z | tube A N z y}
  let s := fun i z => c z y (frameVec E y i y)
  let f := fun i => component (avg N j B) y w i
  let g := fun i => component B y w i
  let u := fun i z => f i z • s i z
  let k : ℂ := ((j+1 : ℕ) : ℂ)
  let v := radialVector A N h
  have ho := tubeOpen N μ y
  have hs (i) : E.SectionOn U (s i) := coeff_section A N μ hc y _
  have hf (i) : ScalarOn M U (f i) := component_smooth N (avg_smooth N j hb) y w i
  have hu (i) : E.SectionOn U (u i) := section_scale (hf i) (hs i)
  have expn (C : Center E) (z : M) :
      ∑ i, component C y w i z • s i z = c z y (C z y w) := by
    simp only [component,s,← map_smul,← map_sum,frame_sum]
  have he : (fun z => restore c (avg N j B) z y w) = fun z => ∑ i, u i z :=
    funext fun z => (expn (avg N j B) z).symm
  have hd (i) : covD A.D (u i) x v =
      (g i x - k * f i x) • s i x + f i x • covD A.D (s i) x v := by
    have H := (ray_deriv N h (((hf i).contMDiffAt (ho.mem_nhds h)).mdifferentiableAt
      (by simp))).unique (component_deriv N j hb h w i)
    unfold u covD
    rw [A.D.leibniz U ho _ _ (hf i) (hs i) x h]
    exact congrArg (fun r : ℂ => r • s i x + f i x • covD A.D (s i) x v) H
  let b := (frame_exists A.g y).choose
  let δ : ℂ := ((deriv (fun t : ℝ => Real.log (jac A N y (t • (N.e y).symm x) b)) 1 / 2 : ℝ) : ℂ)
  have hz (i) : covD A.D (s i) x v + δ • s i x = 0 := by
    have H := ht x y h (frameVec E y i y)
    rw [radialOp,dite_eq_left h] at H
    exact H
  rw [← expn B x]
  change radialOp A N y (fun z => restore c (avg N j B) z y w) x +
    k • (fun z => restore c (avg N j B) z y w) x = _
  rw [he,radialOp,dite_eq_left h]
  change covD A.D (fun z => ∑ i, u i z) x v + δ • (∑ i, u i x) + k • (∑ i, u i x) = _
  rw [covD_finite A.D ho h v u hu,Finset.smul_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd,eq_neg_of_add_eq_zero_left (hz i)]
  change _ + δ • (f i x • s i x) + k • (f i x • s i x) = g i x • s i x
  rw [sub_smul,smul_neg,smul_comm δ,← smul_smul]
  abel

section Spatial
open Transport.Native TensorCalculus
variable {U : Set M} {x : M} {s u v : Field E} {r : ℂ}

theorem restrict_section (hs : E.SectionOn U s) {W : Set M} (hw : W ⊆ U) :
    E.SectionOn W s := fun a i => (hs a i).mono (inter_subset_inter_left_or_right hw)
  where
    inter_subset_inter_left_or_right {W U : Set M} (h : W ⊆ U) {V : Set M} :
        W ∩ V ⊆ U ∩ V := fun _ hz => ⟨h hz.1,hz.2⟩

theorem cov_combine (D : E.Connection) (ho : IsOpen U) (hx : x ∈ U)
    (hs : E.SectionOn U s) (hu : E.SectionOn U u) (hv : E.SectionOn U v)
    (he : ∀ z ∈ U, s z = r • u z + v z) (p : Tangent M x) :
    covD D s x p = r • covD D u x p + covD D v x p := by
  have hr : ScalarOn M U (fun _ => r) := contMDiffOn_const
  have ht := section_scale hr hu
  unfold covD
  rw [D.locality _ ho _ _ hs (section_sum ht hv) he x hx,
    D.add _ ho _ _ ht hv x hx,LinearMap.add_apply,D.leibniz _ ho _ _ hr hu x hx]
  simp only [mfderiv_const]
  change (0 : ℂ) • u x + r • covD D u x p + covD D v x p = _
  simp
  rfl

theorem L_combine (A : Data E) (ho : IsOpen U) (hx : x ∈ U)
    (hs : E.SectionOn U s) (hu : E.SectionOn U u) (hv : E.SectionOn U v)
    (he : ∀ z ∈ U, s z = r • u z + v z) :
    L A s x = r • L A u x + L A v x := by
  let W := U ∩ (chart x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source x)
  have hx' : x ∈ W := ⟨hx,mem_extChartAt_source _⟩
  have hd (j) {t : Field E} (ht : E.SectionOn U t) :
      E.SectionOn W (bundleNabla A.D (coordField x j) t) :=
    A.D.smooth W hw _ _ (restrict_section ht inter_subset_left)
      ((extend_smooth x (basis x j)).mono inter_subset_right)
  have h2 (i j) := cov_combine A.D hw hx' (hd j hs) (hd j hu) (hd j hv)
    (r := r) (fun z hz => cov_combine A.D ho hz.1 hs hu hv he _) (basis x i)
  have h1 := cov_combine A.D ho hx hs hu hv he
  unfold L roughLaplacian
  simp only [h2,h1,he x hx,map_add,map_smul,smul_add,smul_neg,Finset.smul_sum]
  simp only [add_sub_add_comm,← smul_sub,smul_add,Finset.sum_add_distrib,neg_add_rev]
  simp_rw [smul_comm _ r]
  abel

def spatial (μ : Volume A.g) (c : Coeff E) (hc : smoothCoeff A N c) : Coeff E :=
  fun x y => if h : tube A N x y then
    let F := fun w : E.fiber y => L A (fun z => c z y w) x
    have he (r : ℂ) (w v : E.fiber y) : F (r • w + v) = r • F w + F v :=
      L_combine A (tubeOpen N μ y) h (coeff_section A N μ hc y _)
        (coeff_section A N μ hc y w) (coeff_section A N μ hc y v)
        (fun z _ => by simp)
    have ha (w v) : F (w+v) = F w + F v := by simpa using he 1 w v
    have hz : F 0 = 0 := by simpa using (ha 0 0).symm
    { toFun := F
      map_add' := ha
      map_smul' := fun r w => by simpa [hz] using he r w 0 }
  else 0

theorem spatial_apply (μ : Volume A.g) {c : Coeff E} (hc : smoothCoeff A N c)
    {y : M} (h : tube A N x y) (w : E.fiber y) :
    spatial N μ c hc x y w = L A (fun z => c z y w) x := by
  rw [spatial,dite_eq_left h]
  rfl

def JointSection (d a : M) (S : X M → Field E) : Prop :=
  (∀ p ∈ coeffDomain N d a, ∀ i, ContDiffAt ℝ ∞ (fun q : Flat M =>
    E.coord d ((chart d).symm q.1) (S q.2 ((chart d).symm q.1)) i) p) ∧
  ∀ t ∈ domain E a univ, E.SectionOn
    (patch E d ∩ {z | tube A N z ((chart a).symm t)}) (S t)

theorem chart_scalar {K : Type} [RCLike K] (cl : Closed M) (d : M) {f : M → K}
    (hf : ScalarOn M (patch E d) f) {p : Flat M} (hp : p.1 ∈ domain E d univ) :
    ContDiffAt ℝ ∞ (fun q : Flat M => f ((chart d).symm q.1)) p := by
  have hi := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) d).contMDiffAt
    (target_open_at cl d (target_domain d hp))
  have ho : IsOpen (patch E d) := (isOpen_extChartAt_source d).inter (E.opened d)
  exact (contMDiffAt_iff_contDiffAt.mp
    ((hf.contMDiffAt (ho.mem_nhds (domain_patch d hp))).comp p.1 hi)).comp p contDiffAt_fst

theorem directional_formula (d : M) {t : X M} (ht : t ∈ (chart d).target)
    (f : M → ℂ) (hf : DifferentiableAt ℝ (f ∘ (chart d).symm) t)
    (v : Tangent M ((chart d).symm t)) :
    @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f ((chart d).symm t) v) =
    fderiv ℝ (f ∘ (chart d).symm) t (components d _ v) := by
  let x := (chart d).symm t
  have hx := (chart d).map_target ht
  have he : f =ᶠ[𝓝 x] (f ∘ (chart d).symm) ∘ (chart d) := by
    filter_upwards [(isOpen_extChartAt_source d).mem_nhds hx] with z hz
    simp only [Function.comp_apply,(chart d).left_inv hz]
  have hd : ContMDiffAt M.model 𝓘(ℝ,X M) ∞ (chart d) x :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
  have H := mfderiv_comp_apply_of_eq x
    (mdifferentiableAt_iff_differentiableAt.mpr hf) (hd.mdifferentiableAt (by simp))
    ((chart d).right_inv ht) v
  rw [he.mfderiv_eq]
  change @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) ((f ∘ (chart d).symm) ∘ (chart d)) x v) = _
  rw [H,mfderiv_eq_fderiv]
  rfl

theorem patch_open (E : SmoothBundle M ℂ) (d : M) : IsOpen (patch E d) :=
  (isOpen_extChartAt_source d).inter (E.opened d)

theorem field_operation {d a : M} {S T : X M → Field E} (hs : JointSection N d a S)
    (B : ∀ z, E.fiber z →ₗ[ℂ] E.fiber z)
    (hb : ∀ s, E.SectionOn (patch E d) s → E.SectionOn (patch E d) (fun z => B z (s z)))
    (he : ∀ t z, T t z = B z (S t z)) (p : Flat M) (hp : p ∈ coeffDomain N d a)
    (i : Fin E.rank) :
    ContDiffAt ℝ ∞ (fun q : Flat M =>
      E.coord d ((chart d).symm q.1) (T q.2 ((chart d).symm q.1)) i) p := by
  have H (k : Fin E.rank) := hb (frameVec E d k)
    (restrict_section (frameVec_smooth d k) inter_subset_right)
  have h (k : Fin E.rank) : ScalarOn M (patch E d)
      (fun z => E.coord d z (B z (frameVec E d k z)) i) :=
    (H k d i).mono (fun z hz => ⟨hz,hz.2⟩)
  apply (ContDiffAt.sum (s := Finset.univ) fun k _ =>
    (hs.1 p hp k).mul (chart_scalar A.closed d (h k) hp.2)).congr_of_eventuallyEq
  filter_upwards with q
  rw [he]
  let z := (chart d).symm q.1
  have e := congrArg (fun w => E.coord d z (B z w) i) (frame_sum d z (S q.2 z))
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
  exact e.symm

theorem joint_nabla (μ : Volume A.g) {d a : M} {S : X M → Field E}
    (hs : JointSection N d a S) {Y : TangentField M} (hy : VectorFieldOn M (patch E d) Y) :
    JointSection N d a (fun t => bundleNabla A.D Y (S t)) := by
  have ho := patch_open E d
  let W := fun t => patch E d ∩ {z | tube A N z ((chart a).symm t)}
  have hw (t) : IsOpen (W t) := ho.inter (tubeOpen N μ _)
  refine ⟨?_,fun t ht => A.D.smooth _ (hw t) _ _ (hs.2 t ht) (hy.mono inter_subset_left)⟩
  intro p hp i
  let Z := fun q : Flat M => (chart d).symm q.1
  let F := fun q : Flat M => E.coord d (Z q) (S q.2 (Z q)) i
  have hF : ContDiffAt ℝ ∞ F p := hs.1 p hp i
  have hD : ContDiffAt ℝ ∞ (fun q : Flat M => fderiv ℝ (fun z => F (z,q.2)) q.1) p := by
    apply ContDiffAt.fderiv (n := ∞) (f := fun q : Flat M => fun z => F (z,q.2))
      (g := Prod.fst) _ contDiffAt_fst (by simp)
    exact hF.comp (p,p.1) (f := fun q : Flat M × X M => (q.2,q.1.2)) (by fun_prop)
  have hY : ContDiffAt ℝ ∞ (fun q => components d (Z q) (Y (Z q))) p :=
    contDiffAt_pi.mpr fun k => chart_scalar A.closed d
      (coframe_smooth k _ ho inter_subset_left Y hy) hp.2
  have hB (k : Fin E.rank) := A.D.smooth _ ho (frameVec E d k) Y
    (restrict_section (frameVec_smooth d k) inter_subset_right) hy
  have hC (k : Fin E.rank) : ScalarOn M (patch E d)
      (fun z => E.coord d z (covD A.D (frameVec E d k) z (Y z)) i) :=
    (hB k d i).mono (fun z hz => ⟨hz,hz.2⟩)
  apply ((hD.clm_apply hY).add (ContDiffAt.sum (s := Finset.univ) fun k _ =>
    (hs.1 p hp k).mul (chart_scalar A.closed d (hC k) hp.2))).congr_of_eventuallyEq
  filter_upwards [(coeffOpen N d a).mem_nhds hp] with q hq
  have hq' := domain_patch d hq.2
  have H : DifferentiableAt ℝ (fun z => F (z,q.2)) q.1 :=
    ((hs.1 q hq i).differentiableAt (by simp)).comp q.1
      (f := fun z => (z,q.2)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hz : Z q ∈ W q.2 := ⟨hq',hq.1.2.2⟩
  unfold bundleNabla
  rw [coord_covD A.D (hw q.2) hz (hs.2 q.2 hq.1.2.1) d hq'.2,connMatrix_apply]
  unfold Z
  rw [directional_formula d hq.1.1 (fun z => E.coord d z (S q.2 z) i) H]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem div_smooth (g : RiemannianMetric M) {Y : TangentField M}
    (ho : IsOpen U) (hy : VectorFieldOn M U Y) : ScalarOn M U (divergence g Y) := by
  intro a ha
  let W := U ∩ (chart a).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source a)
  have hm : a ∈ W := ⟨ha,mem_extChartAt_source _⟩
  have hs (i) : ScalarOn M W (fun z => coframe a i z (nabla g (coordField a i) Y z)) :=
    coframe_smooth i W hw inter_subset_right _
      (nabla_smooth g hw ((extend_smooth a (basis a i)).mono inter_subset_right)
        (hy.mono inter_subset_left))
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    (hs i).contMDiffAt (hw.mem_nhds hm)).congr_of_eventuallyEq
  filter_upwards [hw.mem_nhds hm] with z hz
  have hd := diff_of_smooth ho hz.1 hy
  let T : Tangent M z →ₗ[ℝ] Tangent M z :=
    { toFun := leviCivita g Y z
      map_add' := by
        intro u v
        have e := nabla_add_left g (diff_extend (x := z) u) (diff_extend v) hd
        simpa only [nabla,Pi.add_apply,extend_self] using e
      map_smul' := by
        intro c u
        have e := nabla_smul_left g (f := fun _ => c) mdifferentiableAt_const
          (diff_extend (x := z) u) hd
        change leviCivita g Y z (c • Geometry.extend z u z) = c • leviCivita g Y z (Geometry.extend z u z) at e
        rw [extend_self] at e
        exact e }
  exact trace_chart g hz.2 T

theorem cast_direction {f : M → ℝ} (hf : ScalarOn M U f) (ho : IsOpen U)
    (hx : x ∈ U) (p : Tangent M x) :
    @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun z => (f z : ℂ)) x p) = (Geometry.d f x p : ℂ) := by
  have h := (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have H := mfderiv_comp_apply x
    (mdifferentiableAt_iff_differentiableAt.mpr Complex.ofRealCLM.differentiableAt) h p
  rw [mfderiv_eq_fderiv,Complex.ofRealCLM.fderiv] at H
  exact H

theorem cov_expand (D : E.Connection) (d : M) (hx : x ∈ (chart d).source)
    (s : Field E) (v : Tangent M x) :
    covD D s x v = ∑ i, (coframe d i x v : ℂ) • covD D s x (coordField d i x) := by
  have h := congrArg (D.D s x) (coframe_span hx v)
  simp only [map_sum,map_smul] at h
  exact h.symm

theorem hess_chart (A : Data E) (d : M) (ho : IsOpen U) (hx : x ∈ U)
    (hu : U ⊆ (chart d).source) (hs : E.SectionOn U s) (p : Tangent M x) (j : Fin M.dim) :
    covD A.D (bundleNabla A.D (coordField x j) s) x p -
      covD A.D s x (leviCivita A.g (coordField x j) x p) =
    ∑ i, ((A.g.g x (leviCivita A.g (raised A.g (coframe d i)) x p) (basis x j) : ℂ) •
      bundleNabla A.D (coordField d i) s x +
      (coframe d i x (basis x j) : ℂ) • covD A.D (bundleNabla A.D (coordField d i) s) x p) := by
  let W := U ∩ (chart x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ W := ⟨hx,mem_extChartAt_source _⟩
  have hd : W ⊆ (chart d).source := inter_subset_left.trans hu
  let Y := coordField x j
  let f := fun i z => coframe d i z (Y z)
  let S := fun i => bundleNabla A.D (coordField d i) s
  let T := fun i z => (f i z : ℂ) • S i z
  have hy : VectorFieldOn M W Y := (extend_smooth x (basis x j)).mono inter_subset_right
  have hc (i) : CovectorFieldOn M W (coframe d i) :=
    fun V hv hvw => coframe_smooth i V hv (hvw.trans hd)
  have hf (i) : ScalarOn M W (f i) := hc i W hw Subset.rfl Y hy
  have hfc (i) : ScalarOn M W (fun z => (f i z : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (hf i)
  have hS (i) : E.SectionOn W (S i) :=
    A.D.smooth W hw _ _ (restrict_section hs inter_subset_left)
      ((extend_smooth d (basis d i)).mono hd)
  have hT (i) : E.SectionOn W (T i) := section_scale (hfc i) (hS i)
  have h0 : E.SectionOn W (bundleNabla A.D Y s) :=
    A.D.smooth W hw _ _ (restrict_section hs inter_subset_left) hy
  have e : covD A.D (bundleNabla A.D Y s) x p = ∑ i, covD A.D (T i) x p := by
    rw [← covD_finite A.D hw hm p T hT]
    unfold covD
    rw [A.D.locality W hw _ _ h0 (section_finite T hT Finset.univ)
      (fun z hz => cov_expand A.D d (hd hz) s (Y z)) x hm]
  rw [e,cov_expand A.D d (hu hx) s (leviCivita A.g (coordField x j) x p),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := covectorD_eval A.g hw hm (hc i) ((extend_smooth x p).mono inter_subset_right) hy
  have he : A.g.g x (leviCivita A.g (raised A.g (coframe d i)) x p) (basis x j) =
      Geometry.d (f i) x p - coframe d i x (leviCivita A.g Y x p) := by
    simpa only [dualD,covectorD,nabla,Y,coordField,extend_self,f] using h
  have hk : covD A.D (T i) x p = (Geometry.d (f i) x p : ℂ) • S i x +
      (f i x : ℂ) • covD A.D (S i) x p := by
    unfold T covD
    rw [A.D.leibniz W hw _ _ (hfc i) (hS i) x hm,cast_direction (hf i) hw hm]
    rfl
  rw [hk,he,Complex.ofReal_sub,sub_smul,add_sub_right_comm]
  have hfx : f i x = coframe d i x (basis x j) := by simp only [f,Y,coordField,extend_self]
  rw [hfx]
  rfl

theorem cov_raised (g : RiemannianMetric M) (D : E.Connection) (α : OneForm M)
    (x : M) (s : Field E) :
    covD D s x (raised g α x) =
      ∑ i, ∑ j, (((gram g x (basis x))⁻¹ i j * α x (basis x j) : ℝ) : ℂ) •
        covD D s x (basis x i) := by
  unfold covD raised sharp
  simp only [map_sum,map_smul]
  rfl

theorem rough_chart (A : Data E) (d : M) (ho : IsOpen U) (hx : x ∈ U)
    (hu : U ⊆ (chart d).source) (hs : E.SectionOn U s) :
    roughLaplacian A.g A.D s x =
      -∑ k, ((divergence A.g (raised A.g (coframe d k)) x : ℂ) •
        bundleNabla A.D (coordField d k) s x +
        covD A.D (bundleNabla A.D (coordField d k) s) x (raised A.g (coframe d k) x)) := by
  unfold roughLaplacian
  simp_rw [hess_chart A d ho hx hu hs,Finset.smul_sum]
  congr 1
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cov_raised]
  simp only [divergence,traceMetric,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_smul,smul_add,smul_smul,Finset.sum_add_distrib]
  rfl

theorem spatial_smooth (μ : Volume A.g) {c : Coeff E} (hc : smoothCoeff A N c) :
    smoothCoeff A N (spatial N μ c hc) := by
  intro d a i j p hp
  have h : p ∈ coeffDomain N d a := ⟨⟨target_domain d hp.1,hp.2⟩,hp.1⟩
  let S := fun (t : X M) (z : M) => c z ((chart a).symm t) (frameVec E a j ((chart a).symm t))
  have hs : JointSection N d a S := by
    refine ⟨fun q hq k => ?_,fun t ht =>
      restrict_section (coeff_section A N μ hc _ _) inter_subset_right⟩
    exact (hc d a k j).contDiffAt (mem_of_superset ((coeffOpen N d a).mem_nhds hq)
      (fun r hr => ⟨hr.2,hr.1.2⟩))
  have ho := patch_open E d
  have hy (k) : VectorFieldOn M (patch E d) (raised A.g (coframe d k)) :=
    (raised_smooth A.g (isOpen_extChartAt_source d) (coframe_smooth k)).mono inter_subset_left
  have ht (k) := joint_nabla N μ hs
    (Y := coordField d k) ((extend_smooth d (basis d k)).mono inter_subset_left)
  have hv := field_operation N hs (T := fun t z => A.V z (S t z)) A.V
    (A.smooth _ ho) (fun t z => rfl) p h i
  have H := ContDiffAt.sum (s := Finset.univ) fun k _ =>
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (chart_scalar A.closed d (div_smooth A.g ho (hy k)) h.2)).mul
      ((ht k).1 p h i)).add ((joint_nabla N μ (ht k) (hy k)).1 p h i)
  apply ContDiffAt.contDiffWithinAt
  apply (H.neg.add hv).congr_of_eventuallyEq
  filter_upwards [(coeffOpen N d a).mem_nhds h] with q hq
  let z := (chart d).symm q.1
  let y := (chart a).symm q.2
  have hw := ho.inter (tubeOpen N μ y)
  have hz : z ∈ patch E d ∩ {z | tube A N z y} := ⟨domain_patch d hq.2,hq.1.2.2⟩
  dsimp only [entry]
  rw [spatial_apply N μ hc hq.1.2.2]
  change E.coord d z (L A (S q.2) z) i = _
  rw [L,rough_chart A d hw hz (fun _ hx => hx.1.1) (hs.2 q.2 hq.1.2.1)]
  simp only [map_add,map_neg,map_sum,map_smul,Pi.add_apply,Pi.neg_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  rfl

end Spatial

/-- Conjugate by the zeroth coefficient, integrate in the fixed center
fiber and return to the fiber at the endpoint. -/
theorem transport_step (μ : Volume A.g) {c : Coeff E} (hc : smoothCoeff A N c)
    (hi : ∀ x y, tube A N x y → Function.Bijective (c x y))
    (ht : ∀ x y, tube A N x y → ∀ w : E.fiber y,
      radialOp A N y (fun z => c z y w) x = 0)
    (j : ℕ) (u : {u : Coeff E // smoothCoeff A N u}) :
    ∃ v : {v : Coeff E // smoothCoeff A N v}, ∀ x y, tube A N x y → ∀ w : E.fiber y,
      radialOp A N y (fun z => v.val z y w) x +
        ((j+1 : ℕ) : ℂ) • v.val x y w = -L A (fun z => u.val z y w) x := by
  let B := conjugateForce c (spatial N μ u.val u.property)
  have hb : CenterSmooth N B := force_smooth N hc hi (spatial_smooth N μ u.property)
  refine ⟨⟨restore c (avg N j B),restore_smooth N hc (avg_smooth N j hb)⟩,?_⟩
  intro x y h w
  exact (restore_transport N μ j hb hc ht h w).trans
    ((force_eq (hi x y h) w).trans (congrArg Neg.neg (spatial_apply N μ u.property h w)))

theorem coefficientsExist : coefficientsExistType := by
  intro M E A μ r₀ N m
  obtain ⟨c,hl,hc,h⟩ := leadingExists A μ N
  have hi := fun x y hxy => (h x y hxy).1
  have ht := fun x y hxy => (h x y hxy).2
  choose step hstep using transport_step N μ hc hi ht
  let u : ℕ → {v : Coeff E // smoothCoeff A N v} :=
    Nat.rec ⟨c,hc⟩ step
  refine ⟨fun j => (u j).val,fun j _ => (u j).property,hl,?_⟩
  intro x y hxy w
  exact ⟨ht x y hxy w,fun j _ => hstep j (u j) x y hxy w⟩

end IndexGeometry.GEO12.Heat.Radial.C0303
