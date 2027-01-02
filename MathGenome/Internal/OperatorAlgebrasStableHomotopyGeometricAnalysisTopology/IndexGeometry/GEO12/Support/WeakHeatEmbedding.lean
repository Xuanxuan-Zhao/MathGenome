import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakHeatEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatEmbedding
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology ENNReal Convolution
namespace IndexGeometry.GEO12.Support.WeakHeat
open Specs.IndexGeometry.GEO12.WeakHeat
variable {n : ℕ} {Q : Cylinder n} {u v : Scalar n} {K : Set (Point n)}
/-- The weak identity transfers a derivative to the causal convolution wherever its translated
kernel is an interior test. -/
theorem HasPartial.sm_direction {a z : Point n} {ε : ℝ} (h : HasPartial K a u v)
    (hk : IsCompact K) (hs : tsupport (fun y => kernel n ε (z-y)) ⊆ interior K) :
    directional a (sm K u ε) z = sm K v ε z := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  let φ := fun y => kernel n ε (z-y)
  have hc : HasCompactSupport (kernel n ε) := (bump n ε).hasCompactSupport_normed
  have hd : ContDiff ℝ ∞ (kernel n ε) := (bump n ε).contDiff_normed
  have hw := h.weak φ (hd.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft z)) hs
  have ht := (test_mollify hk (h.val.integrable (by simp)) hc hd
    (hs.trans interior_subset) a).2
  have he : (∫ y in K, directional a φ y * u y) = -directional a (sm K u ε) z := by
    refine Eq.trans ?_ ht
    rw [← integral_indicator hk.measurableSet]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ K
    · simp [hy,directional,φ,mul_comm]
    · have hz : fderiv ℝ φ y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h' => hy (interior_subset (hs (tsupport_fderiv_subset ℝ h'))))
      change _ = u y * fderiv ℝ φ y a
      simp [hy,hz]
  rw [he,neg_neg] at hw
  rw [← hw,← integral_indicator hk.measurableSet,sm,mollify,convolution_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    by_cases hy : y ∈ K <;> simp [hy,φ,mul_comm])

namespace Embedding
variable {r : ℝ} {z : Point n}
def cube (m : ℕ) (r : ℝ) := Set.univ.pi (fun _ : Fin m => Icc (-r) 0)
lemma cube_compact (m : ℕ) (r : ℝ) : IsCompact (cube m r) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma one_dim (hr : 0 < r) {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) :
    ‖f 0‖ ≤ r⁻¹ * (∫ t in Icc (-r) 0, ‖f t‖) + ∫ t in Icc (-r) 0, ‖g t‖ := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let B := ∫ t in Icc (-r) 0, ‖g t‖
  have h : (∫ _t in Icc (-r) 0, (‖f 0‖ - B)) ≤ ∫ t in Icc (-r) 0, ‖f t‖ := by
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (hf.norm.integrableOn_Icc) measurableSet_Icc
    intro t ht
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hg.intervalIntegrable t 0)
    rw [intervalIntegral.integral_of_le ht.2] at e
    have hsub : ‖f 0 - f t‖ ≤ B := by
      rw [← e]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
        hg.norm.integrableOn_Icc (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ h' => ⟨ht.1.trans h'.1.le,h'.2⟩))
    linarith [norm_sub_norm_le (f 0) (f t)]
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,
    sub_neg_eq_add,zero_add] at h
  rw [← sub_le_iff_le_add,le_inv_mul_iff₀ hr]
  exact h

def shift {m : ℕ} (z : Point n) (a : Fin m → Point n) (t : Fin m → ℝ) :=
  z + ∑ i, t i • a i

lemma cube_split {m : ℕ} (r : ℝ) (z : Point n) (a : Fin (m+1) → Point n)
    {F : Scalar n} (hF : Continuous F) :
    (∫ t in cube (m+1) r, F (shift z a t)) =
      ∫ s in Icc (-r) 0, ∫ t in cube m r, F (shift (z + s • a 0) (fun i => a i.succ) t) := by
  let G := fun p : ℝ × (Fin m → ℝ) => F (shift (z + p.1 • a 0) (fun i => a i.succ) p.2)
  have hG : Continuous G := by exact hF.comp (show Continuous ( fun p : ℝ × (Fin m → ℝ) => shift (z + p.1 • a 0) (fun i => a i.succ) p.2) by clear hF; unfold shift; fun_prop)
  rw [← setIntegral_prod G (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod (cube_compact m r))),
    ← Measure.prod_restrict]
  unfold cube
  rw [volume_pi,volume_pi,Measure.restrict_pi_pi,Measure.restrict_pi_pi,
    ← (measurePreserving_piFinSuccAbove (α := fun _ : Fin (m+1) => ℝ)
      (fun _ => volume.restrict (Icc (-r) 0)) 0).integral_comp' G]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp [G,shift,Fin.sum_univ_succ,add_assoc]
  rfl


/-- A single pointwise majorant for a smooth function and its coordinate derivatives through a
given order. The derivative identities are needed only on K. -/
def Major (K : Set (Point n)) (F : Scalar n) : ℕ → Scalar n → Prop
  | 0, f => ∀ x ∈ K, ‖f x‖ ≤ F x
  | m+1, f => Major K F m f ∧ ∀ i, ∃ g, ContDiff ℝ ∞ g ∧
      EqOn (directional (fullAxes i) f) g K ∧ Major K F m g

/-- Iterate the one-dimensional estimate in the listed directions. Negative increments keep the
time coordinate below the later face. -/
lemma rectangular {F : Scalar n} (hF : Continuous F) (hr : 0 < r)
    {m : ℕ} (a : Fin m → Option (Fin n)) (hu : ContDiff ℝ ∞ u) (hm : Major K F m u)
    (hs : MapsTo (shift z (fullAxes ∘ a)) (cube m r) K) :
    ‖u z‖ ≤ (r⁻¹ + 1)^m * ∫ t in cube m r, F (shift z (fullAxes ∘ a) t) := by
  induction m generalizing z u with
  | zero =>
    have he : cube 0 r = univ := by ext t; simp [cube]
    rw [he,setIntegral_univ,Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ),integral_dirac]
    simp [shift]
    exact hm z (by simpa [shift] using hs (show (0 : Fin 0 → ℝ) ∈ cube 0 r by simp [he]))
  | succ m ih =>
    rw [Major] at hm
    obtain ⟨g,hg,he,hmg⟩ := hm.2 (a 0)
    let b := fullAxes (a 0)
    let c := fun i : Fin m => a i.succ
    let p := fun s : ℝ => z + s • b
    have hp : Continuous p := by unfold p; fun_prop
    have hs' (s : ℝ) (hs₀ : s ∈ Icc (-r) 0) :
        MapsTo (shift (p s) (fullAxes ∘ c)) (cube m r) K := by
      intro t ht
      have hst : Fin.cons s t ∈ cube (m+1) r := by
        intro i _
        cases i using Fin.cases with
        | zero => simpa using hs₀
        | succ i => simpa using ht i (mem_univ i)
      simpa [shift,Fin.sum_univ_succ,p,c,b,add_assoc] using hs hst
    let G := fun q : ℝ × (Fin m → ℝ) => F (shift (p q.1) (fullAxes ∘ c) q.2)
    have hG : Continuous G := hF.comp (show Continuous
        (fun q : ℝ × (Fin m → ℝ) => shift (p q.1) (fullAxes ∘ c) q.2) by
          clear hF; unfold shift; fun_prop)
    have hi := hG.continuousOn.integrableOn_compact (isCompact_Icc.prod (cube_compact m r))
      (μ := (volume : Measure ℝ).prod volume) (K := Icc (-r) 0 ×ˢ cube m r)
    rw [IntegrableOn,← Measure.prod_restrict] at hi
    have est {v : Scalar n} (hv : ContDiff ℝ ∞ v) (hv' : Major K F m v) :
        (∫ s in Icc (-r) 0, ‖v (p s)‖) ≤
        (r⁻¹ + 1)^m * ∫ t in cube (m+1) r, F (shift z (fullAxes ∘ a) t) := by
      rw [cube_split r z _ hF,← integral_const_mul]
      apply setIntegral_mono_on (hv.continuous.comp hp).norm.integrableOn_Icc
        (hi.integral_prod_left.const_mul _) measurableSet_Icc
      exact fun s ht => ih c hv hv' (hs' s ht)
    have hd (t : ℝ) : HasDerivAt (u ∘ p) (directional b u (p t)) t := by
      have h : HasDerivAt p b t := by
        simpa [p] using ((hasDerivAt_id' t).smul_const b).const_add z
      exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h
    have H := one_dim hr hd ((directional_smooth hu b).continuous.comp hp)
    have hEq : (∫ t in Icc (-r) 0, ‖directional b u (p t)‖) =
        ∫ t in Icc (-r) 0, ‖g (p t)‖ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have hz : p t ∈ K := by
        simpa [shift] using hs' t ht (show (0 : Fin m → ℝ) ∈ cube m r from
          fun _ _ => ⟨neg_nonpos.mpr hr.le,le_rfl⟩)
      exact congrArg norm (he hz)
    simp only [Function.comp_apply,show p 0 = z by simp [p],hEq] at H
    refine H.trans ((add_le_add (mul_le_mul_of_nonneg_left (est hu hm.1)
      (by positivity : 0 ≤ r⁻¹)) (est hg hmg)).trans_eq ?_)
    ring

def axes (n : ℕ) : Fin (n+1) → Option (Fin n) := Fin.cons none some

lemma shift_axes (z : Point n) (t : Fin (n+1) → ℝ) :
    shift z (fullAxes ∘ axes n) t = z + (fun i => t i.succ,t 0) := by
  unfold shift
  rw [Fin.sum_univ_succ]
  congr 1
  ext i
  · simp [axes,fullAxes,axis,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
  · simp [axes,fullAxes,axis,Prod.snd_sum]

lemma cube_measure (z : Point n) :
    MeasurePreserving (shift z (fullAxes ∘ axes n)) volume volume ∧
    MeasurableEmbedding (shift z (fullAxes ∘ axes n)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have h : shift z (fullAxes ∘ axes n) = (fun x => z + x) ∘ Prod.swap ∘ e := by
    funext t
    rw [shift_axes]
    rfl
  rw [h]
  have hs : MeasurePreserving Prod.swap (volume : Measure (ℝ × (Fin n → ℝ))) volume :=
    Measure.measurePreserving_swap
  let : Measure.IsAddLeftInvariant (volume : Measure (Point n)) := by
    change Measure.IsAddLeftInvariant ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
    infer_instance
  refine ⟨(measurePreserving_add_left volume z).comp (hs.comp
    (volume_preserving_piFinSuccAbove _ _)),?_⟩
  exact (Homeomorph.addLeft z).measurableEmbedding.comp
    (MeasurableEquiv.prodComm.measurableEmbedding.comp e.measurableEmbedding)

lemma point_bound {F : Scalar n} (hF : Continuous F) (hpos : 0 ≤ F) (hr : 0 < r)
    (hu : ContDiff ℝ ∞ u) (hm : Major K F (n+1) u) (hk : IsCompact K)
    (hs : MapsTo (shift z (fullAxes ∘ axes n)) (cube (n+1) r) K) :
    ‖u z‖ ≤ (r⁻¹ + 1)^(n+1) * ∫ y in K, F y := by
  refine (rectangular hF hr (axes n) hu hm hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← (cube_measure z).1.setIntegral_image_emb (cube_measure z).2 F]
  exact setIntegral_mono_set (hF.continuousOn.integrableOn_compact hk)
    (Eventually.of_forall hpos) (Eventually.of_forall (mapsTo_iff_image_subset.mp hs))

variable {L : Set (Point n)} {C N : ℝ} {m : ℕ}
lemma Major.mono {F G : Scalar n} (h : Major L F m u) (hFG : F ≤ G) :
    Major L G m u := by
  induction m generalizing u with
  | zero => exact fun x hx => (h x hx).trans (hFG x)
  | succ m ih =>
    refine ⟨ih h.1,fun i => ?_⟩
    obtain ⟨v,hv,e,h'⟩ := h.2 i
    exact ⟨v,hv,e,ih h'⟩

def cost (n m : ℕ) : ℝ := (1 + (Fintype.card (Option (Fin n)) : ℝ))^m

/-- Sum the majorants of all branches of the derivative tree. This works for individual
mollifications and for differences indexed by pairs of scales. -/
lemma major_family {ι : Type} {l : Filter ι} {A : Scalar n → ι → Scalar n}
    {B : ℝ} (hk : IsCompact K)
    (hb : ∀ w, SquareBound K w C N → ∀ᶠ i in l,
      ContDiff ℝ ∞ (A w i) ∧ (∫ x in K, ‖A w i x‖) ≤ B)
    (hd : ∀ w v a, HasPartial K a w v → ∀ᶠ i in l, EqOn (directional a (A w i)) (A v i) L)
    (h : Reg K fullAxes C N m u) :
    ∀ᶠ i in l, ∃ F : Scalar n, Continuous F ∧ 0 ≤ F ∧ Major L F m (A u i) ∧
      (∫ x in K, F x) ≤ cost n m * B := by
  induction m generalizing u with
  | zero =>
    filter_upwards [hb u h.base] with i hi
    exact ⟨_,hi.1.continuous.norm,fun _ => norm_nonneg _,fun _ _ => le_rfl,
      by simpa [cost] using hi.2⟩
  | succ m ih =>
    choose v hv hv' using h.next
    filter_upwards [ih h.lower, eventually_all.mpr (fun j => ih (hv' j)),
      eventually_all.mpr (fun j => hb _ (hv' j).base),
      eventually_all.mpr (fun j => hd _ _ _ (hv j))] with i hi hi' hs he
    obtain ⟨F,hF,hp,hM,hbF⟩ := hi
    choose G hG hp' hM' hbG using hi'
    let S := fun x => ∑ j, G j x
    have hS : Continuous S := continuous_finsetSum _ fun j _ => hG j
    have hS' : 0 ≤ S := fun x => Finset.sum_nonneg fun j _ => hp' j x
    refine ⟨F+S,hF.add hS,add_nonneg hp hS',⟨hM.mono (le_add_of_nonneg_right hS'),?_⟩,?_⟩
    · intro j
      exact ⟨_,(hs j).1,he j,(hM' j).mono (le_trans
        (show G j ≤ S from fun x => Finset.single_le_sum (f := fun k => G k x)
          (fun k _ => hp' k x) (Finset.mem_univ j)) (le_add_of_nonneg_left hp))⟩
    · simp only [Pi.add_apply]
      rw [integral_add (hF.continuousOn.integrableOn_compact hk)
        (hS.continuousOn.integrableOn_compact hk)]
      unfold S
      rw [integral_finsetSum _ (fun j _ => (hG j).continuousOn.integrableOn_compact hk)]
      refine (add_le_add hbF (Finset.sum_le_sum (fun j _ => hbG j))).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold cost
      ring

lemma recovery (hk : IsCompact K) (hu : MemLp u 2 (volume.restrict K)) :
    Tendsto (fun ε => (compact_mem (p := 2) hk
      (sm_smooth hk hu ε).continuous.continuousOn).toLp (sm K u ε))
      (𝓝[>] 0) (𝓝 (hu.toLp _)) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (sm_recovery hk hu).2
    (fun _ => zero_le) (fun ε => ?_)
  rw [Lp.edist_def]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_mono_measure (sm K u ε - K.indicator u) Measure.restrict_le_self)
  filter_upwards [(compact_mem (p := 2) hk (sm_smooth hk hu ε).continuous.continuousOn).coeFn_toLp,
    hu.coeFn_toLp,ae_restrict_mem hk.measurableSet] with x hx hy hz
  simp [hx,hy,hz]


def weight (K : Set (Point n)) :=
  (eLpNorm (fun _ : Point n => (1:ℝ)) 2 (volume.restrict K)).toReal

lemma integral_le (hk : IsCompact K) (hu : MemLp u 2 (volume.restrict K)) :
    (∫ x in K, ‖u x‖) ≤ weight K * ‖hu.toLp _‖ := by
  have ho := compact_mem (p := 2) hk (continuous_const (y := (1:ℝ))).continuousOn
  have h := real_inner_le_norm (ho.toLp _) (hu.norm.toLp _)
  rw [inner_toLp hu.norm ho,Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm _ hu.aestronglyMeasurable] at h
  rw [Lp.norm_toLp]
  simpa [weight] using h

variable {x : Point n}
lemma inner_axes (hr : 0 < r) (hz : z ∈ patch Q x (r/4)) :
    MapsTo (shift z (fullAxes ∘ axes n)) (cube (n+1) (r/4)) (patch Q x (r/2)) := by
  intro t ht
  rw [shift_axes]
  have ht' (i) : ‖t i‖ ≤ r/4 := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(ht i trivial).1,(ht i trivial).2.trans (by positivity)⟩
  refine ⟨mem_closedBall.mpr ((dist_triangle _ z _).trans ?_),
    show z.2 + t 0 ≤ Q.b from (add_le_of_nonpos_right (ht 0 trivial).2).trans hz.2⟩
  rw [dist_eq_norm,add_sub_cancel_left,Prod.norm_def]
  exact (add_le_add (max_le ((pi_norm_le_iff_of_nonneg (x := fun i : Fin n => t i.succ) (by positivity : 0 ≤ r/4)).mpr
    (fun i => ht' i.succ)) (ht' 0)) (mem_closedBall.mp hz.1)).trans (by linarith)

lemma sm_dir (hr : 0 < r) (hs : patch Q x r ⊆ Q.region) {a : Point n}
    (h : HasPartial (patch Q x r) a u v) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), EqOn (directional a (sm (patch Q x r) u ε))
      (sm (patch Q x r) v ε) (patch Q x (r/2)) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < r/4 by positivity))] with ε he hε
  change ε < r/4 at hε
  intro z hz
  apply h.sm_direction (compact_patch _ _ _)
  have hi := causal_patch (show 0 < ε from he) (show r/2 + ε ≤ 3*r/4 by linarith)
    hz ((patch_mono (by linarith : 3*r/4 ≤ r)).trans hs)
  intro y hy
  rw [patch,interior_inter]
  refine ⟨ball_subset_interior_closedBall (mem_ball.mpr
    ((mem_closedBall.mp (hi hy).1.1).trans_lt (by linarith))),?_⟩
  exact interior_mono (show Q.region ⊆ Prod.snd ⁻¹' Iic Q.b from fun _ hq => hq.2.2)
    (hi hy).2

def factor (n : ℕ) (r : ℝ) := ((r/4)⁻¹ + 1)^(n+1) * cost n (n+1)

lemma family_bound {ι : Type} {l : Filter ι} {A : Scalar n → ι → Scalar n} {B : ℝ}
    (hr : 0 < r) (h : Reg (patch Q x r) fullAxes C N (n+1) u)
    (hb : ∀ w, SquareBound (patch Q x r) w C N → ∀ᶠ i in l,
      ContDiff ℝ ∞ (A w i) ∧ (∫ y in patch Q x r, ‖A w i y‖) ≤ B)
    (hd : ∀ w v a, HasPartial (patch Q x r) a w v → ∀ᶠ i in l,
      EqOn (directional a (A w i)) (A v i) (patch Q x (r/2))) :
    ∀ᶠ i in l, ∀ z ∈ patch Q x (r/4), ‖A u i z‖ ≤ factor n r * B := by
  have hk := compact_patch Q x r
  filter_upwards [major_family hk hb hd h,hb u h.base] with i hi hu z hz
  obtain ⟨F,hF,hp,hm,hbF⟩ := hi
  refine (point_bound hF hp (by positivity) hu.1 hm (compact_patch _ _ _)
    (inner_axes hr hz)).trans ?_
  rw [factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set
    (hF.continuousOn.integrableOn_compact hk) (Eventually.of_forall hp)
    (Eventually.of_forall (patch_mono (half_lt_self hr).le))).trans hbF) (by positivity)

def rep (K : Set (Point n)) (u : Scalar n) (z : Point n) :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => sm K u ε z)

/-- The L² Cauchy property for every weak derivative through order n+1 gives uniform convergence
on the smaller patch. -/
lemma uniform (hr : 0 < r) (hs : patch Q x r ⊆ Q.region)
    (h : Reg (patch Q x r) fullAxes C N (n+1) u) :
    TendstoUniformlyOn (sm (patch Q x r) u) (rep (patch Q x r) u)
      (𝓝[>] 0) (patch Q x (r/4)) := by
  let S := patch Q x r
  have hk := compact_patch Q x r
  let l := 𝓝[>] (0:ℝ)
  let A := fun (w : Scalar n) (p : ℝ × ℝ) => sm S w p.1 - sm S w p.2
  suffices hh : UniformCauchySeqOn (sm S u) l (patch Q x (r/4)) from
    hh.tendstoUniformlyOn_of_tendsto fun _ hz =>
      tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (hh.cauchy_map hz))
  intro U hU
  obtain ⟨δ,hδ,hU'⟩ := mem_uniformity_dist.mp hU
  have hf : 0 < factor n r := by unfold factor cost; positivity
  let B := δ / factor n r / 2
  have hb : 0 < B := by unfold B; positivity
  have aux (w : Scalar n) (hw : SquareBound S w C N) :
      ∀ᶠ p in l ×ˢ l, ContDiff ℝ ∞ (A w p) ∧ (∫ y in S, ‖A w p y‖) ≤ B := by
    have ht := recovery hk hw.mem
    have H := (((ht.comp (tendsto_fst (g := l))).sub
      (ht.comp (tendsto_snd (f := l)))).norm.const_mul (weight S))
    rw [sub_self,norm_zero,mul_zero] at H
    filter_upwards [H.eventually (gt_mem_nhds hb)] with p hp
    refine ⟨(sm_smooth hk hw.mem _).sub (sm_smooth hk hw.mem _),?_⟩
    have hmem (ε) := compact_mem (p := 2) hk (sm_smooth hk hw.mem ε).continuous.continuousOn
    have hi := integral_le hk ((hmem p.1).sub (hmem p.2))
    rw [MemLp.toLp_sub (hmem p.1) (hmem p.2)] at hi
    exact hi.trans (le_of_lt hp)
  have hd (w v : Scalar n) (a : Point n) (hw : HasPartial S a w v) :
      ∀ᶠ p in l ×ˢ l, EqOn (directional a (A w p)) (A v p) (patch Q x (r/2)) := by
    have he := sm_dir hr hs hw
    filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually he] with p h₁ h₂ y hy
    unfold A directional
    rw [fderiv_sub ((sm_smooth hk hw.val _).differentiable (by simp) _)
      ((sm_smooth hk hw.val _).differentiable (by simp) _)]
    exact congrArg₂ (· - ·) (h₁ hy) (h₂ hy)
  filter_upwards [family_bound (A := A) hr h aux hd] with p hp y hy
  apply hU'
  rw [dist_eq_norm]
  refine (hp y hy).trans_lt ?_
  unfold B
  rw [← mul_div_assoc,mul_div_cancel₀ _ hf.ne']
  exact half_lt_self hδ

def baseCost (K : Set (Point n)) (r C : ℝ) := factor n r * (weight K * Real.sqrt C)

lemma bound (hr : 0 < r) (hs : patch Q x r ⊆ Q.region) (hC : 0 < C) (hN : 0 ≤ N)
    (h : Reg (patch Q x r) fullAxes C N (n+1) u) (hz : z ∈ patch Q x (r/4)) :
    ‖rep (patch Q x r) u z‖ ≤ baseCost (patch Q x r) r C * N := by
  let S := patch Q x r
  have hk := compact_patch Q x r
  have hf : 0 < factor n r := by unfold factor cost; positivity
  apply le_of_forall_pos_le_add
  intro δ hδ
  let B := weight S * (Real.sqrt C * N) + δ / factor n r
  have hb (w : Scalar n) (hw : SquareBound S w C N) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (sm S w ε) ∧ (∫ y in S, ‖sm S w ε y‖) ≤ B := by
    have hn : ‖hw.mem.toLp _‖ ≤ Real.sqrt C * N := by
      rw [show Real.sqrt C * N = Real.sqrt (C * N^2) by rw [Real.sqrt_mul hC.le,Real.sqrt_sq hN]]
      apply Real.le_sqrt_of_sq_le
      rw [Lp.norm_toLp,← square_integral hw.mem]
      exact hw.le
    have hl : weight S * ‖hw.mem.toLp _‖ < B :=
      lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left hn ENNReal.toReal_nonneg) (by positivity)
    filter_upwards [((recovery hk hw.mem).norm.const_mul (weight S)).eventually
      (gt_mem_nhds hl)] with ε he
    exact ⟨sm_smooth hk hw.mem _,(integral_le hk (compact_mem hk
      (sm_smooth hk hw.mem ε).continuous.continuousOn)).trans (le_of_lt he)⟩
  apply le_of_tendsto ((uniform hr hs h).tendsto_at hz).norm
  filter_upwards [family_bound (A := sm S) hr h hb (fun _ _ _ => sm_dir hr hs)] with ε he
  refine (he z hz).trans_eq ?_
  unfold B baseCost S
  rw [mul_add,mul_div_cancel₀ _ hf.ne']
  ring

lemma ae_rep (hk : IsCompact K) (hu : MemLp u 2 (volume.restrict K))
    (hL : MeasurableSet L) (hs : L ⊆ K)
    (h : TendstoUniformlyOn (sm K u) (rep K u) (𝓝[>] 0) L) :
    rep K u =ᵐ[volume.restrict L] u := by
  obtain ⟨s,ht,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simp : (2:ℝ≥0∞) ≠ 0)
    (sm_recovery hk hu).2).exists_seq_tendsto_ae'
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem hL] with y hy hyL
  rw [indicator_of_mem (hs hyL)] at hy
  exact tendsto_nhds_unique ((h.tendsto_at hyL).comp ht) hy

lemma patch_convex : Convex ℝ (patch Q x r) :=
  (convex_closedBall x r).inter (convex_halfSpace_le
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).isLinear Q.b)

lemma patch_interior (hx : x ∈ Q.region) (hr : 0 < r) :
    (interior (patch Q x r)).Nonempty := by
  rw [patch,interior_inter]
  refine ⟨x - (0,r/2),ball_subset_interior_closedBall ?_,?_⟩
  · rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,Prod.norm_def]
    simp [abs_of_pos hr,hr,half_lt_self hr]
  · apply interior_maximal (preimage_mono (Iio_subset_Iic_self (a := Q.b)))
      (isOpen_Iio.preimage continuous_snd)
    change x.2 - r/2 < Q.b
    exact (sub_lt_self _ (half_pos hr)).trans_le hx.2.2

abbrev Dual (n : ℕ) := Point n →L[ℝ] ℝ
def coord : Option (Fin n) → Dual n
  | none => ContinuousLinearMap.snd ℝ _ _
  | some i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def inject (i : Option (Fin n)) : ℝ →L[ℝ] Dual n :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (coord i)

def assemble (v : Option (Fin n) → Scalar n) (z : Point n) : Dual n :=
  ∑ i, inject i (v i z)

lemma expand (L : Dual n) : (∑ i, inject i (L (fullAxes i))) = L := by
  apply ContinuousLinearMap.ext; intro y
  have he : (∑ i : Option (Fin n), (coord i y) • fullAxes i) = y := by
    rw [Fintype.sum_option]
    ext j
    · simp [coord,fullAxes,axis,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    · simp [coord,fullAxes,axis,Prod.snd_sum]
  conv_rhs => rw [← he,map_sum]
  simp [ContinuousLinearMap.sum_apply,inject,mul_comm]

lemma uniform_assemble {v : Option (Fin n) → ℝ → Scalar n}
    {w : Option (Fin n) → Scalar n}
    (h : ∀ i, TendstoUniformlyOn (v i) (w i) (𝓝[>] 0) K) :
    TendstoUniformlyOn (fun ε => assemble (fun i => v i ε)) (assemble w) (𝓝[>] 0) K := by
  unfold assemble
  generalize (Finset.univ : Finset (Option (Fin n))) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((inject i).uniformContinuous.comp_tendstoUniformlyOn (h i)).add ih

/-- Identify the derivative on the open interior by uniform convergence, then extend
differentiability within the closed convex set by continuity of the limiting derivative. -/
lemma limit_deriv {g : Point n → Dual n} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hk : IsClosed K)
    {f : ℝ → Scalar n} (hf : ∀ ε, ContDiff ℝ ∞ (f ε))
    (hv : TendstoUniformlyOn f v (𝓝[>] 0) K)
    (hg : TendstoUniformlyOn (fun ε => fderiv ℝ (f ε)) g (𝓝[>] 0) K) :
    EqOn (fderivWithin ℝ v K) g K ∧ DifferentiableOn ℝ v K := by
  have hcl := (hc.closure_interior_eq_closure_of_nonempty_interior hi).trans hk.closure_eq
  have hvc := hv.continuousOn (Frequently.of_forall fun ε => (hf ε).continuous.continuousOn)
  have hgc := hg.continuousOn (Frequently.of_forall fun ε =>
    ((hf ε).continuous_fderiv (by simp)).continuousOn)
  have hd (y) (hy : y ∈ interior K) : HasFDerivAt v (g y) y :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_interior (hg.mono interior_subset)
      (fun ε y _ => ((hf ε).differentiable (by simp) y).hasFDerivAt)
      (fun _ h => hv.tendsto_at (interior_subset h)) hy
  have h (y) (hy : y ∈ K) : HasFDerivWithinAt v (g y) K y := by
    have H := hasFDerivWithinAt_closure_of_tendsto_fderiv
      (show DifferentiableOn ℝ v (interior K) from
        fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      hc.interior isOpen_interior
      (by rw [hcl]; exact fun z hz => (hvc z hz).mono interior_subset)
      (show Tendsto (fderiv ℝ v) (𝓝[interior K] y) (𝓝 (g y)) from
        Tendsto.congr' (f₁ := g) (by
          filter_upwards [self_mem_nhdsWithin] with z hz using (hd z hz).fderiv.symm) ((hgc y hy).mono interior_subset))
    rwa [hcl] at H
  exact ⟨fun y hy => (h y hy).fderivWithin (uniqueDiffOn_convex hc hi y hy),
    fun y hy => (h y hy).differentiableWithinAt⟩

lemma down {k : ℕ} (h : Reg K fullAxes C N (n+1+k) u) :
    Reg K fullAxes C N (n+1) u := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.lower

lemma rep_deriv (hr : 0 < r) (hx : x ∈ Q.region) (hs : patch Q x r ⊆ Q.region)
    (h : Reg (patch Q x r) fullAxes C N (n+1) u)
    {v : Option (Fin n) → Scalar n} (hv : ∀ i, HasPartial (patch Q x r) (fullAxes i) u (v i))
    (hv' : ∀ i, Reg (patch Q x r) fullAxes C N (n+1) (v i)) :
    let S := patch Q x r
    let T := patch Q x (r/4)
    EqOn (fderivWithin ℝ (rep S u) T) (assemble (fun i => rep S (v i))) T ∧
    DifferentiableOn ℝ (rep S u) T := by
  intro S T
  apply limit_deriv patch_convex (patch_interior hx (by positivity))
    (compact_patch _ _ _).isClosed (sm_smooth (compact_patch _ _ _) h.base.mem)
    (uniform hr hs h)
  apply (uniform_assemble (fun i => uniform hr hs (hv' i))).congr
  filter_upwards [eventually_all.mpr (fun i => sm_dir hr hs (hv i))] with ε he y hy
  have hy' := patch_mono (show r/4 ≤ r/2 by linarith) hy
  refine Eq.trans ?_ (expand (fderiv ℝ (sm S u ε) y))
  exact Finset.sum_congr rfl fun i _ => congrArg (inject i) ((he i) hy').symm

def amp (n : ℕ) := ∑ i : Option (Fin n), ‖inject i‖

lemma assemble_bound {v : Option (Fin n) → Scalar n} {k j : ℕ} {B : ℝ}
    (hd : UniqueDiffOn ℝ K) (hv : ∀ i, ContDiffOn ℝ k (v i) K) (hj : j ≤ k) (hz : z ∈ K)
    (hb : ∀ i, ‖iteratedFDerivWithin ℝ j (v i) K z‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ j (assemble v) K z‖ ≤ amp n * B := by
  have hc (i) : ContDiffOn ℝ j (inject i ∘ v i) K :=
    (inject i).contDiff.comp_contDiffOn ((hv i).of_le (by exact_mod_cast hj))
  unfold assemble
  rw [iteratedFDerivWithin_fun_sum_apply (f := fun i x => inject i (v i x))
    hd hz (fun i _ => hc i z hz),amp,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((inject i).norm_iteratedFDerivWithin_comp_left (hv i z hz) hd hz
    (by exact_mod_cast hj : (j : WithTop ENat) ≤ k)).trans
      (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))


lemma higher (hr : 0 < r) (hx : x ∈ Q.region) (hs : patch Q x r ⊆ Q.region)
    (hC : 0 < C) (k : ℕ) :
    let S := patch Q x r
    let T := patch Q x (r/4)
    ∃ D : ℝ, 0 < D ∧ ∀ (u : Scalar n) (N : ℝ), 0 ≤ N →
      Reg S fullAxes C N (n+1+k) u →
      ContDiffOn ℝ k (rep S u) T ∧
      ∀ j : ℕ, j ≤ k → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j (rep S u) T z‖ ≤ D*N := by
  intro S T
  let B := max 1 (baseCost S r C)
  have hB : 0 < B := one_pos.trans_le (le_max_left _ _)
  have hd : UniqueDiffOn ℝ T :=
    uniqueDiffOn_convex patch_convex (patch_interior hx (by positivity))
  induction k with
  | zero =>
    refine ⟨B,hB,fun u N hN h => ⟨?_,?_⟩⟩
    · rw [Nat.cast_zero,contDiffOn_zero]
      exact (uniform hr hs h).continuousOn (Frequently.of_forall fun ε =>
        (sm_smooth (compact_patch _ _ _) h.base.mem ε).continuous.continuousOn)
    · intro j hj z hz
      rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDerivWithin_zero]
      exact (bound hr hs hC hN h hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN)
  | succ k ih =>
    obtain ⟨D,hD,ih⟩ := ih
    refine ⟨max B (amp n * D),hB.trans_le (le_max_left _ _),?_⟩
    intro u N hN h
    choose v hv hv' using h.next
    obtain ⟨he,hf⟩ := rep_deriv hr hx hs (down h) hv (fun i => down (hv' i))
    have hc (i) := (ih (v i) N hN (hv' i)).1
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hd]
      refine ⟨hf,by simp,?_⟩
      have hg : ContDiffOn ℝ k (assemble (fun i => rep S (v i))) T :=
        ContDiffOn.sum (f := fun i => inject i ∘ rep S (v i))
          (fun i _ => (inject i).contDiff.comp_contDiffOn (hc i))
      exact hg.congr fun _ hz => he hz
    · intro j hj z hz
      cases j with
      | zero =>
        rw [norm_iteratedFDerivWithin_zero]
        exact (bound hr hs hC hN (down h) hz).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left B _)) hN)
      | succ j =>
        rw [← norm_iteratedFDerivWithin_fderivWithin hd hz,iteratedFDerivWithin_congr he hz]
        have hj' := Nat.le_of_succ_le_succ hj
        refine (assemble_bound hd hc hj' hz
          (fun i => (ih _ _ hN (hv' i)).2 j hj' z hz)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN

end Embedding
open Embedding

/-- For k classical derivatives we use n+1+k orders of weak derivatives. The relative
neighborhood and estimate are uniform in the function and its norm parameter. -/
theorem localEmbedding : localEmbeddingSpec := by
  intro n k
  refine ⟨n+1+k,?_⟩
  intro Q x r hx hr hs C hC
  obtain ⟨D,hD,h⟩ := higher hr hx hs hC k
  have hsub : ball x (r/4) ∩ Q.region ⊆ patch Q x (r/4) :=
    fun _ hz => ⟨ball_subset_closedBall hz.1,hz.2.2.2⟩
  have hsub' := hsub.trans (patch_mono (by linarith : r/4 ≤ r))
  refine ⟨ball x (r/4),D,isOpen_ball,mem_ball_self (by positivity),hsub',hD,?_⟩
  intro u N hN hu
  have hm : MeasurableSet Q.region := Q.isOpen.measurableSet.prod measurableSet_Ioc
  obtain ⟨hc,hb⟩ := h u N hN hu
  refine ⟨rep (patch Q x r) u,ae_rep (compact_patch _ _ _) hu.base.mem
    (measurableSet_ball.inter hm) hsub' ((uniform hr hs (down hu)).mono hsub),hc.mono hsub,?_⟩
  intro j hj z hz
  have he : Q.region =ᶠ[𝓝 z] patch Q x (r/4) := by
    filter_upwards [isOpen_ball.mem_nhds hz.1] with y hy
    exact propext ⟨fun hq => hsub ⟨hy,hq⟩,fun hp =>
      hs (patch_mono (by linarith : r/4 ≤ r) hp)⟩
  rw [iteratedFDerivWithin_congr_set he]
  exact hb j hj z (hsub hz)

end IndexGeometry.GEO12.Support.WeakHeat
