import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfUniqueness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfTrace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D01_05
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Set
namespace JointExpansions.AN19.Flat
namespace Uniqueness
open Trace Trace.System
open private JointExpansions.AN19.Boundary.classify JointExpansions.AN19.Boundary.oftenSmall from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D01_05
variable {n : ℕ}

lemma derivative {g v : ℝ → ℂ} (e : g =ᵐ[halfLine] v) (c : Continuous v)
    (z : ℂ) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
    HasDerivWithinAt (fun s => z + prim g s) (v t) (Ici 0) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have he : EqOn (fun s => z + prim g s) (fun s => z + ∫ x in (0:ℝ)..s, v x) (Ici 0) := by
    intro s hs
    change 0 ≤ s at hs
    dsimp only
    rw [prim_eq _ hs, intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    exact congrArg (z + ·) (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      Ioc_subset_Ioi_self e))
  exact (h.const_add z).hasDerivWithinAt.congr he (he ht)

lemma ode {f g h : ℝ → ℂ} {a b : ℂ} {k : ℝ} (hk : 0 < k)
    (hf : weakTime f g) (hg : weakTime g h)
    (ha : sliceEndpoint f g a) (hb : sliceEndpoint g h (-b))
    (eq : h =ᵐ[halfLine] fun t => (k : ℂ)^2 * f t) :
    f =ᵐ[halfLine] Boundary.mode k a ∧ b = (k : ℂ) * a := by
  let u := fun t => a + prim g t
  let v := fun t => -b + prim h t
  have eu : f =ᵐ[halfLine] u := ep_prim ha
  have ev : g =ᵐ[halfLine] v := ep_prim hb
  have cu : Continuous u := continuous_const.add (prim_cont hf.2.1)
  have cv : Continuous v := continuous_const.add (prim_cont hg.2.1)
  have eh : h =ᵐ[halfLine] fun t => (k : ℂ)^2 * u t :=
    eq.trans (eu.mono fun _ e => congrArg ((k : ℂ)^2 * ·) e)
  have hs : Boundary.Solves 1 0 (k^2) u v := by
    intro t ht
    refine ⟨derivative ev cv a t ht, _, derivative eh (continuous_const.mul cu) (-b) t ht, ?_⟩
    simp [Boundary.normal]
  have hi : IntegrableOn (fun t => ‖u t‖^2) (Ioi (0:ℝ)) :=
    (hf.1.ae_eq eu).norm.integrable_sq
  obtain ⟨z,hz,dz⟩ := JointExpansions.AN19.Boundary.classify (l := k) (m := -(k:ℂ))
    (by simp) (by simp) (by push_cast; ring) (by simpa) (by simp [hk]) hs
    (JointExpansions.AN19.Boundary.oftenSmall (.inr hi))
  have ez := hz (show (0:ℝ) ∈ Ici 0 by simp)
  simp [u,prim,Boundary.mode] at ez
  subst z
  refine ⟨eu.trans ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact hz (show 0 ≤ t from (show 0 < t from ht).le)
  · simpa [v,prim,Boundary.mode] using dz (show (0:ℝ) ∈ Ici 0 by simp)

variable {T : ySpace n ≃L[ℂ] ySpace n}

lemma compare (hp : normalized T) {u : L2 n} {v : Freq n} {F : E n → ℝ → ℂ}
    (r : relation T u v) (h : hasYTransform T u F) :
    ∀ᵐ η, (fun t => v (η,t)) =ᵐ[halfLine] F η := by
  let w := h.1.toLp _
  have hw : relation T u w := by
    filter_upwards [h.2,sectionLp_ae (Lp.memLp w),right_ae h.1.coeFn_toLp] with t ht hv he
    obtain ⟨hm,eq⟩ := ht
    change MemLp (fun x => phys u (x,t)) 2 volume at hm
    rw [sectionLp, dite_eq_left hm]
    exact Lp.ext (eq.trans (hv.trans he).symm)
  have e := r.dist_eq hp hw
  rw [dist_self,mul_zero,dist_eq_zero] at e
  rw [e]
  exact Measure.ae_ae_of_ae_prod h.1.coeFn_toLp

lemma additive (hp : normalized T) (A : L2 n → Freq n)
    (r : ∀ u, relation T u (A u)) : ∃ B : L2 n →+ Freq n, ∀ u, relation T u (B u) := by
  have sub (x y : L2 n) : A (x-y) = A x - A y := by
    have e := (r (x-y)).dist_eq hp ((r x).sub (r y))
    rwa [dist_self,mul_zero,dist_eq_zero] at e
  refine ⟨⟨⟨A,?_⟩,?_⟩,r⟩
  · simpa using sub 0 0
  · intro x y
    exact sub_eq_iff_eq_add.mp (by rw [← sub,add_sub_cancel_right])

set_option maxHeartbeats 1200000 in
lemma equation (hp : normalized T) (ha : isYTransform T) (u : H2 n)
    (hu : weakL u = 0) {F H : E n → ℝ → ℂ}
    (hf : hasYTransform T (U u) F) (hh : hasYTransform T (W u) H) :
    ∀ᵐ η, H η =ᵐ[halfLine] fun t => (kappa η : ℂ)^2 * F η t := by
  choose A r using exists_relation hp ha
  obtain ⟨B,hr⟩ := additive hp A r
  have hm (x : L2 n) : ∀ᵐ η, MemLp (fun t => B x (η,t)) 2 halfLine :=
    P102.Trace.MemLp_sections (by norm_num) (by simp) (time_mem (B x))
  have hor {x y : L2 n} {i : Fin n} (h : weakPartial i.castSucc x y) :
      ∀ᵐ η, (fun t => B y (η,t)) =ᵐ[halfLine] fun t =>
        Complex.I * (η i : ℂ) * B x (η,t) := by
    filter_upwards [weak_slices hp ha B hr h,hm x,hm y] with η he hx hy
    exact he.horizontal hx hy
  let D := fun i : Fin (n+1) => u.val.2 i i
  have e : B (U u) = ∑ i, B (D i) := by
    rw [← map_sum]
    exact congrArg B (sub_eq_zero.mp hu)
  have es : ⇑(B (U u)) =ᵐ[volume.prod halfLine] ∑ i, ⇑(B (D i)) := by
    rw [e]
    exact Lp.coeFn_finsetSum _ _
  have hd (i : Fin n) := (hor (u.val.1.property i.castSucc)).and
    (hor (u.property i.castSucc i.castSucc))
  filter_upwards [compare hp (hr _) hf,compare hp (hr _) hh,
    Measure.ae_ae_of_ae_prod es,ae_all_iff.mpr hd] with η hF hH he hi
  have di (i : Fin n) : ∀ᵐ t ∂halfLine,
      B (D i.castSucc) (η,t) = -((η i : ℂ)^2) * B (U u) (η,t) := by
    filter_upwards [(hi i).1,(hi i).2] with t h1 h2
    unfold D U
    rw [h2,h1]
    linear_combination (η i : ℂ)^2 * B u.val.1.val.1 (η,t) * Complex.I_sq
  filter_upwards [hF,hH,he,ae_all_iff.mpr di] with t ef eh et ed
  rw [Finset.sum_apply,Fin.sum_univ_castSucc] at et
  simp_rw [ed] at et
  rw [← Finset.sum_mul,Finset.sum_neg_distrib] at et
  rw [← ef,← eh,kappa,rho,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),
    EuclideanSpace.real_norm_sq_eq]
  push_cast
  unfold W
  unfold D at et
  linear_combination -et

end Uniqueness

theorem halfUniqueness : Expected.halfUniqueness := by
  intro n T ha hp u a b F G H hu hf hh ht
  have he := Uniqueness.equation hp ha u hu hf.1 hh
  have hk (η : E n) : 0 < kappa η := lt_of_lt_of_le zero_lt_one (Trace.k_one η)
  have h : ∀ᵐ η, F η =ᵐ[halfLine] Boundary.mode (kappa η) (T a η) ∧
      T b η = (kappa η : ℂ) * T a η := by
    filter_upwards [he,hf.2.2,ht] with η e w p
    exact Uniqueness.ode (hk η) w p.1 p.2.1 p.2.2 e
  have vanish (hz : T a = 0) : u.val.1.val.1 = 0 := by
    have em : energy 0 F = 0 := by
      unfold energy
      apply integral_eq_zero_of_ae
      filter_upwards [h,Lp.coeFn_zero ℂ 2 (volume : Measure (E n))] with η hη hzη
      have ez : F η =ᵐ[halfLine] (fun _ => 0) := by
        filter_upwards [hη.1] with t et
        simp [et,Boundary.mode,hz,hzη]
      unfold moment
      have ei : (∫ t, ‖F η t‖^2 ∂halfLine) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ez] with t e
        simp [e]
      simp [ei]
    rw [(zero_moment hp hf.1).2] at em
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp em).resolve_left (by positivity)))
  refine ⟨h, fun e => vanish (by rw [e,map_zero]), ?_⟩
  intro β hβ hr
  have er : T b = -((β : ℂ) • T a) := by
    rw [eq_neg_iff_add_eq_zero,← map_smul,← map_add,hr,map_zero]
  apply vanish
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_zero ℂ 2 (volume : Measure (E n)),Lp.coeFn_neg ((β : ℂ) • T a),Lp.coeFn_smul (β : ℂ) (T a)]
    with η hη hzη hn hs
  have e := hη.2
  rw [er,hn,Pi.neg_apply,hs,Pi.smul_apply,smul_eq_mul] at e
  have pos : 0 < kappa η + β := add_pos_of_pos_of_nonneg (hk η) hβ
  have ne : (kappa η : ℂ) + β ≠ 0 := by exact_mod_cast pos.ne'
  rw [hzη,Pi.zero_apply]
  apply mul_left_cancel₀ ne
  rw [add_mul,mul_zero,← e,neg_add_cancel]

end JointExpansions.AN19.Flat
