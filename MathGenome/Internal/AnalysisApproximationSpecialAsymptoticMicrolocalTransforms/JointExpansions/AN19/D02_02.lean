import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PacketEstimate
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
open MeasureTheory Complex Filter
open scoped ComplexConjugate
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_02
open PacketResolution PacketEstimate
open private P B C H left right hb wi W r rn phnorm innerInt symBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
set_option maxHeartbeats 1000000
variable {d : ℕ} (h : SemiParam)
local notation "S" => SchwartzMap (E d) ℂ
abbrev quantization {d : ℕ} := @boundedWeyl d

private def K (u : S) (w : Phase d) : S := coefficient h u w • packetMap h w

private def Dom (f : Phase d → ℝ) := ∃ g, Integrable g (packetMeasure d h) ∧ ∀ w, |f w| ≤ g w

variable {h} {f g : Phase d → ℝ}
private lemma Dom.add (hf : Dom h f) (hg : Dom h g) : Dom h (fun w => f w + g w) := by
  obtain ⟨a,ha,e⟩ := hf
  obtain ⟨b,hb,i⟩ := hg
  exact ⟨_,ha.add hb,fun w => (abs_add_le _ _).trans (add_le_add (e w) (i w))⟩

private lemma Dom.mul (hf : Dom h f) (c : ℝ) : Dom h (fun w => c * f w) := by
  obtain ⟨a,ha,e⟩ := hf
  exact ⟨_,ha.const_mul |c|,fun w => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (e w) (abs_nonneg _)⟩

private lemma Dom.rightMul (hf : Dom h f) (c : ℝ) : Dom h (fun w => f w * c) := by
  simp_rw [mul_comm _ c]; exact hf.mul c

private lemma domSum (s : Finset ℕ) (F : ℕ → Phase d → ℝ) (hf : ∀ i, Dom h (F i)) :
    Dom h (fun w => ∑ i ∈ s, F i w) := by
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨_,integrable_zero _ _ _,fun w => by simp⟩
  | @insert a s e ih => simp_rw [Finset.sum_insert e]; exact (hf a).add ih

variable (h)
/- The rapid-family bounds control any continuous Schwartz seminorm,
   including the rescaled tests in the Fourier estimate. -/
private lemma domSemi (u : S) (q : Seminorm ℝ S) (hq : Continuous q) :
    Dom h (fun w => q (K h u w)) := by
  refine Seminorm.induction_add_of_continuous (schwartz_withSeminorms ℝ (E d) ℂ)
    (motive := fun p => Dom h (fun w => p (K h u w))) ?_ ?_ ?_ ?_ ?_ hq
  · rintro ⟨k,n⟩
    obtain ⟨b,ib,e⟩ := (kernel_rapid h u).bound k n
    refine ⟨_,ib.abs,fun w => ?_⟩
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact SchwartzMap.seminorm_le_bound ℝ k n (K h u w) (abs_nonneg _) fun x =>
      (e w x).trans (le_abs_self _)
  · exact ⟨fun _ => 0,integrable_zero _ _ _,fun w => by simp⟩
  · exact fun _ _ a b => a.add b
  · intro p q hp hq
    obtain ⟨b,i,e⟩ := hq
    exact ⟨_,i,fun w => (abs_le_abs_of_nonneg (apply_nonneg _ _) (hp _)).trans (e w)⟩
  · exact fun _ c a => a.mul c

private lemma domP (u : S) (n : ℕ) : Dom h (fun w => P n (left (K h u w))) := by
  have aux (k : ℕ) := domSemi h u ((schwartzSeminormFamily ℝ (E d) ℂ (k,n)).comp left.toLinearMap)
    (((schwartz_withSeminorms ℝ (E d) ℂ).continuous_seminorm (k,n)).comp left.continuous)
  exact ((aux 0).add (aux (2*(d+1)))).mul _

private lemma domH (u v : S) : Dom h (fun w => H (K h u w,v)) := by
  have b (n : ℕ) : Dom h (fun w => B n (K h u w,v)) := by
    unfold B
    refine domSum _ (fun i w => (n.choose i : ℝ) * P i (left (K h u w)) * P (n-i) (right v)) ?_
    exact fun i => ((domP h u i).mul _).rightMul _
  have c (n : ℕ) : Dom h (fun w => C n (K h u w,v)) := by
    unfold C
    exact (domSum _ (fun i w => B i (K h u w,v) * ∫ s : E d, (W s)⁻¹)
      (fun i => (b i).rightMul _)).mul _
  exact ((c 0).add (c (d+1))).mul _

private def integrand (u v : S) (z : Phase d) (s : E d) :=
  exp (I * ↑(dot s z.2 / h.val)) *
    (u (z.1 - (2:ℝ)⁻¹ • s) * conj (v (z.1 + (2:ℝ)⁻¹ • s)))

private lemma test_eq (u v : S) (z : Phase d) :
    weylTest h u v z = ∫ s, integrand h u v z s := by
  simp only [weylTest, hermitian, RCLike.inner_apply, euclideanVolume, integrand]

/- Resolve the input inside the difference integral, then in phase space. -/
private lemma resolveTest (u v : S) (z : Phase d) :
    weylTest h u v z = ∫ w, weylTest h (K h u w) v z ∂packetMeasure d h := by
  obtain ⟨b,ib,e⟩ := (kernel_rapid h u).bound 0 0
  have bn (w : Phase d) (x : E d) : ‖kernel h u w x‖ ≤ b w := by simpa using e w x
  have iv : Integrable (fun s : E d => ‖v (z.1 + (2:ℝ)⁻¹ • s)‖) :=
    (v.integrable.norm.comp_add_left z.1).comp_smul (by norm_num : (2:ℝ)⁻¹ ≠ 0)
  have fi : Integrable (fun p : Phase d × E d => integrand h (K h u p.1) v z p.2)
      ((packetMeasure d h).prod volume) := by
    refine (ib.mul_prod iv).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have mk := (kernel_meas h u).comp_measurable
        (show Measurable (fun p : Phase d × E d => (p.1,z.1 - (2:ℝ)⁻¹ • p.2)) by fun_prop)
      exact (show Continuous (fun p : Phase d × E d => exp (I * ↑(dot p.2 z.2 / h.val))) by
        unfold dot; fun_prop).stronglyMeasurable.mul (mk.mul
          (show Continuous (fun p : Phase d × E d => conj (v (z.1 + (2:ℝ)⁻¹ • p.2))) by
            fun_prop).stronglyMeasurable) |>.aestronglyMeasurable
    · simp only [integrand,norm_mul,phnorm,one_mul,norm_conj]
      exact mul_le_mul_of_nonneg_right (bn _ _) (norm_nonneg _)
  simp_rw [test_eq]
  rw [integral_integral_swap (f := fun w s => integrand h (K h u w) v z s) fi]
  apply integral_congr_ae
  filter_upwards with s
  unfold integrand
  rw [integral_const_mul, integral_mul_const]
  have e' (x : E d) : (∫ w, K h u w x ∂packetMeasure d h) = u x :=
    DFunLike.congr_fun (recovery h u (kernel_rapid h u)) x
  rw [e']

private lemma resolve (a : Phase d → ℂ) (ca : Continuous a)
    (M : ℝ) (hm : 0 ≤ M) (am : ∀ z, ‖a z‖ ≤ M) (u v : S) :
    weylPairing h a u v = ∫ w, weylPairing h a (K h u w) v ∂packetMeasure d h := by
  obtain ⟨b,ib,e⟩ := domH h u v
  have iw := (wi d).mul_prod ((wi d).comp_smul (rn h))
  have fi : Integrable (fun p : Phase d × Phase d => a p.2 * weylTest h (K h u p.1) v p.2)
      ((packetMeasure d h).prod (volume.prod volume)) := by
    refine ((ib.const_mul M).mul_prod iw).mono' ?_ (Eventually.of_forall fun p => ?_)
    · simp_rw [test_eq]
      apply AEStronglyMeasurable.mul (ca.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
      apply StronglyMeasurable.aestronglyMeasurable
      apply StronglyMeasurable.integral_prod_right' (f := fun p : (Phase d × Phase d) × E d => integrand h (K h u p.1.1) v p.1.2 p.2)
      have mk := (kernel_meas h u).comp_measurable
        (show Measurable (fun p : (Phase d × Phase d) × E d =>
          (p.1.1,p.1.2.1 - (2:ℝ)⁻¹ • p.2)) by fun_prop)
      exact (show Continuous (fun p : (Phase d × Phase d) × E d =>
        exp (I * ↑(dot p.2 p.1.2.2 / h.val))) by unfold dot; fun_prop).stronglyMeasurable.mul
          (mk.mul (show Continuous (fun p : (Phase d × Phase d) × E d =>
            conj (v (p.1.2.1 + (2:ℝ)⁻¹ • p.2))) by fun_prop).stronglyMeasurable)
    · rw [norm_mul, mul_assoc]
      apply mul_le_mul (am _) _ (norm_nonneg _) hm
      apply (hb h (K h u p.1,v) p.2).trans
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (e _)) (by unfold W; positivity)
  unfold weylPairing euclideanVolume
  rw [integral_const_mul, integral_integral_swap (f := fun w z => a z * weylTest h (K h u w) v z) fi]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [resolveTest h u v z, integral_const_mul]

private lemma flipTest (u v : S) (z : Phase d) :
    conj (weylTest h u v z) = weylTest h v u z := by
  rw [test_eq, test_eq, ← integral_conj, ← integral_neg_eq_self (integrand h v u z)]
  apply integral_congr_ae
  filter_upwards with s
  simp [integrand, dot, inner_neg_left, neg_div, ← Complex.exp_conj, sub_eq_add_neg, mul_comm]

private lemma flipPair (a : Phase d → ℂ) (u v : S) :
    conj (weylPairing h a u v) = weylPairing h (fun z => conj (a z)) v u := by
  simp only [weylPairing,map_mul,map_inv₀,conj_ofReal,← integral_conj,flipTest]

private lemma scale (a : Phase d → ℂ) (u v : S) (c : ℂ) :
    weylPairing h a (c • u) v = c * weylPairing h a u v := by
  have e (z : Phase d) : weylTest h (c • u) v z = c * weylTest h u v z := by
    rw [test_eq,test_eq,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    simp only [integrand,smul_apply,smul_eq_mul]
    ring
  unfold weylPairing
  simp_rw [e,mul_left_comm (a _) c]
  rw [integral_const_mul,mul_left_comm]

variable {a : SemiParam → Phase d → ℂ}
private lemma resolveBoth (ha : IsSemiSymbol a) (u v : S) :
    weylPairing h (a h) u v =
      ∫ w, ∫ z, coefficient h u w * (conj (coefficient h v z) *
        weylPairing h (a h) (packetMap h w) (packetMap h z))
          ∂packetMeasure d h ∂packetMeasure d h := by
  obtain ⟨M,hm,am⟩ := symBound ha
  rw [resolve h _ (ha.1 h).continuous M hm (am h)]
  apply integral_congr_ae
  filter_upwards with w
  unfold K
  rw [scale,← starRingEnd_self_apply (weylPairing _ _ _ _),flipPair,
    resolve h (fun z => conj (a h z)) (continuous_star.comp (ha.1 h).continuous) M hm
      (fun z => by rw [norm_conj]; exact am h z),← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold K
  rw [scale,map_mul,← flipPair,starRingEnd_self_apply]

section Schur
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
private lemma row {k : X → X → ℝ} {R : ℝ} (_hr : 0 ≤ R)
    (km : StronglyMeasurable (Function.uncurry k)) (kp : ∀ x y, 0 ≤ k x y)
    (ki : ∀ x, Integrable (k x) μ) (kr : ∀ x, (∫ y, k x y ∂μ) ≤ R)
    {f : X → ℝ} (fm : StronglyMeasurable f) (fi : Integrable f μ) (fp : ∀ x, 0 ≤ f x) :
    Integrable (fun p : X × X => f p.1 * k p.1 p.2) (μ.prod μ) ∧
    (∫ p : X × X, f p.1 * k p.1 p.2 ∂μ.prod μ) ≤ R * ∫ x, f x ∂μ := by
  have mi := (fm.comp_measurable (measurable_fst (β := X))).mul km
  have b (x : X) : (∫ y, f x * k x y ∂μ) ≤ R * f x := by
    rw [integral_const_mul,mul_comm R]
    exact mul_le_mul_of_nonneg_left (kr x) (fp x)
  have i : Integrable (fun p : X × X => f p.1 * k p.1 p.2) (μ.prod μ) := by
    refine (integrable_prod_iff mi.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun x => (ki x).const_mul (f x), ?_⟩
    change Integrable (fun x => ∫ y, ‖f x * k x y‖ ∂μ) μ
    simp_rw [Real.norm_of_nonneg (mul_nonneg (fp _) (kp _ _))]
    refine (fi.const_mul R).mono' (mi.integral_prod_right' (ν := μ)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg fun y => mul_nonneg (fp x) (kp x y))]
    exact b x
  refine ⟨i, ?_⟩
  rw [integral_prod _ i,← integral_const_mul]
  exact integral_mono i.integral_prod_left (fi.const_mul _) b

private lemma doubleBound {F : X → X → ℂ} {G : X × X → ℝ}
    (gi : Integrable G (μ.prod μ)) (b : ∀ x y, ‖F x y‖ ≤ G (x,y)) :
    ‖∫ x, ∫ y, F x y ∂μ ∂μ‖ ≤ ∫ p, G p ∂μ.prod μ := by
  rw [integral_prod _ gi]
  apply norm_integral_le_of_norm_le gi.integral_prod_left
  filter_upwards [gi.prod_right_ae] with x hx
  exact norm_integral_le_of_norm_le hx (Eventually.of_forall (b x))
end Schur

private abbrev embed (d : ℕ) : SchwartzMap (E d) ℂ →ₗ[ℂ] L2 d :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

private lemma coeffSq (u : S) :
    StronglyMeasurable (fun x => ‖coefficient h u x‖ ^ 2) ∧
    Integrable (fun x => ‖coefficient h u x‖ ^ 2) (packetMeasure d h) ∧
    (∫ x, ‖coefficient h u x‖ ^ 2 ∂packetMeasure d h) = ‖embed d u‖ ^ 2 := by
  obtain ⟨i,e⟩ := coeff_energy h (u.toLp 2 volume)
  have m := coeff_meas h (u.toLp 2 volume)
  rw [coeff_test] at i e m
  exact ⟨(m.measurable.norm.pow_const 2).stronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp i,e⟩

/- The two coefficients balance the integrated row and column bounds. -/
private lemma young (x y U V : ℝ) (hu : 0 < U) (hv : 0 < V) :
    x*y ≤ V/(2*U)*x^2 + U/(2*V)*y^2 := by
  field_simp
  nlinarith [sq_nonneg (V*x-U*y)]

private lemma packetBound (d N : ℕ) (hn : d < N) : ∃ A : ℝ, 0 < A ∧
    ∀ a : SemiParam → Phase d → ℂ, IsSemiSymbol a → ∀ (h : SemiParam) (u v : SchwartzMap (E d) ℂ),
    ‖weylPairing h (a h) u v‖ ≤ A * derivativeSum (2*N) (a h) * ‖embed d u‖ * ‖embed d v‖ := by
  obtain ⟨R,hr,rwgt⟩ := schur d N hn
  obtain ⟨A,ha,dec⟩ := decay d N
  refine ⟨A*R,by positivity,fun a sa h u v => ?_⟩
  let U := ‖embed d u‖
  let V := ‖embed d v‖
  let D := A * derivativeSum (2*N) (a h)
  have hd : 0 ≤ D := mul_nonneg ha.le ((norm_nonneg _).trans
    (deriv_le sa h (Nat.zero_le (2*N)) 0))
  rw [resolveBoth h sa u v]
  by_cases hu : embed d u = 0
  · have e : u = 0 := SchwartzMap.injective_toLp 2 volume (hu.trans (map_zero (embed d)).symm)
    rw [hu]
    simp [e,coefficient,l2Pairing,hermitian]
  by_cases hv : embed d v = 0
  · have e : v = 0 := SchwartzMap.injective_toLp 2 volume (hv.trans (map_zero (embed d)).symm)
    rw [hv]
    simp [e,coefficient,l2Pairing,hermitian]
  have pu : 0 < U := norm_pos_iff.mpr hu
  have pv : 0 < V := norm_pos_iff.mpr hv
  have hp := h.property.1
  have wp (x y : Phase d) : 0 ≤ weight N h x y := by unfold weight lengthSq; positivity
  have wm : Continuous (Function.uncurry (weight (d:=d) N h)) := by
    unfold Function.uncurry weight lengthSq
    apply Continuous.inv₀
    · fun_prop
    · intro x; positivity
  obtain ⟨mu,iu,eu⟩ := coeffSq h u
  obtain ⟨mv,iv,ev⟩ := coeffSq h v
  obtain ⟨i,b⟩ := row (k := fun w z => weight N h z w) hr.le
    (wm.comp continuous_swap).stronglyMeasurable (fun w z => wp z w)
    (fun w => (rwgt h w).2.1) (fun w => (rwgt h w).2.2.2) mu iu (fun _ => sq_nonneg _)
  obtain ⟨j,c⟩ := row hr.le wm.stronglyMeasurable wp
    (fun z => (rwgt h z).1) (fun z => (rwgt h z).2.2.1) mv iv (fun _ => sq_nonneg _)
  rw [eu] at b
  rw [ev] at c
  let F := fun p : Phase d × Phase d => ‖coefficient h u p.1‖^2 * weight N h p.2 p.1
  let G := fun p : Phase d × Phase d => ‖coefficient h v p.1‖^2 * weight N h p.1 p.2
  let μ := packetMeasure d h
  have gi : Integrable (fun p => G (Prod.swap p)) (μ.prod μ) := j.swap
  let L := V/(2*U)
  let T := U/(2*V)
  have il : Integrable (fun p => L * F p) (μ.prod μ) := i.const_mul _
  have it := gi.const_mul T
  refine (doubleBound ((il.add it).const_mul D) ?_).trans ?_
  · intro w z
    simp only [norm_mul,norm_conj]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (dec a sa h z w (packetMap h w) (packetMap h z) rfl rfl) (norm_nonneg _)) (norm_nonneg _)).trans
    change _ ≤ D * (L * F (w,z) + T * G (z,w))
    have e := mul_le_mul_of_nonneg_right (young ‖coefficient h u w‖ ‖coefficient h v z‖ U V pu pv)
      (wp z w)
    apply le_trans _ (mul_le_mul_of_nonneg_left (by
      rw [add_mul,mul_assoc (V / _),mul_assoc (U / _)] at e; exact e :
      (‖coefficient h u w‖ * ‖coefficient h v z‖ * weight N h z w) ≤ L * F (w,z) + T * G (z,w)) hd)
    unfold D; exact le_of_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add il it,integral_const_mul,integral_const_mul,integral_prod_swap G]
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left b
      (by unfold L; positivity)) (mul_le_mul_of_nonneg_left c (by unfold T; positivity))) hd).trans_eq ?_
    change D * (L * (R * U^2) + T * (R * V^2)) = A*R*derivativeSum (2*N) (a h)*U*V
    unfold L T D
    field_simp
    ring

private lemma pairingAdd (b : Phase d → ℂ)
    (bi : ∀ u v : S, Integrable (fun z => b z * weylTest h u v z) (volume.prod volume))
    (u v t : S) :
    weylPairing h b (u+v) t = weylPairing h b u t + weylPairing h b v t := by
  have e (z : Phase d) : weylTest h (u+v) t z = weylTest h u t z + weylTest h v t z := by
    unfold weylTest euclideanVolume
    rw [← integral_add (innerInt h u t z) (innerInt h v t z)]
    apply integral_congr_ae
    filter_upwards with s
    simp [hermitian,add_mul,mul_add]
  unfold weylPairing euclideanVolume
  simp_rw [e,mul_add]
  rw [integral_add (bi u t) (bi v t),mul_add]

private lemma dense (d : ℕ) : DenseRange (embed d) :=
  SchwartzMap.denseRange_toLpCLM (E := E d) (F := ℂ) (μ := volume) (by norm_num : (2 : ENNReal) ≠ ⊤)

private lemma separate {x y : L2 d}
    (e : ∀ v : S, inner ℂ (embed d v) x = inner ℂ (embed d v) y) : x = y := by
  apply ext_inner_left ℂ
  exact congrFun ((dense d).equalizer
    (show Continuous (fun z => inner ℂ z x) by fun_prop)
    (show Continuous (fun z => inner ℂ z y) by fun_prop) (funext e))

private lemma unique {b : Phase d → ℂ} {T U : L2 d →L[ℂ] L2 d}
    (t : RepresentsWeyl h b T) (u : RepresentsWeyl h b U) : T = U := by
  apply DFunLike.coe_injective
  exact (dense d).equalizer T.continuous U.continuous
    (funext fun f => separate fun g => (t f g).trans (u f g).symm)

/- Extend the conjugated functional in the test variable and take its
   Riesz representative, then extend the resulting linear map. -/
private lemma realize (ha : IsSemiSymbol a) (M : ℝ) (hm : 0 ≤ M)
    (b : ∀ u v : S, ‖weylPairing h (a h) u v‖ ≤ M * ‖embed d u‖ * ‖embed d v‖) :
    ∃ T, RepresentsWeyl h (a h) T ∧ ‖T‖ ≤ M := by
  have bi := fun u v => ((SemiPairing.pairing ha h).1 u v).2
  have ci (u v : S) :
      Integrable (fun z => conj (a h z) * weylTest h u v z) (volume.prod volume) := by
    have i : Integrable (fun z => conj (a h z * weylTest h v u z)) (volume.prod volume) := by
      exact (bi v u).mono ((bi v u).aestronglyMeasurable.star) (Eventually.of_forall fun z => (norm_conj _).le)
    simpa only [map_mul,flipTest] using i
  let l (u : S) : S →ₗ[ℂ] ℂ := {
    toFun v := conj (weylPairing h (a h) u v)
    map_add' v t := by simp only [flipPair,pairingAdd h _ ci]
    map_smul' c v := by simp only [flipPair, scale, RingHom.id_apply, smul_eq_mul] }
  have lb (u v : S) : ‖l u v‖ ≤ M * ‖embed d u‖ * ‖embed d v‖ := by
    change ‖conj _‖ ≤ _
    rw [norm_conj]
    exact b u v
  let r (u : S) := (InnerProductSpace.toDual ℂ (L2 d)).symm ((l u).extendOfNorm (embed d))
  have re (u v : S) : inner ℂ (embed d v) (r u) = weylPairing h (a h) u v := by
    rw [← inner_conj_symm]
    unfold r
    rw [InnerProductSpace.toDual_symm_apply,LinearMap.extendOfNorm_eq (dense d) ⟨_,lb u⟩]
    exact starRingEnd_self_apply _
  let T : S →ₗ[ℂ] L2 d := {
    toFun := r
    map_add' u v := separate fun t => by rw [inner_add_right,re,re,re,pairingAdd h _ bi]
    map_smul' c u := separate fun t => by rw [inner_smul_right,re,re,scale]; rfl }
  have tb (u : S) : ‖T u‖ ≤ M * ‖embed d u‖ := by
    change ‖r u‖ ≤ _
    unfold r
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le (dense d) (by positivity) (lb u)
  refine ⟨T.extendOfNorm (embed d),?_,LinearMap.opNorm_extendOfNorm_le (dense d) hm tb⟩
  intro u v
  change inner ℂ (embed d v) (T.extendOfNorm (embed d) (embed d u)) = _
  rw [LinearMap.extendOfNorm_eq (dense d) ⟨_,tb⟩]
  exact re u v

private lemma chosen {b : Phase d → ℂ} {T : L2 d →L[ℂ] L2 d}
    (t : RepresentsWeyl h b T) : boundedWeyl h b = T := by
  have e : ∃ U, RepresentsWeyl h b U := ⟨T,t⟩
  unfold boundedWeyl
  rw [dite_eq_left e]
  exact unique h e.choose_spec t

private lemma result (d N : ℕ) (hn : d < N) : ∃ A : ℝ, 0 < A ∧
    ∀ a : SemiParam → Phase d → ℂ, IsSemiSymbol a → ∀ h : SemiParam,
    RepresentsWeyl h (a h) (boundedWeyl h (a h)) ∧
    ‖boundedWeyl h (a h)‖ ≤ A * derivativeSum (2*N) (a h) := by
  obtain ⟨A,p,b⟩ := packetBound d N hn
  refine ⟨A,p,fun a ha h => ?_⟩
  obtain ⟨T,t,n⟩ := realize h ha _ (mul_nonneg p.le ((norm_nonneg _).trans
    (deriv_le ha h (Nat.zero_le (2*N)) 0))) (b a ha h)
  rw [chosen h t]
  exact ⟨t,n⟩

theorem bound : Expected.bound := by
  intro d N hn
  obtain ⟨A,p,b⟩ := result d N hn
  exact ⟨A,p,fun a ha h => (b a ha h).2⟩

theorem extension : Expected.extension := by
  intro d a ha h
  obtain ⟨_,_,b⟩ := result d (d+1) (Nat.lt_succ_self _)
  have t := (b a ha h).1
  refine ⟨t,fun _ s => (chosen h s).symm,Eq.symm (chosen h ?_)⟩
  intro u v
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,t,flipPair]
end JointExpansions.AN19.D02_02
