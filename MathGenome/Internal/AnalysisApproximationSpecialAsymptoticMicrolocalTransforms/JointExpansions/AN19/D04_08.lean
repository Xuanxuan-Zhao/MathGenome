import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_08
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D04_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D04_07
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Set
open Complex (I exp)
open scoped RealInnerProductSpace
namespace JointExpansions.AN19.FarField
local notation "X" => E 3
open private A A_apply L testKernel from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FreeInverse

lemma restrictGreen (k : ℂ) (g : X → ℂ) (B : Set X) (hs : ∀ x ∉ B, g x = 0) (x : X) :
    greenIntegral (volume.restrict B) k g x = greenIntegral volume k g x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hs y hy]

lemma localL2 (k : ℂ) (g : X → ℂ) (hg : MemLp g 2 volume)
    (B : Set X) (hm : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hs : ∀ x ∉ B, g x = 0) :
    MemLp (greenIntegral volume k g) 2 (volume.restrict B) := by
  obtain ⟨a,T,_,_,_,hT,_⟩ := outgoingFreeGreen.2.1 B hm hb
  let v := (hg.restrict B).toLp g
  apply (Lp.memLp (T (a k) v)).ae_eq
  filter_upwards [hT k v] with x hx
  rw [hx.2, ← restrictGreen k g B hs]
  exact integral_congr_ae (((hg.restrict B).coeFn_toLp).mono fun y hy =>
    congrArg (greenKernel k (x-y) * ·) hy)

lemma dsupp (i : Fin 3) (f : X → ℂ) : tsupport (D i f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ)) (f := f)
  apply subset_tsupport
  intro he
  exact hx (by simp [D,he])

lemma swap (k : ℂ) (g a φ : X → ℂ) (S : Set X)
    (sg : ∀ x ∉ S, g x = 0) (sa : ∀ x ∉ S, a x = 0)
    (hφ : ∀ y, greenIntegral volume k a y = φ y)
    (hi : Integrable (fun p : X × X => greenKernel k (p.1-p.2) * g p.2 * a p.1)
      ((volume.restrict S).prod (volume.restrict S))) :
    testPairing (greenIntegral volume k g) a = testPairing g φ := by
  have h (x y : X) : greenKernel k (x-y) * g y * a x =
      greenKernel k (y-x) * a x * g y := by
    unfold greenKernel
    rw [norm_sub_rev x y,mul_right_comm]
  unfold testPairing euclideanVolume
  have he := integral_integral_swap (f := fun x y => greenKernel k (x-y) * g y * a x) hi
  simp only [integral_mul_const] at he
  calc
    _ = ∫ x in S, greenIntegral volume k g x * a x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [sa x hx]).symm
    _ = ∫ y in S, ∫ x in S, greenKernel k (x-y) * g y * a x := by
      simp_rw [← restrictGreen k g S sg]
      exact he
    _ = ∫ y in S, g y * φ y := by
      simp_rw [h,integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only; rw [mul_comm (g y),← hφ,← restrictGreen k a S sa]; rfl)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [sg x hx]

lemma product (k : ℂ) (g : X → ℂ) (hg : MemLp g 2 volume)
    (S : Set X) (sm : MeasurableSet S) (sb : Bornology.IsBounded S) :
    Integrable (fun p : X × X => greenKernel k (p.1-p.2) * g p.2)
      ((volume.restrict S).prod (volume.restrict S)) := by
  let μ := (volume : Measure X).restrict S
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr sb.measure_lt_top.ne
  obtain ⟨a,T,_,ha,_⟩ := outgoingFreeGreen.2.1 S sm sb
  have hk : MemLp (fun p : X × X => greenKernel k (p.1-p.2)) 2 (μ.prod μ) :=
    (Lp.memLp (a k)).ae_eq (ha k)
  have hprod : Integrable (fun p : X × X => greenKernel k (p.1-p.2) * g p.2)
      (μ.prod μ) := hk.integrable_mul ((hg.restrict S).comp_snd μ)
  exact hprod
lemma equation (k : ℂ) (g : X → ℂ) (hg : MemLp g 2 volume)
    (B : Set X) (hm : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hs : ∀ x ∉ B, g x = 0) (φ : SchwartzTests 3) (hp : HasCompactSupport ⇑φ) :
    testPairing (greenIntegral volume k g)
      (fun x => (∑ i : Fin 3, D i (D i φ) x) - k^2 * φ x) = testPairing g φ := by
  let S := B ∪ tsupport ⇑φ
  have sm : MeasurableSet S := hm.union hp.measurableSet
  have sb : Bornology.IsBounded S := hb.union hp.isBounded
  have sg (x) (h : x ∉ S) := hs x (fun hx => h (.inl hx))
  have sa (x) (h : x ∉ S) : A k φ x = 0 := by
    have hn : x ∉ tsupport ⇑φ := fun hx => h (.inr hx)
    have hd (i : Fin 3) : D i (D i φ) x = 0 := by
      by_contra hh
      exact hn (dsupp i φ (dsupp i _ (subset_tsupport _ hh)))
    simp [A_apply,hd,image_eq_zero_of_notMem_tsupport hn]
  have hi : Integrable (fun p : X × X => greenKernel k (p.1-p.2) * g p.2 * A k φ p.1) ((volume.restrict S).prod (volume.restrict S)) := by
    obtain ⟨C,_,hC⟩ := (A k φ).decay 0 0
    refine (product k g hg S sm sb).mul_bdd (c := C) (g := fun p : X × X => A k φ p.1) ?_ ?_
    · exact ((A k φ).continuous.comp continuous_fst).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by simpa using hC p.1
  simp_rw [← A_apply]
  refine swap k g (A k φ) φ S sg sa ?_ hi
  intro y
  refine Eq.trans ?_ (testKernel k φ hp y)
  exact integral_congr_ae (((A k φ).coeFn_toLp 2 volume).symm.mono fun x hx =>
    congrArg (greenKernel k (y-x) * ·) hx)

def wave (k d : ℝ) := exp (I * k * d)
def G (k d : ℝ) := wave k d / (4 * Real.pi * (d : ℂ))
def J (k d q : ℝ) := G k d * (I * k * ((q : ℂ) / d) - (q : ℂ) / d / d)

lemma wave_norm (k d : ℝ) : ‖wave k d‖ = 1 := by
  simp [wave,Complex.norm_exp]

lemma wave_diff (k d q : ℝ) (hk : 0 < k) :
    ‖wave k d - wave k q‖ ≤ k * |d-q| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := k * (d-q))
  rw [show wave k d - wave k q =
      (exp (I * ↑(k * (d-q))) - 1) * wave k q by
        unfold wave
        rw [sub_mul,one_mul,← Complex.exp_add]
        push_cast
        ring_nf, norm_mul,wave_norm,mul_one]
  simpa [Real.norm_eq_abs,abs_mul,abs_of_pos hk] using h

lemma geometry {w y : X} {r R : ℝ} (hw : ‖w‖ = 1) (hy : ‖y‖ ≤ R)
    (hr : 2*R+2 < r) :
    let d := ‖r • w - y‖
    let q := r - ⟪w,y⟫
    r/2 ≤ d ∧ |d-r| ≤ R ∧ 0 ≤ q ∧ q ≤ d ∧ |d-q| ≤ R^2/r := by
  have hR := (norm_nonneg y).trans hy
  have rp : 0 < r := by linarith
  have hw' : ‖r • w‖ = r := by simp [norm_smul,hw,abs_of_pos rp]
  have h1 := norm_sub_norm_le (r • w) y
  rw [hw'] at h1
  have h2 := norm_sub_le (r • w) y
  rw [hw'] at h2
  have hi := abs_real_inner_le_norm w y
  rw [hw,one_mul] at hi
  have h3 := norm_sub_sq_real (r • w) y
  rw [hw', real_inner_smul_left] at h3
  have hi' := sq_le_sq.mpr (show |⟪w,y⟫| ≤ |‖y‖| by simpa using hi)
  have hq : 0 ≤ r - ⟪w,y⟫ := by linarith [le_abs_self ⟪w,y⟫]
  have hd : r - ⟪w,y⟫ ≤ ‖r • w - y‖ := by nlinarith [norm_nonneg (r • w - y)]
  refine ⟨by linarith, abs_le.mpr ⟨by linarith,by linarith⟩,hq,hd,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hd),le_div_iff₀ rp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ ‖r • w - y‖ + (r - ⟪w,y⟫) - r by linarith [le_abs_self ⟪w,y⟫]),
    pow_le_pow_left₀ (norm_nonneg y) hy 2]

lemma G_le {d : ℝ} (hd : 0 < d) (k : ℝ) : ‖G k d‖ ≤ 1/d := by
  rw [G,norm_div,wave_norm,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs, abs_of_pos hd,abs_of_pos Real.pi_pos]
  rw [Complex.norm_ofNat]
  gcongr
  nlinarith [Real.pi_gt_three]

lemma G_diff {d q r k R : ℝ} (hk : 0 < k) (hr : 0 < r) (hd : r/2 ≤ d)
    (h1 : |d-r| ≤ R) (h2 : |d-q| ≤ R^2/r) :
    ‖G k d - wave k q / (4 * Real.pi * (r : ℂ))‖ ≤ (2*R+k*R^2)/r^2 := by
  have dp : 0 < d := by linarith
  have rp : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have dp' : (d : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show G k d - wave k q / (4 * Real.pi * (r : ℂ)) =
      G k d * (↑(r-d) / (r : ℂ)) + (wave k d - wave k q) / (4 * Real.pi * (r : ℂ)) by
        unfold G
        push_cast
        field_simp
        ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    Complex.norm_real, Real.norm_eq_abs,abs_of_pos hr,norm_div,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Complex.norm_ofNat]
  have h3 : 1/d ≤ 2/r := by rw [div_le_div_iff₀ dp hr]; linarith
  have hR := (abs_nonneg _).trans h1
  calc
    _ ≤ 2/r * (R/r) + (k*(R^2/r))/r := by
      gcongr
      · exact (G_le dp k).trans h3
      · exact (wave_diff k d q hk).trans (by gcongr)
      · nlinarith [Real.pi_gt_three]
    _ = _ := by ring

lemma J_diff {d q r k R : ℝ} (hk : 0 < k) (hr : 1 ≤ r) (hd : r/2 ≤ d)
    (hq : 0 ≤ q) (hqd : q ≤ d) (h2 : |d-q| ≤ R^2/r) :
    ‖J k d q - I*k*G k d‖ ≤ (4*(k*R^2+1))/r^2 := by
  have dp : 0 < d := by linarith
  have rp : 0 < r := by linarith
  have dp' : (d : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  rw [show J k d q - I*k*G k d =
      G k d * (I*k*(↑(q-d)/(d : ℂ)) - (q : ℂ)/d/d) by
        unfold J
        push_cast
        field_simp
        ring, norm_mul]
  have h3 : 1/d ≤ 2/r := by rw [div_le_div_iff₀ dp rp]; linarith
  have h4 : |q-d| ≤ R^2 := by rw [abs_sub_comm]; exact h2.trans (div_le_self (sq_nonneg _) hr)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  simp only [norm_mul,norm_div,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hk,abs_of_pos dp,abs_of_nonneg hq]
  calc
    _ ≤ (2/r)*(k*(R^2*(2/r))+1*(2/r)) := by
      rw [div_eq_mul_one_div |q-d|,div_eq_mul_one_div (q/d)]
      have hh : q/d ≤ 1 := (div_le_one dp).mpr hqd
      have hh' := (G_le dp k).trans h3
      gcongr
    _ = _ := by ring

lemma derivG {w y : X} {r : ℝ} (hw : ‖w‖ = 1) (hd : 0 < ‖r • w - y‖) (k : ℝ) :
    HasDerivAt (fun t : ℝ => G k ‖t • w - y‖) (J k ‖r • w - y‖ (r - ⟪w,y⟫)) r := by
  have h : HasDerivAt (fun t : ℝ => t • w - y) w r := by
    simpa using ((hasDerivAt_id' r).smul_const w).sub_const y
  have h' := h.norm_sq.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _), inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hw,one_pow,mul_one,real_inner_comm w y] at h'
  have hc := h'.ofReal_comp
  have hn : (‖r • w - y‖ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hh := ((hc.const_mul (I*k)).cexp).div (hc.const_mul (4 * (Real.pi : ℂ)))
    (by simp [hn,Real.pi_ne_zero])
  convert hh using 1 <;> try rfl
  unfold J G wave
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma integrateError {a b g : X → ℂ} {C r : ℝ} (hg : Integrable g volume)
    (ha : Integrable (fun y => a y * g y) volume)
    (hb : Integrable (fun y => b y * g y) volume)
    (h : ∀ y, g y ≠ 0 → ‖a y - b y‖ ≤ C/r^2) :
    ‖(∫ y, a y * g y) - ∫ y, b y * g y‖ ≤ C * (∫ y, ‖g y‖) / r^2 := by
  rw [← integral_sub ha hb, mul_div_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [← sub_mul,norm_mul]
  by_cases hy : g y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _)

lemma phase (k r a : ℝ) : G k r * exp (-I*k*a) =
    wave k (r-a) / (4 * Real.pi * (r : ℂ)) := by
  unfold G wave
  rw [div_mul_eq_mul_div,← Complex.exp_add]
  push_cast
  ring_nf

lemma exterior {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    (g : X → ℂ) (hg : Integrable g volume) (hs : ∀ y, g y ≠ 0 → ‖y‖ ≤ R)
    (w : X) (hw : ‖w‖ = 1) (r : ℝ) (hr : 2*R+2 < r) :
    Integrable (fun y => G k ‖r • w - y‖ * g y) volume ∧
    Integrable (fun y => J k ‖r • w - y‖ (r-⟪w,y⟫) * g y) volume ∧
    HasDerivAt (fun t : ℝ => greenIntegral volume k g (t • w))
      (∫ y, J k ‖r • w - y‖ (r-⟪w,y⟫) * g y) r := by
  let a (t : ℝ) (y : X) := G k ‖t • w - y‖
  let b (t : ℝ) (y : X) := J k ‖t • w - y‖ (t-⟪w,y⟫)
  have ma (t : ℝ) : Measurable (a t) := by unfold a G wave; fun_prop
  have mb (t : ℝ) : Measurable (b t) := by unfold b J G wave; fun_prop
  have ha (t : ℝ) (ht : 2*R+2 < t) (y) (hy : g y ≠ 0) : ‖a t y‖ ≤ 1 := by
    have hd := (geometry hw (hs y hy) ht).1
    exact (G_le (by linarith : 0 < ‖t • w - y‖) k).trans ((div_le_one (by linarith)).mpr (by linarith))
  have hi : Integrable (fun y => a r y * g y) volume := by
    refine hg.norm.mono' ((ma r).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : g y = 0
    · simp [hy]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha r hr y hy)
  refine ⟨hi,?_⟩
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => a t y * g y) (F' := fun t y => b t y * g y)
    (bound := fun y => (4*(k*R^2+1)+k)*‖g y‖) (Ioi_mem_nhds hr)
    (Eventually.of_forall fun t => (ma t).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    hi ((mb r).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    (hg.norm.const_mul _) ?_
  · refine Eventually.of_forall fun y t ht => ?_
    by_cases hy : g y = 0
    · simp [hy]
    change 2*R+2 < t at ht
    obtain ⟨hd,_,hq,hqd,h2⟩ := geometry hw (hs y hy) ht
    have hJ : ‖b t y - I*k*a t y‖ ≤ 4*(k*R^2+1) :=
      (J_diff hk (by linarith : 1 ≤ t) hd hq hqd h2).trans
        (div_le_self (by positivity) (by nlinarith))
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := norm_sub_norm_le (b t y) (I*k*a t y)
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk] at h
    linarith [mul_le_mul_of_nonneg_left (ha t ht y hy) hk.le]
  · refine Eventually.of_forall fun y t ht => ?_
    by_cases hy : g y = 0
    · simp [hy,hasDerivAt_const]
    change 2*R+2 < t at ht
    have hd := (geometry hw (hs y hy) ht).1
    exact (derivG hw (by linarith : 0 < ‖t • w - y‖) k).mul_const (g y)

lemma asymptotics {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    (g : X → ℂ) (hg : Integrable g volume) (hs : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) :
    let u := greenIntegral volume k g
    ∃ C R : ℝ, ∀ r : ℝ, R < r → ∀ w : X, ‖w‖ = 1 →
      ‖u (r • w) - G k r * (∫ y, exp (-I*k*(⟪w,y⟫ : ℂ)) * g y)‖ ≤ C / r^2 ∧
      ∃ d : ℂ, HasDerivAt (fun t : ℝ => u (t • w)) d r ∧
        ‖d - I * k * u (r • w)‖ ≤ C / r^2 := by
  let C := max (2*R+k*R^2) (4*(k*R^2+1))
  refine ⟨C * (∫ y, ‖g y‖),2*R+2,?_⟩
  intro r hr w hw
  obtain ⟨ha,hb,hd⟩ := exterior hk hR g hg hs w hw r hr
  let e (y : X) := exp (-I*k*(⟪w,y⟫ : ℂ))
  have he : Integrable (fun y => e y * g y) volume := by
    apply hg.bdd_mul (c := 1) (by unfold e; fun_prop)
    exact Eventually.of_forall fun y => by simp [e,Complex.norm_exp]
  constructor
  · have hi : Integrable (fun y => G k r * e y * g y) volume := by
      simpa only [mul_assoc] using he.const_mul (G k r)
    have h := integrateError (a := fun y => G k ‖r • w - y‖) (b := fun y => G k r * e y)
      (C := C) (r := r) hg ha hi (fun y hy => by
        obtain ⟨hd',h1,_,_,h2⟩ := geometry hw (hs y hy) hr
        unfold e
        rw [phase]
        exact (G_diff hk (by linarith : 0 < r) hd' h1 h2).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    simp_rw [mul_assoc (G k r),integral_const_mul] at h
    exact h
  · refine ⟨_,hd,?_⟩
    have hi : Integrable (fun y => I*k*G k ‖r • w - y‖ * g y) volume := by
      simpa only [mul_assoc] using ha.const_mul (I*k)
    have h := integrateError (a := fun y => J k ‖r • w - y‖ (r-⟪w,y⟫))
      (b := fun y => I*k*G k ‖r • w - y‖) (C := C) (r := r) hg hb hi (fun y hy => by
        obtain ⟨hd',_,hq,hqd,h2⟩ := geometry hw (hs y hy) hr
        exact (J_diff hk (by linarith : 1 ≤ r) hd' hq hqd h2).trans
          (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    simp_rw [mul_assoc (I*k),integral_const_mul] at h
    exact h

end JointExpansions.AN19.FarField
namespace JointExpansions.AN19
open FarField

theorem farField : Expected.farField := by
  intro k hk B hm hb V _ _ hv K M hK hM hu f hf
  let F : restrictedL2 B := ((Lp.memLp f).restrict B).toLp _
  have hF : ⇑F =ᵐ[volume.restrict B] ⇑f := ((Lp.memLp f).restrict B).coeFn_toLp
  let b := Ring.inverse (1 + K * M) (K F)
  have he : (1 + K * M) b = K F := by
    change ((1 + K * M) * Ring.inverse (1 + K * M)) (K F) = _
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  let v := F - M b
  have hkv : K v = b := by
    rw [show v = F - M b from rfl,map_sub,sub_eq_iff_eq_add]
    exact he.symm
  let g := B.indicator (⇑v)
  have sg (x) (hx : x ∉ B) : g x = 0 := indicator_of_notMem hx _
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (Lp.memLp v)
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : Integrable g volume :=
    (integrable_indicator_iff hm).mpr ((Lp.memLp v).integrable (by norm_num))
  let u := greenIntegral volume k g
  have ha : ⇑b =ᵐ[volume.restrict B] u := by
    filter_upwards [hK v] with x hx
    rw [← hkv,hx.2,← show greenIntegral (volume.restrict B) k g x = u x from restrictGreen k g B sg x]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm] with y hy
    simp [g,hy]
  refine ⟨b,u,g,he,ha,?_,hi,sg,rfl,?_,equation k g hg B hm hb sg,?_⟩
  · filter_upwards [hf,hv,(ae_restrict_iff' hm).mp ha,(ae_restrict_iff' hm).mp hF,
      (ae_restrict_iff' hm).mp (hM b),(ae_restrict_iff' hm).mp (Lp.coeFn_sub F (M b))]
      with x h1 h2 h3 h4 h5 h6
    by_cases hx : x ∈ B
    · simp only [g,v,indicator_of_mem hx,h6 hx,Pi.sub_apply,h4 hx,h5 hx,h3 hx]
    · simp [sg x hx,h1 hx,h2 hx]
  · intro S sm sb
    exact (localL2 k g hg (B ∪ S) (hm.union sm) (hb.union sb)
      (fun x hx => sg x (fun h => hx (.inl h)))).mono_measure
        (Measure.restrict_mono subset_union_right le_rfl)
  · obtain ⟨R,hR⟩ := hb.subset_closedBall 0
    apply asymptotics hk (abs_nonneg R) g hi
    intro y hy
    have h := hR (show y ∈ B by by_contra hh; exact hy (sg y hh))
    exact (show ‖y‖ ≤ R by simpa [Metric.mem_closedBall] using h).trans (le_abs_self _)

end JointExpansions.AN19
