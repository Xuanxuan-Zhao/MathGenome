import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GaussNonresonant
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS_BASES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS_EULER
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ParameterIdentity

noncomputable section
open Complex Set Filter Topology Metric
namespace JointExpansions.AN14
namespace Connection

def D : Set ℂ := {z | ‖1-z‖ < 1 ∧ 1-z ∈ slitPlane}

lemma op : IsOpen D :=
  (isOpen_lt (show Continuous (fun z : ℂ => ‖1-z‖) by fun_prop) (continuous_const (y := (1:ℝ)))).inter
    (isOpen_slitPlane.preimage (show Continuous (fun z : ℂ => 1-z) by fun_prop))

lemma conn : IsConnected D := by
  let x : ℝ := 1/2
  have hx : 0 < x := by norm_num [x]
  have m : (x : ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.le]
    norm_num [x]
  have hs := ((convex_ball (0:ℂ) 1).starConvex m).inter (starConvex_ofReal_slitPlane hx)
  have h := (hs.isPathConnected ⟨m,ofReal_mem_slitPlane.mpr hx⟩).isConnected
  have e : D = (fun w : ℂ => 1-w) '' (ball (0:ℂ) 1 ∩ slitPlane) := by
    ext z
    constructor
    · exact fun hz => ⟨1-z,⟨by simpa using hz.1,hz.2⟩,sub_sub_cancel _ _⟩
    rintro ⟨w,⟨hw,hs'⟩,rfl⟩
    simpa [D] using And.intro (show ‖w‖ < 1 by simpa using hw) hs'
  rw [e]
  exact h.image _ (by fun_prop)

def G (a b d z : ℂ) := gaussF a b (1-d) (1-z)
def H (a b c d z : ℂ) := principalPower (1-z) d * gaussF (c-a) (c-b) (1+d) (1-z)
def A (a b c d : ℂ) := Gamma c * Gamma d / (Gamma (c-a) * Gamma (c-b))
def Rep (a b c d : ℂ) (p : ℂ × ℂ) :=
  EqOn (gaussF a b c) (fun z => p.1 * G a b d z + p.2 * H a b c d z) D

variable {a b c d : ℂ}
def NR (d : ℂ) := ∀ n : ℤ, d ≠ n

lemma unique (hc : allowed c) (hd : NR d) (e : c-a-b = d) : ∃! p, Rep a b c d p := by
  subst d
  exact (gaussBasisOne a b c hd).2 D (Subset.refl _) op conn _
    (fun z hz => (gaussF_solution a b c hc z hz.2).1)
    (fun z hz => (gaussF_solution a b c hc z hz.2).2)

lemma shifts (hd : NR d) : allowed (1-d) ∧ allowed (1+d) := by
  constructor
  · intro n e
    apply hd (1+n)
    push_cast
    linear_combination -e
  · intro n e
    apply hd (-1-n)
    push_cast
    linear_combination e

lemma limitF (a b : ℂ) (hc : allowed c) :
    Tendsto (fun x : ℝ => gaussF a b c (1-x)) (𝓝[<] 1) (𝓝 1) := by
  have h := (gaussF_solution a b c hc 0 (by simp [gaussDomain])).1.continuousAt
  have t : Tendsto (fun x : ℝ => (1:ℂ)-x) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℂ))).sub
      ((continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ))))
  simpa only [(gaussF_origin a b c hc).1, Function.comp_def] using h.tendsto.comp t

lemma positive (hc : allowed c) (hd : NR d) (e : c-a-b = d) (hp : 0 < d.re)
    {p : ℂ × ℂ} (r : Rep a b c d p) : p.1 = A a b c d := by
  have t : Tendsto (fun x : ℝ => (1:ℂ)-x) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℂ))).sub
      ((continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ))))
  have pow := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl le_rfl) hp).tendsto.comp t
  rw [zero_cpow (show d ≠ 0 by simpa using hd 0)] at pow
  have lim := ((limitF a b (shifts hd).1).const_mul p.1).add
    ((pow.mul (limitF (c-a) (c-b) (shifts hd).2)).const_mul p.2)
  simp only [mul_one,mul_zero,add_zero,Function.comp_def] at lim
  obtain ⟨_,_,l,v⟩ := gaussEndpoint a b c hc (e.symm ▸ hp)
  rw [v,e] at l
  refine tendsto_nhds_unique (lim.congr' ?_) l
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
  have m : (x:ℂ) ∈ D := by
    change x < 1 at hx
    change 0 < x at hx'
    unfold D
    simp only [mem_ofPred_eq, ← ofReal_one, ← ofReal_sub,ofReal_mem_slitPlane,
      Complex.norm_of_nonneg (sub_nonneg.mpr hx.le)]
    constructor <;> linarith
  simpa only [G,H,cpow_def_of_ne_zero (slitPlane_ne_zero m.2),principalPower] using (r m).symm

-- Continue the cross product of two evaluations, avoiding any division by a solution.
def R (b c z d : ℂ) :=
  gaussF (c-b-d) b c z - A (c-b-d) b c d * G (c-b-d) b d z
def T (b c z d : ℂ) := H (c-b-d) b c d z

lemma diffF {u v t : ℂ → ℂ} (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (ht : Differentiable ℂ t) (h : allowed (t d)) {z : ℂ} (hz : z ∈ gaussDomain) :
    DifferentiableAt ℂ (fun x => gaussF (u x) (v x) (t x) z) d :=
  (gaussF_continuation.1 (u d,v d,t d) h z hz).comp d
    (show DifferentiableAt ℂ (fun x => ((u x,v x,t x),z)) d by fun_prop)

lemma diff (b : ℂ) (hc : allowed c) (hd : NR d) {z : ℂ} (hz : z ∈ D) :
    DifferentiableAt ℂ (R b c z) d ∧ DifferentiableAt ℂ (T b c z) d := by
  have ha : allowed d := by
    intro n
    simpa using hd (-↑n)
  have da : DifferentiableAt ℂ (fun x => A (c-b-x) b c x) d := by
    unfold A
    simp only [div_eq_mul_inv,mul_inv_rev]
    exact ((differentiableAt_Gamma d ha).const_mul _).mul
      (((differentiable_one_div_Gamma.comp
        (show Differentiable ℂ (fun x : ℂ => c-(c-b-x)) by fun_prop)) d).const_mul _)
  have h : 1-z ∈ gaussDomain := Frobenius.cut hz.1
  constructor
  · unfold R G
    exact (diffF (by fun_prop) (by fun_prop) (by fun_prop) hc hz.2).sub
      (da.mul (diffF (by fun_prop) (by fun_prop) (by fun_prop) (shifts hd).1 h))
  · unfold T H
    exact (show DifferentiableAt ℂ (fun x => principalPower (1-z) x) d by
      unfold principalPower; fun_prop).mul
      (diffF (by fun_prop) (by fun_prop) (by fun_prop) (shifts hd).2 h)

def U := (range ((↑) : ℤ → ℂ))ᶜ

lemma nr_iff : d ∈ U ↔ NR d := by simp [U,NR,eq_comm]

lemma cross (b : ℂ) (hc : allowed c) (hd : NR d) {z v : ℂ} (hz : z ∈ D) (hv : v ∈ D) :
    R b c z d * T b c v d = R b c v d * T b c z d := by
  have an (x y : ℂ) (hx : x ∈ D) (hy : y ∈ D) :
      AnalyticOnNhd ℂ (fun t => R b c x t * T b c y t) U := by
    apply DifferentiableOn.analyticOnNhd _ isClosed_range_intCast.isOpen_compl
    intro t ht
    exact ((diff b hc (nr_iff.mp ht) hx).1.mul (diff b hc (nr_iff.mp ht) hy).2).differentiableWithinAt
  have con : IsConnected U :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp) (countable_range _)
  have h0 : 1+I ∈ U := by
    apply nr_iff.mpr
    intro n e
    simpa using congrArg Complex.im e
  refine (an z v hz hv).eqOn_of_preconnected_of_eventuallyEq (an v z hv hz)
    con.isPreconnected h0 ?_ (nr_iff.mpr hd)
  filter_upwards [isClosed_range_intCast.isOpen_compl.mem_nhds h0,
    (isOpen_re_gt 0).mem_nhds (show 0 < (1+I).re by simp)] with t ht hp
  have e : c-(c-b-t)-b = t := by ring
  obtain ⟨p,r,_⟩ := unique hc (nr_iff.mp ht) e
  have f (x : ℂ) (hx : x ∈ D) : R b c x t = p.2 * T b c x t := by
    unfold R T
    rw [r hx, positive hc (nr_iff.mp ht) e hp r, add_sub_cancel_left]
  rw [f z hz,f v hv]
  ring

lemma first (hc : allowed c) (hd : NR d) (e : c-a-b = d) :
    ∃ B : ℂ, Rep a b c d (A a b c d,B) := by
  obtain ⟨p,r,u⟩ := unique hc hd e
  have ex : ∃ v ∈ D, H a b c d v ≠ 0 := by
    by_contra! h
    have q : Rep a b c d (p.1,p.2+1) := by
      intro z hz
      simp only [r hz,h z hz,mul_zero,add_zero]
    have bad := congrArg Prod.snd (u _ q)
    simpa using bad
  obtain ⟨v,hv,hn⟩ := ex
  refine ⟨(gaussF a b c v - A a b c d * G a b d v) / H a b c d v, ?_⟩
  intro z hz
  have k := cross b hc hd hz hv
  unfold R T at k
  rw [show c-b-d = a by linear_combination e] at k
  dsimp only
  rw [← sub_eq_iff_eq_add',div_mul_eq_mul_div,eq_div_iff hn]
  exact k

lemma second (hc : allowed c) (hd : NR d) (e : c-a-b = d) :
    ∃ B : ℂ, Rep a b c d (B,Gamma c * Gamma (-d) / (Gamma a * Gamma b)) := by
  have hn : NR (-d) := by
    intro n en
    apply hd (-n)
    rw [Int.cast_neg,← en,neg_neg]
  obtain ⟨B,h⟩ := first hc hn (show c-(c-a)-(c-b) = -d by linear_combination -e)
  refine ⟨B,?_⟩
  intro z hz
  have r := h hz
  unfold A G H principalPower at r
  simp only [sub_sub_cancel,sub_neg_eq_add,← sub_eq_add_neg,mul_neg,exp_neg] at r
  dsimp only [G,H,principalPower]
  rw [gaussF_eulerTransform a b c hc z hz.2,e,cpow_def_of_ne_zero (slitPlane_ne_zero hz.2) d,r]
  have ne := exp_ne_zero (log (1-z) * d)
  field_simp
  <;> ring

end Connection
open Connection

theorem gaussConnection : Specs.gaussConnection := by
  intro a b c hc hd w hw hs
  obtain ⟨B,h⟩ := first hc hd (show c-a-b = c-a-b by rfl)
  obtain ⟨C,k⟩ := second hc hd (show c-a-b = c-a-b by rfl)
  have eq := (unique hc hd (show c-a-b = c-a-b by rfl)).unique h k
  have m : 1-w ∈ D := by simpa [D] using And.intro hw hs
  have ev := h m
  dsimp only at ev
  rw [show B = _ from congrArg Prod.snd eq] at ev
  simpa only [G,H,A,sub_sub_cancel,gaussConnectionSum] using ev

theorem gaussConnection_removable : Specs.gaussConnection_removable := by
  intro a b c hc _ w hw hs
  have m : 1-w ∈ gaussDomain := by simpa [gaussDomain] using hs
  have ev : ∀ᶠ q : GaussParam in 𝓝 (a,b,c), allowed q.2.2 := by
    have cont : Continuous (fun q : GaussParam => (Gamma q.2.2)⁻¹) :=
      differentiable_one_div_Gamma.continuous.comp (by fun_prop)
    filter_upwards [cont.continuousAt.eventually_ne (inv_ne_zero (Gamma_ne_zero hc))] with q h
    intro n e
    simp [e,Gamma_neg_nat_eq_zero] at h
  constructor
  · filter_upwards [ev] with q h
    exact (gaussF_continuation.1 q h (1-w) m).comp q
      (show DifferentiableAt ℂ (fun p : GaussParam => (p,1-w)) q by fun_prop)
  · filter_upwards [ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q h hn
    exact (gaussConnection _ _ _ h hn w hw hs).symm

end JointExpansions.AN14
