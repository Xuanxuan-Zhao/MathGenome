import Mathlib.Analysis.Calculus.Deriv.Inv
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonicMatch
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GInverseMass
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set MeasureTheory Filter
open scoped Topology
namespace A056.Geometry
namespace Harmonic

private abbrev J := Ioo (0 : ℝ) 1
private noncomputable def mass (f : ℝ → ℝ) := ∫ x in Ioi 0, f x

private lemma transport {f : ℝ → ℝ} {A : ℝ} (p : HeightProfile f A) :
    0 < mass f ∧ ∃ a : ℝ → ℝ, MapsTo a J (Ioo 0 A) ∧ a '' J = Ioo 0 A ∧
    (∀ t ∈ J, HasDerivAt a (mass f / f (a t)) t) ∧
    MapsTo (cumulativeMass (Ioo 0 A) f (mass f)) (Ioo 0 A) J ∧
    LeftInvOn a (cumulativeMass (Ioo 0 A) f (mass f)) (Ioo 0 A) := by
  have hi := p.integrable.mono_set (show Ioo 0 A ⊆ Ioi 0 from fun _ h => h.1)
  have e : (∫ x in Ioo 0 A, f x) = mass f := by
    rw [mass, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ A by simp [ae_iff]] with x hx
    by_cases h : A < x
    · simp [indicator, p.above x h]
    · simp [indicator, lt_of_le_of_ne (le_of_not_gt h) hx]
  have hp : 0 < mass f := by
    rw [← e, setIntegral_pos_iff_support_of_nonneg_ae _ hi]
    · exact lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr p.height))
        (measure_mono fun x hx => ⟨(p.positive x hx).ne', hx⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (p.positive x hx).le
  obtain ⟨a,hm,ha,hl,_,_,he,_,hd,_⟩ := inverseMass _ _ _ isOpen_Ioo ordConnected_Ioo
    (nonempty_Ioo.mpr p.height) p.continuous p.positive hi e hp
  exact ⟨hp,a,ha,he,hd,hm,hl⟩

private lemma twoMeans {s t X Y u v : ℝ} (hs : 0 < s) (ht : 0 < t) (hw : s+t=1)
    (hx : 0 < X) (hy : 0 < Y) (hu : 0 < u) (hv : 0 < v) :
    let L := u^s * v^t * (s*(X/u)+t*(Y/v))
    let R := s*X⁻¹+t*Y⁻¹
    1 ≤ L*R ∧ (L*R ≤ 1 → X = Y) := by
  intro L R
  have hL : X^s * Y^t ≤ L := by
    have h := mul_le_mul_of_nonneg_left (Real.geom_mean_le_arith_mean2_weighted hs.le ht.le
      (div_pos hx hu).le (div_pos hy hv).le hw) (show 0 ≤ u^s*v^t by positivity)
    rw [Real.div_rpow hx.le hu.le, Real.div_rpow hy.le hv.le] at h
    convert h using 1
    field_simp
  have hR := Real.geom_mean_le_arith_mean2_weighted hs.le ht.le
    (inv_pos.mpr hx).le (inv_pos.mpr hy).le hw
  have e : X^s * Y^t * ((X⁻¹)^s * (Y⁻¹)^t) = 1 := by
    rw [Real.inv_rpow hx.le, Real.inv_rpow hy.le]
    field_simp
  have h := mul_le_mul_of_nonneg_right hL (show 0 ≤ R by unfold R; positivity)
  constructor
  · rw [← e]
    exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans h
  · intro he
    apply inv_injective
    apply (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hs ht
      (inv_pos.mpr hx).le (inv_pos.mpr hy).le hw).mp
    exact hR.antisymm (le_of_mul_le_mul_left ((h.trans he).trans_eq e.symm) (by positivity))

private lemma scalar {a b F G u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : 0 < F) (hg : 0 < G) (hu : 0 < u) (hv : 0 < v)
    (hw : u^(b/(a+b))*v^(a/(a+b)) ≤ w) :
    let d := 2*(b^2*(F/u)+a^2*(G/v))/(a+b)^2
    let K := 2/(1/F+1/G)
    K ≤ w*d ∧ (w*d ≤ K → F*b = G*a) := by
  intro d K
  have hp := add_pos ha hb
  have h := twoMeans (div_pos hb hp) (div_pos ha hp)
    (by rw [← add_div, add_comm b, div_self hp.ne']) (mul_pos hf hb) (mul_pos hg ha) hu hv
  let z := u^(b/(a+b))*v^(a/(a+b))
  have e : z * (b/(a+b)*(F*b/u)+a/(a+b)*(G*a/v)) *
      (b/(a+b)*(F*b)⁻¹+a/(a+b)*(G*a)⁻¹) = z*d/K := by
    unfold d K
    field_simp
  have hd : z*d ≤ w*d := mul_le_mul_of_nonneg_right hw (by unfold d; positivity)
  have hk : 0 < K := by unfold K; positivity
  constructor
  · apply le_trans _ hd
    exact (one_le_div hk).mp (e ▸ h.1 : 1 ≤ z*d/K)
  · intro he
    apply h.2
    rw [e]
    exact (div_le_one hk).mpr (hd.trans he)

private lemma slope {y q : ℝ → ℝ} {K : ℝ} (hy : MapsTo y J J)
    (hd : ∀ t ∈ J, HasDerivAt y (q t) t) (hb : ∀ t ∈ J, K ≤ q t) :
    K ≤ 1 ∧ (K = 1 → EqOn y id J ∧ ∀ t ∈ J, q t = 1) := by
  let z := fun t => y t - K*t
  have dz (t) (ht : t ∈ J) : HasDerivAt z (q t - K) t := by
    simpa [z, Pi.sub_def] using (hd t ht).sub ((hasDerivAt_id' t).const_mul K)
  have hm : MonotoneOn z J := monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    (fun t ht => (dz t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dz t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by rw [(dz t (interior_subset ht)).deriv]; exact sub_nonneg.mpr (hb _ (interior_subset ht))
  have bounds (t) (ht : t ∈ J) : 0 ≤ z t ∧ z t ≤ 1-K := by
    constructor
    · have lim : Tendsto (fun x : ℝ => 0-K*x) (𝓝[>] 0) (𝓝 (0-K*0)) :=
        (by fun_prop : Continuous (fun x : ℝ => 0-K*x)).continuousWithinAt
      simp only [mul_zero, sub_zero] at lim
      apply le_of_tendsto lim
      filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
      have h : x ∈ J := ⟨hx.1,hx.2.trans ht.2⟩
      exact (sub_le_sub (hy h).1.le le_rfl).trans (hm h ht hx.2.le)
    · have lim : Tendsto (fun x : ℝ => 1-K*x) (𝓝[<] 1) (𝓝 (1-K*1)) :=
        (by fun_prop : Continuous (fun x : ℝ => 1-K*x)).continuousWithinAt
      rw [mul_one] at lim
      apply ge_of_tendsto lim
      filter_upwards [Ioo_mem_nhdsLT ht.2] with x hx
      have h : x ∈ J := ⟨ht.1.trans hx.1,hx.2⟩
      exact (hm ht h hx.1.le).trans (sub_le_sub (hy h).2.le le_rfl)
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (zero_lt_one : (0:ℝ)<1)
  refine ⟨sub_nonneg.mp ((bounds t ht).1.trans (bounds t ht).2), fun hk => ?_⟩
  have he : EqOn y id J := by
    intro x hx
    have h := bounds x hx
    simp [z,hk] at h
    exact le_antisymm h.2 h.1
  refine ⟨he, fun x hx => (hd x hx).unique ?_⟩
  apply (hasDerivAt_id x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu using he hu

private lemma cumulativeDeriv {h : ℝ → ℝ} {D x : ℝ} (p : HeightProfile h D)
    (hx : x ∈ Ioo 0 D) :
    HasDerivAt (cumulativeMass (Ioo 0 D) h (mass h)) (h x / mass h) x := by
  let u := (Ioo 0 D).indicator h
  have hu : Integrable u :=
    (p.integrable.mono_set (show Ioo 0 D ⊆ Ioi 0 from fun _ hy => hy.1)).integrable_indicator
      measurableSet_Ioo
  have hc : ContinuousAt u x :=
    (p.continuous.continuousAt (isOpen_Ioo.mem_nhds hx)).congr (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (indicator_of_mem hy h).symm)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hu.intervalIntegrable (a := x) (b := x)) ⟨univ, univ_mem, hu.integrableOn.aestronglyMeasurable⟩ hc
  have e : u x = h x := indicator_of_mem hx h
  rw [e] at hd
  apply ((hd.const_add (∫ z in Iic x, u z)).div_const (mass h)).congr_of_eventuallyEq
  filter_upwards with y
  change (∫ z in Iic y, u z) / mass h = (_ + (∫ z in x..y, u z)) / mass h
  rw [← intervalIntegral.integral_Iic_sub_Iic hu.integrableOn hu.integrableOn, add_sub_cancel]

private lemma sameProfile {f g a b : ℝ → ℝ} {A B : ℝ}
    (p : HeightProfile f A) (hf : 0 < mass f) (e : mass f = mass g)
    (ia : a '' J = Ioo 0 A) (ib : b '' J = Ioo 0 B)
    (da : ∀ t ∈ J, HasDerivAt a (mass f / f (a t)) t)
    (db : ∀ t ∈ J, HasDerivAt b (mass g / g (b t)) t)
    (hab : EqOn a b J) : A = B ∧ EqOn f g (Ioo 0 A) := by
  have eq : Ioo 0 A = Ioo 0 B := ia.symm.trans ((hab.image_eq).trans ib)
  constructor
  · rcases lt_trichotomy A B with h|h|h
    · have hm : A ∈ Ioo 0 B := ⟨p.height,h⟩
      rw [← eq] at hm
      exact (lt_irrefl _ hm.2).elim
    · exact h
    · obtain ⟨x,hx⟩ := nonempty_Ioo.mpr p.height
      rw [eq] at hx
      have hm : B ∈ Ioo 0 A := ⟨hx.1.trans hx.2,h⟩
      rw [eq] at hm
      exact (lt_irrefl _ hm.2).elim
  · intro x hx
    rw [← ia] at hx
    obtain ⟨t,ht,rfl⟩ := hx
    have ht' : a =ᶠ[𝓝 t] b := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hab hs
    have he := (da t ht).unique ((db t ht).congr_of_eventuallyEq ht')
    rw [← e, ← hab ht, div_eq_mul_inv, div_eq_mul_inv] at he
    exact inv_injective (mul_left_cancel₀ hf.ne' he)

private noncomputable def harmonic (a b : ℝ) := 2*a*b/(a+b)
private noncomputable def speed (a b u v : ℝ) := 2*(b^2*u+a^2*v)/(a+b)^2

private lemma harmonicDeriv {a b : ℝ → ℝ} {t u v : ℝ} (ha : 0 < a t) (hb : 0 < b t)
    (da : HasDerivAt a u t) (db : HasDerivAt b v t) :
    HasDerivAt (fun s => harmonic (a s) (b s)) (speed (a t) (b t) u v) t := by
  convert (((da.const_mul 2).mul db).div (da.add db) (add_pos ha hb).ne') using 1
  · rfl
  simp only [speed, Pi.mul_apply, Pi.add_apply]
  ring

end Harmonic
open Harmonic

theorem harmonicMatch : HarmonicMatchSpec := by
  intro f g h A B D pf pg ph bound
  obtain ⟨hf,a,ma,ia,da,_⟩ := transport pf
  obtain ⟨hg,b,mb,ib,db,_⟩ := transport pg
  obtain ⟨hh,c,_,ic,dc,mc,lc⟩ := transport ph
  let r := fun t => harmonic (a t) (b t)
  let d := fun t => speed (a t) (b t) (mass f / f (a t)) (mass g / g (b t))
  let K := 2 / (1 / mass f + 1 / mass g)
  have mr : MapsTo r J (Ioo 0 D) := by
    intro t ht
    have ha := (ma ht).1
    have hb := (mb ht).1
    have hr : 0 < r t := by unfold r harmonic; positivity
    refine ⟨hr, ?_⟩
    by_contra! hn
    obtain ⟨s,hs,hts⟩ := exists_between ht.2
    have hsj : s ∈ J := ⟨ht.1.trans hs,hts⟩
    have inc : StrictMonoOn r J := by
      have der (x) (hx : x ∈ J) : HasDerivAt r (d x) x :=
        harmonicDeriv (ma hx).1 (mb hx).1 (da x hx) (db x hx)
      apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
        (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      intro x hx
      have hx' : x ∈ J := interior_subset hx
      rw [(der x hx').deriv]
      have := pf.positive _ (ma hx')
      have := pg.positive _ (mb hx')
      have := (ma hx').1
      have := (mb hx').1
      unfold d speed
      positivity
    have e : h (r s) = 0 := ph.above _ (hn.trans_lt (inc ht hsj hs))
    have u := pf.positive _ (ma hsj)
    have v := pg.positive _ (mb hsj)
    exact (not_lt_of_ge ((bound _ (ma hsj) _ (mb hsj)).trans_eq e)) (by positivity)
  let y := cumulativeMass (Ioo 0 D) h (mass h) ∘ r
  let q := fun t => h (r t) * d t / mass h
  have dy (t) (ht : t ∈ J) : HasDerivAt y (q t) t := by
    have dr : HasDerivAt r (d t) t :=
      harmonicDeriv (ma ht).1 (mb ht).1 (da t ht) (db t ht)
    unfold q
    rw [mul_div_right_comm]
    exact (cumulativeDeriv ph (mr ht)).comp t dr
  have est (t) (ht : t ∈ J) : K ≤ h (r t) * d t ∧
      (h (r t) * d t ≤ K → mass f * b t = mass g * a t) :=
    scalar (ma ht).1 (mb ht).1 hf hg (pf.positive _ (ma ht)) (pg.positive _ (mb ht))
      (bound _ (ma ht) _ (mb ht))
  obtain ⟨hle,he⟩ := slope (K := K / mass h) (mc.comp mr) dy
    (fun t ht => div_le_div_of_nonneg_right (est t ht).1 hh.le)
  refine ⟨(div_le_one hh).mp hle, ?_⟩
  change mass f = mass g → mass g = mass h → _
  intro efg egh
  have ek : K = mass h := by
    unfold K
    rw [efg,egh]
    field_simp
    <;> ring
  obtain ⟨ey,eq⟩ := he (by rw [ek,div_self hh.ne'])
  have ab : EqOn a b J := by
    intro t ht
    have htq : h (r t) * d t / mass h = 1 := eq t ht
    have e := (est t ht).2 (by rw [ek]; exact (div_le_one hh).mp htq.le)
    rw [← efg] at e
    exact (mul_left_cancel₀ hf.ne' e).symm
  have ac : EqOn a c J := by
    intro t ht
    have e : c (y t) = r t := lc (mr ht)
    rw [show y t = t from ey ht] at e
    rw [e]
    have ha := (ma ht).1
    unfold r harmonic
    rw [← ab ht]
    field_simp
    <;> ring
  obtain ⟨e1,h1⟩ := sameProfile pf hf efg ia ib da db ab
  obtain ⟨e2,h2⟩ := sameProfile pf hf (efg.trans egh) ia ic da dc ac
  exact ⟨e1,e1.symm.trans e2,h1,h2⟩

end A056.Geometry
