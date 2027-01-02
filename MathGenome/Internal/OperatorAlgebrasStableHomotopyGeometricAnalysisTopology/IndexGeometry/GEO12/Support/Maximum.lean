import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Maximum
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Filter Topology Real
namespace IndexGeometry.GEO12.Parabolic

variable {X : Type} [TopologicalSpace X] {x : X}

private lemma second {f : ℝ → ℝ} (hm : IsLocalMin f 0) (hf : ContinuousAt f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! h
  have hm' := isLocalMax_of_deriv_deriv_neg h hm.deriv_eq_zero hf
  have he : f =ᶠ[𝓝 0] fun _ => f 0 :=
    (hm.and hm').mono fun _ hz => le_antisymm hz.2 hz.1
  rw [he.deriv.deriv_eq] at h
  simp at h

lemma atMinimum {D : Directions X x} {f : X → ℝ} (hf : Regular D f)
    (hm : IsLocalMin f x) : 0 ≤ L D f := by
  unfold L
  have h0 : IsLocalMin f (D.drift 0) := by rw [D.start]; exact hm
  rw [(h0.comp_continuous D.continuous).deriv_eq_zero, zero_add]
  exact Finset.sum_nonneg fun i _ =>
    second (IsLocalMin.comp_continuous (by rw [D.base]; exact hm) (D.cont i)) ((hf.2 i).1.self_of_nhds.continuousAt)

theorem comparison : comparisonSpec := by
  intro X inst K a b C A c u hK hu hi hp r hr y hy
  by_contra! h
  let w : ℝ → ℝ := fun t => exp (-(C+1)*t)
  have hw : Continuous w := by unfold w; fun_prop
  have pos (t : ℝ) : 0 < w t := exp_pos _
  obtain ⟨⟨t,x⟩, ⟨ht,hx⟩, hmin⟩ := (isCompact_Icc.prod hK).exists_isMinOn
    ⟨(r,y),hr,hy⟩ ((hw.comp continuous_fst).continuousOn.mul hu)
  have H (s : ℝ) (hs : s ∈ Icc a b) (z : X) (hz : z ∈ K) :
      w t * u t x ≤ w s * u s z := hmin (a := (s,z)) ⟨hs,hz⟩
  have hn : u t x < 0 := neg_of_mul_neg_right
    ((H r hr y hy).trans_lt (mul_neg_of_pos_of_neg (pos r) h)) (pos t).le
  have hat : a < t := ht.1.lt_of_ne (by rintro rfl; exact hn.not_ge (hi x hx))
  obtain ⟨hk,hc,hreg,d,hd,hl⟩ := hp t ⟨hat,ht.2⟩ x hx hn
  have hL : 0 ≤ L (A t x) (u t) := by
    apply atMinimum hreg
    filter_upwards [hk] with z hz
    exact le_of_mul_le_mul_left (H t ht z hz) (pos t)
  have dw : HasDerivAt w (w t * (-(C+1))) t := by
    simpa [w] using ((hasDerivAt_id' t).const_mul (-(C+1))).exp
  have ds := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp
    (dw.hasDerivWithinAt.mul hd)
  have ht' : w t * (-(C+1)) * u t x + w t * d ≤ 0 := by
    apply le_of_tendsto ds
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hat)]
      with s (hs : s < t) (ha : a < s)
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
      (H s ⟨ha.le,hs.le.trans ht.2⟩ x hx)) (sub_nonpos.mpr hs.le)
  have hh : 0 < d - (C+1)*u t x := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) hn.le]
  linarith [mul_pos (pos t) hh]

private lemma lower [CompactSpace X] {u d : ℝ → X → ℝ} {t b k m : ℝ} (ht : t < b)
    (hu : ContinuousOn (Function.uncurry u) (Icc t b ×ˢ univ))
    (hd : ContinuousOn (Function.uncurry d) (Icc t b ×ˢ univ))
    (h : ∀ s ∈ Ioo t b, ∀ x, HasDerivAt (fun r => u r x) (d s x) s)
    (hm : ∀ x, m ≤ u t x) (hk : ∀ x, u t x = m → k < d t x) :
    ∀ᶠ s in 𝓝[>] t, ∀ x, m + k * (s-t) ≤ u s x := by
  let P := fun (p : ℝ × ℝ) (x : X) =>
    p.1 ∈ Icc t b → p.2 ∈ Icc t b → m + k * (p.1-t) < u p.1 x ∨ k < d p.2 x
  have H : ∀ᶠ p in 𝓝 (t,t), ∀ x ∈ (univ : Set X), P p x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    let S := (Icc t b ×ˢ Icc t b) ×ˢ (univ : Set X)
    have hx : ((t,t),x) ∈ S := ⟨⟨left_mem_Icc.mpr ht.le,left_mem_Icc.mpr ht.le⟩,trivial⟩
    have hh : ∀ᶠ z in 𝓝[S] ((t,t),x), m + k * (z.1.1-t) < u z.1.1 z.2 ∨ k < d z.1.2 z.2 := by
      rcases (hm x).eq_or_lt with he|he
      · have hd' : ContinuousOn (fun z : (ℝ × ℝ) × X => d z.1.2 z.2) S :=
          hd.comp (s := S) (f := fun z : (ℝ × ℝ) × X => (z.1.2,z.2)) (by fun_prop) fun _ hz => ⟨hz.1.2,trivial⟩
        exact ((hd' _ hx).eventually (lt_mem_nhds (hk x he.symm))).mono fun _ hz => Or.inr hz
      · have hu' : ContinuousOn (fun z : (ℝ × ℝ) × X => u z.1.1 z.2) S :=
          hu.comp (s := S) (f := fun z : (ℝ × ℝ) × X => (z.1.1,z.2)) (by fun_prop) fun _ hz => ⟨hz.1.1,trivial⟩
        have hf : Continuous (fun z : (ℝ × ℝ) × X => m + k * (z.1.1-t)) := by fun_prop
        exact (hf.continuousWithinAt.eventually_lt (hu' _ hx) (by simpa using he)).mono
          fun _ hz => Or.inl hz
    rw [eventually_nhdsWithin_iff] at hh
    exact hh.mono fun z hz hs hr => hz ⟨⟨hs,hr⟩,trivial⟩
  obtain ⟨δ,hδ,hP⟩ := Metric.eventually_nhds_iff.mp H
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s (hs : t < s)
      (hb : s < b) (hδs : dist s t < δ)
  intro x
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun r => u r x) (fun r => d r x) hs
    (hu.comp (f := fun r => (r,x)) (by fun_prop) fun _ hz => ⟨⟨hz.1,hz.2.trans hb.le⟩,trivial⟩)
    (fun r hr => h r ⟨hr.1,hr.2.trans hb⟩ x)
  have hδr : dist r t < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs)] at hδs
    linarith [hr.2]
  rcases hP (y := (s,r)) (by rw [Prod.dist_eq]; exact max_lt hδs hδr) x trivial
    ⟨hs.le,hb.le⟩ ⟨hr.1.le,(hr.2.trans hb).le⟩ with H|H
  · exact H.le
  rw [he,lt_div_iff₀ (sub_pos.mpr hs)] at H
  linarith [hm x]

theorem extrema : extremaSpec := by
  intro X inst compact u d t b m M ht hu hd h hm
  constructor
  · intro k hk
    filter_upwards [lower ht hu hd h (fun x => (hm t (left_mem_Icc.mpr ht.le)).1 x |>.1) hk,
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs
        (h1 : t < s) (h2 : s < b)
    obtain ⟨x,hx⟩ := (hm s ⟨h1.le,h2.le⟩).2.1
    exact (hs x).trans_eq hx
  · intro k hk
    have H := lower (u := fun s x => -u s x) (d := fun s x => -d s x)
      (m := -M t) (k := -k) ht hu.neg hd.neg (fun s hs x => (h s hs x).neg)
      (fun x => neg_le_neg ((hm t (left_mem_Icc.mpr ht.le)).1 x).2)
      (fun x hx => neg_lt_neg (hk x (neg_injective hx)))
    filter_upwards [H, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with s hs (h1 : t < s) (h2 : s < b)
    obtain ⟨x,hx⟩ := (hm s ⟨h1.le,h2.le⟩).2.2
    linarith [hs x]

private def cut (w r z : ℝ) := w * (max (r-z) 0)^2

private lemma cutDeriv {f g : ℝ → ℝ} {w r z : ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hz : g z < r) :
    HasDerivAt (fun y => f y - cut w r (g y))
      (deriv f z + 2*w*(r-g z)*deriv g z) z := by
  have e : (fun y => f y - cut w r (g y)) =ᶠ[𝓝 z] fun y => f y - w * (r-g y)^2 := by
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hz)] with y (hy : g y < r)
    simp only [cut,max_eq_left (sub_nonneg.mpr hy.le)]
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert hf.hasDerivAt.sub (((hg.hasDerivAt.const_sub r).pow 2).const_mul w) using 1
  ring

private lemma cutSecond {f g : ℝ → ℝ} {w r : ℝ}
    (hf : ∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ f z)
    (hg : ∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ g z)
    (hf' : DifferentiableAt ℝ (deriv f) 0) (hg' : DifferentiableAt ℝ (deriv g) 0)
    (hz : g 0 < r) :
    (∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun y => f y - cut w r (g y)) z) ∧
    HasDerivAt (deriv (fun y => f y - cut w r (g y)))
      (deriv (deriv f) 0 + 2*w*(r-g 0)*deriv (deriv g) 0 - 2*w*(deriv g 0)^2) 0 := by
  have H : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt (fun y => f y - cut w r (g y))
      (deriv f z + 2*w*(r-g z)*deriv g z) z := by
    filter_upwards [hf,hg,hg.self_of_nhds.continuousAt.eventually (gt_mem_nhds hz)]
      with z h1 h2 h3 using cutDeriv h1 h2 h3
  refine ⟨H.mono fun _ h => h.differentiableAt, ?_⟩
  have e : deriv (fun y => f y - cut w r (g y)) =ᶠ[𝓝 0]
      fun z => deriv f z + 2*w*(r-g z)*deriv g z := H.mono fun _ h => h.deriv
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert hf'.hasDerivAt.add (((hg.self_of_nhds.hasDerivAt.const_sub r).const_mul
    (2*w)).mul hg'.hasDerivAt) using 1
  ring

private lemma spatial {D : Directions X x} {f ρ : X → ℝ} {r w : ℝ}
    (hf : Regular D f) (hg : Regular D ρ) (hx : ρ x < r) :
    Regular D (fun y => f y - cut w r (ρ y)) ∧
    L D (fun y => f y - cut w r (ρ y)) =
    L D f + 2*w*(r-ρ x)*L D ρ - 2*w*energy D ρ := by
  have h0 := cutDeriv (w := w) hf.1 hg.1 (r := r) (by simpa [D.start])
  have hi (i : Fin D.n) := cutSecond (w := w) (hf.2 i).1 (hg.2 i).1
    (hf.2 i).2 (hg.2 i).2 (r := r) (by simpa [D.base])
  refine ⟨⟨h0.differentiableAt,fun i => ⟨(hi i).1,(hi i).2.differentiableAt⟩⟩,?_⟩
  unfold L energy
  have he (i : Fin D.n) := (hi i).2.deriv
  simp only [Function.comp_def] at he h0 ⊢
  simp only [h0.deriv,he,D.start,D.base,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

private lemma barrierBound {lam r₀ r z l e c B v : ℝ} (hl : 0 < lam) (hr : 0 < r₀)
    (hrr : r₀ ≤ r) (hz : z < r) (hlB : l ≤ B) (he : lam*z ≤ e) (hc : |c| ≤ B) :
    2*(v+l)*(r-z) ≤
      (B + (v+B+lam)^2 / (2*lam*r₀) + c)*(r-z)^2 + 2*e := by
  have hp : 0 < 2*lam*r₀ := by positivity
  have H : 2*(v+B+lam)*(r-z) ≤ (v+B+lam)^2 / (2*lam*r₀)*(r-z)^2 + 2*lam*r₀ := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hp]
    nlinarith only [sq_nonneg ((v+B+lam)*(r-z)-2*lam*r₀)]
  nlinarith only [H,mul_le_mul_of_nonneg_right hlB (sub_nonneg.mpr hz.le),
    mul_le_mul_of_nonneg_left hrr hl.le,he,
    mul_nonneg (show 0 ≤ B+c by linarith [(abs_le.mp hc).1]) (sq_nonneg (r-z))]

private lemma shifted {A : Field X} {u c : ℝ → X → ℝ} {ρ : X → ℝ}
    {B lam r₀ v t : ℝ} {w r : ℝ → ℝ} (hl : 0 < lam) (hr : 0 < r₀)
    (hrr : r₀ ≤ r t) (hx : ρ x < r t) (hw : 0 < w t)
    (dw : HasDerivAt w (-(B + (v+B+lam)^2 / (2*lam*r₀))*w t) t)
    (dr : HasDerivAt r v t)
    (hρ : Regular (A t x) ρ) (hL : L (A t x) ρ ≤ B)
    (he : lam*ρ x ≤ energy (A t x) ρ) (hc : |c t x| ≤ B) (hu : Super A c u t x) :
    Super A c (fun s y => u s y - cut (w s) (r s) (ρ y)) t x := by
  obtain ⟨hf,d,hd,hle⟩ := hu
  obtain ⟨hg,hg'⟩ := spatial (w := w t) hf hρ hx
  let N := B + (v+B+lam)^2 / (2*lam*r₀)
  have db : HasDerivAt (fun s => cut (w s) (r s) (ρ x))
      (-N*w t*(r t-ρ x)^2 + w t*(2*(r t-ρ x)*v)) t := by
    have e : (fun s => cut (w s) (r s) (ρ x)) =ᶠ[𝓝 t] fun s => w s * (r s-ρ x)^2 := by
      filter_upwards [dr.continuousAt.eventually (lt_mem_nhds hx)] with s (hs : ρ x < r s)
      simp only [cut,max_eq_left (sub_nonneg.mpr hs.le)]
    apply HasDerivAt.congr_of_eventuallyEq _ e
    convert dw.mul ((dr.sub_const (ρ x)).pow 2) using 1
    simp [N]
  refine ⟨hg,_,hd.sub db.hasDerivWithinAt,?_⟩
  rw [hg']
  simp only [cut,max_eq_left (sub_nonneg.mpr hx.le)]
  have hh := mul_le_mul_of_nonneg_left (barrierBound (v := v) hl hr hrr hx hL he hc) hw.le
  unfold N
  linarith only [hh,hle]

private lemma seed {K : Set X} {y : X} {ρ f : X → ℝ} {R : ℝ}
    (hK : IsCompact K) (hy : y ∈ K) (hR : 0 < R)
    (hρ : ContinuousOn ρ K) (h0 : ρ y = 0) (hp : ∀ z ∈ K, z ≠ y → 0 < ρ z)
    (hf : ContinuousOn f K) (hn : ∀ z ∈ K, 0 ≤ f z) (hyf : 0 < f y) :
    ∃ r, 0 < r ∧ r < R ∧ ∀ z ∈ K, cut 1 r (ρ z) ≤ f z := by
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨y,hy⟩ (hf.add hρ)
  have h : 0 < f z + ρ z := by
    by_cases he : z = y
    · simpa [he,h0]
    exact add_pos_of_nonneg_of_pos (hn z hz) (hp z hz he)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (lt_min h hR) zero_lt_one)
  obtain ⟨⟨hm,hR'⟩,h1⟩ := (lt_min_iff.mp hr').imp_left lt_min_iff.mp
  refine ⟨r,hr,hR',?_⟩
  intro p hpk
  have hρp : 0 ≤ ρ p := by
    by_cases he : p = y
    · simp [he,h0]
    exact (hp p hpk he).le
  have hh : r < f p + ρ p := hm.trans_le (hmin hpk)
  have ha : max (r - ρ p) 0 ≤ f p := max_le (by linarith) (hn p hpk)
  have hb : max (r - ρ p) 0 ≤ 1 := max_le (by linarith) zero_le_one
  unfold cut
  nlinarith [le_max_right (r-ρ p) 0]

private lemma spread {U K : Set X} {y : X} {a b s t R B lam : ℝ} {ρ : X → ℝ}
    {A : Field X} {c u : ℝ → X → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ U))
    (hn : ∀ r ∈ Icc a b, ∀ z ∈ U, 0 ≤ u r z)
    (hsu : ∀ r ∈ Ioc a b, ∀ z ∈ K, Super A c u r z)
    (hs : a ≤ s) (ht : t ≤ b) (hst : s < t) (hyu : 0 < u s y)
    (hK : IsCompact K) (hKU : K ⊆ U) (hy : y ∈ K) (hx : x ∈ K)
    (hρ : ContinuousOn ρ K) (h0 : ρ y = 0) (hp : ∀ z ∈ K, z ≠ y → 0 < ρ z)
    (hR : ρ x < R) (hl : 0 < lam)
    (hA : ∀ z ∈ K, ρ z < R → K ∈ 𝓝 z ∧ ∀ r ∈ Ioc a b,
      Regular (A r z) ρ ∧ L (A r z) ρ ≤ B ∧
      lam * ρ z ≤ energy (A r z) ρ ∧ |c r z| ≤ B) : 0 < u t x := by
  have hR0 : 0 < R := by
    by_cases he : x = y
    · simpa [he,h0] using hR
    exact (hp x hx he).trans hR
  have hs' : s ∈ Icc a b := ⟨hs,hst.le.trans ht⟩
  obtain ⟨r₀,hr,hrR,hseed⟩ := seed hK hy hR0 hρ h0 hp
    (f := u s) (hu.comp (f := fun z => (s,z)) (by fun_prop) fun _ hz => ⟨hs',hKU hz⟩)
    (fun z hz => hn s hs' z (hKU hz)) hyu
  let v := (R-r₀)/(t-s)
  let N := B + (v+B+lam)^2 / (2*lam*r₀)
  let r := fun l : ℝ => r₀ + v*(l-s)
  let w := fun l : ℝ => exp (-N*(l-s))
  have hv : 0 < v := div_pos (sub_pos.mpr hrR) (sub_pos.mpr hst)
  have rt : r t = R := by simp [r,v,div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne')]
  have rs : r s = r₀ := by simp [r]
  have mono : Monotone r := fun _ _ h => add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl s)) hv.le) _
  have hw (l : ℝ) : 0 < w l := exp_pos _
  let g := fun l z => u l z - cut (w l) (r l) (ρ z)
  have cg : ContinuousOn (Function.uncurry g) (Icc s t ×ˢ K) := by
    have h₁ := hu.mono (show Icc s t ×ˢ K ⊆ Icc a b ×ˢ U from
      Set.prod_mono (Icc_subset_Icc hs ht) hKU)
    have h₂ : ContinuousOn (fun p : ℝ × X => ρ p.2) (Icc s t ×ˢ K) :=
      hρ.comp continuous_snd.continuousOn fun _ hz => hz.2
    exact h₁.sub ((show Continuous (fun p : ℝ × X => w p.1) by unfold w; fun_prop).continuousOn.mul
      ((((show Continuous (fun p : ℝ × X => r p.1) by unfold r; fun_prop).continuousOn.sub h₂).sup
        continuousOn_const).pow 2))
  have hi (z : X) (hz : z ∈ K) : 0 ≤ g s z := by
    simp only [g,rs,show w s = 1 by simp [w]]
    exact sub_nonneg.mpr (hseed z hz)
  have H := comparison K s t B A c g hK cg hi
  have H' : 0 ≤ g t x := by
    refine H ?_ t (right_mem_Icc.mpr hst.le) x hx
    intro l hl' z hz hg
    have hlb : l ∈ Ioc a b := ⟨hs.trans_lt hl'.1,hl'.2.trans ht⟩
    have hz' : ρ z < r l := by
      by_contra! h
      have hu' := hn l (Ioc_subset_Icc_self hlb) z (hKU hz)
      simp only [g,cut,max_eq_right (sub_nonpos.mpr h),ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,mul_zero,sub_zero] at hg
      exact hg.not_ge hu'
    obtain ⟨hk,ha⟩ := hA z hz (hz'.trans_le ((mono hl'.2).trans_eq rt))
    obtain ⟨hreg,hL,he,hc⟩ := ha l hlb
    refine ⟨hk,(le_abs_self _).trans hc,shifted (v := v) hl hr
      (rs ▸ mono hl'.1.le) hz' (hw l) ?_ ?_ hreg hL he hc (hsu l hlb z hz)⟩
    · convert (((hasDerivAt_id' l).sub_const s).const_mul (-N)).exp using 1
      simp [w,N,mul_comm]
    · simpa [r] using (((hasDerivAt_id' l).sub_const s).const_mul v).const_add r₀
  have hc : 0 < cut (w t) (r t) (ρ x) := by
    rw [rt,cut,max_eq_left (sub_nonneg.mpr hR.le)]
    exact mul_pos (hw t) (pow_pos (sub_pos.mpr hR) _)
  exact hc.trans_le (sub_nonneg.mp H')

private lemma localStrong {U : Set X} {a b : ℝ} {c u : ℝ → X → ℝ}
    (hU : IsPreconnected U)
    (hell : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ∃ (A : Field X) (K : Set X) (ρ : X → ℝ) (R B lam : ℝ),
    (∀ r ∈ Ioc a b, ∀ z ∈ K, Super A c u r z) ∧ IsCompact K ∧ K ⊆ U ∧ y ∈ K ∧ x ∈ K ∧ ContinuousOn ρ K ∧ ρ y = 0 ∧
    (∀ z ∈ K, z ≠ y → 0 < ρ z) ∧ ρ x < R ∧ 0 < lam ∧
    ∀ z ∈ K, ρ z < R → K ∈ 𝓝 z ∧ ∀ t ∈ Ioc a b,
      Regular (A t z) ρ ∧ L (A t z) ρ ≤ B ∧
      lam * ρ z ≤ energy (A t z) ρ ∧ |c t z| ≤ B)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ U))
    (hn : ∀ t ∈ Icc a b, ∀ x ∈ U, 0 ≤ u t x) :
    ∀ t ∈ Ioc a b, ∀ x ∈ U, u t x = 0 → ∀ s ∈ Icc a t, ∀ y ∈ U, u s y = 0 := by
  intro t ht x hx hzero
  let P := {z | z ∈ U ∧ ∃ s ∈ Ico a t, 0 < u s z}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨A,K,ρ,R,B,l,_,_,hk,_,hz',_,_,_,hR,_,ha⟩ := (hell z hz).self_of_nhds
    exact mem_of_superset (ha z hz' hR).1 hk
  have hop : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,s,hst,hz'⟩
    have hv : ContinuousOn (u s) U := hu.comp (f := fun w => (s,w)) (by fun_prop)
      fun _ hw => ⟨⟨hst.1,hst.2.le.trans ht.2⟩,hw⟩
    filter_upwards [ho.mem_nhds hz, (hv.continuousAt (ho.mem_nhds hz)).eventually
      (lt_mem_nhds hz')] with y hy hy' using ⟨hy,s,hst,hy'⟩
  have prop (z : X) (hz : z ∈ U) : ∀ᶠ y in 𝓝 z, y ∈ P → ∀ r ∈ Ioc a t,
      (∃ s ∈ Ico a r, 0 < u s y) → 0 < u r z := by
    filter_upwards [hell z hz] with y hy
    obtain ⟨A,K,ρ,R,B,l,hs,hK,hKU,hy,hz',hρ,h0,hp,hR,hl,hA⟩ := hy
    rintro _ r hr ⟨s,hst,hyu⟩
    exact spread hu hn hs hst.1 (hr.2.trans ht.2) hst.2 hyu hK hKU hy hz' hρ h0 hp hR hl hA
  have cov : U ⊆ interior Pᶜ ∪ P := by
    intro z hz
    by_cases h : z ∈ P
    · exact Or.inr h
    left
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [prop z hz] with y hy
    intro hy'
    obtain ⟨s,hst,hsy⟩ := hy'.2
    obtain ⟨r,hsr,hrt⟩ := exists_between hst.2
    exact h ⟨hz,r,⟨hst.1.trans hsr.le,hrt⟩,hy hy' r ⟨hst.1.trans_lt hsr,hrt.le⟩
      ⟨s,⟨hst.1,hsr⟩,hsy⟩⟩
  have hnP : x ∉ P := by
    intro h
    exact (prop x hx |>.self_of_nhds) h t ⟨ht.1,le_rfl⟩ h.2 |>.ne hzero.symm
  have sub := hU.subset_left_of_subset_union isOpen_interior hop
    (disjoint_left.mpr fun z h₁ h₂ => (show z ∉ P from interior_subset h₁) h₂) cov ⟨x,hx,(cov hx).resolve_right hnP⟩
  intro s hs' y hy
  refine le_antisymm ?_ (hn s ⟨hs'.1,hs'.2.trans ht.2⟩ y hy)
  by_contra! hp
  have he : y ∉ P := interior_subset (sub hy)
  rcases hs'.2.eq_or_lt with h|h
  · subst s
    have hc : ContinuousOn (fun r => u r y) (Icc a b) :=
      hu.comp (f := fun r => (r,y)) (by fun_prop) fun _ hr => ⟨hr,hy⟩
    have H : ∀ᶠ r in 𝓝[<] t, r ∈ Icc a b := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)]
        with r (hr : r < t) (ha : a < r) using ⟨ha.le,hr.le.trans ht.2⟩
    have H' := (hc t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin H
    obtain ⟨r,hr,hr',hr''⟩ := (H.and ((show ∀ᶠ r in 𝓝[<] t, r < t from self_mem_nhdsWithin).and
      (H'.eventually (lt_mem_nhds hp)))).exists
    exact he ⟨hy,r,⟨hr.1,hr'⟩,hr''⟩
  exact he ⟨hy,s,⟨hs'.1,h⟩,hp⟩


theorem strong : strongSpec := by
  intro X inst U a b A c u hU hell hu hn hs
  apply localStrong (c := c) hU _ hu hn
  intro x hx
  filter_upwards [hell x hx] with y hy
  obtain ⟨K,ρ,R,B,l,hk,hku,h⟩ := hy
  exact ⟨A,K,ρ,R,B,l,fun r hr z hz => hs r hr z (hku hz),hk,hku,h⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma radialSecond {p : ℝ → E}
    (h : ∀ᶠ r in 𝓝 (0:ℝ), DifferentiableAt ℝ p r)
    (h' : DifferentiableAt ℝ (deriv p) 0) :
    HasDerivAt (deriv (fun r => ‖p r‖^2))
      (2 * (inner ℝ (p 0) (deriv (deriv p) 0) + ‖deriv p 0‖^2)) 0 := by
  have e : deriv (fun r => ‖p r‖^2) =ᶠ[𝓝 0] fun r => 2 * inner ℝ (p r) (deriv p r) :=
    h.mono fun _ hr => hr.hasDerivAt.norm_sq.deriv
  apply HasDerivAt.congr_of_eventuallyEq _ e
  rw [← real_inner_self_eq_norm_sq]
  exact (h.self_of_nhds.hasDerivAt.inner ℝ h'.hasDerivAt).const_mul 2

/-- In centred coordinates F, the matrix of the principal part is the sum
of the outer products of the path velocities. The coordinate drift includes
the sum of path accelerations. These coefficient bounds suffice for the
radial tests even when the paths are curved in this chart. -/
lemma coordinateBounds (D : Directions X x) (F : X → E)
    (hd : DifferentiableAt ℝ (F ∘ D.drift) 0)
    (hp : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), DifferentiableAt ℝ (F ∘ D.path i) r)
    (ha : ∀ i, DifferentiableAt ℝ (deriv (F ∘ D.path i)) 0)
    {l T B R : ℝ}
    (hell : ∀ v : E, l * ‖v‖^2 ≤ ∑ i, (inner ℝ v (deriv (F ∘ D.path i) 0))^2)
    (htr : ∑ i, ‖deriv (F ∘ D.path i) 0‖^2 ≤ T)
    (hb : ‖deriv (F ∘ D.drift) 0 + ∑ i, deriv (deriv (F ∘ D.path i)) 0‖ ≤ B)
    (hr : ‖F x‖ ≤ R) :
    Regular D (fun y => ‖F y‖^2) ∧
    L D (fun y => ‖F y‖^2) ≤ 2 * (R*B + T) ∧
    4*l * ‖F x‖^2 ≤ energy D (fun y => ‖F y‖^2) := by
  refine ⟨⟨hd.hasDerivAt.norm_sq.differentiableAt, fun i =>
    ⟨(hp i).mono fun _ h => h.hasDerivAt.norm_sq.differentiableAt,
     (radialSecond (hp i) (ha i)).differentiableAt⟩⟩,?_,?_⟩
  · let b := deriv (F ∘ D.drift) 0 + ∑ i, deriv (deriv (F ∘ D.path i)) 0
    have h : inner ℝ (F x) b ≤ R*B :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hr hb (norm_nonneg _) ((norm_nonneg _).trans hr)))
    unfold b at h
    rw [inner_add_right,inner_sum] at h
    have hh (i : Fin D.n) := (radialSecond (hp i) (ha i)).deriv
    have h₀ := hd.hasDerivAt.norm_sq.deriv
    unfold L
    simp only [Function.comp_def] at hh h₀ h htr ⊢
    simp only [hh,h₀,D.start,D.base,← Finset.mul_sum,Finset.sum_add_distrib]
    linarith
  · have hh (i : Fin D.n) := (hp i).self_of_nhds.hasDerivAt.norm_sq.deriv
    have h := hell (F x)
    unfold energy
    simp only [Function.comp_def] at hh h ⊢
    simp only [hh,D.base,mul_pow,← Finset.mul_sum]
    linarith

/-- Converts comparison of the two differential expressions to the sign
form used by both principles. Equal inhomogeneous terms cancel. -/
lemma differenceSuper {A : Field X} {c u v : ℝ → X → ℝ} {t du dv : ℝ}
    (hu : Regular (A t x) (u t)) (hv : Regular (A t x) (v t))
    (hdu : HasDerivWithinAt (fun s => u s x) du (Iio t) t)
    (hdv : HasDerivWithinAt (fun s => v s x) dv (Iio t) t)
    (h : dv - L (A t x) (v t) - c t x * v t x ≤ du - L (A t x) (u t) - c t x * u t x) :
    Super A c (fun s y => u s y - v s y) t x := by
  let D := A t x
  have he (i : Fin D.n) :
      deriv ((fun y => u t y - v t y) ∘ D.path i) =ᶠ[𝓝 0]
        deriv (u t ∘ D.path i) - deriv (v t ∘ D.path i) := by
    filter_upwards [(hu.2 i).1,(hv.2 i).1] with z hz hz'
    exact (hz.hasDerivAt.sub hz'.hasDerivAt).deriv
  have h₂ (i : Fin D.n) := (((hu.2 i).2.hasDerivAt.sub
    (hv.2 i).2.hasDerivAt).congr_of_eventuallyEq (he i))
  refine ⟨⟨hu.1.sub hv.1,fun i => ⟨?_,(h₂ i).differentiableAt⟩⟩,du-dv,hdu.sub hdv,?_⟩
  · filter_upwards [(hu.2 i).1,(hv.2 i).1] with z hz hz' using hz.sub hz'
  have e : L D (fun y => u t y - v t y) = L D (u t) - L D (v t) := by
    have hh (i : Fin D.n) := (h₂ i).deriv
    have h₀ : deriv ((fun y => u t y - v t y) ∘ D.drift) 0 =
        deriv (u t ∘ D.drift) 0 - deriv (v t ∘ D.drift) 0 :=
      (hu.1.hasDerivAt.sub hv.1.hasDerivAt).deriv
    simp only [L,hh,h₀,Finset.sum_sub_distrib]
    ring
  change L D (fun y => u t y - v t y) + c t x * (u t x - v t x) ≤ du-dv
  rw [e]
  unfold D
  linarith
variable {n m : ℕ} {A : Principal n} {W : Fin m → Coord n}

private def Factors (A : Principal n) (W : Fin m → Coord n) :=
  ∀ i j, A i j = ∑ k, W k i * W k j

private lemma factor (h : A.PosSemidef) : ∃ m, ∃ W : Fin m → Coord n, Factors A W := by
  obtain ⟨m,V,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h
  refine ⟨m, fun k => WithLp.toLp 2 (V k), fun i j => ?_⟩
  simp [Matrix.sum_apply, Matrix.vecMulVec]

private lemma swapFactors (h : Factors A W) (q : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, A i j * q i j) = ∑ k, ∑ i, ∑ j, W k i * W k j * q i j := by
  unfold Factors at h
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k i => ∑ j, W k i * W k j * q i j)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma contracted (h : Factors A W) (H : Coord n →L[ℝ] Coord n →L[ℝ] ℝ) :
    contract A (fun x y => H x y) = ∑ k, H (W k) (W k) := by
  unfold contract
  rw [swapFactors h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (∑ i, W k i • EuclideanSpace.single i 1) = W k := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (W k)
  conv_rhs => rw [← e]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma quadratic (h : Factors A W) (w : Coord n) :
    (∑ i, ∑ j, A i j * (w i * w j)) = ∑ k, (inner ℝ w (W k))^2 := by
  rw [swapFactors h]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
    sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

private def line (p w : Coord n) (r : ℝ) := p + r • w
@[simp] private lemma line_zero (p w : Coord n) : line p w 0 = p := by simp [line]
private lemma dline (p w : Coord n) (r : ℝ) : HasDerivAt (line p w) w r := by
  simpa only [one_smul] using! (((hasDerivAt_id' r).smul_const w).const_add p)

private lemma along {p : Coord n} {f : Coord n → ℝ} (hf : ContDiffAt ℝ 2 f p)
    (w : Coord n) :
    (∀ᶠ r in 𝓝 (0:ℝ), DifferentiableAt ℝ (f ∘ line p w) r) ∧
    deriv (f ∘ line p w) 0 = fderiv ℝ f p w ∧
    HasDerivAt (deriv (f ∘ line p w)) (fderiv ℝ (fderiv ℝ f) p w w) 0 := by
  have hc : Tendsto (line p w) (𝓝 0) (𝓝 p) := by
    simpa using (dline p w 0).continuousAt.tendsto
  have hd : ∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt (f ∘ line p w) (fderiv ℝ f (line p w r) w) r :=
    (hc.eventually (hf.eventually (by norm_num))).mono fun r hr =>
      (hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r (dline p w r)
  refine ⟨hd.mono fun _ h => h.differentiableAt, by simpa using hd.self_of_nhds.deriv, ?_⟩
  have hh : DifferentiableAt ℝ (fderiv ℝ f) (line p w 0) := by
    rw [line_zero]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh' := (hh.hasFDerivAt.comp_hasDerivAt 0 (dline p w 0)).clm_apply (hasDerivAt_const (0:ℝ) w)
  apply HasDerivAt.congr_of_eventuallyEq _ (show deriv (f ∘ line p w) =ᶠ[𝓝 0]
    fun r => fderiv ℝ f (line p w r) w from hd.mono fun _ h => h.deriv)
  simpa using hh'

private def frozen (e : OpenPartialHomeomorph X (Coord n)) (hx : x ∈ e.source)
    (v : Coord n) (W : Fin m → Coord n) : Directions X x where
  n := m
  path k := e.symm ∘ line (e x) (W k)
  drift := e.symm ∘ line (e x) v
  base k := by simp [e.left_inv hx]
  start := by simp [e.left_inv hx]
  cont k := (e.continuousAt_symm (by simpa using e.map_source hx)).comp
    (dline (e x) (W k) 0).continuousAt
  continuous := (e.continuousAt_symm (by simpa using e.map_source hx)).comp
    (dline (e x) v 0).continuousAt

private lemma toSuper {e : OpenPartialHomeomorph X (Coord n)} (hx : x ∈ e.source)
    {u c : ℝ → X → ℝ} {v : Coord n} {t : ℝ}
    (h : Factors A W) (hs : CoordSuper e A v (c t x) u t x) :
    Regular (frozen e hx v W) (u t) ∧ ∃ d, HasDerivWithinAt (fun s => u s x) d (Iio t) t ∧
      L (frozen e hx v W) (u t) + c t x * u t x ≤ d := by
  obtain ⟨hf,d,hd,ineq⟩ := hs
  refine ⟨⟨(along hf v).1.self_of_nhds,fun i =>
    ⟨(along hf (W i)).1, (along hf (W i)).2.2.differentiableAt⟩⟩,d,hd,?_⟩
  let f := u t ∘ e.symm
  change deriv (f ∘ line (e x) v) 0 + (∑ i, deriv (deriv (f ∘ line (e x) (W i))) 0)
    + c t x * u t x ≤ d
  unfold operator at ineq
  rw [contracted h] at ineq
  unfold f
  simp only [(along hf v).2.1, fun i => (along hf (W i)).2.2.deriv]
  exact ineq

private lemma chartLine (e : OpenPartialHomeomorph X (Coord n)) (hx : x ∈ e.source)
    (q w : Coord n) :
    let p := (fun z => e z - q) ∘ (e.symm ∘ line (e x) w)
    (∀ᶠ r in 𝓝 (0:ℝ), DifferentiableAt ℝ p r) ∧
      deriv p 0 = w ∧ HasDerivAt (deriv p) 0 0 := by
  intro p
  have ht : line (e x) w 0 ∈ e.target := by simpa using e.map_source hx
  have he : p =ᶠ[𝓝 0] fun r => line (e x) w r - q := by
    filter_upwards [(dline (e x) w 0).continuousAt.eventually (e.open_target.mem_nhds ht)]
      with r hr using congrArg (· - q) (e.right_inv hr)
  have hd : ∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt p w r :=
    he.eventuallyEq_nhds.mono fun r hr => ((dline (e x) w r).sub_const q).congr_of_eventuallyEq hr
  exact ⟨hd.mono fun _ h => h.differentiableAt, hd.self_of_nhds.deriv,
    (hasDerivAt_const (0:ℝ) w).congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)⟩

private lemma frozenBounds {e : OpenPartialHomeomorph X (Coord n)} (hx : x ∈ e.source)
    {v : Coord n} {l B R : ℝ} (q : Coord n)
    (h : Factors A W)
    (hell : ∀ w : Coord n, l * ‖w‖^2 ≤ ∑ i, ∑ j, A i j * (w i * w j))
    (htr : (∑ i, A i i) ≤ B) (hv : ‖v‖ ≤ B) (hr : ‖e x - q‖ ≤ R) :
    let D := frozen e hx v W
    let ρ := fun z => ‖e z - q‖^2
    Regular D ρ ∧ L D ρ ≤ 2 * (R*B+B) ∧ 4*l * ρ x ≤ energy D ρ := by
  have hd := chartLine e hx q v
  have hp := fun i => chartLine e hx q (W i)
  apply coordinateBounds (frozen e hx v W) (fun z => e z - q)
    hd.1.self_of_nhds (fun i => (hp i).1) (fun i => (hp i).2.2.differentiableAt)
    (T := B) (B := B) _ _ _ hr
  · intro w
    have hw := hell w
    rw [quadratic h] at hw
    simpa only [frozen, fun i => (hp i).2.1] using! hw
  · unfold Factors at h
    simp only [frozen, fun i => (hp i).2.1, EuclideanSpace.real_norm_sq_eq]
    simp only [sq]
    rw [Finset.sum_comm]
    simpa only [h] using! htr
  · simpa only [frozen, hd.2.1, fun i => (hp i).2.2.deriv, Finset.sum_const_zero, add_zero] using! hv

private def stationary (x : X) : Directions X x :=
  ⟨0,fun _ _ => x,fun _ => x,fun _ => rfl,rfl,fun _ => continuousAt_const,continuousAt_const⟩

private lemma selectField (P : ℝ → (z : X) → Directions X z → Prop)
    (h : ∀ t z, ∃ D, P t z D) : ∃ A : Field X, ∀ t z, P t z (A t z) :=
  ⟨fun t z => (h t z).choose,fun t z => (h t z).choose_spec⟩

theorem matrixComparison : matrixComparisonSpec := by
  intro X inst K a b C c u hK hu hi hp
  obtain ⟨A,hA⟩ := selectField (X := X) (fun t z D => t ∈ Ioc a b → z ∈ K → u t z < 0 →
    Regular D (u t) ∧ ∃ d, HasDerivWithinAt (fun s => u s z) d (Iio t) t ∧
      L D (u t) + c t z * u t z ≤ d) (by
    intro t z
    by_cases H : t ∈ Ioc a b ∧ z ∈ K ∧ u t z < 0
    · obtain ⟨_,_,n,e,M,v,hz,hM,h⟩ := hp t H.1 z H.2.1 H.2.2
      obtain ⟨m,W,hW⟩ := factor hM
      exact ⟨frozen e hz v W,fun _ _ _ => toSuper hz hW h⟩
    exact ⟨stationary z, fun ht hz hn => False.elim (H ⟨ht,hz,hn⟩)⟩)
  apply comparison K a b C A c u hK hu hi
  intro t ht z hz hn
  exact ⟨(hp t ht z hz hn).1,(hp t ht z hz hn).2.1,hA t z ht hz hn⟩

open Metric in
theorem matrixStrong : matrixStrongSpec := by
  intro X inst U a b c u hU hcoeff hu hn
  apply localStrong (c := c) hU _ hu hn
  intro x hx
  obtain ⟨n,e,l,B,hex,heU,hl,h⟩ := hcoeff x hx
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hex))
  have hr' : 0 < r/2 := half_pos hr
  filter_upwards [e.open_source.mem_nhds hex,
    (e.continuousAt hex).eventually (ball_mem_nhds (e x) hr')] with y hey hxy
  have hdist : dist (e y) (e x) < r/2 := hxy
  let S := closedBall (e y) (r/2)
  have hs : S ⊆ e.target := by
    intro p hp
    apply hball
    have hp' : dist p (e y) ≤ r/2 := hp
    exact mem_closedBall.mpr (by linarith [dist_triangle p (e y) (e x)])
  let K := e.symm '' S
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.symm.continuousOn.mono hs)
  have hke : K ⊆ e.source := (image_mono hs).trans_eq e.symm_image_target_eq_source
  have memK {z : X} (hz : z ∈ e.source) (h : dist (e z) (e y) ≤ r/2) : z ∈ K :=
    ⟨e z,mem_closedBall.mpr h,e.left_inv hz⟩
  let ρ := fun z => ‖e z - e y‖^2
  let C := max B (2 * (r/2*B+B))
  obtain ⟨F,hF⟩ := selectField (X := X) (fun t z D => t ∈ Ioc a b → z ∈ K →
    (Regular D (u t) ∧ ∃ d, HasDerivWithinAt (fun s => u s z) d (Iio t) t ∧
      L D (u t) + c t z * u t z ≤ d) ∧
    Regular D ρ ∧ L D ρ ≤ C ∧ 4*l * ρ z ≤ energy D ρ ∧ |c t z| ≤ C) (by
    intro t z
    by_cases H : t ∈ Ioc a b ∧ z ∈ K
    · have hz := hke H.2
      obtain ⟨hc,M,v,hM,hell,htr,hv,hu'⟩ := h z hz t H.1
      obtain ⟨m,W,hW⟩ := factor hM
      have hR : ‖e z - e y‖ ≤ r/2 := by
        rw [← dist_eq_norm]
        obtain ⟨p,hp,rfl⟩ := H.2
        rw [e.right_inv (hs hp)]
        exact hp
      obtain ⟨hreg,hL,hE⟩ := frozenBounds hz (e y) hW hell htr hv hR
      exact ⟨frozen e hz v W,fun _ _ => ⟨toSuper hz hW hu',hreg,
        hL.trans (le_max_right _ _),hE,hc.trans (le_max_left _ _)⟩⟩
    exact ⟨stationary z,fun ht hz => False.elim (H ⟨ht,hz⟩)⟩)
  refine ⟨F,K,ρ,(r/2)^2,C,4*l,fun t ht z hz => (hF t z ht hz).1,hk,hke.trans heU,
    memK hey (by simpa using hr'.le),memK hex (by rw [dist_comm]; exact hdist.le),
    ((e.continuousOn.mono hke).sub continuousOn_const).norm.pow 2,by simp [ρ],?_,?_,
    by positivity,?_⟩
  · intro z hz hne
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun he => hne (e.injOn (hke hz) hey he)))) _
  · unfold ρ
    rw [← dist_eq_norm,dist_comm]
    exact pow_lt_pow_left₀ hdist dist_nonneg (by decide)
  intro z hz hρ
  refine ⟨?_,fun t ht => (hF t z ht hz).2⟩
  have hb : e z ∈ ball (e y) (r/2) := by
    rw [mem_ball,dist_eq_norm]
    unfold ρ at hρ
    exact lt_of_pow_lt_pow_left₀ 2 hr'.le hρ
  filter_upwards [e.open_source.mem_nhds (hke hz),
    (e.continuousAt (hke hz)).eventually (isOpen_ball.mem_nhds hb)] with w hw hw'
  exact memK hw (mem_ball.mp hw').le
end IndexGeometry.GEO12.Parabolic
