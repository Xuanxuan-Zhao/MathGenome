import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.COverlap
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

open Filter Set
open scoped Function Topology
open Specs.YeChenExp.COverlap (affineReturn vertical)

namespace YeChenExp

private theorem vertical_injective (d : ℝ) : Function.Injective (vertical d) :=
  fun _ _ h => add_right_cancel h

private theorem vertical_add (a b : ℝ) (z : ℂ) :
    vertical a (vertical b z) = vertical (a + b) z := by
  simp only [vertical, Complex.ofReal_add]
  ring

private theorem vertical_comp_eq {a b : ℝ} (h : vertical a 0 = vertical b 0) : a = b := by
  simpa [vertical, Complex.mul_im] using congrArg Complex.im h

private theorem compact_conv {ι : Type} {l : Filter ι} {F : ι → ℂ → ℂ} {d : ℝ}
    (h : TendstoLocallyUniformly F (vertical d) l) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn F (vertical d) l K :=
  tendstoLocallyUniformly_iff_forall_isCompact.mp h K hK

private theorem eval_estimate {ι : Type} {l : Filter ι} {F : ι → ℂ → ℂ} {d : ℝ}
    (h : TendstoLocallyUniformly F (vertical d) l) {R ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z : ℂ, ‖z‖ ≤ R → dist (F i z) (vertical d z) < ε := by
  have hu := Metric.tendstoUniformlyOn_iff.mp (compact_conv h (isCompact_closedBall 0 R)) ε hε
  filter_upwards [hu] with i hi z hz
  rw [dist_comm]
  exact hi z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)

private theorem locallyUniformly_vertical_comp {ι : Type} {l : Filter ι}
    {F G : ι → ℂ → ℂ} {a b : ℝ}
    (hF : TendstoLocallyUniformly F (vertical a) l)
    (hG : TendstoLocallyUniformly G (vertical b) l) :
    TendstoLocallyUniformly (fun i z => F i (G i z)) (vertical (a + b)) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε' : 0 < min 1 (ε / 2) := lt_min (by norm_num) (by positivity)
  filter_upwards [eval_estimate hG (R := R) hε',
    eval_estimate hF (R := 1 + (R + ‖(b : ℂ) * Complex.I‖))
      (show 0 < ε / 2 by positivity)] with i hiG hiF z hz
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hg := hiG z hzR
  have hm : ‖G i z‖ ≤ 1 + (R + ‖(b : ℂ) * Complex.I‖) := by
    have htri := dist_triangle (G i z) (vertical b z) 0
    rw [dist_zero_right, dist_zero_right] at htri
    have hnorm : ‖vertical b z‖ ≤ R + ‖(b : ℂ) * Complex.I‖ :=
      (norm_add_le _ _).trans (add_le_add_left hzR _)
    linarith [lt_of_lt_of_le hg (min_le_left ..)]
  have htri := dist_triangle (F i (G i z)) (vertical a (G i z)) (vertical (a + b) z)
  rw [← vertical_add] at htri ⊢
  have he : dist (vertical a (G i z)) (vertical a (vertical b z)) =
      dist (G i z) (vertical b z) := by simp [vertical, dist_add_right]
  rw [he] at htri
  rw [dist_comm]
  linarith [hiF (G i z) hm, lt_of_lt_of_le hg (min_le_right ..)]

private theorem locallyUniformly_congr {ι : Type} {l : Filter ι}
    {F G : ι → ℂ → ℂ} {d : ℝ}
    (h : TendstoLocallyUniformly F (vertical d) l)
    (he : ∀ K : Set ℂ, IsCompact K → ∀ᶠ i in l, EqOn (F i) (G i) K) :
    TendstoLocallyUniformly G (vertical d) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (compact_conv h hK) ε hε, he K hK]
    with i hi hie z hz
  rw [← hie hz]
  exact hi z hz

section Iterates

variable {ι : Type} {l : Filter ι} {f : ℂ → ℂ} {c s : ι → ℂ}

private theorem chart_injective {c s : ℂ} (hs : s ≠ 0) :
    Function.Injective (fun z : ℂ => c + s * z) :=
  fun _ _ h => mul_left_cancel₀ hs (add_left_cancel h)

private theorem chart_return {s : ℂ} (hs : s ≠ 0) (f : ℂ → ℂ) (c : ℂ) (t : ℕ) (z : ℂ) :
    c + s * affineReturn f c s t z = (f^[t]) (c + s * z) := by
  unfold affineReturn
  rw [mul_div_left_comm, div_self hs, mul_one]
  ring

private theorem return_add {s : ℂ} (hs : s ≠ 0) (f : ℂ → ℂ) (c : ℂ) (m n : ℕ) (z : ℂ) :
    affineReturn f c s (m + n) z = affineReturn f c s m (affineReturn f c s n z) := by
  apply chart_injective hs (c := c)
  dsimp only
  rw [chart_return hs, chart_return hs, chart_return hs, Function.iterate_add_apply]

private theorem return_zero {s : ℂ} (hs : s ≠ 0) (f : ℂ → ℂ) (c z : ℂ) :
    affineReturn f c s 0 z = z := by
  apply chart_injective hs (c := c)
  dsimp only
  rw [chart_return hs, Function.iterate_zero_apply]

private abbrev Returns (l : Filter ι) (f : ℂ → ℂ) (c s : ι → ℂ) (t : ι → ℕ) (d : ℝ) :=
  TendstoLocallyUniformly (fun i => affineReturn f (c i) (s i) (t i)) (vertical d) l

private theorem returns_congr {t u : ι → ℕ} {d : ℝ} (h : Returns l f c s t d)
    (he : t =ᶠ[l] u) : Returns l f c s u d :=
  locallyUniformly_congr h (fun _ _ => he.mono fun _ hi _ _ => by rw [hi])

private theorem returns_add (hs : ∀ i, s i ≠ 0) {t u : ι → ℕ} {a b : ℝ}
    (ht : Returns l f c s t a) (hu : Returns l f c s u b) :
    Returns l f c s (fun i => t i + u i) (a + b) :=
  locallyUniformly_congr (locallyUniformly_vertical_comp ht hu)
    (fun _ _ => Eventually.of_forall fun i _ _ => (return_add (hs i) ..).symm)

private theorem return_holomorphic (hf : Differentiable ℂ f) (t : ι → ℕ) :
    D12Complex.HolomorphicOn univ (fun z => affineReturn f (c i) (s i) (t i) z) := by
  have hi : Differentiable ℂ (f^[t i]) := hf.iterate (t i)
  refine ⟨isOpen_univ, fun z _ => ?_⟩
  unfold affineReturn
  fun_prop

private theorem convergence_holomorphic (hf : Differentiable ℂ f) {t : ι → ℕ} {d : ℝ}
    (h : Returns l f c s t d) :
    HolomorphicConvergesOn l (fun _ => univ) univ
      (fun i => affineReturn f (c i) (s i) (t i)) (vertical d) := by
  refine ⟨⟨isOpen_univ, fun z _ => ?_⟩, Eventually.of_forall (fun i => return_holomorphic hf t),
    fun K hK _ => ⟨Eventually.of_forall (fun _ => subset_univ K), compact_conv h hK⟩⟩
  unfold vertical
  fun_prop

/-- Divide by the shorter return using inverse branches on compact target sets. -/
private theorem returns_sub [l.NeBot] (hf : Differentiable ℂ f) (hs : ∀ i, s i ≠ 0)
    {t u : ι → ℕ} {a b : ℝ} (ht : Returns l f c s t a) (hu : Returns l f c s u b)
    (hle : ∀ᶠ i in l, u i ≤ t i) :
    Returns l f c s (fun i => t i - u i) (a - b) := by
  have himage : vertical b '' (univ : Set ℂ) = univ := by
    apply eq_univ_of_forall
    intro z
    refine ⟨vertical (-b) z, mem_univ _, ?_⟩
    rw [vertical_add, add_neg_cancel]
    simp [vertical]
  obtain ⟨V, g, G, _, _, hg, hG, hconv, _⟩ :=
    inverseOnCompacta l _ _ _ _ (convergence_holomorphic hf hu) (vertical_injective b).injOn
  rw [himage] at hg hconv
  have hge : g = vertical (-b) := by
    funext z
    apply vertical_injective b
    rw [hg.2.2.2.2.2 (mem_univ z), vertical_add, add_neg_cancel]
    simp [vertical]
  rw [hge] at hconv
  have hGl : TendstoLocallyUniformly G (vertical (-b)) l :=
    tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
      (hconv.2.2 hK (subset_univ K)).2
  rw [sub_eq_add_neg]
  apply locallyUniformly_congr (locallyUniformly_vertical_comp ht hGl)
  intro K hK
  filter_upwards [hle, hG, (hconv.2.2 hK (subset_univ K)).1] with i hi hGi hKi z hz
  have he := hGi.2.2.2.2.2 (hKi hz)
  change affineReturn f (c i) (s i) (u i) (G i z) = z at he
  dsimp only
  conv_lhs => rw [← Nat.sub_add_cancel hi, return_add (hs i), he]

private theorem returns_zero (hs : ∀ i, s i ≠ 0) :
    Returns l f c s (fun _ => 0) 0 := by
  unfold Returns
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall fun i z _ => by simpa [return_zero (hs i), vertical]

private theorem returns_unique [l.NeBot] {t : ι → ℕ} {a b : ℝ}
    (ha : Returns l f c s t a) (hb : Returns l f c s t b) : a = b :=
  vertical_comp_eq (ha.tendstoLocallyUniformlyOn.unique hb.tendstoLocallyUniformlyOn (mem_univ 0))

end Iterates

section Reduction

variable {ι : Type} {U : Ultrafilter ι} {f : ℂ → ℂ} {c s : ι → ℂ} {T : ι → ℕ}

private abbrev Intermediate (U : Ultrafilter ι) (f : ℂ → ℂ) (c s : ι → ℂ)
    (T : ι → ℕ) :=
  ∀ (t : ι → ℕ) (Z : ι → ℂ), (∀ᶠ i in U.toFilter, 0 < t i ∧ t i < T i) →
    (∃ R : ℝ, ∀ᶠ i in U.toFilter, ‖Z i‖ ≤ R ∧
      ‖affineReturn f (c i) (s i) (t i) (Z i)‖ ≤ R) →
    ∃ θ : ℝ, 1 ≤ |θ| ∧ Returns U.toFilter f c s t θ

private theorem return_size (hs : ∀ i, s i ≠ 0) (hmid : Intermediate U f c s T)
    {t : ι → ℕ} {d : ℝ} (ht : ∀ᶠ i in U.toFilter, t i < T i)
    (hd : Returns U.toFilter f c s t d) :
    (d = 0 ∧ ∀ᶠ i in U.toFilter, t i = 0) ∨ 1 ≤ |d| := by
  have hcases := Ultrafilter.eventually_or.mp
    (Eventually.of_forall (fun i => Nat.eq_zero_or_pos (t i)) :
      ∀ᶠ i in U.toFilter, t i = 0 ∨ 0 < t i)
  rcases hcases with hzero | hpos
  · left
    have hz : t =ᶠ[U.toFilter] (fun _ => 0) := hzero
    exact ⟨returns_unique hd (returns_congr (returns_zero hs) hz.symm), hzero⟩
  · right
    obtain ⟨θ, hθ, hlim⟩ := hmid t (fun _ => 0) (hpos.and ht) ⟨1 + ‖vertical d 0‖, by
      filter_upwards [eval_estimate hd (R := 0) (ε := 1) zero_lt_one] with i hi
      have he := hi 0 (by simp)
      have htri := dist_triangle (affineReturn f (c i) (s i) (t i) 0) (vertical d 0) 0
      rw [dist_zero_right, dist_zero_right] at htri
      exact ⟨by simp only [norm_zero]; positivity, by linarith⟩⟩
    rwa [returns_unique hd hlim]

private theorem same_displacement (hf : Differentiable ℂ f) (hs : ∀ i, s i ≠ 0)
    (hmid : Intermediate U f c s T) {t u : ι → ℕ} {d : ℝ}
    (ht : ∀ᶠ i in U.toFilter, t i < T i) (hu : ∀ᶠ i in U.toFilter, u i < T i)
    (hdt : Returns U.toFilter f c s t d) (hdu : Returns U.toFilter f c s u d) :
    t =ᶠ[U.toFilter] u := by
  have aux (t u : ι → ℕ) (ht : ∀ᶠ i in U.toFilter, t i < T i)
      (hdt : Returns U.toFilter f c s t d) (hdu : Returns U.toFilter f c s u d)
      (hle : ∀ᶠ i in U.toFilter, u i ≤ t i) : t =ᶠ[U.toFilter] u := by
    have hlim := returns_sub hf hs hdt hdu hle
    rw [sub_self] at hlim
    rcases return_size hs hmid (ht.mono fun i hi => (Nat.sub_le ..).trans_lt hi) hlim
      with hzero | habs
    · filter_upwards [hzero.2, hle] with i hz hle
      omega
    · norm_num at habs
  rcases Ultrafilter.eventually_or.mp
      (Eventually.of_forall (fun i => le_total (u i) (t i)) :
        ∀ᶠ i in U.toFilter, u i ≤ t i ∨ t i ≤ u i) with hle | hle
  · exact aux t u ht hdt hdu hle
  · exact (aux u t hu hdu hdt hle).symm

private theorem step_bound {x a : ℝ} {N : ℕ} (hx : 1 < x) (hN : x ≤ (N : ℝ) + 1)
    (ha : 1 ≤ a) (ha' : a ≤ 2) (hr : x - a = 0 ∨ 1 ≤ |x - a|) :
    |x - a| ≤ N := by
  by_cases h : 0 ≤ x - a
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_neg (lt_of_not_ge h)]
    rcases hr with hr | hr
    · linarith
    · rw [abs_of_neg (lt_of_not_ge h)] at hr
      linarith

/-- Move by one step modulo the total time while reducing the displacement bound.
The same integer coefficients record the time and displacement at each step. -/
private theorem bounded_representation (hf : Differentiable ℂ f) (hs : ∀ i, s i ≠ 0)
    {p : ι → ℕ} {β : ℝ} (hpT : ∀ᶠ i in U.toFilter, 0 < p i ∧ p i < T i)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hmid : Intermediate U f c s T)
    (hp : Returns U.toFilter f c s p 1) (hT : Returns U.toFilter f c s T (-β)) :
    let q := fun i => T i - p i
    ∀ (N : ℕ) (t : ι → ℕ) (d : ℝ), (∀ᶠ i in U.toFilter, t i < T i) →
      Returns U.toFilter f c s t d → |d| ≤ N →
      ∃ m k : ℤ, m.natAbs + k.natAbs ≤ N ∧
        (∀ᶠ i in U.toFilter, (t i : ℤ) = m * (p i : ℤ) + k * (q i : ℤ)) ∧
        d = (m : ℝ) - (k : ℝ) * (1 + β) := by
  dsimp only
  let q := fun i => T i - p i
  have hq : Returns U.toFilter f c s q (-(1 + β)) := by
    convert returns_sub hf hs hT hp (hpT.mono fun _ hi => hi.2.le) using 1
    ring
  intro N
  induction N with
  | zero =>
    intro t d ht hd hN
    rcases return_size hs hmid ht hd with ⟨rfl, hz⟩ | hsize
    · exact ⟨0, 0, by simp, hz.mono fun _ hi => by simp [hi], by simp⟩
    · norm_num at hN
      norm_num [hN] at hsize
  | succ N ih =>
    intro t d ht hd hN
    rcases return_size hs hmid ht hd with ⟨rfl, hz⟩ | hsize
    · exact ⟨0, 0, by simp, hz.mono fun _ hi => by simp [hi], by simp⟩
    have hpLt := hpT.mono fun _ hi => hi.2
    by_cases hd1 : d = 1
    · subst d
      refine ⟨1, 0, by simp, (same_displacement hf hs hmid ht hpLt hd hp).mono ?_, by simp⟩
      intro i hi
      simp [hi]
    -- The complementary time at displacement −1 forces β = 0.
    by_cases hdn1 : d = -1
    · subst d
      have hpos : ∀ᶠ i in U.toFilter, 0 < t i := by
        rcases Ultrafilter.eventually_or.mp
          (Eventually.of_forall (fun i => Nat.eq_zero_or_pos (t i)) :
            ∀ᶠ i in U.toFilter, t i = 0 ∨ 0 < t i) with hz | hz
        · have he := returns_congr hd (show t =ᶠ[U.toFilter] (fun _ => 0) from hz)
          have := returns_unique he (returns_zero hs)
          norm_num at this
        · exact hz
      let r := fun i => T i - t i
      have hr := returns_sub hf hs hT hd (ht.mono fun _ hi => hi.le)
      have hrLt : ∀ᶠ i in U.toFilter, r i < T i :=
        (ht.and hpos).mono fun i ⟨hi, hj⟩ => by dsimp [r]; omega
      have hrPos : ∀ᶠ i in U.toFilter, 0 < r i := ht.mono fun i hi => by dsimp [r]; omega
      have hβ0 : β = 0 := by
        rcases return_size hs hmid hrLt hr with ⟨_, hz⟩ | hh
        · have := (hrPos.and hz).exists
          obtain ⟨i, hi, hj⟩ := this
          omega
        · rw [abs_of_nonneg (by linarith : 0 ≤ -β - (-1))] at hh
          linarith
      have hr1 : Returns U.toFilter f c s r 1 := by simpa [hβ0] using hr
      refine ⟨0, 1, by simp, ?_, by simp [hβ0]⟩
      filter_upwards [same_displacement hf hs hmid hrLt hpLt hr1 hp, ht] with i hi hti
      change T i - t i = p i at hi
      simp
      omega
    have extend (r : ι → ℕ) (e : ℝ) (j k : ℤ)
        (hr : ∀ᶠ i in U.toFilter, r i < T i)
        (he : Returns U.toFilter f c s r e)
        (hb : |e| ≤ N)
        (hk : j.natAbs + k.natAbs ≤ 1)
        (htime : ∀ᶠ i in U.toFilter,
          (t i : ℤ) = (r i : ℤ) + (j * (p i : ℤ) + k * (q i : ℤ)))
        (hdisp : d = e + ((j : ℝ) - (k : ℝ) * (1 + β))) :
        ∃ m k : ℤ, m.natAbs + k.natAbs ≤ N + 1 ∧
          (∀ᶠ i in U.toFilter, (t i : ℤ) = m * (p i : ℤ) + k * (q i : ℤ)) ∧
          d = (m : ℝ) - (k : ℝ) * (1 + β) := by
      obtain ⟨m, l, hml, htimes, hdisps⟩ := ih r e hr he hb
      refine ⟨m + j, l + k, ?_, ?_, ?_⟩
      · have h₁ := Int.natAbs_add_le m j
        have h₂ := Int.natAbs_add_le l k
        omega
      · filter_upwards [htime, htimes] with i hi hii
        rw [hi, hii]
        ring
      · rw [hdisp, hdisps]
        push_cast
        ring
    have hstep (x a : ℝ) (hx : 1 < x) (hxb : x ≤ (N : ℝ) + 1)
        (ha : 1 ≤ a) (ha' : a ≤ 2)
        {r : ι → ℕ} {e : ℝ} (hr : ∀ᶠ i in U.toFilter, r i < T i)
        (he : Returns U.toFilter f c s r e)
        (hab : |x - a| = |e|) : |e| ≤ N := by
      rw [← hab]
      apply step_bound hx hxb ha ha'
      rcases return_size hs hmid hr he with ⟨hz, _⟩ | hp
      · left
        rw [hz, abs_zero, abs_eq_zero] at hab
        exact hab
      · right
        rwa [hab]
    have hN' : |d| ≤ (N : ℝ) + 1 := by exact_mod_cast hN
    rcases le_total 0 d with hdpos | hdneg
    · rw [abs_of_nonneg hdpos] at hsize hN'
      have hx : 1 < d := lt_of_le_of_ne hsize (Ne.symm hd1)
      rcases Ultrafilter.eventually_or.mp
        (Eventually.of_forall (fun i => le_or_gt (p i) (t i)) :
          ∀ᶠ i in U.toFilter, p i ≤ t i ∨ t i < p i) with hle | hlt
      · have hr := ht.mono fun i hi => (Nat.sub_le (t i) (p i)).trans_lt hi
        have he := returns_sub hf hs hd hp hle
        refine extend _ _ 1 0 hr he (hstep d 1 hx hN' le_rfl (by norm_num) hr he rfl)
          (by decide) ?_ (by push_cast; ring)
        filter_upwards [hle] with i hi
        simp
        omega
      · have hr : ∀ᶠ i in U.toFilter, t i + q i < T i := by
          filter_upwards [hlt, hpT] with i hi hj
          dsimp [q]
          omega
        have he := returns_add hs hd hq
        refine extend _ _ 0 (-1) hr he
          (hstep d (1 + β) hx hN' (by linarith) (by linarith) hr he (by ring_nf))
          (by decide) ?_ (by push_cast; ring)
        exact Eventually.of_forall fun i => by push_cast; ring
    · rw [abs_of_nonpos hdneg] at hsize hN'
      have hx : 1 < -d := by
        apply lt_of_le_of_ne hsize
        intro he
        apply hdn1
        linarith
      rcases Ultrafilter.eventually_or.mp
        (Eventually.of_forall (fun i => le_or_gt (q i) (t i)) :
          ∀ᶠ i in U.toFilter, q i ≤ t i ∨ t i < q i) with hle | hlt
      · have hr := ht.mono fun i hi => (Nat.sub_le (t i) (q i)).trans_lt hi
        have he := returns_sub hf hs hd hq hle
        refine extend _ _ 0 1 hr he
          (hstep (-d) (1 + β) hx hN' (by linarith) (by linarith) hr he
            (by rw [← abs_neg]; congr 1; ring))
          (by decide) ?_ (by push_cast; ring)
        filter_upwards [hle] with i hi
        simp
        omega
      · have hr : ∀ᶠ i in U.toFilter, t i + p i < T i := by
          filter_upwards [hlt, hpT] with i hi hj
          dsimp [q] at hi
          omega
        have he := returns_add hs hd hp
        refine extend _ _ (-1) 0 hr he
          (hstep (-d) 1 hx hN' le_rfl (by norm_num) hr he
            (by rw [← abs_neg]; congr 1; ring))
          (by decide) ?_ (by push_cast; ring)
        exact Eventually.of_forall fun i => by push_cast; ring

end Reduction

private theorem compact_rectangle {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hord : OrdConnected I) {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ returnStrip I) :
    ∃ a b c d : ℝ, returnRectangle a b c d ⊆ returnStrip I ∧
      K ⊆ interior (returnRectangle a b c d) := by
  obtain ⟨x, hx⟩ := hne
  let L := insert x (Complex.re '' K)
  have hL : IsCompact L := (hK.image Complex.continuous_re).insert x
  have hLI : L ⊆ I := by
    rintro y (rfl | ⟨z, hz, rfl⟩)
    · exact hx
    · exact hKS hz
  obtain ⟨a₀, ha₀⟩ := hL.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b₀, hb₀⟩ := hL.exists_isGreatest (insert_nonempty _ _)
  obtain ⟨a, a', ⟨ha, ha'⟩, hIa⟩ := (mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds (hLI ha₀.1)))
  obtain ⟨b', b, ⟨hb', hb⟩, hIb⟩ := (mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds (hLI hb₀.1)))
  obtain ⟨a₁, ha₁, haa₁⟩ := exists_between ha
  obtain ⟨b₁, hbb₁, hb₁⟩ := exists_between hb
  have haI := hIa ⟨ha₁, haa₁.trans ha'⟩
  have hbI := hIb ⟨hb'.trans hbb₁, hb₁⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨a₁, b₁, -R - 1, R + 1, fun z hz => hord.out haI hbI hz.1, ?_⟩
  have heq : returnRectangle a₁ b₁ (-R - 1) (R + 1) =
      Complex.reProdIm (Icc a₁ b₁) (Icc (-R - 1) (R + 1)) := rfl
  rw [heq, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  intro z hz
  have hzi := (Complex.abs_im_le_norm z).trans (by simpa using hR hz)
  have hzl : z.re ∈ L := mem_insert_of_mem _ (mem_image_of_mem _ hz)
  exact ⟨⟨haa₁.trans_le (ha₀.2 hzl), (hb₀.2 hzl).trans_lt hbb₁⟩,
    ⟨by linarith [(abs_le.mp hzi).1], by linarith [(abs_le.mp hzi).2]⟩⟩

private theorem restricted_return_converges {ι : Type} {l : Filter ι} {f : ℂ → ℂ}
    {c s : ι → ℂ} {t : ι → ℕ} {d : ℝ} (hs : ∀ i, s i ≠ 0)
    (h : Returns l f c s t d) {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hord : OrdConnected I) :
    ReturnConverges l (returnStrip I) f (fun i z => c i + s i * z) t d := by
  intro K hK hKS
  have hK' : IsCompact (vertical d '' K) := hK.image (by unfold vertical; fun_prop)
  have hK'S : vertical d '' K ⊆ returnStrip I := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ I := hKS hz
    change (vertical d z).re ∈ I
    simpa [vertical, Complex.add_re, Complex.mul_re] using hz'
  obtain ⟨a, b, c₀, d₀, hRS, hR⟩ :=
    compact_rectangle hI hne hord (hK.union hK') (union_subset hKS hK'S)
  let R := returnRectangle a b c₀ d₀
  have hKR : K ⊆ interior R := subset_union_left.trans hR
  have hK'R : vertical d '' K ⊆ interior R := subset_union_right.trans hR
  obtain ⟨δ, hδ, hthick⟩ := hK'.exists_thickening_subset_open isOpen_interior hK'R
  have hu := compact_conv h hK
  have hev : ∀ᶠ i in l, MapsTo (affineReturn f (c i) (s i) (t i)) K (interior R) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with i hi z hz
    exact hthick (Metric.mem_thickening_iff.mpr
      ⟨vertical d z, mem_image_of_mem _ hz, (by simpa only [dist_comm] using hi z hz)⟩)
  refine ⟨a, b, c₀, d₀, hRS, hKR, fun z hz => hK'R (mem_image_of_mem _ hz), ?_, ?_⟩
  · filter_upwards [hev] with i hi z hz
    exact ⟨hKR hz, ⟨_, hi hz, chart_return (hs i) f (c i) (t i) z⟩⟩
  · apply hu.congr
    filter_upwards [hev] with i hi z hz
    exact (returnMap_eq_of_eq (chart_injective (hs i)).injOn (hi hz)
      (chart_return (hs i) f (c i) (t i) z)).symm

private theorem advance_overlap {f : ℂ → ℂ} {c s Z W : ℂ} (hs : s ≠ 0)
    {u v T : ℕ} (huv : u ≤ v) (huT : u ≤ T)
    (he : (f^[u]) (c + s * Z) = (f^[v]) (c + s * W)) :
    affineReturn f c s T Z =
      affineReturn f c s (v - u) (affineReturn f c s T W) := by
  apply chart_injective hs (c := c)
  dsimp only
  rw [chart_return hs, chart_return hs, chart_return hs, ← Function.iterate_add_apply]
  have h₁ : T = (T - u) + u := by omega
  have h₂ : v - u + T = (T - u) + v := by omega
  conv_lhs => rw [h₁, Function.iterate_add_apply, he]
  rw [h₂, Function.iterate_add_apply]

private theorem overlap_dist {A B Z W : ℂ} {b d ε : ℝ}
    (hA : dist A (vertical b Z) < ε) (hB : dist B (vertical b W) < ε)
    (hAB : dist A (vertical d B) < ε) :
    ‖Z - W - (d : ℂ) * Complex.I‖ < 3 * ε := by
  have htri₁ := dist_triangle (vertical b Z) A (vertical d (vertical b W))
  have htri₂ := dist_triangle A (vertical d B) (vertical d (vertical b W))
  have h₁ : dist (vertical d B) (vertical d (vertical b W)) = dist B (vertical b W) := by
    simp [vertical, dist_add_right]
  have h₂ : dist (vertical b Z) (vertical d (vertical b W)) =
      ‖Z - W - (d : ℂ) * Complex.I‖ := by
    rw [dist_eq_norm]
    congr 1
    unfold vertical
    ring
  rw [h₂, dist_comm (vertical b Z) A] at htri₁
  rw [h₁] at htri₂
  linarith

private theorem positive_overlap {ι : Type} {U : Ultrafilter ι}
    {f : ℂ → ℂ} {c s : ι → ℂ} {p T : ι → ℕ} {β : ℝ}
    (hf : Differentiable ℂ f) (hs : ∀ i, s i ≠ 0)
    (hpT : ∀ᶠ i in U.toFilter, 0 < p i ∧ p i < T i) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hp : Returns U.toFilter f c s p 1) (hT : Returns U.toFilter f c s T (-β))
    (hmid : Intermediate U f c s T)
    {u v : ι → ℕ} {Z W : ι → ℂ} {R : ℝ} {B : ℕ}
    (hB : 2 * R + 3 ≤ (B : ℝ))
    (ht : ∀ᶠ i in U.toFilter, u i < v i ∧ v i < T i)
    (hR : ∀ᶠ i in U.toFilter, ‖Z i‖ ≤ R ∧ ‖W i‖ ≤ R)
    (hover : ∀ᶠ i in U.toFilter,
      (f^[u i]) (c i + s i * Z i) = (f^[v i]) (c i + s i * W i)) :
    ∃ m k : ℤ, m.natAbs + k.natAbs ≤ B ∧
      (∀ᶠ i in U.toFilter,
        (v i : ℤ) - (u i : ℤ) = m * (p i : ℤ) + k * ((T i - p i : ℕ) : ℤ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.toFilter,
        ‖Z i - W i - (((m : ℝ) - (k : ℝ) * (1 + β) : ℝ) : ℂ) * Complex.I‖ < ε := by
  let t := fun i => v i - u i
  let A := fun i => affineReturn f (c i) (s i) (T i) (Z i)
  let D := fun i => affineReturn f (c i) (s i) (T i) (W i)
  have htt : ∀ᶠ i in U.toFilter, 0 < t i ∧ t i < T i := ht.mono fun i hi => by
    dsimp [t]
    omega
  have hAD : ∀ᶠ i in U.toFilter, A i = affineReturn f (c i) (s i) (t i) (D i) := by
    filter_upwards [ht, hover] with i hi he
    exact advance_overlap (hs i) hi.1.le (hi.1.trans hi.2).le he
  let L := 1 + (R + ‖((-β : ℝ) : ℂ) * Complex.I‖)
  have hAB : ∀ᶠ i in U.toFilter, ‖A i‖ ≤ L ∧ ‖D i‖ ≤ L := by
    filter_upwards [hR, eval_estimate hT (R := R) zero_lt_one] with i hi he
    have aux (z : ℂ) (hz : ‖z‖ ≤ R) : ‖affineReturn f (c i) (s i) (T i) z‖ ≤ L := by
      have ht := dist_triangle (affineReturn f (c i) (s i) (T i) z) (vertical (-β) z) 0
      rw [dist_zero_right, dist_zero_right] at ht
      have hv : ‖vertical (-β) z‖ ≤ R + ‖((-β : ℝ) : ℂ) * Complex.I‖ :=
        (norm_add_le _ _).trans (add_le_add_left hz _)
      dsimp [L]
      linarith [he z hz]
    exact ⟨aux _ hi.1, aux _ hi.2⟩
  obtain ⟨d, _, hd⟩ := hmid t D htt ⟨L, by
    filter_upwards [hAB, hAD] with i hi he
    exact ⟨hi.2, he ▸ hi.1⟩⟩
  have herror (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in U.toFilter,
      ‖Z i - W i - (d : ℂ) * Complex.I‖ < 3 * ε := by
    filter_upwards [hR, hAB, hAD, eval_estimate hT (R := R) hε,
      eval_estimate hd (R := L) hε] with i hi hAB hAD hT hd
    have hclose := hd (D i) hAB.2
    rw [← hAD] at hclose
    exact overlap_dist (hT _ hi.1) (hT _ hi.2) hclose
  have hdb : |d| ≤ (B : ℝ) := by
    obtain ⟨i, hi, he⟩ := (hR.and (herror 1 zero_lt_one)).exists
    have hnorm : ‖(d : ℂ) * Complex.I‖ = |d| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := norm_sub_le (Z i) (W i)
    have h₂ := norm_sub_le (Z i - W i) (Z i - W i - (d : ℂ) * Complex.I)
    have heq : Z i - W i - (Z i - W i - (d : ℂ) * Complex.I) = (d : ℂ) * Complex.I := by ring
    rw [heq, hnorm] at h₂
    linarith [hi.1, hi.2]
  obtain ⟨m, k, hmk, hre, hdisp⟩ :=
    bounded_representation hf hs hpT hβ hβ' hmid hp hT B t d (htt.mono fun _ hi => hi.2) hd hdb
  refine ⟨m, k, hmk, ?_, ?_⟩
  · filter_upwards [ht, hre] with i hi he
    dsimp [t] at he
    rwa [Nat.cast_sub hi.1.le] at he
  · intro ε hε
    rw [← hdisp]
    exact (herror (ε / 3) (by positivity)).mono fun _ hi => by linarith

private theorem uniform_overlap {ι : Type} {U : Ultrafilter ι}
    {f : ℂ → ℂ} {c s : ι → ℂ} {p T : ι → ℕ} {β : ℝ}
    (hf : Differentiable ℂ f) (hs : ∀ i, s i ≠ 0)
    (hpT : ∀ᶠ i in U.toFilter, 0 < p i ∧ p i < T i) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hp : Returns U.toFilter f c s p 1) (hT : Returns U.toFilter f c s T (-β))
    (hmid : Intermediate U f c s T) (S : Set ℂ) :
    ReturnOverlap U.toFilter S f (fun i z => c i + s i * z) p (fun i => T i - p i) 1 (1 + β) := by
  classical
  intro K hK _
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * R + 3)
  refine ⟨B, fun ε hε => ?_⟩
  let Q (i : ι) (u v : ℕ) (Z W : ℂ) : Prop :=
    ∃ m k : ℤ, m.natAbs + k.natAbs ≤ B ∧
      (v : ℤ) - (u : ℤ) = m * (p i : ℤ) + k * ((T i - p i : ℕ) : ℤ) ∧
      ‖Z - W - (((m : ℝ) - (k : ℝ) * (1 + β) : ℝ) : ℂ) * Complex.I‖ < ε
  let P (i : ι) (u v : ℕ) (Z W : ℂ) : Prop :=
    u < T i ∧ v < T i ∧ Z ∈ K ∧ W ∈ K ∧
      (f^[u]) (c i + s i * Z) = (f^[v]) (c i + s i * W)
  have hseq (u v : ι → ℕ) (Z W : ι → ℂ)
      (hP : ∀ᶠ i in U.toFilter, P i (u i) (v i) (Z i) (W i)) :
      ∀ᶠ i in U.toFilter, Q i (u i) (v i) (Z i) (W i) := by
    have hpos (u v : ι → ℕ) (Z W : ι → ℂ)
        (hP : ∀ᶠ i in U.toFilter, P i (u i) (v i) (Z i) (W i))
        (hord : ∀ᶠ i in U.toFilter, u i < v i) :
        ∀ᶠ i in U.toFilter, Q i (u i) (v i) (Z i) (W i) := by
      obtain ⟨m, k, hm, ht, hE⟩ := positive_overlap hf hs hpT hβ hβ' hp hT hmid hB.le
        ((hord.and hP).mono fun _ ⟨hi, hj⟩ => ⟨hi, hj.2.1⟩)
        (hP.mono fun i hi => by
          exact ⟨by simpa using hR hi.2.2.1, by simpa using hR hi.2.2.2.1⟩)
        (hP.mono fun _ hi => hi.2.2.2.2)
      filter_upwards [ht, hE ε hε] with i hi hE
      exact ⟨m, k, hm, hi, hE⟩
    have htri : ∀ᶠ i in U.toFilter, u i < v i ∨ v i < u i ∨ u i = v i :=
      Eventually.of_forall fun i => by omega
    rcases Ultrafilter.eventually_or.mp htri with huv | ho
    · exact hpos u v Z W hP huv
    rcases Ultrafilter.eventually_or.mp ho with hvu | hEq
    · have hP' : ∀ᶠ i in U.toFilter, P i (v i) (u i) (W i) (Z i) :=
        hP.mono fun _ ⟨ha, hb, hc, hd, he⟩ => ⟨hb, ha, hd, hc, he.symm⟩
      filter_upwards [hpos v u W Z hP' hvu] with i hi
      obtain ⟨m, k, hmk, htime, herr⟩ := hi
      refine ⟨-m, -k, by simpa, ?_, ?_⟩
      · calc
          (v i : ℤ) - (u i : ℤ) = -((u i : ℤ) - (v i : ℤ)) := by ring
          _ = _ := by rw [htime]; ring
      · convert herr using 1
        rw [← norm_neg]
        congr 1
        push_cast
        ring
    · obtain ⟨V, _, hKV, _, hV⟩ :=
        eventually_univalent_near_compact U.toFilter _ _ _ _
          (convergence_holomorphic hf hT) (vertical_injective (-β)).injOn
          K hK (subset_univ K)
      filter_upwards [hP, hEq, hV] with i hi he hiV
      have hM := advance_overlap (hs i) he.le hi.1.le hi.2.2.2.2
      rw [show v i - u i = 0 by omega, return_zero (hs i)] at hM
      have hZW := hiV.2.2 (hKV hi.2.2.1) (hKV hi.2.2.2.1) hM
      exact ⟨0, 0, by simp, by simp [he], by simpa [hZW]⟩
  -- An ultrafilter-large set of bad indices would supply a sequence of violating marks.
  have hall : ∀ᶠ i in U.toFilter, ∀ u v Z W, P i u v Z W → Q i u v Z W := by
    by_contra hn
    have hbad := Ultrafilter.eventually_not.mpr hn
    push Not at hbad
    have select (i : ι) : ∃ u v Z W,
        (∃ a b X Y, P i a b X Y ∧ ¬ Q i a b X Y) →
          P i u v Z W ∧ ¬ Q i u v Z W := by
      by_cases hex : ∃ a b X Y, P i a b X Y ∧ ¬ Q i a b X Y
      · obtain ⟨a, b, X, Y, hh⟩ := hex
        exact ⟨a, b, X, Y, fun _ => hh⟩
      · exact ⟨0, 0, 0, 0, fun hh => (hex hh).elim⟩
    choose u v Z W hw using select
    have hPW : ∀ᶠ i in U.toFilter, P i (u i) (v i) (Z i) (W i) ∧
        ¬ Q i (u i) (v i) (Z i) (W i) := hbad.mono hw
    obtain ⟨i, hi, hj⟩ := (hseq u v Z W (hPW.mono fun _ hi => hi.1) |>.and hPW).exists
    exact hj.2 hi
  filter_upwards [hall, hpT] with i hi hp u v Z W hu hv hZ hW he
  have htime : returnTime (p i) (T i - p i) = T i := by
    change p i + (T i - p i) = T i
    omega
  change u < returnTime (p i) (T i - p i) at hu
  change v < returnTime (p i) (T i - p i) at hv
  rw [htime] at hu hv
  simpa only [mul_one] using hi u v Z W ⟨hu, hv, hZ, hW, he⟩

/-- Two consecutive returns with the intermediate displacement test satisfy the
strip return and overlap conditions with steps `p` and `T - p`. -/
theorem consecutiveReturnOverlap : Specs.YeChenExp.COverlap.consecutiveReturnOverlap_type := by
  intro ι U f c s p T β hf hnc hs hpT hβ hβ'
  dsimp only
  intro hp hT hmid I hI hne hord
  have hq : Returns U.toFilter f c s (fun i => T i - p i) (-(1 + β)) := by
    convert returns_sub hf hs hT hp (hpT.mono fun _ hi => hi.2.le) using 1
    ring
  refine ⟨hf, hnc, hI, hne, hord, zero_lt_one, by linarith, ?_, ?_,
    restricted_return_converges hs hp hI hne hord,
    restricted_return_converges hs hq hI hne hord,
    uniform_overlap hf hs hpT hβ hβ' hp hT hmid _⟩
  · exact hpT.mono fun i hi => ⟨hi.1, Nat.sub_pos_of_lt hi.2⟩
  · intro a b c₀ d _
    refine Eventually.of_forall fun i => ⟨univ, subset_univ _, ⟨⟨isOpen_univ, ?_⟩,
      (chart_injective (hs i)).injOn⟩⟩
    intro z _
    fun_prop

end YeChenExp
