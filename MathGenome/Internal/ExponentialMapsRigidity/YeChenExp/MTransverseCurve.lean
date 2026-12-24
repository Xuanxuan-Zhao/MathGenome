import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTransverseCurve
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeRank
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

open Filter Set Metric
open scoped Topology BigOperators ContDiff

namespace YeChenExp.MTransverseCurve

open Specs.YeChenExp.MCompactSetup Specs.YeChenExp.Limits Specs.YeChenExp.MTransverseCurve
open MAffineTimes (affine_zero affine_neg affine_translation)
open MCompactSetup (normalizedConverges_iff_closedBall mem_affineTimes_iff)
open private normalized_limit_unique from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

theorem positive_translation : positive_translation_type := by
  intro c μ ultra d s j a hj ha
  have hs : (∀ᶠ n in freeFilter ultra, 0 < j n) ∨
      (∀ᶠ n in freeFilter ultra, j n < 0) ∨ (∀ᶠ n in freeFilter ultra, j n = 0) := by
    have h : ∀ᶠ n in freeFilter ultra, 0 < j n ∨ j n < 0 ∨ j n = 0 :=
      Filter.Eventually.of_forall fun n => by omega
    rcases (Ultrafilter.eventually_or (f := ultra.1)).mp h with h | h
    · exact Or.inl h
    · exact Or.inr ((Ultrafilter.eventually_or (f := ultra.1)).mp h)
  rcases hs with h | h | h
  · exact ⟨j, a, h, hj, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨fun n => -j n, -a, h.mono fun n hn => neg_pos.mpr hn, ?_, Or.inr ⟨rfl, rfl⟩⟩
    simpa using affine_neg d s j 1 a hj
  · have hl := MCompactSetup.HasAffineLimit.congr_time hj h
    have he := congrFun (normalized_limit_unique hl.2.2 (affine_zero d s).2.2) 0
    exact (ha (by simpa using he)).elim

private theorem ratio_limit (j P : ℕ → ℤ) (hP : ∀ᶠ n in freeFilter ultra, 0 < P n)
    (hj : EventuallyBoundedBy (freeFilter ultra) (fun n => |(j n : ℝ)|)
      (fun n => (P n : ℝ))) :
    ∃ r : ℝ, Tendsto (time_ratio j P) (freeFilter ultra) (𝓝 r) := by
  obtain ⟨C, _, hC⟩ := hj
  have hmem : closedBall (0 : ℝ) C ∈ ultra.1.map (time_ratio j P) := by
    change ∀ᶠ n in freeFilter ultra, time_ratio j P n ∈ closedBall 0 C
    filter_upwards [hP, hC] with n hn h
    have hh : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast hn
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, time_ratio, abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr h
  obtain ⟨r, _, hr⟩ := (isCompact_closedBall (0 : ℝ) C).ultrafilter_le_nhds' _ hmem
  exact ⟨r, hr⟩

private theorem rank_graph (d : CompactData c μ) (s : Rescaling ultra)
    {p q P : ℕ → ℤ} {a b : ℂ} {r u : ℝ} (L : ℂ →ₗ[ℝ] ℝ)
    (ha : a ≠ 0) (hind : LinearIndependent ℝ ![a, b])
    (hpos : ∀ᶠ n in freeFilter ultra, 0 < P n) {A B : ℂ}
    (hP : HasAffineLimit d s P A B)
    (hp : HasAffineLimit d s p 1 a) (hq : HasAffineLimit d s q 1 b)
    (hpB : EventuallyBoundedBy (freeFilter ultra) (fun n => |(p n : ℝ)|) (fun n => (P n : ℝ)))
    (hqB : EventuallyBoundedBy (freeFilter ultra) (fun n => |(q n : ℝ)|) (fun n => (P n : ℝ)))
    (hr : Tendsto (time_ratio p P) (freeFilter ultra) (𝓝 r))
    (hu : Tendsto (time_ratio q P) (freeFilter ultra) (𝓝 u))
    (hLa : L a = r) (hLb : L b = u) :
    RecoversTime d s P L := by
  intro j β hj hjB
  obtain ⟨w, hw⟩ := ratio_limit j P hpos hjB
  suffices he : L β = w by simpa only [he] using hw
  by_contra hne
  have hdep := MTimeRank.time_rank d s p a hp ha P A B hpos hP
    ![p,q,j] ![r,u,w] ![a,b,β]
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption)
  apply hdep
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  rw [Fin.sum_univ_three] at hf
  change f 0 • (r,a) + f 1 • (u,b) + f 2 • (w,β) = 0 at hf
  have h₁ : f 0 * r + f 1 * u + f 2 * w = 0 := congrArg Prod.fst hf
  have h₂ : f 0 • a + f 1 • b + f 2 • β = 0 := congrArg Prod.snd hf
  have h₃ := congrArg L h₂
  simp only [map_add, map_smul, map_zero, hLa, hLb, smul_eq_mul] at h₃
  have hlast : f 2 = 0 := by
    apply (mul_eq_zero.mp (show f 2 * (L β - w) = 0 by linarith)).resolve_right
    exact sub_ne_zero.mpr hne
  have hab := Fintype.linearIndependent_iff.mp hind ![f 0, f 1]
    (by simpa [Fin.sum_univ_two, hlast] using h₂)
  fin_cases i
  · exact hab 0
  · exact hab 1
  · exact hlast

private theorem overlap_height (d : CompactData c μ) (s : Rescaling ultra)
    {P j : ℕ → ℤ} {A B β : ℂ} (hP : ∀ᶠ n in freeFilter ultra, 0 < P n)
    (hPa : HasAffineLimit d s P A B) (hj : HasAffineLimit d s j 1 β) (hβ : β ≠ 0)
    (L : ℂ →ₗ[ℝ] ℝ) (hL : RecoversTime d s P L) :
    HeightAgrees d s P L := by
  classical
  intro C R ε hε
  by_contra! h
  have he : ∀ᶠ n in freeFilter ultra, ∃ (t u : ℤ) (z w : ℂ),
      |(t : ℝ)| ≤ C * (P n : ℝ) ∧ |(u : ℝ)| ≤ C * (P n : ℝ) ∧
      z ∈ closedBall 0 R ∧ w ∈ closedBall 0 R ∧
      phi d s n t z = phi d s n u w ∧
      ε ≤ |chart_height L P n t z - chart_height L P n u w| := by
    exact Ultrafilter.frequently_iff_eventually.mp h
  let defaultWitness : ℤ × ℤ × ℂ × ℂ := (0, 0, 0, 0)
  let W (n : ℕ) (x : ℤ × ℤ × ℂ × ℂ) : Prop :=
    |(x.1 : ℝ)| ≤ C * (P n : ℝ) ∧ |(x.2.1 : ℝ)| ≤ C * (P n : ℝ) ∧
    x.2.2.1 ∈ closedBall 0 R ∧ x.2.2.2 ∈ closedBall 0 R ∧
    phi d s n x.1 x.2.2.1 = phi d s n x.2.1 x.2.2.2 ∧
    ε ≤ |chart_height L P n x.1 x.2.2.1 - chart_height L P n x.2.1 x.2.2.2|
  let f (n : ℕ) := if hx : ∃ x, W n x then hx.choose else defaultWitness
  let t n := (f n).1
  let u n := (f n).2.1
  let z n := (f n).2.2.1
  let w n := (f n).2.2.2
  have hf : ∀ᶠ n in freeFilter ultra, W n (f n) := by
    filter_upwards [he] with n hn
    obtain ⟨t, u, z, w, h⟩ := hn
    have hx : ∃ x, W n x := ⟨(t,u,z,w), h⟩
    simpa only [f, dite_eq_left hx] using hx.choose_spec
  obtain ⟨haff, heq⟩ := MOverlap.overlap_affine d s P A B hP hPa t u z w C R
    (hf.mono fun n h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)
  let k n := t n - u n
  obtain ⟨a, b, hk⟩ := (mem_affineTimes_iff d s k).mp haff
  have hka : a = 1 := affine_translation d s j β hj hβ k a b hk
  subst a
  have hkB : EventuallyBoundedBy (freeFilter ultra) (fun n => |(k n : ℝ)|)
      (fun n => (P n : ℝ)) := by
    refine ⟨2 * |C| + 1, by positivity, ?_⟩
    filter_upwards [hf, hP] with n hn hpn
    have hp' : 0 ≤ (P n : ℝ) := by exact_mod_cast hpn.le
    rw [show (k n : ℝ) = (t n : ℝ) - (u n : ℝ) by simp [k]]
    calc
      _ ≤ |(t n : ℝ)| + |(u n : ℝ)| := abs_sub .. 
      _ ≤ (2 * C) * (P n : ℝ) := by linarith [hn.1, hn.2.1]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hp'
  have htime := hL k b hk hkB
  let S := max 1 R
  have hConv := ((normalizedConverges_iff_closedBall d s k _).mp hk.2.2 S
    (zero_lt_one.trans_le (le_max_left 1 R))).2
  have hdiff : Tendsto (fun n => w n - z n) (freeFilter ultra) (𝓝 b) := by
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [hf, heq, (tendstoUniformlyOn_iff.mp hConv) e he] with n hn hh hconv
    have hx := hconv (z n) (closedBall_subset_closedBall (le_max_right 1 R) hn.2.2.1)
    change normalizedReturn d s n (k n) (z n) = w n at hh
    change dist (1 * z n + b) (normalizedReturn d s n (k n) (z n)) < e at hx
    rw [hh, one_mul] at hx
    rw [dist_eq_norm] at hx ⊢
    rw [show w n - z n - b = -(z n + b - w n) by abel, norm_neg]
    exact hx
  have hcoord := (L.continuous_of_finiteDimensional.tendsto b).comp hdiff
  have hlim := htime.sub hcoord
  have hsmall := (Metric.tendsto_nhds.mp hlim) ε hε
  let : (freeFilter ultra).NeBot := ultra.1.neBot
  obtain ⟨n, hn, hsmall⟩ := (hf.and hsmall).exists
  have hh : time_ratio k P n - L (w n - z n) =
      chart_height L P n (t n) (z n) - chart_height L P n (u n) (w n) := by
    simp only [time_ratio, k, Int.cast_sub, sub_div, chart_height, map_sub]
    ring
  have hh' : |time_ratio k P n - L (w n - z n)| < ε := by
    simpa only [zero_sub, Real.dist_eq, abs_neg, Function.comp_apply, sub_self, sub_zero] using hsmall
  rw [hh] at hh'
  exact (not_lt_of_ge hn.2.2.2.2.2) hh'

theorem return_functional : return_functional_type := by
  intro c μ ultra d s p q a b hpos hp hq hind P
  have hPpos : ∀ᶠ n in freeFilter ultra, 0 < P n :=
    hpos.mono fun n hn => hn.1.trans_le (le_max_left ..)
  have hcases : (∀ᶠ n in freeFilter ultra, p n = P n) ∨
      (∀ᶠ n in freeFilter ultra, q n = P n) := by
    apply Ultrafilter.eventually_or.mp
    exact Filter.Eventually.of_forall fun n => (max_cases (p n) (q n)).imp (fun h => h.1.symm) (fun h => h.1.symm)
  have hPa : ∃ B, HasAffineLimit d s P 1 B := by
    rcases hcases with h | h
    · exact ⟨a, MCompactSetup.HasAffineLimit.congr_time hp h⟩
    · exact ⟨b, MCompactSetup.HasAffineLimit.congr_time hq h⟩
  obtain ⟨B, hPa⟩ := hPa
  have hpB : EventuallyBoundedBy (freeFilter ultra) (fun n => |(p n : ℝ)|)
      (fun n => (P n : ℝ)) := by
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hpos] with n hn
    have hp' : (0 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hn.1.le
    rw [one_mul, abs_of_nonneg hp']
    exact_mod_cast (le_max_left (p n) (q n))
  have hqB : EventuallyBoundedBy (freeFilter ultra) (fun n => |(q n : ℝ)|)
      (fun n => (P n : ℝ)) := by
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hpos] with n hn
    have hq' : (0 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hn.2.le
    rw [one_mul, abs_of_nonneg hq']
    exact_mod_cast (le_max_right (p n) (q n))
  obtain ⟨r, hr⟩ := ratio_limit p P hPpos hpB
  obtain ⟨u, hu⟩ := ratio_limit q P hPpos hqB
  let : (freeFilter ultra).NeBot := ultra.1.neBot
  have hr₀ : 0 ≤ r := by
    apply ge_of_tendsto hr
    filter_upwards [hpos, hPpos] with n hn hPn
    exact div_nonneg (by exact_mod_cast hn.1.le) (by exact_mod_cast hPn.le)
  have hu₀ : 0 ≤ u := by
    apply ge_of_tendsto hu
    filter_upwards [hpos, hPpos] with n hn hPn
    exact div_nonneg (by exact_mod_cast hn.2.le) (by exact_mod_cast hPn.le)
  have hone : r = 1 ∨ u = 1 := by
    rcases hcases with h | h
    · left
      apply tendsto_nhds_unique hr (tendsto_const_nhds.congr' ?_)
      filter_upwards [h, hPpos] with n hn hPn
      have hh : (P n : ℝ) ≠ 0 := by exact_mod_cast hPn.ne'
      simp [time_ratio, hn, hh]
    · right
      apply tendsto_nhds_unique hu (tendsto_const_nhds.congr' ?_)
      filter_upwards [h, hPpos] with n hn hPn
      have hh : (P n : ℝ) ≠ 0 := by exact_mod_cast hPn.ne'
      simp [time_ratio, hn, hh]
  have hsum : 0 < r + u := by rcases hone with h | h <;> linarith
  let E := basisOfLinearIndependentOfCardEqFinrank hind (by simp [Complex.finrank_real_complex])
  have hE : (E : Fin 2 → ℂ) = ![a,b] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let L : ℂ →ₗ[ℝ] ℝ := E.constr ℝ ![r,u]
  have hLa : L a = r := by
    have hh := E.constr_basis ℝ ![r,u] 0
    rwa [hE] at hh
  have hLb : L b = u := by
    have hh := E.constr_basis ℝ ![r,u] 1
    rwa [hE] at hh
  have hLne : L ≠ 0 := by
    intro h
    simp [h] at hLa hLb
    linarith
  have ha : a ≠ 0 := hind.ne_zero 0
  have hrec := rank_graph d s L ha hind hPpos hPa hp hq hpB hqB hr hu hLa hLb
  let v : ℂ := (u / (r + u)) • a - (r / (r + u)) • b
  have hvL : L v = 0 := by
    simp only [v, map_sub, map_smul, hLa, hLb, smul_eq_mul]
    ring
  have hv : v ≠ 0 := by
    intro he
    have hh := Fintype.linearIndependent_iff.mp hind
      ![u / (r + u), -(r / (r + u))]
      (by simpa [v, Fin.sum_univ_two, sub_eq_add_neg] using he)
    have h₀ : u / (r + u) = 0 := hh 0
    have h₁ : -(r / (r + u)) = 0 := hh 1
    have hu' := (div_eq_zero_iff.mp h₀).resolve_right hsum.ne'
    have hr' := (div_eq_zero_iff.mp (neg_eq_zero.mp h₁)).resolve_right hsum.ne'
    linarith
  refine ⟨L, v, hLne, hv, hvL, hrec, overlap_height d s hPpos hPa hp ha L hrec, ?_⟩
  have hs := hr.add hu
  have hvlim : Tendsto (fun n =>
      (time_ratio q P n / (time_ratio p P n + time_ratio q P n)) • a -
      (time_ratio p P n / (time_ratio p P n + time_ratio q P n)) • b)
      (freeFilter ultra) (𝓝 v) :=
    ((hu.div hs hsum.ne').smul (tendsto_const_nhds (x := a))).sub
      ((hr.div hs hsum.ne').smul (tendsto_const_nhds (x := b)))
  refine hvlim.congr' ?_
  filter_upwards [hPpos] with n hn
  have hh : (P n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [transverse_direction, time_ratio]
  rw [← add_div, div_div_div_cancel_right₀ hh, div_div_div_cancel_right₀ hh]


/-- Choose the shortest collision in parameter length, bounded away from the
diagonal by the Lebesgue number of a cover by injectivity neighborhoods. -/
private theorem shortest_closed_subarc (f : ℝ → ℂ) {T : ℝ} (hT : 0 < T)
    (hc : Continuous f) (hclose : f 0 = f T)
    (hinj : ∀ t ∈ Icc 0 T, ∃ U ∈ 𝓝 t, InjOn f U) :
    ∃ x ∈ Icc 0 T, ∃ y ∈ Icc 0 T, x < y ∧ f x = f y ∧ InjOn f (Ico x y) := by
  classical
  choose U hU hi using fun t : Icc (0 : ℝ) T => hinj t t.property
  have hcover : Icc 0 T ⊆ ⋃ t, interior (U t) := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t,ht⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨t,ht⟩)⟩
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric isCompact_Icc (fun _ => isOpen_interior) hcover
  have hgap : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x < y → f x = f y → δ ≤ y - x := by
    intro x hx y hy hxy he
    by_contra! h
    obtain ⟨i, hi'⟩ := hball x hx
    have hxb : x ∈ ball x δ := mem_ball_self hδ
    have hyb : y ∈ ball x δ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
      exact h
    exact hxy.ne ((hi i) (interior_subset (hi' hxb)) (interior_subset (hi' hyb)) he)
  let S : Set (ℝ × ℝ) :=
    (Icc 0 T ×ˢ Icc 0 T) ∩ ({p | δ ≤ p.2 - p.1} ∩ {p | f p.1 = f p.2})
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
        (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)))
  have hS₀ : (0,T) ∈ S :=
    ⟨⟨⟨le_rfl,hT.le⟩, ⟨hT.le,le_rfl⟩⟩, hgap 0 ⟨le_rfl,hT.le⟩ T ⟨hT.le,le_rfl⟩ hT hclose,
      hclose⟩
  obtain ⟨⟨x,y⟩, hxy, hmin⟩ := hS.exists_isMinOn ⟨_,hS₀⟩
    (continuous_snd.sub continuous_fst).continuousOn
  have hxy' : x < y := by linarith [show δ ≤ y - x from hxy.2.1]
  refine ⟨x, hxy.1.1, y, hxy.1.2, hxy', hxy.2.2, ?_⟩
  intro a ha b hb he
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha he.symm (le_of_not_ge hab)).symm
  by_contra h
  have hab' : a < b := lt_of_le_of_ne hab h
  have ha' : a ∈ Icc 0 T := ⟨hxy.1.1.1.trans ha.1, ha.2.le.trans hxy.1.2.2⟩
  have hb' : b ∈ Icc 0 T := ⟨hxy.1.1.1.trans hb.1, hb.2.le.trans hxy.1.2.2⟩
  have hp : (a,b) ∈ S := ⟨⟨ha',hb'⟩, hgap a ha' b hb' hab' he, he⟩
  have hh : y - x ≤ b - a := hmin hp
  linarith [ha.1, hb.2]
  
private def modularTime (p q j : ℤ) : ℤ :=
  (j * p) % (p + q)

private theorem modularTime_bounds {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (j : ℤ) :
    0 ≤ modularTime p q j ∧ modularTime p q j < p + q :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

private theorem modularTime_step {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (j : ℤ) :
    modularTime p q (j + 1) - modularTime p q j = p ∨
    modularTime p q (j + 1) - modularTime p q j = -q := by
  have h := modularTime_bounds hp hq j
  have hn : modularTime p q (j + 1) = (modularTime p q j + p) % (p + q) := by
    simp [modularTime, add_mul, Int.emod_add_emod]
  rw [hn]
  by_cases hh : modularTime p q j + p < p + q
  · left
    rw [Int.emod_eq_of_lt (by omega) hh]
    omega
  · right
    have hh' : 0 ≤ modularTime p q j + p - (p + q) := by omega
    have hh'' : modularTime p q j + p - (p + q) < p + q := by omega
    have he : (modularTime p q j + p) % (p + q) = modularTime p q j + p - (p + q) := by
      rw [← Int.sub_emod_right, Int.emod_eq_of_lt hh' hh'']
    omega

private theorem modularTime_period (p q j : ℤ) :
    modularTime p q (j + (p + q)) = modularTime p q j := by
  simp [modularTime, add_mul, Int.mul_comm (p + q) p]


/-- Assemble the segments on the real line, with the parameter increasing by
one on each successive segment. -/
private def segmentPath (e : ℤ → ℝ → ℂ) (x : ℝ) : ℂ :=
  e ⌊x⌋ (x - (⌊x⌋ : ℤ))

private theorem segmentPath_eq (e : ℤ → ℝ → ℂ)
    (hj : ∀ j, e j 1 = e (j + 1) 0) (i : ℤ) :
    EqOn (segmentPath e) (fun x => e i (x - i)) (Icc (i : ℝ) ((i : ℝ) + 1)) := by
  intro x hx
  rcases hx.2.lt_or_eq with h | rfl
  · simp [segmentPath, Int.floor_eq_on_Ico i x ⟨hx.1,h⟩]
  · have he : ⌊(i : ℝ) + 1⌋ = i + 1 := by simp
    simp [segmentPath, he, hj]

private theorem segmentPath_period (e : ℤ → ℝ → ℂ) (T : ℤ)
    (hper : ∀ j, e (j + T) = e j) :
    Function.Periodic (segmentPath e) (T : ℝ) := by
  intro x
  simp only [segmentPath, Int.floor_add_intCast, hper, Int.cast_add]
  congr 1
  ring

private theorem segmentPath_germs (e : ℤ → ℝ → ℂ)
    (hj : ∀ j, e j 1 = e (j + 1) 0) (x : ℝ) :
    ∃ i j : ℤ, ∃ δ > (0 : ℝ),
      x ∈ Icc (i : ℝ) ((i : ℝ) + 1) ∧ x ∈ Icc (j : ℝ) ((j : ℝ) + 1) ∧
      EqOn (segmentPath e) (fun y => e i (y - i)) (Icc (x - δ) x) ∧
      EqOn (segmentPath e) (fun y => e j (y - j)) (Icc x (x + δ)) := by
  let j := ⌊x⌋
  have hx : (j : ℝ) ≤ x := Int.floor_le x
  have hx' : x < (j : ℝ) + 1 := Int.lt_floor_add_one x
  rcases hx.lt_or_eq with h | he
  · let δ := min (x - j) (j + 1 - x)
    have hd : 0 < δ := lt_min (by linarith) (by linarith)
    have hd₁ : δ ≤ x - j := min_le_left ..
    have hd₂ : δ ≤ j + 1 - x := min_le_right ..
    refine ⟨j,j,δ,hd,⟨hx,hx'.le⟩,⟨hx,hx'.le⟩,
      ?_, ?_⟩
    · refine (segmentPath_eq e hj j).mono ?_
      intro y hy
      exact ⟨by linarith [hy.1], hy.2.trans hx'.le⟩
    · refine (segmentPath_eq e hj j).mono ?_
      intro y hy
      exact ⟨hx.trans hy.1, by linarith [hy.2]⟩
  · refine ⟨j-1,j,1,zero_lt_one,?_,⟨hx,hx'.le⟩,?_,?_⟩
    · simp [← he]
    · apply (segmentPath_eq e hj (j-1)).mono
      intro y hy
      simp only [Int.cast_sub, Int.cast_one, sub_add_cancel, he] at *
      exact hy
    · exact (segmentPath_eq e hj j).mono (by rw [he])

private theorem continuous_of_oneSided_germs (f : ℝ → ℂ)
    (h : ∀ x, ∃ δ > (0 : ℝ), ∃ l r : ℝ → ℂ,
      ContinuousAt l x ∧ ContinuousAt r x ∧
      EqOn l f (Icc (x - δ) x) ∧ EqOn r f (Icc x (x + δ))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨δ,hδ,l,r,hl,hr,el,er⟩ := h x
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · have he : l =ᶠ[𝓝[Iic x] x] f := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show x - δ < x by linarith))] with y hy₁ hy₂
      exact el (show y ∈ Icc (x - δ) x from ⟨hy₂.le,hy₁⟩)
    exact hl.continuousWithinAt.congr_of_eventuallyEq he.symm
      (el (show x ∈ Icc (x - δ) x from ⟨by linarith, le_rfl⟩)).symm
  · have he : r =ᶠ[𝓝[Ici x] x] f := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show x < x + δ by linarith))] with y hy₁ hy₂
      exact er (show y ∈ Icc x (x + δ) from ⟨hy₁,hy₂.le⟩)
    exact hr.continuousWithinAt.congr_of_eventuallyEq he.symm
      (er (show x ∈ Icc x (x + δ) from ⟨le_rfl, by linarith⟩)).symm

private def modularPoint (p q : ℤ) (a b : ℂ) (j : ℤ) : ℂ :=
  (-((modularTime p q j : ℝ) / ((p : ℝ) + (q : ℝ)))) • (a + b)

private theorem modularPoint_bound {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (a b : ℂ)
    (j : ℤ) : ‖modularPoint p q a b j‖ ≤ ‖a + b‖ := by
  obtain ⟨h₀, h₁⟩ := modularTime_bounds hp hq j
  have ht₀ : (0 : ℝ) ≤ (modularTime p q j : ℝ) := by exact_mod_cast h₀
  have ht₁ : (modularTime p q j : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast h₁
  have ht : (0 : ℝ) < (p : ℝ) + (q : ℝ) := lt_of_le_of_lt ht₀ ht₁
  rw [modularPoint, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg ht₀ ht.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one ht).mpr ht₁.le)

private theorem modularPoint_step {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (a b : ℂ)
    (j : ℤ) :
    let d := modularTime p q (j + 1) - modularTime p q j
    let w := ((q : ℝ) / ((p : ℝ) + (q : ℝ))) • a -
      ((p : ℝ) / ((p : ℝ) + (q : ℝ))) • b
    (d = p ∧ modularPoint p q a b (j + 1) + a - modularPoint p q a b j = w) ∨
    (d = -q ∧ modularPoint p q a b (j + 1) - b - modularPoint p q a b j = w) := by
  dsimp
  have ht : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast (Int.add_pos hp hq)
  rcases modularTime_step hp hq j with h | h
  · left
    refine ⟨h, ?_⟩
    have hh : (modularTime p q (j + 1) : ℝ) - (modularTime p q j : ℝ) = p := by
      exact_mod_cast h
    simp only [modularPoint, smul_add]
    have hc : -((modularTime p q (j + 1) : ℝ) / ((p : ℝ) + (q : ℝ))) -
        -((modularTime p q j : ℝ) / ((p : ℝ) + (q : ℝ))) =
        -(p : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      field_simp
      linarith
    have hsum : -((p : ℝ) / ((p : ℝ) + (q : ℝ))) + 1 =
        (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      field_simp
      ring
    calc
      _ = (-(p : ℝ) / ((p : ℝ) + (q : ℝ))) • a +
          (-(p : ℝ) / ((p : ℝ) + (q : ℝ))) • b + a := by rw [← hc]; module
      _ = ((-(p : ℝ) / ((p : ℝ) + (q : ℝ))) + 1) • a +
          (-(p : ℝ) / ((p : ℝ) + (q : ℝ))) • b := by rw [add_smul, one_smul]; abel
      _ = _ := by simp only [neg_div, hsum, neg_smul, sub_eq_add_neg, Complex.real_smul]
  · right
    refine ⟨h, ?_⟩
    have hh : (modularTime p q (j + 1) : ℝ) - (modularTime p q j : ℝ) = -(q : ℝ) := by
      exact_mod_cast h
    simp only [modularPoint, smul_add]
    have hc : -((modularTime p q (j + 1) : ℝ) / ((p : ℝ) + (q : ℝ))) -
        -((modularTime p q j : ℝ) / ((p : ℝ) + (q : ℝ))) =
        (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      field_simp
      linarith
    have hsum : (q : ℝ) / ((p : ℝ) + (q : ℝ)) - 1 =
        -(p : ℝ) / ((p : ℝ) + (q : ℝ)) := by
      field_simp
      ring
    calc
      _ = ((q : ℝ) / ((p : ℝ) + (q : ℝ))) • a +
          ((q : ℝ) / ((p : ℝ) + (q : ℝ))) • b - b := by rw [← hc]; module
      _ = ((q : ℝ) / ((p : ℝ) + (q : ℝ))) • a +
          (((q : ℝ) / ((p : ℝ) + (q : ℝ))) - 1) • b := by module
      _ = _ := by simp only [hsum, neg_div, neg_smul, sub_eq_add_neg, Complex.real_smul]

private def modularEdge (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (p q : ℤ) (a b : ℂ) (j : ℤ) (r : ℝ) : ℂ :=
  let z := modularPoint p q a b
  let t := modularTime p q
  z j + r • (normalizedReturn d s n (t (j + 1) - t j) (z (j + 1)) - z j)

private theorem edges_converge (d : CompactData c μ) (s : Rescaling ultra)
    {p q : ℕ → ℤ} {a b v : ℂ}
    (hpos : ∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n)
    (hp : HasAffineLimit d s p 1 a) (hq : HasAffineLimit d s q 1 b)
    (hv : Tendsto (transverse_direction p q a b) (freeFilter ultra) (𝓝 v))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in freeFilter ultra, ∀ j : ℤ,
      ‖modularEdge d s n (p n) (q n) a b j 1 - modularPoint (p n) (q n) a b j - v‖ < ε := by
  let R := ‖a + b‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hq' : HasAffineLimit d s (fun n => -q n) 1 (-b) := by
    simpa using affine_neg d s q 1 b hq
  have hpc := ((normalizedConverges_iff_closedBall d s p _).mp hp.2.2 R hR).2
  have hqc := ((normalizedConverges_iff_closedBall d s _ _).mp hq'.2.2 R hR).2
  have hh : 0 < ε / 2 := by positivity
  filter_upwards [hpos, (tendstoUniformlyOn_iff.mp hpc) _ hh,
    (tendstoUniformlyOn_iff.mp hqc) _ hh, (Metric.tendsto_nhds.mp hv) _ hh]
    with n hn hp' hq' hv' j
  let z := modularPoint (p n) (q n) a b
  let t := modularTime (p n) (q n)
  let F := normalizedReturn d s n (t (j + 1) - t j)
  have hzn : z (j + 1) ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff]
    exact (modularPoint_bound hn.1 hn.2 a b (j+1)).trans (by dsimp [R]; linarith)
  have hdir : ‖F (z (j + 1)) - z j - transverse_direction p q a b n‖ < ε / 2 := by
    rcases modularPoint_step hn.1 hn.2 a b j with ⟨ht,he⟩ | ⟨ht,he⟩
    · change z (j + 1) + a - z j = transverse_direction p q a b n at he
      change t (j + 1) - t j = p n at ht
      dsimp [F]
      rw [ht, ← he]
      have hc := hp' (z (j+1)) hzn
      rw [one_mul, dist_eq_norm, norm_sub_rev] at hc
      rwa [show normalizedReturn d s n (p n) (z (j + 1)) - z j -
        (z (j + 1) + a - z j) = normalizedReturn d s n (p n) (z (j+1)) -
        (z (j + 1) + a) by abel]
    · change z (j + 1) - b - z j = transverse_direction p q a b n at he
      change t (j + 1) - t j = -q n at ht
      dsimp [F]
      rw [ht, ← he]
      have hc := hq' (z (j+1)) hzn
      rw [one_mul, dist_eq_norm, norm_sub_rev, ← sub_eq_add_neg] at hc
      rwa [show normalizedReturn d s n (-q n) (z (j + 1)) - z j -
        (z (j + 1) - b - z j) = normalizedReturn d s n (-q n) (z (j+1)) -
        (z (j + 1) - b) by abel]
  rw [dist_eq_norm] at hv'
  change ‖z j + (1 : ℝ) • (F (z (j+1)) - z j) - z j - v‖ < ε
  rw [one_smul, add_comm (z j), sub_add_cancel]
  calc
    _ ≤ ‖F (z (j + 1)) - z j - transverse_direction p q a b n‖ +
      ‖transverse_direction p q a b n - v‖  := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (F (z (j + 1)) - z j - transverse_direction p q a b n)
          (transverse_direction p q a b n - v)
    _ < ε := by linarith


open private phi_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MOverlap
open private normalized_holomorphic orbitDomain_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes

private theorem phi_comp_return (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {t u : ℤ} {z : ℂ}
    (hz : z ∈ orbitDomain d s n (t - u))
    (hu : normalizedReturn d s n (t - u) z ∈ orbitDomain d s n u) :
    phi d s n u (normalizedReturn d s n (t - u) z) = phi d s n t z := by
  have h := (MAffineTimes.compose_orbit d s n (t-u) u z hz hu).2
  rw [sub_add_cancel] at h
  have hh := congrArg (tau d.x s n) h.symm
  simpa only [normalizedReturn, Function.comp_apply, MCompactSetup.tau_tauInv] using hh

private theorem chart_contDiffAt (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {t : ℤ} {R : ℝ} {z : ℂ} (hR : ball 0 R ⊆ orbitDomain d s n t)
    (hz : z ∈ ball 0 R) : ContDiffAt ℝ ∞ (phi d s n t) z := by
  have hh := (phi_univalent d s n t hR).1
  have hd : DifferentiableOn ℂ (phi d s n t) (ball 0 R) :=
    fun w hw => (hh.2 w hw).differentiableWithinAt
  have hh : ContDiffAt ℂ ∞ (phi d s n t) z :=
    (hd.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt
  exact hh.restrict_scalars ℝ

private theorem native_height (d : CompactData c μ) (s : Rescaling ultra)
    {p q : ℕ → ℤ} {a b : ℂ}
    (hpos : ∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n)
    (hp : HasAffineLimit d s p 1 a) (hq : HasAffineLimit d s q 1 b)
    (L : ℂ →ₗ[ℝ] ℝ)
    (hL : RecoversTime d s (fun n => max (p n) (q n)) L)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in freeFilter ultra, ∀ j : ℤ,
      |chart_height L (fun n => max (p n) (q n)) n (modularTime (p n) (q n) j)
        (modularPoint (p n) (q n) a b j)| < ε := by
  let P n := max (p n) (q n)
  have hbdd (r : ℕ → ℤ) (hr : ∀ᶠ n in freeFilter ultra, 0 ≤ r n ∧ r n ≤ P n) :
      EventuallyBoundedBy (freeFilter ultra) (fun n => |(r n : ℝ)|)
        (fun n => (P n : ℝ)) := by
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hr] with n hn
    have h₀ : (0 : ℝ) ≤ (r n : ℝ) := by exact_mod_cast hn.1
    rw [abs_of_nonneg h₀, one_mul]
    exact_mod_cast hn.2
  have hpr := hL p a hp (hbdd p (hpos.mono fun n h => ⟨h.1.le, le_max_left ..⟩))
  have hqr := hL q b hq (hbdd q (hpos.mono fun n h => ⟨h.2.le, le_max_right ..⟩))
  have ht : Tendsto (fun n => (time_ratio p P n + time_ratio q P n) - L (a + b))
      (freeFilter ultra) (𝓝 0) := by
    simpa only [map_add, sub_self] using (hpr.add hqr).sub
      (tendsto_const_nhds (x := L (a + b)))
  filter_upwards [hpos, (Metric.tendsto_nhds.mp ht) ε hε] with n hn he j
  let t := modularTime (p n) (q n) j
  let T : ℝ := (p n : ℝ) + (q n : ℝ)
  have hT : 0 < T := by dsimp [T]; exact_mod_cast (Int.add_pos hn.1 hn.2)
  obtain ⟨ht₀,ht₁⟩ := modularTime_bounds hn.1 hn.2 j
  have ht₀' : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht₀
  have ht₁' : (t : ℝ) < T := by dsimp [T,t]; exact_mod_cast ht₁
  have heq : chart_height L P n t (modularPoint (p n) (q n) a b j) =
      (t : ℝ) / T * ((time_ratio p P n + time_ratio q P n) - L (a + b)) := by
    simp only [chart_height, modularPoint, map_smul, smul_eq_mul, time_ratio, ← add_div]
    change (-((t : ℝ) / T)) * L (a + b) + (t : ℝ) / (P n : ℝ) = _
    field_simp
    ring
  change |chart_height L P n t (modularPoint (p n) (q n) a b j)| < ε
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg ht₀' hT.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hT).mpr ht₁'.le)).trans_lt
    (by simpa only [Real.dist_eq, sub_zero] using he)

private theorem modular_edge_properties (d : CompactData c μ) (s : Rescaling ultra)
    {p q : ℕ → ℤ} {a b v : ℂ}
    (hpos : ∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n)
    (hp : HasAffineLimit d s p 1 a) (hq : HasAffineLimit d s q 1 b)
    (L : ℂ →ₗ[ℝ] ℝ) (hLv : L v = 0)
    (hL : RecoversTime d s (fun n => max (p n) (q n)) L)
    (hv : Tendsto (transverse_direction p q a b) (freeFilter ultra) (𝓝 v))
    (ε : ℝ) (hε : 0 < ε) :
    let P := fun n => max (p n) (q n)
    let R₀ := ‖a + b‖ + ‖v‖ + 2
    ∀ᶠ n in freeFilter ultra, ∀ j : ℤ,
      let t := modularTime (p n) (q n)
      let E := modularEdge d s n (p n) (q n) a b
      phi d s n (t j) (E j 1) = phi d s n (t (j+1)) (E (j+1) 0) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, E j r ∈ ball 0 R₀ ∧
        E j r ∈ orbitDomain d s n (t j) ∧ |chart_height L P n (t j) (E j r)| < ε := by
  intro P R₀
  have hposP : ∀ᶠ n in freeFilter ultra, 0 < P n :=
    hpos.mono fun n hn => hn.1.trans_le (le_max_left ..)
  have hPa : ∃ B, HasAffineLimit d s P 1 B := by
    have hc : ∀ᶠ n in freeFilter ultra, p n = P n ∨ q n = P n :=
      Filter.Eventually.of_forall fun n => (max_cases (p n) (q n)).imp
        (fun h => h.1.symm) (fun h => h.1.symm)
    rcases (Ultrafilter.eventually_or (f := ultra.1)).mp hc with h | h
    · exact ⟨a, MCompactSetup.HasAffineLimit.congr_time hp h⟩
    · exact ⟨b, MCompactSetup.HasAffineLimit.congr_time hq h⟩
  obtain ⟨B,hPa⟩ := hPa
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hε' : 0 < ε / 2 := by positivity
  have hsmall : ∃ δ > (0 : ℝ), ∀ z : ℂ, ‖z - v‖ < δ → |L z| < ε / 2 := by
    have hc := L.continuous_of_finiteDimensional.tendsto v
    rw [hLv] at hc
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt L v from L.continuous_of_finiteDimensional.continuousAt) _ hε'
    refine ⟨δ,hδ,?_⟩
    intro z hz
    simpa only [dist_eq_norm, Real.norm_eq_abs, hLv, sub_zero] using
      hδ' (show dist z v < δ by simpa [dist_eq_norm] using hz)
  obtain ⟨δ,hδ,hs⟩ := hsmall
  filter_upwards [hpos, MOverlap.bounded_charts d s P 1 B hposP hPa 2 R₀ 1 hR₀ zero_lt_one,
    edges_converge d s hpos hp hq hv (min δ 1) (lt_min hδ zero_lt_one),
    native_height d s hpos hp hq L hL (ε/2) hε'] with n hpn hchart hdir hheight j
  let t := modularTime (p n) (q n)
  let z := modularPoint (p n) (q n) a b
  let E := modularEdge d s n (p n) (q n) a b
  let F := normalizedReturn d s n (t (j+1) - t j)
  let D := F (z (j+1)) - z j
  have ht (i : ℤ) : |(t i : ℝ)| ≤ 2 * (P n : ℝ) := by
    obtain ⟨h₀,h₁⟩ := modularTime_bounds hpn.1 hpn.2 i
    have h₂ : t i ≤ 2 * P n := by
      have h₃ : p n ≤ P n := le_max_left .. 
      have h₄ : q n ≤ P n := le_max_right ..
      change t i < p n + q n at h₁
      omega
    have h₀' : (0 : ℝ) ≤ (t i : ℝ) := by exact_mod_cast h₀
    rw [abs_of_nonneg h₀']
    exact_mod_cast h₂
  have hδD : ‖D - v‖ < min δ 1 := by
    have h := hdir j
    change ‖z j + (1 : ℝ) • D - z j - v‖ < min δ 1 at h
    simpa only [one_smul, add_sub_cancel_left] using h
  have hD : ‖D‖ < ‖v‖ + 1 := by
    have hh := norm_add_le (D - v) v
    rw [sub_add_cancel] at hh
    linarith [hδD.trans_le (min_le_right δ 1)]
  have hE (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : E j r ∈ ball 0 R₀ := by
    rw [mem_ball_zero_iff]
    change ‖z j + r • D‖ < R₀
    calc
      _ ≤ ‖z j‖ + ‖r • D‖ := norm_add_le ..
      _ ≤ ‖a+b‖ + ‖D‖ := by
        apply add_le_add (modularPoint_bound hpn.1 hpn.2 a b j)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hr.2
      _ < R₀ := by dsimp [R₀]; linarith
  have hdom (i : ℤ) : closedBall 0 R₀ ⊆ orbitDomain d s n (t i) := (hchart _ (ht i)).1
  have hFdom : z (j+1) ∈ orbitDomain d s n (t (j+1) - t j) := by
    have hz : z (j+1) ∈ closedBall 0 R₀ := by
      rw [mem_closedBall_zero_iff]
      exact (modularPoint_bound hpn.1 hpn.2 a b _).trans (by dsimp [R₀]; linarith [norm_nonneg v])
    apply (hchart _ ?_).1 hz
    rcases modularTime_step hpn.1 hpn.2 j with h | h
    · change t (j+1) - t j = p n at h
      rw [h]
      have h₁ : (0 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hpn.1.le
      rw [abs_of_nonneg h₁]
      have h₂ : (p n : ℝ) ≤ (P n : ℝ) := by exact_mod_cast le_max_left (p n) (q n)
      linarith
    · change t (j+1) - t j = -q n at h
      rw [h, Int.cast_neg, abs_neg]
      have h₁ : (0 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hpn.2.le
      rw [abs_of_nonneg h₁]
      have h₂ : (q n : ℝ) ≤ (P n : ℝ) := by exact_mod_cast le_max_right (p n) (q n)
      linarith
  have he₁ : E j 1 = F (z (j+1)) := by
    change z j + (1 : ℝ) • (F (z (j+1)) - z j) = _
    simp [add_sub_cancel]
  have he₀ : E (j+1) 0 = z (j+1) := by simp [E, modularEdge, z]
  change (phi d s n (t j) (E j 1) = phi d s n (t (j+1)) (E (j+1) 0)) ∧ _
  constructor
  · rw [he₁,he₀]
    have hw : F (z (j+1)) ∈ ball 0 R₀ := he₁ ▸ hE 1 ⟨zero_le_one, le_rfl⟩
    exact phi_comp_return d s hFdom (hdom j (ball_subset_closedBall hw))
  · intro r hr
    refine ⟨hE r hr, hdom j (ball_subset_closedBall (hE r hr)), ?_⟩
    have he : chart_height L P n (t j) (E j r) =
        chart_height L P n (t j) (z j) + r * L D := by
      change L (z j + r • D) + _ = _
      simp only [chart_height, map_add, map_smul, smul_eq_mul]
      abel
    rw [he]
    calc
      _ ≤ |chart_height L P n (t j) (z j)| + |r * L D| := abs_add_le ..
      _ ≤ |chart_height L P n (t j) (z j)| + |L D| := by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hr.2) _
      _ < ε := by linarith [hheight j, hs D (hδD.trans_le (min_le_left δ 1))]


open Specs.YeChenExp.JordanSides

private def intervalLoop (f : ℝ → ℂ) (a b : ℝ) : ParameterCircle → ℂ :=
  AddCircle.liftIco 1 0 (fun r => f (a + (b - a) * r))

private theorem intervalLoop_eq (f : ℝ → ℂ) {a b : ℝ} (he : f a = f b)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    intervalLoop f a b (r : ParameterCircle) = f (a + (b - a) * r) := by
  rcases hr.2.lt_or_eq with h | rfl
  · exact AddCircle.liftIco_zero_coe_apply (f := fun r => f (a + (b - a)*r)) ⟨hr.1,h⟩
  · rw [AddCircle.coe_period]
    have h₀ := AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ))
      (f := fun r => f (a + (b - a)*r)) (x := (0 : ℝ)) ⟨le_rfl,zero_lt_one⟩
    change intervalLoop f a b ((0 : ℝ) : ParameterCircle) = _
    change intervalLoop f a b ((0 : ℝ) : ParameterCircle) = _ at h₀
    simpa [he, add_sub_cancel] using h₀

private theorem intervalLoop_continuous {f : ℝ → ℂ} (hf : Continuous f)
    (a b : ℝ) (he : f a = f b) : Continuous (intervalLoop f a b) := by
  apply AddCircle.liftIco_zero_continuous
  · simpa [add_sub_cancel] using he
  · exact (hf.comp (by fun_prop)).continuousOn

private theorem intervalLoop_injective {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : InjOn f (Ico a b)) (he : f a = f b) :
    Function.Injective (intervalLoop f a b) := by
  intro x y h
  let E := AddCircle.equivIco (1 : ℝ) 0
  have hx : ((E x : ℝ) : ParameterCircle) = x := AddCircle.coe_equivIco ..
  have hy : ((E y : ℝ) : ParameterCircle) = y := AddCircle.coe_equivIco ..
  have hm (z : ParameterCircle) : a + (b - a) * (E z : ℝ) ∈ Ico a b := by
    have hz : 0 ≤ (E z : ℝ) ∧ (E z : ℝ) < 1 := by simpa [E] using (E z).2
    constructor
    · nlinarith
    · nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hz.2)]
  have ho (z : ParameterCircle) : (E z : ℝ) ∈ Icc 0 1 := by
    have hz : 0 ≤ (E z : ℝ) ∧ (E z : ℝ) < 1 := by simpa [E] using (E z).2
    exact ⟨hz.1,hz.2.le⟩
  rw [← hx, ← hy, intervalLoop_eq f he (ho x), intervalLoop_eq f he (ho y)] at h
  have heq := hf (hm x) (hm y) h
  have heq' : (E x : ℝ) = (E y : ℝ) := by
    apply mul_left_cancel₀ (sub_pos.mpr hab).ne'
    exact add_left_cancel heq
  rw [← hx, ← hy, heq']


private theorem intervalLoop_germs (f : ℝ → ℂ) {a b : ℝ} (hab : a < b) (he : f a = f b)
    (r : ℝ) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, ∃ δ > (0 : ℝ),
      (Int.fract r ≠ 0 → x = a + (b-a) * Int.fract r ∧ y = x) ∧
      EqOn (fun h => f (x + (b-a) * (h-r)))
        (fun h => intervalLoop f a b (h : ParameterCircle)) (Icc (r-δ) r) ∧
      EqOn (fun h => f (y + (b-a) * (h-r)))
        (fun h => intervalLoop f a b (h : ParameterCircle)) (Icc r (r+δ)) := by
  let u := Int.fract r
  have hu₀ : 0 ≤ u := Int.fract_nonneg r
  have hu₁ : u < 1 := Int.fract_lt_one r
  have hcast (h : ℝ) :
      ((u + (h-r) : ℝ) : ParameterCircle) = (h : ParameterCircle) := by
    simp only [AddCircle.coe_add, AddCircle.coe_sub, u, AddCircle.coe_fract]
    abel
  by_cases h : Int.fract r = 0
  · have hu : u = 0 := h
    refine ⟨b,⟨hab.le,le_rfl⟩,a,⟨le_rfl,hab.le⟩,1,zero_lt_one,fun hh => (hh h).elim,?_,?_⟩
    · intro z hz
      dsimp only
      have hj : 1 + (z-r) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hc : ((1 + (z-r) : ℝ) : ParameterCircle) = (z : ParameterCircle) := by
        rw [add_comm, AddCircle.coe_add_period]
        simpa only [hu, zero_add] using hcast z
      rw [← hc, intervalLoop_eq f he hj]
      congr 1
      ring
    · intro z hz
      dsimp only
      have hj : z-r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hc : ((z-r : ℝ) : ParameterCircle) = (z : ParameterCircle) := by
        simpa only [hu, zero_add] using hcast z
      rw [← hc, intervalLoop_eq f he hj]
  · let x := a + (b-a) * u
    have hx : x ∈ Icc a b := by
      have hh := hab.le
      dsimp [x]
      exact ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu₁.le)]⟩
    let δ := min u (1 - u)
    have hd : 0 < δ := lt_min (lt_of_le_of_ne hu₀ (Ne.symm h)) (by linarith)
    have hd₁ : δ ≤ u := min_le_left ..
    have hd₂ : δ ≤ 1-u := min_le_right ..
    refine ⟨x,hx,x,hx,δ,hd,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
    · intro z hz
      dsimp only
      have hj : u + (z-r) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      rw [← hcast z, intervalLoop_eq f he hj]
      congr 1
      dsimp [x]
      ring
    · intro z hz
      dsimp only
      have hj : u + (z-r) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      rw [← hcast z, intervalLoop_eq f he hj]
      congr 1
      dsimp [x]
      ring


private theorem chart_transition_germ (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {t u : ℤ} {R : ℝ} (hR : ball 0 R ⊆ orbitDomain d s n (t-u))
    {z w : ℂ} (hz : z ∈ ball 0 R) (hw : w ∈ orbitDomain d s n u)
    (he : normalizedReturn d s n (t-u) z = w) :
    let F := normalizedReturn d s n (t-u)
    (∀ y ∈ ball 0 R, ContDiffAt ℝ ∞ F y) ∧
    ∀ᶠ y in 𝓝 z, phi d s n u (F y) = phi d s n t y := by
  intro F
  have hh := normalized_holomorphic d s n (t-u)
  have hd : DifferentiableOn ℂ F (ball 0 R) :=
    fun y hy => (hh.2 y (hR hy)).differentiableWithinAt
  have hs (y : ℂ) (hy : y ∈ ball 0 R) : ContDiffAt ℝ ∞ F y := by
    have hc : ContDiffAt ℂ ∞ F y := (hd.analyticAt (isOpen_ball.mem_nhds hy)).contDiffAt
    exact hc.restrict_scalars ℝ
  refine ⟨hs,?_⟩
  have ha : ∀ᶠ y in 𝓝 z, F y ∈ orbitDomain d s n u :=
    (hs z hz).continuousAt.eventually
      ((orbitDomain_open d s n u).mem_nhds (show F z ∈ orbitDomain d s n u by change normalizedReturn d s n (t-u) z ∈ _; rwa [he]))
  filter_upwards [ha,isOpen_ball.mem_nhds hz] with y hy hball
  exact phi_comp_return d s (hR hball) hy

private theorem deriv_transition (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {t : ℤ} {z v : ℂ} {x : ℝ} (h : z ∈ orbitDomain d s n t) :
    deriv (fun r : ℝ => normalizedReturn d s n t (z + (r-x) • v)) x =
      deriv (normalizedReturn d s n t) z * v := by
  let F := normalizedReturn d s n t
  have hd := ((normalized_holomorphic d s n t).2 z h).hasDerivAt
  have hv : HasDerivAt (fun r : ℝ => z + (r-x) • v) v x := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id x).sub_const x).smul_const v).const_add z
  have hf := hd.hasFDerivAt.restrictScalars ℝ
  have hcomp := hf.comp_hasDerivAt_of_eq x hv (by simp)
  simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, mul_comm] using hcomp.deriv

private theorem unit_direction_tolerance {v : ℂ} (hv : v ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ A D : ℂ, ‖A-1‖ < δ → ‖D-v‖ < δ →
      A*D ≠ 0 ∧ ‖NormedSpace.normalize (A*D) - NormedSpace.normalize v‖ < ε := by
  have hcont : ContinuousAt (fun z : ℂ => NormedSpace.normalize z) v := by
    exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hm : ContinuousAt (fun z : ℂ × ℂ => z.1 * z.2) (1,v) := by fun_prop
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hm (min r ‖v‖)
    (lt_min hr (norm_pos_iff.mpr hv))
  refine ⟨δ,hδ,?_⟩
  intro A D hA hD
  have h := hδ' (x := (A,D)) (by rw [Prod.dist_eq, max_lt_iff]; simpa only [dist_eq_norm] using And.intro hA hD)
  simp only [one_mul, dist_eq_norm] at h
  refine ⟨?_,?_⟩
  · intro hzero
    simp only [hzero, zero_sub, norm_neg, not_lt_of_ge (min_le_right ..)] at h
  · simpa only [dist_eq_norm] using hr' (show dist (A*D) v < r by
      rw [dist_eq_norm]; exact h.trans_le (min_le_left ..))


private theorem affine_edge_lift (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {t u : ℤ} {S : ℝ} (hS : ball 0 S ⊆ orbitDomain d s n (t-u))
    {z w D v : ℂ} {r : ℝ} (hz : z ∈ ball 0 S) (hw : w ∈ orbitDomain d s n u)
    (he : normalizedReturn d s n (t-u) z = w)
    {δ ε : ℝ} (hδ : ∀ A D : ℂ, ‖A-1‖ < δ → ‖D-v‖ < δ →
      A*D ≠ 0 ∧ ‖NormedSpace.normalize (A*D) - NormedSpace.normalize v‖ < ε)
    (hd : ‖deriv (normalizedReturn d s n (t-u)) z - 1‖ < δ) (hD : ‖D-v‖ < δ) :
    ∃ l : ℝ → ℂ, l r = w ∧ (∀ᶠ x in 𝓝 r, ContDiffAt ℝ ∞ l x) ∧
      (∀ᶠ x in 𝓝 r, phi d s n u (l x) = phi d s n t (z + (x-r) • D)) ∧
      deriv l r ≠ 0 ∧ ‖NormedSpace.normalize (deriv l r) - NormedSpace.normalize v‖ < ε := by
  let F := normalizedReturn d s n (t-u)
  let k (x : ℝ) := z + (x-r) • D
  let l := F ∘ k
  have hk : ContDiff ℝ ∞ k := by dsimp [k]; fun_prop
  have hkr : k r = z := by simp [k]
  have hkl : Tendsto k (𝓝 r) (𝓝 z) := hkr ▸ hk.continuous.continuousAt
  obtain ⟨hs,hg⟩ := chart_transition_germ d s hS hz hw he
  refine ⟨l, by simpa [l, hkr] using he, ?_, hkl.eventually hg, ?_⟩
  · filter_upwards [hkl.eventually (isOpen_ball.mem_nhds hz)] with x hx
    exact (hs (k x) hx).comp x hk.contDiffAt
  · have h' := deriv_transition d s (v := D) (x := r) (hS hz)
    change deriv l r = deriv F z * D at h'
    rw [h']
    exact hδ _ _ hd hD

private theorem nonopposite_of_close {x y v : ℂ} {ε : ℝ}
    (hv : v ≠ 0) (hε : ε ≤ 1)
    (hx : ‖NormedSpace.normalize x - NormedSpace.normalize v‖ < ε)
    (hy : ‖NormedSpace.normalize y - NormedSpace.normalize v‖ < ε) :
    NormedSpace.normalize x ≠ -NormedSpace.normalize y := by
  intro he
  have h := norm_add_le (NormedSpace.normalize x - NormedSpace.normalize v)
    (NormedSpace.normalize y - NormedSpace.normalize v)
  rw [he] at h
  have hsum : -NormedSpace.normalize y - NormedSpace.normalize v +
      (NormedSpace.normalize y - NormedSpace.normalize v) = (-2 : ℝ) • NormedSpace.normalize v := by
    module
  rw [hsum, norm_smul, NormedSpace.norm_normalize hv, mul_one] at h
  norm_num at h
  rw [he] at hx
  linarith

private theorem derivatives_after_chart {F : ℂ → ℂ} {z : ℂ} {l r : ℝ → ℂ} {x : ℝ}
    (hF : DifferentiableAt ℂ F z) (hF' : deriv F z ≠ 0)
    (hl : HasDerivAt l (deriv l x) x) (hr : HasDerivAt r (deriv r x) x)
    (hlz : l x = z) (hrz : r x = z)
    (hln : deriv l x ≠ 0) (hrn : deriv r x ≠ 0)
    (hn : NormedSpace.normalize (deriv l x) ≠ -NormedSpace.normalize (deriv r x)) :
    deriv (F ∘ l) x ≠ 0 ∧ deriv (F ∘ r) x ≠ 0 ∧
    NormedSpace.normalize (deriv (F ∘ l) x) ≠ -NormedSpace.normalize (deriv (F ∘ r) x) := by
  let A := deriv F z
  have hD (f : ℝ → ℂ) (hf : HasDerivAt f (deriv f x) x) (hfz : f x = z) :
      deriv (F ∘ f) x = A * deriv f x := by
    have hh := (hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq x hf hfz.symm
    simpa [A, ContinuousLinearMap.smulRight_apply, mul_comm] using hh.deriv
  rw [hD l hl hlz, hD r hr hrz]
  refine ⟨mul_ne_zero hF' hln,mul_ne_zero hF' hrn,?_⟩
  intro he
  apply hn
  simp only [NormedSpace.normalize, norm_mul, mul_inv_rev, mul_smul] at he ⊢
  have hh (z : ℂ) (h : z ≠ 0) :
      ‖z‖⁻¹ • ‖A‖⁻¹ • (A * z) = (‖A‖⁻¹ • A) * (‖z‖⁻¹ • z) := by
    simp only [Complex.real_smul]
    ring
  rw [hh _ hln, hh _ hrn, ← mul_neg] at he
  exact mul_left_cancel₀ (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hF')) hF') he


private def SmoothJoin (f : ℝ → ℂ) (x : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ l r : ℝ → ℂ,
    ContDiffOn ℝ ∞ l (Ioo (x-δ) (x+δ)) ∧ ContDiffOn ℝ ∞ r (Ioo (x-δ) (x+δ)) ∧
    EqOn l f (Icc (x-δ) x) ∧ EqOn r f (Icc x (x+δ)) ∧
    deriv l x ≠ 0 ∧ deriv r x ≠ 0 ∧
    NormedSpace.normalize (deriv l x) ≠ -NormedSpace.normalize (deriv r x)

private theorem normalized_projection_pos {v z : ℂ} (hv : v ≠ 0) (hz : z ≠ 0)
    (h : ‖NormedSpace.normalize z - NormedSpace.normalize v‖ < 1) :
    0 < inner ℝ (NormedSpace.normalize v) z := by
  let a := NormedSpace.normalize v
  let b := NormedSpace.normalize z
  have ha : ‖a‖ = 1 := NormedSpace.norm_normalize hv
  have hh : 0 < inner ℝ a b := by
    have h' := abs_real_inner_le_norm a (b - a)
    rw [ha, one_mul, inner_sub_right, real_inner_self_eq_norm_sq, ha, one_pow] at h'
    linarith [(abs_le.mp h').1]
  have hpos : 0 < inner ℝ a (‖z‖ • b) := by
    rw [inner_smul_right]
    exact mul_pos (norm_pos_iff.mpr hz) hh
  simpa only [b, NormedSpace.norm_smul_normalize] using hpos

private theorem increasing_projection {f : ℝ → ℂ} {x : ℝ} {a : ℂ}
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hpos : 0 < inner ℝ a (deriv f x)) :
    ∃ δ > (0 : ℝ), StrictMonoOn (fun r => inner ℝ a (f r)) (Icc (x-δ) (x+δ)) := by
  obtain ⟨R,hR,hRs⟩ := Metric.mem_nhds_iff.mp hs
  have hC : ContDiffOn ℝ ∞ f (ball x R) := fun r hr => (show ContDiffAt ℝ ∞ f r from hRs hr).contDiffWithinAt
  have hcont : ContinuousAt (fun y => inner ℝ a (deriv f y)) x :=
    continuousAt_const.inner ((hC.continuousOn_deriv_of_isOpen isOpen_ball (by simp)).continuousAt
      (ball_mem_nhds x hR))
  have hpositive : ∀ᶠ y in 𝓝 x, 0 < inner ℝ a (deriv f y) :=
    hcont.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hs.and hpositive)
  let η := δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : Icc (x-η) (x+η) ⊆ ball x δ := by
    intro y hy
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp [η] at hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine ⟨η,hη,strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ ?_⟩
  · exact continuousOn_const.inner (fun y hy => (hball (hsmall hy)).1.continuousAt.continuousWithinAt)
  · intro y hy
    obtain ⟨hc,hp⟩ := hball (hsmall (interior_subset hy))
    rw [deriv_inner_apply ℝ (differentiableAt_const a) (hc.differentiableAt (by simp))]
    simpa using hp

private theorem locally_injective_in_chart {f : ℝ → ℂ} {φ : ℂ → ℂ} {x : ℝ}
    {z v : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 z) (hi : InjOn φ U)
    {l r : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hl : l x = z) (hr : r x = z)
    (hls : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ l y)
    (hrs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y)
    (hel : EqOn (φ ∘ l) f (Icc (x-δ) x)) (her : EqOn (φ ∘ r) f (Icc x (x+δ)))
    (hv : v ≠ 0) (hln : deriv l x ≠ 0) (hrn : deriv r x ≠ 0)
    (hlp : ‖NormedSpace.normalize (deriv l x) - NormedSpace.normalize v‖ < 1)
    (hrp : ‖NormedSpace.normalize (deriv r x) - NormedSpace.normalize v‖ < 1) :
    ∃ V ∈ 𝓝 x, InjOn f V := by
  let a := NormedSpace.normalize v
  obtain ⟨η,hη,hml⟩ := increasing_projection hls (a := a) (normalized_projection_pos hv hln hlp)
  obtain ⟨κ,hκ,hmr⟩ := increasing_projection hrs (a := a) (normalized_projection_pos hv hrn hrp)
  have hnl : ∀ᶠ y in 𝓝 x, l y ∈ U :=
    (show Tendsto l (𝓝 x) (𝓝 z) from hl ▸ (hls.self_of_nhds).continuousAt).eventually hU
  have hnr : ∀ᶠ y in 𝓝 x, r y ∈ U :=
    (show Tendsto r (𝓝 x) (𝓝 z) from hr ▸ (hrs.self_of_nhds).continuousAt).eventually hU
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (hnl.and hnr)
  let e := min (min η κ) (min δ (ρ/2))
  have he : 0 < e := lt_min (lt_min hη hκ) (lt_min hδ (by positivity))
  have heη : e ≤ η := (min_le_left ..).trans (min_le_left ..)
  have heκ : e ≤ κ := (min_le_left ..).trans (min_le_right ..)
  have heδ : e ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have heρ : e ≤ ρ/2 := (min_le_right ..).trans (min_le_right ..)
  let g (y : ℝ) := if y ≤ x then l y else r y
  have heqL : EqOn l g (Icc (x-e) x) := fun y hy => by simp [g,hy.2]
  have heqR : EqOn r g (Icc x (x+e)) := by
    intro y hy
    rcases hy.1.lt_or_eq with h | h
    · simp [g,not_le.mpr h]
    · simp [g,← h,hl,hr]
  have hmono : StrictMonoOn (fun y => inner ℝ a (g y)) (Icc (x-e) (x+e)) := by
    have hl' : StrictMonoOn (fun y => inner ℝ a (g y)) (Icc (x-e) x) := by
      intro y hy z hz hyz
      change inner ℝ a (g y) < inner ℝ a (g z)
      rw [← heqL hy, ← heqL hz]
      exact hml ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ⟨by linarith [hz.1],by linarith [hz.2]⟩ hyz
    have hr' : StrictMonoOn (fun y => inner ℝ a (g y)) (Icc x (x+e)) := by
      intro y hy z hz hyz
      change inner ℝ a (g y) < inner ℝ a (g z)
      rw [← heqR hy, ← heqR hz]
      exact hmr ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ⟨by linarith [hz.1],by linarith [hz.2]⟩ hyz
    have hh := hl'.union hr' (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
    rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hh
  have hgest (y : ℝ) (hy : y ∈ Icc (x-e) (x+e)) : g y ∈ U ∧ φ (g y) = f y := by
    have hyb : y ∈ ball x ρ := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    by_cases hh : y ≤ x
    · simp only [g,ite_eq_left hh]
      exact ⟨(hsub hyb).1,hel ⟨by linarith [hy.1],hh⟩⟩
    · simp only [g,ite_eq_right hh]
      exact ⟨(hsub hyb).2,her ⟨(lt_of_not_ge hh).le,by linarith [hy.2]⟩⟩
  refine ⟨Icc (x-e) (x+e), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  intro y hy w hw heq
  obtain ⟨hyU, hyφ⟩ := hgest y hy
  obtain ⟨hwU, hwφ⟩ := hgest w hw
  exact hmono.injOn hy hw (congrArg (inner ℝ a) (hi hyU hwU (hyφ.trans (heq.trans hwφ.symm))))


private def ChartJoin (f : ℝ → ℂ) (φ : ℂ → ℂ) (x : ℝ) (z v : ℂ) (ε : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ l r : ℝ → ℂ,
    ContDiffOn ℝ ∞ l (Ioo (x-δ) (x+δ)) ∧ ContDiffOn ℝ ∞ r (Ioo (x-δ) (x+δ)) ∧
    l x = z ∧ r x = z ∧
    EqOn (φ ∘ l) f (Icc (x-δ) x) ∧ EqOn (φ ∘ r) f (Icc x (x+δ)) ∧
    deriv l x ≠ 0 ∧ deriv r x ≠ 0 ∧
    ‖NormedSpace.normalize (deriv l x) - NormedSpace.normalize v‖ < ε ∧
    ‖NormedSpace.normalize (deriv r x) - NormedSpace.normalize v‖ < ε

private theorem chartJoin_ambient {f : ℝ → ℂ} {φ : ℂ → ℂ} {x : ℝ}
    {z v : ℂ} {ε : ℝ} (h : ChartJoin f φ x z v ε)
    (hφ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ φ w) (hd : DifferentiableAt ℂ φ z)
    (hder : deriv φ z ≠ 0) (hv : v ≠ 0) (hε : ε ≤ 1) : SmoothJoin f x := by
  obtain ⟨δ,hδ,l,r,hl,hr,hlz,hrz,hel,her,hld,hrd,hln,hrn⟩ := h
  have hx : x ∈ Ioo (x-δ) (x+δ) := ⟨by linarith,by linarith⟩
  have hls : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ l y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hl.contDiffAt (isOpen_Ioo.mem_nhds hy)
  have hrs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hr.contDiffAt (isOpen_Ioo.mem_nhds hy)
  have hl' : Tendsto l (𝓝 x) (𝓝 z) := hlz ▸ hls.self_of_nhds.continuousAt
  have hr' : Tendsto r (𝓝 x) (𝓝 z) := hrz ▸ hrs.self_of_nhds.continuousAt
  have hcomp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (φ ∘ l) y ∧ ContDiffAt ℝ ∞ (φ ∘ r) y := by
    filter_upwards [hl'.eventually hφ,hr'.eventually hφ,hls,hrs] with y h₁ h₂ h₃ h₄
    exact ⟨h₁.comp y h₃,h₂.comp y h₄⟩
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hcomp
  let e := min δ η / 2
  have he : 0 < e := by dsimp [e]; positivity
  have heδ : e ≤ δ := by dsimp [e]; linarith [min_le_left δ η]
  have heη : e < η := by dsimp [e]; linarith [min_le_right δ η]
  have hsub : Ioo (x-e) (x+e) ⊆ ball x η := by
    intro y hy
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine ⟨e,he,φ ∘ l,φ ∘ r, fun y hy => (hball (hsub hy)).1.contDiffWithinAt,
    fun y hy => (hball (hsub hy)).2.contDiffWithinAt, hel.mono ?_, her.mono ?_, ?_⟩
  · intro y hy; exact ⟨by linarith [hy.1],hy.2⟩
  · intro y hy; exact ⟨hy.1,by linarith [hy.2]⟩
  exact derivatives_after_chart hd hder
    (hls.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    (hrs.self_of_nhds.differentiableAt (by simp)).hasDerivAt hlz hrz hld hrd
    (nonopposite_of_close hv hε hln hrn)

private theorem raw_chart_join (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {t : ℤ → ℤ} {z D : ℤ → ℂ}
    (e : ℤ → ℝ → ℂ)
    (he : ∀ j r, e j r = phi d s n (t j) (z j + r • D j))
    (hjoin : ∀ j, e j 1 = e (j+1) 0)
    {u : ℤ} {w v : ℂ} {x ε : ℝ} (hm : phi d s n u w = segmentPath e x)
    (hbranch : ∀ i : ℤ, x ∈ Icc (i : ℝ) ((i : ℝ)+1) →
      phi d s n (t i) (z i + (x-i) • D i) = phi d s n u w →
      ∃ l : ℝ → ℂ, l x = w ∧ (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ l y) ∧
        (∀ᶠ y in 𝓝 x, phi d s n u (l y) = e i (y-i)) ∧
        deriv l x ≠ 0 ∧ ‖NormedSpace.normalize (deriv l x) - NormedSpace.normalize v‖ < ε) :
    ChartJoin (segmentPath e) (phi d s n u) x w v ε := by
  obtain ⟨i,j,δ,hδ,hi,hj,hile,hjge⟩ := segmentPath_germs e hjoin x
  have hex (k : ℤ) (h : segmentPath e x = e k (x-k)) :
      phi d s n (t k) (z k + (x-k) • D k) = phi d s n u w := by
    rw [← he, ← h, hm]
  obtain ⟨l,hl,hlc,hle,hld,hln⟩ := hbranch i hi (hex i (hile ⟨by linarith,le_rfl⟩))
  obtain ⟨r,hr,hrc,hre,hrd,hrn⟩ := hbranch j hj (hex j (hjge ⟨le_rfl,by linarith⟩))
  obtain ⟨η,hη,hηb⟩ := Metric.mem_nhds_iff.mp ((hlc.and hrc).and (hle.and hre))
  let Δ := min δ η / 2
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔδ : Δ ≤ δ := by dsimp [Δ]; linarith [min_le_left δ η]
  have hΔη : Δ < η := by dsimp [Δ]; linarith [min_le_right δ η]
  have hall : Icc (x-Δ) (x+Δ) ⊆ ball x η := by
    intro y hy
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine ⟨Δ,hΔ,l,r,?_,?_,hl,hr,?_,?_,hld,hrd,hln,hrn⟩
  · intro y hy
    exact (hηb (hall ⟨hy.1.le,hy.2.le⟩)).1.1.contDiffWithinAt
  · intro y hy
    exact (hηb (hall ⟨hy.1.le,hy.2.le⟩)).1.2.contDiffWithinAt
  · intro y hy
    exact (hηb (hall ⟨hy.1,by linarith [hy.2]⟩)).2.1.trans
      (hile ⟨by linarith [hy.1],hy.2⟩).symm
  · intro y hy
    exact (hηb (hall ⟨by linarith [hy.1],hy.2⟩)).2.2.trans
      (hjge ⟨hy.1,by linarith [hy.2]⟩).symm


private theorem chartJoin_reparam {f g : ℝ → ℂ} {φ : ℂ → ℂ}
    {x y r m : ℝ} {z v : ℂ} {ε δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hleft : EqOn (fun h => f (x + m * (h-r))) g (Icc (r-δ) r))
    (hright : EqOn (fun h => f (y + m * (h-r))) g (Icc r (r+δ)))
    (hx : ChartJoin f φ x z v ε) (hy : ChartJoin f φ y z v ε) :
    ChartJoin g φ r z v ε := by
  obtain ⟨α,hα,l,_,hl,_,hlz,_,hel,_,hld,_,hln,_⟩ := hx
  obtain ⟨β,hβ,_,k,_,hk,_,hkz,_,hek,_,hkd,_,hkn⟩ := hy
  let e := min δ (min α β / m) / 2
  have he : 0 < e := by dsimp [e]; positivity
  have heδ : e ≤ δ := by dsimp [e]; linarith [min_le_left δ (min α β / m)]
  have hmε : m * e < min α β := by
    have hh : e < min α β / m := by
      have hpos : 0 < min α β / m := div_pos (lt_min hα hβ) hm
      dsimp [e]
      linarith [min_le_right δ (min α β / m)]
    exact mul_comm m e ▸ (lt_div_iff₀ hm).mp hh
  have hmεα := hmε.trans_le (min_le_left α β)
  have hmεβ := hmε.trans_le (min_le_right α β)
  let A (p : ℝ) (t : ℝ) := p + m * (t-r)
  have hA (p : ℝ) : ContDiff ℝ ∞ (A p) := by dsimp [A]; fun_prop
  have hAr (p : ℝ) : A p r = p := by simp [A]
  have hmap (p γ : ℝ) (hh : m * e < γ) : MapsTo (A p) (Ioo (r-e) (r+e)) (Ioo (p-γ) (p+γ)) := by
    intro t ht
    change p-γ < p + m*(t-r) ∧ p + m*(t-r) < p+γ
    constructor
    · nlinarith [mul_pos hm (show 0 < t-r+e by linarith [ht.1])]
    · nlinarith [mul_pos hm (show 0 < r+e-t by linarith [ht.2])]
  have hder (p : ℝ) (f : ℝ → ℂ) (hf : DifferentiableAt ℝ f p) :
      deriv (f ∘ A p) r = m • deriv f p := by
    have hd : HasDerivAt (A p) m r := by
      simpa [A, id_eq] using (((hasDerivAt_id r).sub_const r).const_mul m).const_add p
    have hh := (show HasDerivAt f (deriv f p) (A p r) from (hAr p).symm ▸ hf.hasDerivAt).scomp r hd
    simpa only [hAr] using hh.deriv
  have hl' := hder x l ((hl.contDiffAt (isOpen_Ioo.mem_nhds
    (show x ∈ Ioo (x-α) (x+α) from ⟨by linarith, by linarith⟩))).differentiableAt (by simp))
  have hk' := hder y k ((hk.contDiffAt (isOpen_Ioo.mem_nhds
    (show y ∈ Ioo (y-β) (y+β) from ⟨by linarith, by linarith⟩))).differentiableAt (by simp))
  refine ⟨e,he,l ∘ A x,k ∘ A y,hl.comp (hA x).contDiffOn (hmap x α hmεα),
    hk.comp (hA y).contDiffOn (hmap y β hmεβ),
    by simp [Function.comp_apply,hAr,hlz],by simp [Function.comp_apply,hAr,hkz],?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have hh : A x t ∈ Icc (x-α) x := by
      change x-α ≤ x+m*(t-r) ∧ x+m*(t-r) ≤ x
      refine ⟨?_,by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr ht.2)]⟩
      nlinarith [mul_nonneg hm.le (show 0 ≤ t-r+e by linarith [ht.1])]
    exact (hel hh).trans (hleft ⟨by linarith [ht.1],ht.2⟩)
  · intro t ht
    have hh : A y t ∈ Icc y (y+β) := by
      change y ≤ y+m*(t-r) ∧ y+m*(t-r) ≤ y+β
      refine ⟨by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr ht.1)],?_⟩
      nlinarith [mul_nonneg hm.le (show 0 ≤ r+e-t by linarith [ht.2])]
    exact (hek hh).trans (hright ⟨ht.1,by linarith [ht.2]⟩)
  · rw [hl']; exact smul_ne_zero hm.ne' hld
  · rw [hk']; exact smul_ne_zero hm.ne' hkd
  · simpa only [hl',NormedSpace.normalize_smul_of_pos hm] using hln
  · simpa only [hk',NormedSpace.normalize_smul_of_pos hm] using hkn

private theorem segmentPath_smooth {e : ℤ → ℝ → ℂ} (he : ∀ j, e j 1 = e (j+1) 0)
    (hs : ∀ j r, r ∈ Ioo (0 : ℝ) 1 → ContDiffAt ℝ ∞ (e j) r)
    {x : ℝ} (hx : x ∉ range (Int.cast : ℤ → ℝ)) :
    ContDiffAt ℝ ∞ (segmentPath e) x := by
  let i := ⌊x⌋
  have h₀ : (i : ℝ) < x := Int.floor_lt_self_iff.mpr hx
  have h₁ : x < (i : ℝ) + 1 := Int.lt_floor_add_one x
  have h := (hs i (x-i) ⟨by linarith,by linarith⟩).comp x
    (show ContDiffAt ℝ ∞ (fun y : ℝ => y - i) x by fun_prop)
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (i : ℝ) ((i : ℝ)+1) from ⟨h₀,h₁⟩)] with y hy
  exact segmentPath_eq e he i ⟨hy.1.le,hy.2.le⟩

private theorem intervalLoop_smooth {f : ℝ → ℂ} {a b : ℝ} (hab : a < b) (he : f a = f b)
    (hs : ∀ x ∉ range (Int.cast : ℤ → ℝ), ContDiffAt ℝ ∞ f x) :
    ∃ J : Finset ParameterCircle, ∀ r : ℝ, (r : ParameterCircle) ∉ J →
      ContDiffAt ℝ ∞ (fun s : ℝ => intervalLoop f a b (s : ParameterCircle)) r := by
  classical
  let J : Finset ParameterCircle := insert 0 ((Finset.Icc ⌈a⌉ ⌊b⌋).image
    (fun i : ℤ => ((((i : ℝ)-a)/(b-a) : ℝ) : ParameterCircle)))
  refine ⟨J,?_⟩
  intro r hr
  let u := Int.fract r
  have hu₀ : 0 < u := by
    refine lt_of_le_of_ne (Int.fract_nonneg r) ?_
    intro h
    have h' := AddCircle.coe_fract r
    rw [show Int.fract r = 0 from h.symm, AddCircle.coe_zero] at h'
    exact hr (h' ▸ Finset.mem_insert_self _ _)
  have hu₁ : u < 1 := Int.fract_lt_one r
  let x := a + (b-a) * u
  have hx : x ∉ range (Int.cast : ℤ → ℝ) := by
    rintro ⟨i,hi⟩
    have hi' : i ∈ Finset.Icc ⌈a⌉ ⌊b⌋ := by
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, hi]
      dsimp [x]
      exact ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hu₁.le)]⟩
    have hie : ((i : ℝ)-a)/(b-a) = u := by
      rw [hi, div_eq_iff (sub_pos.mpr hab).ne']
      dsimp [x]
      ring
    apply hr
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi',?_⟩)
    rw [hie, AddCircle.coe_fract]
  let A (s : ℝ) := a + (b-a) * (u + (s-r))
  have hAr : A r = x := by simp [A,x]
  have h : ContDiffAt ℝ ∞ (f ∘ A) r := by
    apply ContDiffAt.comp r (hAr ▸ hs x hx)
    dsimp [A]
    fun_prop
  apply h.congr_of_eventuallyEq
  have hu : ∀ᶠ s in 𝓝 r, u + (s-r) ∈ Ioo (0 : ℝ) 1 := by
    have hh : Tendsto (fun s : ℝ => u + (s-r)) (𝓝 r) (𝓝 u) := by
      have hc : ContinuousAt (fun s : ℝ => u + (s-r)) r := by fun_prop
      simpa only [ContinuousAt, sub_self, add_zero] using hc
    exact hh.eventually (isOpen_Ioo.mem_nhds ⟨hu₀,hu₁⟩)
  filter_upwards [hu] with s hs
  have hcast : ((u + (s-r) : ℝ) : ParameterCircle) = (s : ParameterCircle) := by
    simp only [AddCircle.coe_add,AddCircle.coe_sub,u,AddCircle.coe_fract]
    abel
  change intervalLoop f a b (s : ParameterCircle) = f (A s)
  rw [← hcast,intervalLoop_eq f he ⟨hs.1.le,hs.2.le⟩]


theorem transverse_curve : transverse_curve_type := by
  intro c μ ultra d s p q a b hpos hp hq hind P L v hv hLv hL hover hvlim
  let R₀ := ‖a+b‖ + ‖v‖ + 2
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  refine ⟨R₀,hR₀,?_⟩
  intro C R ε hε
  let S := max R R₀ + 1
  let M := max C 2
  let e := min (ε/2) (1/2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have heε : e ≤ ε/2 := min_le_left ..
  have he₁ : e ≤ 1 := (min_le_right ..).trans (by norm_num)
  have hS : 0 < S := by dsimp [S]; linarith [le_max_right R R₀]
  have hRS : R < S := by dsimp [S]; linarith [le_max_left R R₀]
  have hR₀S : R₀ < S := by dsimp [S]; linarith [le_max_right R R₀]
  have hPpos : ∀ᶠ n in freeFilter ultra, 0 < P n :=
    hpos.mono fun n hn => hn.1.trans_le (le_max_left ..)
  obtain ⟨B,hPa⟩ : ∃ B, HasAffineLimit d s P 1 B := by
    have hc : ∀ᶠ n in freeFilter ultra, p n = P n ∨ q n = P n :=
      Filter.Eventually.of_forall fun n => (max_cases (p n) (q n)).imp
        (fun h => h.1.symm) (fun h => h.1.symm)
    rcases (Ultrafilter.eventually_or (f := ultra.1)).mp hc with h | h
    · exact ⟨a, MCompactSetup.HasAffineLimit.congr_time hp h⟩
    · exact ⟨b, MCompactSetup.HasAffineLimit.congr_time hq h⟩
  have ha : a ≠ 0 := hind.ne_zero 0
  obtain ⟨η,hη,hη'⟩ := unit_direction_tolerance hv he
  filter_upwards [hpos, MOverlap.bounded_charts d s P 1 B hPpos hPa M S 1 hS zero_lt_one,
    MOverlap.overlap_translation d s P 1 B hPpos hPa p a hp ha M S S η hη,
    modular_edge_properties d s hpos hp hq L hLv hL hvlim e he,
    edges_converge d s hpos hp hq hvlim η hη, hover M S e he] with n hpn hcharts htrans hedges hdirs hheight
  let T := p n + q n
  let t := modularTime (p n) (q n)
  let z := modularPoint (p n) (q n) a b
  let E := modularEdge d s n (p n) (q n) a b
  let D (j : ℤ) := normalizedReturn d s n (t (j+1) - t j) (z (j+1)) - z j
  let A (u : ℤ) := phi d s n u
  let edge (j : ℤ) (r : ℝ) := A (t j) (E j r)
  let f := segmentPath edge
  have hT : 0 < T := Int.add_pos hpn.1 hpn.2
  have hp₀ : (0 : ℝ) ≤ (P n : ℝ) := by
    exact_mod_cast (hpn.1.le.trans (le_max_left (p n) (q n)))
  have ht (j : ℤ) : |(t j : ℝ)| ≤ M * (P n : ℝ) := by
    obtain ⟨h₀,h₁⟩ := modularTime_bounds hpn.1 hpn.2 j
    have h₂ : t j ≤ 2 * P n := by
      have h₃ : p n ≤ P n := le_max_left ..
      have h₄ : q n ≤ P n := le_max_right ..
      change t j < p n + q n at h₁
      omega
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (t j : ℝ) by exact_mod_cast h₀)]
    exact (show (t j : ℝ) ≤ 2 * (P n : ℝ) by exact_mod_cast h₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hp₀)
  have hE (i : ℤ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      E i r ∈ ball 0 R₀ ∧ E i r ∈ orbitDomain d s n (t i) ∧
      |chart_height L P n (t i) (E i r)| < e := (hedges i).2 r hr
  have hjoin : ∀ j, edge j 1 = edge (j+1) 0 := fun j => (hedges j).1
  have hD (i : ℤ) : ‖D i-v‖ < η := by
    have h := hdirs i
    change ‖z i + (1 : ℝ) • D i - z i - v‖ < η at h
    simpa only [one_smul,add_sub_cancel_left] using h
  have hperiod : ∀ j, edge (j + T) = edge j := by
    have ht' : ∀ j, t (j+T) = t j := modularTime_period (p n) (q n)
    have hz' : ∀ j, z (j+T) = z j := by
      intro j
      change (-((t (j+T) : ℝ) / ((p n : ℝ)+(q n : ℝ)))) • (a+b) =
        (-((t j : ℝ) / ((p n : ℝ)+(q n : ℝ)))) • (a+b)
      rw [ht']
    intro j
    funext r
    change A (t (j+T)) (z (j+T) + r •
      (normalizedReturn d s n (t (j+T+1)-t (j+T)) (z (j+T+1))-z (j+T))) = _
    rw [show j+T+1 = j+1+T by omega,ht',ht',hz',hz']
    rfl
  have hclose : f 0 = f (T : ℝ) := by
    simpa only [f,zero_add] using ((segmentPath_period edge T hperiod) 0).symm
  have hchartDom (u : ℤ) (hu : |(u : ℝ)| ≤ M * (P n : ℝ)) :
      ball 0 S ⊆ orbitDomain d s n u := ball_subset_closedBall.trans (hcharts u hu).1
  have hnative (x : ℝ) : ∃ u : ℤ, ∃ w ∈ ball 0 R₀, 0 ≤ u ∧ u < T ∧
      |(u : ℝ)| ≤ M * (P n : ℝ) ∧ w ∈ orbitDomain d s n u ∧ A u w = f x ∧
      |chart_height L P n u w| < e := by
    let j := ⌊x⌋
    have hx : x - (j : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.floor_le x],by linarith [Int.lt_floor_add_one x]⟩
    obtain ⟨hw,hd,hh⟩ := hE j (x-j) hx
    obtain ⟨h₀,h₁⟩ := modularTime_bounds hpn.1 hpn.2 j
    exact ⟨t j,E j (x-j),hw,h₀,h₁,ht j,hd,rfl,hh⟩
  have hraw (x : ℝ) (u : ℤ) (w : ℂ) (hu : |(u : ℝ)| ≤ M * (P n : ℝ))
      (hw : w ∈ ball 0 S) (hm : A u w = f x) : ChartJoin f (A u) x w v e := by
    apply raw_chart_join d s (t := t) (z := z) (D := D) edge (fun _ _ => rfl) hjoin hm
    intro i hi hh
    let Z := E i (x-i)
    have hir : x-(i : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have hZ := ball_subset_ball hR₀S.le (hE i (x-i) hir).1
    have h := htrans (t i) u Z w (ht i) hu
      (ball_subset_closedBall hZ) (ball_subset_closedBall hw) hh
    obtain ⟨l,hl,hlc,hle,hld,hln⟩ := affine_edge_lift d s
      (ball_subset_closedBall.trans h.1) hZ (hchartDom u hu hw) h.2.1 hη'
      (h.2.2 Z (ball_subset_closedBall hZ)).2 (hD i)
    refine ⟨l,hl,hlc,?_,hld,hln⟩
    filter_upwards [hle] with y hy
    change A u (l y) = edge i (y-i)
    change A u (l y) = A (t i) (Z + (y-x) • D i) at hy
    rw [hy]
    congr 1
    change (z i + (x-(i : ℝ)) • D i) + (y-x) • D i = z i + (y-(i : ℝ)) • D i
    module
  have hambient (g : ℝ → ℂ) (x : ℝ) (u : ℤ) (w : ℂ) (hu : |(u : ℝ)| ≤ M * (P n : ℝ))
      (hw : w ∈ ball 0 S) (hh : ChartJoin g (A u) x w v e) : SmoothJoin g x := by
    have hs : ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ ∞ (A u) w' :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hw) fun _ hz => chart_contDiffAt d s (hchartDom u hu) hz
    have hphi := phi_univalent d s n u (hchartDom u hu)
    apply chartJoin_ambient hh hs (hphi.1.2 w hw) ?_ hv he₁
    exact D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      (ball 0 S) (A u) ⟨nonempty_ball.mpr hS, isOpen_ball, (convex_ball _ _).isPreconnected⟩
      hphi.1 hphi.2 w hw
  have hcont : Continuous f := by
    apply continuous_of_oneSided_germs
    intro x
    obtain ⟨u,w,hw,_,_,hu,_,hx,_⟩ := hnative x
    have hw' := ball_subset_ball hR₀S.le hw
    obtain ⟨δ,hδ,l,r,hl,hr,hel,her,_,_,_⟩ := hambient f x u w hu hw' (hraw x u w hu hw' hx)
    have hmem := isOpen_Ioo.mem_nhds (show x ∈ Ioo (x-δ) (x+δ) from ⟨by linarith,by linarith⟩)
    exact ⟨δ,hδ,l,r,hl.continuousOn.continuousAt hmem,hr.continuousOn.continuousAt hmem,hel,her⟩
  have hinj (x : ℝ) : ∃ U ∈ 𝓝 x, InjOn f U := by
    obtain ⟨u,w,hw,_,_,hu,_,hx,_⟩ := hnative x
    have hw' := ball_subset_ball hR₀S.le hw
    obtain ⟨δ,hδ,l,r,hl,hr,hlz,hrz,hel,her,hld,hrd,hln,hrn⟩ := hraw x u w hu hw' hx
    have hmem := isOpen_Ioo.mem_nhds (show x ∈ Ioo (x-δ) (x+δ) from ⟨by linarith,by linarith⟩)
    have hls : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ l y :=
      Filter.Eventually.mono hmem fun y hy => hl.contDiffAt (isOpen_Ioo.mem_nhds hy)
    have hrs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y :=
      Filter.Eventually.mono hmem fun y hy => hr.contDiffAt (isOpen_Ioo.mem_nhds hy)
    exact locally_injective_in_chart (isOpen_ball.mem_nhds hw')
      (phi_univalent d s n u (hchartDom u hu)).2 hδ hlz hrz hls hrs hel her hv hld hrd
      (hln.trans_le he₁) (hrn.trans_le he₁)
  obtain ⟨x,hx,y,hy,hxy,hend,hsimple⟩ :=
    shortest_closed_subarc f (show (0 : ℝ) < T by exact_mod_cast hT) hcont hclose (fun x _ => hinj x)
  let g := intervalLoop f x y
  have hsmooth : ∀ r ∉ range (Int.cast : ℤ → ℝ), ContDiffAt ℝ ∞ f r := by
    intro r hr
    apply segmentPath_smooth hjoin _ hr
    intro j h hh
    have hZ := ball_subset_ball hR₀S.le (hE j h ⟨hh.1.le,hh.2.le⟩).1
    have hφ := chart_contDiffAt d s (hchartDom (t j) (ht j)) hZ
    apply hφ.comp h
    change ContDiffAt ℝ ∞ (fun r : ℝ => z j + r • D j) h
    fun_prop
  obtain ⟨J,hJ⟩ := intervalLoop_smooth hxy hend hsmooth
  have hγ (r : ℝ) (u : ℤ) (w : ℂ) (hu : |(u : ℝ)| ≤ M * (P n : ℝ))
      (hw : w ∈ ball 0 S) (hm : A u w = g (r : ParameterCircle)) :
      ChartJoin (fun r : ℝ => g (r : ParameterCircle)) (A u) r w v e := by
    obtain ⟨x',_,y',_,δ,hδ,_,hl,hr⟩ := intervalLoop_germs f hxy hend r
    have hl' : f x' = g (r : ParameterCircle) := by simpa [g] using hl ⟨by linarith,le_rfl⟩
    have hr' : f y' = g (r : ParameterCircle) := by simpa [g] using hr ⟨le_rfl,by linarith⟩
    exact chartJoin_reparam (sub_pos.mpr hxy) hδ hl hr
      (hraw x' u w hu hw (hm.trans hl'.symm)) (hraw y' u w hu hw (hm.trans hr'.symm))
  have hval (r : ParameterCircle) : ∃ t : ℝ, f t = g r := by
    let a := AddCircle.equivIco (1 : ℝ) 0 r
    have ha₀ : (a : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa [a] using a.2
    have hh := intervalLoop_eq f hend (show (a : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨ha₀.1,ha₀.2.le⟩)
    rw [AddCircle.coe_equivIco] at hh
    exact ⟨_,hh.symm⟩
  let γ : RegularJordanLoop :=
    { curve := ⟨g, intervalLoop_continuous hcont x y hend⟩
      injective := intervalLoop_injective hxy hsimple hend
      joins := J
      smooth_off_joins := hJ
      regular_joins := by
        intro r
        obtain ⟨t,ht⟩ := hval (r : ParameterCircle)
        obtain ⟨u,w,hw,_,_,hu,_,hwu,_⟩ := hnative t
        have hw' := ball_subset_ball hR₀S.le hw
        obtain ⟨δ,hδ,l,k,hl,hk,hel,hek,hld,hkd,hn⟩ :=
          hambient _ r u w hu hw' (hγ r u w hu hw' (hwu.trans ht))
        exact ⟨δ,l,k,hδ,hl,hk,hel,hek,hld,hkd,hn⟩ }
  refine ⟨γ,?_,?_⟩
  · rintro W ⟨r,rfl⟩
    obtain ⟨t,ht⟩ := hval r
    obtain ⟨u,w,hw,hu₀,hu₁,_,hud,hwu,hh⟩ := hnative t
    exact ⟨u,w,ball_subset_closedBall hw,hu₀,hu₁,hud,hwu.trans ht,
      hh.trans_le (by linarith)⟩
  · intro r u w hu hw hh
    have hu' : |(u : ℝ)| ≤ M * (P n : ℝ) :=
      hu.trans (mul_le_mul_of_nonneg_right (le_max_left C 2) hp₀)
    have hw' : w ∈ ball 0 S := closedBall_subset_ball hRS hw
    have hj := hγ r u w hu' hw' hh
    obtain ⟨δ,hδ,l,r',hl,hr,hlw,hrw,hel,her,hld,hrd,hln,hrn⟩ := hj
    refine ⟨?_,δ,hδ,l,r',hl,hr,hlw,hrw,hel,her,hld,hrd,
      hln.trans_le (by linarith),hrn.trans_le (by linarith)⟩
    obtain ⟨t,ht⟩ := hval (r : ParameterCircle)
    obtain ⟨u',w',hw',_,_,hu'',_,hwu,hhe⟩ := hnative t
    have hg : A u' w' = A u w := (hwu.trans ht).trans hh.symm
    have hbound := hheight u u' w w' hu' hu''
      (closedBall_subset_closedBall hRS.le hw) (ball_subset_closedBall (ball_subset_ball hR₀S.le hw')) hg.symm
    have habs := abs_add_le
      (chart_height L P n u w - chart_height L P n u' w') (chart_height L P n u' w')
    rw [sub_add_cancel] at habs
    linarith

end YeChenExp.MTransverseCurve
