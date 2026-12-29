import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ShellSeparation
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_LOCAL_ANALYTIC
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D03_LOCAL_ANALYTIC
noncomputable section
open Filter Topology Set
universe u
namespace FourVolumes.AN05
namespace Shell
variable {X : Type u} [TopologicalSpace X] {k : ℕ}

open scoped unitInterval

-- Stop at the first exit from P intersected with the strict b-sublevel,
-- then start at the last time at or below c.
private lemma crossing [LocallyPathConnectedSpace X] {P S : Set X} {f : X → ℝ}
    (hp : IsOpen P) (hs : IsOpen S) (hf : Continuous f)
    {c b : ℝ} (hcb : c < b) (hb : b < 1) (hd : ∀ x ∈ frontier P, 1 ≤ f x)
    {x y : X} (hx : x ∈ P) (hl : f x < c) (hy : y ∈ connectedComponentIn S x)
    (he : y ∉ {z ∈ P | f z < b}) :
    ∃ T : Set X, IsPreconnected T ∧ T ⊆ S ∧ T ⊆ closure P ∧
      (∀ z ∈ T, c ≤ f z) ∧ Icc c b ⊆ f '' T := by
  have hc := isConnected_connectedComponentIn_iff.mpr
    (connectedComponentIn_nonempty_iff.mp (show (connectedComponentIn S x).Nonempty from ⟨y,hy⟩))
  obtain ⟨p,hpS⟩ := (hs.connectedComponentIn.isConnected_iff_isPathConnected.mp hc).joinedIn
    x (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y,hy⟩)) y hy
  let D := {z ∈ P | f z < b}
  have ho : IsOpen D := hp.inter (isOpen_lt hf continuous_const)
  obtain ⟨v,hv⟩ := (ho.isClosed_compl.preimage p.continuous).isCompact.exists_isLeast
    ⟨1, by change p 1 ∉ D; rwa [p.target]⟩
  have hbefore : Iio v ⊆ p ⁻¹' D := fun t ht => by
    by_contra hn
    exact (not_le.mpr ht) (hv.2 (show t ∈ p ⁻¹' Dᶜ from hn))
  have hv0 : (0 : I) < v := by
    refine lt_of_le_of_ne (show (0 : I) ≤ v from bot_le) ?_
    rintro rfl
    exact hv.1 (show p 0 ∈ D by rw [p.source]; exact ⟨hx,hl.trans hcb⟩)
  have hvP : p v ∈ closure P := by
    apply (closure_minimal (t := p ⁻¹' closure P)
      (show Iio v ⊆ p ⁻¹' closure P from fun t ht => subset_closure (hbefore ht).1)
      (isClosed_closure.preimage p.continuous))
    rw [closure_Iio' (a := v) ⟨0,hv0⟩]
    exact mem_Iic.mpr le_rfl
  have hvb : b ≤ f (p v) := by
    by_cases h : p v ∈ P
    · exact le_of_not_gt fun hlt => hv.1 ⟨h,hlt⟩
    · exact hb.le.trans (hd _ ⟨hvP,fun hi => h (interior_subset hi)⟩)
  obtain ⟨u,hu⟩ := ((isClosed_Iic (a := v)).inter (isClosed_le (hf.comp p.continuous)
    (continuous_const (y := c)))).isCompact.exists_isGreatest
    ⟨0,hv0.le,by simpa using hl.le⟩
  have huv : u < v := lt_of_le_of_ne hu.1.1 fun e =>
    (hcb.trans_le hvb).not_ge (e ▸ (show f (p u) ≤ c from hu.1.2))
  have hlow : Ioc u v ⊆ {t | c ≤ f (p t)} := by
    intro t ht
    change c ≤ f (p t)
    exact le_of_not_gt fun h => ht.1.not_ge (hu.2 ⟨ht.2,h.le⟩)
  refine ⟨p '' Icc u v, isPreconnected_Icc.image _ p.continuous.continuousOn,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t,_,rfl⟩
    exact connectedComponentIn_subset _ _ (hpS t)
  · rintro _ ⟨t,ht,rfl⟩
    rcases ht.2.eq_or_lt with rfl | h
    · exact hvP
    exact subset_closure (hbefore h).1
  · rintro _ ⟨t,ht,rfl⟩
    rw [← closure_Ioc huv.ne] at ht
    exact closure_minimal hlow (isClosed_le continuous_const (hf.comp p.continuous)) ht
  · exact (Icc_subset_Icc hu.1.2 hvb).trans
      ((isPreconnected_Icc.image p p.continuous.continuousOn).intermediate_value
        (mem_image_of_mem _ (left_mem_Icc.mpr huv.le))
        (mem_image_of_mem _ (right_mem_Icc.mpr huv.le)) hf.continuousOn)

private def corr (n : ℕ) (z : ℂ) := Complex.exp (Complex.log (z^n) / n)

-- Dividing by the principal correction gives a continuous map into a finite set.
private lemma roots {n : ℕ} (hn : 0 < n) {T : Set X} (ht : IsPreconnected T)
    (hne : T.Nonempty) (z : X → ℂ) (hz : ContinuousOn z T)
    (he : ∀ x ∈ T, ‖z x ^ n - 1‖ < 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ x ∈ T, z x = w * corr n (z x) := by
  have hsl : ∀ x ∈ T, z x ^ n ∈ Complex.slitPlane := by
    intro x hx
    apply Complex.mem_slitPlane_iff.mpr
    left
    have h := (neg_le_abs _).trans (Complex.abs_re_le_norm (z x ^ n - 1))
    rw [Complex.sub_re, Complex.one_re] at h
    linarith [he x hx]
  let W := Polynomial.nthRootsFinset n (1 : ℂ)
  let F := fun x => z x / corr n (z x)
  have hF : ContinuousOn F T :=
    hz.div (((hz.pow n).clog hsl).div_const _ |>.cexp) (fun _ _ => Complex.exp_ne_zero _)
  have hm : MapsTo F T (W : Set ℂ) := by
    intro x hx
    apply (Polynomial.mem_nthRootsFinset hn _).mpr
    have h0 := Complex.slitPlane_ne_zero (hsl x hx)
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold F corr
    rw [div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn', Complex.exp_log h0, div_self h0]
  obtain ⟨a,ha⟩ := hne
  refine ⟨F a, Complex.norm_eq_one_of_pow_eq_one
    ((Polynomial.mem_nthRootsFinset hn _).mp (hm ha)) hn.ne', fun x hx => ?_⟩
  rw [ht.constant_of_mapsTo W.finite_toSet.isDiscrete hF hm ha hx]
  exact (div_mul_cancel₀ _ (Complex.exp_ne_zero _)).symm

private lemma estimate {n : ℕ} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hn : 2 < (r*c)^n) (v : Fin (k+1) → ℂ) (hv : c ≤ ‖v‖)
    (hs : ‖shellPowers r n v‖ < 1) :
    v 0 ≠ 0 ∧ ∀ i : Fin k, ‖(v i.succ / v 0)^n - 1‖ ≤ 1 / ((r*c)^n - 1) := by
  have hi := (pi_norm_lt_iff one_pos).mp hs
  unfold shellPowers at hi
  have h : (r*c)^n - 1 ≤ ‖((r : ℂ) * v 0)^n‖ := by
    obtain ⟨j,hj⟩ : ∃ j, c ≤ ‖v j‖ := by
      by_contra! hh
      exact hv.not_gt ((pi_norm_lt_iff hc).mpr hh)
    have hj' : (r*c)^n ≤ ‖((r : ℂ) * v j)^n‖ := by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hj hr.le) _
    cases j using Fin.cases with
    | zero => linarith
    | succ i =>
      have hh := norm_sub_norm_le (((r : ℂ) * v i.succ)^n) (((r : ℂ) * v 0)^n)
      linarith [hi i]
  have h0 : ((r : ℂ) * v 0)^n ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv0 : v 0 ≠ 0 := by
    intro e
    have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
    simp [e,hn0] at h0
  refine ⟨hv0,fun i => ?_⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← mul_div_mul_left _ _ hr', div_pow, div_sub_one h0, norm_div]
  exact div_le_div₀ zero_le_one (hi i).le (by linarith) h

private lemma corr_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {z : ℕ → ℂ} {a : ℝ} (ha : 1 < a)
    (hz : ∀ j, ‖z j ^ n j - 1‖ ≤ 1 / (a ^ n j - 1)) :
    Tendsto (fun j => corr (n j) (z j)) atTop (𝓝 1) := by
  have hd : Tendsto (fun j => a ^ n j - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt ha).comp hn).eventually
      (eventually_ge_atTop (b+1))] with j hj
    exact le_sub_iff_add_le.mpr hj
  have ht : Tendsto (fun j => z j ^ n j) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hz (tendsto_const_nhds.div_atTop hd))
  have h := ((ht.clog (by simp [Complex.mem_slitPlane_iff])).mul
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp hn)).cexp
  simpa [corr,div_eq_mul_inv,Function.comp_def] using h

-- Fix one level after taking the subsequence of roots. The subsequence of
-- tuple values may depend on this level, but the limiting ratios do not.
private lemma limit_level {C : Set (Fin (k+1) → ℂ)} (hC : IsCompact C)
    {a t : ℝ} (ha : 1 < a) (ht : 0 < t)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {w : ℕ → Fin k → ℂ} {u : Fin k → ℂ} (hw : Tendsto w atTop (𝓝 u))
    (hu : ∀ i, ‖u i‖ ≤ 1)
    (hv : ∀ j, ∃ v ∈ C, ‖v‖ = t ∧ ∀ i : Fin k,
      ‖(v i.succ / v 0) ^ n j - 1‖ ≤ 1 / (a ^ n j - 1) ∧
      v i.succ = w j i * corr (n j) (v i.succ / v 0) * v 0) :
    ∃ v ∈ C, ‖v 0‖ = t ∧ v 0 ≠ 0 ∧ ∀ i : Fin k, v i.succ / v 0 = u i := by
  choose v hvC hvt hvw using hv
  obtain ⟨p,hp,φ,hφ,hl⟩ := hC.tendsto_subseq hvC
  have he : ∀ i : Fin k, p i.succ = u i * p 0 := by
    intro i
    have hh := corr_limit hn (z := fun j => v j i.succ / v j 0) ha (fun j => (hvw j i).1)
    have hm := (((tendsto_pi_nhds.mp hw i).mul hh).comp hφ.tendsto_atTop).mul
      (tendsto_pi_nhds.mp hl 0)
    rw [mul_one] at hm
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp hl i.succ)
      (hm.congr (fun j => (hvw (φ j) i).2.symm))
  have ht' : ‖p‖ = t := tendsto_nhds_unique hl.norm
    (tendsto_const_nhds.congr (fun j => (hvt (φ j)).symm))
  have h0 : ‖p 0‖ = t := by
    rw [← ht']
    refine le_antisymm (norm_le_pi_norm p 0) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
    intro i
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i =>
      rw [he, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu i)
  have hp0 : p 0 ≠ 0 := norm_pos_iff.mp (h0.symm ▸ ht)
  exact ⟨p,hp,h0,hp0,fun i => (div_eq_iff hp0).mpr (he i)⟩


private lemma power_cont (g : X → Fin (k+1) → ℂ) (hg : Continuous g) (r : ℝ) (n : ℕ) :
    Continuous (fun x => ‖shellPowers r n (g x)‖) := by
  apply Continuous.norm
  apply continuous_pi
  intro i
  unfold shellPowers
  fun_prop

-- A sequence of crossings would put a whole interval in the norm image
-- of one countable fiber. Compactness is used only in tuple space.
private lemma separate [LocallyPathConnectedSpace X] {K P : Set X}
    {g : X → Fin (k+1) → ℂ} (hg : Continuous g)
    (hkp : K ⊆ P) (hp : IsOpen P) (hpc : IsCompact (closure P))
    (hd : ∀ x ∈ frontier P, 1 ≤ ‖g x‖)
    (hcount : ∀ w : Fin k → ℂ, Set.Countable ((fun x => g x 0) ''
      {x ∈ closure P | g x 0 ≠ 0 ∧ ∀ i : Fin k, g x i.succ / g x 0 = w i}))
    {r c b : ℝ} (hr : 0 < r) (hc : 0 < c) (ha : 1 < r*c)
    (hkc : ∀ x ∈ K, ‖g x‖ < c) (hcb : c < b) (hb : b < 1) :
    ∀ᶠ n in atTop, shellUnion K g r n ⊆ {x ∈ P | ‖g x‖ < b} := by
  by_contra h
  have hf := not_eventually.mp h
  obtain ⟨n,hn,hn'⟩ := extraction_of_frequently_atTop
    (hf.and_eventually ((eventually_gt_atTop 0).and
      ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually (eventually_gt_atTop 2))))
  have hex (j : ℕ) : ∃ w : Fin k → ℂ, ‖w‖ ≤ 1 ∧ ∀ t ∈ Icc c b,
      ∃ v ∈ g '' closure P, ‖v‖ = t ∧ ∀ i : Fin k,
      ‖(v i.succ / v 0) ^ n j - 1‖ ≤ 1 / ((r*c) ^ n j - 1) ∧
      v i.succ = w i * corr (n j) (v i.succ / v 0) * v 0 := by
    obtain ⟨hbad,hn0,hbig⟩ := hn' j
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hbad
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨T,hT,hS,hP,hL,hI⟩ := crossing hp
      (isOpen_lt (power_cont g hg r (n j)) continuous_const) hg.norm hcb hb hd
      (hkp hx) (hkc x hx) hy hy'
    have he := fun z hz => estimate hr hc hbig (g z) (hL z hz) (hS hz)
    have hne : T.Nonempty := by
      obtain ⟨z,hz,_⟩ := hI (left_mem_Icc.mpr hcb.le)
      exact ⟨z,hz⟩
    have hroot (i : Fin k) := roots hn0 hT hne (fun z => g z i.succ / g z 0)
      (((continuous_apply _).comp hg).continuousOn.div
        ((continuous_apply _).comp hg).continuousOn (fun z hz => (he z hz).1))
      (fun z hz => ((he z hz).2 i).trans_lt
        ((div_lt_one (by linarith)).mpr (by linarith)))
    choose w hw hw' using hroot
    refine ⟨w,(pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (hw i).le),fun t ht => ?_⟩
    obtain ⟨z,hz,htz⟩ := hI ht
    exact ⟨g z,⟨z,hP hz,rfl⟩,htz,fun i =>
      ⟨(he z hz).2 i,(div_eq_iff (he z hz).1).mp (hw' i z hz)⟩⟩
  choose w hw hv using hex
  obtain ⟨u,hu,φ,hφ,hwφ⟩ := (isCompact_closedBall (0 : Fin k → ℂ) 1).tendsto_subseq
    (x := w) (fun j => by simpa [Metric.mem_closedBall] using hw j)
  have hu' : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hu
  apply hcb.not_ge
  apply Cardinal.Real.Icc_countable_iff.mp
  apply ((hcount u).image (fun z => ‖z‖)).mono
  intro t ht
  obtain ⟨_,⟨x,hx,rfl⟩,he,h0,hi⟩ := limit_level (hpc.image hg) ha (hc.trans_le ht.1)
    (hn.tendsto_atTop.comp hφ.tendsto_atTop) hwφ
    ((pi_norm_le_iff_of_nonneg zero_le_one).mp hu') (fun j => hv (φ j) t ht)
  exact ⟨g x 0,⟨x,⟨hx,h0,hi⟩,rfl⟩,he⟩

-- Pass to the residue field only to compute the values of the new sections.
private lemma values {Y : TopCat.{u}} (A : ComplexSpace Y)
    (s : Fin (k+1) → Scalars A.ring ⊤) (x : Y) (v : Fin (k+1) → ℂ)
    (hs : HasTupleValue A s x v) (r : ℝ) (n : ℕ) :
    HasTupleValue A (fun i : Fin k => (A.scalar ⊤ (r : ℂ) * s i.succ)^n -
      (A.scalar ⊤ (r : ℂ) * s 0)^n) x (shellPowers r n v) := by
  obtain ⟨m,e,hx⟩ := A.cover x
  let : CommRing (analyticStalk A.ring x) :=
    { (inferInstance : Ring (analyticStalk A.ring x)) with
      mul_comm := by
        intro a b
        obtain ⟨a,rfl⟩ := e.onto ⟨x,hx⟩ a
        obtain ⟨b,rfl⟩ := e.onto ⟨x,hx⟩ b
        rw [← map_mul, mul_comm, map_mul] }
  let := A.localRing x
  let G := (TopCat.Presheaf.germ A.ring.obj ⊤ x (by simp)).hom
  let F := (IsLocalRing.residue (analyticStalk A.ring x)).comp G
  have van (a : Scalars A.ring ⊤) :
      VanishesAt A (U := ⊤) a ⟨x,by simp⟩ ↔ F a = 0 :=
    (IsLocalRing.residue_eq_zero_iff (G a)).symm
  have h (j) : F (s j) = F (A.scalar ⊤ (v j)) := by
    simpa only [map_sub,sub_eq_zero] using (van _).mp (hs j)
  intro i
  apply (van _).mpr
  simp only [shellPowers,map_sub,map_pow,map_mul,h,sub_self]

omit [TopologicalSpace X] in
private lemma small {g : X → Fin (k+1) → ℂ} {K : Set X} {a r : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (h : r*a < 1) (hk : ∀ x ∈ K, ‖g x‖ ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ‖shellPowers r n (g x)‖ < 1 := by
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hr.le ha) h).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with n hn
  intro x hx
  have hi (i : Fin (k+1)) : ‖((r : ℂ) * g x i)^n‖ < 1/2 := by
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (hk x hx)) hr.le) n) hn
  apply (pi_norm_lt_iff one_pos).mpr
  intro i
  exact (norm_sub_le _ _).trans_lt (by linarith [hi i.succ,hi 0])

end Shell

open Shell

theorem shellSeparation : Expected.shellSeparation.{u} := by
  intro Y A k s g hg hv K P hne hk hkp hp hpc hkg hd hcount
  let _ : T2Space Y := A.hausdorff
  let _ : LocallyPathConnectedSpace Y := localAnalyticPaths A
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hne hg.norm.continuousOn
  obtain ⟨d,hxd,hd1⟩ := exists_between (hkg x hx)
  have hd0 := (norm_nonneg _).trans_lt hxd
  let r := d⁻¹
  have hr : 1 < r := (one_lt_inv₀ hd0).mpr hd1
  have hr0 := zero_lt_one.trans hr
  have hxr : ‖g x‖ < r⁻¹ := by simpa [r]
  obtain ⟨c,hrc,hc1⟩ := exists_between (inv_lt_one_of_one_lt₀ hr)
  obtain ⟨b,hcb,hb⟩ := exists_between hc1
  have hkr : ∀ y ∈ K, ‖g y‖ < r⁻¹ := fun y hy => lt_of_le_of_lt (hm hy) hxr
  refine ⟨r,c,b,hr,hkr,hrc,hcb,hb,?_⟩
  have hsep := separate hg hkp hp hpc hd hcount hr0 ((inv_pos.mpr hr0).trans hrc)
    ((inv_lt_iff_one_lt_mul₀' hr0).mp hrc)
    (fun y hy => (hkr y hy).trans hrc) hcb hb
  have hsm := small (g := g) (K := K) hr0 (norm_nonneg (g x))
    (by rw [← lt_inv_mul_iff₀ hr0, mul_one]; exact hxr) (fun _ hy => hm hy)
  filter_upwards [hsep,hsm] with n hs hsK
  let S := {y | ‖shellPowers r n (g y)‖ < 1}
  let Q := shellUnion K g r n
  have ho : IsOpen S := isOpen_lt (power_cont g hg r n) continuous_const
  have hQ : IsOpen Q := isOpen_iUnion fun _ => isOpen_iUnion fun _ => ho.connectedComponentIn
  have hQS : Q ⊆ S := iUnion₂_subset fun _ _ => connectedComponentIn_subset _ _
  have hQP : Q ⊆ P := fun y hy => (hs hy).1
  have hcl : closure Q ⊆ P := by
    intro y hy
    by_contra h
    have hh := hd y ⟨closure_mono hQP hy,fun hi => h (interior_subset hi)⟩
    have hle : ‖g y‖ ≤ b := closure_minimal
      (show Q ⊆ {z | ‖g z‖ ≤ b} from fun z hz => (hs hz).2.le)
      (isClosed_le hg.norm continuous_const) hy
    exact hb.not_ge (hh.trans hle)
  refine ⟨fun y hy => mem_iUnion₂.mpr ⟨y,hy,mem_connectedComponentIn (hsK y hy)⟩,
    hs,hcl,hQ,hpc.closure_of_subset (hQP.trans subset_closure),
    fun y hy => ⟨_,values A s y _ (hv y) r n,hQS hy⟩,?_⟩
  intro y hy
  refine ⟨_,values A s y _ (hv y) r n,le_antisymm ?_ ?_⟩
  · exact closure_minimal (show Q ⊆ {z | ‖shellPowers r n (g z)‖ ≤ 1} from
      fun z hz => (show ‖shellPowers r n (g z)‖ < 1 from hQS hz).le) (isClosed_le (power_cont g hg r n) continuous_const) hy.1
  · apply le_of_not_gt
    intro h
    have hyS : y ∈ S := h
    obtain ⟨z,hz,hzQ⟩ := mem_closure_iff_nhds.mp hy.1 _
      (ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyS))
    obtain ⟨a,ha,haz⟩ := mem_iUnion₂.mp hzQ
    apply hy.2
    rw [hQ.interior_eq]
    apply mem_iUnion₂.mpr
    refine ⟨a,ha,?_⟩
    rw [connectedComponentIn_eq haz, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hyS

end FourVolumes.AN05
