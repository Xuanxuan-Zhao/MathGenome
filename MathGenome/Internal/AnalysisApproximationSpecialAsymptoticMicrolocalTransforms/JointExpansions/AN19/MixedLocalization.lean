import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MixedLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Mixed.Localization
set_option maxHeartbeats 800000

section Series
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → ℝ → X → ℂ} {A : Prop} {δ : ℝ}

private def Estimates (F : ℝ → ℝ → X → ℂ) (δ : ℝ) (A : Prop) :=
  ∀ j M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ L R : ℝ, 1 ≤ L → 1 ≤ R → (L ≤ δ * R ∨ R ≤ δ * L ∨ A) →
    ∀ p, jetNorm j (F L R) p ≤ C * ((L+R)^M)⁻¹

private lemma series (hd : 0 < δ) (he : Estimates F δ A)
    (hf : ∀ L R, 1 ≤ L → 1 ≤ R → ContDiff ℝ ∞ (F L R) ∧ HasCompactSupport (F L R))
    (R : ℝ) (hr : 1 ≤ R) :
    ContDiff ℝ ∞ (fun p => ∑' n : ℕ, F (2^n) R p) ∧
    ∀ (j : ℕ) p, HasSum (fun n : ℕ => iteratedFDeriv ℝ j (F (2^n) R) p)
      (iteratedFDeriv ℝ j (fun x => ∑' n : ℕ, F (2^n) R x) p) := by
  have h (n : ℕ) := hf (2^n) R (one_le_pow₀ (by norm_num)) hr
  have H (j : ℕ) : ∃ v : ℕ → ℝ, Summable v ∧ ∀ n x, jetNorm j (F (2^n) R) x ≤ v n := by
    obtain ⟨C,hC,hb⟩ := he j 1
    have B (n : ℕ) : ∃ c, ∀ x, jetNorm j (F (2^n) R) x ≤ c :=
      ((h n).2.iteratedFDeriv j).exists_bound_of_continuous
        ((h n).1.continuous_iteratedFDeriv (by simp))
    choose c hc using B
    refine ⟨fun n => if R ≤ δ * 2^n then C * ((2:ℝ)⁻¹)^n else c n, ?_, ?_⟩
    · apply ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
        (by norm_num)).mul_left C).congr_atTop
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
        (eventually_ge_atTop (R/δ))] with n hn
      rw [ite_eq_left (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hn)]
    · intro n x
      dsimp only
      split_ifs with hn
      · apply (hb _ _ (one_le_pow₀ (by norm_num)) hr (.inr (.inl hn)) x).trans
        rw [pow_one,inv_pow]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (le_add_of_nonneg_right (by linarith))) hC
      · exact hc n x
  choose v hv hbound using H
  have hs (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) := hv k
  have hb (k : ℕ) (i : ℕ) (x : X) (_ : (k : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (F (2^i) R) x‖ ≤ v k i := hbound k i x
  have hsmooth (i : ℕ) := (h i).1
  refine ⟨contDiff_tsum hsmooth hs hb, fun j x => ?_⟩
  rw [iteratedFDeriv_tsum_apply hsmooth hs hb le_top]
  exact (Summable.of_norm_bounded (hv j) (fun i => hbound j i x)).hasSum

private lemma rapidSum (hd : 0 < δ) (he : Estimates F δ A)
    (hf : ∀ L R, 1 ≤ L → 1 ≤ R → ContDiff ℝ ∞ (F L R) ∧ HasCompactSupport (F L R))
    (ha : A) (j M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p,
      jetNorm j (fun x => ∑' n : ℕ, F (2^n) R x) p ≤ C * (R^M)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := he j (M+1)
  refine ⟨C * 2,by positivity,fun R hr p => ?_⟩
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num)).mul_left (C * (R^M)⁻¹)
  rw [show C * (R^M)⁻¹ * (1-(2:ℝ)⁻¹)⁻¹ = C * 2 * (R^M)⁻¹ by ring] at h
  apply ((series hd he hf R hr).2 j p).norm_le_of_bounded h
  intro n
  apply (hb _ _ (one_le_pow₀ (by norm_num)) hr (.inr (.inr ha)) p).trans
  rw [pow_succ,mul_assoc,inv_pow,← mul_inv]
  have hr' := zero_lt_one.trans_le hr
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ hr'.le (le_add_of_nonneg_left (by positivity)) _)
      (le_add_of_nonneg_right hr'.le) (by positivity) (by positivity))) hC
end Series

variable {d N : ℕ} {I J : Submodule ℝ (E d)} {Ω : Set (E d × E N)}
  {φ : E d × E N → ℝ} {W : Set (Coord I J)} {S : Coord I J → ℝ}
  {b : Patch I J N → ℂ}

private def active (b : Patch I J N → ℂ) :=
  tsupport b ∩ {z | z.2 ∈ Set.Icc (0:ℝ) 1}

private lemma compact_active (hb : HasCompactSupport b) : IsCompact (active b) :=
  hb.inter_right (isClosed_Icc.preimage continuous_snd)

private def slope (φ : E d × E N → ℝ) (S : Coord I J → ℝ) (z : Patch I J N) :=
  ‖fderiv ℝ (reduced I J φ S z.2 z.1.1) z.1.2‖

private lemma stationarity (h : IsPhase Ω φ) (hb : Localized I J Ω φ W b)
    {z : Patch I J N} (hz : z ∈ active b) (h0 : slope φ S z = 0) :
    z.2 ∈ Set.Ioo (0:ℝ) 1 ∧ ¬ Away I J Ω φ b := by
  rcases z with ⟨⟨p,u⟩,t⟩
  obtain ⟨hq,_,hp,hcrit⟩ := hb.2.2 _ hz.1 hz.2
  let q := point I J p u
  let D := J.subtypeL.prodMap (ContinuousLinearMap.id ℝ (E N))
  have hd := ((h.2.1.contDiffAt (h.1.1.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  have hD : HasFDerivAt (point I J p) D u :=
    (((hasFDerivAt_const (𝕜 := ℝ) (p.1 : E d) u).add
      (J.subtypeL.hasFDerivAt.comp u (hasFDerivAt_fst))).prodMk hasFDerivAt_snd)
      |>.congr_fderiv (by ext <;> simp [D])
  have de := ((hd.comp u hD).const_mul t).sub
    (((p.2.hasFDerivAt.comp u hasFDerivAt_fst).add_const (S p)).const_mul (1-t))
  change ‖fderiv ℝ (reduced I J φ S t p) u‖ = 0 at h0
  unfold reduced at h0
  erw [de.fderiv] at h0
  have hEq := sub_eq_zero.mp ((norm_eq_zero (a := (t • (fderiv ℝ φ q).comp D - (1-t) • p.2.comp (ContinuousLinearMap.fst ℝ J (E N))))).mp h0)
  have eq (y : J) (w : E N) :
      t * fderiv ℝ φ q ((y : E d),w) = (1-t) * p.2 y :=
    DFunLike.congr_fun hEq (y,w)
  have eq' : t • (phaseLift φ q).2.comp J.subtypeL = (1-t) • p.2 := by
    ext y
    unfold phaseLift
    dsimp
    erw [(hd.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).fderiv]
    exact eq y 0
  have ht : 0 < t := lt_of_le_of_ne hz.2.1 (by
    intro he
    apply hp
    simpa [← show 0 = t from he] using eq'.symm)
  have hc : q ∈ criticalSet Ω φ := by
    refine ⟨hq,fun j => (mul_eq_zero.mp ?_).resolve_left ht.ne'⟩
    simpa [phasePartial] using eq 0 (EuclideanSpace.single j 1)
  have ht' : t < 1 := lt_of_le_of_ne hz.2.2 (by
    intro he
    apply hcrit hc
    simpa [show t = 1 from he] using eq')
  exact ⟨⟨ht,ht'⟩,fun ha => ha _ hz.1 ⟨ht,ht'⟩ hc eq'⟩

private lemma slope_cont (h : IsPhase Ω φ) (hw : IsOpen W) (hs : ContDiffOn ℝ ∞ S W)
    (hb : Localized I J Ω φ W b) : ContinuousOn (slope φ S) (active b) := by
  intro z hz
  obtain ⟨hq,hp,_⟩ := hb.2.2 _ hz.1 hz.2
  apply ContinuousAt.continuousWithinAt
  refine ContinuousAt.norm (f := fun z : Patch I J N => fderiv ℝ (reduced I J φ S z.2 z.1.1) z.1.2) ?_
  refine ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞) (f := fun z : Patch I J N => fderiv ℝ (reduced I J φ S z.2 z.1.1) z.1.2) ?_
  apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.snd (by simp)
  unfold reduced point
  apply ContDiffAt.sub
  · apply contDiffAt_fst.snd.mul
    apply (h.2.1.contDiffAt (h.1.1.mem_nhds hq)).comp (z,z.1.2) (f := fun x : Patch I J N × Variables J N => point I J x.1.1.1 x.2)
    exact ((I.subtypeL.contDiff.contDiffAt.comp _ contDiffAt_fst.fst.fst.fst).add
      (J.subtypeL.contDiff.contDiffAt.comp _ contDiffAt_snd.fst)).prodMk contDiffAt_snd.snd
  · exact (contDiffAt_const.sub contDiffAt_fst.snd).mul
      ((contDiffAt_fst.fst.fst.snd.clm_apply contDiffAt_snd.fst).add
        ((hs.contDiffAt (hw.mem_nhds hp)).comp (z,z.1.2) (f := fun x : Patch I J N × Variables J N => x.1.1.1) contDiffAt_fst.fst.fst))

private lemma separation (h : IsPhase Ω φ) (hw : IsOpen W) (hs : ContDiffOn ℝ ∞ S W)
    (hb : Localized I J Ω φ W b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ active b,
      z.2 ≤ δ ∨ 1-z.2 ≤ δ ∨ Away I J Ω φ b → δ ≤ slope φ S z := by
  classical
  let m : Patch I J N → ℝ := fun z => if Away I J Ω φ b then 0 else min z.2 (1-z.2)
  have hm : Continuous m := by
    unfold m
    split_ifs <;> fun_prop
  have pos : ∀ z ∈ active b, 0 < slope φ S z + m z := by
    intro z hz
    rcases (show 0 ≤ slope φ S z from norm_nonneg (fderiv ℝ (reduced I J φ S z.2 z.1.1) z.1.2)).eq_or_lt with he|he
    · obtain ⟨ht,ha⟩ := stationarity h hb hz he.symm
      simp only [m,ite_eq_right ha,← he,zero_add]
      exact lt_min ht.1 (sub_pos.mpr ht.2)
    · apply add_pos_of_pos_of_nonneg he
      unfold m
      split_ifs
      · exact le_rfl
      · exact le_min hz.2.1 (sub_nonneg.mpr hz.2.2)
  obtain ⟨c,hc,hc'⟩ := (compact_active hb.2.1).exists_forall_le'
    ((slope_cont h hw hs hb).add hm.continuousOn) pos
  refine ⟨c/2,by positivity,fun z hz ha => ?_⟩
  have hh : c ≤ slope φ S z + m z := hc' z hz
  have hm' : m z ≤ c/2 := by
    unfold m
    split_ifs with H
    · positivity
    · exact min_le_iff.mpr (ha.imp_right fun hh => hh.resolve_right H)
  linarith
section Integration
variable {P X B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [ν.IsAddHaarMeasure]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private def dp (f : P × X → B) (z : P × X) :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P X)

private lemma dpData {f : P × X → B} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ContDiff ℝ ∞ (dp f) ∧ HasCompactSupport (dp f) := by
  refine ⟨(hf.fderiv_right (by simp)).clm_comp contDiff_const, ?_⟩
  apply HasCompactSupport.intro (hk.fderiv ℝ)
  intro z hz
  simp [dp,show fderiv ℝ f z = 0 from image_eq_zero_of_notMem_tsupport hz]

private lemma sliceInt {f : P × X → B} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (p : P) : Integrable (fun x => f (p,x)) ν := by
  apply (hf.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (hk.image continuous_snd) fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := f) (x := (p,x)) (fun h => hx ⟨(p,x),h,rfl⟩)

private lemma diffInt {f : P × X → B} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (p : P) : HasFDerivAt (fun q => ∫ x, f (q,x) ∂ν) (∫ x, dp f (p,x) ∂ν) p := by
  obtain ⟨hd,ht⟩ := dpData hf hk
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuous hd.continuous
  let K := Prod.snd '' tsupport (dp f)
  have hK : IsCompact K := ht.image continuous_snd
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y x => f (y,x)) (F' := fun y x => dp f (y,x))
    (bound := K.indicator (fun _ => C)) univ_mem
    (.of_forall fun q => (sliceInt ν hf hk q).aestronglyMeasurable)
    (sliceInt ν hf hk p) (sliceInt ν hd ht p).aestronglyMeasurable ?_ ?_ ?_
  · refine .of_forall fun x q _ => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact hC _
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport
        (show (q,x) ∉ tsupport (dp f) from fun h => hx ⟨_,h,rfl⟩),norm_zero]
  · exact (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  · exact .of_forall fun x q _ => ((hf.differentiable (by simp) (q,x)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_left q x))

private lemma smoothInt {f : P × X → B} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun p => ∫ x, f (p,x) ∂ν) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing B with
  | _ =>
    have hd := fun p => (diffInt ν hf hk p).differentiableAt
    first
    | exact contDiff_zero.mpr (Differentiable.continuous hd)
    | rename_i n ih _ _ _
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      obtain ⟨hdp,ht⟩ := dpData hf hk
      refine ⟨hd, by simp, ?_⟩
      rw [show fderiv ℝ (fun p => ∫ x, f (p,x) ∂ν) = _ from funext (fun p => (diffInt ν hf hk p).fderiv)]
      exact ih hdp ht
end Integration

open private jets jets.mul jets.common boundedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open Shells

section Uniform
variable {Y X B : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma affineJet (L : X →L[ℝ] Y) (v : Y) {O : Set Y} (ho : IsOpen O)
    {f : Y → B} (hf : ContDiffOn ℝ ∞ f O) {x : X} (hx : v + L x ∈ O) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun u => f (v + L u)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (v + L x)‖ * ‖L‖ ^ j := by
  let g := fun y => f (v + y)
  let V := (fun y => v + y) ⁻¹' O
  have hv : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ ∞ g V :=
    hf.comp (contDiffOn_const.add contDiffOn_id) fun _ h => h
  have hx' : L x ∈ V := hx
  have ho' := hv.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hg hv.uniqueDiffOn ho'.uniqueDiffOn
    (x := x) hx' (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j ho' (show x ∈ _ from hx'),
    iteratedFDerivWithin_of_isOpen j hv hx'] at he
  change ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ _
  rw [he,← iteratedFDeriv_comp_add_left j v (L x)]
  simpa using (iteratedFDeriv ℝ j g (L x)).norm_compContinuousLinearMap_le (fun _ => L)

variable {ι : Type} {K O : Set Y}

private lemma pullJets (L : X → Y) (hl : Continuous L)
    (add : ∀ x y, L (x+y) = L x + L y) (scale : ∀ (c : ℝ) x, L (c • x) = c • L x) {V T : Set X} (ho : IsOpen O)
    {f : ι → Y → ℂ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) O) (hmap : Set.MapsTo L V O)
    (ht : T ⊆ V) (j : ℕ) {C : ℝ}
    (hC : ∀ i z, z ∈ T → ‖iteratedFDeriv ℝ j (f i) (L z)‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i z, z ∈ T → ‖iteratedFDeriv ℝ j (f i ∘ L) z‖ ≤ B := by
  let A : X →L[ℝ] Y := { toFun := L, map_add' := add, map_smul' := scale, cont := hl }
  refine ⟨max C 0 * ‖A‖^j, by positivity,fun i z hz => ?_⟩
  have e := affineJet A 0 ho (hf i) (x := z) (by rw [zero_add]; exact hmap (ht hz)) j
  simp only [zero_add] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    ((hC i z hz).trans (le_max_left _ _)) (by positivity))

private lemma fixedJets (hk : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O)
    {f : Y → ℂ} (hf : ContDiffOn ℝ ∞ f O) (n : ℕ) :
    jets K n (fun _ : ι => f) := by
  intro j _
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j f)
    fun y hy => (((hf.contDiffAt (ho.mem_nhds (hs hy))).iteratedFDeriv_right
        (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  exact ⟨max C 0,le_max_right _ _,fun _ y hy => (hC y hy).trans (le_max_left _ _)⟩

private lemma derivJets (ho : IsOpen O) (hs : K ⊆ O) {f : ι → Y → ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) O) (hj : ∀ n, jets K n f) (v : Y) (n : ℕ) :
    jets K n (fun i y => fderiv ℝ (f i) y v) := by
  intro j _
  obtain ⟨C,hC,hb⟩ := hj (j+1) (j+1) le_rfl
  refine ⟨‖v‖*C,by positivity,fun i y hy => ?_⟩
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp (hf i)
  apply (norm_iteratedFDeriv_clm_apply_const (hd.2.contDiffAt (ho.mem_nhds (hs hy)))
    (by simp)).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hb i y hy) (norm_nonneg _)
end Uniform

section Osc
variable {P X ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
private abbrev Y (P X : Type) := (P × X) × ℝ
private def wave (Φ : Y P X → ℝ) (a : Y P X → ℂ) (t r : ℝ) (z : P × X) :=
  Complex.exp (Complex.I * r * (Φ (z,t) : ℂ)) * a (z,t)

variable {D K O : Set (Y P X)} {Φ : Y P X → ℝ} {a : ι → Y P X → ℂ}
    {t r : ι → ℝ}

private structure Family (D K O : Set (Y P X)) (Φ : Y P X → ℝ) (t r : ι → ℝ) : Prop where
  compact : IsCompact K
  opened : IsOpen O
  sub : K ⊆ O
  smooth : ContDiffOn ℝ ∞ Φ O
  mem : ∀ i z, (z,t i) ∈ D → (z,t i) ∈ K
  large : ∀ i, 1 ≤ r i

private structure Amp (D K O : Set (Y P X)) (a : ι → Y P X → ℂ) : Prop where
  supp : ∀ i, tsupport (a i) ⊆ D
  smooth : ∀ i, ContDiffOn ℝ ∞ (a i) O
  bounds : ∀ n, jets K n a

private lemma waveData (h : Family D K O Φ t r) (ha : Amp D K O a) (i : ι) :
    ContDiff ℝ ∞ (wave Φ (a i) (t i) (r i)) ∧
    HasCompactSupport (wave Φ (a i) (t i) (r i)) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    unfold wave
    by_cases hz : (z,t i) ∈ tsupport (a i)
    · have hm := h.opened.mem_nhds (h.sub (h.mem i z (ha.supp i hz)))
      have hs : ContDiffAt ℝ ∞ (fun z : P × X => (z,t i)) z :=
        contDiffAt_id.prodMk contDiffAt_const
      exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((h.smooth.contDiffAt hm).comp z hs))).cexp.mul ((ha.smooth i).contDiffAt hm |>.comp z hs)
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(continuous_id.prodMk (continuous_const (y := t i))).continuousAt
        (x := z) |>.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)] with y hy
      exact mul_eq_zero_of_right _ hy
  · apply HasCompactSupport.intro (h.compact.image continuous_fst)
    intro z hz
    have hz' : (z,t i) ∉ tsupport (a i) := fun hh =>
      hz ⟨_,h.mem i z (ha.supp i hh),rfl⟩
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hz')

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [ν.IsAddHaarMeasure]
private def osc (Φ : Y P X → ℝ) (a : Y P X → ℂ) (t r : ℝ) (p : P) :=
  ∫ x, wave Φ a t r (p,x) ∂ν

private lemma oscData (h : Family D K O Φ t r) (ha : Amp D K O a) (i : ι) :
    ContDiff ℝ ∞ (osc ν Φ (a i) (t i) (r i)) ∧
    HasCompactSupport (osc ν Φ (a i) (t i) (r i)) := by
  obtain ⟨hf,hk⟩ := waveData h ha i
  refine ⟨smoothInt ν hf hk, HasCompactSupport.intro (hk.image continuous_fst) ?_⟩
  intro p hp
  unfold osc
  refine Eq.trans ?_ (integral_zero X ℂ (μ := ν))
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact image_eq_zero_of_notMem_tsupport (fun hh => hp ⟨(p,x),hh,rfl⟩)

private def dAmp (a : ι → Y P X → ℂ) (v : P) (i : ι) (z : Y P X) :=
  fderiv ℝ (a i) z ((v,0),0)

private def pAmp (Φ : Y P X → ℝ) (a : ι → Y P X → ℂ) (v : P) (i : ι) (z : Y P X) :=
  (fderiv ℝ Φ z ((v,0),0) : ℂ) * a i z

private lemma nextAmp (h : Family D K O Φ t r) (ha : Amp D K O a) (v : P) :
    Amp D K O (dAmp a v) ∧ Amp D K O (pAmp Φ a v) := by
  constructor
  · refine ⟨fun i => ?_, fun i => ?_, derivJets h.opened h.sub ha.smooth ha.bounds ((v,0),0)⟩
    · apply Set.Subset.trans _ (tsupport_fderiv_subset ℝ |>.trans (ha.supp i))
      apply closure_mono
      intro z hz he
      apply hz
      simp [dAmp,show fderiv ℝ (a i) z = 0 from he]
    · exact ((contDiffOn_infty_iff_fderiv_of_isOpen h.opened).mp (ha.smooth i)).2.clm_apply
        contDiffOn_const
  · have hd : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ Φ z ((v,0),0) : ℂ)) O :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((contDiffOn_infty_iff_fderiv_of_isOpen h.opened).mp h.smooth).2.clm_apply contDiffOn_const)
    refine ⟨fun i => ?_,fun i => hd.mul (ha.smooth i),fun n =>
      jets.mul (fixedJets h.compact h.opened h.sub hd n) (ha.bounds n)
        h.opened h.sub (fun _ => hd) ha.smooth⟩
    exact (tsupport_mul_subset_right (f := fun z => (fderiv ℝ Φ z ((v,0),0) : ℂ))
      (g := a i)).trans (ha.supp i)

private lemma oscDiff (h : Family D K O Φ t r) (ha : Amp D K O a) (i : ι) (v : P) :
    (fun p => fderiv ℝ (osc ν Φ (a i) (t i) (r i)) p v) =
      osc ν Φ (dAmp a v i) (t i) (r i) +
        (Complex.I * (r i : ℂ)) • osc ν Φ (pAmp Φ a v i) (t i) (r i) := by
  obtain ⟨hf,hk⟩ := waveData h ha i
  obtain ⟨hd,ht⟩ := dpData hf hk
  obtain ⟨h₁,h₂⟩ := nextAmp h ha v
  obtain ⟨hf₁,hk₁⟩ := waveData h h₁ i
  obtain ⟨hf₂,hk₂⟩ := waveData h h₂ i
  ext1 p
  unfold osc
  rw [(diffInt ν hf hk p).fderiv, ContinuousLinearMap.integral_apply (sliceInt ν hd ht p),
    Pi.add_apply, Pi.smul_apply,← integral_smul]
  erw [← integral_add (sliceInt ν hf₁ hk₁ p)
      ((sliceInt ν hf₂ hk₂ p).smul (Complex.I * (r i : ℂ)))]
  apply integral_congr_ae
  filter_upwards with x
  let z := (p,x)
  by_cases hz : (z,t i) ∈ tsupport (a i)
  · have hm := h.opened.mem_nhds (h.sub (h.mem i z (ha.supp i hz)))
    have de := hasFDerivAt_prodMk_left (𝕜 := ℝ) z (t i)
    have dφ := ((h.smooth.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt.comp z de
    have da := (((ha.smooth i).contDiffAt hm).differentiableAt (by simp)).hasFDerivAt.comp z de
    have df := (((Complex.ofRealCLM.hasFDerivAt.comp z dφ).const_mul
      (Complex.I * (r i : ℂ))).cexp).mul da
    unfold dp wave
    erw [df.fderiv]
    simp [pAmp,dAmp,z,smul_eq_mul]
    ring
  · have hz' : z ∉ tsupport (wave Φ (a i) (t i) (r i)) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [(continuous_id.prodMk (continuous_const (y := t i))).continuousAt
        (x := z) |>.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)] with y hy
      exact mul_eq_zero_of_right _ hy
    have H := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (fderiv ℝ (wave Φ (a i) (t i) (r i))) from fun hh => hz' (tsupport_fderiv_subset ℝ hh))
    have H' := image_eq_zero_of_notMem_tsupport (show (z,t i) ∉ tsupport (fderiv ℝ (a i)) from fun hh => hz (tsupport_fderiv_subset ℝ hh))
    unfold dp
    simp [H,wave,dAmp,pAmp,show (p,x) = z from rfl,H',image_eq_zero_of_notMem_tsupport hz]

private def Sep (D : Set (Y P X)) (Φ : Y P X → ℝ) (t : ι → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ i p x, ((p,x),t i) ∈ D →
    c ≤ ‖fderiv ℝ (fun u => Φ ((p,u),t i)) x‖

private lemma baseEstimate (h : Family D K O Φ t r) (ha : Amp D K O a) (hs : Sep D Φ t)
    (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i p,
      ‖osc ν Φ (a i) (t i) (r i) p‖ ≤ C * (r i ^ M)⁻¹ := by
  obtain ⟨c,hc,hc'⟩ := hs
  let L : X →L[ℝ] Y P X := (ContinuousLinearMap.inl ℝ (P × X) ℝ).comp
    (ContinuousLinearMap.inr ℝ P X)
  let B := max 1 ‖L‖
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨C,hC⟩ := jets.common (ha.bounds M)
  obtain ⟨E,hE⟩ := jets.common (fixedJets (ι := Unit) h.compact h.opened h.sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn h.smooth) (M+1))
  have hk := h.compact.image (continuous_fst.snd : Continuous (fun z : Y P X => z.1.2))
  obtain ⟨A,hA,hi⟩ := uniformIBP ν hk M c (max E C * B^(M+1)) hc
  refine ⟨A,hA,fun i p => ?_⟩
  let g : X → Y P X := fun x => ((p,x),t i)
  have hg : ContDiff ℝ ∞ g := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hm (x : X) (hx : x ∈ tsupport (a i ∘ g)) : g x ∈ D :=
    ha.supp i (tsupport_comp_subset_preimage (a i) hg.continuous hx)
  have hk' (x : X) (hx : x ∈ tsupport (a i ∘ g)) : g x ∈ K := h.mem i (p,x) (hm x hx)
  have hu : ContDiff ℝ ∞ (a i ∘ g) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (a i ∘ g)
    · exact ((ha.smooth i).contDiffAt (h.opened.mem_nhds (h.sub (hk' x hx)))).comp x hg.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  refine hi (Φ ∘ g) (a i ∘ g) (g ⁻¹' O) (h.opened.preimage hg.continuous)
    (h.smooth.comp hg.contDiffOn (fun _ hh => hh)) hu
    (fun x hx => ⟨g x,hk' x hx,rfl⟩) ?_ (r i) (h.large i)
  intro x hx
  have hxK := hk' x hx
  have hxO := h.sub hxK
  have eg : g = fun u => ((p,(0:X)),t i) + L u := by ext <;> simp [g,L]
  have aux {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Y P X → F} (hf : ContDiffOn ℝ ∞ f O) (j : ℕ) (hj : j ≤ M+1)
      (hbound : ‖iteratedFDeriv ℝ j f (g x)‖ ≤ max E C) :
      ‖iteratedFDeriv ℝ j (f ∘ g) x‖ ≤ max E C * B^(M+1) := by
    have eq : ‖iteratedFDeriv ℝ j (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ j f (g x)‖ * ‖L‖^j := by
      rw [eg] at hxO ⊢
      exact affineJet L _ h.opened hf hxO j
    exact eq.trans (mul_le_mul hbound
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans (pow_le_pow_right₀ hB hj))
      (by positivity) ((norm_nonneg _).trans hbound))
  refine ⟨hxO,hc' i p x (hm x hx),fun j hj => aux h.smooth j hj ?_,
    fun j hj => aux (ha.smooth i) j (by omega) ((hC i _ hxK j hj).trans (le_max_right _ _))⟩
  have e := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (h.smooth.contDiffAt (h.opened.mem_nhds hxO)) (i := j) (by simp)
  exact e.symm.trans_le ((hE () _ hxK j hj).trans (le_max_left _ _))

private lemma directional (h : Family D K O Φ t r) (hs : Sep D Φ t)
    (j M : ℕ) (ha : Amp D K O a) (v : Fin j → P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p,
      ‖iteratedFDeriv ℝ j (osc ν Φ (a i) (t i) (r i)) p v‖ ≤ C * (r i ^ M)⁻¹ := by
  induction j generalizing M a with
  | zero =>
    obtain ⟨C,hC,hb⟩ := baseEstimate ν h ha hs M
    exact ⟨C,hC,fun i p => by rw [iteratedFDeriv_zero_apply]; exact hb i p⟩
  | succ j ih =>
    let w := v (Fin.last j)
    obtain ⟨ha₁,ha₂⟩ := nextAmp h ha w
    obtain ⟨A,hA,h₁⟩ := ih M ha₁ (Fin.init v)
    obtain ⟨B,hB,h₂⟩ := ih (M+1) ha₂ (Fin.init v)
    refine ⟨A+B,add_nonneg hA hB,fun i p => ?_⟩
    have hr := zero_lt_one.trans_le (h.large i)
    have hf := (oscData ν h ha i).1
    have hf₁ := (oscData ν h ha₁ i).1
    have hf₂ := (oscData ν h ha₂ i).1
    rw [iteratedFDeriv_succ_apply_right,← iteratedFDeriv_clm_apply_const_apply
      (hf.fderiv_right (m := ∞) (by simp)) (by simp),oscDiff ν h ha i w,
      iteratedFDeriv_add_apply (g := (Complex.I * (r i : ℂ)) • osc ν Φ (pAmp Φ a w i) (t i) (r i)) (hf₁.contDiffAt.of_le (by simp))
        ((hf₂.const_smul (Complex.I * (r i : ℂ))).contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hf₂.contDiffAt.of_le (by simp)),
      add_apply,smul_apply,add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add (h₁ i p)
    rw [norm_smul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hr.le,one_mul]
    apply (mul_le_mul_of_nonneg_left (h₂ i p) hr.le).trans
    rw [pow_succ]
    exact le_of_eq (by field_simp)

private lemma allJets [CompleteSpace P] (h : Family D K O Φ t r) (ha : Amp D K O a)
    (hs : Sep D Φ t) (j M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i p,
      jetNorm j (osc ν Φ (a i) (t i) (r i)) p ≤ C * (r i ^ M)⁻¹ := by
  let T := fun z : ι × P => (r z.1 ^ M) • iteratedFDeriv ℝ j
    (osc ν Φ (a z.1) (t z.1) (r z.1)) z.2
  obtain ⟨C,hC⟩ := boundedJets T (by
    intro v
    obtain ⟨A,_,hA⟩ := directional ν h hs j M ha v
    refine ⟨A,fun z => ?_⟩
    have hr := zero_lt_one.trans_le (h.large z.1)
    unfold T
    rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (hA z.1 z.2) (by positivity)).trans
    exact le_of_eq (by field_simp))
  refine ⟨max C 0,le_max_right _ _,fun i p => ?_⟩
  have hr := zero_lt_one.trans_le (h.large i)
  have H := hC (i,p)
  simp only [T,norm_smul,Real.norm_of_nonneg (pow_nonneg hr.le M)] at H
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact H.trans (le_max_left _ _)
end Osc

variable {U : Opens (E d)} {a : E d × E N → ℂ} {μ : ℝ}

private def readPoint (I J : Submodule ℝ (E d)) (N : ℕ) :
    Patch I J N →L[ℝ] E d × E N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => point I J z.1.1 z.1.2
    map_add' := by intros; simp [point]; abel
    map_smul' := by intros; simp [point,smul_add] }

private def chart (Ω : Set (E d × E N)) (W : Set (Coord I J)) :=
  (readPoint I J N ⁻¹' Ω) ∩ {z | z.1.1 ∈ W}

private def phase (φ : E d × E N → ℝ) (S : Coord I J → ℝ) (z : Patch I J N) :=
  reduced I J φ S z.2 z.1.1 z.1.2

private def scaledAmp (a : E d × E N → ℂ) (μ L : ℝ) (q : E d × E N) :=
  (L ^ (-μ) : ℝ) • a (q.1,L • q.2)

private def weight (a : E d × E N → ℂ) (μ : ℝ) (b : Patch I J N → ℂ)
    (L : ℝ) (z : Patch I J N) :=
  scaledAmp a μ L (readPoint I J N z) * b z

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 4096 in
private lemma inputData {ι : Type} {L R : ι → ℝ}
    (h : IsPhase Ω φ) (hu : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ) (ha : phaseSymbol U μ a)
    (hw : IsOpen W) (hs : ContDiffOn ℝ ∞ S W) (hb : Localized I J Ω φ W b)
    (hl : ∀ i, 1 ≤ L i) (hr : ∀ i, 1 ≤ R i) :
    Family (tsupport b) (active b) (chart Ω W) (phase φ S)
      (fun i => L i / (L i + R i)) (fun i => L i + R i) ∧
    Amp (tsupport b) (active b) (chart Ω W) (fun i => weight a μ b (L i)) := by
  let Q := readPoint I J N
  have ho : IsOpen (chart Ω W) :=
    (h.1.1.preimage Q.continuous).inter (hw.preimage continuous_fst.fst)
  have hk := compact_active hb.2.1
  have hsub : active b ⊆ chart Ω W := fun z hz =>
    ⟨(hb.2.2 z hz.1 hz.2).1,(hb.2.2 z hz.1 hz.2).2.1⟩
  constructor
  · refine ⟨hk,ho,hsub,?_,?_,fun i => by linarith [hl i,hr i]⟩
    · have hφ := h.2.1.comp (s := chart Ω W) Q.contDiff.contDiffOn (fun _ hz => hz.1)
      have hp : ContDiffOn ℝ ∞ (fun z : Patch I J N => z.1.1) (chart Ω W) :=
        contDiffOn_fst.fst
      have hS := hs.comp hp (fun _ hz => hz.2)
      exact (contDiffOn_snd.mul hφ).sub ((contDiffOn_const.sub contDiffOn_snd).mul
        ((hp.snd.clm_apply contDiffOn_fst.snd.fst).add hS))
    · intro i z hz
      have hl' := zero_lt_one.trans_le (hl i)
      have hr' := zero_lt_one.trans_le (hr i)
      exact ⟨hz,by dsimp; exact ⟨by positivity, (div_le_one (by positivity)).mpr
        (le_add_of_nonneg_right hr'.le)⟩⟩
  · let V := (U : Set (E d)) ×ˢ (Set.univ : Set (E N))
    have hv : IsOpen V := U.isOpen.prod isOpen_univ
    have map : Set.MapsTo Q (chart Ω W) V := fun z hz => hu hz.1
    have hg (i : ι) : ContDiffOn ℝ ∞ (scaledAmp a μ (L i)) V :=
      (contDiffOn_const (c := ((L i)^(-μ) : ℝ))).smul (ha.1.comp (s := V) (contDiffOn_fst.prodMk
        ((contDiffOn_const (c := L i)).smul contDiffOn_snd)) (fun _ hz => ⟨hz.1,trivial⟩))
    have hQ : ContDiff ℝ ∞ Q := by
      change ContDiff ℝ ∞ (fun z : Patch I J N => ((z.1.1.1 : E d) + (z.1.2.1 : E d),z.1.2.2))
      exact ((I.subtypeL.contDiff.comp contDiff_fst.fst.fst).add
        (J.subtypeL.contDiff.comp contDiff_fst.snd.fst)).prodMk contDiff_fst.snd.snd
    have hf (i : ι) := (hg i).comp (s := chart Ω W) (f := ⇑Q) hQ.contDiffOn map
    refine ⟨fun i => tsupport_mul_subset_right (f := scaledAmp a μ (L i) ∘ Q) (g := b),
      fun i => (hf i).mul hb.1.contDiffOn, fun n =>
        jets.mul ?_ (fixedJets hk ho hsub hb.1.contDiffOn n) ho hsub hf (fun _ => hb.1.contDiffOn)⟩
    intro j _
    obtain ⟨C,hC⟩ := rescaling ha (Q '' active b) (by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨(map (hsub hz)).1,(h.1.2 _ (hsub hz).1).1⟩) (hk.image Q.continuous) j
    have hbound (i : ι) (z : Patch I J N) (hz : z ∈ active b) :
        ‖iteratedFDeriv ℝ j (scaledAmp a μ (L i)) (Q z)‖ ≤ C :=
      hC (L i) (hl i) (Q z) ⟨z,hz,rfl⟩
    exact pullJets (X := Patch I J N) (Y := E d × E N) (ι := ι) (V := chart Ω W)
      (T := active b) (f := fun i => scaledAmp a μ (L i)) (C := C) (⇑Q) Q.continuous (map_add Q) (map_smul Q) hv hg map hsub j hbound

private lemma factor (ν : Measure (Variables J N)) (φ : E d × E N → ℝ)
    (a : E d × E N → ℂ) (μ : ℝ) (S : Coord I J → ℝ) (b : Patch I J N → ℂ)
    (L R : ℝ) (hl : 1 ≤ L) :
    shell I J ν φ a S b L R =
      (L ^ (μ + N) : ℝ) • osc ν (phase φ S) (weight a μ b L) (L/(L+R)) (L+R) := by
  have hp := zero_lt_one.trans_le hl
  ext1 p
  unfold shell osc
  rw [Pi.smul_apply,← integral_smul,← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  unfold wave weight scaledAmp phase
  change (L^N : ℝ) • (_ * (_ * _)) = (L^(μ + N) : ℝ) •
    (_ * ((L ^ (-μ) : ℝ) • a ((point I J p u).1,L • u.2) * b ((p,u),L/(L+R))))
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Real.rpow_add hp]
  rw [show μ + (N:ℝ) + -μ = N by ring,Real.rpow_natCast]

private lemma absorb {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℂ} (hf : ContDiff ℝ ∞ f) {L R μ C : ℝ} (hl : 1 ≤ L) (hr : 1 ≤ R)
    (_hc : 0 ≤ C) {j n M : ℕ} (hn : μ ≤ n) {p : X}
    (hb : jetNorm j f p ≤ C * ((L+R)^(M+n))⁻¹) :
    jetNorm j ((L ^ μ : ℝ) • f) p ≤ C * ((L+R)^M)⁻¹ := by
  have hl' := zero_lt_one.trans_le hl
  have hr' := zero_lt_one.trans_le hr
  have H : L^μ ≤ (L+R)^n := by
    apply (Real.rpow_le_rpow_of_exponent_le hl hn).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ hl'.le (le_add_of_nonneg_right hr'.le) _
  unfold jetNorm at *
  rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul H hb (norm_nonneg _) (by positivity)).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem localization : Expected := by
  intro d N I J ν _ U Ω φ a μ W S b h hu ha hw hs hb
  let F := shell I J ν φ a S b
  have hf (L R : ℝ) (hl : 1 ≤ L) (hr : 1 ≤ R) :
      ContDiff ℝ ∞ (F L R) ∧ HasCompactSupport (F L R) := by
    obtain ⟨H,A⟩ := inputData (L := fun _ : Unit => L) (R := fun _ => R)
      h hu ha hw hs hb (fun _ => hl) (fun _ => hr)
    obtain ⟨hc,hk⟩ := oscData ν H A ()
    unfold F
    rw [factor ν φ a μ S b L R hl]
    refine ⟨hc.const_smul (L ^ (μ + N) : ℝ),HasCompactSupport.intro hk ?_⟩
    intro x hx
    rw [Pi.smul_apply,image_eq_zero_of_notMem_tsupport hx,smul_zero]
  obtain ⟨δ,hd,hsep⟩ := separation h hw hs hb
  have he : Estimates F δ (Away I J Ω φ b) := by
    let T := {z : ℝ × ℝ // 1 ≤ z.1 ∧ 1 ≤ z.2 ∧
      (z.1 ≤ δ * z.2 ∨ z.2 ≤ δ * z.1 ∨ Away I J Ω φ b)}
    let L : T → ℝ := fun i => i.val.1
    let R : T → ℝ := fun i => i.val.2
    obtain ⟨H,A⟩ := inputData (L := L) (R := R) h hu ha hw hs hb
      (fun i => i.property.1) (fun i => i.property.2.1)
    have sep : Sep (tsupport b) (phase φ S) (fun i => L i / (L i + R i)) := by
      refine ⟨δ,hd,fun i p x hx => ?_⟩
      apply hsep _ (H.mem i (p,x) hx)
      have hl : 0 < L i := zero_lt_one.trans_le i.property.1
      have hr : 0 < R i := zero_lt_one.trans_le i.property.2.1
      have hi : L i ≤ δ * R i ∨ R i ≤ δ * L i ∨ Away I J Ω φ b := i.property.2.2
      change L i / (L i + R i) ≤ δ ∨ 1 - L i / (L i + R i) ≤ δ ∨ _
      rcases hi with h₁|h₂|h₃
      · exact .inl ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
      · right; left
        rw [sub_le_comm,le_div_iff₀ (by positivity)]
        nlinarith
      · exact .inr (.inr h₃)
    intro j M
    obtain ⟨n,hn⟩ := exists_nat_gt (μ + N)
    obtain ⟨C,hC,hbound⟩ := allJets ν H A sep j (M+n)
    refine ⟨C,hC,fun l r hl hr hh p => ?_⟩
    let i : T := ⟨(l,r),hl,hr,hh⟩
    unfold F
    rw [factor ν φ a μ S b l r hl]
    exact absorb (oscData ν H A i).1 hl hr hC hn.le (hbound i p)
  exact ⟨⟨δ,hd,he⟩,series hd he hf,rapidSum hd he hf⟩

end JointExpansions.AN19.Mixed.Localization
