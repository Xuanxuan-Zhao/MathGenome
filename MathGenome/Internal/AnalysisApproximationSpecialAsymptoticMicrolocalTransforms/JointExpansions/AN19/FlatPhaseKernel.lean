import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FlatPhaseKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology TopologicalSpace
open scoped ContDiff NNReal
namespace JointExpansions.AN19.FlatPhaseKernel
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

open private dilate from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma lowerDist {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : X → Y} {q : X} (hs : ContDiffAt ℝ ∞ H q)
    (hi : Function.Injective (fderiv ℝ H q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s ∈ 𝓝 q, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ C * dist (H x) (H y) := by
  obtain ⟨K,hK,h⟩ := (fderiv ℝ H q).toLinearMap.injective_iff_antilipschitz.mp hi
  obtain ⟨c,hc,hc'⟩ := exists_between (inv_pos.mpr hK)
  obtain ⟨s,hs',ha⟩ := (hs.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds (Or.inr hc)
  have hh : AntilipschitzWith (K⁻¹ - c)⁻¹ (s.domRestrict H) := by
    change AntilipschitzWith K (fderiv ℝ H q) at h
    convert! (h.domRestrict s).add_lipschitzWith ha.lipschitzWith_sub hc'
    simp [Set.domRestrict]
  exact ⟨_,NNReal.coe_nonneg _,s,hs',fun x hx y hy => hh.le_mul_dist ⟨x,hx⟩ ⟨y,hy⟩⟩

variable {d N e : ℕ} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
  {Λ : Set (E d × (E d →L[ℝ] ℝ))} {q : E d × E N}

def gradient (φ : E d × E N → ℝ) (p : E d × E N) (j : Fin N) := phasePartial φ j p

lemma smoothGradient (h : IsPhase Ω φ) (hq : q ∈ Ω) :
    ContDiffAt ℝ ∞ (gradient φ) q := by
  apply contDiffAt_pi.mpr
  intro j
  exact ((h.2.1.contDiffAt (h.1.1.mem_nhds hq)).fderiv_right (by simp)).clm_apply
    contDiffAt_const

lemma criticalDistance (h : IsCleanPhase Ω φ e Λ) (hq : q ∈ criticalSet Ω φ)
    {W : Set (E d × E N)} (hw : W ∈ 𝓝 q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 q, ∃ y ∈ W ∩ criticalSet Ω φ,
      dist p y ≤ C * ‖gradient φ p‖ := by
  obtain ⟨U,V,f,g,hu,hv,hv',-,hf,hg,he,hl,hr⟩ := (h.2.2.2.2 q hq).2.1
  obtain ⟨b,hb,hb'⟩ := he.symm ▸ (show q ∈ V ∩ criticalSet Ω φ from ⟨hv',hq⟩)
  have eq : g q = b := by rw [← hb']; exact hl hb
  have hfg : f (g q) = q := by rw [eq,hb']
  have hu' : g q ∈ U := eq.symm ▸ hb
  have df := hf.contDiffAt (hu.mem_nhds hu')
  have dg := hg.contDiffAt (hv.mem_nhds hv')
  have dt := smoothGradient h.1 hq.1
  let H := fun p => (g p, gradient φ p)
  have inj : Function.Injective (fderiv ℝ H q) := by
    rw [show fderiv ℝ H q = (fderiv ℝ g q).prod (fderiv ℝ (gradient φ) q) from
      (((dg.differentiableAt (by simp)).hasFDerivAt).prodMk
        (dt.differentiableAt (by simp)).hasFDerivAt).fderiv]
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hz
    have hv0 : v ∈ LinearMap.ker (phaseThetaDifferential φ q) := congrArg Prod.snd hz
    rw [← hr] at hv0
    obtain ⟨w,rfl⟩ := hv0
    have hg' : DifferentiableAt ℝ g (f (g q)) := by rw [hfg]; exact dg.differentiableAt (by simp)
    have ht := (hg'.hasFDerivAt.comp (g q) (df.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 (g q)] g ∘ f from (hu.eventually_mem hu').mono fun x hx => (hl hx).symm)
    have ht' := DFunLike.congr_fun (ht.unique (hasFDerivAt_id _)) w
    rw [hfg] at ht'
    have hw0 : w = 0 := ht'.symm.trans (congrArg Prod.fst hz)
    rw [hw0,map_zero]
  obtain ⟨C,hC,s,hs,hd⟩ := lowerDist (H := H) (dg.prodMk dt) inj
  have tr : Tendsto (fun p => f (g p)) (𝓝 q) (𝓝 q) := by
    simpa only [hfg, Function.comp_def] using df.continuousAt.tendsto.comp dg.continuousAt.tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [hs, tr (inter_mem hs hw), dg.continuousAt (hu.mem_nhds hu')] with p hp hy hgp
  have hcrit : f (g p) ∈ criticalSet Ω φ :=
    (show f (g p) ∈ V ∩ criticalSet Ω φ by rw [← he]; exact ⟨_,hgp,rfl⟩).2
  have hz : gradient φ (f (g p)) = 0 := funext hcrit.2
  refine ⟨_,⟨hy.2,hcrit⟩,?_⟩
  simpa [H, Prod.dist_eq, hl hgp, hz] using hd p hp _ hy.1


lemma baseSupport {a : E d × E N → ℂ} (ha : angularLocalization Ω a)
    (hz : ∀ u : E d × E N, ‖u.2‖ ≤ 1 → a u = 0) :
    ∃ K : Set (E d), IsCompact K ∧ ∀ χ ε, tsupport (phaseCutoffKernel φ a χ ε) ⊆ K := by
  obtain ⟨L,hL,-,hl⟩ := ha
  refine ⟨Prod.fst '' L,hL.image continuous_fst,fun χ ε =>
    closure_minimal ?_ (hL.image continuous_fst).isClosed⟩
  intro x hx
  by_contra hn
  have z (t : E N) : a (x,t) = 0 := by
    by_cases ht : t = 0
    · exact hz _ (by simp [ht])
    by_contra hv
    exact hn ⟨_,hl (x,t) (subset_tsupport a hv) ht,rfl⟩
  exact hx (by simp [phaseCutoffKernel,z])


lemma flatTaylor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hs : Convex ℝ S) {f : X → ℂ}
    (hf : ∀ p ∈ S, ContDiffAt ℝ ∞ f p) {y : X} (hy : y ∈ S)
    (hz : y ∉ tsupport f) {B : ℝ} (hb : 0 ≤ B) (k j : ℕ)
    (h : ∀ p ∈ S, ‖iteratedFDeriv ℝ (j+k) f p‖ ≤ B)
    {x : X} (hx : x ∈ S) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ B * dist x y ^ k := by
  induction k generalizing j x with
  | zero => simpa using h x hx
  | succ k ih =>
    let T := S ∩ Metric.closedBall y (dist x y)
    have hc : Convex ℝ T := hs.inter (convex_closedBall _ _)
    have he : ∀ p ∈ T, ‖fderiv ℝ (iteratedFDeriv ℝ j f) p‖ ≤ B * dist x y ^ k := by
      intro p hp
      rw [norm_fderiv_iteratedFDeriv]
      exact (ih (j+1) (by rw [show j+1+k = j+(k+1) by omega]; exact h) hp.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
          (Metric.mem_closedBall.mp hp.2) _) hb)
    have e := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => ((hf p hp.1).iteratedFDeriv_right (i := j) (m := ∞) (by simp)).differentiableAt (by simp))
      he (show y ∈ T from ⟨hy,Metric.mem_closedBall_self dist_nonneg⟩)
        (show x ∈ T from ⟨hx,Metric.mem_closedBall.mpr le_rfl⟩)
    have z : iteratedFDeriv ℝ j f y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => hz (tsupport_iteratedFDeriv_subset _ h')
    rw [z,sub_zero,← dist_eq_norm] at e
    rw [pow_succ,← mul_assoc]
    exact e

variable {U : Opens (E d)} {μ : ℝ} {a : E d × E N → ℂ}

def rescale (a : E d × E N → ℂ) (μ R : ℝ) (p : E d × E N) :=
  (R ^ (-μ) : ℝ) • a (p.1,R • p.2)

lemma rescaleOff (h : IsPhase Ω φ) (hq : q ∈ criticalSet Ω φ)
    {M R : ℝ} (hm : ∀ u ∈ criticalSet Ω φ, M < ‖u.2‖ → u ∉ tsupport a)
    (hr : 0 < R) (he : M < R * ‖q.2‖) :
    q ∉ tsupport (rescale a μ R) := by
  have hc : (q.1,R • q.2) ∈ criticalSet Ω φ := by
    refine ⟨(h.1.2 q hq.1).2 R hr, fun j => ?_⟩
    have e := dilate h hq.1 hr 0 (EuclideanSpace.single j 1)
    rw [show ((0 : E d),R • EuclideanSpace.single j (1 : ℝ)) =
      R • ((0 : E d),EuclideanSpace.single j (1 : ℝ)) by simp [Prod.smul_mk],
      map_smul, smul_eq_mul] at e
    exact (mul_left_cancel₀ hr.ne' e).trans (hq.2 j)
  have h0 := hm _ hc (by simpa [norm_smul,Real.norm_of_nonneg hr.le] using he)
  have ht : ContinuousAt (fun p : E d × E N => (p.1,R • p.2)) q := by fun_prop
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp h0)] with p hp
  change a (p.1,R • p.2) = 0 at hp
  simp [rescale,hp]


/-- Arbitrary powers of the frequency slope, uniformly in the dilation. -/
theorem weightedJets (hU : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    (h : IsCleanPhase Ω φ e Λ) (ha : phaseSymbol U μ a)
    {M : ℝ} (hm : ∀ u ∈ criticalSet Ω φ, M < ‖u.2‖ → u ∉ tsupport a)
    {K : Set (E d × E N)} (hk : IsCompact K) (hs : K ⊆ Ω) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → (∀ z ∈ K, M < R * (‖z.2‖ / 2)) → ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (rescale a μ R) p‖ ≤ C * ‖gradient φ p‖ ^ k := by
  apply hk.induction_on (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → (∀ z ∈ K, M < R * (‖z.2‖ / 2)) → ∀ p ∈ S,
      ‖iteratedFDeriv ℝ j (rescale a μ R) p‖ ≤ C * ‖gradient φ p‖ ^ k)
  · exact ⟨0,le_rfl,fun _ _ _ _ hp => hp.elim⟩
  · rintro S T hst ⟨C,hC,hb⟩
    exact ⟨C,hC,fun R hr hm p hp => hb R hr hm p (hst hp)⟩
  · rintro S T ⟨C,hC,hb⟩ ⟨D,hD,hd⟩
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    intro R hR hM p hp
    have hr := hb R hR hM
    have hr' := hd R hR hM
    rcases hp with hp|hp
    · exact (hr p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hr' p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  intro q hq
  have ho := hs hq
  let b := ‖q.2‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr (h.1.1.2 q ho).1)
  have hw : Ω ∩ {p : E d × E N | b < ‖p.2‖} ∈ 𝓝 q :=
    inter_mem (h.1.1.1.mem_nhds ho) (continuous_snd.norm.continuousAt
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr (h.1.1.2 q ho).1))))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hw
  let S := Metric.closedBall q (r/2)
  have hn : S ∈ 𝓝 q := Metric.closedBall_mem_nhds _ (half_pos hr)
  have sub := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr'
  have su : S ⊆ (U : Set (E d)) ×ˢ {u : E N | u ≠ 0} :=
    fun p hp => ⟨(hU (sub hp).1).1,(h.1.1.2 p (sub hp).1).1⟩
  have bound := Shells.rescaling ha S su (isCompact_closedBall _ _)
  by_cases hc : q ∈ criticalSet Ω φ
  · obtain ⟨D,hD,hd⟩ := criticalDistance h hc hn
    obtain ⟨B,hB⟩ := bound (j+k)
    refine ⟨S ∩ {p | ∃ y ∈ S ∩ criticalSet Ω φ, dist p y ≤ D * ‖gradient φ p‖},
      mem_nhdsWithin_of_mem_nhds (inter_mem hn hd), |B| * D ^ k, by positivity, ?_⟩
    intro R hR hM p hp
    obtain ⟨y,hy,hdist⟩ := hp.2
    have hR' : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hz := rescaleOff (μ := μ) h.1 hy.2 hm hR'
      ((hM q hq).trans (mul_lt_mul_of_pos_left (sub hy.1).2 hR'))
    have smooth (x) (hx : x ∈ S) : ContDiffAt ℝ ∞ (rescale a μ R) x := by
      have hax := ha.1.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds
        (show (x.1,R • x.2) ∈ (U : Set (E d)) ×ˢ Set.univ from ⟨(su hx).1,trivial⟩))
      exact (show ContDiffAt ℝ ∞ (fun _ : E d × E N => (R ^ (-μ) : ℝ)) x from contDiffAt_const).smul (hax.comp x (f := fun z : E d × E N => (z.1,R • z.2))
        (by fun_prop))
    have htay := flatTaylor (convex_closedBall _ _) smooth hy.1 hz (abs_nonneg B) k j
      (fun z hz' => (hB R hR z hz').trans (le_abs_self B)) hp.1
    rw [mul_assoc,← mul_pow]
    exact htay.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdist _) (abs_nonneg _))
  · have hne : gradient φ q ≠ 0 := fun he => hc ⟨ho,fun j => congrFun he j⟩
    let c := ‖gradient φ q‖ / 2
    have hcp : 0 < c := half_pos (norm_pos_iff.mpr hne)
    have ht : {p | c < ‖gradient φ p‖} ∈ 𝓝 q :=
      (smoothGradient h.1 ho).continuousAt.norm (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hne)))
    obtain ⟨B,hB⟩ := bound j
    refine ⟨_,mem_nhdsWithin_of_mem_nhds (inter_mem hn ht),|B| / c ^ k,by positivity,?_⟩
    intro R hR _ p hp
    refine (hB R hR p hp.1).trans ((le_abs_self B).trans ?_)
    calc
      |B| = |B| / c ^ k * c ^ k := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcp.le
        (le_of_lt hp.2) _) (by positivity)


section TransportBounds
open AN15.Transport MeasureTheory
open private prodB invB jetBound.mul jetBound.mono jetBound.sum jetBound.neg jetBound.cj
  jetBound.inv jetBound.down jetBound.val NearSmooth.D NearSmooth.cj NearSmooth.mul
  NearSmooth.sum NearSmooth.energyC NearSmooth.inv NearSmooth.vec NearSmooth.transp energy_eq
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.TransportIBP
open private estimateIntegral from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_NONSTATIONARY

lemma productCost {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (n : ℕ) :
    prodB A B n = 2^n * A * B := by
  induction n with
  | zero => simp [prodB]
  | succ n ih =>
    rw [prodB,ih,max_eq_right]
    · ring
    have hl : A * B ≤ 2^n * A * B := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    exact hl.trans (le_add_of_nonneg_right (by positivity))

lemma inverseCost {A : ℝ} (ha : 0 ≤ A) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ invB A t n ∧ invB A t n * t ^ (2^n) ≤ C := by
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,fun t ht _ => ?_⟩
    simp [invB,ht.le,ht.ne']
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨max 1 (2^n * (2^n * C * A) * C),le_trans zero_le_one (le_max_left _ _),
      fun t ht ht' => ?_⟩
    obtain ⟨hp,hb⟩ := h t ht ht'
    rw [invB, productCost hp ha,productCost (by positivity) hp]
    refine ⟨le_max_of_le_left (by positivity),?_⟩
    rw [max_mul_of_nonneg _ _ (by positivity)]
    apply max_le_max
    · rw [inv_mul_le_iff₀ ht,mul_one]
      exact pow_le_of_le_one ht.le ht' (by positivity)
    · calc
        _ = 2^n * (2^n * (invB A t n * t ^ (2^n)) * A) *
            (invB A t n * t ^ (2^n)) := by rw [pow_succ 2 n,pow_mul]; ring
        _ ≤ _ := by gcongr


/-- A finite order of flatness absorbs all singular factors of n transports.
The scale t can vary from point to point. -/
theorem transportCost (m n : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∃ k : ℕ, ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f b : Space m → ℂ) (x : Space m) (t : ℝ), 0 < t → t ≤ 1 →
      NearSmooth f x → NearSmooth b x → t ≤ energy f x →
      (∀ j, jetBound B x n (partialD j f)) →
      jetBound (A * t ^ k) x n b → ‖(T f)^[n] b x‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨0,fun A ha => ⟨A,ha,fun f b x t _ _ _ _ _ _ hv => ?_⟩⟩
    simpa [jetBound] using hv
  | succ n ih =>
    let l := n+1
    let D := (2:ℝ)^l
    have hd : 0 ≤ D := by unfold D; positivity
    let E := ∑ _ : Fin m, prodB B B l
    have he : 0 ≤ E := Finset.sum_nonneg fun _ _ => by rw [productCost hb hb]; positivity
    obtain ⟨L,hl,hL⟩ := inverseCost he l
    obtain ⟨k,hk⟩ := ih
    refine ⟨2^l + k,fun A ha => ?_⟩
    let W := D * (D * B * L) * A
    have hw : 0 ≤ W := by unfold W; positivity
    obtain ⟨C,hC,h⟩ := hk (∑ _ : Fin m, W) (Finset.sum_nonneg fun _ _ => hw)
    refine ⟨C,hC,fun f b x t ht ht' hf hbx hen u v => ?_⟩
    obtain ⟨hi,hi'⟩ := hL t ht ht'
    have hp := ht.trans_le hen
    rw [Function.iterate_succ_apply]
    apply h f _ x t ht ht' hf (NearSmooth.transp hf hbx hp) hen (fun j => jetBound.down (u j))
    have en : jetBound E x l (fun y => (energy f y : ℂ)) := by
      rw [energy_eq]
      exact jetBound.sum _ (fun j => NearSmooth.mul (NearSmooth.D hf j) (NearSmooth.cj (NearSmooth.D hf j)))
        (fun j => jetBound.mul (u j) (jetBound.cj (u j) (NearSmooth.D hf j)) (NearSmooth.D hf j) (NearSmooth.cj (NearSmooth.D hf j))) _
    have vi (j : Fin m) : jetBound (D * B * invB E t l) x l (V f j) := by
      rw [show D * B * invB E t l = prodB B (invB E t l) l from (productCost hb hi l).symm]
      exact jetBound.mul (jetBound.cj (u j) (NearSmooth.D hf j)) (jetBound.inv en (NearSmooth.energyC hf) ht (by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] using hen))
        (NearSmooth.cj (NearSmooth.D hf j)) (NearSmooth.inv (NearSmooth.energyC hf) (Complex.ofReal_ne_zero.mpr hp.ne'))
    have cost : prodB (D * B * invB E t l) (A * t ^ (2^l+k)) l ≤ W * t^k := by
      rw [productCost (by positivity) (by positivity),pow_add]
      calc
        _ = D * (D * B * (invB E t l * t^(2^l))) * A * t^k := by unfold D; ring
        _ ≤ _ := by unfold W; gcongr
    have sm (j : Fin m) := NearSmooth.mul (NearSmooth.vec hf hp j) hbx
    rw [Finset.sum_mul]
    apply jetBound.neg (jetBound.sum _ (fun j => NearSmooth.D (sm j) j) _ _)
      (NearSmooth.sum _ fun j => NearSmooth.D (sm j) j)
    intro j
    have hx := jetBound.mono (jetBound.mul (vi j) v (NearSmooth.vec hf hp j) hbx) cost
    unfold l at hx
    rw [jetBound] at hx
    exact hx.2 j

theorem flatIBP {m : ℕ} {K : Set (Space m)} (hK : IsCompact K)
    (n : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∃ k : ℕ, ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f b : Space m → ℂ), ContDiff ℝ ∞ b → tsupport b ⊆ K →
      (∀ x ∈ tsupport b, NearSmooth f x ∧ 0 ≤ (f x).im ∧ 0 < energy f x ∧
        (∀ j, jetBound B x n (partialD j f)) ∧
        jetBound (A * min 1 (energy f x) ^ k) x n b) →
      ∀ r : ℝ, 1 ≤ r →
        ‖∫ x, Complex.exp (Complex.I * r * f x) * b x‖ ≤ C * (r ^ n)⁻¹ := by
  obtain ⟨k,hk⟩ := transportCost m n hb
  refine ⟨k,fun A ha => ?_⟩
  obtain ⟨C,hC,h⟩ := hk A ha
  refine ⟨C * volume.real K,mul_nonneg hC measureReal_nonneg,fun f b hs ht he r hr => ?_⟩
  have hcompact := HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport b).trans ht)
  obtain ⟨_,ht',eq⟩ := transport f b hs hcompact
    (fun x hx => ⟨(he x hx).1,(he x hx).2.2.1⟩) n
  have hr' := zero_lt_one.trans_le hr
  refine estimateIntegral hK (ht'.trans ht) (fun x hx => (he x (ht' hx)).2.1)
    hC ?_ hr' (eq r hr')
  intro x hx
  obtain ⟨hf,_,hp,hj,hb'⟩ := he x (ht' hx)
  exact h f b x _ (lt_min zero_lt_one hp) (min_le_left _ _) hf
    (Eventually.of_forall fun _ => hs.contDiffAt) (min_le_right _ _) hj hb'

end TransportBounds

open private smoothInt sliceInt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
open MeasureTheory

def integrand (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (b : E N → ℂ)
    (p : E d × E N) :=
  Complex.exp (Complex.I * (φ p : ℂ)) * (a p * b p.2)

lemma supportCone (h : IsPhase Ω φ) (ha : angularLocalization Ω a)
    (hz : ∀ u : E d × E N, ‖u.2‖ ≤ 1 → a u = 0) :
    tsupport a ⊆ Ω := by
  obtain ⟨L,-,hs,hl⟩ := ha
  intro p hp
  have hn : p.2 ≠ 0 := by
    intro he
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
    filter_upwards [continuous_snd.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖p.2‖ < 1 by simp [he]))] with x hx
    exact hz x (le_of_lt hx)
  have ht := (h.1.2 _ (hs (hl p hp hn))).2 ‖p.2‖ (norm_pos_iff.mpr hn)
  simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] using ht

lemma integrandData (hU : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    (h : IsPhase Ω φ) (ha : phaseSymbol U μ a) (hl : angularLocalization Ω a)
    (hz : ∀ u : E d × E N, ‖u.2‖ ≤ 1 → a u = 0)
    {b : E N → ℂ} (hb : ContDiff ℝ ∞ b) (ht : HasCompactSupport b) :
    ContDiff ℝ ∞ (integrand φ a b) ∧ HasCompactSupport (integrand φ a b) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport a
    · have ho := supportCone h hl hz hp
      have hφ := h.2.1.contDiffAt (h.1.1.mem_nhds ho)
      have has := ha.1.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds (hU ho))
      unfold integrand
      have hφc : ContDiffAt ℝ ∞ (fun x => (φ x : ℂ)) p := Complex.ofRealCLM.contDiff.contDiffAt.comp p hφ
      fun_prop
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with x hx
      change a x = 0 at hx
      simp [integrand,hx]
  · obtain ⟨L,hL,-,hs⟩ := hl
    apply HasCompactSupport.intro ((hL.image continuous_fst).prod ht.isCompact)
    intro p hp
    by_cases he : a p = 0
    · simp [integrand,he]
    have hn : p.2 ≠ 0 := fun h0 => he (hz p (by simp [h0]))
    have h0 : p.2 ∉ tsupport b := fun ht' =>
      hp ⟨⟨_,hs p (subset_tsupport a he) hn,rfl⟩,ht'⟩
    simp [integrand,image_eq_zero_of_notMem_tsupport h0]

lemma smoothCutoff (hU : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    (h : IsPhase Ω φ) (ha : phaseSymbol U μ a) (hl : angularLocalization Ω a)
    (hz : ∀ u : E d × E N, ‖u.2‖ ≤ 1 → a u = 0)
    {b : E N → ℂ} (hb : ContDiff ℝ ∞ b) (ht : HasCompactSupport b)
    {ε : ℝ} (he : 0 < ε) : ContDiff ℝ ∞ (phaseCutoffKernel φ a b ε) := by
  have hbe : ContDiff ℝ ∞ (fun t : E N => b (ε • t)) := by fun_prop
  have hte : HasCompactSupport (fun t : E N => b (ε • t)) := by
    apply HasCompactSupport.intro (ht.image (show Continuous (fun x : E N => ε⁻¹ • x) by fun_prop))
    exact fun x hx => image_eq_zero_of_notMem_tsupport fun hy =>
      hx ⟨_,hy,inv_smul_smul₀ he.ne' x⟩
  obtain ⟨hd,hk⟩ := integrandData hU h ha hl hz hbe hte
  exact contDiff_const.mul (smoothInt (volume : Measure (E N)) hd hk)


open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

def ShellEstimate (φ : E d × E N → ℝ) (a : E d × E N → ℂ) : Prop :=
  ∀ χ τ : E N → ℂ, FrequencyCutoff χ → FrequencyCutoff τ →
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ε : ℝ, (2:ℝ)⁻¹ ^ (n+1) ≤ ε → ε ≤ (2:ℝ)⁻¹ ^ n → ∀ x,
    ‖iteratedFDeriv ℝ j (phaseCutoffKernel φ a τ ε -
      phaseCutoffKernel φ a χ ((2:ℝ)⁻¹ ^ n)) x‖ ≤ C * (2:ℝ)⁻¹ ^ n

lemma sumDifferences {G : ℕ → E d → ℂ}
    (hs : ∀ n, ContDiff ℝ ∞ (G n) ∧ HasCompactSupport (G n))
    (he : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x,
      ‖iteratedFDeriv ℝ j (G (n+1) - G n) x‖ ≤ C * (2:ℝ)⁻¹ ^ n) :
    ∃ F : E d → ℂ, ContDiff ℝ ∞ F ∧ TendstoUniformly G F atTop := by
  let D := fun n => G (n+1) - G n
  have hd (n) : ContDiff ℝ ∞ (D n) := (hs (n+1)).1.sub (hs n).1
  have hb (j : ℕ) : ∃ v : ℕ → ℝ, Summable v ∧
      ∀ n x, ‖iteratedFDeriv ℝ j (D n) x‖ ≤ v n := by
    obtain ⟨C,hC⟩ := he j
    obtain ⟨m,hm⟩ := eventually_atTop.1 hC
    have ht (n) : HasCompactSupport (D n) := (hs (n+1)).2.sub (hs n).2
    choose b h using fun n => ((ht n).iteratedFDeriv j).exists_bound_of_continuous
      ((hd n).continuous_iteratedFDeriv (by simp))
    refine ⟨fun n => if m ≤ n then C * (2:ℝ)⁻¹ ^ n else b n, ?_, fun n x => ?_⟩
    · apply ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
        (by norm_num)).mul_left C).congr_atTop
      filter_upwards [eventually_ge_atTop m] with n hn
      simp [hn]
    · dsimp only
      split_ifs with hn
      · exact hm n hn x
      · exact h n x
  choose v hv h using hb
  have hf : ContDiff ℝ ∞ (fun x => ∑' n, D n x) :=
    contDiff_tsum hd (fun j _ => hv j) (fun j n x _ => h j n x)
  refine ⟨_,hf.add (hs 0).1,Metric.tendstoUniformly_iff.mpr ?_⟩
  have h0 (n x) : ‖D n x‖ ≤ v 0 n := by simpa using h 0 n x
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum_nat (hv 0) h0) ε hε]
    with n hn x
  have eq : ∑ i ∈ Finset.range n, D i x = G n x - G 0 x :=
    Finset.sum_range_sub (fun i => G i x) n
  have h' := hn x
  rw [eq,dist_eq_norm,sub_sub_eq_add_sub] at h'
  rw [dist_eq_norm]
  exact h'

lemma assemble (hU : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    (h : IsPhase Ω φ) (ha : phaseSymbol U μ a) (hl : angularLocalization Ω a)
    (hz : ∀ u : E d × E N, ‖u.2‖ ≤ 1 → a u = 0)
    (he : ShellEstimate φ a) :
    ∃ (F : E d → ℂ) (K : Set (E d)), ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      IsCompact K ∧ tsupport F ⊆ K ∧
      ∀ χ : E N → ℂ, FrequencyCutoff χ →
        (∀ ε : ℝ, 0 < ε → tsupport (phaseCutoffKernel φ a χ ε) ⊆ K) ∧
        TendstoUniformly (phaseCutoffKernel φ a χ) F (𝓝[>] 0) := by
  obtain ⟨χ,hχ⟩ := existsCut N
  obtain ⟨K,hK,hk⟩ := baseSupport (φ := φ) hl hz
  let G := fun n : ℕ => phaseCutoffKernel φ a χ ((2:ℝ)⁻¹ ^ n)
  have hs (n) : ContDiff ℝ ∞ (G n) ∧ HasCompactSupport (G n) :=
    ⟨smoothCutoff hU h ha hl hz hχ.1 hχ.2.1 (by positivity),
      HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans (hk _ _))⟩
  have hd (j : ℕ) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x,
      ‖iteratedFDeriv ℝ j (G (n+1) - G n) x‖ ≤ C * (2:ℝ)⁻¹ ^ n := by
    obtain ⟨C,-,hC⟩ := he χ χ hχ hχ j
    exact ⟨C,hC.mono fun n hn => hn _ le_rfl
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ)⟩
  obtain ⟨F,hF,hu⟩ := sumDifferences hs hd
  have ht : tsupport F ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have eq : (fun n => G n x) = fun _ => 0 :=
      funext fun n => image_eq_zero_of_notMem_tsupport fun hp => hn (hk _ _ hp)
    exact hx (tendsto_nhds_unique (hu.tendsto_at x) (eq.symm ▸ tendsto_const_nhds))
  refine ⟨F,K,hF,hK.of_isClosed_subset isClosed_closure ht,hK,ht,fun τ hτ =>
    ⟨fun ε _ => hk τ ε,Metric.tendstoUniformly_iff.mpr ?_⟩⟩
  intro δ hδ
  obtain ⟨C,_,hC⟩ := he χ τ hχ hτ 0
  have ht' : Tendsto (fun n : ℕ => C * (2:ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
      (by norm_num)).const_mul C
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hC.and (ht'.eventually (gt_mem_nhds (half_pos hδ)))).and
    (Metric.tendstoUniformly_iff.mp hu _ (half_pos hδ)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < (2:ℝ)⁻¹ ^ m by positivity))] with ε hε hsmall x
  change 0 < ε at hε
  change ε < (2:ℝ)⁻¹ ^ m at hsmall
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hε
    (hsmall.le.trans (pow_le_one₀ (by norm_num) (by norm_num)))
    (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  have hmn : m ≤ n := by
    by_contra! hh
    exact (hn.trans hsmall).not_ge (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
  obtain ⟨⟨h1,h2⟩,h3⟩ := hm n hmn
  refine lt_of_le_of_lt (dist_triangle _ (G n x) _) (add_halves δ ▸ ?_)
  apply add_lt_add (h3 x)
  rw [dist_comm,dist_eq_norm]
  simpa [G] using (h1 ε hn.le hn' x).trans_lt h2


open AN15.Transport
open private integralCoordinates pullJet jets jets.common boundedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private affineJet fixedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

def coords (N : ℕ) : Space N ≃L[ℝ] E N :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).symm

def slicePhase (φ : E d × E N → ℝ) (x : E d) (u : Space N) : ℂ :=
  φ (x,coords N u)

lemma energyLower (h : IsPhase Ω φ) {x : E d} {u : Space N}
    (hp : (x,coords N u) ∈ Ω) :
    ‖gradient φ (x,coords N u)‖ ^ 2 ≤ energy (slicePhase φ x) u := by
  have de := ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have dφ := (Complex.ofRealCLM.hasFDerivAt.comp _ de).comp u
    ((hasFDerivAt_prodMk_right x (coords N u)).comp u (coords N).hasFDerivAt)
  have he (i : Fin N) : partialD i (slicePhase φ x) u =
      (gradient φ (x,coords N u) i : ℂ) := by
    unfold partialD slicePhase
    erw [dφ.fderiv]
    rfl
  have h0 : 0 ≤ energy (slicePhase φ x) u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.le_sqrt (norm_nonneg _) h0,← Complex.norm_real,← he]
  exact Finset.single_le_sum (f := fun j => ‖partialD j (slicePhase φ x) u‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

lemma sliceBound {b : E d × E N → ℂ} {S : Set (E d × E N)} (hs : IsOpen S)
    (hb : ContDiffOn ℝ ∞ b S) {x : E d} {u : Space N} (hp : (x,coords N u) ∈ S)
    {A : ℝ} {n : ℕ} (ha : ∀ j ≤ n, ‖iteratedFDeriv ℝ j b (x,coords N u)‖ ≤ A) :
    jetBound (A * max 1 ‖(coords N).toContinuousLinearMap‖ ^ n) u n
      (fun t => b (x,coords N t)) := by
  let V := (fun y : E N => (x,y)) ⁻¹' S
  have hv : IsOpen V := hs.preimage (continuous_const.prodMk continuous_id)
  have hd : ContDiffOn ℝ ∞ (fun y => b (x,y)) V :=
    hb.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => hz
  apply pullJet (coords N) hv hd (show coords N u ∈ V from hp) le_rfl
  intro j hj
  let L := ContinuousLinearMap.inr ℝ (E d) (E N)
  have hl : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro v
    simp [L,Prod.norm_def]
  have he := affineJet L (x,0) hs hb (x := coords N u)
    (by simpa [L] using hp) j
  simp [L] at he
  exact he.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl)).trans
    (ha j hj))


variable {ι : Type} {K : Set (E d × E N)} {b : ι → E d × E N → ℂ}
  {R : ι → ℝ}

def Weighted (K : Set (E d × E N)) (φ : E d × E N → ℝ)
    (b : ι → E d × E N → ℂ) :=
  ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ p ∈ K,
    ‖iteratedFDeriv ℝ j (b i) p‖ ≤ C * ‖gradient φ p‖ ^ k

structure Family (K : Set (E d × E N)) (φ : E d × E N → ℝ)
    (b : ι → E d × E N → ℂ) : Prop where
  supp : ∀ i, tsupport (b i) ⊆ K
  off : ∀ i, ∀ p ∈ tsupport (b i), gradient φ p ≠ 0
  smooth : ∀ i, ContDiff ℝ ∞ (b i)
  bounds : Weighted K φ b

lemma Weighted.common (h : Weighted K φ b) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ p ∈ K, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (b i) p‖ ≤ C * min 1 (‖gradient φ p‖ ^ 2) ^ k := by
  choose c hc hc' using h
  let B := fun j => max (c j 0) (c j (2*k))
  have hn (j) : 0 ≤ B j := (hc j 0).trans (le_max_left _ _)
  refine ⟨∑ j ∈ Finset.range (n+1), B j,Finset.sum_nonneg fun j _ => hn j,
    fun i p hp j hj => ?_⟩
  have hl := Finset.single_le_sum (f := B) (fun j _ => hn j)
    (show j ∈ Finset.range (n+1) by simpa)
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (by positivity))
  rcases le_total 1 (‖gradient φ p‖ ^ 2) with h1 | h1
  · rw [min_eq_left h1,one_pow,mul_one]
    exact (by simpa using hc' j 0 i p hp : ‖iteratedFDeriv ℝ j (b i) p‖ ≤ c j 0).trans
      (le_max_left _ _)
  · rw [min_eq_right h1,← pow_mul]
    exact (hc' j (2*k) i p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

def wave (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (r : ℝ) (p : E d × E N) :=
  Complex.exp (Complex.I * r * (φ p : ℂ)) * a p

def osc (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (r : ℝ) (x : E d) :=
  ∫ t : E N, wave φ a r (x,t)

open private jetBound.mono from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.TransportIBP
lemma baseDecay (h : IsPhase Ω φ) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hf : Family K φ b) (hr : ∀ i, 1 ≤ R i) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖osc φ (b i) (R i) x‖ ≤ C * (R i ^ n)⁻¹ := by
  let f := Complex.ofRealCLM ∘ φ
  have hφ : ContDiffOn ℝ ∞ f Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn h.2.1
  obtain ⟨B,hB⟩ := jets.common (fixedJets (ι := Unit) hk h.1.1 hs hφ (n+1))
  let L := max 1 ‖(coords N).toContinuousLinearMap‖
  have hl : 0 ≤ L := by unfold L; positivity
  obtain ⟨D,hD,heq⟩ := integralCoordinates (coords N) (volume : Measure (E N))
  obtain ⟨k,hk'⟩ := flatIBP ((coords N).toHomeomorph.isCompact_preimage.mpr
    (hk.image continuous_snd)) n (show 0 ≤ |B| * L^(n+1) by positivity)
  obtain ⟨A,hA,hA'⟩ := hf.bounds.common n k
  obtain ⟨C,hC,hc⟩ := hk' (A * L^n) (by positivity)
  refine ⟨D*C,by positivity,fun i x => ?_⟩
  let g := fun t => b i (x,coords N t)
  have hg : ContDiff ℝ ∞ g := (hf.smooth i).comp (contDiff_const.prodMk (coords N).contDiff)
  have ht : tsupport g ⊆ (fun t => (x,coords N t)) ⁻¹' K :=
    (tsupport_comp_subset_preimage (b i) (continuous_const.prodMk (coords N).continuous)).trans
      (Set.preimage_mono (hf.supp i))
  unfold osc
  rw [heq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  refine hc (slicePhase φ x) g hg (fun t ht' => ⟨_,ht ht',rfl⟩) ?_ _ (hr i)
  intro t ht'
  have hp : (x,coords N t) ∈ K := ht ht'
  have ho := hs hp
  have hn := hf.off i _ (tsupport_comp_subset_preimage (b i)
    (continuous_const.prodMk (coords N).continuous) ht')
  have he := energyLower h ho
  refine ⟨?_,le_rfl,(pow_pos (norm_pos_iff.mpr hn) 2).trans_le he,?_,?_⟩
  · have hu : Continuous (fun u => (x,coords N u)) :=
      continuous_const.prodMk (coords N).continuous
    filter_upwards [hu.continuousAt.eventually (h.1.1.eventually_mem ho)] with y hy
    exact (hφ.contDiffAt (h.1.1.mem_nhds hy)).comp y (f := fun u => (x,coords N u))
      (contDiffAt_const.prodMk (coords N).contDiff.contDiffAt)
  · exact (sliceBound h.1.1 hφ ho (n := n+1) (A := |B|)
      (fun j hj => (hB () _ hp j hj).trans (le_abs_self B))).2
  · have hbb := sliceBound isOpen_univ (hf.smooth i).contDiffOn
      (show (x,coords N t) ∈ Set.univ from trivial) (hA' i _ hp)
    apply jetBound.mono hbb
    change A * _ * L ^ n ≤ _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (min_le_min_left _ he) _)
      (by positivity)


lemma Weighted.mul {g : ι → E d × E N → ℂ} (hb : Weighted K φ b)
    (ho : IsOpen Ω) (hs : K ⊆ Ω) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Ω)
    (hf : ∀ i, ContDiffOn ℝ ∞ (b i) Ω) (hj : ∀ n, jets K n g) :
    Weighted K φ (fun i p => g i p * b i p) := by
  intro j k
  obtain ⟨A,hA⟩ := jets.common (hj j)
  choose C hC hC' using hb
  let L := fun l => (j.choose l : ℝ) * |A| * C (j-l) k
  refine ⟨∑ l ∈ Finset.range (j+1), L l,Finset.sum_nonneg (fun l _ =>
    mul_nonneg (by positivity) (hC _ _)),fun i p hp => ?_⟩
  have he := norm_iteratedFDerivWithin_mul_le (hg i) (hf i) ho.uniqueDiffOn (hs hp)
    (n := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ ho (hs hp)] at he
  apply he.trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  rw [iteratedFDerivWithin_of_isOpen _ ho (hs hp),iteratedFDerivWithin_of_isOpen _ ho (hs hp)]
  unfold L
  rw [mul_assoc _ (C _ _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hA i _ hp l (by simpa using hl)).trans
    (le_abs_self _)) (by positivity)) (hC' _ _ i _ hp) (by positivity) (by positivity)

def derivAmp (b : ι → E d × E N → ℂ) (v : E d) (i : ι) (p : E d × E N) :=
  fderiv ℝ (b i) p (v,0)

def phaseAmp (φ : E d × E N → ℝ) (b : ι → E d × E N → ℂ) (v : E d)
    (i : ι) (p : E d × E N) :=
  (fderiv ℝ φ p (v,0) : ℂ) * b i p

lemma smoothOff {g : E d × E N → ℂ} (h : IsOpen Ω) (hs : tsupport g ⊆ Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) : ContDiff ℝ ∞ g := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ tsupport g
  · exact hg.contDiffAt (h.mem_nhds (hs hp))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hp)

lemma Family.next (hf : Family K φ b) (h : IsPhase Ω φ) (hk : IsCompact K)
    (hs : K ⊆ Ω) (v : E d) : Family K φ (derivAmp b v) ∧ Family K φ (phaseAmp φ b v) := by
  have hd (i) : tsupport (derivAmp b v i) ⊆ tsupport (b i) := by
    apply Set.Subset.trans _ (tsupport_fderiv_subset ℝ)
    apply closure_mono
    intro p hp he
    apply hp
    simp [derivAmp,show fderiv ℝ (b i) p = 0 from he]
  let g := fun p => (fderiv ℝ φ p (v,0) : ℂ)
  have hg : ContDiffOn ℝ ∞ g Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (((contDiffOn_infty_iff_fderiv_of_isOpen h.1.1).mp h.2.1).2.clm_apply contDiffOn_const)
  have ht (i) : tsupport (phaseAmp φ b v i) ⊆ tsupport (b i) :=
    tsupport_mul_subset_right (f := g) (g := b i)
  refine ⟨⟨fun i => (hd i).trans (hf.supp i),fun i p hp => hf.off i p (hd i hp),
    fun i => ((hf.smooth i).fderiv_right (by simp)).clm_apply contDiff_const,?_⟩,
    ⟨fun i => (ht i).trans (hf.supp i),fun i p hp => hf.off i p (ht i hp),
    fun i => smoothOff h.1.1 ((ht i).trans ((hf.supp i).trans hs))
      (hg.mul (hf.smooth i).contDiffOn),
    hf.bounds.mul h.1.1 hs (fun _ => hg) (fun i => (hf.smooth i).contDiffOn)
      (fixedJets hk h.1.1 hs hg)⟩⟩
  intro j k
  obtain ⟨C,hC,hb⟩ := hf.bounds (j+1) k
  refine ⟨‖(v,(0:E N))‖ * C,by positivity,fun i p hp => ?_⟩
  apply (norm_iteratedFDeriv_clm_apply_const
    ((hf.smooth i).fderiv_right (m := ∞) (by simp) |>.contDiffAt) (by simp)).trans
  rw [norm_iteratedFDeriv_fderiv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i p hp) (norm_nonneg _)


open private dp dpData diffInt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

lemma waveSmooth (h : IsPhase Ω φ) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hf : Family K φ b) (i : ι) (r : ℝ) :
    ContDiff ℝ ∞ (wave φ (b i) r) ∧ HasCompactSupport (wave φ (b i) r) := by
  have ht : tsupport (wave φ (b i) r) ⊆ tsupport (b i) :=
    tsupport_mul_subset_right (f := fun p => Complex.exp (Complex.I * r * (φ p : ℂ)))
  refine ⟨smoothOff h.1.1 (ht.trans ((hf.supp i).trans hs)) ?_,
    hk.of_isClosed_subset isClosed_closure (ht.trans (hf.supp i))⟩
  have hc : ContDiffOn ℝ ∞ (fun p => (φ p : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn h.2.1
  exact (contDiffOn_const.mul hc).cexp.mul (hf.smooth i).contDiffOn

lemma oscDerivative (h : IsPhase Ω φ) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hf : Family K φ b) (i : ι) (r : ℝ) (v : E d) :
    (fun x => fderiv ℝ (osc φ (b i) r) x v) =
    osc φ (derivAmp b v i) r + (Complex.I * (r : ℂ)) • osc φ (phaseAmp φ b v i) r := by
  obtain ⟨hd,hp⟩ := waveSmooth h hk hs hf i r
  obtain ⟨h₁,h₂⟩ := hf.next h hk hs v
  obtain ⟨hd₁,hp₁⟩ := waveSmooth h hk hs h₁ i r
  obtain ⟨hd₂,hp₂⟩ := waveSmooth h hk hs h₂ i r
  obtain ⟨hd',hp'⟩ := dpData hd hp
  funext x
  unfold osc
  rw [(diffInt volume hd hp x).fderiv, ContinuousLinearMap.integral_apply
    (sliceInt volume hd' hp' x),Pi.add_apply,Pi.smul_apply,← integral_smul]
  erw [← integral_add (sliceInt volume hd₁ hp₁ x)
    ((sliceInt volume hd₂ hp₂ x).smul (Complex.I * (r : ℂ)))]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : (x,t) ∈ tsupport (b i)
  · have dφ := ((h.2.1.contDiffAt (h.1.1.mem_nhds (hs (hf.supp i ht)))).differentiableAt
      (by simp)).hasFDerivAt
    have de := (((Complex.ofRealCLM.hasFDerivAt.comp _ dφ).const_mul
      (Complex.I * (r : ℂ))).cexp).mul ((hf.smooth i).differentiable (by simp) (x,t)).hasFDerivAt
    unfold dp wave
    erw [de.fderiv]
    simp [derivAmp,phaseAmp,smul_eq_mul]
    ring
  · have hu : (x,t) ∉ tsupport (wave φ (b i) r) :=
      fun hh => ht (tsupport_mul_subset_right
        (f := fun p => Complex.exp (Complex.I * r * (φ p : ℂ))) hh)
    have hz : fderiv ℝ (wave φ (b i) r) (x,t) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx => hu (tsupport_fderiv_subset ℝ hx)
    have hz' : fderiv ℝ (b i) (x,t) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx => ht (tsupport_fderiv_subset ℝ hx)
    simp [dp,hz,wave,derivAmp,phaseAmp,hz',image_eq_zero_of_notMem_tsupport ht]

lemma oscSmooth (h : IsPhase Ω φ) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hf : Family K φ b) (i : ι) (r : ℝ) : ContDiff ℝ ∞ (osc φ (b i) r) :=
  smoothInt volume (waveSmooth h hk hs hf i r).1 (waveSmooth h hk hs hf i r).2

lemma directionalDecay (h : IsPhase Ω φ) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hr : ∀ i, 1 ≤ R i) (j n : ℕ) (hf : Family K φ b) (v : Fin j → E d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (osc φ (b i) (R i)) x v‖ ≤ C * (R i ^ n)⁻¹ := by
  induction j generalizing n b with
  | zero =>
    obtain ⟨C,hC,hb⟩ := baseDecay h hk hs hf hr n
    exact ⟨C,hC,fun i x => by rw [iteratedFDeriv_zero_apply]; exact hb i x⟩
  | succ j ih =>
    let w := v (Fin.last j)
    obtain ⟨h₁,h₂⟩ := hf.next h hk hs w
    obtain ⟨A,ha,ha'⟩ := ih n h₁ (Fin.init v)
    obtain ⟨B,hb,hb'⟩ := ih (n+1) h₂ (Fin.init v)
    refine ⟨A+B,by positivity,fun i x => ?_⟩
    have hr' := zero_lt_one.trans_le (hr i)
    have hd := oscSmooth h hk hs hf i (R i)
    have hd₁ := oscSmooth h hk hs h₁ i (R i)
    have hd₂ := oscSmooth h hk hs h₂ i (R i)
    rw [iteratedFDeriv_succ_apply_right,← iteratedFDeriv_clm_apply_const_apply
      (hd.fderiv_right (m := ∞) (by simp)) (by simp),oscDerivative h hk hs hf i (R i) w,
      iteratedFDeriv_add_apply (g := (Complex.I * (R i : ℂ)) • osc φ (phaseAmp φ b w i) (R i))
      (hd₁.contDiffAt.of_le (by simp))
      ((hd₂.const_smul (Complex.I * (R i : ℂ))).contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hd₂.contDiffAt.of_le (by simp)),add_apply,smul_apply,add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add (ha' i x)
    rw [norm_smul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hr'.le,one_mul]
    apply (mul_le_mul_of_nonneg_left (hb' i x) hr'.le).trans
    rw [pow_succ]
    exact le_of_eq (by field_simp)

lemma jetDecay (h : IsPhase Ω φ) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hr : ∀ i, 1 ≤ R i) (hf : Family K φ b) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (osc φ (b i) (R i)) x‖ ≤ C * (R i ^ n)⁻¹ := by
  let T := fun z : ι × E d => (R z.1 ^ n) • iteratedFDeriv ℝ j
    (osc φ (b z.1) (R z.1)) z.2
  obtain ⟨C,hC⟩ := boundedJets T (by
    intro v
    obtain ⟨A,_,hA⟩ := directionalDecay h hk hs hr j n hf v
    refine ⟨A,fun z => ?_⟩
    have hr' := zero_lt_one.trans_le (hr z.1)
    unfold T
    rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (hA z.1 z.2) (by positivity)).trans
    exact le_of_eq (by field_simp))
  refine ⟨max C 0,le_max_right _ _,fun i x => ?_⟩
  have hr' := zero_lt_one.trans_le (hr i)
  have H := hC (i,x)
  simp only [T,norm_smul,Real.norm_of_nonneg (pow_nonneg hr'.le n)] at H
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact H.trans (le_max_left _ _)


variable {χ τ : E N → ℂ}

def window (χ τ : E N → ℂ) (s : ℝ) (p : E d × E N) :=
  τ (s • p.2) - χ p.2

def shell (χ τ : E N → ℂ) (a : E d × E N → ℂ) (μ R s : ℝ) (p : E d × E N) :=
  window χ τ s p * rescale a μ R p

def scales := Set.Icc ((2:ℝ)⁻¹) 1

lemma windowJets (hχ : FrequencyCutoff χ) (hτ : FrequencyCutoff τ)
    (hk : IsCompact K) {s : ι → ℝ} (hs : ∀ i, s i ∈ scales) (n : ℕ) :
    jets K n (fun i => window χ τ (s i)) := by
  let g := fun z : (E d × E N) × ℝ => window χ τ z.2 z.1
  have hg : ContDiff ℝ ∞ g := by
    have h₁ := hχ.1
    have h₂ := hτ.1
    unfold g window
    fun_prop
  let L := ContinuousLinearMap.inl ℝ (E d × E N) ℝ
  intro j _
  obtain ⟨C,hC⟩ := (hk.prod (show IsCompact scales from isCompact_Icc)).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (show (j : ℕ∞ω) ≤ ∞ by simp)).continuousOn
  refine ⟨|C| * ‖L‖^j,by positivity,fun i p hp => ?_⟩
  have he := affineJet L (0,s i) isOpen_univ hg.contDiffOn (x := p) trivial j
  simp only [L,ContinuousLinearMap.inl_apply,Prod.mk_add_mk,zero_add,add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right ((hC (p,s i) ⟨hp,hs i⟩).trans
    (le_abs_self _)) (by positivity))

lemma annulus (hχ : FrequencyCutoff χ) (hτ : FrequencyCutoff τ) :
    ∃ l u : ℝ, 0 < l ∧ ∀ s ∈ scales, ∀ t : E N, τ (s • t) - χ t ≠ 0 →
      l ≤ ‖t‖ ∧ ‖t‖ ≤ u := by
  obtain ⟨l,hl,hl'⟩ := Metric.mem_nhds_iff.mp (hχ.2.2.and hτ.2.2)
  obtain ⟨A,hA⟩ := hχ.2.1.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨B,hB⟩ := hτ.2.1.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨l,max A (2*B),hl,fun s hs t ht => ?_⟩
  obtain ⟨hs₁,hs₂⟩ := hs
  have hsp : 0 < s := lt_of_lt_of_le (by norm_num) hs₁
  have he : ‖s • t‖ = s * ‖t‖ := by rw [norm_smul,Real.norm_of_nonneg hsp.le]
  constructor
  · by_contra! hh
    have hx := (hl' (show t ∈ Metric.ball 0 l by simpa using hh)).1
    have hy := (hl' (show s • t ∈ Metric.ball 0 l by
      rw [Metric.mem_ball,dist_zero_right,he]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs₂).trans_lt hh)).2
    exact ht (sub_eq_zero.mpr (hy.trans hx.symm))
  · by_cases hx : χ t = 0
    · have hy : τ (s • t) ≠ 0 := by simpa [hx] using ht
      have hh : ‖s • t‖ ≤ B := hB _ (subset_tsupport τ hy)
      rw [he] at hh
      apply le_max_of_le_right
      linarith [mul_le_mul_of_nonneg_right hs₁ (norm_nonneg t)]
    exact le_max_of_le_left (hA _ (subset_tsupport χ hx))

lemma compactShell (h : IsPhase Ω φ) (hl : angularLocalization Ω a)
    (hχ : FrequencyCutoff χ) (hτ : FrequencyCutoff τ) (μ : ℝ) :
    ∃ K : Set (E d × E N), IsCompact K ∧ K ⊆ Ω ∧
      ∀ R : ℝ, 0 < R → ∀ s ∈ scales, tsupport (shell χ τ a μ R s) ⊆ K := by
  obtain ⟨L,hL,hL',hs⟩ := hl
  obtain ⟨l,u,hlo,hu⟩ := annulus hχ hτ
  let F := fun z : (E d × E N) × ℝ => (z.1.1,z.2 • z.1.2)
  have hk := (hL.prod (isCompact_Icc (a := l) (b := u))).image
    (show Continuous F by unfold F; fun_prop)
  refine ⟨_,hk,?_,fun R hR s hsc => closure_minimal ?_ hk.isClosed⟩
  · rintro _ ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩
    exact (h.1.2 q (hL' hq)).2 _ (hlo.trans_le ht.1)
  intro p hp
  change window χ τ s p * rescale a μ R p ≠ 0 at hp
  have ht := hu s hsc p.2 (left_ne_zero_of_mul hp)
  have hn := norm_pos_iff.mp (hlo.trans_le ht.1)
  have ha : a (p.1,R • p.2) ≠ 0 := by
    intro e
    exact right_ne_zero_of_mul hp (by simp [rescale,e])
  refine ⟨(_,‖p.2‖),⟨hs _ (subset_tsupport a ha) (smul_ne_zero hR.ne' hn),ht⟩,?_⟩
  simp only [F,norm_smul,Real.norm_of_nonneg hR.le,smul_smul]
  rw [mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),
    one_mul,inv_mul_cancel₀ hR.ne',one_smul]

lemma shellFamily (hU : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    (h : IsCleanPhase Ω φ e Λ) (ha : phaseSymbol U μ a)
    {M : ℝ} (hm : ∀ u ∈ criticalSet Ω φ, M < ‖u.2‖ → u ∉ tsupport a)
    (hχ : FrequencyCutoff χ) (hτ : FrequencyCutoff τ)
    (hk : IsCompact K) (hs : K ⊆ Ω) {s : ι → ℝ} (hsc : ∀ i, s i ∈ scales)
    (hr : ∀ i, 1 ≤ R i) (hr' : ∀ i, ∀ z ∈ K, M < R i * (‖z.2‖ / 2))
    (ht : ∀ i, tsupport (shell χ τ a μ (R i) (s i)) ⊆ K) :
    Family K φ (fun i => shell χ τ a μ (R i) (s i)) := by
  have hw (i) : ContDiffOn ℝ ∞ (window (d := d) χ τ (s i)) Ω := by
    have h₁ := hχ.1
    have h₂ := hτ.1
    unfold window
    fun_prop
  have hd (i) : ContDiffOn ℝ ∞ (rescale a μ (R i)) Ω := by
    unfold rescale
    exact (show ContDiffOn ℝ ∞ (fun _ => (R i ^ (-μ) : ℝ)) Ω from contDiffOn_const).smul (ha.1.comp
      (show ContDiffOn ℝ ∞ (fun p : E d × E N => (p.1,R i • p.2)) Ω by fun_prop)
      (fun p hp => ⟨(hU hp).1,trivial⟩))
  have hb : Weighted K φ (fun i => rescale a μ (R i)) := by
    intro j k
    obtain ⟨C,hC,hb⟩ := weightedJets hU h ha hm hk hs j k
    exact ⟨C,hC,fun i => hb _ (hr i) (hr' i)⟩
  refine ⟨ht,?_,fun i => smoothOff h.1.1.1 ((ht i).trans hs) ((hw i).mul (hd i)),
    hb.mul h.1.1.1 hs hw hd (windowJets hχ hτ hk hsc)⟩
  intro i p hp he
  have hp' := ht i hp
  have hrp := zero_lt_one.trans_le (hr i)
  have hc : p ∈ criticalSet Ω φ := ⟨hs hp',fun j => congrFun he j⟩
  exact rescaleOff (μ := μ) h.1 hc hm hrp ((hr' i p hp').trans_le
    (mul_le_mul_of_nonneg_left (half_le_self (norm_nonneg _)) hrp.le))
      (tsupport_mul_subset_right (f := window χ τ (s i)) (g := rescale a μ (R i)) hp)


lemma difference (hU : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    (h : IsPhase Ω φ) (ha : phaseSymbol U μ a) (hl : angularLocalization Ω a)
    (hz : ∀ u : E d × E N, ‖u.2‖ ≤ 1 → a u = 0)
    (hχ : FrequencyCutoff χ) (hτ : FrequencyCutoff τ)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    phaseCutoffKernel φ a τ ε - phaseCutoffKernel φ a χ r⁻¹ =
    (phaseFactor d N * ((r ^ (μ + N) : ℝ) : ℂ)) •
      osc φ (shell χ τ a μ r (ε*r)) r := by
  funext x
  let G := fun (b : E N → ℂ) (δ : ℝ) (t : E N) =>
    Complex.exp (Complex.I * (φ (x,t) : ℂ)) * (a (x,t) * b (δ • t))
  have hi (b : E N → ℂ) (hb : FrequencyCutoff b) (δ : ℝ) (hδ : 0 < δ) :
      Integrable (G b δ) := by
    have hd : ContDiff ℝ ∞ (fun t : E N => b (δ • t)) := hb.1.comp (by fun_prop)
    have ht : HasCompactSupport (fun t : E N => b (δ • t)) := by
      apply HasCompactSupport.intro (hb.2.1.image
        (show Continuous (fun x : E N => δ⁻¹ • x) by fun_prop))
      exact fun y hy => image_eq_zero_of_notMem_tsupport fun hz' =>
        hy ⟨_,hz',inv_smul_smul₀ hδ.ne' y⟩
    obtain ⟨hs,hk⟩ := integrandData hU h ha hl hz hd ht
    exact sliceInt volume hs hk x
  let F := fun t => G τ ε t - G χ r⁻¹ t
  have hg : (∫ t, F t) = (r ^ N : ℝ) • ∫ u, F (r • u) := by
    simpa [smul_inv_smul₀ hr.ne', E] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
        (fun u => F (r • u)) hr.le
  let c := phaseFactor (Module.finrank ℝ (E d)) N
  change c * (∫ t, G τ ε t) - c * (∫ t, G χ r⁻¹ t) = _
  rw [← mul_sub,← integral_sub (hi τ hτ ε he) (hi χ hχ _ (inv_pos.mpr hr)),hg,
    Pi.smul_apply,smul_eq_mul,Complex.real_smul]
  unfold c osc
  rw [show Module.finrank ℝ (E d) = d by simp [E],← integral_const_mul,← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [F,G,inv_smul_smul₀ hr.ne',smul_smul,wave,shell,window,rescale,Complex.real_smul]
  by_cases hn : a (x,r • t) = 0
  · simp [hn]
  have hp := supportCone h hl hz (subset_tsupport a hn)
  have ho : (x,t) ∈ Ω := by
    simpa [inv_smul_smul₀ hr.ne'] using (h.1.2 _ hp).2 _ (inv_pos.mpr hr)
  rw [h.2.2 (x,t) ho r hr,Complex.ofReal_mul,← mul_assoc Complex.I,
    Real.rpow_add hr,Real.rpow_natCast,Real.rpow_neg hr.le]
  push_cast
  have hne : ((r ^ μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hr μ).ne'
  field_simp
  <;> ring

lemma largeShell (h : IsPhase Ω φ) (hk : IsCompact K) (hs : K ⊆ Ω) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, M < (2:ℝ)^n * (‖z.2‖ / 2) := by
  rcases K.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨q,hq,hmin⟩ := hk.exists_isMinOn he continuous_snd.norm.continuousOn
  have hp := half_pos (norm_pos_iff.mpr (h.1.2 q (hs hq)).1)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (M / (‖q.2‖ / 2)))] with n hn z hz
  exact ((div_lt_iff₀ hp).mp hn).trans_le
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hmin hz) (by norm_num)) (by positivity))


lemma estimateShells (hU : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    (h : IsCleanPhase Ω φ e Λ) (ha : phaseSymbol U μ a) (hl : angularLocalization Ω a)
    (hz : ∀ u : E d × E N, ‖u.2‖ ≤ 1 → a u = 0)
    {M : ℝ} (hm : ∀ u ∈ criticalSet Ω φ, M < ‖u.2‖ → u ∉ tsupport a) :
    ShellEstimate φ a := by
  intro χ τ hχ hτ j
  obtain ⟨K,hk,hs,ht⟩ := compactShell h.1 hl hχ hτ μ
  let I := {z : ℝ × ℝ // 1 ≤ z.1 ∧ (∀ p ∈ K, M < z.1 * (‖p.2‖ / 2)) ∧ z.2 ∈ scales}
  let r := fun i : I => i.val.1
  let s := fun i : I => i.val.2
  have hr (i : I) : 1 ≤ r i := i.property.1
  have hf := shellFamily (R := r) (s := s) hU h ha hm hχ hτ hk hs
    (fun i => i.property.2.2) hr (fun i => i.property.2.1)
    (fun i => ht _ (zero_lt_one.trans_le (hr i)) _ i.property.2.2)
  obtain ⟨m,hm'⟩ := exists_nat_gt (μ + N)
  obtain ⟨C,hC,hb⟩ := jetDecay h.1 hk hs hr hf j (m+1)
  refine ⟨‖phaseFactor d N‖ * C,by positivity,?_⟩
  filter_upwards [largeShell h.1 hk hs M] with n hn ε hlo hhi x
  have he : 0 < ε := lt_of_lt_of_le (by positivity) hlo
  let L := (2:ℝ)^n
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hp := zero_lt_one.trans_le hL
  rw [pow_succ,inv_pow,mul_comm] at hlo
  rw [inv_pow] at hhi
  have hsc : ε * L ∈ scales :=
    ⟨(div_le_iff₀ hp).mp (by rw [div_eq_mul_inv]; exact hlo),
     (le_div_iff₀ hp).mp (by rw [one_div]; exact hhi)⟩
  let i : I := ⟨(L,ε * L),hL,hn,hsc⟩
  have hd := oscSmooth h.1 hk hs hf i (r i)
  have hb' := hb i x
  rw [inv_pow,difference (r := L) hU h.1 ha hl hz hχ hτ hp he,
    iteratedFDeriv_const_smul_apply (hd.contDiffAt.of_le (by simp)),norm_smul,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
  have hw : L ^ (μ + N) ≤ L ^ m := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL hm'.le
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hb'
    (norm_nonneg _) (by positivity)).trans
  change ‖phaseFactor d N‖ * L^m * (C * (L^(m+1))⁻¹) ≤ ‖phaseFactor d N‖ * C * L⁻¹
  rw [pow_succ]
  exact le_of_eq (by field_simp)

theorem smoothLimit : Expected.smoothLimit := by
  rintro d N e U Ω φ Λ μ a _ hU h ha hl hz ⟨M,_,hm⟩
  exact assemble hU h.1 ha hl hz (estimateShells hU h ha hl hz hm)

end JointExpansions.AN19.FlatPhaseKernel
