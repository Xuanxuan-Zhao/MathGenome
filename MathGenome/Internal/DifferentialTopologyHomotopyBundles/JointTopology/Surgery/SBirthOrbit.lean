import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SBirthOrbit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBirthPolynomial
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace JointTopology.Birth
open SmoothManifolds.ModelData MorseData Set Filter Topology Real
open private first inside normal dot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBirthPolynomial
variable {k l : ℕ} {b R c : ℝ}

private theorem waveD (b c t : ℝ) :
    HasDerivAt (wave b c) (b^2 - wave b c t ^ 2) t := by
  let x := b*(t-c)
  have h := ((hasDerivAt_id' t).sub_const c).const_mul b
  have d := (((Real.hasDerivAt_sinh x).comp t h).div
    ((Real.hasDerivAt_cosh x).comp t h) (by exact (cosh_pos x).ne')).const_mul b
  unfold wave
  simp only [tanh_eq_sinh_div_cosh]
  convert d using 1 <;> try rfl
  simp only [Function.comp_apply, x]
  field_simp

private theorem waveAbs (hb : 0 < b) (c t : ℝ) : |wave b c t| < b := by
  rw [wave, abs_mul, abs_of_pos hb]
  exact mul_lt_of_lt_one_right hb (abs_tanh_lt_one _)

private theorem tanhTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h' := (tendsto_const_nhds (x := (1:ℝ)) |>.sub (h.mul h)).div
    (tendsto_const_nhds.add (h.mul h)) (by norm_num : (1:ℝ)+0*0 ≠ 0)
  norm_num at h'
  refine h'.congr' (Eventually.of_forall fun x => ?_)
  simp only [Pi.div_apply, tanh_eq, exp_neg]
  field_simp

private theorem waveTop (hb : 0 < b) (c : ℝ) : Tendsto (wave b c) atTop (𝓝 b) := by
  have h : Tendsto (fun t => b*(t-c)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-c) tendsto_id).const_mul_atTop hb
  simpa [wave, Function.comp_def] using! (tanhTop.comp h).const_mul b

private theorem waveBot (hb : 0 < b) (c : ℝ) : Tendsto (wave b c) atBot (𝓝 (-b)) := by
  have h : Tendsto (fun t => b*(t-c)) atBot atBot :=
    (tendsto_atBot_add_const_right _ (-c) tendsto_id).const_mul_atBot hb
  simpa [wave, Function.comp_def, tanh_neg] using!
    ((tanhTop.comp (tendsto_neg_atBot_atTop.comp h)).const_mul b).neg

private theorem decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a t : ℝ} {s : Set ℝ} {L : Filter ℝ} [NeBot L]
    (hs : Convex ℝ s) (ht : t ∈ s) (he : ∀ᶠ x in L, x ∈ s)
    (hu : UniqueDiffOn ℝ s) (hf : Tendsto f L (𝓝 0))
    (ha : Tendsto (fun x => -a*x) L atBot)
    (hd : ∀ x ∈ s, HasDerivAt f (a • f x) x) : f t = 0 := by
  let g := fun x => exp (-a*x) • f x
  have dg (x) (hx : x ∈ s) : HasDerivAt g 0 x := by
    have D := (((hasDerivAt_id' x).const_mul (-a)).exp).smul (hd x hx)
    simpa [g, Pi.smul_def, smul_smul, mul_neg] using! D
  have eq : g =ᶠ[L] fun _ => g t := by
    filter_upwards [he] with x hx
    apply hs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (dg y hy).differentiableAt.differentiableWithinAt) _ hx ht
    intro y hy
    rw [fderivWithin_eq_fderiv (hu y hy) (dg y hy).differentiableAt,
      ← toSpanSingleton_deriv, (dg y hy).deriv]
    simp
  have lim : Tendsto g L (𝓝 0) := by
    simpa [g, Function.comp_def] using! (tendsto_exp_atBot.comp ha).smul hf
  have e : g t = 0 := tendsto_nhds_unique tendsto_const_nhds (lim.congr' eq)
  exact (smul_eq_zero.mp e).resolve_left (exp_pos _).ne'

private theorem vanishY {γ : ℝ → Space k l} {t : ℝ}
    (h : Tendsto γ atBot (𝓝 (axis (-b)))) (d : ∀ x ≤ t, Solves b γ x) :
    (γ t).2.1 = 0 :=
  decay (f := fun x => (γ x).2.1) (a := -2) (convex_Iic t) (show t ≤ t from le_rfl)
    (eventually_le_atBot t) (uniqueDiffOn_Iic t) h.snd_nhds.fst_nhds
    (tendsto_id.const_mul_atBot (by norm_num)) (fun x hx => (d x hx).2.1)

private theorem vanishX {γ : ℝ → Space k l} {t : ℝ}
    (h : Tendsto γ atTop (𝓝 (axis b))) (d : ∀ x ≥ t, Solves b γ x) :
    (γ t).1 = 0 :=
  decay (f := fun x => (γ x).1) (a := 2) (convex_Ici t) (show t ≤ t from le_rfl)
    (eventually_ge_atTop t) (uniqueDiffOn_Ici t) h.fst_nhds
    (tendsto_id.const_mul_atTop_of_neg (by norm_num)) (fun x hx => (d x hx).1)

private theorem expD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a t : ℝ) (x : E) :
    HasDerivAt (fun u => exp (a*u) • x) (a • exp (a*t) • x) t := by
  simpa [smul_smul, mul_comm] using (((hasDerivAt_id' t).const_mul a).exp.smul_const x)

private theorem shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {a : ℝ} (hx : ‖x‖ < R) (ha : a ≤ 0) : ‖exp a • x‖ < R := by
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr ha)) hx

private theorem patches (hb : 0 < b) (hr : b < R) : Patches k l R b := by
  constructor
  · rintro ⟨x,y,u⟩ h hu
    change |u| < b at hu
    simp only [Prod.norm_def, max_lt_iff] at h
    let c := -(artanh (u/b) / b)
    have e : wave b c 0 = u := by
      have hu' : u/b ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hb]
        exact (div_lt_one hb).mpr hu
      rw [wave, show b*(0-c) = artanh (u/b) by dsimp [c]; field_simp; ring,
        tanh_artanh hu', mul_div_cancel₀ _ hb.ne']
    have hw (t) := (waveAbs hb c t).trans hr
    have pos := hb.trans hr
    constructor
    · constructor
      · intro hy
        change y = 0 at hy
        refine ⟨fun t => (exp (2*t) • x, 0, wave b c t), by simp [e, hy], ?_, ?_⟩
        · have he := tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atBot (by norm_num : (0:ℝ) < 2))
          simpa [axis, Function.comp_def] using!
            (he.smul (tendsto_const_nhds (x:=x))).prodMk_nhds
              (tendsto_const_nhds.prodMk_nhds (waveBot hb c) (x := (0 : Euclidean l)))
        intro t ht
        refine ⟨?_, expD 2 t x, ?_, waveD b c t⟩
        · simp [Prod.norm_def, shrink h.1 (show 2*t ≤ 0 by linarith), hw t]
        · simpa using hasDerivAt_const t (0 : Euclidean l)
      · rintro ⟨γ,hγ,hl,hd⟩
        rw [← hγ]
        exact vanishY hl fun t ht => (hd t ht).2
    · constructor
      · intro hx
        change x = 0 at hx
        refine ⟨fun t => (0, exp (-2*t) • y, wave b c t), by simp [e, hx], ?_, ?_⟩
        · have he := tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
          simpa [axis, Function.comp_def] using!
            (tendsto_const_nhds (x:=(0 : Euclidean k))).prodMk_nhds
              ((he.smul (tendsto_const_nhds (x:=y))).prodMk_nhds (waveTop hb c))
        intro t ht
        refine ⟨?_, ?_, expD (-2) t y, waveD b c t⟩
        · simp [Prod.norm_def, shrink h.2.1 (show -(2*t) ≤ 0 by linarith), hw t]
        · simpa using hasDerivAt_const t (0 : Euclidean k)
      · rintro ⟨γ,hγ,hl,hd⟩
        rw [← hγ]
        exact vanishX hl fun t ht => (hd t ht).2
  · rintro ⟨x,y,u⟩
    exact ⟨(x,0,u),(0,y,0),rfl,rfl,by simp⟩

private theorem scalarUnique (hb : 0 < b) (hr : b < R)
    {u : ℝ → ℝ} (h : ∀ t, HasDerivAt u (b^2-u t^2) t)
    (hu : ∀ t, |u t| < R) (h₁ : Tendsto u atBot (𝓝 (-b))) (h₂ : Tendsto u atTop (𝓝 b)) :
    ∃ c, u = wave b c := by
  obtain ⟨x,hx⟩ := (h₁.eventually (gt_mem_nhds (neg_lt_zero.mpr hb))).exists
  obtain ⟨y,hy⟩ := (h₂.eventually (lt_mem_nhds hb)).exists
  obtain ⟨c,hc⟩ := intermediate_value_univ x y
    (show Continuous u from continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)
    (show (0:ℝ) ∈ Icc (u x) (u y) from ⟨hx.le,hy.le⟩)
  refine ⟨c, ODE_solution_unique_univ (K:=⟨2*R,by linarith⟩)
    (s:=fun _ => {z : ℝ | |z| < R}) (v:=fun _ z => b^2-z^2) (t₀:=c) ?_
    (fun t => ⟨h t,hu t⟩) (fun t => ⟨waveD b c t,(waveAbs hb c t).trans hr⟩) ?_⟩
  · intro t
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha d hd
    change |a| < R at ha
    change |d| < R at hd
    simp only [Real.dist_eq]
    rw [show b^2-a^2-(b^2-d^2) = -(a+d)*(a-d) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (show |a+d| ≤ 2*R by linarith [abs_add_le a d]) (abs_nonneg _)
  · simp [hc,wave]

private theorem firstExit {g : ℝ → ℝ} (hg : Continuous g)
    (ha : ∀ᶠ t in atBot, g t < R) {T : ℝ} (hT : R ≤ g T) :
    ∃ t ≤ T, g t = R ∧ ∀ x < t, g x < R := by
  let A := {x | R ≤ g x}
  have hA : IsClosed A := isClosed_le continuous_const hg
  obtain ⟨a,ha⟩ := eventually_atBot.1 ha
  have B : BddBelow A := ⟨a, fun x hx => le_of_not_ge fun h => (ha x h).not_ge hx⟩
  have H : ∀ x < sInf A, g x < R :=
    fun x hx => lt_of_not_ge fun h => hx.not_ge (csInf_le B (show x ∈ A from h))
  refine ⟨sInf A,csInf_le B (show T ∈ A from hT),le_antisymm ?_
    (hA.csInf_mem ⟨T,hT⟩ B), H⟩
  exact le_of_tendsto (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ x in 𝓝[<] (sInf A), g x ≤ R from
      eventually_mem_nhdsWithin.mono fun x hx => (H x hx).le)


private theorem axisNorm (u : ℝ) : ‖axis (k:=k) (l:=l) u‖ = |u| := by
  simp [axis,Prod.norm_def]

private theorem uBound (z : Space k l) : |z.2.2| ≤ ‖z‖ := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact le_max_of_le_right (le_max_right _ _)

private theorem sqBound (x : Euclidean k) : ‖x‖^2 ≤ squareSum x := by
  have hp : 0 ≤ squareSum x := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← le_sqrt (norm_nonneg _) hp, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, le_sqrt (abs_nonneg _) hp, sq_abs]
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem face (hb : 0 < b) (hr : b < R) (hs : R ≤ 1)
    (hsmall : b^2 < R^2/12) {z : Space k l} (hz : ‖z‖ = R)
    (hy : z.2.1 = 0) (hu : z.2.2 ≠ R) : normal (b^2) z ≤ -(R^3)/6 := by
  have hR := hb.trans hr
  have h := abs_le.mp ((uBound z).trans_eq hz)
  have hmul := mul_le_mul_of_nonneg_left h.1 (sq_nonneg b)
  have h3 := mul_lt_mul_of_pos_right hsmall hR
  have hx := sqBound z.1
  have hy0 : squareSum z.2.1 = 0 := by simp [hy,squareSum]
  rw [normal, base, quadraticModel,hy0]
  by_cases hl : z.2.2 = -R
  · rw [hl]
    nlinarith [sq_nonneg ‖z.1‖,pow_pos hR 3]
  have lt : |z.2.2| < R := abs_lt.mpr ⟨lt_of_le_of_ne h.1 (Ne.symm hl),lt_of_le_of_ne h.2 hu⟩
  have he : ‖z.1‖ = R := by
    rw [Prod.norm_def,Prod.norm_def,hy,norm_zero,Real.norm_eq_abs,
      max_eq_right (abs_nonneg z.2.2)] at hz
    exact (max_eq_left (le_of_not_gt fun h' =>
      lt.ne (by rwa [max_eq_right h'.le] at hz))).symm.trans hz
  rw [he] at hx
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg R),
    show z.2.2 ^ 3 ≤ R^3 from (Odd.strictMono_pow (⟨1, rfl⟩ : Odd 3)).monotone h.2]

private theorem exitBound (hb : 0 < b) (hr : b < R) (hs : R ≤ 1)
    (hsmall : b^2 < R^2/12) {F : Space k l → ℝ}
    (he : ∀ z, ‖z‖ ≤ R → F z = normal (b^2) z)
    (γ : ℝ → Space k l) (law : LocalLaw R b γ) (ha : Tendsto γ atBot (𝓝 (axis (-b))))
    (T : ℝ) (hT : R ≤ ‖γ T‖) : ∃ t ≤ T, ‖γ t‖ = R ∧ F (γ t) ≤ -(R^3)/6 := by
  have h0 : ‖axis (k:=k) (l:=l) (-b)‖ < R := by simpa [axisNorm,abs_of_pos hb]
  obtain ⟨t,ht,eq,lt⟩ := firstExit law.1.norm (ha.norm.eventually (gt_mem_nhds h0)) hT
  have d (x) (hx : x ≤ t) : Solves b γ x :=
    law.2 x (hx.eq_or_lt.elim (fun e => e ▸ eq.le) (fun h => (lt x h).le))
  refine ⟨t,ht,eq,?_⟩
  rw [he _ eq.le]
  apply face hb hr hs hsmall eq (vanishY ha d)
  intro hu
  have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp (d t le_rfl).2.2).1
  have hn : 0 ≤ b^2-(γ t).2.2^2 := by
    apply ge_of_tendsto hh
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, hu]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr
      ((le_abs_self _).trans ((uBound _).trans (lt x hx).le))) (sub_nonpos.mpr (le_of_lt hx))
  rw [hu] at hn
  nlinarith

private theorem connectWave {F : Space k l → ℝ} (hb : 0 < b) (hr : b < R)
    (he : ∀ z, ‖z‖ ≤ R → F z = normal (b^2) z) (c : ℝ) :
    Connects F R b (fun t => axis (wave b c t)) := by
  have h (t) : F (axis (wave b c t)) = wave b c t ^ 3 / 3 - b^2 * wave b c t := by
    rw [he _ (by rw [axisNorm]; exact ((waveAbs hb c t).trans hr).le)]
    simp [normal,base,quadraticModel,axis,squareSum]
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · exact continuous_const.prodMk (continuous_const.prodMk
      (continuous_iff_continuousAt.mpr fun t => (waveD b c t).continuousAt))
  · intro t _
    refine ⟨?_,?_,waveD b c t⟩
    · simpa [axis] using hasDerivAt_const t (0 : Euclidean k)
    · simpa [axis] using hasDerivAt_const t (0 : Euclidean l)
  · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (waveBot hb c))
  · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (waveTop hb c))
  · simp only [Function.comp_def,h]
    apply antitone_of_hasDerivAt_nonpos (fun t => (((waveD b c t).pow 3).div_const 3).sub
      ((waveD b c t).const_mul (b^2)))
    intro t
    dsimp
    nlinarith [sq_nonneg (b^2-wave b c t^2)]

private theorem classify {F : Space k l → ℝ} (hb : 0 < b) (hr : b < R)
    (hf : Continuous F) (hd : -(R^3)/6 < F (axis b))
    (exit : ∀ γ : ℝ → Space k l, LocalLaw R b γ → Tendsto γ atBot (𝓝 (axis (-b))) →
      ∀ T, R ≤ ‖γ T‖ → ∃ t ≤ T, ‖γ t‖ = R ∧ F (γ t) ≤ -(R^3)/6)
    {γ : ℝ → Space k l} (h : Connects F R b γ) :
    ∃ c, γ = fun t => axis (wave b c t) := by
  obtain ⟨law,ha,hb',hm⟩ := h
  have bound (T) : ‖γ T‖ < R := by
    by_contra! ne
    obtain ⟨t,_,_,ht⟩ := exit γ law ha T ne
    have le : F (axis b) ≤ F (γ t) :=
      le_of_tendsto (hf.continuousAt.tendsto.comp hb')
        ((eventually_ge_atTop t).mono fun x hx => hm hx)
    exact hd.not_ge (le.trans ht)
  have d (t) := law.2 t (bound t).le
  obtain ⟨c,hc⟩ := scalarUnique hb hr (u:=fun t => (γ t).2.2)
    (fun t => (d t).2.2) (fun t => (uBound _).trans_lt (bound t))
    ha.snd_nhds.snd_nhds hb'.snd_nhds.snd_nhds
  refine ⟨c,funext fun t => Prod.ext (vanishX hb' (t:=t) fun x _ => d x)
    (Prod.ext (vanishY ha (t:=t) fun x _ => d x) (congrFun hc t))⟩

theorem orbit : orbitType := by
  intro k l χ r δ C model
  obtain ⟨_,_,_,hr,hδ,_,hχ,_,hfamily⟩ := model
  let R := min (r/2) 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : R < r := (min_le_left _ _).trans_lt (by linarith)
  have hR1 : R ≤ 1 := min_le_right _ _
  refine ⟨R, min δ (R^2/12), -(R^3)/6, hR,hRr,by positivity,min_le_left _ _,
    by exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num),?_⟩
  intro ε hε s hs
  let b := Real.sqrt (ε*s)
  have he := hε.1
  have hs0 := hs.1
  have hb : 0 < b := by dsimp [b]; positivity
  have eb : b^2 = ε*s := Real.sq_sqrt (by positivity)
  have hsmall : b^2 < R^2/12 := by
    rw [eb]
    exact (mul_le_of_le_one_right he.le hs.2).trans_lt (lt_min_iff.mp hε.2).2
  have hbr : b < R := by nlinarith
  have hf := (hfamily ε ⟨he,(lt_min_iff.mp hε.2).1⟩ s ⟨by linarith,hs.2⟩).1.continuous
  have hloc (z : Space k l) (hz : ‖z‖ ≤ R) :
      family χ ε s =ᶠ[𝓝 z] normal (b^2) := by
    rw [eb]
    exact inside hχ (hz.trans_lt hRr)
  have hval (z) (hz : ‖z‖ ≤ R) := (hloc z hz).eq_of_nhds
  have hd : -(R^3)/6 < family χ ε s (axis b) := by
    rw [hval _ (by rw [axisNorm, abs_of_pos hb]; exact hbr.le)]
    simp [normal, base, quadraticModel, axis, squareSum]
    nlinarith [mul_lt_mul_of_pos_right hsmall hR, mul_lt_mul_of_pos_left hbr (sq_pos_of_pos hb),
      pow_pos hR 3]
  have ex := exitBound hb hbr hR1 hsmall hval
  refine ⟨hb,hbr,hd,?_,patches hb hbr,ex,?_⟩
  · intro z hz v
    rw [(hloc z hz).fderiv_eq,first]
    change pairing (velocity b z) v = _
    simp only [pairing,velocity,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,dot]
    ring
  · intro γ
    refine ⟨classify hb hbr hf hd ex,?_⟩
    rintro ⟨c,rfl⟩
    exact connectWave hb hbr hval c

end JointTopology.Birth
