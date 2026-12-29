import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiLocality
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiInverse
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Metric
open scoped ContDiff
namespace JointExpansions.AN19.SemiInverse
open WeylOscillation SemiLocality
open private bump polynomialZero from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiLocality
open private chosen from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_02
open private product_quant quantize Quant.sub Quant.scale from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_03
set_option maxHeartbeats 800000
variable {d : ℕ} {a b f : Family d} {c : CompactPhase d → ℂ}

lemma smoothComposition (ha : IsSemiSymbol a) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    IsSemiSymbol (fun h => g ∘ a h) := by
  refine ⟨fun h => hg.comp (ha.1 h),fun k => ?_⟩
  obtain ⟨A,hA⟩ := symbol_bound ha k
  have bounds (i : ℕ) := (isCompact_closedBall (0 : ℂ) A).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (show (i : ℕ∞ω) ≤ ∞ by simp)).continuousOn
  choose B hB using bounds
  obtain ⟨C,hC⟩ := ((Set.finite_Iic k).image B).bddAbove
  refine ⟨k.factorial * C * (max 1 A)^k,fun h z => ?_⟩
  apply norm_iteratedFDeriv_comp_le hg (ha.1 h) (by simp)
  · intro i hi
    apply le_trans (hB i _ ?_) (hC (Set.mem_image_of_mem B (show i ∈ Set.Iic k from hi)))
    simpa using hA 0 (Nat.zero_le _) h z
  · intro i hi hik
    exact (hA i hik h z).trans ((le_max_right 1 A).trans
      (le_self_pow₀ (le_max_left 1 A) (by omega)))

lemma reciprocal (ha : IsSemiSymbol a) {δ : ℝ} (hd : 0 < δ) :
    ∃ g : Family d, IsSemiSymbol g ∧ ∀ h z, δ ≤ ‖a h z‖ → g h z * a h z = 1 := by
  obtain ⟨u,hu,_,hs,he⟩ := bump (ball_mem_nhds (0 : ℂ) hd)
  let G := fun w : ℂ => (1 - u w) / w
  have hg : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases hw : w = 0
    · subst w
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      simp [G,show u y = 1 from hy]
    simp only [G,div_eq_mul_inv]
    exact (contDiffAt_const.sub hu.contDiffAt).mul (contDiffAt_id.inv hw)
  refine ⟨_,smoothComposition ha hg,fun h z hz => ?_⟩
  have hn : a h z ∉ tsupport u := fun e => (not_lt.mpr hz) (by simpa using hs e)
  change (1 - u (a h z)) / a h z * a h z = 1
  rw [div_mul_cancel₀ _ (norm_pos_iff.mp (hd.trans_le hz)), image_eq_zero_of_notMem_tsupport hn,
    sub_zero]

private def scale (j : ℕ) (b : Family d) : Family d := fun h => (h.val : ℂ)^j • b h

private lemma diff (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (j : ℕ) :
    IsSemiSymbol (a - scale j b) := by
  refine ⟨fun h => (ha.1 h).sub (contDiff_const.smul (hb.1 h)),fun k => ?_⟩
  obtain ⟨A,hA⟩ := ha.2 k
  obtain ⟨B,hB⟩ := hb.2 k
  refine ⟨A+B,fun h z => ?_⟩
  have h1 := (ha.1 h).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  have h2 := (hb.1 h).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  change ‖iteratedFDeriv ℝ k (a h - (h.val : ℂ)^j • b h) z‖ ≤ _
  rw [iteratedFDeriv_sub h1 (show ContDiff ℝ k ((h.val : ℂ)^j • b h) from
    contDiff_const.smul h2), Pi.sub_apply, iteratedFDeriv_const_smul_apply h2.contDiffAt]
  refine (norm_sub_le _ _).trans (add_le_add (hA h z) (le_trans ?_ (hB h z)))
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h.property.1.le h.property.2)

private lemma productDiff (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (hf : IsSemiSymbol f)
    (h : SemiParam) (z : Phase d) :
    product (b - scale 1 f) a h z =
      product b a h z - (h.val : ℂ) * product f a h z := by
  obtain ⟨N,C,H⟩ := action_functional d
  have t := H _ (semi_small h)
  have e : tr z (tensor (b - scale 1 f) a h) =
      tr z (tensor b a h) - h.val • tr z (tensor f a h) := by
    funext p
    simp [tr,tensor,scale,Complex.real_smul,sub_mul,mul_assoc]
  have reg : Regular (h.val • tr z (tensor f a h)) := by
    rw [← sub_sub_cancel (tr z (tensor b a h)) (h.val • tr z (tensor f a h)), ← e]
    exact ((tensor_regular hb ha h).translate z).sub
      ((tensor_regular (diff hb hf 1) ha h).translate z)
  rw [product_orbit (diff hb hf 1) ha,product_orbit hb ha,product_orbit hf ha]
  simp only [orbit,e,t.sub ((tensor_regular hb ha h).translate z) reg,
    t.smul ((tensor_regular hf ha h).translate z), Complex.real_smul]

private lemma leading (b a : Family d) (h : SemiParam) (z : Phase d) :
    polynomial 1 b a h z = b h z * a h z := by
  simp [polynomial,weylLambdaPower]

private lemma divide (ha : IsSemiSymbol a) {U : Set (CompactPhase d)} (he : EllipticOn a U)
    (hs : tsupport c ⊆ U) (hf : IsSemiSymbol f) (sf : Supported c f) :
    ∃ b : Family d, IsSemiSymbol b ∧ Supported c b ∧
      ∀ᶠ h in semiZero, ∀ z, b h z * a h z = f h z := by
  obtain ⟨δ,hd,he⟩ := he
  obtain ⟨g,hg,eg⟩ := reciprocal ha hd
  refine ⟨polynomial 1 f g, polynomialSemi hf hg le_rfl, ?_, ?_⟩
  · intro h z hz
    rw [leading,sf h z hz,zero_mul]
  filter_upwards [he] with h hh
  intro z
  rw [leading,mul_assoc]
  by_cases hz : (z.1,finiteFiber z.2) ∈ tsupport c
  · rw [eg h z (hh z (hs hz)),mul_one]
  rw [sf h z hz,zero_mul]

/-- The normalized polynomial correction is local although the two
oscillatory remainders used to bound it individually are not. -/
private lemma correction (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (sb : Supported c b)
    (J : ℕ) :
    ∃ f : Family d, IsSemiSymbol f ∧ Supported c f ∧ ∀ h z,
      product b a h z = b h z * a h z + (h.val : ℂ) * f h z +
        (h.val : ℂ)^(J+1) * remainder (J+1) b a h z := by
  obtain ⟨hr,e⟩ := expansion b a hb ha 1 le_rfl
  obtain ⟨hr',e'⟩ := expansion b a hb ha (J+1) (by omega)
  let F := remainder 1 b a - scale J (remainder (J+1) b a)
  have eq (h : SemiParam) (z : Phase d) :
      product b a h z = b h z * a h z + (h.val : ℂ) * F h z +
        (h.val : ℂ)^(J+1) * remainder (J+1) b a h z := by
    rw [e,leading]
    simp only [F,Pi.sub_apply,scale,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨F,diff hr hr' J,?_,eq⟩
  intro h z hz
  have hi : Continuous (fun w : Phase d => (w.1,finiteFiber w.2)) :=
    continuous_fst.prodMk (finiteContinuous.comp continuous_snd)
  have ev : ∀ᶠ w in 𝓝 z, b h w = 0 := by
    filter_upwards [hi.continuousAt.eventually
      ((isClosed_tsupport c).isOpen_compl.eventually_mem hz)] with w hw using sb h w hw
  have ep := (polynomialZero (a := b) (b := a) (J := J+1) (by omega) h ev).self_of_nhds
  have E := (eq h z).symm.trans (e' h z)
  rw [ep,sb h z hz,zero_mul,zero_add,zero_add] at E
  exact (mul_eq_zero.mp (add_right_cancel (E.trans (zero_add _).symm))).resolve_left
    (Complex.ofReal_ne_zero.mpr h.property.1.ne')

private lemma prepend (b : Family d) (u : ℕ → Family d) (J : ℕ) :
    series (J+1) (Nat.casesOn (motive := fun _ => Family d) · b u) = b - scale 1 (series J u) := by
  funext h z
  unfold series
  rw [Finset.sum_range_succ']
  simp only [pow_zero,one_mul,Pi.sub_apply,scale,Pi.smul_apply,smul_eq_mul,
    pow_succ, mul_right_comm _ (-(h.val : ℂ)), ← Finset.sum_mul]
  ring_nf
  rfl

private lemma construct (ha : IsSemiSymbol a) {U : Set (CompactPhase d)} (he : EllipticOn a U)
    (hs : tsupport c ⊆ U) (J : ℕ) (hj : 1 ≤ J) (hf : IsSemiSymbol f) (sf : Supported c f) :
    ∃ (u : ℕ → Family d) (r : Family d),
      (∀ j < J, IsSemiSymbol (u j) ∧ Supported c (u j)) ∧
      IsSemiSymbol (series J u) ∧ Supported c (series J u) ∧
      IsSemiSymbol r ∧ ∀ᶠ h in semiZero,
        ∀ z, product (series J u) a h z = f h z + (h.val : ℂ)^J * r h z := by
  induction J, hj using Nat.le_induction generalizing f with
  | base =>
    obtain ⟨b,hb,sb,eb⟩ := divide ha he hs hf sf
    have eq : series 1 (fun _ => b) = b := by funext h z; simp [series]
    obtain ⟨hr,e⟩ := expansion b a hb ha 1 le_rfl
    refine ⟨fun _ => b,remainder 1 b a,fun _ _ => ⟨hb,sb⟩,?_⟩
    rw [eq]
    refine ⟨hb,sb,hr,?_⟩
    filter_upwards [eb] with h eh
    intro z
    rw [e,leading,eh]
  | succ J hj ih =>
    obtain ⟨b,hb,sb,eb⟩ := divide ha he hs hf sf
    obtain ⟨g,hg,sg,eg⟩ := correction ha hb sb J
    obtain ⟨u,r,hu,hsu,ssu,hr,er⟩ := ih hg sg
    have hr' := (expansion b a hb ha (J+1) (by omega)).1
    refine ⟨(Nat.casesOn (motive := fun _ => Family d) · b u),remainder (J+1) b a - scale 0 r,?_,?_⟩
    · rintro (_|j) hj'
      · exact ⟨hb,sb⟩
      exact hu j (by omega)
    rw [prepend]
    refine ⟨diff hb hsu 1,?_,diff hr' hr 0,?_⟩
    · intro h z hz
      simp [scale,sb h z hz,ssu h z hz]
    filter_upwards [eb,er] with h eh eh'
    intro z
    rw [productDiff ha hb hsu,eg,eh,eh']
    simp only [Pi.sub_apply,scale,Pi.smul_apply,smul_eq_mul,pow_zero]
    ring

theorem inverse : Expected.inverse := by
  intro d a U c ha he hc hs J hj
  have hf := tests c hc
  have sf : Supported c (fun _ => finiteSymbol c) := by
    intro h z hz
    change c (z.1,finiteFiber z.2) = 0
    exact image_eq_zero_of_notMem_tsupport hz
  obtain ⟨u,r,hu,hq,sq,hr,er⟩ := construct ha he hs J hj hf sf
  obtain ⟨C,hC,hB⟩ := D02_03.uniform_operator_bound hr
  refine ⟨u,r,C,hu,hq,sq,hr,hC,?_⟩
  filter_upwards [er] with h eh
  refine ⟨eh,?_⟩
  have eq : finiteSymbol c = product (series J u) a h - (h.val : ℂ)^J • r h := by
    funext z
    simp [eh]
  unfold testOp
  rw [eq, chosen h (Quant.sub (product_quant hq ha h)
    (Quant.scale (quantize hr h) ((h.val : ℂ)^J))).1,sub_sub_cancel,
    norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.property.1,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hB h) (pow_nonneg h.property.1.le _)

end JointExpansions.AN19.SemiInverse
