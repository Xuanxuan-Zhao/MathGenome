import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiInverse

noncomputable section
open Filter Topology Asymptotics
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_05
open SemiLocality SemiInverse WeylOscillation
variable {d : ℕ} {u : SemiParam → L2 d} {a : Family d}

private lemma act (ha : IsSemiSymbol a) (v : SemiParam → L2 d) :
    IsBigO semiZero (fun h => boundedWeyl h (a h) (v h)) v := by
  obtain ⟨C,_,hc⟩ := D02_03.uniform_operator_bound ha
  apply IsBigO.of_bound C
  exact Eventually.of_forall fun h => ((boundedWeyl h (a h)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hc h) (norm_nonneg _))

private lemma small (ha : IsSemiSymbol a) (hu : IsSemiNegligible u) :
    IsSemiNegligible (fun h => boundedWeyl h (a h) (u h)) :=
  fun K hk => (act ha u).trans (hu K hk)

private lemma recover {v w : SemiParam → L2 d}
    (hv : IsSemiNegligible v) (he : IsSemiNegligible (fun h => v h - w h)) :
    IsSemiNegligible w := by
  intro K hk
  simpa only [sub_sub_cancel] using (hv K hk).sub (he K hk)

private lemma cutoff {z : CompactPhase d} {b : CompactPhase d → ℂ}
    (he : ∀ᶠ w in 𝓝 z, b w = 1) :
    ∃ χ ψ, IsProductCutoff χ ψ ∧ (∀ᶠ w in 𝓝 z, separated χ ψ w = 1) ∧
      OneNear b (separated χ ψ) := by
  obtain ⟨χ,ψ,hp,eq,hs⟩ := cutoffs z {y | ∀ᶠ w in 𝓝 y, b w = 1}
    (eventually_eventually_nhds.mpr he)
  exact ⟨χ,ψ,hp,eq,fun _ h => hs h⟩

theorem productTest : Expected.productTest := by
  intro d u hu z
  constructor
  · intro hz
    obtain ⟨b,hb,he,hn⟩ := not_not.mp hz
    obtain ⟨χ,ψ,hp,eq,hs⟩ := cutoff he
    obtain ⟨_,hx,hy⟩ := factors χ ψ hp
    exact ⟨χ,ψ,hp,eq,recover (small hy (small hx hn))
      (D02_04.negligible_apply (productAbsorb χ ψ b hp hb hs) hu)⟩
  · rintro ⟨χ,ψ,hp,eq,hn⟩
    obtain ⟨f,g,hfg,he,hs⟩ := cutoff eq
    have hc := (factors f g hfg).1
    exact not_not.mpr ⟨_,hc,he,recover (small (tests _ hc) hn)
      (D02_04.negligible_apply (absorbProduct _ χ ψ hc hp hs) hu)⟩

private lemma localized (hu : HasPolynomialL2Growth u) (ha : IsSemiSymbol a)
    {c b : CompactPhase d → ℂ} (hc : IsSemiTest c) (hb : IsSemiTest b)
    (hs : OneNear b c) (hn : IsSemiNegligible (fun h => testOp b h (u h))) :
    IsSemiNegligible (fun h => testOp c h (boundedWeyl h (a h) (u h))) := by
  have err := D02_04.negligible_apply (SemiLocality.insert c b a hc hb ha hs) hu
  have main := small (tests _ hc) (small ha hn)
  intro K hk
  simpa only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.one_apply,
    map_sub, sub_add_cancel, testOp] using (err K hk).add (main K hk)

theorem pseudolocal : Expected.pseudolocal := by
  intro d u hu a ha
  refine ⟨?_,?_⟩
  · obtain ⟨M,hM⟩ := hu
    exact ⟨M,(act ha u).trans hM⟩
  intro z
  contrapose
  intro hz
  obtain ⟨b,hb,he,hn⟩ := not_not.mp hz
  obtain ⟨χ,ψ,hp,eq,hs⟩ := cutoff he
  have hc := (factors χ ψ hp).1
  exact not_not.mpr ⟨_,hc,eq,localized hu ha hc hb hs hn⟩

private lemma remainder_bound {M K : ℝ} {J : ℕ} (hj : K + M < J)
    (hu : IsBigO semiZero u (fun h => h.val ^ (-M)))
    {T : SemiParam → L2 d →L[ℂ] L2 d} {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ᶠ h in semiZero, ‖T h‖ ≤ C * h.val ^ J) :
    IsBigO semiZero (fun h => T h (u h)) (fun h => h.val ^ K) := by
  obtain ⟨D,hd,hd'⟩ := hu.exists_nonneg
  apply IsBigO.of_bound (C * D)
  filter_upwards [ht,hd'.bound] with h ht' hu'
  have hp := h.property.1
  refine ((T h).le_opNorm _).trans ((mul_le_mul ht' hu' (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _),
    ← Real.rpow_natCast, ← Real.rpow_add hp, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp h.property.2 (by linarith)) (mul_nonneg hc hd)

private lemma reverseLocal (hu : HasPolynomialL2Growth u) (ha : IsSemiSymbol a)
    {z : CompactPhase d} {U : Set (CompactPhase d)} (hU : U ∈ 𝓝 z)
    (hell : EllipticOn a U)
    (hz : z ∉ semiWavefront (fun h => boundedWeyl h (a h) (u h))) :
    z ∉ semiWavefront u := by
  obtain ⟨b,hb,eb,nb⟩ := not_not.mp hz
  obtain ⟨χ,ψ,hp,ec,sc⟩ := cutoffs z U hU
  let c := separated χ ψ
  have hc : IsSemiTest c := (factors χ ψ hp).1
  -- Both the test e and the inverse target c are independent of the order.
  obtain ⟨f,g,hfg,ee,se⟩ := cutoffs z
    ({y | ∀ᶠ w in 𝓝 y, b w = 1} ∩ {y | ∀ᶠ w in 𝓝 y, c w = 1})
    (inter_mem (eventually_eventually_nhds.mpr eb) (eventually_eventually_nhds.mpr ec))
  let e := separated f g
  have he : IsSemiTest e := (factors f g hfg).1
  have sb : OneNear b e := fun _ h => (se h).1
  have ce : OneNear c e := fun _ h => (se h).2
  have hv := (pseudolocal u hu a ha).1
  refine not_not.mpr ⟨e,he,ee,recover (v := fun h => testOp e h (testOp c h (u h))) ?_
    (D02_04.negligible_apply (absorb e c he hc ce) hu)⟩
  obtain ⟨M,hM⟩ := hu
  intro K hk
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (K + M) 0)
  have hj := lt_of_le_of_lt (le_max_left _ _) hJ
  have pos : 0 < (J : ℝ) := lt_of_le_of_lt (le_max_right _ _) hJ
  have jp : 0 < J := by exact_mod_cast pos
  obtain ⟨q,r,C,_,hq,_,_,hc',hr⟩ := SemiInverse.inverse a U c ha hell hc sc J jp
  have main := localized hv hq he hb sb nb
  let T := fun h : SemiParam =>
    (boundedWeyl h (series J q h)).comp (boundedWeyl h (a h)) - testOp c h
  have err := remainder_bound (T := T) hj hM hc' (hr.mono fun _ h => h.2)
  have err' := (act (tests e he) (fun h => T h (u h))).trans err
  simpa only [T, sub_apply, ContinuousLinearMap.comp_apply, testOp, map_sub,
    sub_sub_cancel] using (main K hk).sub err'

theorem elliptic : Expected.elliptic := by
  intro d u hu a ha z U hU hell
  filter_upwards [eventually_eventually_nhds.mpr hU] with w hw
  exact ⟨fun h => (pseudolocal u hu a ha).2 h,
    fun h => by_contra fun hn => reverseLocal hu ha hw hell hn h⟩

end JointExpansions.AN19.D02_05
