import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_ATTAINMENT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_ACTIVE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.NonHaarWitness

namespace JointExpansions.AN13

private theorem sign_ne_zero {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {e : C(K, ℝ)} (he : 0 < ‖e‖) {x : K} (hx : x ∈ activeSet e) :
    activeSign e x ≠ 0 := by
  exact abs_ne_zero.mp ((Extrema.abs_activeSign he hx).trans_ne one_ne_zero)

theorem haar_certificate_size : Expected.haar_certificate_size := by
  intro K _ _ _ V _ d _hd hK _hdim h e he s x w hs hi hx hw hw1 ha
  by_contra hne
  have li := linearIndependent_pointEval V hK h (show s ≤ d by omega) x hi
  have hz : ∑ i, (w i * activeSign e (x i)) • pointEval V (x i) = 0 := by
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, pointEval, LinearMap.coe_mk, AddHom.coe_mk] using ha v.val v.property
  have hall := Fintype.linearIndependent_iff.mp li _ hz
  apply (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [← hw1]
  exact Finset.sum_eq_zero fun i _ =>
    (mul_eq_zero.mp (hall i)).resolve_right (sign_ne_zero he (hx i))

private theorem signed_difference_nonneg {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f v u : C(K, ℝ)} (he : 0 < ‖f - v‖) (hu : ‖f - u‖ = ‖f - v‖)
    {x : K} (hx : x ∈ activeSet (f - v)) :
    0 ≤ activeSign (f - v) x * (u - v) x := by
  have hb := ((f - u).norm_coe_le_norm x).trans hu.le
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_le] at hb
  change |(f - v) x| = ‖f - v‖ at hx
  rw [activeSign, ContinuousMap.sub_apply u v]
  rcases (abs_eq he.le).mp hx with hp | hn
  · rw [hp, div_self he.ne', one_mul]
    rw [ContinuousMap.sub_apply] at hp
    linarith
  · rw [hn, neg_div, div_self he.ne', neg_one_mul]
    rw [ContinuousMap.sub_apply] at hn
    linarith

theorem haar_uniqueness : Expected.haar_uniqueness := by
  intro K _ _ _ V _ d hd hK hdim
  constructor
  · intro h
    by_contra hn
    obtain ⟨f, g, _, hg, hb, hc, _⟩ := nonHaarWitness V hd hK hdim hn
    exact hg ((h f).unique hc hb)
  intro h f
  obtain ⟨v, hv⟩ := exists_isBest_of_finiteDimensional V f
  refine ⟨v, hv, ?_⟩
  intro u hu
  have heq : ‖f - u‖ = ‖f - v‖ := hu.2.trans hv.2.symm
  rcases (norm_nonneg (f - v)).eq_or_lt with hz | he
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (heq.trans hz.symm))).symm.trans
      (sub_eq_zero.mp (norm_eq_zero.mp hz.symm))
  obtain ⟨y, _, _⟩ := (Set.le_encard_iff_exists_fin_injective _ d).mp hK
  letI : Nonempty K := ⟨y ⟨0, hd⟩⟩
  let b := Module.finBasisOfFinrankEq ℝ V hdim
  obtain ⟨_, s, x, w, hs, hi, hx, hw, hw1, ha⟩ :=
    (active b f v hd hv.1 he).2.mp hv
  rw [hdim] at hs
  have size := haar_certificate_size V hd hK hdim h _ he x w hs hi hx hw hw1 ha
  subst s
  have hn (i) : 0 ≤ w i * activeSign (f - v) (x i) * (u - v) (x i) := by
    rw [mul_assoc]
    exact mul_nonneg (hw i).le (signed_difference_nonneg he heq (hx i))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
    (ha (u - v) (V.sub_mem hu.1 hv.1))
  have agree (i) : u (x i) = v (x i) := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left
      (mul_ne_zero (hw i).ne' (sign_ne_zero he (hx i))))
  have inj : Function.Injective (fun i : Fin d => x i.castSucc) :=
    hi.comp (fun _ _ hij => Fin.ext (congrArg (@Fin.val (d + 1)) hij))
  have eq : (⟨u, hu.1⟩ : V) = ⟨v, hv.1⟩ :=
    (h _ inj).1 (funext fun i => agree i.castSucc)
  exact congrArg Subtype.val eq

end JointExpansions.AN13
