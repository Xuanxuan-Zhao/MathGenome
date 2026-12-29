import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_ACTIVE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_HAAR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.AlternatingCofactors
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TrigDegree
import Mathlib.Data.Fin.Tuple.Sort

namespace JointExpansions.AN13.Periodic
open Real

private lemma sign_of_relation {w s r m p : ℝ} (hw : 0 < w) (hs : |s| = 1)
    (hp : |p| = 1) (hm : 0 < p * m) (h : w * s = r * m) :
    s = r / |r| * p := by
  have ha := congrArg abs h
  simp only [abs_mul, abs_of_pos hw, hs, mul_one] at ha
  have hb := abs_of_pos hm
  rw [abs_mul, hp, one_mul] at hb
  rw [hb] at ha
  have hr : |r| ≠ 0 := left_ne_zero_of_mul (ha ▸ hw : 0 < |r| * (p * m)).ne'
  apply mul_left_cancel₀ hw.ne'
  rw [h, ha, mul_assoc |r|, ← mul_assoc (p * m), mul_comm (p * m) (r / |r|),
    mul_assoc (r / |r|), mul_comm p m, mul_assoc m, ← sq, ← sq_abs p, hp, one_pow,
    mul_one, ← mul_assoc, mul_div_cancel₀ _ hr]

variable {V : Submodule ℝ C(Circle, ℝ)} [FiniteDimensional ℝ V] {d : ℕ}
  (B : Module.Basis (Fin d) ℝ V) (hh : IsHaar V d)

include B hh in
private lemma forward (hd : 1 ≤ d) (hf : Module.finrank ℝ V = d)
    (hk : ↑d ≤ (Set.univ : Set Circle).encard) (hev : Even (d+1))
    {e : C(Circle, ℝ)} (hc : HasCertificate V e) : HasCircleAlternant e (d+1) := by
  obtain ⟨he, s, x, w, hs, hx, ha, hw, hsum, hz⟩ := hc
  rw [hf] at hs
  have size := haar_certificate_size V hd hk hf hh e he x w hs hx ha hw hsum hz
  subst s
  let u := AddCircle.equivIco (2 * π) 0
  let σ := Tuple.sort (u ∘ x)
  let t := (u ∘ x) ∘ σ
  have ht : StrictMono t := (Tuple.monotone_sort _).strictMono_of_injective
    ((u.injective.comp hx).comp σ.injective)
  obtain ⟨δ, hδ, _, hco⟩ := orderedCofactors_of_convex B (convex_Ico _ _) u.symm
    (AddCircle.continuous_equivIco_symm _ _) u.symm.injective hh
  obtain ⟨hp, hrel⟩ := hco t ht
  have htx (i) : u.symm (t i) = x (σ i) := u.symm_apply_apply _
  obtain ⟨r, hr⟩ := (hrel (fun i => w (σ i) * activeSign e (x (σ i)))).mp (by
    intro v
    simp only [htx]
    exact (Equiv.sum_comp σ (fun j => w j * activeSign e (x j) * v.val (x j))).trans
      (hz v.val v.property))
  have hδ' := (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mpr hδ
  have hsign (i) : activeSign e (x (σ i)) = r / |r| * (δ * (-1)^i.val) :=
    sign_of_relation (hw _) (Extrema.abs_activeSign he (ha _))
      (by simp [abs_mul, abs_pow, hδ']) (hp i) (hr i)
  have hr0 : r ≠ 0 := by
    intro h
    have h0 := Extrema.abs_activeSign he (ha (σ 0))
    change |activeSign e (x (σ 0))| = 1 at h0
    simp [hsign, h] at h0
  refine ⟨he, Nat.succ_pos _, hev, 0, fun i => (t i).val, r / |r| * δ,
    fun _ _ h => ht h, fun i => (t i).property, ?_, ?_⟩
  · apply (abs_eq zero_le_one).mp
    rw [abs_mul, hδ', mul_one, abs_div, abs_abs, div_self (abs_ne_zero.mpr hr0)]
  intro i
  change e (u.symm (t i)) = _
  rw [htx, mul_assoc (r / |r|), ← hsign]
  exact (div_mul_cancel₀ _ he.ne').symm

include B hh in
private lemma backward (hf : Module.finrank ℝ V = d)
    {e : C(Circle, ℝ)} (hc : HasCircleAlternant e (d+1)) : HasCertificate V e := by
  obtain ⟨he, _, _, a, t, ε, ht, ha, hε, heq⟩ := hc
  let u := AddCircle.equivIco (2 * π) a
  let y : Fin (d+1) → Set.Ico a (a + 2 * π) := fun i => ⟨t i, ha i⟩
  have hy : StrictMono y := fun _ _ h => ht h
  let x := u.symm ∘ y
  obtain ⟨δ, _, _, hco⟩ := orderedCofactors_of_convex B (convex_Ico _ _) u.symm
    (AddCircle.continuous_equivIco_symm _ _) u.symm.injective hh
  obtain ⟨hp, hrel⟩ := hco y hy
  let w := fun i : Fin (d+1) => δ * (-1)^i.val * signedMinor B x i
  let W := ∑ i, w i
  have hw (i) : 0 < w i := hp i
  have hW : 0 < W := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have he' (i) : e (x i) = ε * (-1)^i.val * ‖e‖ := heq i
  refine ⟨he, d+1, x, fun i => w i / W, by rw [hf], u.symm.injective.comp hy.injective,
    ?_, fun i => div_pos (hw i) hW, ?_, ?_⟩
  · intro i
    change |e (x i)| = ‖e‖
    rw [he']
    rcases hε with rfl | rfl <;> simp [abs_mul, abs_pow, abs_of_pos he]
  · rw [← Finset.sum_div]
    exact div_self hW.ne'
  intro g hg
  apply (hrel (fun i => w i / W * activeSign e (x i))).mpr _ (⟨g,hg⟩ : V)
  refine ⟨δ * ε / W, fun i => ?_⟩
  change w i / W * (e (x i) / ‖e‖) = _ * signedMinor B x i
  rw [he', mul_div_cancel_right₀ _ he.ne']
  dsimp only [w]
  rcases neg_one_pow_eq_or ℝ i.val with h | h <;> rw [h] <;> ring

theorem periodicAlternation (n : ℕ) (f : C(Circle, ℝ)) :
    (∃! v, IsBest f (realTrigDegree n) v) ∧
    ∀ v ∈ realTrigDegree n, 0 < ‖f - v‖ →
      (IsBest f (realTrigDegree n) v ↔ HasCircleAlternant (f - v) (2 * n + 2)) := by
  have hf := realTrig_finrank n
  have hh := realTrig_haar n
  have hd : 1 ≤ 2 * n + 1 := Nat.succ_pos _
  have : Infinite Circle := circle_infinite
  have hk : ↑(2 * n + 1) ≤ (Set.univ : Set Circle).encard := by
    rw [Set.infinite_univ.encard_eq]
    exact le_top
  have : Module.Finite ℝ (realTrigDegree n) := Module.finite_of_finrank_pos (hf.symm ▸ hd)
  let B := Module.finBasisOfFinrankEq ℝ (realTrigDegree n) hf
  refine ⟨(haar_uniqueness _ hd hk hf).mpr hh f, fun v hv he => ?_⟩
  apply (active B f v hd hv he).2.trans
  exact ⟨forward B hh hd hf hk ⟨n+1, by omega⟩, backward B hh hf⟩

end JointExpansions.AN13.Periodic
