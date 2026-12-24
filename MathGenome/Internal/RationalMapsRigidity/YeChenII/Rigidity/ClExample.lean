import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClExample
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClImplicit
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.Field

noncomputable section

open Filter Set Polynomial
open scoped Topology Asymptotics
open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
open private evalBinaryForm_one_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous

namespace YeChenII

open ClExampleSpec
open DiskSpec (S sphereFinite sphereInfty)

def criticalExampleG : criticalExampleG_type := ClExampleSpec.criticalExampleG
def criticalExampleMap : criticalExampleMap_type := ClExampleSpec.criticalExampleMap

private theorem exampleMap_finite {d : ℕ} (a : Fin (d - 1) → ℝ) (ε C : ℝ) {z : ℂ}
    (hz : ∀ j, z ≠ (a j : ℂ)) :
    criticalExampleMap a ε C (sphereFinite z) = sphereFinite (criticalExampleG a ε z + C) := by
  classical
  change (if ∃ j, z = (a j : ℂ) then sphereInfty else _) = _
  rw [ite_eq_right (not_exists.mpr hz)]
  rfl

theorem criticalExample_degree : criticalExample_degree_type := by
  classical
  intro d hd a ha ε hε t
  let L (i : Fin (d - 1)) : Polynomial ℂ := X - C (a i : ℂ)
  let B := ∏ i, L i
  let Q (j : Fin (d - 1)) := ∏ i ∈ Finset.univ.erase j, L i
  let R := ∑ j, C ((ε : ℂ)^2) * Q j
  let P := (X + C (t : ℂ)) * B + R
  have hL (i : Fin (d - 1)) : (L i).Monic := monic_X_sub_C _
  have hB : B.Monic := monic_prod_of_monic _ _ fun i _ => hL i
  have hQ (j : Fin (d - 1)) : (Q j).Monic := monic_prod_of_monic _ _ fun i _ => hL i
  have hBd : B.natDegree = d - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => hL i)]
    simp [L]
  have hQd (j : Fin (d - 1)) : (Q j).natDegree = d - 1 - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => hL i)]
    simp [L, Finset.card_erase_of_mem]
  have hR : R.natDegree ≤ d - 1 - 1 := by
    apply (natDegree_sum_le _ _).trans
    exact Finset.sup_le fun j _ => (natDegree_C_mul_le _ _).trans_eq (hQd j)
  have hPd : P.natDegree = d := by
    have hh : ((X + C (t : ℂ)) * B).natDegree = d := by
      rw [natDegree_mul (monic_X_add_C _).ne_zero hB.ne_zero, natDegree_X_add_C, hBd]
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt (show R.natDegree < _ by omega), hh]
  have hBe (z : ℂ) : B.eval z = ∏ i, (z - (a i : ℂ)) := by simp [B, L, eval_prod]
  have hQe (z : ℂ) (j : Fin (d - 1)) :
      (Q j).eval z = ∏ i ∈ Finset.univ.erase j, (z - (a i : ℂ)) := by simp [Q, L, eval_prod]
  have hzero (z : ℂ) : B.eval z = 0 ↔ ∃ j, z = (a j : ℂ) := by
    simp [hBe, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hPe (z : ℂ) :
      P.eval z = (z + (t : ℂ)) * B.eval z + ∑ j, (ε : ℂ)^2 * (Q j).eval z := by
    simp [P, R, eval_finsetSum]
  have hcop : IsCoprime P B := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ P B).2
    intro z
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id]
    by_cases hz : B.eval z = 0
    · left
      obtain ⟨j, rfl⟩ := (hzero z).mp hz
      rw [hPe, hz, mul_zero, zero_add, Finset.sum_eq_single j]
      · refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε)) ?_
        rw [hQe]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr
          (fun h => (Finset.mem_erase.mp hi).1 (ha (Complex.ofReal_injective h)).symm)
      · intro i _ hij
        rw [hQe, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
          (sub_self _), mul_zero]
      · simp
    · exact Or.inr hz
  let M : RatdefsSpec.HomogeneousPair d := (homogenize d P, homogenize d B)
  have hMP : dehomogenize M.1 = P := dehomogenize_homogenize _ _ hPd.le
  have hMB : dehomogenize M.2 = B := dehomogenize_homogenize _ _ (by omega)
  have hpos : 1 ≤ d := by omega
  have hM : RatdefsSpec.IsAdmissible M := by
    apply (admissible_iff_dehomogenize hpos M).2
    rw [hMP, hMB, hPd, hBd, max_eq_left (by omega)]
    exact ⟨hB.ne_zero, hcop, rfl⟩
  refine ⟨RatdefsSpec.representedRat hpos ⟨M, hM⟩, ?_⟩
  funext p
  induction p using OnePoint.rec with
  | infty =>
      change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.1 1 0)
        (RatdefsSpec.evalBinaryForm M.2 1 0) = sphereInfty
      rw [evalBinaryForm_one_zero M.2, hMB, coeff_eq_zero_of_natDegree_lt (show B.natDegree < d by omega)]
      simp [RatdefsSpec.projectivePoint]
  | coe z =>
      change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.1 z 1)
        (RatdefsSpec.evalBinaryForm M.2 z 1) = (if ∃ j, z = (a j : ℂ) then _ else _)
      rw [← eval_dehomogenize, ← eval_dehomogenize, hMP, hMB, RatdefsSpec.projectivePoint]
      by_cases hb : B.eval z = 0
      · simp [hb, (hzero z).mp hb]
      · simp only [ite_eq_right hb, ite_eq_right (mt (hzero z).mpr hb)]
        congr 1
        rw [hPe, add_div, mul_div_cancel_right₀ _ hb, Finset.sum_div]
        have hz (j : Fin (d - 1)) : z - (a j : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (not_exists.mp (mt (hzero z).mpr hb) j)
        have hs (j : Fin (d - 1)) : B.eval z = (z - (a j : ℂ)) * (Q j).eval z := by
          rw [hBe, hQe]
          exact (Finset.mul_prod_erase Finset.univ (fun i => z - (a i : ℂ)) (Finset.mem_univ j)).symm
        have he (j : Fin (d - 1)) :
            (ε : ℂ)^2 * (Q j).eval z / B.eval z = (ε : ℂ)^2 / (z - (a j : ℂ)) := by
          have hq : (Q j).eval z ≠ 0 := by intro h; exact hb (by rw [hs j, h, mul_zero])
          rw [hs j]
          field_simp
        simp only [he, ClExampleSpec.criticalExampleG]
        ring


private theorem complex_inv_tendsto_atTop :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal

private theorem exampleIterateExpansion {d : ℕ} (a : Fin (d - 1) → ℝ) (ε : ℝ) (c : ℂ)
    (hc : ∀ j, c ≠ (a j : ℂ)) (k : ℕ) :
    ∃ (r : ℝ → ℂ) (L : ℂ), Tendsto r atTop (𝓝 L) ∧
      ∀ᶠ t : ℝ in atTop, (criticalExampleMap a ε t)^[k + 1] (sphereFinite c) =
        sphereFinite (((k + 1 : ℕ) : ℂ) * (t : ℂ) + criticalExampleG a ε c + (t : ℂ)⁻¹ * r t) := by
  induction k with
  | zero =>
      refine ⟨fun _ => 0, 0, tendsto_const_nhds, Eventually.of_forall fun t => ?_⟩
      rw [Function.iterate_one, exampleMap_finite a ε t hc]
      congr 1
      simp [add_comm]
  | succ k ih =>
      obtain ⟨r, L, hr, he⟩ := ih
      let n : ℕ := k + 1
      let b := criticalExampleG a ε c
      let u (j : Fin (d - 1)) (t : ℝ) :=
        (n : ℂ) + (b + (t : ℂ)⁻¹ * r t - (a j : ℂ)) * (t : ℂ)⁻¹
      have hi := complex_inv_tendsto_atTop
      have hu (j : Fin (d - 1)) : Tendsto (u j) atTop (𝓝 (n : ℂ)) := by
        simpa [u] using (tendsto_const_nhds (x := (n : ℂ))).add
          (((tendsto_const_nhds (x := b)).add (hi.mul hr)).sub
            (tendsto_const_nhds (x := (a j : ℂ))) |>.mul hi)
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hU : ∀ᶠ t in atTop, ∀ j, u j t ≠ 0 :=
        eventually_all.mpr fun j => (hu j).eventually_ne hn
      let v (t : ℝ) := ∑ j, (ε : ℂ)^2 / u j t
      have hv : Tendsto v atTop (𝓝 (∑ _j : Fin (d - 1), (ε : ℂ)^2 / (n : ℂ))) :=
        tendsto_finsetSum _ fun j _ => tendsto_const_nhds.div (hu j) hn
      refine ⟨fun t => r t + v t, _, hr.add hv, ?_⟩
      filter_upwards [he, hU, eventually_gt_atTop (0 : ℝ)] with t ht hut htpos
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
      let w := (n : ℂ) * (t : ℂ) + b + (t : ℂ)⁻¹ * r t
      have hw (j : Fin (d - 1)) : w - (a j : ℂ) = (t : ℂ) * u j t := by
        dsimp [w, u]
        field_simp
        ring
      have hwp (j : Fin (d - 1)) : w ≠ (a j : ℂ) :=
        sub_ne_zero.mp (by rw [hw]; exact mul_ne_zero ht0 (hut j))
      rw [Function.iterate_succ_apply', ht, exampleMap_finite a ε t hwp]
      congr 1
      have hs : (∑ j, (ε : ℂ)^2 / (w - (a j : ℂ))) = (t : ℂ)⁻¹ * v t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw j]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      change w + (∑ j, (ε : ℂ)^2 / (w - (a j : ℂ))) + (t : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (t : ℂ) + b + (t : ℂ)⁻¹ * (r t + v t)
      rw [hs, Nat.cast_succ]
      dsimp [w]
      ring

theorem criticalExample_iterate : criticalExample_iterate_type := by
  intro d a ε c hc n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, L, hr, he⟩ := exampleIterateExpansion a ε c hc k
  refine ⟨fun t => ((k + 1 : ℕ) : ℂ) * (t : ℂ) + criticalExampleG a ε c + (t : ℂ)⁻¹ * r t,
    he, ?_⟩
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp (hr.isBigO_one ℝ)
  refine Asymptotics.isBigO_iff.mpr ⟨M, hM.mono fun t ht => ?_⟩
  change ‖(_ + (t : ℂ)⁻¹ * r t) - (_ : ℂ)‖ ≤ _
  change ‖((↑(k + 1) * ↑t + criticalExampleG a ε c : ℂ) + (t : ℂ)⁻¹ * r t) -
    (↑(k + 1) * ↑t + criticalExampleG a ε c)‖ ≤ _
  rw [add_sub_cancel_left, norm_mul, mul_comm]
  simpa [← Complex.ofReal_inv] using mul_le_mul_of_nonneg_right
    (by simpa using ht : ‖r t‖ ≤ M) (norm_nonneg ((t : ℂ)⁻¹))


private theorem exampleG_deriv {d : ℕ} (a : Fin (d - 1) → ℝ) (ε : ℝ) {z : ℂ}
    (hz : ∀ j, z ≠ (a j : ℂ)) :
    deriv (criticalExampleG a ε) z = 1 - ∑ j, (ε : ℂ)^2 / (z - (a j : ℂ))^2 := by
  have hi (j : Fin (d - 1)) :
      HasDerivAt (fun w : ℂ => (ε : ℂ)^2 / (w - (a j : ℂ)))
        (-( (ε : ℂ)^2 / (z - (a j : ℂ))^2)) z := by
    have h := ((hasDerivAt_id z).sub_const (a j : ℂ)).fun_inv (sub_ne_zero.mpr (hz j))
    convert h.const_mul ((ε : ℂ)^2) using 1
    · ext w
      simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hs := (hasDerivAt_id z).fun_add (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hi j)
  change deriv (fun z : ℂ => z + ∑ j, (ε : ℂ)^2 / (z - (a j : ℂ))) z = _
  simpa only [id_eq, Finset.sum_neg_distrib, sub_eq_add_neg] using hs.deriv

private theorem exampleMap_critical {d : ℕ} (a : Fin (d - 1) → ℝ) (ε C : ℝ) (f : Rat d)
    (hf : f.val = criticalExampleMap a ε C) {z : ℂ}
    (hz : ∀ j, z ≠ (a j : ℂ)) (hd : deriv (criticalExampleG a ε) z = 0) :
    sphereFinite z ∈ DegreeDefsSpec.criticalSet univ f.val := by
  have hx (x : ℂ) : sphereFinite x ∈ (GermSpec.chart (M := .sphere) .finite).source :=
    OnePoint.coe_ne_infty x
  have hy : f.val (sphereFinite z) ∈ (GermSpec.chart (M := .sphere) .finite).source := by
    rw [hf, exampleMap_finite a ε C hz]
    exact hx _
  have h := Germs.derivative_order (M := .sphere) (N := .sphere) (U := univ)
    (x := sphereFinite z) .finite .finite
    (rat_holomorphic f) (rat_componentwiseNonconstant f) (mem_univ _) (hx z) hy
  apply h.2.mpr
  change deriv (GermSpec.coordinateMap (M := .sphere) (N := .sphere) .finite .finite f.val) z = 0
  have he : GermSpec.coordinateMap (M := .sphere) (N := .sphere) .finite .finite f.val
      =ᶠ[𝓝 z] fun w => criticalExampleG a ε w + (C : ℂ) := by
    have hv : ∀ᶠ w in 𝓝 z, ∀ j, w ≠ (a j : ℂ) :=
      eventually_all.mpr fun j => eventually_ne_nhds (hz j)
    filter_upwards [hv] with w hw
    change D12Complex.finiteCoordinate (f.val (sphereFinite w)) = _
    rw [hf, exampleMap_finite a ε C hw]
    rfl
  rwa [he.deriv_eq, deriv_add_const]

private theorem example_critical_complete {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (c : Label d → ℂ) (hi : Function.Injective c)
    (hc : ∀ i, sphereFinite (c i) ∈ DegreeDefsSpec.criticalSet univ f.val) :
    DegreeDefsSpec.criticalSet univ f.val = range (fun i => sphereFinite (c i)) ∧
      ∀ i, DegreeDefsSpec.localDegree f.val (sphereFinite (c i)) = 2 := by
  classical
  obtain ⟨T, hT, hsum⟩ := rat_total_ramification hd f
  let e : Label d ↪ S := ⟨fun i => sphereFinite (c i), OnePoint.coe_injective.comp hi⟩
  let B := Finset.univ.map e
  have hBT : B ⊆ T := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact (hT _).mpr (hc i)
  have hcard : B.card = 2 * d - 2 := by
    simp [B, Label, Fintype.card_prod]
    omega
  let m (p : S) := DegreeDefsSpec.localDegree f.val p - 1
  have hm (p : S) (hp : p ∈ T) : 1 ≤ m p := by
    have hx : 1 < DegreeDefsSpec.localDegree f.val p := ((hT p).mp hp).2
    dsimp [m]
    omega
  have hsum' : ∑ p ∈ T, m p = 2 * d - 2 := hsum
  have hTc : T.card ≤ 2 * d - 2 := by
    rw [← hsum']
    simpa using Finset.sum_le_sum (s := T) (f := fun _ => 1) fun p hp => hm p hp
  have hBT' : B = T := Finset.eq_of_subset_of_card_le hBT (by omega)
  have hs (p : S) (hp : p ∈ T) : m p = 1 := by
    have he := Finset.sum_erase_add T m hp
    have hle : (T.erase p).card ≤ ∑ q ∈ T.erase p, m q := by
      simpa using Finset.sum_le_sum (s := T.erase p) (f := fun _ => 1) fun q hq =>
        hm q (Finset.mem_of_mem_erase hq)
    have hTc' : T.card = 2 * d - 2 := hBT' ▸ hcard
    rw [Finset.card_erase_of_mem hp, hTc'] at hle
    rw [hsum'] at he
    have hlow := hm p hp
    omega
  constructor
  · ext p
    rw [← hT, ← hBT']
    change p ∈ Finset.univ.map e ↔ _
    rw [Finset.mem_map]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h⟩⟩
  · intro i
    have hp := (hT _).mpr (hc i)
    have hh := hs _ hp
    dsimp [m] at hh
    omega

private theorem exampleSign (b : Bool) : sign b ≠ 0 ∧ sign b ^ 2 = 1 ∧ (sign b)⁻¹ = sign b := by
  cases b <;> norm_num [sign]

private theorem exampleSign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> norm_num [sign] at *

private def exampleRest {d : ℕ} (a : Fin (d - 1) → ℝ) (j : Fin (d - 1)) (k : ℕ)
    (z : ℂ) : ℂ :=
  ∑ l ∈ Finset.univ.erase j, 1 / (z - (a l : ℂ))^k

private theorem exampleRest_tendsto {α : Type*} {L : Filter α} {d : ℕ}
    (a : Fin (d - 1) → ℝ) (ha : Function.Injective a) (j : Fin (d - 1)) (k : ℕ)
    {z : α → ℂ} (hz : Tendsto z L (𝓝 (a j : ℂ))) :
    Tendsto (fun x => exampleRest a j k (z x)) L (𝓝 (exampleRest a j k (a j : ℂ))) := by
  apply tendsto_finsetSum
  intro l hl
  have hn : (a j : ℂ) - (a l : ℂ) ≠ 0 := sub_ne_zero.mpr fun h =>
    (Finset.mem_erase.mp hl).1 (ha (Complex.ofReal_injective h)).symm
  exact tendsto_const_nhds.div ((hz.sub tendsto_const_nhds).pow k) (pow_ne_zero _ hn)

private theorem realCast_tendsto_zero_right :
    Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))

private theorem exampleBranch {d : ℕ} (a : Fin (d - 1) → ℝ) (ha : Function.Injective a)
    (i : Label d) :
    ∃ u : ℝ → ℂ, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (sign i.2)) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, u ε ^ 2 - 1 =
        u ε ^ 2 * (ε : ℂ)^2 * exampleRest a i.1 2 ((a i.1 : ℂ) + (ε : ℂ) * u ε) := by
  let j := i.1
  let s := sign i.2
  let z (p : ℂ × ℂ) := (a j : ℂ) + p.1 * p.2
  let U := ⋂ l ∈ Finset.univ.erase j, {p | z p - (a l : ℂ) ≠ 0}
  let F (p : ℂ × ℂ) := p.2 ^ 2 - 1 - p.2 ^ 2 * p.1 ^ 2 * exampleRest a j 2 (z p)
  have hz : Differentiable ℂ z := by dsimp [z]; fun_prop
  have hU : IsOpen U := isOpen_biInter_finset fun l _ =>
    isOpen_ne_fun (hz.continuous.sub continuous_const) continuous_const
  have hbase : ((0 : ℂ), s) ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq, z, zero_mul, add_zero]
    intro l hl
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hl).1 (ha (Complex.ofReal_injective h)).symm
  have hF : DifferentiableOn ℂ F U := by
    intro p hp
    have hx : ∀ l ∈ Finset.univ.erase j, z p - (a l : ℂ) ≠ 0 := by simpa [U] using hp
    have hsum : DifferentiableAt ℂ (fun p => exampleRest a j 2 (z p)) p := by
      have h (l : Fin (d - 1)) (hl : l ∈ Finset.univ.erase j) :
          DifferentiableAt ℂ (fun p => (1 : ℂ) / (z p - (a l : ℂ))^2) p := by
        have hd : DifferentiableAt ℂ (fun x : ℂ × ℂ => (z x - (a l : ℂ))^2) p :=
          ((hz p).sub_const (a l : ℂ)).fun_pow 2
        simpa only [one_div] using hd.fun_inv (pow_ne_zero 2 (hx l hl))
      exact (HasFDerivAt.fun_sum fun l hl => (h l hl).hasFDerivAt).differentiableAt
    exact (((differentiableAt_snd.pow 2).sub_const 1).sub
      (((differentiableAt_snd.pow 2).mul (differentiableAt_fst.pow 2)).mul hsum)).differentiableWithinAt
  have hs := exampleSign i.2
  have hslice : (fun u : ℂ => F (0, u)) = fun u => u ^ 2 - 1 := by ext u; simp [F]
  have hs0 : F (0, s) = 0 := by
    change (fun u => F (0, u)) s = 0
    rw [hslice]
    exact sub_eq_zero.mpr hs.2.1
  have hsimple : deriv (fun u => F (0, u)) s ≠ 0 := by
    rw [hslice, deriv_sub_const, deriv_pow_field]
    simpa using mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hs.1
  obtain ⟨V, W, g, hV, _, h0, _, _, hg0, hg, hm, he⟩ :=
    (show ClImplicitSpec.holomorphicSimpleZero_type from holomorphicSimpleZero)
      hU hbase hF hs0 hsimple
  have hgT : Tendsto g (𝓝 (0 : ℂ)) (𝓝 s) := by
    rw [← hg0]
    exact (hg.differentiableAt (hV.mem_nhds h0)).continuousAt
  have hcast := realCast_tendsto_zero_right
  refine ⟨fun ε => g (ε : ℂ), hgT.comp hcast, ?_⟩
  filter_upwards [hcast.eventually (hV.mem_nhds h0)] with ε hε
  exact sub_eq_zero.mp ((he (ε : ℂ) hε _ (hm hε)).2 rfl)


private theorem pos_eventually_right : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε :=
  eventually_mem_nhdsWithin

private theorem exampleEventuallyInjective {I : Type*} [Finite I] (A : I → ℂ)
    {u : I → ℝ → ℂ} {s : I → ℂ}
    (hu : ∀ i, Tendsto (u i) (𝓝[>] (0 : ℝ)) (𝓝 (s i)))
    (hs : Function.Injective (fun i => (A i, s i))) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Function.Injective (fun i => A i + (ε : ℂ) * u i ε) := by
  have h (i j : I) : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      A i + (ε : ℂ) * u i ε = A j + (ε : ℂ) * u j ε → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hdiff {v w : ℝ → ℂ} {x y : ℂ}
        (hv : Tendsto v (𝓝[>] 0) (𝓝 x)) (hw : Tendsto w (𝓝[>] 0) (𝓝 y))
        (hne : x ≠ y) : ∀ᶠ ε in 𝓝[>] 0, v ε ≠ w ε :=
      ((hv.sub hw).eventually_ne (sub_ne_zero.mpr hne)).mono fun _ hε => sub_ne_zero.mp hε
    by_cases hA : A i = A j
    · have hne : s i ≠ s j := fun he => hij (hs (Prod.ext hA he))
      filter_upwards [hdiff (hu i) (hu j) hne, pos_eventually_right] with ε hε hpos he
      rw [hA, add_right_inj] at he
      exact (hε (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') he)).elim
    · have hlim (i : I) : Tendsto (fun ε : ℝ => A i + (ε : ℂ) * u i ε) (𝓝[>] 0) (𝓝 (A i)) := by
        simpa using (tendsto_const_nhds (x := A i)).add (realCast_tendsto_zero_right.mul (hu i))
      exact (hdiff (hlim i) (hlim j) hA).mono fun _ hε he => (hε he).elim
  exact eventually_all.mpr fun i => eventually_all.mpr (h i)

private theorem examplePowerBigO {l : Filter ℝ} {f r : ℝ → ℂ} {L : ℂ} (k : ℕ)
    (hr : Tendsto r l (𝓝 L)) (hf : f =ᶠ[l] fun ε => (ε : ℂ)^k * r ε) :
    f =O[l] fun ε => ε^k := by
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp (hr.isBigO_one ℝ)
  refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
  filter_upwards [hf, hM] with ε he hb
  rw [he, norm_mul, mul_comm, ← Complex.ofReal_pow, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (by simpa using hb) (norm_nonneg _)

theorem criticalExample_criticalPoints : criticalExample_criticalPoints_type := by
  classical
  intro d hd a ha
  choose u hu hzero using fun i : Label d => exampleBranch a ha i
  let A (i : Label d) := (a i.1 : ℂ)
  let s (i : Label d) := sign i.2
  let c (i : Label d) (ε : ℝ) := A i + (ε : ℂ) * u i ε
  let R (i : Label d) (k : ℕ) (ε : ℝ) := exampleRest a i.1 k (c i ε)
  have hlimit (i : Label d) : Tendsto (c i) (𝓝[>] (0 : ℝ)) (𝓝 (A i)) := by
    simpa [c] using (tendsto_const_nhds (x := A i)).add (realCast_tendsto_zero_right.mul (hu i))
  have hR (i : Label d) (k : ℕ) :
      Tendsto (R i k) (𝓝[>] (0 : ℝ)) (𝓝 (exampleRest a i.1 k (A i))) :=
    exampleRest_tendsto a ha i.1 k (hlimit i)
  have hnonzero (i : Label d) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u i ε ≠ 0 :=
    (hu i).eventually_ne (exampleSign i.2).1
  have hpoles (i : Label d) (j : Fin (d - 1)) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), c i ε ≠ (a j : ℂ) := by
    by_cases hij : i.1 = j
    · filter_upwards [hnonzero i, pos_eventually_right] with ε hε hpos
      exact fun h => mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hε
        (by have hh : (a i.1 : ℂ) + (ε : ℂ) * u i ε = (a i.1 : ℂ) := by simpa [c, A, ← hij] using h
            linear_combination hh)
    · exact (hlimit i).eventually_ne (fun h => hij (ha (Complex.ofReal_injective h)))
  have hsum (i : Label d) (ε : ℝ) (k : ℕ) :
      ∑ j, (ε : ℂ)^2 / (c i ε - (a j : ℂ))^k =
      (ε : ℂ)^2 / ((ε : ℂ) * u i ε)^k + (ε : ℂ)^2 * R i k ε := by
    have hterm : c i ε - (a i.1 : ℂ) = (ε : ℂ) * u i ε := by simp [c, A]
    rw [← Finset.sum_erase_add Finset.univ
      (fun j => (ε : ℂ)^2 / (c i ε - (a j : ℂ))^k) (Finset.mem_univ i.1), hterm, add_comm]
    congr 1
    simp only [R, exampleRest, Finset.mul_sum, div_eq_mul_inv, one_mul]
  let v (i : Label d) (ε : ℝ) := u i ε + (u i ε)⁻¹ + (ε : ℂ) * R i 1 ε
  have hv (i : Label d) : Tendsto (v i) (𝓝[>] (0 : ℝ)) (𝓝 (2 * s i)) := by
    have hn := exampleSign i.2
    have hi := ((hu i).add ((hu i).inv₀ hn.1)).add (realCast_tendsto_zero_right.mul (hR i 1))
    simpa [v, s, hn.2.2, two_mul] using hi
  have hval (i : Label d) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      criticalExampleG a ε (c i ε) = A i + (ε : ℂ) * v i ε := by
    filter_upwards [hnonzero i, pos_eventually_right] with ε hε hpos
    have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    change c i ε + ∑ j, (ε : ℂ)^2 / (c i ε - (a j : ℂ)) = _
    -- Isolate the summand with the nearby pole before cancelling epsilon.
    rw [show (∑ j, (ε : ℂ)^2 / (c i ε - (a j : ℂ))) =
      (ε : ℂ)^2 / ((ε : ℂ) * u i ε) + (ε : ℂ)^2 * R i 1 ε from
      by simpa only [pow_one] using hsum i ε 1]
    dsimp [c, v]
    field_simp
    ring
  have hpair {b : ℂ} (hb : b ≠ 0) :
      Function.Injective (fun i : Label d => (A i, b * s i)) := by
    intro i j h
    exact Prod.ext (ha (Complex.ofReal_injective (congrArg Prod.fst h)))
      (exampleSign_injective (mul_left_cancel₀ hb (congrArg Prod.snd h)))
  have hinj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Function.Injective (fun i => c i ε) :=
    exampleEventuallyInjective A hu (by simpa only [one_mul] using hpair one_ne_zero)
  have hv_inj : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Function.Injective (fun i => criticalExampleG a ε (c i ε)) := by
    filter_upwards [exampleEventuallyInjective A hv (hpair two_ne_zero),
      eventually_all.mpr hval] with ε hi he
    simpa only [he] using hi
  let w (i : Label d) (ε : ℝ) := (u i ε)^2 * R i 2 ε / (u i ε + s i)
  have htwo (i : Label d) : s i + s i ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (exampleSign i.2).1
  have hwlim (i : Label d) : Tendsto (w i) (𝓝[>] (0 : ℝ))
      (𝓝 ((s i)^2 * exampleRest a i.1 2 (A i) / (s i + s i))) :=
    (((hu i).pow 2).mul (hR i 2)).div ((hu i).add tendsto_const_nhds) (htwo i)
  have hfactor (i : Label d) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), u i ε - s i = (ε : ℂ)^2 * w i ε := by
    have hl := (hu i).add (tendsto_const_nhds (x := s i))
    filter_upwards [hzero i, hl.eventually_ne (htwo i)] with ε hε hne
    change u i ε ^ 2 - 1 = u i ε ^ 2 * (ε : ℂ)^2 * R i 2 ε at hε
    have hs : s i ^ 2 = 1 := (exampleSign i.2).2.1
    dsimp only [w]
    rw [← mul_div_assoc]
    apply (eq_div_iff hne).2
    linear_combination hε - hs
  refine ⟨c, ?_, ?_, ?_⟩
  · filter_upwards [hinj, hv_inj, eventually_all.mpr fun i => eventually_all.mpr (hpoles i),
      eventually_all.mpr hnonzero, eventually_all.mpr hzero, pos_eventually_right]
      with ε hi hv hcp hnu hz hpos
    refine ⟨hi, hv, hcp, fun C => ?_⟩
    have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    obtain ⟨f, hf⟩ := criticalExample_degree hd a ha ε hpos.ne' C
    have hs := example_critical_complete hd f (fun i => c i ε) hi
    rw [hf] at hs
    apply hs
    intro i
    rw [← hf]
    apply exampleMap_critical a ε C f hf (hcp i)
    rw [exampleG_deriv a ε (hcp i), hsum i ε 2]
    have hq : (ε : ℂ)^2 / ((ε : ℂ) * u i ε)^2 = 1 / (u i ε)^2 := by
      field_simp [hnu i, hne]
    rw [hq]
    have hzi : u i ε ^ 2 - 1 = u i ε ^ 2 * (ε : ℂ)^2 * R i 2 ε := hz i
    field_simp [hnu i]
    linear_combination hzi
  · intro i
    apply examplePowerBigO 3 (hwlim i)
    filter_upwards [hfactor i] with ε he
    change c i ε - (A i + s i * (ε : ℂ)) = _
    dsimp [c]
    linear_combination (ε : ℂ) * he
  · intro i
    let H (ε : ℝ) := (ε : ℂ) * w i ε * (1 - s i / u i ε) + R i 1 ε
    have hH : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (exampleRest a i.1 1 (A i))) := by
      have hn := (exampleSign i.2).1
      simpa using ((realCast_tendsto_zero_right.mul (hwlim i)).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub
          ((tendsto_const_nhds (x := s i)).div (hu i) hn))).add (hR i 1)
    apply examplePowerBigO 2 hH
    filter_upwards [hval i, hfactor i, hnonzero i] with ε hε hfac hne
    change criticalExampleG a ε (c i ε) - (A i + 2 * s i * (ε : ℂ)) = _
    rw [hε]
    have hs : s i ^ 2 = 1 := (exampleSign i.2).2.1
    have hidentity : u i ε + (u i ε)⁻¹ - 2 * s i =
        (u i ε - s i) * (1 - s i / u i ε) := by
      field_simp [hne]
      linear_combination -hs
    dsimp [v, H]
    linear_combination (ε : ℂ) * hidentity + (ε : ℂ) * (1 - s i / u i ε) * hfac


theorem criticalExample_familySeparating : criticalExample_familySeparating_type := by
  classical
  intro d hd a ha
  obtain ⟨c, hc, _, _⟩ := criticalExample_criticalPoints hd a ha
  filter_upwards [hc, pos_eventually_right] with ε h hpos
  intro N
  obtain ⟨hi, hv, hp, hcrit⟩ := h
  change Function.Injective (fun i => criticalExampleG a ε (c i ε)) at hv
  let I := Label d × Fin (N + 1)
  let n (p : I) := p.2.val
  let b (p : I) := if n p = 0 then c p.1 ε else criticalExampleG a ε (c p.1 ε)
  let f (t : ℝ) := criticalExampleMap a ε t
  have hexp (p : I) : ∃ (r : ℝ → ℂ) (L : ℂ), Tendsto r atTop (𝓝 L) ∧
      ∀ᶠ t : ℝ in atTop, (f t)^[n p] (sphereFinite (c p.1 ε)) =
        sphereFinite ((n p : ℂ) * (t : ℂ) + b p + (t : ℂ)⁻¹ * r t) := by
    by_cases hzero : n p = 0
    · exact ⟨fun _ => 0, 0, tendsto_const_nhds, Eventually.of_forall fun t => by simp [hzero, b]⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n p = k + 1 := ⟨n p - 1, by omega⟩
      obtain ⟨r, L, hr, he⟩ := exampleIterateExpansion a ε (c p.1 ε) (hp p.1) k
      exact ⟨r, L, hr, by simpa only [b, ite_eq_right hzero, hk] using he⟩
  choose r L hr he using hexp
  let E (p : I) (t : ℝ) := b p + (t : ℂ)⁻¹ * r p t
  let w (p : I) (t : ℝ) := (n p : ℂ) * (t : ℂ) + E p t
  have hE (p : I) : Tendsto (E p) atTop (𝓝 (b p)) := by
    simpa [E] using (tendsto_const_nhds (x := b p)).add (complex_inv_tendsto_atTop.mul (hr p))
  have hsep (p q : I) : ∀ᶠ t in atTop, w p t = w q t → p = q := by
    by_cases hn : n p = n q
    · by_cases hb : b p = b q
      · have hn' : p.2 = q.2 := Fin.ext hn
        have hh : p.1 = q.1 := by
          by_cases h0 : n p = 0
          · exact hi (by simpa only [b, ← hn, ite_eq_left h0] using hb)
          · exact hv (by simpa only [b, ← hn, ite_eq_right h0] using hb)
        exact Eventually.of_forall fun _ _ => Prod.ext hh hn'
      · have hh := ((hE p).sub (hE q)).eventually_ne (sub_ne_zero.mpr hb)
        filter_upwards [hh] with t ht h
        apply False.elim
        apply ht
        exact sub_eq_zero.mpr (by simpa only [w, hn, add_right_inj] using h)
    · have hk : ((n p : ℂ) - (n q : ℂ)) ≠ 0 := sub_ne_zero.mpr (fun h => hn (Nat.cast_injective h))
      have ht : Tendsto (fun t : ℝ => ((n p : ℂ) - (n q : ℂ)) +
          (t : ℂ)⁻¹ * (E p t - E q t)) atTop (𝓝 ((n p : ℂ) - (n q : ℂ))) := by
        simpa using (tendsto_const_nhds (x := ((n p : ℂ) - (n q : ℂ)))).add
          (complex_inv_tendsto_atTop.mul ((hE p).sub (hE q)))
      filter_upwards [ht.eventually_ne hk, eventually_gt_atTop (0 : ℝ)] with t ht htpos h
      apply False.elim
      apply ht
      have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
      change (n p : ℂ) * (t : ℂ) + E p t = (n q : ℂ) * (t : ℂ) + E q t at h
      field_simp
      linear_combination h
  filter_upwards [eventually_all.mpr he, eventually_all.mpr fun p => eventually_all.mpr (hsep p)]
    with t hte hts
  obtain ⟨F, hF⟩ := criticalExample_degree hd a ha ε hpos.ne' t
  change F.val = f t at hF
  have hset : DegreeDefsSpec.criticalSet univ F.val = range (fun i => sphereFinite (c i ε)) :=
    (congrArg (DegreeDefsSpec.criticalSet univ) hF).trans (hcrit t).1
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    rw [hset] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hF]
    exact (hcrit t).2 i
  · intro p q heq
    have hlabel (x : DegreeDefsSpec.criticalSet univ F.val) :
        ∃ i, sphereFinite (c i ε) = x.val := by
      have hx : x.val ∈ DegreeDefsSpec.criticalSet univ F.val := x.property
      exact (Set.ext_iff.mp hset x.val).mp hx
    obtain ⟨i, hi⟩ := hlabel p.1
    obtain ⟨j, hj⟩ := hlabel q.1
    change F.val^[p.2.val] p.1.val = F.val^[q.2.val] q.1.val at heq
    have hp' := congrArg (fun g : S → S => g^[p.2.val] p.1.val) hF
    have hq' := congrArg (fun g : S → S => g^[q.2.val] q.1.val) hF
    have heq₀ := hp'.symm.trans (heq.trans hq')
    change (f t)^[p.2.val] p.1.val = (f t)^[q.2.val] q.1.val at heq₀
    rw [← hi, ← hj] at heq₀
    have hw (x : I) : (f t)^[n x] (sphereFinite (c x.1 ε)) = sphereFinite (w x t) := by
      simpa only [w, E, ← add_assoc] using hte x
    have heq' := heq₀
    change (f t)^[n (i, p.2)] (sphereFinite (c i ε)) =
      (f t)^[n (j, q.2)] (sphereFinite (c j ε)) at heq'
    rw [hw, hw] at heq'
    have hh := hts (i, p.2) (j, q.2) (OnePoint.coe_injective heq')
    exact Prod.ext (Subtype.ext (hi.symm.trans ((congrArg (fun k : Label d => sphereFinite (c k ε))
      (congrArg Prod.fst hh)).trans hj))) (congrArg (fun x : I => x.2) hh)

theorem criticalExample_separating : criticalExample_separating_type := by
  intro d hd N
  let a (j : Fin (d - 1)) : ℝ := (j.val : ℝ)
  have ha : Function.Injective a := fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨ε, hε⟩ := (criticalExample_familySeparating hd a ha).exists
  obtain ⟨t, F, _, hsimple, hsep⟩ := (hε N).exists
  exact ⟨F, hsimple, hsep⟩

end YeChenII
