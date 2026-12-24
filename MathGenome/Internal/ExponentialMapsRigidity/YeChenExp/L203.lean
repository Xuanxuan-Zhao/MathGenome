import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L203
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LIntermediate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L201
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LIntermediate
noncomputable section

open Filter Set Function Metric
open scoped Topology Asymptotics

namespace YeChenExp

open Specs.YeChenExp.CReturnDef (returnRectangle)
open Specs.YeChenExp.L203
open Specs.YeChenExp.LIntermediate

private theorem compact_mark_limit {U : FreeUltrafilter} {K : Set ℂ} {z : ℕ → ℂ}
    (hK : IsCompact K) (hz : ∀ᶠ n in freeFilter U, z n ∈ K) :
    ∃ x ∈ K, Tendsto z (freeFilter U) (𝓝 x) := by
  exact hK.ultrafilter_le_nhds (U.1.map z) (le_principal_iff.mpr hz)

/-- Test a uniform eventual assertion by choosing an arbitrary moving mark. -/
private theorem eventually_forall_marks {U : Ultrafilter ℕ} {X : Type*}
    (S : ℕ → Set X) (R : ℕ → X → Prop)
    (h : ∀ z : ℕ → X, (∀ᶠ n in U.toFilter, z n ∈ S n) →
      ∀ᶠ n in U.toFilter, R n (z n)) :
    ∀ᶠ n in U.toFilter, ∀ z ∈ S n, R n z := by
  classical
  by_contra hn
  have hb : ∀ᶠ n in U.toFilter, ∃ x ∈ S n, ¬ R n x :=
    (Ultrafilter.eventually_not.mpr hn).mono fun n hn => by push Not at hn; exact hn
  obtain ⟨_, x₀, _, _⟩ := hb.exists
  let z (n : ℕ) := if hn : ∃ x ∈ S n, ¬ R n x then hn.choose else x₀
  have hz : ∀ᶠ n in U.toFilter, z n ∈ S n ∧ ¬ R n (z n) :=
    hb.mono fun n hn => by simpa only [z, dite_eq_left hn] using hn.choose_spec
  obtain ⟨_, hbad, hgood⟩ := (hz.and (h z (hz.mono fun _ hn => hn.1))).exists
  exact hbad.2 hgood

private theorem moving_iterate_limit {l : Filter ℕ} {V : Set ℂ}
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {z : ℕ → ℂ} {x : ℂ}
    (hV : IsOpen V) (hx : x ∈ V) (hG : ContinuousOn G V)
    (hF : TendstoLocallyUniformlyOn F G l V) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun n => F n (z n)) l (𝓝 (G x)) := by
  have hg := ((hG x hx).continuousAt (hV.mem_nhds hx)).tendsto.comp hz
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  obtain ⟨W, hW, hFW⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hF) (ε / 2)
    (half_pos hε) x hx
  rw [hV.nhdsWithin_eq hx] at hW
  filter_upwards [hFW, hz.eventually_mem hW, hg (ε / 2) (half_pos hε)] with n hn hzW hg'
  exact (dist_triangle _ (G (z n)) _).trans_lt (by have hh := hn (z n) hzW; rw [dist_comm] at hh; change dist (G (z n)) (G x) < ε / 2 at hg'; linarith)

private def vertical (s : ℝ) (z : ℂ) : ℂ := z + (s : ℂ) * Complex.I

private theorem continuous_vertical (s : ℝ) : Continuous (vertical s) :=
  continuous_id.add continuous_const

private theorem vertical_mem {J : Set ℝ} {z : ℂ} (hz : z ∈ returnStrip J) (s : ℝ) :
    vertical s z ∈ returnStrip J := by
  change (vertical s z).re ∈ J
  change z.re ∈ J at hz
  simpa [vertical, Complex.mul_re] using hz

private theorem chart_limit_eq {S A : Set ℂ} {P Q : ℂ → ℂ} {H : Aut A} {s : ℝ}
    (hpq : D12Complex.BiholomorphicPair S A P Q)
    (hH : EqOn (Q ∘ Aut.toPlaneMap H ∘ P) (vertical s) S) :
    EqOn (Aut.toPlaneMap H ∘ P) (P ∘ vertical s) S := by
  intro z hz
  have hm : Aut.toPlaneMap H (P z) ∈ A := by
    exact Aut.mapsTo H (hpq.2.2.1 hz)
  change Aut.toPlaneMap H (P z) = P (vertical s z)
  rw [← hH hz]
  exact (hpq.2.2.2.2.2 hm).symm

private theorem rectangle_neighborhood {J : Set ℝ} {K : Set ℂ} (hJ : IsOpen J)
    (hJo : OrdConnected J) (hK : IsCompact K) (hKne : K.Nonempty) (hKS : K ⊆ returnStrip J) :
    ∃ x₀ x₁ y₀ y₁, returnRectangle x₀ x₁ y₀ y₁ ⊆ returnStrip J ∧
      K ⊆ interior (returnRectangle x₀ x₁ y₀ y₁) := by
  obtain ⟨u, hu, hu'⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨v, hv, hv'⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
  obtain ⟨w, _, hw'⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
  obtain ⟨y, _, hy'⟩ := hK.exists_isMaxOn hKne Complex.continuous_im.continuousOn
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.mp hJ u.re (hKS hu)
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.mp hJ v.re (hKS hv)
  let x₀ := u.re - δ / 2
  let x₁ := v.re + η / 2
  let y₀ := w.im - 1
  let y₁ := y.im + 1
  have h₀ : x₀ ∈ J := hδJ (by
    rw [Metric.mem_ball, Real.dist_eq, show x₀ - u.re = -(δ / 2) by dsimp [x₀]; ring,
      abs_neg, abs_of_pos (half_pos hδ)]
    linarith)
  have h₁ : x₁ ∈ J := hηJ (by
    rw [Metric.mem_ball, Real.dist_eq, show x₁ - v.re = η / 2 by dsimp [x₁]; ring,
      abs_of_pos (half_pos hη)]
    linarith)
  refine ⟨x₀, x₁, y₀, y₁, fun z hz => hJo.out h₀ h₁ hz.1, ?_⟩
  let O := Complex.re ⁻¹' Ioo x₀ x₁ ∩ Complex.im ⁻¹' Ioo y₀ y₁
  have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  refine Subset.trans ?_ (interior_maximal (t := O) ?_ hO)
  · intro z hz
    have hl := isMinOn_iff.mp hu' z hz
    have hr := isMaxOn_iff.mp hv' z hz
    have hb := isMinOn_iff.mp hw' z hz
    have ht := isMaxOn_iff.mp hy' z hz
    change (x₀ < z.re ∧ z.re < x₁) ∧ y₀ < z.im ∧ z.im < y₁
    dsimp [x₀, x₁, y₀, y₁]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩

private theorem iterate_meeting_shift {f : ℂ → ℂ} {u v T : ℕ} {x y : ℂ}
    (huv : u ≤ v) (huT : u ≤ T) (heq : f^[u] x = f^[v] y) :
    f^[T] x = f^[v - u] (f^[T] y) := by
  have h := congrArg (f^[T - u]) heq
  rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel huT] at h
  rw [← iterate_add_apply, show v - u + T = T - u + v by omega]
  exact h


/-- The determinant of the time and displacement equations is bounded below by
`min a b * (p + q)` because the two displacements have opposite signs. -/
private theorem small_coefficients {a b E p q j : ℝ} {m k : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpos : 0 < p + q)
    (hj : |j| ≤ p + q) (ht : j = (m : ℝ) * p + (k : ℝ) * q)
    (hE : |(m : ℝ) * a - (k : ℝ) * b| ≤ E) :
    ((m.natAbs + k.natAbs : ℕ) : ℝ) ≤ (a + b + 2 * E) / min a b := by
  let s := min a b
  have hs : 0 < s := lt_min ha hb
  have hdet : 0 ≤ b * p + a * q := by positivity
  have hdet' : s * (p + q) ≤ b * p + a * q := by
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right a b) hp
    have h₂ := mul_le_mul_of_nonneg_right (min_le_left a b) hq
    dsimp [s]
    linarith
  let Δ := (m : ℝ) * a - (k : ℝ) * b
  have hE' : |Δ| ≤ E := hE
  have hE₀ : 0 ≤ E := (abs_nonneg Δ).trans hE'
  have hm : (m : ℝ) * (b * p + a * q) = b * j + q * Δ := by
    rw [ht]
    dsimp [Δ]
    ring
  have hk : (k : ℝ) * (b * p + a * q) = a * j - p * Δ := by
    rw [ht]
    dsimp [Δ]
    ring
  have hm' : |(m : ℝ)| * (b * p + a * q) ≤ b * (p + q) + q * E := by
    calc
      _ = |b * j + q * Δ| := by rw [← hm, abs_mul, abs_of_nonneg hdet]
      _ ≤ |b * j| + |q * Δ| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg hq]
        exact add_le_add (mul_le_mul_of_nonneg_left hj hb.le)
          (mul_le_mul_of_nonneg_left hE' hq)
  have hk' : |(k : ℝ)| * (b * p + a * q) ≤ a * (p + q) + p * E := by
    calc
      _ = |a * j - p * Δ| := by rw [← hk, abs_mul, abs_of_nonneg hdet]
      _ ≤ |a * j| + |p * Δ| := by simpa [sub_eq_add_neg] using abs_add_le (a * j) (-(p * Δ))
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hp]
        exact add_le_add (mul_le_mul_of_nonneg_left hj ha.le)
          (mul_le_mul_of_nonneg_left hE' hp)
  rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
    le_div_iff₀ hs]
  apply le_of_mul_le_mul_right _ hpos
  calc
    (|(m : ℝ)| + |(k : ℝ)|) * s * (p + q) ≤
        (|(m : ℝ)| + |(k : ℝ)|) * (b * p + a * q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hdet' (by positivity)
    _ ≤ (a + b + E) * (p + q) := by linarith
    _ ≤ (a + b + 2 * E) * (p + q) := mul_le_mul_of_nonneg_right (by linarith) hpos.le

private theorem chart_return_converges {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {t : ℕ → ℕ} {J : Set ℝ} {A : Set ℂ} {P Q : ℂ → ℂ} {s : ℝ}
    (hr : ∀ n, 0 < r n) (hJ : IsOpen J) (hJo : OrdConnected J) (hJne : J.Nonempty)
    (hPQ : D12Complex.BiholomorphicPair (returnStrip J) A P Q)
    (hlim : ∀ {z : ℕ → ℂ} {x : ℂ}, x ∈ returnStrip J →
      Tendsto z (freeFilter U) (𝓝 x) →
      Tendsto (fun n => rescaledIterate c r t n (P (z n))) (freeFilter U)
        (𝓝 (P (vertical s x)))) :
    ReturnConverges (freeFilter U) (returnStrip J) (Specs.YeChenExp.Exp.f c)
      (fun n z => (r n : ℂ) * P z) t s := by
  intro K hK hKS
  obtain ⟨x₀, hx₀⟩ := hJne
  let K' := (K ∪ vertical s '' K) ∪ {((x₀ : ℝ) : ℂ)}
  have hK' : IsCompact K' := (hK.union (hK.image (continuous_vertical s))).union
    isCompact_singleton
  have hK'S : K' ⊆ returnStrip J := by
    refine union_subset (union_subset hKS ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact vertical_mem (hKS hz) s
    · exact singleton_subset_iff.mpr (by change (((x₀ : ℝ) : ℂ)).re ∈ J; simpa using hx₀)
  obtain ⟨a₀, a₁, b₀, b₁, hR, hKin⟩ :=
    rectangle_neighborhood hJ hJo hK' (by simp [K']) hK'S
  let R := returnRectangle a₀ a₁ b₀ b₁
  let chart (n : ℕ) (z : ℂ) := (r n : ℂ) * P z
  let F (n : ℕ) (z : ℂ) := rescaledIterate c r t n (P z)
  have hK₀ : K ⊆ interior R := fun z hz => hKin (Or.inl (Or.inl hz))
  have hK₁ : MapsTo (vertical s) K (interior R) :=
    fun z hz => hKin (Or.inl (Or.inr ⟨z, hz, rfl⟩))
  have inj (n : ℕ) : InjOn (chart n) (interior R) := by
    intro z hz w hw h
    exact hPQ.2.2.2.2.1.injOn (hR (interior_subset hz)) (hR (interior_subset hw))
      (mul_left_cancel₀ (by exact_mod_cast (hr n).ne') h)
  have move {z : ℕ → ℂ} (hz : ∀ᶠ n in freeFilter U, z n ∈ K) :
      ∃ x ∈ K, Tendsto z (freeFilter U) (𝓝 x) ∧
        Tendsto (fun n => Q (F n (z n))) (freeFilter U) (𝓝 (vertical s x)) ∧
        ∀ᶠ n in freeFilter U, z n ∈ returnMapDomain (Specs.YeChenExp.Exp.f c) (chart n) (interior R) (t n) ∧
          returnMap (Specs.YeChenExp.Exp.f c) (chart n) (interior R) (t n) (z n) = Q (F n (z n)) := by
    obtain ⟨x, hx, hxlim⟩ := compact_mark_limit hK hz
    have h := hlim (hKS hx) hxlim
    have hxv := vertical_mem (hKS hx) s
    have hxA := hPQ.2.2.1 hxv
    have hQ := (hPQ.2.1.2 _ hxA).continuousAt.tendsto.comp h
    rw [hPQ.2.2.2.2.1 hxv] at hQ
    refine ⟨x, hx, hxlim, hQ, ?_⟩
    filter_upwards [hz, h.eventually_mem (hPQ.2.1.1.mem_nhds hxA),
      hQ.eventually_mem (isOpen_interior.mem_nhds (hK₁ hx))] with n hzn hFn hQn
    have hEq : chart n (Q (F n (z n))) = (Specs.YeChenExp.Exp.f c)^[t n] (chart n (z n)) := by
      dsimp [chart]
      rw [hPQ.2.2.2.2.2 hFn]
      dsimp [F, rescaledIterate, Specs.YeChenExp.Scales.rescaledIterate]
      exact mul_div_cancel₀ _ (by exact_mod_cast (hr n).ne')
    exact ⟨⟨hK₀ hzn, _, hQn, hEq⟩, returnMap_eq_of_eq (inj n) hQn hEq⟩
  refine ⟨a₀, a₁, b₀, b₁, hR, hK₀, hK₁, ?_, ?_⟩
  · apply eventually_forall_marks (U := U.1) (fun _ => K)
    intro z hz
    obtain ⟨_, _, _, _, H⟩ := move hz
    exact H.mono fun _ hn => hn.1
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply eventually_forall_marks (U := U.1) (fun _ => K)
    intro z hz
    obtain ⟨x, _, hx, hxQ, hm⟩ := move hz
    have hd := ((continuous_vertical s).continuousAt.tendsto.comp hx).dist hxQ
    rw [dist_self] at hd
    filter_upwards [hd.eventually_lt_const hε, hm] with n hn hmn
    change dist (vertical s (z n)) (returnMap (Specs.YeChenExp.Exp.f c) (chart n) (interior R) (t n) (z n)) < ε
    rwa [hmn.2]


private theorem basis_coordinates {U : FreeUltrafilter} {T : AddSubgroup (SignedTime U)}
    (basis : Module.Basis (Fin 2) ℤ T) {p q j : ℕ → ℕ} {t : T}
    (hp : signedOfNat U p = (basis 0 : SignedTime U))
    (hq : signedOfNat U q = (basis 1 : SignedTime U))
    (ht : signedOfNat U j = (t : SignedTime U)) (β : T →+ ℝ) :
    ∃ m k : ℤ, (∀ᶠ n in freeFilter U, (j n : ℤ) = m * (p n : ℤ) + k * (q n : ℤ)) ∧
      β t = (m : ℝ) * β (basis 0) + (k : ℝ) * β (basis 1) := by
  let m := basis.repr t 0
  let k := basis.repr t 1
  have h : m • basis 0 + k • basis 1 = t := by
    simpa only [Fin.sum_univ_two] using basis.sum_repr t
  refine ⟨m, k, ?_, ?_⟩
  · have h' := congrArg Subtype.val h
    change m • (basis 0 : SignedTime U) + k • (basis 1 : SignedTime U) = (t : SignedTime U) at h'
    rw [← hp, ← hq, ← ht] at h'
    apply Germ.coe_eq.mp
    exact h'.symm
  · rw [← h, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]

private theorem return_limit_moves_marks {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {J : Set ℝ} {A : Set ℂ} {P Q : ℂ → ℂ} {T : AddSubgroup (SignedTime U)}
    {β : T →+ ℝ} (hPQ : D12Complex.BiholomorphicPair (returnStrip J) A P Q)
    (htrans : ∀ t : T, EqOn (Q ∘ Aut.toPlaneMap (returnAutomorphism c U r A t) ∘ P)
      (vertical (β t)) (returnStrip J)) {t : T} {j : ℕ → ℕ} {H : Aut A}
    (ht : signedOfNat U j = (t : SignedTime U))
    (hH : PositiveReturnLimit c U r A (t : SignedTime U) H)
    {z : ℕ → ℂ} {x : ℂ} (hx : x ∈ returnStrip J) (hz : Tendsto z (freeFilter U) (𝓝 x)) :
    Tendsto (fun n => rescaledIterate c r j n (P (z n))) (freeFilter U)
      (𝓝 (P (vertical (β t) x))) := by
  have hAut := (returnAutomorphism_spec.mp (Or.inl hH)).2
  have he := htrans t
  rw [hAut] at he
  have he' := chart_limit_eq hPQ he hx
  have hLoc := (positiveReturnLimit_iff.mp (ht.symm ▸ hH)).2.2
  have htendsto := (hPQ.1.2 x hx).continuousAt.tendsto.comp hz
  simp only [Function.comp_apply] at he'
  rw [← he']
  exact moving_iterate_limit hPQ.2.1.1 (hPQ.2.2.1 hx)
    (fun w hw => ((Aut.biholomorphicPair hPQ.2.1.1 H).1.2 w hw).continuousAt.continuousWithinAt)
    hLoc htendsto

/-- Lemma 20.3, conditional on the return-time basis theorem and the
intermediate-iterate limit criterion. -/
theorem return_chart_overlap_conditional
    (returnBasis : Specs.YeChenExp.L201.return_time_basis_type)
    (intermediate : intermediateIterate_returnLimit_type) : return_chart_overlap_type := by
  classical
  intro c μ U r d a hdata A T hT J P Q β hJcases hPQ hβinj hβdense htrans
    basis p q hp hq hpg hqg ha hb _
  let f := Specs.YeChenExp.Exp.f c
  let chart (n : ℕ) (z : ℂ) := (r n : ℂ) * P z
  let total (n : ℕ) := p n + q n
  let α := β (basis 0)
  let γ := β (basis 1)
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  have hr := hdata.2.1
  have hc := hdata.1.1.1
  have hdpos := hdata.2.2.2.1
  have had := hdata.2.2.2.2.1
  have hr₀ (n : ℕ) : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr.1 n).ne'
  have hJo : IsOpen J := by
    rcases hJcases with rfl | rfl
    · exact isOpen_Ioo
    · exact isOpen_Ioi
  have hJord : OrdConnected J := by rcases hJcases with rfl | rfl <;> infer_instance
  have hJne : J.Nonempty := by
    rcases hJcases with rfl | rfl
    · exact nonempty_Ioo.mpr Real.pi_pos
    · exact ⟨1, by simp⟩
  obtain ⟨Hp, hHp⟩ := hp
  obtain ⟨Hq, hHq⟩ := hq
  have hpRet := positiveReturnLimit_iff.mp (hpg.symm ▸ hHp)
  have hqRet := positiveReturnLimit_iff.mp (hqg.symm ▸ hHq)
  have hppos := hpRet.1
  have hqpos := hqRet.1
  have hS : returnStrip J = {z : ℂ | 0 < z.re ∧ z.re < Real.pi} ∨
      returnStrip J = {z : ℂ | 0 < z.re} := by
    rcases hJcases with h | h
    · left
      exact congrArg returnStrip h
    · right
      exact congrArg returnStrip h
  obtain ⟨_, p₀, q₀, _, _, _, _, _, _, _, _, _, heff, hsmall₀⟩ :=
    returnBasis hdata T hT (returnStrip J) P Q β hS hPQ hβinj hβdense htrans
  have htotalO : (fun n => (total n : ℝ)) =O[freeFilter U]
      (fun n => ((p₀ n + q₀ n : ℕ) : ℝ)) :=
    (((heff p).mp hpRet.2.1).add ((heff q).mp hqRet.2.1)).congr_left
      (fun n => (Nat.cast_add (p n) (q n)).symm)
  have hsmall := htotalO.trans_isLittleO hsmall₀
  have hPcont : ContinuousOn P (returnStrip J) :=
    fun x hx => (hPQ.1.2 x hx).continuousAt.continuousWithinAt
  have hchartInj (n : ℕ) : InjOn (chart n) (returnStrip J) := fun _ hz _ hw h =>
    hPQ.2.2.2.2.1.injOn hz hw (mul_left_cancel₀ (hr₀ n) h)
  have move := @return_limit_moves_marks c U r J A P Q T β hPQ htrans
  have hpMove {z x} (hx : x ∈ returnStrip J) (hz : Tendsto z (freeFilter U) (𝓝 x)) :=
    move hpg hHp hx hz
  have hqMove {z x} (hx : x ∈ returnStrip J) (hz : Tendsto z (freeFilter U) (𝓝 x)) :=
    move hqg hHq hx hz
  refine ⟨fun z => (hasDerivAt_f c z).differentiableAt, ?_, hJo, hJne, hJord, ha,
    neg_pos.mpr hb, hppos.and hqpos, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have hconst : f =ᶠ[𝓝 (0 : ℂ)] (fun _ => f 0) := Eventually.of_forall fun z => h z 0
    have h₀ := ((hasDerivAt_f c 0).congr_of_eventuallyEq hconst.symm).unique
      (hasDerivAt_const (x := (0 : ℂ)) (c := f 0))
    exact f_ne_zero hc 0 h₀
  · intro a₀ a₁ b₀ b₁ hR
    exact Eventually.of_forall fun n => ⟨returnStrip J, hR,
      ⟨hPQ.1.1, fun z hz => (hPQ.1.2 z hz).const_mul _⟩, hchartInj n⟩
  · exact chart_return_converges hr.1 hJo hJord hJne hPQ hpMove
  · change ReturnConverges (freeFilter U) (returnStrip J) f chart q (-(-γ))
    rw [neg_neg]
    exact chart_return_converges hr.1 hJo hJord hJne hPQ hqMove
  intro K hK hKS
  have hPK : IsCompact (P '' K) := hK.image_of_continuousOn (hPcont.mono hKS)
  obtain ⟨_, _, hinit⟩ := initialIterates_compact_bounds hc hr hdpos had hPK
    (image_subset_iff.mpr fun x hx => hPQ.2.2.1 (hKS hx))
  have hdt : ∀ᶠ n in freeFilter U, total n ≤ d n := by
    filter_upwards [hsmall.def (c := 1) zero_lt_one] with n hn
    change ‖(total n : ℝ)‖ ≤ 1 * ‖(d n : ℝ)‖ at hn
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
    exact_mod_cast hn
  have htMove {z : ℕ → ℂ} {x : ℂ} (hx : x ∈ returnStrip J)
      (hz : Tendsto z (freeFilter U) (𝓝 x)) :
      Tendsto (fun n => rescaledIterate c r total n (P (z n))) (freeFilter U)
        (𝓝 (P (vertical γ (vertical α x)))) := by
    have h₁ := hpMove hx hz
    have h₃ := moving_iterate_limit hPQ.2.1.1 (hPQ.2.2.1 (vertical_mem hx α))
      (fun w hw => ((Aut.biholomorphicPair hPQ.2.1.1 Hq).1.2 w hw).continuousAt.continuousWithinAt)
      (positiveReturnLimit_iff.mp (hqg.symm ▸ hHq)).2.2 h₁
    have hAu := (returnAutomorphism_spec.mp (Or.inl hHq)).2
    have he : EqOn (Q ∘ Aut.toPlaneMap (returnAutomorphism c U r A ↑(basis 1)) ∘ P)
        (vertical γ) (returnStrip J) := htrans (basis 1)
    rw [hAu] at he
    have he' := chart_limit_eq hPQ he (vertical_mem hx α)
    simp only [Function.comp_apply] at he'
    rw [he'] at h₃
    refine h₃.congr' (Eventually.of_forall fun n => ?_)
    have hcomp := rescaledIterate_add c r q p n (hr.1 n).ne'
    have hcomm : (fun n => q n + p n) = total := funext fun n => Nat.add_comm _ _
    rw [hcomm] at hcomp
    exact (congrFun hcomp (P (z n))).symm
  have hbnd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ‖z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  obtain ⟨M, hM, hKM⟩ := hbnd
  obtain ⟨B, hB⟩ := exists_nat_gt ((α + (-γ) + 2 * (2 * M)) / min α (-γ))
  refine ⟨B, fun ε hε => ?_⟩
  let Good (n u v : ℕ) (Z W : ℂ) := ∃ m k : ℤ, m.natAbs + k.natAbs ≤ B ∧
    (v : ℤ) - (u : ℤ) = m * (p n : ℤ) + k * (q n : ℤ) ∧
    ‖Z - W - (((m : ℝ) * α - (k : ℝ) * (-γ) : ℝ) : ℂ) * Complex.I‖ < ε
  let Ordered (n : ℕ) : Set (ℕ × ℕ × ℂ × ℂ) :=
    {s | s.1 < s.2.1 ∧ s.2.1 < total n ∧ s.2.2.1 ∈ K ∧ s.2.2.2 ∈ K ∧
      f^[s.1] (chart n s.2.2.1) = f^[s.2.1] (chart n s.2.2.2)}
  have hord := eventually_forall_marks (U := U.1) Ordered
    (fun n s => Good n s.1 s.2.1 s.2.2.1 s.2.2.2) (by
      intro s hs
      let u n := (s n).1
      let v n := (s n).2.1
      let Z n := (s n).2.2.1
      let W n := (s n).2.2.2
      let j n := v n - u n
      obtain ⟨X, hX, hZ⟩ := compact_mark_limit hK (hs.mono fun _ h => h.2.2.1)
      obtain ⟨Y, hY, hW⟩ := compact_mark_limit hK (hs.mono fun _ h => h.2.2.2.1)
      have hXt := htMove (hKS hX) hZ
      have hYt := htMove (hKS hY) hW
      have hjpos : PositiveTime U j := hs.mono fun n h => Nat.sub_pos_of_lt h.1
      have hjO : (fun n => (j n : ℝ)) =O[freeFilter U] (fun n => (total n : ℝ)) := by
        refine (Asymptotics.isBigOWith_iff (c := 1)).mpr ?_ |>.isBigO
        filter_upwards [hs] with n hn
        rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (show j n ≤ total n from (Nat.sub_le ..).trans hn.2.1.le)
      have hj : j ∈ effectiveTimes c U r := (heff j).mpr (hjO.trans htotalO)
      -- Advance the meeting by total minus the earlier time.
      have hmeet :
          (fun n => rescaledIterate c r j n (rescaledIterate c r total n (P (W n))))
            =ᶠ[freeFilter U] (fun n => rescaledIterate c r total n (P (Z n))) := by
        filter_upwards [hs] with n hn
        have he := iterate_meeting_shift hn.1.le (hn.1.trans hn.2.1).le hn.2.2.2.2
        change rescaledIterate c r j n (rescaledIterate c r total n (P (W n))) =
          rescaledIterate c r total n (P (Z n))
        simp only [rescaledIterate]
        rw [mul_div_cancel₀ _ (hr₀ n)]
        exact congrArg (fun z : ℂ => z / (r n : ℂ)) he.symm
      have hhit := hXt.congr' hmeet.symm
      obtain ⟨H, hH⟩ := intermediate hdata hj
        (hPQ.2.2.1 (vertical_mem (vertical_mem (hKS hY) α) γ))
        (hPQ.2.2.1 (vertical_mem (vertical_mem (hKS hX) α) γ)) hYt hhit
      have hret : PositiveReturnLimit c U r A (signedOfNat U j) (H : Aut A) :=
        positiveReturnLimit_iff.mpr ⟨hjpos, hj, hH⟩
      have hmem : signedOfNat U j ∈ T := by
        change Specs.YeChenExp.LReturns.signedOfNat U j ∈ (T : Set (SignedTime U))
        rw [hT]
        exact (returnAutomorphism_spec.mp (Or.inl hret)).1
      let t : T := ⟨signedOfNat U j, hmem⟩
      obtain ⟨m, k, htime, hβ⟩ := basis_coordinates basis hpg hqg (t := t) rfl β
      have hAut := (returnAutomorphism_spec.mp (Or.inl hret)).2
      have he := htrans t
      change EqOn (Q ∘ Aut.toPlaneMap (returnAutomorphism c U r A (signedOfNat U j)) ∘ P)
        (vertical (β t)) (returnStrip J) at he
      rw [hAut] at he
      have hYi := vertical_mem (vertical_mem (hKS hY) α) γ
      have hXi := vertical_mem (vertical_mem (hKS hX) α) γ
      have hy' := moving_iterate_limit hPQ.2.1.1 (hPQ.2.2.1 hYi)
        (fun w hw => ((Aut.biholomorphicPair hPQ.2.1.1 (H : Aut A)).1.2 w hw).continuousAt.continuousWithinAt)
        hH hYt
      have hlimEq := chart_limit_eq hPQ he hYi
      simp only [Function.comp_apply] at hlimEq
      rw [hlimEq] at hy'
      have heq := tendsto_nhds_unique hhit hy'
      have heq' := hPQ.2.2.2.2.1.injOn hXi (vertical_mem hYi (β t)) heq
      have hdisp : X - Y = (β t : ℂ) * Complex.I := by
        dsimp [vertical] at heq'
        linear_combination heq'
      have hD : |(m : ℝ) * α - (k : ℝ) * (-γ)| ≤ 2 * M := by
        have hval : (m : ℝ) * α - (k : ℝ) * (-γ) = β t := by dsimp [α, γ]; linarith
        rw [hval, ← show (X - Y).im = β t by rw [hdisp]; simp [Complex.mul_im]]
        exact (Complex.abs_im_le_norm _).trans
          ((norm_sub_le _ _).trans (by linarith [hKM X hX, hKM Y hY]))
      have hmB : m.natAbs + k.natAbs ≤ B := by
        obtain ⟨n, hn, htn, hpn, hqn⟩ := (hs.and (htime.and (hppos.and hqpos))).exists
        have hjle : j n ≤ total n := (Nat.sub_le ..).trans hn.2.1.le
        have hcoef := small_coefficients (m := m) (k := k) ha (neg_pos.mpr hb)
          (Nat.cast_nonneg (α := ℝ) (p n)) (Nat.cast_nonneg (α := ℝ) (q n))
          (by exact_mod_cast (show 0 < p n + q n by omega))
          (j := (j n : ℝ))
          (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hjle)
          (by exact_mod_cast htn) hD
        exact_mod_cast (hcoef.trans hB.le)
      have hErr := (hZ.sub hW).sub (tendsto_const_nhds (x := ((((m : ℝ) * α -
        (k : ℝ) * (-γ) : ℝ) : ℂ) * Complex.I)))
      have hvβ : (m : ℝ) * α - (k : ℝ) * (-γ) = β t := by dsimp [α, γ]; linarith
      rw [hdisp, hvβ, sub_self] at hErr
      filter_upwards [hs, htime, (hErr.norm.eventually_lt_const (by simpa using hε))]
        with n hn htn hen
      exact ⟨m, k, hmB, (Int.ofNat_sub hn.1.le).symm.trans htn, hvβ.symm ▸ hen⟩)
  filter_upwards [hord, hdt, hinit] with n hordered hnd hn
  intro u v Z W hu hv hZ hW hmeet
  change Good n u v Z W
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hordered (u, v, Z, W) ⟨huv, hv, hZ, hW, hmeet⟩
  · have hinj := (hn u (hu.le.trans hnd)).1
    have hPW := hinj (mem_image_of_mem P hZ) (mem_image_of_mem P hW)
      (congrArg (fun z : ℂ => z / (r n : ℂ)) hmeet)
    have hZW := hPQ.2.2.2.2.1.injOn (hKS hZ) (hKS hW) hPW
    exact ⟨0, 0, by simp, by simp, by simpa [hZW] using hε⟩
  · obtain ⟨m, k, hmk, htime, herr⟩ := hordered (v, u, W, Z) ⟨hvu, hu, hW, hZ, hmeet.symm⟩
    refine ⟨-m, -k, by simpa using hmk, ?_, ?_⟩
    · linear_combination -htime
    · calc
        _ = ‖-(W - Z - (((m : ℝ) * α - (k : ℝ) * (-γ) : ℝ) : ℂ) * Complex.I)‖ := by
          congr 1
          push_cast
          ring
        _ < ε := (norm_neg _).trans_lt herr

end YeChenExp

theorem _root_.«YeChenExp».«return_chart_overlap» : _root_.«Specs».«YeChenExp».«L203».«return_chart_overlap_type» :=
  @_root_.«YeChenExp».«return_chart_overlap_conditional» (@_root_.«YeChenExp».«return_time_basis») (@_root_.«YeChenExp».«intermediateIterate_returnLimit»)
