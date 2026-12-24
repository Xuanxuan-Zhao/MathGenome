import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.GenCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.GenExp
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtGrowth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLagChange
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Metric Set Function Topology
open scoped Topology

namespace YeChenII

open GenCompactSpec
open private iterateHolomorphic affineFinite affineFinite_holomorphic affineFinite_embedding
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCriticalTargets
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_id identity_of_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private def returnRepresentative {d : ℕ} (f : Rat d) (U : ℕ → Set ℂ)
    (Y : ℕ → ℂ → S) (p : ℕ → ℕ) (n : ℕ) (z : ℂ) : ℂ :=
  LimitSpec.chartInverse (U n) (Y n) (ratIterate f (p n) (Y n z))

private def returnDomain {d : ℕ} (f : Rat d) (U : ℕ → Set ℂ)
    (Y : ℕ → ℂ → S) (p : ℕ → ℕ) (n : ℕ) : Set ℂ :=
  U n ∩ (ratIterate f (p n) ∘ Y n) ⁻¹' (Y n '' U n)

private theorem returnRepresentative_on {d : ℕ} {f : Rat d} {U : ℕ → Set ℂ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ} {n : ℕ} {z w : ℂ}
    (hi : InjOn (Y n) (U n)) (hw : w ∈ U n)
    (he : ratIterate f (p n) (Y n z) = Y n w) :
    returnRepresentative f U Y p n z = w := by
  unfold returnRepresentative
  rw [he]
  exact hi.leftInvOn_invFunOn hw

private theorem returnRepresentative_graph {l : Filter ℕ} {d : ℕ} {f : Rat d} {U : ℕ → Set ℂ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ}
    (h : LagReturnIdentity l f U Y p univ) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ n in l, ∀ z ∈ K, z ∈ U n ∧ returnRepresentative f U Y p n z ∈ U n ∧
      ratIterate f (p n) (Y n z) = Y n (returnRepresentative f U Y p n z) := by
  filter_upwards [h K hK (subset_univ _) 1 one_pos] with n hn
  intro z hz
  obtain ⟨hu, w, hw, he, _⟩ := hn z hz
  have him : ratIterate f (p n) (Y n z) ∈ Y n '' U n := ⟨w, hw, he.symm⟩
  exact ⟨hu, (surjOn_image _ _).mapsTo_invFunOn him,
    ((surjOn_image _ _).rightInvOn_invFunOn him).symm⟩

private theorem returnRepresentative_holomorphic {d : ℕ} (f : Rat d)
    {U : ℕ → Set ℂ} {Y : ℕ → ℂ → S} (p : ℕ → ℕ) {n : ℕ}
    (hy : GermSpec.Holomorphic (M := .plane) (N := .sphere) (U n) (Y n))
    (hi : InjOn (Y n) (U n)) :
    HolomorphicOn (returnDomain f U Y p n) (returnRepresentative f U Y p n) := by
  have hret := Germs.holomorphic_comp hy (iterateHolomorphic f (p n)) (mapsTo_univ _ _)
  have hinv := inverse_holomorphic hy hi
  have hret' := (Germs.holomorphic_iff _ _).mp hret
  have him := (Germs.holomorphic_iff _ _).mp hinv
  have hcont : ContinuousOn (ratIterate f (p n) ∘ Y n) (U n) :=
    fun z hz => (hret'.2 z hz).1.continuousWithinAt
  have ho : IsOpen (returnDomain f U Y p n) := hcont.isOpen_inter_preimage hret'.1 him.1
  have hr := Germs.holomorphic_comp
    (by
      apply (Germs.holomorphic_iff _ _).mpr
      exact ⟨ho, fun z hz => hret'.2 z hz.1⟩ :
      GermSpec.Holomorphic (M := .plane) (N := .sphere) (returnDomain f U Y p n)
        (ratIterate f (p n) ∘ Y n))
    hinv (fun _ hz => hz.2)
  exact hr

private theorem return_norm_bound {l : Filter ℕ} {d : ℕ} {f : Rat d} {U : ℕ → Set ℂ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ} {K : Set ℂ} {b : ℕ → ℝ}
    (hi : ∀ᶠ n in l, InjOn (Y n) (U n)) :
    LagReturnWithin l f U Y p K b →
      ∀ᶠ n in l, ∀ z ∈ K, ‖returnRepresentative f U Y p n z - z‖ ≤ b n := by
  intro h
  filter_upwards [hi, h] with n hin hn
  intro z hz
  obtain ⟨_, w, hw, he, hb⟩ := hn z hz
  rwa [returnRepresentative_on hin hw he]

private theorem return_bounded_iff {l : Filter ℕ} {d : ℕ} {f : Rat d} {U : ℕ → Set ℂ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ} {Ω : Set ℂ} {θ : ℕ → ℝ} (hθ : ∀ n, 0 < θ n)
    (hi : ∀ᶠ n in l, InjOn (Y n) (U n))
    (h : LagReturnIdentity l f U Y p univ) :
    LagReturnBounded l f U Y p Ω θ ↔
      ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ᶠ n in l,
        ∀ z ∈ K, ‖(returnRepresentative f U Y p n z - z) / (θ n : ℂ)‖ ≤ C := by
  have scale n z C : ‖(returnRepresentative f U Y p n z - z) / (θ n : ℂ)‖ ≤ C ↔
      ‖returnRepresentative f U Y p n z - z‖ ≤ C * θ n := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hθ n), div_le_iff₀ (hθ n)]
  constructor
  · intro hb K hK hsub
    obtain ⟨C, _, hC⟩ := hb K hK hsub
    exact ⟨C, (return_norm_bound hi hC).mono fun n hn z hz => (scale n z C).2 (hn z hz)⟩
  · intro hb K hK hsub
    obtain ⟨C, hC⟩ := hb K hK hsub
    refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    filter_upwards [hC, returnRepresentative_graph h hK] with n hn hg
    intro z hz
    obtain ⟨hu, hv, he⟩ := hg z hz
    exact ⟨hu, _, hv, he, (scale n z _).1 ((hn z hz).trans (le_max_right _ _))⟩

private theorem return_displacement_zero {l : Filter ℕ} {d : ℕ} {f : Rat d} {U : ℕ → Set ℂ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ}
    (hi : ∀ᶠ n in l, InjOn (Y n) (U n))
    (h : LagReturnIdentity l f U Y p univ) :
    LimitSpec.TendstoLocallyUniformlyOn l dist (returnDomain f U Y p)
      (fun n z => returnRepresentative f U Y p n z - z) univ (fun _ => 0) := by
  constructor
  · intro K hK _
    filter_upwards [returnRepresentative_graph h hK] with n hn z hz
    obtain ⟨hu, hv, he⟩ := hn z hz
    exact ⟨hu, _, hv, he.symm⟩
  · intro K hK _ ε hε
    filter_upwards [return_norm_bound hi (h K hK (subset_univ _) (ε / 2) (half_pos hε))]
      with n hn z hz
    simpa using (hn z hz).trans_lt (half_lt_self hε)

private theorem small_affine_no_joins {d : ℕ} {f : Rat d} {y s : ℕ → ℂ}
    {p φ : ℕ → ℕ} {z b : ℕ → ℂ} {R : ℝ}
    (hsep : NearDiagonalSeparation atTop f (fun _ => univ)
      (fun n u => sphereFinite (y n + s n * u)) p)
    (hφ : StrictMono φ) (hz : ∀ n, ‖z n‖ < R)
    (hb : Tendsto (fun n => ‖b n‖) atTop (𝓝 0)) :
    NoProperJoinsOnDisks atTop f (fun _ => univ)
      (fun n u => sphereFinite ((y (φ n) + s (φ n) * z n) + (s (φ n) * b n) * u)) (p ∘ φ) := by
  intro T
  obtain ⟨δ, hδ, hsep'⟩ := hsep (closedBall 0 (R + 1)) (isCompact_closedBall _ _)
  have hb' : ∀ᶠ n in atTop, ‖b n‖ < min 1 δ / (2 * (|T| + 1)) :=
    hb.eventually_lt_const (by positivity)
  filter_upwards [hφ.tendsto_atTop.eventually hsep', hb'] with n hn hbn
  intro i u v hu hv hj
  have hun : ‖u‖ ≤ T := mem_closedBall_zero_iff.mp hu
  have hvn : ‖v‖ ≤ T := mem_closedBall_zero_iff.mp hv
  have hprod : ‖b n‖ * (2 * (|T| + 1)) < min 1 δ :=
    (lt_div_iff₀ (by positivity)).mp hbn
  have hu' : ‖z n + b n * u‖ ≤ R + 1 := by
    calc
      _ ≤ ‖z n‖ + ‖b n‖ * ‖u‖ := by simpa only [norm_mul] using norm_add_le (z n) (b n * u)
      _ ≤ R + ‖b n‖ * (2 * (|T| + 1)) := by
        exact add_le_add (hz n).le (mul_le_mul_of_nonneg_left (by linarith [le_abs_self T, abs_nonneg T]) (norm_nonneg _))
      _ ≤ R + 1 := by linarith [hprod.trans_le (min_le_left 1 δ)]
  have hchart (w : ℂ) : sphereFinite (y (φ n) + s (φ n) * (z n + b n * w)) =
      sphereFinite (y (φ n) + s (φ n) * z n + s (φ n) * b n * w) := by
    congr 1
    ring
  have hjoin : ProperTimeJoins f univ (fun w => sphereFinite (y (φ n) + s (φ n) * w))
      (p (φ n)) i (z n + b n * u) (z n + b n * v) := by
    refine ⟨hj.1, mem_univ _, mem_univ _, ?_⟩
    simp only [hchart]
    exact hj.2.2.2
  have hh := hn i _ _ (mem_closedBall_zero_iff.mpr hu') hjoin
  have heq : z n + b n * v - (z n + b n * u) = b n * (v - u) := by ring
  rw [heq, norm_mul] at hh
  have hdiff : ‖v - u‖ ≤ 2 * (|T| + 1) := by
    linarith [norm_sub_le v u, le_abs_self T]
  exact (not_lt_of_ge hh) ((mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)).trans_lt
    (hprod.trans_le (min_le_right 1 δ)))

private theorem affine_propagation {d : ℕ} (f : Rat d) (y s : ℕ → ℂ) (p : ℕ → ℕ)
    (hf : AffineLagHypotheses f s p)
    (hsep : NearDiagonalSeparation atTop f (fun _ => univ)
      (fun n u => sphereFinite (y n + s n * u)) p)
    (hid : LagReturnIdentity atTop f (fun _ => univ)
      (fun n u => sphereFinite (y n + s n * u)) p univ) :
    propagatesDisplacementBounds f (fun _ => univ) (fun n u => sphereFinite (y n + s n * u)) p := by
  let U : ℕ → Set ℂ := fun _ => univ
  let Y n u := sphereFinite (y n + s n * u)
  let m := returnRepresentative f U Y p
  let D := returnDomain f U Y p
  let g n u := m n u - u
  have hj n : InjOn (Y n) (U n) := (affineFinite_embedding (y n) (s n) (hf.2.2.1 n)).injective.injOn
  have hi : ∀ᶠ n in atTop, InjOn (Y n) (U n) := Eventually.of_forall hj
  have hhol n : HolomorphicOn (D n) (g n) := by
    have h := returnRepresentative_holomorphic f p
      (affineFinite_holomorphic (K := id) ⟨isOpen_univ, fun _ _ => differentiableAt_id⟩ (y n) (s n)) (hj n)
    exact ⟨h.1, fun u hu => (h.2 u hu).sub differentiableAt_id⟩
  have hzero := return_displacement_zero hi hid
  intro θ hθ hθ₀ hloc
  by_contra hglobal
  obtain ⟨a, r, hr, hloc⟩ := hloc
  obtain ⟨R, φ, z, b, hR, hφ, hzb, hzlim, hconv, hstep⟩ :=
    exponentialRescaling D g θ (.of_forall fun n => ⟨(hhol n).1, hhol n⟩)
      hzero (.of_forall hθ) hθ₀ ⟨a, r, hr, (return_bounded_iff hθ hi hid).1 hloc⟩
      (fun h => hglobal ((return_bounded_iff hθ hi hid).2 h))
  have hb n : b n ≠ 0 := by
    obtain ⟨_, hz, hlt, _, he⟩ := hzb n
    rw [he]
    exact mul_ne_zero (by exact_mod_cast pow_ne_zero 2 (sub_ne_zero.mpr hlt.ne'))
      (div_ne_zero (norm_pos_iff.mp hz) (by exact_mod_cast hz.ne'))
  have hbn n : ‖b n‖ = (R - ‖z n‖)^2 := by
    obtain ⟨_, hp, hlt, _, he⟩ := hzb n
    rw [he, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_pos hp,
      div_self hp.ne', mul_one]
  have hblim : Tendsto (fun n => ‖b n‖) atTop (𝓝 0) := by
    simpa only [hbn, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_const_nhds (x := R)).sub hzlim).pow 2
  let q n := g (φ n) (z n) / b n
  let ε n := ‖q n‖
  let phase n := q n / (ε n : ℂ)
  have hε n : 0 < ε n :=
    norm_pos_iff.mpr (div_ne_zero (hzb n).2.2.2.1 (hb n))
  have hphase n : ‖phase n‖ = 1 := by
    change ‖q n / (ε n : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε n)]
    exact div_self (hε n).ne'
  obtain ⟨v, hv, ψ, hψ, hvlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (fun n => mem_sphere_zero_iff_norm.mpr (hphase n))
  let ys n := y (φ n) + s (φ n) * z n
  let ss n := s (φ n) * b n
  have hss n : ss n ≠ 0 := mul_ne_zero (hf.2.2.1 _) (hb n)
  let m' n u := (m (φ n) (z n + b n * u) - z n) / b n
  apply genExp atTop f (ys ∘ ψ) (ss ∘ ψ) (fun n => hss (ψ n))
    ((p ∘ φ) ∘ ψ) (ε ∘ ψ) v (m' ∘ ψ)
    ⟨hf.1, hf.2.1, fun n => hss (ψ n), fun n => hf.2.2.2 _⟩
    (fun T => hψ.tendsto_atTop.eventually
      (small_affine_no_joins hsep hφ (fun n => (hzb n).2.2.1) hblim T))
    (.of_forall fun n => hε (ψ n)) (hstep.comp hψ.tendsto_atTop)
    (mem_sphere_zero_iff_norm.mp hv)
  intro K hK δ hδ
  obtain ⟨B, hbound⟩ := hK.exists_bound_of_continuousOn
    (Complex.continuous_exp.continuousOn : ContinuousOn Complex.exp K)
  have hphaseclose := (Metric.tendsto_nhds.mp hvlim)
    (δ / (2 * (|B| + 1))) (by positivity)
  have hnear := hψ.tendsto_atTop.eventually (hconv.2 K hK (subset_univ _) (δ / 2) (half_pos hδ))
  have hdomain := hψ.tendsto_atTop.eventually (hconv.1 K hK (subset_univ _))
  filter_upwards [hphaseclose, hnear, hdomain] with n hp hn hd
  intro u hu
  let k := ψ n
  obtain ⟨w, hw, he⟩ := (hd hu).2
  have hret : ratIterate f (p (φ k)) (Y (φ k) (z k + b k * u)) =
      Y (φ k) (m (φ k) (z k + b k * u)) :=
    he.symm.trans (congrArg (Y (φ k)) (returnRepresentative_on (hj _) hw he.symm).symm)
  constructor
  · change (affineLagChart (ys k) (ss k) (hss k)).symm
      (ratIterate f (p (φ k)) (affineLagChart (ys k) (ss k) (hss k) (sphereFinite u))) =
        sphereFinite (m' k u)
    rw [Equiv.symm_apply_eq, affineLagChart_finite, affineLagChart_finite]
    have hsrc : ys k + ss k * u = y (φ k) + s (φ k) * (z k + b k * u) := by
      dsimp [ys, ss]
      ring
    have htgt : ys k + ss k * m' k u = y (φ k) + s (φ k) * m (φ k) (z k + b k * u) := by
      have hm : b k * m' k u = m (φ k) (z k + b k * u) - z k := by
        dsimp [m']
        field_simp [hb k]
      dsimp [ys, ss]
      rw [mul_assoc, hm]
      ring
    rw [hsrc, htgt]
    exact hret
  · let E := g (φ k) (z k + b k * u) / g (φ k) (z k)
    have hE : ‖E - Complex.exp u‖ < δ / 2 := by
      simpa only [dist_eq_norm] using hn u hu
    have hp' : ‖phase k - v‖ < δ / (2 * (|B| + 1)) := by
      simpa only [dist_eq_norm, Function.comp_apply, k] using hp
    have hex : m' k u - u - (ε k : ℂ) * v * Complex.exp u =
        (ε k : ℂ) * (phase k * (E - Complex.exp u) + (phase k - v) * Complex.exp u) := by
      have hdisp : m' k u - u = g (φ k) (z k + b k * u) / b k := by
        dsimp [m', g]
        field_simp [hb k]
        ring
      have hqE : q k * E = g (φ k) (z k + b k * u) / b k := by
        dsimp only [q, E]
        field_simp [hb k, (hzb k).2.2.2.1]
      have hscale : (ε k : ℂ) * phase k = q k := by
        dsimp only [phase]
        field_simp [show (ε k : ℂ) ≠ 0 by exact_mod_cast (hε k).ne']
      rw [hdisp, ← hqE, ← hscale]
      ring
    have hsecond : ‖phase k - v‖ * ‖Complex.exp u‖ ≤ δ / 2 := by
      calc
        _ ≤ ‖phase k - v‖ * (|B| + 1) := by
          gcongr
          linarith [hbound u hu, le_abs_self B]
        _ ≤ δ / 2 := by
          have hh := (lt_div_iff₀ (show 0 < 2 * (|B| + 1) by positivity)).mp hp'
          linarith
    change ‖m' k u - u - (ε k : ℂ) * v * Complex.exp u‖ ≤ δ * ε k
    rw [hex, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε k), mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ (hε k).le
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, hphase, one_mul]
    linarith


-- Compactness in the product of the fixed-disk Montel spaces gives one
-- compatible limit for the whole exhaustion.
private def CompactSelection (l k : Filter ℕ) (admissible : (ℕ → ℕ) → Prop) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {A : Set X}
    {x : ℕ → X}, IsCompact A → (∀ n, x n ∈ A) →
    ∃ L ∈ A, ∃ φ, admissible φ ∧ Tendsto φ k l ∧ Tendsto (x ∘ φ) k (𝓝 L)

private theorem ordinary_selection : CompactSelection atTop atTop StrictMono := by
  intro X _ _ A x hA hx
  obtain ⟨L, hL, φ, hφ, ht⟩ := hA.tendsto_subseq hx
  exact ⟨L, hL, φ, hφ, hφ.tendsto_atTop, ht⟩

private theorem ultrafilter_selection (u : Ultrafilter ℕ) :
    CompactSelection u.toFilter u.toFilter (fun φ => φ = id) := by
  intro X _ _ A x hA hx
  obtain ⟨L, hL, ht⟩ := hA.ultrafilter_le_nhds (u.map x)
    (le_principal_iff.mpr (show ∀ᶠ n in u.toFilter, x n ∈ A from .of_forall hx))
  exact ⟨L, hL, id, rfl, tendsto_id, ht⟩

private theorem montel_expanding {l k : Filter ℕ} [k.NeBot]
    {admissible : (ℕ → ℕ) → Prop} (select : CompactSelection l k admissible)
    {F : ℕ → ℂ → ℂ}
    (hh : ∀ j : ℕ, ∀ᶠ n in l, HolomorphicOn (ball 0 ((j : ℝ) + 1)) (F n))
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ B : ℝ, ∀ᶠ n in l, ∀ z ∈ K, ‖F n z‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (V : ℂ → ℂ), admissible φ ∧ Tendsto φ k l ∧ HolomorphicOn univ V ∧
      TendstoLocallyUniformlyOn (F ∘ φ) V k univ := by
  classical
  let O (j : ℕ) := ball (0 : ℂ) ((j : ℝ) + 1)
  have hO j : IsOpen (O j) := isOpen_ball
  have hbound j : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in l, ∀ z ∈ O j, ‖F n z‖ ≤ B := by
    obtain ⟨B, hB⟩ := hb _ (isCompact_closedBall (0 : ℂ) ((j : ℝ) + 1))
    exact ⟨max 0 B, le_max_left _ _, hB.mono fun n hn z hz =>
      (hn z (ball_subset_closedBall hz)).trans (le_max_right _ _)⟩
  choose B hB hBound using hbound
  let good j n := HolomorphicOn (O j) (F n) ∧ ∀ z ∈ O j, ‖F n z‖ ≤ B j
  let G j n : ℂ → ℂ := if good j n then F n else 0
  have hgood j : ∀ᶠ n in l, good j n := (hh j).and (hBound j)
  have hg j n : HolomorphicOn (O j) (G j n) := by
    by_cases h : good j n
    · simpa only [G, ite_eq_left h] using h.1
    · simpa only [G, ite_eq_right h] using
        (show HolomorphicOn (O j) 0 from ⟨hO j, fun _ _ => differentiableAt_const _⟩)
  have hGbound j n z (hz : z ∈ O j) : ‖G j n z‖ ≤ B j := by
    by_cases h : good j n
    · simpa only [G, ite_eq_left h] using h.2 z hz
    · simpa [G, h] using hB j
  have hcompact j := (D12Complex.Ch11.Montel.locallyBounded_iff_compactClosure
    (O j) (range (G j)) (hO j) (by rintro _ ⟨n, rfl⟩; exact hg j n)).mp
      (fun K _ hK => ⟨B j, hB j, by rintro _ ⟨n, rfl⟩ z hz; exact hGbound j n z (hK hz)⟩)
  choose metrics hmetric hcompact using hcompact
  let H j := D12Complex.Ch11.HolomorphicSpace (O j)
  let (j : ℕ) : MetricSpace (H j) := metrics j
  let family (j : ℕ) : Set (H j) :=
    D12Complex.Ch11.Montel.restrictedFamily (O j) (range (G j))
  have hrestr (j n : ℕ) : ∃ g : H j, ∀ z : O j, g.val z = G j n z :=
    D12Complex.Ch11.HolomorphicComplete.restriction (O j) (G j n) (hg j n)
  choose T hT using hrestr
  have hprod : IsCompact (pi univ (fun j => closure (family j))) :=
    isCompact_univ_pi hcompact
  obtain ⟨L, _, φ, hφ, hφt, hlim⟩ := select (x := fun n j => T j n) hprod
    (fun n j _ => subset_closure ⟨G j n, mem_range_self n, hT j n⟩)
  let Vj j := D12Complex.Ch11.extendFromOpen (O j) (L j).val
  have hlimj j : TendstoLocallyUniformlyOn (F ∘ φ) (Vj j) k (O j) := by
    have bridge :
        Tendsto (fun n => T j (φ n)) k (𝓝 (L j)) ↔
          TendstoLocallyUniformlyOn
            (fun n => D12Complex.Ch11.extendFromOpen (O j) (T j (φ n)).val) (Vj j) k (O j) := by
      let : LocallyCompactSpace (O j) := (hO j).locallyCompactSpace
      rw [tendsto_iff_dist_tendsto_zero]
      simp_rw [hmetric j]
      rw [← D12Complex.Ch11.CompactOpenMetric.topology (O j) (hO j) ℕ k
        (fun n => (T j (φ n)).val) (L j).val,
        ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
        tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
      simp only [Vj, Function.comp_def, D12Complex.Ch11.HolomorphicComplete.extendFromOpen_apply]
    have hs := bridge.mp (tendsto_pi_nhds.mp hlim j)
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (hO j)] at hs ⊢
    intro K hKO hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hs K hKO hK) ε hε,
      hφt.eventually (hgood j)] with n hn hgn
    intro z hz
    simpa [Vj, D12Complex.Ch11.extendFromOpen, hKO hz, hT, G, hgn, Function.comp_def] using hn z hz
  have cover (z : ℂ) : ∃ j : ℕ, z ∈ O j := by
    obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
    exact ⟨j, mem_ball_zero_iff.mpr (by linarith)⟩
  let V z := Vj (cover z).choose z
  have heq j : EqOn V (Vj j) (O j) := by
    intro z hz
    exact tendsto_nhds_unique ((hlimj _).tendsto_at (cover z).choose_spec) ((hlimj j).tendsto_at hz)
  refine ⟨φ, V, hφ, hφt, ⟨isOpen_univ, ?_⟩, ?_⟩
  · intro z _
    obtain ⟨j, hz⟩ := cover z
    have he : ∀ᶠ w in 𝓝 z, w ∈ O j := (hO j).mem_nhds hz
    exact ((L j).property.2 z hz).congr_of_eventuallyEq
      (he.mono fun w hw => heq j hw)
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨j, hj⟩ := exists_nat_gt R
    have hs : K ⊆ O j := hR.trans (closedBall_subset_ball (by linarith))
    exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact (hO j)).mp
      ((hlimj j).congr_right (heq j).symm)) K hs hK

open private rat_identity from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps

private theorem iterate_nonidentity {d : ℕ} (f : Rat d) (hd : 2 ≤ d) {p : ℕ}
    (hp : 1 ≤ p) : ratIterate f p ≠ id := by
  intro h
  obtain ⟨r, hr⟩ := rat_iterate f p
  obtain ⟨i, hi⟩ := rat_identity
  have he := rat_degree_unique r i (hr.trans (h.trans hi.symm))
  exact (one_lt_pow₀ (show 1 < d by omega) (show p ≠ 0 by omega)).ne' he

private theorem normalized_return_of_selection {l k : Filter ℕ} [k.NeBot]
    {admissible : (ℕ → ℕ) → Prop} (select : CompactSelection l k admissible) {d : ℕ} {f : Rat d} {U : ℕ → Set ℂ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ} (hd : 2 ≤ d) (hp : ∀ n, 1 ≤ p n)
    (hY : ∀ᶠ n in l, GermSpec.Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) ∧
      InjOn (Y n) (U n))
    (hid : LagReturnIdentity l f U Y p univ)
    (hprop : propagatesDisplacementBoundsAlong l f U Y p) :
    ∀ (a : ℂ) (r : ℝ), 0 < r →
      ∃ (m : ℕ → ℂ → ℂ) (θ : ℕ → ℝ) (φ : ℕ → ℕ) (V : ℂ → ℂ),
        (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l,
          ∀ z ∈ K, z ∈ U n ∧ m n z ∈ U n ∧
            ratIterate f (p n) (Y n z) = Y n (m n z)) ∧
        (∀ n, 0 < θ n) ∧ Tendsto θ l (𝓝 0) ∧
        (∀ᶠ n in l, IsGreatest ((fun z => ‖m n z - z‖) '' closedBall a r) (θ n)) ∧
        admissible φ ∧ HolomorphicOn univ V ∧ V ≠ 0 ∧
        LimitSpec.TendstoLocallyUniformlyOn k dist (fun n => U (φ n))
          (fun n z => (m (φ n) z - z) / (θ (φ n) : ℂ)) univ V := by
  classical
  intro a r hr
  let m := returnRepresentative f U Y p
  let K := closedBall a r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hi := hY.mono fun _ hn => hn.2
  have hzero := return_displacement_zero hi hid
  have hmax : ∀ᶠ n in l, ∃ t > (0 : ℝ), IsGreatest ((fun z => ‖m n z - z‖) '' K) t := by
    filter_upwards [hY, hzero.1 K hK (subset_univ K), returnRepresentative_graph hid hK]
      with n hn hD hgraph
    have hmn := returnRepresentative_holomorphic f p hn.1 hn.2
    have hmcont : ContinuousOn (m n) K :=
      fun z hz => (hmn.2 z (hD hz)).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun z => ‖m n z - z‖) K :=
      (hmcont.sub continuous_id.continuousOn).norm
    obtain ⟨x, hx, htop⟩ := hK.exists_isMaxOn ⟨a, mem_closedBall_self hr.le⟩ hc
    refine ⟨_, ?_, ⟨⟨x, hx, rfl⟩, ?_⟩⟩
    · by_contra! hz
      have hfix (z : ℂ) (hzK : z ∈ K) : ratIterate f (p n) (Y n z) = Y n z := by
        have he := norm_le_zero_iff.mp ((htop hzK).trans hz)
        exact (hgraph z hzK).2.2.trans (congrArg (Y n) (sub_eq_zero.mp he))
      have hsub : ball a r ⊆ U n := fun z hz => (hD (ball_subset_closedBall hz)).1
      have hyball : GermSpec.Holomorphic (M := .plane) (N := .sphere) (ball a r) (Y n) := by
        apply (Germs.holomorphic_iff _ _).mpr
        exact ⟨isOpen_ball, fun z hz => ((Germs.holomorphic_iff _ _).mp hn.1).2 z (hsub hz)⟩
      have hinv := inverse_holomorphic hyball (hn.2.mono hsub)
      have hopen := ((Germs.holomorphic_iff _ _).mp hinv).1
      have hnear : ∀ᶠ w in 𝓝 (Y n a), w ∈ Y n '' ball a r :=
        hopen.mem_nhds (mem_image_of_mem _ (mem_ball_self hr))
      have he : ratIterate f (p n) =ᶠ[𝓝 (Y n a)] id :=
        hnear.mono
          (by rintro _ ⟨z, hz, rfl⟩; exact hfix z (ball_subset_closedBall hz))
      exact iterate_nonidentity f hd (hp n) (funext fun w =>
        identity_of_germ (iterateHolomorphic f (p n)) holomorphic_id isPreconnected_univ
          Subset.rfl (mem_univ (Y n a)) he (mem_univ w))
    · rintro _ ⟨z, hz, rfl⟩
      exact htop hz
  have htChoice n : ∃ t > (0 : ℝ), (∃ t' > (0 : ℝ),
      IsGreatest ((fun z => ‖m n z - z‖) '' K) t') →
      IsGreatest ((fun z => ‖m n z - z‖) '' K) t := by
    by_cases h : ∃ t > (0 : ℝ), IsGreatest ((fun z => ‖m n z - z‖) '' K) t
    · obtain ⟨t, ht, ht'⟩ := h
      exact ⟨t, ht, fun _ => ht'⟩
    · exact ⟨1, one_pos, fun h' => (h h').elim⟩
  choose θ hθ ht using htChoice
  have htop : ∀ᶠ n in l, IsGreatest ((fun z => ‖m n z - z‖) '' K) (θ n) :=
    hmax.mono fun n hn => ht n hn
  have hθlim : Tendsto θ l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [htop, hzero.2 K hK (subset_univ K) ε hε] with n hn hclose
    obtain ⟨x, hx, he⟩ := hn.1
    simpa [Real.dist_eq, abs_of_pos (hθ n), ← he, dist_eq_norm] using hclose x hx
  have hloc : LagReturnBounded l f U Y p (ball a r) θ := by
    intro L _ hL
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [htop, returnRepresentative_graph hid hK] with n hn hg
    intro z hz
    have hzK : z ∈ K := ball_subset_closedBall (hL hz)
    obtain ⟨hu, hv, he⟩ := hg z hzK
    exact ⟨hu, _, hv, he, by simpa only [one_mul] using hn.2 (mem_image_of_mem _ hzK)⟩
  let F n z := (m n z - z) / (θ n : ℂ)
  have hb := (return_bounded_iff hθ hi hid).mp (hprop θ hθ hθlim ⟨a, r, hr, hloc⟩)
  have hh (j : ℕ) : ∀ᶠ n in l, HolomorphicOn (ball 0 ((j : ℝ) + 1)) (F n) := by
    filter_upwards [hY, hzero.1 _ (isCompact_closedBall (0 : ℂ) ((j : ℝ) + 1)) (subset_univ _)]
      with n hn hD
    exact ⟨isOpen_ball, fun z hz =>
      (((returnRepresentative_holomorphic f p hn.1 hn.2).2 z
        (hD (ball_subset_closedBall hz))).sub differentiableAt_id).div_const _⟩
  obtain ⟨φ, V, hφ, hφt, hV, hlim⟩ := montel_expanding select hh
    (fun L hL => hb L hL (subset_univ L))
  have hnonzero : V ≠ 0 := by
    intro h
    have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
      hlim K (subset_univ _) hK
    obtain ⟨n, hn, hsmall⟩ :=
      ((hφt.eventually htop).and
        (Metric.tendstoUniformlyOn_iff.mp hconv (1 / 2) (by norm_num))).exists
    obtain ⟨x, hx, he⟩ := hn.1
    have hs := hsmall x hx
    change dist (V x) (F (φ n) x) < 1 / 2 at hs
    rw [dist_comm] at hs
    rw [h] at hs
    change ‖m (φ n) x - x‖ = θ (φ n) at he
    have hnrm : ‖F (φ n) x‖ = 1 := by
      dsimp [F]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hθ _), he, div_self (hθ _).ne']
    simp only [Pi.zero_apply, dist_zero_right, hnrm] at hs
    norm_num at hs
  refine ⟨m, θ, φ, V, fun L hL => returnRepresentative_graph hid hL, hθ, hθlim,
    htop, hφ, hV, hnonzero, ?_⟩
  exact ⟨fun L hL _ => hφt.eventually
      ((returnRepresentative_graph hid hL).mono fun n hn z hz => (hn z hz).1),
    fun L hL hsub ε hε => (Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hlim L hsub hL) ε hε).mono
        fun n hn z hz => by simpa only [dist_comm (V z), Function.comp_apply, F] using hn z hz⟩

private theorem normalized_return {d : ℕ} {f : Rat d} {U : ℕ → Set ℂ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ} (hd : 2 ≤ d) (hp : ∀ n, 1 ≤ p n)
    (hY : ∀ᶠ n in atTop, GermSpec.Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) ∧
      InjOn (Y n) (U n))
    (hid : LagReturnIdentity atTop f U Y p univ)
    (hprop : propagatesDisplacementBounds f U Y p) :
    normalizedDisplacementLimit f U Y p :=
  normalized_return_of_selection ordinary_selection hd hp hY hid hprop

private theorem normalized_return_ultrafilter (u : Ultrafilter ℕ)
    {d : ℕ} {f : Rat d} {U : ℕ → Set ℂ}
    {Y : ℕ → ℂ → S} {p : ℕ → ℕ} (hd : 2 ≤ d) (hp : ∀ n, 1 ≤ p n)
    (hY : ∀ᶠ n in u.toFilter, GermSpec.Holomorphic (M := .plane) (N := .sphere) (U n) (Y n) ∧
      InjOn (Y n) (U n))
    (hid : LagReturnIdentity u.toFilter f U Y p univ)
    (hprop : propagatesDisplacementBoundsAlong u.toFilter f U Y p) :
    normalizedDisplacementLimitAlong u.toFilter f U Y p := by
  intro a r hr
  obtain ⟨m, θ, φ, V, hgraph, hθ, hzero, hmax, rfl, hV, hne, hlim⟩ :=
    normalized_return_of_selection (ultrafilter_selection u) hd hp hY hid hprop a r hr
  exact ⟨m, θ, V, hgraph, hθ, hzero, hmax, hV, hne, hlim⟩

theorem genCompactAffine : genCompactAffine_type := by
  intro d f y s p hf
  dsimp only
  intro hsep hid
  have hprop := affine_propagation f y s p hf hsep hid
  refine ⟨hprop, normalized_return hf.1 hf.2.2.2 (.of_forall fun n => ?_) hid hprop⟩
  exact ⟨affineFinite_holomorphic (K := id)
      ⟨isOpen_univ, fun _ _ => differentiableAt_id⟩ (y n) (s n),
    (affineFinite_embedding (y n) (s n) (hf.2.2.1 n)).injective.injOn⟩

private theorem transition_propagation {l : Filter ℕ} [l.NeBot]
    {d : ℕ} (f : Rat d) (y s : ℕ → ℂ) (p : ℕ → ℕ)
    (hf : AffineLagHypotheses f s p) (U : ℕ → Set ℂ) (C : ℕ → ℂ → ℂ)
    (hC : LagTransitionToId l U C)
    (affine : NearDiagonalSeparation l f (fun _ => univ) (fun n z => sphereFinite (y n + s n * z)) p →
      LagReturnIdentity l f (fun _ => univ) (fun n z => sphereFinite (y n + s n * z)) p univ →
      propagatesDisplacementBoundsAlong l f (fun _ => univ) (fun n z => sphereFinite (y n + s n * z)) p)
    (hsep : NearDiagonalSeparation l f U (fun n z => sphereFinite (y n + s n * C n z)) p)
    (hid : LagReturnIdentity l f U (fun n z => sphereFinite (y n + s n * C n z)) p univ) :
    propagatesDisplacementBoundsAlong l f U (fun n z => sphereFinite (y n + s n * C n z)) p := by
  obtain ⟨hsep', hchart⟩ := lagChangeOfCharts f y s p hf U C hC
  have hprop := affine (hsep'.mp hsep) ((hchart univ isOpen_univ).1.mp hid)
  rintro θ hθ hθlim ⟨a, r, hr, h⟩
  apply ((hchart univ isOpen_univ).2 θ hθ hθlim).mpr
  exact hprop θ hθ hθlim
    ⟨a, r, hr, ((hchart (ball a r) isOpen_ball).2 θ hθ hθlim).mp h⟩

private theorem univalent_propagation {l : Filter ℕ} [l.NeBot]
    {d : ℕ} (f : Rat d) (p : ℕ → ℕ)
    (hd : 2 ≤ d) (hc : sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    (hp : ∀ n, 1 ≤ p n) (R : ℕ → ℝ) (Z : ℕ → ℂ → ℂ)
    (hR : Tendsto R l atTop) (hZ : ∀ᶠ n in l, UnivalentOn (ball 0 (R n)) (Z n))
    (affine : ∀ (y s : ℕ → ℂ), AffineLagHypotheses f s p →
      NearDiagonalSeparation l f (fun _ => univ) (fun n z => sphereFinite (y n + s n * z)) p →
      LagReturnIdentity l f (fun _ => univ) (fun n z => sphereFinite (y n + s n * z)) p univ →
      propagatesDisplacementBoundsAlong l f (fun _ => univ) (fun n z => sphereFinite (y n + s n * z)) p) :
    let U := fun n => ball (0 : ℂ) (R n)
    let Y := fun n z => sphereFinite (Z n z)
    NearDiagonalSeparation l f U Y p → LagReturnIdentity l f U Y p univ →
    propagatesDisplacementBoundsAlong l f U Y p := by
  classical
  dsimp only
  intro hsep hid
  let U n := ball (0 : ℂ) (R n)
  let Y n z := sphereFinite (Z n z)
  let y n := Z n 0
  let s n := if deriv (Z n) 0 = 0 then 1 else deriv (Z n) 0
  let C n z := (Z n z - y n) / deriv (Z n) 0
  have hs n : s n ≠ 0 := by
    by_cases h : deriv (Z n) 0 = 0 <;> simp [s, h]
  obtain ⟨hs', hC⟩ := lagTransitionOfUnivalent R Z hR hZ
  have he : ∀ᶠ n in l, ∀ z, sphereFinite (y n + s n * C n z) = Y n z := by
    filter_upwards [hs'] with n hn z
    congr 1
    simp only [s, ite_eq_right hn, C]
    field_simp
    ring
  have hsep' : NearDiagonalSeparation l f U (fun n z => sphereFinite (y n + s n * C n z)) p := by
    intro K hK
    obtain ⟨δ, hδ, h⟩ := hsep K hK
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [he, h] with n hen hn
    intro i u v hu hj
    exact hn i u v hu ⟨hj.1, hj.2.1, hj.2.2.1, by simpa only [hen] using hj.2.2.2⟩
  have hid' : LagReturnIdentity l f U (fun n z => sphereFinite (y n + s n * C n z)) p univ := by
    intro K hK hKU ε hε
    filter_upwards [he, hid K hK hKU ε hε] with n hen hn
    intro z hz
    obtain ⟨hu, w, hw, hw', hd⟩ := hn z hz
    exact ⟨hu, w, hw, by simpa only [hen] using hw', hd⟩
  have hprop' := transition_propagation f y s p ⟨hd, hc, hs, hp⟩ U C hC
    (affine y s ⟨hd, hc, hs, hp⟩) hsep' hid'
  show propagatesDisplacementBoundsAlong l f U Y p
  intro θ hθ hθlim hloc
  have hiff (Ω : Set ℂ) : LagReturnBounded l f U Y p Ω θ ↔
      LagReturnBounded l f U (fun n z => sphereFinite (y n + s n * C n z)) p Ω θ := by
    constructor <;> intro H K hK hsub <;>
      obtain ⟨B, hB, hb⟩ := H K hK hsub <;> refine ⟨B, hB, ?_⟩ <;>
      filter_upwards [he, hb] with n hen hbn
    · intro z hz
      obtain ⟨hu, w, hw, hw', hd⟩ := hbn z hz
      exact ⟨hu, w, hw, by simpa only [hen] using hw', hd⟩
    · intro z hz
      obtain ⟨hu, w, hw, hw', hd⟩ := hbn z hz
      exact ⟨hu, w, hw, by simpa only [hen] using hw', hd⟩
  obtain ⟨a, r, hr, h⟩ := hloc
  exact (hiff univ).mpr (hprop' θ hθ hθlim ⟨a, r, hr, (hiff _).mp h⟩)

theorem genCompactTransition : genCompactTransition_type := by
  intro d f y s p hf U C hC
  dsimp only
  intro hsep hid
  have hprop := transition_propagation f y s p hf U C hC (affine_propagation f y s p hf) hsep hid
  exact ⟨hprop, normalized_return hf.1 hf.2.2.2
    (hC.1.mono fun n hn =>
      ⟨affineFinite_holomorphic hn.1 (y n) (s n),
        (affineFinite_embedding (y n) (s n) (hf.2.2.1 n)).injective.comp_injOn hn.2⟩)
    hid hprop⟩

theorem genCompactUnivalent : genCompactUnivalent_type := by
  intro d f p hd hc hp R Z hR hZ
  dsimp only
  intro hsep hid
  have hprop := univalent_propagation f p hd hc hp R Z hR hZ
    (fun y s hf => affine_propagation f y s p hf) hsep hid
  exact ⟨hprop, normalized_return hd hp
    (hZ.mono fun n hn => ⟨by simpa only [affineFinite, Function.comp_def, one_mul, zero_add] using
      affineFinite_holomorphic hn.1 0 1,
      fun _ hz _ hw h => hn.2 hz hw (OnePoint.coe_injective h)⟩) hid hprop⟩

private theorem affine_propagation_ultrafilter (u : LimitSpec.FreeUltrafilter)
    {d : ℕ} (f : Rat d) (y s : ℕ → ℂ) (p : ℕ → ℕ)
    (hf : AffineLagHypotheses f s p)
    (hsep : NearDiagonalSeparation (LimitSpec.freeFilter u) f (fun _ => univ)
      (fun n z => sphereFinite (y n + s n * z)) p)
    (hid : LagReturnIdentity (LimitSpec.freeFilter u) f (fun _ => univ)
      (fun n z => sphereFinite (y n + s n * z)) p univ) :
    propagatesDisplacementBoundsAlong (LimitSpec.freeFilter u) f (fun _ => univ)
      (fun n z => sphereFinite (y n + s n * z)) p := by
  classical
  intro θ hθ hθlim
  rintro ⟨a, r, hr, hloc⟩ K hK _
  by_contra! hfail
  let X n z := sphereFinite (y n + s n * z)
  let A (j : ℕ) := closedBall (0 : ℂ) ((j : ℝ) + 1)
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  obtain ⟨D, _, hD, hDcofinal⟩ := cofinalCompactExhaustion (ball a r) isOpen_ball
  have hε j : 0 < ε j := by dsimp [ε]; positivity
  choose δ hδ hsep' using fun j : ℕ => hsep (A j) (isCompact_closedBall _ _)
  choose B hB hloc' using fun j : ℕ =>
    hloc (D j) (hD j).1 (hD j).2
  let Test (j n : ℕ) :=
    (∀ i z w, z ∈ A j → ProperTimeJoins f univ (X n) (p n) i z w → δ j ≤ ‖w - z‖) ∧
    (∀ z ∈ A j, z ∈ (univ : Set ℂ) ∧ ∃ w ∈ (univ : Set ℂ),
      ratIterate f (p n) (X n z) = X n w ∧ ‖w - z‖ ≤ ε j) ∧
    (∀ z ∈ D j, z ∈ (univ : Set ℂ) ∧ ∃ w ∈ (univ : Set ℂ),
      ratIterate f (p n) (X n z) = X n w ∧ ‖w - z‖ ≤ B j * θ n) ∧
    dist (θ n) 0 < ε j
  have htest j : ∀ᶠ n in (LimitSpec.freeFilter u), Test j n :=
    (hsep' j).and ((hid _ (isCompact_closedBall _ _) (subset_univ _) _ (hε j)).and
      ((hloc' j).and (Metric.tendsto_nhds.mp hθlim _ (hε j))))
  let Fits (j n : ℕ) :=
    ∀ z ∈ K, z ∈ (univ : Set ℂ) ∧ ∃ w ∈ (univ : Set ℂ),
      ratIterate f (p n) (X n z) = X n w ∧ ‖w - z‖ ≤ ((j : ℝ) + 1) * θ n
  have hbad j : ∀ᶠ n in (LimitSpec.freeFilter u), ¬ Fits j n :=
    Ultrafilter.eventually_not.mpr (hfail ((j : ℝ) + 1) (by positivity))
  -- At depth n, keep the first n + 1 tests and a violation of the nth bound.
  obtain ⟨φ, _, hφ⟩ := subsequenceTests u (fun j n => Test j n ∧ ¬ Fits j n)
    (fun j => (htest j).and (hbad j))
  have hpasses j : ∀ᶠ n in atTop, Test j (φ n) :=
    (eventually_ge_atTop j).mono fun n hn => (hφ n j hn).1
  have cover (L : Set ℂ) (hL : IsCompact L) : ∃ j₀, ∀ j ≥ j₀, L ⊆ A j := by
    obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt R
    refine ⟨j₀, fun j hj => hR.trans (closedBall_subset_closedBall ?_)⟩
    have hcast : (j₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hsφ : NearDiagonalSeparation atTop f (fun _ => univ) (X ∘ φ) (p ∘ φ) := by
    intro L hL
    obtain ⟨j, hj⟩ := cover L hL
    exact ⟨δ j, hδ j, (hpasses j).mono fun n hn i z w hz hw =>
      hn.1 i z w (hj j le_rfl hz) hw⟩
  have hiφ : LagReturnIdentity atTop f (fun _ => univ) (X ∘ φ) (p ∘ φ) univ := by
    intro L hL _ e he
    obtain ⟨j₀, hj₀⟩ := cover L hL
    obtain ⟨j₁, hj₁⟩ := exists_nat_one_div_lt he
    let j := max j₀ j₁
    have he' : ε j ≤ e := by
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hj₁.le
      exact add_le_add_left (Nat.cast_le.mpr (le_max_right j₀ j₁)) 1
    filter_upwards [hpasses j] with n hn z hz
    obtain ⟨hzU, w, hw, hret, hd⟩ := hn.2.1 z (hj₀ j (le_max_left _ _) hz)
    exact ⟨hzU, w, hw, hret, hd.trans he'⟩
  have hθφ : Tendsto (θ ∘ φ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt he
    exact (hpasses j).mono fun n hn => hn.2.2.2.trans hj
  have hlφ : LagReturnBounded atTop f (fun _ => univ) (X ∘ φ) (p ∘ φ) (ball a r) (θ ∘ φ) := by
    intro L hL hsub
    obtain ⟨j, hj⟩ := hDcofinal L hL hsub
    exact ⟨B j, hB j, (hpasses j).mono fun n hn z hz => hn.2.2.1 z (hj hz)⟩
  obtain ⟨C, _, hC⟩ := affine_propagation f (y ∘ φ) (s ∘ φ) (p ∘ φ)
    ⟨hf.1, hf.2.1, fun n => hf.2.2.1 (φ n), fun n => hf.2.2.2 (φ n)⟩ hsφ hiφ
    (θ ∘ φ) (fun n => hθ (φ n)) hθφ ⟨a, r, hr, hlφ⟩ K hK (subset_univ _)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  obtain ⟨n, hn, hnC⟩ := ((eventually_ge_atTop k).and hC).exists
  apply (hφ n n le_rfl).2
  intro z hz
  obtain ⟨hzU, w, hw, hret, hd⟩ := hnC z hz
  have hcast : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  exact ⟨hzU, w, hw, hret, hd.trans (mul_le_mul_of_nonneg_right (by linarith) (hθ _).le)⟩

theorem genCompactAffineAlong : genCompactAffineAlong_type := by
  intro u
  dsimp only
  intro d f y s p hf hsep hid
  have hprop := affine_propagation_ultrafilter u f y s p hf hsep hid
  refine ⟨hprop, normalized_return_ultrafilter u.val hf.1 hf.2.2.2 (.of_forall fun n => ?_) hid hprop⟩
  exact ⟨affineFinite_holomorphic (K := id)
      ⟨isOpen_univ, fun _ _ => differentiableAt_id⟩ (y n) (s n),
    (affineFinite_embedding (y n) (s n) (hf.2.2.1 n)).injective.injOn⟩

theorem genCompactTransitionAlong : genCompactTransitionAlong_type := by
  intro u
  dsimp only
  have : (LimitSpec.freeFilter u).NeBot := inferInstanceAs u.val.toFilter.NeBot
  intro d f y s p hf U C hC hsep hid
  have hprop := transition_propagation f y s p hf U C hC
    (affine_propagation_ultrafilter u f y s p hf) hsep hid
  exact ⟨hprop, normalized_return_ultrafilter u.val hf.1 hf.2.2.2
    (hC.1.mono fun n hn =>
      ⟨affineFinite_holomorphic hn.1 (y n) (s n),
        (affineFinite_embedding (y n) (s n) (hf.2.2.1 n)).injective.comp_injOn hn.2⟩)
    hid hprop⟩

theorem genCompactUnivalentAlong : genCompactUnivalentAlong_type := by
  intro u
  dsimp only
  have : (LimitSpec.freeFilter u).NeBot := inferInstanceAs u.val.toFilter.NeBot
  intro d f p hd hc hp R Z hR hZ hsep hid
  have hprop := univalent_propagation f p hd hc hp R Z hR hZ
    (fun y s hf => affine_propagation_ultrafilter u f y s p hf) hsep hid
  exact ⟨hprop, normalized_return_ultrafilter u.val hd hp
    (hZ.mono fun n hn => ⟨by simpa only [affineFinite, Function.comp_def, one_mul, zero_add] using
      affineFinite_holomorphic hn.1 0 1,
      fun _ hz _ hw h => hn.2 hz hw (OnePoint.coe_injective h)⟩) hid hprop⟩

end YeChenII
