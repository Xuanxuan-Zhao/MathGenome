import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveScales
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndTwo
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrGlue
import Mathlib.Analysis.Real.Sqrt

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndAll
open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec MarkSpec
open HiActiveDefsSpec HiTwoDefsSpec TrDefWitnessSpec LimitSpec AngularSpec

private theorem exists_uniform_positive_lower_bound {X : Type*} {C : Set X}
    (hC : C.Finite) (r : X → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ε ≤ r x := by
  classical
  induction C, hC using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a C ha hC ih =>
    obtain ⟨ε, hε, hbound⟩ := ih
    refine ⟨min (r a) ε, lt_min (hr a) hε, ?_⟩
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hbound x hx)

private theorem weakWitness_between_levels {d : ℕ} {f : Rat d} {xStar p : S}
    {B c s : ℝ} {r : ℕ → ℝ} {N : ℕ} (hB : 8 ≤ B) (hc : 0 < c)
    (hs : 0 < s) (hsN : s ≤ r N) (hsmall : ∃ j, r (N + j) < s)
    (hstep : ∀ j, c * r j ≤ r (j + 1))
    (hw : ∀ j ≥ N, ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p (r j) B L I) :
    ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p s (B * max 1 (1 / c)) L I := by
  classical
  have hfirst := Nat.find_spec hsmall
  cases hj : Nat.find hsmall with
  | zero =>
    rw [hj, Nat.add_zero] at hfirst
    exact (not_lt_of_ge hsN hfirst).elim
  | succ j =>
    have hbefore : j < Nat.find hsmall := by
      rw [hj]
      exact Nat.lt_succ_self j
    have hprev : s ≤ r (N + j) := le_of_not_gt (Nat.find_min hsmall hbefore)
    have hnext : r (N + j + 1) < s := by simpa only [hj, Nat.add_succ] using hfirst
    have hu : 0 < r (N + j) := hs.trans_le hprev
    have hratio : r (N + j) / s ≤ 1 / c :=
      (div_le_div_iff₀ hs hc).2 (by
        simpa [mul_comm] using ((hstep (N + j)).trans hnext.le))
    have hrecip : s / r (N + j) ≤ 1 := (div_le_one hu).2 hprev
    have hmax : max (r (N + j) / s) (s / r (N + j)) ≤ max 1 (1 / c) :=
      max_le (hratio.trans (le_max_right _ _)) (hrecip.trans (le_max_left _ _))
    obtain ⟨L, I, hI⟩ := hw (N + j) (Nat.le_add_right N j)
    exact ⟨L, I, weakWitnessMono (weakWitnessRescale hI hs)
      (mul_le_mul_of_nonneg_left hmax (by linarith))⟩

theorem hi_active_scales_conditional (hall : IndAllSpec.ind_all_type) :
    HiActiveScalesSpec.hi_active_scales_type := by
  intro d hd f μ xStar kStar vStar H hμ hμne hno hxStar hmark hunit horbit hH
  obtain ⟨B₀, hB₀, hlevels⟩ :=
    hall hd f μ xStar kStar vStar H hμ hμne hno hxStar hmark hunit horbit hH
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlevels
  obtain ⟨hpos, _, _, hdecay⟩ := maxLevelRadius_properties f xStar H hH
  obtain ⟨σ, hσ⟩ := exists_twoLevelSeparation f xStar H hH
  obtain ⟨_, ⟨c, hc, hstep⟩, _⟩ := ind_two f xStar H σ hH hσ
  obtain ⟨C, hC, _⟩ := rat_total_ramification hd f
  have hfinite : (activeCriticalSet f xStar).Finite :=
    C.finite_toSet.subset fun p hp => (hC p).2 hp.2
  obtain ⟨ε, hε, hεbound⟩ := exists_uniform_positive_lower_bound hfinite
    (HiTwoDefsSpec.maxLevelRadius f H N) (fun p => hpos p N)
  let B := B₀ * max 1 (1 / c)
  have hB : 8 ≤ B := hB₀.trans (le_mul_of_one_le_right (by linarith) (le_max_left _ _))
  have hpJ (p : S) (hp : p ∈ activeCriticalSet f xStar) : p ∈ juliaSet f := by
    obtain ⟨L, I, hI⟩ := hN N le_rfl p hp
    exact hI.2.2.1
  have hw (p : S) (hp : p ∈ activeCriticalSet f xStar) (s : ℝ) (hs : 0 < s)
      (hsε : s < ε) : ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p s B L I := by
    obtain ⟨M, hM⟩ := hdecay s hs
    exact weakWitness_between_levels hB₀ hc hs (hsε.le.trans (hεbound p hp))
      ⟨M, hM (N + M) (Nat.le_add_left M N) p (hpJ p hp)⟩
      (hstep p) (fun n hn => hN n hn p hp)
  refine ⟨⟨B, ε, hB, hε, hw⟩, ?_⟩
  obtain ⟨θ, _, hregular⟩ := weakWitnessRegularLimit B hB
  intro p hp
  have regular (u : FreeUltrafilter) (k : SphereCoordinate) (v : UnitPhase)
      (s : ℕ → ℝ) (hk : p ∈ (sphereCoordinate k).source)
      (hspos : ∀ᶠ n in freeFilter u, 0 < s n)
      (hs : Tendsto s (freeFilter u) (𝓝 0)) :
      localDegree f.val p = 2 ∧ NormalizedRegularLimit (freeFilter u) k v p s μ θ := by
    apply hregular f μ hμ u xStar p s kStar k v vStar hmark hunit hk hs
    filter_upwards [hspos, hs.eventually_lt_const hε] with n hnpos hnε
    exact hw p hp (s n) hnpos hnε
  refine ⟨?_, ?_⟩
  · let u : FreeUltrafilter := ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
    let k : SphereCoordinate := GermSpec.chosenChart .sphere p
    let v : UnitPhase := ⟨1, norm_one⟩
    have hk : p ∈ (sphereCoordinate k).source := Germs.chart_valid .sphere p
    have hr : Tendsto (fun n => HiTwoDefsSpec.maxLevelRadius f H n p) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.2
      intro δ hδ
      obtain ⟨M, hM⟩ := hdecay δ hδ
      refine ⟨M, fun n hn => ?_⟩
      simpa [Real.dist_eq, abs_of_pos (hpos p n)] using hM n hn p (hpJ p hp)
    exact (regular u k v _ hk (Eventually.of_forall (hpos p)) (hr.mono_left u.property)).1
  · intro u k v s hk hspos hs
    let upper (n : ℕ) := Real.sqrt (s n)
    let l := freeFilter u
    have : l.NeBot := u.val.neBot
    have hupper : Tendsto upper l (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hs.sqrt
    have hinterval : ∀ᶠ n in l, 0 < s n ∧ s n ≤ upper n := by
      filter_upwards [hspos, hs.eventually_lt_const zero_lt_one] with n hn h₁
      exact ⟨hn, Real.le_sqrt_self_iff.2 h₁.le⟩
    have hratio : Tendsto (fun n => s n / upper n) l (𝓝 0) := by
      apply hupper.congr'
      filter_upwards [hspos] with n hn
      have hsqrt := Real.sqrt_pos_of_pos hn
      have hsq : upper n ^ 2 = s n := Real.sq_sqrt hn.le
      exact (div_eq_iff (show upper n ≠ 0 from hsqrt.ne')).2 (by rw [← sq, hsq]) |>.symm
    have hsinterval : ∀ᶠ n in l, s n ≤ s n ∧ s n ≤ upper n :=
      hinterval.mono fun _ hn => ⟨le_rfl, hn.2⟩
    refine trGlue l k v p μ θ s upper hinterval hupper (fun t ht => ?_) s hsinterval hratio
    have htpos : ∀ᶠ n in l, 0 < t n := by
      filter_upwards [hinterval, ht] with n hn htn
      exact hn.1.trans_le htn.1
    have htzero : Tendsto t l (𝓝 0) :=
      hs.squeeze' hupper (ht.mono fun _ hn => hn.1) (ht.mono fun _ hn => hn.2)
    exact (regular u k v t hk htpos htzero).2

end YeChenII

theorem _root_.«YeChenII».«hi_active_scales» : _root_.«YeChenII».«HiActiveScalesSpec».«hi_active_scales_type» :=
  @_root_.«YeChenII».«hi_active_scales_conditional» (@_root_.«YeChenII».«ind_all»)
