import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C03_TUBE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Hull
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity

open Set Finset
namespace FourVolumes.AN05

variable {n : ℕ} {D K : Set (Cn n)} {a : Cn n} {R : Polyradius n} {h : Cn n → ℂ}

private lemma tubeOpen (a : Cn n) (R : Polyradius n) : IsOpen (polydisc a R) := by
  unfold polydisc
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const

private lemma tubeCenter (a : Cn n) (R : Polyradius n) : a ∈ polydisc a R :=
  fun j => by simpa using R.property j

private lemma tubeDerivative (hh : HolomorphicOn h D) (α : MultiIndex n) :
    HolomorphicOn (mixedDeriv α h) D := by
  intro x hx
  obtain ⟨r, hr, c, hc⟩ := hh x hx
  obtain ⟨s, hs, d, hd⟩ := (powerMixed hc α).2.2.2.1 x (tubeCenter x r)
  exact ⟨s, hs.trans hr, d, hd⟩

private lemma tubeSum {c : MultiIndex n → ℂ} {M : ℝ}
    (hc : ∀ α, ‖c α‖ ≤ M / radiusPow R α) :
    ∃ g, HasPolydiscSeries g c a R := by
  refine ⟨fun z => ∑' α, c α * multiPow (z - a) α, powerOfSum ?_⟩
  intro z hz
  let q : Cn n := fun j => (z j - a j) / (R.val j : ℂ)
  have hq (j) : ‖q j‖ < 1 := by
    simp only [q, norm_div, Complex.norm_real, Real.norm_of_nonneg (R.property j).le]
    exact (div_lt_one (R.property j)).mpr (hz j)
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((Cauchy.geom q hq).summable.norm.mul_left M)
  intro α
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (hc α) (norm_nonneg _)).trans_eq ?_
  simp only [multiPow, norm_prod, norm_pow, q, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (R.property _).le, div_pow, prod_div_distrib, radiusPow,
    Pi.sub_apply]
  ring

open scoped Pointwise in
private lemma tubeEstimate (ho : IsOpen D) (hne : K.Nonempty) (hk : IsCompact K)
    (ht : ∀ x ∈ K, closedPolydisc x R ⊆ D) (ha : a ∈ holomorphicHull D K)
    (hh : HolomorphicOn h D) :
    ∃ M : ℝ, ∀ α, ‖mixedDeriv α h a / (multiFactorial α : ℂ)‖ ≤ M / radiusPow R α := by
  have hd := powerDifferentiable hh
  have hs : SeparatelyHolomorphicOn h D := by
    refine ⟨ho, fun z hz j => ?_⟩
    have he : DifferentiableAt ℂ h (Function.update z j (z j)) := by
      simpa using hd.differentiableAt (ho.mem_nhds hz)
    exact he.comp _ (hasDerivAt_update z j (z j)).differentiableAt
  have sub : K + distinguishedBoundary 0 R ⊆ D := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    apply ht x hx
    intro j
    simpa using (hy j).le
  obtain ⟨M, hM⟩ := ((hk.add (Cauchy.compactBoundary 0 R)).image_of_continuousOn
    (hd.continuousOn.norm.mono sub)).bddAbove
  refine ⟨M, fun α => ?_⟩
  let f := fun z => mixedDeriv α h z / (multiFactorial α : ℂ)
  have hf : HolomorphicOn f D := by
    apply (holomorphicIff ho).mpr
    simp only [f, div_eq_mul_inv]
    exact (powerDifferentiable (tubeDerivative hh α)).mul (differentiableOn_const _)
  apply (ha.2 f hf).trans
  apply csSup_le (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨m, hm, c, _, he, _⟩ := (productCauchy (ht x hx) hd.continuousOn hs).2
  change ‖mixedDeriv α h x / (multiFactorial α : ℂ)‖ ≤ _
  rw [← (he α).1]
  apply (he α).2.trans
  apply div_le_div_of_nonneg_right _ (prod_pos fun j _ => pow_pos (R.property j) (α j)).le
  obtain ⟨w, hw, rfl⟩ := hm.1
  apply hM
  refine ⟨w, ⟨x, hx, w - x, ?_, by simp⟩, rfl⟩
  intro j
  simpa using hw j

theorem uniformTubes :
  ∀ {n : ℕ} {D K : Set (Cn n)}, IsDomain D → K ⊆ D → K.Nonempty → IsCompact K →
    ∀ {r : ℝ} (hr : 0 < r),
    let R : Polyradius n := ⟨fun _ => r, fun _ => hr⟩
    (∀ x ∈ K, closedPolydisc x R ⊆ D) →
    ∀ a ∈ holomorphicHull D K, ∀ h : Cn n → ℂ, HolomorphicOn h D →
      ∃ g : Cn n → ℂ,
        HasPolydiscSeries g (fun α => mixedDeriv α h a / (multiFactorial α : ℂ)) a R ∧
        Set.EqOn g h (connectedComponentIn (polydisc a R ∩ D) a) := by
  intro n D K hD _ hne hk r hr R ht a ha h hh
  obtain ⟨M, hM⟩ := tubeEstimate hD.1 hne hk ht ha hh
  obtain ⟨g, hg⟩ := tubeSum (a := a) hM
  refine ⟨g, hg, ?_⟩
  let U := connectedComponentIn (polydisc a R ∩ D) a
  have ho : IsOpen U := ((tubeOpen a R).inter hD.1).connectedComponentIn
  have hs : U ⊆ polydisc a R ∩ D := connectedComponentIn_subset _ _
  have ha' : a ∈ polydisc a R ∩ D := ⟨tubeCenter a R, ha.1⟩
  obtain ⟨s, _, c, hc⟩ := hh a ha.1
  have he : c = fun α => mixedDeriv α h a / (multiFactorial α : ℂ) := by
    funext α
    have hn : multiFactorial α ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
    rw [(powerMixed hc α).2.2.2.2, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  rw [he] at hc
  apply identityOnDomain ho (isConnected_connectedComponentIn_iff.mpr ha')
    ((holomorphicIff ho).mpr ((powerDifferentiable (powerReexpand hg)).mono
      (fun _ hz => (hs hz).1)))
    ((holomorphicIff ho).mpr ((powerDifferentiable hh).mono (fun _ hz => (hs hz).2)))
    (ho.inter (tubeOpen a s)) ⟨a, mem_connectedComponentIn ha', tubeCenter a s⟩ inter_subset_left
  intro z hz
  exact (hg.2 z (hs hz.1).1).unique (hc.2 z hz.2)

end FourVolumes.AN05
