import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Ramification
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CountingBridge

noncomputable section
open Set Filter D12Complex D12Complex.LocalQuotientsArithmetic
open scoped Classical Topology
namespace FourVolumeAnalysis.Nevanlinna.Ramification
open CountingBridge

private lemma offFiber {F : Map} {a : RiemannSphere} {z : ℂ} (h : F z ≠ a) :
    multiplicity F a z = 0 := by
  simp [multiplicity, Expected.multiplicity, h]

theorem finiteOrder : Expected.Ramification.finiteOrder := by
  intro F hF a z hz
  have hp : 0 < multiplicity F (sphereFinite a) z :=
    (finiteFiber F _ (.inl hF)).1 z hz
  refine ⟨hp, ?_⟩
  change meromorphicOrderAt (scalarFinitePart (derivative F)) z =
    ↑((multiplicity F (sphereFinite a) z : ℤ) - 1)
  rw [meromorphicOrderAt_congr (derivative_germ hF.1 z), ← deriv_sub_const_fun a]
  rw [multiplicity_finite hF.1] at hp ⊢
  generalize he : meromorphicOrderAt (fun w => scalarFinitePart F w - a) z = m at hp ⊢
  cases m with
  | top => simp at hp
  | coe n =>
    simp at hp
    simpa [Int.toNat_of_nonneg hp.le] using
      meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hp.ne') he

theorem poles : Expected.Ramification.poles := by
  intro F hF z
  have hd := derivative_meromorphic hF.1
  by_cases hz : F z = sphereInfty
  · have hn := (pole_iff hF.1 z).mp hz
    obtain ⟨n,he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hn)
    rw [← he] at hn
    have hn' : n < 0 := by simpa using hn
    have e := (meromorphicOrderAt_congr (derivative_germ hF.1 z)).trans
      (meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn'.ne) he.symm)
    change (derivative F z = sphereInfty ↔ F z = sphereInfty) ∧ multiplicity (derivative F) sphereInfty z =
      multiplicity F sphereInfty z + min 1 (multiplicity F sphereInfty z)
    rw [pole_iff hd, multiplicity_pole hd, multiplicity_pole hF.1, e, ← he]
    simp only [hz, iff_true, WithTop.untop₀_coe]
    constructor
    · exact_mod_cast (show n - 1 < 0 by omega)
    · omega
  · have ha := scalarMeromorphicOn_finite_analytic univ F hF.1 z trivial hz
    have h : derivative F z ≠ sphereInfty := by
      rw [ne_eq, pole_iff hd, meromorphicOrderAt_congr (derivative_germ hF.1 z)]
      exact not_lt.mpr ha.deriv.meromorphicOrderAt_nonneg
    exact ⟨iff_of_false h hz, by
      change multiplicity (derivative F) sphereInfty z =
        multiplicity F sphereInfty z + min 1 (multiplicity F sphereInfty z)
      simp [offFiber h, offFiber hz]⟩

theorem nonzero : Expected.Ramification.nonzero := by
  intro F hF
  refine ⟨derivative_meromorphic hF.1, ?_⟩
  by_contra! h
  have ht : meromorphicOrderAt (scalarFinitePart (derivative F)) 0 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact Eventually.of_forall fun w => by
      change finiteCoordinate (Expected.derivative F w) = 0
      rw [h w, finiteCoordinate_sphereFinite]
  rcases sphere_eq_infty_or_finite (F 0) with he | ⟨a,he⟩
  · exact OnePoint.coe_ne_infty (0 : ℂ) ((h 0).symm.trans ((poles F hF 0).1.mpr he))
  · exact WithTop.coe_ne_top (((finiteOrder F hF a 0 he).2).symm.trans ht)

private lemma sums (F : Map) (a : RiemannSphere) (r : ℝ) (hr : 1 ≤ r) (s : Finset ℂ)
    (hs : ∀ z, ‖z‖ ≤ r → multiplicity F a z ≠ 0 → z ∈ s) :
    counting F a r = ∑ z ∈ s, (multiplicity F a z : ℝ) * weight r z ∧
    reducedCounting F a r = ∑ z ∈ s, (min 1 (multiplicity F a z) : ℕ) * weight r z := by
  have aux (z : ℂ) (hz : z ∉ s) : multiplicity F a z = 0 ∨ weight r z = 0 := by
    by_cases h : ‖z‖ ≤ r
    · exact Or.inl (Classical.byContradiction fun hn => hz (hs z h hn))
    · have hn : z ≠ 0 := by
        rintro rfl
        exact h (by simpa using (zero_le_one.trans hr))
      exact Or.inr (by simp [weight, Expected.weight, hn, h])
  constructor
  · apply finsum_eq_finsetSum_of_support_subset
    intro z hz
    by_contra hn
    apply hz
    rcases aux z hn with e | e <;> simp only [multiplicity, weight] at e <;> simp [e]
  · apply finsum_eq_finsetSum_of_support_subset
    intro z hz
    by_contra hn
    apply hz
    rcases aux z hn with e | e <;> simp only [multiplicity, weight] at e <;> simp [e]

theorem poleCount : Expected.Ramification.poleCount := by
  intro F hF r hr
  let s := (finiteMultiplicity F hF.1 sphereInfty r).toFinset
  have hs : ∀ z, ‖z‖ ≤ r → multiplicity F sphereInfty z ≠ 0 → z ∈ s :=
    fun z hz hn => (Set.Finite.mem_toFinset _).mpr ⟨hz,hn⟩
  have h := sums F sphereInfty r hr s hs
  have hd := sums (derivative F) sphereInfty r hr s (by
    intro z hz hn
    apply hs z hz
    intro he
    apply hn
    exact (poles F hF z).2.trans (by
      change multiplicity F sphereInfty z + min 1 (multiplicity F sphereInfty z) = 0
      simp [he]))
  change counting (derivative F) sphereInfty r =
    counting F sphereInfty r + reducedCounting F sphereInfty r
  rw [hd.1, h.1, h.2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have e : multiplicity (derivative F) sphereInfty z =
      multiplicity F sphereInfty z + min 1 (multiplicity F sphereInfty z) := (poles F hF z).2
  rw [e, Nat.cast_add, add_mul]

private lemma zeroMultiplicity (F : Map) (hF : NonconstantMap F) (a z : ℂ)
    (ha : F z = sphereFinite a) :
    multiplicity (derivative F) (sphereFinite 0) z + 1 = multiplicity F (sphereFinite a) z := by
  have hp : 0 < multiplicity F (sphereFinite a) z := (finiteOrder F hF a z ha).1
  have he : meromorphicOrderAt (scalarFinitePart (derivative F)) z =
      ↑((multiplicity F (sphereFinite a) z : ℤ) - 1) := (finiteOrder F hF a z ha).2
  rw [multiplicity_finite (derivative_meromorphic hF.1)]
  simp only [sub_zero, he, WithTop.untop₀_coe]
  omega

theorem excess : Expected.Ramification.excess := by
  intro F hF A r hr
  let T := fun a : ℂ => {z : ℂ | ‖z‖ ≤ r ∧ multiplicity F (sphereFinite a) z ≠ 0}
  have ht : (⋃ a ∈ (A : Set ℂ), T a).Finite :=
    A.finite_toSet.biUnion fun a _ => finiteMultiplicity F hF.1 (sphereFinite a) r
  let s := (ht.union (finiteMultiplicity (derivative F) (derivative_meromorphic hF.1)
    (sphereFinite 0) r)).toFinset
  have hd := sums (derivative F) (sphereFinite 0) r hr s (by
    intro z hz hn
    exact (Set.Finite.mem_toFinset _).mpr (.inr ⟨hz,hn⟩))
  let term := fun (a z : ℂ) =>
    (multiplicity F (sphereFinite a) z : ℝ) * weight r z -
    (min 1 (multiplicity F (sphereFinite a) z) : ℕ) * weight r z
  change (∑ a ∈ A, (counting F (sphereFinite a) r - reducedCounting F (sphereFinite a) r)) ≤
    counting (derivative F) (sphereFinite 0) r
  rw [hd.1]
  calc
    _ = ∑ a ∈ A, ∑ z ∈ s, term a z := by
      apply Finset.sum_congr rfl
      intro a ha
      have h := sums F (sphereFinite a) r hr s (by
        intro z hz hn
        exact (Set.Finite.mem_toFinset _).mpr (.inl
          (mem_iUnion₂.mpr ⟨a,ha,hz,hn⟩)))
      rw [h.1,h.2,← Finset.sum_sub_distrib]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro z _
      have ho : ∀ a, F z ≠ sphereFinite a → term a z = 0 := by
        intro a ha
        simp [term, offFiber ha]
      by_cases h : ∃ a ∈ A, F z = sphereFinite a
      · obtain ⟨a,ha,he⟩ := h
        rw [Finset.sum_eq_single_of_mem a ha (fun b _ hb =>
          ho b fun e => hb (sphereFinite_injective (e.symm.trans he)))]
        have hm := zeroMultiplicity F hF a z he
        unfold term
        rw [← hm, min_eq_left (by omega)]
        simp [add_mul]
      · push Not at h
        rw [Finset.sum_eq_zero (fun a ha => ho a (h a ha))]
        exact mul_nonneg (Nat.cast_nonneg _) (weight_nonneg r hr z)

end FourVolumeAnalysis.Nevanlinna.Ramification
