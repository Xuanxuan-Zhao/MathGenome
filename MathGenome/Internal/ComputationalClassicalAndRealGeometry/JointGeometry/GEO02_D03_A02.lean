import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Induction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Savings
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Uncut
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Exceptional
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Last

namespace JointGeometry.GEO02

open _root_.Specs.JointGeometry.Residual
open JointGeometry.Residual (exists_admissible_prefix degree_zero_ring)

universe u

/-- The power (t^{d^n}) lies in the ideal of the degree-(d) forms when
their common zero locus misses the chart (t=1). -/
theorem homogeneousUnitCertificate :
    _root_.Specs.JointGeometry.GEO02.homogeneousUnitCertificateType.{u} := by
  classical
  intro K _ _ n d V hn hd hV hz
  have hdpos : 0 < d := by omega
  obtain ⟨G, hadm, hlen, hstop⟩ := exists_admissible_prefix hV hz
  have hdecomp (j : Fin G.length) :
      ∃ s : Finset (Ideal (B G j)), IsDecomposition (cutIdeal G j) s := by
    have hhom := Purity.cutHomogeneous hadm j
    by_cases htop : cutIdeal G j = ⊤
    · have : Subsingleton (B G j) := Ideal.Quotient.subsingleton_iff.mpr htop
      exact ⟨∅, hhom, by simp, Subsingleton.elim _ _, by simp, by simp⟩
    · obtain ⟨s, hs, _⟩ := Primary.quotientPrimaryDecomposition (cutIdeal G j) hhom htop
      exact ⟨s, hs⟩
  choose s hs using hdecomp
  -- The degree accounting numbers the cuts from one, while the list starts at zero.
  let ks (i : ℕ) : ℕ :=
    if hi : i - 1 < G.length then
      k (cutIdeal G ⟨i - 1, hi⟩) (s ⟨i - 1, hi⟩)
    else 0
  have hk (j : Fin G.length) : ks (j.val + 1) = k (cutIdeal G j) (s j) := by
    rcases j with ⟨j, hj⟩
    simp [ks, hj]
  let m (i : ℕ) : ℕ := degree (Ideal.Quotient.mkₐ K (I G i))
  have hm₀ : m 0 = 1 := Accounting.initialDegree G
  have hmstep (i : ℕ) (hi : i < G.length) : m (i + 1) + ks (i + 1) = d * m i := by
    let j : Fin G.length := ⟨i, hi⟩
    have he := Accounting.residualDegree hdpos hadm j (hi.trans_le hlen) (s j) (hs j)
    rw [← hk j] at he
    exact he
  have hJ (i : ℕ) : J G i ≤ Ideal.span (V : Set (S K n)) := by
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_of_mem_take hf)
    exact Ideal.subset_span (hadm.2 j).1
  by_cases htop : I G G.length = ⊤
  · have ht := Induction.zeroResidualPower hadm s ks (fun j _ => hs j)
      (fun j _ => hk j) G.length le_rfl hlen htop
    have : Subsingleton (A G G.length) := Ideal.Quotient.subsingleton_iff.mpr htop
    have hm : m G.length = 0 := degree_zero_ring _
    have hb := Savings.exponentBudget ks m d G.length hd hm₀ hmstep
    rw [hm, Nat.add_zero] at hb
    exact (Ideal.span (V : Set (S K n))).pow_mem_of_pow_mem (hJ _ ht)
      (hb.trans (Nat.pow_le_pow_right hdpos hlen))
  have hlength : G.length = n := hstop.resolve_left htop
  have hnz : I G n ≠ ⊤ := by simpa only [hlength] using htop
  by_cases huncut : ∀ i, 0 < i → i < n → ks i = 0
  · exact Uncut.uncutPower_mem_span hn hd hz hadm hlength s ks hs hk huncut
  by_cases hline : (∀ i, 1 ≤ i → i < n - 1 → ks i = 0) ∧ ks (n - 1) = 1
  · let j : Fin G.length := ⟨n - 2, by omega⟩
    let i : Fin G.length := ⟨n - 1, by omega⟩
    have hj : j.val + 2 = n := by dsimp [j]; omega
    have hi : i.val + 1 = n := by dsimp [i]; omega
    have hpattern : _root_.Specs.JointGeometry.Line.ExceptionalPattern G j s := by
      refine ⟨fun q _ => hs q, ?_, ?_⟩
      · intro q hq
        rw [← hk q]
        exact hline.1 (q.val + 1) (by omega) (by omega)
      · rw [← hk j, show j.val + 1 = n - 1 by omega]
        exact hline.2
    exact Exceptional.exceptionalPower hn hd hadm hz hlength hnz j i s hj hi hpattern (hs i)
  have hearly : ∃ j, 1 ≤ j ∧ j < n ∧ 0 < ks j := by
    by_contra h
    apply huncut
    intro j hj hjn
    by_contra hjk
    exact h ⟨j, hj, hjn, Nat.pos_of_ne_zero hjk⟩
  have hb := Savings.lastStepBudget ks m d n hd hn hm₀
    (fun i hi => hmstep i (by simpa only [hlength] using hi)) hearly hline
  change a ks n + m n + (d - 1) ≤ d ^ n at hb
  obtain ⟨_, hann⟩ := Induction.prefixAnnihilators hadm s ks (fun j _ => hs j)
    (fun j _ => hk j) n hlength.ge le_rfl
  obtain ⟨_, g, hg, _, hpow⟩ := Last.lastHypersurface hadm hz hlength hnz
  change t K n ^ (m n + d - 1) ∈ I G n ⊔ Ideal.span {g} at hpow
  rw [sup_comm, Ideal.mem_span_singleton_sup] at hpow
  obtain ⟨z, x, hx, heq⟩ := hpow
  -- Multiplication by the saturation exponent sends the residual summand into the prefix ideal.
  have hmem : t K n ^ (a ks n + (m n + d - 1)) ∈ Ideal.span (V : Set (S K n)) := by
    rw [pow_add, ← heq, mul_add, ← mul_assoc]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span hg)) (hJ _ (hann x hx))
  exact (Ideal.span (V : Set (S K n))).pow_mem_of_pow_mem hmem (by omega)

end JointGeometry.GEO02
