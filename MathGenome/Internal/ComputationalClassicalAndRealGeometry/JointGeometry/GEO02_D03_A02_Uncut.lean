import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Uncut
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_CIChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Induction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Choose
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.Uncut

open JointGeometry.Residual
open JointGeometry.GEO02.Interpolation
open _root_.Specs.JointGeometry.GEO02.Interpolation (quotientMap ChartLocalization)
open MvPolynomial

open private J_succ from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Induction

universe u

variable {K : Type u} [Field K] {n d : ℕ}

private theorem chart_degree (hn : 2 ≤ n) (hd : 3 ≤ d) :
    n * (d - 1) + d ≤ d ^ n := by
  have he : d - 1 + 1 = d := by omega
  induction n, hn using Nat.le_induction with
  | base =>
      rw [pow_two]
      have hmul := Nat.mul_le_mul_left d hd
      nlinarith
  | succ m hm ih =>
      have hp : 1 ≤ d ^ m := Nat.one_le_pow _ _ (by omega)
      calc
        (m + 1) * (d - 1) + d ≤ d ^ m + (d - 1) := by
          rw [Nat.add_mul]; omega
        _ ≤ d ^ m + d ^ m * (d - 1) :=
          Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (d - 1) hp) _
        _ = d ^ (m + 1) := by
          calc
            d ^ m + d ^ m * (d - 1) = d ^ m * (d - 1 + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            _ = d ^ (m + 1) := by rw [he, pow_succ]

private theorem nilpotent_pow_finrank {A : Type*} [CommRing A] [Algebra K A]
    [Module.Finite K A] (x : A) (hx : IsNilpotent x) :
    x ^ Module.finrank K A = 0 := by
  let f := Algebra.lmul K A
  have hc := (hx.map f).charpoly_eq_X_pow_finrank
  have h := Algebra.aeval_self_charpoly_lmul (R := K) x
  rw [show (Algebra.lmul K A x).charpoly = Polynomial.X ^ Module.finrank K A from hc,
      Polynomial.aeval_X_pow] at h
  exact h

private theorem pow_mem_principal_of_mem_radical {A : Type*} [CommRing A] [Algebra K A]
    [Module.Finite K A] (x y : A) (hx : x ∈ (Ideal.span {y}).radical) :
    x ^ Module.finrank K A ∈ Ideal.span {y} := by
  let L : Ideal A := Ideal.span {y}
  let q := Ideal.Quotient.mkₐ K L
  have hsurj : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : Module.Finite K (A ⧸ L) := Module.Finite.of_surjective q.toLinearMap hsurj
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hx
  have hnil : IsNilpotent (q x) := ⟨m, by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := q.toLinearMap) hsurj
  have he := pow_eq_zero_of_le hle (nilpotent_pow_finrank (K := K) _ hnil)
  rw [← map_pow] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

private noncomputable abbrev onChart (H : Ideal (S K n)) (u : S K n) : S K n →ₐ[K] chart H u :=
  (chartMap H u).rangeRestrict

private theorem exists_chart_divisor [IsAlgClosed K] {V : Submodule K (S K n)}
    (hd : V ≤ degreePiece K n d) (hV : NoChartZero V)
    (H : Ideal (S K n)) (u : S K n) [Module.Finite K (chart H u)] :
    ∃ g ∈ V, ∃ y : chart H u,
      onChart H u (t K n) ^ Module.finrank K (chart H u) =
        onChart H u g * y := by
  classical
  let R := chart H u
  let f := onChart H u
  let τ := f (t K n)
  have : IsArtinianRing R := isArtinian_of_tower K (inferInstance : IsArtinian K R)
  let P : Set (Ideal R) := {p | p.IsMaximal ∧ τ ∉ p}
  have hP : P.Finite := (IsArtinianRing.setOfPred_isMaximal_finite R).subset (fun _ hp => hp.1)
  let Q := (fun p : Ideal R => p.comap f.toRingHom) '' P
  obtain ⟨g, hg, hav⟩ := exists_form_avoiding_primes hd hV Q (hP.image _) (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.1.isPrime.comap _, hp.2⟩)
  have hrad : τ ∈ (Ideal.span {f g}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hle, hp⟩
    by_contra ht
    have hp' : p.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal p).mp hp
    exact hav _ ⟨p, ⟨hp', ht⟩, rfl⟩ (hle (Ideal.subset_span (Set.mem_singleton _)))
  have hm := pow_mem_principal_of_mem_radical (K := K) τ (f g) hrad
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨g, hg, y, hy⟩

private theorem uncut_prefix {V : Submodule K (S K n)} {G : List (S K n)}
    (hadm : Admissible d V G) (hlen : G.length = n)
    (s : ∀ j : Fin G.length, Finset (Ideal (B G j))) (ks : ℕ → ℕ)
    (hs : ∀ j, IsDecomposition (cutIdeal G j) (s j))
    (hk : ∀ j, ks (j.val + 1) = k (cutIdeal G j) (s j))
    (hz : ∀ i, 0 < i → i < n → ks i = 0) :
    ∀ i < n, I G i = J G i := by
  have hzero (i : ℕ) (hi : i < n) : b ks i = 0 ∧ a ks i = 0 := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
        obtain ⟨hb, ha⟩ := ih (by omega)
        simp [a_succ, b_succ, hb, ha, hz _ (by omega) hi]
  intro i hi
  apply le_antisymm
  · intro x hx
    have hr := (JointGeometry.Induction.prefixAnnihilators hadm s ks (fun j _ => hs j)
      (fun j _ => hk j) i (by omega) (by omega)).2 x hx
    simpa only [(hzero i hi).2, pow_zero, one_mul] using hr
  · intro x hx
    exact mem_saturation_iff.mpr ⟨0, by simpa using hx⟩

theorem uncutPower : _root_.Specs.JointGeometry.GEO02.Uncut.uncutPowerType.{u} := by
  classical
  intro K _ _ n d V G hn hd hV hadm hlen s ks hs hk hz
  have hprefix := uncut_prefix hadm hlen s ks hs hk hz
  let H : Ideal (S K n) := Ideal.ofList G
  have hH : J G n = H := by
    change Ideal.ofList (G.take n) = Ideal.ofList G
    simp [← hlen]
  have hhom (g : S K n) (hg : g ∈ G) : g.IsHomogeneous d := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
    exact hadm.1 (hadm.2 j).1
  have hproper : H ≠ ⊤ := by
    have hle : H ≤ RingHom.ker (constantCoeff : S K n →+* K) := by
      apply Ideal.span_le.mpr
      intro g hg
      change g.coeff 0 = 0
      apply MvPolynomial.notMem_support_iff.mp
      intro hm
      have he := (hhom g hg).degree_eq_sum_deg_support hm
      simp at he
      omega
    exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) hle
  have hreg : RingTheory.Sequence.IsRegular (S K n) G := by
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_iff_Fin _ _).mpr ?_, ?_⟩
    · intro j
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      change IsSMulRegular (S K n ⧸ J G j.val) (G.get j)
      have hj : j.val < n := by simpa only [hlen] using j.isLt
      rw [← hprefix j.val hj]
      exact (hadm.2 j).2.2
    · rwa [Ideal.smul_eq_mul, Ideal.mul_top, ne_comm]
  let last : Fin G.length := ⟨n - 1, by omega⟩
  have hlast : last.val + 1 = n := by dsimp [last]; omega
  have hlastlt : last.val < n := by omega
  have hcut : cutIdeal G last = H := by
    change I G last.val ⊔ Ideal.span {G.get last} = H
    rw [hprefix _ hlastlt, ← J_succ, hlast, hH]
  have hdim : ringKrullDim (S K n ⧸ H) = 1 := by
    have he := JointGeometry.Purity.cutDimension hadm last hlastlt.le
      (by rwa [hcut])
    change ringKrullDim (S K n ⧸ cutIdeal G last) = _ at he
    rw [hcut, show n - last.val = 1 by omega] at he
    exact he
  obtain ⟨u, hu, hureg⟩ := CIChart.existsLinearParameter G (by omega) hlen hhom hreg hdim
  obtain ⟨_, hfin, hrank, hlayer⟩ :=
    CIChart.completeIntersectionChart G u (by omega) hlen hhom hreg hu hureg
  let N := d ^ n
  have hbound := chart_degree hn hd
  have hj : n * (d - 1) ≤ N - d := by dsimp [N]; omega
  have hj' : N - d + d = N := by dsimp [N]; omega
  let : Module.Finite K (chart H u) := hfin
  obtain ⟨g, hg, y, hy⟩ := exists_chart_divisor hadm.1 hV H u
  change ∀ j ≥ n * (d - 1), layer H u j = (chart H u).toSubmodule at hlayer
  have hy' : (y : ChartLocalization H u) ∈ layer H u (N - d) := by
    rw [hlayer _ hj]
    exact y.property
  rw [layer_eq_map] at hy'
  obtain ⟨p, hp, hpval⟩ := hy'
  have hph : p.IsHomogeneous (N - d) := hp
  have hprod : (p * g).IsHomogeneous N := hj' ▸ hph.mul (hadm.1 hg)
  have ht : (t K n ^ N).IsHomogeneous N := isHomogeneous_X_pow 0 N
  have he : chartMap H u (t K n ^ N) = chartMap H u (p * g) := by
    rw [map_pow, map_mul]
    have hco := congrArg Subtype.val hy
    change chartMap H u (t K n) ^ Module.finrank K (chart H u) =
      chartMap H u g * (y : ChartLocalization H u) at hco
    rw [hrank, mul_comm, ← hpval] at hco
    exact hco
  rw [chartMap_homogeneous ht, chartMap_homogeneous hprod] at he
  have heq := fractionInjective H u hureg N he
  have hmem : t K n ^ N - p * g ∈ H := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change quotientMap H (t K n ^ N - p * g) = 0
    rw [map_sub, heq, sub_self]
  refine ⟨hprefix, hreg, g, hg, ?_⟩
  change t K n ^ N ∈ J G n ⊔ Ideal.span {g}
  rw [hH]
  have hp' : p * g ∈ Ideal.span ({g} : Set (S K n)) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hleft : H ≤ H ⊔ Ideal.span {g} := le_sup_left
  have hright : Ideal.span {g} ≤ H ⊔ Ideal.span {g} := le_sup_right
  simpa only [sub_add_cancel] using (H ⊔ Ideal.span {g}).add_mem (hleft hmem) (hright hp')

/-- The uncut case of the homogeneous degree bound for the generating space. -/
theorem uncutPower_mem_span [IsAlgClosed K] {V : Submodule K (S K n)}
    {G : List (S K n)} (hn : 2 ≤ n) (hd : 3 ≤ d) (hV : NoChartZero V)
    (hadm : Admissible d V G) (hlen : G.length = n)
    (s : ∀ j : Fin G.length, Finset (Ideal (B G j))) (ks : ℕ → ℕ)
    (hs : ∀ j, IsDecomposition (cutIdeal G j) (s j))
    (hk : ∀ j, ks (j.val + 1) = k (cutIdeal G j) (s j))
    (hz : ∀ i, 0 < i → i < n → ks i = 0) :
    t K n ^ (d ^ n) ∈ Ideal.span (V : Set (S K n)) := by
  obtain ⟨_, _, g, hg, hpow⟩ := uncutPower hn hd hV hadm hlen s ks hs hk hz
  apply sup_le ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span hg))) hpow
  apply Ideal.span_le.mpr
  intro f hf
  have hfG : f ∈ G := List.mem_of_mem_take hf
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hfG
  exact Ideal.subset_span (hadm.2 j).1

end JointGeometry.GEO02.Uncut
