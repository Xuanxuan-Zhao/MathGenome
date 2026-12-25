import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Purity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Residual
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Primary
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Dimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_CM
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Regular.RegularSequence

namespace JointGeometry.Purity

open Residual
open Specs.JointGeometry.Purity
open RingTheory.Sequence
open GEO02_D03_A02_Dimension

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {n d : ℕ}
variable {V : Submodule K (S K n)} {G : List (S K n)}

local notation "L" => Localization.Away (t K n)
local notation "U" => Submonoid.powers (t K n)
local notation "f" => algebraMap (S K n) L

private theorem map_saturation (H : Ideal (S K n)) :
    (saturation H).map f = H.map f :=
  IsLocalization.map_under U L (H.map f)

private theorem saturate_cut (G : List (S K n)) (j : Fin G.length) :
    saturation (cutIdeal G j) = I G (j.val + 1) := by
  change ((I G j.val ⊔ Ideal.span {G.get j}).map f).comap f =
    ((J G (j.val + 1)).map f).comap f
  have hJ : J G (j.val + 1) = J G j.val ⊔ Ideal.span {G.get j} := by
    change Ideal.ofList (G.take (j.val + 1)) = Ideal.ofList (G.take j.val) ⊔ _
    rw [List.take_succ_eq_append_getElem j.isLt, Ideal.ofList_append, Ideal.ofList_singleton]
    rfl
  rw [hJ, Ideal.map_sup, Ideal.map_sup, show (I G j.val).map f = _ from map_saturation _]

theorem cutResidualQuotient : cutResidualQuotientType := by
  intro K _ n G j s hs
  exact (JointGeometry.Primary.saturationEqComapP (cutIdeal G j) s hs).symm.trans
    (saturate_cut G j)

/-- The quotient by the components that survive chart localization is the residual ring. -/
def cutResidualAlgEquiv (G : List (S K n)) (j : Fin G.length)
    (s : Finset (Ideal (B G j))) (hs : IsDecomposition (cutIdeal G j) s) :
    (B G j ⧸ (P (Ideal.Quotient.mk (cutIdeal G j) (t K n)) s)) ≃ₐ[K] A G (j.val + 1) := by
  let p := P (Ideal.Quotient.mk (cutIdeal G j) (t K n)) s
  let π := Ideal.Quotient.mk (cutIdeal G j)
  have h : p.comap π = I G (j.val + 1) := cutResidualQuotient G j s hs
  have hmap : (I G (j.val + 1)).map π = p := by
    rw [← h]
    exact Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective p
  have hle : cutIdeal G j ≤ I G (j.val + 1) :=
    (Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap π)).trans_eq h
  exact (Ideal.quotientEquivAlgOfEq K hmap.symm).trans (DoubleQuot.quotQuotEquivQuotOfLEₐ K hle)

theorem residualChartRegular : residualChartRegularType := by
  intro K _ n G i
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (I G i) (t K n) * Ideal.Quotient.mk (I G i) a = 0 at hx
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨m, hm⟩ := mem_saturation_iff.mp hx
  exact mem_saturation_iff.mpr ⟨m + 1, by simpa [pow_succ, mul_assoc] using hm⟩

private theorem localizedQuotient {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] (M : Submonoid R) [IsLocalization M T] (H : Ideal R) :
    ∃ g : (R ⧸ H) →ₗ[R] (T ⧸ H.map (algebraMap R T)), IsLocalizedModule M g := by
  rw [← Ideal.localized'_eq_map T M H]
  refine ⟨H.toLocalizedQuotient' T M (Algebra.linearMap R T), inferInstance⟩

private theorem regularAtSaturation {H : Ideal (S K n)} {a : S K n}
    (h : IsSMulRegular ((S K n) ⧸ saturation H) (Ideal.Quotient.mk (saturation H) a)) :
    IsSMulRegular (L ⧸ H.map f) (f a) := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj U z
  have hax : f a * z ∈ H.map f := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hsa : a * b ∈ saturation H := by
    change f (a * b) ∈ H.map f
    rw [map_mul, ← hb, ← mul_assoc]
    exact (H.map f).mul_mem_right _ hax
  have hsb : b ∈ saturation H := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply h.right_eq_zero_of_smul
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hsa
  change f b ∈ H.map f at hsb
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units L s)).mp
    (by simpa only [mul_comm (f s) z, hb] using hsb)

private theorem regularChartPrefix (hadm : Admissible d V G) {i : ℕ} (hi : i ≤ G.length)
    (hproper : I G i ≠ ⊤) :
    IsRegular L ((G.take i).map f) := by
  refine ⟨?_, ?_⟩
  · apply (isWeaklyRegular_iff L _).mpr
    intro k hk
    simp only [List.length_map, List.length_take, Nat.min_eq_left hi] at hk
    have hkG : k < G.length := lt_of_lt_of_le hk hi
    have hker : (Ideal.ofList (((G.take i).map f).take k) • (⊤ : Submodule L L)) =
        ((J G k).map f : Submodule L L) := by
      change Ideal.ofList (((G.take i).map f).take k) * (⊤ : Ideal L) = (J G k).map f
      rw [Ideal.mul_top, ← List.map_take, List.take_take, Nat.min_eq_left hk.le, ← Ideal.map_ofList]
      rfl
    rw [hker]
    simp only [List.getElem_map, List.getElem_take]
    exact regularAtSaturation (H := J G k) (a := G[k]) (hadm.2 ⟨k, hkG⟩).2.2
  · rw [smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList]
    intro he
    apply hproper
    change ((J G i).map f).comap f = ⊤
    change ⊤ = (J G i).map f at he
    rw [← he, Ideal.comap_top]

private theorem eq_dim_of_height (p : Ideal (S K n)) [p.IsPrime]
    {i : ℕ} (hi : i ≤ n + 1) (h : p.height = i) :
    ringKrullDim (S K n ⧸ p) = ((n + 1 - i : ℕ) : WithBot ℕ∞) := by
  have hp : (p.height : WithBot ℕ∞) + ringKrullDim (S K n ⧸ p) =
      ((n + 1 : ℕ) : WithBot ℕ∞) := by
    simpa only [Nat.card_fin] using polynomialPrimeDimension K (Fin (n + 1)) p
  rw [h] at hp
  cases hd : ringKrullDim (S K n ⧸ p) with
  | bot => exact (WithBot.bot_ne_natCast _ (by simpa only [hd, WithBot.add_bot] using hp)).elim
  | coe e =>
    rw [hd, ← WithBot.coe_natCast, ← WithBot.coe_add, WithBot.coe_inj] at hp
    have he : (i : ℕ∞) + ((n + 1 - i : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hi]
    exact congrArg WithBot.some
      (ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top i) (hp.trans he.symm))

private theorem chartAssociated {H : Ideal (S K n)} {p : Ideal (S K n)}
    (hp : p ∈ associatedPrimes (S K n) ((S K n) ⧸ H)) (ht : t K n ∉ p) :
    (p.map f).comap f = p ∧ p.map f ∈ associatedPrimes L (L ⧸ H.map f) := by
  have : p.IsPrime := hp.isPrime
  have hcomap : (p.map f).comap f = p :=
    IsLocalization.under_map_of_isPrime_disjoint U L this
      ((Ideal.disjoint_powers_iff_notMem _ this.isRadical).mpr ht)
  obtain ⟨g, hg⟩ := localizedQuotient U H (T := L)
  exact ⟨hcomap, Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
    U g (p.map f) (by rw [hcomap]; exact hp)⟩

private theorem residualAssociatedHeight (hadm : Admissible d V G) {i : ℕ} (hi : i ≤ G.length)
    {p : Ideal (S K n)} (hp : p ∈ associatedPrimes (S K n) (A G i)) :
    p ∈ (I G i).minimalPrimes ∧ t K n ∉ p ∧ p.height = (i : ℕ∞) := by
  have ht : t K n ∉ p := by
    obtain ⟨hprime, x, hx⟩ := isAssociatedPrime_iff.mp hp
    intro ht
    have hz : Ideal.Quotient.mk (I G i) (t K n) • x = 0 := by
      rwa [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at ht
    have hzero := (residualChartRegular G i).right_eq_zero_of_smul hz
    exact hprime.ne_top (by simp [hx, hzero])
  have hproper : I G i ≠ ⊤ := by
    have hle := hp.annihilator_le
    rw [Submodule.annihilator_top, Ideal.annihilator_quotient] at hle
    exact ne_top_of_le_ne_top hp.isPrime.ne_top hle
  have ⟨hcomap, hass⟩ := chartAssociated hp ht
  rw [show (I G i).map f = _ from map_saturation _] at hass
  obtain ⟨hmin, hheight⟩ := regularCutAwayAssociatedHeight
    (polynomialCohenMacaulay K (n + 1)) (t K n) (G.take i)
    (regularChartPrefix hadm hi hproper) (p.map f) hass
  refine ⟨?_, ht, ?_⟩
  · change p ∈ (((J G i).map f).comap f).minimalPrimes
    rw [IsLocalization.minimalPrimes_comap U L]
    exact ⟨p.map f, hmin, hcomap⟩
  · simpa only [hcomap, List.length_take, Nat.min_eq_left hi] using hheight

theorem residualPure : residualPureType := by
  intro K _ n d V G hadm i hi hin p hp
  have : p.IsPrime := hp.isPrime
  obtain ⟨hmin, ht, hh⟩ := residualAssociatedHeight hadm hi hp
  exact ⟨hmin, ht, eq_dim_of_height p hin hh⟩

theorem cutEmbeddedOnHyperplane (hadm : Admissible d V G) (j : Fin G.length)
    (p : Ideal (S K n)) (hp : p ∈ associatedPrimes (S K n) (B G j))
    (hmin : p ∉ (cutIdeal G j).minimalPrimes) : t K n ∈ p := by
  by_contra ht
  obtain ⟨hc, ha⟩ := chartAssociated hp ht
  have hmap : (cutIdeal G j).map f = (J G (j.val + 1)).map f := by
    calc
      _ = (saturation (cutIdeal G j)).map f := (map_saturation _).symm
      _ = _ := (congrArg (Ideal.map f) (saturate_cut G j)).trans (map_saturation _)
  have hproper : I G (j.val + 1) ≠ ⊤ := by
    rw [← saturate_cut]
    have hle : (cutIdeal G j).map f ≤ p.map f := by
      simpa only [Submodule.annihilator_top, Ideal.annihilator_quotient] using ha.annihilator_le
    have hcontract : saturation (cutIdeal G j) ≤ (p.map f).comap f := Ideal.comap_mono hle
    exact ne_top_of_le_ne_top hp.isPrime.ne_top (hcontract.trans_eq hc)
  rw [hmap] at ha
  have hh := (regularCutAwayAssociatedHeight
    (polynomialCohenMacaulay K (n + 1)) (t K n) (G.take (j.val + 1))
    (regularChartPrefix hadm j.isLt hproper) (p.map f) ha).1
  change p.map f ∈ ((J G (j.val + 1)).map f).minimalPrimes at hh
  rw [← hmap, IsLocalization.minimalPrimes_map U L, Set.mem_preimage] at hh
  change (p.map f).comap f ∈ (cutIdeal G j).minimalPrimes at hh
  exact hmin (hc ▸ hh)

local notation "grading" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

private theorem proj_mul_chart_pow (a : S K n) (i m : ℕ) :
    GradedRing.proj grading (i + m) (a * t K n ^ m) =
      GradedRing.proj grading i a * t K n ^ m := by
  classical
  have ht : t K n ^ m ∈ grading m := MvPolynomial.isHomogeneous_X_pow 0 m
  have hcomponent (k : ℕ) :
      GradedRing.proj grading (i + m)
        ((DirectSum.decompose grading a k : S K n) * t K n ^ m) =
      if k = i then (DirectSum.decompose grading a k : S K n) * t K n ^ m else 0 := by
    have hmul : (DirectSum.decompose grading a k : S K n) * t K n ^ m ∈ grading (k + m) :=
      SetLike.GradedMul.mul_mem (SetLike.coe_mem _) ht
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem grading hmul, DirectSum.coe_of_apply]
    rcases eq_or_ne k i with rfl | hne
    · simp
    · simp [hne]
  conv_lhs => rw [← DirectSum.sum_support_decompose grading a, Finset.sum_mul, map_sum]
  simp_rw [hcomponent]
  rw [Finset.sum_eq_single i]
  · simp [GradedRing.proj_apply]
  · intro b _ hbi
    simp [hbi]
  · intro hi
    have hx : DirectSum.decompose grading a i = 0 :=
      DFinsupp.notMem_support_iff.mp hi
    simp [hx]

private theorem saturationHomogeneous {H : Ideal (S K n)} (hH : H.IsHomogeneous grading) :
    (saturation H).IsHomogeneous grading := by
  intro i a ha
  obtain ⟨m, hm⟩ := mem_saturation_iff.mp ha
  have h := hH (i + m) (by simpa only [mul_comm] using hm : a * t K n ^ m ∈ H)
  rw [← GradedRing.proj_apply, proj_mul_chart_pow] at h
  exact mem_saturation_iff.mpr ⟨m, by rwa [mul_comm]⟩

theorem cutHomogeneous : cutHomogeneousType := by
  intro K _ n d V G hadm j
  apply Ideal.IsHomogeneous.sup
  · apply saturationHomogeneous
    apply Ideal.homogeneous_span
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.length_take] at hk
    have hkG : k < G.length := lt_of_lt_of_le hk (Nat.min_le_right _ _)
    rw [List.getElem_take]
    exact ⟨d, hadm.1 (hadm.2 ⟨k, hkG⟩).1⟩
  · apply Ideal.homogeneous_span
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact ⟨d, hadm.1 (hadm.2 j).1⟩

private theorem minimalAssociated {R : Type*} [CommRing R] [IsNoetherianRing R]
    {H p : Ideal R} (hp : p ∈ H.minimalPrimes) : p ∈ associatedPrimes R (R ⧸ H) := by
  apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
  rwa [Ideal.annihilator_quotient]

private theorem cutGeneratorAvoids (hadm : Admissible d V G) (j : Fin G.length)
    {r : Ideal (S K n)} (hr : r ∈ (I G j.val).minimalPrimes) : G.get j ∉ r := by
  have h : IsSMulRegular (A G j.val) (G.get j) :=
    (isSMulRegular_algebraMap_iff (A G j.val)).mp (hadm.2 j).2.2
  apply h.notMem_of_mem_minimalPrimes
  rwa [Ideal.annihilator_quotient]

private theorem cutMinimalHeight (hadm : Admissible d V G) (j : Fin G.length)
    {p : Ideal (S K n)} (hp : p ∈ (cutIdeal G j).minimalPrimes) :
    p.height = ((j.val + 1 : ℕ) : ℕ∞) := by
  have hprime : p.IsPrime := hp.isPrime
  have hIp : I G j.val ≤ p := le_sup_left.trans hp.le
  obtain ⟨r, hr, hrp⟩ := Ideal.exists_minimalPrimes_le hIp
  have : r.IsPrime := hr.isPrime
  have hrh := (residualAssociatedHeight hadm j.isLt.le (minimalAssociated hr)).2.2
  have hmem : G.get j ∈ p := (le_sup_right.trans hp.le) (Ideal.subset_span (Set.mem_singleton _))
  have hlt : r < p := lt_of_le_of_ne hrp fun e => cutGeneratorAvoids hadm j hr (e ▸ hmem)
  have hsmall : p ∈ (r ⊔ Ideal.span {G.get j}).minimalPrimes := by
    refine ⟨⟨hprime, sup_le hrp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))⟩, ?_⟩
    intro q hq hqp
    exact hp.2 ⟨hq.1, sup_le ((hr.le.trans le_sup_left).trans hq.2)
      (le_sup_right.trans hq.2)⟩ hqp
  have hrel := (relativePrimeDimension K (S K n) r p hrp).2
  have hupper := Ideal.map_height_le_one_of_mem_minimalPrimes hsmall
  have hlower := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hrh] at hlower hrel
  rw [Nat.cast_add, Nat.cast_one]
  exact le_antisymm (hrel ▸ add_le_add_right hupper _) hlower

theorem cutPureMinimal : cutPureMinimalType := by
  intro K _ n d V G hadm j hj p hp
  have : p.IsPrime := hp.isPrime
  simpa only [Nat.succ_sub_succ] using
    eq_dim_of_height p (Nat.succ_le_succ hj) (cutMinimalHeight hadm j hp)

/-- The dimension of a nonzero quotient with equidimensional minimal primes. -/
private theorem dimension_of_minimal_primes {R : Type*} [CommRing R] {H : Ideal R}
    (hH : H ≠ ⊤) (m : ℕ) (hd : ∀ p ∈ H.minimalPrimes, ringKrullDim (R ⧸ p) = m) :
    ringKrullDim (R ⧸ H) = m := by
  obtain ⟨r, hr⟩ := H.nonempty_minimalPrimes hH
  refine le_antisymm ?_ ?_
  · rw [AdvCommAlg.CohenMacaulay.quotient_dimension_eq_iSup_coheight H hH,
      ← WithBot.coe_natCast, WithBot.coe_le_coe, iSup_le_iff]
    intro p
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (J := p.1.asIdeal) p.2
    let q' : PrimeSpectrum R := ⟨q, hq.isPrime⟩
    refine (Order.coheight_anti (show q' ≤ p.1 from hqp)).trans ?_
    have he : (Order.coheight q' : WithBot ℕ∞) = ringKrullDim (R ⧸ q) := by
      rw [Order.coheight_eq_krullDim_Ici, ringKrullDim_quotient]
      rfl
    exact WithBot.coe_le_coe.mp (he.trans (hd q hq) |>.le)
  · rw [← hd r hr]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hr.le)
      (Ideal.Quotient.factor_surjective hr.le)

theorem residualDimension (hadm : Admissible d V G) {i : ℕ} (hi : i ≤ G.length)
    (hin : i ≤ n + 1) (hproper : I G i ≠ ⊤) :
    ringKrullDim (A G i) = ((n + 1 - i : ℕ) : WithBot ℕ∞) :=
  dimension_of_minimal_primes hproper _ fun p hp =>
    (residualPure hadm hi hin p (minimalAssociated hp)).2.2

theorem cutDimension (hadm : Admissible d V G) (j : Fin G.length) (hj : j.val ≤ n)
    (hproper : cutIdeal G j ≠ ⊤) :
    ringKrullDim (B G j) = ((n - j.val : ℕ) : WithBot ℕ∞) :=
  dimension_of_minimal_primes hproper _ fun p hp => cutPureMinimal hadm j hj p hp

/-- A radical in the primary decomposition is isolated exactly when it is
minimal over the cut ideal after contraction. -/
theorem isolated_iff_minimal {H : Ideal (S K n)} {s : Finset (Ideal (S K n ⧸ H))}
    (hs : IsDecomposition H s) {D : Ideal (S K n ⧸ H)} (hD : D ∈ s) :
    IsIsolated s D ↔ D.radical.comap (Ideal.Quotient.mk H) ∈ H.minimalPrimes := by
  let π := Ideal.Quotient.mk H
  have hpD : D.radical.IsPrime := Ideal.isPrime_radical (hs.2.1 D hD).1
  have hminimal (q : Ideal (S K n ⧸ H)) (hq : q ∈ minimalPrimes (S K n ⧸ H)) :
      ∃ D' ∈ s, D'.radical = q := by
    have hle : s.inf id ≤ q := hs.2.2.1.trans_le bot_le
    obtain ⟨D', hD', hD'q⟩ := hq.isPrime.inf_le'.mp hle
    have hrad := hq.isPrime.radical_le_iff.mpr hD'q
    exact ⟨D', hD', hrad.antisymm
      (hq.2 ⟨Ideal.isPrime_radical (hs.2.1 D' hD').1, bot_le⟩ hrad)⟩
  rw [Ideal.minimalPrimes_eq_comap]
  constructor
  · intro hi
    refine ⟨D.radical, ⟨⟨hpD, bot_le⟩, ?_⟩, rfl⟩
    intro q hq hqD
    have : q.IsPrime := hq.1
    obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le (J := q) bot_le
    obtain ⟨D', hD', rfl⟩ := hminimal r hr
    exact (hi D' hD' (hrq.trans hqD)).trans hrq
  · rintro ⟨q, hq, he⟩
    have he' : q = D.radical := Ideal.comap_injective_of_surjective π
      Ideal.Quotient.mk_surjective he
    subst q
    intro D' hD' hle
    exact hq.2 ⟨Ideal.isPrime_radical (hs.2.1 D' hD').1, bot_le⟩ hle

/-- Every embedded primary component is on the hyperplane. -/
theorem embeddedRadicalOnHyperplane (hadm : Admissible d V G) (j : Fin G.length)
    {s : Finset (Ideal (B G j))} (hs : IsDecomposition (cutIdeal G j) s)
    {D : Ideal (B G j)} (hD : D ∈ s) (he : ¬ IsIsolated s D) :
    Ideal.Quotient.mk (cutIdeal G j) (t K n) ∈ D.radical := by
  have ha : D.radical ∈ associatedPrimes (B G j) (B G j) := by
    rw [JointGeometry.Primary.associatedPrimes_of_decomposition hs]
    exact ⟨D, hD, rfl⟩
  let π := Ideal.Quotient.mk (cutIdeal G j)
  obtain ⟨hp, x, hx⟩ := ha
  have hc : D.radical.comap π ∈ associatedPrimes (S K n) (B G j) := by
    refine ⟨hp.comap _, x, ?_⟩
    rw [show D.radical = _ from hx, Ideal.comap_radical]
    congr 1
  exact cutEmbeddedOnHyperplane hadm j _ hc (fun hm => he ((isolated_iff_minimal hs hD).mpr hm))

private theorem quotientPrimeChain {R : Type*} [CommRing R] {H p q : Ideal R}
    [p.IsPrime] (hHp : H ≤ p) (hpq : p < q) :
    p.map (Ideal.Quotient.mk H) < q.map (Ideal.Quotient.mk H) := by
  apply lt_of_le_of_ne (Ideal.map_mono hpq.le)
  intro he
  have hh := congrArg (Ideal.comap (Ideal.Quotient.mk H)) he
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr hHp, sup_eq_left.mpr (hHp.trans hpq.le)] at hh
  exact hpq.ne hh

theorem discardedSupport : discardedSupportType := by
  classical
  intro K _ n d V G hadm j s hs
  dsimp only
  intro p hp
  let H := cutIdeal G j
  let τ := Ideal.Quotient.mk H (t K n)
  have hE : E τ s ≤ Module.annihilator (B G j) (C τ s) := by
    intro x hx
    apply Module.mem_annihilator.mpr
    intro y
    apply Subtype.ext
    change x * (y : B G j) = 0
    apply Ideal.mem_bot.mp
    rw [← P_inf_Q_inf_E hs]
    exact ⟨(C τ s).mul_mem_left x y.property, (E τ s).mul_mem_right _ hx⟩
  have hEp := hE.trans (Module.annihilator_le_of_mem_support hp)
  change (s.filter fun D => τ ∈ D.radical ∧ ¬ IsIsolated s D).inf id ≤ p.asIdeal at hEp
  obtain ⟨D, hD, hDp⟩ := p.isPrime.inf_le'.mp hEp
  obtain ⟨hDs, hτ, hD'⟩ := Finset.mem_filter.mp hD
  have hDrp := (p.isPrime.radical_le_iff.mpr hDp : D.radical ≤ p.asIdeal)
  refine ⟨hDrp hτ, ?_⟩
  obtain ⟨D', hD's, hD'D, hnDD'⟩ :
      ∃ D' ∈ s, D'.radical ≤ D.radical ∧ ¬ D.radical ≤ D'.radical := by
    by_contra! h
    exact hD' (fun D' hs hle => h D' hs hle)
  have hstrict : D'.radical < p.asIdeal :=
    lt_of_lt_of_le (lt_of_le_not_ge hD'D hnDD') hDrp
  let q := D'.radical.comap (Ideal.Quotient.mk H)
  let z := p.asIdeal.comap (Ideal.Quotient.mk H)
  have hrad : D'.radical.IsPrime := Ideal.isPrime_radical (hs.2.1 D' hD's).1
  have hq : q.IsPrime := hrad.comap _
  have hz : z.IsPrime := p.isPrime.comap _
  have hqz : q < z :=
    lt_of_le_of_ne (Ideal.comap_mono hstrict.le) (fun he =>
      hstrict.ne (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective he))
  have hHq : H ≤ q := Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
  have hIq : I G j.val ≤ q := le_sup_left.trans hHq
  obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le hIq
  have hr' : r.IsPrime := hr.isPrime
  have hxr : G.get j ∉ r := cutGeneratorAvoids hadm j hr
  have hxq : G.get j ∈ q := (le_sup_right.trans hHq) (Ideal.subset_span (Set.mem_singleton _))
  have hrq' : r < q := lt_of_le_of_ne hrq fun h => hxr (h ▸ hxq)
  let π := Ideal.Quotient.mk (I G j.val)
  have prm {w : Ideal (S K n)} [w.IsPrime] (hw : I G j.val ≤ w) :
      (w.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (Ideal.mk_ker.trans_le hw)
  have := prm hr.le
  have := prm hIq
  have := prm (hIq.trans hqz.le)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (quotientPrimeChain hr.le hrq')
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (quotientPrimeChain hIq hqz)
  calc
    2 = (0 : ℕ∞) + 1 + 1 := by norm_num
    _ ≤ (r.map π).height + 1 + 1 := by gcongr; exact bot_le
    _ ≤ (q.map π).height + 1 := add_le_add_left h1 _
    _ ≤ (z.map π).height := h2

end
end JointGeometry.Purity
