import Mathlib.RingTheory.Regular.IsSMulRegular
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaNormalRecovery
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNormalCover
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry Opposite CategoryTheory TopologicalSpace
open scoped nonZeroDivisors TensorProduct
open GeoVolumeTwo.EtaNormalCover AdvCommAlg.Normality
universe u
noncomputable section
namespace GeoVolumeTwo.EtaNormalRecovery
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open private Chart.normal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNormalCover
section
variable {R : Type u} [CommRing R]
set_option quotPrecheck false
local notation "Sec" U:max => ((Spec.structureSheaf R).obj.obj (op U))
private def res {U V : Opens (PrimeSpectrum R)} (h : V ≤ U) :
    Sec U →+* Sec V :=
  ((Spec.structureSheaf R).obj.map (homOfLE h).op).hom

private lemma res_const {U V : Opens (PrimeSpectrum R)} (h : V ≤ U) (x : R) :
    res h (algebraMap R (Sec U) x) = algebraMap R (Sec V) x := rfl

private lemma res_inj (a c : R) (ha : IsRegular a)
    (h : PrimeSpectrum.basicOpen (a*c) ≤ PrimeSpectrum.basicOpen c) :
    Function.Injective (res h) := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj c z
  have he := congrArg (res h) hx
  rw [map_mul, hz, zero_mul, res_const] at he
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (a*c)
    (he.symm.trans (map_zero _).symm)
  rw [mul_pow, mul_assoc, mul_zero] at hk
  have hcx : c^k * x = 0 := (ha.pow k).left (hk.trans (mul_zero _).symm)
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Sec (PrimeSpectrum.basicOpen c)) c
  apply (hu.pow n).mul_left_inj.mp
  rw [hx, zero_mul]
  apply (hu.pow k).mul_right_inj.mp
  rw [← map_pow, ← map_mul, hcx, map_zero, mul_zero]

private lemma restrict_inj {ι : Type u} (f : ι → R) (i : ι) (ha : IsRegular (f i)) :
    Function.Injective (res (le_iSup (fun j => PrimeSpectrum.basicOpen (f j)) i)) := by
  intro s t e
  apply (Spec.structureSheaf R).eq_of_locally_eq (fun j => PrimeSpectrum.basicOpen (f j))
  intro j
  have h₁ : PrimeSpectrum.basicOpen (f i * f j) ≤ PrimeSpectrum.basicOpen (f i) := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
  have h₂ : PrimeSpectrum.basicOpen (f i * f j) ≤ PrimeSpectrum.basicOpen (f j) := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_right
  apply res_inj _ _ ha h₂
  exact congrArg (res h₁) e

/-- A denominator on D(a) clears on the entire union by injectivity.
A second open detects divisibility by that denominator. -/
lemma sections_of_pair {ι : Type u} (f : ι → R) (i : ι) (ha : IsRegular (f i))
    (hp : ∀ n : ℕ, ∃ j, ∀ (m : ℕ) (x : R), f i ^ n ∣ f j ^ m * x → f i ^ n ∣ x) :
    Function.Bijective (algebraMap R (Sec (⨆ j, PrimeSpectrum.basicOpen (f j)))) := by
  let U := ⨆ j, PrimeSpectrum.basicOpen (f j)
  let r (j : ι) := res (le_iSup (fun k => PrimeSpectrum.basicOpen (f k)) j)
  have hin : Function.Injective (algebraMap R (Sec U)) := by
    intro x y h
    have h' := congrArg (r i) h
    dsimp only [r] at h'
    rw [res_const, res_const] at h'
    obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (f i) h'
    exact (ha.pow k).left hk
  refine ⟨hin, fun s => ?_⟩
  obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj (f i) (r i s)
  have e : s * algebraMap R (Sec U) (f i ^ n) = algebraMap R (Sec U) x := by
    apply restrict_inj f i ha
    rw [map_mul, res_const, res_const, map_pow]
    exact hx
  obtain ⟨j,hj⟩ := hp n
  obtain ⟨m,y,hy⟩ := IsLocalization.Away.surj (f j) (r j s)
  have H := congrArg (r j) e
  dsimp only [r] at H hy
  rw [map_mul, res_const, res_const] at H
  have E : algebraMap R (Sec (PrimeSpectrum.basicOpen (f j))) (f j ^ m * x) =
      algebraMap R _ (f i ^ n * y) := by
    rw [map_mul, map_mul, ← H, ← hy, map_pow]
    ring
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (f j) E
  have hdiv : f i ^ n ∣ x := by
    apply hj (k+m)
    rw [pow_add, mul_assoc, hk]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨z,rfl⟩ := hdiv
  refine ⟨z, restrict_inj f i ha ?_⟩
  rw [res_const]
  apply ((IsLocalization.Away.algebraMap_isUnit
    (S := Sec (PrimeSpectrum.basicOpen (f i))) (f i)).pow n).mul_left_inj.mp
  change _ = r i s * _
  rw [hx, map_mul, map_pow, mul_comm]
end

/-- The equational criterion transfers cancellation modulo a principal ideal. -/
lemma flat_dvd {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] [Module.Flat A S]
    (a b : A) (h : IsSMulRegular (A ⧸ Ideal.span {a}) b) (x : S)
    (hx : algebraMap A S a ∣ algebraMap A S b * x) : algebraMap A S a ∣ x := by
  obtain ⟨y,hy⟩ := hx
  have e : ∑ i : Fin 2, (![b,-a] i) • (![x,y] i) = 0 := by
    simp [Fin.sum_univ_two, Algebra.smul_def, hy]
  obtain ⟨k,c,z,hc,hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := ![b,-a]) (x := ![x,y]) e
  have he : x = ∑ j, c 0 j • z j := hc 0
  rw [he]
  apply Finset.dvd_sum
  intro j _
  have hj := hz j
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hj
  have hd : a ∣ c 0 j := Ideal.mem_span_singleton.mp
    (mem_of_isSMulRegular_quotient_of_smul_mem h
      (Ideal.mem_span_singleton.mpr ⟨c 1 j,hj⟩))
  rw [Algebra.smul_def]
  exact dvd_mul_of_dvd_left (map_dvd _ hd) _

/-- Descend inside a component through the given prime. Regularity keeps the
base embedded in the domain quotient by the corresponding minimal prime. -/
lemma integralGoingDown (B A : Type u) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [CommRing A] [Algebra B A] [Algebra.IsIntegral B A]
    (hr : ∀ b : B, b ≠ 0 → algebraMap B A b ∈ A⁰) : Algebra.HasGoingDown B A := by
  constructor
  intro p _ Q _ h
  obtain ⟨q,hq,hqQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ Q)
  have : q.IsPrime := hq.1.1
  have : FaithfulSMul B (A ⧸ q) := by
    apply (faithfulSMul_iff_algebraMap_injective ..).mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    by_contra hn
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hq)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb) (hr b hn)
  let J := Q.map (Ideal.Quotient.mk q)
  have : J.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqQ
  have e : J.under A = Q := Ideal.comap_map_mk hqQ
  have h' : p < J.under B := by
    rw [← Ideal.under_under (B := A), e]
    exact h
  obtain ⟨P,hP,hp,hL⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt J h'
  refine ⟨P.under A, (Ideal.comap_mono hP).trans_eq e, inferInstance, ⟨?_⟩⟩
  rw [Ideal.under_under]
  exact hL.over

section
variable (D A : Type u) [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [CommRing A] [IsNoetherianRing A] [Algebra D A] [Algebra.HasGoingDown D A]

/-- The associated primes of a regular principal quotient have height at most
one by S₂. Going down and prime avoidance give the second element in D. -/
lemma secondElement (hd : 2 ≤ ringKrullDim D) (hn : AdvCommAlg.Normality.IsNormal A)
    (a : A) (ha : a ∈ A⁰) :
    ∃ b : IsLocalRing.maximalIdeal D,
      IsSMulRegular (A ⧸ Ideal.span {a}) (algebraMap D A b) := by
  let Q := A ⧸ Ideal.span {a}
  by_contra! h
  have hs : (IsLocalRing.maximalIdeal D : Set D) ⊆
      ⋃ p ∈ associatedPrimes A Q, (p.under D : Set D) := by
    intro b hb
    have hb' : algebraMap D A b ∈ ⋃ p ∈ associatedPrimes A Q, (p : Set A) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]
      exact h ⟨b,hb⟩
    obtain ⟨p,hp,hbp⟩ := Set.mem_iUnion₂.mp hb'
    exact Set.mem_iUnion₂.mpr ⟨p,hp,hbp⟩
  obtain ⟨p,hp,hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite A Q)
    (f := fun p => p.under D) ⊥ ⊥ (fun p hp _ _ => hp.isPrime.comap _)).mp hs
  have : p.IsPrime := hp.isPrime
  have he : IsLocalRing.maximalIdeal D = p.under D :=
    (IsLocalRing.maximalIdeal.isMaximal D).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
  have : p.LiesOver (IsLocalRing.maximalIdeal D) := ⟨he⟩
  have hh := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (IsLocalRing.maximalIdeal D) p
  have hi := associatedPrime_quotient_height_le_one A ((serreCriterion A).mp hn).2 a ha
    ⟨p,hp.isPrime⟩ hp
  have hl : (IsLocalRing.maximalIdeal D).height ≤ (1 : ℕ∞) :=
    (le_self_add.trans_eq hh.symm).trans hi
  have hdim : ringKrullDim D ≤ 1 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr hl
  exact (by norm_num : ¬ (2 : WithBot ℕ∞) ≤ 1) (hd.trans hdim)

lemma allFlat (hd : 2 ≤ ringKrullDim D) (hn : AdvCommAlg.Normality.IsNormal A)
    (hr : ∀ d : D, d ≠ 0 → algebraMap D A d ∈ A⁰)
    (S : Type u) [CommRing S] [Algebra A S] [Module.Flat A S] :
    Recovered ((algebraMap A S).comp (algebraMap D A)) := by
  have hne : IsLocalRing.maximalIdeal D ≠ ⊥ := by
    intro e
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, e, Ideal.height_bot] at hd
    norm_num at hd
  obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hreg := hr a ha0
  have hflat : IsSMulRegular S (algebraMap A S (algebraMap D A a)) :=
    IsSMulRegular.of_flat (show IsSMulRegular A (algebraMap D A a) from
      (isRegular_iff_mem_nonZeroDivisors.mpr hreg).left)
  unfold Recovered
  apply sections_of_pair _ (⟨a,ha⟩ : IsLocalRing.maximalIdeal D)
    (isLeftRegular_iff_isRegular.mp hflat)
  intro n
  obtain ⟨b,hb⟩ := secondElement D A hd hn _ (pow_mem hreg n)
  refine ⟨b, fun m x hx => ?_⟩
  simp only [RingHom.comp_apply, ← map_pow (algebraMap A S)] at hx ⊢
  exact flat_dvd _ _ (hb.pow m) x hx
end

/-- Cancellation can be checked coordinatewise in the generic fields. -/
lemma chartRegular {B C : Type u} [CommRing B] [IsDomain B] [CommRing C] [Algebra B C]
    (hc : Chart B C) (b : B) (hb : b ≠ 0) :
    algebraMap B (integralClosure B C) b ∈ (integralClosure B C)⁰ := by
  obtain ⟨ι,fi,L,fl,ak,ab,st,_,a,ha,_,_⟩ := hc
  apply isRegular_iff_mem_nonZeroDivisors.mp
  apply isLeftRegular_iff_isRegular.mp
  intro x y e
  apply Subtype.ext
  apply ha
  replace e := congrArg Subtype.val e
  change algebraMap B C b * x.val = algebraMap B C b * y.val at e
  have he := congrArg a e
  rw [map_mul, map_mul, a.commutes] at he
  funext i
  have hin : Function.Injective (algebraMap B (L i)) := by
    rw [IsScalarTower.algebraMap_eq B (FractionRing B) (L i)]
    exact (algebraMap (FractionRing B) (L i)).injective.comp
      (IsFractionRing.injective B (FractionRing B))
  have hne : algebraMap B (L i) b ≠ 0 := fun h => hb (hin (h.trans (map_zero _).symm))
  exact mul_left_cancel₀ hne (congrFun he i)

theorem recovery : Specs.GeoVolumeTwo.EtaNormalRecovery.recovery.{u} := by
  intro D B C _ _ _ _ _ _ _ _ _ _ _ _ _ hd hc
  let N := integralClosure B C
  have : Module.Finite B N := hc.finite
  have : IsNoetherianRing N := IsNoetherianRing.of_finite B N
  have hn : AdvCommAlg.Normality.IsNormal N := Chart.normal hc
  have hr := chartRegular hc
  have : Algebra.HasGoingDown B N := integralGoingDown B N hr
  let := ((algebraMap B N).comp (algebraMap D B)).toAlgebra
  have : IsScalarTower D B N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.HasGoingDown D N := Algebra.HasGoingDown.trans D B N
  have hr' : ∀ d : D, d ≠ 0 → algebraMap D N d ∈ N⁰ := by
    intro d h
    apply hr (algebraMap D B d)
    exact fun e => h (FaithfulSMul.algebraMap_injective D B (e.trans (map_zero _).symm))
  have H := allFlat D N hd hn hr'
  exact ⟨H N, H, fun T _ _ _ => H (N ⊗[B] T)⟩

end GeoVolumeTwo.EtaNormalRecovery
