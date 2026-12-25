import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Line
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Induction
import MathGenome.Internal.AlgebraCore.P103.Ch06.LinearGradedNormalization
import MathGenome.Internal.AlgebraCore.P103.Ch06.HilbertAnnihilatorQuotient
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Line

open Specs.JointGeometry.Line
open Specs.JointGeometry.Residual
open Specs.JointGeometry.GEO02.Filtration (localLength)
open RingTheory.Sequence
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1000000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
  {G : List (S K n)}

local notation "𝒮" => S K n
local notation "grading" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

open private J_succ from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Induction

open private nextCohomologyBound quotientBotCohomology from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Induction

private theorem chart_eq_before (ha : Admissible d V G)
    (j : Fin G.length) (s : ∀ i : Fin G.length, Finset (Ideal (B G i)))
    (hj : j.val + 2 = n) (hs : ExceptionalPattern G j s) :
    ∀ i ≤ j.val, I G i = J G i := by
  have hstep : ∀ i ≤ j.val, JointGeometry.Discard.localCohomologyBound G i 0 ∧
      ∀ x ∈ I G i, t K n ^ 0 * x ∈ J G i := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · intro L _ _ q hq x
        exact (quotientBotCohomology (I G 0) L (Residual.I_zero G) q hq
          (GEO02_D03_A02_Cohomology.localCohomologyBelowHeight
            (polynomialCohenMacaulay K (n + 1)) L q)).elim _ _
      · intro x hx
        change x ∈ Residual.I G 0 at hx
        rw [Residual.I_zero] at hx
        change t K n ^ 0 * x ∈ Residual.J G 0
        simpa only [Residual.J_zero, pow_zero, one_mul] using hx
    | succ i ih =>
      intro hi
      let q : Fin G.length := ⟨i, by have := j.isLt; omega⟩
      have hq : q.val < j.val := by dsimp [q]; omega
      have hqn : q.val < n := by omega
      obtain ⟨hc, hr⟩ := ih (by omega)
      have hdec := hs.1 q hq.le
      have hzero := hs.2.1 q hq
      have hC := nextCohomologyBound ha q hqn (s q) hdec 0 hc
      have hP := JointGeometry.Discard.residualIdealAnnihilated ha q hqn (s q) hdec 0 hc
      change Residual.k (Residual.cutIdeal G q) (s q) = 0 at hzero
      rw [hzero] at hC
      change k (cutIdeal G q) (s q) = 0 at hzero
      rw [hzero] at hP
      change JointGeometry.Discard.localCohomologyBound G (i + 1) 0 at hC
      exact ⟨hC, Induction.saturationStep G q (s q) hdec 0 0 hr hP⟩
  intro i hi
  apply le_antisymm
  · intro x hx
    simpa only [pow_zero, one_mul] using (hstep i hi).2 x hx
  · intro x hx
    exact Residual.mem_saturation_iff.mpr ⟨0, by simpa using hx⟩

private theorem prefixRegular (ha : Admissible d V G) {m : ℕ} (hm : m ≤ G.length)
    (heq : ∀ i < m, I G i = J G i) (hproper : J G m ≠ ⊤) :
    IsRegular 𝒮 (G.take m) := by
  refine ⟨?_, ?_⟩
  · apply (isWeaklyRegular_iff _ _).mpr
    intro i hi
    simp only [List.length_take, Nat.min_eq_left hm] at hi
    have hI : (Ideal.ofList ((G.take m).take i) • (⊤ : Submodule 𝒮 𝒮)) =
        (I G i : Submodule 𝒮 𝒮) := by
      change Ideal.ofList ((G.take m).take i) * (⊤ : Ideal 𝒮) = _
      rw [Ideal.mul_top, List.take_take, Nat.min_eq_left hi.le, heq i hi]
      rfl
    rw [hI]
    let q : Fin G.length := ⟨i, hi.trans_le hm⟩
    have hr := (ha.2 q).2.2
    change IsSMulRegular (A G i) (Ideal.Quotient.mk (I G i) G[i]) at hr
    simp only [List.getElem_take]
    intro x y h
    apply hr
    exact h
  · rw [smul_eq_mul, Ideal.mul_top]
    exact hproper.symm

theorem exceptionalCompleteIntersection : exceptionalCompleteIntersectionType := by
  intro K _ n d V G _ _ ha j s hj hs
  have he := chart_eq_before ha j s hj hs
  have hjn : j.val + 1 = n - 1 := by omega
  have hcut : cutIdeal G j = J G (n - 1) := by
    rw [← hjn]
    change cutIdeal G j = Residual.J G (j.val + 1)
    rw [J_succ]
    change cutIdeal G j = J G j.val ⊔ Ideal.span {G.get j}
    unfold cutIdeal
    rw [he j.val le_rfl]
  have hproper : cutIdeal G j ≠ ⊤ := by
    intro h
    have : Subsingleton (B G j) := Ideal.Quotient.subsingleton_iff.mpr h
    have : Subsingleton (B G j ⧸ Q (Ideal.Quotient.mk (cutIdeal G j) (t K n)) (s j)) :=
      Function.Surjective.subsingleton Ideal.Quotient.mk_surjective
    have hz : k (cutIdeal G j) (s j) = 0 := Residual.degree_zero_ring _
    exact Nat.zero_ne_one (hz.symm.trans hs.2.2)
  have hn : j.val ≤ n := by omega
  refine ⟨he, hcut, prefixRegular ha (by have := j.isLt; omega)
    (fun i hi => he i (by omega)) (hcut ▸ hproper), ?_⟩
  have hr := Purity.cutDimension ha j hn hproper
  rw [show n - j.val = 2 by omega] at hr
  exact hr


open private componentIdeal component_radical component_primary selected_all localized_selected
  selected_le_minimal cut_multiplicity_data selected_degree_sum cut_degree_Q infinityComponents
  mem_infinityComponents localLength_quotient component_local_pow_mem quotientMultiplicity
  eventuallyNat from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Accounting
open private eventualPolynomial_unique from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Residual

private theorem primaryComponentsIsolated (j : Fin G.length)
    {s : Finset (Ideal (B G j))} (hs : IsDecomposition (cutIdeal G j) s)
    {m : ℕ} (heq : cutIdeal G j = J G m) (hr : IsRegular 𝒮 (G.take m)) :
    ∀ D ∈ s, IsIsolated s D := by
  intro D hD
  apply (Purity.isolated_iff_minimal hs hD).mpr
  have hAss : D.radical ∈ associatedPrimes (B G j) (B G j) := by
    rw [Primary.associatedPrimes_of_decomposition hs]
    exact ⟨D, hD, rfl⟩
  obtain ⟨hp, x, hx⟩ := hAss
  have hc : D.radical.comap (Ideal.Quotient.mk (cutIdeal G j)) ∈
      associatedPrimes 𝒮 (B G j) := by
    refine ⟨hp.comap _, x, ?_⟩
    rw [show D.radical = _ from hx, Ideal.comap_radical]
    congr 1
  generalize hP : D.radical.comap (Ideal.Quotient.mk (cutIdeal G j)) = p at hc ⊢
  change cutIdeal G j = Ideal.ofList (G.take m) at heq
  change p ∈ associatedPrimes 𝒮 (𝒮 ⧸ cutIdeal G j) at hc
  rw [heq] at hc ⊢
  exact (regularCutAssociatedHeight (polynomialCohenMacaulay K (n + 1)) _ hr _ hc).1

private theorem annihilator_of_prime_component {R : Type*} [CommRing R]
    (s : Finset (Ideal R)) (D : Ideal R) (τ : R)
    (hτ : τ ∈ D)
    (hunique : ∀ E ∈ s, τ ∈ E.radical ↔ E = D)
    (hprimary : ∀ E ∈ s, E.IsPrimary)
    (hinf : s.inf id = ⊥) :
    P τ s = Module.annihilator R D := by
  classical
  ext x
  rw [Module.mem_annihilator]
  change x ∈ (s.filter (fun E => τ ∉ E.radical)).inf id ↔ _
  simp only [Finset.inf_eq_iInf, Ideal.mem_iInf, Finset.mem_filter, id_eq]
  constructor
  · intro hx y
    have hxy : x * (y : R) ∈ s.inf id := by
      simp only [Finset.inf_eq_iInf, Ideal.mem_iInf, id_eq]
      intro E hE
      by_cases he : E = D
      · subst E
        exact D.mul_mem_left _ y.property
      · exact E.mul_mem_right _ (hx E ⟨hE, fun ht => he ((hunique E hE).mp ht)⟩)
    rw [hinf] at hxy
    exact Subtype.ext (Ideal.mem_bot.mp hxy)
  · intro hx E hE
    have hnot : ¬ D ≤ E.radical := fun hh => hE.2 (hh hτ)
    obtain ⟨y, hy, hyE⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hxy : x * y ∈ E := by
      have h := congrArg Subtype.val (hx ⟨y, hy⟩)
      change x * y = 0 at h
      rw [h]
      exact E.zero_mem
    exact ((Ideal.isPrimary_iff.mp (hprimary E hE.1)).2 hxy).resolve_right hyE

private theorem length_pos_at_quotient {H : Ideal 𝒮} (p : PrimeSpectrum 𝒮)
    (hp : H ≤ p.asIdeal) : 0 < localLength (M := 𝒮 ⧸ H) p := by
  have h : p ∈ Module.support 𝒮 (𝒮 ⧸ H) := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient, PrimeSpectrum.mem_zeroLocus]
    exact hp
  have := Module.mem_support_iff.mp h
  unfold localLength
  exact @Module.length_pos (Localization.AtPrime p.asIdeal)
    (LocalizedModule p.asIdeal.primeCompl (𝒮 ⧸ H)) _ _
    (IsLocalizedModule.module p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (𝒮 ⧸ H))) inferInstance

private theorem degree_of_eventualPolynomial {H : Ideal 𝒮} (hH : H.IsHomogeneous grading)
    {l e : ℕ} (hl : 0 < l) (hd : ringKrullDim (𝒮 ⧸ H) = (l : WithBot ℕ∞))
    {q : Polynomial ℚ}
    (hq : _root_.P103.HilbertSerreLength.EventuallyPolynomial
      (Specs.JointGeometry.GEO02.C04_05_Dimension.standardFieldHilbertFunction H) q)
    (he : Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt l q = (e : ℚ)) :
    degree (Ideal.Quotient.mkₐ K H) = e := by
  obtain ⟨_, p, hp, hpd, _, hpe⟩ := quotientMultiplicity hH hl hd
  have hq' := eventuallyNat (a := hilbertFunction (Ideal.Quotient.mkₐ K H))
    (fun j => by
      unfold Specs.JointGeometry.GEO02.C04_05_Dimension.standardFieldHilbertFunction
      rw [Specs.JointGeometry.GEO02.GradedPieces.idealQuotientPiece]
      simp only [Specs.JointGeometry.GEO02.GradedPieces.polynomialPiece, Int.toNat_natCast]
      rfl) hq
  rw [eventualPolynomial_unique hp hq'] at hpd hpe
  rw [Polynomial.leadingCoeff, hpd, ← Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt, he]
    at hpe
  exact_mod_cast hpe

private theorem discardedComponent {j : Fin G.length} (ha : Admissible d V G)
    (hj : j.val < n) {s : Finset (Ideal (B G j))}
    (hs : IsDecomposition (cutIdeal G j) s)
    (hk : k (cutIdeal G j) s = 1) :
    let H := cutIdeal G j
    let τ := Ideal.Quotient.mk H (t K n)
    ∃ D ∈ infinityComponents τ s, D.IsPrime ∧
      (∀ E ∈ infinityComponents τ s, E = D) ∧
      ∃ p : PrimeSpectrum 𝒮, p.asIdeal = D.comap (Ideal.Quotient.mk H) ∧
        localLength (M := B G j) p = 1 ∧ degree (Ideal.Quotient.mkₐ K p.asIdeal) = 1 := by
  classical
  intro H τ
  let u := infinityComponents τ s
  have hu : u ⊆ s := fun _ h => (mem_infinityComponents.mp h).1
  have hi : ∀ E ∈ u, IsIsolated s E := fun E h => (mem_infinityComponents.mp h).2.2
  have hproper : H ≠ ⊤ := by
    intro h
    have : Subsingleton (B G j) := Ideal.Quotient.subsingleton_iff.mpr h
    have : Subsingleton (B G j ⧸ Q τ s) :=
      Function.Surjective.subsingleton Ideal.Quotient.mk_surjective
    have hz : k H s = 0 := Residual.degree_zero_ring _
    exact Nat.zero_ne_one (hz.symm.trans hk)
  obtain ⟨T, q, hT, hq, _⟩ := cut_multiplicity_data j ha hj hproper
  let F : Ideal 𝒮 := u.inf (componentIdeal H)
  let Z := T.filter (fun p => F ≤ p.asIdeal)
  let w (p : PrimeSpectrum 𝒮) :=
    ((localLength (M := B G j) p).toNat : ℚ) *
      Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt (n - j.val) (q p)
  have hsum : ∑ p ∈ Z, w p = 1 := by
    have h := selected_degree_sum hs hu hi (Nat.sub_pos_of_lt hj)
      (Purity.cutPureMinimal ha j hj.le) T q hT (fun p hp => (hq p hp).2.1)
    rw [← cut_degree_Q j (s := s), hk] at h
    exact h.symm
  have hweight (p : PrimeSpectrum 𝒮) (hp : p ∈ Z) :
      ∃ e : ℕ, 0 < e ∧
        Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt (n - j.val) (q p) = (e : ℚ) ∧
        0 < (localLength (M := B G j) p).toNat := by
    have hpT := (Finset.mem_filter.mp hp).1
    have hpmin := (hT p).mp hpT
    have hl := length_pos_at_quotient p hpmin.le
    have hf := (hq p hpT).1
    obtain ⟨e, he, hqe⟩ := (hq p hpT).2.2
    exact ⟨e, he, hqe, by
      rw [← ENat.natCast_toNat hf.ne] at hl
      exact_mod_cast hl⟩
  have hw (p : PrimeSpectrum 𝒮) (hp : p ∈ Z) : 1 ≤ w p := by
    obtain ⟨e, he, hqe, hl⟩ := hweight p hp
    dsimp [w]
    rw [hqe, ← Nat.cast_mul]
    exact_mod_cast Nat.mul_pos hl he
  have hZn : Z.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨p, hpZ⟩ := hZn
  have hpT := (Finset.mem_filter.mp hpZ).1
  have hpmin := (hT p).mp hpT
  have hZ : Z = {p} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hpZ, ?_⟩
    intro r hr
    by_contra hne
    have hdr : r ∈ Z.erase p := Finset.mem_erase.mpr ⟨hne, hr⟩
    have hle := Finset.single_le_sum
      (s := Z.erase p) (f := w) (fun x hx => (zero_le_one.trans (hw x (Finset.mem_of_mem_erase hx)))) hdr
    have hsplit := Finset.sum_erase_add Z w hpZ
    rw [hsum] at hsplit
    linarith [hw r hr, hw p hpZ]
  obtain ⟨D, hD, hDp⟩ := (selected_le_minimal hs hu hpmin).mp (Finset.mem_filter.mp hpZ).2
  obtain ⟨e, he, hqe, hl⟩ := hweight p hpZ
  have hone : (localLength (M := B G j) p).toNat * e = 1 := by
    rw [hZ, Finset.sum_singleton] at hsum
    dsimp [w] at hsum
    rw [hqe, ← Nat.cast_mul] at hsum
    exact_mod_cast hsum
  obtain ⟨hℓ, rfl⟩ := mul_eq_one.mp hone
  have hℓ' : localLength (M := B G j) p = 1 := by
    rw [← ENat.natCast_toNat (hq p hpT).1.ne, hℓ]
    rfl
  have heq := localized_selected hs (fun _ hx => hx) hpmin (hu hD) hDp
  rw [selected_all hs] at heq
  have hlocal : localLength (M := 𝒮 ⧸ componentIdeal H D) p =
      localLength (M := B G j) p := by
    rw [localLength_quotient, localLength_quotient, heq]
  have hrad : (componentIdeal H D).radical = componentIdeal H D := by
    apply le_antisymm (fun x hx => ?_) Ideal.le_radical
    have hz := component_local_pow_mem hs (hu hD) p hDp (hlocal.symm ▸ (hq p hpT).1)
      (hDp ▸ hx)
    rw [hlocal, hℓ, pow_one] at hz
    exact hz
  have hEq : D.radical = D := by
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk H) Ideal.Quotient.mk_surjective
    exact (component_radical D).symm.trans hrad
  have hDprime : D.IsPrime := hEq ▸ Ideal.isPrime_radical (hs.2.1 D (hu hD)).1
  have hDp' : p.asIdeal = componentIdeal H D := hDp.symm.trans hrad
  refine ⟨D, hD, hDprime, ?_, p, hDp', hℓ', ?_⟩
  · intro E hE
    let r : PrimeSpectrum 𝒮 := ⟨(componentIdeal H E).radical,
      Ideal.isPrime_radical (component_primary hs (hu hE))⟩
    have hr : r.asIdeal ∈ H.minimalPrimes := by
      change (componentIdeal H E).radical ∈ H.minimalPrimes
      rw [component_radical]
      exact (Purity.isolated_iff_minimal hs (hu hE)).mp (hi E hE)
    have hrZ : r ∈ Z := Finset.mem_filter.mpr
      ⟨(hT r).mpr hr, (selected_le_minimal hs hu hr).mpr ⟨E, hE, rfl⟩⟩
    have hrp : r = p := Finset.mem_singleton.mp (hZ ▸ hrZ)
    by_contra hne
    apply hs.2.2.2.1 (hu hE) (hu hD) hne
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk H) Ideal.Quotient.mk_surjective
    change componentIdeal H E.radical = componentIdeal H D.radical
    rw [← component_radical, ← component_radical, hDp, ← hrp]
  · have hhom : p.asIdeal.IsHomogeneous grading := by
      rw [hDp']
      exact (hs.2.1 D (hu hD)).2
    exact degree_of_eventualPolynomial hhom (Nat.sub_pos_of_lt hj)
      (Purity.cutPureMinimal ha j hj.le _ hpmin) (hq p hpT).2.1 hqe


/-- An element integral over a normal domain and lying in its fraction field
already comes from the domain. Here the fraction field sits in the fraction
field of the ambient domain. -/
private theorem mem_range_of_mul {R C : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing C] [IsDomain C]
    (g : R →+* C) (hg : Function.Injective g) (hfin : g.IsIntegral)
    {x : C} {a b : R} (hb : b ≠ 0) (he : g a = x * g b) :
    x ∈ Set.range g := by
  let f := algebraMap C (FractionRing C)
  let h : R →+* FractionRing C := f.comp g
  have hh : Function.Injective h := (IsFractionRing.injective C _).comp hg
  let l : FractionRing R →+* FractionRing C := IsFractionRing.lift hh
  let z := IsLocalization.mk' (FractionRing R) a ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩
  have hz : l z = f x := by
    rw [IsFractionRing.lift_mk']
    apply (div_eq_iff (by simpa only [map_zero] using hh.ne hb)).mpr
    change f (g a) = f x * f (g b)
    rw [he, map_mul]
  letI : Algebra R (FractionRing C) := h.toAlgebra
  let lₐ : FractionRing R →ₐ[R] FractionRing C :=
    { l with commutes' := IsFractionRing.lift_algebraMap hh }
  have hint : IsIntegral R (f x) := (hfin x).map f
  have hzint : IsIntegral R z :=
    (isIntegral_algHom_iff lₐ l.injective).mp (hz.symm ▸ hint)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hzint
  refine ⟨r, IsFractionRing.injective C (FractionRing C) ?_⟩
  have hh' := congrArg l hr
  rw [hz] at hh'
  exact (IsFractionRing.lift_algebraMap hh r).symm.trans hh'

open _root_.P103.Graded
open _root_.P103.Specs.Ch06.LinearGradedNormalization (Connected IsGraded)
open _root_.P103.Ch06.LinearGradedNormalization (normalization_map standard_generators)

private abbrev binaryPiece (K : Type*) [Field K] (m : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) K m

private theorem binaryPiece_finrank (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (binaryPiece K m) = m + 1 := by
  rw [_root_.P103.HilbertDegreewiseComparison.polynomial_piece_finrank_choose K 2 m (by decide)]
  rw [show 2 - 1 = 1 by decide, Nat.choose_one_right]
  omega

/-- Two independent homogeneous elements over the normalization would
force the Hilbert function to grow with slope at least two. -/
private theorem normalization_surjective {C : Type*} [CommRing C] [IsDomain C] [Algebra K C]
    (W : NonnegativeGrading C) (hzero : Connected K W)
    (hstd : _root_.Specs.P103.Graded.standardValue W)
    (F : ℕ → Submodule K C) (hF : ∀ m, (F m).toAddSubgroup = W.piece (m : ℤ))
    (hfinite : ∀ m, Module.Finite K (F m))
    (g : MvPolynomial (Fin 2) K →ₐ[K] C) (hg : Function.Injective g) (hgf : g.Finite)
    (hgraded : IsGraded W g)
    (hlin : ∃ c : ℚ, ∃ N : ℕ, ∀ m ≥ N, (Module.finrank K (F m) : ℚ) = (m : ℚ) + c) :
    Function.Surjective g := by
  classical
  have hpiece (m : ℕ) {x : C} : x ∈ F m ↔ x ∈ W.piece (m : ℤ) := by
    change x ∈ (F m).toAddSubgroup ↔ _
    rw [hF]
  have hspan : ∀ x ∈ W.piece 1, x ∈ g.range := by
    intro x hx
    by_contra hxr
    have hxne : x ≠ 0 := fun h => hxr (h ▸ g.range.zero_mem)
    obtain ⟨c, N, hN⟩ := hlin
    let m := max N (⌈c⌉₊ + 1)
    let L := (binaryPiece K (m + 1)).map g.toLinearMap
    let f := (LinearMap.mulLeft K x).comp g.toLinearMap
    let U := (binaryPiece K m).map f
    have hL : L ≤ F (m + 1) := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hpiece _).mpr (hgraded _ _ hy)
    have hU : U ≤ F (m + 1) := by
      rintro _ ⟨y, hy, rfl⟩
      apply (hpiece _).mpr
      have hm := SetLike.mul_mem_graded (A := W.piece) hx (hgraded m y hy)
      simpa only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
        Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)] using hm
    have hdis : Disjoint L U := by
      rw [Submodule.disjoint_def]
      intro y hyL hyU
      obtain ⟨a, _, rfl⟩ := hyL
      obtain ⟨b, _, hab⟩ := hyU
      change x * g b = g a at hab
      by_cases hb : b = 0
      · simp [hb] at hab
        exact hab.symm
      · letI : IsIntegrallyClosed (MvPolynomial (Fin 2) K) :=
          UniqueFactorizationMonoid.instIsIntegrallyClosed
        exact False.elim (hxr (mem_range_of_mul g.toRingHom hg hgf.to_isIntegral hb hab.symm))
    have hf : Function.Injective f := fun _ _ h => hg (mul_left_cancel₀ hxne h)
    have hLrank : Module.finrank K L = m + 2 :=
      ((Submodule.equivMapOfInjective g.toLinearMap hg _).finrank_eq.symm).trans
        (binaryPiece_finrank K (m + 1))
    have hUrank : Module.finrank K U = m + 1 :=
      ((Submodule.equivMapOfInjective f hf _).finrank_eq.symm).trans (binaryPiece_finrank K m)
    have (i : ℕ) : Module.Finite K (binaryPiece K i) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ _)
    have : Module.Finite K L := Module.Finite.map _ _
    have : Module.Finite K U := Module.Finite.map _ _
    have := hfinite (m + 1)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq L U
    rw [hdis.eq_bot, finrank_bot, add_zero, hLrank, hUrank] at hdim
    have hineq := Submodule.finrank_mono (sup_le hL hU)
    rw [hdim] at hineq
    have hm : N ≤ m + 1 := (le_max_left _ _).trans (Nat.le_succ _)
    have hnc : (m + 2 + (m + 1) : ℚ) ≤ (m + 1 : ℚ) + c := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hN _ hm] using
        (show ((m + 2 + (m + 1) : ℕ) : ℚ) ≤ (Module.finrank K (F (m + 1)) : ℚ) by
          exact_mod_cast hineq)
    have hnm : ⌈c⌉₊ ≤ m := (Nat.le_succ _).trans (le_max_right _ _)
    have hmc : c ≤ (m : ℚ) := (Nat.le_ceil c).trans (by exact_mod_cast hnm)
    linarith
  obtain ⟨s, hs, hsg⟩ := standard_generators W hzero hstd
  apply (AlgHom.range_eq_top g).mp
  apply top_unique
  rw [← hsg]
  exact Algebra.adjoin_le (fun x hx => hspan x (hs x hx))

private theorem graded_preimage {C : Type*} [CommRing C] [Algebra K C]
    (W : NonnegativeGrading C) (g : MvPolynomial (Fin 2) K →ₐ[K] C)
    (hgraded : IsGraded W g) (m : ℕ) (y : MvPolynomial (Fin 2) K)
    (hy : g y ∈ W.piece (m : ℤ)) :
    ∃ z ∈ binaryPiece K m, g z = g y := by
  let B := binaryPiece K
  letI : GradedRing W.piece := W.grading
  have hproj (z : MvPolynomial (Fin 2) K) :
      g (GradedRing.proj B m z) = GradedRing.proj W.piece (m : ℤ) (g z) := by
    induction z using DirectSum.Decomposition.inductionOn B with
    | zero => simp
    | @homogeneous i z =>
      have hi : g z.val ∈ W.piece (i : ℤ) := hgraded _ _ z.property
      simp only [GradedRing.proj_apply]
      by_cases he : i = m
      · subst i
        rw [DirectSum.decompose_of_mem_same B z.property, DirectSum.decompose_of_mem_same W.piece hi]
      · rw [DirectSum.decompose_of_mem_ne B z.property he,
          DirectSum.decompose_of_mem_ne W.piece hi (by exact_mod_cast he), map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
  exact ⟨GradedRing.proj B m y, (DirectSum.decompose B y m).2,
    (hproj y).trans (DirectSum.decompose_of_mem_same W.piece hy)⟩

private theorem hilbert_affine {H : Ideal 𝒮}
    (hH : H.IsHomogeneous grading)
    (hd : ringKrullDim (𝒮 ⧸ H) = (2 : WithBot ℕ∞))
    (he : degree (Ideal.Quotient.mkₐ K H) = 1) :
    ∃ c : ℚ, ∃ N : ℕ, ∀ m ≥ N,
      (hilbertFunction (Ideal.Quotient.mkₐ K H) m : ℚ) = (m : ℚ) + c := by
  obtain ⟨_, p, hp, hpd, _, hpe⟩ := quotientMultiplicity hH (by decide) hd
  norm_num [he] at hpd hpe
  have hc : p.coeff 1 = 1 := by simpa [Polynomial.leadingCoeff, hpd] using hpe.symm
  obtain ⟨N, hN⟩ := hp
  refine ⟨p.coeff 0, N, fun m hm => ?_⟩
  rw [hN m hm, Polynomial.eval_eq_sum_range' (n := 2) (by omega),
    Finset.sum_range_succ, Finset.sum_range_one, hc]
  ring

open private standardGrading quotientGrading from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Accounting

theorem degreeOneLine : degreeOneLineType := by
  intro K _ _ n p hp hhom hdim hdegree
  let G₀ := standardGrading K n
  let U := quotientGrading p hhom
  let H := Module.annihilator (S K n) (S K n ⧸ p)
  have hH : H = p := Ideal.annihilator_quotient
  let W := _root_.P103.HilbertAnnihilatorQuotient.quotientGrading G₀ U
  have hzero := _root_.P103.HilbertAnnihilatorQuotient.quotient_connected K G₀ U
    (GEO02.GradedPieces.polynomialGrading_connected K (n + 1))
  have hstd := _root_.P103.HilbertAnnihilatorQuotient.quotient_standard G₀ U
    (GEO02.GradedPieces.polynomialGrading_standard K (n + 1))
  have : H.IsPrime := hH.symm ▸ hp
  have : IsDomain ((S K n) ⧸ H) := Ideal.Quotient.isDomain H
  have hdH : ringKrullDim ((S K n) ⧸ H) = (2 : WithBot ℕ∞) := by rwa [hH]
  obtain ⟨r, g, hg, hf, hgraded, _, hd⟩ :=
    normalization_map K ((S K n) ⧸ H) W hzero hstd
  have hr : r = 2 := by
    rw [hdH] at hd
    exact_mod_cast hd.symm
  subst r
  let F (m : ℕ) := (degreePiece K n m).map (Ideal.Quotient.mkₐ K H).toLinearMap
  have hF (m : ℕ) : (F m).toAddSubgroup = W.piece (m : ℤ) := by
    refine SetLike.ext fun x => ?_
    change (∃ f ∈ degreePiece K n m, Ideal.Quotient.mk H f = x) ↔
      ∃ f ∈ G₀.piece (m : ℤ), Ideal.Quotient.mk H f = x
    rfl
  have hfin (m : ℕ) : Module.Finite K (F m) := by
    have : Module.Finite K (degreePiece K n m) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ _)
    exact Module.Finite.map _ _
  have hlin : ∃ c : ℚ, ∃ N : ℕ, ∀ m ≥ N,
      (Module.finrank K (F m) : ℚ) = (m : ℚ) + c := by
    change ∃ c : ℚ, ∃ N : ℕ, ∀ m ≥ N,
      (hilbertFunction (Ideal.Quotient.mkₐ K H) m : ℚ) = (m : ℚ) + c
    rw [hH]
    exact hilbert_affine hhom hdim hdegree
  have hsurj := normalization_surjective W hzero hstd F hF hfin g hg hf hgraded hlin
  suffices h : HasLineCoordinates H by simpa only [hH] using h
  refine ⟨AlgEquiv.ofBijective g ⟨hg, hsurj⟩, fun m => le_antisymm ?_ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    change g y ∈ F m
    change g y ∈ (F m).toAddSubgroup
    rw [hF]
    exact hgraded _ _ hy
  · intro x hx
    change x ∈ (F m).toAddSubgroup at hx
    rw [hF] at hx
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨z, hz, hzy⟩ := graded_preimage W g hgraded m y hx
    exact ⟨z, hz, hzy⟩

theorem exceptionalLine : exceptionalLineType := by
  classical
  intro K _ _ n d V G hn hd ha j s hj hs H τ
  obtain ⟨_, he, hr, _⟩ := exceptionalCompleteIntersection hn hd ha j s hj hs
  have hdec := hs.1 j le_rfl
  have hjn : j.val < n := by omega
  have hiso := primaryComponentsIsolated j hdec he hr
  obtain ⟨D, hD, hp, huni, p, hpD, hℓ, hdeg⟩ :=
    discardedComponent ha hjn hdec hs.2.2
  have hDs := (mem_infinityComponents.mp hD).1
  have hi := (mem_infinityComponents.mp hD).2.2
  have hτ := (mem_infinityComponents.mp hD).2.1
  rw [hp.radical] at hτ
  have hsingle (E : Ideal (B G j)) (hE : E ∈ s j) : τ ∈ E.radical ↔ E = D :=
    ⟨fun h => huni E (mem_infinityComponents.mpr ⟨hE, h, hiso E hE⟩),
      fun h => h.symm ▸ Ideal.le_radical hτ⟩
  have hQ : Q τ (s j) = D := by
    change (infinityComponents τ (s j)).inf id = D
    rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hD, huni⟩, Finset.inf_singleton]
    rfl
  have hpMin : p.asIdeal ∈ H.minimalPrimes := by
    rw [hpD, ← hp.radical]
    exact (Purity.isolated_iff_minimal hdec hDs).mp hi
  have hpDim := Purity.cutPureMinimal ha j hjn.le _ hpMin
  rw [show n - j.val = 2 by omega] at hpDim
  have hpHom : p.asIdeal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := by
    rw [hpD]
    exact (hdec.2.1 D hDs).2
  have hann := annihilator_of_prime_component (s j) D τ hτ hsingle
    (fun E hE => (hdec.2.1 E hE).1) hdec.2.2.1
  refine ⟨D, hDs, hp, hi, hτ, hsingle, hQ, ⟨p, hpD, hℓ, hdeg,
    degreeOneLine p.asIdeal hpHom hpDim hdeg⟩, hann, ?_⟩
  rw [← hann]
  have hres := Purity.cutResidualQuotient G j (s j) hdec
  rw [show j.val + 1 = n - 1 by omega] at hres
  exact hres

end

end JointGeometry.Line
