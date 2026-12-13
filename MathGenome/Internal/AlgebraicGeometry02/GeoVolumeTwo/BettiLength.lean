import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.SerreKoszulEulerFormula
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiLength
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Diagonal
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open AdvCommAlg.Koszul (homology listIdeal)
open private map_listIdeal from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

universe u
namespace GeoVolumeTwo.BettiLength

lemma transport {A B C D : CommRingCat.{u}} (l : A ⟶ B) (r : C ⟶ D)
    [IsIso l] [IsIso r] (a : A ⟶ C) (b : B ⟶ D) (h : a ≫ r = l ≫ b)
    (t : List B) (ht : RingTheory.Sequence.IsRegular B t)
    (hk : RingHom.ker b.hom = listIdeal t) :
    ∃ z : List A, z.map l.hom = t ∧ RingTheory.Sequence.IsRegular A z ∧
      listIdeal z = RingHom.ker a.hom := by
  let e := RingEquiv.ofBijective l.hom (ConcreteCategory.bijective_of_isIso l)
  let z := t.map e.symm
  have hz : z.map l.hom = t := by
    change (t.map e.symm).map e = t
    rw [List.map_map, show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, List.map_id]
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  refine ⟨z, hz, (e.toSemilinearEquiv.isRegular_congr' z).mpr ?_, ?_⟩
  · change RingTheory.Sequence.IsRegular B (z.map l.hom)
    rwa [hz]
  · have he : (listIdeal z).map l.hom = RingHom.ker b.hom := by
      rw [map_listIdeal, hz, hk]
    ext x
    have hm : l.hom x ∈ (listIdeal z).map l.hom ↔ x ∈ listIdeal z := by
      rw [Ideal.mem_map_iff_of_surjective l.hom (ConcreteCategory.bijective_of_isIso l).2]
      exact ⟨fun ⟨a, ha, hax⟩ => (show a = x from e.injective hax) ▸ ha, fun hx => ⟨x,hx,rfl⟩⟩
    rw [← hm, he]
    change b (l x) = 0 ↔ a x = 0
    have eq : b (l x) = r (a x) := ConcreteCategory.congr_hom h.symm x
    rw [eq]
    exact ⟨fun h => (ConcreteCategory.bijective_of_isIso r).1 (h.trans (map_zero r.hom).symm), fun h => by rw [h]; exact map_zero r.hom⟩


section Algebra
open SchemeFoundations.CartierRestrictionOfCycles
open CommutativeAlgebraNotes.Intersection
open AdvCommAlg.Koszul
open private SchemeFoundations.CartierRestrictionOfCycles.localizedLength
  SchemeFoundations.CartierRestrictionOfCycles.localizedLength_congr
  SchemeFoundations.CartierRestrictionOfCycles.localizedLength_quotient
  SchemeFoundations.CartierRestrictionOfCycles.localizedLength_eq_zero
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
open private CommutativeAlgebraNotes.Intersection.SerreKoszulEulerFormula.alternating_homology_additive
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.SerreKoszulEulerFormula
variable {R : Type u} [CommRing R]

lemma euler_congr {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (z : List R) (e : M ≃ₗ[R] N) : euler R M z = euler R N z := by
  apply Finset.sum_congr rfl
  intro i _
  let F := CoefficientSequences.coefficientChainFunctor z ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) i
  have h : Module.length R (homology M z i) = Module.length R (homology N z i) :=
    (F.mapIso e.toModuleIso).toLinearEquiv.length_eq
  rw [h]

variable [IsLocalRing R] [IsNoetherianRing R]

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma euler_add (z : List R) (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (ha : ∀ i, IsFiniteLength R (homology S.X₁ z i))
    (hb : ∀ i, IsFiniteLength R (homology S.X₂ z i))
    (hc : ∀ i, IsFiniteLength R (homology S.X₃ z i)) :
    euler R S.X₂ z = euler R S.X₁ z + euler R S.X₃ z :=
  CommutativeAlgebraNotes.Intersection.SerreKoszulEulerFormula.alternating_homology_additive _ (chainCoefficient_shortExact z S hS) z.length ha hb hc
    (ModuleCat.isZero_iff_subsingleton.mpr (TopHomology.homology_bounded S.X₃ z _ (Nat.lt_succ_self _)))

lemma finiteOnSupport (z : List R) (hz : listIdeal z ≤ IsLocalRing.maximalIdeal R)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hs : Module.support R M ∩ PrimeSpectrum.zeroLocus (listIdeal z) ⊆
      {IsLocalRing.closedPoint R}) : ∀ i, IsFiniteLength R (homology M z i) := by
  apply SerreKoszulEulerFormula.homologyFiniteLength R M z hz
  rw [Module.support_quotient (M := M) (listIdeal z) |>.symm] at hs
  exact (IsolatedTorSupport.finite_length_iff_support (ModuleCat.of R _)).mpr hs

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma primeDimension (p : PrimeSpectrum R) :
    ringKrullDim (R ⧸ p.asIdeal) = (Order.coheight p : WithBot ℕ∞) := by
  have h := Module.supportDim_eq_ringKrullDim_quotient_annihilator (R := R) (M := R ⧸ p.asIdeal)
  rw [Ideal.annihilator_quotient, Module.supportDim, Module.support_eq_zeroLocus,
    Ideal.annihilator_quotient] at h
  rw [← h, Order.coheight_eq_krullDim_Ici]
  rfl

lemma dimensionBound (z : List R) (hz : listIdeal z ≤ IsLocalRing.maximalIdeal R)
    (p : PrimeSpectrum R) (hs : PrimeSpectrum.zeroLocus p.asIdeal ∩
      PrimeSpectrum.zeroLocus (listIdeal z) ⊆ {IsLocalRing.closedPoint R}) :
    ringKrullDim (R ⧸ p.asIdeal) ≤ (z.length : WithBot ℕ∞) := by
  have hs' : Module.support R (R ⧸ p.asIdeal) ∩ PrimeSpectrum.zeroLocus (listIdeal z) ⊆
      {IsLocalRing.closedPoint R} := by
    rwa [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  rw [← Module.support_quotient] at hs'
  have hd := SerreKoszulEulerFormula.dimensionBound R (R ⧸ p.asIdeal) z hz
    ((IsolatedTorSupport.finite_length_iff_support (ModuleCat.of R _)).mpr hs') inferInstance
  change ringKrullDim (R ⧸ Module.annihilator R (R ⧸ p.asIdeal)) ≤ _ at hd
  rwa [Ideal.annihilator_quotient] at hd

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma lower (p q : PrimeSpectrum R) (hp : p < q) (n : ℕ)
    (h : ringKrullDim (R ⧸ p.asIdeal) ≤ (n : WithBot ℕ∞)) :
    ringKrullDim (R ⧸ q.asIdeal) < (n : WithBot ℕ∞) := by
  rw [primeDimension] at h ⊢
  have h' : Order.coheight p ≤ n := by exact_mod_cast h
  have hs := (Order.coheight_add_one_le hp).trans h'
  have ht : Order.coheight q < (n : ℕ∞) := by
    revert hs
    generalize Order.coheight q = a
    cases a using ENat.recTopCoe with
    | top => simp
    | coe a => exact_mod_cast (show a + 1 ≤ n → a < n from id)
  exact_mod_cast ht

set_option maxHeartbeats 800000 in
lemma primeSum (J : Ideal R) (z : List R) (hz : listIdeal z ≤ IsLocalRing.maximalIdeal R)
    (hs : PrimeSpectrum.zeroLocus J ∩ PrimeSpectrum.zeroLocus (listIdeal z) ⊆
      {IsLocalRing.closedPoint R}) (s : Finset (PrimeSpectrum R))
    (hm : ∀ q, q ∈ s ↔ q.asIdeal ∈ J.minimalPrimes)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.support R M ⊆ PrimeSpectrum.zeroLocus J) :
    (∀ p ∈ s, SchemeFoundations.CartierRestrictionOfCycles.localizedLength p M ≠ ⊤) ∧
      euler R M z = ∑ p ∈ s, ((SchemeFoundations.CartierRestrictionOfCycles.localizedLength p M).toNat : ℤ) * euler R (R ⧸ p.asIdeal) z := by
  classical
  let V : Set (PrimeSpectrum R) := PrimeSpectrum.zeroLocus J
  have fin (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
      (h : Module.support R N ⊆ V) :=
    finiteOnSupport z hz N ((Set.inter_subset_inter_left _ h).trans hs)
  revert hM
  apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime (A := R) (M := M) inferInstance
    (motive := fun N _ _ _ => Module.support R N ⊆ V →
      (∀ p ∈ s, SchemeFoundations.CartierRestrictionOfCycles.localizedLength p N ≠ ⊤) ∧
      euler R N z = ∑ p ∈ s, ((SchemeFoundations.CartierRestrictionOfCycles.localizedLength p N).toNat : ℤ) * euler R (R ⧸ p.asIdeal) z)
  · intro N _ _ _ hN _
    have hzero (p : PrimeSpectrum R) : SchemeFoundations.CartierRestrictionOfCycles.localizedLength p N = 0 :=
      SchemeFoundations.CartierRestrictionOfCycles.localizedLength_eq_zero p (by rw [Module.support_eq_empty_iff.mpr hN]; simp)
    refine ⟨fun p _ => by simp, ?_⟩
    have hd : P103.Specs.Ch06.DimensionConventions.moduleDimensionValue R N <
        (z.length : WithBot ℕ∞) := by
      change ringKrullDim (R ⧸ Module.annihilator R N) < _
      rw [← Module.supportDim_eq_ringKrullDim_quotient_annihilator, Module.supportDim,
        Module.support_eq_empty_iff.mpr hN]
      rw [Order.krullDim_eq_bot]; exact WithBot.bot_lt_coe _
    have he : euler R N z = 0 := Diagonal.lowerDimension R N z
      (fin N (by rw [Module.support_eq_empty_iff.mpr hN]; simp)) hd
    simp [he]
  · intro N _ _ _ p e hN
    have hp : J ≤ p.asIdeal := hN (show p ∈ Module.support R N by
      rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient,
        PrimeSpectrum.mem_zeroLocus])
    have off (q : PrimeSpectrum R) (hq : q ∈ s) (hne : q ≠ p) : SchemeFoundations.CartierRestrictionOfCycles.localizedLength q N = 0 := by
      apply SchemeFoundations.CartierRestrictionOfCycles.localizedLength_eq_zero
      rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
      intro h
      have hle : p.asIdeal ≤ q.asIdeal := h
      exact hne (PrimeSpectrum.ext (le_antisymm (((hm q).mp hq).2 ⟨p.isPrime,hp⟩ hle) hle))
    have one : SchemeFoundations.CartierRestrictionOfCycles.localizedLength p N = 1 := (SchemeFoundations.CartierRestrictionOfCycles.localizedLength_congr p e).trans (SchemeFoundations.CartierRestrictionOfCycles.localizedLength_quotient p)
    refine ⟨fun q hq => ?_, ?_⟩
    · by_cases h : q = p
      · simp [h, one]
      · simp [off q hq h]
    rw [euler_congr z e]
    by_cases h : p ∈ s
    · rw [Finset.sum_eq_single_of_mem p h (fun q hq hn => by simp [off q hq hn])]
      simp [one]
    · rw [Finset.sum_eq_zero (fun q hq => by simp [off q hq (by rintro rfl; contradiction)])]
      obtain ⟨I,hI,hIp⟩ := Ideal.exists_minimalPrimes_le hp
      let q : PrimeSpectrum R := ⟨I,hI.1.1⟩
      have hqp : q < p := lt_of_le_of_ne hIp (fun he => h (he ▸ (hm q).mpr hI))
      have hdim := dimensionBound z hz q
        ((Set.inter_subset_inter_left _ (PrimeSpectrum.zeroLocus_anti_mono_ideal hI.1.2)).trans hs)
      apply Diagonal.lowerDimension R (R ⧸ p.asIdeal) z
      · apply fin
        rwa [← e.support_eq]
      · change ringKrullDim (R ⧸ Module.annihilator R (R ⧸ p.asIdeal)) < _
        rw [Ideal.annihilator_quotient]
        exact lower q p hqp _ hdim
  · intro A _ _ _ B _ _ _ C _ _ _ f g hf hg hex ia ic hb
    have ha := (Module.support_subset_of_injective f hf).trans hb
    have hc := (Module.support_subset_of_surjective g hg).trans hb
    obtain ⟨fa, ea⟩ := ia ha
    obtain ⟨fc, ec⟩ := ic hc
    have len (p : PrimeSpectrum R) : SchemeFoundations.CartierRestrictionOfCycles.localizedLength p B = SchemeFoundations.CartierRestrictionOfCycles.localizedLength p A + SchemeFoundations.CartierRestrictionOfCycles.localizedLength p C :=
      Module.length_eq_add_of_exact _ _
        (LocalizedModule.map_injective p.asIdeal.primeCompl f hf)
        (LocalizedModule.map_surjective p.asIdeal.primeCompl g hg)
        (LocalizedModule.map_exact p.asIdeal.primeCompl f g hex)
    refine ⟨fun p hp => by rw [len]; exact (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (fa p hp), lt_top_iff_ne_top.mpr (fc p hp)⟩).ne, ?_⟩
    let S := ShortComplex.moduleCatMk f g (LinearMap.ext fun x => hex.apply_apply_eq_zero x)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hf hg
    have he : euler R B z = euler R A z + euler R C z :=
      euler_add z S hS (fin A ha) (fin B hb) (fin C hc)
    rw [he, ea, ec, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [len, ENat.toNat_add (fa p hp) (fc p hp), Int.natCast_add, add_mul]

end Algebra
section Reduction
open AdvCommAlg.Koszul AdvCommAlg.Koszul.CoefficientSequences AdvCommAlg.Koszul.TopHomology
variable {R : Type u} [CommRing R]

lemma middleLength {A B C D E : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
    (a : A →ₗ[R] B) (b : B →ₗ[R] C) (c : C →ₗ[R] D) (d : D →ₗ[R] E)
    (hab : Function.Exact a b) (hbc : Function.Exact b c) (hcd : Function.Exact c d) :
    Module.length R C = Module.length R (B ⧸ a.range) + Module.length R d.ker := by
  have h := Module.length_eq_add_of_exact c.ker.subtype c.rangeRestrict
    (Submodule.subtype_injective _) c.surjective_rangeRestrict (by
      rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
  rw [h, LinearMap.exact_iff.mp hbc, ← LinearMap.exact_iff.mp hcd,
    ← LinearMap.exact_iff.mp hab, b.quotKerEquivRange.length_eq]

lemma endLength {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (a : A →ₗ[R] B) (b : B →ₗ[R] C) (hab : Function.Exact a b)
    (hb : Function.Surjective b) :
    Module.length R C = Module.length R (B ⧸ a.range) := by
  rw [← LinearMap.exact_iff.mp hab, (b.quotKerEquivOfSurjective hb).length_eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma regularLength (M : Type u) [AddCommGroup M] [Module R M] (t : R)
    (hi : Function.Injective (fun m : M => t • m)) (z : List R) (n : ℕ) :
    Module.length R (homology M (z ++ [t]) n) =
    Module.length R (homology (M ⧸ scalarRange M t) z n) := by
  obtain ⟨s⟩ := append_long_exact_sequence M z t
  let S := scalarCoefficientSequence M t
  let F := coefficientChainFunctor z
  let C := S.map F
  have h : C.ShortExact := chainCoefficient_shortExact z S (scalarCoefficientSequence_shortExact M t hi)
  let a (i : ℕ) := (homologyScalar (coefficientComplex M z) t i).hom
  let b (i : ℕ) := (HomologicalComplex.homologyMap C.g i).hom
  have he (i : ℕ) : (HomologicalComplex.homologyMap C.f i).hom = a i := by
    change (HomologicalComplex.homologyMap
      ((coefficientChainFunctor z).map (scalarCoefficientSequence M t).f) i).hom = _
    rw [scalarChainMap]
    exact congrArg ModuleCat.Hom.hom (homologyMap_scalar (coefficientComplex M z) t i)
  have hab (i : ℕ) : Function.Exact (a i) (b i) := by
    rw [← he]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₂ i)
  cases n with
  | zero =>
    have : Epi C.g := h.epi_g
    have hg : Epi (HomologicalComplex.homologyMap C.g 0) := by
      apply HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
      intro j hj
      exact Nat.noConfusion (show j+1 = 0 from hj)
    exact (endLength _ _ (s.exact_multiply_inclusion 0) s.surjective_zero).trans
      (endLength _ _ (hab 0) ((ModuleCat.epi_iff_surjective _).mp hg)).symm
  | succ n =>
    let c := (h.δ (n+1) n rfl).hom
    have hbc : Function.Exact (b (n+1)) c :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₃ (n+1) n rfl)
    have hca : Function.Exact c (a n) := by
      rw [← he]
      exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₁ (n+1) n rfl)
    exact (middleLength _ _ _ _ (s.exact_multiply_inclusion (n+1))
      (s.exact_inclusion_projection n) (s.exact_projection_multiply n)).trans
      (middleLength _ _ _ _ (hab (n+1)) hbc hca).symm

lemma quotientCut (I : Ideal R) (t : R) :
    Nonempty (((R ⧸ I) ⧸ scalarRange (R ⧸ I) t) ≃ₗ[R] R ⧸ (I ⊔ Ideal.span {t})) := by
  have he : scalarRange (R ⧸ I) t = Submodule.map I.mkQ (Ideal.span {t}) := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := I.mkQ_surjective a
      exact ⟨t • b, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), map_smul I.mkQ t b⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨I.mkQ b, (map_smul I.mkQ t b).symm⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ he).trans
    (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {t}))⟩

lemma regularAppend (I : Ideal R) [I.IsPrime] (t : R) (ht : t ∉ I) (z : List R) :
    euler R (R ⧸ I) (z ++ [t]) = euler R (R ⧸ (I ⊔ Ideal.span {t})) z := by
  have hi : Function.Injective (fun m : R ⧸ I => t • m) :=
    fun _ _ h => mul_left_cancel₀ (show Ideal.Quotient.mk I t ≠ 0 from
      mt Ideal.Quotient.eq_zero_iff_mem.mp ht) h
  obtain ⟨e⟩ := quotientCut I t
  rw [← euler_congr z e]
  unfold euler
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  simp_rw [regularLength _ t hi z]
  have := homology_bounded ((R ⧸ I) ⧸ scalarRange (R ⧸ I) t) z _ (Nat.lt_succ_self _)
  simp [Module.length_eq_zero]

end Reduction
section Induction
open AdvCommAlg.Koszul CommutativeAlgebraNotes.Intersection
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

lemma regularCons (p : PrimeSpectrum R) (t : R) (z : List R)
    (hz : listIdeal (t :: z) ≤ IsLocalRing.maximalIdeal R)
    (hs : PrimeSpectrum.zeroLocus p.asIdeal ∩ PrimeSpectrum.zeroLocus (listIdeal (t :: z)) ⊆
      {IsLocalRing.closedPoint R}) (ht : t ∉ p.asIdeal) :
    euler R (R ⧸ p.asIdeal) (t :: z) =
      euler R (R ⧸ (p.asIdeal ⊔ Ideal.span {t})) z := by
  rw [← regularAppend _ _ ht]
  have he : listIdeal (z ++ [t]) = listIdeal (t :: z) := by
    simp [listIdeal, or_comm]
  have hh : Module.support R (R ⧸ p.asIdeal) ∩ PrimeSpectrum.zeroLocus (listIdeal (t :: z)) ⊆
      {IsLocalRing.closedPoint R} := by
    rwa [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  rw [← Module.support_quotient] at hh
  have hf := (IsolatedTorSupport.finite_length_iff_support (ModuleCat.of R _)).mpr hh
  have h1 := SerreKoszulEulerFormula.serreKoszulEulerFormula R (R ⧸ p.asIdeal) (t :: z) hz hf
  have h2 := SerreKoszulEulerFormula.serreKoszulEulerFormula R (R ⧸ p.asIdeal) (z ++ [t])
    (by rwa [he]) (by rw [he]; exact hf)
  apply Int.cast_injective (α := ℚ)
  exact h1.trans ((show _ = _ by rw [he, List.length_append, List.length_singleton, List.length_cons] : _ = Specs.CommutativeAlgebraNotes.Intersection.DegreeMultiplicity.degreeMultiplicity (listIdeal (z ++ [t])) (R ⧸ p.asIdeal) (z ++ [t]).length).trans h2.symm)

omit [IsNoetherianRing R] in
lemma cutsNil (p : PrimeSpectrum R)
    (hs : PrimeSpectrum.zeroLocus p.asIdeal ∩ PrimeSpectrum.zeroLocus (listIdeal ([] : List R)) ⊆
      {IsLocalRing.closedPoint R}) :
    CartierCuts [] p.asIdeal (euler R (R ⧸ p.asIdeal) []) := by
  have h : p = IsLocalRing.closedPoint R := hs ⟨by rw [PrimeSpectrum.mem_zeroLocus], by simp [listIdeal]⟩
  subst p
  let I := IsLocalRing.maximalIdeal R
  have : IsSimpleModule R (R ⧸ I) := isSimpleModule_iff_quot_maximal.mpr
    ⟨I, IsLocalRing.maximalIdeal.isMaximal _, ⟨LinearEquiv.refl R _⟩⟩
  rw [CartierCuts]
  refine ⟨IsLocalRing.maximalIdeal.isMaximal _, ?_⟩
  change euler R (R ⧸ I) [] = 1
  have he : listSubmodule (R ⧸ I) ([] : List R) = ⊥ := by simp [listSubmodule, listIdeal]
  have hl := (homologyZeroEquiv (R ⧸ I) ([] : List R)).length_eq
  rw [(Submodule.quotEquivOfEqBot _ he).length_eq, Module.length_eq_one R (R ⧸ I)] at hl
  simp [euler, hl]

/-- The dimension inequality needed for principal components of integral supports. -/
def PrincipalBound (R : Type u) [CommRing R] : Prop :=
  ∀ (p q : PrimeSpectrum R) (t : R), t ∉ p.asIdeal →
    q.asIdeal ∈ (p.asIdeal ⊔ Ideal.span {t}).minimalPrimes →
    ringKrullDim (R ⧸ p.asIdeal) ≤ ringKrullDim (R ⧸ q.asIdeal) + 1

set_option maxHeartbeats 800000 in
lemma cutsOfParameters (hdim : PrincipalBound R) (z : List R) (p : PrimeSpectrum R)
    (hz : listIdeal z ≤ IsLocalRing.maximalIdeal R)
    (hs : PrimeSpectrum.zeroLocus p.asIdeal ∩ PrimeSpectrum.zeroLocus (listIdeal z) ⊆
      {IsLocalRing.closedPoint R})
    (hd : ringKrullDim (R ⧸ p.asIdeal) = (z.length : WithBot ℕ∞)) :
    CartierCuts z p.asIdeal (euler R (R ⧸ p.asIdeal) z) := by
  classical
  induction z generalizing p with
  | nil => exact cutsNil p hs
  | cons t z ih =>
    have hI : listIdeal (t :: z) = Ideal.span {t} ⊔ listIdeal z := by
      unfold listIdeal
      rw [← Ideal.span_union]
      simp [Set.ofPred_or]
    have hz' : listIdeal z ≤ IsLocalRing.maximalIdeal R := le_trans
      (show listIdeal z ≤ listIdeal (t :: z) by rw [hI]; exact le_sup_right) hz
    let J := p.asIdeal ⊔ Ideal.span {t}
    have hs' : PrimeSpectrum.zeroLocus J ∩ PrimeSpectrum.zeroLocus (listIdeal z) ⊆
        {IsLocalRing.closedPoint R} := by
      rintro q ⟨hq,hq'⟩
      have hqJ : J ≤ q.asIdeal := hq
      apply hs
      exact ⟨(le_sup_left.trans hqJ : p.asIdeal ≤ q.asIdeal),
        (show listIdeal (t :: z) ≤ q.asIdeal by
          rw [hI]; exact sup_le (le_sup_right.trans hqJ) hq')⟩
    have ht : t ∉ p.asIdeal := by
      intro ht
      have he : J = p.asIdeal := sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
      rw [he] at hs'
      have h := dimensionBound z hz' p hs'
      rw [hd, List.length_cons] at h
      exact Nat.not_succ_le_self _ (by exact_mod_cast h)
    have hfin : {q : PrimeSpectrum R | q.asIdeal ∈ J.minimalPrimes}.Finite :=
      (J.finite_minimalPrimes_of_isNoetherianRing R).preimage
        (show Function.Injective (@PrimeSpectrum.asIdeal R _) from fun _ _ => PrimeSpectrum.ext).injOn
    let s := hfin.toFinset
    have hm (q : PrimeSpectrum R) : q ∈ s ↔ q.asIdeal ∈ J.minimalPrimes := Set.Finite.mem_toFinset _
    obtain ⟨hf, he⟩ := primeSum J z hz' hs' s hm (R ⧸ J)
      (by rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient])
    rw [CartierCuts]
    refine ⟨p.isPrime, hd, ht, s, fun q => euler R (R ⧸ q.asIdeal) z, hm, ?_,
      (regularCons p t z hz hs ht).trans he⟩
    intro q hq
    have hmin := (hm q).mp hq
    have hqs := (Set.inter_subset_inter_left _ (PrimeSpectrum.zeroLocus_anti_mono_ideal
      hmin.1.2)).trans hs'
    refine ⟨hf q hq, ih q hz' hqs (le_antisymm (dimensionBound z hz' q hqs) ?_)⟩
    have h := hdim p q t ht hmin
    rw [hd, List.length_cons, Nat.cast_add, Nat.cast_one] at h
    rw [primeDimension] at h ⊢
    revert h
    generalize Order.coheight q = a
    cases a using ENat.recTopCoe with
    | top => simp
    | coe a => exact_mod_cast (show z.length + 1 ≤ a + 1 → z.length ≤ a by omega)

end Induction
section Geometry
open Topology
open Specs.SchemeFoundations.StalkPrimeFiltrationMultiplicity (generizes)
open private primeQuotient_dimension reducedClosure_range reducedClosure_stalkKernel
  fromSpecStalk_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private pointDim_closedImmersion pointDim_residue_trdeg
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
variable {k : Type u} [Field k] {X : Scheme.{u}}

lemma dimAt [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (x : X) (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    ∃ a b : ℕ, ringKrullDim (X.presheaf.stalk x) = (a : WithBot ℕ∞) ∧
      pointDim x = (b : WithBot ℕ∞) ∧ a + b = n := by
  obtain ⟨d, a, b, hd, ha, hb, he⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k X f x
  obtain ⟨r, hr, hr'⟩ := pointDim_residue_trdeg f x
  have hdn : d = n := by exact_mod_cast hd.symm.trans hn
  have hbr : b = r := by exact_mod_cast hb.symm.trans hr'
  exact ⟨a,r,ha,hr,by omega⟩

lemma smallStalk [IsLocallyNoetherian X] (x : X) (p : PrimeSpectrum (X.presheaf.stalk x))
    (hp : p.asIdeal.height ≤ 1) :
    ringKrullDim (X.presheaf.stalk (X.fromSpecStalk x p)) ≤ 1 := by
  let y := X.fromSpecStalk x p
  let A := X.presheaf.stalk x
  let B := X.presheaf.stalk y
  let : Algebra A B := (X.presheaf.stalkSpecializes (generizes X x p)).hom.toAlgebra
  have : IsLocalization.AtPrime B p.asIdeal :=
    (SchemeFoundations.StalkPrimeFiltrationMultiplicity.stalk_localization X _
      (SchemeFoundations.ChowCycleGroups.closedModuleCoherent (𝟙 X)) x p).1
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal B]
  exact_mod_cast hp

lemma imageHeight {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing B]
    (f : A →+* B) (hf : Function.Surjective f) (t : A) (q : PrimeSpectrum A)
    (hq : q.asIdeal ∈ (RingHom.ker f ⊔ Ideal.span {t}).minimalPrimes) :
    ∃ r : PrimeSpectrum B, r.asIdeal.comap f = q.asIdeal ∧ r.asIdeal.height ≤ 1 := by
  have hmin : q.asIdeal.map f ∈ ((Ideal.span {t}).map f).minimalPrimes := by
    rw [Ideal.minimalPrimes_map_of_surjective hf, sup_comm]
    exact ⟨_,hq,rfl⟩
  refine ⟨⟨_, hmin.1.1⟩, ?_, Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin⟩
  have hle : RingHom.ker f ≤ q.asIdeal := le_sup_left.trans hq.1.2
  exact (Ideal.comap_map_of_surjective f hf _).trans (sup_eq_left.mpr hle)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
lemma principalBound (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (x : X) : PrincipalBound (X.presheaf.stalk x) := by
  intro p q t _ hq
  let y := X.fromSpecStalk x p
  let Z := reducedClosure y
  let i : Z ⟶ X := reducedClosureι y
  have : IsIntegral Z := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral y
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f)
  obtain ⟨z,hz⟩ := (reducedClosure_range y).symm ▸ (generizes X x p).mem_closure
  let τ := (X.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ i.stalkMap z
  have hk : RingHom.ker τ.hom = p.asIdeal := reducedClosure_stalkKernel x p z hz.symm
  have ht : Function.Surjective τ :=
    (i.stalkMap_surjective z).comp (ConcreteCategory.bijective_of_isIso _).surjective
  obtain ⟨r,hr,hheight⟩ := imageHeight τ.hom ht t q (by rwa [hk])
  have hm : Spec.map τ r = q := PrimeSpectrum.ext hr
  have hc : Spec.map τ ≫ X.fromSpecStalk x = Z.fromSpecStalk z ≫ i := by
    dsimp only [τ]
    rw [Spec.map_comp, Category.assoc, fromSpecStalk_congr,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact hz.symm
  have hpt : X.fromSpecStalk x q = i (Z.fromSpecStalk z r) := by
    rw [← hm]
    exact congrArg (fun l : Spec _ ⟶ X => l r) hc
  obtain ⟨a,b,c,ha,hb,hc',hs⟩ := primeQuotient_dimension f x p
  obtain ⟨d,e,g,hd,he,hg,hs'⟩ := primeQuotient_dimension f x q
  have hZ : topologicalKrullDim Z = (a : WithBot ℕ∞) :=
    (SchemeFoundations.ChowCycleGroups.reducedClosureDimension y).trans ha
  obtain ⟨m,n,hm',hn,hs''⟩ := dimAt (i ≫ f) (Z.fromSpecStalk z r) a hZ
  rw [hpt] at hd
  have hd : pointDim (Z.fromSpecStalk z r) = (d : WithBot ℕ∞) :=
    (pointDim_closedImmersion i _).symm.trans hd
  have hmn := smallStalk z r hheight
  rw [hm'] at hmn
  have hm1 : m ≤ 1 := by exact_mod_cast hmn
  have hnd : n = d := by exact_mod_cast hn.symm.trans hd
  have hbe : b = e := by exact_mod_cast hb.symm.trans he
  rw [hc',hg]
  exact_mod_cast (show c ≤ g + 1 by omega)

end Geometry
section Product
open scoped TensorProduct
open private closedModuleStalkQuotient closedModuleStalkQuotientAt closedIntersectionStalkTensor
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private tensorStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntersectionDiagonalTor
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
variable {X Y U V S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma pullClosed [IsLocallyNoetherian Y] (f : X ⟶ Y) (i : U ⟶ Y) [IsClosedImmersion i]
    (x : X) (hx : x ∈ Set.range (pullback.fst f i)) :
    Nonempty (ModuleStalk ((Scheme.Modules.pullback f).obj (closedModule i)) x ≃ₗ[X.presheaf.stalk x]
      ModuleStalk (closedModule (pullback.fst f i)) x) := by
  obtain ⟨t,rfl⟩ := hx
  let a := pullback.fst f i
  let b := pullback.snd f i
  let x := a t
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have := coherent_isQuasicoherent (SchemeFoundations.ChowCycleGroups.closedModuleCoherent i)
  have h : f x = i (b t) := congrArg (fun l : pullback f i ⟶ Y => l t) pullback.condition
  obtain ⟨e⟩ := SchemeFoundations.CartierRestrictionStalks.pullbackStalkTensor f (closedModule i) x
  obtain ⟨d⟩ := closedModuleStalkQuotient i (b t) (f x) h
  let I := RingHom.ker (((Y.presheaf.stalkCongr (Inseparable.of_eq h)).hom ≫ i.stalkMap (b t)).hom)
  let d' : B ⊗[A] ModuleStalk (closedModule i) (f x) ≃ₗ[B] B ⊗[A] (A ⧸ I) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) d
  let e' := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.symm
  have hk : RingHom.ker (a.stalkMap t).hom = I.map (algebraMap A B) :=
    SchemeFoundations.ProperIntersectionTorCycle.ker_stalkMap_of_isPullback
      (IsPullback.of_hasPullback f i) t h
  obtain ⟨c⟩ := closedModuleStalkQuotientAt a t
  exact ⟨e.trans (d'.trans (e'.trans ((Submodule.quotEquivOfEq _ _ hk.symm).trans c.symm)))⟩

lemma productIso (p : X ⟶ S) (i : U ⟶ X) (j : V ⟶ X) :
    let a := pullback.fst (pullback.fst p p) i
    let b := pullback.fst (pullback.snd p p) j
    Nonempty (pullback a b ≅ pullback (i ≫ p) (j ≫ p)) := by
  intro a b
  let h := IsPullback.of_hasPullback a b
  let h₁ := (IsPullback.of_hasPullback (pullback.fst p p) i).flip
  let h₂ := IsPullback.of_hasPullback (pullback.snd p p) j
  exact ⟨((h.paste_horiz h₁).paste_vert (h₂.paste_horiz (IsPullback.of_hasPullback p p))).isoPullback⟩

set_option backward.isDefEq.respectTransparency false in
lemma exteriorStalk [IsLocallyNoetherian X] (p : X ⟶ S)
    (i : U ⟶ X) [IsClosedImmersion i] (j : V ⟶ X) [IsClosedImmersion j]
    (y : ↥(pullback p p)) (hy : pullback.fst p p y ∈ Set.range i)
    (hy' : pullback.snd p p y ∈ Set.range j) :
    let a := pullback.fst (pullback.fst p p) i
    let b := pullback.fst (pullback.snd p p) j
    let c := intersectionι a b
    ∃ t : ↥(pullback a b), c t = y ∧
      Nonempty (ModuleStalk (externalProduct p (closedModule i) (closedModule j)) y
        ≃ₗ[(pullback p p).presheaf.stalk y] ModuleStalk (closedModule c) y) := by
  intro a b c
  have ha : y ∈ Set.range a := by unfold a; rw [Scheme.Pullback.range_fst]; exact hy
  have hb : y ∈ Set.range b := by unfold b; rw [Scheme.Pullback.range_fst]; exact hy'
  have hc : y ∈ Set.range c := by
    rw [show c = pullback.fst a b ≫ a from rfl, Scheme.Pullback.range_fst_comp]
    exact ⟨ha,hb⟩
  obtain ⟨t,rfl⟩ := hc
  obtain ⟨e⟩ := tensorStalkEquiv ((Scheme.Modules.pullback (pullback.fst p p)).obj (closedModule i))
    ((Scheme.Modules.pullback (pullback.snd p p)).obj (closedModule j)) (c t)
  obtain ⟨d⟩ := closedIntersectionStalkTensor a b t
  obtain ⟨ea⟩ := pullClosed _ i _ ha
  obtain ⟨eb⟩ := pullClosed _ j _ hb
  exact ⟨t,rfl,⟨e.trans ((TensorProduct.congr ea eb).trans d)⟩⟩

end Product
open private closedModuleStalkQuotientAt from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private pointDim_closedImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

open AdvCommAlg.Koszul CommutativeAlgebraNotes.Intersection

lemma cutsCyclic {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : PrincipalBound R) (E : Type u) [AddCommGroup E] [Module R E]
    (I : Ideal R) (hp : I.IsPrime) (e : E ≃ₗ[R] R ⧸ I)
    (z : List R) (hz : listIdeal z ≠ ⊤)
    (hf : IsFiniteLength R (homology E z 0))
    (hd : ringKrullDim (R ⧸ I) = (z.length : WithBot ℕ∞)) :
    CartierCuts z (Module.annihilator R E) (euler R E z) := by
  have : Module.Finite R E := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hl : IsFiniteLength R (E ⧸ (listIdeal z • (⊤ : Submodule R E))) := by
    change IsFiniteLength R (E ⧸ listSubmodule E z)
    rw [← Module.length_ne_top_iff, ← (homologyZeroEquiv E z).length_eq]
    exact Module.length_ne_top_iff.mpr hf
  have hs : Module.support R (E ⧸ (listIdeal z • (⊤ : Submodule R E))) ⊆
      {IsLocalRing.closedPoint R} :=
    (IsolatedTorSupport.finite_length_iff_support (ModuleCat.of R _)).mp hl
  rw [Module.support_quotient, e.support_eq, Module.support_eq_zeroLocus,
    Ideal.annihilator_quotient] at hs
  rw [e.annihilator_eq, Ideal.annihilator_quotient, euler_congr z e]
  exact cutsOfParameters hdim z ⟨I,hp⟩ (IsLocalRing.le_maximalIdeal hz) hs hd

set_option backward.isDefEq.respectTransparency false in
lemma cutsClosed {k : Type u} [Field k] {X Z : Scheme.{u}} [IsIntegral Z]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (c : Z ⟶ X) [IsClosedImmersion c] (x : X) (t : Z) (ht : c t = x)
    (E : Type u) [AddCommGroup E] [Module (X.presheaf.stalk x) E]
    (e : E ≃ₗ[X.presheaf.stalk x] ModuleStalk (closedModule c) x)
    (z : List (X.presheaf.stalk x)) (hz : listIdeal z ≠ ⊤)
    (hf : IsFiniteLength (X.presheaf.stalk x) (homology E z 0))
    (m : ℕ) (hm : topologicalKrullDim Z = (m : WithBot ℕ∞))
    (hx : HasDimension (pointDim x) ((m : ℤ) - z.length)) :
    CartierCuts z (Module.annihilator (X.presheaf.stalk x) E) (euler (X.presheaf.stalk x) E z) := by
  subst x
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨d⟩ := closedModuleStalkQuotientAt c t
  refine cutsCyclic (principalBound f (c t)) E _ (RingHom.ker_isPrime (c.stalkMap t).hom)
    (e.trans d) z hz hf ?_
  obtain ⟨a,b,ha,hb,hs⟩ := dimAt (c ≫ f) t m hm
  have he : pointDim (c t) = pointDim t := pointDim_closedImmersion c t
  obtain ⟨hx₁,hx₂⟩ := hx
  have hb' : b = ((m : ℤ) - z.length).toNat := by exact_mod_cast hb.symm.trans (he.symm.trans hx₂)
  have hlen : a = z.length := by omega
  exact (ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective
    (c.stalkMap_surjective t))).trans (by simpa only [hlen] using ha)


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem comparison : Specs.GeoVolumeTwo.BettiLength.comparison.{u} := by
  classical
  intro k _ _ P U V _ _ _ _ p _ _ _ i _ j _ n a b hn ha hb d hp x hx y A E
  obtain ⟨W, hw, _, e, het, he⟩ := Diagonal.charts p n hn x
  refine ⟨W, hw, e, het, he, ?_⟩
  intro f g w v
  have comm : W.ι ≫ pullback.diagonal p = pullback.diagonal f ≫ g := by
    apply pullback.hom_ext <;> simp [g]
  have h : y = g v := congrArg (fun l : W.toScheme ⟶ pullback p p => l w) comm
  let c := ((pullback p p).presheaf.stalkCongr (Inseparable.of_eq h)).hom
  let l := c ≫ g.stalkMap v
  have : IsOpenImmersion g := by unfold g; infer_instance
  have hcomm : (pullback.diagonal p).stalkMap x ≫ W.ι.stalkMap w =
      l ≫ (pullback.diagonal f).stalkMap w := by
    change (pullback.diagonal p).stalkMap (W.ι w) ≫ W.ι.stalkMap w =
      (c ≫ g.stalkMap (pullback.diagonal f w)) ≫ (pullback.diagonal f).stalkMap w
    rw [← Scheme.Hom.stalkMap_comp, Category.assoc, ← Scheme.Hom.stalkMap_comp]
    exact Scheme.Hom.stalkMap_congr_hom _ _ comm w
  obtain ⟨hr, hk, _⟩ := Diagonal.equations e w
  obtain ⟨z, hz, hreg, hker⟩ := transport _ _ _ _ hcomm _ hr hk
  have hlen : z.length = n := by
    simpa only [List.length_map, coordinateDifferences, List.length_ofFn] using
      congrArg List.length hz
  have hs : x ∈ genericPointsIn (moduleSupport (closedModule i) ∩
      moduleSupport (closedModule j)) := by
    rw [SchemeFoundations.ChowCycleGroups.closedModuleSupport i,
      SchemeFoundations.ChowCycleGroups.closedModuleSupport j]
    exact hx
  obtain ⟨hfin, hcoeff⟩ := Diagonal.diagonalEuler p _ _
    (SchemeFoundations.ChowCycleGroups.closedModuleCoherent i)
    (SchemeFoundations.ChowCycleGroups.closedModuleCoherent j) x hs z hreg hker
  refine ⟨h, z, hz, hlen, hreg, hker, hfin, ?_, ?_⟩
  · have hy : pullback.fst p p y = x :=
      congrArg (fun l : P ⟶ P => l x) (pullback.diagonal_fst p)
    have hy' : pullback.snd p p y = x :=
      congrArg (fun l : P ⟶ P => l x) (pullback.diagonal_snd p)
    have hmem : x ∈ IntersectionSupport i j := by
      obtain ⟨η,_,rfl⟩ := hx
      exact η.2
    obtain ⟨t, ht, ⟨et⟩⟩ := exteriorStalk p i j y (hy.symm ▸ hmem.1) (hy'.symm ▸ hmem.2)
    let r := pullback.fst (pullback.fst p p) i
    let s := pullback.fst (pullback.snd p p) j
    let T := pullback r s
    obtain ⟨iso⟩ := productIso p i j
    obtain ⟨hprod, hdim⟩ := SchemeFoundations.ProperIntersectionTorCycle.integralProductDimension
      (i ≫ p) (j ≫ p) a b ha hb
    have : IsIntegral T := IsIntegral.of_isIso iso.inv
    have hT : topologicalKrullDim T = ((a + b : ℕ) : WithBot ℕ∞) :=
      (IsHomeomorph.topologicalKrullDim_eq _ iso.hom.homeomorph.isHomeomorph).trans hdim
    refine cutsClosed (pullback.fst p p ≫ p) (intersectionι r s) y t ht E et z
      (by rw [hker]; exact RingHom.ker_ne_top _) (hfin 0) (a+b) hT ?_
    have hd : pointDim y = pointDim x := pointDim_closedImmersion (pullback.diagonal p) x
    rw [hd, hlen, Nat.cast_add]
    exact (Diagonal.properDimension p i j n a b hn ha hb hp).1 x hx
  · let t : CyclePoint P d := ⟨x, (Diagonal.properDimension p i j n a b hn ha hb hp).1 x hx⟩
    exact (toCycle_apply_of_dim (intersectionCycle d i j) t).trans
      (Diagonal.closedDiagonalCoefficient p i j d t hx z hreg hker)

end GeoVolumeTwo.BettiLength
