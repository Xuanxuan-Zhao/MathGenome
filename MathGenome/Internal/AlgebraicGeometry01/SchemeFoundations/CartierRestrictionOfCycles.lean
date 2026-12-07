import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierRestrictionOfCycles
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularKoszulResolution
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierCycleLocality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionCoefficients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u v

namespace SchemeFoundations.CartierRestrictionOfCycles

open Specs.SchemeFoundations.CartierRestrictionOfCycles

theorem finiteLengthEuler : finiteLengthEulerType.{u,v} := by
  intro R _ M _ _ hM t
  let f := mulMap M t
  have hk : IsFiniteLength R f.ker :=
    hM.of_injective (f := f.ker.subtype) (Submodule.subtype_injective _)
  have hi : IsFiniteLength R f.range :=
    hM.of_injective (f := f.range.subtype) (Submodule.subtype_injective _)
  have hq : IsFiniteLength R (M ⧸ f.range) :=
    hM.of_surjective (f := f.range.mkQ) (Submodule.mkQ_surjective _)
  have h₁ := Module.length_eq_add_of_exact f.ker.subtype f.rangeRestrict
    (Submodule.subtype_injective _) f.surjective_rangeRestrict
    (show Function.Exact f.ker.subtype f.rangeRestrict by
      rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
  have h₂ := Module.length_eq_add_of_exact f.range.subtype f.range.mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
  have h := congrArg ENat.toNat (h₁.symm.trans h₂)
  rw [ENat.toNat_add (Module.length_ne_top_iff.mpr hk) (Module.length_ne_top_iff.mpr hi),
    ENat.toNat_add (Module.length_ne_top_iff.mpr hi) (Module.length_ne_top_iff.mpr hq)] at h
  change ((Module.length R (M ⧸ f.range)).toNat : ℤ) -
    ((Module.length R f.ker).toNat : ℤ) = 0
  omega

theorem flatLocalLength : flatLocalLengthType.{u,v} := by
  intro A B _ _ _ _ _ _ _ M _ _
  exact IsLocalRing.length_baseChange A B M

/-- The ideal of possible denominators of a given field element. -/
private def denominatorIdeal {R K : Type u} [CommRing R] [Field K] [Algebra R K] (g : K) :
    Ideal R where
  carrier := {b | ∃ a : R, algebraMap R K a = g * algebraMap R K b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro b c ⟨a, ha⟩ ⟨d, hd⟩
    exact ⟨a + d, by rw [map_add, map_add, mul_add, ha, hd]⟩
  smul_mem' := by
    rintro r b ⟨a, ha⟩
    refine ⟨r * a, ?_⟩
    rw [smul_eq_mul, map_mul, map_mul, ha]
    ring

theorem simultaneousDenominators : simultaneousDenominatorsType.{u} := by
  classical
  intro R K _ _ _ _ _ g s h
  let J := denominatorIdeal (R := R) (g : K)
  have complete (a b : R) (hb : b ≠ 0)
      (hab : algebraMap R K a = (g : K) * algebraMap R K b) :
      a ≠ 0 := by
    intro ha
    rw [ha, map_zero, eq_comm, mul_eq_zero] at hab
    exact hab.elim g.ne_zero (fun hz ↦ hb (map_eq_zero_iff _ (IsFractionRing.injective R K) |>.mp hz))
  obtain hempty | ⟨p, hp⟩ := s.eq_empty_or_nonempty
  · obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R (g : K)
    have hb₀ := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hb' : algebraMap R K b ≠ 0 :=
      fun h ↦ hb₀ ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
    have hEq := (div_eq_iff hb').mp hab
    exact ⟨a, b, complete a b hb₀ hEq, hb₀, by simp [hempty], hEq⟩
  have hnot : ¬ ((J : Set R) ⊆ ⋃ q ∈ s, (q.asIdeal : Set R)) := by
    intro hsubset
    obtain ⟨q, hq, hJ⟩ := (Ideal.subset_union_prime (s := s)
      (f := fun q : PrimeSpectrum R ↦ q.asIdeal) (I := J) p p
      (fun q _ _ _ ↦ q.isPrime)).mp hsubset
    obtain ⟨a, b, _, hb, hab⟩ := h q hq
    exact hb (hJ (show b ∈ J from ⟨a, hab⟩))
  obtain ⟨b, hbJ, hb⟩ := Set.not_subset.mp hnot
  have hb' (q) (hq : q ∈ s) : b ∉ q.asIdeal :=
    fun hmem ↦ hb (Set.mem_iUnion₂.mpr ⟨q, hq, hmem⟩)
  have hb₀ : b ≠ 0 := fun hz ↦ hb' p hp (hz ▸ p.asIdeal.zero_mem)
  obtain ⟨a, hab⟩ := (show ∃ a : R, algebraMap R K a = (g : K) * algebraMap R K b from hbJ)
  refine ⟨a, b, complete a b hb₀ hab, hb₀, ?_, hab⟩
  intro q hq
  obtain ⟨c, d, hc, hd, hcd⟩ := h q hq
  have heq : a * d = c * b := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, hab, hcd]
    ring
  refine ⟨fun ha ↦ ?_, hb' q hq⟩
  have hcb : c * b ∈ q.asIdeal := heq ▸ q.asIdeal.mul_mem_right d ha
  exact (q.isPrime.mem_or_mem hcb).elim hc (hb' q hq)


section Koszul

open AdvCommAlg.Koszul

variable {R : Type u} [CommRing R]

private theorem finiteLength_of_quotient {M : Type v} [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R)
    (hI : IsFiniteLength R (R ⧸ I)) (hM : Module.IsTorsionBySet R M (I : Set R)) :
    IsFiniteLength R M := by
  have hA := (isFiniteLength_iff_isNoetherian_isArtinian.mp hI).2
  have : IsArtinianRing (R ⧸ I) := isArtinian_of_tower R hA
  let := hM.module
  have : IsScalarTower R (R ⧸ I) M := hM.isScalarTower
  have : Module.Finite (R ⧸ I) M := Module.Finite.of_restrictScalars_finite R _ _
  have hB : IsArtinian (R ⧸ I) M := isArtinian_of_fg_of_artinian'
  have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  have hC : IsArtinian R M :=
    (hM.semilinearMap.isArtinian_iff_of_bijective Function.bijective_id).mpr hB
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hC⟩

private theorem listSubmodule_ring (l : List R) :
    listSubmodule R l = (listIdeal l : Submodule R R) := by
  change listIdeal l • (⊤ : Ideal R) = listIdeal l
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

private noncomputable def cokerOnQuotientEquiv (t a : R) :
    MulCoker (R ⧸ Ideal.span {t}) a ≃ₗ[R] R ⧸ Ideal.span {t, a} := by
  let I : Ideal R := Ideal.span {t}
  let J : Ideal R := Ideal.span {a}
  have hr : (mulMap (R ⧸ I) a).range = Submodule.map (Submodule.mkQ I) (J : Submodule R R) := by
    ext z
    change z ∈ (mulMap (R ⧸ I) a).range ↔ z ∈ Submodule.map (Submodule.mkQ I) (J : Submodule R R)
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨r, rfl⟩ := I.mkQ_surjective w
      exact ⟨a * r, J.mul_mem_right r (Ideal.mem_span_singleton_self a), I.mkQ.map_smul a r⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨I.mkQ v, (I.mkQ.map_smul a v).symm⟩
  have hIJ : I ⊔ J = Ideal.span {t, a} := by
    rw [← Ideal.span_union]
    rfl
  exact (Submodule.quotEquivOfEq _ _ hr).trans
    ((Submodule.quotientQuotientEquivQuotientSup (I : Submodule R R) (J : Submodule R R)).trans
      (Submodule.quotEquivOfEq _ _ hIJ))

private theorem koszulPairOfFirst [IsDomain R] [IsNoetherianRing R] (t a : R)
    (ht : t ≠ 0) (h : IsFiniteLength R (R ⧸ Ideal.span {t, a})) :
    (∀ j : ℕ, IsFiniteLength R (homology R [t, a] j)) ∧
      mulEuler (R ⧸ Ideal.span {t}) a = koszulEulerPair t a := by
  let I : Ideal R := Ideal.span {t}
  let J : Ideal R := Ideal.span {t, a}
  let e₀ : homology R [t] 0 ≃ₗ[R] R ⧸ I := (homologyZeroEquiv R [t]).trans
    (Submodule.quotEquivOfEq _ _ (by simp [I, listSubmodule_ring, listIdeal]))
  let e₂ : homology R [t, a] 0 ≃ₗ[R] R ⧸ J := (homologyZeroEquiv R [t, a]).trans
    (Submodule.quotEquivOfEq _ _ (by
      rw [listSubmodule_ring]
      change Ideal.span {r | r ∈ [t, a]} = Ideal.span {t, a}
      congr 1
      ext r
      simp))
  have hw : RingTheory.Sequence.IsWeaklyRegular R [t] := by
    rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    intro x y he
    exact mul_left_cancel₀ ht he
  have hvanish (j : ℕ) (hj : 0 < j) : Subsingleton (homology R [t] j) :=
    weaklyRegular_acyclic R [t] hw j hj
  obtain ⟨S⟩ := append_long_exact_sequence R [t] a
  let g : homology R [t, a] 1 →ₗ[R] R ⧸ I := e₀.toLinearMap.comp (S.projection 0).hom
  let f := mulMap (R ⧸ I) a
  have hg₀ (z : homology R [t, a] 1) : f (g z) = 0 := by
    have h := (S.exact_projection_multiply 0).apply_apply_eq_zero z
    change a • (S.projection 0).hom z = 0 at h
    change a • e₀ ((S.projection 0).hom z) = 0
    rw [← map_smul, h, map_zero]
  let g' := g.codRestrict f.ker hg₀
  have hinj : Function.Injective g' := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hz' : (S.projection 0).hom z = 0 := by
      apply e₀.injective
      have hh : e₀ ((S.projection 0).hom z) = 0 := congrArg Subtype.val hz
      simpa only [map_zero] using hh
    obtain ⟨w, hw'⟩ := (S.exact_inclusion_projection 0 z).mp hz'
    have hw₀ : w = (0 : (coefficientComplex R [t]).homology (0+1)) :=
      (hvanish 1 (by omega)).elim _ _
    rw [hw₀, map_zero] at hw'
    exact hw'.symm
  have hsur : Function.Surjective g' := by
    rintro ⟨z, hz⟩
    have hz' : (homologyScalar (coefficientComplex R [t]) a 0).hom (e₀.symm z) = 0 := by
      apply e₀.injective
      change e₀ (a • e₀.symm z) = e₀ 0
      rw [map_smul, e₀.apply_symm_apply, map_zero]
      exact LinearMap.mem_ker.mp hz
    obtain ⟨w, hw'⟩ := (S.exact_projection_multiply 0 (e₀.symm z)).mp hz'
    refine ⟨w, Subtype.ext ?_⟩
    change e₀ ((S.projection 0).hom w) = z
    rw [hw', e₀.apply_symm_apply]
  let e₁ := LinearEquiv.ofBijective g' ⟨hinj, hsur⟩
  have hk : IsFiniteLength R f.ker := by
    refine finiteLength_of_quotient J h ?_
    rw [← Module.isTorsionBySet_iff_is_torsion_by_span]
    rintro z ⟨b, hb⟩
    rcases Set.mem_insert_iff.mp hb with hbt | hb
    · subst b
      apply Subtype.ext
      change t • (z : R ⧸ I) = 0
      obtain ⟨r, hr⟩ := I.mkQ_surjective (z : R ⧸ I)
      rw [← hr, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_right r (Ideal.mem_span_singleton_self t)
    · have hb' : b = a := Set.mem_singleton_iff.mp hb
      subst b
      exact Subtype.ext (LinearMap.mem_ker.mp z.property)
  have hzero (j : ℕ) (hj : 0 < j) : Subsingleton (homology R [t, a] (j+1)) := by
    have h₀ := hvanish j hj
    have h₁ := hvanish (j+1) (by omega)
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨w, hw⟩ := (S.exact_inclusion_projection j z).mp (h₀.elim _ _)
    have hw₀ : w = (0 : (coefficientComplex R [t]).homology (j+1)) := h₁.elim _ _
    rw [hw₀, map_zero] at hw
    exact hw.symm
  constructor
  · intro j
    rcases j with _ | (_ | j)
    · exact h.of_injective (f := e₂.toLinearMap) e₂.injective
    · exact hk.of_injective (f := e₁.toLinearMap) e₁.injective
    · have hz : Module.length R (homology R [t, a] (j+2)) = 0 :=
        Module.length_eq_zero_iff.mpr (hzero (j+1) (by omega))
      exact Module.length_ne_top_iff.mp (hz.trans_ne (by simp))
  · have hz : Module.length R (homology R [t, a] 2) = 0 :=
      Module.length_eq_zero_iff.mpr (hzero 1 (by omega))
    have hker : Module.length R (homology R [t, a] 1) =
        Module.length R ((mulMap (R ⧸ Ideal.span {t}) a).ker) := e₁.length_eq
    have hcoker : Module.length R (homology R [t, a] 0) =
        Module.length R (MulCoker (R ⧸ Ideal.span {t}) a) :=
      e₂.length_eq.trans (cokerOnQuotientEquiv t a).length_eq.symm
    simp only [mulEuler, koszulEulerPair, intLength, hz, hker, hcoker, ENat.toNat_zero,
      Nat.cast_zero, add_zero]

theorem koszulEulerExchange : koszulEulerExchangeType.{u} := by
  intro R _ _ _ t a ht ha h
  obtain ⟨hfinite, hEuler⟩ := koszulPairOfFirst t a ht h
  have he : ({a, t} : Set R) = {t, a} := Set.pair_comm _ _
  obtain ⟨_, hSwap⟩ := koszulPairOfFirst a t ha (by rwa [he])
  obtain ⟨e⟩ := coefficient_permutation_iso R [t, a] [a, t] (Equiv.swap (0 : Fin 2) 1)
    (by intro j; fin_cases j <;> simp)
  refine ⟨hfinite, hEuler, ?_⟩
  rw [hSwap]
  have hlen (j : ℕ) : Module.length R (homology R [t, a] j) =
      Module.length R (homology R [a, t] j) :=
    (HomologicalComplex.homologyMapIso e j).toLinearEquiv.length_eq
  simp only [koszulEulerPair, intLength, hlen]

end Koszul


section EulerAdditivity

open CategoryTheory.Limits

variable {R : Type u} [CommRing R]

private noncomputable abbrev rangeLength {A B : ModuleCat.{v} R} (f : A ⟶ B) : ℤ :=
  intLength R f.hom.range

private theorem length_of_exact_middle (S : ShortComplex (ModuleCat.{v} R))
    (h : S.Exact) (hB : IsFiniteLength R S.X₂) :
    intLength R S.X₂ = rangeLength S.f + rangeLength S.g := by
  let a := S.g.hom.ker.subtype
  let b := S.g.hom.rangeRestrict
  have hl := Module.length_eq_add_of_exact a b (Submodule.subtype_injective _)
    S.g.hom.surjective_rangeRestrict (by
      rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
  have ha := hB.of_injective (f := a) (Submodule.subtype_injective _)
  have hb := hB.of_surjective (f := b) S.g.hom.surjective_rangeRestrict
  unfold rangeLength intLength
  rw [hl, ENat.toNat_add (Module.length_ne_top_iff.mpr ha)
    (Module.length_ne_top_iff.mpr hb), ← h.moduleCat_range_eq_ker, Int.natCast_add]

private theorem snakeLength (S : ShortComplex.SnakeInput (ModuleCat.{v} R))
    [Mono S.L₁.f] [Epi S.L₂.g]
    (h₂ : IsFiniteLength R S.L₀.X₂)
    (h₃ : IsFiniteLength R S.L₀.X₃) (h₄ : IsFiniteLength R S.L₃.X₁)
    (h₅ : IsFiniteLength R S.L₃.X₂) :
    intLength R S.L₃.X₂ - intLength R S.L₀.X₂ =
      (intLength R S.L₃.X₁ - intLength R S.L₀.X₁) +
        (intLength R S.L₃.X₃ - intLength R S.L₀.X₃) := by
  have e₁ : intLength R S.L₀.X₁ = rangeLength S.L₀.f :=
    (LinearEquiv.ofInjective _ ((ModuleCat.mono_iff_injective _).mp
      (inferInstance : Mono S.L₀.f))).length_eq |> congrArg (fun n => (n.toNat : ℤ))
  have e₂ := length_of_exact_middle _ S.L₀_exact h₂
  have e₃ := length_of_exact_middle _ S.L₁'_exact h₃
  have e₄ := length_of_exact_middle _ S.L₂'_exact h₄
  have e₅ := length_of_exact_middle _ S.L₃_exact h₅
  have e₆ : rangeLength S.L₃.g = intLength R S.L₃.X₃ :=
    (LinearEquiv.ofTop _
      (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp
        (inferInstance : Epi S.L₃.g)))).length_eq |> congrArg (fun n => (n.toNat : ℤ))
  change intLength R S.L₀.X₂ = rangeLength S.L₀.f + rangeLength S.L₀.g at e₂
  change intLength R S.L₀.X₃ = rangeLength S.L₀.g + rangeLength S.δ at e₃
  change intLength R S.L₃.X₁ = rangeLength S.δ + rangeLength S.L₃.f at e₄
  change intLength R S.L₃.X₂ = rangeLength S.L₃.f + rangeLength S.L₃.g at e₅
  omega

private noncomputable def multiplicationSnake (S : ShortComplex (ModuleCat.{v} R))
    (hS : S.ShortExact) (t : R) : ShortComplex.SnakeInput (ModuleCat.{v} R) := by
  let m : S ⟶ S :=
    { τ₁ := ModuleCat.ofHom (mulMap S.X₁ t)
      τ₂ := ModuleCat.ofHom (mulMap S.X₂ t)
      τ₃ := ModuleCat.ofHom (mulMap S.X₃ t)
      comm₁₂ := by ext x; exact map_smul S.f.hom t x
      comm₂₃ := by ext x; exact map_smul S.g.hom t x }
  exact
    { L₀ := kernel m
      L₁ := S
      L₂ := S
      L₃ := cokernel m
      v₀₁ := kernel.ι m
      v₁₂ := m
      v₂₃ := cokernel.π m
      h₀ := kernelIsKernel m
      h₃ := cokernelIsCokernel m
      L₁_exact := hS.exact
      epi_L₁_g := hS.epi_g
      L₂_exact := hS.exact
      mono_L₂_f := hS.mono_f }

/-- Euler length of multiplication is additive in short exact sequences
when each kernel and cokernel has finite length. -/
theorem mulEuler_add_of_shortExact (S : ShortComplex (ModuleCat.{v} R)) (hS : S.ShortExact) (t : R)
    (hc₁ : IsFiniteLength R (MulCoker S.X₁ t))
    (hk₂ : IsFiniteLength R (mulMap S.X₂ t).ker) (hc₂ : IsFiniteLength R (MulCoker S.X₂ t))
    (hk₃ : IsFiniteLength R (mulMap S.X₃ t).ker) :
    mulEuler S.X₂ t = mulEuler S.X₁ t + mulEuler S.X₃ t := by
  let T := multiplicationSnake S hS t
  let k₁ : T.L₀.X₁ ≃ₗ[R] (mulMap S.X₁ t).ker :=
    (T.h₀τ₁.conePointUniqueUpToIso (ModuleCat.kernelIsLimit (ModuleCat.ofHom (mulMap S.X₁ t)))).toLinearEquiv
  let k₂ : T.L₀.X₂ ≃ₗ[R] (mulMap S.X₂ t).ker :=
    (T.h₀τ₂.conePointUniqueUpToIso (ModuleCat.kernelIsLimit (ModuleCat.ofHom (mulMap S.X₂ t)))).toLinearEquiv
  let k₃ : T.L₀.X₃ ≃ₗ[R] (mulMap S.X₃ t).ker :=
    (T.h₀τ₃.conePointUniqueUpToIso (ModuleCat.kernelIsLimit (ModuleCat.ofHom (mulMap S.X₃ t)))).toLinearEquiv
  let c₁ : T.L₃.X₁ ≃ₗ[R] MulCoker S.X₁ t :=
    (T.h₃τ₁.coconePointUniqueUpToIso (ModuleCat.cokernelIsColimit (ModuleCat.ofHom (mulMap S.X₁ t)))).toLinearEquiv
  let c₂ : T.L₃.X₂ ≃ₗ[R] MulCoker S.X₂ t :=
    (T.h₃τ₂.coconePointUniqueUpToIso (ModuleCat.cokernelIsColimit (ModuleCat.ofHom (mulMap S.X₂ t)))).toLinearEquiv
  let c₃ : T.L₃.X₃ ≃ₗ[R] MulCoker S.X₃ t :=
    (T.h₃τ₃.coconePointUniqueUpToIso (ModuleCat.cokernelIsColimit (ModuleCat.ofHom (mulMap S.X₃ t)))).toLinearEquiv
  have : Mono T.L₁.f := hS.mono_f
  have : Epi T.L₂.g := hS.epi_g
  have h := snakeLength T (hk₂.of_injective k₂.injective)
    (hk₃.of_injective k₃.injective) (hc₁.of_injective c₁.injective)
    (hc₂.of_injective c₂.injective)
  unfold intLength at h
  rw [k₁.length_eq, k₂.length_eq, k₃.length_eq, c₁.length_eq, c₂.length_eq, c₃.length_eq] at h
  exact h

end EulerAdditivity


section LocalCoefficients

open scoped Pointwise

variable {R : Type u} [CommRing R]

private theorem range_mulMap {M : Type v} [AddCommGroup M] [Module R M] (t : R) :
    (mulMap M t).range = Ideal.span {t} • (⊤ : Submodule R M) := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.pointwise_smul_def, Submodule.map_top]
  rfl

private theorem no_injective_mul_at_closedPoint {M : Type v} [AddCommGroup M] [Module R M]
    [IsLocalRing R] [Nontrivial M] (hM : IsFiniteLength R M)
    {t : R} (ht : t ∈ IsLocalRing.maximalIdeal R) :
    ¬ Function.Injective (mulMap M t) := by
  intro h
  have hn := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
  have ha := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).2
  have hsur := IsArtinian.surjective_of_injective_endomorphism _ h
  have htop := LinearMap.range_eq_top.mpr hsur
  rw [range_mulMap] at htop
  exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (((Ideal.span_singleton_le_iff_mem _).mpr ht).trans (IsLocalRing.maximalIdeal_le_jacobson _))
    htop.symm

/-- Regularity on the module forces avoidance of all its support components. -/
theorem moduleRegular_avoidsGeneric {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : _root_.SchemeFoundations.DivisorSpecs.EffectiveCartier X) (F : X.Modules)
    (hF : _root_.SchemeFoundations.ChowCycleSpecs.IsCoherent F) (h : ModuleRegular I.val F)
    {x : X} (hx : x ∈ _root_.SchemeFoundations.ChowCycleSpecs.genericPointsIn
      (_root_.SchemeFoundations.ChowCycleSpecs.moduleSupport F)) :
    x ∉ I.val.support := by
  intro hmem
  obtain ⟨U, hxU, t, _, ht⟩ := I.property x
  have hunit : ¬ IsUnit (X.presheaf.germ U.1 x hxU t) := by
    rw [← X.mem_basicOpen' t ⟨x, hxU⟩]
    exact (X.mem_zeroLocus_iff _ _).mp
      ((Scheme.IdealSheafData.mem_support_iff_of_mem hxU).mp hmem) t
      (ht ▸ Ideal.mem_span_singleton_self t)
  obtain ⟨y, hy, rfl⟩ := hx
  have : Nontrivial (_root_.SchemeFoundations.ChowCycleSpecs.ModuleStalk F y.1) := y.2
  exact no_injective_mul_at_closedPoint
    (SchemeFoundations.ChowCycleGroups.genericStalkLength F y.1 hF ⟨y, hy, rfl⟩)
    ((IsLocalRing.mem_maximalIdeal _).mpr hunit) (h U ⟨y.1, hxU⟩ t ht)

private theorem finiteLength_of_support_subset_closedPoint {M : Type v} [AddCommGroup M]
    [Module R M] [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    (h : Module.support R M ⊆ {IsLocalRing.closedPoint R}) : IsFiniteLength R M := by
  let I := Module.annihilator R M
  have hdim : ringKrullDim (R ⧸ I) ≤ 0 := by
    rw [← Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    have : Subsingleton (Module.support R M) :=
      Set.subsingleton_singleton.anti h |>.coe_sort
    exact Order.krullDim_nonpos_of_subsingleton
  have hd : Ring.KrullDimLE 0 (R ⧸ I) := Ring.krullDimLE_iff.mpr (by simpa using hdim)
  have : IsArtinianRing (R ⧸ I) := isArtinianRing_iff_krullDimLE_zero.mpr hd
  have hI : IsFiniteLength R (R ⧸ I) := by
    rw [Module.length_ne_top_iff.symm,
      Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := I))]
    exact Module.length_ne_top
  exact finiteLength_of_quotient I hI (Module.isTorsionBySet_annihilator R M)

theorem mulFiniteLength_of_support {M : Type v} [AddCommGroup M] [Module R M]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] (t : R)
    (h : Module.support R M ∩ PrimeSpectrum.zeroLocus (Ideal.span {t}) ⊆
      {IsLocalRing.closedPoint R}) :
    IsFiniteLength R (LinearMap.ker (mulMap M t)) ∧ IsFiniteLength R (MulCoker M t) := by
  constructor
  · apply finiteLength_of_support_subset_closedPoint
    refine (Set.subset_inter (Module.support_subset_of_injective _
      (Submodule.subtype_injective _)) ?_).trans h
    rw [Module.support_eq_zeroLocus]
    apply PrimeSpectrum.zeroLocus_anti_mono_ideal
    rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
    intro z
    exact Subtype.ext (LinearMap.mem_ker.mp z.property)
  · apply finiteLength_of_support_subset_closedPoint
    change Module.support R (M ⧸ (mulMap M t).range) ⊆ _
    rw [range_mulMap, Module.support_quotient]
    exact h


private theorem mulEuler_congr {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (t : R) :
    mulEuler M t = mulEuler N t := by
  have hr : (mulMap M t).range.map e.toLinearMap = (mulMap N t).range := by
    rw [range_mulMap, range_mulMap, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  have hk : (mulMap M t).ker.map e.toLinearMap = (mulMap N t).ker := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    constructor
    · rintro ⟨z, hz, he⟩
      obtain rfl := e.injective he
      apply LinearMap.mem_ker.mpr
      change t • e z = 0
      rw [← map_smul]
      exact (congrArg e (LinearMap.mem_ker.mp hz)).trans e.map_zero
    · intro hx
      refine ⟨x, LinearMap.mem_ker.mpr (e.injective ?_), rfl⟩
      change e (t • x) = _
      rw [map_zero, map_smul]
      exact LinearMap.mem_ker.mp hx
  have eq₁ := (Submodule.Quotient.equiv _ _ e hr).length_eq
  have eq₂ := (e.ofSubmodules _ _ hk).length_eq
  unfold mulEuler intLength
  rw [eq₁, eq₂]

private noncomputable abbrev localizedLength (p : PrimeSpectrum R) (M : Type u)
    [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M)

private theorem localizedLength_quotient (p : PrimeSpectrum R) :
    localizedLength p (R ⧸ p.asIdeal) = 1 := by
  let A := Localization.AtPrime p.asIdeal
  let S := p.asIdeal.primeCompl
  let g := Algebra.linearMap R A
  let h := Submodule.toLocalizedQuotient' A S g p.asIdeal
  let e := IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S (R ⧸ p.asIdeal)) h
  let e' := LinearEquiv.ofBijective (e.toLinearMap.extendScalarsOfIsLocalization S A) e.bijective
  have hk : p.asIdeal.localized' A S g = IsLocalRing.maximalIdeal A :=
    (Ideal.localized'_eq_map A S p.asIdeal).trans Localization.AtPrime.map_eq_maximalIdeal
  have hs : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨_, IsLocalRing.maximalIdeal.isMaximal _, ⟨LinearEquiv.refl A _⟩⟩
  let e'' := e'.trans (Submodule.quotEquivOfEq _ _ hk)
  exact e''.length_eq.trans (Module.length_eq_one A (A ⧸ IsLocalRing.maximalIdeal A))

private theorem localizedLength_eq_zero {M : Type u} [AddCommGroup M] [Module R M]
    (p : PrimeSpectrum R) (hp : p ∉ Module.support R M) : localizedLength p M = 0 :=
  Module.length_eq_zero_iff.mpr (Module.notMem_support_iff.mp hp)

private theorem localizedLength_congr (p : PrimeSpectrum R) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    localizedLength p M = localizedLength p N := by
  let S := p.asIdeal.primeCompl
  let f := LocalizedModule.map S e.toLinearMap
  exact (LinearEquiv.ofBijective f
    ⟨LocalizedModule.map_injective S _ e.injective, LocalizedModule.map_surjective S _ e.surjective⟩).length_eq

/-- At a point where the local support has dimension at most one, the Euler
length is the sum of the generic lengths times the lengths of the cuts on
the integral components. The finite set consists of the possible nonclosed
support primes. Extra incomparable primes in the set have coefficient zero. -/
theorem mulEuler_primeFiltration [IsLocalRing R] [IsNoetherianRing R]
    (t : R) (s : Finset (PrimeSpectrum R))
    (hnonclosed : ∀ p ∈ s, p ≠ IsLocalRing.closedPoint R)
    (hanti : ∀ p ∈ s, ∀ q ∈ s, p.asIdeal ≤ q.asIdeal → p = q)
    (havoid : ∀ p ∈ s, t ∉ p.asIdeal)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hs : Module.support R M ⊆ insert (IsLocalRing.closedPoint R) (↑s : Set (PrimeSpectrum R))) :
    (∀ p ∈ s, localizedLength p M ≠ ⊤) ∧
    mulEuler M t = ∑ p ∈ s, ((localizedLength p M).toNat : ℤ) *
      intLength R (MulCoker (R ⧸ p.asIdeal) t) := by
  classical
  let bound := insert (IsLocalRing.closedPoint R) (↑s : Set (PrimeSpectrum R))
  have finiteMul (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
      (hN : Module.support R N ⊆ bound) :
      IsFiniteLength R (mulMap N t).ker ∧ IsFiniteLength R (MulCoker N t) := by
    apply mulFiniteLength_of_support
    rintro p ⟨hp, hp'⟩
    rcases hN hp with rfl | hps
    · exact Set.mem_singleton _
    · exact False.elim (havoid p hps (hp' (Ideal.mem_span_singleton_self t)))
  revert hs
  apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime (A := R) (M := M) inferInstance
    (motive := fun N _ _ _ ↦ Module.support R N ⊆ bound →
      (∀ p ∈ s, localizedLength p N ≠ ⊤) ∧
      mulEuler N t = ∑ p ∈ s, ((localizedLength p N).toNat : ℤ) *
        intLength R (MulCoker (R ⧸ p.asIdeal) t))
  · intro N _ _ _ hN _
    have hz (p : PrimeSpectrum R) : localizedLength p N = 0 := by
      apply localizedLength_eq_zero
      rw [Module.support_eq_empty_iff.mpr hN]
      exact Set.notMem_empty _
    exact ⟨fun p _ ↦ by simp, by simp [mulEuler, intLength, Module.length_eq_zero]⟩
  · intro N _ _ _ p e hN
    have hsupport : Module.support R (R ⧸ p.asIdeal) = PrimeSpectrum.zeroLocus p.asIdeal := by
      rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    have hp : p ∈ bound := hN (by
      rw [e.support_eq, hsupport, PrimeSpectrum.mem_zeroLocus])
    have hq (q : PrimeSpectrum R) (hq : q ∈ s) (hne : p ≠ q) :
        localizedLength q N = 0 := by
      apply localizedLength_eq_zero
      rw [e.support_eq, hsupport]
      intro hmem
      have hle : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).mp hmem
      rcases hp with rfl | hps
      · exact hnonclosed q hq (PrimeSpectrum.ext
          (hle.antisymm (IsLocalRing.le_maximalIdeal q.isPrime.ne_top))).symm
      · exact hne (hanti p hps q hq hle)
    have hone : localizedLength p N = 1 :=
      (localizedLength_congr p e).trans (localizedLength_quotient p)
    refine ⟨fun q hqs ↦ ?_, ?_⟩
    · by_cases he : p = q
      · subst q
        simp [hone]
      · simp [hq q hqs he]
    · rw [mulEuler_congr e]
      rcases hp with rfl | hps
      · have hz (q : PrimeSpectrum R) (hqs : q ∈ s) : localizedLength q N = 0 :=
          hq q hqs (Ne.symm (hnonclosed q hqs))
        rw [finiteLengthEuler _ (Module.length_ne_top_iff.mp (by
          have hsimp : IsSimpleModule R (R ⧸ (IsLocalRing.closedPoint R).asIdeal) :=
            isSimpleModule_iff_quot_maximal.mpr
              ⟨_, IsLocalRing.maximalIdeal.isMaximal _, ⟨LinearEquiv.refl R _⟩⟩
          rw [Module.length_eq_one R (R ⧸ (IsLocalRing.closedPoint R).asIdeal)]
          simp)) t]
        exact (Finset.sum_eq_zero fun q hqs ↦ by simp [hz q hqs]).symm
      · rw [Finset.sum_eq_single p _ (fun h ↦ (h hps).elim)]
        · have : (p.asIdeal).IsPrime := p.isPrime
          have htn : Ideal.Quotient.mk p.asIdeal t ≠ 0 :=
            fun ht ↦ havoid p hps (Ideal.Quotient.eq_zero_iff_mem.mp ht)
          have hinj : Function.Injective (mulMap (R ⧸ p.asIdeal) t) := by
            intro a b hab
            exact mul_left_cancel₀ htn hab
          have hzero : Subsingleton (mulMap (R ⧸ p.asIdeal) t).ker := by
            rw [LinearMap.ker_eq_bot.mpr hinj]
            infer_instance
          have := hzero
          simp [hone, mulEuler, intLength]
        · intro q hqs hne
          simp [hq q hqs (Ne.symm hne)]
  · intro A _ _ _ B _ _ _ C _ _ _ f g hf hg hex hA hC hB
    obtain ⟨hA₁, hA₂⟩ := hA ((Module.support_subset_of_injective f hf).trans hB)
    obtain ⟨hC₁, hC₂⟩ := hC ((Module.support_subset_of_surjective g hg).trans hB)
    have hlen (p : PrimeSpectrum R) :
        localizedLength p B = localizedLength p A + localizedLength p C :=
      Module.length_eq_add_of_exact _ _
        (LocalizedModule.map_injective p.asIdeal.primeCompl f hf)
        (LocalizedModule.map_surjective p.asIdeal.primeCompl g hg)
        (LocalizedModule.map_exact p.asIdeal.primeCompl f g hex)
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [hlen]
      exact (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (hA₁ p hp),
        lt_top_iff_ne_top.mpr (hC₁ p hp)⟩).ne
    let S := ShortComplex.moduleCatMk f g (LinearMap.ext fun x ↦ hex.apply_apply_eq_zero x)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hf hg
    have hAl := finiteMul A ((Module.support_subset_of_injective f hf).trans hB)
    have hBl := finiteMul B hB
    have hCl := finiteMul C ((Module.support_subset_of_surjective g hg).trans hB)
    calc
      mulEuler B t = mulEuler A t + mulEuler C t :=
        mulEuler_add_of_shortExact S hS t hAl.2 hBl.1 hBl.2 hCl.1
      _ = _ := by
        rw [hA₂, hC₂, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        rw [hlen, ENat.toNat_add (hA₁ p hp) (hC₁ p hp), Int.natCast_add, add_mul]

end LocalCoefficients

section ClosedImmersions

open CategoryTheory.Limits Topology Order
open _root_.SchemeFoundations.ChowCycleSpecs

variable {X : Scheme.{u}}

open private SchemeFoundations.CartierCycleLocality.pointDim_eq_height
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierCycleLocality

attribute [local instance] specializationOrder in
theorem pointDim_eq_height (x : X) : pointDim x = ↑(Order.height x) :=
  SchemeFoundations.CartierCycleLocality.pointDim_eq_height x

theorem pointDim_add_one_le_of_specializes {x y : X} (h : y ⤳ x) (hne : x ≠ y) :
    pointDim x + 1 ≤ pointDim y :=
  _root_.SchemeFoundations.CartierCycleLocality.pointDim_step h hne

theorem pointDim_le_of_mem_closed {s : Set X} (hs : IsClosed s) {x : X} (hx : x ∈ s) :
    pointDim x ≤ topologicalKrullDim s := by
  exact ((IsEmbedding.inclusion (closure_minimal (Set.singleton_subset_iff.mpr hx) hs)).isInducing).topologicalKrullDim_le


open private eq_of_generic_specializes pointDim_closedImmersion pushGenerator_apply
  residueFieldMap_bijective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

private theorem genericPoint_iff_no_strict_generalization {T : Type*}
    [TopologicalSpace T] [T0Space T] [QuasiSober T] (x : T) :
    x ∈ genericPoints T ↔ ∀ y : T, y ⤳ x → y = x := by
  refine ⟨fun h _ hy ↦ eq_of_generic_specializes h hy, fun h ↦ ?_⟩
  let V : irreducibleComponents T := ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let z := genericPoints.ofComponent V
  have hzx : z.1 ⤳ x := (genericPoints.isGenericPoint_ofComponent V).specializes mem_irreducibleComponent
  exact h z.1 hzx ▸ z.property

open Opposite
set_option backward.isDefEq.respectTransparency false in
private noncomputable def pushforwardStalkMap {Z : Scheme.{u}} (i : Z ⟶ X)
    (F : Z.Modules) (z : Z) :
    ModuleStalk ((Scheme.Modules.pushforward i).obj F) (i z) →ₛₗ[(i.stalkMap z).hom]
      ModuleStalk F z where
  toFun := TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z
  map_add' := map_add (ConcreteCategory.hom (TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z))
  map_smul' r m := by
    let G := (Scheme.Modules.pushforward i).obj F
    obtain ⟨U, hu, a, ha⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hVU, hv, b, hb⟩ := G.presheaf.exists_le_germ_eq m hu
    let a' := X.presheaf.map (homOfLE hVU).op a
    have hra : X.presheaf.germ V (i z) hv a' = r :=
      (X.presheaf.germ_res_apply _ _ _ _).trans ha
    let f := TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z
    have hg (c : Γ(G, V)) :
        f (G.presheaf.germ V (i z) hv c) = F.presheaf.germ (i ⁻¹ᵁ V) z hv c :=
      ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkPushforward_germ Ab.{u} i.base F.presheaf V z hv) c
    change f (r • m) = (i.stalkMap z).hom r • f m
    rw [← hra, ← hb]
    have hG : G.presheaf.germ V (i z) hv (a' • b) =
        (X.presheaf.germ V (i z) hv a' : X.presheaf.stalk (i z)) •
          (G.presheaf.germ V (i z) hv b : ModuleStalk G (i z)) :=
      PresheafOfModules.germ_smul (R := X.presheaf) G.val (i z) V hv a' b
    rw [← hG, hg, hg]
    rw [i.germ_stalkMap_apply]
    let b' : Γ(F, i ⁻¹ᵁ V) := b
    have hF : F.presheaf.germ (i ⁻¹ᵁ V) z hv ((i.app V a') • b') =
        (Z.presheaf.germ (i ⁻¹ᵁ V) z hv (i.app V a') : Z.presheaf.stalk z) •
          (F.presheaf.germ (i ⁻¹ᵁ V) z hv b' : ModuleStalk F z) :=
      PresheafOfModules.germ_smul (R := Z.presheaf) F.val z (i ⁻¹ᵁ V) hv _ _
    exact hF

theorem length_pushforwardStalk {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Z.Modules) (z : Z) :
    Module.length (X.presheaf.stalk (i z)) (ModuleStalk ((Scheme.Modules.pushforward i).obj F) (i z)) =
      Module.length (Z.presheaf.stalk z) (ModuleStalk F z) := by
  let f := pushforwardStalkMap i F z
  have hIso : IsIso (TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _
      i.isClosedEmbedding.isInducing F.presheaf z
  have hbij : Function.Bijective f := ConcreteCategory.bijective_of_isIso
    (TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z)
  let := (i.stalkMap z).hom.toAlgebra
  let : Module (X.presheaf.stalk (i z)) (ModuleStalk F z) :=
    Module.compHom _ (i.stalkMap z).hom
  have : IsScalarTower (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) (ModuleStalk F z) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let f' : ModuleStalk ((Scheme.Modules.pushforward i).obj F) (i z) →ₗ[X.presheaf.stalk (i z)] ModuleStalk F z :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := f.map_smulₛₗ }
  exact (LinearEquiv.ofBijective f' hbij).length_eq.trans
    (Module.length_eq_of_surjective (i.stalkMap_surjective z))

theorem moduleCycle_apply_eq_length {X : Scheme.{u}} [IsNoetherian X]
    (F : X.Modules) (r : ℤ) (x : CyclePoint X r) (hF : IsCoherent F)
    (h : topologicalKrullDim (moduleSupport F) ≤ dimBound r) :
    moduleCycle r F x = (Module.length (X.presheaf.stalk x.1) (ModuleStalk F x.1)).toNat := by
  classical
  have hclosed := SchemeFoundations.ChowCycleGroups.moduleSupportClosed F hF
  rw [SchemeFoundations.ChowCycleGroups.moduleCycleCoefficient r F x hF h]
  by_cases hx : x.1 ∈ moduleSupport F
  · rw [ite_eq_left (_root_.SchemeFoundations.CartierCycleLocality.topSupportGeneric
        hclosed hx h x.property)]
  · rw [ite_eq_right (fun ⟨z, _, hz⟩ ↦ hx (hz ▸ z.property))]
    have : Subsingleton (ModuleStalk F x.1) := not_nontrivial_iff_subsingleton.mp hx
    simp [Module.length_eq_zero]

theorem pushforwardModuleSupport {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (F : Z.Modules) :
    moduleSupport ((Scheme.Modules.pushforward i).obj F) = i '' moduleSupport F := by
  ext x
  let G := (Scheme.Modules.pushforward i).obj F
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    let f := pushforwardStalkMap i F z
    have : IsIso (TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _
        i.isClosedEmbedding.isInducing F.presheaf z
    have hbij : Function.Bijective f := ConcreteCategory.bijective_of_isIso
      (TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z)
    have hmem : i z ∈ i '' moduleSupport F ↔ z ∈ moduleSupport F :=
      i.isClosedEmbedding.injective.mem_set_image
    rw [hmem]
    exact (Equiv.ofBijective f hbij).nontrivial_congr
  · refine iff_of_false ?_ (fun ⟨z, _, hz⟩ ↦ hx ⟨z, hz⟩)
    let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hxU : x ∈ U := hx
    have hU : i ⁻¹ᵁ U = ⊥ := by ext z; simp [U]
    change ¬ Nontrivial (ModuleStalk G x)
    rw [not_nontrivial_iff_subsingleton, subsingleton_iff_forall_eq 0]
    intro m
    obtain ⟨V, hVU, hxV, a, rfl⟩ := G.presheaf.exists_le_germ_eq m hxU
    have hV : i ⁻¹ᵁ V = ⊥ := bot_unique
      (((Opens.map i.base).monotone hVU).trans hU.le)
    have hzero : Subsingleton Γ(F, i ⁻¹ᵁ V) := by
      rw [hV]
      exact AddCommGrpCat.isZero_iff_subsingleton.1
        ((isZero_zero AddCommGrpCat).of_iso
          ((TopCat.Sheaf.isTerminalOfEmpty (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab Z)).uniqueUpToIso
            (Limits.HasZeroObject.zeroIsTerminal (C := AddCommGrpCat))))
    have ha : a = 0 := hzero.elim _ _
    rw [ha]
    exact map_zero (ConcreteCategory.hom (G.presheaf.germ V x hxV))

private theorem genericPointsIn_pushforward {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian Z] (F : Z.Modules) (hF : IsCoherent F) :
    genericPointsIn (moduleSupport ((Scheme.Modules.pushforward i).obj F)) =
      i '' genericPointsIn (moduleSupport F) := by
  rw [pushforwardModuleSupport]
  let s := moduleSupport F
  have hs : IsClosed s := SchemeFoundations.ChowCycleGroups.moduleSupportClosed F hF
  have hi : IsClosed (i '' s) := i.isClosedEmbedding.isClosedMap _ hs
  have : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  have : QuasiSober (i '' s) := hi.isClosedEmbedding_subtypeVal.quasiSober
  ext x
  constructor
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩⟩, hg, rfl⟩
    refine ⟨z, ⟨⟨z, hz⟩, (genericPoint_iff_no_strict_generalization _).mpr ?_, rfl⟩, rfl⟩
    intro y h
    have hy : (⟨i y.1, ⟨y.1, y.2, rfl⟩⟩ : i '' s) ⤳ ⟨i z, ⟨z, hz, rfl⟩⟩ :=
      IsInducing.subtypeVal.specializes_iff.mp ((IsInducing.subtypeVal.specializes_iff.mpr h).map i.continuous)
    exact Subtype.ext (i.isClosedEmbedding.injective (congrArg Subtype.val
      ((genericPoint_iff_no_strict_generalization _).mp hg _ hy)))
  · rintro ⟨z, ⟨⟨z', hz⟩, hg, he⟩, rfl⟩
    change z' = z at he
    subst z'
    refine ⟨⟨i z, ⟨z, hz, rfl⟩⟩, (genericPoint_iff_no_strict_generalization _).mpr ?_, rfl⟩
    rintro ⟨_, ⟨y, hy, rfl⟩⟩ h
    have hy' : (⟨y, hy⟩ : s) ⤳ ⟨z, hz⟩ :=
      IsInducing.subtypeVal.specializes_iff.mp
        (i.isClosedEmbedding.isInducing.specializes_iff.mp (IsInducing.subtypeVal.specializes_iff.mpr h))
    exact Subtype.ext (congrArg (fun w : s => i w.1)
      ((genericPoint_iff_no_strict_generalization _).mp hg _ hy'))

private theorem closedImmersion_residueDegree {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (z : Z) : i.residueDegree z = 1 := by
  unfold Scheme.Hom.residueDegree
  let A := X.residueField (i z)
  let B := Z.residueField z
  let : Algebra A B := (i.residueFieldMap z).hom.toAlgebra
  let e : A ≃ₐ[A] B := AlgEquiv.ofBijective (Algebra.ofId A B) (residueFieldMap_bijective i z)
  simpa using e.toLinearEquiv.finrank_eq.symm

theorem pushforwardModuleCycle {Z : Scheme.{u}} [IsNoetherian X] [IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (F : Z.Modules) (hF : IsCoherent F) (r : ℤ) :
    moduleCycle r ((Scheme.Modules.pushforward i).obj F) = properPush i r (moduleCycle r F) := by
  classical
  have hclosed := SchemeFoundations.ChowCycleGroups.moduleSupportClosed F hF
  have hclosed' := SchemeFoundations.ChowCycleGroups.moduleSupportClosed _
    (SchemeFoundations.CoherentModules.closed_pushforward_coherent i F hF)
  have hdegree := closedImmersion_residueDegree i
  apply Finsupp.ext
  intro x
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport ((Scheme.Modules.pushforward i).obj F)))
      then _ else _) = _
  rw [hclosed'.closure_eq, genericPointsIn_pushforward i F hF]
  let c := moduleCycle r F
  change _ = properPush i r c x
  simp only [properPush, Finsupp.liftAddHom_apply, zmultiplesHom_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, pushGenerator_apply, hdegree, Nat.cast_one]
  by_cases hx : x.1 ∈ Set.range i
  · obtain ⟨z, hz⟩ := hx
    let q : CyclePoint Z r := ⟨z, by simpa only [← pointDim_closedImmersion i z, hz] using x.2⟩
    rw [Finset.sum_eq_single q]
    · simp only [q, hz, ite_true, zsmul_eq_mul, mul_one]
      change _ = if z ∈ genericPointsIn (closure (moduleSupport F)) then _ else 0
      rw [hclosed.closure_eq]
      have hmem : x.1 ∈ i '' genericPointsIn (moduleSupport F) ↔ z ∈ genericPointsIn (moduleSupport F) :=
        hz ▸ (i.isClosedEmbedding.injective.mem_set_image)
      rw [hmem]
      have hl : Module.length (X.presheaf.stalk x.1)
          (ModuleStalk ((Scheme.Modules.pushforward i).obj F) x.1) =
          Module.length (Z.presheaf.stalk z) (ModuleStalk F z) :=
        (congrArg (fun x ↦ Module.length (X.presheaf.stalk x)
          (ModuleStalk ((Scheme.Modules.pushforward i).obj F) x)) hz.symm).trans
          (length_pushforwardStalk i F z)
      rw [hl]
    · intro y _ hy
      have hne : i y.1 ≠ x.1 := fun he ↦ hy (Subtype.ext (i.isClosedEmbedding.injective (he.trans hz.symm)))
      simp [hne]
    · intro hq
      rw [Finsupp.notMem_support_iff.mp hq, zero_smul]
  · rw [ite_eq_right (fun ⟨z, _, hz⟩ ↦ hx ⟨z, hz⟩)]
    apply Eq.symm
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp [show i z.1 ≠ x.1 from fun e ↦ hx ⟨z.1, e⟩]

private theorem ker_intersection (I J : X.IdealSheafData) :
    ((J.comap I.subschemeι).subschemeι ≫ I.subschemeι).ker = I ⊔ J := by
  let i := I.subschemeι
  let j := J.subschemeι
  let k := (J.comap i).subschemeι ≫ i
  let e := J.comapIso i
  have hk : k = e.hom ≫ pullback.fst i j ≫ i := by
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
  have hj : k = e.hom ≫ pullback.snd i j ≫ j := hk.trans (by rw [pullback.condition])
  change k.ker = _
  apply le_antisymm
  · let d := (I ⊔ J).subschemeι
    let a : (I ⊔ J).subscheme ⟶ I.subscheme :=
      IsClosedImmersion.lift i d (by simp [i, d])
    let b : (I ⊔ J).subscheme ⟶ J.subscheme :=
      IsClosedImmersion.lift j d (by simp [j, d])
    have ha : a ≫ i = d := IsClosedImmersion.lift_fac _ _ _
    have hb : b ≫ j = d := IsClosedImmersion.lift_fac _ _ _
    let h := pullback.lift a b (ha.trans hb.symm)
    have he : (h ≫ e.inv) ≫ k = d := by
      simp [hk, h, ha]
    have hker := Scheme.Hom.le_ker_comp (h ≫ e.inv) k
    rw [he] at hker
    simpa [d] using hker
  · refine sup_le ?_ ?_
    · have h := Scheme.Hom.le_ker_comp ((J.comap i).subschemeι) i
      simpa [i, k] using h
    · have h := Scheme.Hom.le_ker_comp (e.hom ≫ pullback.snd i j) j
      rw [Category.assoc, ← hj] at h
      simpa [j] using h

/-- The intersection defined on a Cartier subscheme is the scheme-theoretic
intersection defined by the sum ideal on the ambient scheme. -/
theorem existsIntersectionSubschemeIso (I J : X.IdealSheafData) :
    ∃ e : (J.comap I.subschemeι).subscheme ≅ (I ⊔ J).subscheme,
      e.hom ≫ (I ⊔ J).subschemeι = (J.comap I.subschemeι).subschemeι ≫ I.subschemeι := by
  let f := (J.comap I.subschemeι).subschemeι ≫ I.subschemeι
  let g := (I ⊔ J).subschemeι
  have h : g.ker = f.ker := (Scheme.IdealSheafData.ker_subschemeι _).trans (ker_intersection I J).symm
  let l := IsClosedImmersion.lift g f h.le
  have : IsIso l := IsClosedImmersion.isIso_of_ker_eq f g l (IsClosedImmersion.lift_fac _ _ _) h.symm
  exact ⟨asIso l, IsClosedImmersion.lift_fac _ _ _⟩


open private SchemeFoundations.LineBundles.stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem moduleCycle_iso [IsNoetherian X] (r : ℤ) {F G : X.Modules} (e : F ≅ G) :
    moduleCycle r F = moduleCycle r G := by
  classical
  let L (x : X) : ModuleStalk F x ≃ₗ[X.presheaf.stalk x] ModuleStalk G x :=
    LinearEquiv.ofBijective (SchemeFoundations.LineBundles.stalkMap e.hom x) (ConcreteCategory.bijective_of_isIso
      ((Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor _ x).map e.hom))
  have h : moduleSupport F = moduleSupport G := Set.ext fun x ↦ (L x).toEquiv.nontrivial_congr
  apply Finsupp.ext
  intro x
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport F)) then _ else _) =
    if x.1 ∈ genericPointsIn (closure (moduleSupport G)) then _ else _
  rw [h, (L x.1).length_eq]

private noncomputable def unitPushforwardIso {Y Z : Scheme.{u}}
    (f : Z ⟶ Y) [IsIso f] : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅ closedModule f := by
  let h : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ closedModule f :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : IsIso h := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    have htop : f.opensRange = ⊤ := by
      ext y
      exact iff_true_intro ((ConcreteCategory.bijective_of_isIso f.base).surjective y)
    have hU : IsIso (f.app U) := f.isIso_app U (htop ▸ le_top)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact
      (ConcreteCategory.bijective_of_isIso (f.app U))
  exact asIso h

private theorem closedCycle_iso [IsNoetherian X] {Y Z : Scheme.{u}}
    (i : Y ⟶ X) (j : Z ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    (e : Z ≅ Y) (he : e.hom ≫ i = j) (r : ℤ) :
    closedCycle r j = closedCycle r i := by
  apply moduleCycle_iso
  exact ((Scheme.Modules.pushforwardCongr he).symm.app _ ≪≫
      (Scheme.Modules.pushforwardComp e.hom i).symm.app _) ≪≫
    (Scheme.Modules.pushforward i).mapIso (unitPushforwardIso e.hom).symm

/-- Composing restriction with the closed immersion agrees with taking the
scheme-theoretic cuts in the ambient scheme. -/
theorem restrictCycle_closedPushforward [IsNoetherian X] (I : X.IdealSheafData)
    [IsNoetherian I.subscheme] (r : ℤ) (c : Cycles X r) :
    properPush I.subschemeι (r - 1) (restrictCycle I r c) = restrictCycleAmbient I r c := by
  suffices h : (properPush I.subschemeι (r - 1)).comp (restrictCycle I r) =
      restrictCycleAmbient I r by exact DFunLike.congr_fun h c
  apply Finsupp.addHom_ext
  intro y m
  simp only [AddMonoidHom.comp_apply, restrictCycle, restrictCycleAmbient,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul]
  let J := reducedClosureIdeal y.1
  let j := (J.comap I.subschemeι).subschemeι
  obtain ⟨e, he⟩ := existsIntersectionSubschemeIso I J
  have := noetherianSource j
  have hcoh := SchemeFoundations.ChowCycleGroups.closedModuleCoherent j
  change m • properPush I.subschemeι (r - 1) (moduleCycle (r - 1) (closedModule j)) = _
  rw [← pushforwardModuleCycle I.subschemeι _ hcoh]
  have hcomp : ((Scheme.Modules.pushforward I.subschemeι).obj (closedModule j)) ≅
      closedModule (j ≫ I.subschemeι) := (Scheme.Modules.pushforwardComp j I.subschemeι).app _
  exact congrArg (m • ·) ((moduleCycle_iso _ hcomp).trans
    (closedCycle_iso (I ⊔ J).subschemeι (j ≫ I.subschemeι) e he _))

open private SchemeFoundations.CoherentModules.closed_pullback_coherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

theorem properPush_injective_of_closedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (r : ℤ) :
    Function.Injective (properPush i r) := by
  classical
  intro a b hab
  ext z
  let x : CyclePoint X r := ⟨i z.1, by simpa only [pointDim_closedImmersion] using z.2⟩
  have heval (c : Cycles Z r) : properPush i r c x = c z := by
    simp only [properPush, Finsupp.liftAddHom_apply, zmultiplesHom_apply, Finsupp.sum,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, pushGenerator_apply, closedImmersion_residueDegree,
      Nat.cast_one]
    rw [Finset.sum_eq_single z]
    · simp [x]
    · intro y _ hy
      have : i y.1 ≠ x.1 := fun h ↦ hy (Subtype.ext (i.isClosedEmbedding.injective h))
      simp [this]
    · intro hz
      simp [Finsupp.notMem_support_iff.mp hz]
  simpa only [heval] using DFunLike.congr_fun hab x

/-- Once the ambient quotient coefficients agree, the comparison on the
Cartier subscheme follows by injectivity of its closed-immersion pushforward. -/
theorem moduleRestrictionOnDivisor_of_ambient {X : Scheme.{u}} [IsNoetherian X]
    (I : X.IdealSheafData) [IsNoetherian I.subscheme] (F : X.Modules) (hF : IsCoherent F) (r : ℤ)
    (h : restrictCycleAmbient I r (moduleCycle r F) =
      moduleCycle (r - 1) ((Scheme.Modules.pushforward I.subschemeι).obj (quotientOnDivisor I F))) :
    restrictCycle I r (moduleCycle r F) = moduleCycle (r - 1) (quotientOnDivisor I F) := by
  apply properPush_injective_of_closedImmersion I.subschemeι (r - 1)
  rw [restrictCycle_closedPushforward, h,
    pushforwardModuleCycle I.subschemeι _ (SchemeFoundations.CoherentModules.closed_pullback_coherent _ F hF)]

/-- Subtraction of the two quotient comparisons gives the rational section formula. -/
theorem rationalModuleRestriction_of_moduleRestriction (h : moduleRestrictionType.{u}) :
    rationalModuleRestrictionType.{u} := by
  intro k _ X p hp hq A B F r hF hdim hA hB
  exact congrArg₂ (· - ·) (h p A F r hF hdim hA).2.2 (h p B F r hF hdim hB).2.2

end ClosedImmersions

section RationalEquations

open CategoryTheory.Limits Topology Order
open _root_.SchemeFoundations.DivisorSpecs _root_.SchemeFoundations.ChowCycleSpecs

private theorem unit_at_prime_has_fraction {X : Scheme.{u}} [IsIntegral X] (U : X.affineOpens)
    (x : U.1) (g : X.functionFieldˣ) (hg : g ∈ localUnits X x.1) :
    letI : Nonempty U.1 := ⟨x⟩
    ∃ a b : Γ(X, U.1), a ∉ (U.2.primeIdealOf x).asIdeal ∧ b ∉ (U.2.primeIdealOf x).asIdeal ∧
      algebraMap Γ(X, U.1) X.functionField a = (g : X.functionField) *
        algebraMap Γ(X, U.1) X.functionField b := by
  let : Nonempty U.1 := ⟨x⟩
  let p := (U.2.primeIdealOf x).asIdeal
  have := (U.2.primeIdealOf x).isPrime
  let B := X.presheaf.stalk x.1
  let : Algebra Γ(X, U.1) B := X.presheaf.algebra_section_stalk x
  have : IsLocalization.AtPrime B p := U.2.isLocalization_stalk x
  let := functionField_isScalarTower X U.1 x
  obtain ⟨v, hv⟩ := hg
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective p.primeCompl (v : B)
  change IsLocalization.mk' B a b = (v : B) at hab
  have hu : IsUnit (IsLocalization.mk' B a b) := hab ▸ v.isUnit
  have ha := (IsLocalization.AtPrime.isUnit_mk'_iff B p a b).mp hu
  have eqB : algebraMap Γ(X, U.1) B a = (v : B) * algebraMap Γ(X, U.1) B b :=
    (IsLocalization.mk'_spec B a b).symm.trans (by rw [hab])
  have he : algebraMap B X.functionField (v : B) = (g : X.functionField) :=
    congrArg Units.val hv
  refine ⟨a, b, ha, b.property, ?_⟩
  rw [IsScalarTower.algebraMap_apply Γ(X, U.1) B X.functionField a,
    IsScalarTower.algebraMap_apply Γ(X, U.1) B X.functionField b,
    eqB, map_mul, he]

private theorem not_mem_affinePrincipal_iff {R : CommRingCat.{u}} (a : R) (x : Spec R) :
    x ∉ (affinePrincipal R a).support ↔ a ∉ x.asIdeal := by
  change x ∉ ((affinePrincipal R a).support : Set (Spec R)) ↔ _
  rw [affinePrincipal, Scheme.IdealSheafData.coe_support_ofIdealTop,
    Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq, not_not]
  change x ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv a) ↔ _
  rw [basicOpen_eq_of_affine]
  rfl


private theorem affineAdmissiblePair {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (T : EffectiveCartier X) (D : CartierDiv X) (U : X.affineOpens) (x : U.1)
    (g : X.functionFieldˣ) (hg : HasEquation D U.1 g)
    (hT : ∀ z ∈ genericPoints T.val.subscheme, D.toMul.val ⟨T.val.subschemeι z, trivial⟩ = 1) :
    ∃ a b : Γ(X, U.1), AdmissiblePair T D U a b := by
  classical
  let : Nonempty U.1 := ⟨x⟩
  let j := U.2.fromSpec
  have hj : IsOpenImmersion j := U.2.isOpenImmersion_fromSpec
  let I := T.val.comap j
  let i := I.subschemeι
  let f : I.subscheme ⟶ T.val.subscheme :=
    (T.val.comapIso j).hom ≫ pullback.snd j T.val.subschemeι
  have hf : IsOpenImmersion f := by
    dsimp only [f]
    infer_instance
  have hcomp : f ≫ T.val.subschemeι = i ≫ j := by
    simp only [f, Category.assoc, ← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
    rfl
  have hNoeth := IsLocallyNoetherian.component_noetherian U
  have hNoeth' := noetherianSource i
  let P := i '' genericPoints I.subscheme
  have hfin : P.Finite := (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image i
  let s := hfin.toFinset
  have hFrac := functionField_isFractionRing_of_isAffineOpen X U.1 U.2
  obtain ⟨a, b, ha, hb, havoid, hab⟩ := simultaneousDenominators g s (by
    intro q hq
    have hqP : q ∈ P := hfin.mem_toFinset.mp hq
    obtain ⟨z, hz, rfl⟩ := hqP
    have hgen : f z ∈ genericPoints T.val.subscheme := by
      apply (genericPoint_iff_no_strict_generalization _).mpr
      intro y hy
      obtain ⟨w, rfl⟩ := hy.mem_open f.isOpenEmbedding.isOpen_range
        (Set.mem_range_self z)
      exact congrArg f ((genericPoint_iff_no_strict_generalization _).mp hz w
        (f.isOpenEmbedding.isInducing.specializes_iff.mp hy))
    let y : U.1 := ⟨j (i z), by
      change j (i z) ∈ (U.1 : Set X)
      rw [← U.2.range_fromSpec]
      exact Set.mem_range_self _⟩
    have hy : U.2.primeIdealOf y = i z :=
      j.isOpenEmbedding.injective (U.2.fromSpec_primeIdealOf y)
    have hgy : g ∈ localUnits X y.1 := by
      have hg1 := hg y
      have h := hT (f z) hgen
      change D.toMul.val ⟨(f ≫ T.val.subschemeι) z, trivial⟩ = 1 at h
      rw [hcomp] at h
      exact (QuotientGroup.eq_one_iff _).mp (hg1.symm.trans h)
    simpa only [hy] using unit_at_prime_has_fraction U y g hgy)
  refine ⟨a, b, x, g, hg, ha, hb, ?_, ?_⟩
  · change X.germToFunctionField U.1 a = (g : X.functionField) * X.germToFunctionField U.1 b at hab
    simpa only [sectionInField, RingHom.comp_apply, Scheme.algebraMap_germ_eq_germToFunctionField]
      using hab
  · intro z hz
    obtain ⟨hn, hd⟩ := havoid (i z) (hfin.mem_toFinset.mpr ⟨z, hz, rfl⟩)
    exact ⟨(not_mem_affinePrincipal_iff a _).mpr hn, (not_mem_affinePrincipal_iff b _).mpr hd⟩

theorem existsAdmissiblePair {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (T : EffectiveCartier X) (D : CartierDiv X)
    (hT : ∀ z ∈ genericPoints T.val.subscheme, D.toMul.val ⟨T.val.subschemeι z, trivial⟩ = 1)
    (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a b : Γ(X, U.1)), AdmissiblePair T D U a b := by
  obtain ⟨V, hx, j, g, hg⟩ := D.toMul.property ⟨x, trivial⟩
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  let U' : X.affineOpens := ⟨U, hU⟩
  have hEq : HasEquation D U g := fun y ↦ hg ⟨y.1, hUV y.2⟩
  obtain ⟨a, b, hab⟩ := affineAdmissiblePair T D U' ⟨x, hxU⟩ g hEq hT
  exact ⟨U', hxU, a, b, hab⟩

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

attribute [local instance] specializationOrder in
private theorem order_eq_zero_of_localUnit (x : X) (g : X.functionFieldˣ)
    (hg : g ∈ localUnits X x) : Scheme.ord g.val x = 0 := by
  by_cases hx : Order.coheight x = 1
  · have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
    obtain ⟨u, hu⟩ := hg
    have he : algebraMap (X.presheaf.stalk x) X.functionField u.val = g.val :=
      congrArg Units.val hu
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx, ← he]
    change Multiplicative.toAdd ((Ring.ordFrac (X.presheaf.stalk x)
      (algebraMap (X.presheaf.stalk x) X.functionField u.val)).unzeroD 1) = 0
    rw [Ring.ordFrac_of_isUnit u.isUnit]
    rfl
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

private theorem order_eq_of_equationClass (x : X) (g h : X.functionFieldˣ)
    (hEq : equationClass x g = equationClass x h) : Scheme.ord g.val x = Scheme.ord h.val x := by
  have hu : g * h⁻¹ ∈ localUnits X x := (QuotientGroup.eq_one_iff _).mp (by
    change equationClass x (g * h⁻¹) = 1
    rw [map_mul, map_inv, hEq, mul_inv_cancel])
  have hh : (g * h⁻¹) * h = g := by simp
  have hl := Scheme.ord_mul (x := x) (g * h⁻¹).ne_zero h.ne_zero
  change Scheme.ord (((g * h⁻¹) * h : X.functionFieldˣ) : X.functionField) x = _ at hl
  rw [hh, order_eq_zero_of_localUnit x _ hu, zero_add] at hl
  exact hl

omit [IsLocallyNoetherian X] in
private theorem existsLocalEquation (D : CartierDiv X) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (g : X.functionFieldˣ), HasEquation D U g := by
  obtain ⟨U, hx, _, g, h⟩ := D.toMul.property ⟨x, trivial⟩
  exact ⟨U, hx, g, h⟩

private noncomputable def cartierOrder (D : CartierDiv X) (x : X) : ℤ :=
  Scheme.ord (existsLocalEquation D x).choose_spec.choose_spec.choose.val x

private theorem cartierOrder_eq (D : CartierDiv X) {x : X} {U : X.Opens}
    (hx : x ∈ U) (g : X.functionFieldˣ) (h : HasEquation D U g) :
    cartierOrder D x = Scheme.ord g.val x := by
  unfold cartierOrder
  exact order_eq_of_equationClass x _ _
    (((existsLocalEquation D x).choose_spec.choose_spec.choose_spec
      ⟨x, (existsLocalEquation D x).choose_spec.choose⟩).symm.trans (h ⟨x, hx⟩))

/-- The signed divisor cycle in dimension r, calculated from local equations. -/
theorem existsSignedDivisorCycle [CompactSpace X] (D : CartierDiv X) (r : ℤ) :
    ∃ W : Cycles X r, ∀ y : CyclePoint X r, ∀ (U : X.Opens)
      (_ : y.1 ∈ U) (g : X.functionFieldˣ), HasEquation D U g →
        W y = Scheme.ord g.val y.1 := by
  let c : AlgebraicCycle X ℤ :=
    ⟨cartierOrder D, Set.subset_univ _, by
      intro x _
      obtain ⟨U, hx, g, hg⟩ := existsLocalEquation D x
      obtain ⟨V, hV, hfin⟩ := SchemeFoundations.CartierAndWeilDivisors.principalWeilLocallyFinite X g x
      refine ⟨(U : Set X) ∩ V, Filter.inter_mem (U.isOpen.mem_nhds hx) hV, hfin.subset ?_⟩
      intro y hy
      exact ⟨hy.1.2, fun hzero ↦ hy.2 ((cartierOrder_eq D hy.1.1 g hg).trans hzero)⟩⟩
  exact ⟨cutCycle r c, fun y _ hy g hg ↦ cartierOrder_eq D hy g hg⟩


attribute [local instance] specializationOrder in
omit [IsLocallyNoetherian X] in
private theorem genericPoint_not_mem_effectiveCartier (T : EffectiveCartier X) :
    genericPoint X ∉ T.val.support := by
  intro hmem
  obtain ⟨U, hU, t, ht, he⟩ := T.property (genericPoint X)
  have : Nonempty U.1 := ⟨⟨_, hU⟩⟩
  have hnonzero : X.presheaf.germ U.1 (genericPoint X) hU t ≠ 0 := by
    exact (map_ne_zero_iff _ (germ_injective_of_isIntegral _ _ _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ht)
  have hu : IsUnit (X.presheaf.germ U.1 (genericPoint X) hU t : X.functionField) :=
    isUnit_iff_ne_zero.mpr hnonzero
  have hbasic : genericPoint X ∈ X.basicOpen t := (X.mem_basicOpen' t ⟨_, hU⟩).mpr hu
  have hm := (Scheme.IdealSheafData.mem_support_iff_of_mem hU).mp hmem
  exact (X.mem_zeroLocus_iff _ _).mp hm t (he ▸ Ideal.mem_span_singleton_self t) hbasic

attribute [local instance] specializationOrder in
omit [IsLocallyNoetherian X] in
private theorem generic_of_height_one_on_cartier (T : EffectiveCartier X)
    (z : T.val.subscheme) (hz : Order.coheight (T.val.subschemeι z) = 1) :
    z ∈ genericPoints T.val.subscheme := by
  apply (genericPoint_iff_no_strict_generalization _).mpr
  intro w hw
  by_contra hn
  let i := T.val.subschemeι
  have hspec : i w ⤳ i z := hw.map i.continuous
  have hne : i z ≠ i w := fun e ↦ hn (i.isClosedEmbedding.injective e.symm)
  have hbelow : i z < i w := lt_of_le_of_ne hspec hne
  have hne' : i w ≠ genericPoint X := by
    intro e
    apply genericPoint_not_mem_effectiveCartier T
    change genericPoint X ∈ (T.val.support : Set X)
    rw [← e, ← T.val.range_subschemeι]
    exact Set.mem_range_self w
  have hg : i w < genericPoint X :=
    lt_of_le_of_ne ((genericPoint_spec X).specializes trivial) hne'
  have h₁ := Order.coheight_add_one_le hg
  have h₂ := Order.coheight_add_one_le hbelow
  have h₀ : Order.coheight (genericPoint X) = 0 :=
    Order.coheight_eq_zero.mpr (fun _ _ ↦ (genericPoint_spec X).specializes trivial)
  rw [h₀, zero_add] at h₁
  rw [hz] at h₂
  have ht : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left h₁ 1).trans h₂
  norm_num at ht

/-- The signed divisor cycle has no component in T when its Cartier class at
every generic point of T is trivial. -/
theorem existsSignedDivisorCycleAvoiding [CompactSpace X] (T : EffectiveCartier X)
    (D : CartierDiv X) (r : ℤ)
    (hT : ∀ z ∈ genericPoints T.val.subscheme, D.toMul.val ⟨T.val.subschemeι z, trivial⟩ = 1) :
    ∃ W : Cycles X r, (∀ y : CyclePoint X r, ∀ (U : X.Opens)
      (_ : y.1 ∈ U) (g : X.functionFieldˣ), HasEquation D U g →
        W y = Scheme.ord g.val y.1) ∧
      Specs.SchemeFoundations.CartierRestrictionOfCycles.MeetsProperly T.val W := by
  obtain ⟨W, hW⟩ := existsSignedDivisorCycle D r
  refine ⟨W, hW, ?_⟩
  intro y hy hym
  have hWne := Finsupp.mem_support_iff.mp hy
  obtain ⟨U, hU, g, hg⟩ := existsLocalEquation D y.1
  rw [hW y U hU g hg] at hWne
  have h1 : Order.coheight y.1 = 1 := by
    by_contra h
    exact hWne (Scheme.ord_eq_zero_of_coheight_neq_one h _)
  have hym' : y.1 ∈ (T.val.support : Set X) := hym
  rw [← T.val.range_subschemeι] at hym'
  obtain ⟨z, hz⟩ := hym'
  have h := hT z (generic_of_height_one_on_cartier T z (hz.symm ▸ h1))
  have hu : g ∈ localUnits X y.1 := by
    rw [hz] at h
    exact (QuotientGroup.eq_one_iff _).mp ((hg ⟨y.1, hU⟩).symm.trans h)
  exact hWne (order_eq_zero_of_localUnit y.1 g hu)

end RationalEquations

section FlatBaseChange

variable {A B: Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {M : Type v} [AddCommGroup M] [Module A M]

private theorem baseChange_mulMap (t : A) :
    TensorProduct.AlgebraTensorModule.lTensor B B (mulMap M t) =
      mulMap (B ⊗[A] M) (algebraMap A B t) := by
  apply LinearMap.restrictScalars_injective A
  apply TensorProduct.ext'
  intro b m
  change b ⊗ₜ[A] (t • m) = algebraMap A B t • (b ⊗ₜ[A] m)
  rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]
  rfl

/-- The multiplication map stays injective after flat base change. -/
theorem baseChange_mul_injective [Module.Flat A B] {t : A}
    (ht : Function.Injective (mulMap M t)) :
    Function.Injective (mulMap (B ⊗[A] M) (algebraMap A B t)) := by
  rw [← baseChange_mulMap]
  exact Module.Flat.lTensor_preserves_injective_linearMap (mulMap M t) ht

/-- Quotienting by the multiplication map commutes with scalar extension. -/
noncomputable def baseChange_mulCoker (t : A) :
    B ⊗[A] MulCoker M t ≃ₗ[B] MulCoker (B ⊗[A] M) (algebraMap A B t) := by
  let S := (mulMap M t).range
  let f := TensorProduct.AlgebraTensorModule.lTensor B B S.mkQ
  have hsur : Function.Surjective f := LinearMap.lTensor_surjective _
    (Submodule.mkQ_surjective _)
  refine (f.quotKerEquivOfSurjective hsur).symm.trans (Submodule.quotEquivOfEq _ _ ?_)
  rw [← baseChange_mulMap]
  exact (LinearMap.exact_iff.mp (lTensor_exact B
    (LinearMap.exact_map_mkQ_range (mulMap M t)) (Submodule.mkQ_surjective _)))

/-- On affine schemes, the inverse image ideal sheaf is computed by ideal extension. -/
theorem affine_comap_ofIdealTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).comap f =
      Scheme.IdealSheafData.ofIdealTop (J.map f.appTop.hom) := by
  let E (W : Scheme.{u}) [IsAffine W] := (Scheme.IdealSheafData.equivOfIsAffine (X := W)).toOrderIso
  have h (K : X.IdealSheafData) :
      (Scheme.IdealSheafData.ofIdealTop J).comap f ≤ K ↔
        Scheme.IdealSheafData.ofIdealTop (J.map f.appTop.hom) ≤ K := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map,
      Scheme.ker_of_isAffine]
    conv_rhs => rw [← K.ker_subschemeι, Scheme.ker_of_isAffine]
    change (E Y).symm J ≤ (E Y).symm (RingHom.ker (K.subschemeι ≫ f).appTop.hom) ↔
      (E X).symm (J.map f.appTop.hom) ≤ (E X).symm (RingHom.ker K.subschemeι.appTop.hom)
    rw [(E Y).symm.le_iff_le, (E X).symm.le_iff_le, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
      ← RingHom.comap_ker, Ideal.map_le_iff_le_comap]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)


theorem affinePrincipal_comap {R S : CommRingCat.{u}} (f : R ⟶ S) (a : R) :
    (affinePrincipal R a).comap (Spec.map f) = affinePrincipal S (f a) := by
  unfold affinePrincipal
  rw [affine_comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
  have eq : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
    exact congrArg Quiver.Hom.unop (ΓSpec.adjunction.counit.naturality f.op)
  exact congrArg (fun t ↦ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}))
    (ConcreteCategory.congr_hom eq a)

theorem affinePrincipal_effective (R : CommRingCat.{u}) (a : R) (ha : a ∈ nonZeroDivisors R) :
    SchemeFoundations.DivisorSpecs.IsEffectiveCartier (affinePrincipal R a) := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, (Scheme.ΓSpecIso R).inv a,
    ?_, ?_⟩
  · apply mem_nonZeroDivisors_of_injective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).injective
    simpa using ha
  · simp [affinePrincipal]


theorem comap_fromSpec_eq_ofIdealTop {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    I.comap U.2.fromSpec =
      Scheme.IdealSheafData.ofIdealTop ((I.ideal U).map (Scheme.ΓSpecIso Γ(X, U.1)).inv.hom) := by
  let f := U.2.fromSpec
  let A := Γ(X, U.1)
  have : IsOpenImmersion f := U.2.isOpenImmersion_fromSpec
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id]
  simp
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  let e := (f.appIso ⊤).commRingCatIsoToRingEquiv
  change (I.ideal ⟨f ''ᵁ ⊤, _⟩).comap e.symm.toRingHom = _
  refine (Ideal.comap_symm e).trans ?_
  change (I.ideal ⟨f ''ᵁ ⊤, _⟩).map (f.appIso ⊤).hom.hom = _
  have hopen : f ''ᵁ ⊤ = U.1 := by
    apply TopologicalSpace.Opens.ext
    simpa using U.2.range_fromSpec
  have happ : (f.appIso ⊤).hom = (X.presheaf.map (eqToHom hopen.symm).op) ≫ (Scheme.ΓSpecIso A).inv := by
    rw [Scheme.Hom.appIso_hom', ← f.map_appLE' _ hopen.symm]
    congr 1
    unfold Scheme.Hom.appLE
    rw [U.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    rfl
  rw [happ, CommRingCat.hom_comp, ← Ideal.map_map]
  exact congrArg (Ideal.map (Scheme.ΓSpecIso A).inv.hom)
    (I.map_ideal' (U := U) (V := ⟨f ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion f⟩)
      (eqToHom hopen.symm).op)


/-- Pulling back an effective Cartier divisor by a flat map gives an
effective Cartier divisor, checked on affine charts of the actual schemes. -/
theorem comap_effectiveCartier {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (I : SchemeFoundations.DivisorSpecs.EffectiveCartier Y) :
    SchemeFoundations.DivisorSpecs.IsEffectiveCartier (I.val.comap f) := by
  intro x
  obtain ⟨U, hU, t, ht, hIt⟩ := I.property (f x)
  obtain ⟨V, hV, hx, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U.1 from hU)
  let V' : X.affineOpens := ⟨V, hV⟩
  let φ := f.appLE U.1 V hVU
  let : Algebra Γ(Y, U.1) Γ(X, V) := φ.hom.toAlgebra
  have hFlat : Module.Flat Γ(Y, U.1) Γ(X, V) := f.flat_appLE U.2 hV hVU
  refine ⟨V', hx, φ t, ?_, ?_⟩
  · have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, V)) ht
    rw [mem_nonZeroDivisors_iff_left]
    intro b hb
    apply hreg.right_eq_zero_of_smul
    rwa [Algebra.smul_def]
  · have e := congrArg (fun h : Spec Γ(X, V) ⟶ Y ↦ I.val.comap h)
      (IsAffineOpen.SpecMap_appLE_fromSpec f U.2 hV hVU)
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      comap_fromSpec_eq_ofIdealTop I.val U, hIt, Ideal.map_span, Set.image_singleton] at e
    change (affinePrincipal Γ(Y, U.1) t).comap (Spec.map φ) =
      (I.val.comap f).comap hV.fromSpec at e
    rw [affinePrincipal_comap, comap_fromSpec_eq_ofIdealTop (I.val.comap f) V'] at e
    have e' := congrArg (fun J : (Spec Γ(X, V)).IdealSheafData =>
      J.ideal ⟨⊤, isAffineOpen_top _⟩) e
    simp [affinePrincipal] at e'
    let k := (Scheme.ΓSpecIso Γ(X, V)).symm.commRingCatIsoToRingEquiv
    have hL : (Ideal.span {φ t}).map k.toRingHom = Ideal.span {k (φ t)} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    change Ideal.span {k (φ t)} = (((I.val.comap f).ideal V').map k.toRingHom) at e'
    rw [← hL] at e'
    ext z
    have hmem : k z ∈ (((I.val.comap f).ideal V').map k.toRingHom) ↔
        k z ∈ (Ideal.span {φ t}).map k.toRingHom := by rw [e']
    exact (Ideal.apply_mem_of_equiv_iff (f := k) (x := z)).symm.trans
      (hmem.trans (Ideal.apply_mem_of_equiv_iff (f := k) (x := z)))

open _root_.SchemeFoundations.ChowCycleSpecs Topology
open private flat_inverseImage_generic from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

private theorem generic_closedModule {Z X : Scheme.{u}} [IsNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] (x : X)
    (h : x ∈ genericPointsIn (closure (moduleSupport (closedModule i)))) :
    ∃ z ∈ genericPoints Z, i z = x := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  let F : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  have hF := SchemeFoundations.CoherentModules.coherent_structure_sheaf Z
  have he := (SchemeFoundations.ChowCycleGroups.closedModuleSupport i).symm.trans
    (pushforwardModuleSupport i F)
  have hs : moduleSupport F = Set.univ := by
    apply i.isClosedEmbedding.injective.image_injective
    exact he.symm.trans Set.image_univ.symm
  have hc := SchemeFoundations.ChowCycleGroups.moduleSupportClosed _
    (SchemeFoundations.ChowCycleGroups.closedModuleCoherent i)
  rw [hc.closure_eq, genericPointsIn_pushforward i F hF, hs] at h
  obtain ⟨z, ⟨z', hg, rfl⟩, rfl⟩ := h
  refine ⟨z'.1, (genericPoint_iff_no_strict_generalization _).mpr ?_, rfl⟩
  intro y hy
  have h' : (⟨y, Set.mem_univ y⟩ : (Set.univ : Set Z)) ⤳ z' :=
    IsInducing.subtypeVal.specializes_iff.mp hy
  have : QuasiSober (Set.univ : Set Z) := isClosed_univ.isClosedEmbedding_subtypeVal.quasiSober
  exact congrArg Subtype.val ((genericPoint_iff_no_strict_generalization _).mp hg _ h')

/-- Flat inverse images of generators avoiding a Cartier equation still
avoid the pulled-back equation. Scheme multiplicities are allowed. -/
theorem meetsProperly_flatPull {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] (e : ℕ) (he : PureRelativeDimension f e) {r : ℤ}
    (I : Y.IdealSheafData) (c : Cycles Y r) (h : MeetsProperly I c) :
    MeetsProperly (I.comap f) (flatPull f r e he c) := by
  classical
  intro x hx
  have hx' := Finsupp.mem_support_iff.mp hx
  simp only [flatPull, Finsupp.liftAddHom_apply, Finsupp.sum, zmultiplesHom_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply] at hx'
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ c.support,
      closedCycle (r + e) (inverseImageClosure f y.1).subschemeι x ≠ 0 := by
    by_contra hn
    apply hx'
    apply Finset.sum_eq_zero
    intro y hy
    have hzero : closedCycle (r + e) (inverseImageClosure f y.1).subschemeι x = 0 :=
      not_ne_iff.mp (fun h' ↦ hn ⟨y, hy, h'⟩)
    rw [hzero, smul_zero]
  let i := (inverseImageClosure f y.1).subschemeι
  have hg : x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule i))) := by
    by_contra hn
    apply hyx
    change (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule i))) then _ else 0) = 0
    rw [ite_eq_right hn]
  obtain ⟨z, hz, hxz⟩ := generic_closedModule i x.1 hg
  have hfy := (congrArg f hxz).symm.trans (flat_inverseImage_generic f y.1 z hz)
  change x.1 ∉ (I.comap f).support
  rw [Scheme.IdealSheafData.support_comap]
  change f x.1 ∉ I.support
  exact hfy.symm ▸ h y hy

end FlatBaseChange

/-- At a point of the cut dimension, identify the geometric coefficient sum with
the prime-filtration formula in the ambient local ring. -/
theorem restrictionEuler : restrictionEulerType.{u} := by
  classical
  intro k _ X p _ _ I F r hF hdim havoid U x hx t ht
  have : IsNoetherian X := noetherianSource p
  let M := _root_.SchemeFoundations.ChowCycleSpecs.ModuleStalk F x.1
  let a := X.presheaf.germ U.1 x.1 hx t
  have := _root_.SchemeFoundations.CartierRestrictionStalks.coherentStalkFinite F hF x.1
  obtain ⟨s, _, hclosed, hanti, ha, hs, _, hcoeff⟩ :=
    _root_.SchemeFoundations.CartierRestrictionCoefficients.restrictionCoefficientSum
      p I F r hF hdim havoid U x hx t ht
  have hlength := mulFiniteLength_of_support (M := M) a (by
    rintro q ⟨hq, hva⟩
    rcases hs hq with he | hmem
    · exact he
    · exact (ha q hmem (hva (Ideal.mem_span_singleton_self a))).elim)
  have hEuler := (mulEuler_primeFiltration a s hclosed hanti ha M hs).2
  exact ⟨hlength.2, hlength.1, hcoeff.trans hEuler.symm⟩

theorem flatModuleCycle : flatModuleCycleType.{u} :=
  _root_.SchemeFoundations.CartierFlatModuleCycles.flatModuleCycle

section ModuleRestrictionProof

open Topology
open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.CartierRestrictionStalks
  (closedPullbackStalkQuotient coherentPullback)
open private SchemeFoundations.CoherentModules.coherent_isQuasicoherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private SchemeFoundations.CartierFlatModuleCycles.supportDim_le_of_pointDim_le
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles

private theorem quotientSupport_subset {X : Scheme.{u}} (I : EffectiveCartier X)
    (F : X.Modules) [F.IsQuasicoherent] :
    moduleSupport ((Scheme.Modules.pushforward I.val.subschemeι).obj (quotientOnDivisor I.val F))
      ⊆ moduleSupport F ∩ (I.val.support : Set X) := by
  intro x hx
  obtain ⟨U, hxU, t, _, hIt⟩ := I.property x
  obtain ⟨⟨iso⟩, hout⟩ := closedPullbackStalkQuotient I F U t hIt ⟨x, hxU⟩
  constructor
  · by_contra hn
    have : Subsingleton (ModuleStalk F x) := not_nontrivial_iff_subsingleton.mp hn
    have : Subsingleton (ModuleStalk ((Scheme.Modules.pushforward I.val.subschemeι).obj
        (quotientOnDivisor I.val F)) x) := iso.toEquiv.subsingleton
    exact (not_nontrivial_iff_subsingleton.mpr inferInstance) hx
  · by_contra hn
    have hnot : x ∉ Set.range I.val.subschemeι := by
      rw [I.val.range_subschemeι]
      exact hn
    exact (not_nontrivial_iff_subsingleton.mpr (hout hnot)) hx

/-- Cutting a coherent module whose generic points avoid the divisor drops its support dimension. -/
theorem quotientSupport_dimension {X : Scheme.{u}} [IsNoetherian X]
    (I : EffectiveCartier X) (F : X.Modules) (r : ℤ) (hF : IsCoherent F)
    (hbound : topologicalKrullDim (moduleSupport F) ≤ dimBound r)
    (havoid : ∀ x ∈ genericPointsIn (moduleSupport F), x ∉ I.val.support) :
    topologicalKrullDim
        (moduleSupport ((Scheme.Modules.pushforward I.val.subschemeι).obj
          (quotientOnDivisor I.val F))) ≤ dimBound (r - 1) := by
  let i := I.val.subschemeι
  let P := (Scheme.Modules.pushforward i).obj (quotientOnDivisor I.val F)
  have : IsNoetherian I.val.subscheme := noetherianSource i
  have := SchemeFoundations.CoherentModules.coherent_isQuasicoherent hF
  have hP : IsCoherent P :=
    SchemeFoundations.CoherentModules.closed_pushforward_coherent i _
      (coherentPullback i F hF)
  have hfclosed := SchemeFoundations.ChowCycleGroups.moduleSupportClosed F hF
  have hpclosed := SchemeFoundations.ChowCycleGroups.moduleSupportClosed P hP
  change topologicalKrullDim (moduleSupport P) ≤ dimBound (r - 1)
  apply SchemeFoundations.CartierFlatModuleCycles.supportDim_le_of_pointDim_le hpclosed
  intro x hx
  obtain ⟨hxF, hxI⟩ := quotientSupport_subset I F hx
  have : QuasiSober (moduleSupport F) := hfclosed.isClosedEmbedding_subtypeVal.quasiSober
  let x' : moduleSupport F := ⟨x, hxF⟩
  let C : irreducibleComponents (moduleSupport F) :=
    ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x'⟩
  let y := genericPoints.ofComponent C
  have hy : y.1.1 ∈ genericPointsIn (moduleSupport F) := ⟨y.1, y.2, rfl⟩
  have hsp' : y.1 ⤳ x' := (genericPoints.isGenericPoint_ofComponent C).specializes
    (show x' ∈ (C : Set (moduleSupport F)) from mem_irreducibleComponent)
  have hsp : y.1.1 ⤳ x := hsp'.map continuous_subtype_val
  have hne : x ≠ y.1.1 := fun he => havoid y.1.1 hy (he ▸ hxI)
  have hstep := (pointDim_add_one_le_of_specializes hsp hne).trans
    ((pointDim_le_of_mem_closed hfclosed y.1.2).trans hbound)
  have hnonneg : 0 ≤ pointDim x := by
    rw [pointDim_eq_height]
    exact_mod_cast (bot_le : (0 : ℕ∞) ≤ _)
  have hlow : (1 : WithBot ℕ∞) ≤ pointDim x + 1 := by
    simpa using add_le_add_left hnonneg (1 : WithBot ℕ∞)
  have hr : 0 ≤ r := by
    by_contra h
    rw [dimBound, ite_eq_right h] at hstep
    have hbad : (1 : WithBot ℕ∞) ≤ ⊥ := hlow.trans hstep
    simp at hbad
  have hr' : 0 ≤ r - 1 := by
    have hdim : (1 : WithBot ℕ∞) ≤ (r.toNat : WithBot ℕ∞) := by
      rw [dimBound, ite_eq_left hr] at hstep
      exact hlow.trans hstep
    have hnat : 1 ≤ r.toNat := by exact_mod_cast hdim
    omega
  rw [dimBound, ite_eq_left hr']
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  have hnat : (r - 1).toNat + 1 = r.toNat := by omega
  rw [show ((r - 1).toNat : WithBot ℕ∞) + 1 = (r.toNat : WithBot ℕ∞) by exact_mod_cast hnat]
  simpa only [dimBound, ite_eq_left hr] using hstep

theorem moduleRestriction : moduleRestrictionType.{u} := by
  intro k _ X p _ _
  let := noetherianSource p
  intro I F r hF hbound hreg
  let i := I.val.subschemeι
  let : IsNoetherian I.val.subscheme := noetherianSource i
  let P := (Scheme.Modules.pushforward i).obj (quotientOnDivisor I.val F)
  have := SchemeFoundations.CoherentModules.coherent_isQuasicoherent hF
  have hP : IsCoherent P :=
    SchemeFoundations.CoherentModules.closed_pushforward_coherent i _
      (coherentPullback i F hF)
  have havoid : ∀ x ∈ genericPointsIn (moduleSupport F), x ∉ I.val.support :=
    fun _ hx => moduleRegular_avoidsGeneric I F hF hreg hx
  have hPbound := quotientSupport_dimension I F r hF hbound havoid
  have hAmbient : restrictCycleAmbient I.val r (moduleCycle r F) =
      moduleCycle (r - 1) P := by
    ext x
    obtain ⟨U, hxU, t, _, hIt⟩ := I.property x.1
    rw [moduleCycle_apply_eq_length P _ x hP hPbound, 
      (restrictionEuler p I F r hF hbound havoid U x hxU t hIt).2.2]
    let a := X.presheaf.germ U.1 x.1 hxU t
    obtain ⟨⟨iso⟩, _⟩ := closedPullbackStalkQuotient I F U t hIt ⟨x.1, hxU⟩
    have hker : LinearMap.ker (mulMap (ModuleStalk F x.1) a) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (hreg U ⟨x.1, hxU⟩ t hIt)
    have hzero : Module.length (X.presheaf.stalk x.1)
        (LinearMap.ker (mulMap (ModuleStalk F x.1) a)) = 0 := by
      rw [hker, Module.length_bot]
    unfold mulEuler intLength
    rw [hzero]
    have hl : Module.length (X.presheaf.stalk x.1) (ModuleStalk P x.1) =
        Module.length (X.presheaf.stalk x.1) (MulCoker (ModuleStalk F x.1) a) := iso.length_eq
    change (↑(Module.length _ (MulCoker (ModuleStalk F x.1) a)).toNat : ℤ) - ↑(0 : ℕ) = _
    rw [← hl]
    simp
  exact ⟨restrictCycle_closedPushforward _ _ _,
    moduleRestrictionOnDivisor_of_ambient I.val F hF r hAmbient, hAmbient⟩

theorem rationalModuleRestriction : rationalModuleRestrictionType.{u} :=
  rationalModuleRestriction_of_moduleRestriction moduleRestriction

end ModuleRestrictionProof

section IntegralDimensions

open _root_.SchemeFoundations.ChowCycleSpecs _root_.SchemeFoundations.DivisorSpecs Topology
open private pointDim_residue_trdeg from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private supportDim_le_of_pointDim_le from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles

attribute [local instance] specializationOrder in
theorem integralPointDimension {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) (x : X) :
    ∃ d h : ℕ, pointDim x = (d : WithBot ℕ∞) ∧
      Order.coheight x = (h : ℕ∞) ∧ h + d = n := by
  obtain ⟨D, h, t, hD, hh, ht, hsum⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k X p x
  obtain ⟨d, hd, hd'⟩ := pointDim_residue_trdeg p x
  have hD' : D = n := by exact_mod_cast hD.symm.trans hn
  have ht' : t = d := by exact_mod_cast ht.symm.trans hd'
  rw [ringKrullDim_stalk_eq_coheight] at hh
  exact ⟨d, h, hd, WithBot.coe_injective hh, by omega⟩

attribute [local instance] specializationOrder in
theorem effectiveCartier_support_dimension {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (T : EffectiveCartier X) (n : ℕ)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    topologicalKrullDim (T.val.support : Set X) ≤ dimBound ((n : ℤ) - 1) := by
  apply supportDim_le_of_pointDim_le T.val.support.isClosed
  intro x hx
  have hgen : pointDim (genericPoint X) = (n : WithBot ℕ∞) := by
    rw [pointDim, genericPoint_closure]
    exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq.trans hn
  have hne : x ≠ genericPoint X := fun he ↦ genericPoint_not_mem_effectiveCartier T (he ▸ hx)
  have hle := pointDim_add_one_le_of_specializes (genericPoint_specializes x) hne
  rw [hgen, pointDim_eq_height] at hle
  have hle' : Order.height x + 1 ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp hle
  have hfin : Order.height x ≠ ⊤ :=
    (lt_of_le_of_lt ((le_self_add : Order.height x ≤ Order.height x + 1).trans hle')
      (ENat.natCast_lt_top _)).ne
  let d := (Order.height x).toNat
  have hd : (d : ℕ∞) = Order.height x := ENat.natCast_toNat hfin
  rw [← hd] at hle'
  have hdn : d + 1 ≤ n := by exact_mod_cast hle'
  have hr : 0 ≤ (n : ℤ) - 1 := by omega
  have hdz : d ≤ ((n : ℤ) - 1).toNat := by omega
  rw [dimBound, ite_eq_left hr, pointDim_eq_height, ← hd]
  exact_mod_cast hdz

end IntegralDimensions

section FlatDimensions

open _root_.SchemeFoundations.ChowCycleSpecs
open private supportDim_le_of_pointDim_le pointDim_preimage_le
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles

theorem closedModule_reducedClosure_comap_dim {k : Type u} [Field k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e) {r : ℤ} (y : CyclePoint Y r) :
    topologicalKrullDim (moduleSupport (closedModule ((reducedClosureIdeal y.1).comap f).subschemeι))
      ≤ dimBound (r + e) := by
  have : IsNoetherian Y := noetherianSource p
  have : IsNoetherian X := noetherianSource f
  let J := (reducedClosureIdeal y.1).comap f
  change topologicalKrullDim (moduleSupport (closedModule J.subschemeι)) ≤ _
  rw [ChowCycleGroups.closedModuleSupport, J.range_subschemeι]
  refine supportDim_le_of_pointDim_le J.support.isClosed _ (fun x hx ↦ ?_)
  change x ∈ (J.support : Set X) at hx
  rw [show (J.support : Set X) = f ⁻¹' closure ({y.1} : Set Y) by
    change (((reducedClosureIdeal y.1).comap f).support : Set X) = _
    rw [Scheme.IdealSheafData.support_comap]
    exact congrArg (f ⁻¹' ·) (Scheme.IdealSheafData.coe_support_vanishingIdeal _)] at hx
  have hr := y.property.1
  have hre : 0 ≤ r + (e : ℤ) := by omega
  have hnat : (r + (e : ℤ)).toNat = r.toNat + e := by omega
  rw [dimBound, ite_eq_left hre, hnat]
  exact pointDim_preimage_le p f e he isClosed_closure r.toNat y.property.2.le x hx

theorem closedModule_cut_reducedClosure_dim {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) {r : ℤ} (y : CyclePoint Y r) (hy : y.1 ∉ I.support) :
    topologicalKrullDim (moduleSupport (closedModule (I ⊔ reducedClosureIdeal y.1).subschemeι))
      ≤ dimBound (r - 1) := by
  let J := I ⊔ reducedClosureIdeal y.1
  change topologicalKrullDim (moduleSupport (closedModule J.subschemeι)) ≤ _
  rw [ChowCycleGroups.closedModuleSupport, J.range_subschemeι]
  refine supportDim_le_of_pointDim_le J.support.isClosed _ (fun x hx ↦ ?_)
  change x ∈ ((I ⊔ reducedClosureIdeal y.1).support : Set Y) at hx
  rw [Scheme.IdealSheafData.support_sup] at hx
  have hxJ : x ∈ ((reducedClosureIdeal y.1).support : Set Y) := hx.2
  rw [reducedClosureIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hxJ
  have hxy : y.1 ⤳ x := specializes_iff_mem_closure.mpr hxJ
  have hne : x ≠ y.1 := fun h ↦ hy (h ▸ hx.1)
  have hstep := pointDim_add_one_le_of_specializes hxy hne
  rw [y.property.2] at hstep
  have hnonneg : 0 ≤ pointDim x := by
    rw [pointDim_eq_height]
    exact_mod_cast (bot_le : (0 : ℕ∞) ≤ _)
  have hlow : (1 : WithBot ℕ∞) ≤ pointDim x + 1 := by
    simpa using add_le_add_left hnonneg (1 : WithBot ℕ∞)
  have hnat : 1 ≤ r.toNat := by exact_mod_cast hlow.trans hstep
  have hr : 0 ≤ r - 1 := by omega
  have hr' : (r - 1).toNat + 1 = r.toNat := by omega
  rw [dimBound, ite_eq_left hr]
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  rw [show ((r - 1).toNat : WithBot ℕ∞) + 1 = (r.toNat : WithBot ℕ∞) by exact_mod_cast hr']
  exact hstep

end FlatDimensions

section FlatClosureRegularity

open Topology
open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.ChowCycleGroups (reducedClosureIntegral)
open private SchemeFoundations.CartierRestrictionStalks.pushforwardStalkSubsingleton
  SchemeFoundations.CartierRestrictionStalks.pushforwardStalkEquiv
  SchemeFoundations.CartierRestrictionStalks.unitStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks

theorem reducedClosure_moduleRegular {X : Scheme.{u}} (I : X.IdealSheafData) {y : X}
    (hy : y ∉ I.support) : ModuleRegular I (closedModule (reducedClosureIdeal y).subschemeι) := by
  intro U x t hIt
  let J := reducedClosureIdeal y
  let Z := J.subscheme
  let i : Z ⟶ X := J.subschemeι
  let G : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  let : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion J.subschemeι)
  let : IsIntegral Z := reducedClosureIntegral y
  have hrange : Set.range i = closure ({y} : Set X) := by
    change Set.range J.subschemeι = _
    rw [J.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  obtain ⟨x, hx⟩ := x
  by_cases h : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := h
    have hzclosure : i z ∈ closure ({y} : Set X) := hrange ▸ Set.mem_range_self z
    have hyU : y ∈ U.1 := (specializes_iff_mem_closure.mpr hzclosure).mem_open U.1.2 hx
    have hybasic : y ∈ X.basicOpen t := by
      by_contra hn
      apply hy
      apply (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hyU).mpr
      rw [hIt, X.zeroLocus_span, X.mem_zeroLocus_iff]
      simpa using hn
    obtain ⟨w, hw⟩ := hrange ▸ (subset_closure (Set.mem_singleton y) : y ∈ closure ({y} : Set X))
    have hwbasic : w ∈ Z.basicOpen (i.app U.1 t) := by
      rw [← i.preimage_basicOpen]
      change i w ∈ X.basicOpen t
      rwa [hw]
    have hwU : w ∈ i ⁻¹ᵁ U.1 := show i w ∈ U.1 from hw.symm ▸ hyU
    have ha : (i.app U.1 t : Γ(Z, i ⁻¹ᵁ U.1)) ≠ 0 := by
      intro hzero
      have hu := (Z.mem_basicOpen' (i.app U.1 t) ⟨w, hwU⟩).mp hwbasic
      rw [hzero, map_zero] at hu
      exact not_isUnit_zero hu
    let a : X.presheaf.stalk (i z) := X.presheaf.germ U.1 (i z) hx t
    have hza : (i.stalkMap z).hom a ≠ 0 := by
      change i.stalkMap z (X.presheaf.germ U.1 (i z) hx t) ≠ 0
      rw [i.germ_stalkMap_apply]
      exact fun hzero ↦ ha ((germ_injective_of_isIntegral Z z (U := i ⁻¹ᵁ U.1) hx)
        (hzero.trans (map_zero _).symm))
    let := Module.compHom (ModuleStalk G z) (i.stalkMap z).hom
    let e := SchemeFoundations.CartierRestrictionStalks.pushforwardStalkEquiv i G z
    let f : ModuleStalk G z ≃ₗ[Z.presheaf.stalk z] Z.presheaf.stalk z :=
      SchemeFoundations.CartierRestrictionStalks.unitStalkEquiv z
    intro m n hmn
    change a • m = a • n at hmn
    apply e.injective
    apply f.injective
    have he := congrArg e hmn
    rw [map_smul, map_smul] at he
    change (i.stalkMap z).hom a • e m = (i.stalkMap z).hom a • e n at he
    have hf := congrArg f he
    rw [map_smul, map_smul] at hf
    exact mul_left_cancel₀ hza hf
  · exact fun m n _ ↦
      (SchemeFoundations.CartierRestrictionStalks.pushforwardStalkSubsingleton i G x h).elim m n

end FlatClosureRegularity

section FlatRestriction

open Topology Order
open scoped Pointwise BigOperators

open _root_.SchemeFoundations.ChowCycleSpecs _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.CartierRestrictionStalkSpecs
open _root_.SchemeFoundations.CartierRestrictionStalks
  (closedSubschemeStalkEquiv pullbackStalkTensor closedPullbackStalkQuotient)
open private chartIdeal_comap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

noncomputable section

set_option linter.style.haveILetI false

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem chartIdealStalk_comap (I : Y.IdealSheafData) (f : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (hVU : V.1 ≤ f ⁻¹ᵁ U.1) (x : V.1) :
    chartIdealStalk (I.comap f) V x =
      (chartIdealStalk I U ⟨f x.1, hVU x.2⟩).map (f.stalkMap x.1).hom := by
  change ((I.comap f).ideal V).map (X.presheaf.germ V.1 x.1 x.2).hom = _
  rw [chartIdeal_comap _ f U V hVU]
  unfold chartIdealStalk
  rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    f.germ_stalkMap]
  congr 2
  unfold Scheme.Hom.appLE
  rw [Category.assoc, X.presheaf.germ_res]

private theorem moduleCycle_stalkCongr [IsNoetherian X] (r : ℤ) {F G : X.Modules}
    (h : ∀ x, Nonempty (ModuleStalk F x ≃ₗ[X.presheaf.stalk x] ModuleStalk G x)) :
    moduleCycle r F = moduleCycle r G := by
  classical
  have hs : moduleSupport F = moduleSupport G :=
    Set.ext fun x ↦ (Classical.choice (h x)).toEquiv.nontrivial_congr
  apply Finsupp.ext
  intro x
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport F)) then _ else _) =
    if x.1 ∈ genericPointsIn (closure (moduleSupport G)) then _ else _
  rw [hs, (Classical.choice (h x.1)).length_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackClosedModule_stalk [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (J : Y.IdealSheafData) (x : X) :
    Nonempty (ModuleStalk ((Scheme.Modules.pullback f).obj (closedModule J.subschemeι)) x
      ≃ₗ[X.presheaf.stalk x] ModuleStalk (closedModule (J.comap f).subschemeι) x) := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  haveI := coherent_isQuasicoherent (ChowCycleGroups.closedModuleCoherent J.subschemeι)
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨V, hV, hx, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U from hy)
  let U' : Y.affineOpens := ⟨U, hU⟩
  let V' : X.affineOpens := ⟨V, hV⟩
  let y' : U'.1 := ⟨f x, hVU hx⟩
  let x' : V'.1 := ⟨x, hx⟩
  obtain ⟨E⟩ := pullbackStalkTensor f (closedModule J.subschemeι) x
  let E₁ : B ⊗[A] ModuleStalk (closedModule J.subschemeι) (f x) ≃ₗ[B]
      B ⊗[A] (A ⧸ chartIdealStalk J U' y') :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (closedSubschemeStalkEquiv J U' y')
  let E₂ := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (chartIdealStalk J U' y')).toLinearEquiv.symm
  let E₃ := Submodule.quotEquivOfEq _ _ (chartIdealStalk_comap J f U' V' hVU x').symm
  exact ⟨E.trans (E₁.trans (E₂.trans (E₃.trans
    (closedSubschemeStalkEquiv (J.comap f) V' x').symm)))⟩

private theorem flatPull_closedCycle {k : Type u} [Field k]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e) (J : Y.IdealSheafData) (r : ℤ) :
    letI := noetherianSource p
    letI := noetherianSource f
    topologicalKrullDim (moduleSupport (closedModule J.subschemeι)) ≤ dimBound r →
    flatPull f r e he (closedCycle r J.subschemeι) =
      closedCycle (r + e) (J.comap f).subschemeι := by
  letI := noetherianSource p
  letI := noetherianSource f
  intro h
  have h := CartierFlatModuleCycles.flatModuleCycle p f e he (closedModule J.subschemeι) r
    (ChowCycleGroups.closedModuleCoherent J.subschemeι) h
  exact h.symm.trans (moduleCycle_stalkCongr _ (pullbackClosedModule_stalk f J))

set_option backward.isDefEq.respectTransparency false in
private theorem chartIdealStalk_eq (I : X.IdealSheafData) (U V : X.affineOpens) (x : X)
    (hxU : x ∈ U.1) (hxV : x ∈ V.1) :
    chartIdealStalk I U ⟨x, hxU⟩ = chartIdealStalk I V ⟨x, hxV⟩ := by
  obtain ⟨W, hW, hxW, hWUV⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.1 ⊓ V.1 from ⟨hxU, hxV⟩)
  let W' : X.affineOpens := ⟨W, hW⟩
  have aux (T : X.affineOpens) (hxT : x ∈ T.1) (hWT : W'.1 ≤ T.1) :
      chartIdealStalk I W' ⟨x, hxW⟩ = chartIdealStalk I T ⟨x, hxT⟩ := by
    let i : W'.1 ⟶ T.1 := homOfLE hWT
    change ((I.ideal W').map (X.presheaf.germ W'.1 x hxW).hom) = _
    rw [← I.map_ideal' (U := W') (V := T) i.op]
    unfold chartIdealStalk
    rw [Ideal.map_map, ← CommRingCat.hom_comp, X.presheaf.germ_res]
  exact (aux U hxU (hWUV.trans inf_le_left)).symm.trans (aux V hxV (hWUV.trans inf_le_right))

private theorem injective_mulMap_equiv {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (E : M ≃ₗ[R] N) {a : R} (h : Function.Injective (mulMap M a)) :
    Function.Injective (mulMap N a) := by
  intro m n hmn
  apply E.symm.injective
  apply h
  change a • E.symm m = a • E.symm n
  rw [← map_smul, ← map_smul]
  exact congrArg E.symm hmn

set_option backward.isDefEq.respectTransparency false in
private theorem moduleRegular_flatClosedModule [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f]
    (I : EffectiveCartier Y) (J : Y.IdealSheafData)
    (hreg : ModuleRegular I.val (closedModule J.subschemeι)) :
    ModuleRegular (I.val.comap f) (closedModule (J.comap f).subschemeι) := by
  intro V x t ht
  obtain ⟨U, hy, s, _, hs⟩ := I.property (f x.1)
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset
    (show x.1 ∈ f ⁻¹ᵁ U.1 from hy)
  let W' : X.affineOpens := ⟨W, hW⟩
  let A := Y.presheaf.stalk (f x.1)
  let B := X.presheaf.stalk x.1
  letI : Algebra A B := (f.stalkMap x.1).hom.toAlgebra
  haveI : Module.Flat A B := Flat.stalkMap f x.1
  let a : A := Y.presheaf.germ U.1 (f x.1) hy s
  let b : B := X.presheaf.germ V.1 x.1 x.2 t
  have hspan : Ideal.span {algebraMap A B a} = Ideal.span {b} := by
    have h := (chartIdealStalk_comap I.val f U W' hWU ⟨x.1, hxW⟩).symm.trans
      (chartIdealStalk_eq (I.val.comap f) W' V x.1 hxW x.2)
    change Ideal.span {(f.stalkMap x.1).hom (Y.presheaf.germ U.1 (f x.1) hy s)} =
      Ideal.span {X.presheaf.germ V.1 x.1 x.2 t}
    simpa only [chartIdealStalk, ht, hs, Ideal.map_span, Set.image_singleton] using h
  have ha : Function.Injective (mulMap (ModuleStalk (closedModule J.subschemeι) (f x.1)) a) :=
    hreg U ⟨f x.1, hy⟩ s hs
  haveI := coherent_isQuasicoherent (ChowCycleGroups.closedModuleCoherent J.subschemeι)
  obtain ⟨E⟩ := pullbackStalkTensor f (closedModule J.subschemeι) x.1
  obtain ⟨E'⟩ := pullbackClosedModule_stalk f J x.1
  have hb := injective_mulMap_equiv (E.symm.trans E') (baseChange_mul_injective (B := B) ha)
  have hab : algebraMap A B a ∈ Ideal.span ({b} : Set B) :=
    hspan ▸ Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hab
  intro m n hmn
  apply hb
  change (algebraMap A B a) • m = (algebraMap A B a) • n
  rw [hc, mul_comm b c, mul_smul, mul_smul]
  exact congrArg (c • ·) hmn

private noncomputable def cokerMulOnIdealQuot {R : Type u} [CommRing R] (J : Ideal R) (a : R) :
    MulCoker (R ⧸ J) a ≃ₗ[R] (R ⧸ (J ⊔ Ideal.span {a})) := by
  let K : Ideal R := Ideal.span {a}
  have hr : (mulMap (R ⧸ J) a).range = Submodule.map (Submodule.mkQ J) (K : Submodule R R) := by
    ext z
    change z ∈ (mulMap (R ⧸ J) a).range ↔ z ∈ Submodule.map (Submodule.mkQ J) (K : Submodule R R)
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨r, rfl⟩ := J.mkQ_surjective w
      exact ⟨a * r, K.mul_mem_right r (Ideal.mem_span_singleton_self a), J.mkQ.map_smul a r⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨J.mkQ v, (J.mkQ.map_smul a v).symm⟩
  exact (Submodule.quotEquivOfEq _ _ hr).trans
    (Submodule.quotientQuotientEquivQuotientSup (J : Submodule R R) (K : Submodule R R))

set_option backward.isDefEq.respectTransparency false in
private theorem closedQuotient_stalk [IsLocallyNoetherian X]
    (I : EffectiveCartier X) (J : X.IdealSheafData) (x : X) :
    Nonempty
      (ModuleStalk ((Scheme.Modules.pushforward I.val.subschemeι).obj
        (quotientOnDivisor I.val (closedModule J.subschemeι))) x
      ≃ₗ[X.presheaf.stalk x] ModuleStalk (closedModule (I.val ⊔ J).subschemeι) x) := by
  obtain ⟨U, hx, t, _, ht⟩ := I.property x
  let x' : U.1 := ⟨x, hx⟩
  let R := X.presheaf.stalk x
  let a : R := X.presheaf.germ U.1 x hx t
  let E := closedSubschemeStalkEquiv J U x'
  haveI := coherent_isQuasicoherent (ChowCycleGroups.closedModuleCoherent J.subschemeι)
  obtain ⟨E'⟩ := (closedPullbackStalkQuotient I (closedModule J.subschemeι) U t ht x').1
  have hr : (mulMap (ModuleStalk (closedModule J.subschemeι) x) a).range.map E.toLinearMap =
      (mulMap (R ⧸ chartIdealStalk J U x') a).range := by
    rw [range_mulMap, range_mulMap, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr E.surjective]
  let E'' := Submodule.Quotient.equiv _ _ E hr
  have hsup : chartIdealStalk J U x' ⊔ Ideal.span {a} =
      chartIdealStalk (I.val ⊔ J) U x' := by
    simp only [chartIdealStalk, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup, ht,
      Ideal.map_span, Set.image_singleton]
    exact sup_comm _ _
  exact ⟨E'.trans (E''.trans ((cokerMulOnIdealQuot (chartIdealStalk J U x') a).trans
    ((Submodule.quotEquivOfEq _ _ hsup).trans
      (closedSubschemeStalkEquiv (I.val ⊔ J) U x').symm)))⟩

private theorem restrict_closedCycle {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (I : EffectiveCartier X) (J : X.IdealSheafData) (r : ℤ) :
    letI := noetherianSource p
    topologicalKrullDim (moduleSupport (closedModule J.subschemeι)) ≤ dimBound r →
    ModuleRegular I.val (closedModule J.subschemeι) →
    restrictCycleAmbient I.val r (closedCycle r J.subschemeι) =
      closedCycle (r - 1) (I.val ⊔ J).subschemeι := by
  letI := noetherianSource p
  intro hdim hreg
  exact (moduleRestriction p I (closedModule J.subschemeι) r
    (ChowCycleGroups.closedModuleCoherent J.subschemeι) hdim hreg).2.2.trans
      (moduleCycle_stalkCongr _ (closedQuotient_stalk I J))

private def cycleGradeCast (X : Scheme.{u}) {r s : ℤ} (h : r = s) :
    Cycles X r →+ Cycles X s := by
  subst s
  exact AddMonoidHom.id _

private theorem cycleGradeCast_apply (X : Scheme.{u}) {r s : ℤ} (h : r = s)
    (c : Cycles X r) : cycleGradeCast X h c = h ▸ c := by
  subst s
  rfl

private theorem cycleGradeCast_closedCycle [IsNoetherian X] {r s : ℤ} (h : r = s)
    (J : X.IdealSheafData) :
    cycleGradeCast X h (closedCycle r J.subschemeι) = closedCycle s J.subschemeι := by
  subst s
  rfl

private theorem restrictCycleAmbient_single [IsNoetherian X] {r : ℤ} (I : X.IdealSheafData)
    (y : CyclePoint X r) :
    restrictCycleAmbient I r (Finsupp.single y 1) =
      closedCycle (r - 1) (I ⊔ reducedClosureIdeal y.1).subschemeι := by
  simp only [restrictCycleAmbient, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]

theorem flatRestriction : flatRestrictionType.{u} := by
  classical
  intro k _ X Y p _ _ f _ _ _ e he
  letI := noetherianSource p
  letI := noetherianSource f
  intro I r c h
  let I' : EffectiveCartier X := ⟨I.val.comap f, comap_effectiveCartier f I⟩
  refine ⟨I'.property, meetsProperly_flatPull f e he I.val c h, ?_⟩
  let hgrade : (r - 1) + (e : ℤ) = (r + e) - 1 := by omega
  let L := (restrictCycleAmbient I'.val (r + e)).comp (flatPull f r e he)
  let R := (cycleGradeCast X hgrade).comp
    ((flatPull f (r - 1) e he).comp (restrictCycleAmbient I.val r))
  change L c = hgrade ▸ flatPull f (r - 1) e he (restrictCycleAmbient I.val r c)
  rw [← cycleGradeCast_apply]
  change L c = R c
  have hx (y : CyclePoint Y r) (hy : y.1 ∉ I.val.support) :
      L (Finsupp.single y 1) = R (Finsupp.single y 1) := by
    change restrictCycleAmbient I'.val (r + e) (flatPull f r e he (Finsupp.single y 1)) =
      cycleGradeCast X hgrade (flatPull f (r - 1) e he
        (restrictCycleAmbient I.val r (Finsupp.single y 1)))
    rw [ChowCycleGroups.flatPullSingle, restrictCycleAmbient_single,
      flatPull_closedCycle p f e he _ _ (closedModule_cut_reducedClosure_dim I.val y hy), cycleGradeCast_closedCycle,
      Scheme.IdealSheafData.comap_sup]
    exact restrict_closedCycle (f ≫ p) I' ((reducedClosureIdeal y.1).comap f)
      (r + e) (closedModule_reducedClosure_comap_dim p f e he y)
      (moduleRegular_flatClosedModule f I _ (reducedClosure_moduleRegular I.val hy))
  conv_lhs => rw [← Finsupp.sum_single c]
  conv_rhs => rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hsingle : Finsupp.single y (c y) = c y • Finsupp.single y (1 : ℤ) := by
    ext z
    by_cases hz : y = z
    · subst z
      simp
    · simp [hz]
  rw [hsingle, map_zsmul, map_zsmul, hx y (h y hy)]

end

end FlatRestriction

section RationalExchange

open Topology
open _root_.SchemeFoundations.ChowCycleSpecs _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.CartierCycleLocalitySpecs (openRestrictCycle)

attribute [local instance] specializationOrder

private theorem mem_support_affinePrincipal {R : CommRingCat.{u}} (a : R) (y : Spec R) :
    y ∈ (affinePrincipal R a).support ↔ a ∈ y.asIdeal := by
  simpa only [not_not] using not_congr (not_mem_affinePrincipal_iff a y)

private theorem principal_generic_coheight {R : CommRingCat.{u}} [IsDomain R]
    [IsNoetherianRing R] (a : R) (ha : a ≠ 0)
    (z : (affinePrincipal R a).subscheme)
    (hz : z ∈ genericPoints _) : Order.coheight ((affinePrincipal R a).subschemeι z) = 1 := by
  let I := affinePrincipal R a
  let y : Spec R := I.subschemeι z
  have hy : y ∈ I.support := by
    change y ∈ (I.support : Set (Spec R))
    rw [← I.range_subschemeι]
    exact ⟨z, rfl⟩
  have hy' := (mem_support_affinePrincipal a y).mp hy
  have hp : y.asIdeal ∈ (Ideal.span ({a} : Set R)).minimalPrimes := by
    refine ⟨⟨y.isPrime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy')⟩, ?_⟩
    intro J hJ hle
    let q : Spec R := ⟨J, hJ.1⟩
    have hq : q ∈ (I.support : Set (Spec R)) :=
      (mem_support_affinePrincipal a q).mpr (hJ.2 (Ideal.subset_span (Set.mem_singleton a)))
    obtain ⟨w, hw⟩ : q ∈ Set.range I.subschemeι := I.range_subschemeι.symm ▸ hq
    have hsp : q ⤳ y := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have hsp' : w ⤳ z := I.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp (hw ▸ hsp)
    have hz' := (genericPoint_iff_no_strict_generalization z).mp hz w hsp'
    have heq : y = q := (congrArg (fun z ↦ I.subschemeι z) hz').symm.trans hw
    exact (congrArg PrimeSpectrum.asIdeal heq).le
  have hle : y.asIdeal.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
  have hne : y.asIdeal.height ≠ 0 := by
    intro hzero
    have he := Ideal.height_eq_zero_iff_eq_bot.mp hzero
    exact ha (by simpa [he] using hy')
  rw [← idealHeight_eq_coheight R y]
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)

private theorem closedModule_generic_avoidance {Y : Scheme.{u}} [IsNoetherian Y]
    (I J : Y.IdealSheafData)
    (h : ∀ z ∈ genericPoints I.subscheme, I.subschemeι z ∉ J.support) :
    ∀ y ∈ genericPointsIn (moduleSupport (closedModule I.subschemeι)), y ∉ J.support := by
  intro y hy
  obtain ⟨z, hz, hz'⟩ := generic_closedModule I.subschemeι y
    (by rwa [(SchemeFoundations.ChowCycleGroups.moduleSupportClosed _
      (SchemeFoundations.ChowCycleGroups.closedModuleCoherent _)).closure_eq])
  exact hz' ▸ h z hz

private theorem reverse_principal_generic_avoidance {R : CommRingCat.{u}} [IsDomain R]
    [IsNoetherianRing R] (T : EffectiveCartier (Spec R))
    (a : R) (ha : a ≠ 0)
    (h : ∀ z ∈ genericPoints T.val.subscheme, T.val.subschemeι z ∉ (affinePrincipal R a).support) :
    ∀ z ∈ genericPoints (affinePrincipal R a).subscheme,
      (affinePrincipal R a).subschemeι z ∉ T.val.support := by
  intro z hz hmem
  have hx : (affinePrincipal R a).subschemeι z ∈
      (T.val.support : Set (Spec R)) := hmem
  rw [← T.val.range_subschemeι] at hx
  obtain ⟨w, hw⟩ := hx
  have hw' := principal_generic_coheight a ha z hz
  rw [← hw] at hw'
  have hg := generic_of_height_one_on_cartier T w hw'
  exact h w hg (hw ▸ show (affinePrincipal R a).subschemeι z ∈
      ((affinePrincipal R a).support : Set (Spec R)) from
    (affinePrincipal R a).range_subschemeι ▸ Set.mem_range_self z)

private theorem closedModule_support_dimension {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) (r : ℤ)
    (h : topologicalKrullDim (I.support : Set Y) ≤ dimBound r) :
    topologicalKrullDim (moduleSupport (closedModule I.subschemeι)) ≤ dimBound r := by
  rw [SchemeFoundations.ChowCycleGroups.closedModuleSupport, I.range_subschemeι]
  exact h

private theorem principalClosedStalkEquiv {Y : Scheme.{u}}
    (I : Y.IdealSheafData) (U : Y.affineOpens) (y : U.1) (a : Γ(Y,U.1))
    (hI : I.ideal U = Ideal.span {a}) :
    Nonempty (ModuleStalk (closedModule I.subschemeι) y.1 ≃ₗ[Y.presheaf.stalk y.1]
      ((Y.presheaf.stalk y.1) ⧸ Ideal.span {Y.presheaf.germ U.1 y.1 y.2 a})) := by
  refine ⟨(SchemeFoundations.CartierRestrictionStalks.closedSubschemeStalkEquiv I U y).trans
    (Submodule.quotEquivOfEq _ _ ?_)⟩
  change (I.ideal U).map (Y.presheaf.germ U.1 y.1 y.2).hom = _
  rw [hI, Ideal.map_span, Set.image_singleton]

private theorem principalQuotient_length_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) :
    Module.length B (B ⧸ Ideal.span {e a}) = Module.length A (A ⧸ Ideal.span {a}) := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let f : A ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ rfl)
  let I : Ideal A := Ideal.span {a}
  let J : Ideal B := Ideal.span {e a}
  have hIJ : J = I.map (f : A →+* B) := by
    dsimp [I,J]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let eqv := Ideal.quotientEquivAlg I J f hIJ
  exact (Module.length_eq_of_surjective e.surjective).symm.trans eqv.toLinearEquiv.length_eq.symm

private theorem ord_sectionInField {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) (x : U) (h : Order.coheight x.1 = 1) (a : Γ(X,U)) (ha : a ≠ 0) :
    Scheme.ord (sectionInField x a) x.1 =
      intLength (X.presheaf.stalk x.1)
        ((X.presheaf.stalk x.1) ⧸ Ideal.span {X.presheaf.germ U x.1 x.2 a}) := by
  let b : nonZeroDivisors (X.presheaf.stalk x.1) := ⟨X.presheaf.germ U x.1 x.2 a,
    mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (germ_injective_of_isIntegral X x.1 x.2)).mpr ha)⟩
  have hlen := SchemeFoundations.ChowCycleGroups.principalOrderLength x.1 h b 1
  rw [IsLocalization.mk'_one] at hlen
  change Scheme.ord (sectionInField x a) x.1 = _ at hlen
  simpa [intLength, b] using hlen

private theorem germ_fromSpec {X : Scheme.{u}} (U : X.affineOpens)
    (q : Spec Γ(X, U.1)) (h : U.2.fromSpec q ∈ U.1) (a : Γ(X,U.1)) :
    U.2.fromSpec.stalkMap q (X.presheaf.germ U.1 (U.2.fromSpec q) h a) =
      (Spec Γ(X,U.1)).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso Γ(X,U.1)).inv a) := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  rw [U.2.fromSpec_app_self_apply]
  exact (TopCat.Presheaf.germ_res_apply _
    (eqToHom U.2.fromSpec_preimage_self.symm) q trivial _).symm

private theorem affinePrincipal_top_ideal (R : CommRingCat.{u}) (a : R) :
    (affinePrincipal R a).ideal ⟨⊤, isAffineOpen_top (Spec R)⟩ =
      Ideal.span {(Scheme.ΓSpecIso R).inv a} := by
  simp [affinePrincipal]


private theorem closedCycle_affinePrincipal_apply {X : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] (U : X.affineOpens)
    [IsNoetherianRing Γ(X, U.1)] (a : Γ(X,U.1)) (ha : a ≠ 0) (r : ℤ)
    (q : CyclePoint (Spec Γ(X,U.1)) r) (hq : U.2.fromSpec q.1 ∈ U.1)
    (hh : Order.coheight (U.2.fromSpec q.1) = 1)
    (hdim : topologicalKrullDim ((affinePrincipal Γ(X,U.1) a).support :
      Set (Spec Γ(X,U.1))) ≤ dimBound r) :
    closedCycle r (affinePrincipal Γ(X,U.1) a).subschemeι q =
      Scheme.ord (sectionInField ⟨U.2.fromSpec q.1,hq⟩ a) (U.2.fromSpec q.1) := by
  let Y := Spec Γ(X,U.1)
  let I := affinePrincipal Γ(X,U.1) a
  let V : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  let f := U.2.fromSpec
  have : IsOpenImmersion f := U.2.isOpenImmersion_fromSpec
  let e := (asIso (f.stalkMap q.1)).commRingCatIsoToRingEquiv
  have h := ord_sectionInField U.1 ⟨_, hq⟩ hh a ha
  obtain ⟨eqv⟩ := principalClosedStalkEquiv I V ⟨q.1, trivial⟩ _
    (affinePrincipal_top_ideal Γ(X,U.1) a)
  rw [h]
  change moduleCycle r (closedModule I.subschemeι) q = _
  rw [moduleCycle_apply_eq_length _ _ _
    (SchemeFoundations.ChowCycleGroups.closedModuleCoherent _) (closedModule_support_dimension I r hdim)]
  rw [eqv.length_eq]
  unfold intLength
  rw [← germ_fromSpec U q.1 hq a]
  exact congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ)) (principalQuotient_length_of_ringEquiv e _)

private noncomputable def mulCokerCongr {R M N : Type u} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (a : R) : MulCoker M a ≃ₗ[R] MulCoker N a := by
  apply Submodule.Quotient.equiv _ _ e
  ext z
  change (∃ y, y ∈ LinearMap.range (mulMap M a) ∧ e y = z) ↔
    ∃ w, a • w = z
  constructor
  · rintro ⟨_, ⟨m,rfl⟩, rfl⟩
    exact ⟨e m, (map_smul e a m).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨a • e.symm w, ⟨e.symm w,rfl⟩, by simp⟩

private theorem commute_effectiveCartier_cuts (hEuler : restrictionEulerType.{u})
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (T A : EffectiveCartier Y) (r : ℤ)
    (hTdim : topologicalKrullDim (T.val.support : Set Y) ≤ dimBound r)
    (hAdim : topologicalKrullDim (A.val.support : Set Y) ≤ dimBound r)
    (hTA : ∀ z ∈ genericPoints T.val.subscheme, T.val.subschemeι z ∉ A.val.support)
    (hAT : ∀ z ∈ genericPoints A.val.subscheme, A.val.subschemeι z ∉ T.val.support) :
    letI := noetherianSource p
    restrictCycleAmbient T.val r (closedCycle r A.val.subschemeι) =
      restrictCycleAmbient A.val r (closedCycle r T.val.subschemeι) := by
  let := noetherianSource p
  ext y
  obtain ⟨U, hU, t, ht, ht'⟩ := T.property y.1
  obtain ⟨V, hV, a, ha, ha'⟩ := A.property y.1
  have h₁ := hEuler p T (closedModule A.val.subschemeι) r
    (SchemeFoundations.ChowCycleGroups.closedModuleCoherent _)
    (closedModule_support_dimension A.val r hAdim)
    (closedModule_generic_avoidance A.val T.val hAT)
    U y hU t ht'
  have h₂ := hEuler p A (closedModule T.val.subschemeι) r
    (SchemeFoundations.ChowCycleGroups.closedModuleCoherent _)
    (closedModule_support_dimension T.val r hTdim)
    (closedModule_generic_avoidance T.val A.val hTA)
    V y hV a ha'
  obtain ⟨eT⟩ := principalClosedStalkEquiv T.val U ⟨y.1,hU⟩ t ht'
  obtain ⟨eA⟩ := principalClosedStalkEquiv A.val V ⟨y.1,hV⟩ a ha'
  have : Nonempty U.1 := ⟨⟨y.1, hU⟩⟩
  have : Nonempty V.1 := ⟨⟨y.1, hV⟩⟩
  let R := Y.presheaf.stalk y.1
  let t' : R := Y.presheaf.germ U.1 y.1 hU t
  let a' : R := Y.presheaf.germ V.1 y.1 hV a
  have htn : t' ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral Y y.1 hU)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ht)
  have han : a' ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral Y y.1 hV)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have lenEq := ((mulCokerCongr eT a').trans (cokerOnQuotientEquiv t' a')).length_eq
  have hfin : IsFiniteLength R (R ⧸ Ideal.span {t',a'}) :=
    Module.length_ne_top_iff.mp (lenEq ▸ Module.length_ne_top_iff.mpr h₂.1)
  have hk := koszulEulerExchange t' a' htn han hfin
  exact h₁.2.2.trans ((mulEuler_congr eA t').trans (hk.2.2.symm.trans
    (hk.2.1.symm.trans ((mulEuler_congr eT a').symm.trans h₂.2.2.symm))))

private theorem signedDivisorCycle_on_chart {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X]
    (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) (D : CartierDiv X)
    (W : Cycles X ((n : ℤ) - 1))
    (hW : ∀ y : CyclePoint X ((n : ℤ) - 1), ∀ (V : X.Opens)
      (_ : y.1 ∈ V) (g : X.functionFieldˣ), HasEquation D V g →
        W y = Scheme.ord g.val y.1)
    (U : X.affineOpens) (x : U.1) [IsNoetherianRing Γ(X,U.1)]
    (a b : Γ(X,U.1)) (g : X.functionFieldˣ) (hEq : HasEquation D U.1 g)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : sectionInField x a = (g : X.functionField) * sectionInField x b)
    (hAdim : topologicalKrullDim ((affinePrincipal Γ(X,U.1) a).support :
      Set (Spec Γ(X,U.1))) ≤ dimBound ((n : ℤ) - 1))
    (hBdim : topologicalKrullDim ((affinePrincipal Γ(X,U.1) b).support :
      Set (Spec Γ(X,U.1))) ≤ dimBound ((n : ℤ) - 1)) :
    letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    openRestrictCycle U.2.fromSpec ((n : ℤ) - 1) W =
      closedCycle ((n : ℤ) - 1) (affinePrincipal Γ(X,U.1) a).subschemeι -
      closedCycle ((n : ℤ) - 1) (affinePrincipal Γ(X,U.1) b).subschemeι := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  let r := (n : ℤ) - 1
  ext y
  have hm : U.2.fromSpec y.1 ∈ U.1 := by
    change U.2.fromSpec y.1 ∈ (U.1 : Set X)
    rw [← U.2.range_fromSpec]
    exact Set.mem_range_self y.1
  have hy : HasDimension (pointDim (U.2.fromSpec y.1)) r := by
    rw [SchemeFoundations.CartierCycleLocality.openImmersionPointDim p U.2.fromSpec]
    exact y.2
  have hh : Order.coheight (U.2.fromSpec y.1) = 1 := by
    obtain ⟨d, h, hd, hh, he⟩ := integralPointDimension p n hn (U.2.fromSpec y.1)
    have hd' : d = r.toNat := by exact_mod_cast hd.symm.trans hy.2
    have hh' : h = 1 := by
      have := hy.1
      dsimp [r] at *
      omega
    simpa only [hh', ENat.natCast_one] using hh
  rw [SchemeFoundations.CartierCycleLocality.openRestrictCycle_apply _ W y hy,
    Finsupp.sub_apply, closedCycle_affinePrincipal_apply U a ha r y hm hh hAdim,
      closedCycle_affinePrincipal_apply U b hb r y hm hh hBdim, hW _ U.1 hm g hEq]
  let y' : U.1 := ⟨_,hm⟩
  have hab' : sectionInField y' a = (g : X.functionField) * sectionInField y' b := by
    rw [sectionInField_eq y' x a, sectionInField_eq y' x b]
    exact hab
  have hb' : sectionInField y' b ≠ 0 := by
    change algebraMap (X.presheaf.stalk y'.1) X.functionField
      (X.presheaf.germ U.1 y'.1 y'.2 b) ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      ((map_ne_zero_iff _ (germ_injective_of_isIntegral X y'.1 y'.2)).mpr hb)
  change _ = Scheme.ord (sectionInField y' a) _ - Scheme.ord (sectionInField y' b) _
  rw [hab', Scheme.ord_mul g.ne_zero hb', add_sub_cancel_right]

private theorem exchange_on_chart (hEuler : restrictionEulerType.{u})
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X]
    (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (T : EffectiveCartier X) (D : CartierDiv X) (W : Cycles X ((n : ℤ) - 1))
    (hW : ∀ y : CyclePoint X ((n : ℤ) - 1), ∀ (V : X.Opens)
      (_ : y.1 ∈ V) (g : X.functionFieldˣ), HasEquation D V g →
        W y = Scheme.ord g.val y.1)
    (U : X.affineOpens) [IsNoetherianRing Γ(X,U.1)]
    (a b : Γ(X,U.1)) (hpair : AdmissiblePair T D U a b)
    [IsDomain Γ(X,U.1)]
    (hYdim : topologicalKrullDim (Spec Γ(X,U.1)) = (n : WithBot ℕ∞))
    (hqlft : LocallyOfFiniteType (U.2.fromSpec ≫ p))
    (hqqc : QuasiCompact (U.2.fromSpec ≫ p))
    (z : CyclePoint (Spec Γ(X,U.1)) ((n : ℤ) - 1 - 1))
    (hz : HasDimension (pointDim (U.2.fromSpec z.1)) ((n : ℤ) - 1 - 1)) :
    let T' := T.val.comap U.2.fromSpec
    let c := closedCycle ((n : ℤ) - 1) T'.subschemeι
    restrictCycleAmbient T.val ((n : ℤ) - 1) W ⟨U.2.fromSpec z.1, hz⟩ =
      (restrictCycleAmbient (affinePrincipal Γ(X, U.1) a) ((n : ℤ) - 1) c -
        restrictCycleAmbient (affinePrincipal Γ(X, U.1) b) ((n : ℤ) - 1) c) z := by
  obtain ⟨x, g, hEq, ha, hb, hab, havoid⟩ := hpair
  let Y := Spec Γ(X, U.1)
  let j := U.2.fromSpec
  have : IsOpenImmersion j := U.2.isOpenImmersion_fromSpec
  let q := j ≫ p
  have : LocallyOfFiniteType q := hqlft
  have : QuasiCompact q := hqqc
  have : IsIntegral Y := by
    change IsIntegral (Spec Γ(X,U.1))
    infer_instance
  have : IsNoetherian Y := by
    change IsNoetherian (Spec Γ(X,U.1))
    infer_instance
  let r := (n : ℤ) - 1
  let J : EffectiveCartier Y := ⟨T.val.comap j, comap_effectiveCartier j T⟩
  let A : EffectiveCartier Y := ⟨affinePrincipal Γ(X,U.1) a,
    affinePrincipal_effective _ _ (mem_nonZeroDivisors_iff_ne_zero.mpr ha)⟩
  let B : EffectiveCartier Y := ⟨affinePrincipal Γ(X,U.1) b,
    affinePrincipal_effective _ _ (mem_nonZeroDivisors_iff_ne_zero.mpr hb)⟩
  have hJdim := effectiveCartier_support_dimension J n hYdim
  have hAdim := effectiveCartier_support_dimension A n hYdim
  have hBdim := effectiveCartier_support_dimension B n hYdim
  have hJA : ∀ w ∈ genericPoints J.val.subscheme, J.val.subschemeι w ∉ A.val.support :=
    fun w hw ↦ (havoid w hw).1
  have hJB : ∀ w ∈ genericPoints J.val.subscheme, J.val.subschemeι w ∉ B.val.support :=
    fun w hw ↦ (havoid w hw).2
  have hswapA := commute_effectiveCartier_cuts hEuler q J A r hJdim hAdim hJA
    (reverse_principal_generic_avoidance J a ha hJA)
  have hswapB := commute_effectiveCartier_cuts hEuler q J B r hJdim hBdim hJB
    (reverse_principal_generic_avoidance J b hb hJB)
  have hsign : openRestrictCycle j r W =
      closedCycle r A.val.subschemeι - closedCycle r B.val.subschemeι :=
    signedDivisorCycle_on_chart p n hn D W hW U x a b g hEq ha hb hab hAdim hBdim
  have hcut := congrArg (fun H : Cycles X r →+ Cycles Y (r-1) ↦ H W)
    (SchemeFoundations.CartierCycleLocality.openRestrictCartierCut p j T.val r)
  change openRestrictCycle j (r-1) (restrictCycleAmbient T.val r W) =
    restrictCycleAmbient J.val r (openRestrictCycle j r W) at hcut
  rw [hsign, map_sub, hswapA, hswapB] at hcut
  have hz' := congrArg (fun c : Cycles Y (r-1) ↦ c z) hcut
  change openRestrictCycle j (r-1) (restrictCycleAmbient T.val r W) z = _ at hz'
  rw [SchemeFoundations.CartierCycleLocality.openRestrictCycle_apply _ _ _ hz] at hz'
  exact hz'

theorem rationalExchange : rationalExchangeType.{u} := by
  intro k _ X _ p _ _ n hn T D hT
  let := noetherianSource p
  let r := (n : ℤ) - 1
  obtain ⟨W, hW, hproper⟩ := existsSignedDivisorCycleAvoiding T D r hT
  refine ⟨W, restrictCycleAmbient T.val r W, hW, hproper, existsAdmissiblePair T D hT, ?_, rfl⟩
  intro U a b hpair z hz
  have : Nonempty U.1 := ⟨hpair.choose⟩
  have : IsNoetherianRing Γ(X,U.1) := IsLocallyNoetherian.component_noetherian U
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have hdim : topologicalKrullDim (Spec Γ(X,U.1)) = (n : WithBot ℕ∞) := by
    have hd := SchemeFoundations.IntegralSchemeDimension.open_dimension k X p U.1
    exact (Scheme.homeoOfIso U.2.isoSpec).symm.isHomeomorph.topologicalKrullDim_eq.trans
      (hd.trans hn)
  exact exchange_on_chart restrictionEuler p n hn T D W hW U a b hpair
    hdim inferInstance inferInstance z hz


end RationalExchange

end SchemeFoundations.CartierRestrictionOfCycles
