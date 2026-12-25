import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Discard
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Cohomology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Accounting
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

open CategoryTheory
open Specs.CommutativeAlgebraNotes.IdealTorsion
open Specs.CommutativeAlgebraNotes.LocalCohomologyExactSequence (boundary)

namespace JointGeometry.Discard

open Specs.JointGeometry.Discard
open Residual
open GEO02_D03_A02_Cohomology

universe u

noncomputable section

abbrev supportIdeal := @Specs.JointGeometry.Discard.supportIdeal
abbrev localCohomologyBound := @Specs.JointGeometry.Discard.localCohomologyBound
abbrev cutComplex := @Specs.JointGeometry.Discard.cutComplex

theorem cutShortExact : cutShortExactType.{u} := by
  intro K _ n d V G hadm j
  let π := Ideal.Quotient.mk (I G j.val)
  let ρ := Ideal.Quotient.mk (cutIdeal G j)
  let T := cutComplex G j
  refine { exact := (ShortComplex.moduleCat_exact_iff T).mpr ?_
           mono_f := (ModuleCat.mono_iff_injective T.f).mpr (hadm.2 j).2.2
           epi_g := (ModuleCat.epi_iff_surjective T.g).mpr ?_ }
  · intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ρ r = 0 at hx
    have hr := Ideal.Quotient.eq_zero_iff_mem.mp hx
    change r ∈ I G j.val ⊔ Ideal.span {G.get j} at hr
    rw [sup_comm, Ideal.mem_span_singleton_sup] at hr
    obtain ⟨a, z, hz, rfl⟩ := hr
    refine ⟨π a, ?_⟩
    change π (G.get j) * π a = π (a * G.get j + z)
    rw [map_add, map_mul, show π z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz,
      add_zero, mul_comm]
  · intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨π r, rfl⟩

/-- The intersection of the other components contains an element outside an
isolated radical, and every element of that intersection annihilates the chosen
component because the full intersection is zero. -/
private theorem annihilator_not_le_isolated_radical {R : Type u} [CommRing R]
    {s : Finset (Ideal R)} (hprim : ∀ D ∈ s, D.IsPrimary)
    (hzero : s.inf id = ⊥)
    (hdist : (s : Set (Ideal R)).Pairwise (fun D D' => D.radical ≠ D'.radical))
    {D : Ideal R} (hD : D ∈ s) (hiso : IsIsolated s D)
    {L : Ideal R} (hL : L ≤ D) : ¬ Module.annihilator R L ≤ D.radical := by
  classical
  have hAnn : (s.erase D).inf id ≤ Module.annihilator R L := by
    intro y hy
    apply Module.mem_annihilator.mpr
    intro x
    apply Subtype.ext
    change y * (x : R) = 0
    apply Ideal.mem_bot.mp
    rw [← hzero, ← Ideal.span_singleton_le_iff_mem]
    apply Finset.le_inf
    intro D' hD'
    by_cases h : D' = D
    · subst D'
      exact (Ideal.span_singleton_le_iff_mem D).mpr (D.mul_mem_left y (hL x.property))
    · exact (Ideal.span_singleton_le_iff_mem D').mpr (D'.mul_mem_right _
        ((Finset.inf_le (Finset.mem_erase.mpr ⟨h, hD'⟩) : (s.erase D).inf id ≤ D') hy))
  intro h
  obtain ⟨D', hD', hle⟩ := (Ideal.isPrime_radical (hprim D hD)).inf_le'.mp (hAnn.trans h)
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hD'
  have hr := (Ideal.isPrime_radical (hprim D hD)).radical_le_iff.mpr hle
  exact hdist hmem hD hne (hr.antisymm (hiso D' hmem hr))

set_option maxHeartbeats 800000 in
theorem discardedSections : discardedSectionsType.{u} := by
  classical
  intro K _ n d V G hadm j s hs x
  let ρ := Ideal.Quotient.mk (cutIdeal G j)
  let τ := ρ (t K n)
  let L := supportIdeal G j s
  let Cj := C τ s
  change x ∈ Cj ↔ x ∈ idealTorsion L (B G j)
  rw [memSupportedSections L (ModuleCat.of (S K n) (B G j)) x]
  constructor
  · intro hx
    refine ⟨1, le_rfl, ?_⟩
    intro r hr
    rw [pow_one] at hr
    change ρ r ∈ Module.annihilator (B G j) Cj at hr
    exact congrArg Subtype.val (Module.mem_annihilator.mp hr (⟨x, hx⟩ : Cj))
  · rintro ⟨m, _, hm⟩
    have hmem (D : Ideal (B G j)) (hD : D ∈ s)
        (hiso : IsIsolated s D) (hCD : Cj ≤ D) : x ∈ D := by
      have hn := annihilator_not_le_isolated_radical (fun D hD => (hs.2.1 D hD).1)
        hs.2.2.1 hs.2.2.2.1 hD hiso hCD
      obtain ⟨y, hy, hyn⟩ := IsConcreteLE.not_le_iff_exists.mp hn
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hr : r ∈ L := hy
      have hz := hm (r ^ m) (Ideal.pow_mem_pow hr m)
      change ρ (r ^ m) * x = 0 at hz
      rw [map_pow] at hz
      have hprod : x * ρ r ^ m ∈ D := by rw [mul_comm, hz]; exact D.zero_mem
      exact ((Ideal.isPrimary_iff.mp (hs.2.1 D hD).1).2 hprod).resolve_right
        (fun h => hyn ((Ideal.isPrime_radical (hs.2.1 D hD).1).mem_of_pow_mem m h))
    change x ∈ P τ s ∧ x ∈ Q τ s
    constructor
    · change x ∈ (s.filter fun D => τ ∉ D.radical).inf id
      rw [← Ideal.span_singleton_le_iff_mem]
      apply Finset.le_inf
      intro D hD
      obtain ⟨hDs, ht⟩ := Finset.mem_filter.mp hD
      have hi : IsIsolated s D := by
        by_contra h
        exact ht (Purity.embeddedRadicalOnHyperplane hadm j hs hDs h)
      have hp : P τ s ≤ D := Finset.inf_le hD
      exact (Ideal.span_singleton_le_iff_mem D).mpr (hmem D hDs hi (inf_le_left.trans hp))
    · change x ∈ (s.filter fun D => τ ∈ D.radical ∧ IsIsolated s D).inf id
      rw [← Ideal.span_singleton_le_iff_mem]
      apply Finset.le_inf
      intro D hD
      obtain ⟨hDs, _, hi⟩ := Finset.mem_filter.mp hD
      have hq : Q τ s ≤ D := Finset.inf_le hD
      exact (Ideal.span_singleton_le_iff_mem D).mpr (hmem D hDs hi (inf_le_right.trans hq))

variable {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)}

private theorem supportIdeal_bounds (hadm : Admissible d V G) (j : Fin G.length)
    {s : Finset (Ideal (B G j))} (hs : IsDecomposition (cutIdeal G j) s) :
    I G j.val ≤ supportIdeal G j s ∧ t K n ∈ (supportIdeal G j s).radical ∧
      2 ≤ ((supportIdeal G j s).map (Ideal.Quotient.mk (I G j.val))).height := by
  let L := supportIdeal G j s
  let π := Ideal.Quotient.mk (I G j.val)
  let ρ := Ideal.Quotient.mk (cutIdeal G j)
  let Ann := Module.annihilator (B G j) (C (ρ (t K n)) s)
  have hHL : cutIdeal G j ≤ L := by
    intro x hx
    change ρ x ∈ Ann
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ann.zero_mem
  have hIL : I G j.val ≤ L := le_sup_left.trans hHL
  have supportAt (p : Ideal (S K n)) [p.IsPrime] (hp : L ≤ p) :
      t K n ∈ p ∧ 2 ≤ (p.map π).height := by
    have hHp := hHL.trans hp
    let q : PrimeSpectrum (B G j) :=
      ⟨p.map ρ, Ideal.isPrime_map_quotientMk_of_isPrime hHp⟩
    have he : q.asIdeal.comap ρ = p := Ideal.comap_map_mk hHp
    have hq : q ∈ Module.support (B G j) (C (ρ (t K n)) s) := by
      rw [Module.support_eq_zeroLocus]
      change Ann ≤ q.asIdeal
      rw [← Ideal.map_comap_of_surjective ρ Ideal.Quotient.mk_surjective Ann]
      exact Ideal.map_mono (he.symm ▸ hp)
    obtain ⟨ht, hh⟩ := Purity.discardedSupport hadm j s hs q hq
    exact ⟨he ▸ (show t K n ∈ q.asIdeal.comap ρ from ht), he ▸ hh⟩
  refine ⟨hIL, ?_, ?_⟩
  · change t K n ∈ L.radical
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    intro p hp
    have : Ideal.IsPrime p := hp.2
    exact (supportAt p hp.1).1
  · change (2 : ℕ∞) ≤ (L.map π).height
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun q hq => ?_
    have : q.IsPrime := hq.isPrime
    have hp : L ≤ q.comap π := Ideal.map_le_iff_le_comap.mp hq.le
    have hh := (supportAt (q.comap π) hp).2
    rwa [Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective q] at hh

theorem discardedBoundaryInjective : discardedBoundaryInjectiveType.{u} := by
  intro K _ n d V G hadm j s hs
  let L := supportIdeal G j s
  let T := cutComplex G j
  have hT : T.ShortExact := cutShortExact hadm j
  refine ⟨hT, ?_⟩
  have ht := (supportIdeal_bounds hadm j hs).2.1
  have hzero (x : idealTorsion L (A G j.val)) : x = 0 := by
    obtain ⟨m, _, hm⟩ :=
      (memSupportedSections L (ModuleCat.of (S K n) (A G j.val)) x.val).mp x.property
    obtain ⟨r, hr⟩ := Ideal.mem_radical_iff.mp ht
    have hz := hm ((t K n ^ r) ^ m) (Ideal.pow_mem_pow hr m)
    let π := Ideal.Quotient.mk (I G j.val)
    change π ((t K n ^ r) ^ m) * x.val = 0 at hz
    rw [map_pow, map_pow, ← pow_mul] at hz
    have hreg := Purity.residualChartRegular G j.val
    apply Subtype.ext
    change x.val = (0 : A G j.val)
    exact (hreg.pow (r * m)) (by simpa only [smul_eq_mul, mul_zero] using hz)
  obtain ⟨e⟩ := degreeZeroSections L
  have hvanish (x : (localCohomology L 0).obj T.X₂) : x = 0 := by
    apply (ModuleCat.mono_iff_injective (e.app T.X₂).hom).mp inferInstance
    rw [map_zero]
    exact hzero ((e.app T.X₂).hom x)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hex := (CommutativeAlgebraNotes.LocalCohomologySequence.exact L hT 0).2.1.exact
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex x hx
  rw [hvanish y, map_zero] at hy
  exact hy.symm

theorem discardedAnnihilated : discardedAnnihilatedType.{u} := by
  intro K _ n d V G hadm j s hs b hb
  let L := supportIdeal G j s
  let T := cutComplex G j
  obtain ⟨hI, ht, hh⟩ := supportIdeal_bounds hadm j hs
  obtain ⟨hT, hinj⟩ := discardedBoundaryInjective hadm j s hs
  obtain ⟨e⟩ := degreeZeroSections L
  dsimp only
  intro x hx
  let y : (idealTorsionFunctor L).obj T.X₃ :=
    ⟨x, (discardedSections hadm j s hs x).mp hx⟩
  let f := (boundary L hT 0).hom.comp (e.app T.X₃).inv.hom
  have hf : Function.Injective f := hinj.comp
    ((ModuleCat.mono_iff_injective (e.app T.X₃).inv).mp inferInstance)
  have hy : t K n ^ b • y = 0 := by
    apply hf
    rw [map_zero, map_smul]
    exact hb L hI ht 1 (lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) hh) (f y)
  have hz := congrArg Subtype.val hy
  change Ideal.Quotient.mk (cutIdeal G j) (t K n ^ b) * x = 0 at hz
  simpa only [map_pow] using hz

theorem residualIdealAnnihilated : residualIdealAnnihilatedType.{u} := by
  intro K _ n d V G hadm j hj s hs b hb
  let τ := Ideal.Quotient.mk (cutIdeal G j) (t K n)
  dsimp only
  intro x hx
  have hq : τ ^ k (cutIdeal G j) s ∈ Q τ s := Accounting.powerMemQ hadm j hj s hs
  have hc : τ ^ k (cutIdeal G j) s * x ∈ C τ s :=
    ⟨(P τ s).mul_mem_left _ hx, (Q τ s).mul_mem_right _ hq⟩
  have hz := discardedAnnihilated hadm j s hs b hb _ hc
  change τ ^ b * (τ ^ k (cutIdeal G j) s * x) = 0 at hz
  rwa [← mul_assoc, ← pow_add, Nat.add_comm b] at hz

theorem residualIdealAnnihilatedWithoutEmbedded :
    residualIdealAnnihilatedWithoutEmbeddedType.{u} := by
  classical
  intro K _ n d V G hadm j hj s hs hiso
  let τ := Ideal.Quotient.mk (cutIdeal G j) (t K n)
  dsimp only
  intro x hx
  have hq : τ ^ k (cutIdeal G j) s ∈ Q τ s := Accounting.powerMemQ hadm j hj s hs
  have hc : τ ^ k (cutIdeal G j) s * x ∈ C τ s :=
    ⟨(P τ s).mul_mem_left _ hx, (Q τ s).mul_mem_right _ hq⟩
  have he : E τ s = ⊤ := by
    have hfilter : s.filter (fun D => τ ∈ D.radical ∧ ¬ IsIsolated s D) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun D hD h => h.2 (hiso D hD)
    change (s.filter _).inf id = ⊤
    rw [hfilter, Finset.inf_empty]
  have hC : C τ s = ⊥ := by
    have h := P_inf_Q_inf_E hs
    change C τ s ⊓ E τ s = ⊥ at h
    rwa [he, inf_top_eq] at h
  exact Ideal.mem_bot.mp (hC ▸ hc)

end

end JointGeometry.Discard
