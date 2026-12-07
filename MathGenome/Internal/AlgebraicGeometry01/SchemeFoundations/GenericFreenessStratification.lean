import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFreeness
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GenericFreenessStratification
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

namespace SchemeFoundations

open Specs PrimeSpectrum

/-- Inverting an additional element preserves freeness, including for an infinite basis. -/
private theorem freeAway_mul {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (x y : R) (h : Module.Free (Localization.Away x)
      (LocalizedModule (Submonoid.powers x) N)) :
    Module.Free (Localization.Away (x * y)) (LocalizedModule (Submonoid.powers (x * y)) N) := by
  let S := Localization.Away x
  let T := Localization.Away (x * y)
  let P := LocalizedModule (Submonoid.powers x) N
  let Q := LocalizedModule (Submonoid.powers (x * y)) N
  let : Algebra S T := (IsLocalization.Away.awayToAwayRight (S := S) (P := T) x y).toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.awayToAwayRight_eq (S := S) (P := T) x y r).symm
  let : Module S Q := Module.restrictScalars S T Q
  let : IsScalarTower S T Q := IsScalarTower.restrictScalars S T Q
  let : IsScalarTower R S Q := IsScalarTower.to₁₂₄ R S T Q
  let f : N →ₗ[R] P := LocalizedModule.mkLinearMap _ _
  let g : N →ₗ[R] Q := LocalizedModule.mkLinearMap _ _
  have hf : IsBaseChange S f := LocalizedModule.isBaseChange _ _
  have hg : IsBaseChange T g := LocalizedModule.isBaseChange _ _
  have hcomp : ((hf.lift g).restrictScalars R).comp f = g := hf.lift_comp g
  have hbase : IsBaseChange T (hf.lift g) := hf.of_comp (hcomp.symm ▸ hg)
  exact hbase.free

section

variable {A B M : Type*} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
  [Algebra.FiniteType A B] [AddCommGroup M] [Module B M] [Module.Finite B M]

/-- Apply generic freeness over the coordinate ring of the reduced component. -/
private theorem exists_freeOnPrincipalStratum (I : Ideal A) [I.IsPrime] :
    ∃ a ∉ I, freeOnPrincipalStratum B M I a := by
  let J := I.map (algebraMap A B)
  let : Algebra (A ⧸ I) (B ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : IsScalarTower A (A ⧸ I) (B ⧸ J) := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.FiniteType (A ⧸ I) (B ⧸ J) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (A ⧸ I) (B ⧸ J)
  let N := stratumModule B M I
  let : IsScalarTower B (B ⧸ J) N :=
    (Module.isTorsionBySet_quotient_ideal_smul M J).isScalarTower
  let : Module.Finite (B ⧸ J) N := Module.Finite.of_restrictScalars_finite B (B ⧸ J) N
  obtain ⟨s, hs, hfree⟩ := genericFreeness (A ⧸ I) (B ⧸ J) N
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
  exact ⟨a, fun ha => hs (Ideal.Quotient.eq_zero_iff_mem.mpr ha), hfree⟩

omit [IsNoetherianRing A] [Algebra.FiniteType A B] [Module.Finite B M] in
private theorem freeOnPrincipalStratum_mul {I : Ideal A} {a : A}
    (h : freeOnPrincipalStratum B M I a) (b : A) :
    freeOnPrincipalStratum B M I (a * b) := by
  let : Algebra (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : Module (A ⧸ I) (stratumModule B M I) :=
    Module.compHom _ (algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B)))
  unfold freeOnPrincipalStratum at h ⊢
  dsimp only
  rw [map_mul]
  exact freeAway_mul _ _ h

/-- A product of elements of the other minimal primes isolates a component
on a principal open. -/
private theorem exists_component_separator (J I : Ideal A) (hI : I ∈ J.minimalPrimes) :
    ∃ b ∉ I, ∀ P ∈ J.minimalPrimes, P ≠ I → b ∈ P := by
  classical
  let t := (J.finite_minimalPrimes_of_isNoetherianRing).toFinset.erase I
  have ht (P : Ideal A) : P ∈ t ↔ P ∈ J.minimalPrimes ∧ P ≠ I := by
    simp [t, and_comm]
  have hsep (P : t) : ∃ b ∈ P.val, b ∉ I := by
    have hp := (ht P.val).mp P.property
    by_contra! h
    exact hp.2 (le_antisymm h (hI.2 hp.1.1 h))
  choose b hbP hbI using hsep
  let : I.IsPrime := hI.isPrime
  refine ⟨∏ P : t, b P, ?_, ?_⟩
  · intro h
    obtain ⟨P, -, hP⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hbI P hP
  · intro P hP hne
    let p : t := ⟨P, (ht P).mpr ⟨hP, hne⟩⟩
    exact P.mem_of_dvd (Finset.dvd_prod_of_mem b (Finset.mem_univ p)) (hbP p)

/-- Isolating a chosen component makes its stratum open in the entire closed set. -/
private theorem exists_openFreeStratum (J : Ideal A) (hJ : J ≠ ⊤) :
    ∃ (I : Ideal A) (a : A), I.IsPrime ∧ a ∉ I ∧ J ≤ I ∧
      freeOnPrincipalStratum B M I a ∧
      principalStratum I a = zeroLocus (J : Set A) ∩ basicOpen a := by
  classical
  obtain ⟨⟨I, hI⟩⟩ := J.nonempty_minimalPrimes hJ
  let : I.IsPrime := hI.isPrime
  obtain ⟨a, ha, hfree⟩ := exists_freeOnPrincipalStratum (B := B) (M := M) I
  obtain ⟨b, hb, hbP⟩ := exists_component_separator J I hI
  refine ⟨I, a * b, inferInstance, ?_, hI.le, freeOnPrincipalStratum_mul hfree b, ?_⟩
  · exact fun hab => (‹I.IsPrime›.mem_or_mem hab).elim ha hb
  · ext p
    simp only [principalStratum, Set.mem_inter_iff, mem_zeroLocus]
    constructor
    · exact fun ⟨h, hnot⟩ => ⟨hI.le.trans h, hnot⟩
    · rintro ⟨h, hnot⟩
      obtain ⟨P, hP, hPp⟩ := Ideal.exists_minimalPrimes_le (J := p.asIdeal) h
      have heq : P = I := by
        by_contra hne
        exact hnot (p.asIdeal.mul_mem_left a (hPp (hbP P hP hne)))
      exact ⟨heq ▸ hPp, hnot⟩

private def HasFreeStratification (Z : Set (PrimeSpectrum A)) : Prop :=
  ∃ (n : ℕ) (I : Fin n → Ideal A) (a : Fin n → A),
    (∀ i, (I i).IsPrime ∧ a i ∉ I i ∧ freeOnPrincipalStratum B M (I i) (a i)) ∧
    Pairwise (fun i j => Disjoint (principalStratum (I i) (a i)) (principalStratum (I j) (a j))) ∧
    (⋃ i, principalStratum (I i) (a i)) = Z

omit [IsNoetherianRing A] [Algebra.FiniteType A B] [Module.Finite B M] in
private theorem hasFreeStratification_empty :
    HasFreeStratification (B := B) (M := M) (∅ : Set (PrimeSpectrum A)) := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun {i} => i.elim0, ?_⟩
  exact Set.iUnion_of_empty _

omit [IsNoetherianRing A] [Algebra.FiniteType A B] [Module.Finite B M] in
private theorem HasFreeStratification.prepend {Z : Set (PrimeSpectrum A)}
    (h : HasFreeStratification (B := B) (M := M) Z) (I : Ideal A) (a : A)
    (hI : I.IsPrime) (ha : a ∉ I) (hf : freeOnPrincipalStratum B M I a)
    (hdis : Disjoint (principalStratum I a) Z) :
    HasFreeStratification (B := B) (M := M) (principalStratum I a ∪ Z) := by
  obtain ⟨n, Is, as, hs, hd, hu⟩ := h
  have hsub (i : Fin n) : principalStratum (Is i) (as i) ⊆ Z :=
    hu ▸ Set.subset_iUnion (fun i => principalStratum (Is i) (as i)) i
  refine ⟨n + 1, Fin.cons I Is, Fin.cons a as, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using And.intro hI (And.intro ha hf)
    · simpa only [Fin.cons_succ] using hs j
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' _ => ?_) j
      · exact fun hn => (hn rfl).elim
      · simpa only [Fin.cons_zero, Fin.cons_succ] using hdis.mono_right (hsub j')
    · refine Fin.cases (fun _ => ?_) (fun j' hn => ?_) j
      · simpa only [Fin.cons_zero, Fin.cons_succ] using (hdis.mono_right (hsub i')).symm
      · simpa only [Fin.cons_succ] using hd (fun he => hn (congrArg Fin.succ he))
  · rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
    simp only [Function.comp_def, Fin.cons_zero, Fin.cons_succ, hu]

/-- Every closed subset admits a finite disjoint cover by free strata. -/
private theorem hasFreeStratification_zeroLocus (J : Ideal A) :
    HasFreeStratification (B := B) (M := M) (zeroLocus (J : Set A)) := by
  classical
  induction J using (wellFounded_gt (α := Ideal A)).induction with
  | h J ih =>
    by_cases hJ : J = ⊤
    · subst J
      simpa using hasFreeStratification_empty (A := A) (B := B) (M := M)
    obtain ⟨I, a, hI, ha, hJI, hf, hstratum⟩ := exists_openFreeStratum (B := B) (M := M) J hJ
    let K := J ⊔ Ideal.span {a}
    have hlt : J < K := by
      refine lt_of_le_not_ge le_sup_left (fun h => ha (hJI (h ?_)))
      exact (le_sup_right : Ideal.span {a} ≤ K) (Ideal.subset_span (Set.mem_singleton a))
    have hK : zeroLocus (K : Set A) = zeroLocus (J : Set A) \ (basicOpen a : Set (PrimeSpectrum A)) := by
      ext p
      simp only [mem_zeroLocus, Set.mem_sdiff, SetLike.mem_coe, mem_basicOpen, not_not]
      change (K ≤ p.asIdeal) ↔ J ≤ p.asIdeal ∧ a ∈ p.asIdeal
      simp [K, sup_le_iff]
    have hd : Disjoint (principalStratum I a) (zeroLocus (K : Set A)) := by
      rw [hstratum, hK]
      exact Set.disjoint_left.mpr (fun _ hp hq => hq.2 hp.2)
    have hcover : principalStratum I a ∪ zeroLocus (K : Set A) = zeroLocus (J : Set A) := by
      rw [hstratum, hK]
      exact Set.inter_union_sdiff _ _
    rw [← hcover]
    exact (ih K hlt).prepend I a hI ha hf hd

/-- The base spectrum has a finite disjoint partition into principal strata
on which the module reduced to the corresponding component is free. -/
theorem localFlatStratification : Specs.localFlatStratification := by
  intro A B M _ _ _ _ _ _ _ _
  simpa only [zeroLocus_bot, HasFreeStratification] using
    hasFreeStratification_zeroLocus (B := B) (M := M) (⊥ : Ideal A)

end

end SchemeFoundations
