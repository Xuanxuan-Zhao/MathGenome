import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.StrongNullstellensatz
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineComponents
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

noncomputable section

namespace SchemeFoundations.ClassicalAffineComponents

open Set ClassicalAffineSets

universe u

variable {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n}

/-- The ideal of coordinate functions vanishing on a subset of `Z`. -/
abbrev vanishingIdeal (W : Set Z.Points) : Ideal Z.CoordinateRing :=
  Specs.SchemeFoundations.ClassicalAffineComponents.vanishingIdeal W

/-- The common zeros in `Z` of an ideal of its coordinate ring. -/
abbrev zeroLocus (J : Ideal Z.CoordinateRing) : Set Z.Points :=
  Specs.SchemeFoundations.ClassicalAffineComponents.zeroLocus J

private theorem mem_vanishingIdeal {W : Set Z.Points} {f : Z.CoordinateRing} :
    f ∈ vanishingIdeal W ↔ ∀ x ∈ W, AlgebraicSet.eval x f = 0 :=
  Iff.rfl

private theorem mem_zeroLocus {J : Ideal Z.CoordinateRing} {x : Z.Points} :
    x ∈ zeroLocus J ↔ ∀ f ∈ J, AlgebraicSet.eval x f = 0 :=
  Iff.rfl

private abbrev quotientMap (Z : AlgebraicSet k n) :
    MvPolynomial (Fin n) k →+* Z.CoordinateRing :=
  Ideal.Quotient.mk (MvPolynomial.vanishingIdeal k Z.carrier)

private theorem zeroLocus_eq_preimage (J : Ideal Z.CoordinateRing) :
    zeroLocus J = Subtype.val ⁻¹' MvPolynomial.zeroLocus k (J.comap (quotientMap Z)) := by
  ext x
  constructor
  · intro hx p hp
    exact (mem_zeroLocus.mp hx) (quotientMap Z p) hp
  · intro hx
    apply mem_zeroLocus.mpr
    intro f hf
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact hx p hf

theorem isClosed_zeroLocus (J : Ideal Z.CoordinateRing) : IsClosed (zeroLocus J) :=
  (AlgebraicSet.isClosed_iff_relativeZeroLocus _).mpr ⟨_, (zeroLocus_eq_preimage J).symm⟩

theorem zeroLocus_vanishingIdeal {W : Set Z.Points} (hW : IsClosed W) :
    zeroLocus (vanishingIdeal W) = W := by
  refine le_antisymm ?_ (fun x hx => mem_zeroLocus.mpr fun f hf => mem_vanishingIdeal.mp hf x hx)
  obtain ⟨I, hI⟩ := (AlgebraicSet.isClosed_iff_relativeZeroLocus W).mp hW
  intro x hx
  rw [← hI]
  intro p hp
  apply mem_zeroLocus.mp hx (quotientMap Z p)
  apply mem_vanishingIdeal.mpr
  intro y hy
  rw [← hI] at hy
  exact hy p hp

/-- The strong Nullstellensatz descended to the coordinate ring of `Z`. -/
theorem vanishingIdeal_zeroLocus_eq_radical [IsAlgClosed k] (J : Ideal Z.CoordinateRing) :
    vanishingIdeal (zeroLocus J) = J.radical := by
  have hle : MvPolynomial.vanishingIdeal k Z.carrier ≤ J.comap (quotientMap Z) := by
    intro p hp
    change quotientMap Z p ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact J.zero_mem
  have hZ := ((StrongNullstellensatz.closedSetCorrespondence k n).1 Z).2
  have hZ' := congrArg (fun W : AlgebraicSet k n => W.carrier) hZ
  have hsub : MvPolynomial.zeroLocus k (J.comap (quotientMap Z)) ⊆ Z.carrier :=
    (MvPolynomial.zeroLocus_anti_mono hle).trans hZ'.le
  apply Ideal.comap_injective_of_surjective (quotientMap Z) Ideal.Quotient.mk_surjective
  rw [Ideal.comap_radical, ← StrongNullstellensatz.vanishingIdeal_zeroLocus_eq_radical]
  ext p
  rw [Ideal.mem_comap, mem_vanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro hp x hx
    exact hp ⟨x, hsub hx⟩ (by rwa [zeroLocus_eq_preimage])
  · intro hp x hx
    exact hp x.val (by rwa [zeroLocus_eq_preimage] at hx)

private theorem subset_iff_vanishingIdeal_le {W T : Set Z.Points} (hT : IsClosed T) :
    W ⊆ T ↔ vanishingIdeal T ≤ vanishingIdeal W := by
  constructor
  · intro h f hf
    exact mem_vanishingIdeal.mpr fun x hx => mem_vanishingIdeal.mp hf x (h hx)
  · intro h x hx
    rw [← zeroLocus_vanishingIdeal hT]
    exact mem_zeroLocus.mpr fun f hf => mem_vanishingIdeal.mp (h hf) x hx

private theorem isClosed_eval_eq_zero (f : Z.CoordinateRing) :
    IsClosed {x : Z.Points | AlgebraicSet.eval x f = 0} := by
  convert (AlgebraicSet.distinguishedOpen f).isOpen.isClosed_compl using 1
  ext x
  change AlgebraicSet.eval x f = 0 ↔ ¬ (AlgebraicSet.eval x f ≠ 0)
  exact not_not.symm

private theorem exists_mem_vanishingIdeal_eval_ne_zero {W : Set Z.Points} (hW : IsClosed W)
    {x : Z.Points} (hx : x ∉ W) :
    ∃ f ∈ vanishingIdeal W, AlgebraicSet.eval x f ≠ 0 := by
  classical
  rw [← zeroLocus_vanishingIdeal hW, mem_zeroLocus] at hx
  push Not at hx
  exact hx

/-- A nonempty closed subset is irreducible exactly when its vanishing ideal is prime. -/
theorem isIrreducible_iff_vanishingIdeal_isPrime [IsAlgClosed k] {W : Set Z.Points}
    (_hW : IsClosed W) (hne : W.Nonempty) :
    IsIrreducible W ↔ (vanishingIdeal W).IsPrime := by
  constructor
  · intro h
    refine Ideal.isPrime_iff.mpr ⟨?_, ?_⟩
    · intro htop
      obtain ⟨x, hx⟩ := hne
      have h1 : (1 : Z.CoordinateRing) ∈ vanishingIdeal W := htop.symm ▸ Submodule.mem_top
      exact one_ne_zero ((map_one (AlgebraicSet.eval x)).symm.trans
        (mem_vanishingIdeal.mp h1 x hx))
    · intro f g hfg
      apply isPreirreducible_iff_isClosed_union_isClosed.mp h.isPreirreducible
        _ _ (isClosed_eval_eq_zero f) (isClosed_eval_eq_zero g)
      intro x hx
      exact mul_eq_zero.mp ((map_mul (AlgebraicSet.eval x) f g).symm.trans
        (mem_vanishingIdeal.mp hfg x hx))
  · intro h
    refine ⟨hne, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    intro F G hF hG hcover
    by_contra! hsubset
    obtain ⟨x, hxW, hxF⟩ := Set.not_subset.mp hsubset.1
    obtain ⟨y, hyW, hyG⟩ := Set.not_subset.mp hsubset.2
    obtain ⟨f, hfF, hfx⟩ := exists_mem_vanishingIdeal_eval_ne_zero hF hxF
    obtain ⟨g, hgG, hgy⟩ := exists_mem_vanishingIdeal_eval_ne_zero hG hyG
    have hfg : f * g ∈ vanishingIdeal W := by
      apply mem_vanishingIdeal.mpr
      intro z hz
      rw [map_mul]
      rcases hcover hz with hzF | hzG
      · rw [mem_vanishingIdeal.mp hfF z hzF, zero_mul]
      · rw [mem_vanishingIdeal.mp hgG z hzG, mul_zero]
    exact (h.mem_or_mem hfg).elim (fun hf => hfx (mem_vanishingIdeal.mp hf x hxW))
      (fun hg => hgy (mem_vanishingIdeal.mp hg y hyW))

private theorem nonempty_of_vanishingIdeal_isPrime {W : Set Z.Points}
    (h : (vanishingIdeal W).IsPrime) : W.Nonempty := by
  by_contra! hn
  apply h.ne_top
  rw [hn]
  exact eq_top_iff.mpr fun f _ => mem_vanishingIdeal.mpr fun x hx => (Set.notMem_empty x hx).elim

private theorem mem_irreducibleComponents_iff [IsAlgClosed k] {W : Set Z.Points}
    (hW : IsClosed W) :
    W ∈ irreducibleComponents Z.Points ↔ vanishingIdeal W ∈ minimalPrimes Z.CoordinateRing := by
  rw [irreducibleComponents_eq_maximals_closed, minimalPrimes_eq_minimals]
  change Maximal (fun T => IsClosed T ∧ IsIrreducible T) W ↔
    Minimal Ideal.IsPrime (vanishingIdeal W)
  constructor
  · intro h
    refine ⟨(isIrreducible_iff_vanishingIdeal_isPrime hW h.1.2.nonempty).mp h.1.2, ?_⟩
    intro J hJ hJW
    have hI : vanishingIdeal (zeroLocus J) = J :=
      (vanishingIdeal_zeroLocus_eq_radical J).trans hJ.isRadical.radical
    have hclosed := isClosed_zeroLocus J
    have hprime : (vanishingIdeal (zeroLocus J)).IsPrime := hI.symm ▸ hJ
    have hirr := (isIrreducible_iff_vanishingIdeal_isPrime hclosed
      (nonempty_of_vanishingIdeal_isPrime hprime)).mpr hprime
    have hsub : W ⊆ zeroLocus J := (subset_iff_vanishingIdeal_le hclosed).mpr (hI.symm ▸ hJW)
    exact hI ▸ (subset_iff_vanishingIdeal_le hW).mp (h.2 ⟨hclosed, hirr⟩ hsub)
  · intro h
    refine ⟨⟨hW, (isIrreducible_iff_vanishingIdeal_isPrime hW
      (nonempty_of_vanishingIdeal_isPrime h.1)).mpr h.1⟩, ?_⟩
    intro T hT hWT
    exact (subset_iff_vanishingIdeal_le hW).mpr (h.2
      ((isIrreducible_iff_vanishingIdeal_isPrime hT.1 hT.2.nonempty).mp hT.2)
      ((subset_iff_vanishingIdeal_le hT.1).mp hWT))

/-- Sending a component to its vanishing ideal bijects components with minimal primes. -/
theorem irreducibleComponents_correspondence [IsAlgClosed k] (Z : AlgebraicSet k n) :
    Set.BijOn vanishingIdeal (irreducibleComponents Z.Points) (minimalPrimes Z.CoordinateRing) := by
  refine ⟨fun W hW => (mem_irreducibleComponents_iff
    (isClosed_of_mem_irreducibleComponents W hW)).mp hW, ?_, ?_⟩
  · intro W hW T hT h
    rw [← zeroLocus_vanishingIdeal (isClosed_of_mem_irreducibleComponents W hW),
      ← zeroLocus_vanishingIdeal (isClosed_of_mem_irreducibleComponents T hT), h]
  · intro J hJ
    have h := (vanishingIdeal_zeroLocus_eq_radical J).trans
      (Ideal.IsMinimalPrime.isPrime hJ).isRadical.radical
    exact ⟨zeroLocus J, (mem_irreducibleComponents_iff (isClosed_zeroLocus J)).mpr (h.symm ▸ hJ), h⟩

theorem finite_irreducibleComponents [IsAlgClosed k] (Z : AlgebraicSet k n) :
    (irreducibleComponents Z.Points).Finite :=
  (irreducibleComponents_correspondence Z).finite_iff_finite.mpr
    (minimalPrimes.finite_of_isNoetherianRing (R := Z.CoordinateRing))

theorem irreducibleComponents_eq_empty (Z : AlgebraicSet k n) (hZ : Z.carrier = ∅) :
    irreducibleComponents Z.Points = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun W hW => ?_
  obtain ⟨x, _⟩ := hW.1.nonempty
  exact Set.notMem_empty x.val (hZ ▸ x.property)

end SchemeFoundations.ClassicalAffineComponents
