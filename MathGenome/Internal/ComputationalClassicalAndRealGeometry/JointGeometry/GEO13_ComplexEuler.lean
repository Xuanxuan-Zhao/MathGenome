import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComplexEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerSwap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Nullstellensatz
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_ComplexEuler

set_option linter.style.haveILetI false

open Set MvPolynomial Topology
open Specs.JointGeometry.GEO13_OMin
open private eulerCharacteristic_singleton from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerSwap
open private unaryIntegral_const from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerIntegral
open Specs.JointGeometry.GEO13_ComplexEuler
open Specs.JointGeometry.GEO13_EulerIntegral
open JointGeometry.OrderedRing

abbrev isComplexConstructible := @IsComplexConstructible
abbrev realification := @Specs.JointGeometry.GEO13_ComplexEuler.realification
noncomputable abbrev complexEulerCharacteristic :=
  @Specs.JointGeometry.GEO13_ComplexEuler.complexEulerCharacteristic
abbrev lastFiber := @Specs.JointGeometry.GEO13_ComplexEuler.lastFiber

private theorem evalComplexPoint {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    ∃ r s : Term ℝ (n + n), ∀ x,
      (MvPolynomial.eval (complexPoint x) p).re = r.eval id x ∧
      (MvPolynomial.eval (complexPoint x) p).im = s.eval id x := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨.const c.re, .const c.im, fun x => by simp [Term.eval]⟩
  | add p q hp hq =>
    obtain ⟨rp, sp, hp⟩ := hp
    obtain ⟨rq, sq, hq⟩ := hq
    exact ⟨.add rp rq, .add sp sq, fun x => by
      simp [(hp x).1, (hp x).2, (hq x).1, (hq x).2, Term.eval]⟩
  | mul_X p i hp =>
    obtain ⟨r, s, h⟩ := hp
    let a : Term ℝ (n + n) := .var (Fin.castAdd n i)
    let b : Term ℝ (n + n) := .var (Fin.natAdd n i)
    exact ⟨.add (.mul r a) (.neg (.mul s b)), .add (.mul r b) (.mul s a), fun x => by
      simp [(h x).1, (h x).2, Term.eval, Complex.mul_re, Complex.mul_im,
        complexPoint, a, b, sub_eq_add_neg]⟩

theorem realificationSemialgebraic : RealificationSemialgebraic := by
  intro n S h
  induction h with
  | zeroLocus p =>
    obtain ⟨a, b, h⟩ := evalComplexPoint p
    refine ⟨.conj (.atom .zero a) (.atom .zero b), rfl, fun x => ?_⟩
    change MvPolynomial.eval (complexPoint x) p = 0 ↔ a.eval id x = 0 ∧ b.eval id x = 0
    rw [← (h x).1, ← (h x).2]
    exact ⟨fun h => by simp [h], fun h => Complex.ext h.1 h.2⟩
  | compl _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    exact ⟨.neg φ, hφ, fun x => not_congr (h x)⟩
  | inter _ _ ihS ihT =>
    obtain ⟨φ, hφ, h⟩ := ihS
    obtain ⟨ψ, hψ, h'⟩ := ihT
    exact ⟨.conj φ ψ, (Bool.and_eq_true _ _).mpr ⟨hφ, hψ⟩,
      fun x => and_congr (h x) (h' x)⟩

namespace IsComplexConstructible

variable {n : ℕ}

theorem univ : IsComplexConstructible (Set.univ : Set (Fin n → ℂ)) := by
  simpa using (IsComplexConstructible.zeroLocus (0 : MvPolynomial (Fin n) ℂ))

theorem empty : IsComplexConstructible (∅ : Set (Fin n → ℂ)) := by
  simpa using (univ (n := n)).compl

theorem union {S T : Set (Fin n → ℂ)} (hS : IsComplexConstructible S)
    (hT : IsComplexConstructible T) : IsComplexConstructible (S ∪ T) := by
  simpa [← Set.compl_union] using (hS.compl.inter hT.compl).compl

theorem sdiff {S T : Set (Fin n → ℂ)} (hS : IsComplexConstructible S)
    (hT : IsComplexConstructible T) : IsComplexConstructible (S \ T) :=
  hS.inter hT.compl

theorem biUnion {ι : Type*} (s : Finset ι) {A : ι → Set (Fin n → ℂ)}
    (h : ∀ i ∈ s, IsComplexConstructible (A i)) : IsComplexConstructible (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (n := n))
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact union (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem biInter {ι : Type*} (s : Finset ι) {A : ι → Set (Fin n → ℂ)}
    (h : ∀ i ∈ s, IsComplexConstructible (A i)) : IsComplexConstructible (⋂ i ∈ s, A i) := by
  simpa [Set.compl_iUnion] using (biUnion s (fun i hi => (h i hi).compl)).compl

theorem preimage_polynomial {m : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsComplexConstructible S) (p : Fin n → MvPolynomial (Fin m) ℂ) :
    IsComplexConstructible ((fun x i => MvPolynomial.eval x (p i)) ⁻¹' S) := by
  induction hS with
  | zeroLocus q =>
    convert IsComplexConstructible.zeroLocus (bind₁ p q) using 1
    ext x
    change MvPolynomial.eval (fun i => MvPolynomial.eval x (p i)) q = 0 ↔
      MvPolynomial.eval x (bind₁ p q) = 0
    rw [show MvPolynomial.eval x (bind₁ p q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (p i)) q from aeval_bind₁ x p q]
  | compl _ ih => exact ih.compl
  | inter _ _ ihS ihT => exact ihS.inter ihT

theorem preimage_coordinates {m : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsComplexConstructible S) (f : Fin n → Fin m) :
    IsComplexConstructible ((fun x => x ∘ f) ⁻¹' S) := by
  simpa [Function.comp_def] using preimage_polynomial hS (fun i => X (f i))

end IsComplexConstructible

private noncomputable abbrev point {n : ℕ} (x : Fin n → ℂ) :
    PrimeSpectrum (MvPolynomial (Fin n) ℂ) :=
  MvPolynomial.pointToPoint (k := ℂ) x

@[simp] private theorem point_mem_ideal {n : ℕ} (x : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    p ∈ (point x).asIdeal ↔ MvPolynomial.eval x p = 0 :=
  mem_vanishingIdeal_singleton_iff x p

private theorem constructible_iff_spectrum {n : ℕ} {S : Set (Fin n → ℂ)} :
    IsComplexConstructible S ↔
      ∃ T : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)),
        IsConstructible T ∧ point ⁻¹' T = S := by
  constructor
  · intro h
    induction h with
    | zeroLocus p =>
      refine ⟨(PrimeSpectrum.basicOpen p : Set _)ᶜ,
        (PrimeSpectrum.isConstructible_basicOpen (f := p)).compl, ?_⟩
      ext x
      simp
    | compl _ ih =>
      obtain ⟨T, hT, rfl⟩ := ih
      exact ⟨Tᶜ, hT.compl, rfl⟩
    | inter _ _ ihS ihT =>
      obtain ⟨S, hS, rfl⟩ := ihS
      obtain ⟨T, hT, rfl⟩ := ihT
      exact ⟨S ∩ T, hS.inter hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨A, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
    rw [PrimeSpectrum.ConstructibleSetData.toSet]
    simp only [Set.preimage_iUnion]
    apply IsComplexConstructible.biUnion
    intro a ha
    have he : point ⁻¹' a.toSet =
        (⋂ i ∈ (Finset.univ : Finset (Fin a.n)), {x | MvPolynomial.eval x (a.g i) = 0}) \
        {x | MvPolynomial.eval x a.f = 0} := by
      ext x
      simp [PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus,
        Set.range_subset_iff]
    rw [he]
    exact IsComplexConstructible.sdiff
      (IsComplexConstructible.biInter _ (fun i _ => .zeroLocus (a.g i))) (.zeroLocus a.f)

private theorem comap_rename_point {n m : ℕ} (f : Fin n → Fin m) (x : Fin m → ℂ) :
    PrimeSpectrum.comap (rename (R := ℂ) f).toRingHom (point x) = point (x ∘ f) := by
  apply PrimeSpectrum.ext
  ext p
  change (rename f p ∈ (point x).asIdeal) ↔ p ∈ (point (x ∘ f)).asIdeal
  simp [MvPolynomial.eval_rename]

/-- Polynomial coordinate projections preserve constructibility on complex points. -/
theorem IsComplexConstructible.image_coordinates {n m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : IsComplexConstructible S) (f : Fin n → Fin m) :
    IsComplexConstructible ((fun y => y ∘ f) '' S) := by
  obtain ⟨T, hT, rfl⟩ := constructible_iff_spectrum.mp hS
  let ρ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ := rename f
  have hρ : ρ.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial (Fin n) ℂ))
    rw [show ρ.toRingHom.comp (algebraMap ℂ _) = algebraMap ℂ _ by ext1 c; exact ρ.commutes c]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  apply constructible_iff_spectrum.mpr
  refine ⟨PrimeSpectrum.comap ρ.toRingHom '' T,
    PrimeSpectrum.isConstructible_comap_image hρ hT, ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, hqx⟩
    obtain ⟨A, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
    obtain ⟨a, ha, haq⟩ := Set.mem_iUnion₂.mp hq
    have hnf : a.f ∉ q.asIdeal := by
      simpa [PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus] using haq.2
    have := q.isPrime
    -- Nullstellensatz gives a complex point of the same basic piece in the fiber.
    have hy : ∃ y ∈ MvPolynomial.zeroLocus ℂ q.asIdeal, MvPolynomial.eval y a.f ≠ 0 := by
      by_contra! hh
      apply hnf
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) q.asIdeal]
      exact hh
    obtain ⟨y, hy, hyf⟩ := hy
    refine ⟨y, Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro g hg
        exact (point_mem_ideal y g).mpr (hy g (haq.1 hg))
      · simpa [PrimeSpectrum.mem_zeroLocus] using hyf
    · funext i
      have hzero : ρ (X i - C (x i)) ∈ q.asIdeal := by
        change (X i - C (x i)) ∈ (PrimeSpectrum.comap ρ.toRingHom q).asIdeal
        rw [hqx]
        simp
      have hev := hy _ hzero
      simpa [ρ, sub_eq_zero, Function.comp_def] using hev
  · rintro ⟨y, hy, rfl⟩
    exact ⟨point y, hy, comap_rename_point f y⟩

private theorem constructible_exists_last {n : ℕ} {S : Set (Fin (n + 1) → ℂ)}
    (hS : IsComplexConstructible S) :
    IsComplexConstructible {x : Fin n → ℂ | ∃ w, Fin.snoc x w ∈ S} := by
  convert IsComplexConstructible.image_coordinates hS Fin.castSucc using 1
  ext x
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨Fin.snoc x w, hw, by funext i; simp⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (Fin.last n), by
      change Fin.snoc (Fin.init y) (y (Fin.last n)) ∈ S
      rwa [Fin.snoc_init_self]⟩

private def fiber {n : ℕ} (S : Set (Fin (n + 1) → ℂ)) (x : Fin n → ℂ) : Set ℂ :=
  {w | Fin.snoc x w ∈ S}

private theorem fiber_compl {n : ℕ} (S : Set (Fin (n + 1) → ℂ)) (x : Fin n → ℂ) :
    fiber Sᶜ x = (fiber S x)ᶜ := rfl

private theorem constructible_fiber_atLeast (k : ℕ) {n : ℕ} {S : Set (Fin (n + 1) → ℂ)}
    (hS : IsComplexConstructible S) :
    IsComplexConstructible {x : Fin n → ℂ | (k : ℕ∞) ≤ (fiber S x).encard} := by
  induction k generalizing n with
  | zero => simpa using (IsComplexConstructible.univ (n := n))
  | succ k ih =>
    let T : Set (Fin (n + 2) → ℂ) :=
      (fun y => y ∘ Fin.lastCases (Fin.last (n + 1)) (Fin.castSucc ∘ Fin.castSucc)) ⁻¹' S \
        {y | MvPolynomial.eval y (X (Fin.last (n + 1)) - X (Fin.last n).castSucc) = 0}
    have hT : IsComplexConstructible T :=
      IsComplexConstructible.sdiff (IsComplexConstructible.preimage_coordinates hS _) (.zeroLocus _)
    have hf (x : Fin n → ℂ) (w : ℂ) : fiber T (Fin.snoc x w) = fiber S x \ {w} := by
      have htuple (z : ℂ) :
          Fin.snoc (Fin.snoc x w) z ∘ Fin.lastCases (Fin.last (n + 1))
              (Fin.castSucc ∘ Fin.castSucc) = Fin.snoc x z := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      ext z
      simp [fiber, T, htuple, sub_eq_zero]
    let U : Set (Fin (n + 1) → ℂ) := S ∩ {y | (k : ℕ∞) ≤ (fiber T y).encard}
    have hU : IsComplexConstructible U := hS.inter (ih hT)
    convert constructible_exists_last hU using 1
    ext x
    change ((k + 1 : ℕ) : ℕ∞) ≤ (fiber S x).encard ↔
      ∃ w, w ∈ fiber S x ∧ (k : ℕ∞) ≤ (fiber T (Fin.snoc x w)).encard
    simp only [hf, Nat.cast_add, Nat.cast_one]
    constructor
    · intro hk
      obtain ⟨w, hw⟩ := Set.one_le_encard_iff_nonempty.mp
        ((by simp : (1 : ℕ∞) ≤ (k : ℕ∞) + 1).trans hk)
      refine ⟨w, hw, (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp ?_⟩
      simpa only [Set.encard_sdiff_singleton_add_one hw] using hk
    · rintro ⟨w, hw, hk⟩
      simpa only [Set.encard_sdiff_singleton_add_one hw] using add_le_add_left hk (1 : ℕ∞)

private theorem constructible_fiber_exact (k : ℕ) {n : ℕ} {S : Set (Fin (n + 1) → ℂ)}
    (hS : IsComplexConstructible S) :
    IsComplexConstructible {x : Fin n → ℂ | (fiber S x).encard = k} := by
  convert IsComplexConstructible.sdiff (constructible_fiber_atLeast k hS) (constructible_fiber_atLeast (k + 1) hS)
    using 1
  ext x
  change (fiber S x).encard = (k : ℕ∞) ↔
    (k : ℕ∞) ≤ (fiber S x).encard ∧ ¬ ((k + 1 : ℕ) : ℕ∞) ≤ (fiber S x).encard
  cases h : (fiber S x).encard with
  | top => simp
  | coe a => simp only [Nat.cast_inj, Nat.cast_le]; omega

/-- Regard the last coordinate as a univariate indeterminate. -/
private noncomputable def lastPolynomial {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.lastCases Polynomial.X (fun i => Polynomial.C (X i))) p

private theorem eval_lastPolynomial {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ)
    (x : Fin n → ℂ) (z : ℂ) :
    ((lastPolynomial p).map (MvPolynomial.eval x)).eval z =
      MvPolynomial.eval (Fin.snoc x z) p := by
  let f := ((Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (MvPolynomial.eval x))).comp
    (eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (Fin.lastCases Polynomial.X (fun i : Fin n => Polynomial.C (X i))))
  have he : f = MvPolynomial.eval (Fin.snoc x z) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f, Polynomial.eval_map]
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [f, Polynomial.eval_map]
  exact DFunLike.congr_fun he p

/-- A degree bound for the finite side of every fiber, uniform in the parameters. -/
private theorem fiber_encard_bound {n : ℕ} {S : Set (Fin (n + 1) → ℂ)}
    (hS : IsComplexConstructible S) :
    ∃ D : ℕ, ∀ x, (fiber S x).encard ≤ (D : ℕ∞) ∨ (fiber S x)ᶜ.encard ≤ (D : ℕ∞) := by
  classical
  induction hS with
  | zeroLocus p =>
    refine ⟨(lastPolynomial p).natDegree, fun x => ?_⟩
    let q := (lastPolynomial p).map (MvPolynomial.eval x)
    have he : fiber {y | MvPolynomial.eval y p = 0} x = {z | q.IsRoot z} := by
      ext z
      exact (congrArg (· = 0) (eval_lastPolynomial p x z)).symm.to_iff
    rw [he]
    by_cases hq : q = 0
    · right
      simp [hq, Polynomial.IsRoot]
    · left
      rw [show {z | q.IsRoot z} = (q.roots.toFinset : Set ℂ) by
        ext z
        simp [Polynomial.mem_roots hq]]
      rw [Set.encard_coe_eq_coe_finsetCard]
      apply Nat.cast_le.mpr
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le))
  | compl _ ih =>
    obtain ⟨D, hD⟩ := ih
    exact ⟨D, fun x => by simpa only [fiber_compl, compl_compl] using (hD x).symm⟩
  | @inter S T _ _ ihS ihT =>
    obtain ⟨D, hD⟩ := ihS
    obtain ⟨E, hE⟩ := ihT
    refine ⟨D + E, fun x => ?_⟩
    change (fiber S x ∩ fiber T x).encard ≤ _ ∨ (fiber S x ∩ fiber T x)ᶜ.encard ≤ _
    rw [Nat.cast_add]
    rcases hD x with hd | hd
    · exact Or.inl ((Set.encard_mono Set.inter_subset_left).trans (hd.trans (le_self_add)))
    rcases hE x with he | he
    · exact Or.inl ((Set.encard_mono Set.inter_subset_right).trans (he.trans (le_add_self)))
    · exact Or.inr (by rw [Set.compl_inter]; exact (Set.encard_union_le _ _).trans (add_le_add hd he))

theorem complexPoint_bijective (n : ℕ) :
    Function.Bijective (@complexPoint n) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    rw [← Fin.append_castAdd_natAdd (f := x), ← Fin.append_castAdd_natAdd (f := y)]
    congr 1
    · exact funext fun i => congrArg (fun z : Fin n → ℂ => (z i).re) h
    · exact funext fun i => congrArg (fun z : Fin n → ℂ => (z i).im) h
  · intro z
    refine ⟨Fin.append (fun i => (z i).re) (fun i => (z i).im), ?_⟩
    funext i
    apply Complex.ext
    · exact Fin.append_left (fun i => (z i).re) (fun i => (z i).im) i
    · exact Fin.append_right (fun i => (z i).re) (fun i => (z i).im) i

private theorem realifiedFiber_eq {n : ℕ} (S : Set (Fin (n + 1) → ℂ)) (x : Fin n → ℂ) :
    realification (lastFiber S x) =
      (fun r => complexPoint r 0) ⁻¹' fiber S x := rfl

private theorem realifiedFiber_encard {n : ℕ} (S : Set (Fin (n + 1) → ℂ)) (x : Fin n → ℂ) :
    (realification (lastFiber S x)).encard = (fiber S x).encard := by
  rw [realifiedFiber_eq]
  apply Set.encard_preimage_of_bijective
  change Function.Bijective ((fun y : Fin 1 → ℂ => y 0) ∘ @complexPoint 1)
  refine Function.Bijective.comp ?_ (complexPoint_bijective 1)
  refine ⟨fun x y h => funext (fun i => ?_), fun z => ⟨fun _ => z, rfl⟩⟩
  rwa [Subsingleton.elim i 0]

private theorem realSingletonDefinable {n : ℕ} (a : Fin n → ℝ) :
    Definable (pureExpansion ℝ) {a} := by
  let E := pureExpansion ℝ
  letI := E.interpretation
  change (Set.univ : Set ℝ).Definable E.language {a}
  rw [show ({a} : Set (Fin n → ℝ)) = ⋂ i, {b | b i = a i} by
    ext b
    simp [funext_iff]]
  apply Set.definable_iInter_of_finite
  intro i
  have h := Set.Definable.singleton_of_mem E.language (a := a i) (Set.mem_univ (a i))
  simpa [Set.Definable₁, Function.comp_def] using h.preimage_comp (fun _ : Fin 1 => i)

private theorem realFiniteDefinable {n : ℕ} {A : Set (Fin n → ℝ)} (hA : A.Finite) :
    Definable (pureExpansion ℝ) A := by
  let E := pureExpansion ℝ
  letI := E.interpretation
  rw [show A = ⋃ a : A, ({a.val} : Set (Fin n → ℝ)) by ext a; simp]
  haveI := hA.to_subtype
  exact Set.definable_iUnion_of_finite (fun a : A => realSingletonDefinable a.val)

private theorem realEulerFinite {n : ℕ} {A : Set (Fin n → ℝ)} {k : ℕ}
    (hA : A.encard = k) : eulerCharacteristic A = (k : ℤ) := by
  classical
  have hfin := Set.finite_of_encard_eq_coe hA
  have hsets : A = ⋃ i ∈ hfin.toFinset, ({i} : Set (Fin n → ℝ)) := by
    ext a
    simp
  have hdis : (↑hfin.toFinset : Set (Fin n → ℝ)).PairwiseDisjoint (fun i => ({i} : Set _)) := by
    intro i _ j _ hn
    simpa using hn
  have hsum := JointGeometry.GEO13.eulerCharacteristic_biUnion
    (E := pureExpansion ℝ) (GEO13_Pure.pureIsOMinimal ℝ) hfin.toFinset (fun i => {i})
    (fun i _ => realSingletonDefinable i) hdis
  rw [← hsets] at hsum
  simpa [eulerCharacteristic_singleton,
    Nat.cast_inj.mp (hfin.encard_eq_coe_toFinset_card.symm.trans hA)] using hsum

private theorem realPlaneEuler : eulerCharacteristic (Set.univ : Set (Fin 2 → ℝ)) = 1 := by
  simp [eulerCharacteristic, eulerIndicator, eulerIntegral, unaryIntegral_const]

private theorem realEulerCofinite {A : Set (Fin 2 → ℝ)} {k : ℕ}
    (hA : Aᶜ.encard = k) : eulerCharacteristic A = 1 - (k : ℤ) := by
  let E := pureExpansion ℝ
  letI := E.interpretation
  have hd := realFiniteDefinable (Set.finite_of_encard_eq_coe hA)
  have hd' : Definable E A := by
    change (Set.univ : Set ℝ).Definable E.language A
    exact compl_compl A ▸ Set.Definable.compl hd
  have h := JointGeometry.GEO13.eulerAdditive E (GEO13_Pure.pureIsOMinimal ℝ)
    A Aᶜ hd' hd disjoint_compl_right
  rw [union_compl_self, realPlaneEuler, realEulerFinite hA] at h
  omega

private theorem line_euler_finite {n : ℕ} (S : Set (Fin (n + 1) → ℂ)) (x : Fin n → ℂ)
    {k : ℕ} (h : (fiber S x).encard = k) :
    complexEulerCharacteristic (lastFiber S x) = (k : ℤ) :=
  realEulerFinite ((realifiedFiber_encard S x).trans h)

private theorem line_euler_cofinite {n : ℕ} (S : Set (Fin (n + 1) → ℂ)) (x : Fin n → ℂ)
    {k : ℕ} (h : (fiber S x)ᶜ.encard = k) :
    complexEulerCharacteristic (lastFiber S x) = 1 - (k : ℤ) := by
  change eulerCharacteristic (realification (lastFiber S x)) = _
  apply realEulerCofinite
  change (realification (lastFiber Sᶜ x)).encard = _
  exact (realifiedFiber_encard Sᶜ x).trans h

private theorem sum_fiberLevel {n D : ℕ} (S : Set (Fin (n + 1) → ℂ)) (x : Fin n → ℂ)
    (c : Fin (D + 1) → ℤ) (i : Fin (D + 1))
    (hi : (fiber S x).encard = (i.val : ℕ∞)) :
    (∑ j, c j * eulerIndicator {y | (fiber S y).encard = (j.val : ℕ∞)} x) = c i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [eulerIndicator, hi]
  · intro j _ hji
    have hne : (i.val : ℕ∞) ≠ (j.val : ℕ∞) := by
      simpa using (fun h : i.val = j.val => hji (Fin.ext h).symm)
    simp [eulerIndicator, hi, hne]
  · simp

private theorem sum_fiberLevel_infinite {n D : ℕ} (S : Set (Fin (n + 1) → ℂ)) (x : Fin n → ℂ)
    (c : Fin (D + 1) → ℤ) (hi : (fiber S x).Infinite) :
    (∑ j, c j * eulerIndicator {y | (fiber S y).encard = (j.val : ℕ∞)} x) = 0 := by
  classical
  simp [eulerIndicator, hi.encard_eq]

/-- The finite levels of the fiber and its complement give the terms of the Euler sum. -/
theorem lastFiberEulerConstructible : LastFiberEulerConstructible := by
  classical
  intro n S hS
  obtain ⟨D, hD⟩ := fiber_encard_bound hS
  let P (i : Fin (D + 1)) : Set (Fin n → ℂ) := {x | (fiber S x).encard = (i.val : ℕ∞)}
  let Q (i : Fin (D + 1)) : Set (Fin n → ℂ) := {x | (fiber Sᶜ x).encard = (i.val : ℕ∞)}
  let a (i : Fin (D + 1)) : ℤ := i.val
  let b (i : Fin (D + 1)) : ℤ := 1 - (i.val : ℤ)
  refine ⟨(D + 1) + (D + 1), Fin.addCases P Q, Fin.addCases a b, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.addCases_left] using constructible_fiber_exact j.val hS
    · intro j
      simpa only [Fin.addCases_right] using constructible_fiber_exact j.val hS.compl
  · intro x
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rcases hD x with h | h
    · have hf := Set.finite_of_encard_le_coe h
      obtain ⟨k, hk, hkD⟩ := Set.encard_le_coe_iff.mp h |>.2
      let i : Fin (D + 1) := ⟨k, Nat.lt_succ_of_le hkD⟩
      change (fiber S x).encard = (i.val : ℕ∞) at hk
      rw [sum_fiberLevel S x a i hk,
        sum_fiberLevel_infinite Sᶜ x b (by simpa only [fiber_compl] using hf.infinite_compl),
        add_zero]
      exact line_euler_finite S x hk
    · have hf := Set.finite_of_encard_le_coe h
      obtain ⟨k, hk, hkD⟩ := Set.encard_le_coe_iff.mp h |>.2
      let i : Fin (D + 1) := ⟨k, Nat.lt_succ_of_le hkD⟩
      change (fiber S x)ᶜ.encard = (i.val : ℕ∞) at hk
      rw [sum_fiberLevel Sᶜ x b i (by simpa only [fiber_compl] using hk),
        sum_fiberLevel_infinite S x a (by simpa only [compl_compl] using hf.infinite_compl),
        zero_add]
      exact line_euler_cofinite S x hk

end JointGeometry.GEO13_ComplexEuler
