import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMRing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RPInfinite
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Partitions
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.MvPolynomial.Basic
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Transgression
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressiveBasis
noncomputable section

open CategoryTheory Opposite
open scoped BigOperators DirectSum
open Specs.JointGeometry.GEO13
open JointGeometry.Spectra.Specs
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups Represents IsSuspensionComparison loopAdjoint)
open JointGeometry.Homology.Specs
open JointGeometry.SpaceCofibers.Specs (HasBasedInverse pullback)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.TransgressiveBasis.Specs (Cohomology Grade Total)
open JointGeometry.Transgression.Specs (ordinaryToReduced)
open private admissible_nil admissible_cons from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Partitions

namespace JointGeometry.EMRing

open JointGeometry.EMRing.Specs

private theorem admissibleTail {j : ℕ} {I : List ℕ} (h : isAdmissible (j :: I)) :
    isAdmissible I :=
  ⟨fun a ha => h.1 a (List.mem_cons_of_mem _ ha), fun k => h.2 (k+1)⟩

private theorem sum_le_twice_head (I : List ℕ) (h : isAdmissible I) :
    I.sum ≤ 2 * paddedEntry I 0 := by
  induction I with
  | nil => simp [paddedEntry]
  | cons j I ih =>
    have ht := ih (admissibleTail h)
    have hj : 2 * paddedEntry I 0 ≤ j := h.2 0
    change j + I.sum ≤ 2 * j
    omega

private theorem excess_cons {j : ℕ} {I : List ℕ} (h : isAdmissible (j :: I)) :
    excess ⟨j :: I, h⟩ + I.sum = j := by
  have hw := sum_le_twice_head I (admissibleTail h)
  have hj : 2 * paddedEntry I 0 ≤ j := h.2 0
  change j - I.sum + I.sum = j
  omega

private theorem twice_head_le {n : ℕ} (I : AdmissibleSequence) (h : excess I ≤ n) :
    2 * paddedEntry I.val 0 ≤ n + weight I := by
  obtain ⟨I, hI⟩ := I
  cases I with
  | nil => simp [paddedEntry, weight]
  | cons j I =>
    have he := excess_cons hI
    change 2 * j ≤ n + (j + I.sum)
    omega

private theorem excess_tail_le {j : ℕ} {I : List ℕ} (h : isAdmissible (j :: I)) :
    excess ⟨I, admissibleTail h⟩ ≤ excess ⟨j :: I, h⟩ := by
  cases I with
  | nil => exact Nat.zero_le _
  | cons k I =>
    have h₁ := excess_cons h
    have h₂ := excess_cons (admissibleTail h)
    have h₃ : 2 * k ≤ j := h.2 0
    change _ + (k + I.sum) = j at h₁
    omega

private def prepend (n : ℕ) (hn : 0 < n) (I : Generators (n+1)) :
    Generators (n+1) :=
  ⟨⟨(n + weight I.val) :: I.val.val,
    admissible_cons (by omega) I.val.property
      (twice_head_le I.val (by have := I.property; omega))⟩,
    by change n + weight I.val - weight I.val < n + 1; omega⟩

private theorem excess_prepend (n : ℕ) (hn : 0 < n) (I : Generators (n+1)) :
    excess (prepend n hn I).val = n := by
  change n + weight I.val - weight I.val = n
  omega

private theorem prepend_injective (n : ℕ) (hn : 0 < n) : Function.Injective (prepend n hn) := by
  intro I J h
  apply Subtype.ext
  apply Subtype.ext
  exact (List.cons.inj (congrArg (fun t : Generators (n+1) => t.val.val) h)).2

private def powerIndex (n : ℕ) (hn : 0 < n) : Generators n × ℕ → Generators (n+1) :=
  fun (I, k) => (prepend n hn)^[k] ⟨I.val, Nat.lt_succ_of_lt I.property⟩

private theorem powerIndex_zero (n : ℕ) (hn : 0 < n) (I : Generators n) :
    powerIndex n hn (I, 0) = ⟨I.val, Nat.lt_succ_of_lt I.property⟩ := rfl

private theorem powerIndex_succ (n : ℕ) (hn : 0 < n) (I : Generators n) (k : ℕ) :
    powerIndex n hn (I, k+1) = prepend n hn (powerIndex n hn (I, k)) := by
  simp only [powerIndex, Function.iterate_succ_apply']

private theorem powerIndex_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (powerIndex n hn) := by
  rintro ⟨I, k⟩ ⟨J, l⟩ h
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact Prod.ext (Subtype.ext (congrArg (fun t : Generators (n+1) => t.val) h)) rfl
    | succ l =>
      rw [powerIndex_succ] at h
      have he := congrArg (fun t : Generators (n+1) => excess t.val) h
      rw [excess_prepend] at he
      exact (I.property.ne he).elim
  | succ k ih =>
    rw [powerIndex_succ] at h
    cases l with
    | zero =>
      have he := congrArg (fun t : Generators (n+1) => excess t.val) h
      rw [excess_prepend] at he
      exact (J.property.ne he.symm).elim
    | succ l =>
      rw [powerIndex_succ] at h
      have he := ih l (prepend_injective n hn h)
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      subst J
      subst l
      rfl

private theorem powerIndex_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (powerIndex n hn) := by
  rintro ⟨⟨I, hI⟩, he⟩
  induction I with
  | nil =>
    have h : excess ⟨[], hI⟩ < n := hn
    exact ⟨(⟨⟨[], hI⟩, h⟩, 0), rfl⟩
  | cons j I ih =>
    by_cases h : excess ⟨j :: I, hI⟩ < n
    · exact ⟨(⟨⟨j :: I, hI⟩, h⟩, 0), rfl⟩
    · have ht := excess_tail_le hI
      obtain ⟨⟨J, k⟩, hk⟩ := ih (admissibleTail hI) (ht.trans_lt he)
      refine ⟨(J, k+1), ?_⟩
      rw [powerIndex_succ, hk]
      apply Subtype.ext
      apply Subtype.ext
      have hj := excess_cons hI
      change (n + I.sum) :: I = j :: I
      congr 1
      omega

private def powerIndexEquiv (n : ℕ) (hn : 0 < n) : Generators n × ℕ ≃ Generators (n+1) :=
  Equiv.ofBijective _ ⟨powerIndex_injective n hn, powerIndex_surjective n hn⟩

private theorem positiveList_length_le_sum (I : List ℕ) (h : ∀ x ∈ I, 0 < x) :
    I.length ≤ I.sum := by
  induction I with
  | nil => simp
  | cons j I ih =>
    have hj := h j (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem finiteGenerators (n q : ℕ) :
    Set.Finite {I : Generators n | n + weight I.val = q} := by
  let cap (I : List ℕ) : List (Fin (q+1)) := I.map fun i => ⟨min i q, by omega⟩
  have uncapped (I : Generators n) (hI : n + weight I.val = q) :
      (cap I.val.val).map Fin.val = I.val.val := by
    simp only [cap, List.map_map]
    trans I.val.val.map id
    swap
    · exact List.map_id _
    apply List.map_congr_left
    intro x hx
    have hle := List.le_sum_of_mem hx
    change n + I.val.val.sum = q at hI
    dsimp
    omega
  apply Set.Finite.of_finite_image (f := fun I : Generators n => cap I.val.val) _
  · intro I hI J hJ h
    apply Subtype.ext
    apply Subtype.ext
    simpa only [uncapped I hI, uncapped J hJ] using congrArg (List.map Fin.val) h
  · apply (List.finite_length_le (Fin (q+1)) q).subset
    rintro _ ⟨I, hI, rfl⟩
    have hle : I.val.val.sum ≤ q := by
      change n + I.val.val.sum = q at hI
      omega
    simpa [cap] using (positiveList_length_le_sum I.val.val I.val.property.1).trans hle


private def binaryExponent {ι : Type*} (s : Finset (ι × ℕ)) : ι →₀ ℕ :=
  ∑ p ∈ s, Finsupp.single p.1 (2 ^ p.2)

private def bitFiber {ι : Type*} (s : Finset (ι × ℕ)) (i : ι) : Finset ℕ := by
  classical
  exact (s.filter fun p => p.1 = i).image Prod.snd

private theorem mem_bitFiber {ι : Type*} (s : Finset (ι × ℕ)) (i : ι) (k : ℕ) :
    k ∈ bitFiber s i ↔ (i, k) ∈ s := by
  classical
  simp only [bitFiber, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨j, l⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨(i, k), ⟨h, rfl⟩, rfl⟩

private theorem binaryExponent_apply {ι : Type*} (s : Finset (ι × ℕ)) (i : ι) :
    binaryExponent s i = (Finset.equivBitIndices.symm (bitFiber s i)) := by
  classical
  rw [Finset.equivBitIndices_symm_apply, binaryExponent, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  unfold bitFiber
  rw [Finset.sum_image]
  intro p hp q hq h
  exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h

private theorem binaryExponent_bijective (ι : Type*) :
    Function.Bijective (binaryExponent (ι := ι)) := by
  classical
  constructor
  · intro s t h
    ext p
    obtain ⟨i, k⟩ := p
    rw [← mem_bitFiber, ← mem_bitFiber]
    apply Iff.of_eq
    apply congrArg (fun t : Finset ℕ => k ∈ t)
    exact Finset.equivBitIndices.symm.injective
      (by simpa only [binaryExponent_apply] using congrArg (fun d : ι →₀ ℕ => d i) h)
  · intro d
    let s := d.support.biUnion fun i => (Finset.equivBitIndices (d i)).image (i, ·)
    refine ⟨s, ?_⟩
    ext i
    rw [binaryExponent_apply, ← Finset.equivBitIndices.symm_apply_apply (d i)]
    congr 1
    ext k
    rw [mem_bitFiber]
    constructor
    · intro h
      rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨l, hl, he⟩
      cases Prod.mk.inj he with
      | intro hi hk => simpa [hi, hk] using hl
    · intro h
      refine Finset.mem_biUnion.mpr ⟨i, Finsupp.mem_support_iff.mpr ?_, ?_⟩
      · intro hi
        simp [hi, Finset.equivBitIndices_apply] at h
      · exact Finset.mem_image.mpr ⟨k, h, rfl⟩

private theorem monomial_binaryExponent {ι : Type*} (s : Finset (ι × ℕ)) :
    MvPolynomial.monomial (binaryExponent s) (1 : F₂) =
      (s.toList.map fun p => (MvPolynomial.X p.1 : MvPolynomial ι F₂) ^ (2 ^ p.2)).prod := by
  classical
  rw [Finset.prod_map_toList]
  simpa only [binaryExponent, MvPolynomial.X_pow_eq_monomial] using
    (MvPolynomial.monomial_sum_one (R := F₂) s (fun p => Finsupp.single p.1 (2 ^ p.2)))

private theorem squarefreeBasis {ι κ : Type} {X : TopCat.{0}} (d : κ → ℕ)
    (x : ∀ i, Cohomology X (d i)) (idx : ι × ℕ ≃ κ)
    (e : MvPolynomial ι F₂ ≃ₐ[F₂] Total X)
    (h : ∀ i k, DirectSum.of (Grade X) (d (idx (i, k))) (x (idx (i, k))) =
      e (MvPolynomial.X i) ^ (2 ^ k)) :
    ∃ b : Module.Basis (Finset κ) F₂ (Total X),
      ∀ s, b s = TransgressiveBasis.Specs.squarefreeProduct d x s := by
  classical
  let p := (Equiv.finsetCongr idx.symm).trans
    (Equiv.ofBijective binaryExponent (binaryExponent_bijective ι))
  refine ⟨((MvPolynomial.basisMonomials ι F₂).map e.toLinearEquiv).reindex p.symm, ?_⟩
  intro s
  have hs :
      (s.toList.map (fun i => idx.symm i)).Perm ((s.map idx.symm.toEmbedding).toList) := by
    apply (List.perm_ext_iff_of_nodup (s.nodup_toList.map idx.symm.injective)
      (Finset.nodup_toList _)).mpr
    simp only [Finset.mem_toList, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
    exact fun _ => trivial
  have hp :
      ((s.toList.map (fun i => idx.symm i)).map
        fun t => (MvPolynomial.X t.1 : MvPolynomial ι F₂) ^ (2 ^ t.2)).prod =
      (((s.map idx.symm.toEmbedding).toList).map
        fun t => (MvPolynomial.X t.1 : MvPolynomial ι F₂) ^ (2 ^ t.2)).prod :=
    (hs.map _).prod_eq
  simp only [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply,
    MvPolynomial.coe_basisMonomials, AlgEquiv.toLinearEquiv_apply, p, Equiv.trans_apply]
  change e (MvPolynomial.monomial (binaryExponent (s.map idx.symm.toEmbedding)) 1) = _
  rw [monomial_binaryExponent, ← hp, List.map_map, map_list_prod]
  unfold TransgressiveBasis.Specs.squarefreeProduct
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  have ht := h (idx.symm t).1 (idx.symm t).2
  rw [Prod.mk.eta, idx.apply_symm_apply] at ht
  simpa only [Function.comp_apply, map_pow] using ht.symm


private theorem of_cast {X : TopCat.{u}} {p q : ℕ} (h : p = q) (a : Cohomology X p) :
    DirectSum.of (Grade X) q (cast (congrArg (fun k : ℕ => (Grade X k : Type u)) h) a) =
      DirectSum.of (Grade X) p a := by
  subst q
  rfl

private theorem generator_prepend {X : TopCat.{u}} (n : ℕ) (hn : 0 < n)
    (T : ∀ j, Operation.{u} j) (A : AbsoluteFamily.{u}) (R : RelativeFamily.{u})
    (U : ReducedFamily.{u}) (hA : Laws T A R U) (a : Cohomology X n) (I : Generators (n+1)) :
    generator A a (prepend n hn I).val = generator A a I.val ^ 2 := by
  classical
  let d := n + weight I.val
  let x : Cohomology X d := iteratedSquare A X n a I.val.val
  have hd : d + d = n + weight (prepend n hn I).val := by
    change (n + weight I.val) + (n + weight I.val) = n + (n + weight I.val + weight I.val)
    omega
  change DirectSum.of (Grade X) _ (cast (congrArg (fun k : ℕ => (Grade X k : Type u)) hd)
    (A X d d x)) = (DirectSum.of (Grade X) d x) ^ 2
  rw [of_cast hd, pow_two, DirectSum.of_mul_of]
  apply congrArg (DirectSum.of (Grade X) (d+d))
  exact (hA.absolute_top X d x).trans
    ((CohomologyRing.Specs.naturalRing.ring X).product_eq d d x x).symm

private theorem generator_powerIndex {X : TopCat.{u}} (n : ℕ) (hn : 0 < n)
    (T : ∀ j, Operation.{u} j) (A : AbsoluteFamily.{u}) (R : RelativeFamily.{u})
    (U : ReducedFamily.{u}) (hA : Laws T A R U) (a : Cohomology X n) (I : Generators n)
    (k : ℕ) :
    generator A a (powerIndex n hn (I, k)).val = generator A a I.val ^ (2 ^ k) := by
  induction k with
  | zero => simp [powerIndex_zero]
  | succ k ih =>
    rw [powerIndex_succ, generator_prepend n hn T A R U hA, ih, ← pow_mul, pow_succ]

private theorem finiteDimensionalOfSquarefreeBasis {ι : Type u} {X : TopCat.{u}} (d : ι → ℕ)
    (x : ∀ i, Cohomology X (d i)) (hd : ∀ q, Set.Finite {i | d i = q})
    (b : Module.Basis (Finset ι) F₂ (Total X))
    (hb : ∀ s, b s = TransgressiveBasis.Specs.squarefreeProduct d x s)
    (q : ℕ) : FiniteDimensional F₂ (Cohomology X q) := by
  classical
  have hs (l : List ι) : ∃ z : Grade X (l.map d).sum,
      (l.map (fun i => DirectSum.of (Grade X) (d i) (x i))).prod =
        DirectSum.of (Grade X) (l.map d).sum z := by
    induction l with
    | nil => exact ⟨GradedMonoid.GOne.one, DirectSum.one_def _⟩
    | cons i l ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨GradedMonoid.GMul.mul (x i) z, by
        calc
          _ = DirectSum.of (Grade X) (d i) (x i) *
              (l.map (fun i => DirectSum.of (Grade X) (d i) (x i))).prod := rfl
          _ = _ := by rw [hz, DirectSum.of_mul_of]; rfl⟩
  have hf : Set.Finite {i | d i ≤ q} := by
    apply ((Finset.range (q+1)).finite_toSet.biUnion (fun j _ => hd j)).subset
    intro i hi
    exact Set.mem_iUnion₂.mpr ⟨d i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  let c := DirectSum.component F₂ ℕ (Grade X) q
  let valid := hf.toFinset.powerset
  let V := Submodule.span F₂ ((↑(valid.image fun s => c (b s))) : Set (Cohomology X q))
  have hzero (s : Finset ι) (hn : s ∉ valid) : c (b s) = 0 := by
    have hne : q ≠ (s.toList.map d).sum := by
      intro he
      apply hn
      apply Finset.mem_powerset.mpr
      intro i hi
      apply hf.mem_toFinset.mpr
      rw [he]
      change d i ≤ _
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
    obtain ⟨z, hz⟩ := hs s.toList
    rw [hb, TransgressiveBasis.Specs.squarefreeProduct, hz]
    change c (DirectSum.lof F₂ ℕ (Grade X) _ z) = _
    exact (DirectSum.component.of F₂ q _ z).trans (dite_eq_right hne.symm)
  have hspan : V = ⊤ := by
    apply top_unique
    intro a _
    have h := b.linearCombination_repr (DirectSum.of (Grade X) q a)
    have hc := congrArg c h
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hc
    change _ = c (DirectSum.of (Grade X) q a) at hc
    change _ = c (DirectSum.lof F₂ ℕ (Grade X) q a) at hc
    rw [show c (DirectSum.lof F₂ ℕ (Grade X) q a) = a from DirectSum.component.lof_self ..] at hc
    rw [← hc]
    apply Submodule.sum_mem
    intro s _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases h : s ∈ valid
    · exact Submodule.subset_span (Finset.mem_image.mpr ⟨s, h, rfl⟩)
    · exact hzero s h ▸ V.zero_mem
  apply Module.Finite.of_fg_top
  exact ⟨valid.image (fun s => c (b s)), hspan⟩


private theorem zeroExcess_nil (I : AdmissibleSequence) (h : excess I = 0) : I.val = [] := by
  obtain ⟨I, hI⟩ := I
  induction I with
  | nil => rfl
  | cons j I ih =>
    have ht := excess_tail_le hI
    have hz := ih (admissibleTail hI) (Nat.eq_zero_of_le_zero (ht.trans_eq h))
    change I = [] at hz
    subst I
    have hj := excess_cons hI
    have hp := hI.1 j (by simp)
    simp only [List.sum_nil, Nat.add_zero] at hj
    omega

private instance : Unique (Generators 1) where
  default := ⟨⟨[], admissible_nil⟩, by decide⟩
  uniq I := Subtype.ext (Subtype.ext (zeroExcess_nil I.val (by have := I.property; omega)))

private theorem ordinaryToReduced_rp (X : TopCat.{0}) :
    RPInfinite.Specs.toReduced X = ordinaryToReduced X 1 := by
  have h : P202.Homology.CellularDegrees.PositiveComparison.reducedToOrdinary F₂ F₂ X =
      P202.AlexanderDuality.forgetAugmentation F₂ X := by
    ext i
    cases i <;> rfl
  unfold RPInfinite.Specs.toReduced
  rw [h]
  rfl

private theorem firstPresentation (K : BasedCW.{0}) (a : reducedHC F₂ K.space 1)
    (hK : HasHomotopyGroups 1 K) (hr : Represents 1 K a) (A : AbsoluteFamily.{0}) :
    ∃ (u : Cohomology K.space 1) (e : MvPolynomial (Generators 1) F₂ ≃ₐ[F₂] Total K.space),
      ordinaryToReduced K.space 1 u = a ∧
      ∀ I, e (MvPolynomial.X I) = generator A u I.val := by
  obtain ⟨u, e, hu, he⟩ := RPInfinite.fundamentalPresentation K a hK hr
  refine ⟨u, (MvPolynomial.uniqueAlgEquiv F₂ (Generators 1)).trans e, ?_, ?_⟩
  · rwa [ordinaryToReduced_rp] at hu
  · intro I
    rw [Unique.eq_default I]
    have h₁ := he 1
    rw [pow_one] at h₁
    change e (MvPolynomial.eval₂ Polynomial.C (fun _ : Generators 1 => Polynomial.X)
      (MvPolynomial.X default)) = _
    rw [MvPolynomial.eval₂_X, h₁]
    -- The degree-one cup power is the class itself.
    rw [P202.Cohomology.RealProjectiveRing.cupPower_one]
    rfl

open private homotopyEquiv_pullback from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RPInfinite

private def pullbackEquiv {X Y : BasedSpace.{0}} (f : BasedMap X Y) (hf : HasBasedInverse f) :
    Total Y.space ≃ₐ[F₂] Total X.space := by
  classical
  let N := CohomologyRing.Specs.naturalRing.{0}
  let g := TopCat.ofHom f.hom
  let e (k : ℕ) : Grade Y.space k ≃ₗ[F₂] Grade X.space k :=
    LinearEquiv.ofBijective ((cohomologyFunctor F₂ k).map g.op).hom
      (homotopyEquiv_pullback f hf k)
  let E := DirectSum.congrLinearEquiv (e)
  let pb : Total Y.space →ₐ[F₂] Total X.space := N.pullback g
  refine AlgEquiv.ofBijective pb ?_
  have h : pb.toLinearMap = E.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change pb (DirectSum.of (Grade Y.space) i x) = E (DirectSum.of (Grade Y.space) i x)
    rw [show E (DirectSum.of (Grade Y.space) i x) = DirectSum.of (Grade X.space) i (e i x) from
      DirectSum.lmap_lof (fun k => (e k).toLinearMap) i x]
    exact N.pullback_homogeneous g i x
  rw [show (pb : Total Y.space → Total X.space) = E from
    congrArg (fun L : Total Y.space →ₗ[F₂] Total X.space => (L : _ → _)) h]
  exact E.bijective

private theorem pullbackEquiv_of {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    (hf : HasBasedInverse f) (k : ℕ) (a : Cohomology Y.space k) :
    pullbackEquiv f hf (DirectSum.of (Grade Y.space) k a) =
      DirectSum.of (Grade X.space) k ((cohomologyFunctor F₂ k).map (TopCat.ofHom f.hom).op a) :=
  CohomologyRing.Specs.naturalRing.pullback_homogeneous _ _ _

private theorem iteratedSquare_natural {X Y : TopCat.{u}} (f : X ⟶ Y)
    (T : ∀ j, Operation.{u} j) (A : AbsoluteFamily.{u}) (R : RelativeFamily.{u})
    (U : ReducedFamily.{u}) (hA : Laws T A R U) (n : ℕ) (a : Cohomology Y n) (I : List ℕ) :
    (cohomologyFunctor F₂ ((n + I.sum : ℕ) : ℤ)).map f.op (iteratedSquare A Y n a I) =
      iteratedSquare A X n ((cohomologyFunctor F₂ n).map f.op a) I := by
  induction I with
  | nil => rfl
  | cons j I ih =>
    simp only [iteratedSquare]
    let p := n + I.sum
    let q := n + (j :: I).sum
    have hpq : p + j = q := by dsimp [p, q]; simp [Nat.add_left_comm, Nat.add_comm]
    have commCast (a' : Cohomology Y (p+j)) :
        (cohomologyFunctor F₂ (q : ℤ)).map f.op
              (cast (congrArg (fun k : ℕ => (Cohomology Y k : Type u)) hpq) a') =
          cast (congrArg (fun k : ℕ => (Cohomology X k : Type u)) hpq)
            ((cohomologyFunctor F₂ ((p+j : ℕ) : ℤ)).map f.op a') := by
      generalize hp : p+j = m at hpq a' ⊢
      cases hpq
      rfl
    rw [commCast, ← hA.absolute_natural f, ih]

private theorem pairIdentity_toPairTransgression (B : BasedCW.{u}) (d : ℕ)
    (x : Cohomology (PathLayers.Specs.fiber B) d) (y : Cohomology B.space (d+1))
    (h : Transgression.Specs.PairIdentity B d x (cast
      (congrArg (fun k : ℤ => (HC F₂ B.space k : Type u)) (Int.natCast_succ d)) y)) :
    TransgressiveBasis.Specs.PairTransgression B d x y := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  have hab :
      (cohomologyFunctor F₂ (d : ℤ)).map (TransgressiveBasis.Specs.toLoop B).op x = a := by
    rw [← ha]
    change ((cohomologyFunctor F₂ (d : ℤ)).map (Transgression.Specs.loopToSubspace B).op ≫
      (cohomologyFunctor F₂ (d : ℤ)).map (TransgressiveBasis.Specs.toLoop B).op) a = a
    rw [← Functor.map_comp, ← op_comp]
    have he : TransgressiveBasis.Specs.toLoop B ≫ Transgression.Specs.loopToSubspace B =
        𝟙 (Transgression.Specs.pathPair B).sub := by
      ext p
      rfl
    let C := cohomologyFunctor F₂ (d : ℤ)
    have hmap : C.map (TransgressiveBasis.Specs.toLoop B ≫ Transgression.Specs.loopToSubspace B).op =
        𝟙 (C.obj (op (Transgression.Specs.pathPair B).sub)) :=
      (congrArg (fun f : (Transgression.Specs.pathPair B).sub ⟶
        (Transgression.Specs.pathPair B).sub => C.map f.op) he).trans (C.map_id _)
    exact congrArg (fun g => g a) hmap
  let P (k : ℤ) (hk : k = (d : ℤ)+1) (z : HC F₂ B.space k) : Prop :=
    ∃ b : HCR F₂ (Transgression.Specs.basePair B) k,
      Transgression.Specs.pairToAbsolute (Transgression.Specs.basePair B) k b = z ∧
      (relativeCohomologyFunctor F₂ k).map (Transgression.Specs.endpointPair B).op b =
        P202Specs.ChainLES.connecting
          (P202.CohomologyPairs.short_exact F₂ F₂ (Transgression.Specs.pathPair B))
          (d : ℤ) k (by rw [hk]; simp) a
  have transport (k : ℤ) (hk : k = (d : ℤ)+1) (z : HC F₂ B.space k) :
      P _ rfl (cast (congrArg (fun k : ℤ => (HC F₂ B.space k : Type u)) hk) z) → P k hk z := by
    subst k
    exact id
  have hh := transport _ (Int.natCast_succ d) y ⟨b, hb, hc⟩
  unfold TransgressiveBasis.Specs.PairTransgression
  rw [hab]
  exact hh

private theorem squarePair_iterated (A : AbsoluteFamily.{u}) (B : BasedCW.{u}) (n : ℕ)
    (x : Cohomology (PathLayers.Specs.fiber B) n) (y : Cohomology B.space (n+1)) (I : List ℕ) :
    let H := fun k : ℤ => (HC F₂ B.space k : Type u)
    let liftClass (d : ℕ) (a : Cohomology B.space (d+1)) :=
      cast (congrArg H (Int.natCast_succ d)) a
    let a := iteratedSquare A (PathLayers.Specs.fiber B) n x I
    let b := cast (congrArg (fun k : ℕ => (Cohomology B.space k : Type u))
      (show n+1+I.sum = n+I.sum+1 by omega)) (iteratedSquare A B.space (n+1) y I)
    Transgression.Specs.SquarePair A B x (liftClass n y) I (n+I.sum) a (liftClass _ b) := by
  dsimp only
  induction I with
  | nil => exact Transgression.Specs.SquarePair.start
  | cons j I ih =>
    have h := ih.sq j
    simp only [iteratedSquare]
    convert h using 1
    · simp only [List.sum_cons]; omega
    · exact cast_heq _ _
    · simp only [cast_cast]
      have sqCast (p q : ℕ) (e : p = q) (z : Cohomology B.space p) :
          HEq (A B.space p j z)
            (A B.space q j (cast (congrArg (fun k : ℕ => (Cohomology B.space k : Type u)) e) z)) := by
        subst q
        rfl
      exact (cast_heq _ _).trans ((sqCast _ _ (by omega) _).trans (cast_heq _ _).symm)


private theorem squarefreeBasisOfPresentation {X : TopCat.{0}} {n : ℕ} (hn : 0 < n)
    (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0}) (R : RelativeFamily.{0})
    (U : ReducedFamily.{0}) (hA : Laws T A R U) (a : Cohomology X n)
    (e : MvPolynomial (Generators n) F₂ ≃ₐ[F₂] Total X)
    (he : ∀ I, e (MvPolynomial.X I) = generator A a I.val) :
    ∃ b : Module.Basis (Finset (Generators (n+1))) F₂ (Total X),
      ∀ s, b s = TransgressiveBasis.Specs.squarefreeProduct
        (fun I : Generators (n+1) => n + weight I.val)
        (fun I => iteratedSquare A X n a I.val.val) s := by
  apply squarefreeBasis _ _ (powerIndexEquiv n hn) e
  intro I k
  change generator A a (powerIndex n hn (I, k)).val = _
  rw [generator_powerIndex n hn T A R U hA, he]

/-- The presentation in every positive degree, conditional on the relative
transgression calculation and the polynomial comparison for the path fibration. -/
theorem polynomialPresentation_conditional
    (pairIdentity : Transgression.Specs.Expected.pairIdentity.{0})
    (polynomialGenerators : TransgressiveBasis.Specs.Expected.polynomialGenerators.{0}) :
    Specs.Expected.polynomialPresentation := by
  classical
  intro K ι f s hK hr hs hf T A R U hT hAW hA n hn
  refine ⟨finiteGenerators n, ?_⟩
  have presentation : ∀ m : ℕ, 1 ≤ m →
      ∃ (a : Cohomology (K m).space m)
        (e : MvPolynomial (Generators m) F₂ ≃ₐ[F₂] Total (K m).space),
        ordinaryToReduced (K m).space (m : ℤ) a = ι m ∧
        ∀ I, e (MvPolynomial.X I) = generator A a I.val := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm₀ : m = 0
      · subst m
        exact firstPresentation (K 1) (ι 1) (hK 1) (hr 1) A
      have hm : 1 ≤ m := by omega
      obtain ⟨a, e, ha, he⟩ := ih hm
      let g := loopAdjoint (f m)
      let P := pullbackEquiv g (hf m).1
      obtain ⟨x, hx⟩ := (homotopyEquiv_pullback g (hf m).1 m).surjective a
      let Y := (K (m+1)).space
      let red := P202.AlexanderDuality.positiveReducedCohomologyIso F₂ Y (m+1) (by omega)
      let y : Cohomology Y (m+1) := red.inv (ι (m+1))
      have hy : ordinaryToReduced Y ((m+1 : ℕ) : ℤ) y = ι (m+1) := by
        exact Iso.inv_hom_id_apply red _
      let H : ℤ → Type := fun k => HC F₂ Y k
      let shift (d : ℕ) (z : Cohomology Y (d+1)) :=
        cast (congrArg H (Int.natCast_succ d)) z
      have hy' : ordinaryToReduced Y ((m : ℤ)+1) (shift m y) = ι (m+1) := by
        exact hy
      let d (I : Generators (m+1)) := m + weight I.val
      let xs (I : Generators (m+1)) : Cohomology (PathLayers.Specs.fiber (K (m+1))) (d I) :=
        iteratedSquare A _ m x I.val.val
      let ys (I : Generators (m+1)) : Cohomology Y (d I+1) :=
        cast (congrArg (fun k : ℕ => (Cohomology Y k : Type))
          (show m+1+weight I.val = d I+1 by dsimp [d]; omega))
          (iteratedSquare A Y (m+1) y I.val.val)
      have hgen (I : Generators m) :
          (e.trans P.symm) (MvPolynomial.X I) =
            generator A (X := PathLayers.Specs.fiber (K (m+1))) x I.val := by
        apply P.injective
        change P (P.symm (e (MvPolynomial.X I))) = P _
        rw [AlgEquiv.apply_symm_apply, he]
        unfold generator
        erw [pullbackEquiv_of, iteratedSquare_natural _ T A R U hA, hx]
        rfl
      obtain ⟨b, hb⟩ := squarefreeBasisOfPresentation hm T A R U hA x (e.trans P.symm) hgen
      have hd (I : Generators (m+1)) : 0 < d I := by dsimp [d]; omega
      have hfinite (q : ℕ) : Set.Finite {I : Generators (m+1) | d I = q} := by
        apply (finiteGenerators (m+1) (q+1)).subset
        intro I h
        change m + weight I.val = q at h
        change m+1 + weight I.val = q+1
        omega
      have hpair (I : Generators (m+1)) :
          TransgressiveBasis.Specs.PairTransgression (K (m+1)) (d I) (xs I) (ys I) := by
        apply pairIdentity_toPairTransgression
        apply pairIdentity m hm (K m) (K (m+1)) (s (K m) m) (f m)
          a x (shift m y) (hK m) (hK (m+1)) (hs (K m) m) (hf m).1 hx
        · rw [hy', ha]
          exact (hf m).2
        · exact hT
        · exact hAW
        · exact hA
        · exact squarePair_iterated A (K (m+1)) m x y I.val.val
      obtain ⟨e', he'⟩ := polynomialGenerators m hm (K (m+1)) (hK (m+1))
        _ d xs ys hd hfinite ⟨b, hb⟩ hpair
      refine ⟨y, e', hy, fun I => (he' I).trans ?_⟩
      exact of_cast (show m+1+weight I.val = d I+1 by dsimp [d]; omega) _
  obtain ⟨a, e, ha, he⟩ := presentation n hn
  obtain ⟨b, hb⟩ := squarefreeBasisOfPresentation hn T A R U hA a e he
  refine ⟨fun q => ?_, a, e, ha, he⟩
  exact finiteDimensionalOfSquarefreeBasis _ _ (fun k =>
    (finiteGenerators (n+1) (k+1)).subset (fun I h => by
      change n + weight I.val = k at h
      change n+1 + weight I.val = k+1
      omega)) b hb q

end JointGeometry.EMRing

theorem _root_.«JointGeometry».«EMRing».«polynomialPresentation» : _root_.«JointGeometry».«EMRing».«Specs».«Expected».«polynomialPresentation» :=
  @_root_.«JointGeometry».«EMRing».«polynomialPresentation_conditional» (@_root_.«JointGeometry».«Transgression».«pairIdentity».{0}) (@_root_.«JointGeometry».«TransgressiveBasis».«polynomialGenerators».{0})
