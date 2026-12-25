import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_01
import Mathlib.RingTheory.MvPolynomial.Ideal
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.StandardTerms

open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ModuleDivision
open Specs.JointGeometry.GEO02.StandardTerms

open private shift_divisor coefficient_single support_sub from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide

noncomputable section

universe u

variable {k : Type*} [Field k] {n r s : ℕ}

theorem division : divisionType.{u} :=
  ⟨ModuleDivision.divisionTerminates, ModuleDivision.divisionCorrect⟩

theorem memHeadSpan : memHeadSpanType := by
  intro k _ n r s H t
  classical
  constructor
  · intro ht
    let A : Set (Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) :=
      {a | ∃ i, (H i).2 = t.2 ∧ (H i).1 = a}
    let I : Ideal (Polynomial k n) :=
      Ideal.span ((fun a => MvPolynomial.monomial a (1 : k)) '' A)
    have hcoord : ∀ v ∈ generated (fun i => termVector (H i)), v t.2 ∈ I := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
          obtain ⟨i, rfl⟩ := hv
          by_cases hi : (H i).2 = t.2
          · simpa [termVector, hi.symm] using
              (Ideal.subset_span (s := (fun a => MvPolynomial.monomial a (1 : k)) '' A)
                ⟨(H i).1, ⟨i, hi, rfl⟩, rfl⟩ :
                MvPolynomial.monomial (H i).1 (1 : k) ∈ I)
          · simp [termVector, Ne.symm hi]
      | zero => exact I.zero_mem
      | add x y _ _ hx hy => exact I.add_mem hx hy
      | smul a x _ hx => exact I.smul_mem a hx
    have hmono : MvPolynomial.monomial t.1 (1 : k) ∈ I := by
      simpa [termVector] using hcoord _ ht
    obtain ⟨a, ⟨i, hi, rfl⟩, ha⟩ :=
      MvPolynomial.mem_ideal_span_monomial_image.mp hmono t.1
        (MvPolynomial.mem_support_iff.mpr (by simp))
    exact ⟨i, hi, ha⟩
  · rintro ⟨i, hi⟩
    have hm : MvPolynomial.monomial (t.1 - (H i).1) (1 : k) • termVector (k := k) (H i) =
        termVector t := by
      ext j : 1
      have hs : t.1 - (H i).1 + (H i).1 = t.1 := congrArg Prod.fst (shift_divisor hi)
      by_cases hj : j = t.2
      · simp [termVector, hj, hi.1.symm, MvPolynomial.monomial_mul_monomial, hs]
      · have hj' : j ≠ (H i).2 := fun h => hj (h.trans hi.1)
        simp [termVector, hj, hj']
    rw [← hm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private theorem normal_eq_zero (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0)
    (hinit : generated (fun i => termVector (heads o G hG i)) =
      initialSubmodule o (generated G))
    (p : FreeModule k n r) (hp : p ∈ generated G) (hn : Normal (heads o G hG) p) : p = 0 := by
  by_contra hne
  have hlt : termVector (leadingTerm o p hne) ∈ initialSubmodule o (generated G) :=
    Submodule.subset_span ⟨p, hp, hne, rfl⟩
  rw [← hinit] at hlt
  obtain ⟨i, hi⟩ := (memHeadSpan (k := k) (heads o G hG) _).mp hlt
  exact hn _ (ModuleDefs.leadingTerm_spec o p hne).1 i hi

private theorem sum_quotients_mem (G : Fin s → FreeModule k n r)
    (q : Fin s → Polynomial k n) : (∑ i, q i • G i) ∈ generated G :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem remainderIndependent : remainderIndependentType := by
  intro k _ n r s o G hG hm hinit f es₁ es₂ h₁ h₂
  obtain ⟨he₁, hn₁, _⟩ := ModuleDivision.divisionCorrect o G hG hm f es₁ h₁
  obtain ⟨he₂, hn₂, _⟩ := ModuleDivision.divisionCorrect o G hG hm f es₂ h₂
  apply sub_eq_zero.mp
  apply normal_eq_zero o G hG hinit
  · have h : remainder es₁ - remainder es₂ =
        (∑ i, quotients es₂ i • G i) - (∑ i, quotients es₁ i • G i) := by
      apply eq_sub_iff_add_eq.mpr
      rw [sub_add_eq_add_sub, add_comm (remainder es₁), ← he₁, he₂, add_sub_cancel_right]
    rw [h]
    exact Submodule.sub_mem _ (sum_quotients_mem G _) (sum_quotients_mem G _)
  · intro t ht
    rcases support_sub _ _ ht with ht | ht
    · exact hn₁ t ht
    · exact hn₂ t ht

private theorem coefficient_smul_termVector (c : k) (v t : Term n r) :
    coefficient (c • termVector v) t = if t = v then c else 0 := by
  have h : c • termVector v = singleTerm v c := by
    funext i
    by_cases hi : i = v.2 <;> simp [termVector, singleTerm, hi, MvPolynomial.smul_monomial]
  rw [h, coefficient_single]

theorem quotientBasis : quotientBasisType := by
  intro k _ n r s o G hG hm hinit
  classical
  let N := generated G
  let Q := N.mkQ.restrictScalars k
  let H := heads o G hG
  let v : StandardTerm H → FreeModule k n r ⧸ N := fun t => Q (termVector t.val)
  have hind : LinearIndependent k v := by
    apply linearIndependent_iff'.mpr
    intro B c hz i hi
    let p : FreeModule k n r := ∑ t ∈ B, c t • termVector t.val
    have hcoeff (w : Term n r) :
        coefficient p w = ∑ t ∈ B, if w = t.val then c t else 0 := by
      simpa only [p, coefficient, Finset.sum_apply, MvPolynomial.coeff_sum] using
        (Finset.sum_congr rfl fun t (_ : t ∈ B) =>
          coefficient_smul_termVector (c t) t.val w)
    have hp : p ∈ N := by
      apply (Submodule.Quotient.mk_eq_zero N).mp
      change Q p = 0
      simpa only [p, map_sum, map_smul, v] using hz
    have hn : Normal H p := by
      intro w hw
      by_cases he : ∃ t ∈ B, w = t.val
      · obtain ⟨t, _, rfl⟩ := he
        exact t.property
      · exfalso
        apply (mem_support _ _).mp hw
        rw [hcoeff]
        exact Finset.sum_eq_zero fun t ht => ite_eq_right fun h => he ⟨t, ht, h⟩
    have hp0 := normal_eq_zero o G hG hinit p hp hn
    have hc : coefficient p i.val = c i := by
      rw [hcoeff, Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hj
        exact ite_eq_right (fun he => hj (Subtype.ext he.symm))
    rw [hp0] at hc
    simpa [coefficient] using hc.symm
  have hspan : ⊤ ≤ Submodule.span k (Set.range v) := by
    intro z _
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective N z
    obtain ⟨es, hes⟩ := ModuleDivision.divisionTerminates o G hG hm f
    obtain ⟨he, hn, _⟩ := ModuleDivision.divisionCorrect o G hG hm f es hes
    have hq : Q (∑ i, quotients es i • G i) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr (sum_quotients_mem G _)
    change Q f ∈ Submodule.span k (Set.range v)
    rw [he, map_add, hq, zero_add]
    let p := remainder es
    change Q p ∈ Submodule.span k (Set.range v)
    have hnormal (j : Fin r) (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n)
        (ha : a ∈ (p j).support) : ∀ i, ¬ divides (H i) (a, j) :=
      hn (a, j) ((mem_support _ _).mpr (MvPolynomial.mem_support_iff.mp ha))
    have hexpand : p = ∑ j : Fin r, ∑ a ∈ (p j).support,
        (p j).coeff a • termVector (a, j) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, termVector]
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.smul_monomial]
      · intro j _ hji
        simp [Ne.symm hji]
      · simp
    rw (occs := .pos [1]) [hexpand]
    simp only [map_sum, map_smul]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun a ha => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self (f := v) ⟨(a, j), hnormal j a ha⟩))
  exact ⟨Module.Basis.mk hind hspan, Module.Basis.mk_apply hind hspan⟩

end

end JointGeometry.GEO02.StandardTerms
