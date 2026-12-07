import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GradedPolynomialFreeResolution
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularKoszulResolution
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.RingTheory.Flat.CategoryTheory

/-! Graded free resolutions over a standard polynomial ring. -/

noncomputable section

open Specs.SchemeFoundations.GradedPolynomialFreeResolution
open scoped BigOperators Pointwise

universe u v

namespace SchemeFoundations.GradedPolynomialFreeResolution

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n : ℕ}

set_option hygiene false in
local notation "R" => PolynomialRing k n
set_option hygiene false in
local notation "𝔪" => MvPolynomial.idealOfVars (Fin (n + 1)) k

variable {M : Type u} [AddCommGroup M] [Module R M]

private def polynomialPart (d : ℤ) (p : R) : R :=
  if 0 ≤ d then homogeneousComponent d.toNat p else 0

private theorem polynomialPart_mul (d : ℤ) (a : ℕ) {p q : R} (hp : p.IsHomogeneous a) :
    polynomialPart d (p * q) = p * polynomialPart (d - a) q := by
  classical
  by_cases hd : 0 ≤ d
  · by_cases ha : (a : ℤ) ≤ d
    · have hda : 0 ≤ d - a := by omega
      have h : d.toNat - a = (d - a).toNat := by omega
      rw [polynomialPart, ite_eq_left hd, polynomialPart, ite_eq_left hda, ← h]
      simpa only [DirectSum.decompose, Equiv.coe_fn_mk, MvPolynomial.decomposition.decompose'_apply] using
        DirectSum.coe_decompose_mul_of_left_mem_of_le
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
          (b := q) hp (show a ≤ d.toNat by omega)
    · have hda : ¬ 0 ≤ d - a := by omega
      rw [polynomialPart, ite_eq_left hd, polynomialPart, ite_eq_right hda, mul_zero]
      simpa only [DirectSum.decompose, Equiv.coe_fn_mk, MvPolynomial.decomposition.decompose'_apply] using
        DirectSum.coe_decompose_mul_of_left_mem_of_not_le
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
          (b := q) hp (show ¬ a ≤ d.toNat by omega)
  · have hda : ¬ 0 ≤ d - a := by omega
    simp only [polynomialPart, ite_eq_right hd, ite_eq_right hda, mul_zero]

private theorem polynomialPart_idem (d e : ℤ) (p : R) :
    polynomialPart d (polynomialPart e p) =
      if d = e then polynomialPart e p else 0 := by
  by_cases hd : 0 ≤ d <;> by_cases he : 0 ≤ e
  · have h : d.toNat = e.toNat ↔ d = e := by omega
    simp only [polynomialPart, ite_eq_left hd, ite_eq_left he,
      homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous _ _), h]
  · simp [polynomialPart, hd, he]
  · have h : d ≠ e := by omega
    simp [polynomialPart, hd, h]
  · simp [polynomialPart, hd, he]

private def shiftedGrading {r : ℕ} (s : Fin r → ℤ) :
    Grading (k := k) (n := n) (Fin r → R) where
  proj d :=
    { toFun := shiftedProject s d
      map_zero' := by ext j; simp [shiftedProject]
      map_add' x y := by ext j; simp [shiftedProject]; split <;> simp }
  orthogonal d e x := by
    funext j
    change polynomialPart (d - s j) (polynomialPart (e - s j) (x j)) = _
    rw [polynomialPart_idem]
    by_cases h : d = e
    · subst e; simp; rfl
    · have h' : d - s j ≠ e - s j := by omega
      simp [h, h']
  sum_proj x := by
    classical
    let S (j : Fin r) :=
      (Finset.range ((x j).totalDegree + 1)).image (fun a : ℕ => s j + (a : ℤ))
    refine ⟨Finset.univ.biUnion S, ?_⟩
    funext j
    simp only [Finset.sum_apply]
    change (∑ d ∈ Finset.univ.biUnion S, (shiftedProject s d x) j) = x j
    calc
      _ = ∑ d ∈ S j, polynomialPart (d - s j) (x j) := by
        symm
        apply Finset.sum_subset (Finset.subset_biUnion_of_mem S (Finset.mem_univ j))
        intro d _ hd
        by_cases h : 0 ≤ d - s j
        · apply ite_eq_left h |>.trans
          apply homogeneousComponent_eq_zero
          contrapose! hd
          exact Finset.mem_image.mpr ⟨(d - s j).toNat, by simpa using Nat.lt_succ_of_le hd,
            by omega⟩
        · exact ite_eq_right h
      _ = x j := by
        dsimp only [S]
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        have he (a : ℕ) : polynomialPart (s j + (a : ℤ) - s j) (x j) =
            homogeneousComponent a (x j) := by simp [polynomialPart]
        simp_rw [he]
        exact sum_homogeneousComponent _
  proj_smul a p hp d x := by
    funext j
    change polynomialPart (d - s j) (p * x j) = p * polynomialPart (d - (a : ℤ) - s j) (x j)
    rw [polynomialPart_mul _ a hp]
    congr 2
    omega

private theorem proj_polynomial (g : Grading (k := k) (n := n) M)
    {e : ℤ} {x : M} (hx : g.proj e x = x) (d : ℤ) (p : R) :
    g.proj d (p • x) = polynomialPart (d - e) p • x := by
  have ht (j : ℤ) : g.proj j x = if j = e then x else 0 := by
    nth_rw 1 [← hx]
    rw [g.orthogonal, hx]
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [g.proj_smul m.degree _ (isHomogeneous_monomial c rfl), ht]
    by_cases h : d - (m.degree : ℤ) = e
    · have hz : 0 ≤ d - e := by omega
      have heq : (d - e).toNat = m.degree := by omega
      simp only [h, ite_true, polynomialPart, ite_eq_left hz, heq,
        homogeneousComponent_eq_self (isHomogeneous_monomial c rfl)]
    · by_cases hz : 0 ≤ d - e
      · have heq : (d - e).toNat ≠ m.degree := by omega
        simp only [h, ite_false, smul_zero, polynomialPart, ite_eq_left hz,
          homogeneousComponent_of_mem (isHomogeneous_monomial c rfl), heq, zero_smul]
      · simp only [h, ite_false, smul_zero, polynomialPart, ite_eq_right hz, zero_smul]
  | add p q hp hq =>
    rw [add_smul, map_add, hp, hq]
    by_cases h : 0 ≤ d - e
    · simp only [polynomialPart, ite_eq_left h, map_add, add_smul]
    · simp only [polynomialPart, ite_eq_right h, zero_smul, add_zero]

private theorem ideal_eq_ker_constantCoeff :
    (𝔪 : Ideal R) = RingHom.ker constantCoeff := by
  ext p
  change p ∈ 𝔪 ↔ p.coeff 0 = 0
  rw [← pow_one 𝔪, mem_pow_idealOfVars_iff']
  constructor
  · intro h
    exact h _ (by simp)
  · intro h m hm
    rwa [(Finsupp.degree_eq_zero_iff m).mp (by omega : m.degree = 0)]

private theorem proj_smul_sum (g : Grading (k := k) (n := n) M)
    (p : R) (x : M) (d : ℤ) :
    g.proj d (p • x) =
      ∑ a ∈ Finset.range (p.totalDegree + 1),
        homogeneousComponent a p • g.proj (d - (a : ℤ)) x := by
  conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_smul, map_sum]
  exact Finset.sum_congr rfl fun a _ =>
    g.proj_smul a _ (homogeneousComponent_isHomogeneous _ _) d x

private theorem exists_homogeneous_generators [Module.Finite R M]
    (g : Grading (k := k) (n := n) M) :
    ∃ S : Finset (ℤ × M),
      (∀ y ∈ S, g.proj y.1 y.2 = y.2) ∧
      Submodule.span R (Prod.snd '' (↑S : Set (ℤ × M))) = ⊤ := by
  classical
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  choose supp hsupp using g.sum_proj
  let S := T.biUnion (fun x => (supp x).image (fun d => (d, g.proj d x)))
  refine ⟨S, ?_, top_unique ?_⟩
  · intro y hy
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    simp [g.orthogonal]
  · rw [← hT]
    refine Submodule.span_le.mpr fun x hx => ?_
    rw [← hsupp x]
    apply Submodule.sum_mem
    intro d hd
    apply Submodule.subset_span
    exact ⟨(d, g.proj d x), Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩, rfl⟩

private theorem bounded_below [Module.Finite R M] (g : Grading (k := k) (n := n) M) :
    ∃ b : ℤ, ∀ d < b, ∀ x, g.proj d x = 0 := by
  classical
  obtain ⟨S, hS, hspan⟩ := exists_homogeneous_generators g
  obtain ⟨b, hb⟩ := (S.image Prod.fst).finite_toSet.bddBelow
  refine ⟨b, fun d hd x => ?_⟩
  have hx : x ∈ Submodule.span R (Prod.snd '' (↑S : Set (ℤ × M))) := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction generalizing d with
  | mem y hy =>
    obtain ⟨⟨e, y⟩, hy, rfl⟩ := hy
    have he : b ≤ e := hb (Finset.mem_image.mpr ⟨(e, y), hy, rfl⟩)
    have hne : d ≠ e := by omega
    exact (congrArg (g.proj d) (hS (e,y) hy)).symm.trans (by simp [g.orthogonal, hne])
  | zero => simp
  | add y z _ _ hy hz => simp [hy d hd, hz d hd]
  | smul p y _ hy =>
    rw [proj_smul_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [hy _ (by omega), smul_zero]

private theorem graded_nakayama [Module.Finite R M] (g : Grading (k := k) (n := n) M)
    (L : Submodule R M)
    (hL : ∀ d x, x ∈ L → g.proj d x ∈ L)
    (h : L ⊔ 𝔪 • (⊤ : Submodule R M) = ⊤) : L = ⊤ := by
  classical
  obtain ⟨b, hb⟩ := bounded_below g
  have hproj (d : ℤ) (x : M) : g.proj d x ∈ L := by
    suffices ∀ j : ℕ, ∀ x : M, g.proj (b + j) x ∈ L by
      by_cases hd : d < b
      · rw [hb d hd]; exact L.zero_mem
      · have he : b + (d - b).toNat = d := by omega
        rw [← he]; exact this _ x
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro y
      have hy : y ∈ L ⊔ 𝔪 • (⊤ : Submodule R M) := by rw [h]; exact Submodule.mem_top
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
      rw [map_add]
      apply L.add_mem (hL _ _ hz)
      refine Submodule.smul_induction_on (p := fun v => g.proj (b + (j : ℤ)) v ∈ L)
        hw (fun p hp w _ => ?_)
        (fun y z hy hz => by rw [map_add]; exact L.add_mem hy hz)
      rw [proj_smul_sum]
      apply L.sum_mem
      intro a _
      by_cases ha : a = 0
      · subst a
        rw [homogeneousComponent_zero, ← constantCoeff_eq,
          show constantCoeff p = 0 from (show p ∈ RingHom.ker constantCoeff by
            simpa only [← ideal_eq_ker_constantCoeff] using hp), map_zero, zero_smul]
        exact L.zero_mem
      · apply L.smul_mem
        by_cases hja : a ≤ j
        · have he : b + (j : ℤ) - (a : ℤ) = b + ((j-a : ℕ) : ℤ) := by omega
          rw [he]
          exact ih _ (by omega) w
        · rw [hb _ (by omega)]; exact L.zero_mem
  apply top_unique
  intro x _
  obtain ⟨S, hS⟩ := g.sum_proj x
  rw [← hS]
  exact L.sum_mem fun d _ => hproj d x

private theorem mkQ_smul_constant (p : R) (x : M) :
    (𝔪 • (⊤ : Submodule R M)).mkQ (p • x) =
      (𝔪 • (⊤ : Submodule R M)).mkQ ((C (constantCoeff p) : R) • x) := by
  rw [← sub_eq_zero, ← map_sub, ← sub_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [ideal_eq_ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]

private theorem exists_minimal_cover [Module.Finite R M]
    (g : Grading (k := k) (n := n) M) :
    ∃ (r : ℕ) (s : Fin r → ℤ) (f : (Fin r → R) →ₗ[R] M),
      Function.Surjective f ∧
      (∀ d x, f (shiftedProject s d x) = g.proj d (f x)) ∧
      LinearMap.ker f ≤ 𝔪 • ⊤ := by
  classical
  obtain ⟨S, hS, hspan⟩ := exists_homogeneous_generators g
  let I := 𝔪 • (⊤ : Submodule R M)
  let Q := M ⧸ I
  let π : M →ₗ[R] Q := I.mkQ
  let : Module k Q := Module.compHom Q (C : k →+* R)
  let : IsScalarTower k R Q := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let v : S → Q := fun j => π j.val.2
  obtain ⟨ι, a, ha, haspan, hain⟩ := exists_linearIndependent' k v
  let : Finite ι := Finite.of_injective a ha
  let : Fintype ι := Fintype.ofFinite ι
  let r := Fintype.card ι
  let j : Fin r → S := a ∘ (Fintype.equivFin ι).symm
  let s : Fin r → ℤ := fun i => (j i).val.1
  let b : Fin r → M := fun i => (j i).val.2
  have hb (i : Fin r) : g.proj (s i) (b i) = b i := hS _ (j i).property
  have hli : LinearIndependent k (π ∘ b) :=
    hain.comp (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm.injective
  have hqspan : Submodule.span k (Set.range (π ∘ b)) = Submodule.span k (Set.range v) := by
    rw [← haspan]
    congr 1
    exact (Fintype.equivFin ι).symm.surjective.range_comp (v ∘ a)
  let f := (Pi.basisFun R (Fin r)).constr R b
  have hf (x : Fin r → R) : f x = ∑ i, x i • b i := by
    rw [Module.Basis.constr_apply_fintype]
    rfl
  have hmap (d : ℤ) (x : Fin r → R) : f (shiftedProject s d x) = g.proj d (f x) := by
    rw [hf, hf, map_sum]
    exact Finset.sum_congr rfl fun i _ => (proj_polynomial g (hb i) d (x i)).symm
  refine ⟨r, s, f, ?_, hmap, ?_⟩
  · apply LinearMap.range_eq_top.mp
    let L := LinearMap.range f
    apply graded_nakayama g L
    · rintro d x ⟨y, rfl⟩
      exact ⟨shiftedProject s d y, hmap d y⟩
    · change L ⊔ I = ⊤
      apply top_unique
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      have hin : π z.2 ∈ (L.map π).restrictScalars k := by
        have le : Submodule.span k (Set.range (π ∘ b)) ≤ (L.map π).restrictScalars k := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          refine ⟨b i, ⟨(Pi.basisFun R (Fin r)) i, ?_⟩, rfl⟩
          exact Module.Basis.constr_basis _ _ _ _
        apply le
        rw [hqspan]
        exact Submodule.subset_span (Set.mem_range_self (⟨z, hz⟩ : S))
      obtain ⟨y, hy, he⟩ := hin
      refine Submodule.mem_sup.mpr ⟨y, hy, z.2 - y, ?_, by abel⟩
      apply (Submodule.Quotient.mk_eq_zero I).mp
      change π (z.2 - y) = 0
      rw [map_sub, he, sub_self]
  · intro x hx
    have hzero : π (f x) = 0 := by
      rw [LinearMap.mem_ker.mp hx, map_zero]
    have hcoeff : ∀ i, constantCoeff (x i) = 0 := by
      apply (Fintype.linearIndependent_iff.mp hli) (fun i => constantCoeff (x i))
      rw [hf, map_sum] at hzero
      change (∑ i, (C (constantCoeff (x i)) : R) • π (b i)) = 0
      rw [← hzero]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [π, I, map_smul] using (mkQ_smul_constant (x i) (b i)).symm
    have hxsum : (∑ i, x i • (Pi.basisFun R (Fin r)) i) = x := by
      simpa using (Pi.basisFun R (Fin r)).sum_repr x
    rw [← hxsum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    rw [ideal_eq_ker_constantCoeff]
    exact hcoeff i

private def kernelGrading {r : ℕ} (s : Fin r → ℤ) (f : (Fin r → R) →ₗ[R] M)
    (g : Grading (k := k) (n := n) M)
    (hf : ∀ d x, f (shiftedProject s d x) = g.proj d (f x)) :
    Grading (k := k) (n := n) (LinearMap.ker f) where
  proj d :=
    { toFun x := ⟨(shiftedGrading (k := k) (n := n) s).proj d x.val, LinearMap.mem_ker.mpr (by
        change f (shiftedProject s d x) = 0
        rw [hf, LinearMap.mem_ker.mp x.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero ((shiftedGrading (k := k) (n := n) s).proj d))
      map_add' x y := Subtype.ext (map_add ((shiftedGrading (k := k) (n := n) s).proj d) x.val y.val) }
  orthogonal d e x := by
    apply Subtype.ext
    let G := shiftedGrading (k := k) (n := n) s
    by_cases h : d = e
    · subst d
      simp only [ite_true]
      change G.proj e (G.proj e x.val) = G.proj e x.val
      simpa using G.orthogonal e e x.val
    · simp only [ite_eq_right h]
      change G.proj d (G.proj e x.val) = 0
      simpa only [ite_eq_right h] using G.orthogonal d e x.val
  sum_proj x := by
    obtain ⟨S, hS⟩ := (shiftedGrading (k := k) (n := n) s).sum_proj x.val
    refine ⟨S, ?_⟩
    apply (LinearMap.ker f).subtype_injective
    rw [map_sum]
    exact hS
  proj_smul a p hp d x := Subtype.ext ((shiftedGrading (k := k) (n := n) s).proj_smul a p hp d x.val)

open CategoryTheory CategoryTheory.Limits AdvCommAlg.Koszul
open scoped TensorProduct

private def variableList (k : Type u) [Field k] (n : ℕ) : List (PolynomialRing k n) :=
  List.ofFn MvPolynomial.X

private theorem variables_ideal : listIdeal (variableList k n) = (𝔪 : Ideal R) := by
  change Ideal.span {p | p ∈ variableList k n} = Ideal.span (Set.range X)
  congr 1
  ext p
  simp only [variableList, List.mem_ofFn, Set.mem_ofPred_eq, Set.mem_range]

private theorem mem_variables_take (j : ℕ) (p : R) :
    p ∈ (variableList k n).take j ↔ ∃ i : Fin (n + 1), i.val < j ∧ X i = p := by
  simp only [variableList, List.mem_take_iff_getElem, List.length_ofFn, lt_min_iff]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨⟨i, hi.2⟩, hi.1, by simpa only [List.getElem_ofFn] using hp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, ⟨hi, i.isLt⟩, by rw [List.getElem_ofFn]⟩

private theorem variables_regular : RingTheory.Sequence.IsRegular R (variableList k n) := by
  classical
  apply (SchemeFoundations.RegularKoszulResolution.ringRegular (variableList k n)).mpr
  constructor
  · intro i
    let j : Fin (n + 1) := ⟨i.val, by simpa [variableList] using i.isLt⟩
    let P := Ideal.ofList ((variableList k n).take j.val)
    let S := MvPolynomial {a : Fin (n + 1) // j.val ≤ a.val} k
    let ev : R →ₐ[k] S := aeval fun a => if h : j.val ≤ a.val then X ⟨a, h⟩ else 0
    have hev (a : Fin (n + 1)) : ev (X a) = if h : j.val ≤ a.val then X ⟨a, h⟩ else 0 :=
      aeval_X _ _
    have hker : P ≤ RingHom.ker ev.toRingHom := by
      apply Ideal.span_le.mpr
      intro p hp
      obtain ⟨a, ha, rfl⟩ := (mem_variables_take _ _).mp hp
      change ev (X a) = 0
      rw [hev, dite_eq_right (by omega)]
    let f : (R ⧸ P) →ₐ[k] S := Ideal.Quotient.liftₐ P ev hker
    let g : S →ₐ[k] (R ⧸ P) := aeval fun a => Ideal.Quotient.mk P (X a.val)
    have leftInv : g.comp f = AlgHom.id k (R ⧸ P) := by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro a
      change g (ev (X a)) = Ideal.Quotient.mk P (X a)
      by_cases h : j.val ≤ a.val
      · rw [hev, dite_eq_left h]
        exact aeval_X _ _
      · rw [hev, dite_eq_right h, map_zero]
        symm
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span ((mem_variables_take _ _).mpr ⟨a, by omega, rfl⟩))
    have hf : Function.Injective f := by
      intro a b hab
      have hg := congrArg g hab
      change (g.comp f) a = (g.comp f) b at hg
      simpa only [leftInv, AlgHom.id_apply] using hg
    have hX : (variableList k n)[i.val] = X j := by simp only [variableList, List.getElem_ofFn, j]
    rw [hX]
    change Function.Injective fun z : R ⧸ P => Ideal.Quotient.mk P (X j) * z
    intro a b hab
    apply hf
    have hz := congrArg f hab
    rw [map_mul, map_mul] at hz
    have hfX : f (Ideal.Quotient.mk P (X j)) = X (⟨j, le_rfl⟩ : {a : Fin (n + 1) // j.val ≤ a.val}) := by
      change ev (X j) = _
      simp [hev]
    rw [hfX] at hz
    exact MvPolynomial.isRegular_X.left hz
  · rw [variables_ideal, ideal_eq_ker_constantCoeff]
    intro h
    have h1 : (1 : R) ∈ RingHom.ker (constantCoeff : R →+* k) := by
      rw [h]
      trivial
    simp at h1

private abbrev koszulCoefficients (k : Type u) [Field k] (n : ℕ) :=
  tensorComplexFunctor.{u,u} (listComplex (variableList k n))

private instance koszulCoefficients_preservesZero : (koszulCoefficients k n).PreservesZeroMorphisms where
  map_zero A B := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    change TensorProduct.map LinearMap.id (0 : A →ₗ[R] B) = 0
    exact TensorProduct.map_zero_right _

private abbrev KoszulHomology (k : Type u) [Field k] (n : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] (q : ℕ) :=
  ((koszulCoefficients k n).obj (ModuleCat.of R M)).homology q

private theorem koszulHomology_above (q : ℕ) (hq : n + 1 < q) :
    IsZero (KoszulHomology k n M q) := by
  have hv := variables_regular (k := k) (n := n)
  have h := SchemeFoundations.RegularKoszulResolution.torAboveLength M (variableList k n) hv q
    (by simpa [variableList] using hq)
  obtain ⟨e⟩ := SchemeFoundations.RegularKoszulResolution.homologyTorAt M (variableList k n) hv q
  change IsZero (((tensorComplexFunctor (listComplex (variableList k n))).obj (ModuleCat.of R M)).homology q)
  rw [tensorCoefficient_complex_eq]
  exact h.of_iso e

private theorem koszulHomology_flat [Module.Flat R M] (q : ℕ) (hq : 0 < q) :
    IsZero (KoszulHomology k n M q) := by
  let K := listComplex (variableList k n)
  let Q := ModuleCat.of R (R ⧸ listIdeal (variableList k n))
  obtain ⟨π, _, hπ, _, _, _⟩ :=
    SchemeFoundations.RegularKoszulResolution.finiteFreeResolution
      (variableList k n) (variables_regular (k := k) (n := n))
  let : QuasiIso π := hπ
  have hzero : IsZero (((ChainComplex.single₀ (ModuleCat R)).obj Q).homology q) :=
    (HomologicalComplex.ExactAt.of_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 Q q (Nat.ne_of_gt hq))).isZero_homology
  have hK : K.ExactAt q :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      (hzero.of_iso (asIso (HomologicalComplex.homologyMap π q)))
  let F := MonoidalCategory.tensorRight (ModuleCat.of R M)
  let : F.PreservesHomology := F.preservesHomology_of_map_exact
    (fun S hS => Module.Flat.rTensor_shortComplex_exact (ModuleCat.of R M) S hS)
  apply HomologicalComplex.ExactAt.isZero_homology
  change (((F.mapHomologicalComplex _).obj K).sc q).Exact
  exact (show (K.sc q).Exact from hK).map F

private theorem koszul_shortExact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) :
    (S.map (koszulCoefficients k n)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  let P := (listComplex (variableList k n)).X q
  have : Module.Free R P := (listComplex_finiteFree (variableList k n) q).1
  apply ModuleCat.shortComplex_shortExact
  · exact Module.Flat.lTensor_exact (M := P)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
  · exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom hS.moduleCat_injective_f
  · exact LinearMap.lTensor_surjective P hS.moduleCat_surjective_g

private def coverSequence {r : ℕ} (f : (Fin r → R) →ₗ[R] M) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom f)
    (by ext x; exact x.property)

private theorem coverSequence_exact {r : ℕ} (f : (Fin r → R) →ₗ[R] M) (hf : Function.Surjective f) :
    (coverSequence f).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  · exact Subtype.val_injective
  · exact hf

private theorem koszulHomology_kernel {r : ℕ} (f : (Fin r → R) →ₗ[R] M)
    (hf : Function.Surjective f) (q : ℕ) (hq : 0 < q)
    (h : IsZero (KoszulHomology k n M (q + 1))) :
    IsZero (KoszulHomology k n (LinearMap.ker f) q) := by
  have hS := koszul_shortExact (coverSequence f) (coverSequence_exact f hf)
  have hex := hS.homology_exact₁ (q + 1) q rfl
  have hF := koszulHomology_flat (k := k) (n := n) (M := Fin r → R) q hq
  exact hex.isZero_X₂ (h.eq_of_src _ _) (hF.eq_of_tgt _ _)

/-- A coefficient map with image in the variables times its target induces zero on H₀. -/
private theorem koszulHomology_zero_map {N : Type u} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : LinearMap.range f ≤ 𝔪 • ⊤) :
    HomologicalComplex.homologyMap ((koszulCoefficients k n).map (ModuleCat.ofHom f)) 0 = 0 := by
  let A := (koszulCoefficients k n).obj (ModuleCat.of R M)
  let B := (koszulCoefficients k n).obj (ModuleCat.of R N)
  let F : A ⟶ B := (koszulCoefficients k n).map (ModuleCat.ofHom f)
  change HomologicalComplex.homologyMap F 0 = 0
  apply (cancel_mono (B.homologyι 0)).mp
  rw [HomologicalComplex.homologyι_naturality, zero_comp]
  suffices hz : HomologicalComplex.opcyclesMap F 0 = 0 by rw [hz, comp_zero]
  apply (cancel_epi (A.pOpcycles 0)).mp
  rw [HomologicalComplex.p_opcyclesMap, comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let xs := variableList k n
  let e : ((⋀[R]^0 (Fin xs.length → R)) ⊗[R] N) ≃ₗ[R] N := coefficientZeroEquiv N xs
  have hterm (t : (⋀[R]^0 (Fin xs.length → R)) ⊗[R] M) :
      e (TensorProduct.map LinearMap.id f t) ∈ listSubmodule N xs := by
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      change (exteriorPower.zeroEquiv R _ a : R) • f x ∈ listIdeal xs • ⊤
      rw [variables_ideal]
      exact Submodule.smul_mem _ _ (hf ⟨x, rfl⟩)
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  have hz : e (F.f 0 z) ∈ listSubmodule N xs := hterm z
  rw [← degreeZeroBoundary_range N xs] at hz
  obtain ⟨w, hw⟩ := hz
  have hw' : B.d 1 0 w = F.f 0 z := e.injective hw
  change B.pOpcycles 0 (F.f 0 z) = 0
  rw [← hw']
  exact congrArg (fun g : B.X 1 ⟶ B.opcycles 0 => g w) (B.d_pOpcycles (i := 1) (j := 0))

private theorem minimal_cover_injective {r : ℕ} (s : Fin r → ℤ) (f : (Fin r → R) →ₗ[R] M)
    (g : Grading (k := k) (n := n) M) (hf : Function.Surjective f)
    (hg : ∀ d x, f (shiftedProject s d x) = g.proj d (f x))
    (hmin : LinearMap.ker f ≤ 𝔪 • ⊤) (h : IsZero (KoszulHomology k n M 1)) :
    Function.Injective f := by
  let K := LinearMap.ker f
  let S := coverSequence f
  have hS := koszul_shortExact S (coverSequence_exact f hf)
  have hex := hS.homology_exact₁ 1 0 rfl
  have hz0 : HomologicalComplex.homologyMap ((S.map (koszulCoefficients k n)).f) 0 = 0 :=
    koszulHomology_zero_map K.subtype (fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact hmin y.property)
  have h0 : IsZero (KoszulHomology k n K 0) := hex.isZero_X₂ (h.eq_of_src _ _) hz0
  change IsZero (((tensorComplexFunctor (listComplex (variableList k n))).obj (ModuleCat.of R K)).homology 0) at h0
  rw [tensorCoefficient_complex_eq] at h0
  have hQ : IsZero (ModuleCat.of R (K ⧸ listSubmodule K (variableList k n))) :=
    h0.of_iso (homologyZeroEquiv K (variableList k n)).toModuleIso.symm
  have htop : 𝔪 • (⊤ : Submodule R K) = ⊤ := by
    apply top_unique
    intro x _
    rw [← variables_ideal]
    apply (Submodule.Quotient.mk_eq_zero (listSubmodule K (variableList k n))).mp
    let := ModuleCat.isZero_iff_subsingleton.mp hQ
    exact Subsingleton.elim _ _
  let : Module.Finite R K := Module.Finite.of_injective K.subtype Subtype.val_injective
  have hK : (⊥ : Submodule R K) = ⊤ :=
    graded_nakayama (kernelGrading s f g hg) ⊥
      (fun d x hx => by rw [(Submodule.mem_bot R).mp hx, map_zero]; exact Submodule.zero_mem _)
      (by rw [htop, sup_top_eq])
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  let y : K := ⟨x, hx⟩
  have hy : y ∈ (⊥ : Submodule R K) := by rw [hK]; exact Submodule.mem_top
  exact (Submodule.mem_bot R).mpr (congrArg Subtype.val ((Submodule.mem_bot R).mp hy))

/-- Induct on the homology bound, appending a free cover of the current syzygy. -/
private theorem resolves_of_homology_bound (m : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (g : Grading (k := k) (n := n) M),
      (∀ q, m < q → IsZero (KoszulHomology k n M q)) → HasGradedFreeResolution g m := by
  classical
  induction m with
  | zero =>
    intro M _ _ _ g h
    obtain ⟨r, s, f, hf, hg, hmin⟩ := exists_minimal_cover g
    have hi := minimal_cover_injective s f g hf hg hmin (h 1 (by omega))
    let rank : ℕ → ℕ | 0 => r | _ + 1 => 0
    let shift : ∀ i, Fin (rank i) → ℤ | 0 => s | _ + 1 => Fin.elim0
    refine ⟨rank, shift, f, fun _ => 0, ?_, hf, ?_, ?_, hg, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => rfl
    · intro x
      constructor
      · intro hx
        refine ⟨0, ?_⟩
        change (0 : Fin r → R) = x
        apply hi
        rw [map_zero, hx]
      · rintro ⟨y, rfl⟩
        simp
    · intro i x
      have : Subsingleton (Fin (rank (i + 1)) → R) := by
        change Subsingleton (Fin 0 → R)
        infer_instance
      exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
    · intro i a x
      change 0 = (shiftedGrading (k := k) (n := n) (shift i)).proj a 0
      rw [map_zero]
  | succ m ih =>
    intro M _ _ _ g h
    obtain ⟨r, s, f, hf, hg, hmin⟩ := exists_minimal_cover g
    let K := LinearMap.ker f
    let : Module.Finite R K := Module.Finite.of_injective K.subtype Subtype.val_injective
    let G := kernelGrading s f g hg
    have hK (q : ℕ) (hq : m < q) :
        IsZero (KoszulHomology k n K q) :=
      koszulHomology_kernel f hf q (by omega) (h (q + 1) (by omega))
    obtain ⟨rk, sh, ε, d, hlen, hε, hex, hd, hgε, hgd⟩ := ih K G hK
    let rank : ℕ → ℕ | 0 => r | i + 1 => rk i
    let shift : ∀ i, Fin (rank i) → ℤ | 0 => s | i + 1 => sh i
    let δ : ∀ i, (Fin (rank (i + 1)) → R) →ₗ[R] (Fin (rank i) → R)
      | 0 => K.subtype.comp ε
      | i + 1 => d i
    refine ⟨rank, shift, f, δ, ?_, hf, ?_, ?_, hg, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => exact hlen i (by omega)
    · intro x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := hε ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
      · rintro ⟨y, rfl⟩
        exact (ε y).property
    · intro i
      cases i with
      | zero =>
        intro x
        exact Iff.trans
          ⟨fun hx => Subtype.val_injective hx, fun hx => congrArg Subtype.val hx⟩ (hex x)
      | succ i => exact hd i
    · intro i a x
      cases i with
      | zero => exact congrArg Subtype.val (hgε a x)
      | succ i => exact hgd i a x

/-- Transport the homogeneous pieces along a linear equivalence. -/
private def gradingOfLinearEquiv {N : Type v} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (g : Grading (k := k) (n := n) N) :
    Grading (k := k) (n := n) M where
  proj d := e.symm.toAddEquiv.toAddMonoidHom.comp (g.proj d |>.comp e.toAddEquiv.toAddMonoidHom)
  orthogonal d a x := by
    change e.symm (g.proj d (e (e.symm (g.proj a (e x))))) =
      if d = a then e.symm (g.proj a (e x)) else 0
    rw [e.apply_symm_apply, g.orthogonal]
    split <;> simp
  sum_proj x := by
    obtain ⟨S, hS⟩ := g.sum_proj (e x)
    refine ⟨S, e.injective ?_⟩
    rw [map_sum]
    refine (Finset.sum_congr rfl fun d _ => ?_).trans hS
    exact e.apply_symm_apply (g.proj d (e x))
  proj_smul a p hp d x := by
    change e.symm (g.proj d (e (p • x))) = p • e.symm (g.proj (d - a) (e x))
    rw [map_smul, g.proj_smul a p hp, map_smul]

theorem gradedFreeResolution : gradedFreeResolutionType.{u,v} := by
  intro k _ n M _ _ _ g
  let : Small.{u} M := Module.Finite.small (PolynomialRing k n) M
  let e := Shrink.linearEquiv (PolynomialRing k n) M
  let : Module.Finite (PolynomialRing k n) (Shrink.{u} M) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let G := gradingOfLinearEquiv e g
  obtain ⟨r, s, ε, d, hlen, hε, hex, hd, hg, hgd⟩ :=
    resolves_of_homology_bound (n + 1) (Shrink.{u} M) G fun q hq => koszulHomology_above q hq
  refine ⟨r, s, e.toLinearMap.comp ε, d, hlen, e.surjective.comp hε,
    hex.comp_injective e e.injective (map_zero e), hd, ?_, hgd⟩
  intro a x
  change e (ε (shiftedProject (s 0) a x)) = g.proj a (e (ε x))
  rw [hg]
  exact e.apply_symm_apply _

end SchemeFoundations.GradedPolynomialFreeResolution
