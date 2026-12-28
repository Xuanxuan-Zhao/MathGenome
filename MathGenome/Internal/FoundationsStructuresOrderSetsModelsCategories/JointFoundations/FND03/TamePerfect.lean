import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TamePerfect
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Prolong
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra

namespace JointFoundations.FND03.Valued
open Polynomial
universe u

private theorem perfect_of_roots (F : Type u) [Field F]
    (h : ∀ (p : ℕ) [Fact p.Prime] [CharP F p], ∀ a : F, ∃ b : F, b ^ p = a) :
    PerfectField F := by
  obtain ⟨p, hp⟩ := ExpChar.exists F
  cases hp with
  | zero => infer_instance
  | prime hp =>
    let : Fact p.Prime := ⟨hp⟩
    let := PerfectRing.ofSurjective F p (h p)
    exact PerfectRing.toPerfectField F p

variable {K : Type u} [Field K] {A : ValuationSubring K}

private theorem descend {L : Type u} [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] (p : ℕ) [ExpChar K p] (x : L)
    (hx : x ^ p ∈ (algebraMap K L).range) : x ∈ (algebraMap K L).range := by
  have hs := Algebra.IsSeparable.isSeparable K x
  apply minpoly.natDegree_eq_one_iff.mp
  rw [← hs.natSepDegree_eq_natDegree]
  exact (minpoly.natSepDegree_eq_one_iff_pow_mem p).mpr ⟨1, by simpa using hx⟩

private theorem root_test (ht : Tame A) {p : ℕ} (hp : p.Prime) (a : K)
    (test : ∀ (L : Type u) [Field L] [Algebra K L] (B : ValuationSubring L)
      (i : IsValuedEmbedding A B (algebraMap K L)), FiniteTameConditions i →
      Module.finrank K L = p → ∀ b : L, b ^ p = algebraMap K L a →
      Algebra.adjoin K ({b} : Set L) = ⊤ → False) : ∃ b : K, b ^ p = a := by
  by_contra! hn
  let f := X ^ p - C a
  let : Fact (Irreducible f) := ⟨X_pow_sub_C_irreducible_of_prime hp hn⟩
  have hf : f ≠ 0 := (Fact.out : Irreducible f).ne_zero
  let L := AdjoinRoot f
  let : FiniteDimensional K L := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  obtain ⟨B,i⟩ := exists_extension A (algebraMap K L)
  apply test L B i ((ht.2 L B i inferInstance).2.2.1 inferInstance) _ (AdjoinRoot.root f) _
    AdjoinRoot.adjoinRoot_eq_top
  · rw [PowerBasis.finrank (AdjoinRoot.powerBasis hf), AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  · have he : aeval (AdjoinRoot.root f) (X ^ p - C a) = 0 :=
      (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using he

private theorem integral_root {L : Type u} [Field L] [Algebra K L]
    {B : ValuationSubring L} (i : IsValuedEmbedding A B (algebraMap K L))
    {p : ℕ} (hp : p.Prime) (a : A) (b : L) (hb : b ^ p = algebraMap K L a) :
    ∃ y : B, y ^ p = integralMap i a := by
  have h : b ^ p ∈ B := hb.symm ▸ (i.mem_iff a).mp a.property
  rw [← B.valuation_le_one_iff, map_pow] at h
  have hm : b ∈ B := B.mem_of_valuation_le_one b (le_of_not_gt fun e =>
    (not_lt_of_ge h) (one_lt_pow₀ e hp.ne_zero))
  exact ⟨⟨b,hm⟩, Subtype.ext hb⟩

theorem tame_residue_perfect (ht : Tame A) : PerfectField (Residue A) := by
  apply perfect_of_roots
  intro p hp _ x
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective x
  by_contra hn
  have hroot : ∃ b : K, b ^ p = (a : K) := by
    apply root_test ht hp.out
    intro L _ _ B i ht' _ b hb _
    obtain ⟨y,hy⟩ := integral_root i hp.out a b hb
    let := (residueMap i).toAlgebra
    have hs : Algebra.IsSeparable (Residue A) (Residue B) := ht'.2.1
    have he : IsLocalRing.residue B y ^ p = residueMap i (IsLocalRing.residue A a) := by
      rw [← map_pow, hy]
      exact (IsLocalRing.ResidueField.map_residue (integralMap i) a).symm
    obtain ⟨z,hz⟩ := descend (K := Residue A) p (IsLocalRing.residue B y)
      ⟨IsLocalRing.residue A a, he.symm⟩
    change residueMap i z = _ at hz
    apply hn
    exact ⟨z, (residueMap i).injective (by rw [map_pow, hz, he])⟩
  obtain ⟨b,hb⟩ := hroot
  have hm : b ∈ A := by
    have h : b ^ p ∈ A := hb.symm ▸ a.property
    rw [← A.valuation_le_one_iff, map_pow] at h
    exact A.mem_of_valuation_le_one b (le_of_not_gt fun e =>
      (not_lt_of_ge h) (one_lt_pow₀ e hp.out.ne_zero))
  apply hn
  exact ⟨IsLocalRing.residue A ⟨b,hm⟩, by
    rw [← map_pow, show (⟨b,hm⟩ : A) ^ p = a from Subtype.ext hb]⟩

theorem tame_perfect (ht : Tame A) : PerfectField K := by
  apply perfect_of_roots
  intro p hp _ a
  apply root_test ht hp.out a
  intro L _ _ B i ht' hd b hb hg
  have hA : CharP A p := A.subtype.charP A.subtype_injective p
  have hk := CharP.of_ringHom_of_ne_zero (IsLocalRing.residue A) p hp.out.ne_zero
  have hL := charP_of_injective_ringHom (algebraMap K L).injective p
  have powers (x : L) : x ^ p ∈ (algebraMap K L).range := by
    have hx : x ∈ Algebra.adjoin K ({b} : Set L) := by rw [hg]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = b := hx
      exact ⟨a,hb.symm⟩
    | algebraMap r => exact ⟨r ^ p, map_pow _ _ _⟩
    | add x y _ _ hx hy =>
      rw [add_pow_char _ _ p]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [mul_pow]
      exact mul_mem hx hy
  have hf : residueDegree i = 1 := by
    let := (residueMap i).toAlgebra
    have hs : Algebra.IsSeparable (Residue A) (Residue B) := ht'.2.1
    apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    refine ⟨(residueMap i).injective, ?_⟩
    intro z
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨c,hc⟩ := powers y
    have cm : c ∈ A := (i.mem_iff c).mpr (hc.symm ▸ B.pow_mem y.property p)
    apply descend (K := Residue A) p
    refine ⟨IsLocalRing.residue A ⟨c,cm⟩, ?_⟩
    rw [← map_pow]
    exact (IsLocalRing.ResidueField.map_residue (integralMap i) ⟨c,cm⟩).trans
      (congrArg (IsLocalRing.residue B) (Subtype.ext hc))
  have he := ht'.2.2
  unfold DegreeEquality at he
  rw [hd, hf, mul_one] at he
  have hc := ht'.1
  rw [← he, ringExpChar.eq (Residue A) p] at hc
  exact hp.out.ne_one ((Nat.coprime_self p).mp hc)

end JointFoundations.FND03.Valued
