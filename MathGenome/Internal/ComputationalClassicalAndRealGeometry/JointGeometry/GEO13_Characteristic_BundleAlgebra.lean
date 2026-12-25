import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic_BundleAlgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneySum
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finsupp.Multiset

namespace JointGeometry.Characteristic.BundleAlgebra

noncomputable section

open MvPolynomial
open JointGeometry.Characteristic.Specs (monomialSymmetric elementaryExpression bundleClass tangentClass)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂)
open scoped BigOperators

universe u v w

private theorem elementarySubstitution_injective (r : ℕ) :
    Function.Injective (Specs.elementarySubstitution r) := by
  intro p q hpq
  apply esymmAlgHom_fin_injective F₂ (n := r) (m := r) le_rfl
  apply Subtype.ext
  simpa only [esymmAlgHom_apply, Specs.elementarySubstitution] using hpq

theorem elementaryExpression_spec : Specs.elementaryExpression_spec_type := by
  intro r lam
  classical
  let p : symmetricSubalgebra (Fin r) F₂ :=
    ⟨msymm (Fin r) F₂ (Nat.Partition.ofMultiset lam),
      msymm_isSymmetric (Fin r) F₂ (Nat.Partition.ofMultiset lam)⟩
  have he : Specs.elementarySubstitution r (elementaryExpression r lam) =
      monomialSymmetric (Fin r) lam := by
    have h := congrArg (fun q : symmetricSubalgebra (Fin r) F₂ => q.val)
      ((esymmAlgEquiv (Fin r) F₂ (Fintype.card_fin r)).apply_symm_apply p)
    simp only [esymmAlgEquiv_apply, esymmAlgHom_apply, p] at h
    simp only [Specs.elementarySubstitution, elementaryExpression, monomialSymmetric]
    refine h.trans ?_
    have hi : instDecidableEqFin r = (fun a b : Fin r => Classical.propDecidable (a = b)) :=
      Subsingleton.elim _ _
    exact congrArg (fun inst : DecidableEq (Fin r) =>
      @msymm (Fin r) F₂ _ _ inst _ (Nat.Partition.ofMultiset lam)) hi
  exact ⟨he, fun q hq => elementarySubstitution_injective r (hq.trans he.symm)⟩

private theorem replicate_shape {ι : Type u} [DecidableEq ι] {e : ℕ} (he : e ≠ 0)
    (i : ι) :
    Nat.Partition.ofSym (⟨Multiset.replicate e i, Multiset.card_replicate e i⟩ : Sym ι e) =
      Nat.Partition.indiscrete e := by
  apply Nat.Partition.ext
  rw [Nat.Partition.indiscrete_parts he]
  change (Multiset.replicate e i).dedup.map (fun j => (Multiset.replicate e i).count j) = {e}
  have h : (Multiset.replicate e i).dedup = {i} := by
    apply (Multiset.Nodup.ext (Multiset.nodup_dedup _) (Multiset.nodup_singleton _)).mpr
    intro j
    simp [Multiset.mem_replicate, he]
  simp [h]

private theorem shape_is_replicate {ι : Type u} [DecidableEq ι] {e : ℕ} (he : e ≠ 0)
    (s : Sym ι e) (hs : Nat.Partition.ofSym s = Nat.Partition.indiscrete e) :
    ∃ i, s.val = Multiset.replicate e i := by
  have hparts := congrArg Nat.Partition.parts hs
  rw [Nat.Partition.indiscrete_parts he] at hparts
  change s.val.dedup.map s.val.count = {e} at hparts
  have hmem : e ∈ s.val.dedup.map s.val.count := by rw [hparts]; simp
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
  have hle : Multiset.replicate e i ≤ s.val := Multiset.le_count_iff_replicate_le.mp hi.ge
  exact ⟨i, (Multiset.eq_of_le_of_card_le hle (by simp)).symm⟩

theorem powerSumRoots : Specs.powerSumRoots_type.{u} := by
  intro ι _ e he
  classical
  change msymm ι F₂ (Nat.Partition.indiscrete e) = _
  rw [msymm]
  let f (i : ι) : {s : Sym ι e // Nat.Partition.ofSym s = Nat.Partition.indiscrete e} :=
    ⟨⟨Multiset.replicate e i, Multiset.card_replicate e i⟩, replicate_shape he.ne' i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact Multiset.replicate_right_injective he.ne'
        (congrArg (fun s => s.val.val) hij)
    · intro s
      obtain ⟨i, hi⟩ := shape_is_replicate he.ne' s.val s.property
      exact ⟨i, Subtype.ext (Subtype.ext hi.symm)⟩
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective f hf)
  intro i
  change X i ^ e = ((Multiset.replicate e i).map X).prod
  simp

private theorem exists_multiset_map {α β : Type*} (f : α → β) (s : Multiset β)
    (hs : ∀ x ∈ s, x ∈ Set.range f) : ∃ t : Multiset α, t.map f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons x s ih =>
    obtain ⟨a, ha⟩ := hs x (Multiset.mem_cons_self _ _)
    obtain ⟨t, ht⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    exact ⟨a ::ₘ t, by rw [Multiset.map_cons, ha, ht]⟩

private theorem ofSym_map_embedding {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {d : ℕ} (s : Sym α d) :
    Nat.Partition.ofSym (s.map f) = Nat.Partition.ofSym s := by
  apply Nat.Partition.ext
  change (s.val.map f).dedup.map (s.val.map f).count = s.val.dedup.map s.val.count
  rw [Multiset.dedup_map_of_injective f.injective, Multiset.map_map]
  congr 1
  funext x
  exact Multiset.count_map_eq_count' f s.val f.injective x

private theorem aeval_msymm_restrict {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] [Algebra F₂ R] (f : α ↪ β) (x : α → R) (y : β → R)
    (hy : ∀ a, y (f a) = x a) (hz : ∀ b ∉ Set.range f, y b = 0)
    {d : ℕ} (lam : Nat.Partition d) :
    (by classical exact (aeval y) (msymm β F₂ lam) = (aeval x) (msymm α F₂ lam)) := by
  classical
  simp only [msymm, map_sum, ← Multiset.prod_hom, Multiset.map_map, Function.comp_def, aeval_X]
  let S := {s : Sym β d // Nat.Partition.ofSym s = lam}
  let Q (s : S) := ∀ b ∈ s.val.val, b ∈ Set.range f
  let good := (Finset.univ : Finset S).filter Q
  let put (s : {t : Sym α d // Nat.Partition.ofSym t = lam}) : S :=
    ⟨s.val.map f, (ofSym_map_embedding f s.val).trans s.property⟩
  calc
    _ = ∑ s ∈ good, (s.val.val.map y).prod := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro s hs hsgood
      have hbad : ¬ Q s := fun h => hsgood (Finset.mem_filter.mpr ⟨hs, h⟩)
      dsimp [Q] at hbad
      push Not at hbad
      obtain ⟨b, hb, hout⟩ := hbad
      exact Multiset.prod_eq_zero (hz b hout ▸ Multiset.mem_map_of_mem y hb)
    _ = _ := by
      symm
      apply Finset.sum_nbij put
      · intro s _
        apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro b hb
        obtain ⟨a, _, hab⟩ := Multiset.mem_map.mp hb
        exact ⟨a, hab⟩
      · intro s _ t _ h
        apply Subtype.ext
        apply Subtype.ext
        exact Multiset.map_injective f.injective (congrArg (fun z : S => z.val.val) h)
      · intro s hs
        obtain ⟨t, ht⟩ := exists_multiset_map f s.val.val (Finset.mem_filter.mp hs).2
        have hcard : t.card = d := by simpa using (congrArg Multiset.card ht).trans s.val.property
        let a : Sym α d := ⟨t, hcard⟩
        have ha : a.map f = s.val := Subtype.ext ht
        have hlam : Nat.Partition.ofSym a = lam :=
          (ofSym_map_embedding f a).symm.trans (by rw [ha]; exact s.property)
        exact ⟨⟨a, hlam⟩, Finset.mem_univ _, Subtype.ext ha⟩
      · intro s _
        change (s.val.val.map x).prod = ((s.val.val.map f).map y).prod
        rw [Multiset.map_map, show y ∘ f = x from funext hy]

private theorem aeval_esymm_restrict {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] [Algebra F₂ R] (f : α ↪ β) (x : α → R) (y : β → R)
    (hy : ∀ a, y (f a) = x a) (hz : ∀ b ∉ Set.range f, y b = 0) (d : ℕ) :
    (aeval y) (esymm β F₂ d) = (aeval x) (esymm α F₂ d) := by
  classical
  simp only [esymm, map_sum, map_prod, aeval_X]
  calc
    _ = ∑ s ∈ (Finset.univ.map f).powersetCard d, ∏ b ∈ s, y b := by
      symm
      apply Finset.sum_subset
      · exact Finset.powersetCard_mono (Finset.subset_univ _)
      · intro s hs hs'
        have hcard := (Finset.mem_powersetCard.mp hs).2
        have hn : ¬ s ⊆ Finset.univ.map f :=
          fun h => hs' (Finset.mem_powersetCard.mpr ⟨h, hcard⟩)
        obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp hn
        have hout : b ∉ Set.range f := by
          rintro ⟨a, rfl⟩
          exact hb' (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        exact Finset.prod_eq_zero hb (hz b hout)
    _ = _ := by rw [Finset.powersetCard_map, Finset.sum_map]; simp [hy, Finset.prod_map]

private theorem esymm_fin_eq_zero {d n : ℕ} (hn : n < d) :
    esymm (Fin n) F₂ d = 0 := by
  classical
  unfold esymm
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using hn), Finset.sum_empty]

theorem zeroExtension : Specs.zeroExtension_type := by
  intro n k lam
  classical
  let cut (i : Fin (n+k)) : MvPolynomial (Fin n) F₂ :=
    if h : i.val < n then X (⟨i.val, h⟩ : Fin n) else 0
  let inc : Fin n ↪ Fin (n+k) := ⟨Fin.castAdd k, Fin.castAdd_injective n k⟩
  have hinc (a : Fin n) : cut (inc a) = X a := by
    change (if h : a.val < n then X (⟨a.val, h⟩ : Fin n) else 0) = X a
    simp [a.isLt]
  have hout (b : Fin (n+k)) (hb : b ∉ Set.range inc) : cut b = 0 := by
    have h : ¬ b.val < n := fun h => hb ⟨⟨b.val, h⟩, Fin.ext rfl⟩
    exact dite_eq_right h
  have hm : (aeval cut) (monomialSymmetric (Fin (n+k)) lam) =
      monomialSymmetric (Fin n) lam := by
    have h := aeval_msymm_restrict inc X cut hinc hout (Nat.Partition.ofMultiset lam)
    rw [aeval_X_left_apply] at h
    simpa only [monomialSymmetric] using h
  have hc : (Specs.elementarySubstitution n).comp (aeval cut) =
      (aeval cut).comp (Specs.elementarySubstitution (n+k)) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, Specs.elementarySubstitution]
    rw [aeval_esymm_restrict inc X cut hinc hout, aeval_X_left_apply]
    by_cases hi : i.val < n
    · simp [cut, hi]
    · rw [show cut i = 0 from dite_eq_right hi, map_zero, esymm_fin_eq_zero (by omega)]
  apply elementarySubstitution_injective n
  change ((Specs.elementarySubstitution n).comp (aeval cut)) (elementaryExpression (n+k) lam) =
    Specs.elementarySubstitution n (elementaryExpression n lam)
  rw [hc, AlgHom.comp_apply, (elementaryExpression_spec (n+k) lam).1,
    (elementaryExpression_spec n lam).1, hm]

private def exponentParts {ι : Type*} (a : ι →₀ ℕ) : Multiset ℕ :=
  a.support.val.map a

private theorem exponentParts_sum {ι : Type*} (a : ι →₀ ℕ) :
    (exponentParts a).sum = a.sum (fun _ e => e) := rfl

private def exponentVectors (ι : Type*) [Fintype ι] (lam : Multiset ℕ) :
    Finset (ι →₀ ℕ) := by
  classical
  exact ((Finset.univ : Finset ι).finsuppAntidiag lam.sum).filter
    (fun a => exponentParts a = lam)

private theorem mem_exponentVectors {ι : Type*} [Fintype ι] {lam : Multiset ℕ} {a : ι →₀ ℕ} :
    a ∈ exponentVectors ι lam ↔ exponentParts a = lam := by
  classical
  simp only [exponentVectors, Finset.mem_filter, Finset.mem_finsuppAntidiag',
    Finset.subset_univ, and_true, Finsupp.sum]
  exact ⟨And.right, fun h => ⟨congrArg Multiset.sum h, h⟩⟩

private theorem shape_toMultiset {ι : Type*} [DecidableEq ι] (s : Multiset ι) :
    exponentParts s.toFinsupp = s.dedup.map s.count := by
  rw [exponentParts, Multiset.toFinsupp_support, Multiset.toFinset_val]
  rfl

private theorem prod_toMonomial {ι : Type*} (s : Multiset ι) [DecidableEq ι] :
    (s.map (X : ι → MvPolynomial ι F₂)).prod = monomial s.toFinsupp 1 := by
  rw [← Multiset.toFinsupp_toMultiset s, Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
  rw [Finsupp.prod_mapDomain_index_inj MvPolynomial.X_injective]
  simp only [monomial_eq, map_one, one_mul, Finsupp.toMultiset_toFinsupp]

private theorem monomialSymmetric_eq_sum {ι : Type*} [Fintype ι]
    (lam : Multiset ℕ) (hpos : 0 ∉ lam) :
    monomialSymmetric ι lam = ∑ a ∈ exponentVectors ι lam, monomial a 1 := by
  classical
  have hl : (Nat.Partition.ofMultiset lam).parts = lam :=
    Multiset.filter_eq_self.mpr (fun _ h eq => hpos (eq ▸ h))
  simp only [monomialSymmetric, msymm]
  conv_rhs => rw [← Finset.sum_attach]
  let A := {s : Sym ι lam.sum // Nat.Partition.ofSym s = Nat.Partition.ofMultiset lam}
  let put (s : A) : {a // a ∈ exponentVectors ι lam} :=
    ⟨s.val.val.toFinsupp, mem_exponentVectors.mpr (by
      rw [shape_toMultiset]
      exact (congrArg Nat.Partition.parts s.property).trans hl)⟩
  have bij : Function.Bijective put := by
    constructor
    · intro s t eq
      apply Subtype.ext
      apply Subtype.ext
      exact Multiset.toFinsupp.injective (congrArg Subtype.val eq)
    · intro a
      have ha := mem_exponentVectors.mp a.property
      have hc : a.val.toMultiset.card = lam.sum := by
        rw [Finsupp.card_toMultiset]
        change a.val.sum (fun _ e => e) = lam.sum
        rw [← exponentParts_sum, ha]
      let s : Sym ι lam.sum := ⟨a.val.toMultiset, hc⟩
      have hs : Nat.Partition.ofSym s = Nat.Partition.ofMultiset lam := by
        apply Nat.Partition.ext
        rw [hl]
        change s.val.dedup.map s.val.count = lam
        rw [← shape_toMultiset, Finsupp.toMultiset_toFinsupp]
        exact ha
      exact ⟨⟨s, hs⟩, Subtype.ext (Finsupp.toMultiset_toFinsupp a.val)⟩
  exact Fintype.sum_equiv (Equiv.ofBijective put bij)
    (fun s : A => (s.val.val.map X).prod)
    (fun a : {a // a ∈ exponentVectors ι lam} => monomial a.val 1)
    (fun s => prod_toMonomial s.val.val)

private theorem exponentParts_eq_sum {ι : Type*} (a : ι →₀ ℕ) :
    exponentParts a = ∑ x ∈ a.support, ({a x} : Multiset ℕ) := by
  unfold exponentParts
  rw [← Finset.sum_multiset_singleton a.support]
  simpa only [Multiset.coe_mapAddMonoidHom, Multiset.map_singleton] using
    (map_sum (Multiset.mapAddMonoidHom a) (fun x => ({x} : Multiset ι)) a.support)

private theorem exponentParts_split {J : Type*} [Fintype J] {ι : J → Type*}
    (a : (Sigma ι) →₀ ℕ) :
    exponentParts a = ∑ j, exponentParts (a.split j) := by
  classical
  have hsupport : a.support = Finset.univ.sigma (fun j => (a.split j).support) := by
    ext ⟨j, x⟩
    simp [Finsupp.mem_support_iff, Finsupp.split_apply]
  rw [exponentParts_eq_sum, hsupport, Finset.sum_sigma]
  simp_rw [exponentParts_eq_sum, Finsupp.split_apply]

private theorem monomial_split {J : Type*} [Fintype J] {ι : J → Type*}
    (a : (Sigma ι) →₀ ℕ) :
    (monomial a (1 : F₂)) =
      ∏ j, rename (Sigma.mk j) (monomial (a.split j) 1) := by
  classical
  simp only [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod, map_pow, rename_X]
  have hsupport : a.support = Finset.univ.sigma (fun j => (a.split j).support) := by
    ext ⟨j, x⟩
    simp [Finsupp.mem_support_iff, Finsupp.split_apply]
  rw [hsupport, Finset.prod_sigma]
  simp_rw [Finsupp.split_apply]

private theorem mem_subpartitionTuples {J : Type*} [Fintype J]
    {lam : Multiset ℕ} {t : J → {mu : Multiset ℕ // mu ≤ lam}} :
    t ∈ Specs.subpartitionTuples J lam ↔ (∑ j, (t j).val) = lam := by
  classical
  unfold Specs.subpartitionTuples
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem zero_not_mem_subpartition {lam mu : Multiset ℕ} (h : 0 ∉ lam)
    (hm : mu ≤ lam) : 0 ∉ mu := fun hz => h (Multiset.mem_of_le hm hz)

private theorem sigma_subtype_ext {T J : Type*} {A : J → Type*}
    {P : T → (j : J) → A j → Prop}
    {x y : Σ t : T, ∀ j : J, {a : A j // P t j a}}
    (ht : x.1 = y.1) (hv : ∀ j, (x.2 j).val = (y.2 j).val) : x = y := by
  obtain ⟨tx, fx⟩ := x
  obtain ⟨ty, fy⟩ := y
  cases ht
  have e : fx = fy := funext fun j => Subtype.ext (hv j)
  rw [e]

set_option maxHeartbeats 900000 in
theorem rootExpansion : Specs.rootExpansion_type.{u,v} := by
  intro J _ ι _ lam hpos
  classical
  change monomialSymmetric (Sigma ι) lam = _
  rw [monomialSymmetric_eq_sum lam hpos]
  let T := {t // t ∈ Specs.subpartitionTuples J lam}
  let V (t : T) (j : J) := {a // a ∈ exponentVectors (ι j) ((t.val j).val)}
  let A := {a // a ∈ exponentVectors (Sigma ι) lam}
  let put (a : A) : Σ t : T, ∀ j, V t j := by
    have hsum : ∑ j, exponentParts (a.val.split j) = lam :=
      (exponentParts_split a.val).symm.trans (mem_exponentVectors.mp a.property)
    let t (j : J) : {mu : Multiset ℕ // mu ≤ lam} :=
      ⟨exponentParts (a.val.split j), by
        exact (Finset.single_le_sum
          (f := fun i => exponentParts (a.val.split i))
          (fun i _ => Multiset.zero_le _) (Finset.mem_univ j)).trans hsum.le⟩
    let q : T := ⟨t, mem_subpartitionTuples.mpr hsum⟩
    exact ⟨q, fun j => ⟨a.val.split j, mem_exponentVectors.mpr rfl⟩⟩
  have bij : Function.Bijective put := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Finsupp.sigmaFinsuppEquivPiFinsupp.injective
      exact congrArg (fun z : Σ t : T, ∀ j, V t j => fun j => (z.2 j).val) hab
    · intro ⟨t, f⟩
      let a := Finsupp.sigmaFinsuppEquivPiFinsupp.symm (fun j => (f j).val)
      have hs : ∀ j, a.split j = (f j).val :=
        congrFun (Finsupp.sigmaFinsuppEquivPiFinsupp.apply_symm_apply _)
      have hp : ∀ j, exponentParts (a.split j) = (t.val j).val :=
        fun j => (congrArg exponentParts (hs j)).trans (mem_exponentVectors.mp (f j).property)
      have ha : exponentParts a = lam := by
        rw [exponentParts_split]
        simp_rw [hp]
        exact mem_subpartitionTuples.mp t.property
      refine ⟨⟨a, mem_exponentVectors.mpr ha⟩, ?_⟩
      exact sigma_subtype_ext (Subtype.ext (funext fun j => Subtype.ext (hp j))) hs
  calc
    _ = ∑ a : A, monomial a.val (1 : F₂) := (Finset.sum_attach _ _).symm
    _ = ∑ z : Σ t : T, ∀ j, V t j,
          ∏ j, rename (Sigma.mk j) (monomial (z.2 j).val (1 : F₂)) := by
      exact Fintype.sum_equiv (Equiv.ofBijective put bij) _ _ (fun a => monomial_split a.val)
    _ = _ := by
      rw [Fintype.sum_sigma]
      conv_rhs => rw [← Finset.sum_attach]
      apply Fintype.sum_congr
      intro t
      let summand (j : J) (b : V t j) : MvPolynomial (Sigma ι) F₂ :=
        rename (Sigma.mk j) (monomial b.val 1)
      change (∑ y : ∀ j, V t j, ∏ j, summand j (y j)) = _
      rw [← Fintype.prod_sum summand]
      apply Finset.prod_congr rfl
      intro j _
      change _ = rename (Sigma.mk j) (monomialSymmetric (ι j) (t.val j).val)
      rw [monomialSymmetric_eq_sum _ (zero_not_mem_subpartition hpos (t.val j).property), map_sum]
      exact Finset.sum_attach (exponentVectors (ι j) (t.val j).val)
        (fun a => rename (Sigma.mk j) (monomial a (1 : F₂)))


set_option maxHeartbeats 550000 in
private theorem monomialSymmetric_eval_append {R : Type*} [CommRing R] [Algebra F₂ R]
    {r s : ℕ} (a : Fin r → R) (b : Fin s → R) (lam : Multiset ℕ) (hp : 0 ∉ lam) :
    (aeval (Fin.append a b)) (monomialSymmetric (Fin (r+s)) lam) =
      ∑ mu ∈ lam.powerset.toFinset,
        (aeval a) (monomialSymmetric (Fin r) mu) *
          (aeval b) (monomialSymmetric (Fin s) (lam - mu)) := by
  classical
  let ι (j : Bool) : Type := bif j then Fin s else Fin r
  let inst : (j : Bool) → Fintype (ι j)
    | false => Fin.fintype r
    | true => Fin.fintype s
  let := inst
  let e : Sigma ι ≃ Fin (r+s) :=
    (Equiv.sumEquivSigmaBool (Fin r) (Fin s)).symm.trans finSumFinEquiv
  have he : rename e (monomialSymmetric (Sigma ι) lam) =
      monomialSymmetric (Fin (r+s)) lam := by
    simp only [monomialSymmetric]
    let : DecidableEq (Sigma ι) := fun a b => Classical.propDecidable (a = b)
    let : DecidableEq (Fin (r+s)) := fun a b => Classical.propDecidable (a = b)
    exact rename_msymm (Sigma ι) F₂ (Nat.Partition.ofMultiset lam) e
  have hr := rootExpansion.{0,0} Bool ι lam hp
  change monomialSymmetric (Sigma ι) lam = _ at hr
  rw [← he, hr, map_sum]
  simp only [map_sum, aeval_rename, Fintype.prod_bool, map_mul]
  let T := {t // t ∈ Specs.subpartitionTuples Bool lam}
  let S := {mu // mu ∈ lam.powerset.toFinset}
  let q (t : T) : S :=
    ⟨(t.val false).val, Multiset.mem_toFinset.mpr
      (Multiset.mem_powerset.mpr (t.val false).property)⟩
  have hsum (t : T) : (t.val false).val + (t.val true).val = lam := by
    have h := mem_subpartitionTuples.mp t.property
    rw [Fintype.sum_bool] at h
    exact (add_comm _ _).trans h
  have ht (t : T) : (t.val true).val = lam - (t.val false).val := by
    calc
      _ = ((t.val true).val + (t.val false).val) - (t.val false).val :=
        Multiset.add_sub_cancel_right.symm
      _ = lam - (t.val false).val := congrArg (· - (t.val false).val)
        ((add_comm _ _).trans (hsum t))
  have hq : Function.Bijective q := by
    constructor
    · intro x y h
      have h₀ := congrArg Subtype.val h
      apply Subtype.ext
      funext j
      cases j
      · exact Subtype.ext h₀
      · exact Subtype.ext ((ht x).trans ((congrArg (lam - ·) h₀).trans (ht y).symm))
    · intro mu
      have hm := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp mu.property)
      let t (j : Bool) : {ν : Multiset ℕ // ν ≤ lam} :=
        if j then ⟨lam - mu.val, Multiset.sub_le_self _ _⟩ else ⟨mu.val, hm⟩
      refine ⟨⟨t, mem_subpartitionTuples.mpr ?_⟩, Subtype.ext rfl⟩
      rw [Fintype.sum_bool]
      exact Multiset.sub_add_cancel hm
  conv_lhs => rw [← Finset.sum_attach]
  conv_rhs => rw [← Finset.sum_attach]
  apply Fintype.sum_equiv (Equiv.ofBijective q hq)
  intro t
  have h₀ : Fin.append a b ∘ e ∘ Sigma.mk false = a := by
    funext i
    exact Fin.append_left a b i
  have h₁ : Fin.append a b ∘ e ∘ Sigma.mk true = b := by
    funext i
    exact Fin.append_right a b i
  rw [mul_comm]
  change (aeval (Fin.append a b ∘ e ∘ Sigma.mk false))
      (monomialSymmetric (Fin r) (t.val false).val) *
    (aeval (Fin.append a b ∘ e ∘ Sigma.mk true))
      (monomialSymmetric (Fin s) (t.val true).val) = _
  rw [h₀, h₁, ht t]
  rfl

section Cohomology

open CategoryTheory Bundle Topology
open scoped Bundle JointGeometry.Characteristic.Specs
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.CupProduct (H hPullback)
open JointGeometry.WhitneySum.Specs (Cohomology homogeneous totalClass)
open JointGeometry.WhitneySum (totalPullback totalClass_component totalPullback_component)
open JointGeometry.Flags.Specs (cupRing whitneyValue flagProjection FlagSpace cohomologyUnit)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (MetricBundleMap)
open Geo0702.Spin.StiefelWhitney (pullbackMetricBundle)
open private pullbackGroup pullbackModule from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneySum

theorem zeroBundleClass_eq : Specs.zeroBundleClass_eq_type.{u} := by
  intro X d lam
  classical
  have hp : 0 ∉ lam.parts := fun h => (Nat.lt_irrefl 0) (lam.parts_pos h)
  have hnom : monomialSymmetric (Fin 0) lam.parts =
      if d = 0 then 1 else 0 := by
    rw [monomialSymmetric_eq_sum lam.parts hp]
    have hs (a : Fin 0 →₀ ℕ) : exponentParts a = 0 := by
      have ha : a = 0 := Finsupp.ext (fun i => Fin.elim0 i)
      simp [ha, exponentParts]
    by_cases hd : d = 0
    · subst d
      have he : exponentVectors (Fin 0) lam.parts = {0} := by
        ext a
        have ha : a = 0 := Finsupp.ext (fun i => Fin.elim0 i)
        simp [ha, mem_exponentVectors, hs]
      rw [he, Finset.sum_singleton, ite_eq_left rfl, monomial_zero', C_1]
    · have he : exponentVectors (Fin 0) lam.parts = ∅ := by
        ext a
        simp only [Finset.notMem_empty, iff_false, mem_exponentVectors, hs]
        intro h
        exact hd ((congrArg Multiset.sum h).trans lam.parts_sum).symm
      rw [he, Finset.sum_empty, ite_eq_right hd]
  have hpoly : Specs.elementaryExpression 0 lam.parts = if d = 0 then 1 else 0 := by
    have hs : Specs.elementarySubstitution 0 = AlgHom.id F₂ _ := by
      ext i
      exact Fin.elim0 i
    have he := (elementaryExpression_spec 0 lam.parts).1
    rw [hs, AlgHom.id_apply] at he
    exact he.trans hnom
  change (aeval (Fin.elim0 : Fin 0 → Cohomology X))
    (Specs.elementaryExpression 0 lam.parts) = _
  rw [hpoly]
  split <;> simp

private def classFromTotal {Y : TopCat.{u}} (r : ℕ) (c : Cohomology Y) (lam : Multiset ℕ) :
    Cohomology Y :=
  (aeval fun i : Fin r => homogeneous (i.val + 1) (c (i.val + 1)))
    (elementaryExpression r lam)

private theorem bundleClass_eq_fromTotal {Y : Type u} [TopologicalSpace Y]
    {I : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {d : ℕ} (lam : Nat.Partition d) :
    bundleClass B lam = classFromTotal (m + 1) (totalClass B) lam.parts := by
  unfold classFromTotal
  simp only [bundleClass, totalClass_component, elementaryExpression]

private theorem homogeneous_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    (i : ℕ) (a : H F₂ Y i) :
    totalPullback f (homogeneous i a) = homogeneous i (hPullback F₂ f i a) :=
  cupRing.pullback_homogeneous f i a

private theorem classFromTotal_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) (r : ℕ)
    (c : Cohomology Y) (lam : Multiset ℕ) :
    totalPullback f (classFromTotal r c lam) =
      classFromTotal r (totalPullback f c) lam := by
  unfold classFromTotal
  change (cupRing.pullback f) (aeval _ _) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  change totalPullback f (homogeneous (i.val+1) (c (i.val+1))) =
    homogeneous (i.val+1) (totalPullback f c (i.val+1))
  exact (homogeneous_pullback f (i.val+1) _).trans
    (congrArg (homogeneous (X := X) (i.val+1)) (totalPullback_component f c (i.val+1)).symm)

private theorem bundleClass_pullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {I : Type v} {J : Type w} {E : X → Type u} {F : Y → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (A : MetricBundle m I E) (B : MetricBundle m J F) (f : C(X, Y))
    (g : MetricBundleMap A B f) {d : ℕ} (lam : Nat.Partition d) :
    bundleClass A lam = totalPullback (TopCat.ofHom f) (bundleClass B lam) := by
  rw [bundleClass_eq_fromTotal, bundleClass_eq_fromTotal, classFromTotal_pullback,
    JointGeometry.WhitneySum.totalClass_pullback JointGeometry.Flags.whitneyNatural A B f g]

private theorem flag_total_roots {X : Type u} [TopologicalSpace X]
    {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m I E) :
    ∃ a : Fin (m + 1) → H F₂ (TopCat.of (FlagSpace B)) 1,
      totalPullback (flagProjection B) (totalClass B) =
        (List.ofFn fun i => 1 + homogeneous 1 (a i)).prod := by
  let f := (flagProjection B).hom
  let := pullbackGroup (E := E) (f : FlagSpace B → X)
  let := pullbackModule (E := E) (f : FlagSpace B → X)
  let P := pullbackMetricBundle B f
  let S := JointGeometry.WhitneySum.flagLineSplitting JointGeometry.Flags.flagSplitting B
  change ∃ a : Fin (m+1) → H F₂ (TopCat.of (FlagSpace B)) 1,
    totalPullback (TopCat.ofHom f) (totalClass B) = (List.ofFn fun i => 1 + homogeneous 1 (a i)).prod
  rw [← JointGeometry.WhitneySum.totalClass_pullback JointGeometry.Flags.whitneyNatural
    P B f (JointGeometry.WhitneySum.metricPullbackMap B f)]
  exact ⟨_, JointGeometry.WhitneySum.split_orthogonal JointGeometry.Flags.eulerRelation P S⟩

private theorem classFromTotal_roots {X : TopCat.{u}} {r : ℕ} (a : Fin r → H F₂ X 1)
    (lam : Multiset ℕ) :
    classFromTotal r (List.ofFn fun i => 1 + homogeneous 1 (a i)).prod lam =
      (aeval fun i => homogeneous 1 (a i)) (monomialSymmetric (Fin r) lam) := by
  change _ = (aeval fun i => homogeneous 1 (a i)) (Specs.monomialSymmetric (Fin r) lam)
  rw [← (elementaryExpression_spec r lam).1, Specs.elementarySubstitution,
    MvPolynomial.comp_aeval_apply]
  unfold classFromTotal
  congr 2
  funext i
  rw [JointGeometry.WhitneySum.homogeneous_elementarySymmetric]
  simp only [esymm, map_sum, map_prod, aeval_X]

private theorem graded_root_product {X : TopCat.{u}} {ι : Type v}
    (a : ι → H F₂ X 1) (s : Multiset ι) :
    ∃ c : H F₂ X s.card, (s.map fun j => homogeneous 1 (a j)).prod = homogeneous s.card c := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨cohomologyUnit X, rfl⟩
  | cons j s ih =>
    obtain ⟨c, hc⟩ := ih
    have he : 1 + s.card = (j ::ₘ s).card := by simp [Nat.add_comm]
    refine ⟨he ▸ (cupRing.ring X).product 1 s.card (a j) c, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, hc]
    let := (cupRing.ring X).gradedRing
    rw [DirectSum.of_mul_of, (cupRing.ring X).product_eq]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    exact Sigma.ext he (eqRec_heq he _).symm

private theorem eval_root_monomial_graded {X : TopCat.{u}} {ι : Type v} [Fintype ι]
    (a : ι → H F₂ X 1) (lam : Multiset ℕ) :
    ∃ c : H F₂ X lam.sum,
      (aeval fun j => homogeneous 1 (a j)) (monomialSymmetric ι lam) =
        homogeneous lam.sum c := by
  classical
  let e : MvPolynomial ι F₂ →ₐ[F₂] Cohomology X := aeval fun j => homogeneous 1 (a j)
  change ∃ c : H F₂ X lam.sum, e (monomialSymmetric ι lam) = homogeneous lam.sum c
  simp only [monomialSymmetric, msymm, map_sum,
    ← Multiset.prod_hom, Multiset.map_map, Function.comp_def, e, aeval_X]
  choose c hc using fun s : {s : Sym ι lam.sum //
      Nat.Partition.ofSym s = Nat.Partition.ofMultiset lam} =>
    graded_root_product a s.val.val
  -- The witness from each degree-many multiset lies in the same homogeneous piece.
  let c' (s : {s : Sym ι lam.sum //
      Nat.Partition.ofSym s = Nat.Partition.ofMultiset lam}) : H F₂ X lam.sum :=
    s.val.property ▸ c s
  refine ⟨∑ s, c' s, ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [hc s]
  exact DirectSum.of_eq_of_gradedMonoid_eq
    (Sigma.ext s.val.property (eqRec_heq s.val.property _).symm)

set_option maxHeartbeats 850000 in
theorem bundleDegree : Specs.bundleDegree_type.{u,v} := by
  intro X _ I E _ _ m _ B d lam
  let f := flagProjection B
  apply JointGeometry.WhitneySum.flag_totalPullback_injective JointGeometry.Flags.flagInjective B
  obtain ⟨a, ha⟩ := flag_total_roots B
  have h : ∃ c : H F₂ (TopCat.of (FlagSpace B)) d,
      totalPullback f (bundleClass B lam) = homogeneous d c := by
    rw [bundleClass_eq_fromTotal, classFromTotal_pullback, ha, classFromTotal_roots]
    obtain ⟨c, hc⟩ := eval_root_monomial_graded a lam.parts
    exact ⟨lam.parts_sum ▸ c, hc.trans (DirectSum.of_eq_of_gradedMonoid_eq
      (Sigma.ext lam.parts_sum (eqRec_heq lam.parts_sum _).symm))⟩
  obtain ⟨c, hc⟩ := h
  rw [homogeneous_pullback, ← totalPullback_component, hc, DirectSum.of_eq_same]

private theorem classFromTotal_zeroExtension {X : TopCat.{u}} (r k : ℕ)
    (c : Cohomology X) (lam : Multiset ℕ) (h : ∀ i, r < i → c i = 0) :
    classFromTotal (r+k) c lam = classFromTotal r c lam := by
  change (aeval _) (elementaryExpression (r+k) lam) = _
  conv_rhs =>
    rw [classFromTotal]
    change (aeval _) (Specs.elementaryExpression r lam)
    rw [← zeroExtension r k lam, comp_aeval_apply]
  congr 2
  funext i
  by_cases hi : i.val < r
  · simp [hi]
  · simp [hi, h (i.val + 1) (by omega)]

theorem bundleClass_metric_independent {X : Type u} [TopologicalSpace X]
    {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (A B : MetricBundle m I E) {d : ℕ} (lam : Nat.Partition d) :
    bundleClass A lam = bundleClass B lam := by
  rw [bundleClass_eq_fromTotal, bundleClass_eq_fromTotal,
    JointGeometry.WhitneySum.totalClass_metric_independent JointGeometry.Flags.whitneyNatural
      JointGeometry.Flags.whitneyNatural A B]

theorem bundleClass_stabilization {Y : Type u} [TopologicalSpace Y]
    {m n : ℕ} {E F : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun y => E y × F y))]
    {I J K : Type v}
    (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun y => E y × F y))
    (hs : JointGeometry.WhitneySum.Specs.IsSumTopology
      (X := Y) (m := m) (n := n) (E := E) (F := F))
    (ht : JointGeometry.WhitneySum.Specs.IsTrivial (E := F) n) {d : ℕ} (lam : Nat.Partition d) :
    bundleClass D lam = bundleClass B lam := by
  rw [bundleClass_eq_fromTotal, bundleClass_eq_fromTotal,
    JointGeometry.WhitneySum.stabilization B C D hs ht]
  have hr : (m+n+1)+1 = (m+1)+(n+1) := by omega
  rw [hr, classFromTotal_zeroExtension]
  intro i hi
  rw [totalClass_component]
  simp [whitneyValue, show i ≠ 0 by omega, show ¬ i ≤ m+1 by omega]

open private continuous_sameFibrePairing from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

/-- Continuous fiberwise linear identifications need not preserve the
original metrics for naturality of the characteristic class. -/
theorem bundleClass_pullback_of_linear {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {I : Type v} {J : Type w} {E : X → Type u} {F : Y → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (A : MetricBundle m I E) (B : MetricBundle m J F) (f : C(X, Y))
    (g : ∀ x, E x ≃ₗ[ℝ] F (f x))
    (hg : Continuous (fun p : TotalSpace (Euclidean (m+1)) E =>
      (⟨f p.proj, g p.proj p.2⟩ : TotalSpace (Euclidean (m+1)) F)))
    {d : ℕ} (lam : Nat.Partition d) :
    bundleClass A lam = totalPullback (TopCat.ofHom f) (bundleClass B lam) := by
  let A' : MetricBundle m I E :=
    { A with
      metric := fun x => (B.metric (f x)).compl₁₂ (g x).toLinearMap (g x).toLinearMap
      symmetric := fun x a b => B.symmetric (f x) (g x a) (g x b)
      positive := fun x a ha => B.positive (f x) (g x a) (fun h => ha ((g x).map_eq_zero_iff.mp h))
      continuousMetric := by
        intro i
        let Z := (A.chart i).baseSet × Euclidean (m+1) × Euclidean (m+1)
        let a (p : Z) := (A.chart i).symm p.1.val p.2.1
        let b (p : Z) := (A.chart i).symm p.1.val p.2.2
        have ha : Continuous (fun p : Z => (⟨p.1.val, a p⟩ : TotalSpace (Euclidean (m+1)) E)) :=
          (A.chart i).continuousOn_symm.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
            (fun p => ⟨p.1.property, Set.mem_univ _⟩)
        have hb : Continuous (fun p : Z => (⟨p.1.val, b p⟩ : TotalSpace (Euclidean (m+1)) E)) :=
          (A.chart i).continuousOn_symm.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
            (fun p => ⟨p.1.property, Set.mem_univ _⟩)
        exact continuous_sameFibrePairing B (fun p : Z => ⟨f p.1.val, g p.1.val (b p)⟩)
          (fun p => g p.1.val (a p)) (hg.comp hb) (hg.comp ha) }
  let g' : MetricBundleMap A' B f := ⟨g, fun _ _ _ => rfl, hg⟩
  exact (bundleClass_metric_independent A A' lam).trans (bundleClass_pullback A' B f g' lam)

private theorem classFromTotal_mul_roots {Y : TopCat.{u}} {r s : ℕ}
    (a : Fin r → H F₂ Y 1) (b : Fin s → H F₂ Y 1) (lam : Multiset ℕ) (hp : 0 ∉ lam) :
    let ca : Cohomology Y := (List.ofFn fun i => 1 + homogeneous 1 (a i)).prod
    let cb : Cohomology Y := (List.ofFn fun i => 1 + homogeneous 1 (b i)).prod
    classFromTotal (r + s) (ca * cb) lam =
      ∑ mu ∈ lam.powerset.toFinset, classFromTotal r ca mu * classFromTotal s cb (lam - mu) := by
  dsimp only
  have happ (f : H F₂ Y 1 → Cohomology Y) :
      f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def]
  have h : (List.ofFn fun i => 1 + homogeneous 1 (Fin.append a b i)).prod =
      (List.ofFn fun i => 1 + homogeneous 1 (a i)).prod *
        (List.ofFn fun i => 1 + homogeneous 1 (b i)).prod := by
    change (List.ofFn ((fun z => 1 + homogeneous 1 z) ∘ Fin.append a b)).prod = _
    rw [happ (fun z => (1 : Cohomology Y) + homogeneous 1 z), List.ofFn_fin_append, List.prod_append]
    rfl
  rw [← h, classFromTotal_roots]
  change (aeval (homogeneous 1 ∘ Fin.append a b)) (monomialSymmetric (Fin (r+s)) lam) = _
  rw [happ (homogeneous 1), monomialSymmetric_eval_append _ _ _ hp]
  simp only [classFromTotal_roots]
  rfl

private theorem pullback_root_product {X Y : TopCat.{u}} (g : Y ⟶ X) {r : ℕ}
    (a : Fin r → H F₂ X 1) :
    totalPullback g (List.ofFn fun i => 1 + homogeneous 1 (a i)).prod =
      (List.ofFn fun i => 1 + homogeneous 1 (hPullback F₂ g 1 (a i))).prod := by
  rw [List.prod_ofFn, List.prod_ofFn, map_prod (totalPullback g)]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_add (totalPullback g), map_one (totalPullback g), homogeneous_pullback]

private theorem classFromTotal_sum_of_common_roots {X Y Z : TopCat.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y)
    (hf : Function.Injective (totalPullback f)) (hg : Function.Injective (totalPullback g))
    (x y : Cohomology X) {r s : ℕ} (a : Fin r → H F₂ Z 1) (b : Fin s → H F₂ Z 1)
    (ha : totalPullback g (totalPullback f x) =
      (List.ofFn fun i => 1 + homogeneous 1 (a i)).prod)
    (hb : totalPullback g (totalPullback f y) =
      (List.ofFn fun i => 1 + homogeneous 1 (b i)).prod)
    (lam : Multiset ℕ) (hp : 0 ∉ lam) :
    classFromTotal (r+s) (x*y) lam =
      ∑ mu ∈ lam.powerset.toFinset, classFromTotal r x mu * classFromTotal s y (lam-mu) := by
  apply hf
  apply hg
  simp_rw [map_sum, map_mul, classFromTotal_pullback, map_mul, ha, hb]
  exact classFromTotal_mul_roots a b lam hp

set_option maxHeartbeats 1100000 in
theorem bundleSum : Specs.bundleSum_type.{u,v} := by
  intro X _ m n E F _ _ _ _ _ _ _ I J K B C D hD d lam
  classical
  let f := (flagProjection B).hom
  let := pullbackGroup (E := F) (f : FlagSpace B → X)
  let := pullbackModule (E := F) (f : FlagSpace B → X)
  let C₁ := pullbackMetricBundle C f
  let g := flagProjection C₁
  obtain ⟨a, ha⟩ := flag_total_roots B
  obtain ⟨b, hb⟩ := flag_total_roots C₁
  have hC : totalClass C₁ = totalPullback (flagProjection B) (totalClass C) :=
    JointGeometry.WhitneySum.totalClass_pullback JointGeometry.Flags.whitneyNatural
      C₁ C f (JointGeometry.WhitneySum.metricPullbackMap C f)
  have hB : totalPullback g (totalPullback (flagProjection B) (totalClass B)) =
      (List.ofFn fun i => 1 + homogeneous 1 (hPullback F₂ g 1 (a i))).prod :=
    (congrArg (totalPullback g) ha).trans (pullback_root_product g a)
  have hCg : totalPullback g (totalPullback (flagProjection B) (totalClass C)) =
      (List.ofFn fun i => 1 + homogeneous 1 (b i)).prod :=
    (congrArg (totalPullback g) hC.symm).trans hb
  have hr : (m+n+1)+1 = (m+1)+(n+1) := by omega
  have hp : 0 ∉ lam.parts := fun h => (Nat.lt_irrefl 0) (lam.parts_pos h)
  have htotal := JointGeometry.WhitneySum.directSum B C D hD
  have hf_inj : Function.Injective (totalPullback (flagProjection B)) :=
    JointGeometry.WhitneySum.flag_totalPullback_injective JointGeometry.Flags.flagInjective B
  have hg_inj : Function.Injective (totalPullback g) :=
    JointGeometry.WhitneySum.flag_totalPullback_injective JointGeometry.Flags.flagInjective C₁
  have hDef := @bundleClass_eq_fromTotal X _ K (fun y => E y × F y)
    _ _ (m+n+1) _ D d lam
  let cD : Cohomology (TopCat.of X) := totalClass D
  have hRank := congrArg (fun rank => classFromTotal rank cD lam.parts) hr
  have hProd := congrArg (fun c : Cohomology (TopCat.of X) =>
    classFromTotal ((m+1)+(n+1)) c lam.parts) htotal
  have hstable := Eq.trans hDef (Eq.trans hRank hProd)
  have hformula :=
    classFromTotal_sum_of_common_roots
      (X := TopCat.of X) (Y := TopCat.of (FlagSpace B)) (Z := TopCat.of (FlagSpace C₁))
      (r := m+1) (s := n+1) (flagProjection B) g hf_inj hg_inj
      (totalClass B) (totalClass C) (fun i => hPullback F₂ g 1 (a i)) b hB hCg lam.parts hp
  refine hstable.trans (hformula.trans ?_)
  apply Finset.sum_congr rfl
  intro mu hmu
  have hm : mu ≤ lam.parts := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hmu)
  have hm' : lam.parts - mu ≤ lam.parts := Multiset.sub_le_self _ _
  have parts_eq (nu : Multiset ℕ) (hn : nu ≤ lam.parts) :
      (Nat.Partition.ofMultiset nu).parts = nu :=
    Multiset.filter_eq_self.mpr (fun _ h eq => hp (Multiset.mem_of_le hn (eq ▸ h)))
  exact congrArg₂ (· * ·)
    ((congrArg (classFromTotal (m+1) (totalClass B)) (parts_eq mu hm).symm).trans
      (bundleClass_eq_fromTotal B (Nat.Partition.ofMultiset mu)).symm)
    ((congrArg (classFromTotal (n+1) (totalClass C)) (parts_eq _ hm').symm).trans
      (bundleClass_eq_fromTotal C (Nat.Partition.ofMultiset (lam.parts - mu))).symm)

private theorem bundleClass_empty {X : Type u} [TopologicalSpace X]
    {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m I E) :
    bundleClass B (Nat.Partition.ofMultiset 0) = 1 := by
  classical
  have hz : Specs.monomialSymmetric (Fin (m+1)) 0 = 1 := by
    let : DecidableEq (Fin (m+1)) := fun a b => Classical.propDecidable (a = b)
    unfold Specs.monomialSymmetric
    exact msymm_zero (Fin (m+1)) F₂
  have he : Specs.elementaryExpression (m+1) 0 = 1 :=
    ((elementaryExpression_spec (m+1) 0).2 1 (by rw [map_one, hz])).symm
  simp only [bundleClass, Nat.Partition.ofMultiset_parts,
    Multiset.filter_zero, he, map_one]

theorem powerSumAdd : Specs.powerSumAdd_type.{u,v} := by
  intro X _ m n E F _ _ _ _ _ _ _ I J K B C D hD e he
  classical
  change Specs.bundleClass D (Nat.Partition.indiscrete e) =
    Specs.bundleClass B (Nat.Partition.indiscrete e) + Specs.bundleClass C (Nat.Partition.indiscrete e)
  rw [bundleSum B C D hD, Nat.Partition.indiscrete_parts he.ne']
  rw [show ({e} : Multiset ℕ).powerset.toFinset = {0, {e}} by
    ext mu
    simp]
  have hne : (0 : Multiset ℕ) ≠ {e} := by simp
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, tsub_zero, tsub_self,
    show Specs.bundleClass B (Nat.Partition.ofMultiset 0) = 1 from bundleClass_empty B,
    show Specs.bundleClass C (Nat.Partition.ofMultiset 0) = 1 from bundleClass_empty C,
    one_mul, mul_one]
  rw [add_comm]
  rfl

open JointGeometry.Smooth (Manifold)
open SmoothManifolds (ModelKind)
open SmoothManifolds.TensorData (IsLocalDiffeomorphism)
open SmoothManifolds.Tensors (localDiffeomorphismDifferential localDiffeomorphismDifferential_spec)
open P202.MetricData (tangentStructure tangentRealization)

private theorem continuous_of_smooth {n m : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Manifold n a X} {T : Manifold m b Y}
    {f : X → Y} (hf : SmoothManifolds.MapData.IsSmoothMap S T f) : Continuous f :=
  continuous_iff_continuousAt.mpr (fun x => (hf x).1)

set_option maxHeartbeats 550000 in
theorem tangentClass_localDiffeomorphism
    {d : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Manifold d a X) (T : Manifold d b Y)
    (f : X → Y) (hf : IsLocalDiffeomorphism S T f) (lam : Nat.Partition d) :
    tangentClass S lam =
      totalPullback (TopCat.ofHom (⟨f, continuous_of_smooth hf.1⟩ : C(X, Y))) (tangentClass T lam) := by
  cases d with
  | zero =>
    change (1 : Cohomology (TopCat.of X)) = totalPullback _ (1 : Cohomology (TopCat.of Y))
    exact (map_one (totalPullback _)).symm
  | succ m =>
    let R := tangentRealization S
    let Q := tangentRealization T
    let := R.space.topology
    let := Q.space.topology
    let := (tangentStructure S).topology
    let := (tangentStructure T).topology
    let g := Classical.choice (Geo0702.exists_riemannianMetric S)
    let h := Classical.choice (Geo0702.exists_riemannianMetric T)
    let A := (Geo0702.Spin.Projectivization.underlyingMetricBundle R.space.bundle g).val
    let B := (Geo0702.Spin.Projectivization.underlyingMetricBundle Q.space.bundle h).val
    let L := localDiffeomorphismDifferential S T f hf
    have hL := SmoothManifolds.TangentBundle.map_smooth S T (tangentStructure S)
      (tangentStructure T) f hf.1 (fun p => (L p).toLinearMap)
      (localDiffeomorphismDifferential_spec S T f hf)
    change bundleClass A lam = totalPullback _ (bundleClass B lam)
    apply bundleClass_pullback_of_linear A B _ L
    exact (continuous_of_smooth Q.smooth_from_original).comp
      ((continuous_of_smooth hL).comp (continuous_of_smooth R.smooth_to_original))

end Cohomology

end

end JointGeometry.Characteristic.BundleAlgebra
