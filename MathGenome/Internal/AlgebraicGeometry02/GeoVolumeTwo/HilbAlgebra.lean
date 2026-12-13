import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Dimension.Finrank
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbAlgebra
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Basis.VectorSpace
noncomputable section
open MvPolynomial TensorProduct
universe u
namespace GeoVolumeTwo.HilbAlgebra
variable {r s d : ℕ} {k R S : Type u} [Field k] [CommRing R] [CommRing S]
variable {w : Fin d → Exp r} {c : Coord r d → R}

@[simp] lemma red_word (m : Exp r) (i : Fin d) :
    reduceWord c i (word R m) = c (m,i) :=
  (basisMonomials (Fin r) R).constr_basis R (fun n => c (n,i)) m

lemma mono (m : Exp r) (a : R) : monomial m a = a • word R m := by
  simp [word, MvPolynomial.smul_monomial]

lemma mul_word (m n : Exp r) : word R m * word R n = word R (m+n) := by
  simp [word]

lemma red_map (g : R →+* S) (p : Poly R r) (i : Fin d) :
    reduceWord (g ∘ c) i (MvPolynomial.map g p) = g (reduceWord c i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial m a => rw [map_monomial, mono, mono m a]; simp

variable [Algebra k R] {f : Fin s → Poly k r}

lemma red_mul (h : Equations f w c) (p q : Poly R r) (i : Fin d) :
    reduceWord c i (p*q) = ∑ j, reduceWord c j p * reduceWord c i (word R (w j)*q) := by
  induction p using MvPolynomial.induction_on' with
  | add p t hp ht => simp [add_mul,hp,ht,Finset.sum_add_distrib]
  | monomial m a =>
    rw [mono, smul_mul_assoc, map_smul]
    simp only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    induction q using MvPolynomial.induction_on' with
    | add q t hq ht => simp [mul_add,hq,ht,Finset.sum_add_distrib]
    | monomial n b =>
      rw [mono]
      simp only [mul_smul_comm, map_smul, mul_word, red_word, smul_eq_mul, h.2.1 m n,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def family (h : Equations f w c) : Ideal (Poly R r) where
  carrier := {p | ∀ i, reduceWord c i p = 0}
  zero_mem' := fun i => map_zero _
  add_mem' := by
    intro p q hp hq i
    rw [map_add, hp i, hq i, add_zero]
  smul_mem' := by
    intro q p hp i
    rw [smul_eq_mul, mul_comm, red_mul h]
    simp [show ∀ j, reduceWord c j p = 0 from hp]

lemma red_sum (h : Equations f w c) (a : Fin d → R) (i : Fin d) :
    reduceWord c i (∑ j, a j • word R (w j)) = a i := by
  simp [map_sum, h.1]

lemma relation (h : Equations f w c) (p : Poly R r) :
    p - ∑ j, reduceWord c j p • word R (w j) ∈ family h := by
  intro i
  rw [map_sub,red_sum h,sub_self]



lemma mk_sum (I : Ideal (Poly R r)) (a : Fin d → R) :
    Ideal.Quotient.mk I (∑ j, a j • word R (w j)) = ∑ j, a j • images I w j := by
  simp only [images, ← Ideal.Quotient.mkₐ_eq_mk R, map_sum, map_smul]

lemma based_family (h : Equations f w c) : Based (family h) w := by
  have li : LinearIndependent R (images (family h) w) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    rw [← mk_sum, Ideal.Quotient.eq_zero_iff_mem] at ha
    exact (red_sum h a i).symm.trans (ha i)
  have sp : ⊤ ≤ Submodule.span R (Set.range (images (family h) w)) := by
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq.mpr (relation h p), mk_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  exact ⟨Module.Basis.mk li sp, Module.Basis.mk_apply li sp⟩

lemma map_eqs [Algebra k S] (h : Equations f w c) (g : R →ₐ[k] S) :
    Equations f w (g ∘ c) := by
  refine ⟨fun j i => by simp [h.1, apply_ite g], fun m n i => by simp [h.2.1 m n], ?_⟩
  intro j i
  have e := red_map (c := c) g.toRingHom (MvPolynomial.map (algebraMap k R) (f j)) i
  rw [MvPolynomial.map_map, show g.toRingHom.comp (algebraMap k R) = algebraMap k S from
    RingHom.ext (fun a => g.commutes a), h.2.2, map_zero] at e
  exact e

lemma map_family [Algebra k S] (h : Equations f w c) (g : R →ₐ[k] S) :
    (family h).map (MvPolynomial.map g.toRingHom) = family (map_eqs h g) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp i
    exact (red_map (c := c) g.toRingHom p i).trans (by rw [hp i, map_zero])
  · let I := (family h).map (MvPolynomial.map g.toRingHom)
    have aux (p : Poly S r) :
        p - ∑ j, reduceWord (g ∘ c) j p • word S (w j) ∈ I := by
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
        exact I.add_mem hp hq
      | monomial m a =>
        have hm := Ideal.mem_map_of_mem (MvPolynomial.map g.toRingHom) (relation h (word R m))
        simp only [red_word, ← mono, map_sub, map_sum] at hm
        simp only [word, map_monomial, map_one] at hm
        simp_rw [mono (R := S) (w _)] at hm
        rw [mono]
        simp only [map_smul, red_word, Function.comp_apply, smul_eq_mul, ← smul_smul,
          ← Finset.smul_sum, ← smul_sub]
        exact I.smul_of_tower_mem a hm
    intro p hp
    have z : ∀ i, reduceWord (g ∘ c) i p = 0 := hp
    have e := aux p
    simp only [z, zero_smul, Finset.sum_const_zero, sub_zero] at e
    exact e



lemma recover {I : Ideal (Poly R r)} (hf : Satisfies f I) (hb : Based I w) :
    ∃ c : Coord r d → R, ∃ h : Equations f w c, family h = I := by
  obtain ⟨b,hb⟩ := hb
  let q := Ideal.Quotient.mkₐ R I
  let a (m : Exp r) := q (word R m)
  let c : Coord r d → R := fun p => b.coord p.2 (a p.1)
  have hc (i : Fin d) (p : Poly R r) : reduceWord c i p = b.coord i (q p) := by
    induction p using MvPolynomial.induction_on' with
    | add p t hp ht => rw [map_add, hp, ht, map_add, map_add]
    | monomial m z => rw [mono, map_smul, map_smul, map_smul, red_word]
  have e (j) : a (w j) = b j := (hb j).symm
  have mul (m n) : a (m+n) = a m * a n := by simp [a, ← mul_word]
  have h : Equations f w c := by
    refine ⟨fun j i => by simp [c,e,Finsupp.single_apply], ?_, ?_⟩
    · intro m n i
      change b.coord i (a (m+n)) = ∑ j, c (m,j) * b.coord i (a (w j+n))
      simp only [mul, e]
      conv_lhs => rw [← b.sum_repr (a m), Finset.sum_mul, map_sum]
      simp [smul_mul_assoc,c]
    · intro j i
      rw [hc, show q _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hf j), map_zero]
  refine ⟨c,h,?_⟩
  ext p
  change (∀ i, reduceWord c i p = 0) ↔ p ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem, b.ext_elem_iff]
  simp [hc,q]

lemma family_inj {c' : Coord r d → R} (h : Equations f w c) (h' : Equations f w c')
    (e : family h = family h') : c = c' := by
  funext ⟨m,i⟩
  have a := relation h (word R m)
  rw [e] at a
  have b := a i
  rw [map_sub, red_sum h', red_word, red_word, sub_eq_zero] at b
  exact b.symm


def identities (f : Fin s → Poly k r) (w : Fin d → Exp r) :
    Ideal (MvPolynomial (Coord r d) k) :=
  ⨅ (T : Type u) (_ : CommRing T) (_ : Algebra k T) (y : Coord r d → T)
    (_ : Equations f w y), RingHom.ker (aeval y)

lemma vanishes (h : Equations f w c) (p) (hp : p ∈ identities f w) : aeval c p = 0 :=
  (iInf_le_of_le R (iInf_le_of_le (inferInstance : CommRing R)
    (iInf_le_of_le (inferInstance : Algebra k R) (iInf_le_of_le c
      (iInf_le _ h)))) : identities f w ≤ RingHom.ker (aeval c)) hp

abbrev ChartRing (f : Fin s → Poly k r) (w : Fin d → Exp r) :=
  MvPolynomial (Coord r d) k ⧸ identities f w

def univ (f : Fin s → Poly k r) (w : Fin d → Exp r) (a : Coord r d) : ChartRing f w :=
  Ideal.Quotient.mk (identities f w) (X a)

lemma lift_coords (h : Equations f w c) :
    ∃! φ : ChartRing f w →ₐ[k] R, ∀ a, φ (univ f w a) = c a := by
  let g := Ideal.Quotient.liftₐ (identities f w) (aeval c) (vanishes h)
  have hg (a) : g (univ f w a) = c a := aeval_X c a
  refine ⟨g, hg, fun φ hφ => ?_⟩
  have e : φ.comp (Ideal.Quotient.mkₐ k (identities f w)) =
      g.comp (Ideal.Quotient.mkₐ k (identities f w)) :=
    MvPolynomial.algHom_ext fun a => (hφ a).trans (hg a).symm
  apply AlgHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun e p

lemma check_all {x y : ChartRing f w}
    (e : ∀ (T : Type u) [CommRing T] [Algebra k T] (φ : ChartRing f w →ₐ[k] T),
      Equations f w (φ ∘ univ f w) → φ x = φ y) : x = y := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  simp only [identities, Ideal.mem_iInf, RingHom.mem_ker, map_sub, sub_eq_zero]
  intro T _ _ z hz
  let g := Ideal.Quotient.liftₐ (identities f w) (aeval z) (vanishes hz)
  have hg : g ∘ univ f w = z := funext fun a => aeval_X z a
  exact e T g (hg.symm ▸ hz : Equations f w (g ∘ univ f w))

lemma univ_eqs (f : Fin s → Poly k r) (w : Fin d → Exp r) :
    Equations f w (univ f w) := by
  refine ⟨fun j i => check_all ?_, fun m n i => check_all ?_, fun j i => check_all ?_⟩
  · intro T _ _ φ h
    simpa [apply_ite φ] using h.1 j i
  · intro T _ _ φ h
    simpa using h.2.1 m n i
  · intro T _ _ φ h
    change φ.toRingHom _ = φ.toRingHom 0
    rw [map_zero, ← red_map (c := univ f w) φ.toRingHom,
      MvPolynomial.map_map, show φ.toRingHom.comp (algebraMap k (ChartRing f w)) = algebraMap k T from
        RingHom.ext (fun a => φ.commutes a)]
    exact h.2.2 j i


lemma gen (f : Fin s → Poly k r) (w : Fin d → Exp r) :
    Algebra.adjoin k (univ f w '' parameters w) = ⊤ := by
  let B := Algebra.adjoin k (univ f w '' parameters w)
  let x := univ f w
  have z (m : Exp r) (i : Fin d) (h : (m,i) ∈ parameters w) : x (m,i) ∈ B :=
    Algebra.subset_adjoin ⟨_,h,rfl⟩
  have plus (m n : Exp r) (hm : ∀ i, x (m,i) ∈ B) (hn : ∀ i, x (n,i) ∈ B)
      (i : Fin d) : x (m+n,i) ∈ B := by
    have H : Equations f w x := univ_eqs f w
    rw [H.2.1]
    apply B.sum_mem
    intro j _
    apply B.mul_mem (hm j)
    rw [add_comm, H.2.1]
    exact B.sum_mem fun l _ => B.mul_mem (hn l) (z _ _ (Or.inr (Or.inr ⟨l,j,rfl⟩)))
  have zero (i) := z 0 i (Or.inl rfl)
  have allx (m : Exp r) : ∀ i, x (m,i) ∈ B := by
    induction m using Finsupp.induction_linear with
    | zero => exact zero
    | add m n hm hn => exact plus m n hm hn
    | single a n =>
      induction n with
      | zero => simpa using zero
      | succ n ih =>
        rw [Finsupp.single_add]
        exact plus _ _ ih (fun i => z _ i (Or.inr (Or.inl ⟨a,rfl⟩)))
  apply top_unique
  intro y hy; clear hy
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mkₐ k (identities f w) p ∈ B
  induction p using MvPolynomial.induction_on with
  | C a => exact B.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p n hp => rw [map_mul]; exact B.mul_mem hp (allx n.1 n.2)

lemma finite_parameters (w : Fin d → Exp r) : (parameters w).Finite := by
  apply Set.Finite.subset ((Set.finite_range (fun _ : Unit => (0 : Exp r)) |>.union
    ((Set.finite_range (fun a : Fin r => Finsupp.single a (1 : ℕ))).union
      (Set.finite_range (fun p : Fin d × Fin d => w p.1 + w p.2)))).prod
        (Set.finite_univ (α := Fin d)))
  rintro ⟨m,i⟩ h
  refine ⟨?_,Set.mem_univ _⟩
  rcases h with h|⟨a,h⟩|⟨j,l,h⟩
  · exact Or.inl ⟨(),h.symm⟩
  · exact Or.inr (Or.inl ⟨a,h.symm⟩)
  · exact Or.inr (Or.inr ⟨(j,l),h.symm⟩)

theorem chart : Specs.GeoVolumeTwo.HilbAlgebra.chart.{u} := by
  intro r s d k _ f w
  have h := univ_eqs f w
  have g := gen f w
  refine ⟨ChartRing f w, inferInstance, inferInstance, univ f w, family h,
    ⟨Subalgebra.fg_def.mpr ⟨_,(finite_parameters w).image _,g⟩⟩,g,h,h.2.2,
    based_family h, ?_, ?_, ?_⟩
  · intro R _ _ c
    refine ⟨lift_coords, ?_⟩
    rintro ⟨φ,hφ,_⟩
    rw [← show φ ∘ univ f w = c from funext hφ]
    exact map_eqs h φ
  · intro R _ _ φ p
    rw [map_family]
    rfl
  · intro R _ _ I
    constructor
    · rintro ⟨hf,hb⟩
      obtain ⟨c,hc,rfl⟩ := recover hf hb
      obtain ⟨φ,hφ,u⟩ := lift_coords hc
      refine ⟨φ,?_,fun ψ hψ => u ψ ?_⟩
      · dsimp only; rw [map_family]
        have e : φ ∘ univ f w = c := funext hφ
        subst c
        rfl
      · dsimp only at hψ; rw [map_family] at hψ
        exact congrFun (family_inj _ _ hψ)
    · rintro ⟨φ,rfl,_⟩
      rw [map_family]
      exact ⟨(map_eqs h φ).2.2,based_family _⟩


open Module


section
variable {M : Type u} [AddCommGroup M] [Module R M]
variable (S) [Algebra R S]

lemma span_change (v : Fin d → M) :
    Subsingleton (S ⊗[R] (M ⧸ Submodule.span R (Set.range v))) ↔
      Submodule.span S (Set.range fun i => (1 : S) ⊗ₜ[R] v i) = ⊤ := by
  change _ ↔ Submodule.span S (Set.range ((TensorProduct.mk R S M 1) ∘ v)) = ⊤
  rw [Set.range_comp]
  rw [← Submodule.baseChange_span, (tensorQuotientEquiv S _).subsingleton_congr,
    Submodule.Quotient.subsingleton_iff]
  unfold Submodule.baseChange
  rw [LinearMap.range_eq_top, LinearMap.range_eq_top]
  rfl

lemma support_change [Module.Finite R M] (p : PrimeSpectrum S) :
    p ∈ Module.support S (S ⊗[R] M) ↔
    p.comap (algebraMap R S) ∈ Module.support R M := by
  let q := p.comap (algebraMap R S)
  let := Localization.AtPrime.algebraOfLiesOver q.asIdeal p.asIdeal
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    (AlgebraTensorModule.cancelBaseChange R S p.asIdeal.ResidueField p.asIdeal.ResidueField M).nontrivial_congr,
    ← (AlgebraTensorModule.cancelBaseChange R q.asIdeal.ResidueField p.asIdeal.ResidueField
      p.asIdeal.ResidueField M).nontrivial_congr]
  exact Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right _ _

lemma basis_of_span [Module.Finite R M] [Module.Flat R M] (v : Fin d → M)
    (h : Submodule.span R (Set.range v) = ⊤)
    (rk : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = d) :
    ∃ b : Basis (Fin d) R M, ∀ i, b i = v i := by
  rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top] at h
  have e := Module.bijective_of_surjective_of_rankAtStalk_eq h (by
    intro m hm
    let := (⟨m,inferInstance⟩ : PrimeSpectrum R).nontrivial
    rw [rk, Module.rankAtStalk_eq_finrank_of_free]
    change finrank R (Fin d →₀ R) = d
    rw [finrank_eq_card_basis (Finsupp.basisSingleOne), Fintype.card_fin])
  refine ⟨Basis.ofRepr (LinearEquiv.ofBijective _ e).symm, fun i => ?_⟩
  change Finsupp.linearCombination R v (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
end


section
variable {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
variable (k) (v : Exp r → V)
def lower (n : ℕ) : Submodule k V :=
  Submodule.span k (v '' {m | m.degree ≤ n})

omit [Module.Finite k V] in
lemma lower_mem (n : ℕ) (m : Exp r) (h : m.degree ≤ n) : v m ∈ lower k v n :=
  Submodule.subset_span ⟨m,h,rfl⟩

omit [Module.Finite k V] in
lemma stable (step : ∀ a : Fin r, ∃ g : V →ₗ[k] V, ∀ m,
    g (v m) = v (m + Finsupp.single a 1))
    (sp : Submodule.span k (Set.range v) = ⊤) (n : ℕ)
    (he : lower k v (n+1) ≤ lower k v n) : lower k v n = ⊤ := by
  have inc (m : Exp r) (a : Fin r) (h : v m ∈ lower k v n) :
      v (m + Finsupp.single a 1) ∈ lower k v n := by
    obtain ⟨g,hg⟩ := step a
    have l : lower k v n ≤ (lower k v (n+1)).comap g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hg]
      exact lower_mem _ _ _ _ (by rw [map_add,Finsupp.degree_single]; exact Nat.add_le_add_right ht _)
    rw [← hg]
    exact he (l h)
  apply top_unique
  rw [← sp]
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  change v m ∈ lower k v n
  induction m using Finsupp.induction₂ with
  | zero => exact lower_mem _ _ _ _ (by simp)
  | add_single a b m _ _ ih =>
    suffices ∀ t : ℕ, v (m + Finsupp.single a t) ∈ lower k v n from this b
    intro t
    induction t with
    | zero => simpa
    | succ t ht => rw [Finsupp.single_add, ← add_assoc]; exact inc _ _ ht



lemma short_span (hd : 0 < d) (rk : finrank k V = d)
    (step : ∀ a : Fin r, ∃ g : V →ₗ[k] V, ∀ m, g (v m) = v (m + Finsupp.single a 1))
    (sp : Submodule.span k (Set.range v) = ⊤) :
    ∃ w : Fin d → Exp r, Short w ∧ Submodule.span k (Set.range (v ∘ w)) = ⊤ := by
  have grow (n : ℕ) : lower k v n = ⊤ ∨ n + 1 ≤ finrank k (lower k v n) := by
    induction n with
    | zero =>
      right
      apply Nat.pos_of_ne_zero
      intro hz
      have h0 : v 0 = 0 := by
        have h := lower_mem k v 0 0 (by simp)
        rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at h
        exact h
      have z (m : Exp r) : v m = 0 := by
        induction m using Finsupp.induction₂ with
        | zero => exact h0
        | add_single a b m _ _ ih =>
          obtain ⟨g,hg⟩ := step a
          suffices ∀ t : ℕ, v (m + Finsupp.single a t) = 0 from this b
          intro t
          induction t with
          | zero => simpa
          | succ t ht => rw [Finsupp.single_add, ← add_assoc, ← hg, ht, map_zero]
      have : Nontrivial V := Module.finrank_pos_iff.mp (rk.symm ▸ hd)
      apply top_ne_bot (α := Submodule k V)
      rw [← sp]
      exact bot_unique (Submodule.span_le.mpr (by rintro _ ⟨m,rfl⟩; exact z m))
    | succ n ih =>
      have le : lower k v n ≤ lower k v (n+1) :=
        Submodule.span_mono (Set.image_mono fun m hm => Nat.le.step hm)
      by_cases h : lower k v (n+1) ≤ lower k v n
      · left
        exact top_unique ((stable k v step sp n h).ge.trans le)
      · have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le h)
        exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt
          (ih.resolve_left (fun e => h (e.ge.trans' le_top))) lt))
  have full : lower k v (d-1) = ⊤ := by
    rcases grow (d-1) with h|h
    · exact h
    · apply Submodule.eq_top_of_finrank_eq
      exact le_antisymm (Submodule.finrank_le _) (by omega)
  obtain ⟨t,ht,hs,hl⟩ := exists_linearIndependent k (v '' {m | m.degree ≤ d-1})
  have ts := hs.trans full
  let b := Basis.mk hl (by rw [Subtype.range_coe]; exact ts.ge)
  let e : Fin d ≃ t := (finCongr rk.symm).trans ((finBasis k V).indexEquiv b)
  choose w hw hv using fun i => ht (e i).property
  refine ⟨w,hw,?_⟩
  have eq : v ∘ w = Subtype.val ∘ e := funext hv
  rw [eq,Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_coe,ts]
end


lemma fiber_span (hd : 0 < d) (I : Ideal (Poly R r)) [Module.Finite R (Poly R r ⧸ I)]
    (K : Type u) [Field K] [Algebra R K]
    (rk : finrank K (K ⊗[R] (Poly R r ⧸ I)) = d) :
    ∃ w : Fin d → Exp r, Short w ∧
      Submodule.span K (Set.range fun i => (1 : K) ⊗ₜ[R] images I w i) = ⊤ := by
  let q := Ideal.Quotient.mkₐ R I
  let v := fun m : Exp r => q (word R m)
  apply short_span K (fun m => (1 : K) ⊗ₜ[R] v m) hd rk
  · intro a
    refine ⟨(LinearMap.mul R _ (v (Finsupp.single a 1))).baseChange K, fun m => ?_⟩
    rw [LinearMap.baseChange_tmul]
    change (1 : K) ⊗ₜ[R] (v (Finsupp.single a 1) * v m) = _
    simp only [v, ← map_mul, mul_word, add_comm]
  · have h : Submodule.span R (Set.range v) = ⊤ := by
      apply top_unique
      intro y hy
      clear hy
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
      change q p ∈ _
      induction p using MvPolynomial.induction_on' with
      | add p t hp ht => rw [map_add]; exact Submodule.add_mem _ hp ht
      | monomial m z =>
        rw [mono, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,rfl⟩)
    have e := Submodule.baseChange_span (R := R) K (Set.range v)
    rw [h, Submodule.baseChange_top, ← Set.range_comp] at e
    exact e.symm

theorem cover : Specs.GeoVolumeTwo.HilbAlgebra.cover.{u} := by
  intro r d hd R _ I hfin hproj rk
  let N (w : Fin d → Exp r) := Submodule.span R (Set.range (images I w))
  refine ⟨fun w => (Module.support R ((Poly R r ⧸ I) ⧸ N w))ᶜ, ?_, ?_, ?_⟩
  · intro w
    dsimp only
    rw [Module.support_eq_zeroLocus]
    exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  · intro p
    obtain ⟨w,hw,hs⟩ := fiber_span hd I p.asIdeal.ResidueField
      ((Module.rankAtStalk_eq (M := Poly R r ⧸ I) p).symm.trans (rk p))
    refine ⟨w,hw,?_⟩
    dsimp only
    rw [Set.mem_compl_iff, Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    exact (span_change _ _).mpr hs
  · intro w S _ _
    have aux : Set.range (PrimeSpectrum.comap (algebraMap R S)) ⊆
        (Module.support R ((Poly R r ⧸ I) ⧸ N w))ᶜ ↔
        Submodule.span S (Set.range fun i => (1 : S) ⊗ₜ[R] images I w i) = ⊤ := by
      rw [← span_change, ← Module.support_eq_empty_iff (R := S), Set.eq_empty_iff_forall_notMem]
      simp only [Set.range_subset_iff, Set.mem_compl_iff, support_change, N]
    rw [aux]
    constructor
    · rintro ⟨b,hb⟩
      rw [show (fun i => (1 : S) ⊗ₜ[R] images I w i) = b from funext fun i => (hb i).symm]
      exact b.span_eq
    · intro hs
      apply basis_of_span _ hs
      intro p
      rw [Module.rankAtStalk_baseChange, rk]

lemma finite_short (r d : ℕ) : {w : Fin d → Exp r | Short w}.Finite :=
  by
    let T := {m : Exp r | m.degree ≤ d-1}
    have : Finite T := (Finsupp.finite_of_degree_le (σ := Fin r) (d-1)).to_subtype
    apply (Set.finite_range (fun f : Fin d → T => fun i => (f i).val)).subset
    intro w hw
    exact ⟨fun i => ⟨w i,hw i⟩,rfl⟩

lemma basisAfter_iff (I : Ideal (Poly R r)) (w : Fin d → Exp r)
    (S : Type u) [CommRing S] [Algebra R S] :
    BasisAfter I w S ↔ Based (I.map (MvPolynomial.map (algebraMap R S))) w := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) R S
  let j := Algebra.TensorProduct.includeRight (R := R) (A := S) (B := Poly R r)
  let J := I.map (MvPolynomial.map (algebraMap R S))
  have he : J = (I.map j).map (e : _ →+* _) := by
    change J = (I.map j.toRingHom).map (e : _ →+* _)
    unfold J
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    change _ = e (1 ⊗ₜ[R] p)
    simp [e]
  let E := (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (Poly R r) S I).trans
    (Ideal.quotientEquivAlg _ _ e he)
  have hE (i) : E (1 ⊗ₜ[R] images I w i) = images J w i := by
    change Ideal.Quotient.mk J (e (1 ⊗ₜ[R] word R (w i))) = _
    simp [e, images, word, map_monomial]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b.map E.toLinearEquiv, fun i => by rw [Basis.map_apply,hb]; exact hE i⟩
  · rintro ⟨b,hb⟩
    refine ⟨b.map E.toLinearEquiv.symm, fun i => ?_⟩
    rw [Basis.map_apply,hb]
    exact E.toLinearEquiv.symm_apply_eq.mpr (hE i).symm

end GeoVolumeTwo.HilbAlgebra

