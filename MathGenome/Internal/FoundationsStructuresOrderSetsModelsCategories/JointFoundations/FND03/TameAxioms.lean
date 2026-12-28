import Mathlib.NumberTheory.Divisors
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TameAxioms
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePerfect
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuedInterpret

noncomputable section
set_option linter.style.haveILetI false
open FirstOrder FirstOrder.Language Polynomial IntermediateField
namespace JointFoundations.FND03.Valued
open ValuedSyntax Interpret
universe u v

private lemma value_pow {L : Type*} [Field L] (B : ValuationSubring L) (x : L) (n : ℕ) :
    value B (x^n) = n • value B x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, value_mul, ih, succ_nsmul]

private lemma value_prod {L : Type*} [Field L] (B : ValuationSubring L) (x : L)
    (s : Multiset L) (h : ∀ y ∈ s, value B x = value B y) :
    value B s.prod = value B (x ^ s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', value_mul, value_mul,
      ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)), h a (by simp)]

/-- The multiset of roots retains inseparable multiplicities. Its cardinality
multiplied by the degree over the simple subextension gives the full degree. -/
theorem value_norm : Laws.value_norm.{u,v} := by
  intro K _ L _ _ _ A B hh h x _
  let M := AlgebraicClosure L
  have : IsAlgClosure K M := ⟨inferInstance, Algebra.IsAlgebraic.trans K L M⟩
  obtain ⟨C,hc⟩ := exists_extension B (algebraMap L M)
  have ha : IsValuedEmbedding A C (algebraMap K M) := embedding_comp h hc
  let f := IsScalarTower.toAlgHom K L M
  have hr : ∀ y ∈ (minpoly K x).aroots M, value C (f x) = value C y := by
    intro y hy
    have e : IsConjRoot K (f x) y := by
      apply (isConjRoot_iff_mem_minpoly_aroots (Algebra.IsIntegral.isIntegral _)).mpr
      rwa [minpoly.algHom_eq f f.injective]
    obtain ⟨σ,hσ⟩ := e.exists_algEquiv
    rw [← hσ]
    exact conjugate_values hh ha σ.toAlgHom (AlgHom.id K M) y
  have hs := IsAlgClosed.splits ((minpoly K x).map (algebraMap K M))
  have hd : ((minpoly K x).aroots M).card = Module.finrank K K⟮x⟯ := by
    rw [aroots, ← hs.natDegree_eq_card_roots, natDegree_map, adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
  rw [← value_pow]
  suffices he : value C (algebraMap L M (algebraMap K L (Algebra.norm K x))) =
      value C (algebraMap L M (x ^ Module.finrank K L)) by
    apply le_antisymm <;> rw [value_le_iff] <;> apply (hc _ _).mpr <;>
      rw [divides_iff_value_le, he]
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_roots M hs, map_pow,
    value_pow, value_prod C (f x) _ hr, hd, ← value_pow, ← pow_mul,
    Module.finrank_mul_finrank]
  rfl

namespace TameScheme
open Atoms
variable {α : Type} {K : Type u} [Field K] (A : ValuationSubring K)

def natTerm : ℕ → T α
  | 0 => Z
  | n+1 => add (natTerm n) O

def power (t : T α) : ℕ → T α
  | 0 => O
  | n+1 => mul (power t n) t

lemma nat_eval (v : α → K) (n : ℕ) :
    letI := divStructure A
    (natTerm n).realize v = (n : K) := by
  letI := divStructure A
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ n ih =>
    change (natTerm n).realize v + (1 : K) = _
    rw [ih, Nat.cast_succ]

lemma power_eval (v : α → K) (t : T α) (n : ℕ) :
    letI := divStructure A
    (power t n).realize v = (t.realize v)^n := by
  letI := divStructure A
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    change (power t n).realize v * t.realize v = _
    rw [ih, pow_succ]

lemma char_eval (v : α → K) (n : ℕ) :
    letI := divStructure A
    (re (natTerm n) Z).Realize v ↔ (n : Residue A) = 0 := by
  letI := divStructure A
  rw [re_iff A (natTerm n) Z v (by rw [nat_eval]; exact natCast_mem A n) (A.zero_mem), nat_eval]
  change residue A (n : K) = residue A 0 ↔ _
  rw [← map_natCast A.subtype, ← map_zero A.subtype]
  change residue A (↑(n : A)) = residue A (↑(0 : A)) ↔ _
  rw [residue_integral, residue_integral, map_natCast, map_zero]

lemma primeTo (v : α → K) (n : ℕ) (hn : 0 < n) :
    letI := divStructure A
    (re (natTerm n) Z).not.Realize v ↔ n.Coprime (ringExpChar (Residue A)) := by
  letI := divStructure A
  rw [Formula.realize_not,char_eval]
  obtain ⟨p,hp⟩ := ExpChar.exists (Residue A)
  rw [ringExpChar.eq _ p]
  cases hp with
  | zero => simp [hn.ne']
  | prime hp => rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,CharP.cast_eq_zero_iff _ p]

def perfectAx (p : ℕ) : divLanguage.Sentence :=
  let x : T (Empty ⊕ Unit) := .var (.inr ())
  let y : T ((Empty ⊕ Unit) ⊕ Unit) := .var (.inr ())
  (re (natTerm p) Z).imp (Formula.iAlls Unit ((dv O x).imp
    (Formula.iExs Unit (dv O y ⊓ re (power y p) (.var (.inl (.inr ())))))))

lemma perfectAx_iff (p : ℕ) :
    letI := divStructure A
    K ⊨ perfectAx p ↔ ((p : Residue A) = 0 →
      ∀ a : Residue A, ∃ b : Residue A, b ^ p = a) := by
  letI := divStructure A
  simp only [perfectAx, Sentence.Realize, Formula.realize_imp, char_eval,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_inf,
    HenselScheme.integral, Term.realize_var, Sum.elim_inr]
  apply imp_congr_right
  intro _
  have aux (a b : A) (v : ((Empty ⊕ Unit) ⊕ Unit) → K)
      (ha : v (.inl (.inr ())) = a) (hb : v (.inr ()) = b) :
      (re (power (.var (.inr ())) p) (.var (.inl (.inr ())))).Realize v ↔
      IsLocalRing.residue A b ^ p = IsLocalRing.residue A a := by
    rw [re_iff A, power_eval,Term.realize_var,Term.realize_var,ha,hb,← map_pow]
    · exact congrArg₂ Eq (residue_integral A (b^p)) (residue_integral A a) |>.to_iff
    · rw [power_eval,Term.realize_var,hb]; exact A.pow_mem b.property _
    · rw [Term.realize_var,ha]; exact a.property
  constructor
  · intro h a
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨y,hy,he⟩ := h (fun _ => x) x.property
    exact ⟨_,(aux x ⟨_,hy⟩ _ rfl rfl).mp he⟩
  · intro h x hx
    obtain ⟨b,hb⟩ := h (IsLocalRing.residue A ⟨_,hx⟩)
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective b
    exact ⟨fun _ => y, y.property, (aux ⟨_,hx⟩ y _ rfl rfl).mpr hb⟩

open private perfect_of_roots from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePerfect

lemma perfect_iff :
    letI := divStructure A
    K ⊨ Set.range (fun p : Nat.Primes => perfectAx p) ↔ PerfectField (Residue A) := by
  letI := divStructure A
  rw [Theory.model_iff]
  constructor
  · intro h
    apply perfect_of_roots
    intro p hp hc
    exact (perfectAx_iff A p).mp (h _ (Set.mem_range_self (⟨p,hp.out⟩ : Nat.Primes)))
      (CharP.cast_eq_zero _ p)
  · rintro h _ ⟨⟨p,hp⟩,rfl⟩
    apply (perfectAx_iff A p).mpr
    intro he
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (Residue A) p := (CharP.charP_iff_prime_eq_zero hp).mpr he
    exact (PerfectField.toPerfectRing p).bijective_frobenius.2

theorem assemble (dim : Laws.tame_dimension.{u}) : Laws.tame_axioms.{u} := by
  obtain ⟨σ,hσ⟩ := hensel.{u}
  unfold Laws.tame_dimension at dim
  choose τ hτ using dim
  refine ⟨Set.range σ ∪ (Set.range (fun p : Nat.Primes => perfectAx p) ∪ Set.range τ),?_⟩
  intro F _ V
  letI := divStructure V
  rw [Theory.model_union_iff, (hσ V).2,Theory.model_union_iff,perfect_iff,Theory.model_iff]
  constructor
  · rintro ⟨hh,hp,ht⟩
    have step (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L]
        (B : ValuationSubring L) (i : IsValuedEmbedding V B (algebraMap F L)) :
        FiniteTameConditions i :=
      (hτ (Module.finrank F L) V hh hp).mp (ht _ (Set.mem_range_self _)) L B i rfl
    refine ⟨hh,fun L _ _ B i ha => ⟨hh,ha,fun _ => step L B i,?_⟩⟩
    intro E _ _
    have j : IsValuedEmbedding V (B.comap E.val.toRingHom) (algebraMap F E) := by
      apply extends_iff_comap.mpr
      rw [ValuationSubring.comap_comap]
      exact extends_iff_comap.mp i
    exact ⟨j,step E _ j⟩
  · intro ht
    have hp := tame_residue_perfect ht
    refine ⟨ht.1,hp,?_⟩
    rintro _ ⟨d,rfl⟩
    apply (hτ d V ht.1 hp).mpr
    intro L _ _ _ B i _
    exact (ht.2 L B i inferInstance).2.2.1 inferInstance

section Tests
variable {A} {L : Type u} [Field L] [Algebra K L] {B : ValuationSubring L}
  (h : IsValuedEmbedding A B (algebraMap K L))

def ETest (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]
    (B : ValuationSubring L) (e : ℕ) :=
  ∃ x : Fin e → L, (∀ i, x i ≠ 0) ∧
    ∀ i j, ∀ a : K, value B (x i) = value B (a • x j) → i = j

def FTest (A : ValuationSubring K) (B : ValuationSubring L) (f : ℕ) :=
  ∃ y : Fin f → L, (∀ j, y j ∈ B) ∧
    ∀ c : Fin f → K, (∀ j, c j ∈ A) → 0 < value B (∑ j, c j • y j) →
      ∀ j, 0 < value A (c j)

lemma sameClass (x y : Lˣ) :
    (↑(finiteValue B x) : Gamma B ⧸ (valueHom h).range) = ↑(finiteValue B y) ↔
      ∃ a : K, value B x = value B (a • (y : L)) := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have aux (a : Kˣ) : value B x = value B ((a : K) • (y : L)) ↔
      valueHom h (finiteValue A a) = finiteValue B x - finiteValue B y := by
    rw [Algebra.smul_def,value_mul,value_unit,value_unit]
    change _ = value B (Units.map (algebraMap K L).toMonoidHom a) + _ ↔
      valueMap h _ = _
    rw [value_unit,valueMap_finiteValue,← WithTop.coe_add, WithTop.coe_eq_coe,
      eq_sub_iff_add_eq,eq_comm]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨a,rfl⟩ := finiteValue_surjective A g
    exact ⟨a,(aux a).mpr hg⟩
  · rintro ⟨a,ha⟩
    have hn : a ≠ 0 := by
      rintro rfl
      rw [zero_smul,value_zero,value_eq_top_iff] at ha
      exact x.ne_zero ha
    exact ⟨_,(aux (Units.mk0 a hn)).mp ha⟩

variable [FiniteDimensional K L]

lemma ETest_iff (e : ℕ) : ETest K B e ↔ e ≤ ramificationIndex h := by
  classical
  let Q := Gamma B ⧸ (valueHom h).range
  have := (fundamental_inequality h inferInstance).1
  letI := Fintype.ofFinite Q
  change _ ↔ e ≤ Nat.card Q
  rw [Nat.card_eq_fintype_card, ← Fintype.card_fin e, ← Function.Embedding.nonempty_iff_card_le,Fintype.card_fin]
  constructor
  · rintro ⟨x,hx,hc⟩
    refine ⟨⟨fun i => ↑(finiteValue B (Units.mk0 (x i) (hx i))), ?_⟩⟩
    intro i j he
    obtain ⟨a,ha⟩ := (sameClass h (Units.mk0 (x i) (hx i)) (Units.mk0 (x j) (hx j))).mp he
    exact hc i j a ha
  · rintro ⟨g⟩
    have hs : Function.Surjective (fun x : Lˣ => (↑(finiteValue B x) : Q)) :=
      (QuotientAddGroup.mk'_surjective _).comp (finiteValue_surjective B)
    choose x hx using fun i => hs (g i)
    refine ⟨fun i => x i,fun i => (x i).ne_zero,?_⟩
    intro i j a ha
    exact g.injective ((hx i).symm.trans (((sameClass h (x i) (x j)).mpr ⟨a,ha⟩).trans (hx j)))

lemma small {F : Type*} [Field F] (V : ValuationSubring F) (x : V) :
    0 < value V x ↔ IsLocalRing.residue V x = 0 := by
  rw [← mem_maximalIdeal_iff_value_pos,IsLocalRing.residue_eq_zero_iff]

omit [FiniteDimensional K L] in
lemma smallSum {f : ℕ} (y : Fin f → B) (c : Fin f → A) :
    letI := (residueMap h).toAlgebra
    0 < value B (∑ j, (c j : K) • (y j : L)) ↔
      ∑ j, IsLocalRing.residue A (c j) • IsLocalRing.residue B (y j) = 0 := by
  letI := (residueMap h).toAlgebra
  have eq : (∑ j, (c j : K) • (y j : L)) = B.subtype (∑ j, integralMap h (c j) * y j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => Algebra.smul_def _ _)
  rw [eq,show ∀ z : B, B.subtype z = (z : L) from fun _ => rfl,small]
  simp only [map_sum,map_mul,Algebra.smul_def]
  rfl

lemma FTest_iff (f : ℕ) : FTest A B f ↔ f ≤ residueDegree h := by
  letI := (residueMap h).toAlgebra
  have : FiniteDimensional (Residue A) (Residue B) := (fundamental_inequality h inferInstance).2.1
  constructor
  · rintro ⟨y,hy,ht⟩
    let z : Fin f → B := fun j => ⟨_,hy j⟩
    have li : LinearIndependent (Residue A) (fun j => IsLocalRing.residue B (z j)) := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc j
      choose a ha using fun i => IsLocalRing.residue_surjective (c i)
      rw [← ha j,← small]
      apply ht (fun i => a i) (fun i => (a i).property)
      apply (smallSum h z a).mpr
      simp_rw [ha]
      exact hc
    change f ≤ Module.finrank (Residue A) (Residue B)
    simpa only [Fintype.card_fin] using li.fintype_card_le_finrank
  · intro hf
    let b := Module.finBasis (Residue A) (Residue B)
    have li := b.linearIndependent.comp (Fin.castLEEmb hf) (Fin.castLEEmb hf).injective
    choose y hy using fun j => IsLocalRing.residue_surjective ((b ∘ Fin.castLEEmb hf) j)
    refine ⟨fun i => y i, fun i => (y i).property,?_⟩
    intro c hc he j
    let a : Fin f → A := fun i => ⟨_,hc i⟩
    apply (small A (a j)).mpr
    apply Fintype.linearIndependent_iff.mp li (fun i => IsLocalRing.residue A (a i)) _ j
    have hz := (smallSum h y a).mp he
    simp_rw [hy] at hz
    exact hz

include h in
lemma norm_le (hh : Henselian A) (x y : L) :
    value A (Algebra.norm K x) ≤ value A (Algebra.norm K y) ↔ value B x ≤ value B y := by
  have aux (z : L) : value B (algebraMap K L (Algebra.norm K z)) =
      value B (z ^ Module.finrank K L) := by
    by_cases hz : z = 0
    · simp [hz, Module.finrank_pos.ne']
    rw [value_norm hh h z hz,value_pow]
  rw [← divides_iff_value_le,h,divides_iff_value_le,aux,aux,value_le_iff,map_pow,map_pow,
    pow_le_pow_iff_left₀ zero_le zero_le Module.finrank_pos.ne',value_le_iff]

end Tests
variable {d : ℕ}
abbrev V (d : ℕ) (R : Type*) := Fin d → R
abbrev Tab (d : ℕ) (R : Type*) := Fin d → Fin d → V d R

def times (t : Tab d K) (x y : V d K) : V d K :=
  ∑ i, ∑ j, (x i * y j) • t i j

/-- The vector u gives the coordinates of one, allowing an arbitrary basis.
Bilinearity is automatic from the definition of times. -/
def Valid (t : Tab d K) (u : V d K) : Prop :=
  u ≠ 0 ∧ (∀ x, times t u x = x) ∧ (∀ x y, times t x y = times t y x) ∧
    (∀ x y z, times t (times t x y) z = times t x (times t y z)) ∧
    ∀ x, x ≠ 0 → ∃ y, times t x y = u

variable {L : Type u} [Field L] [Algebra K L]

def Matches (t : Tab d K) (e : L ≃ₗ[K] V d K) : Prop :=
  ∀ x y, times t (e x) (e y) = e (x*y)

lemma table_of_basis (b : Module.Basis (Fin d) K L) :
    ∃ t : Tab d K, Matches t b.equivFun ∧ Valid t (b.equivFun 1) := by
  let e := b.equivFun
  let t : Tab d K := fun i j => e (b i * b j)
  have ht : Matches t e := by
    intro x y
    calc
      _ = e ((∑ i, e x i • b i) * (∑ j, e y j • b j)) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          map_sum, map_smul, times,t,mul_smul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
      _ = e (x*y) := by simp [e]
  refine ⟨t,ht,?_,?_,?_,?_,?_⟩
  · exact (map_ne_zero_iff e e.injective).mpr one_ne_zero
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [ht,one_mul]
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [ht,ht,mul_comm]
  · intro x y z
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := e.surjective z
    rw [ht,ht,ht,ht,mul_assoc]
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    intro hx
    refine ⟨e x⁻¹,?_⟩
    rw [ht,mul_inv_cancel₀ ((map_ne_zero_iff e e.injective).mp hx)]

/-- Separate the table multiplication from the pointwise product on vectors. -/
def Carrier (d : ℕ) (K : Type*) := V d K

lemma field_of_table (t : Tab d K) (u : V d K) (ht : Valid t u) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (e : F ≃ₗ[K] V d K), Matches t e := by
  obtain ⟨hn,ho,hc,ha,hi⟩ := ht
  let W := Carrier d K
  letI cr : CommRing W :=
    { (inferInstance : AddCommGroup (V d K)) with
      mul := times t
      one := u
      one_mul := ho
      mul_one := fun x => (hc x u).trans (ho x)
      mul_assoc := ha
      mul_comm := hc
      left_distrib := show ∀ x y z, times t x (y + z) = times t x y + times t x z by
        intros; simp [times,mul_add,add_smul,Finset.sum_add_distrib]
      right_distrib := show ∀ x y z, times t (x + y) z = times t x z + times t y z by
        intros; simp [times,add_mul,add_smul,Finset.sum_add_distrib]
      zero_mul := show ∀ x, times t 0 x = 0 by intros; simp [times]
      mul_zero := show ∀ x, times t x 0 = 0 by intros; simp [times] }
  have hf : IsField W := ⟨⟨u,0,hn⟩,hc,fun {x} => hi x⟩
  letI fld : Field W := hf.toField
  letI mod : Module K W := (inferInstance : (Module K (V d K)))
  have hs (r : K) (x y : V d K) : times t (r • x) y = r • times t x y := by
    simp [times,Finset.smul_sum,mul_assoc,mul_smul]
  letI alg : Algebra K W := Algebra.ofModule hs (fun r x y =>
    (hc _ _).trans ((hs r y x).trans (congrArg (r • ·) (hc y x))))
  exact ⟨W,fld,alg,LinearEquiv.refl K (V d K),fun _ _ => rfl⟩

def normCoord (t : Tab d K) (x : V d K) : K :=
  Matrix.det (Matrix.of fun i j => times t x (Pi.single j 1) i)

lemma normCoord_eq (t : Tab d K) (e : L ≃ₗ[K] V d K) (ht : Matches t e) (x : L) :
    normCoord t (e x) = Algebra.norm K x := by
  rw [normCoord,Algebra.norm_eq_matrix_det (Module.Basis.ofEquivFun e)]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun,Matrix.of_apply,← ht,LinearEquiv.apply_symm_apply]

variable {ι : Type} [Fintype ι]
def plusT (f : ι → T α) : T α := Finset.univ.toList.foldr (fun i r => add (f i) r) Z
def prodT (f : ι → T α) : T α := Finset.univ.toList.foldr (fun i r => mul (f i) r) O

lemma plus_eval (f : ι → T α) (v : α → K) :
    letI := divStructure A
    (plusT f).realize v = ∑ i, (f i).realize v := by
  letI := divStructure A
  rw [plusT,← Finset.sum_map_toList]
  induction (Finset.univ : Finset ι).toList with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    rfl

lemma prod_eval (f : ι → T α) (v : α → K) :
    letI := divStructure A
    (prodT f).realize v = ∏ i, (f i).realize v := by
  letI := divStructure A
  rw [prodT,← Finset.prod_map_toList]
  induction (Finset.univ : Finset ι).toList with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    rfl

def intT : ℤ → T α
  | .ofNat n => natTerm n
  | .negSucc n => neg (natTerm (n+1))

lemma int_eval (n : ℤ) (v : α → K) :
    letI := divStructure A
    (intT n).realize v = (n : K) := by
  letI := divStructure A
  cases n with
  | ofNat n => simp [intT,nat_eval]
  | negSucc n =>
    change -((natTerm (n+1)).realize v) = _
    simp [nat_eval]

def timesT (t : Tab d (T α)) (x y : V d (T α)) : V d (T α) :=
  fun k => plusT fun i => plusT fun j => mul (mul (x i) (y j)) (t i j k)

def ev (v : α → K) (x : V d (T α)) : V d K :=
  letI := divStructure A
  fun i => (x i).realize v

def et (v : α → K) (t : Tab d (T α)) : Tab d K :=
  fun i j => ev A v (t i j)

lemma mul_eval (x y : T α) (v : α → K) :
    letI := divStructure A
    (mul x y).realize v = x.realize v * y.realize v := rfl

lemma times_eval (t : Tab d (T α)) (x y : V d (T α)) (v : α → K) :
    ev A v (timesT t x y) = times (et A v t) (ev A v x) (ev A v y) := by
  letI := divStructure A
  funext k
  simp only [timesT,ev,plus_eval,mul_eval,times,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,et]

def normT (t : Tab d (T α)) (x : V d (T α)) : T α :=
  plusT fun σ : Equiv.Perm (Fin d) => mul (intT (Equiv.Perm.sign σ : ℤ))
    (prodT fun j => timesT t x (fun i => if i = j then O else Z) (σ j))

lemma norm_eval (t : Tab d (T α)) (x : V d (T α)) (v : α → K) :
    letI := divStructure A
    (normT t x).realize v = normCoord (et A v t) (ev A v x) := by
  letI := divStructure A
  have he (j : Fin d) : ev A v (fun i => if i = j then O else Z) = Pi.single j 1 := by
    funext i
    rw [Pi.single_apply]
    by_cases hi : i = j <;> simp only [ev,hi,ite_true,ite_false] <;> rfl
  simp only [normT,plus_eval,mul_eval,int_eval,prod_eval,normCoord,Matrix.det_apply',Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact congrFun ((times_eval A t x _ v).trans (congrArg _ (he j))) (σ j)

variable {β : Type}
def upV (x : V d (T α)) : V d (T (α ⊕ β)) := fun i => (x i).relabel Sum.inl
def upT (t : Tab d (T α)) : Tab d (T (α ⊕ β)) := fun i j => upV (t i j)
def newV : V d (T (α ⊕ Fin d)) := fun i => .var (.inr i)
def zeroV : V d (T α) := fun _ => Z
def eqV (x y : V d (T α)) : divLanguage.Formula α :=
  Formula.iInf fun i => (x i).equal (y i)

lemma ev_up (v : α → K) (w : β → K) (x : V d (T α)) :
    ev A (Sum.elim v w) (upV x) = ev A v x := by
  funext i
  simp only [ev,upV,Term.realize_relabel,Sum.elim_comp_inl]
lemma et_up (v : α → K) (w : β → K) (t : Tab d (T α)) :
    et A (Sum.elim v w) (upT t) = et A v t := by
  funext i j
  simp only [et,upT,ev_up]
lemma ev_new (v : α → K) (w : V d K) :
    ev A (Sum.elim v w) newV = w := rfl
lemma ev_zero (v : α → K) : ev A v (zeroV (d := d)) = 0 := rfl
lemma eqV_iff (x y : V d (T α)) (v : α → K) :
    letI := divStructure A
    (eqV x y).Realize v ↔ ev A v x = ev A v y := by
  letI := divStructure A
  simp only [eqV,Formula.realize_iInf,Formula.realize_equal,funext_iff,ev]

def validF (t : Tab d (T α)) (u : V d (T α)) : divLanguage.Formula α :=
  (eqV u zeroV).not ⊓
  (Formula.iAlls (Fin d) (eqV (timesT (upT t) (upV u) newV) newV) ⊓
  (Formula.iAlls (Fin d) (Formula.iAlls (Fin d)
    (eqV (timesT (upT (upT t)) (upV newV) newV)
      (timesT (upT (upT t)) newV (upV newV)))) ⊓
  (Formula.iAlls (Fin d) (Formula.iAlls (Fin d) (Formula.iAlls (Fin d)
    (let s := upT (β := Fin d) (upT (β := Fin d) (upT (β := Fin d) t))
     eqV (timesT s (timesT s (upV (upV newV)) (upV newV)) newV)
       (timesT s (upV (upV newV)) (timesT s (upV newV) newV))))) ⊓
  Formula.iAlls (Fin d) ((eqV newV zeroV).not.imp (Formula.iExs (Fin d)
    (eqV (timesT (upT (upT t)) (upV newV) newV) (upV (upV u))))))))

lemma valid_iff (t : Tab d (T α)) (u : V d (T α)) (v : α → K) :
    letI := divStructure A
    (validF t u).Realize v ↔ Valid (et A v t) (ev A v u) := by
  letI := divStructure A
  simp only [validF,Formula.realize_inf,Formula.realize_iAlls,Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_not,eqV_iff,times_eval,ev_zero,ev_up,et_up,ev_new,Valid,ne_eq]

def scaleT (a : T α) (x : V d (T α)) : V d (T α) := fun i => mul a (x i)
def sumT (x : ι → V d (T α)) : V d (T α) := fun i => plusT fun j => x j i

lemma scale_eval (a : T α) (x : V d (T α)) (v : α → K) :
    letI := divStructure A
    ev A v (scaleT a x) = a.realize v • ev A v x := rfl
lemma sum_eval (x : ι → V d (T α)) (v : α → K) :
    ev A v (sumT x) = ∑ j, ev A v (x j) := by
  funext k
  simp only [sumT,ev,plus_eval,Finset.sum_apply]

def row {n : ℕ} (i : Fin n) : V d (T (α ⊕ (Fin n × Fin d))) :=
  fun j => .var (.inr (i,j))
lemma row_eval {n : ℕ} (i : Fin n) (v : α → K) (w : Fin n × Fin d → K) :
    ev A (Sum.elim v w) (row i) = Function.curry w i := rfl

def eForm (t : Tab d (T α)) (n : ℕ) : divLanguage.Formula α :=
  Formula.iExs (Fin n × Fin d)
    (Formula.iInf (fun i : Fin n => (eqV (row i) zeroV).not) ⊓
     Formula.iInf (fun i : Fin n => Formula.iInf (fun j : Fin n =>
       Formula.iAlls Unit ((ve (normT (upT (upT t)) (upV (row i)))
         (normT (upT (upT t)) (scaleT (.var (.inr ())) (upV (row j))))).imp
         (if i = j then ⊤ else ⊥)))))

def tiny (x : T α) := (dv x O).not
lemma tiny_iff (x : T α) (v : α → K) :
    letI := divStructure A
    (tiny x).Realize v ↔ 0 < value A (x.realize v) := by
  letI := divStructure A
  rw [tiny,Formula.realize_not,dv_iff,not_le]
  change value A 1 < _ ↔ _
  rw [value_one]

def fForm (t : Tab d (T α)) (n : ℕ) : divLanguage.Formula α :=
  Formula.iExs (Fin n × Fin d)
    (Formula.iInf (fun i : Fin n => dv O (normT (upT t) (row i))) ⊓
     Formula.iAlls (Fin n) ((Formula.iInf fun i : Fin n => dv O (.var (.inr i))).imp
       ((tiny (normT (upT (upT t)) (sumT (fun i : Fin n =>
          scaleT (.var (.inr i)) (upV (row i)))))).imp
         (Formula.iInf fun i : Fin n => tiny (.var (.inr i))))))


omit [Field K] in
lemma truth (p : Prop) [Decidable p] [divLanguage.Structure K] (v : α → K) :
    (if p then (⊤ : divLanguage.Formula α) else ⊥).Realize v ↔ p := by
  by_cases h : p <;> simp [h]

section Evaluation
variable {A} {B : ValuationSubring L} (h : IsValuedEmbedding A B (algebraMap K L))
  [FiniteDimensional K L] (hh : Henselian A) (t : Tab d (T α)) (v : α → K)
  (e : L ≃ₗ[K] V d K) (ht : Matches (et A v t) e)

omit [FiniteDimensional K L] in
lemma rowsOnto (n : ℕ) :
    Function.Surjective (fun x : Fin n → L => Function.uncurry (e ∘ x)) := by
  intro w
  refine ⟨fun i => e.symm (Function.curry w i),?_⟩
  funext ⟨i,j⟩
  simp [Function.uncurry]

include h hh in
lemma norm_eq (x y : L) :
    value A (Algebra.norm K x) = value A (Algebra.norm K y) ↔ value B x = value B y := by
  simp only [le_antisymm_iff,norm_le h hh]

include h hh in
lemma norm_mem (x : L) : Algebra.norm K x ∈ A ↔ x ∈ B := by
  simpa only [map_one,value_one,← mem_iff_value_nonneg] using norm_le h hh 1 x

include h hh in
lemma norm_pos (x : L) : 0 < value A (Algebra.norm K x) ↔ 0 < value B x := by
  simpa only [map_one,value_one,not_le] using not_congr (norm_le h hh x 1)

include hh ht in
lemma eForm_iff (n : ℕ) :
    letI := divStructure A
    (eForm t n).Realize v ↔ n ≤ ramificationIndex h := by
  letI := divStructure A
  rw [← ETest_iff h,eForm,Formula.realize_iExs,(rowsOnto e n).exists,ETest]
  apply exists_congr
  intro x
  simp only [Formula.realize_inf,Formula.realize_iInf,Formula.realize_not,eqV_iff,ev_zero,
    row_eval,Function.curry_uncurry,Function.comp_apply,Formula.realize_iAlls,
    Formula.realize_imp,ve_iff,norm_eval,et_up,ev_up,scale_eval,Term.realize_var,Sum.elim_inr,
    truth,← map_smul, normCoord_eq _ e ht,norm_eq h hh,map_eq_zero_iff e e.injective,ne_eq]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    ⟨fun g a => g (fun _ => a),fun g a => g (a ())⟩

include hh ht in
lemma fForm_iff (n : ℕ) :
    letI := divStructure A
    (fForm t n).Realize v ↔ n ≤ residueDegree h := by
  letI := divStructure A
  rw [← FTest_iff h,fForm,Formula.realize_iExs,(rowsOnto e n).exists,FTest]
  apply exists_congr
  intro y
  simp only [Formula.realize_inf,Formula.realize_iInf,HenselScheme.integral,
    Formula.realize_iAlls,Formula.realize_imp,tiny_iff,norm_eval,et_up,sum_eval,
    scale_eval,Term.realize_var,Sum.elim_inr,ev_up,row_eval,Function.curry_uncurry,
    Function.comp_apply,← map_smul,← map_sum, normCoord_eq _ e ht,norm_mem h hh,norm_pos h hh]
end Evaluation

/-- For each factorization of d, test both lower bounds and exclude the next
larger bounds. This forces the exact index and residue degree. -/
def alternatives (t : Tab d (T α)) : divLanguage.Formula α :=
  Formula.iSup fun p : ↥(Nat.divisorsAntidiagonal d) =>
    let r := p.val.1
    let s := p.val.2
    (re (natTerm r) Z).not ⊓ ((eForm t r ⊓ (eForm t (r+1)).not) ⊓
       (fForm t s ⊓ (fForm t (s+1)).not))

lemma exactNat (a b : ℕ) : a ≤ b ∧ ¬ a+1 ≤ b ↔ a = b := by omega

lemma alternatives_iff {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)) [FiniteDimensional K L]
    (hh : Henselian A) (hp : PerfectField (Residue A)) (t : Tab d (T α)) (v : α → K)
    (e : L ≃ₗ[K] V d K) (ht : Matches (et A v t) e) (hd : Module.finrank K L = d) :
    letI := divStructure A
    (alternatives t).Realize v ↔ FiniteTameConditions h := by
  letI := divStructure A
  have hd0 : d ≠ 0 := hd ▸ Module.finrank_pos.ne'
  have pos (p : ↥(Nat.divisorsAntidiagonal d)) : 0 < p.val.1 := by
    have he := (Nat.mem_divisorsAntidiagonal.mp p.property).1
    exact Nat.pos_of_ne_zero (fun hz => hd0 (by rw [← he,hz,zero_mul]))
  rw [alternatives,Formula.realize_iSup]
  have aux (p : ↥(Nat.divisorsAntidiagonal d)) := primeTo A v p.val.1 (pos p)
  simp only [Formula.realize_inf,aux,eForm_iff h hh t v e ht,
    fForm_iff h hh t v e ht,Formula.realize_not,exactNat]
  constructor
  · rintro ⟨p,hc,he,hf⟩
    refine ⟨he ▸ hc,?_,?_⟩
    · letI := (residueMap h).toAlgebra
      have : FiniteDimensional (Residue A) (Residue B) := (fundamental_inequality h inferInstance).2.1
      infer_instance
    · rw [DegreeEquality, hd,← he,← hf]
      exact (Nat.mem_divisorsAntidiagonal.mp p.property).1.symm
  · intro H
    have hm : ramificationIndex h * residueDegree h = d := Eq.trans (Eq.symm H.2.2) hd
    exact ⟨⟨(_, _),Nat.mem_divisorsAntidiagonal.mpr ⟨hm,hd0⟩⟩, H.1,rfl,rfl⟩

abbrev Vars (d : ℕ) := (Fin d × Fin d × Fin d) ⊕ Fin d
def tableVar : Tab d (T (Vars d)) := fun i j k => .var (.inl (i,j,k))
def unitVar : V d (T (Vars d)) := fun i => .var (.inr i)

def dimensionAx (d : ℕ) : divLanguage.Sentence :=
  Formula.iAlls (Vars d)
    (((validF tableVar unitVar).imp (alternatives tableVar)).relabel Sum.inr)

lemma dimension_iff (d : ℕ) :
    letI := divStructure A
    K ⊨ dimensionAx d ↔ ∀ v : Vars d → K,
      Valid (et A v tableVar) (ev A v unitVar) → (alternatives tableVar).Realize v := by
  letI := divStructure A
  simp only [dimensionAx,Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel,
    Sum.elim_comp_inr,Formula.realize_imp,valid_iff]

end TameScheme

open TameScheme in
theorem tame_dimension : Laws.tame_dimension.{u} := by
  intro d
  refine ⟨dimensionAx d,?_⟩
  intro K _ A hh hp
  letI := divStructure A
  rw [dimension_iff]
  constructor
  · intro H L _ _ _ B h hd
    let b := Module.finBasisOfFinrankEq K L hd
    obtain ⟨t,ht,hv⟩ := table_of_basis b
    let v : Vars d → K := Sum.elim (fun p => t p.1 p.2.1 p.2.2) (b.equivFun 1)
    exact (alternatives_iff h hh hp tableVar v b.equivFun ht hd).mp (H v hv)
  · intro H v hv
    obtain ⟨L,fl,al,e,he⟩ := field_of_table _ _ hv
    let b := Module.Basis.ofEquivFun e
    have : FiniteDimensional K L := Module.Finite.of_basis b
    have hd : Module.finrank K L = d := by rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
    obtain ⟨B,h⟩ := exists_extension A (algebraMap K L)
    exact (alternatives_iff h hh hp tableVar v e he hd).mpr (H L B h hd)

theorem tame_axioms : Laws.tame_axioms.{u} := TameScheme.assemble tame_dimension

end JointFoundations.FND03.Valued
