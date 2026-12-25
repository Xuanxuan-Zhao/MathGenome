import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_FibreRadical
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Presentation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_05_Standard
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_02
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Encodable
import Batteries.Tactic.OpenPrivate

open scoped Polynomial BigOperators

namespace JointGeometry.GEO02.Normalization

open JointGeometry.Normalization
open Specs.GEO02.D02_03.FibreRadical (MultiplicationData liftVector)
open Specs.GEO02.Division
open JointGeometry.Groebner
open JointGeometry.Specs.TraceNilradical (Table basisProgram)
open IncrementalLinear (Code value vectorValue)
open MvPolynomial

universe u v w

theorem finiteFibre : Specs.GEO02.D02_03.FibreRadical.finiteFibre.{u,v} := by
  intro A B _ _ _ _ _ _ _ _ _ _ a ha
  let J : Ideal (Polynomial ℚ) := Ideal.span {a}
  let I : Ideal B := Ideal.span {algebraMap (Polynomial ℚ) B a}
  change Module.Finite ℚ (B ⧸ I)
  have hp : J ≤ I.comap (algebraMap (Polynomial ℚ) B) :=
    Ideal.span_le.mpr (by simp [I])
  let : Algebra (Polynomial ℚ ⧸ J) (B ⧸ I) := Ideal.Quotient.algebraQuotientOfLEComap hp
  let : IsScalarTower (Polynomial ℚ) (Polynomial ℚ ⧸ J) (B ⧸ I) :=
    ⟨by rintro x ⟨y⟩ ⟨z⟩; exact congrArg (Ideal.Quotient.mk I) (mul_smul x y z)⟩
  let : IsScalarTower ℚ (Polynomial ℚ ⧸ J) (B ⧸ I) :=
    ⟨by rintro x ⟨y⟩ ⟨z⟩; exact congrArg (Ideal.Quotient.mk I) (smul_assoc x y z)⟩
  have : Module.Finite (Polynomial ℚ) B := Module.Finite.trans A B
  have : Module.Finite (Polynomial ℚ ⧸ J) (B ⧸ I) :=
    Module.Finite.of_restrictScalars_finite (Polynomial ℚ) _ _
  let ap := a * Polynomial.C a.leadingCoeff⁻¹
  have hm : ap.Monic := Polynomial.monic_mul_leadingCoeff_inv ha
  have hJ : Ideal.span ({ap} : Set (Polynomial ℚ)) = J :=
    Ideal.span_singleton_mul_right_unit
      ((isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha))).map
        Polynomial.C) a
  have : Module.Finite ℚ (Polynomial ℚ ⧸ Ideal.span {ap}) := hm.finite_quotient
  have : Module.Finite ℚ (Polynomial ℚ ⧸ J) :=
    Module.Finite.of_surjective (Ideal.quotientEquivAlgOfEq ℚ hJ).toLinearMap
      (Ideal.quotientEquivAlgOfEq ℚ hJ).surjective
  exact Module.Finite.trans (Polynomial ℚ ⧸ J) (B ⧸ I)

/-- Specialization to the monic plane equation over the base line. -/
theorem finiteMonicCurveFibre {F : Polynomial (Polynomial ℚ)} (hF : F.Monic)
    (B : Type v) [CommRing B] [Algebra (AdjoinRoot F) B] [Algebra ℚ[X] B] [Algebra ℚ B]
    [IsScalarTower ℚ[X] (AdjoinRoot F) B] [IsScalarTower ℚ ℚ[X] B]
    [Module.Finite (AdjoinRoot F) B] (a : ℚ[X]) (ha : a ≠ 0) :
    FiniteDimensional ℚ (B ⧸ Ideal.span {algebraMap ℚ[X] B a}) := by
  have := hF.finite_adjoinRoot
  exact finiteFibre (AdjoinRoot F) B a ha

section Table

variable {n : ℕ} {E : EffectiveField ℚ} {m : MonomialOrder.{0,w} (Fin n)}
variable (c : Comparison m)
local notation "S" => Stored E c.toStorageOrder
local notation "P" => MvPolynomial (Fin n) ℚ

open private lookup_valid coeff_denote sparse_nodup exponent_apply
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

private def coefficient (s : S) (a : Exponent n) : Code E :=
  ⟨Specs.GEO02.Storage.coefficientCode E.zeroCode a s.val, lookup_valid E.toEffectiveRing a (fun e he => (s.property.2 e he).1)⟩

private theorem coefficient_value (s : S) (a : Exponent n) :
    value (coefficient c s a) = (denote s).coeff a.toFinsupp :=
  (coeff_denote E.toEffectiveRing a (sparse_nodup s.property)).symm

private def exponentIndex (a : Exponent n) : ℕ := Encodable.encode (List.ofFn a)

private def exponentLE (a b : Exponent n) : Prop := exponentIndex a ≤ exponentIndex b

local instance : DecidableRel (exponentLE (n := n)) := fun a b =>
  inferInstanceAs (Decidable (exponentIndex a ≤ exponentIndex b))

local instance : IsTrans (Exponent n) exponentLE :=
  ⟨fun _ _ _ ha hb => Nat.le_trans ha hb⟩

local instance : Std.Antisymm (exponentLE (n := n)) :=
  ⟨fun _ _ ha hb => List.ofFn_injective (Encodable.encode_injective (Nat.le_antisymm ha hb))⟩

local instance : Std.Total (exponentLE (n := n)) :=
  ⟨fun a b => Nat.le_total (exponentIndex a) (exponentIndex b)⟩

private def exponentsList (s : Finset (Exponent n)) : List (Exponent n) :=
  s.sort exponentLE

private theorem exponentsList_nodup (s : Finset (Exponent n)) :
    (exponentsList s).Nodup :=
  Finset.sort_nodup _ _

private theorem mem_exponentsList (s : Finset (Exponent n)) (a : Exponent n) :
    a ∈ exponentsList s ↔ a ∈ s :=
  Finset.mem_sort _

private theorem remainder_properties (G : List S) (I : Ideal P)
    (hG : isGroebnerBasis m I (G.map denote)) (f : S) :
    let hnonzero : ∀ g ∈ G, denote g ≠ 0 :=
      fun _g hg => (hG.1 _ (List.mem_map_of_mem hg)).1
    let r := ((CodedDivision.algorithms E c).divide G f hnonzero).2.2
    Ideal.Quotient.mk I (denote r) = Ideal.Quotient.mk I (denote f) ∧
      ∀ a ∈ (denote r).support, a ∈ standardExponents m I := by
  intro hnonzero r
  let A := CodedDivision.algorithms E c
  have h := (A.output_check G f _ _ hnonzero).mp (A.divide_correct G f hnonzero).2
  have h₁ := h.1
  change _ = _ + denote r at h₁
  constructor
  · rw [h₁, map_add, map_sum, Finset.sum_eq_zero, zero_add]
    intro i _
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hG.1 _ (List.get_mem _ _)).2, mul_zero]
  · intro a ha
    change MvPolynomial.monomial a (1 : ℚ) ∉ initialIdeal m I
    have hh : leadingMonomialIdeal m (G.map denote) = initialIdeal m I := hG.2
    rw [← hh, monomial_mem_leadingMonomialIdeal_iff]
    exact fun ⟨i, hi⟩ => h.2.1 a ha i hi

private theorem quotient_expansion (I : Ideal P) {d : ℕ} (e : Fin d → Exponent n)
    (he : Function.Injective e) (f : P)
    (hs : ∀ a ∈ f.support, a ∈ Set.range (fun i => (e i).toFinsupp)) :
    Ideal.Quotient.mk I f =
      ∑ i, f.coeff (e i).toFinsupp • Ideal.Quotient.mk I (monomial (e i).toFinsupp 1) := by
  classical
  let exp : Fin d → (Fin n →₀ ℕ) := fun i => (e i).toFinsupp
  have hinj : Function.Injective exp := Exponent.toFinsupp.injective.comp he
  have hsub : f.support ⊆ Finset.univ.image exp := fun a ha => by
    obtain ⟨i, rfl⟩ := hs a ha
    exact Finset.mem_image_of_mem exp (Finset.mem_univ i)
  have hsum : f = ∑ i, monomial (exp i) (f.coeff (exp i)) := by
    calc
      f = ∑ a ∈ f.support, monomial a (f.coeff a) := f.as_sum
      _ = ∑ a ∈ Finset.univ.image exp, monomial a (f.coeff a) := by
        apply Finset.sum_subset hsub
        intro a _ ha
        simp [MvPolynomial.notMem_support_iff.mp ha]
      _ = _ := Finset.sum_image (fun _ _ _ _ h => hinj h)
  calc
    Ideal.Quotient.mk I f = Ideal.Quotient.mkₐ ℚ I f := rfl
    _ = Ideal.Quotient.mkₐ ℚ I (∑ i, monomial (exp i) (f.coeff (exp i))) := congrArg _ hsum
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ = f.coeff (exp i) • (Ideal.Quotient.mkₐ ℚ I) (monomial (exp i) 1)
      rw [← map_smul (Ideal.Quotient.mkₐ ℚ I)]
      simp [exp, smul_monomial, smul_eq_mul]

private def normalFormTable (G : List S) (hnonzero : ∀ g ∈ G, denote g ≠ 0)
    (s : Finset (Exponent n)) : MultiplicationData E n :=
  let l := exponentsList s
  let oneCode : Code E := ⟨E.oneCode, ⟨1, E.one_correct⟩⟩
  ⟨l.length, l.get, fun i j k =>
    let p := CodedDivision.single E c (l.get i + l.get j) oneCode
    let r := ((CodedDivision.algorithms E c).divide G p hnonzero).2.2
    coefficient c r (l.get k)⟩

private theorem normalFormTable_correct (G : List S) (I : Ideal P)
    (hG : isGroebnerBasis m I (G.map denote)) (s : Finset (Exponent n))
    (hs : ∀ a : Fin n →₀ ℕ, (fun i => a i) ∈ s ↔ a ∈ standardExponents m I) :
    (normalFormTable c G (fun _g hg => (hG.1 _ (List.mem_map_of_mem hg)).1) s).Correct m I := by
  let l := exponentsList s
  let e : Fin l.length → Exponent n := l.get
  have he : Function.Injective e := (exponentsList_nodup s).injective_get
  have hstandard (a : Exponent n) : a ∈ Set.range e ↔ a.toFinsupp ∈ standardExponents m I := by
    rw [show a ∈ Set.range e ↔ a ∈ l from List.mem_iff_get.symm, mem_exponentsList]
    simpa [exponent_apply] using hs a.toFinsupp
  let oneCode : Code E := ⟨E.oneCode, ⟨1, E.one_correct⟩⟩
  let product (i j : Fin l.length) : S := CodedDivision.single E c (e i + e j) oneCode
  let rem (i j : Fin l.length) : S := ((CodedDivision.algorithms E c).divide G (product i j)
    (fun g hg => (hG.1 _ (List.mem_map_of_mem hg)).1)).2.2
  change Function.Injective e ∧ (∀ a, a ∈ Set.range e ↔ _) ∧ _
  refine ⟨he, hstandard, ?_⟩
  obtain ⟨b₀, hb₀⟩ := existsStandardMonomialBasis m I _ hG
  let idx : Fin l.length → standardExponents m I := fun i =>
    ⟨(e i).toFinsupp, (hstandard _).mp ⟨i, rfl⟩⟩
  have hidx : Function.Bijective idx := by
    constructor
    · intro i j h
      exact he (Exponent.toFinsupp.injective (congrArg Subtype.val h))
    · intro a
      obtain ⟨i, hi⟩ := (hstandard (Exponent.toFinsupp.symm a.val)).mpr (by simp)
      refine ⟨i, Subtype.ext ?_⟩
      simp [idx, hi]
  let b := b₀.reindex (Equiv.ofBijective idx hidx).symm
  have hb (i : Fin l.length) : b i = Ideal.Quotient.mk I (monomial (e i).toFinsupp 1) := by
    rw [Module.Basis.reindex_apply]
    exact hb₀ (idx i)
  refine ⟨b, hb, ?_⟩
  change ∀ i j k : Fin l.length, value (coefficient c (rem i j) (e k)) = b.repr (b i * b j) k
  intro i j k
  have hr := remainder_properties c G I hG (product i j)
  have hp : Ideal.Quotient.mk I (denote (rem i j)) = b i * b j := by
    rw [hr.1, hb, hb, ← map_mul, monomial_mul_monomial]
    have ha : (e i + e j).toFinsupp = (e i).toFinsupp + (e j).toFinsupp := by
      ext t
      simp [exponent_apply]
    simp [product, ha, oneCode, ScalarCoding.value, E.one_correct]
  have hspan (a : Fin n →₀ ℕ) (ha : a ∈ (denote (rem i j)).support) :
      a ∈ Set.range (fun t => (e t).toFinsupp) := by
    obtain ⟨t, ht⟩ := (hstandard (Exponent.toFinsupp.symm a)).mpr (by simpa using hr.2 a ha)
    exact ⟨t, by simp [ht]⟩
  have hsum := quotient_expansion I e he _ hspan
  rw [hp] at hsum
  simp only [← hb] at hsum
  change value (coefficient c (rem i j) (e k)) = _
  rw [coefficient_value, hsum]
  simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]

def computeFibreMultiplication : Specs.GEO02.D02_03.FibreRadical.multiplicationType.{w} := by
  intro n E m c F
  dsimp only
  intro hf
  let out := buchberger E c F
  let G := out.val.entries
  have hG := out.property.2.2.2
  let leaders := G.map (fun g => (CodedDivision.leader E c g).1)
  have hleaders : leaders = (G.map denote).map (fun g i => m.degree g i) := by
    simp only [leaders, List.map_map]
    apply List.map_congr_left
    intro g _
    funext i
    change _ = m.degree (denote g) i
    rw [← CodedDivision.leader_degree E c g, exponent_apply]
  have hsome : (enumerateStandardExponents leaders).isSome := by
    rw [Option.isSome_iff_ne_none, hleaders]
    exact fun h => (enumerateStandardExponents_eq_none_iff m _ _ hG).mp h hf
  let s := (enumerateStandardExponents leaders).get hsome
  have hs := (enumerateStandardExponents_eq_some m _ _ hG s
    (by
      change enumerateStandardExponents ((G.map denote).map fun g i => m.degree g i) = _
      rw [← hleaders]
      exact (Option.some_get hsome).symm)).1
  exact ⟨normalFormTable c G (fun g hg => (hG.1 _ (List.mem_map_of_mem hg)).1) s,
    normalFormTable_correct c G _ hG s hs⟩

theorem fibreMultiplication : Specs.GEO02.D02_03.FibreRadical.multiplication.{w} :=
  ⟨computeFibreMultiplication⟩

/-- The computed table has no entries when the quotient is the zero algebra. -/
theorem fibreMultiplication_size_zero (F : List S)
    (hfin : FiniteDimensional ℚ (P ⧸ Ideal.span {p | p ∈ F.map (denote (E := E))}))
    (hzero : Subsingleton (P ⧸ Ideal.span {p | p ∈ F.map (denote (E := E))})) :
    (computeFibreMultiplication c F hfin).val.size = 0 := by
  obtain ⟨b, _, _⟩ := (computeFibreMultiplication c F hfin).property.2.2
  by_contra h
  let i : Fin (computeFibreMultiplication c F hfin).val.size := ⟨0, Nat.pos_of_ne_zero h⟩
  exact (b.linearIndependent.ne_zero i) (Subsingleton.elim (b i) 0)

end Table

section Lift

variable {n : ℕ} {E : EffectiveField ℚ} {m : MonomialOrder.{0,w} (Fin n)}
variable (c : Comparison m)
local notation "S" => Stored E c.toStorageOrder
local notation "Pₙ" => MvPolynomial (Fin n) ℚ

private def storeCode (p : PolynomialCode) (hp : p.Valid E.toScalarCoding n) : S :=
  CodedDivision.sum E c (p.attach.map fun t =>
    CodedDivision.single E c (fun i => t.val.1[i.val]?.getD 0)
      ⟨t.val.2, (hp t.val t.property).2⟩)

private theorem denote_storeCode (p : PolynomialCode) (hp : p.Valid E.toScalarCoding n) :
    denote (storeCode c p hp) = p.denote E.toScalarCoding n := by
  rw [storeCode, CodedDivision.denote_sum]
  unfold PolynomialCode.denote SparseStorage.denote
  rw [List.map_map, List.map_map]
  congr 1
  let f := fun t : List ℕ × ℕ =>
    monomial (Exponent.toFinsupp (fun i : Fin n => t.1[i.val]?.getD 0)) (E.value t.2)
  calc
    _ = p.attach.map (fun t => f t.val) := by
      apply List.map_congr_left
      intro t _
      exact CodedDivision.denote_single E c _ _
    _ = _ := List.attach_map_val

private theorem liftVector_valid (D : MultiplicationData E n) (v : Vector (Code E) D.size) :
    (liftVector D v).Valid E.toScalarCoding n := by
  intro t ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨List.length_ofFn, (v[i]).property⟩

private theorem liftVector_denote (D : MultiplicationData E n) (v : Vector (Code E) D.size) :
    (liftVector D v).denote E.toScalarCoding n =
      ∑ i, value (v[i]) • monomial (D.exponents i).toFinsupp 1 := by
  have hexp (i : Fin D.size) : (fun j : Fin n =>
      ((List.ofFn (D.exponents i))[j.val]?).getD 0) = D.exponents i := by
    funext j
    simp
  simp only [liftVector, PolynomialCode.denote, SparseStorage.denote, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply, smul_monomial, smul_eq_mul, mul_one, value, hexp]

private theorem radical_lift_span {B : Type*} [CommRing B] [Algebra ℚ B]
    (a : B) {d : ℕ} (z : Fin d → B)
    (hz : Submodule.span ℚ (Set.range fun i => Ideal.Quotient.mk (Ideal.span {a}) (z i)) =
      (nilradical (B ⧸ Ideal.span {a})).restrictScalars ℚ) :
    Ideal.span (insert a (Set.range z)) = (Ideal.span ({a} : Set B)).radical := by
  let I : Ideal B := Ideal.span {a}
  let J : Ideal B := Ideal.span (insert a (Set.range z))
  let q := Ideal.Quotient.mkₐ ℚ I
  have hIJ : I ≤ J := Ideal.span_mono (by simp)
  have hker : RingHom.ker q.toRingHom = I := Ideal.mk_ker
  have hpre : (nilradical (B ⧸ I)).comap q.toRingHom = I.radical := by
    rw [nilradical, Ideal.comap_radical]
    change (Ideal.comap q.toRingHom ⊥).radical = _
    rw [← RingHom.ker_eq_comap_bot, hker]
  have hmap : J.map q.toRingHom = nilradical (B ⧸ I) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      apply Ideal.span_le.mpr
      intro x hx
      rcases hx with hx | ⟨i, rfl⟩
      · rw [hpre, hx]
        exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton a))
      · change q (z i) ∈ (nilradical (B ⧸ I)).restrictScalars ℚ
        rw [← hz]
        exact Submodule.subset_span ⟨i, rfl⟩
    · intro x hx
      change x ∈ (nilradical (B ⧸ I)).restrictScalars ℚ at hx
      rw [← hz] at hx
      have hle : Submodule.span ℚ (Set.range fun i => Ideal.Quotient.mk I (z i)) ≤
          (J.map q.toRingHom).restrictScalars ℚ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      exact hle hx
  rw [← hpre, ← hmap, Ideal.comap_map_of_surjective q.toRingHom Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr hIJ]

private theorem fibre_kernel {B : Type*} [CommRing B] [Algebra ℚ B]
    (f : Pₙ →ₐ[ℚ] B) (hf : Function.Surjective f) (r : Pₙ) :
    RingHom.ker ((Ideal.Quotient.mkₐ ℚ (Ideal.span {f r})).comp f).toRingHom =
      Ideal.span {r} ⊔ RingHom.ker f.toRingHom := by
  have hmap : Ideal.map f.toRingHom (Ideal.span {r}) = Ideal.span {f r} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  change RingHom.ker ((Ideal.Quotient.mkₐ ℚ (Ideal.span {f r})).toRingHom.comp f.toRingHom) = _
  let q := Ideal.Quotient.mkₐ ℚ (Ideal.span {f r})
  change RingHom.ker (q.toRingHom.comp f.toRingHom) = _
  have hk : RingHom.ker q.toRingHom = Ideal.span {f r} := Ideal.mk_ker
  rw [← RingHom.comap_ker, hk, ← hmap]
  exact Ideal.comap_map_of_surjective f.toRingHom hf _

set_option maxHeartbeats 600000 in
def computeRadicalFromRepresentative :
    Specs.GEO02.D02_03.FibreRadical.radicalFromRepresentativeType.{u,v,w} := by
  intro A _ _ K _ _ _ E P Q m c a r hQ hr hae hfin
  let F := storeCode c r hr :: Q.presentation.2.attach.map fun t =>
    storeCode c t.val (hQ.1 t.val t.property)
  have hequiv : ∃ e : (MvPolynomial (Fin Q.presentation.1) ℚ ⧸
      Ideal.span {p | p ∈ F.map (denote (E := E))}) ≃ₐ[ℚ]
      (Q.image K P ⧸ Ideal.span {Q.evalCode K P r}),
      ∀ p, e (Ideal.Quotient.mk _ p) =
        Ideal.Quotient.mk (Ideal.span {Q.evalCode K P r}) ((Q.eval K P).rangeRestrict p) := by
    let f := (Q.eval K P).rangeRestrict
    let J : Ideal (Q.image K P) := Ideal.span {Q.evalCode K P r}
    let φ := (Ideal.Quotient.mkₐ ℚ J).comp f
    have hf : Function.Surjective f := fun x => by
      obtain ⟨p, hp⟩ := x.property
      exact ⟨p, Subtype.ext hp⟩
    have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp hf
    let I := Ideal.span {p | p ∈ F.map (denote (E := E))}
    have hI : I = RingHom.ker φ.toRingHom := by
      have hφker : RingHom.ker φ.toRingHom =
          Ideal.span {r.denote E.toScalarCoding Q.presentation.1} ⊔ RingHom.ker f.toRingHom :=
        fibre_kernel f hf _
      rw [hφker]
      have hker : RingHom.ker f.toRingHom = Q.presentation.relations E.toScalarCoding := by
        rw [hQ.2.2.2]
        exact AlgHom.ker_rangeRestrict _
      rw [hker, PresentationCode.relations, ← Ideal.span_union]
      change Ideal.span {p | p ∈ F.map (denote (E := E))} = _
      apply congrArg Ideal.span
      have hF : F.map (denote (E := E)) =
          r.denote E.toScalarCoding Q.presentation.1 ::
            Q.presentation.2.map (fun g => g.denote E.toScalarCoding Q.presentation.1) := by
        unfold F
        simp only [List.map_cons, List.map_map]
        rw [denote_storeCode]
        congr 1
        calc
          _ = Q.presentation.2.attach.map
              (fun t => t.val.denote E.toScalarCoding Q.presentation.1) := by
            apply List.map_congr_left
            intro t _
            exact denote_storeCode c _ _
          _ = _ := List.attach_map_val
      simp only [hF]
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, List.mem_cons, List.mem_map]
    let eqv : (MvPolynomial (Fin Q.presentation.1) ℚ ⧸ I) ≃ₐ[ℚ] (Q.image K P ⧸ J) :=
      (Ideal.quotientEquivAlgOfEq ℚ hI).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)
    have heqv (p : MvPolynomial (Fin Q.presentation.1) ℚ) :
        eqv (Ideal.Quotient.mk I p) = φ p := by
      change (Ideal.quotientKerAlgEquivOfSurjective hφ)
        ((Ideal.quotientEquivAlgOfEq ℚ hI) (Ideal.Quotient.mk I p)) = _
      rw [Ideal.quotientEquivAlgOfEq_mk]
      exact Ideal.quotientKerAlgEquivOfSurjective_mk hφ p
    exact ⟨eqv, heqv⟩
  have hfinI : FiniteDimensional ℚ (MvPolynomial (Fin Q.presentation.1) ℚ ⧸
      Ideal.span {p | p ∈ F.map (denote (E := E))}) := by
    obtain ⟨e, _⟩ := hequiv
    let := hfin
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let D := computeFibreMultiplication c F hfinI
  let out := basisProgram D.val.table
  let p := fun i : Fin out.1 => liftVector D.val (out.2 i)
  refine ⟨r :: List.ofFn p, ?_, ⟨(Q.evalCode K P r).property |> (fun h => hae ▸ h), ?_⟩⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hr
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      exact liftVector_valid _ _
  · obtain ⟨eqv, heqv⟩ := hequiv
    let J : Ideal (Q.image K P) := Ideal.span {Q.evalCode K P r}
    let φ := (Ideal.Quotient.mkₐ ℚ J).comp (Q.eval K P).rangeRestrict
    obtain ⟨b₀, hb₀, htable⟩ := D.property.2.2
    let b := b₀.map eqv.toLinearEquiv
    have htable' (i j l : Fin D.val.size) :
        value (D.val.table i j l) = b.repr (b i * b j) l := by
      rw [htable, Module.Basis.map_repr, Module.Basis.map_apply, Module.Basis.map_apply]
      change b₀.repr (b₀ i * b₀ j) l =
        b₀.repr (eqv.symm (eqv (b₀ i) * eqv (b₀ j))) l
      rw [← map_mul eqv (b₀ i) (b₀ j), AlgEquiv.symm_apply_apply]
    have hnil := TraceNilradical.nilradicalBasis_correct b D.val.table htable'
    let z := fun i => Q.evalCode K P (p i)
    have hz (i : Fin out.1) :
        Ideal.Quotient.mk J (z i) = b.equivFun.symm (vectorValue (out.2 i)) := by
      change φ ((p i).denote E.toScalarCoding _) = _
      rw [Module.Basis.equivFun_symm_apply, show p i = liftVector D.val (out.2 i) from rfl,
        liftVector_denote, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, Module.Basis.map_apply, hb₀, AlgEquiv.toLinearEquiv_apply, heqv]
      rfl
    have hspan := radical_lift_span (Q.evalCode K P r) z
      (by
        change Submodule.span ℚ (Set.range fun i : Fin out.1 => Ideal.Quotient.mk J (z i)) = _
        simp only [hz]
        exact hnil.2)
    have ha' : (⟨algebraMap A K a, hae ▸ (Q.evalCode K P r).property⟩ :
        Q.image K P) = Q.evalCode K P r := Subtype.ext hae.symm
    rw [ha', ← hspan]
    congr 1
    ext x
    change (∃ g ∈ r :: List.ofFn p, Q.evalCode K P g = x) ↔ _
    simp only [List.mem_cons, List.mem_ofFn, Set.mem_insert_iff, Set.mem_range, z]
    constructor
    · rintro ⟨g, rfl | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨r, Or.inl rfl, rfl⟩
      · exact ⟨p i, Or.inr ⟨i, rfl⟩, rfl⟩

theorem radicalFromRepresentative : Specs.GEO02.D02_03.FibreRadical.radicalFromRepresentative.{u,v,w} :=
  ⟨computeRadicalFromRepresentative⟩

end Lift

section Representative

open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

open private value_add value_neg value_mul value_inv value_zero
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear

private def oneCode (E : EffectiveField ℚ) : Code E := ⟨E.oneCode, 1, E.one_correct⟩

private theorem oneCode_value (E : EffectiveField ℚ) : value (oneCode E) = 1 := by
  simp [oneCode, value, ScalarCoding.value, E.one_correct]

private def natCode (E : EffectiveField ℚ) : ℕ → Code E
  | 0 => IncrementalLinear.zero E
  | k+1 => (IncrementalLinear.add (natCode E k) (oneCode E)).1

private theorem natCode_value (E : EffectiveField ℚ) (n : ℕ) : value (natCode E n) = n := by
  induction n with
  | zero => exact value_zero
  | succ n ih => rw [natCode, value_add, ih, oneCode_value, Nat.cast_succ]

private def intCode (E : EffectiveField ℚ) : ℤ → Code E
  | .ofNat n => natCode E n
  | .negSucc n => (IncrementalLinear.neg (natCode E (n+1))).1

private theorem intCode_value (E : EffectiveField ℚ) (n : ℤ) : value (intCode E n) = n := by
  cases n <;> simp [intCode, natCode_value, value_neg, Int.cast_negSucc, Nat.cast_succ]

private def ratCode (E : EffectiveField ℚ) (q : ℚ) : Code E :=
  (IncrementalLinear.mul (intCode E q.num)
    (IncrementalLinear.inv (natCode E q.den) (by simp [natCode_value, q.den_ne_zero])).1).1

private theorem ratCode_value (E : EffectiveField ℚ) (q : ℚ) : value (ratCode E q) = q := by
  rw [ratCode, value_mul, value_inv, intCode_value, natCode_value, ← div_eq_mul_inv, Rat.num_div_den]

private def paddedExponent (n : ℕ) (xs : List ℕ) : Exponent n :=
  fun i => xs[i.val]?.getD 0

private theorem paddedExponent_ofFn {n : ℕ} (x : Exponent n) :
    paddedExponent n (List.ofFn x) = x := by
  funext i
  simp [paddedExponent]

private def rationalCode (E : EffectiveField ℚ) (n : ℕ) (p : List (List ℕ × ℚ)) :
    {r : PolynomialCode // r.Valid E.toScalarCoding n} :=
  ⟨p.map (fun (a, q) => (List.ofFn (paddedExponent n a), (ratCode E q).val)), by
    intro t ht
    obtain ⟨⟨a, q⟩, _, rfl⟩ := List.mem_map.mp ht
    exact ⟨List.length_ofFn, (ratCode E q).property⟩⟩

private theorem rationalCode_roundtrip (E : EffectiveField ℚ) (n : ℕ) (p : PolynomialCode) :
    (rationalCode E n (p.map fun t => (t.1, E.value t.2))).val.denote E.toScalarCoding n =
      p.denote E.toScalarCoding n := by
  unfold rationalCode PolynomialCode.denote SparseStorage.denote
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  change monomial (paddedExponent n (List.ofFn (paddedExponent n t.1))).toFinsupp
      (value (ratCode E (E.value t.2))) = monomial (paddedExponent n t.1).toFinsupp (E.value t.2)
  rw [paddedExponent_ofFn, ratCode_value]

variable {n : ℕ} {E : EffectiveField ℚ} {m : MonomialOrder.{0,w} (Fin n)}
variable (c : Comparison m)
local notation "S" => Stored E c.toStorageOrder

private theorem remainder_zero_iff (G : List S) (I : Ideal (MvPolynomial (Fin n) ℚ))
    (hG : isGroebnerBasis m I (G.map denote)) (f : S) :
    let hnonzero : ∀ g ∈ G, denote g ≠ 0 :=
      fun _g hg => (hG.1 _ (List.mem_map_of_mem hg)).1
    let r := ((CodedDivision.algorithms E c).divide G f hnonzero).2.2
    CodedDivision.eqb E c r (CodedDivision.zero E c) = true ↔ denote f ∈ I := by
  intro hnonzero r
  let D := CodedDivision.algorithms E c
  have hout := (D.output_check G f _ _ hnonzero).mp (D.divide_correct G f hnonzero).2
  have heq := (remainder_properties c G I hG f).1
  rw [CodedDivision.eqb_true, CodedDivision.denote_zero, ← Ideal.Quotient.eq_zero_iff_mem, ← heq,
    Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun h => by rw [h]; exact I.zero_mem,
    fun h => eq_zero_of_mem_of_indivisibleSupport m I _ hG h hout.2.1⟩

variable {K : Type v} [Field K] [Algebra ℚ K]

private abbrev StoredFraction (f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)) :=
  {p : S × S // f.out (denote p.2) ≠ 0}

private noncomputable def fractionValue {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (p : StoredFraction (E := E) c f) : K :=
  f.out (denote p.val.1) / f.out (denote p.val.2)

private def fractionConstant (f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)) (q : Code E) :
    StoredFraction (E := E) c f :=
  ⟨(CodedDivision.single E c 0 q, CodedDivision.single E c 0 (oneCode E)), by
    simp [CodedDivision.denote_single, oneCode, ScalarCoding.value,
      E.one_correct, show (0 : Exponent n).toFinsupp = 0 by ext i; simp [exponent_apply]]⟩

private theorem fractionConstant_value (f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)) (q : Code E) :
    fractionValue c (fractionConstant c f q) = algebraMap ℚ K (value q) := by
  have hzero : (0 : Exponent n).toFinsupp = 0 := by ext i; simp [exponent_apply]
  simp only [fractionValue, fractionConstant, CodedDivision.denote_single, hzero,
    ← MvPolynomial.C_apply]
  change f.out (C (value q)) / f.out (C (value (oneCode E))) = _
  rw [show f.out (C (value q)) = algebraMap ℚ K (value q) from f.out.commutes _,
    show f.out (C (value (oneCode E))) = algebraMap ℚ K (value (oneCode E)) from f.out.commutes _]
  rw [oneCode_value, map_one, div_one]

private def fractionMul {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)} (p q : StoredFraction (E := E) c f) :
    StoredFraction (E := E) c f :=
  ⟨(CodedDivision.mul E c p.val.1 q.val.1, CodedDivision.mul E c p.val.2 q.val.2), by
    simp [p.property, q.property]⟩

private theorem fractionMul_value {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (p q : StoredFraction (E := E) c f) :
    fractionValue c (fractionMul c p q) = fractionValue c p * fractionValue c q := by
  simp [fractionMul, fractionValue, div_mul_div_comm]

private def fractionAdd {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)} (p q : StoredFraction (E := E) c f) :
    StoredFraction (E := E) c f :=
  ⟨(CodedDivision.add E c (CodedDivision.mul E c p.val.1 q.val.2)
      (CodedDivision.mul E c q.val.1 p.val.2), CodedDivision.mul E c p.val.2 q.val.2), by
    simp [p.property, q.property]⟩

private theorem fractionAdd_value {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (p q : StoredFraction (E := E) c f) :
    fractionValue c (fractionAdd c p q) = fractionValue c p + fractionValue c q := by
  simp only [fractionAdd, fractionValue, CodedDivision.denote_add, CodedDivision.denote_mul,
    map_add, map_mul]
  rw [div_add_div _ _ p.property q.property, mul_comm (f.out (denote q.val.1))]

private def fractionPow {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (p : StoredFraction (E := E) c f) : ℕ → StoredFraction (E := E) c f
  | 0 => fractionConstant c f (oneCode E)
  | k+1 => fractionMul c (fractionPow p k) p

private theorem fractionPow_value {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (p : StoredFraction (E := E) c f) (k : ℕ) :
    fractionValue c (fractionPow c p k) = fractionValue c p ^ k := by
  induction k with
  | zero => simp [fractionPow, fractionConstant_value, oneCode_value]
  | succ k ih => rw [fractionPow, fractionMul_value, ih, pow_succ]

private def fractionProduct {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (xs : List (StoredFraction (E := E) c f)) : StoredFraction (E := E) c f :=
  xs.foldr (fractionMul c) (fractionConstant c f (oneCode E))

private theorem fractionProduct_value {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (xs : List (StoredFraction (E := E) c f)) :
    fractionValue c (fractionProduct c xs) = (xs.map (fractionValue c)).prod := by
  induction xs with
  | nil => simp [fractionProduct, fractionConstant_value, oneCode_value]
  | cons x xs ih =>
    change fractionValue c (fractionMul c x (fractionProduct c xs)) = _
    rw [fractionMul_value, ih, List.map_cons, List.prod_cons]

private def fractionSum {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (xs : List (StoredFraction (E := E) c f)) : StoredFraction (E := E) c f :=
  xs.foldr (fractionAdd c) (fractionConstant c f (IncrementalLinear.zero E))

private theorem fractionSum_value {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (xs : List (StoredFraction (E := E) c f)) :
    fractionValue c (fractionSum c xs) = (xs.map (fractionValue c)).sum := by
  induction xs with
  | nil => simp [fractionSum, fractionConstant_value, value_zero]
  | cons x xs ih =>
    change fractionValue c (fractionAdd c x (fractionSum c xs)) = _
    rw [fractionAdd_value, ih, List.map_cons, List.sum_cons]

private def evaluateCode {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)} {d : ℕ}
    (x : Fin d → StoredFraction (E := E) c f) (p : PolynomialCode) (hp : p.Valid E.toScalarCoding d) :
    StoredFraction (E := E) c f :=
  fractionSum c (p.attach.map fun t =>
    fractionMul c (fractionConstant c f ⟨t.val.2, (hp t.val t.property).2⟩)
      (fractionProduct c (List.ofFn fun i : Fin d => fractionPow c (x i)
        (paddedExponent d t.val.1 i))))

private theorem evaluateCode_value {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)} {d : ℕ}
    (x : Fin d → StoredFraction (E := E) c f) (p : PolynomialCode) (hp : p.Valid E.toScalarCoding d) :
    fractionValue c (evaluateCode c x p hp) =
      aeval (fun i => fractionValue c (x i)) (p.denote E.toScalarCoding d) := by
  simp only [evaluateCode, fractionSum_value, List.map_map, PolynomialCode.denote,
    SparseStorage.denote, map_list_sum]
  congr 1
  let y := fun i => fractionValue c (x i)
  let term := fun t : List ℕ × ℕ => aeval y (monomial (paddedExponent d t.1).toFinsupp (E.value t.2))
  calc
    _ = p.attach.map (fun t => term t.val) := by
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, fractionMul_value, fractionConstant_value,
        fractionProduct_value, List.map_ofFn, List.prod_ofFn, fractionPow_value]
      simp [term, aeval_monomial, Finsupp.prod_fintype, exponent_apply, y, value]
    _ = _ := List.attach_map_val

private def equalToStored {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (G : List S) (hG : isGroebnerBasis m (RingHom.ker f.out.toRingHom) (G.map denote))
    (t : S) (p : StoredFraction (E := E) c f) :
    {b : Bool // b = true ↔ fractionValue c p = f.out (denote t)} := by
  let hG₀ : ∀ g ∈ G, denote g ≠ 0 := fun _ hg => (hG.1 _ (List.mem_map_of_mem hg)).1
  let diff := CodedDivision.sub E c p.val.1 (CodedDivision.mul E c t p.val.2)
  let rem := ((CodedDivision.algorithms E c).divide G diff hG₀).2.2
  refine ⟨CodedDivision.eqb E c rem (CodedDivision.zero E c), ?_⟩
  have hz : CodedDivision.eqb E c rem (CodedDivision.zero E c) = true ↔
      denote diff ∈ RingHom.ker f.out.toRingHom := remainder_zero_iff c G _ hG diff
  rw [hz]
  change f.out (denote diff) = 0 ↔ _
  simp only [diff, CodedDivision.denote_sub, CodedDivision.denote_mul, map_sub, map_mul,
    sub_eq_zero, fractionValue, div_eq_iff p.property]

private def searchCode {f : Erased (MvPolynomial (Fin n) ℚ →ₐ[ℚ] K)}
    (G : List S) (hG : isGroebnerBasis m (RingHom.ker f.out.toRingHom) (G.map denote))
    (t : S) {d : ℕ} (x : Fin d → StoredFraction (E := E) c f)
    (ht : ∃ q : PolynomialCode, aeval (fun i => fractionValue c (x i))
      (q.denote E.toScalarCoding d) = f.out (denote t)) :
    {q : PolynomialCode // q.Valid E.toScalarCoding d ∧
      aeval (fun i => fractionValue c (x i)) (q.denote E.toScalarCoding d) = f.out (denote t)} := by
  let candidate := fun j : ℕ =>
    rationalCode E d ((Encodable.decode (α := List (List ℕ × ℚ)) j).getD [])
  let test := fun j => equalToStored c G hG t
    (evaluateCode c x (candidate j).val (candidate j).property)
  have hc j : (test j).val = true ↔ aeval (fun i => fractionValue c (x i))
      ((candidate j).val.denote E.toScalarCoding d) = f.out (denote t) := by
    rw [← evaluateCode_value c x (candidate j).val (candidate j).property]
    exact (test j).property
  have hex : ∃ j, (test j).val = true := by
    obtain ⟨q, hq⟩ := ht
    let j := Encodable.encode (q.map fun t => (t.1, E.value t.2))
    refine ⟨j, (hc j).mpr ?_⟩
    simpa only [candidate, j, Encodable.encodek, Option.getD_some, rationalCode_roundtrip] using hq
  let j := Nat.find hex
  exact ⟨(candidate j).val, (candidate j).property, (hc j).mp (Nat.find_spec hex)⟩

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra ℚ A] [Algebra A K]
  [IsFractionRing A K] [IsScalarTower ℚ A K]
variable (P : BasePresentation E.toScalarCoding A)

private noncomputable def baseFieldEval : MvPolynomial (Fin P.code.1) ℚ →ₐ[ℚ] K :=
  (IsScalarTower.toAlgHom ℚ A K).comp P.eval

private def storeFraction {m₀ : MonomialOrder.{0,w} (Fin P.code.1)} (c₀ : Comparison m₀)
    (p : FractionCode) (hp : p.Valid P) : StoredFraction (E := E) c₀ (Erased.mk (baseFieldEval (K := K) P)) :=
  ⟨(storeCode c₀ p.1 hp.1, storeCode c₀ p.2 hp.2.1), by
    rw [Erased.out_mk, denote_storeCode]
    exact fun hz => hp.2.2 ((IsFractionRing.injective A K) (by simpa [baseFieldEval, BasePresentation.evalCode] using hz))⟩

private theorem storeFraction_value {m₀ : MonomialOrder.{0,w} (Fin P.code.1)}
    (c₀ : Comparison m₀) (p : FractionCode) (hp : p.Valid P) :
    fractionValue c₀ (storeFraction P c₀ p hp) = p.denote K P := by
  simp [fractionValue, storeFraction, denote_storeCode, baseFieldEval, FractionCode.denote,
    BasePresentation.evalCode]

set_option maxHeartbeats 600000 in
private def currentRepresentative {m₀ : MonomialOrder.{0,w} (Fin P.code.1)}
    (c₀ : Comparison m₀) (Q : EmbeddedPresentation) (hQ : Q.Valid K P)
    (r₀ : PolynomialCode) (hr₀ : r₀.Valid E.toScalarCoding P.code.1)
    (ha : algebraMap A K (P.evalCode r₀) ∈ Q.image K P) :
    {r : PolynomialCode // r.Valid E.toScalarCoding Q.presentation.1 ∧
      (Q.evalCode K P r : K) = algebraMap A K (P.evalCode r₀)} := by
  let F := P.code.2.attach.map fun t => storeCode c₀ t.val (P.valid t.val t.property)
  let gb := buchberger E c₀ F
  have hg : isGroebnerBasis m₀ (RingHom.ker (baseFieldEval P : _ →ₐ[ℚ] K).toRingHom)
      (gb.val.entries.map denote) := by
    have hspan : Ideal.span {g | g ∈ F.map (denote (E := E))} = P.code.relations E.toScalarCoding := by
      have hF : F.map (denote (E := E)) =
          P.code.2.map (fun p => p.denote E.toScalarCoding P.code.1) := by
        unfold F
        rw [List.map_map]
        calc
          _ = P.code.2.attach.map (fun p => p.val.denote E.toScalarCoding P.code.1) := by
            apply List.map_congr_left
            intro p _
            exact denote_storeCode c₀ _ _
          _ = _ := List.attach_map_val
      unfold PresentationCode.relations
      apply congrArg Ideal.span
      ext g
      simp [hF, eq_comm]
    have hker : RingHom.ker (baseFieldEval P : _ →ₐ[ℚ] K).toRingHom =
        RingHom.ker P.eval.toRingHom :=
      RingHom.ker_comp_of_injective P.eval.toRingHom (IsFractionRing.injective A K)
    rw [hker, ← P.exactRelations, ← hspan]
    exact gb.property.2.2.2
  let x (i : Fin Q.presentation.1) :=
    let j : Fin Q.2.length := i.cast hQ.2.1.symm
    storeFraction (K := K) P c₀ (Q.2.get j) (hQ.2.2.1 _ (List.get_mem _ _))
  have hx : aeval (fun i => fractionValue c₀ (x i)) = Q.eval K P := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, EmbeddedPresentation.eval, aeval_X]
    have hidx : i.val < Q.2.length := by rw [hQ.2.1]; exact i.isLt
    simp [x, storeFraction_value, List.getElem?_eq_getElem hidx]
  let t := storeCode c₀ r₀ hr₀
  have ht : baseFieldEval P (denote t) = algebraMap A K (P.evalCode r₀) := by
    rw [denote_storeCode]
    rfl
  have he : ∃ q : PolynomialCode, aeval (fun i => fractionValue c₀ (x i))
      (q.denote E.toScalarCoding Q.presentation.1) = baseFieldEval P (denote t) := by
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, _, hq⟩ := polynomialRepresentable E.toScalarCoding Q.presentation.1 p
    exact ⟨q, by rw [hx, hq, ht]; exact hp⟩
  have ht' : (Erased.mk (baseFieldEval (K := K) P)).out (denote t) =
      algebraMap A K (P.evalCode r₀) := by simpa only [Erased.out_mk] using ht
  let r := searchCode c₀ gb.val.entries (by simpa only [Erased.out_mk] using hg) t x
    (by simpa only [Erased.out_mk] using he)
  exact ⟨r.val, r.property.1,
    (congrArg (fun h : MvPolynomial (Fin Q.presentation.1) ℚ →ₐ[ℚ] K =>
      h (r.val.denote E.toScalarCoding Q.presentation.1)) hx).symm.trans
      (r.property.2.trans ht')⟩

end Representative

section LexicographicComparison

open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

private def lexLess : {n : ℕ} → Exponent n → Exponent n → Bool
  | 0, _, _ => false
  | _+1, a, b =>
    if a 0 = b 0 then lexLess (a ∘ Fin.succ) (b ∘ Fin.succ) else decide (a 0 < b 0)

private theorem lexLess_correct {n : ℕ} (a b : Exponent n) :
    lexLess a b = true ↔ ∃ i, (∀ j : Fin n, j < i → a j = b j) ∧ a i < b i := by
  induction n with
  | zero => simp [lexLess]
  | succ n ih =>
    rw [Fin.exists_fin_succ]
    simp only [Fin.not_lt_zero, false_implies, forall_const, true_and, Fin.forall_fin_succ,
      Fin.succ_pos, Fin.succ_lt_succ_iff]
    by_cases h : a 0 = b 0
    · simp [lexLess, h, ih, Function.comp_def]
    · simp [lexLess, h]

private theorem lexLess_primrec (n : ℕ) : Primrec₂ (@lexLess n) := by
  induction n with
  | zero => exact Primrec.const false
  | succ n ih =>
    let head₁ : Exponent (n+1) × Exponent (n+1) → ℕ := fun p => p.1 0
    let head₂ : Exponent (n+1) × Exponent (n+1) → ℕ := fun p => p.2 0
    have h₁ : Primrec head₁ := Primrec.fin_app.comp Primrec.fst (Primrec.const 0)
    have h₂ : Primrec head₂ := Primrec.fin_app.comp Primrec.snd (Primrec.const 0)
    have ht₁ : Primrec (fun p : Exponent (n+1) × Exponent (n+1) => p.1 ∘ Fin.succ) :=
      Primrec.fin_curry.mpr (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fin_succ.comp Primrec.snd))
    have ht₂ : Primrec (fun p : Exponent (n+1) × Exponent (n+1) => p.2 ∘ Fin.succ) :=
      Primrec.fin_curry.mpr (Primrec.fin_app.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fin_succ.comp Primrec.snd))
    exact Primrec.ite (Primrec.eq.comp h₁ h₂) (ih.comp ht₁ ht₂) (Primrec.nat_lt.comp h₁ h₂).decide

private theorem lexLess_monomialOrder {n : ℕ} (a b : Exponent n) :
    lexLess a b = true ↔
      (MonomialOrder.lex (σ := Fin n)).toSyn a.toFinsupp <
      (MonomialOrder.lex (σ := Fin n)).toSyn b.toFinsupp := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff, lexLess_correct]
  simp [exponent_apply]

/-- The finite exponent comparison used when no other monomial order is chosen. -/
def fibreLexComparison (n : ℕ) : Comparison (MonomialOrder.lex (σ := Fin n)) where
  less := lexLess
  computable := (lexLess_primrec n).to_comp
  exact_lt := lexLess_monomialOrder
  irrefl a := Bool.eq_false_iff.mpr fun h => lt_irrefl _ ((lexLess_monomialOrder a a).mp h)
  trans hab hbc := (lexLess_monomialOrder _ _).mpr <|
    lt_trans ((lexLess_monomialOrder _ _).mp hab) ((lexLess_monomialOrder _ _).mp hbc)
  total {a b} hab := by
    have hh := ((MonomialOrder.lex (σ := Fin n)).toSyn.injective.comp
      Exponent.toFinsupp.injective).ne hab
    exact (lt_or_gt_of_ne hh).imp (lexLess_monomialOrder _ _).mpr (lexLess_monomialOrder _ _).mpr

end LexicographicComparison

section Plane

variable {A : Type u} [CommRing A] [Algebra ℚ A] [Algebra ℚ[X] A]
    [IsScalarTower ℚ ℚ[X] A] [Module.Finite ℚ[X] A]
variable {K : Type v} [Field K] [Algebra A K] [Algebra ℚ K] [IsScalarTower ℚ A K]
variable {E : EffectiveField ℚ}

private theorem finitePresentedFibre (P : BasePresentation E.toScalarCoding A)
    (Q : EmbeddedPresentation) (hQ : Q.Intermediate K P)
    (a : ℚ[X]) (ha : a ≠ 0) (r : PolynomialCode)
    (hr : (Q.evalCode K P r : K) = algebraMap A K (algebraMap ℚ[X] A a)) :
    FiniteDimensional ℚ (Q.image K P ⧸ Ideal.span {Q.evalCode K P r}) := by
  let B := Q.image K P
  let f : A →ₐ[ℚ] B := (IsScalarTower.toAlgHom ℚ A K).codRestrict B hQ.2.1
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower ℚ A B := IsScalarTower.of_algHom f
  let : Algebra ℚ[X] B := ((algebraMap A B).comp (algebraMap ℚ[X] A)).toAlgebra
  let : IsScalarTower ℚ[X] A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower ℚ ℚ[X] B := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ B q = f (algebraMap ℚ[X] A (algebraMap ℚ ℚ[X] q))
    rw [← IsScalarTower.algebraMap_apply ℚ ℚ[X] A, f.commutes]
  have : Algebra.FiniteType ℚ B := by
    apply Algebra.FiniteType.of_surjective (Q.eval K P).rangeRestrict
    intro z
    obtain ⟨p, hp⟩ := z.property
    exact ⟨p, Subtype.ext hp⟩
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType ℚ A B
  have hincl : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A B := ⟨fun z => by
    let : IsScalarTower A B K := hincl
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A B K) Subtype.val_injective).mp
      (hQ.2.2 z z.property)⟩
  have : Module.Finite A B := Algebra.IsIntegral.finite
  have hf := finiteFibre A B a ha
  have h : algebraMap ℚ[X] B a = Q.evalCode K P r := Subtype.ext hr.symm
  change FiniteDimensional ℚ (B ⧸ Ideal.span {Q.evalCode K P r})
  rw [← h]
  exact hf

def computePlaneFibreRadical : Specs.GEO02.D02_03.FibreRadical.planeFibreRadicalType.{u,v,w} := by
  intro A _ _ _ _ _ _ K _ _ _ _ _ E P Q m₀ c₀ m c a r₀ ha hr₀ hrep hQ
  let r := currentRepresentative P c₀ Q hQ.1 r₀ hr₀ (hQ.2.1 (P.evalCode r₀))
  have hr : (Q.evalCode K P r.val : K) = algebraMap A K (algebraMap ℚ[X] A a) :=
    r.property.2.trans (congrArg (algebraMap A K) hrep)
  exact computeRadicalFromRepresentative P Q c _ r.val hQ.1 r.property.1 hr
    (finitePresentedFibre P Q hQ a ha r.val hr)

theorem planeFibreRadical : Specs.GEO02.D02_03.FibreRadical.planeFibreRadical.{u,v,w} :=
  ⟨computePlaneFibreRadical⟩

end Plane

end JointGeometry.GEO02.Normalization
