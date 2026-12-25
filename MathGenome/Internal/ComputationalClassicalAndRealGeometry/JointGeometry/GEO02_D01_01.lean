import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_01_Average
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FieldLinear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.ReynoldsProjection

open Invariants IncrementalLinear MvPolynomial MonomialCount
open Specs.GEO02.Arithmetic (Entry addCode negCode)
open private terms term terms_products terms_cons add_value neg_value
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
open private vector_ofFn from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FieldLinear
open private value_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear

def computeBasis : Specs.GEO02.D01_01.basisAlgorithmType := @invariantBasisCodes

noncomputable section

variable {k : Type*} [Field k] {n d : ℕ} {G : Type*} [Group G]
variable {E : EffectiveField k}

theorem projection : Specs.GEO02.D01_01.projection := by
  intro k _ n G _ _ A hcard
  let P : MvPolynomial (Fin n) k →ₗ[fixedSubalgebra A] fixedSubalgebra A :=
    { toFun := fun f => ⟨reynolds A f, reynolds_mem_fixed A f⟩
      map_add' := fun f g => Subtype.ext (map_add (reynolds A) f g)
      map_smul' := fun a f => Subtype.ext (reynolds_mul_of_fixed A a.property f) }
  exact ⟨P, fun _ => rfl, fun a => Subtype.ext (reynolds_of_fixed A hcard a.property),
    fun d f => reynolds_mem_degree A d f.property, reynolds_image_degree A hcard⟩

private theorem exponent_apply (a : Exponent n) (i : Fin n) :
    Exponent.toFinsupp a i = a i := rfl

private theorem mem_degreeExponents (a : Exponent n) :
    a ∈ degreeExponents n d ↔ exponentDegree a = d := by
  simp only [degreeExponents, List.mem_filter, decide_eq_true_eq, mem_boxExponents]
  exact ⟨And.right, fun h => ⟨fun i => h ▸ Finset.single_le_sum
    (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i), h⟩⟩

private theorem exponent_injective :
    Function.Injective (@exponent n d) := by
  apply Exponent.toFinsupp.injective.comp
  apply List.nodup_iff_injective_get.mp
  apply List.Nodup.filter
  apply (boxExponents_pairwise_lex (fun _ : Fin n => d)).imp
  intro a b hl he
  subst b
  exact lt_irrefl _ hl

private theorem exponent_degree (i : MonomialIndex n d) : (exponent i).degree = d := by
  rw [Finsupp.degree_eq_sum]
  exact (mem_degreeExponents _).mp (List.get_mem _ _)

private theorem exists_exponent (a : Fin n →₀ ℕ) (h : a.degree = d) :
    ∃ i : MonomialIndex n d, exponent i = a := by
  let b := Exponent.toFinsupp.symm a
  have hb : exponentDegree b = d := by
    rw [← h, Finsupp.degree_eq_sum]
    exact Finset.sum_congr rfl fun i _ => congrFun
      (congrArg DFunLike.coe (Exponent.toFinsupp.apply_symm_apply a)) i
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_degreeExponents _).mpr hb)
  exact ⟨i, by rw [exponent, hi, Equiv.apply_symm_apply]⟩

private def expand (x : MonomialIndex n d → k) : degreePiece k n d :=
  ⟨∑ i, monomial (exponent i) (x i),
    (degreePiece k n d).sum_mem fun i _ => isHomogeneous_monomial _ (exponent_degree i)⟩

private theorem coordinates_expand (x : MonomialIndex n d → k) :
    coordinates n d (expand x) = x := by
  ext i
  change (∑ j, monomial (exponent j) (x j)).coeff (exponent i) = x i
  simp only [coeff_sum, coeff_monomial, exponent_injective.eq_iff]
  simp [eq_comm]

private theorem coordinates_injective :
    Function.Injective (coordinates (k := k) n d) := by
  intro f g h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = d
  · obtain ⟨i, rfl⟩ := exists_exponent a ha
    exact congrFun h i
  · have offDegree (f : degreePiece k n d) : f.val.coeff a = 0 := by
      by_contra hn
      apply ha
      rw [Finsupp.degree_eq_weight_one]
      exact (mem_homogeneousSubmodule d f.val).mp f.property hn
    rw [offDegree f, offDegree g]

theorem monomialCoordinates : Specs.GEO02.D01_01.monomialCoordinates := by
  intro k _ n d
  exact ⟨coordinates_injective, fun x => ⟨expand x, coordinates_expand x⟩⟩

private theorem expand_coordinates (f : degreePiece k n d) :
    expand (coordinates n d f) = f :=
  coordinates_injective (coordinates_expand _)

private theorem stacked_apply (input : MatrixGroupInput k n G E)
    (f : degreePiece k n d) (g : Fin input.codes.length) (i : MonomialIndex n d) :
    (stackedMatrix input d).mulVecLin (coordinates n d f) (finProdFinEquiv (g, i)) =
      (coordinates n d (degreeAction input.representation d (input.index.symm g) f) i) -
        coordinates n d f i := by
  let M := input.representation (input.index.symm g)
  let x := coordinates n d f
  change _ = (substitution M f.val).coeff (exponent i) - x i
  have hf : (∑ j, monomial (exponent j) (x j)) = f.val :=
    congrArg Subtype.val (expand_coordinates f)
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  simp only [stackedMatrix, Equiv.symm_apply_apply, sub_mul, Finset.sum_sub_distrib]
  change (∑ j, (substitution M (monomial (exponent j) 1)).coeff (exponent i) * x j) -
    (∑ j, (if i = j then 1 else 0) * x j) = _
  have hd : (∑ j, (if i = j then (1 : k) else 0) * x j) = x i := by
    simp [ite_mul]
  rw [hd, ← hf, map_sum, coeff_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hm : x j • monomial (exponent j) (1 : k) = monomial (exponent j) (x j) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [← hm, map_smul, coeff_smul, smul_eq_mul, mul_comm]

private theorem stacked_zero_iff (input : MatrixGroupInput k n G E)
    (f : degreePiece k n d) :
    (stackedMatrix input d).mulVecLin (coordinates n d f) = 0 ↔
      f ∈ degreeFixed input.representation d := by
  rw [mem_degreeFixed]
  constructor
  · intro h g
    have hcoord : coordinates n d (degreeAction input.representation d g f) =
        coordinates n d f := by
      ext i
      have hi := congrFun h (finProdFinEquiv (input.index g, i))
      rw [stacked_apply] at hi
      simpa only [Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] using hi
    exact congrArg Subtype.val (coordinates_injective hcoord)
  · intro h
    ext r
    obtain ⟨⟨g, i⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [stacked_apply]
    have he : degreeAction input.representation d (input.index.symm g) f = f :=
      Subtype.ext (h _)
    simp [he]

theorem commonKernel : Specs.GEO02.D01_01.commonKernel := by
  intro k _ n G _ E input d
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨expand x, (stacked_zero_iff input _).mp ?_, coordinates_expand x⟩
    rwa [coordinates_expand]
  · rintro ⟨f, hf, rfl⟩
    exact (stacked_zero_iff input f).mpr hf

private theorem value_one : value (FieldLinear.one E) = 1 := by
  simp [value, FieldLinear.one, ScalarCoding.value, E.one_correct]

private theorem terms_one :
    terms ([(0, FieldLinear.one E)] : List (Entry E.toEffectiveRing n)) = 1 := by
  have hz : Exponent.toFinsupp (0 : Exponent n) = 0 := by ext i; rfl
  change monomial (Exponent.toFinsupp (0 : Exponent n)) (value (FieldLinear.one E)) + 0 = 1
  simp [hz]

private theorem terms_variable (M : Fin n → Fin n → Code E) (j : Fin n) :
    terms (variableTerms M j) = substitution (Matrix.of fun i j => value (M i j)) (X j) := by
  rw [substitution_X, Fin.sum_univ_def]
  simp only [variableTerms, terms, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  have he : Exponent.toFinsupp (fun l : Fin n => if l = i then 1 else 0) =
      Finsupp.single i 1 := by
    ext l
    simp [Finsupp.single_apply, exponent_apply, eq_comm]
  change monomial (Exponent.toFinsupp (fun l => if l = i then 1 else 0))
    (value (M i j)) = value (M i j) • X i
  rw [he]
  rw [MvPolynomial.X, smul_monomial, smul_eq_mul, mul_one]

private theorem terms_substituted (M : Fin n → Fin n → Code E) (a : Exponent n) :
    terms (substitutedTerms M a) =
      substitution (Matrix.of fun i j => value (M i j)) (monomial (Exponent.toFinsupp a) 1) := by
  let S := substitution (Matrix.of fun i j => value (M i j))
  have fold (l : List (Fin n)) :
      terms (l.foldr (fun j acc => multiplyTerms (variableTerms M j) acc)
        [(0, FieldLinear.one E)]) = (l.map fun j => S (X j)).prod := by
    induction l with
    | nil => exact terms_one
    | cons j js ih =>
      rw [List.foldr_cons]
      have hmul (xs ys : List (Entry E.toEffectiveRing n)) :
          terms (multiplyTerms xs ys) = terms xs * terms ys := terms_products xs ys
      rw [hmul, ih, terms_variable, List.map_cons, List.prod_cons]
  have expandPowers (l : List (Fin n)) :
      ((l.flatMap fun j => List.replicate (a j) j).map fun j => S (X j)).prod =
        (l.map fun j => S (X j) ^ a j).prod := by
    induction l with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, ih, List.map_cons, List.prod_cons]
  change _ = S _
  rw [substitutedTerms, fold, expandPowers, ← Fin.prod_univ_def, monic_monomial_eq,
    Finsupp.prod, map_prod]
  simp only [map_pow, exponent_apply]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have hz : a i = 0 := by
    simpa [Finsupp.mem_support_iff, exponent_apply] using hi
  simp [hz]

private theorem readCoefficient_correct (a : Exponent n) (xs : List (Entry E.toEffectiveRing n)) :
    value (readCoefficient a xs) = (terms xs).coeff (Exponent.toFinsupp a) := by
  induction xs with
  | nil => simp [readCoefficient, terms, value_zero]
  | cons b bs ih =>
    rw [readCoefficient, terms_cons, AddMonoidAlgebra.coeff_add]
    change _ = (monomial (Exponent.toFinsupp b.1) (value b.2)).coeff
      (Exponent.toFinsupp a) + (terms bs).coeff (Exponent.toFinsupp a)
    rw [coeff_monomial]
    by_cases h : a = b.1
    · rw [ite_eq_left h, ite_eq_left (congrArg Exponent.toFinsupp h.symm)]
      exact (add_value b.2 (readCoefficient a bs)).trans (congrArg (value b.2 + ·) ih)
    · rw [ite_eq_right h, ite_eq_right (fun he => h (Exponent.toFinsupp.injective he).symm),
        zero_add, ih]

private theorem value_codeMatrix (input : MatrixGroupInput k n G E)
    (g : Fin input.codes.length) (i j : Fin n) :
    value (codeMatrix input g i j) = input.representation (input.index.symm g) i j := by
  have h := input.decode_correct (input.index.symm g) i j
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (fun o : Option k => o.getD 0) h

theorem codedStackCorrect : Specs.GEO02.D01_01.codedStackCorrect := by
  intro k _ n G _ E input d
  ext r j
  obtain ⟨⟨g, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [FieldLinear.matrix, codedStack, vector_ofFn,
    stackedMatrix, Equiv.symm_apply_apply]
  let c := readCoefficient ((degreeExponents n d).get i)
        (substitutedTerms (codeMatrix input g) ((degreeExponents n d).get j))
  have hc : value c =
      (substitution (input.representation (input.index.symm g))
        (monomial (exponent j) 1)).coeff (exponent i) := by
    rw [readCoefficient_correct, terms_substituted]
    simp only [value_codeMatrix, exponent]
    rfl
  change value (if i = j then addCode E.toEffectiveRing c
      (negCode E.toEffectiveRing (FieldLinear.one E)) else c) = _
  split
  · rw [sub_eq_add_neg]
    have hadd : value (addCode E.toEffectiveRing c
        (negCode E.toEffectiveRing (FieldLinear.one E))) = value c + -value (FieldLinear.one E) :=
      (add_value _ _).trans (congrArg (value c + ·) (neg_value _))
    rw [hadd, hc, value_one]
  · rw [sub_zero, hc]

theorem basisAlgorithm : Specs.GEO02.D01_01.basisAlgorithm := by
  intro k _ n G _ E input d
  let result := invariantBasisCodes input d
  let rels := vectorValue ∘ result.relations
  let U := degreeFixed input.representation d
  change ∃ basis : Module.Basis (Fin result.nullity) k U,
    ∀ i, coordinates n d (basis i).val = rels i
  obtain ⟨_, _, _, hli, hspan, _⟩ := FieldLinear.analyze_correct (codedStack input d)
  change LinearIndependent k rels at hli
  change Submodule.span k (Set.range rels) = LinearMap.ker
    (FieldLinear.matrix (codedStack input d)).mulVecLin at hspan
  rw [codedStackCorrect input d, commonKernel input d] at hspan
  let v (i : Fin result.nullity) : U :=
    ⟨expand (rels i), (stacked_zero_iff input _).mp (by
      rw [coordinates_expand, ← LinearMap.mem_ker, commonKernel input d, ← hspan]
      exact Submodule.subset_span (Set.mem_range_self i))⟩
  let f := (coordinates (k := k) n d).comp U.subtype
  have hv : f ∘ v = rels := funext fun i => coordinates_expand (rels i)
  have hf : Function.Injective f :=
    coordinates_injective.comp (Submodule.injective_subtype U)
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
    apply (Submodule.map_le_map_iff_of_injective hf _ _).mp
    rw [Submodule.map_span, ← Set.range_comp, hv, hspan]
    rintro _ ⟨y, _, rfl⟩
    exact Submodule.mem_map.mpr ⟨y.val, y.property, rfl⟩
  let b := Module.Basis.mk (LinearIndependent.of_comp f (hv.symm ▸ hli)) hsp
  refine ⟨b, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact congrFun hv i

end

end JointGeometry.GEO02.ReynoldsProjection
