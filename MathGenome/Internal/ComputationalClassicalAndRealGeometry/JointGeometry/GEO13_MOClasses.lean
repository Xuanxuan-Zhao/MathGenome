import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Partitions
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_EulerCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_SpectrumTransition
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_ThomStabilization
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.PartialHomeomorph.Basic

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_SpectrumTransition
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_ThomStabilization
noncomputable section

namespace JointGeometry.MOClasses

open CategoryTheory Opposite
open JointGeometry.MOClasses.Specs
open JointGeometry.BO.Specs
open scoped JointGeometry.BO.Specs
open JointGeometry.CohomologyRing.Specs (F₂ naturalRing)
open JointGeometry.UniversalBundle
open JointGeometry.UniversalClassifying (OrderedFlags)
open P202Specs.CupProduct (H hPullback)
open MvPolynomial

private theorem homogeneous_mul {X : TopCat.{0}} {a b : ℕ}
    (x : H F₂ X a) (y : H F₂ X b) :
    ∃ z : H F₂ X (a + b), homogeneous a x * homogeneous b y = homogeneous (a + b) z :=
  ⟨_, DirectSum.of_mul_of x y⟩

private theorem homogeneous_pow {X : TopCat.{0}} {a : ℕ} (x : H F₂ X a) (k : ℕ) :
    ∃ z : H F₂ X (k • a), homogeneous a x ^ k = homogeneous (k • a) z := by
  induction k with
  | zero =>
    change ∃ z : H F₂ X (0 * a), homogeneous a x ^ 0 = homogeneous (0 * a) z
    rw [Nat.zero_mul, pow_zero]
    exact ⟨_, DirectSum.one_def (H F₂ X)⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    rw [pow_succ, hz, succ_nsmul]
    exact homogeneous_mul z x

private theorem monomial_is_homogeneous {n : ℕ}
    (E : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (base n))
    (w : ∀ i, H F₂ (base n) i)
    (hE : ∀ i : Fin n, E (X i) = homogeneous (weight n i) (w (weight n i)))
    (s : Fin n →₀ ℕ) (r : F₂) :
    ∃ z : H F₂ (base n) (Finsupp.weight (weight n) s),
      E (monomial s r) = homogeneous (Finsupp.weight (weight n) s) z := by
  classical
  induction s using Finsupp.induction with
  | zero =>
    rw [map_zero, ← C_apply, C_eq_algebraMap, AlgEquiv.commutes, DirectSum.algebraMap_apply]
    exact ⟨_, rfl⟩
  | single_add i k s _ _ ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hy⟩ := homogeneous_pow (w (weight n i)) k
    rw [monomial_single_add, map_mul, map_pow, hE, hz, hy, map_add, Finsupp.weight_single]
    exact homogeneous_mul y z

private theorem component_monomial {n d : ℕ} (s : Fin n →₀ ℕ) (r : F₂) :
    weightedHomogeneousComponent (weight n) d (monomial s r) =
      if Finsupp.weight (weight n) s = d then monomial s r else 0 := by
  classical
  ext t
  by_cases h : t = s
  · subst t
    by_cases hs : Finsupp.weight (weight n) s = d <;>
      simp [coeff_weightedHomogeneousComponent, hs]
  · by_cases hs : Finsupp.weight (weight n) s = d <;>
      simp [coeff_weightedHomogeneousComponent, hs, coeff_monomial, Ne.symm h]

private theorem presentation_component {n : ℕ}
    (E : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (base n))
    (w : ∀ i, H F₂ (base n) i)
    (hE : ∀ i : Fin n, E (X i) = homogeneous (weight n i) (w (weight n i)))
    (d : ℕ) (p : MvPolynomial (Fin n) F₂) :
    E (weightedHomogeneousComponent (weight n) d p) = homogeneous d (E p d) := by
  classical
  let pr := DirectSum.component F₂ ℕ (H F₂ (base n)) d
  change E (weightedHomogeneousComponent (weight n) d p) = homogeneous d (pr (E p))
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    obtain ⟨z, hz⟩ := monomial_is_homogeneous E w hE s r
    rw [component_monomial, hz]
    by_cases h : Finsupp.weight (weight n) s = d
    · cases h
      rw [ite_eq_left rfl, hz]
      congr 1
      exact (DirectSum.of_eq_same _ z).symm
    · rw [ite_eq_right h, map_zero]
      change 0 = homogeneous d (homogeneous _ z d)
      rw [DirectSum.of_apply, dite_eq_right h, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]

private def degreePresentation {n : ℕ}
    (E : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (base n))
    (w : ∀ i, H F₂ (base n) i)
    (hE : ∀ i : Fin n, E (X i) = homogeneous (weight n i) (w (weight n i)))
    (d : ℕ) : homogeneousPolynomials n d ≃ₗ[F₂] H F₂ (base n) d := by
  let L := DirectSum.component F₂ ℕ (H F₂ (base n)) d ∘ₗ
    E.toLinearMap ∘ₗ (homogeneousPolynomials n d).subtype
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro p q hpq
    apply Subtype.ext
    apply E.injective
    have hpres (x : homogeneousPolynomials n d) : E x.val = homogeneous d (L x) := by
      have hx := x.property
      rw [mem_weightedHomogeneousSubmodule] at hx
      change E x.val = homogeneous d (E x.val d)
      simpa only [hx.weightedHomogeneousComponent_same] using presentation_component E w hE d x.val
    rw [hpres, hpres, hpq]
  · intro a
    let p := E.symm (homogeneous d a)
    refine ⟨⟨_, weightedHomogeneousComponent_mem _ p _⟩, ?_⟩
    change E (weightedHomogeneousComponent (weight n) d p) d = a
    rw [presentation_component E w hE, E.apply_symm_apply]
    simp [BO.Specs.homogeneous]

private theorem degreePresentation_apply {n : ℕ}
    (E : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (base n))
    (w : ∀ i, H F₂ (base n) i)
    (hE : ∀ i : Fin n, E (X i) = homogeneous (weight n i) (w (weight n i)))
    (d : ℕ) (x : homogeneousPolynomials n d) :
    E x.val = homogeneous d (degreePresentation E w hE d x) := by
  have hx := x.property
  rw [mem_weightedHomogeneousSubmodule] at hx
  change E x.val = homogeneous d (E x.val d)
  simpa only [hx.weightedHomogeneousComponent_same] using presentation_component E w hE d x.val


private theorem weight_castSucc {n : ℕ} (a : Fin n →₀ ℕ) :
    Finsupp.weight (weight (n + 1)) (a.mapDomain Fin.castSucc) =
      Finsupp.weight (weight n) a := by
  classical
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum, Fin.sum_univ_castSucc]
  have hlast := Finsupp.mapDomain_of_notMem_range a (Fin.last n)
    (show Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) from
      fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi)
  rw [hlast, zero_smul, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
  rfl

private theorem rename_component {n d : ℕ} (p : MvPolynomial (Fin n) F₂) :
    rename Fin.castSucc (weightedHomogeneousComponent (weight n) d p) =
      weightedHomogeneousComponent (weight (n + 1)) d (rename Fin.castSucc p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [component_monomial, rename_monomial, component_monomial, weight_castSucc]
    split <;> simp_all only [rename_monomial, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]

private def includePolynomials (n d : ℕ) :
    homogeneousPolynomials n d → homogeneousPolynomials (n + 1) d :=
  fun p => ⟨rename Fin.castSucc p.val, by
    have hp := p.property
    rw [mem_weightedHomogeneousSubmodule] at hp ⊢
    have hm := weightedHomogeneousComponent_mem (weight (n + 1))
      (rename Fin.castSucc p.val) d
    rw [← rename_component, hp.weightedHomogeneousComponent_same] at hm
    exact hm⟩

private theorem rename_surjective_in_degree {n d : ℕ} (hd : d ≤ n) :
    Function.Surjective (includePolynomials n d) := by
  classical
  intro p
  have hexp (s : Fin (n + 1) →₀ ℕ) (hs : s ∈ p.val.support) :
      ∃ t : Fin n →₀ ℕ, t.mapDomain Fin.castSucc = s := by
    have hw := p.property (mem_support_iff.mp hs)
    rw [Finsupp.weight_eq_sum, Fin.sum_univ_castSucc] at hw
    change _ + s (Fin.last n) * (n + 1) = d at hw
    have hzero : s (Fin.last n) = 0 := by
      by_contra hn
      have hle := Nat.mul_le_mul_right (n + 1) (Nat.pos_of_ne_zero hn)
      omega
    refine ⟨s.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn,
      Finsupp.mapDomain_comapDomain _ (Fin.castSucc_injective n) s ?_⟩
    intro i hi
    have hin : i ∈ s.support := hi
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · exact ⟨j, rfl⟩
    · exact (Finsupp.mem_support_iff.mp hin hzero).elim
  have hsum : p.val ∈ (rename (R := F₂) (Fin.castSucc : Fin n → Fin (n + 1))).toLinearMap.range := by
    rw [MvPolynomial.as_sum p.val]
    apply Submodule.sum_mem
    intro s hs
    obtain ⟨t, ht⟩ := hexp s hs
    exact ⟨monomial t (p.val.coeff s), by
      change rename Fin.castSucc (monomial t _) = _
      rw [rename_monomial, ht]⟩
  obtain ⟨q, hq⟩ := hsum
  change rename Fin.castSucc q = p.val at hq
  refine ⟨⟨weightedHomogeneousComponent (weight n) d q,
    weightedHomogeneousComponent_mem _ _ _⟩, Subtype.ext ?_⟩
  change rename Fin.castSucc (weightedHomogeneousComponent (weight n) d q) = p.val
  rw [rename_component, hq, p.property.weightedHomogeneousComponent_same]

private theorem basePullback_bijective {w : ∀ n d, H F₂ (base n) d}
    (E : ∀ n, MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (base n))
    (hE : ∀ n (i : Fin n), E n (X i) = homogeneous (i.val + 1) (w n (i.val + 1)))
    (s : ∀ n, C(BO n, BO (n + 1)))
    (hretain : ∀ n i, i ≤ n → hPullback F₂ (TopCat.ofHom (s n)) i (w (n + 1) i) = w n i)
    (n d : ℕ) (hd : d ≤ n) : Function.Bijective (hPullback F₂ (TopCat.ofHom (s n)) d) := by
  let P := fun n d => degreePresentation (E n) (w n) (hE n) d
  have hcomp : ((pullback (TopCat.ofHom (s n))).comp (E (n + 1)).toAlgHom).comp
      (rename (R := F₂) (Fin.castSucc : Fin n → Fin (n + 1))) = (E n).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change pullback (TopCat.ofHom (s n)) (E (n + 1) (rename Fin.castSucc (X i))) = E n (X i)
    rw [rename_X, hE, hE, naturalRing.pullback_homogeneous]
    exact congrArg (homogeneous (i.val + 1)) (hretain n (i.val + 1) i.isLt)
  have hcoord (x : homogeneousPolynomials n d) :
      hPullback F₂ (TopCat.ofHom (s n)) d (P (n + 1) d (includePolynomials n d x)) = P n d x := by
    apply DirectSum.of_injective (β := H F₂ (base n)) d
    have h := congrArg (fun f : MvPolynomial (Fin n) F₂ →ₐ[F₂] cohomology (base n) => f x.val) hcomp
    change pullback (TopCat.ofHom (s n))
      (E (n + 1) (includePolynomials n d x).val) = E n x.val at h
    rw [degreePresentation_apply (E (n + 1)) (w (n + 1)) (hE (n + 1)),
      degreePresentation_apply (E n) (w n) (hE n), naturalRing.pullback_homogeneous] at h
    exact h
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := (P (n + 1) d).surjective x
    obtain ⟨b, hb⟩ := (P (n + 1) d).surjective y
    obtain ⟨a, rfl⟩ := rename_surjective_in_degree hd a
    obtain ⟨b, rfl⟩ := rename_surjective_in_degree hd b
    rw [← ha, ← hb, hcoord, hcoord] at hxy
    rw [(P n d).injective hxy] at ha
    exact ha.symm.trans hb
  · intro y
    obtain ⟨x, rfl⟩ := (P n d).surjective y
    exact ⟨_, hcoord x⟩


/-- The graded polynomial presentation and its stable range for the universal bases. -/
theorem baseCohomology_conditional : BaseCohomology := by
  classical
  obtain ⟨_, w, _, _, p, _, _, _, _, hflag, _, _, hs⟩ := JointGeometry.BO.universalRing
  choose E hE using fun n => (hflag n).2.2
  choose s hgeom hretain _ using hs
  exact ⟨w, E, s, fun n d => degreePresentation (E n) (w n) (hE n) d,
    fun n => ⟨E n, hE n⟩, hE, fun n d => degreePresentation_apply (E n) (w n) (hE n) d,
    hgeom, basePullback_bijective E hE s hretain⟩


open _root_.Specs.JointGeometry.GEO13 (Partition RestrictedPartition hilbertProduct)

private theorem partition_weight {n : ℕ} (a : Fin n →₀ ℕ) :
    (a.toMultiset.map (weight n)).sum = Finsupp.weight (weight n) a := by
  classical
  induction a using Finsupp.induction with
  | zero => simp
  | single_add i k a _ _ ha =>
    rw [map_add, Multiset.map_add, Multiset.sum_add, ha, map_add, Finsupp.toMultiset_single,
      Finsupp.weight_single, ← Multiset.coe_mapAddMonoidHom, map_nsmul,
      Multiset.sum_nsmul, Multiset.mapAddMonoidHom_apply, Multiset.map_singleton,
      Multiset.sum_singleton]

private def exponentPartition {n d : ℕ} (hd : d ≤ n) :
    {a : Fin n →₀ ℕ // Finsupp.weight (weight n) a = d} ≃ Partition d := by
  classical
  let f (a : {a : Fin n →₀ ℕ // Finsupp.weight (weight n) a = d}) : Partition d :=
    ⟨a.val.toMultiset.map (weight n),
      fun {_} hk => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hk
        exact Nat.succ_pos i.val,
      (partition_weight a.val).trans a.property⟩
  have hwi : Function.Injective (weight n) := fun i j h => Fin.ext (Nat.add_right_cancel h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Multiset.toFinsupp.symm.injective
    exact Multiset.map_injective hwi (congrArg Nat.Partition.parts hab)
  · intro p
    have hsupp : ↑p.parts.toFinsupp.support ⊆ Set.range (weight n) := by
      intro k hk
      have hn : k ∈ p.parts := by simpa using hk
      have hk₁ := p.parts_pos hn
      have hk₂ := (Multiset.le_sum_of_mem hn).trans_eq p.parts_sum
      exact ⟨⟨k - 1, by omega⟩, by change k - 1 + 1 = k; omega⟩
    let a := p.parts.toFinsupp.comapDomain (weight n) hwi.injOn
    have he : a.toMultiset.map (weight n) = p.parts := by
      rw [Finsupp.toMultiset_map, Finsupp.mapDomain_comapDomain _ hwi _ hsupp,
        Multiset.toFinsupp_toMultiset]
    refine ⟨⟨a, (partition_weight a).symm.trans ((congrArg Multiset.sum he).trans p.parts_sum)⟩, ?_⟩
    exact Nat.Partition.ext he

/-- In degree at most the rank, monomials in the universal classes are indexed
by all partitions of the degree. -/
def partitionBasis {n d : ℕ} (hd : d ≤ n) :
    Module.Basis (Partition d) F₂ (homogeneousPolynomials n d) := by
  classical
  let B := Finsupp.basisSingleOne (R := F₂)
    (ι := {a : Fin n →₀ ℕ // Finsupp.weight (weight n) a = d})
  have he := weightedHomogeneousSubmodule_eq_finsupp_supported F₂ (weight n) d
  exact ((B.map (AddMonoidAlgebra.supportedEquivFinsupp (R := F₂) (S := F₂)
    {a : Fin n →₀ ℕ | Finsupp.weight (weight n) a = d}).symm).reindex
      (exponentPartition hd)).map (LinearEquiv.ofEq _ _ he.symm)

theorem coefficient_eq_finrank_of_partition_basis {M : Type*} [AddCommGroup M] [Module F₂ M]
    {d : ℕ} (B : Module.Basis (Partition d) F₂ M) :
    PowerSeries.coeff d (hilbertProduct Set.univ) = (Module.finrank F₂ M : ℤ) := by
  classical
  let e : RestrictedPartition Set.univ d ≃ Partition d :=
    { toFun := Subtype.val
      invFun := fun p => ⟨p, fun _ _ => Set.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change PowerSeries.coeff d (JointGeometry.GEO13.hilbertProduct Set.univ) = _
  rw [JointGeometry.GEO13.coeff_hilbertProduct_eq_partition_card, Nat.card_congr e,
    Module.finrank_eq_card_basis B, Nat.card_eq_fintype_card]

open JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs (Cohomology)
open JointGeometry.Telescope.Specs

/-- The degree and the preceding degree are in the telescope's stable range
once the rank bounds the degree. Negative shifted degrees use stage vanishing. -/
theorem stableEvaluation_of_stage_comparison
    {E H₂ : ConvenientSpectrum.{0}} (hcw : HasCWStages E.obj)
    (s : ∀ n, C(BO n, BO (n + 1)))
    (hs : ∀ n d, d ≤ n → Function.Bijective (hPullback F₂ (TopCat.ofHom (s n)) d))
    (b : ∀ n q, Cohomology (approximation E n) H₂ q ≃ stageCohomology n q)
    (T : ∀ n d, H F₂ (base n) d ≃ₗ[F₂] stageCohomology n d)
    (hvan : ∀ n q, q < 0 → Subsingleton (stageCohomology n q))
    (hcomm : ∀ (h : ∀ n, convenientStableEquivalence (tailInclusion E n)) n (d : ℕ) x,
      b n d (step E n h ≫ (b (n + 1) d).symm (T (n + 1) d x)) =
        T n d (hPullback F₂ (TopCat.ofHom (s n)) d x)) :
    ∃ h : ∀ n, convenientStableEquivalence (tailInclusion E n),
      (∀ q : ℤ, ∀ n : ℕ, q ≤ n →
        Function.Bijective (fun x : Cohomology (approximation E (n + 1)) H₂ q =>
          step E n h ≫ x) ∧
        Function.Bijective (fun x : Cohomology (approximation E (n + 1)) H₂ (q - 1) =>
          step E n h ≫ x) ∧
        Function.Bijective (evaluate E H₂ n q)) ∧
      (∀ q : ℤ, q < 0 → Subsingleton (Cohomology E H₂ q)) := by
  obtain ⟨P, hstable⟩ := JointGeometry.Telescope.stableValue.{0}
  let := P
  obtain ⟨h, hp⟩ := JointGeometry.Telescope.cofiberPresentation.{0} P
  obtain ⟨hA, ⟨pres⟩⟩ := hp E hcw
  have htransition (q : ℤ) (n : ℕ) (hn : q ≤ n) :
      Function.Bijective (fun a : Cohomology (approximation E (n + 1)) H₂ q =>
        step E n (h E) ≫ a) := by
    by_cases hq : q < 0
    · let := hvan n q hq
      let := hvan (n + 1) q hq
      have := (b (n + 1) q).injective.subsingleton
      have := (b n q).injective.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨(b (n + 1) q).symm 0,
        Subsingleton.elim _ _⟩⟩
    · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hq)
      let l := (T (n + 1) d).toEquiv.trans (b (n + 1) d).symm
      let r := (T n d).toEquiv.trans (b n d).symm
      have he (a : Cohomology (approximation E (n + 1)) H₂ d) :
          step E n (h E) ≫ a = r (hPullback F₂ (TopCat.ofHom (s n)) d (l.symm a)) := by
        apply (b n d).injective
        have hh := hcomm (h E) n d (l.symm a)
        change b n d (step E n (h E) ≫ l (l.symm a)) =
          T n d (hPullback F₂ (TopCat.ofHom (s n)) d (l.symm a)) at hh
        rw [Equiv.apply_symm_apply] at hh
        exact hh.trans (Equiv.apply_symm_apply (b n d) _).symm
      convert (r.bijective.comp ((hs n d (by omega)).comp l.symm.bijective)) using 1
      exact funext he
  have hevaluation (q : ℤ) (n : ℕ) (hn : q ≤ n) :
      Function.Bijective (evaluate E H₂ n q) :=
    hstable hA (fun k => step E k (h E)) (fun k => stableLocalization.map (approximationMap E k))
      pres H₂ q n (fun k hk => htransition q k (by omega))
      (fun k hk => htransition (q - 1) k (by omega))
  refine ⟨h E, ?_, ?_⟩
  · exact fun q n hn => ⟨htransition q n hn, htransition (q - 1) n (by omega), hevaluation q n hn⟩
  · intro q hq
    let := hvan 0 q hq
    exact ((b 0 q).injective.comp (hevaluation q 0 (by omega)).injective).subsingleton


open JointGeometry.MO.Specs (thomStage)

/-- The zero section sends a plane to the zero vector in its disk. -/
def zeroSection (n : ℕ) : base n ⟶ (thomStage n).space := by
  let g : BO n → UniversalDisk n := colimitDesc
    (fun N P => ofStage (includeDisk n) N (stageZeroDisk P)) (by
      intro N P
      have hk : stageZeroDisk (coordinateInclusion n N P) =
          includeDisk n N (stageZeroDisk P) := by
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext i
        change 0 = Sum.elim (0 : Fin N → ℝ) (0 : Fin 1 → ℝ) (finSumFinEquiv.symm i)
        cases finSumFinEquiv.symm i <;> rfl
      rw [hk]
      exact (Quot.sound (Next.step (f := includeDisk n) N (stageZeroDisk P))).symm)
  refine TopCat.ofHom ⟨diskClass _ ∘ g, continuous_quot_mk.comp (continuous_inr.comp ?_)⟩
  rw [isQuotientMap_quot_mk.continuous_iff, continuous_sigma_iff]
  intro N
  change Continuous (fun P : Grassmannian n N =>
    ofStage (includeDisk n) N (stageZeroDisk P))
  apply (continuous_quot_mk.comp continuous_sigmaMk).comp
  exact ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem zeroSection_geometry (n : ℕ) :
    IsZeroSection n (zeroSection n) :=
  fun _ _ => rfl

private theorem pullback_homotopy_inverse
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (l : ContinuousMap.HomotopyEquiv X Y) (a : cohomology (TopCat.of Y)) :
    pullback (TopCat.ofHom l.invFun) (pullback (TopCat.ofHom l.toFun) a) = a := by
  have hmor : (pullback (TopCat.ofHom l.invFun)).comp (pullback (TopCat.ofHom l.toFun)) =
      AlgHom.id F₂ (cohomology (TopCat.of Y)) := by
    apply DirectSum.algHom_ext F₂ (H F₂ (TopCat.of Y))
    intro d x
    change pullback (TopCat.ofHom l.invFun) (pullback (TopCat.ofHom l.toFun)
      (homogeneous d x)) = homogeneous d x
    rw [naturalRing.pullback_homogeneous, naturalRing.pullback_homogeneous]
    apply congrArg (homogeneous d)
    obtain ⟨L⟩ := l.right_inv
    let F := JointGeometry.Homology.Specs.cohomologyFunctor F₂ (d : ℤ)
    let v : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom l.toFun
    let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom l.invFun
    have h : F.map v.op ≫ F.map g.op = 𝟙 _ := by
      rw [← F.map_comp, ← op_comp]
      have hL := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
        (f := g ≫ v) (g := 𝟙 (TopCat.of Y)) L (d : ℤ)
      exact hL.trans ((F.map_id _))
    exact congrArg (fun f : F.obj (op (TopCat.of Y)) ⟶ _ => f x) h
  exact congrArg (fun f : cohomology (TopCat.of Y) →ₐ[F₂] _ => f a) hmor

private theorem cohomology_pullback_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : ℕ) (a : H F₂ Z k) :
    hPullback F₂ (f ≫ g) k a = hPullback F₂ f k (hPullback F₂ g k a) := by
  change ((JointGeometry.Homology.Specs.cohomologyFunctor F₂ (k : ℤ)).map (f ≫ g).op) a = _
  rw [op_comp, Functor.map_comp]
  rfl

/-- In the sum-of-lines model, the top universal class restricts to the
product of the coordinate generators. -/
theorem topWhitney_on_lines {n : ℕ} (v : H F₂ RPInfinite.Specs.space 1)
    (e : RPInfinite.Specs.Projective ≃ₜ BO 1)
    (p : C(OrderedFlags n, BO n)) (w : ∀ d, H F₂ (base n) d)
    (hflag : HasFlagRing v e n p w)
    (hzero : n = 0 → homogeneous n (w n) = 1) :
    ∃ l : ContinuousMap.HomotopyEquiv (OrderedFlags n) (Fin n → RPInfinite.Specs.Projective),
      (∀ L i, l.toFun L i = e.symm (L.val i)) ∧
      homogeneous n (hPullback F₂ (TopCat.ofHom (p.comp l.invFun)) n (w n)) =
        (List.ofFn fun i : Fin n => homogeneous 1 (productGenerator v i)).prod := by
  classical
  obtain ⟨l, Q, R, hl, hQ, hR, _, _, _, htop⟩ := hflag
  refine ⟨l, hl, ?_⟩
  change homogeneous n (hPullback F₂
    (TopCat.ofHom l.invFun ≫ TopCat.ofHom p) n (w n)) = _
  rw [cohomology_pullback_comp, ← naturalRing.pullback_homogeneous,
    ← naturalRing.pullback_homogeneous]
  have ht : pullback (TopCat.ofHom p) (homogeneous n (w n)) =
      R (esymm (Fin n) F₂ n) := by
    cases n with
    | zero => rw [hzero rfl, map_one, MvPolynomial.esymm_zero, map_one]
    | succ n => exact htop (Fin.last n)
  rw [ht, hR, pullback_homotopy_inverse]
  have he : esymm (Fin n) F₂ n = (List.ofFn fun i : Fin n => X i).prod := by
    have hp : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rw [List.prod_ofFn, esymm, hp, Finset.sum_singleton]
  rw [he, map_list_prod Q, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext hQ))



/-- A compatible family of degree-zero Thom classes is realized by a single
stable class once restriction to rank zero is bijective. -/
theorem stableThomClass_of_compatible_stages
    {E H₂ : ConvenientSpectrum.{0}}
    (h : ∀ n, convenientStableEquivalence (tailInclusion E n))
    (t : ∀ n, Cohomology (approximation E n) H₂ 0)
    (ht : ∀ n, step E n h ≫ t (n + 1) = t n)
    (he : Function.Surjective (evaluate E H₂ 0 0))
    (hi : ∀ n, Function.Injective (fun x : Cohomology (approximation E (n + 1)) H₂ 0 =>
      step E n h ≫ x)) :
    ∃ u : Cohomology E H₂ 0, ∀ n, evaluate E H₂ n 0 u = t n := by
  obtain ⟨u, hu⟩ := he (t 0)
  refine ⟨u, ?_⟩
  intro n
  induction n with
  | zero => exact hu
  | succ n ih =>
    apply hi n
    simp only [evaluate] at ih ⊢
    rw [← Category.assoc, JointGeometry.Telescope.approximation_compatible E n h, ht]
    exact ih

private theorem unit_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    hPullback F₂ f 0 (Flags.Specs.cohomologyUnit Y) = Flags.Specs.cohomologyUnit X := by
  apply DirectSum.of_injective (β := H F₂ X) 0
  rw [← naturalRing.pullback_homogeneous]
  exact (pullback f).map_one

/-- Assemble the stable result from the normalized ordinary comparisons and the
geometric identities for stabilization and the top Euler class. -/
theorem stableClasses_of_geometric_comparisons
    (D : EM.Specs.Family.{0}) (S : EM.Specs.ShiftModel.{0}) (c : EM.Specs.Comparison D)
    (maps : MO.Specs.StructureMaps) (hc : convenientStages (MO.Specs.thomSpectrum maps))
    (P : Preadditive (stableCategory.{0}))
    (b : ∀ n q, Cohomology (approximation (stableThomSpectrum maps hc) n) (EM.Specs.spectrum D) q ≃
      stageCohomology n q)
    (T : ∀ n d, H F₂ (base n) d ≃ₗ[F₂] stageCohomology n d)
    (z : ∀ n, base n ⟶ (thomStage n).space)
    (s : ∀ n, C(BO n, BO (n + 1)))
    (J : ∀ d, homogeneousPolynomials d d ≃ₗ[F₂] H F₂ (base d) d)
    (v : H F₂ RPInfinite.Specs.space 1) (e : RPInfinite.Specs.Projective ≃ₜ BO 1)
    (p : ∀ n, C(OrderedFlags n, BO n)) (w : ∀ n d, H F₂ (base n) d)
    (hmaps : MO.Specs.UsesLineStabilization maps)
    (hcw : HasCWStages (MO.Specs.thomSpectrum maps))
    (hcOrd : EM.Specs.IsOrdinaryComparison D c)
    (hcAdd : EM.Specs.IsAdditiveComparison D c)
    (hb : IsStageComparison (stableThomSpectrum maps hc) D S c b)
    (hThom : ∀ n, IsThomComparison n (T n))
    (hz : ∀ n, IsZeroSection n (z n))
    (hs : ∀ n, IsStabilization (s n))
    (hbase : ∀ n d, d ≤ n → Function.Bijective (hPullback F₂ (TopCat.ofHom (s n)) d))
    (hadd : letI := P; ∀ n q x y, b n q (x + y) = b n q x + b n q y)
    (hvan : ∀ n q, q < 0 → Subsingleton (stageCohomology n q))
    (hcomm : let E := stableThomSpectrum maps hc
      ∀ (h : ∀ n, convenientStableEquivalence (tailInclusion E n)) n (d : ℕ) x,
        b n d (step E n h ≫ (b (n + 1) d).symm (T (n + 1) d x)) =
          T n d (hPullback F₂ (TopCat.ofHom (s n)) d x))
    (hgen : IsProjectiveGenerator v)
    (hproj : ∀ n, IsFlagProjection (p n))
    (hflag : ∀ n, HasFlagRing v e n (p n) (w n))
    (hw0 : w 0 0 = Flags.Specs.cohomologyUnit (base 0))
    (heuler : ∀ n, ∃ y : Geo0702.Cohomology.Spec.Relative F₂ (pointPair (thomStage n)) n,
      pointPairToReduced (thomStage n) n y =
        (show JointGeometry.Homology.Specs.reducedHC F₂ (thomStage n).space n from
          (by simpa [stageCohomology] using T n 0 (Flags.Specs.cohomologyUnit (base n)))) ∧
      hPullback F₂ (z n) n (Geo0702.Cohomology.Spec.forgetRelative F₂ (pointPair (thomStage n)) n y) =
        w n n) : StableClasses := by
  let := P
  let E := stableThomSpectrum maps hc
  let H₂ := EM.Specs.spectrum D
  obtain ⟨h, hstable, hnegative⟩ := stableEvaluation_of_stage_comparison hcw s hbase b T hvan hcomm
  let t n := (b n 0).symm (T n 0 (Flags.Specs.cohomologyUnit (base n)))
  have ht (n : ℕ) : step E n h ≫ t (n + 1) = t n := by
    apply (b n 0).injective
    change b n 0 (step E n h ≫ (b (n + 1) 0).symm (T (n + 1) 0
      (Flags.Specs.cohomologyUnit (base (n + 1))))) = b n 0 (t n)
    calc
      _ = T n 0 (hPullback F₂ (TopCat.ofHom (s n)) 0
          (Flags.Specs.cohomologyUnit (base (n + 1)))) := hcomm h n 0 _
      _ = b n 0 (t n) := by rw [unit_pullback]; exact ((b n 0).apply_symm_apply _).symm
  obtain ⟨u, hu⟩ := stableThomClass_of_compatible_stages h t ht
    (hstable 0 0 (by omega)).2.2.surjective (fun n => (hstable 0 n (by omega)).1.injective)
  let A (q : ℤ) : Cohomology E H₂ q ≃+ stageCohomology q.toNat q :=
    let ev : Cohomology E H₂ q →+ Cohomology (approximation E q.toNat) H₂ q :=
      { toFun := evaluate E H₂ _ q
        map_zero' := by simp [evaluate]
        map_add' := by intro x y; simp [evaluate, Preadditive.comp_add] }
    (AddEquiv.ofBijective ev (hstable q q.toNat (by omega)).2.2).trans
      { b q.toNat q with map_add' := hadd q.toNat q }
  have hunit (n : ℕ) :
      b n 0 (evaluate E H₂ n 0 u) = T n 0 (Flags.Specs.cohomologyUnit (base n)) :=
    (congrArg (b n 0) (hu n)).trans ((b n 0).apply_symm_apply _)
  refine ⟨D, S, c, maps, hc, P, (fun q => (A q).module F₂), b, T, z, s, h, u, v,
    hmaps, hcOrd, hcAdd, hb, fun n => ⟨hThom n, hz n, hs n⟩, hadd, hvan, hcomm h,
    hstable, hnegative, ?_, hunit, hgen, ?_⟩
  · intro d
    let := (A (d : ℤ)).module F₂
    let I : stageCohomology d d ≃ₗ[F₂] Cohomology E H₂ d := ((A (d : ℤ)).linearEquiv F₂).symm
    let B := (partitionBasis (le_refl d)).map (((J d).trans (T d d)).trans I)
    exact ⟨B, coefficient_eq_finrank_of_partition_basis B⟩
  · intro n
    have hn : n = 0 → homogeneous n (w n n) = 1 := by
      rintro rfl
      rw [hw0]
      rfl
    obtain ⟨l, hl, hprod⟩ := topWhitney_on_lines v e (p n) (w n) (hflag n) hn
    obtain ⟨y, hy, hye⟩ := heuler n
    refine ⟨TopCat.ofHom ((p n).comp l.invFun), p n, e, l, hproj n, hl, rfl, y, ?_, ?_⟩
    · rw [hy, hunit n]
    · rw [hye]
      exact hprod

section ClosedTower

open Topology Set

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
variable (f : ∀ n, X n → X (n + 1))

open private advance isClosedEmbedding_advance ofStage_advance from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

variable [∀ n, NormalSpace (X n)]

/-- Extend a real-valued continuous function from a closed embedded stage
to the whole colimit with its final topology. -/
private theorem extend_from_stage (hf : ∀ n, IsClosedEmbedding (f n)) (N : ℕ)
    (g : C(X N, ℝ)) : ∃ F : C(CWLimit f, ℝ), F ∘ ofStage f N = g := by
  classical
  let next (n : ℕ) (v : C(X n, ℝ)) := (v.exists_extension' (hf n)).choose
  have hnext (n : ℕ) (v : C(X n, ℝ)) : next n v ∘ f n = v :=
    (v.exists_extension' (hf n)).choose_spec
  let tail (n : ℕ) (hn : N ≤ n) : C(X n, ℝ) :=
    Nat.leRecOn hn (fun {k} => next k) g
  let G n : C(X n, ℝ) := if hn : N ≤ n then tail n hn else
    g.comp ⟨advance f (by omega), (isClosedEmbedding_advance f hf _).continuous⟩
  have hG (n : ℕ) (x : X n) : G (n + 1) (f n x) = G n x := by
    by_cases hn : N ≤ n
    · simp only [G, dite_eq_left hn, dite_eq_left (Nat.le_succ_of_le hn)]
      have e : tail (n + 1) (Nat.le_succ_of_le hn) = next n (tail n hn) :=
        Nat.leRecOn_succ (C := fun k => C(X k, ℝ)) (next := fun {k} => next k) hn g
      rw [e]
      exact congrFun (hnext n (tail n hn)) x
    · simp only [G, dite_eq_right hn]
      by_cases h : N ≤ n + 1
      · have hN : N = n + 1 := by omega
        subst N
        rw [dite_eq_left h]
        change tail (n + 1) h (f n x) = g (advance f (Nat.le_succ n) x)
        simp [tail, advance, Nat.leRecOn_succ', Nat.leRecOn_self]
      · rw [dite_eq_right h]
        change g (advance f (by omega : n + 1 ≤ N) (f n x)) =
          g (advance f (by omega : n ≤ N) x)
        congr 1
        change Nat.leRecOn (C := X) (by omega : n + 1 ≤ N) (fun {k} => f k) (f n x) =
          Nat.leRecOn (C := X) (by omega : n ≤ N) (fun {k} => f k) x
        have hs : Nat.leRecOn (C := X) (Nat.le_succ n) (fun {k} => f k) x = f n x :=
          Nat.leRecOn_succ' x
        rw [← hs]
        exact (Nat.leRecOn_trans (C := X) (next := fun {k} => f k) (Nat.le_succ n) (by omega : n + 1 ≤ N) x).symm
  let F := colimitDesc (fun n x => G n x) hG
  refine ⟨⟨F, ?_⟩, ?_⟩
  · rw [isQuotientMap_quot_mk.continuous_iff, continuous_sigma_iff]
    exact fun n => (G n).continuous
  · funext x
    change G N x = g x
    simp [G, tail, Nat.leRecOn_self]

/-- A sequential final colimit of closed embeddings of normal Hausdorff
spaces is Hausdorff. -/
theorem t2Space_closedTower [∀ n, T2Space (X n)] (hf : ∀ n, IsClosedEmbedding (f n)) :
    T2Space (CWLimit f) := by
  refine ⟨fun x y => ?_⟩
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b hab => ?_))
  let N := max a.1 b.1
  let v := advance f (le_max_left a.1 b.1) a.2
  let w := advance f (le_max_right a.1 b.1) b.2
  have ha : ofStage f N v = Quot.mk _ a := ofStage_advance f _ _
  have hb : ofStage f N w = Quot.mk _ b := ofStage_advance f _ _
  have hne : v ≠ w := fun h => hab (ha.symm.trans (h ▸ hb))
  obtain ⟨g, hg₀, hg₁, _⟩ := exists_continuous_zero_one_of_isClosed
    (s := {v}) (t := {w}) isClosed_singleton isClosed_singleton
    (by simpa using hne)
  obtain ⟨F, hF⟩ := extend_from_stage f hf N g
  have hx₀ : F (Quot.mk _ a) = 0 := (congrArg F ha.symm).trans ((congrFun hF v).trans (hg₀ rfl))
  have hy₁ : F (Quot.mk _ b) = 1 := (congrArg F hb.symm).trans ((congrFun hF w).trans (hg₁ rfl))
  have he : F (Quot.mk _ a) ≠ F (Quot.mk _ b) := by rw [hx₀, hy₁]; norm_num
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation he
  exact ⟨F ⁻¹' U, F ⁻¹' V, hU.preimage F.continuous, hV.preimage F.continuous,
    hxU, hyV, hd.preimage F⟩

end ClosedTower

section ThomHausdorff

open Topology

open private closedEmbeddingIncludeThom toThomLimit continuousToThomLimit
  fromToThomLimit from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private finiteThom_t2 finiteThom_compact from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

theorem universalThomHausdorff (n : ℕ) : T2Space (UniversalThom n) := by
  have : ∀ N : ℕ, T2Space (FiniteThom n (Fin N)) := finiteThom_t2 n
  have : ∀ N : ℕ, CompactSpace (FiniteThom n (Fin N)) := finiteThom_compact n
  have : ∀ N : ℕ, NormalSpace (FiniteThom n (Fin N)) := fun _ => inferInstance
  have := t2Space_closedTower (includeThom n) (closedEmbeddingIncludeThom n)
  exact T2Space.of_injective_continuous
    (Function.LeftInverse.injective (fromToThomLimit n)) (continuousToThomLimit n)

end ThomHausdorff



section ThomCW

open Set Metric Topology
open JointGeometry.Grassmann (Pivots cellDimension thomCell)
open private fromThomLimit toThomLimit fromToThomLimit continuousToThomLimit thomLimitStep
  isClosed_limit_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private finiteToUniversal_closedEmbedding finiteThom_t2 absoluteCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

private abbrev FiniteThomCells (n : ℕ) (N : ℕ) :=
  RelCWComplex (univ : Set (FiniteThom n (Fin N))) {basepoint onSphere}

private theorem isClosed_of_finiteThom_preimages {n : ℕ} {A : Set (UniversalThom n)}
    (h : ∀ N, IsClosed (finiteToUniversalThom n N ⁻¹' A)) : IsClosed A := by
  have hc : IsClosed (fromThomLimit n ⁻¹' A) := (isClosed_limit_iff (includeThom n)).2 h
  have he : toThomLimit n ⁻¹' (fromThomLimit n ⁻¹' A) = A := by
    ext x
    change fromThomLimit n (toThomLimit n x) ∈ A ↔ x ∈ A
    rw [fromToThomLimit]
  rw [← he]
  exact hc.preimage (continuousToThomLimit n)

private theorem exists_finiteThom_representative {n : ℕ} (x : UniversalThom n) :
    ∃ N y, finiteToUniversalThom n N y = x := by
  obtain ⟨⟨N, y⟩, hy⟩ := Quot.exists_rep (toThomLimit n x)
  exact ⟨N, y, (congrArg (fromThomLimit n) hy).trans (fromToThomLimit n x)⟩

variable {n : ℕ} (T : ∀ N, FiniteThomCells n N)

private abbrev finiteOpen {N d : ℕ} (i : (T N).cell d) :=
  @RelCWComplex.openCell _ _ _ _ (T N) d i

private abbrev finiteClosed {N d : ℕ} (i : (T N).cell d) :=
  @RelCWComplex.closedCell _ _ _ _ (T N) d i

private theorem finiteClosed_image_eq_closure {N d : ℕ} (i : (T N).cell d) :
    finiteToUniversalThom n N '' finiteClosed T i =
      closure (finiteToUniversalThom n N '' finiteOpen T i) := by
  let := finiteThom_t2 n N
  let := T N
  have h := RelCWComplex.closure_openCell_eq_closedCell (j := i)
  exact (congrArg (fun A => finiteToUniversalThom n N '' A) h.symm).trans
    ((finiteToUniversal_closedEmbedding n N).closure_image_eq _).symm

/-- Index cells by their open subsets of the universal Thom space. -/
private def ThomCellIndex (d : ℕ) :=
  {A : Set (UniversalThom n) //
    ∃ (N : ℕ) (i : (T N).cell d), finiteToUniversalThom n N '' finiteOpen T i = A}

private def finiteCellIndex {N d : ℕ} (i : (T N).cell d) : ThomCellIndex T d :=
  ⟨finiteToUniversalThom n N '' finiteOpen T i, ⟨N, i, rfl⟩⟩

private theorem universalOpenCells_disjoint
    (hnext : ∀ N d (i : (T N).cell d), ∃ j : (T (N + 1)).cell d,
      includeThom n N '' finiteOpen T i = finiteOpen T j) :
    (univ : Set (Σ d, ThomCellIndex T d)).PairwiseDisjoint (fun i => i.2.val) := by
  have hlater {N M : ℕ} (h : N ≤ M) {d : ℕ} (i : (T N).cell d) :
      ∃ j : (T M).cell d, finiteToUniversalThom n M '' finiteOpen T j =
        finiteToUniversalThom n N '' finiteOpen T i := by
    induction M, h using Nat.le_induction with
    | base => exact ⟨i, rfl⟩
    | succ M _ ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨k, hk⟩ := hnext M d j
      refine ⟨k, ?_⟩
      rw [← hk, image_image, ← hj]
      exact congrArg (fun f => f '' finiteOpen T j) (funext (thomLimitStep n M))
  rintro ⟨d, i⟩ _ ⟨e, j⟩ _ hne
  refine disjoint_left.2 fun x hx hy => hne ?_
  obtain ⟨N, a, ha⟩ := i.property
  obtain ⟨M, b, hb⟩ := j.property
  let K := max N M
  obtain ⟨c, hc⟩ := hlater (le_max_left N M) a
  obtain ⟨v, hv⟩ := hlater (le_max_right N M) b
  obtain ⟨y, hy₁, hy₂⟩ : x ∈ finiteToUniversalThom n K '' finiteOpen T c :=
    (hc.trans ha).symm ▸ hx
  obtain ⟨z, hz₁, hz₂⟩ : x ∈ finiteToUniversalThom n K '' finiteOpen T v :=
    (hv.trans hb).symm ▸ hy
  have hyz := (finiteToUniversal_closedEmbedding n K).injective (hy₂.trans hz₂.symm)
  have hcv : (⟨d, c⟩ : Σ k, (T K).cell k) = ⟨e, v⟩ := by
    by_contra hne'
    let := T K
    exact disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne') (hyz ▸ hy₁) hz₁
  have hval : i.val = j.val := (hc.trans ha).symm.trans
    ((congrArg (fun p : Σ k, (T K).cell k => finiteToUniversalThom n K '' finiteOpen T p.2) hcv).trans
      (hv.trans hb))
  have hde : d = e := congrArg Sigma.fst hcv
  subst e
  exact congrArg (Sigma.mk d) (Subtype.ext hval)

/-- The final topology on the universal quotient is the weak topology of the
compatible finite Thom cells, with the collapsed sphere as its base. -/
@[instance_reducible] private def universalRelativeCW [T2Space (UniversalThom n)]
    (hnext : ∀ N d (i : (T N).cell d), ∃ j : (T (N + 1)).cell d,
      includeThom n N '' finiteOpen T i = finiteOpen T j) :
    RelCWComplex (univ : Set (UniversalThom n)) {basepoint (universalOnSphere n)} := by
  classical
  let stage {d : ℕ} (i : ThomCellIndex T d) := i.property.choose
  let index {d : ℕ} (i : ThomCellIndex T d) : (T (stage i)).cell d :=
    i.property.choose_spec.choose
  letI (N : ℕ) : Nonempty (FiniteThom n (Fin N)) := ⟨basepoint onSphere⟩
  let emb (N : ℕ) : PartialHomeomorph (FiniteThom n (Fin N)) (UniversalThom n) :=
    (finiteToUniversal_closedEmbedding n N).isEmbedding.toPartialHomeomorph _
  have hsource (N : ℕ) : (emb N).source = univ :=
    (finiteToUniversal_closedEmbedding n N).isEmbedding.toPartialHomeomorph_source _
  have hemb (N : ℕ) : (emb N : FiniteThom n (Fin N) → UniversalThom n) =
      finiteToUniversalThom n N :=
    (finiteToUniversal_closedEmbedding n N).isEmbedding.toPartialHomeomorph_apply _
  let char (d : ℕ) (i : ThomCellIndex T d) :=
    ((T (stage i)).map d (index i)).trans (emb (stage i)).toPartialEquiv
  have himage {d : ℕ} (i : ThomCellIndex T d) (S : Set (Fin d → ℝ)) :
      char d i '' S = finiteToUniversalThom n (stage i) '' ((T (stage i)).map d (index i) '' S) := by
    simp only [char, PartialEquiv.coe_trans, PartialHomeomorph.coe_toPartialEquiv, hemb, image_image,
      Function.comp_def]
  have hopen {d : ℕ} (i : ThomCellIndex T d) : char d i '' ball 0 1 = i.val :=
    (himage i _).trans i.property.choose_spec.choose_spec
  have hclosed {d : ℕ} (i : ThomCellIndex T d) :
      char d i '' closedBall 0 1 = closure i.val :=
    (himage i _).trans ((finiteClosed_image_eq_closure T (index i)).trans
      (congrArg closure i.property.choose_spec.choose_spec))
  have hfinite {N d : ℕ} (j : (T N).cell d) :
      char d (finiteCellIndex T j) '' closedBall 0 1 = finiteToUniversalThom n N '' finiteClosed T j :=
    (hclosed _).trans (finiteClosed_image_eq_closure T j).symm
  refine {
    cell := ThomCellIndex T
    map := char
    source_eq := ?_
    continuousOn := ?_
    continuousOn_symm := ?_
    pairwiseDisjoint' := ?_
    disjointBase' := ?_
    mapsTo := ?_
    closed' := ?_
    isClosedBase := isClosed_singleton
    union' := ?_ }
  · intro d i
    rw [show (char d i).source = ((T (stage i)).map d (index i)).source ∩
      ((T (stage i)).map d (index i)) ⁻¹' (emb (stage i)).source from PartialEquiv.trans_source _ _,
      hsource, preimage_univ, inter_univ, (T (stage i)).source_eq]
  · intro d i
    have hf := (finiteToUniversal_closedEmbedding n (stage i)).continuous
    rw [← hemb] at hf
    exact hf.comp_continuousOn ((T (stage i)).continuousOn d (index i))
  · intro d i
    change ContinuousOn (((T (stage i)).map d (index i)).symm ∘ (emb (stage i)).symm) _
    rw [show (char d i).target = (emb (stage i)).target ∩
      (emb (stage i)).symm ⁻¹' ((T (stage i)).map d (index i)).target from PartialEquiv.trans_target _ _]
    exact ((T (stage i)).continuousOn_symm d (index i)).comp
      ((emb (stage i)).continuousOn_invFun.mono inter_subset_left) (fun _ hx => hx.2)
  · intro i _ j _ hne
    change Disjoint (char i.1 i.2 '' ball 0 1) (char j.1 j.2 '' ball 0 1)
    rw [hopen, hopen]
    exact universalOpenCells_disjoint T hnext (mem_univ i) (mem_univ j) hne
  · intro d i
    rw [himage]
    refine disjoint_left.2 ?_
    rintro x ⟨y, hy, rfl⟩ hx
    let := T (stage i)
    apply disjoint_left.1 (RelCWComplex.disjointBase d (index i)) hy
    have hp : y = basepoint onSphere := (finiteToUniversal_closedEmbedding n (stage i)).injective hx
    exact hp
  · intro d i
    obtain ⟨J, hJ⟩ := (T (stage i)).mapsTo d (index i)
    refine ⟨fun m => (J m).image (finiteCellIndex T), fun a ha => ?_⟩
    have hc : char d i a = finiteToUniversalThom n (stage i) ((T (stage i)).map d (index i) a) :=
      congrFun (hemb (stage i)) _
    rw [hc]
    rcases hJ ha with hpoint | hcell
    · exact Or.inl (congrArg (finiteToUniversalThom n (stage i)) hpoint)
    · right
      simp only [mem_iUnion] at hcell ⊢
      obtain ⟨m, hm, j, hj, ha'⟩ := hcell
      refine ⟨m, hm, finiteCellIndex T j, Finset.mem_image_of_mem _ hj, ?_⟩
      rw [hfinite]
      exact mem_image_of_mem _ ha'
  · intro A _ hA
    apply isClosed_of_finiteThom_preimages
    intro N
    apply (T N).closed' _ (subset_univ _)
    refine ⟨fun d j => ?_, ?_⟩
    · have h := (hA.1 d (finiteCellIndex T j)).preimage (finiteToUniversal_closedEmbedding n N).continuous
      rw [hfinite, preimage_inter, preimage_image_eq _ (finiteToUniversal_closedEmbedding n N).injective] at h
      exact h
    · have he : (finiteToUniversalThom n N ⁻¹' A ∩ {basepoint onSphere}) =
          finiteToUniversalThom n N ⁻¹' (A ∩ {basepoint (universalOnSphere n)}) := by
        ext a
        change (_ ∧ a = basepoint onSphere) ↔ (_ ∧ finiteToUniversalThom n N a =
          finiteToUniversalThom n N (basepoint onSphere))
        rw [(finiteToUniversal_closedEmbedding n N).injective.eq_iff]
        rfl
      rw [he]
      exact hA.2.preimage (finiteToUniversal_closedEmbedding n N).continuous
  · apply eq_univ_of_forall
    intro x
    obtain ⟨N, y, rfl⟩ := exists_finiteThom_representative x
    have hy : y ∈ {basepoint onSphere} ∪ ⋃ (d : ℕ) (j : (T N).cell d), finiteClosed T j := by
      change y ∈ {basepoint onSphere} ∪ ⋃ d, ⋃ j, (T N).map d j '' closedBall 0 1
      rw [(T N).union']
      exact mem_univ _
    rcases hy with hpoint | hcell
    · exact Or.inl (congrArg (finiteToUniversalThom n N) hpoint)
    · right
      simp only [mem_iUnion] at hcell ⊢
      obtain ⟨d, j, hj⟩ := hcell
      refine ⟨d, finiteCellIndex T j, ?_⟩
      rw [hfinite]
      exact mem_image_of_mem _ hj

/-- Each actual universal Thom stage is a based CW space with the collapsed
sphere as its distinguished zero cell. -/
theorem universalThom_basedCW (n : ℕ) : ∃ X : BasedCW.{0}, X.toBasedSpace = thomStage n := by
  classical
  obtain ⟨_, T, _, hT, hcompat⟩ := JointGeometry.Grassmann.compatibleSchubertThomCW
  choose label hlabel using hT n
  have hnext (N d : ℕ) (i : (T n N).cell d) : ∃ j : (T n (N + 1)).cell d,
      includeThom n N '' finiteOpen (T n) i = finiteOpen (T n) j := by
    let a : Pivots n (N + 1) := (label N d i).val.trans (Fin.castLEOrderEmb (Nat.le_succ N))
    have ha : cellDimension a + n = d := (label N d i).property
    refine ⟨(label (N + 1) d).symm ⟨a, ha⟩, ?_⟩
    simpa only [finiteOpen, hlabel, Equiv.apply_symm_apply] using
      (hcompat n N (label N d i).val).2
  let := universalThomHausdorff n
  let := universalRelativeCW (T n) hnext
  let C := absoluteCW (basepoint (universalOnSphere n))
  exact ⟨⟨thomStage n, universalThomHausdorff n, C, ⟨Sum.inl ⟨rfl⟩,
    ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩⟩, rfl⟩

end ThomCW

open JointGeometry.Homology.Specs (reducedHC)

private theorem pullback_suspension_transport {X Y Z : BasedSpace.{0}} (e : X = Y)
    (f : BasedMap (suspension Y) Z) (k : ℤ) (v : reducedHC F₂ Z.space k) :
    SpaceCofibers.Specs.pullback F₂ k (show BasedMap (suspension X) Z from e ▸ f) v =
      cast (congrArg (fun A : BasedSpace.{0} => ↥(reducedHC F₂ (suspension A).space k)) e.symm)
        (SpaceCofibers.Specs.pullback F₂ k f v) := by
  cases e
  rfl

private theorem ordinaryTransition_eq (maps : MO.Specs.StructureMaps) (D : EM.Specs.Family.{0})
    (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = thomStage n)
    (n d : ℕ) (v : stageCohomology (n + 1) d) :
    SpectrumTransition.Specs.ordinaryTransition maps D X hx n d v =
      ThomStabilization.Specs.transition maps D (X n) (hx n) d v := by
  unfold SpectrumTransition.Specs.ordinaryTransition ThomStabilization.Specs.transition
  dsimp only
  rw [pullback_suspension_transport (hx n)]

/-- Assemble the stable Thom calculation from the two comparisons of the
actual structure map in spectrum and ordinary Thom coordinates. -/
theorem stableClasses_conditional
    (hSpectrum : SpectrumTransition.Specs.Expected.transitionComparison)
    (hThom : ThomStabilization.Specs.OrdinaryTransition) : StableClasses := by
  classical
  obtain ⟨B, w, e, v, p, hUniversal⟩ := JointGeometry.BO.universalRing
  have hWitnesses : EulerCoordinates.Specs.AreUniversalWitnesses B w e v p := hUniversal
  obtain ⟨_, _, hgen, _, hflag, _, _, hs⟩ := hUniversal
  choose E hE using fun n => (hflag n).2.2
  choose s hgeom hretain _ using hs
  obtain ⟨stages, hComparison, hVanishing, hw0, hEuler⟩ :=
    EulerCoordinates.eulerCoordinates B w e v p hWitnesses
  obtain ⟨maps, hmaps, hc⟩ := JointGeometry.MO.sequentialThomSpectrum
  choose X hx using universalThom_basedCW
  have hcw : HasCWStages (MO.Specs.thomSpectrum maps) := by
    intro n
    refine ⟨X n, ?_⟩
    change ∃ g : (X n).toBasedSpace ≃ₜ thomStage n, g (X n).point = (thomStage n).point
    rw [← hx n]
    exact ⟨Homeomorph.refl _, rfl⟩
  obtain ⟨D, S, c, P, b, hcOrd, hcAdd, hb, hadd, htransition⟩ := hSpectrum maps hc X hx
  have hcomm (h : ∀ n, convenientStableEquivalence (tailInclusion (stableThomSpectrum maps hc) n))
      (n d : ℕ) (x : H F₂ (base (n + 1)) d) :=
    (htransition h n d (stages.comparison (n + 1) d x)).trans
      ((ordinaryTransition_eq maps D X hx n d (stages.comparison (n + 1) d x)).trans
        (hThom stages maps hmaps s hgeom D X hx n d x))
  exact stableClasses_of_geometric_comparisons D S c maps hc P b stages.comparison zeroSection s
    (fun d => degreePresentation (E d) (w d) (hE d) d) v e p w hmaps hcw hcOrd hcAdd hb
    hComparison zeroSection_geometry hgeom (basePullback_bijective E hE s hretain) hadd hVanishing
    hcomm hgen (fun n => (hflag n).1) (fun n => (hflag n).2.1) hw0
    (fun n => hEuler n (zeroSection n) (zeroSection_geometry n))

end JointGeometry.MOClasses

theorem _root_.«JointGeometry».«MOClasses».«baseCohomology» : _root_.«JointGeometry».«MOClasses».«Specs».«BaseCohomology» :=
  @_root_.«JointGeometry».«MOClasses».«baseCohomology_conditional»
theorem _root_.«JointGeometry».«MOClasses».«stableClasses» : _root_.«JointGeometry».«MOClasses».«Specs».«StableClasses» :=
  @_root_.«JointGeometry».«MOClasses».«stableClasses_conditional» (@_root_.«JointGeometry».«MOClasses».«SpectrumTransition».«transitionComparison») (@_root_.«JointGeometry».«MOClasses».«ThomStabilization».«ordinaryTransition»)
