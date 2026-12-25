import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_05_Count
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GradedPieces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FreeSeries
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.HilbertCount

open JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ResolutionDefs
open Specs.JointGeometry.GEO02.StandardTerms (generated StandardTerm)
open Specs.JointGeometry.GEO02.ModuleDivision (heads)
open Specs.JointGeometry.GEO02.HilbertCount
open private free_ext_coeff projection_mem freeProjection_of_mem finite_degree_terms
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GradedPieces
open private coefficient_smul_termVector from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FreeSeries

noncomputable section
open scoped BigOperators

variable {k : Type*} [Field k] {n r s : ℕ}

private theorem coefficient_smul (c : k) (f : FreeModule k n r) (t : Term n r) :
    coefficient (c • f) t = c * coefficient f t :=
  MvPolynomial.coeff_smul _ _ _

private theorem support_smul_of_ne_zero (c : k) (hc : c ≠ 0) (f : FreeModule k n r) :
    support (c • f) = support f := by
  ext t
  simp [coefficient_smul, hc]

private theorem termVector_mem (shifts : Fin r → ℤ) (t : Term n r) :
    termVector (k := k) t ∈ freeDegreePiece shifts (termDegree shifts t) := by
  classical
  intro u hu
  have h := (mem_support _ _).mp hu
  have hcoeff := coefficient_smul_termVector (k := k) 1 t u
  rw [one_smul] at hcoeff
  rw [hcoeff] at h
  have ht : t = u := by by_contra hn; exact h (ite_eq_right hn)
  rw [ht]

/-- The degree projection on the free module, as a map over the coefficient field. -/
private def degreeMap (shifts : Fin r → ℤ) (d : ℤ) :
    FreeModule k n r →ₗ[k] FreeModule k n r where
  toFun := degreeProjection shifts d
  map_add' f g := by
    apply free_ext_coeff
    intro t
    have add_coeff (x y : FreeModule k n r) :
        coefficient (x + y) t = coefficient x t + coefficient y t := rfl
    simp only [add_coeff, JointGeometry.GEO02.ModuleDefs.coefficient_degreeProjection]
    split_ifs <;> simp
  map_smul' c f := by
    apply free_ext_coeff
    intro t
    simp only [RingHom.id_apply, coefficient_smul, JointGeometry.GEO02.ModuleDefs.coefficient_degreeProjection]
    split_ifs <;> simp

private def quotientProjection (shifts : Fin r → ℤ) (d : ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r))
    (hN : isHomogeneousSubmodule shifts N) :
    (FreeModule k n r ⧸ N) →ₗ[k] quotientDegreePiece shifts N d := by
  let Q := N.mkQ.restrictScalars k
  let L := (Q.comp (degreeMap shifts d)).codRestrict (quotientDegreePiece shifts N d)
    (fun f => ⟨degreeProjection shifts d f, projection_mem shifts d f, rfl⟩)
  refine ((N.restrictScalars k).liftQ L ?_).comp
    (Submodule.Quotient.restrictScalarsEquiv k N).symm.toLinearMap
  intro f hf
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  exact (Submodule.Quotient.mk_eq_zero N).mpr (hN d f hf)

private theorem quotientProjection_mk (shifts : Fin r → ℤ) (d : ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r))
    (hN : isHomogeneousSubmodule shifts N) (f : FreeModule k n r) :
    (quotientProjection shifts d N hN (N.mkQ f)).val =
      N.mkQ (degreeProjection shifts d f) := rfl

private theorem standardBasis (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ j, G j ≠ 0)
    (hinit : generated (fun j => termVector (leadingTerm o (G j) (hG j))) =
      initialSubmodule o (generated G)) :
    ∃ b : Module.Basis (StandardTerm (fun j => leadingTerm o (G j) (hG j)))
        k (FreeModule k n r ⧸ generated G),
      ∀ t, b t = (generated G).mkQ (termVector t.val) := by
  let c := fun j => leadingCoefficient o (G j) (hG j)
  have hc (j : Fin s) : c j ≠ 0 :=
    (mem_support _ _).mp (ModuleDefs.leadingTerm_spec o (G j) (hG j)).1
  let G' := fun j => (c j)⁻¹ • G j
  have hback (j : Fin s) : c j • G' j = G j := by
    simp [G', smul_smul, hc j]
  have hG' (j : Fin s) : G' j ≠ 0 := by
    intro hz
    exact hG j (by rw [← hback j, hz, smul_zero])
  have hhead (j : Fin s) : leadingTerm o (G' j) (hG' j) = leadingTerm o (G j) (hG j) := by
    have hs : support (G' j) = support (G j) :=
      support_smul_of_ne_zero _ (inv_ne_zero (hc j)) _
    have h₁ := ModuleDefs.leadingTerm_spec o (G' j) (hG' j)
    have h₂ := ModuleDefs.leadingTerm_spec o (G j) (hG j)
    exact @le_antisymm _ o.order.toPartialOrder _ _ (h₂.2 _ (hs ▸ h₁.1)) (h₁.2 _ (hs.symm ▸ h₂.1))
  have hm (j : Fin s) : leadingCoefficient o (G' j) (hG' j) = 1 := by
    change coefficient (G' j) (leadingTerm o (G' j) (hG' j)) = 1
    rw [hhead]
    exact (coefficient_smul _ _ _).trans (inv_mul_cancel₀ (hc j))
  have hspan : generated G' = generated G := by
    apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨j, rfl⟩
    · exact (generated G).restrictScalars k |>.smul_mem _
        (Submodule.subset_span (Set.mem_range_self j))
    · rw [← hback j]
      exact (generated G').restrictScalars k |>.smul_mem _
        (Submodule.subset_span (Set.mem_range_self j))
  have hheads : heads o G' hG' = fun j => leadingTerm o (G j) (hG j) :=
    funext hhead
  have hinit' : generated (fun j => termVector (heads o G' hG' j)) =
      initialSubmodule o (generated G') := by rw [hheads, hspan, hinit]
  have h := JointGeometry.GEO02.StandardTerms.quotientBasis o G' hG' hm hinit'
  rw [hheads, hspan] at h
  exact h

theorem degreeBasis : degreeBasisType := by
  intro k _ n r s shifts N o G hG hN hgen hinit d
  classical
  subst N
  let N := generated G
  let H := fun j => leadingTerm o (G j) (hG j)
  obtain ⟨b, hb⟩ := standardBasis o G hG hinit
  let P := quotientProjection shifts d N hN
  let f : StandardDegreeTerm shifts H d → quotientDegreePiece shifts N d := fun t =>
    ⟨N.mkQ (termVector t.val), ⟨termVector t.val, by
      exact Eq.mp (congrArg (fun e => termVector (k := k) t.val ∈ freeDegreePiece shifts e)
        t.property.1) (termVector_mem shifts t.val), rfl⟩⟩
  have hli : LinearIndependent k f := by
    let incl : StandardDegreeTerm shifts H d → StandardTerm H :=
      fun t => ⟨t.val, t.property.2⟩
    have hi : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun t : StandardTerm H => t.val) h)
    have hcf : (quotientDegreePiece shifts N d).subtype ∘ f = b ∘ incl :=
      funext fun t => (hb (incl t)).symm
    exact (hcf ▸ b.linearIndependent.comp incl hi).of_comp (quotientDegreePiece shifts N d).subtype
  -- Project the full quotient basis onto degree d. Its vectors of degree d survive.
  have hspan : ⊤ ≤ Submodule.span k (Set.range f) := by
    intro z _
    have hz : P z.val = z := by
      obtain ⟨g, hg, he⟩ := z.property
      apply Subtype.ext
      rw [← he]
      change (quotientProjection shifts d N hN (N.mkQ g)).val = N.mkQ g
      rw [quotientProjection_mk]
      rw [freeProjection_of_mem shifts hg, ite_eq_left rfl]
    rw [← hz]
    have hmap : (⊤ : Submodule k (FreeModule k n r ⧸ N)).map P ≤
        Submodule.span k (Set.range f) := by
      rw [← b.span_eq, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      by_cases hd : termDegree shifts t.val = d
      · have he : P (b t) = f ⟨t.val, hd, t.property⟩ := by
          apply Subtype.ext
          rw [hb, quotientProjection_mk, freeProjection_of_mem shifts (termVector_mem shifts t.val),
            ite_eq_left hd]
        rw [he]
        exact Submodule.subset_span (Set.mem_range_self _)
      · have he : P (b t) = 0 := by
          apply Subtype.ext
          rw [hb, quotientProjection_mk, freeProjection_of_mem shifts (termVector_mem shifts t.val),
            ite_eq_right hd, map_zero]
          rfl
        rw [he]
        exact Submodule.zero_mem _
    exact hmap ⟨z.val, Submodule.mem_top, rfl⟩
  exact ⟨Module.Basis.mk hli hspan, fun t => congrArg Subtype.val (Module.Basis.mk_apply hli hspan t)⟩


private abbrev PositionDegree (shifts : Fin r → ℤ) (i : Fin r) (d : ℤ) (n : ℕ) :=
  {t : Term n r // divides (0, i) t ∧ termDegree shifts t = d}

private abbrev PositionStandard (shifts : Fin r → ℤ) (H : Fin s → Term n r)
    (i : Fin r) (d : ℤ) :=
  {t : PositionDegree shifts i d n // ∀ j, ¬ divides (H j) t.val}

private def standardPositionEquiv (shifts : Fin r → ℤ) (H : Fin s → Term n r) (d : ℤ) :
    StandardDegreeTerm shifts H d ≃ Σ i : Fin r, PositionStandard shifts H i d where
  toFun t := ⟨t.val.2, ⟨t.val, ⟨rfl, fun _ => Nat.zero_le _⟩, t.property.1⟩, t.property.2⟩
  invFun p := ⟨p.2.val.val, p.2.val.property.2, p.2.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, ⟨⟨t, ht, hd⟩, hn⟩⟩
    have hi : i = t.2 := ht.1
    subst i
    rfl

private theorem mem_inf_finset {ι α : Type*} [DecidableEq α] [Fintype α]
    (J : Finset ι) (S : ι → Finset α) (t : α) :
    t ∈ J.inf S ↔ ∀ j ∈ J, t ∈ S j := by
  simp only [← Finset.singleton_subset_iff, Finset.le_inf_iff]

private theorem divides_lcm_iff (H : Fin s → Term n r) (i : Fin r)
    (J : Finset (Fin s)) (hJ : J ⊆ positionIndices H i)
    {t : Term n r} (ht : i = t.2) :
    divides (lcmTerm H i J) t ↔ ∀ j ∈ J, divides (H j) t := by
  have hpos (j : Fin s) (hj : j ∈ J) : (H j).2 = t.2 :=
    ((Finset.mem_filter.mp (hJ hj)).2).trans ht
  change (i = t.2 ∧ (J.sup fun j => (H j).1) ≤ t.1) ↔ _
  rw [Finset.sup_le_iff]
  exact ⟨fun h j hj => ⟨hpos j hj, h.2 j hj⟩, fun h => ⟨ht, fun j hj => (h j hj).2⟩⟩

private theorem position_count (shifts : Fin r → ℤ) (H : Fin s → Term n r)
    (i : Fin r) (d : ℤ) :
    (Nat.card (PositionStandard shifts H i d) : ℤ) =
      ∑ J ∈ (positionIndices H i).powerset,
        (-1 : ℤ) ^ J.card * FreeSeries.shiftedCoeff
          (FreeSeries.polynomialRingSeries n) (termDegree shifts (lcmTerm H i J)) d := by
  classical
  let D := PositionDegree shifts i d n
  let : Finite D := JointGeometry.GEO02.FreeSeries.finite_monomialMultiples shifts (0, i) d
  let := Fintype.ofFinite D
  let S : Fin s → Finset D := fun j => Finset.univ.filter (fun t => divides (H j) t.val)
  let L := positionIndices H i
  have hnon (t : D) : t ∈ L.inf (fun j => (S j)ᶜ) ↔ ∀ j, ¬ divides (H j) t.val := by
    rw [mem_inf_finset]
    simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h j hj => h j ?_ hj, fun h j _ => h j⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1.trans t.property.1.1.symm⟩
  have hcard :
      Nat.card (PositionStandard shifts H i d) = (L.inf (fun j => (S j)ᶜ)).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun t => (hnon t).symm)),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard, Finset.inclusion_exclusion_card_inf_compl]
  refine Finset.sum_congr rfl fun J hJ => congrArg ((-1 : ℤ) ^ J.card * ·) ?_
  rw [← JointGeometry.GEO02.FreeSeries.monomialMultipleCount_eq]
  congr 1
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  have hmultiple (t : D) : t ∈ J.inf S ↔ divides (lcmTerm H i J) t.val := by
    rw [mem_inf_finset, divides_lcm_iff H i J (Finset.mem_powerset.mp hJ) t.property.1.1]
    simp [S]
  exact (Equiv.subtypeEquivRight hmultiple).trans
    { toFun := fun t => ⟨t.val.val, t.property, t.val.property.2⟩
      invFun := fun t => ⟨⟨t.val, ⟨t.property.1.1, fun _ => Nat.zero_le _⟩, t.property.2⟩,
        t.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem standardCount : standardCountType := by
  intro n r s shifts H d
  let (i : Fin r) : Finite (PositionDegree shifts i d n) :=
    JointGeometry.GEO02.FreeSeries.finite_monomialMultiples shifts (0, i) d
  rw [Nat.card_congr (standardPositionEquiv shifts H d), Nat.card_sigma, Nat.cast_sum, headSeries]
  exact Finset.sum_congr rfl fun i _ => position_count shifts H i d

theorem hilbertSeries_eq : Specs.JointGeometry.GEO02.HilbertCount.hilbertSeriesType := by
  intro k _ n r s shifts N o G hG homogeneous gen init
  funext d
  let H := fun j => leadingTerm o (G j) (hG j)
  let := finite_degree_terms (n := n) shifts d
  let : Finite (StandardDegreeTerm shifts H d) :=
    Finite.of_injective (fun t : StandardDegreeTerm shifts H d =>
      (⟨t.val, t.property.1⟩ : {t : Term n r // termDegree shifts t = d}))
      (fun _ _ h => Subtype.ext (congrArg (fun t : {t : Term n r // termDegree shifts t = d} => t.val) h))
  let := Fintype.ofFinite (StandardDegreeTerm shifts H d)
  obtain ⟨b, _⟩ := degreeBasis shifts N o G hG homogeneous gen init d
  change (Module.finrank k (quotientDegreePiece shifts N d) : ℤ) = _
  rw [Module.finrank_eq_card_basis b, ← Nat.card_eq_fintype_card]
  exact standardCount shifts H d

end
end JointGeometry.GEO02.HilbertCount
