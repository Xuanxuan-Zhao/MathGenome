import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Hilbert
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Separate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_MonomialCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

namespace JointGeometry.GEO02_D03_A07_Hilbert

open MvPolynomial JointGeometry.GroebnerCones HilbertSpec
open scoped Polynomial
open private homogeneousComponent_mul_of_homogeneous from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Cones

variable {K : Type*} [Field K] {n e : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem principal_disjoint_cone_lt (f : MvPolynomial (Fin n) K) (hf : f ≠ 0)
    (C : Cone K n) (h : Disjoint (principal f) C.submodule) : C.dimension < n := by
  classical
  by_contra! hc
  have hu : C.freeVars = Finset.univ :=
    Finset.eq_univ_of_card C.freeVars (le_antisymm C.freeVars.card_le_univ (by simpa [Cone.dimension] using hc))
  let incl : Fin n → C.freeVars := fun i => ⟨i, hu ▸ Finset.mem_univ i⟩
  have h₁ : C.base * f ∈ C.submodule := by
    refine ⟨rename incl f, ?_⟩
    change C.base * rename Subtype.val (rename incl f) = C.base * f
    rw [rename_rename]
    change C.base * rename id f = C.base * f
    simp [rename_id]
  have h₂ : C.base * f ∈ principal f := ⟨C.base, mul_comm _ _⟩
  exact (mul_ne_zero C.base_ne_zero hf) (Submodule.disjoint_def.mp h _ h₂ h₁)

theorem full_dimension_endpoints : fullDimensionEndpoints := by
  intro K _ n e ι κ _ _ f W V A B h _
  refine ⟨GEO02_D03_A07_Cones.endpoint_eq_start_of_empty _ _ _ (fun j => ?_),
    GEO02_D03_A07_Cones.endpoint_eq_start_of_empty _ _ _ (fun j => ?_)⟩
  · apply principal_disjoint_cone_lt f h.nonzero
    refine h.disjointPrincipal.mono_right (le_sup_of_le_left ?_)
    rw [← h.decomposeW.2]
    exact le_iSup (fun k => (A k).submodule) j
  · apply principal_disjoint_cone_lt f h.nonzero
    refine h.disjointPrincipal.mono_right (le_sup_of_le_right ?_)
    rw [← h.decomposeV.2]
    exact le_iSup (fun k => (B k).submodule) j

private theorem homogeneous_finrank {σ : Type*} [Fintype σ] (t : ℕ) :
    Module.finrank K (homogeneousSubmodule σ K t) =
      ((Fintype.card σ + t - 1).choose t) := by
  classical
  let m := Fintype.card σ
  let iso : (σ →₀ ℕ) ≃ (Fin m → ℕ) :=
    Finsupp.equivFunOnFinite.trans ((Fintype.equivFin σ).arrowCongr (Equiv.refl ℕ))
  have hdeg (a : σ →₀ ℕ) : MonomialCount.exponentDegree (iso a) = a.degree := by
    rw [MonomialCount.exponentDegree, Finsupp.degree_eq_sum]
    exact (Fintype.sum_equiv (Fintype.equivFin σ).symm _ _ (fun _ => rfl))
  let E : ↥({a : σ →₀ ℕ | a.degree = t} : Set _) ≃ ↥(MonomialCount.exponentsOfDegree m t) := by
    change {a : σ →₀ ℕ // a.degree = t} ≃ _
    exact iso.subtypeEquiv (p := fun a : σ →₀ ℕ => Finsupp.degree a = t)
      (q := fun b => b ∈ MonomialCount.exponentsOfDegree m t) fun a => by
        rw [MonomialCount.memExponentsOfDegree, hdeg]
  let : Fintype ↥({a : σ →₀ ℕ | a.degree = t} : Set _) := Fintype.ofEquiv _ E.symm
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank K (restrictSupport K {a : σ →₀ ℕ | a.degree = t}) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K _), Fintype.card_congr E]
  simpa only [Fintype.card_coe] using MonomialCount.cardExponentsOfDegree m t

private theorem cone_slice_finrank (C : Cone K n) (t : ℕ) :
    hilbert C.submodule t = if C.baseDegree ≤ t then
      Module.finrank K (homogeneousSubmodule C.freeVars K (t - C.baseDegree)) else 0 := by
  classical
  let L := (LinearMap.mulLeft K C.base).comp C.includeVariables.toLinearMap
  have hL : Function.Injective L := by
    intro p q hpq
    apply rename_injective _ Subtype.val_injective
    exact mul_left_cancel₀ C.base_ne_zero hpq
  have heq (q : MvPolynomial C.freeVars K) :
      homogeneousComponent t (L q) =
        if C.baseDegree ≤ t then L (homogeneousComponent (t - C.baseDegree) q) else 0 := by
    change homogeneousComponent t (C.base * rename Subtype.val q) = _
    rw [homogeneousComponent_mul_of_homogeneous C.base_homogeneous]
    simp only [Cone.baseDegree]
    congr 1
    change C.base * homogeneousComponent _ (rename Subtype.val q) =
      C.base * rename Subtype.val (homogeneousComponent _ q)
    rw [rename_homogeneousComponent]
  unfold hilbert
  split_ifs with ht
  · let S := homogeneousSubmodule C.freeVars K (t - C.baseDegree)
    have hmap : S.map L = C.submodule ⊓ homogeneousSubmodule (Fin n) K t := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨⟨q, rfl⟩, ?_⟩
        have hh := homogeneousComponent_isHomogeneous t (L q)
        rwa [heq, ite_eq_left ht, homogeneousComponent_eq_self hq] at hh
      · rintro ⟨⟨q, rfl⟩, hq⟩
        have hh := homogeneousComponent_eq_self hq
        rw [heq, ite_eq_left ht] at hh
        have hq' := homogeneousComponent_isHomogeneous (t - C.baseDegree) q
        rw [hL hh] at hq'
        exact ⟨q, hq', rfl⟩
    rw [← hmap]
    exact (S.equivMapOfInjective L hL).finrank_eq.symm
  · have hbot : C.submodule ⊓ homogeneousSubmodule (Fin n) K t = ⊥ := by
      apply le_antisymm _ bot_le
      rintro p ⟨⟨q, rfl⟩, hq⟩
      have hh := homogeneousComponent_eq_self hq
      rw [heq, ite_eq_right ht] at hh
      exact hh.symm
    rw [hbot, finrank_bot]

theorem cone_hilbert : coneHilbert := by
  intro K _ n C t
  rw [cone_slice_finrank]
  unfold coneCount
  by_cases ht : C.baseDegree ≤ t
  · rw [ite_eq_left ht, homogeneous_finrank]
    rw [Fintype.card_coe, ← Cone.dimension]
    by_cases hi : C.dimension = 0
    · rw [ite_eq_left hi, hi]
      by_cases heq : t = C.baseDegree
      · simp [heq]
      · rw [ite_eq_right heq, zero_add, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [ite_eq_right hi, ite_eq_left ht]
      let b := t - C.baseDegree
      change (C.dimension + b - 1).choose b = (b + C.dimension - 1).choose (C.dimension - 1)
      rw [show b + C.dimension - 1 = C.dimension + b - 1 by omega,
        ← Nat.choose_symm (n := C.dimension + b - 1) (k := b) (by omega)]
      congr 1
      omega
  · rw [ite_eq_right ht]
    have hne : t ≠ C.baseDegree := by omega
    by_cases hi : C.dimension = 0 <;> simp [hi, ht, hne]


private abbrev Graded (P : Submodule K (MvPolynomial (Fin n) K)) :=
  ∀ t, P.map (homogeneousComponent t) ≤ P

private theorem map_component_eq (P : Submodule K (MvPolynomial (Fin n) K))
    (hP : Graded P) (t : ℕ) :
    P.map (homogeneousComponent t) = P ⊓ homogeneousSubmodule (Fin n) K t := by
  apply le_antisymm
  · refine le_inf (hP t) ?_
    rintro _ ⟨q, _, rfl⟩
    exact homogeneousComponent_mem _ _
  · rintro p ⟨hp, hh⟩
    exact ⟨p, hp, homogeneousComponent_eq_self hh⟩

private theorem cone_graded (C : Cone K n) : Graded C.submodule := by
  intro t _ hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact GEO02_D03_A07_Cones.submodule_graded C hq t

private theorem decomposition_graded {C : ι → Cone K n}
    {W : Submodule K (MvPolynomial (Fin n) K)} (h : IsConeDecomposition C W) :
    Graded W := by
  intro t
  rw [← h.2, Submodule.map_iSup]
  exact iSup_mono (fun j => cone_graded (C j) t)

private theorem graded_sup {P Q : Submodule K (MvPolynomial (Fin n) K)}
    (hP : Graded P) (hQ : Graded Q) : Graded (P ⊔ Q) := by
  intro t
  rw [Submodule.map_sup]
  exact sup_le_sup (hP t) (hQ t)

private local instance homogeneous_finite {σ : Type*} [Finite σ] (t : ℕ) :
    Module.Finite K (homogeneousSubmodule σ K t) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg σ K t)

theorem decomposition_hilbert : decompositionHilbert := by
  classical
  intro K _ n ι _ C W h t
  let P := fun j => (C j).submodule ⊓ homogeneousSubmodule (Fin n) K t
  have hP : iSupIndep P := h.1.mono (fun _ => inf_le_left)
  have hsum : (⨆ j, P j) = W ⊓ homogeneousSubmodule (Fin n) K t := by
    simp only [P, ← map_component_eq _ (cone_graded _) t, ← Submodule.map_iSup, h.2,
      map_component_eq W (decomposition_graded h) t]
  have hrange := Submodule.iSup_eq_range_dfinsupp_lsum P
  let L := LinearEquiv.ofInjective _ hP.dfinsupp_lsum_injective
  have hdim := L.finrank_eq
  rw [← hrange, hsum] at hdim
  unfold hilbert
  rw [← hdim]
  change Module.finrank K (DirectSum ι (fun j => P j)) = _
  rw [Module.finrank_directSum]
  exact Finset.sum_congr rfl (fun j _ => cone_hilbert (C j) t)

private theorem hilbert_sup {P Q : Submodule K (MvPolynomial (Fin n) K)}
    (hP : Graded P) (hQ : Graded Q) (hd : Disjoint P Q) (t : ℕ) :
    hilbert (P ⊔ Q) t = hilbert P t + hilbert Q t := by
  unfold hilbert
  rw [← map_component_eq _ (graded_sup hP hQ), Submodule.map_sup,
    map_component_eq P hP, map_component_eq Q hQ]
  have hd' : Disjoint (P ⊓ homogeneousSubmodule (Fin n) K t)
      (Q ⊓ homogeneousSubmodule (Fin n) K t) := hd.mono inf_le_left inf_le_left
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (P ⊓ homogeneousSubmodule (Fin n) K t) (Q ⊓ homogeneousSubmodule (Fin n) K t)
  have hz : Module.finrank K
      ((P ⊓ homogeneousSubmodule (Fin n) K t) ⊓ (Q ⊓ homogeneousSubmodule (Fin n) K t) :
        Submodule K _) = 0 := by rw [hd'.eq_bot, finrank_bot]
  rw [hz, add_zero] at hdim
  exact hdim

private def fullCone (f : MvPolynomial (Fin n) K) (hf : f ≠ 0) (h : f.IsHomogeneous e) :
    Cone K n where
  base := f
  freeVars := Finset.univ
  base_ne_zero := hf
  base_homogeneous := by rwa [h.totalDegree hf]

private theorem fullCone_submodule (f : MvPolynomial (Fin n) K) (hf : f ≠ 0)
    (h : f.IsHomogeneous e) : (fullCone f hf h).submodule = principal f := by
  classical
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨rename Subtype.val q, rfl⟩
  · rintro ⟨q, rfl⟩
    let incl : Fin n → (fullCone f hf h).freeVars := fun i => ⟨i, Finset.mem_univ _⟩
    refine ⟨rename incl q, ?_⟩
    change f * rename Subtype.val (rename incl q) = f * q
    rw [rename_rename]
    change f * rename id q = f * q
    simp [rename_id]

private theorem splitting_hilbert {f : MvPolynomial (Fin n) K}
    {W V : Submodule K (MvPolynomial (Fin n) K)} {A : ι → Cone K n} {B : κ → Cone K n}
    (h : ExactSplitting f e W V A B) (hn : 0 < n) {t : ℕ} (ht : e ≤ t) :
    hilbert W t + hilbert V t + (t - e + n - 1).choose (n - 1) =
      (t + n - 1).choose (n - 1) := by
  let C := fullCone f h.nonzero h.homogeneous
  have hg : Graded (principal f) := fullCone_submodule f h.nonzero h.homogeneous ▸ cone_graded C
  have hW := decomposition_graded h.decomposeW
  have hV := decomposition_graded h.decomposeV
  have heq := hilbert_sup hg (graded_sup hW hV) h.disjointPrincipal t
  rw [h.spans, hilbert_sup hW hV h.disjointWV] at heq
  have hp := cone_hilbert C t
  have hb : C.baseDegree = e := h.homogeneous.totalDegree h.nonzero
  have hd : C.dimension = n := by simp [C, fullCone, Cone.dimension]
  rw [fullCone_submodule f h.nonzero h.homogeneous, hb, hd] at hp
  rw [coneCount, ite_eq_right (Nat.ne_of_gt hn), ite_eq_left ht] at hp
  rw [hp] at heq
  have htop : hilbert (⊤ : Submodule K (MvPolynomial (Fin n) K)) t =
      (t + n - 1).choose (n - 1) := by
    unfold hilbert
    rw [top_inf_eq, homogeneous_finrank, Fintype.card_fin]
    rw [show n + t - 1 = t + n - 1 by omega,
      ← Nat.choose_symm (n := t + n - 1) (k := t) (by omega)]
    congr 1
    omega
  omega


private noncomputable def shiftedChoose (u k : ℕ) : ℚ[X] :=
  Ring.choose (Polynomial.X - (u : ℚ[X]) + (k : ℚ[X])) k

private theorem shiftedChoose_succ (u k : ℕ) :
    shiftedChoose u (k + 1) = shiftedChoose u k + endpointTerm u (k + 1) := by
  unfold shiftedChoose endpointTerm
  push_cast
  rw [← add_assoc _ (k : ℚ[X]) 1, Ring.choose_succ_succ, add_sub_cancel_right]

private theorem shiftedChoose_sub_succ (u k : ℕ) :
    shiftedChoose u (k + 1) - shiftedChoose (u + 1) (k + 1) = shiftedChoose u k := by
  have he : endpointTerm u (k + 1) = shiftedChoose (u + 1) (k + 1) := by
    unfold endpointTerm shiftedChoose
    congr 1
    push_cast
    ring
  rw [← he, shiftedChoose_succ, add_sub_cancel_right]

private theorem sum_differences {R : Type*} [AddCommGroup R] (F : ℕ → R)
    {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (F (i + 1) - F i) = F b - F a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih]
    abel

private theorem conePolynomial_sum {C : ι → Cone K n} {s : ℕ}
    (hs : IsStandard s C) (he : IsExact C) :
    conePolynomial C =
      ∑ i ∈ Finset.Icc 1 n, ∑ u ∈ Finset.Ico (endpoint s C (i + 1)) (endpoint s C i),
        shiftedChoose u (i - 1) := by
  classical
  unfold conePolynomial
  let F := fun j : ι => Ring.choose
    (Polynomial.X - ((C j).baseDegree : ℚ[X]) + ((C j).dimension : ℚ[X]) - 1)
    ((C j).dimension - 1)
  have hd (j : ι) : (C j).dimension ≤ n := by
    simpa [Cone.dimension] using (C j).freeVars.card_le_univ
  have hmaps : ∀ j ∈ Finset.univ.filter (fun j => 0 < (C j).dimension),
      (C j).dimension ∈ Finset.Icc 1 n := by
    intro j hj
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, hd j⟩
  change (∑ j ∈ _, F j) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  apply Finset.sum_congr rfl
  intro i hi
  have hip : 0 < i := (Finset.mem_Icc.mp hi).1
  refine Finset.sum_bij (fun j _ => (C j).baseDegree) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Ico.mpr ((GEO02_D03_A07_Separate.dimension_degrees
      s C i _ hs he hip).mp ⟨j, hj', rfl⟩)
  · intro j hj k hk hjk
    exact he j k (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2 hjk
  · intro u hu
    obtain ⟨j, hdj, huj⟩ := (GEO02_D03_A07_Separate.dimension_degrees s C i u hs he hip).mpr
      (Finset.mem_Ico.mp hu)
    exact ⟨j, by simp [hdj, hip], huj⟩
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    unfold F shiftedChoose
    rw [hj']
    congr 1
    push_cast [Nat.cast_sub hip]
    ring

theorem cone_polynomial_formula : conePolynomialFormula := by
  classical
  intro K _ n s ι _ C hs he
  let a := endpoint s C
  let F := fun i => shiftedChoose (a i) (i - 1)
  have hsum (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
      (∑ u ∈ Finset.Ico (a (i + 1)) (a i), shiftedChoose u (i - 1)) =
        F (i + 1) - F i - endpointTerm (a i) i := by
    have hp : 0 < i := (Finset.mem_Icc.mp hi).1
    have hs' : i - 1 + 1 = i := Nat.sub_add_cancel hp
    have ha := GEO02_D03_A07_Separate.endpoint_antitone s C i (i + 1) hs hp (Nat.le_succ _)
    calc
      _ = ∑ u ∈ Finset.Ico (a (i + 1)) (a i),
          -(shiftedChoose (u + 1) i - shiftedChoose u i) := by
            apply Finset.sum_congr rfl
            intro u _
            rw [← shiftedChoose_sub_succ, hs', neg_sub]
      _ = shiftedChoose (a (i + 1)) i - shiftedChoose (a i) i := by
        rw [Finset.sum_neg_distrib, sum_differences (fun u => shiftedChoose u i) (a := a (i + 1)) (b := a i) ha, neg_sub]
      _ = _ := by
        dsimp [F]
        have hB := shiftedChoose_succ (a i) (i - 1)
        rw [hs'] at hB
        rw [hB]
        abel
  rw [conePolynomial_sum hs he, Finset.sum_congr rfl hsum, Finset.sum_sub_distrib]
  change (∑ i ∈ Finset.Icc 1 n, (F (i + 1) - F i)) - _ = _
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_differences F (a := 1) (b := n + 1) (by omega)]
  simp [F, a, GEO02_D03_A07_Cones.endpoint_last, shiftedChoose, Finset.Ico_add_one_right_eq_Icc]


private theorem eval_shiftedChoose (u k t : ℕ) (ht : u ≤ t) :
    (shiftedChoose u k).eval (t : ℚ) = ((t - u + k).choose k : ℚ) := by
  unfold shiftedChoose
  change Polynomial.evalRingHom (t : ℚ) (Ring.choose _ _) = _
  rw [Ring.map_choose]
  simp only [map_add, map_sub, map_natCast]
  change Ring.choose (Polynomial.X.eval (t : ℚ) - (u : ℚ) + (k : ℚ)) k = _
  rw [Polynomial.eval_X, ← Nat.cast_sub ht, ← Nat.cast_add, Ring.choose_natCast]

private theorem positive_cone_below_endpoint {C : ι → Cone K n} {s : ℕ}
    (hs : IsStandard s C) (he : IsExact C) {j : ι} (hj : 0 < (C j).dimension) :
    (C j).baseDegree < endpoint s C 1 := by
  have h := (GEO02_D03_A07_Separate.dimension_degrees s C _ _ hs he hj).mp ⟨j, rfl, rfl⟩
  exact h.2.trans_le (GEO02_D03_A07_Separate.endpoint_antitone s C 1 _ hs (by decide) hj)

private theorem hilbert_eq_eval_add_singletons {C : ι → Cone K n} {s : ℕ}
    {W : Submodule K (MvPolynomial (Fin n) K)} (hd : IsConeDecomposition C W)
    (hs : IsStandard s C) (he : IsExact C) {t : ℕ} (ht : endpoint s C 1 ≤ t) :
    (hilbert W t : ℚ) = (conePolynomial C).eval (t : ℚ) +
      ((Finset.univ.filter (fun j => (C j).dimension = 0 ∧ (C j).baseDegree = t)).card : ℚ) := by
  classical
  rw [decomposition_hilbert hd]
  unfold conePolynomial
  push_cast
  rw [Polynomial.eval_finsetSum]
  let pos := Finset.univ.filter (fun j => 0 < (C j).dimension)
  let z := Finset.univ.filter (fun j => (C j).dimension = 0 ∧ (C j).baseDegree = t)
  let F := fun j => (coneCount (C j).dimension (C j).baseDegree t : ℚ)
  have hadd : ∑ j, F j = ∑ j ∈ pos, F j + ∑ j ∈ z, (1 : ℚ) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hp : 0 < (C j).dimension
    · simp [hp, Nat.ne_of_gt hp]
    · have hz : (C j).dimension = 0 := by omega
      simp [F, coneCount, hz, eq_comm]
  change ∑ j, F j = _ + (z.card : ℚ)
  rw [hadd, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hp : 0 < (C j).dimension := (Finset.mem_filter.mp hj).2
  have hu := (positive_cone_below_endpoint hs he hp).le.trans ht
  have hpoly : Ring.choose
      (Polynomial.X - ((C j).baseDegree : ℚ[X]) + ((C j).dimension : ℚ[X]) - 1)
      ((C j).dimension - 1) = shiftedChoose (C j).baseDegree ((C j).dimension - 1) := by
    unfold shiftedChoose
    congr 1
    push_cast [Nat.cast_sub hp]
    ring
  rw [hpoly, eval_shiftedChoose _ _ _ hu]
  simp only [F, coneCount, ite_eq_right (Nat.ne_of_gt hp), ite_eq_left hu]
  congr 2
  omega

private theorem polynomial_of_splitting {f : MvPolynomial (Fin n) K}
    {W V : Submodule K (MvPolynomial (Fin n) K)} {A : ι → Cone K n} {B : κ → Cone K n}
    (h : ExactSplitting f e W V A B) (hn : 0 < n) :
    conePolynomial A + conePolynomial B = shiftedChoose 0 (n - 1) - shiftedChoose e (n - 1) := by
  classical
  let T := max (endpoint e A 1) (endpoint 0 B 1) + e +
    (∑ j, (A j).baseDegree) + (∑ j, (B j).baseDegree) + 1
  apply Polynomial.eq_of_infinite_eval_eq
  let g : ℕ → ℚ := fun k => ((T + k : ℕ) : ℚ)
  refine (Set.infinite_range_of_injective (f := g) (fun a b hab => ?_)).mono ?_
  · exact Nat.add_left_cancel (Nat.cast_injective (R := ℚ) hab)
  · rintro _ ⟨k, rfl⟩
    let t := T + k
    have ha (j : ι) : (A j).baseDegree < t := by
      have := Finset.single_le_sum (f := fun j => (A j).baseDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      dsimp [t, T]
      omega
    have hb (j : κ) : (B j).baseDegree < t := by
      have := Finset.single_le_sum (f := fun j => (B j).baseDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      dsimp [t, T]
      omega
    have hta : endpoint e A 1 ≤ t := by dsimp [t, T]; omega
    have htb : endpoint 0 B 1 ≤ t := by dsimp [t, T]; omega
    have hte : e ≤ t := by dsimp [t, T]; omega
    have hW := hilbert_eq_eval_add_singletons h.decomposeW h.standardW h.exactW hta
    have hV := hilbert_eq_eval_add_singletons h.decomposeV h.standardV h.exactV htb
    have hCa : (Finset.univ.filter (fun j => (A j).dimension = 0 ∧ (A j).baseDegree = t)) =
        ∅ := Finset.filter_eq_empty_iff.mpr (fun j _ hj => (ha j).ne hj.2)
    have hCb : (Finset.univ.filter (fun j => (B j).dimension = 0 ∧ (B j).baseDegree = t)) =
        ∅ := Finset.filter_eq_empty_iff.mpr (fun j _ hj => (hb j).ne hj.2)
    rw [hCa, Finset.card_empty, Nat.cast_zero, add_zero] at hW
    rw [hCb, Finset.card_empty, Nat.cast_zero, add_zero] at hV
    have hdim := congrArg (fun x : ℕ => (x : ℚ)) (splitting_hilbert h hn hte)
    push_cast at hdim
    change (conePolynomial A + conePolynomial B).eval (t : ℚ) = _
    rw [Polynomial.eval_add, Polynomial.eval_sub, eval_shiftedChoose _ _ _ (Nat.zero_le _),
      eval_shiftedChoose _ _ _ hte, ← hW, ← hV, Nat.sub_zero]
    rw [show t + n - 1 = t + (n - 1) by omega,
      show t - e + n - 1 = t - e + (n - 1) by omega] at hdim
    exact eq_sub_of_add_eq hdim


private theorem sum_Icc_last {R : Type*} [AddCommMonoid R] (F : ℕ → R)
    {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.Icc 1 n, F i = F n + ∑ i ∈ Finset.Icc 1 (n - 1), F i := by
  have h : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp [Nat.not_le.mpr (show n - 1 < n by omega)])]

private theorem sum_endpointTerm (u m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, endpointTerm u i = shiftedChoose u m - 1 := by
  induction m with
  | zero => simp [shiftedChoose]
  | succ m ih =>
    rw [sum_Icc_last _ (Nat.succ_pos _), Nat.succ_sub_one, ih, shiftedChoose_succ]
    abel

theorem polynomial_identity : polynomialIdentity := by
  intro K _ n e ι κ _ _ f W V A B h hn
  obtain ⟨ha, hb⟩ := full_dimension_endpoints h hn
  have hp := polynomial_of_splitting h hn
  rw [cone_polynomial_formula h.standardW h.exactW,
    cone_polynomial_formula h.standardV h.exactV, sum_Icc_last _ hn, sum_Icc_last _ hn,
    ha, hb] at hp
  change (shiftedChoose e n - 1 - _) + (shiftedChoose 0 n - 1 - _) = _ at hp
  have hs : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have he := shiftedChoose_succ e (n - 1)
  have h0 := shiftedChoose_succ 0 (n - 1)
  rw [hs] at he h0
  rw [he, h0] at hp
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_endpointTerm]
  linear_combination -hp

open private start_le_endpoint from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Separate

private theorem no_singletons_at_or_above {f : MvPolynomial (Fin n) K}
    {W V : Submodule K (MvPolynomial (Fin n) K)} {A : ι → Cone K n} {B : κ → Cone K n}
    (h : ExactSplitting f e W V A B) (hn : 0 < n) {t : ℕ}
    (hta : endpoint e A 1 ≤ t) (htb : endpoint 0 B 1 ≤ t) :
    (∀ j, (A j).dimension = 0 → (A j).baseDegree ≠ t) ∧
    (∀ j, (B j).dimension = 0 → (B j).baseDegree ≠ t) := by
  classical
  have hte := (start_le_endpoint e A h.standardW (i := 1) (by decide)).trans hta
  let a := Finset.univ.filter (fun j => (A j).dimension = 0 ∧ (A j).baseDegree = t)
  let b := Finset.univ.filter (fun j => (B j).dimension = 0 ∧ (B j).baseDegree = t)
  have hW := hilbert_eq_eval_add_singletons h.decomposeW h.standardW h.exactW hta
  have hV := hilbert_eq_eval_add_singletons h.decomposeV h.standardV h.exactV htb
  have hp := congrArg (Polynomial.eval (t : ℚ)) (polynomial_of_splitting h hn)
  rw [Polynomial.eval_add, Polynomial.eval_sub, eval_shiftedChoose _ _ _ (Nat.zero_le _),
    eval_shiftedChoose _ _ _ hte, Nat.sub_zero] at hp
  have hdim := congrArg (fun x : ℕ => (x : ℚ)) (splitting_hilbert h hn hte)
  push_cast at hdim
  rw [show t + n - 1 = t + (n - 1) by omega,
    show t - e + n - 1 = t - e + (n - 1) by omega] at hdim
  rw [hW, hV] at hdim
  have heq : (a.card : ℚ) + (b.card : ℚ) = 0 := by
    dsimp [a, b]
    linear_combination hdim - hp
  have hzero : a.card + b.card = 0 := by exact_mod_cast heq
  have hza : a = ∅ := Finset.card_eq_zero.mp (by omega)
  have hzb : b = ∅ := Finset.card_eq_zero.mp (by omega)
  constructor
  · intro j hj hdeg
    have hm : j ∈ a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hdeg⟩
    simp [hza] at hm
  · intro j hj hdeg
    have hm : j ∈ b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hdeg⟩
    simp [hzb] at hm

theorem base_degree_bound : baseDegreeBound := by
  intro K _ n e ι κ _ _ f W V A B h hn
  constructor
  · intro j
    by_cases hp : 0 < (A j).dimension
    · exact (positive_cone_below_endpoint h.standardW h.exactW hp).trans_le (le_max_left _ _)
    · by_contra! hge
      obtain ⟨ha, _⟩ := no_singletons_at_or_above h hn
        ((le_max_left _ _).trans hge) ((le_max_right _ _).trans hge)
      exact ha j (by omega) rfl
  · intro j
    by_cases hp : 0 < (B j).dimension
    · exact (positive_cone_below_endpoint h.standardV h.exactV hp).trans_le (le_max_right _ _)
    · by_contra! hge
      obtain ⟨_, hb⟩ := no_singletons_at_or_above h hn
        ((le_max_left _ _).trans hge) ((le_max_right _ _).trans hge)
      exact hb j (by omega) rfl

end JointGeometry.GEO02_D03_A07_Hilbert
