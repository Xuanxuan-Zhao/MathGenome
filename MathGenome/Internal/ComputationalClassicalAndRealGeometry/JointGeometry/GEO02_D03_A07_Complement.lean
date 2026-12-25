import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Complement
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Normal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Split
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Cones
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GroebnerCones.Complement

open MvPolynomial Splitting
open JointGeometry.Groebner

universe u v w
variable {K : Type u} [Field K] {n : ℕ}
local notation "P" => MvPolynomial (Fin n) K

attribute [local instance] MvPolynomial.gradedAlgebra

open private homogeneousComponent_mul_of_homogeneous from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Cones
open private cone_span span_supported from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Split

theorem finiteGenerators : Spec.finiteGenerators := by
  classical
  intro n K _ S f hf
  let : IsNoetherianRing K := ⟨fun I => by
    rcases Ideal.eq_bot_or_top I with h | h
    · rw [h]
      exact Submodule.fg_bot
    · rw [h]
      exact ⟨{1}, by simp⟩⟩
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (Ideal.span S)
  obtain ⟨T, hTS, hT⟩ := Submodule.subset_span_finite_of_subset_span
    (show (t : Set (MvPolynomial (Fin n) K)) ⊆ Ideal.span S by rw [← ht]; exact Ideal.subset_span)
  refine ⟨T.toList, fun g hg => hTS (Finset.mem_toList.mp hg), ?_⟩
  rw [List.toFinset_cons, Finset.toList_toFinset, Finset.coe_insert]
  apply le_antisymm (Ideal.span_mono (Set.insert_subset hf hTS))
  rw [← ht]
  exact (Ideal.span_le.mpr hT).trans (Ideal.span_mono (Set.subset_insert _ _))

theorem maximumFirst : Spec.maximumFirst := by
  classical
  intro n K _ fs f hf
  exact ⟨_, List.perm_cons_erase hf⟩

private theorem mulLeft_injective {f : P} (hf : f ≠ 0) :
    Function.Injective (LinearMap.mulLeft K f) := by
  intro a b hab
  exact mul_left_cancel₀ hf hab

private noncomputable def multiplyCone (f : P) (hf : f ≠ 0)
    (hh : f.IsHomogeneous f.totalDegree) (C : Cone K n) : Cone K n where
  base := f * C.base
  freeVars := C.freeVars
  base_ne_zero := mul_ne_zero hf C.base_ne_zero
  base_homogeneous := by
    rw [totalDegree_mul_of_isDomain hf C.base_ne_zero]
    exact hh.mul C.base_homogeneous

private theorem multiplyCone_degree {f : P} (hf : f ≠ 0)
    (hh : f.IsHomogeneous f.totalDegree) (C : Cone K n) :
    (multiplyCone f hf hh C).baseDegree = f.totalDegree + C.baseDegree :=
  totalDegree_mul_of_isDomain hf C.base_ne_zero

private theorem multiplyCone_submodule {f : P} (hf : f ≠ 0)
    (hh : f.IsHomogeneous f.totalDegree) (C : Cone K n) :
    (multiplyCone f hf hh C).submodule = C.submodule.map (LinearMap.mulLeft K f) := by
  simp only [Cone.submodule, ← LinearMap.range_comp]
  apply congrArg LinearMap.range
  apply LinearMap.ext
  intro p
  change (f * C.base) * C.includeVariables p = f * (C.base * C.includeVariables p)
  exact mul_assoc _ _ _

private theorem multiplyDecomposition {ι : Type w} [Fintype ι]
    {C : ι → Cone K n} {V : Submodule K P} (hC : IsConeDecomposition C V)
    {f : P} (hf : f ≠ 0) (hh : f.IsHomogeneous f.totalDegree) :
    IsConeDecomposition (fun i => multiplyCone f hf hh (C i))
      (V.map (LinearMap.mulLeft K f)) := by
  unfold IsConeDecomposition
  simp only [multiplyCone_submodule, ← Submodule.map_iSup]
  exact ⟨LinearMap.iSupIndep_map _ (mulLeft_injective hf) hC.1, congrArg _ hC.2⟩

private theorem multiplyStandard {ι : Type w} {C : ι → Cone K n} {s : ℕ}
    (hC : IsStandard s C) {f : P} (hf : f ≠ 0) (hh : f.IsHomogeneous f.totalDegree) :
    IsStandard (f.totalDegree + s) (fun i => multiplyCone f hf hh (C i)) := by
  intro j hj
  change 0 < (C j).dimension at hj
  obtain ⟨hs, hw⟩ := hC j hj
  rw [multiplyCone_degree]
  refine ⟨Nat.add_le_add_left hs _, fun d hd htop => ?_⟩
  obtain ⟨i, hi, hid⟩ := hw (d - f.totalDegree) (by omega) (by omega)
  refine ⟨i, ?_, hid⟩
  rw [multiplyCone_degree, hi]
  omega

private theorem graded_of_decomposition {ι : Type w} [Fintype ι]
    {C : ι → Cone K n} {W : Submodule K P} (hC : IsConeDecomposition C W)
    {p : P} (hp : p ∈ W) (d : ℕ) : homogeneousComponent d p ∈ W := by
  have hle (i : ι) : (C i).submodule ≤ W :=
    hC.2 ▸ le_iSup (fun j => (C j).submodule) i
  rw [← hC.2] at hp
  refine Submodule.iSup_induction _ (motive := fun a => homogeneousComponent d a ∈ W) hp ?_ ?_ ?_
  · intro i a ha
    exact hle i (GEO02_D03_A07_Cones.submodule_graded (C i) ha d)
  · simp
  · intro a b ha hb
    simpa only [map_add] using W.add_mem ha hb

private theorem exists_normal_cones (m : MonomialOrder.{0,v} (Fin n)) (I : Ideal P) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → Cone K n),
      IsConeDecomposition C (standardMonomialSpan m I) ∧ IsStandard 0 C := by
  classical
  let c : Cell n := ⟨0, Finset.univ⟩
  let J := initialIdeal m I
  have hJ : ∃ S : Set (Exponent n), J = Ideal.span ((fun a => monomial a (1 : K)) '' S) := by
    refine ⟨{a | ∃ p ∈ I, p ≠ 0 ∧ m.degree p = a}, ?_⟩
    change Ideal.span _ = Ideal.span _
    congr 1
    ext x
    exact ⟨fun ⟨p, hp, hn, hx⟩ => ⟨m.degree p, ⟨p, hp, hn, rfl⟩, hx.symm⟩,
      fun ⟨a, ⟨p, hp, hn, hpa⟩, hx⟩ => ⟨p, hp, hn, by subst a; exact hx.symm⟩⟩
  obtain ⟨F, Q, R, hg, ht⟩ := Splitting.splitMonomialIdeal J hJ c
  obtain ⟨_, _, hQ, _, hs⟩ := Splitting.partition hg ht
  have hN : NormalPart J c = {a | monomial a (1 : K) ∉ J} := by
    ext a
    exact ⟨fun h => h.2, fun h => ⟨⟨a, Finset.subset_univ _, (zero_add _).symm⟩, h⟩⟩
  rw [hN] at hQ
  exact ⟨Q, inferInstance, fun q => q.val.toCone K, hQ, by simpa [c] using hs⟩

theorem colonComplement : Spec.colonComplement := by
  intro n K _ m I f hI hf hh
  let J := I.colon ({f} : Set (MvPolynomial (Fin n) K))
  let V := standardMonomialSpan m J
  let L := LinearMap.mulLeft K f
  let W := V.map L
  change J.IsHomogeneous _ ∧ Disjoint (I.restrictScalars K) W ∧ _ ⊔ W = _ ∧
    (∀ p ∈ W, ∀ d, homogeneousComponent d p ∈ W) ∧ (J = ⊤ → W = ⊥) ∧ _
  have hmem {r} : r ∈ J ↔ f * r ∈ I := by
    rw [show J = I.colon {f} by rfl, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  have hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) K) := by
    intro d r hr
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    apply hmem.mpr
    have h := homogeneousComponent_mem_of_mem hI (hmem.mp hr) (f.totalDegree + d)
    simpa [homogeneousComponent_mul_of_homogeneous hh] using h
  obtain ⟨hcomp, _⟩ := standardMonomialSpanGradedComplement m J hJ
  have hdis : Disjoint (I.restrictScalars K) W := by
    rw [Submodule.disjoint_def]
    rintro _ hp ⟨r, hrV, rfl⟩
    have hrJ : r ∈ J.restrictScalars K := hmem.mpr hp
    have hr0 := (Submodule.disjoint_def.mp hcomp.disjoint) r hrJ hrV
    simp [hr0]
  have heq : I.restrictScalars K ⊔ W = (I ⊔ Ideal.span {f}).restrictScalars K := by
    rw [Submodule.restrictScalars_sup]
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      intro p hp
      obtain ⟨r, _, rfl⟩ := Submodule.mem_map.mp hp
      apply Submodule.mem_sup_right
      exact Ideal.mem_span_singleton'.mpr ⟨r, mul_comm _ _⟩
    · refine sup_le le_sup_left ?_
      intro p hp
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hp
      have hr' : r ∈ J.restrictScalars K ⊔ V := by rw [hcomp.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hr'
      apply Submodule.mem_sup.mpr
      refine ⟨f * a, hmem.mp ha, f * b, ⟨b, hb, rfl⟩, ?_⟩
      rw [← mul_add, he, mul_comm, hr]
  obtain ⟨ι, hι, C, hC, hs⟩ := exists_normal_cones m J
  have hD := multiplyDecomposition hC hf hh
  refine ⟨hJ, hdis, heq, fun _ hp d => graded_of_decomposition hD hp d, ?_, ?_⟩
  · intro htop
    apply bot_unique
    rintro _ ⟨r, hrV, rfl⟩
    have hrJ : r ∈ J.restrictScalars K := by change r ∈ J; simp [htop]
    have hr0 := (Submodule.disjoint_def.mp hcomp.disjoint) r hrJ hrV
    simp [hr0]
  · exact ⟨ι, hι, _, hD, by simpa using multiplyStandard hs hf hh⟩


private theorem refineDecomposition {ι : Type w} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {C : ι → Cone K n} {W : Submodule K P}
    (hC : IsConeDecomposition C W) (D : ∀ i, κ i → Cone K n)
    (hD : ∀ i, IsConeDecomposition (D i) (C i).submodule) :
    IsConeDecomposition (fun i : Sigma κ => D i.1 i.2) W := by
  constructor
  · intro a
    let A := (D a.1 a.2).submodule
    let B := ⨆ (b : κ a.1) (_ : b ≠ a.2), (D a.1 b).submodule
    let E := ⨆ (i : ι) (_ : i ≠ a.1), (C i).submodule
    have hAB : Disjoint A B := (hD a.1).1 a.2
    -- The rest of this fiber and the other fibers account for all remaining cones.
    have hABE : Disjoint (A ⊔ B) E := by
      change Disjoint ((D a.1 a.2).submodule ⊔ _) E
      rw [← iSup_split_single (fun i => (D a.1 i).submodule) a.2, (hD a.1).2]
      exact hC.1 a.1
    apply (hAB.disjoint_sup_right_of_disjoint_sup_left hABE).mono_right
    refine iSup₂_le fun b hb => ?_
    rcases b with ⟨i, j⟩
    by_cases hi : i = a.1
    · subst i
      have hj : j ≠ a.2 := fun he => hb (by cases a; subst j; rfl)
      exact (le_iSup_of_le j (le_iSup (fun _ : j ≠ a.2 => (D a.1 j).submodule) hj)).trans le_sup_left
    · have hle : (D i j).submodule ≤ (C i).submodule :=
        (le_iSup (fun k => (D i k).submodule) j).trans (le_of_eq (hD i).2)
      exact hle.trans ((le_iSup_of_le i
        (le_iSup (fun _ : i ≠ a.1 => (C i).submodule) hi)).trans le_sup_right)
  · rw [iSup_sigma]
    simpa only [(hD _).2] using hC.2

/-- The constant monomial and the cells classified by their least occurring variable. -/
private noncomputable def leastCell (U : Finset (Fin n)) : Option (↥U) → Cell n
  | none => ⟨0, ∅⟩
  | some x => ⟨unit x, U.filter (fun y => x.val ≤ y)⟩

private theorem leastCell_none (U : Finset (Fin n)) (a : Exponent n) :
    (leastCell U none).Contains a ↔ a = 0 := by
  constructor
  · rintro ⟨b, hb, hab⟩
    have h : b = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hb)
    simpa [leastCell, h] using hab
  · rintro rfl
    exact ⟨0, by simp [leastCell], by simp [leastCell]⟩

private theorem leastCell_some (U : Finset (Fin n)) (x : ↥U) (a : Exponent n) :
    (leastCell U (some x)).Contains a ↔
      a.support ⊆ U ∧ x.val ∈ a.support ∧ ∀ y ∈ a.support, x.val ≤ y := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hpoint (y : Fin n) (hy : y ∈ (unit x.val + b).support) : y ∈ U ∧ x.val ≤ y := by
      rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy | hy
      · have he : y = x.val := by simpa [unit] using hy
        subst y
        exact ⟨x.property, le_rfl⟩
      · exact Finset.mem_filter.mp (hb hy)
    refine ⟨fun _ hy => (hpoint _ hy).1, ?_, fun y hy => (hpoint y hy).2⟩
    simp [Finsupp.mem_support_iff, leastCell, unit]
  · rintro ⟨hU, hx, hmin⟩
    have hu : unit x.val ≤ a :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
    refine ⟨a - unit x.val, ?_, ?_⟩
    · intro y hy
      have hya := Finsupp.support_tsub hy
      exact Finset.mem_filter.mpr ⟨hU hya, hmin y hya⟩
    · change a = unit x.val + (a - unit x.val)
      rw [add_comm, tsub_add_cancel_of_le hu]

private theorem leastCell_cover (U : Finset (Fin n)) (a : Exponent n) :
    (∃ i, (leastCell U i).Contains a) ↔ (Cell.mk 0 U).Contains a := by
  have hc : (Cell.mk 0 U).Contains a ↔ a.support ⊆ U := by
    simp [Cell.Contains]
  rw [hc]
  constructor
  · rintro ⟨_ | x, hi⟩
    · rw [leastCell_none] at hi
      simp [hi]
    · exact ((leastCell_some U x a).mp hi).1
  · intro ha
    by_cases h0 : a = 0
    · exact ⟨none, (leastCell_none U a).mpr h0⟩
    · have hn : a.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun he => h0 (Finsupp.support_eq_empty.mp he))
      let x := a.support.min' hn
      have hx := Finset.min'_mem a.support hn
      exact ⟨some ⟨x, ha hx⟩, (leastCell_some U _ a).mpr
        ⟨ha, hx, fun y hy => Finset.min'_le _ y hy⟩⟩

private theorem leastCell_unique (U : Finset (Fin n)) (a : Exponent n)
    (i j : Option (↥U)) (hi : (leastCell U i).Contains a) (hj : (leastCell U j).Contains a) :
    i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some y =>
      rw [leastCell_none] at hi
      have h := ((leastCell_some U y a).mp hj).2.1
      simp [hi] at h
  | some x =>
    cases j with
    | none =>
      rw [leastCell_none] at hj
      have h := ((leastCell_some U x a).mp hi).2.1
      simp [hj] at h
    | some y =>
      obtain ⟨_, hx, hl⟩ := (leastCell_some U x a).mp hi
      obtain ⟨_, hy, hr⟩ := (leastCell_some U y a).mp hj
      exact congrArg some (Subtype.ext (le_antisymm (hl _ hy) (hr _ hx)))

private theorem leastCell_decomposition (U : Finset (Fin n)) :
    IsConeDecomposition (fun i => (leastCell U i).toCone K) ((Cell.mk 0 U).toCone K).submodule := by
  let A (i : Option (↥U)) := {a | (leastCell U i).Contains a}
  let e : (Exponent n →₀ K) ≃ₗ[K] P := (AddMonoidAlgebra.coeffLinearEquiv K).symm
  have hs (i) : ((leastCell U i).toCone K).submodule =
      (Finsupp.supported K K (A i)).map e.toLinearMap :=
    (cone_span _).trans (span_supported _)
  constructor
  · simp only [hs]
    apply LinearMap.iSupIndep_map e.toLinearMap e.injective
    intro i
    rw [← iSup_subtype (p := fun j => j ≠ i)
      (f := fun j => Finsupp.supported K K (A j.val)), ← Finsupp.supported_iUnion]
    apply Finsupp.disjoint_supported_supported
    rw [Set.disjoint_left]
    intro a hi ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
    exact j.property (leastCell_unique U a j.val i hj hi)
  · simp only [hs, ← Submodule.map_iSup, ← Finsupp.supported_iUnion, cone_span, span_supported]
    congr 2
    ext a
    exact (Set.mem_iUnion).trans (leastCell_cover U a)

private noncomputable def splitCone (C : Cone K n) (i : Option (↥C.freeVars)) : Cone K n :=
  multiplyCone C.base C.base_ne_zero C.base_homogeneous ((leastCell C.freeVars i).toCone K)

private theorem splitCone_decomposition (C : Cone K n) :
    IsConeDecomposition (splitCone C) C.submodule := by
  have h := multiplyDecomposition (leastCell_decomposition (K := K) C.freeVars)
    C.base_ne_zero C.base_homogeneous
  have he : multiplyCone C.base C.base_ne_zero C.base_homogeneous
      ((Cell.mk 0 C.freeVars).toCone K) = C := by
    cases C
    simp [multiplyCone, Cell.toCone, MvPolynomial.monomial_zero']
  rw [← multiplyCone_submodule C.base_ne_zero C.base_homogeneous, he] at h
  exact h

private theorem splitCone_some_degree (C : Cone K n) (x : ↥C.freeVars) :
    (splitCone C (some x)).baseDegree = C.baseDegree + 1 := by
  rw [splitCone, multiplyCone_degree]
  simp [leastCell, Cone.baseDegree, Cell.toCone, totalDegree_monomial, unit]

private theorem splitCone_none_dim (C : Cone K n) : (splitCone C none).dimension = 0 := by
  simp [splitCone, multiplyCone, leastCell, Cell.toCone, Cone.dimension]

set_option maxHeartbeats 800000 in
theorem raiseStart : Spec.raiseStart := by
  classical
  intro n K _ ι _ s C W hC hs
  let cut (j : ι) := (C j).baseDegree = s ∧ 0 < (C j).dimension
  let κ (j : ι) := if cut j then Option (↥(C j).freeVars) else PUnit
  let D (j : ι) (i : κ j) : Cone K n :=
    if hj : cut j then splitCone (C j) (cast (by simp [κ, hj]) i) else C j
  have dcut (j : ι) (hj : cut j) (i : Option (↥(C j).freeVars)) :
      D j (cast (by simp [κ, hj]) i) = splitCone (C j) i := by simp [D, κ, hj]
  have dkeep (j : ι) (hj : ¬ cut j) (i : PUnit) :
      D j (cast (by simp [κ, hj]) i) = C j := by simp [D, κ, hj]
  have cinj (j : ι) (hj : cut j) :
      Function.Surjective (cast (by simp [κ, hj]) : Option (↥(C j).freeVars) → κ j) :=
    Equiv.cast (by simp [κ, hj]) |>.surjective
  have ksurj (j : ι) (hj : ¬ cut j) :
      Function.Surjective (cast (by simp [κ, hj]) : PUnit → κ j) :=
    Equiv.cast (by simp [κ, hj]) |>.surjective
  let (j : ι) : Fintype (κ j) := by unfold κ; split <;> infer_instance
  have hD (j : ι) : IsConeDecomposition (D j) (C j).submodule := by
    by_cases hj : cut j
    · let e : Option (↥(C j).freeVars) ≃ κ j := Equiv.cast (by simp [κ, hj])
      have hE (i) : D j (e i) = splitCone (C j) i := dcut j hj i
      constructor
      · have h := (splitCone_decomposition (C j)).1.comp e.symm.injective
        simpa [Function.comp_def, ← hE] using h
      · have he : (⨆ i, (D j i).submodule) = ⨆ i, (splitCone (C j) i).submodule :=
          (e.iSup_congr (fun i => congrArg Cone.submodule (hE i))).symm
        rw [he]
        exact (splitCone_decomposition (C j)).2
    · let e : PUnit ≃ κ j := Equiv.cast (by simp [κ, hj])
      have hE (i : κ j) : D j i = C j := by
        obtain ⟨a, rfl⟩ := ksurj j hj i
        exact dkeep j hj a
      let : Unique (κ j) := e.symm.unique
      exact ⟨iSupIndep_subsingleton _, by simp [hE]⟩
  refine ⟨Sigma κ, inferInstance, fun i => D i.1 i.2, refineDecomposition hC D hD, ?_⟩
  rintro ⟨j, i⟩ hi
  change 0 < (D j i).dimension at hi
  change s + 1 ≤ (D j i).baseDegree ∧
    ∀ d, s + 1 ≤ d → d ≤ (D j i).baseDegree →
      ∃ k : Sigma κ, (D k.1 k.2).baseDegree = d ∧ (D j i).dimension ≤ (D k.1 k.2).dimension
  by_cases hj : cut j
  · obtain ⟨a, rfl⟩ := cinj j hj i
    rw [dcut j hj a] at hi ⊢
    cases a with
    | none => simp [splitCone_none_dim] at hi
    | some x =>
      have he : (splitCone (C j) (some x)).baseDegree = s + 1 :=
        (splitCone_some_degree _ _).trans (congrArg (· + 1) hj.1)
      refine ⟨he.ge, fun d hd hd' => ⟨⟨j, cast (by simp [κ, hj]) (some x)⟩, ?_, ?_⟩⟩
      · rw [dcut j hj, he]
        omega
      · rw [dcut j hj]
  · obtain ⟨a, rfl⟩ := ksurj j hj i
    rw [dkeep j hj a] at hi ⊢
    obtain ⟨hlo, hw⟩ := hs j hi
    have hne : (C j).baseDegree ≠ s := fun he => hj ⟨he, hi⟩
    refine ⟨by omega, fun d hd hd' => ?_⟩
    obtain ⟨k, hk, hdim⟩ := hw d (by omega) hd'
    have hk' : ¬ cut k := fun h => by have := h.1; omega
    refine ⟨⟨k, cast (by simp [κ, hk']) PUnit.unit⟩, ?_, ?_⟩ <;>
      rw [dkeep k hk']
    · exact hk
    · exact hdim


private theorem raiseStartTo {ι : Type} [Fintype ι] {s e : ℕ} (hse : s ≤ e)
    {C : ι → Cone K n} {W : Submodule K P}
    (hC : IsConeDecomposition C W) (hs : IsStandard s C) :
    ∃ (κ : Type) (_ : Fintype κ) (D : κ → Cone K n),
      IsConeDecomposition D W ∧ IsStandard e D := by
  induction e, hse using Nat.le_induction with
  | base => exact ⟨ι, inferInstance, C, hC, hs⟩
  | succ t ht ih =>
    obtain ⟨κ, hκ, D, hD, hd⟩ := ih
    exact raiseStart t D W hD hd

private theorem sumDecomposition {ι κ : Type} [Fintype ι] [Fintype κ]
    {C : ι → Cone K n} {D : κ → Cone K n} {W U : Submodule K P}
    (hC : IsConeDecomposition C W) (hD : IsConeDecomposition D U)
    (hWU : Disjoint W U) :
    IsConeDecomposition (Sum.elim C D) (W ⊔ U) := by
  have hleft (i : ι) : (C i).submodule ≤ W :=
    hC.2 ▸ le_iSup (fun j => (C j).submodule) i
  have hright (j : κ) : (D j).submodule ≤ U :=
    hD.2 ▸ le_iSup (fun j => (D j).submodule) j
  constructor
  · intro a
    cases a with
    | inl i =>
      have h := (hC.1 i).disjoint_sup_right_of_disjoint_sup_left
        (show Disjoint ((C i).submodule ⊔ ⨆ (j) (_ : j ≠ i), (C j).submodule) U by
          rwa [← iSup_split_single (fun j => (C j).submodule) i, hC.2])
      apply h.mono_right
      refine iSup₂_le fun b hb => ?_
      cases b with
      | inl j =>
        exact (le_iSup_of_le j (le_iSup (fun _ : j ≠ i => (C j).submodule)
          (fun he => hb (congrArg Sum.inl he)))).trans le_sup_left
      | inr j => exact (hright j).trans le_sup_right
    | inr i =>
      have h := (hD.1 i).disjoint_sup_right_of_disjoint_sup_left
        (show Disjoint ((D i).submodule ⊔ ⨆ (j) (_ : j ≠ i), (D j).submodule) W by
          rw [← iSup_split_single (fun j => (D j).submodule) i, hD.2]
          exact hWU.symm)
      apply h.mono_right
      refine iSup₂_le fun b hb => ?_
      cases b with
      | inr j =>
        exact (le_iSup_of_le j (le_iSup (fun _ : j ≠ i => (D j).submodule)
          (fun he => hb (congrArg Sum.inr he)))).trans le_sup_left
      | inl j => exact (hleft j).trans le_sup_right
  · rw [iSup_sum]
    exact congrArg₂ (· ⊔ ·) hC.2 hD.2

private theorem sumStandard {ι κ : Type} {C : ι → Cone K n} {D : κ → Cone K n} {s : ℕ}
    (hC : IsStandard s C) (hD : IsStandard s D) : IsStandard s (Sum.elim C D) := by
  rintro (i | j) h
  · obtain ⟨hl, hw⟩ := hC i h
    refine ⟨hl, fun t ht hu => ?_⟩
    obtain ⟨k, hk, hd⟩ := hw t ht hu
    exact ⟨Sum.inl k, hk, hd⟩
  · obtain ⟨hl, hw⟩ := hD j h
    refine ⟨hl, fun t ht hu => ?_⟩
    obtain ⟨k, hk, hd⟩ := hw t ht hu
    exact ⟨Sum.inr k, hk, hd⟩

theorem idealComplement : Spec.idealComplement := by
  classical
  intro n K _ m f fs
  let I (gs : List (MvPolynomial (Fin n) K)) := Ideal.span (↑(f :: gs).toFinset : Set (MvPolynomial (Fin n) K))
  let S := (Ideal.span ({f} : Set (MvPolynomial (Fin n) K))).restrictScalars K
  change (∀ g ∈ f :: fs, _) → ∃ (W : Submodule K (MvPolynomial (Fin n) K)) (ι : Type) (_ : Fintype ι) (C : ι → Cone K n),
    Disjoint S W ∧ S ⊔ W = (I fs).restrictScalars K ∧ _ ∧
    IsConeDecomposition C W ∧ IsStandard f.totalDegree C
  induction fs using List.reverseRecOn with
  | nil =>
    intro _
    let C : Empty → Cone K n := Empty.elim
    refine ⟨⊥, Empty, inferInstance, C, disjoint_bot_right, ?_, ?_, ?_, ?_⟩
    · simp [I, S]
    · simp
    · exact ⟨fun j => j.elim, iSup_of_empty _⟩
    · exact fun j => j.elim
  | append_singleton gs g ih =>
    intro h
    have hgs : ∀ q ∈ f :: gs, q ≠ 0 ∧ q.IsHomogeneous q.totalDegree ∧
        q.totalDegree ≤ f.totalDegree := by
      intro q hq
      exact h q (by simpa only [← List.cons_append] using List.mem_append_left [g] hq)
    obtain ⟨W, ι, hι, C, hd, he, _, hC, hs⟩ := ih hgs
    obtain ⟨hg, hgh, hge⟩ := h g (by simp)
    have hI : (I gs).IsHomogeneous (homogeneousSubmodule (Fin n) K) := by
      apply Ideal.homogeneous_span
      intro q hq
      exact ⟨q.totalDegree, (hgs q (List.mem_toFinset.mp hq)).2.1⟩
    obtain ⟨_, hstep, heq, _, _, κ, hκ, D, hD, ht⟩ := colonComplement m (I gs) g hI hg hgh
    obtain ⟨ιE, hιE, E, hE, hu⟩ := raiseStartTo hge hD ht
    -- The new complement is disjoint from the entire preceding ideal.
    have hdis : Disjoint (S ⊔ W) _ := he.symm ▸ hstep
    have hsum := sumDecomposition hC hE (hdis.mono_left le_sup_right)
    refine ⟨_, ι ⊕ ιE, inferInstance, Sum.elim C E,
      hd.disjoint_sup_right_of_disjoint_sup_left hdis, ?_,
      fun _ hp d => graded_of_decomposition hsum hp d, hsum, sumStandard hs hu⟩
    rw [← sup_assoc, he, heq]
    congr 1
    rw [← Ideal.span_union]
    congr 1
    ext a
    simp
    tauto

end JointGeometry.GroebnerCones.Complement
