import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ObstructionWhenEveryClosureEmpty
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TransportFromPin
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CommonPinLinearBridges
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PropagateSingleCap
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TransportFromPin
namespace TopicsUA.CSP.ObstructionWhenEveryClosureEmpty

open UniversalAlgebra BlockClosureTreesSpec
open OperationIdentitiesSpec (signature)
open CrucialInstanceSpec (isRowCongruence)
open Strong.StepsSpec
open FailingStrongCapsSpec (Meets binaryProjection)
open PinAndCrucialTableWitnessSpec (lower)

open private blockCap_at blockCap_other blockCap_le blocks_partition nonempty_along_scope
  appendStrongStep treeCover_compatible from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees
open private TableInstance.crucial_incidenceConnected TableInstance.sameColumn_iff_rows
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CommonPinLinearBridges
open private arcConsistent_iff_support rootValues_iff orientTables rootedRanks
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
open private fromRoot fromRoot_at_root fromRoot_arcConsistent
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PropagateSingleCap
open private exists_parent_walk expandedCover_arcConsistent
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.ExpandedCover

universe u v

variable {V W : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ x, Algebra (signature n) (D x)} {z : V}
variable {I : TableInstance D} {U : ∀ x, Set (D x)} {σ : Congruence (A z)}
variable {p : W → V} {K J : TableInstance (fun x => D (p x))}

private theorem blockCap_nonempty (hne : ∀ x, (U x).Nonempty) (b : Block U σ) (x : V) :
    (blockCap U σ b x).Nonempty := by
  by_cases hx : x = z
  · subst x
    rw [blockCap_at]
    exact b.property
  · rw [blockCap_other b hx]
    exact hne x

private theorem closure_at_unused {C : ∀ x, Set (D x)} {x : V} (hx : ¬ I.Used x) :
    ArcPruningTreesSpec.arcClosure I C x = C x := by
  classical
  let L := ArcPruningTreesSpec.arcClosure I C
  have hg := arcClosure_greatest I C
  refine le_antisymm (hg.1.1 x) ?_
  let M := Function.update L x (C x)
  have hs (k : I.Index) (i : (I.table k).scope) : M i.val = L i.val :=
    Function.update_of_ne (fun (h : i.val = x) => hx ⟨k, by simpa only [← h] using i.property⟩) _ _
  have hMc : M ≤ C := by
    intro y
    by_cases h : y = x
    · subst y
      simp [M]
    · simpa [M, Function.update_of_ne h] using hg.1.1 y
  have hMa : I.ArcConsistentCapSpec M := by
    apply (arcConsistent_iff_support I M).mpr
    intro k i a ha
    obtain ⟨r, hr, hc, he⟩ := (arcConsistent_iff_support I L).mp hg.1.2 k i a (hs k i ▸ ha)
    exact ⟨r, hr, fun j => (hs k j).symm ▸ hc j, he⟩
  simpa [M] using (hg.2 ⟨hMc, hMa⟩) x

private theorem empty_root_closure (hne : ∀ x, (U x).Nonempty)
    (hU : I.ArcConsistentCapSpec U) (hsc : ∀ k : I.Index, (I.table k).scope.Nonempty)
    (hconn : I.IncidenceConnected) (b : Block U σ)
    (hbad : ¬ ∀ x, (blockClosure I U σ b x).Nonempty) :
    blockClosure I U σ b z = ∅ := by
  classical
  have hz : I.Used z := by
    by_contra hzu
    have he (k : I.Index) (i : (I.table k).scope) : blockCap U σ b i.val = U i.val :=
      blockCap_other b (fun h => hzu ⟨k, h ▸ i.property⟩)
    have hc : I.ArcConsistentCapSpec (blockCap U σ b) := by
      apply (arcConsistent_iff_support I _).mpr
      intro k i a ha
      obtain ⟨r, hr, hcap, hv⟩ := (arcConsistent_iff_support I U).mp hU k i a (he k i ▸ ha)
      exact ⟨r, hr, fun j => (he k j).symm ▸ hcap j, hv⟩
    exact hbad fun x => (blockCap_nonempty hne b x).mono
      ((arcClosure_greatest I (blockCap U σ b)).2 ⟨le_rfl, hc⟩ x)
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hroot
  apply hbad
  intro x
  by_cases hx : I.Used x
  · exact nonempty_along_scope (arcClosure_greatest I (blockCap U σ b)).1.2
      ((I.incidenceConnected_iff_usedScopeGraph_connected hsc).mp hconn ⟨z, hz⟩ ⟨x, hx⟩) hroot
  · change (ArcPruningTreesSpec.arcClosure I (blockCap U σ b) x).Nonempty
    rw [closure_at_unused hx]
    exact blockCap_nonempty hne b x

private theorem linear_of_empty_closures [Finite V] [∀ x, Finite (D x)]
    (hcompat : I.CompatibleSpec A) (hcycle : I.CycleConsistentSpec)
    (hstrong : ∀ x, isStrong (A x) () (U x)) (hU : I.ArcConsistentCapSpec U)
    (hdiv : divides () σ (U z))
    (hbad : ∀ b : Block U σ, ¬ ∀ x, (blockClosure I U σ b x).Nonempty) : linear σ := by
  classical
  by_contra hlin
  have hpc : polynomialType σ := ⟨hdiv.2.1, fun h => hlin ⟨hdiv.2.1, h⟩⟩
  let c := (hstrong z).some
  obtain ⟨a, ha⟩ : (U z).Nonempty := c.last ▸ (c.subalgebra (Fin.last c.length)).2
  obtain ⟨b, -, -⟩ := blocks_partition (σ := σ) ha
  have hstep : dividingStep () .PC σ (blockSet U σ b.val) (U z) :=
    ⟨hdiv, hpc, b.property, b.val, rfl⟩
  obtain ⟨L, hLa, hLn, hLs, hLz, _⟩ :=
    propagateSingleCap A I U z _ (.PC σ) hcompat hcycle hstrong hU
      (Or.inr (Or.inr ⟨σ, rfl⟩)) hstep
  have hle : L ≤ blockCap U σ b := by
    intro x
    by_cases hx : x = z
    · subst x
      simpa only [blockCap_at] using hLz
    · rw [blockCap_other b hx]
      exact Strong.IsStrongIn.subset (hLs x)
  exact hbad b fun x => (hLn x).mono
    ((arcClosure_greatest I (blockCap U σ b)).2 ⟨hle, hLa⟩ x)

private theorem tree_path_projects [Finite W] [∀ x, Nonempty (D x)]
    (ht : ExpandedCoverSpec.treeCover I p K) (ha : I.ArcConsistentSpec)
    (hd : K.Descendant J) (s t : W) :
    ∃ q : I.Walk (p s) (p t), ∀ a b, q.relSpec a b →
      (a, b) ∈ binaryProjection J.solutionsSpec s t := by
  classical
  let O := orientTables (rootedRanks ht.2 (.inl s))
  have hcov := treeCover_isExpandedCover ht
  obtain ⟨q, hq⟩ := exists_parent_walk (fun x => inferInstanceAs (Nonempty (D x)))
    hcov (fromRoot O t)
  refine ⟨q, fun a b hab => ?_⟩
  let C j : Set (D (p j)) := {c | (fromRoot O j).rel a c}
  have hc := fromRoot_arcConsistent O
    (expandedCover_arcConsistent (fun x => inferInstanceAs (Nonempty (D x))) hcov ha) a
  obtain ⟨r, hr, he⟩ := tree_capSubdirectSolutions K C ht.2 hc t ⟨b, hq _ _ hab⟩
  have hs := (r s).property
  change (fromRoot O s).rel a (r s).val at hs
  rw [fromRoot_at_root] at hs
  have hJK : IsExpandedCover K id J := hd.isExpandedCover
  exact ⟨fun j => (r j).val, expandedCover_lift_solution hJK _
    ((K.cap_solutions_iff C r).mp hr), Prod.ext hs.symm (congrArg Subtype.val he)⟩

private noncomputable def selectedCaps (b : Block U σ) (s : Finset W) (x : W) :
    Set (D (p x)) := by
  classical
  exact if x ∈ s then blockCap U σ b (p x) else U (p x)

private theorem last_pin [Finite W] (b : Block U σ)
    (hstart : Meets J.solutionsSpec (fun x => U (p x)))
    (hfail : ¬ Meets J.solutionsSpec (fun x => blockCap U σ b (p x))) :
    ∃ (s : Finset W) (x : W), p x = z ∧ x ∉ s ∧
      Meets J.solutionsSpec (selectedCaps (p := p) b s) ∧
      ¬ Meets J.solutionsSpec
        (lower (selectedCaps (p := p) b s) x (blockCap U σ b (p x))) := by
  classical
  let _ := Fintype.ofFinite W
  let pins : Finset W := Finset.univ.filter (fun x => p x = z)
  let bad : Finset (Finset W) :=
    pins.powerset.filter (fun s => ¬ Meets J.solutionsSpec (selectedCaps (p := p) b s))
  have hpins : pins ∈ bad := by
    simp only [bad, Finset.mem_filter, Finset.mem_powerset, subset_rfl, true_and]
    convert hfail using 2
    funext x
    by_cases hx : p x = z
    · simp [selectedCaps, pins, hx]
    · simp [selectedCaps, pins, hx, blockCap_other b hx]
  obtain ⟨s, hs, hmin⟩ := bad.exists_min_image Finset.card ⟨pins, hpins⟩
  have hs' := Finset.mem_filter.mp hs
  have hf := hs'.2
  have hne : s.Nonempty := by
    by_contra hh
    have he := Finset.not_nonempty_iff_eq_empty.mp hh
    apply hf
    rw [he]
    have hc : selectedCaps (p := p) b ∅ = fun j => U (p j) := by
      funext j
      simp [selectedCaps]
    rwa [hc]
  obtain ⟨x, hx⟩ := hne
  have hp : p x = z := (Finset.mem_filter.mp (Finset.mem_powerset.mp hs'.1 hx)).2
  refine ⟨s.erase x, x, hp, Finset.notMem_erase x s, ?_, ?_⟩
  · by_contra hf'
    have hm : s.erase x ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset x s).trans (Finset.mem_powerset.mp hs'.1)), hf'⟩
    exact (Nat.not_lt_of_ge (hmin _ hm)) (Finset.card_erase_lt_of_mem hx)
  · have he : lower (selectedCaps (p := p) b (s.erase x)) x (blockCap U σ b (p x)) =
        selectedCaps (p := p) b s := by
      funext y
      by_cases hy : y = x
      · subst y
        simp [lower, selectedCaps, hx]
      · simp [lower, selectedCaps, hy]
    rw [he]
    exact hf

section ExactCopy

variable {T : Table D} {Q : Table (fun x => D (p x))}
variable (h : ∀ j : Q.scope, p j.val ∈ T.scope)
variable (hbij : Function.Bijective (fun j : Q.scope => (⟨p j.val, h j⟩ : T.scope)))

private noncomputable def copyScope : Q.scope ≃ T.scope :=
  Equiv.ofBijective _ hbij

private noncomputable def originalRow (r : ScopeTuple (fun x => D (p x)) Q.scope) : ScopeTuple D T.scope :=
  fun i => cast (congrArg (fun j : T.scope => D j.val) ((copyScope h hbij).apply_symm_apply i))
    (r ((copyScope h hbij).symm i))

private theorem copy_originalRow (r : ScopeTuple (fun x => D (p x)) Q.scope) :
    ExpandedCoverSpec.copyRow p h (originalRow h hbij r) = r := by
  funext i
  let e := copyScope h hbij
  change cast (congrArg (fun j : T.scope => D j.val) (e.apply_symm_apply (e i)))
    (r (e.symm (e i))) = r i
  have he : e.apply_symm_apply (e i) = congrArg e (e.symm_apply_apply i) := Subsingleton.elim _ _
  rw [he]
  have aux {j k : Q.scope} (hjk : j = k) :
      cast (congrArg (fun l : T.scope => D l.val) (congrArg e hjk)) (r j) = r k := by
    cases hjk
    rfl
  exact aux (e.symm_apply_apply i)

private theorem originalRow_at (r : ScopeTuple (fun x => D (p x)) Q.scope) (i : Q.scope) :
    originalRow h hbij r (copyScope h hbij i) = r i :=
  congrFun (copy_originalRow h hbij r) i

variable (hrows : ∀ r, r ∈ T.rows ↔ ExpandedCoverSpec.copyRow p h r ∈ Q.rows)

include hrows in
private theorem originalRow_mem (r : ScopeTuple (fun x => D (p x)) Q.scope) :
    originalRow h hbij r ∈ T.rows ↔ r ∈ Q.rows := by
  rw [hrows, copy_originalRow]

include hrows in
private theorem copy_sameColumn (i : Q.scope) (a b : D (p i.val)) :
    Q.sameColumnSpec i a b ↔ T.sameColumnSpec (copyScope h hbij i) a b := by
  let e := copyScope h hbij
  refine (TableInstance.sameColumn_iff_rows Q i a b).trans
    (Iff.trans ?_ (TableInstance.sameColumn_iff_rows T (e i) a b).symm)
  constructor
  · rintro ⟨r, hr, t, ht, hra, htb, hrt⟩
    refine ⟨_, (originalRow_mem h hbij hrows r).mpr hr,
      _, (originalRow_mem h hbij hrows t).mpr ht,
      (originalRow_at h hbij r i).trans hra, (originalRow_at h hbij t i).trans htb, ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [originalRow_at, originalRow_at]
    exact hrt k (fun hk => hj (congrArg e hk))
  · rintro ⟨r, hr, t, ht, hra, htb, hrt⟩
    exact ⟨_, (hrows r).mp hr, _, (hrows t).mp ht, hra, htb,
      fun j hj => hrt (e j) (fun he => hj (e.injective he))⟩

include hbij hrows in
private theorem copy_rectangular (hr : T.Rectangular) : Q.Rectangular := by
  classical
  intro s hs a b c d ha hb hc hab hac
  let e := copyScope h hbij
  let S := s.image p
  have hS : S ⊆ T.scope := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact h ⟨y, hs hy⟩
  have hmem (i : Q.scope) : (e i).val ∈ S ↔ i.val ∈ s := by
    constructor
    · intro hi
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hi
      have hij : (⟨y, hs hy⟩ : Q.scope) = i := e.injective (Subtype.ext he)
      exact congrArg Subtype.val hij ▸ hy
    · exact fun hi => Finset.mem_image.mpr ⟨i.val, hi, rfl⟩
  apply (originalRow_mem h hbij hrows d).mp
  refine hr S hS _ _ _ _ ((originalRow_mem h hbij hrows a).mpr ha)
    ((originalRow_mem h hbij hrows b).mpr hb) ((originalRow_mem h hbij hrows c).mpr hc) ?_ ?_
  · intro j hj
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨hab', hcd'⟩ := hab i ((hmem i).mp hj)
    exact ⟨(originalRow_at h hbij a i).trans (hab'.trans (originalRow_at h hbij b i).symm),
      (originalRow_at h hbij c i).trans (hcd'.trans (originalRow_at h hbij d i).symm)⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨hac', hbd'⟩ := hac i (fun hi => hj ((hmem i).mpr hi))
    exact ⟨(originalRow_at h hbij a i).trans (hac'.trans (originalRow_at h hbij c i).symm),
      (originalRow_at h hbij b i).trans (hbd'.trans (originalRow_at h hbij d i).symm)⟩

end ExactCopy

private theorem rows_ne_univ_of_nonDummy {E : W → Type u}
    (T : Table E) (i : T.scope) (hi : ¬ T.DummySpec i) : T.rows ≠ Set.univ := by
  classical
  intro he
  apply hi
  apply (T.supports_iff_of_subset (Finset.erase_subset i.val T.scope)).mpr
  intro r
  have hr : r ∈ T.rows := he.symm ▸ Set.mem_univ r
  exact ⟨fun _ => hr, fun _ => ⟨r, hr, rfl⟩⟩

private theorem bridge_from_critical_copy [Finite W] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    (transport : TransportFromPinSpec.transportDividingPin.{u, v})
    (hstrong : ∀ x, isStrong (A x) () (U x)) (hdiv : divides () σ (U z)) (hlinear : linear σ)
    (htree : ExpandedCoverSpec.treeCover I p K) (harc : I.ArcConsistentSpec)
    (hdesc : K.Descendant J) (hJc : J.CompatibleSpec (fun x => A (p x)))
    (hJsub : J.SubdirectSolutionsSpec) (hJnorm : J.Normalized)
    (k : I.Index) (l : J.Index) (hcopy : (I.table k).ExactCopy p (J.table l))
    (hrect : (I.table k).Rectangular)
    (hirr : ∀ i : (I.table k).scope, ∃ θ : Congruence (A i.val),
      isRowCongruence (I.table k) A i θ ∧ Bridges.Spec.IsIrreducible θ)
    (b : Block U σ)
    (hstart : Meets J.solutionsSpec (fun x => U (p x)))
    (hfail : ¬ Meets J.solutionsSpec (fun x => blockCap U σ b (p x)))
    (hrestore : Meets (J.replaceByWeakenings (fun x => A (p x)) l).solutionsSpec
      (fun x => blockCap U σ b (p x)))
    (i : (I.table k).scope) :
    ∃ θ : Congruence (A i.val), isRowCongruence (I.table k) A i θ ∧ linear θ ∧
      ∃ (R : Set ((D z × D z) × (D i.val × D i.val))) (q : I.Walk z i.val),
        Bridges.Spec.IsBridge σ θ R ∧ ∀ a c, q.relSpec a c → (a, c) ∈ Bridges.Spec.diagonal R := by
  classical
  obtain ⟨s, x, hz, hx, hs, hf⟩ := last_pin b hstart hfail
  subst z
  let C := selectedCaps (p := p) b s
  let B := blockCap U σ b (p x)
  have hCs (j : W) : isStrong (A (p j)) () (C j) := by
    by_cases hj : j ∈ s
    · by_cases hp : p j = p x
      · have hstep : isStep () (.D σ) (blockSet U σ b.val) (U (p x)) :=
          ⟨hdiv, hdiv.2.1, b.property, b.val, rfl⟩
        have hh := appendStrongStep (hstrong (p x)) (by trivial) hstep
        have hcap (y : V) (he : y = p x) : isStrong (A y) () (blockCap U σ b y) := by
          rw [he, blockCap_at]
          exact hh
        simpa [C, selectedCaps, hj] using hcap (p j) hp
      · simpa [C, selectedCaps, hj, blockCap_other b hp] using hstrong (p j)
    · simpa [C, selectedCaps, hj] using hstrong (p j)
  have hxstep : dividingStep () .L σ B (C x) := by
    simpa [B, C, selectedCaps, hx, blockCap_at] using
      (show dividingStep () .L σ (blockSet U σ b.val) (U (p x)) from
        ⟨hdiv, hlinear, b.property, b.val, rfl⟩)
  have hle : (fun j => blockCap U σ b (p j)) ≤ lower C x B := by
    intro j
    by_cases hj : j = x
    · subst j
      simp [lower, B]
    · simp only [lower, Function.update_of_ne hj]
      by_cases hjs : j ∈ s
      · simp [C, selectedCaps, hjs]
      · simpa [C, selectedCaps, hjs] using blockCap_le b (p j)
  have hnd (j : (J.table l).scope) : ¬ (J.table l).DummySpec j :=
    hJnorm.2 _ (List.mem_iff_get.mpr ⟨l, rfl⟩) j
  have hcr : CrucialInstanceSpec.crucialTable J (fun x => A (p x)) (lower C x B) l := by
    refine ⟨fun h => hf ((J.cap_solvable_iff _).mp h), ?_, hnd⟩
    obtain ⟨a, ha, hu⟩ := hrestore
    exact ((J.replaceByWeakenings (fun x => A (p x)) l).cap_solvable_iff _).mpr
      ⟨a, ha, fun j => hle j (hu j)⟩
  obtain ⟨hm, hb, hr⟩ := hcopy
  let e := copyScope hm hb
  let j := e.symm i
  have hrow (j' : (J.table l).scope) : ∃ θ : Congruence (A (p j'.val)),
      isRowCongruence (J.table l) (fun x => A (p x)) j' θ ∧ Bridges.Spec.IsIrreducible θ := by
    obtain ⟨θ, hθ, hθi⟩ := hirr (e j')
    exact ⟨θ, fun a c => (hθ a c).trans (copy_sameColumn hm hb hr j' a c).symm, hθi⟩
  have hJrect := copy_rectangular hm hb hr hrect
  obtain ⟨θ, hθ, ht, R, hR, hdiag⟩ :=
    transport J (fun y => A (p y)) l C x B .L σ hJc hJsub hCs hs (Or.inr rfl) hxstep hcr
      (rows_ne_univ_of_nonDummy _ j (hnd j)) (fun y => hJrect.rectangularAt y) hrow j
  obtain ⟨q, hq⟩ := tree_path_projects htree harc hdesc x j.val
  have hout : ∃ θ' : Congruence (A (e j).val), isRowCongruence (I.table k) A (e j) θ' ∧ linear θ' ∧
      ∃ (R' : Set ((D (p x) × D (p x)) × (D (e j).val × D (e j).val)))
        (q' : I.Walk (p x) (e j).val),
        Bridges.Spec.IsBridge σ θ' R' ∧
        ∀ a c, q'.relSpec a c → (a, c) ∈ Bridges.Spec.diagonal R' :=
    ⟨θ, fun a c => (hθ a c).trans (copy_sameColumn hm hb hr j a c), ht,
      R, q, hR, fun a c hac => hdiag (hq a c hac)⟩
  have he : e j = i := e.apply_symm_apply i
  exact he ▸ hout

theorem emptyBlockClosures_conditional.{ud, vd}
    (_exclude : TransportFromPinSpec.excludeAbsorbingPin.{ud, vd})
    (transport : TransportFromPinSpec.transportDividingPin.{ud, vd}) :
    ObstructionWhenEveryClosureEmptySpec.emptyBlockClosures.{ud, vd} := by
  classical
  intro V D n _ _ _ I A U hcompat hcr hirr hcycle hsc hstrong hU hrect hrow z σ hdiv hbad
  have hlinear := linear_of_empty_closures hcompat hcycle hstrong hU hdiv hbad
  have hne (x : V) : (U x).Nonempty :=
    let c := (hstrong x).some
    c.last ▸ (c.subalgebra (Fin.last c.length)).2
  have hempty (b : Block U σ) : blockClosure I U σ b z = ∅ :=
    empty_root_closure hne hU hsc (TableInstance.crucial_incidenceConnected hcr) b (hbad b)
  obtain ⟨L, hL⟩ := simultaneousBlockTrees A I U z σ hcycle.1 hU
  let W := (L z).Vertex
  let p := (L z).parent
  let K := (L z).tables
  let _ : Finite W := (L z).finiteVertex
  have htree : ExpandedCoverSpec.treeCover I p K := (hL z).1
  let P : Set (∀ y : V, D y) := {a | ∀ y, a y ∈ U y}
  let P' : Set (∀ x : W, D (p x)) := {a | ∃ b : Block U σ, ∀ x, a x ∈ blockCap U σ b (p x)}
  have hfail : ¬ K.SolvableWith P' := by
    rintro ⟨a, ⟨b, ha⟩, hs⟩
    have hr := (hL z).2.2.2 b
    have hr' := (rootValues_iff (J := K) (root := (L z).root) (U := blockCap U σ b)).mpr ⟨a, hs, ha, rfl⟩
    change a (L z).root ∈ ArcPruningTreesSpec.rootValues (L z).tables (L z).root
      (blockCap U σ b) at hr'
    rw [hr] at hr'
    have hroot := (L z).parent_root
    let Q : ∀ y, Set (D y) := blockClosure I U σ b
    change a (L z).root ∈ Q (p (L z).root) at hr'
    have hnil : Q (p (L z).root) = ∅ := by
      change Q ((L z).parent (L z).root) = ∅
      rw [hroot]
      exact hempty b
    rw [hnil] at hr'
    exact hr'
  have hKc : K.CompatibleSpec (fun x => A (p x)) := treeCover_compatible htree hcompat
  obtain ⟨J, _, hJn, hJc, hdesc, hJf, hmax⟩ := K.exists_maximal_weakening
    (fun x => inferInstanceAs (Nonempty (D (p x)))) (fun x => A (p x)) (fun _ => True) P' hKc hfail
  have hJK : IsExpandedCover K id J := hdesc.isExpandedCover
  have hcov : IsExpandedCover I p J := expandedCover_trans (treeCover_isExpandedCover htree) hJK
  have hlift (a : ∀ y : V, D y) (ha : a ∈ P) : (fun x => a (p x)) ∈ P' := by
    obtain ⟨b, hb, -⟩ := blocks_partition (σ := σ) (ha z)
    refine ⟨b, fun x => ?_⟩
    let Q := blockCap U σ b
    have hQ (y : V) : a y ∈ Q y := by
      by_cases hy : y = z
      · subst y
        simpa [Q, blockCap_at] using hb
      · simpa [Q, blockCap_other b hy] using ha y
    exact hQ (p x)
  have hsub : J.SubdirectSolutionsSpec := by
    intro x a
    obtain ⟨r, hr, he⟩ := (hL z).2.1 x a
    exact ⟨r, expandedCover_lift_solution hJK r hr, he⟩
  have hstart : Meets J.solutionsSpec (fun x => U (p x)) := by
    let x := (L z).root
    obtain ⟨a, ha⟩ := hne (p x)
    obtain ⟨r, hr, _⟩ := (hL z).2.2.1 x ⟨a, ha⟩
    exact ⟨fun y => (r y).val, expandedCover_lift_solution hJK _
      ((K.cap_solutions_iff _ r).mp hr), fun y => (r y).property⟩
  apply commonPinLinearAssembly I A () U hcompat hcr hirr hcycle hsc hstrong hU hrect z σ hdiv hlinear
  intro k i
  obtain ⟨a, ha, hau⟩ := ((I.replaceByWeakenings A k).cap_solvable_iff U).mp (hcr.2 k).2.1
  obtain ⟨l, hcopy⟩ := I.exists_exactCopy_of_admissible_replacement A k P P'
    hlift (hcr.2 k).2.2 hJc hcov ⟨a, hau, ha⟩ hJf
  obtain ⟨r, ⟨b, hb⟩, hr⟩ := hmax l trivial
  exact bridge_from_critical_copy transport hstrong hdiv hlinear htree hcycle.1 hdesc hJc hsub hJn
    k l hcopy (hrect k) (hrow k) b hstart (fun ⟨q, hq, hqb⟩ => hJf ⟨q, ⟨b, hqb⟩, hq⟩)
    ⟨r, hr, hb⟩ i

end TopicsUA.CSP.ObstructionWhenEveryClosureEmpty

universe v8_closure_64403f17e22931e2_u0 v8_closure_64403f17e22931e2_u1
theorem _root_.«TopicsUA».«CSP».«ObstructionWhenEveryClosureEmpty».«emptyBlockClosures» : _root_.«TopicsUA».«CSP».«ObstructionWhenEveryClosureEmptySpec».«emptyBlockClosures».{v8_closure_64403f17e22931e2_u0, v8_closure_64403f17e22931e2_u1} :=
  @_root_.«TopicsUA».«CSP».«ObstructionWhenEveryClosureEmpty».«emptyBlockClosures_conditional».{v8_closure_64403f17e22931e2_u0, v8_closure_64403f17e22931e2_u1} (@_root_.«TopicsUA».«CSP».«TransportFromPin».«excludeAbsorbingPin».{v8_closure_64403f17e22931e2_u0, v8_closure_64403f17e22931e2_u1}) (@_root_.«TopicsUA».«CSP».«TransportFromPin».«transportDividingPin».{v8_closure_64403f17e22931e2_u0, v8_closure_64403f17e22931e2_u1})
