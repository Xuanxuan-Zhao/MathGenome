import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CechLift
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Sheaves
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CechAlternating
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Data.Fintype.Vector

open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Cech.Lifting

variable {X : TopCat.{u}} {U V : Cover X} {A B : AbSheaf X} {k : ℕ}

private lemma memInf {ι : Type*} [Finite ι] (O : ι → Opens X) (x : X)
    (h : ∀ i, x ∈ O i) : x ∈ ⨅ i, O i := by
  change x ∈ ((↑(iInf O)) : Set X)
  rw [Opens.coe_iInf]
  exact Set.mem_iInter.mpr h

private lemma restrictLift (f : A ⟶ B) {a : Raw U B} (ha : Good k a)
    {W T : Opens X} {l : List (Idx U)} (fit : Fits U W l)
    (h : T ≤ W) (s : Sec A W) (e : f.hom.app (op W) s = a W l) :
    f.hom.app (op T) (res A h s) = a T l := by
  have nat : f.hom.app (op T) (res A h s) = res B h (f.hom.app (op W) s) :=
    ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op) s
  rw [nat, e, ha.natural W T h l fit]

private lemma nearby (f : A ⟶ B) (hf : abEpi f) {a : Raw U B} (ha : Good k a)
    (x : X) :
    ∃ N : Opens X, x ∈ N ∧ ∀ l : List (Idx U), l.length = k →
      (∀ i ∈ l, x ∈ U.sets i) → ∀ T : Opens X, T ≤ N →
        ∃ s : Sec A T, f.hom.app (op T) s = a T l := by
  classical
  have one (v : List.Vector (Idx U) k) :
      ∃ N : Opens X, x ∈ N ∧ ((∀ i ∈ v.val, x ∈ U.sets i) →
        ∀ T : Opens X, T ≤ N → ∃ s : Sec A T, f.hom.app (op T) s = a T v.val) := by
    by_cases hx : ∀ i ∈ v.val, x ∈ U.sets i
    · let W := ⨅ i : {j // j ∈ v.val}, U.sets i.val
      have hw : x ∈ W := memInf (fun i : {j // j ∈ v.val} => U.sets i.val) x fun i => hx i.val i.property
      have fit : Fits U W v.val := fun i hi => iInf_le (fun i : {j // j ∈ v.val} => U.sets i.val) ⟨i, hi⟩
      obtain ⟨N, hN, ⟨s, hs⟩, hn⟩ :=
        (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp (abLocalLift f hf) W (a W v.val) x hw
      have eq : f.hom.app (op N) s = res B hN (a W v.val) := hs
      rw [ha.natural W N hN _ fit] at eq
      exact ⟨N, hn, fun _ T ht => ⟨_, restrictLift f ha (fun i hi => hN.trans (fit i hi)) ht s eq⟩⟩
    · exact ⟨⊤, trivial, fun h => (hx h).elim⟩
  choose N hn hs using one
  exact ⟨iInf N, memInf N x hn, fun l hl hx T ht =>
    hs ⟨l, hl⟩ hx T (ht.trans (iInf_le N ⟨l, hl⟩))⟩

private lemma centered [CompactSpace X] [MetrizableSpace X] (U : Cover X)
    (N : X → Opens X) (hn : ∀ x, x ∈ N x) :
    ∃ (V : Cover X) (r : Refinement V U) (c : Idx V → X),
      (∀ i, V.sets i ≤ N (c i)) ∧
      ∀ i j, ∀ y : X, y ∈ V.sets i → y ∈ V.sets j → c i ∈ U.sets (r.idx j) := by
  classical
  obtain ⟨v, hv, vo, vs⟩ := exists_iUnion_eq_closure_subset
    (u := fun i => (U.sets i : Set X)) (fun i => (U.sets i).isOpen)
    (fun _ => Set.toFinite _) (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (U.covers x))
  have cover (x : X) : ∃ i, x ∈ v i :=
    Set.mem_iUnion.mp (show x ∈ ⋃ i, v i by rw [hv]; trivial)
  choose idx hi using cover
  let D (x : X) (i : Idx U) : Opens X :=
    if x ∈ U.sets i then ⊤ else ⟨(closure (v i))ᶜ, isClosed_closure.isOpen_compl⟩
  have hd (x : X) (i : Idx U) : x ∈ D x i := by
    unfold D
    split
    · trivial
    · rename_i h
      exact fun e => h (vs i e)
  let O (x : X) : Opens X := N x ⊓ ⟨v (idx x), vo _⟩ ⊓ iInf (D x)
  have ho (x : X) : x ∈ O x := ⟨⟨hn x, hi x⟩, memInf _ x (hd x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (O x : Set X))
    (fun x => (O x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, ho x⟩)
  let c (i : Fin t.card) : X := (t.equivFin.symm i).val
  let V : Cover X := {
    size := t.card
    sets := fun i => O (c i)
    covers := by
      intro y
      obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
      refine ⟨t.equivFin ⟨x, hx⟩, ?_⟩
      simpa [c] using hy }
  refine ⟨V, ⟨fun i => idx (c i), fun i y hy => vs _ (subset_closure hy.1.2)⟩,
    c, fun i y hy => hy.1.1, ?_⟩
  intro i j y yi yj
  change c i ∈ U.sets (idx (c j))
  by_contra h
  have e : y ∈ D (c i) (idx (c j)) := (iInf_le (D (c i)) (idx (c j))) yi.2
  unfold D at e
  rw [ite_eq_right h] at e
  exact e (subset_closure yj.1.2)

theorem lift : liftType.{u} := by
  classical
  intro X _ _ A B f hf U k a ha hk
  choose N hn hs using nearby f hf ha
  obtain ⟨V, r, c, hc, meet⟩ := centered U N hn
  have mapped (W : Opens X) (l : List (Idx V)) (h : Fits V W l) :
      Fits U W (l.map r.idx) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact (h j hj).trans (r.le j)
  refine ⟨V, r, ?_⟩
  refine Choice.alternating V A k
    (fun W l s => f.hom.app (op W) s = a W (l.map r.idx)) ?_ ?_ ?_ ?_
  · intro W T h l s fit e
    exact restrictLift f ha (mapped W l fit) h s e
  · intro W s i j t x fit e
    have h := mapped W _ fit
    simp only [List.map_append, List.map_cons] at h e ⊢
    rw [map_neg, e, ha.swap _ _ _ _ _ h, neg_neg]
  · intro W l fit bad
    rw [map_zero]
    symm
    rcases bad with h | h
    · exact ha.support _ _ (mapped W l fit) (by simpa)
    · exact ha.repeat_zero _ _ (mapped W l fit) (fun e => h (List.Nodup.of_map _ e))
  · intro l hl _
    let W := ⨅ i ∈ l, V.sets i
    have fit : Fits V W l := fun i hi => iInf₂_le i hi
    by_cases h : ∃ y : X, y ∈ W
    · obtain ⟨y, hy⟩ := h
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil l (show l ≠ [] by
        intro e
        subst l
        simp at hl
        omega)
      refine hs (c i) (l.map r.idx) (by simpa using hl) ?_ W ((fit i hi).trans (hc i))
      intro j hj
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
      exact meet i m y (fit i hi hy) (fit m hm hy)
    · refine ⟨0, ?_⟩
      apply TopCat.Sheaf.eq_of_locally_eq' B (fun _ : Empty => W) W
        (fun _ => 𝟙 W) (fun y hy => (h ⟨y, hy⟩).elim)
      exact fun i => i.elim

end FourVolumes.AN05.Cech.Lifting
