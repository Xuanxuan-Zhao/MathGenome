import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.DeficientBlockWeakenings
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.Powerset

namespace TopicsUA.CSP

open UniversalAlgebra DeficientBlockWeakeningsSpec
open BlockClosureTreesSpec (blockClosure blockCap)

universe s u v

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
variable {A : ∀ x, Algebra S (D x)} {I J : TableInstance D}

open private Table.weakens_refl Table.holds_of_weakens
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
open private TableInstance.Descendant.trans TableInstance.solvableWith_caps_iff
  TableInstance.compatible_iff_mem TableInstance.table_mem_constraints
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening

private theorem table_weakens_antisymm {T Q : Table D}
    (h : T.weakens Q) (h' : Q.weakens T) : T = Q := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := h'
  obtain ⟨p, r⟩ := T
  obtain ⟨q, t⟩ := Q
  change q ⊆ p at h₁
  change p ⊆ q at h₃
  have hp : p = q := Finset.Subset.antisymm h₃ h₁
  subst q
  have hr : r ⊆ t := fun a ha => h₂ a ha
  have ht : t ⊆ r := fun a ha => h₄ a ha
  rw [Set.Subset.antisymm hr ht]

@[instance_reducible] private def tableWeakeningOrder : PartialOrder (Table D) where
  le := Table.weakens
  le_refl := Table.weakens_refl
  le_trans _ _ _ := Table.weakens_trans
  le_antisymm _ _ := table_weakens_antisymm

private instance finiteLabeledTable [Finite V] [∀ x, Finite (D x)] : Finite (Table D) :=
  Finite.of_injective (fun T : Table D =>
    (⟨T.scope, T.rows⟩ : Σ p : Finset V, Set (ScopeTuple D p))) (by
      rintro ⟨p, r⟩ ⟨q, t⟩ h
      cases h
      rfl)

private theorem normalized_eq {K L : NormalizedInstance A} (h : K.tables = L.tables) : K = L := by
  cases K
  cases L
  cases h
  rfl

private instance finiteNormalizedInstance [Finite V] [∀ x, Finite (D x)] :
    Finite (NormalizedInstance A) :=
  Finite.of_injective NormalizedInstance.tables (fun _ _ => normalized_eq)

@[simp] private theorem mem_toInstance {K : NormalizedInstance A} {T : Table D} :
    T ∈ K.toInstance.constraints ↔ T ∈ K.tables :=
  Finset.mem_toList

private theorem descendant_refl (I : TableInstance D) : I.Descendant I :=
  fun Q hQ => ⟨Q, hQ, Table.weakens_refl Q⟩

private theorem weaker_antisymm {K L : NormalizedInstance A}
    (h : Weaker K L) (h' : Weaker L K) : K = L := by
  have sub {K L : NormalizedInstance A} (h : Weaker K L) (h' : Weaker L K) :
      K.tables ⊆ L.tables := by
    intro T hT
    obtain ⟨Q, hQ, hQT⟩ := h' T (mem_toInstance.mpr hT)
    obtain ⟨R, hR, hRQ⟩ := h Q hQ
    have e := K.undominated (mem_toInstance.mp hR) hT (Table.weakens_trans hRQ hQT)
    exact table_weakens_antisymm (e ▸ hRQ) hQT ▸ mem_toInstance.mp hQ
  exact normalized_eq (Finset.Subset.antisymm (sub h h') (sub h' h))

@[instance_reducible] private def instanceWeakeningOrder (A : ∀ x, Algebra S (D x)) :
    PartialOrder (NormalizedInstance A) where
  le := Weaker
  le_refl K := descendant_refl K.toInstance
  le_trans _ _ _ := TableInstance.Descendant.trans
  le_antisymm _ _ := weaker_antisymm

theorem normalizedWeakeningOrder : DeficientBlockWeakeningsSpec.normalizedWeakeningOrder.{s,u,v} := by
  intro V D S _ _ A
  exact ⟨inferInstance, fun K => descendant_refl K.toInstance,
    fun _ _ _ => TableInstance.Descendant.trans, fun _ _ => weaker_antisymm⟩

private theorem solutions_mono (h : I.Descendant J) : I.solutions ⊆ J.solutions := by
  intro a ha
  rw [I.mem_solutions_iff] at ha
  apply (J.mem_solutions_iff a).mpr
  intro Q hQ
  obtain ⟨T, hT, hTQ⟩ := h Q hQ
  exact Table.holds_of_weakens hTQ (ha T hT)

private theorem capped_solvable_mono {U W : ∀ x, Set (D x)} (h : I.Descendant J) (hU : U ≤ W)
    (hs : (I.cap U).Solvable) : (J.cap W).Solvable := by
  obtain ⟨a, ha, hcap⟩ := (I.cap_solvable_iff U).mp hs
  exact (J.cap_solvable_iff W).mpr ⟨a, solutions_mono h ha, fun x => hU x (hcap x)⟩

/-- For a dummy-free list, removing dominated constraints gives a mutually weaker list. -/
private theorem remove_dominated [Finite V] [∀ x, Finite (D x)]
    (hc : I.Compatible A) (hd : ∀ T ∈ I.constraints, ∀ i : T.scope, ¬ T.Dummy i) :
    ∃ K : NormalizedInstance A, I.Descendant K.toInstance ∧ K.toInstance.Descendant I := by
  classical
  let _ := tableWeakeningOrder (D := D)
  let tables := I.constraints.toFinset.filter (fun T => Minimal (· ∈ I.constraints) T)
  have hm (T : Table D) : T ∈ tables ↔ Minimal (· ∈ I.constraints) T := by
    simp only [tables, Finset.mem_filter, List.mem_toFinset]
    exact ⟨And.right, fun h => ⟨h.prop, h⟩⟩
  let K : NormalizedInstance A :=
    ⟨tables, fun T hT => (TableInstance.compatible_iff_mem A).mp hc _ ((hm T).mp hT).prop,
      fun T hT => hd _ ((hm T).mp hT).prop,
      fun {T Q} hT hQ hTQ => ((hm Q).mp hQ).eq_of_le ((hm T).mp hT).prop hTQ⟩
  refine ⟨K, ?_, ?_⟩
  · intro Q hQ
    exact ⟨Q, ((hm Q).mp (mem_toInstance.mp hQ)).prop, Table.weakens_refl Q⟩
  · intro Q hQ
    obtain ⟨T, hTQ, hT⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ I.constraints) Q hQ
    exact ⟨T, mem_toInstance.mpr ((hm T).mpr hT), hTQ⟩

theorem existsNormalizedWeakening : DeficientBlockWeakeningsSpec.existsNormalizedWeakening.{s,u,v} := by
  intro V D S _ _ A I hc
  obtain ⟨hn, he, hI, hcompat⟩ := I.normalize_properties A
  obtain ⟨K, hK, hK'⟩ := remove_dominated (hcompat hc) hn.2
  have hs : K.toInstance.solutions = I.normalize.solutions :=
    Set.Subset.antisymm (solutions_mono hK') (solutions_mono hK)
  exact ⟨K, TableInstance.Descendant.trans hI hK, hK, hK', hs.trans he⟩

section Crucial

variable [∀ x, Finite (D x)] {U : ∀ x, Set (D x)}

private theorem crucial_undominated (h : I.Crucial A U) {k l : I.Index}
    (hkl : (I.table k).weakens (I.table l)) : k = l := by
  by_contra hne
  obtain ⟨a, ha, hcap⟩ := ((I.replaceByWeakenings A l).cap_solvable_iff U).mp (h.2 l).2.1
  have hothers := ((I.replaceByWeakenings_solutions_iff A l a).mp ha).1
  apply (h.2 l).1
  refine (I.cap_solvable_iff U).mpr ⟨a, (I.mem_solutions_iff a).mpr ?_, hcap⟩
  intro Q hQ
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hQ
  by_cases hj : j = l
  · exact hj ▸ Table.holds_of_weakens hkl (hothers k hne)
  · exact hothers j hj

private theorem normalized_of_crucial (hc : I.Compatible A) (h : I.Crucial A U) :
    ∃ K : NormalizedInstance A, K.toInstance.constraints.Perm I.constraints := by
  classical
  have hnodup : I.constraints.Nodup := List.nodup_iff_injective_get.mpr fun k l e => by
    change I.table k = I.table l at e
    exact crucial_undominated h (by rw [← e]; exact Table.weakens_refl _)
  let K : NormalizedInstance A :=
    ⟨I.constraints.toFinset,
      fun T hT => (TableInstance.compatible_iff_mem A).mp hc T (List.mem_toFinset.mp hT),
      fun T hT => by
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hT)
        exact (h.2 k).2.2,
      fun {T Q} hT hQ hTQ => by
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hT)
        obtain ⟨l, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hQ)
        exact congrArg I.table (crucial_undominated h hTQ)⟩
  refine ⟨K, (List.perm_ext_iff_of_nodup K.tables.nodup_toList hnodup).mpr ?_⟩
  intro T
  exact mem_toInstance.trans List.mem_toFinset

private theorem solvable_of_proper_descendant (h : I.Crucial A U) (hc : J.Compatible A)
    (hd : I.Descendant J) (hproper : ¬ J.Descendant I) : (J.cap U).Solvable := by
  by_contra hfail
  apply hproper
  intro T hT
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hT
  have hmem := TableInstance.mem_of_replacement_solvable A {a | ∀ x, a x ∈ U x} k
    (h.2 k).2.2 hc hd
    ((TableInstance.solvableWith_caps_iff U).mpr (h.2 k).2.1)
    (fun hs => hfail ((TableInstance.solvableWith_caps_iff U).mp hs))
  exact ⟨I.table k, hmem, Table.weakens_refl (I.table k)⟩

/-- The simultaneous replacement of one table is strict in the normalized order. -/
private theorem strict_replacement [Finite V] (K : NormalizedInstance A) (k : K.toInstance.Index) :
    ∃ L, StrictlyWeaker K L ∧
      L.toInstance.Descendant (K.toInstance.replaceByWeakenings A k) := by
  classical
  let J := K.toInstance
  let R := J.replaceByWeakenings A k
  have hm {Q : Table D} : Q ∈ R.constraints ↔
      Q ∈ J.constraints.eraseIdx k.val ∨ Q ∈ (J.table k).weakeningTables A := List.mem_append
  have hc : R.Compatible A := (TableInstance.compatible_iff_mem A).mpr fun Q hQ =>
    ((hm.mp hQ).elim
      (fun h => K.compatible Q (mem_toInstance.mp (List.mem_of_mem_eraseIdx h)))
      (fun h => ((J.table k).weakeningTable_properties A h).1))
  have hnd : ∀ Q ∈ R.constraints, ∀ i : Q.scope, ¬ Q.Dummy i := fun Q hQ =>
    ((hm.mp hQ).elim
      (fun h => K.noDummy Q (mem_toInstance.mp (List.mem_of_mem_eraseIdx h)))
      (fun h => ((J.table k).weakeningTable_properties A h).2))
  obtain ⟨L, hRL, hLR⟩ := remove_dominated hc hnd
  have hJR : J.Descendant R := by
    intro Q hQ
    rcases hm.mp hQ with hkept | hnew
    · exact ⟨Q, List.mem_of_mem_eraseIdx hkept, Table.weakens_refl Q⟩
    · obtain ⟨hscope, hrows⟩ := Table.strictlyWeakens_of_mem_weakeningTables A hnew
      exact ⟨J.table k, TableInstance.table_mem_constraints J k, hscope, hrows.1⟩
  refine ⟨L, ⟨TableInstance.Descendant.trans hJR hRL, ?_⟩, hLR⟩
  intro hLJ
  have hRJ := TableInstance.Descendant.trans hRL hLJ
  obtain ⟨Q, hQ, hQT⟩ := hRJ (J.table k) (TableInstance.table_mem_constraints J k)
  rcases hm.mp hQ with hkept | hnew
  · obtain ⟨j, hj, hne, he⟩ := List.mem_eraseIdx_iff_getElem.mp hkept
    have hEq := K.undominated (mem_toInstance.mp (List.mem_of_mem_eraseIdx hkept))
      (mem_toInstance.mp (TableInstance.table_mem_constraints J k)) hQT
    have hidx := (List.nodup_iff_injective_get.mp K.tables.nodup_toList)
      (show J.table ⟨j, hj⟩ = J.table k from he.trans hEq)
    exact hne (congrArg Fin.val hidx)
  · obtain ⟨hscope, hrows⟩ := Table.strictlyWeakens_of_mem_weakeningTables A hnew
    have he : Q = J.table k := table_weakens_antisymm hQT ⟨hscope, hrows.1⟩
    subst Q
    exact (ne_of_lt hrows) rfl

private theorem crucial_of_strict [Finite V] (K : NormalizedInstance A)
    (hne : ∀ x, (U x).Nonempty) (hfail : ¬ (K.toInstance.cap U).Solvable)
    (hrestore : ∀ L, StrictlyWeaker K L → (L.toInstance.cap U).Solvable) :
    K.toInstance.Crucial A U := by
  refine ⟨?_, fun k => ⟨hfail, ?_, K.noDummy _ (mem_toInstance.mp (List.get_mem _ k))⟩⟩
  · by_contra he
    apply hfail
    classical
    refine (K.toInstance.cap_solvable_iff U).mpr
      ⟨fun x => (hne x).choose, (K.toInstance.mem_solutions_iff _).mpr ?_,
        fun x => (hne x).choose_spec⟩
    intro T hT
    obtain ⟨i, _⟩ := List.mem_iff_get.mp hT
    exact (he ⟨i⟩).elim
  · obtain ⟨L, hL, hR⟩ := strict_replacement K k
    exact capped_solvable_mono hR le_rfl (hrestore L hL)

end Crucial

/-- Minimize the upward-closed set of weakenings that still excludes every block.
Its minimal elements form the desired family. -/
private theorem exists_deficient_family {α β : Type*} [Finite α] [PartialOrder α] [Nonempty β]
    (S : α → β → Prop) (mono : ∀ ⦃K L⦄, K ≤ L → ∀ b, S K b → S L b)
    (K₀ : α) (h₀ : ∀ b, ¬ S K₀ b) :
    ∃ F : Set α, F.Nonempty ∧ (∀ K ∈ F, K₀ ≤ K) ∧
      (¬ ∃ b, ∀ K ∈ F, S K b) ∧
      ∀ K ∈ F, ∃ b, (∀ L ∈ F, L ≠ K → S L b) ∧ ∀ L, K < L → S L b := by
  classical
  let deficient (G : Set α) := ¬ ∃ b, ∀ K ∈ G, S K b
  let P (G : Set α) := (∀ K ∈ G, K₀ ≤ K) ∧
    (∀ K ∈ G, ∀ L, K ≤ L → L ∈ G) ∧ deficient G
  have hseed : P (Set.Ici K₀) := by
    refine ⟨fun _ h => h, fun _ h _ hle => le_trans h hle, ?_⟩
    rintro ⟨b, hb⟩
    exact h₀ b (hb K₀ le_rfl)
  obtain ⟨G, hG⟩ := exists_minimal_of_wellFoundedLT P ⟨_, hseed⟩
  let F : Set α := {K | Minimal (· ∈ G) K}
  have hFsub : F ⊆ G := fun _ h => h.prop
  have hF : deficient F := by
    rintro ⟨b, hb⟩
    apply hG.prop.2.2
    refine ⟨b, fun L hL => ?_⟩
    obtain ⟨K, hKL, hK⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ G) L hL
    exact mono hKL b (hb K hK)
  have hne : F.Nonempty := by
    obtain ⟨b⟩ := ‹Nonempty β›
    by_contra he
    exact hF ⟨b, fun K hK => (he ⟨K, hK⟩).elim⟩
  refine ⟨F, hne, fun K hK => hG.prop.1 K (hFsub hK), hF, ?_⟩
  intro K hK
  have hrest : ∃ b, ∀ L ∈ G \ {K}, S L b := by
    by_contra he
    have hr : P (G \ {K}) := by
      refine ⟨fun L hL => hG.prop.1 L hL.1, ?_, he⟩
      intro L hL M hLM
      refine ⟨hG.prop.2.1 L hL.1 M hLM, ?_⟩
      intro hM
      rw [Set.mem_singleton_iff] at hM
      subst M
      have hLK := (show Minimal (· ∈ G) K from hK).eq_of_le hL.1 hLM
      exact hL.2 (Set.mem_singleton_iff.mpr hLK)
    have heq := hG.eq_of_le hr Set.sdiff_subset
    have hKm : K ∈ G \ {K} := by rw [heq]; exact hFsub hK
    exact hKm.2 (Set.mem_singleton K)
  obtain ⟨b, hb⟩ := hrest
  exact ⟨b, fun L hL hne => hb L ⟨hFsub hL, hne⟩,
    fun L hKL => hb L ⟨hG.prop.2.1 K (hFsub hK) L hKL.le, hKL.ne'⟩⟩

open private blockCap_le from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees

theorem deficientBlockWeakeningFamily :
    DeficientBlockWeakeningsSpec.deficientBlockWeakeningFamily.{u,v} := by
  intro V D n _ _ A I U z σ t C hc hcrucial _ hLive
  classical
  let _ := hLive
  let _ := instanceWeakeningOrder A
  obtain ⟨K₀, hperm⟩ := normalized_of_crucial hc hcrucial
  have hto : I.Descendant K₀.toInstance := fun Q hQ => ⟨Q, hperm.subset hQ, Table.weakens_refl Q⟩
  have hfrom : K₀.toInstance.Descendant I := fun Q hQ => ⟨Q, hperm.symm.subset hQ, Table.weakens_refl Q⟩
  let S (K : NormalizedInstance A) (b : LiveBlock I U σ) := b ∈ admittedBlocks I U σ K.toInstance
  have hcap (b : LiveBlock I U σ) : blockClosure I U σ b.val ≤ U :=
    le_trans (arcClosure_greatest I (blockCap U σ b.val)).1.1 (blockCap_le b.val)
  have hzero (b : LiveBlock I U σ) : ¬ S K₀ b := by
    obtain ⟨k⟩ := hcrucial.1
    exact fun hs => (hcrucial.2 k).1 (capped_solvable_mono hfrom (hcap b) hs)
  have hmono : ∀ ⦃K L⦄, K ≤ L → ∀ b, S K b → S L b :=
    fun _ _ h b => capped_solvable_mono h (le_rfl (a := blockClosure I U σ b.val))
  obtain ⟨F, hne, hweak, hfail, hw⟩ := exists_deficient_family S hmono K₀ hzero
  refine ⟨K₀, hperm, F, Set.toFinite F, hne, fun K hK =>
    TableInstance.Descendant.trans hto (hweak K hK), hfail, hw, ?_, ?_⟩
  · intro K hK b hb
    refine crucial_of_strict K b.property ?_ hb.2
    exact fun hs => hfail ⟨b, fun L hL => by
      by_cases e : L = K
      · exact e.symm ▸ hs
      · exact hb.1 L hL e⟩
  · intro hF K hK
    have hne₀ : K ≠ K₀ := by
      intro he
      subst K
      apply hF
      ext L
      refine ⟨fun hL => ?_, fun hL => (Set.mem_singleton_iff.mp hL).symm ▸ hK⟩
      by_contra hL₀
      obtain ⟨b, hother, _⟩ := hw L hL
      exact hzero b (hother K₀ hK (fun he => hL₀ (Set.mem_singleton_iff.mpr he.symm)))
    have hstrict : K₀ < K := lt_of_le_of_ne (hweak K hK) (Ne.symm hne₀)
    have hcK : K.toInstance.Compatible A := (TableInstance.compatible_iff_mem A).mpr
      fun Q hQ => K.compatible Q (mem_toInstance.mp hQ)
    exact solvable_of_proper_descendant hcrucial hcK
      (TableInstance.Descendant.trans hto hstrict.le)
      (fun h => hstrict.not_ge (TableInstance.Descendant.trans h hto))

end TopicsUA.CSP
