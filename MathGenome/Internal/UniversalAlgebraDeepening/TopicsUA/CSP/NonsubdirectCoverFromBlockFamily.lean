import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.NonsubdirectCoverFromBlockFamily
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP

open UniversalAlgebra
open BlockClosureTreesSpec
open DeficientBlockWeakeningsSpec
open NonsubdirectCoverFromBlockFamilySpec
open OperationIdentitiesSpec (signature specialWNU)

universe u v

/-- Record the last selected cover separately because all earlier covers admit its block. -/
private theorem chooseExcludingCovers {β : Type*} [Finite β] [Nonempty β]
    (admits : β → β → Prop) (hexclude : ∀ b, ¬ admits b b) :
    ∃ (s : Finset β) (last : β), last ∉ s ∧
      (∀ j ∈ s, admits j last) ∧
      ∀ b, ¬ admits last b ∨ ∃ j ∈ s, ¬ admits j b := by
  classical
  letI := Fintype.ofFinite β
  let survivors (s : Finset β) := Finset.univ.filter (fun b => ∀ j ∈ s, admits j b)
  have mem_survivors (s : Finset β) (b : β) :
      b ∈ survivors s ↔ ∀ j ∈ s, admits j b := by simp [survivors]
  suffices h : ∀ s : Finset β, (survivors s).Nonempty → ∃ (t : Finset β) (last : β),
      last ∉ t ∧ (∀ j ∈ t, admits j last) ∧
        ∀ b, ¬ admits last b ∨ ∃ j ∈ t, ¬ admits j b by
    exact h ∅ ⟨Classical.choice ‹Nonempty β›, by simp [survivors]⟩
  intro s
  induction s using (measure (fun s => (survivors s).card)).wf.induction with
  | h s ih =>
    rintro ⟨b, hb⟩
    have hlive := (mem_survivors s b).mp hb
    have hfresh : b ∉ s := fun h => hexclude b (hlive b h)
    by_cases hnext : (survivors (insert b s)).Nonempty
    · apply ih (insert b s) _ hnext
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro a ha
        exact (mem_survivors s a).mpr fun j hj =>
          (mem_survivors _ _).mp ha j (Finset.mem_insert_of_mem hj)
      · intro he
        exact hexclude b ((mem_survivors _ _).mp (he.symm ▸ hb) b (Finset.mem_insert_self b s))
    · refine ⟨s, b, hfresh, hlive, fun a => ?_⟩
      by_contra! h
      apply hnext
      refine ⟨a, (mem_survivors _ _).mpr fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h.1
      · exact h.2 j hj

section LowerRank

variable {V : Type v} {D : V → Type u} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
variable {A : ∀ x, Algebra (signature n) (D x)} {I : TableInstance D}
variable {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)}

omit [Finite V] in
private theorem scopes_of_crucial_of_nonemptyRows {K : TableInstance D} {W : ∀ x, Set (D x)}
    (hcr : CrucialInstanceSpec.crucial K A W) (hr : ∀ k : K.Index, (K.table k).rows.Nonempty) :
    ∀ k : K.Index, (K.table k).scope.Nonempty := by
  intro k
  by_contra h
  have he : (K.table k).scope = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨r, hr⟩ := hr k
  obtain ⟨a, ha, hWa⟩ := ((K.replaceByWeakenings A k).cap_solvable_iff W).mp (hcr.2 k).2.1
  have hother := ((K.replaceByWeakenings_solutions_iff A k a).mp ha).1
  apply (hcr.2 k).1
  refine (K.cap_solvable_iff W).mpr ⟨a, fun l => ?_, hWa⟩
  by_cases hl : l = k
  · subst l
    have ea : (fun i : (K.table k).scope => a i.val) = r := by
      funext i
      exact (Finset.notMem_empty i.val (he ▸ i.property)).elim
    change (fun i : (K.table k).scope => a i.val) ∈ (K.table k).rows
    rwa [ea]
  · exact hother l hl

omit [Finite V] [∀ x, Finite (D x)] in
private theorem NormalizedInstance.compatibleInstance (K : NormalizedInstance A) :
    K.toInstance.CompatibleSpec A := by
  classical
  intro k
  exact K.compatible _ (Finset.mem_toList.mp (List.get_mem _ k))

private theorem smallerRankCover {F : Set (NormalizedInstance A)} {K₀ K : NormalizedInstance A}
    (hU : ∀ x, (U x).Nonempty) (hwnu : ∀ x, specialWNU ((A x).op ()))
    (hcycle : I.CycleConsistentSpec) (hirr : CrucialInstanceSpec.supportedIncidenceIrreducible I)
    (hscope : ∀ k : I.Index, (I.table k).scope.Nonempty)
    (hbelow : StructuralAlternativeBelow.{u, v} n (totalSize U))
    (hF : IsDeficientFamily I U σ K₀ F) (hKF : K ∈ F)
    (hbad : ¬ (CrucialInstanceSpec.bridgeConnected K.toInstance A ∧
      CrucialInstanceSpec.linearType K.toInstance A ∧ K.toInstance.SubdirectSolutionsSpec))
    (b : {b // b ∈ witnessBlocks I U σ F K})
    (hclosure : I.ArcConsistentCapSpec (blockClosure I U σ b.val.val))
    (hstrong : CrucialInstanceSpec.strongCaps A () (blockClosure I U σ b.val.val))
    (hrank : totalSize (blockClosure I U σ b.val.val) < totalSize U) :
    HasCrucialNonsubdirectCover K.toInstance A (blockClosure I U σ b.val.val) := by
  let W := blockClosure I U σ b.val.val
  have hdom (x : V) : Nonempty (D x) := ⟨(hU x).choose⟩
  let I' : AmbientTableInstance D := ⟨I, inferInstance, fun _ => inferInstance, hdom⟩
  let K' : AmbientTableInstance D := ⟨K.toInstance, inferInstance, fun _ => inferInstance, hdom⟩
  have hrows : ∀ k : I.Index, (I.table k).rows.Nonempty := by
    intro k
    obtain ⟨x, hx⟩ := hscope k
    have h := hcycle.1 k ⟨x, hx⟩
    have hr : (hdom x).some ∈ (I.table k).unarySpec ⟨x, hx⟩ := h.symm ▸ Set.mem_univ _
    obtain ⟨r, hr, _⟩ := hr
    exact ⟨r, hr⟩
  have hdesc : I.Descendant K.toInstance := hF.weakenings K hKF
  have hparent := expandedCover_descendant_preserves_supported_incidence_consistency
    I' id (J := I) K' (fun k => Or.inl ⟨Subtype.val_injective, k, Subtype.property, fun _ h => h⟩)
    hdesc hcycle hirr hrows
  have hcr := hF.crucial K hKF b.val b.property
  have hac : K.toInstance.ArcConsistentCapSpec W :=
    TableInstance.arcConsistentCap_of_descendant W hdesc hclosure
  exact (hbelow A K.toInstance W hrank hwnu b.val.property (NormalizedInstance.compatibleInstance K)
    hparent.1 hparent.2.1 (scopes_of_crucial_of_nonemptyRows hcr hparent.2.2) hac hstrong hcr).resolve_left hbad

end LowerRank

section Renaming

variable {X Y Z : Type v} {E : Z → Type u}
variable {S : UniversalAlgebra.Signature.{0}}

private noncomputable def scopeEquiv (e : Y ↪ Z) (p : Finset Y) :
    p ≃ (p.map e : Finset Z) :=
  Equiv.ofBijective
    (fun i => ⟨e i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩)
    ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)), by
      rintro ⟨j, hj⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨⟨i, hi⟩, rfl⟩⟩

private noncomputable def rowEquiv (e : Y ↪ Z) (p : Finset Y) :
    ScopeTuple E (p.map e) ≃ ScopeTuple (fun x => E (e x)) p :=
  (Equiv.piCongrLeft (fun i : (p.map e : Finset Z) => E i.val) (scopeEquiv e p)).symm

private def renameTable (e : Y ↪ Z) (T : Table (fun y => E (e y))) : Table E :=
  copyTable (D := E) (p := e) (q := id) e (fun _ => rfl) T

private theorem copy_holds (e : Y ↪ Z) (T : Table (fun y => E (e y))) (a : ∀ z, E z) :
    (renameTable e T).holdsSpec a ↔ T.holdsSpec (fun y => a (e y)) := Iff.rfl

private theorem copy_weakeningRows (e : Y ↪ Z) (T : Table (fun y => E (e y)))
    (A : ∀ z, Algebra S (E z)) (a : ∀ z, E z)
    (ha : (fun i : T.scope => a (e i.val)) ∈ T.weakeningRowsSpec (fun y => A (e y))) :
    (fun i : (renameTable e T).scope => a i.val) ∈
      (renameTable e T).weakeningRowsSpec A := by
  let Q := renameTable e T
  let g : ScopeTuple E Q.scope ≃ ScopeTuple (fun y => E (e y)) T.scope := rowEquiv e T.scope
  have hrows (r) : r ∈ Q.rows ↔ g r ∈ T.rows := Iff.rfl
  intro R hR
  let R' := g.symm ⁻¹' R
  have hstrict : T.rows ⊂ R' := by
    apply Set.ssubset_iff_exists.mpr
    refine ⟨fun r hr => hR.1.le ((hrows _).mpr (by simpa using hr)), ?_⟩
    obtain ⟨r, hr, hnr⟩ := Set.exists_of_ssubset hR.1
    exact ⟨g r, by simpa [R'] using hr, fun h => hnr ((hrows r).mpr h)⟩
  have hcompat : (Table.mk T.scope R').CompatibleSpec (fun y => A (e y)) := by
    intro f r hr
    have op_eq : g.symm (fun i : T.scope => (A (e i.val)).op f (fun j => r j i)) =
        (fun i : Q.scope => (A i.val).op f (fun j => g.symm (r j) i)) := by
      apply g.injective
      rw [Equiv.apply_symm_apply]
      funext i
      change _ = (A (e i.val)).op f (fun j => g.symm (r j) (scopeEquiv e T.scope i))
      congr 1
      funext j
      exact (congrFun (g.apply_symm_apply (r j)) i).symm
    change g.symm (fun i : T.scope => (A (e i.val)).op f (fun j => r j i)) ∈ R
    rw [op_eq]
    exact hR.2 f (fun j => g.symm (r j)) hr
  have h := ha R' ⟨hstrict, hcompat⟩
  change g.symm (g (fun i : Q.scope => a i.val)) ∈ R at h
  simpa only [Equiv.symm_apply_apply] using h

open private Table.support_of_invariant Table.eq_of_cylinder_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening

private theorem copy_noDummy (e : Y ↪ Z) (T : Table (fun y => E (e y)))
    (hT : ∀ i : T.scope, ¬ T.DummySpec i) :
    ∀ i : (renameTable e T).scope,
      ¬ (renameTable e T).DummySpec i := by
  classical
  let Q := renameTable e T
  let g : ScopeTuple E Q.scope ≃ ScopeTuple (fun y => E (e y)) T.scope := rowEquiv e T.scope
  have hrows (r) : r ∈ Q.rows ↔ g r ∈ T.rows := Iff.rfl
  intro i hi
  let j : T.scope := (scopeEquiv e T.scope).symm i
  apply hT j
  apply Table.support_of_invariant (Finset.erase_subset _ _)
  intro a b hab ha
  have hc : Table.restrictTuple (Finset.erase_subset i.val Q.scope) (g.symm a) =
      Table.restrictTuple (Finset.erase_subset i.val Q.scope) (g.symm b) := by
    funext l
    let k : T.scope := (scopeEquiv e T.scope).symm ⟨l.val, Finset.mem_of_mem_erase l.property⟩
    have hkmap : scopeEquiv e T.scope k = ⟨l.val, Finset.mem_of_mem_erase l.property⟩ :=
      (scopeEquiv e T.scope).apply_symm_apply _
    have hjmap : scopeEquiv e T.scope j = i := (scopeEquiv e T.scope).apply_symm_apply _
    have hki : k.val ≠ j.val := by
      intro he
      have hk : k = j := Subtype.ext he
      have hs := congrArg (scopeEquiv e T.scope) hk
      rw [hkmap, hjmap] at hs
      exact (Finset.ne_of_mem_erase l.property) (congrArg Subtype.val hs)
    have hap := congrFun hab ⟨k.val, Finset.mem_erase.mpr ⟨hki, k.property⟩⟩
    have hrow (r : ScopeTuple (fun y => E (e y)) T.scope) :
        g.symm r (scopeEquiv e T.scope k) = r k := congrFun (g.apply_symm_apply r) k
    change g.symm a ⟨l.val, _⟩ = g.symm b ⟨l.val, _⟩
    have h := (hrow a).trans (hap.trans (hrow b).symm)
    rwa [hkmap] at h
  have hb : g.symm b ∈ Q.rows :=
    ((Q.supports_iff_of_subset (Finset.erase_subset i.val Q.scope)).mp hi _).mp
      ⟨g.symm a, (hrows _).mpr (by simpa using ha), hc⟩
  simpa using (hrows _).mp hb

private theorem copy_comp (e : X ↪ Y) (f : Y ↪ Z)
    (T : Table (fun x => E (f (e x)))) (hE : ∀ z, Nonempty (E z)) :
    renameTable (e.trans f) T =
      renameTable f (renameTable e T) := by
  let P := renameTable (e.trans f) T
  let Q := renameTable f (renameTable e T)
  have hs : P.scope = Q.scope := (Finset.map_map _ _ _).symm
  have hholds (a : ∀ z, E z) : P.holdsSpec a ↔ Q.holdsSpec a := Iff.rfl
  change P = Q
  clear_value P Q
  obtain ⟨p, r⟩ := P
  obtain ⟨q, s⟩ := Q
  change p = q at hs
  subst q
  apply congrArg (Table.mk p)
  ext a
  classical
  let b (z : Z) : E z := if h : z ∈ p then a ⟨z, h⟩ else (hE z).some
  have hb : (fun i : p => b i.val) = a := by
    funext i
    exact dite_eq_left i.property
  simpa only [Table.holdsSpec, hb] using hholds b

open private Table.holds_of_weakens TableInstance.compatible_iff_mem
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening

/-- A replacement witness forces the exact table to remain in any failing descendant. -/
private theorem retain_table {J J' : TableInstance E} (A : ∀ z, Algebra S (E z))
    (U : ∀ z, Set (E z)) (T : Table E)
    (hnd : ∀ i : T.scope, ¬ T.DummySpec i)
    (hcompat : J'.Compatible A) (hdesc : J.Descendant J')
    (hfail : ¬ (J'.cap U).Solvable)
    (a : ∀ z, E z) (ha : ∀ z, a z ∈ U z)
    (hother : ∀ Q ∈ J.constraints, Q ≠ T → Q.holdsSpec a)
    (hweak : (fun i : T.scope => a i.val) ∈ T.weakeningRowsSpec A) :
    T ∈ J'.constraints := by
  classical
  by_contra hT
  apply hfail ((J'.cap_solvable_iff U).mpr ⟨a, (J'.mem_solutions_iff a).mpr ?_, ha⟩)
  intro Q hQ
  obtain ⟨R, hR, hRQ⟩ := hdesc Q hQ
  by_cases he : R = T
  · subst R
    obtain ⟨hscope, hrows⟩ := hRQ
    have hstrict : T.rows ⊂ (Q.cylinder T.scope hscope).rows :=
      lt_of_le_of_ne hrows fun he => hT ((Table.eq_of_cylinder_eq hnd hscope he.symm) ▸ hQ)
    exact hweak _ ⟨hstrict, Q.cylinder_compatible A ((TableInstance.compatible_iff_mem A).mp hcompat Q hQ) hscope⟩
  · exact Table.holds_of_weakens hRQ (hother R hR he)

end Renaming

section Assembly

variable {V : Type v} {D : V → Type u} {n : ℕ} {A : ∀ x, Algebra (signature n) (D x)}
variable {I : TableInstance D} {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)}
variable [∀ x, Finite (D x)]

private theorem capped_nonempty_iff {W : Type*} {E : W → Type*} (J : TableInstance E)
    (Wcap : ∀ x, Set (E x)) : (cappedSolutions J Wcap).Nonempty ↔ (J.cap Wcap).Solvable :=
  (J.cap_solvable_iff Wcap).symm

open private attach_projects tablesOf_mem unionEmbedding common_block tie_holds
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees

variable {F : Type} {X : F → Type v} [Finite F] [∀ j, Finite (X j)]
variable (p : ∀ j, X j → V) (L : ∀ x, RootedTree D x)

omit [∀ x, Finite (D x)] [Finite F] in
private theorem attach_solvable (hL : witnesses I U σ L)
    {j : F} (K : TableInstance (fun y => D (p j y))) (b : Block U σ) :
    (cappedSolutions (attach (p j) L K)
      (fun y => blockCap U σ b (attachmentParent (p j) L y))).Nonempty ↔
    (K.capSpec (fun y => blockClosure I U σ b (p j y))).SolvableSpec := by
  change _ ↔ (K.cap (fun y => blockClosure I U σ b (p j y))).Solvable
  rw [← capped_nonempty_iff]
  exact Set.image_nonempty.symm.trans
    (Iff.of_eq (congrArg Set.Nonempty (attach_projects (p j) L K hL b)))

private abbrev attachedUnionParent := unionParent (fun j => attachmentParent (p j) L)

private noncomputable def tiedAttachments (K : ∀ j, TableInstance (fun x => D (p j x))) :
    TableInstance (fun y => D (attachedUnionParent p L y)) :=
  tiedUnion (fun j => attachmentParent (p j) L) (fun j => attach (p j) L (K j)) σ

private def pieceEmbedding (j : F) : X j ↪ (Σ j, Attachment (p j) L) :=
  Function.Embedding.inl.trans (unionEmbedding (X := fun j => Attachment (p j) L) j)

/-- Lift a single-table replacement witness at the last block through the trees and ties. -/
private theorem restore_tied_table (hL : witnesses I U σ L) (hU : (U z).Nonempty)
    (K : ∀ j, TableInstance (fun x => D (p j x))) (j₀ : F) (b : Block U σ)
    (hothers : ∀ j, j ≠ j₀ →
      ((K j).capSpec (fun x => blockClosure I U σ b (p j x))).SolvableSpec)
    (k : (K j₀).Index)
    (hreplace : (((K j₀).replaceByWeakeningsSpec (fun x => A (p j₀ x)) k).capSpec
      (fun x => blockClosure I U σ b (p j₀ x))).SolvableSpec) :
    let r := attachedUnionParent p L
    let J := tiedAttachments (σ := σ) p L K
    let T := renameTable (E := fun y => D (r y)) (pieceEmbedding p L j₀) ((K j₀).table k)
    ∃ a : ∀ y, D (r y), (∀ y, a y ∈ U (r y)) ∧
      (∀ Q ∈ J.constraints, Q ≠ T → Q.holdsSpec a) ∧
      (fun i : T.scope => a i.val) ∈ T.weakeningRowsSpec (fun y => A (r y)) := by
  classical
  dsimp only
  let R := (K j₀).replaceByWeakeningsSpec (fun x => A (p j₀ x)) k
  let K' := Function.update K j₀ R
  have hpart (j : F) : (cappedSolutions (attach (p j) L (K' j))
      (fun y => blockCap U σ b (attachmentParent (p j) L y))).Nonempty := by
    apply (attach_solvable p L hL _ b).mpr
    by_cases he : j = j₀
    · subst j
      rwa [show K' j₀ = R from Function.update_self _ _ _]
    · rw [show K' j = K j from Function.update_of_ne he _ _]
      exact hothers j he
  choose a ha using hpart
  let r := attachedUnionParent p L
  let g (y : Σ j, Attachment (p j) L) : D (r y) := a y.1 y.2
  have hcap : ∀ y, g y ∈ blockCap U σ b (r y) := fun y => (ha y.1).2 y.2
  obtain ⟨hgc, hties⟩ := (common_block hU g).mpr ⟨b, hcap⟩
  have hlast : (fun x => a j₀ (Sum.inl x)) ∈ R.solutionsSpec := by
    have h := (ha j₀).1
    rw [show K' j₀ = R from Function.update_self _ _ _] at h
    intro l
    exact ((attach (p j₀) L R).mem_solutions_iff _).mp h _
      (List.mem_append_left _ (List.mem_map_of_mem (List.get_mem _ l)))
  obtain ⟨hlast_other, hlast_weak⟩ :=
    ((K j₀).replaceByWeakenings_solutions_iff (fun x => A (p j₀ x)) k _).mp hlast
  refine ⟨g, hgc, ?_, copy_weakeningRows _ _ _ g hlast_weak⟩
  intro Q hQ hQT
  simp only [tiedAttachments, tiedUnion, List.mem_append, tablesOf_mem] at hQ
  rcases hQ with ⟨⟨j, l⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
  · change (renameTable (E := fun y => D (r y))
      (unionEmbedding (X := fun j => Attachment (p j) L) j)
      ((attach (p j) L (K j)).table l)).holdsSpec g
    apply (copy_holds _ _ _).mpr
    by_cases hj : j = j₀
    · subst j
      have ht : (attach (p j₀) L (K j₀)).table l ∈ (attach (p j₀) L (K j₀)).constraints :=
        List.get_mem _ l
      change _ ∈ _ ++ _ at ht
      rcases List.mem_append.mp ht with hb | htree
      · obtain ⟨B, hB, he⟩ := List.mem_map.mp hb
        obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hB
        rw [← he]
        apply hlast_other
        intro hmk
        subst m
        apply hQT
        have hdom (y : Σ j, Attachment (p j) L) : Nonempty (D (r y)) := ⟨g y⟩
        change renameTable (E := fun y => D (r y)) (unionEmbedding (X := fun j => Attachment (p j) L) j₀)
          ((attach (p j₀) L (K j₀)).table l) =
          renameTable (E := fun y => D (r y)) (pieceEmbedding p L j₀) ((K j₀).table k)
        let e₂ := unionEmbedding (X := fun j => Attachment (p j) L) j₀
        exact (congrArg (renameTable (E := fun y => D (r y)) e₂) he).symm.trans
          (copy_comp (E := fun y => D (r y)) Function.Embedding.inl e₂ _ hdom).symm
      · have hs := (ha j₀).1
        rw [show K' j₀ = R from Function.update_self _ _ _] at hs
        exact ((attach (p j₀) L R).mem_solutions_iff _).mp hs _
          (List.mem_append_right _ htree)
    · have hs := (ha j).1
      rw [show K' j = K j from Function.update_of_ne hj _ _] at hs
      exact hs l
  · exact (tie_holds x y g).mpr (hties x y)

private theorem assemble_cover [Finite V]
    (hI : I.CompatibleSpec A) (hU : ∀ x, (U x).Nonempty) (hL : witnesses I U σ L)
    (K : ∀ j, TableInstance (fun x => D (p j x)))
    (hK : ∀ j, ExpandedCoverSpec.expandedCover I (p j) (K j))
    (hcomp : ∀ j, (K j).CompatibleSpec (fun x => A (p j x)))
    (hexclude : ∀ b : Block U σ, ∃ j, ¬ ((K j).capSpec
      (fun x => blockClosure I U σ b (p j x))).SolvableSpec)
    (j₀ : F) (b : Block U σ)
    (hothers : ∀ j, j ≠ j₀ →
      ((K j).capSpec (fun x => blockClosure I U σ b (p j x))).SolvableSpec)
    (hcr : CrucialInstanceSpec.crucial (K j₀) (fun x => A (p j₀ x))
      (fun x => blockClosure I U σ b (p j₀ x)))
    {Y : Type v} [Finite Y] (e : Y ↪ X j₀)
    (H : TableInstance (fun x => D (p j₀ (e x)))) (hsub : IsSubinstance (K j₀) e H)
    (hlinked : H.LinkedSpec) (hbridge : CrucialInstanceSpec.bridgeConnected H (fun x => A (p j₀ (e x))))
    (hbad : ¬ H.SubdirectSolutionsSpec) :
    HasCrucialNonsubdirectCover I A U := by
  classical
  let r := attachedUnionParent p L
  let J := tiedAttachments (σ := σ) p L K
  have hAttach j := attachBlockTrees A I U z σ L (p j) (K j) hL (hK j)
  have hTie := tieBlockTrees A I U z σ (fun j => attachmentParent (p j) L)
    (fun j => attach (p j) L (K j)) (hU z) (fun j => (hAttach j).1)
  have hJcomp : J.Compatible (fun y => A (r y)) := hTie.2.1 fun j => (hAttach j).2.1 hI (hcomp j)
  have hJU : ¬ (J.cap (fun y => U (r y))).Solvable := by
    intro hsol
    obtain ⟨b, hb⟩ := hTie.2.2.2.mp ((capped_nonempty_iff _ _).mpr hsol)
    obtain ⟨j, hj⟩ := hexclude b
    exact hj ((attach_solvable p L hL (K j) b).mp (hb j))
  obtain ⟨J', _, _, hJ'comp, hdesc, hcrucial⟩ := J.exists_crucial_descendant (fun y => A (r y))
    (fun y => U (r y)) (fun y => hU (r y)) hJcomp hJU
  have hJ'fail : ¬ (J'.cap (fun y => U (r y))).Solvable :=
    (hcrucial.2 hcrucial.1.some).1
  have hretained (k : (K j₀).Index) :
      renameTable (E := fun y => D (r y)) (pieceEmbedding p L j₀) ((K j₀).table k) ∈ J'.constraints := by
    obtain ⟨a, ha, hother, hweak⟩ :=
      restore_tied_table p L hL (hU z) K j₀ b hothers k (hcr.2 k).2.1
    exact retain_table _ _ _ (copy_noDummy _ _ (hcr.2 k).2.2) hJ'comp hdesc hJ'fail
      a ha hother hweak
  refine ⟨_, inferInstance, r, J', expandedCover_trans hTie.1 hdesc.isExpandedCover,
    hJ'comp, hcrucial, Y, inferInstance, e.trans (pieceEmbedding p L j₀), H, ?_, hlinked, hbridge, hbad⟩
  intro T hT
  change renameTable (E := fun y => D (r y)) (e.trans (pieceEmbedding p L j₀)) T ∈ J'.constraints
  have he := copy_comp (E := fun y => D (r y)) e (pieceEmbedding p L j₀) T
    (fun y => ⟨(hU (r y)).choose⟩)
  apply he.symm ▸ (show renameTable (E := fun y => D (r y)) (pieceEmbedding p L j₀)
    (renameTable e T) ∈ J'.constraints from ?_)
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp (hsub T hT)
  change (K j₀).table k = renameTable e T at hk
  exact (congrArg (renameTable (E := fun y => D (r y)) (pieceEmbedding p L j₀)) hk) ▸ hretained k

end Assembly

private structure CoverPiece {V : Type v} (D : V → Type u) where
  Vertex : Type v
  finiteVertex : Finite Vertex
  parent : Vertex → V
  tables : TableInstance (fun x => D (parent x))

theorem nonsubdirectCoverFromBlockFamily.{ud, vd} :
    NonsubdirectCoverFromBlockFamilySpec.nonsubdirectCoverFromBlockFamily.{ud, vd} := by
  classical
  intro V D n _ _ A I U z σ t C hwnu hU hI hcycle hirr hscope hused hconnected harc hstrong
    _ hstep hbelow K₀ F hF K hKF hbad
  have hclosure := blockArcClosures A I U z σ t C hI hcycle hscope hused hconnected harc hstrong hstep
  obtain ⟨L, hL⟩ := simultaneousBlockTrees A I U z σ hcycle.1 harc
  let B := {b : LiveBlock I U σ // b ∈ witnessBlocks I U σ F K}
  letI : Nonempty B := ⟨⟨(hF.witnesses K hKF).choose, (hF.witnesses K hKF).choose_spec⟩⟩
  have hsmall (b : B) :
      HasCrucialNonsubdirectCover K.toInstance A (blockClosure I U σ b.val.val) := by
    obtain ⟨_, hgreat, hempty | ⟨hs, hlt⟩⟩ := hclosure.2 b.val.val
    · exact ((b.val.property z).ne_empty (hempty z)).elim
    · exact smallerRankCover hU hwnu hcycle hirr hscope hbelow hF hKF hbad
        b hgreat.1.2 (fun x => (hs x).2.2) hlt
  choose Y hY q J hJ hJc hJcr hJsub using hsmall
  let admits (i b : B) := ((J i).capSpec (fun x => blockClosure I U σ b.val.val (q i x))).SolvableSpec
  have hfail (b : B) : ¬ admits b b := ((hJcr b).2 (hJcr b).1.some).1
  obtain ⟨s, last, _, hlast, hstop⟩ := chooseExcludingCovers admits hfail
  let Others := {M : NormalizedInstance A // (M ∈ F ∧ M ≠ K) ∨ StrictlyWeaker K M}
  letI : Finite (Table D) :=
    Finite.of_injective (fun T : Table D => (⟨T.scope, T.rows⟩ : Σ p : Finset V, Set (ScopeTuple D p)))
      (fun T Q h => by cases T; cases Q; cases h; rfl)
  letI : Finite (NormalizedInstance A) :=
    Finite.of_injective (fun N : NormalizedInstance A => N.tables)
      (fun T Q h => by cases T; cases Q; cases h; rfl)
  let Rest := (↑s : Type _) ⊕ Others
  letI := Fintype.ofFinite Rest
  let en := Fintype.equivFin Rest
  let P₀ (b : B) : CoverPiece D := ⟨Y b, hY b, q b, J b⟩
  let P₁ (M : Others) : CoverPiece D := ⟨V, inferInstance, id, M.val.toInstance⟩
  -- Attaching a tree to this lone root excludes every block with empty closure.
  let Pz : CoverPiece D := ⟨PUnit, inferInstance, fun _ => z, ⟨[]⟩⟩
  let P : Unit ⊕ Fin (Fintype.card Rest) ⊕ Unit → CoverPiece D
    | .inl _ => P₀ last
    | .inr (.inl i) => match en.symm i with
      | .inl b => P₀ b.val
      | .inr M => P₁ M
    | .inr (.inr _) => Pz
  let X (i : Unit ⊕ Fin (Fintype.card Rest) ⊕ Unit) := (P i).Vertex
  letI : ∀ i, Finite (X i) := fun i => (P i).finiteVertex
  let p (i) : X i → V := (P i).parent
  let M (i) : TableInstance (fun x => D (p i x)) := (P i).tables
  let j₀ : Unit ⊕ Fin (Fintype.card Rest) ⊕ Unit := .inl ()
  have hP₀ (b : B) : ExpandedCoverSpec.expandedCover I (q b) (J b) :=
    expandedCover_trans (p := id) (q := q b)
      (TableInstance.Descendant.isExpandedCover (hF.weakenings K hKF)) (hJ b)
  have hP₁ (N : Others) : I.Descendant N.val.toInstance := by
    rcases N.property with ⟨hNF, _⟩ | hKN
    · exact hF.weakenings _ hNF
    · intro Q hQ
      obtain ⟨R, hR, hRQ⟩ := hKN.1 Q hQ
      obtain ⟨T, hT, hTR⟩ := hF.weakenings K hKF R hR
      exact ⟨T, hT, Table.weakens_trans hTR hRQ⟩
  let solves (b : Block U σ) (G : CoverPiece D) : Prop :=
    (G.tables.capSpec (fun x => blockClosure I U σ b (G.parent x))).SolvableSpec
  have hPz (b : Block U σ) : solves b Pz ↔ (blockClosure I U σ b z).Nonempty :=
    (Pz.tables.cap_solvable_iff _).trans
      ⟨fun ⟨a, _, ha⟩ => ⟨a PUnit.unit, ha PUnit.unit⟩,
       fun ⟨x, hx⟩ => ⟨fun _ => x, fun i => Fin.elim0 i, fun _ => hx⟩⟩
  let restPiece : Rest → CoverPiece D
    | .inl b => P₀ b.val
    | .inr N => P₁ N
  have hrest (a : Rest) : P (.inr (.inl (en a))) = restPiece a := by
    simp [P, restPiece]
  have hrestCover (a : Rest) :
      ExpandedCoverSpec.expandedCover I (restPiece a).parent (restPiece a).tables := by
    rcases a with b | N
    · exact hP₀ _
    · exact (hP₁ N).isExpandedCover
  have hrestComp (a : Rest) :
      (restPiece a).tables.CompatibleSpec (fun x => A ((restPiece a).parent x)) := by
    rcases a with b | N
    · exact hJc _
    · exact NormalizedInstance.compatibleInstance N.val
  have hK : ∀ i, ExpandedCoverSpec.expandedCover I (p i) (M i) := by
    rintro (_ | (i | _))
    · exact hP₀ last
    · exact hrestCover (en.symm i)
    · exact fun i => Fin.elim0 i
  have hcomp : ∀ i, (M i).CompatibleSpec (fun x => A (p i x)) := by
    rintro (_ | (i | _))
    · exact hJc last
    · exact hrestComp (en.symm i)
    · exact fun i => Fin.elim0 i
  have hexclude (b : Block U σ) : ∃ i,
      ¬ ((M i).capSpec (fun x => blockClosure I U σ b (p i x))).SolvableSpec := by
    rcases (hclosure.2 b).2.2 with he | ⟨hne, _⟩
    · exact ⟨.inr (.inr ()), fun h => (hPz b).mp h |>.ne_empty (he z)⟩
    · let β : LiveBlock I U σ := ⟨b, fun x => (hne x).1⟩
      by_cases hw : β ∈ witnessBlocks I U σ F K
      · let γ : B := ⟨β, hw⟩
        rcases hstop γ with hl | ⟨a, ha, hn⟩
        · exact ⟨j₀, hl⟩
        · let a' : Rest := .inl ⟨a, ha⟩
          refine ⟨.inr (.inl (en a')), ?_⟩
          exact (congrArg (fun G => ¬ solves b G) (hrest a')).mpr hn
      · have hb : ∃ N : Others, ¬ β ∈ admittedBlocks I U σ N.val.toInstance := by
          by_contra! ha
          exact hw ⟨fun N hNF hNK => ha ⟨N, Or.inl ⟨hNF, hNK⟩⟩,
            fun N hKN => ha ⟨N, Or.inr hKN⟩⟩
        obtain ⟨N, hN⟩ := hb
        let a' : Rest := .inr N
        refine ⟨.inr (.inl (en a')), ?_⟩
        exact (congrArg (fun G => ¬ solves b G) (hrest a')).mpr hN
  have hrestLast (a : Rest) : solves last.val.val (restPiece a) := by
    rcases a with b | N
    · exact hlast b.val b.property
    · rcases N.property with ⟨hNF, hNK⟩ | hKN
      · exact last.property.1 N.val hNF hNK
      · exact last.property.2 N.val hKN
  have hothers : ∀ i, i ≠ j₀ →
      ((M i).capSpec (fun x => blockClosure I U σ last.val.val (p i x))).SolvableSpec := by
    rintro (_ | (i | _)) hi
    · exact (hi rfl).elim
    · exact hrestLast (en.symm i)
    · exact (hPz _).mpr (last.val.property z)
  obtain ⟨Y', hY', e, H, hsub, hlinked, hbridge, hnonsub⟩ := hJsub last
  letI : Finite Y' := hY'
  exact assemble_cover p L hI hU hL M hK hcomp hexclude j₀ last.val.val hothers
    (hJcr last) e H hsub hlinked hbridge hnonsub

end TopicsUA.CSP
