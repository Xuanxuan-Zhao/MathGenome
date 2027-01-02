import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ReadSequent
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_01

namespace PC2D1.FND04.C01_02
open FirstOrder FOL Sequents Deductions Structural ReadSequent
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)] {Γ Δ Ξ Λ : Finset (Pure L)}
  {A B C : Pure L} {a x : Nat} {k : Bool}

private def Single (k : Bool) (Γ : Finset (Pure L)) (A : Pure L) :=
  match k with
  | false => LJ true Γ A
  | true => LK true Γ {A}

private theorem wkK (p : LK true Γ Δ) (h : Γ ⊆ Ξ) (g : Δ ⊆ Λ) :
    Nonempty (LK true Ξ Λ) := by
  obtain ⟨q,_⟩ := weakenK p ∅ h g
  exact ⟨q⟩

private theorem wk (p : Single k Γ A) (h : Γ ⊆ Ξ) : Nonempty (Single k Ξ A) := by
  cases k
  · obtain ⟨q,_⟩ := weakenJ p ∅ h
    exact ⟨q⟩
  · exact wkK p h (by exact Finset.Subset.refl _)

private theorem cutK (p : LK true Γ {A}) (q : LK true (insert A Γ) Δ) :
    Nonempty (LK true Γ Δ) := by
  have d := LK.cut (Δ := ∅) rfl A p q
  rw [Finset.union_idempotent, Finset.empty_union] at d
  exact ⟨d⟩

private theorem cut (p : Single k Γ A) (q : Nonempty (Single k (insert A Γ) B)) :
    Nonempty (Single k Γ B) := by
  obtain ⟨q⟩ := q
  cases k
  · have d := LJ.cut rfl A p q
    rw [Finset.union_idempotent] at d
    exact ⟨d⟩
  · exact cutK p q

private theorem allowJ (p : LJFree Γ A) : Nonempty (LJ true Γ A) := by
  induction p with
  | leaf h => exact ⟨.leaf h⟩
  | conjL h _ p => exact ⟨.conjL h p.some⟩
  | conjR _ _ p q => exact ⟨.conjR p.some q.some⟩
  | disjL h _ _ p q => exact ⟨.disjL h p.some q.some⟩
  | disjR₁ _ p => exact ⟨.disjR₁ p.some⟩
  | disjR₂ _ p => exact ⟨.disjR₂ p.some⟩
  | impL h _ _ p q => exact ⟨.impL h p.some q.some⟩
  | impR _ p => exact ⟨.impR p.some⟩
  | allL h t _ p => exact ⟨.allL h t p.some⟩
  | allR a h _ p => exact ⟨.allR a h p.some⟩
  | exL h a f _ p => exact ⟨.exL h a f p.some⟩
  | exR t _ p => exact ⟨.exR t p.some⟩
  | cut h => cases h

private theorem allowK (p : LKFree Γ Δ) : Nonempty (LK true Γ Δ) := by
  induction p with
  | leaf h => exact ⟨.leaf h⟩
  | conjL h _ p => exact ⟨.conjL h p.some⟩
  | conjR h _ _ p q => exact ⟨.conjR h p.some q.some⟩
  | disjL h _ _ p q => exact ⟨.disjL h p.some q.some⟩
  | disjR h _ p => exact ⟨.disjR h p.some⟩
  | impL h _ _ p q => exact ⟨.impL h p.some q.some⟩
  | impR h _ p => exact ⟨.impR h p.some⟩
  | allL h t _ p => exact ⟨.allL h t p.some⟩
  | allR h a f _ p => exact ⟨.allR h a f p.some⟩
  | exL h a f _ p => exact ⟨.exL h a f p.some⟩
  | exR h t _ p => exact ⟨.exR h t p.some⟩
  | cut h => cases h

private theorem idK (h : A ∈ Γ) (g : A ∈ Δ) : Nonempty (LK true Γ Δ) :=
  allowK (identityK h g).some

private theorem idJ (h : A ∈ Γ) : Nonempty (LJ true Γ A) :=
  allowJ (identityJ h).some

private theorem changeAlpha (p : Single k Γ A) (h : A.Alpha B) :
    Nonempty (Single k Γ B) := by
  cases k
  · obtain ⟨q,_⟩ := transportJ (Ξ := Γ) (D := B) p Language.Term.var ∅
      (coversId (Finset.Subset.refl _)) (by rwa [SubProof.identity])
    exact ⟨q⟩
  · have r : Covers Language.Term.var ({A} : Finset (Pure L)) {B} := by
      intro D hd
      rw [Finset.mem_singleton.mp hd, SubProof.identity]
      exact ⟨B,by simp,h⟩
    obtain ⟨q,_⟩ := transportK (Ξ := Γ) p Language.Term.var ∅
      (coversId (Finset.Subset.refl _)) r
    exact ⟨q⟩

private def support (G : Deductions.Context L false) := (G.map Prod.snd).toFinset

@[simp] private theorem support_cons (G : Deductions.Context L false) (i : Nat) (A : Pure L) :
    support ((i,A)::G) = insert A (support G) := by simp [support]

private theorem fresh {G : Deductions.Context L false} (h : Fresh a G) :
    a ∉ params (support G) := by
  intro ha
  obtain ⟨D,hd,hm⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  exact h z hz hm

private theorem freshEx (f : a ∉ params Γ) (g : a ∉ A.fv) (h : a ∉ C.fv) :
    a ∉ params (insert A Γ) ∪ C.fv := by
  simp [params] at f ⊢
  exact ⟨g,f,h⟩

private theorem raa (p : LK true (insert A.neg Γ) {Formula.bot}) :
    Nonempty (LK true Γ {A}) := by
  have em : LK true Γ (insert A.neg {A}) :=
    .impR (A := A) (B := .bot) (by simp [Formula.neg])
      (idK (Finset.mem_insert_self A Γ) (by simp)).some
  have q : LK true (insert Formula.bot (insert A.neg Γ)) ∅ := .leaf (.inl (by simp))
  obtain ⟨r⟩ := cutK p q
  have d := LK.cut (Δ := {A}) rfl A.neg em r
  rw [Finset.union_idempotent,Finset.union_empty] at d
  exact ⟨d⟩

private theorem single {G : Deductions.Context L false} {t : Tree L false}
    (d : Checks k G t C) : Nonempty (Single k (support G) C) := by
  induction d with
  | hyp h =>
    have m := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.snd) h)
    cases k
    · exact idJ m
    · exact idK m (by simp)
  | pair _ _ p q =>
    cases k
    · exact ⟨LJ.conjR p.some q.some⟩
    · exact ⟨LK.conjR (Finset.mem_singleton_self _)
        (wkK p.some (by simp) (by simp)).some (wkK q.some (by simp) (by simp)).some⟩
  | fst _ p =>
    apply cut p.some
    cases k
    · exact ⟨LJ.conjL (Finset.mem_insert_self ..) (idJ (by simp)).some⟩
    · exact ⟨LK.conjL (Finset.mem_insert_self ..)
        (idK (Finset.mem_insert_self ..) (by simp)).some⟩
  | snd _ p =>
    apply cut p.some
    cases k
    · exact ⟨LJ.conjL (Finset.mem_insert_self ..) (idJ (by simp)).some⟩
    · exact ⟨LK.conjL (Finset.mem_insert_self ..)
        (idK (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) (by simp)).some⟩
  | inl _ p =>
    cases k
    · exact ⟨LJ.disjR₁ p.some⟩
    · exact ⟨LK.disjR (Finset.mem_singleton_self _)
        (wkK p.some (by simp) (by simp)).some⟩
  | inr _ p =>
    cases k
    · exact ⟨LJ.disjR₂ p.some⟩
    · exact ⟨LK.disjR (Finset.mem_singleton_self _)
        (wkK p.some (by simp) (by simp)).some⟩
  | split _ _ _ _ _ p q r =>
    simp only [support_cons] at q r
    apply cut p.some
    cases k
    · exact ⟨LJ.disjL (Finset.mem_insert_self ..)
        (wk q.some (Finset.insert_subset_insert _ (Finset.subset_insert ..))).some
        (wk r.some (Finset.insert_subset_insert _ (Finset.subset_insert ..))).some⟩
    · exact ⟨LK.disjL (Finset.mem_insert_self ..)
        (wk q.some (Finset.insert_subset_insert _ (Finset.subset_insert ..))).some
        (wk r.some (Finset.insert_subset_insert _ (Finset.subset_insert ..))).some⟩
  | lam _ _ p =>
    rw [support_cons] at p
    cases k
    · exact ⟨LJ.impR p.some⟩
    · exact ⟨LK.impR (Finset.mem_singleton_self _) (wkK p.some (by simp) (by simp)).some⟩
  | app _ _ p q =>
    apply cut p.some
    cases k
    · exact ⟨LJ.impL (Finset.mem_insert_self ..)
        (wk q.some (Finset.subset_insert ..)).some (idJ (by simp)).some⟩
    · exact ⟨LK.impL (Finset.mem_insert_self ..)
        (wkK q.some (Finset.subset_insert ..) (by simp)).some
        (idK (Finset.mem_insert_self ..) (by simp)).some⟩
  | abort _ p =>
    apply cut p.some
    cases k
    · exact ⟨LJ.leaf (.inl (by simp))⟩
    · exact ⟨LK.leaf (.inl (by simp))⟩
  | @gen G x B a _ f g _ p =>
    cases k
    · exact ⟨LJ.allR a (by simp [fresh f,g]) p.some⟩
    · exact ⟨LK.allR (Finset.mem_singleton_self _) a
        (by simp [params, g, show a ∉ (support G).biUnion Formula.fv from fresh f])
        (wkK p.some (by simp) (by simp)).some⟩
  | spec t _ p =>
    apply cut p.some
    cases k
    · exact ⟨LJ.allL (Finset.mem_insert_self ..) t (idJ (by simp)).some⟩
    · exact ⟨LK.allL (Finset.mem_insert_self ..) t
        (idK (Finset.mem_insert_self ..) (by simp)).some⟩
  | @pack _ x B t _ _ p =>
    cases k
    · exact ⟨LJ.exR t p.some⟩
    · exact ⟨LK.exR (Finset.mem_singleton_self _) t (wkK p.some (by simp) (by simp)).some⟩
  | @unpack G _ x B a _ _ C _ f g h _ _ p q =>
    rw [support_cons] at q
    apply cut p.some
    obtain ⟨r⟩ := wk q.some (Finset.insert_subset_insert _ (Finset.subset_insert (Formula.ex x B) _))
    have fr := freshEx (fresh f) g h
    cases k
    · exact ⟨LJ.exL (Finset.mem_insert_self ..) a fr r⟩
    · exact ⟨LK.exL (Finset.mem_insert_self ..) a
        (by simpa only [params, Finset.singleton_biUnion] using fr) r⟩
  | raa e _ _ p =>
    subst k
    rw [support_cons] at p
    exact raa p.some
  | refl h => cases h
  | replace h => cases h
  | alpha _ h p => exact changeAlpha p.some h

private theorem translate (d : Derives k ↑Γ C) : Nonempty (Single k Γ C) := by
  obtain ⟨G,h,⟨⟨_,_,p⟩⟩⟩ := d
  apply wk (single p).some
  intro D hd
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  exact h z hz

private theorem entries (xs : List (Pure L)) (h : ∀ A ∈ xs, A ∈ Δ)
    (m : disjunction xs ∈ Γ) : Nonempty (LK true Γ Δ) := by
  induction xs generalizing Γ with
  | nil => exact ⟨.leaf (.inl m)⟩
  | cons A xs ih =>
    cases xs with
    | nil => exact idK (A := A) m (h A (by simp))
    | cons B ys =>
      rw [disjunction] at m
      exact ⟨.disjL m (idK (Finset.mem_insert_self ..) (h A (by simp))).some
        (ih (fun D hd => h D (List.mem_cons_of_mem _ hd)) (Finset.mem_insert_self ..)).some⟩

theorem lj (Γ : Finset (Pure L)) (C : Pure L) :
    Nonempty (LJ true Γ C) ↔ Derives false ↑Γ C :=
  ⟨fun p => ReadSequent.lj p.some, fun d => translate d⟩

theorem lk (Γ Δ : Finset (Pure L)) (xs : List (Pure L)) (h : xs.toFinset = Δ) :
    Nonempty (LK true Γ Δ) ↔ Derives true ↑Γ (disjunction xs) := by
  constructor
  · exact fun p => (reading Γ Δ xs h).mp (ReadSequent.lk p.some)
  · intro d
    apply cutK (A := disjunction xs) (translate d).some
    exact (entries (Δ := Δ) (Γ := insert (disjunction xs) Γ) xs (fun A ha => h ▸ List.mem_toFinset.mpr ha) (Finset.mem_insert_self ..)).some

end PC2D1.FND04.C01_02
