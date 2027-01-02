import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Alpha
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Basic

namespace PC2D1.FND04.Binding
universe u v
variable {S : Type u} {L : Type v} [DecidableEq S]

theorem lookup_none (x : Var S) (Γ : List (Var S)) :
    lookup x Γ = none ↔ x ∉ Γ := by
  induction Γ with
  | nil => simp [lookup]
  | cons y ys ih => by_cases h : x = y <;> simp [lookup, h, ih]

theorem lookup_get {x : Var S} {Γ : List (Var S)} {k : Nat}
    (h : lookup x Γ = some k) : Γ[k]? = some x := by
  induction Γ generalizing k with
  | nil => simp [lookup] at h
  | cons y ys ih =>
    by_cases e : x = y
    · subst y; simp [lookup] at h; subst k; rfl
    simp [lookup,e] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ih hi

theorem get_lookup {x : Var S} {Γ : List (Var S)} {k : Nat}
    (d : Γ.Nodup) (h : Γ[k]? = some x) : lookup x Γ = some k := by
  induction Γ generalizing k with
  | nil => simp at h
  | cons y ys ih =>
    cases k with
    | zero => simp at h; subst y; simp [lookup]
    | succ k =>
      simp at h
      obtain ⟨e,d⟩ := List.nodup_cons.mp d
      have ne : x ≠ y := by rintro rfl; exact e (List.mem_of_getElem? h)
      simp [lookup,ne,ih d h]

theorem Raw.erase_scoped (t : Raw S L) (Γ : List (Var S)) :
    (t.erase Γ).Scoped (Γ.map Prod.fst) := by
  induction t generalizing Γ with
  | var x =>
    simp only [erase]
    split
    · trivial
    · rename_i h; simp [Ptr.Scoped,List.getElem?_map,lookup_get h]
  | node s l a m c ih =>
    simp only [erase,Ptr.Scoped]
    intro i
    simpa [visible,Function.comp_def] using ih i (visible a (m i) ++ Γ)

theorem AlphaProof.wellScoped (t : Raw S L) : t.pointers.Scoped [] :=
  t.erase_scoped []

omit [DecidableEq S] in
theorem visible_mem {b : Nat} {a : Fin b → Var S} {m : Fin b → Bool} {x : Var S}
    (h : x ∈ visible a m) : ∃ i, a i = x := by
  obtain ⟨i,_,e⟩ := List.mem_map.mp h
  exact ⟨i,e⟩

omit [DecidableEq S] in
theorem child_mem {s : S} {l : L} {b n : Nat} {a : Fin b → S}
    {m : Fin n → Fin b → Bool} {c : Fin n → Ptr S L} {i : Fin n} {x : Var S}
    (h : x ∈ (c i).freeLeaves) :
    x ∈ (Ptr.node s l a m c).freeLeaves :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩

private theorem split_inj {b n : Nat} {i j : Fin n} {k r : Nat}
    (e : b + i.val + n*k = b + j.val + n*r) : i = j ∧ k = r := by
  rw [Nat.add_assoc,Nat.add_assoc] at e
  have h := congrArg (· % n) (Nat.add_left_cancel e)
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at h
  have q := Fin.ext h
  subst j
  exact ⟨rfl,Nat.mul_left_cancel (show 0 < n by omega) (Nat.add_left_cancel (Nat.add_left_cancel e))⟩

theorem Ptr.readback_erase (p : Ptr S L) (Γ : List (Var S)) (f : Nat → Nat)
    (sc : p.Scoped (Γ.map Prod.fst)) (d : Γ.Nodup)
    (dis : ∀ x ∈ p.freeLeaves, x ∉ Γ) (inj : Function.Injective f)
    (unused : ∀ x ∈ Γ ++ p.freeLeaves, ∀ k, x.2 ≠ f k) :
    (p.readback Γ f).erase Γ = p := by
  induction p generalizing Γ f with
  | free x =>
    simp [readback,Raw.erase,(lookup_none x Γ).mpr (dis x (by simp [freeLeaves]))]
  | bound s k =>
    simp only [Scoped,List.getElem?_map] at sc
    cases e : Γ[k]? with
    | none => simp [e] at sc
    | some x =>
      simp [e] at sc
      simp [readback,e,Raw.erase,get_lookup d e,sc]
  | @node s l b n a m c ih =>
    let names := fun j : Fin b => (a j, f j.val)
    have ni : Function.Injective names := fun _ _ h => Fin.ext (inj (congrArg Prod.snd h))
    simp only [readback,Raw.erase]
    congr 1
    funext i
    have D : (visible names (m i)).Nodup :=
      ((List.nodup_ofFn.mpr (Function.injective_id)).filter (m i)).map ni
    have N : ∀ x ∈ visible names (m i), ∀ y ∈ Γ ++ (c i).freeLeaves, y ≠ x := by
      intro x hx y hy eq
      obtain ⟨j,rfl⟩ := visible_mem hx
      subst y
      exact unused _ (List.mem_append.mpr ((List.mem_append.mp hy).imp_right child_mem)) j rfl
    apply ih i
    · simpa [visible,Function.comp_def] using sc i
    · exact D.append d (List.disjoint_left.mpr fun x hx hy =>
        N x hx x (List.mem_append_left _ hy) rfl)
    · intro x hx h
      rcases List.mem_append.mp h with h|h
      · exact N x h x (List.mem_append_right _ hx) rfl
      · exact dis x (child_mem hx) h
    · exact fun _ _ h => (split_inj (inj h)).2
    · intro x hx k
      rw [List.append_assoc] at hx
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨j,rfl⟩ := visible_mem h
        exact fun e => absurd (inj (show f j.val = f (b + i.val + n*k) from e)) (by omega)
      · exact unused _ (List.mem_append.mpr ((List.mem_append.mp h).imp_right child_mem)) _

omit [DecidableEq S] in
private theorem high {xs : List (Var S)} {x : Var S} (h : x ∈ xs) (k : Nat) :
    x.2 ≠ (xs.map Prod.snd).foldr Nat.max 0 + 1 + k := by
  suffices x.2 ≤ (xs.map Prod.snd).foldr Nat.max 0 by omega
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem AlphaProof.reconstruct (p : Ptr S L) (A : List (Var S)) (sc : p.Scoped []) :
    (p.realize A).pointers = p := by
  apply Ptr.readback_erase
  · exact sc
  · simp
  · simp
  · exact fun _ _ e => Nat.add_left_cancel e
  · intro x hx
    exact high (List.mem_append_right A (by simpa using hx))

omit [DecidableEq S] in
theorem Ptr.readback_distinct (p : Ptr S L) (Γ : List (Var S)) (f : Nat → Nat)
    (inj : Function.Injective f) :
    (p.readback Γ f).Distinct ∧ ∀ x, (p.readback Γ f).Binds x → ∃ k, x.2 = f k := by
  induction p generalizing Γ f with
  | free | bound => simp [readback,Raw.Distinct,Raw.Binds]
  | @node s l b n a m c ih =>
    let names := fun j : Fin b => (a j, f j.val)
    have sub := fun i => ih i (visible names (m i) ++ Γ)
      (fun k => f (b + i.val + n*k)) (fun _ _ e => (split_inj (inj e)).2)
    simp only [readback,Raw.Distinct,Raw.Binds]
    refine ⟨⟨fun i j e => Fin.ext (inj (congrArg Prod.snd e)), fun i => (sub i).1, ?_, ?_⟩,?_⟩
    · intro i j h
      obtain ⟨k,e⟩ := (sub i).2 _ h
      have := inj (show f j.val = f (b + i.val + n*k) from e)
      omega
    · intro i j x hi hj
      obtain ⟨k,e⟩ := (sub i).2 x hi
      obtain ⟨r,d⟩ := (sub j).2 x hj
      exact (split_inj (inj (e.symm.trans d))).1
    · rintro x (⟨j,rfl⟩|⟨i,h⟩)
      · exact ⟨j,rfl⟩
      · obtain ⟨k,e⟩ := (sub i).2 x h
        exact ⟨_,e⟩

theorem AlphaProof.fresh (t : Raw S L) (A : List (Var S)) :
    (t.freshen A).Alpha t ∧ (t.freshen A).Distinct ∧
    ∀ x, (t.freshen A).Binds x → x ∉ A ++ t.pointers.freeLeaves := by
  let top := ((A ++ t.pointers.freeLeaves).map Prod.snd).foldr Nat.max 0
  have d := t.pointers.readback_distinct [] (fun k => top + 1 + k)
    (fun _ _ e => Nat.add_left_cancel e)
  refine ⟨reconstruct _ _ (wellScoped t),d.1,?_⟩
  intro x hx h
  obtain ⟨k,e⟩ := d.2 x hx
  exact high h k e

theorem Rename.erase_eq {Γ Δ : List (Var S)} {t r : Raw S L}
    (h : Rename Γ Δ t r) : t.erase Γ = r.erase Δ := by
  induction h with
  | free h g => simp [Raw.erase,(lookup_none _ _).mpr h,(lookup_none _ _).mpr g]
  | linked e h g => simp [Raw.erase,h,g,e]
  | node e _ ih => simp only [Raw.erase,e,funext ih]

theorem Raw.rename_of_erase (t r : Raw S L) (Γ Δ : List (Var S))
    (h : t.erase Γ = r.erase Δ) : Rename Γ Δ t r := by
  induction t generalizing r Γ Δ with
  | var x =>
    cases r with
    | var y =>
      simp only [erase] at h
      split at h <;> split at h <;> simp at h
      · subst y
        exact .free ((lookup_none _ _).mp ‹_›) ((lookup_none _ _).mp ‹_›)
      · obtain ⟨e,rfl⟩ := h
        exact .linked e (by assumption) (by assumption)
    | node => simp only [erase] at h; split at h <;> contradiction
  | @node s l b n a m c ih =>
    cases r with
    | var => simp only [erase] at h; split at h <;> contradiction
    | @node s' l' b' n' d m' e =>
      simp only [erase,Ptr.node.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,h1,h2,h3⟩ := h
      cases h2
      exact .node (eq_of_heq h1) (fun i => ih i _ _ _ (congrFun (eq_of_heq h3) i))

theorem AlphaProof.renameIff (t r : Raw S L) : t.Alpha r ↔ Rename [] [] t r :=
  ⟨t.rename_of_erase r [] [], Rename.erase_eq⟩

theorem AlphaProof.common (t r : Raw S L) (A : List (Var S)) :
    t.Alpha r ↔ ∃ w, Rename [] [] t w ∧ Rename [] [] r w ∧
      w.Distinct ∧ ∀ x, w.Binds x → x ∉ A ++ t.pointers.freeLeaves := by
  constructor
  · intro h
    obtain ⟨e,d⟩ := fresh t A
    unfold Raw.Alpha at h e
    exact ⟨_,(renameIff _ _).mp e.symm,(renameIff _ _).mp (h.symm.trans e.symm),d⟩
  · rintro ⟨w,a,b,_⟩
    exact a.erase_eq.trans b.erase_eq.symm

def Ptr.decEqTree [DecidableEq L] (p q : Ptr S L) : Decidable (p = q) := by
  cases p with
  | free x => cases q <;> simp only [reduceCtorEq,Ptr.free.injEq] <;> infer_instance
  | bound s k => cases q <;> simp only [reduceCtorEq,Ptr.bound.injEq] <;> infer_instance
  | @node s l b n a m c =>
    cases q with
    | free | bound => exact isFalse (by intro h; cases h)
    | @node t r d k z w e =>
      by_cases h : b = d
      · subst d
        by_cases g : n = k
        · subst k
          letI : ∀ i, Decidable (c i = e i) := fun i => Ptr.decEqTree (c i) (e i)
          exact decidable_of_iff
            (s = t ∧ l = r ∧ a = z ∧ m = w ∧ ∀ i, c i = e i)
            (by simp [Ptr.node.injEq,funext_iff])
        · exact isFalse (by simp [Ptr.node.injEq,g])
      · exact isFalse (by simp [Ptr.node.injEq,h])
termination_by structural p

instance [DecidableEq L] : DecidableEq (Ptr S L) := Ptr.decEqTree
instance [DecidableEq L] (t r : Raw S L) : Decidable (t.Alpha r) :=
  Ptr.decEqTree t.pointers r.pointers
instance (t r : Lam) : Decidable (t.Alpha r) :=
  inferInstanceAs (Decidable (t.raw.Alpha r.raw))

theorem AlphaProof.decision {S : Type u} {L : Type v} [DecidableEq S] [DecidableEq L] :
    ∃ test : Raw S L → Raw S L → Bool, ∀ t r, test t r = true ↔ t.Alpha r :=
  ⟨fun t r => decide (t.Alpha r),fun _ _ => decide_eq_true_iff⟩

theorem lookup_append_some {x : Var S} {Γ : List (Var S)} {k : Nat}
    (h : lookup x Γ = some k) (Δ : List (Var S)) : lookup x (Γ ++ Δ) = some k := by
  induction Γ generalizing k with
  | nil => simp [lookup] at h
  | cons y ys ih =>
    by_cases e : x = y
    · simp [lookup,e] at h ⊢; exact h
    simp [lookup,e] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp [lookup,e,ih hi]

/-- An outer stack avoiding all free leaves leaves the pointers unchanged. -/
theorem Raw.erase_append (t : Raw S L) (Γ Δ : List (Var S))
    (dis : ∀ x ∈ (t.erase Γ).freeLeaves, x ∉ Δ) :
    t.erase (Γ ++ Δ) = t.erase Γ := by
  induction t generalizing Γ with
  | var x =>
    cases e : lookup x Γ with
    | none =>
      have h := dis x (by simp [erase,e,Ptr.freeLeaves])
      have g := (lookup_none x (Γ ++ Δ)).mpr (by simp [(lookup_none _ _).mp e,h])
      simp [erase,g,e]
    | some k => simp [erase,e,lookup_append_some e Δ]
  | node s l a m c ih =>
    simp only [erase] at dis ⊢
    congr 1
    funext i
    rw [← List.append_assoc]
    exact ih i _ (fun x h => dis x (child_mem h))

theorem Raw.replaceNames_erase (t : Raw S L) (σ : Assignment S L) (Γ : List (Var S))
    (outer : ∀ x ∈ Γ, x ∉ σ.avoid)
    (inner : ∀ x, t.Binds x → x ∉ σ.avoid) :
    (t.replaceNames σ).erase Γ = (t.erase Γ).subst σ := by
  induction t generalizing Γ with
  | var x =>
    by_cases hx : x ∈ σ.keys
    · have ex := (lookup_none x Γ).mpr (fun h => outer x h (List.mem_append_left _ hx))
      have h := (σ.value x).erase_append [] Γ (by
        intro y hy h
        exact outer y h (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,hy⟩)))
      simpa [replaceNames,erase,ex,Ptr.subst,Ptr.graft,pointers] using h
    · cases e : lookup x Γ <;>
        simp [replaceNames,σ.outside x hx,erase,e,Ptr.subst,Ptr.graft,pointers,lookup]
  | node s l a m c ih =>
    simp only [replaceNames,erase,Ptr.subst,Ptr.graft]
    congr 1
    funext i
    apply ih i
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact inner x (Or.inl (visible_mem h))
      · exact outer x h
    · exact fun x h => inner x (Or.inr ⟨i,h⟩)

theorem AlphaProof.named (t : Raw S L) (σ : Assignment S L) :
    (t.namedSubst σ).pointers = t.pointers.subst σ := by
  obtain ⟨h,_,d⟩ := fresh t σ.avoid
  unfold Raw.Alpha at h
  rw [← h]
  exact (t.freshen σ.avoid).replaceNames_erase σ [] (by simp)
    (fun x hx hmem => d x hx (List.mem_append_left _ hmem))

theorem AlphaProof.subst (t : Raw S L) (σ : Assignment S L) :
    (t.subst σ).pointers = t.pointers.subst σ := by
  apply reconstruct
  rw [← named]
  exact wellScoped _

end PC2D1.FND04.Binding
