import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_01

namespace PC2D1.FND04.Evidence.Reading
open PC2D1.FND04.Binding (Ptr Var Raw lookup lookup_none)
universe u
variable {Atom : Type u} {Γ Δ : Ctx Atom} {A B : Ty Atom}

@[simp] theorem back (d : Deduction Γ A) : d.term.proofTree = d := by
  induction d <;> simp [Deduction.term, Tm.proofTree, *]

@[simp] theorem forth (t : Tm Γ A) : t.proofTree.term = t := by
  induction t <;> simp [Deduction.term, Tm.proofTree, *]

@[simp] theorem encode (d : Deduction Γ A) : d.tree = d.term.expr.raw := by
  induction d <;> simp [Deduction.term, Tm.expr, Expr.raw, Deduction.tree, *]

theorem reflectAlpha (s t : Tm Γ A) : s.proofTree.Alpha t.proofTree ↔ s.Alpha t := by
  simp [Deduction.Alpha]

theorem inverse : ReadingExpected.inverse.{u} := by
  intro Atom Γ A
  exact ⟨back, forth, reflectAlpha⟩

theorem toBeta {d r : Deduction Γ A} (h : Detour d r) : Beta d.term r.term := by
  induction h with
  | fstPair s t => exact .fstPair s.term t.term
  | sndPair s t => exact .sndPair s.term t.term
  | applyLam h => apply Beta.applyLam; simpa [Cut, Instantiates] using h
  | pairLeft t _ ih => exact .pairLeft t.term ih
  | pairRight s _ ih => exact .pairRight s.term ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | lam _ ih => exact .lam ih
  | appLeft a _ ih => exact .appLeft a.term ih
  | appRight f _ ih => exact .appRight f.term ih
  | alpha h _ k ih => exact .alpha h ih k

theorem fromBeta {s t : Tm Γ A} (h : Beta s t) : Detour s.proofTree t.proofTree := by
  induction h with
  | fstPair s t => exact .fstPair s.proofTree t.proofTree
  | sndPair s t => exact .sndPair s.proofTree t.proofTree
  | applyLam h => apply Detour.applyLam; simpa [Cut, Instantiates] using h
  | pairLeft t _ ih => exact .pairLeft t.proofTree ih
  | pairRight s _ ih => exact .pairRight s.proofTree ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | lam _ ih => exact .lam ih
  | appLeft a _ ih => exact .appLeft a.proofTree ih
  | appRight f _ ih => exact .appRight f.proofTree ih
  | alpha h _ k ih => exact .alpha ((reflectAlpha _ _).mpr h) ih ((reflectAlpha _ _).mpr k)

theorem detours : ReadingExpected.detours.{u} := by
  intro Atom Γ A d r
  exact ⟨toBeta, fun h => by simpa using fromBeta h⟩

theorem lookupType {x : Nat} (h : (x,A) ∈ Γ.entries) (k : (x,B) ∈ Γ.entries) : A = B :=
  congrArg Prod.snd (List.inj_on_of_nodup_map Γ.distinct h k rfl)

abbrev Stack := List (Var Unit)
abbrev P (Atom : Type u) := Ptr Unit (Label Atom)

def leaf (x : Nat) (J : Stack) : P Atom :=
  (Raw.var ((),x) : Tree Atom).erase J

-- Only used on already typed trees. Off-domain values are arbitrary.
def recover (F : Nat → Ty Atom) : P Atom → List (Ty Atom) → Ty Atom
  | .free v, _ => F v.2
  | .bound _ i, D => D[i]?.getD .one
  | .node _ l (n := n) _ _ c, D =>
    let read := fun (i : Nat) (E : List (Ty Atom)) =>
      if h : i < n then recover F (c ⟨i,h⟩) E else .one
    match l with
    | .star => .one
    | .pair => .prod (read 0 D) (read 1 D)
    | .lam A => .arr A (read 0 (A :: D))
    | .fst => match read 0 D with | .prod A _ => A | _ => .one
    | .snd => match read 0 D with | .prod _ B => B | _ => .one
    | .app => match read 0 D with | .arr _ B => B | _ => .one

theorem different {x y : Nat} (h : Γ.Fresh x) (m : (y,A) ∈ Γ.entries) : y ≠ x := by
  rintro rfl
  exact h (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem recoverTyped (F : Nat → Ty Atom) (t : Tm Γ A) (J : Stack) (D : List (Ty Atom))
    (ok : ∀ x B, (x,B) ∈ Γ.entries → recover F (leaf x J) D = B) :
    recover F (t.expr.raw.erase J) D = A := by
  induction t generalizing J D with
  | var x h => exact ok x _ h
  | lam x A h t ih =>
    change Ty.arr A (recover F (t.expr.raw.erase (((),x)::J)) (A::D)) = _
    congr 1
    apply ih
    intro y B m
    rcases List.mem_cons.mp m with e|m
    · cases e; simp [leaf, Raw.erase, lookup, recover]
    have ne := different h m
    have z := ok y B m
    cases eq : lookup ((),y) J with
    | none | some => simp [leaf, Raw.erase, lookup, ne, eq, recover] at z ⊢; exact z
  | star => rfl
  | pair s t i j =>
    exact congrArg₂ Ty.prod (i J D ok) (j J D ok)
  | fst p i | snd p i | app p _ i _ =>
    simp [Tm.expr, Expr.raw, binary, Raw.erase, recover, PC2D1.FND04.Binding.visible, i J D ok]

theorem uniqueType : ReadingExpected.uniqueType.{u} := by
  classical
  rintro Atom Γ A B e ⟨s,h⟩ ⟨t,k⟩
  let F := fun x => if m : ∃ D, (x,D) ∈ Γ.entries then m.choose else Ty.one
  have ok : ∀ x D, (x,D) ∈ Γ.entries → recover F (leaf x []) [] = D := by
    intro x D m
    change F x = D
    unfold F
    rw [dif_pos (show ∃ E, (x,E) ∈ Γ.entries from ⟨_,m⟩)]
    exact lookupType (Γ := Γ) (Exists.choose_spec (show ∃ E, (x,E) ∈ Γ.entries from ⟨_,m⟩)) m
  have eq : s.expr.raw.erase [] = t.expr.raw.erase [] := Eq.trans h (Eq.symm k)
  exact (recoverTyped F s [] [] ok).symm.trans
    ((congrArg (fun p => recover F p []) eq).trans (recoverTyped F t [] [] ok))

def Avoids (J : Stack) (Γ : Ctx Atom) : Prop :=
  ∀ x A, (x,A) ∈ Γ.entries → ((),x) ∉ J

-- Test variables under every further pair of fresh binder stacks.
def Fits (Γ Δ : Ctx Atom) (J K : Stack) (f : Var Unit → P Atom) : Prop :=
  ∀ (L M : Stack) (Θ : Ctx Atom), L.length = M.length →
    Avoids L Γ → Avoids M Δ → Δ.entries ⊆ Θ.entries →
    ∀ x A, (x,A) ∈ Γ.entries → ∃ t : Tm Θ A,
      t.expr.raw.erase (M ++ K) = (leaf x (L ++ J)).graft f

theorem pushAvoid {x : Nat} {h : Γ.Fresh x} {L : Stack}
    (a : Avoids L (Γ.extend x A h)) : Avoids (L ++ [((),x)]) Γ := by
  intro y B m
  simp [a y B (List.mem_cons_of_mem _ m), different h m]

theorem atDepth {x : Nat} {J : Stack} (hx : ((),x) ∉ J) (K : Stack) :
    lookup ((),x) (J ++ ((),x)::K) = some J.length := by
  induction J with
  | nil => simp [lookup]
  | cons y J ih =>
    simp at hx
    simp [lookup, hx.1, ih hx.2]

theorem liftFits {J K : Stack} {f : Var Unit → P Atom} (ok : Fits Γ Δ J K f)
    {x y : Nat} (hx : Γ.Fresh x) (hy : Δ.Fresh y) (A : Ty Atom) :
    Fits (Γ.extend x A hx) (Δ.extend y A hy) (((),x)::J) (((),y)::K) f := by
  intro L M Θ len a b sub z D m
  rcases List.mem_cons.mp m with e|m
  · cases e
    refine ⟨.var y (sub List.mem_cons_self), ?_⟩
    have l := a _ _ List.mem_cons_self
    have r := b _ _ List.mem_cons_self
    simp [Tm.expr, Expr.raw, leaf, Raw.erase, atDepth l, atDepth r, len, Ptr.graft]
  · simpa using ok (L ++ [((),x)]) (M ++ [((),y)]) Θ (by simp [len])
      (pushAvoid a) (pushAvoid b) (fun _ h => sub (List.mem_cons_of_mem _ h)) z D m

theorem freshName (Γ : Ctx Atom) : ∃ x, Γ.Fresh x := by
  let l := Γ.entries.map Prod.fst
  by_cases h : l = []
  · exact ⟨0, by change 0 ∉ l; simp [h]⟩
  refine ⟨l.max h + 1, fun m => ?_⟩
  exact Nat.not_succ_le_self _ (List.le_max_of_mem (l := l) m)

theorem plug (t : Tm Γ A) (J K : Stack) (f : Var Unit → P Atom)
    (ok : Fits Γ Δ J K f) :
    ∃ r : Tm Δ A, r.expr.raw.erase K = (t.expr.raw.erase J).graft f := by
  induction t generalizing Δ J K with
  | var x m =>
    exact ok [] [] Δ rfl (by simp [Avoids]) (by simp [Avoids])
      (fun _ h => h) x _ m
  | star =>
    refine ⟨.star, ?_⟩
    simp only [Tm.expr, Expr.raw, Raw.erase, Ptr.graft]
    congr 1; funext i; exact Fin.elim0 i
  | lam x A h t ih =>
    obtain ⟨y,k⟩ := freshName Δ
    obtain ⟨u,e⟩ := ih _ _ (liftFits ok h k A)
    refine ⟨.lam y A k u, ?_⟩
    simp only [Tm.expr, Expr.raw, Raw.erase, Ptr.graft]
    congr 1; funext i; exact e
  | fst p ih =>
    obtain ⟨q,e⟩ := ih _ _ ok
    refine ⟨.fst q, ?_⟩
    simp only [Tm.expr, Expr.raw, Raw.erase, Ptr.graft]
    congr 1; funext i; exact e
  | snd p ih =>
    obtain ⟨q,e⟩ := ih _ _ ok
    refine ⟨.snd q, ?_⟩
    simp only [Tm.expr, Expr.raw, Raw.erase, Ptr.graft]
    congr 1; funext i; exact e
  | pair s t ih j =>
    obtain ⟨u,e⟩ := ih _ _ ok
    obtain ⟨v,g⟩ := j _ _ ok
    refine ⟨.pair u v, ?_⟩
    simp only [Tm.expr, Expr.raw, binary, Raw.erase, Ptr.graft]
    congr 1; funext i
    by_cases h : i.val = 0
    · simp only [h, if_true]; exact e
    · simp only [h, if_false]; exact g
  | app s t ih j =>
    obtain ⟨u,e⟩ := ih _ _ ok
    obtain ⟨v,g⟩ := j _ _ ok
    refine ⟨.app u v, ?_⟩
    simp only [Tm.expr, Expr.raw, binary, Raw.erase, Ptr.graft]
    congr 1; funext i
    by_cases h : i.val = 0
    · simp only [h, if_true]; exact e
    · simp only [h, if_false]; exact g

theorem underStack (t : Tm Γ A) (sub : Γ.entries ⊆ Δ.entries) (K : Stack)
    (a : Avoids K Γ) : ∃ r : Tm Δ A, r.expr.raw.erase K = t.expr.raw.pointers := by
  have ok : Fits Γ Δ [] K Ptr.free := by
    intro L M Θ _ b c s x D m
    refine ⟨.var x (s (sub m)), ?_⟩
    have l := (lookup_none _ _).mpr (b x D m)
    have r := (lookup_none ((),x) (M ++ K)).mpr (by simp [c x D (sub m), a x D m])
    simp [Tm.expr, Expr.raw, leaf, Raw.erase, r, l, Ptr.graft]
  simpa only [Ptr.graft_free, Raw.pointers] using plug t [] K Ptr.free ok

theorem weaken : ReadingExpected.weaken.{u} := by
  intro Atom Γ Δ A sub t
  exact underStack t sub [] (by simp [Avoids])

theorem typedImages (t : Tm Γ A) (f : Var Unit → P Atom)
    (images : ∀ x D, (x,D) ∈ Γ.entries → ∃ r : Tm Δ D, r.expr.raw.pointers = f ((),x)) :
    ∃ r : Tm Δ A, r.expr.raw.pointers = t.expr.raw.pointers.graft f := by
  apply plug t [] [] f
  intro L M Θ _ b c s x D m
  obtain ⟨r,e⟩ := images x D m
  obtain ⟨u,g⟩ := underStack r s M c
  refine ⟨u, ?_⟩
  simp [leaf, Raw.erase, (lookup_none _ _).mpr (b x D m), Ptr.graft, g, e]

theorem substitute : ReadingExpected.substitute.{u} := by
  intro Atom Γ Δ A σ t
  apply typedImages t σ.image
  intro x D m
  have k : ∃ E, (x,E) ∈ Γ.entries := ⟨_,m⟩
  have eq := lookupType (Γ := Γ) m k.choose_spec
  subst D
  exact ⟨σ x _ k.choose_spec, by simp [Assignment.image, k]⟩

theorem imageEq (ρ : Proofs Δ Γ) : proofImage ρ = (readings ρ).image := by
  funext v
  simp [proofImage, Assignment.image, readings]

theorem graft : ReadingExpected.graft.{u} := by
  intro Atom Γ Δ A ρ d
  have corr : ∀ r : Deduction Δ A, Grafts ρ d r ↔ Substitutes (readings ρ) d.term r.term := by
    intro r
    simp [Grafts, Substitutes, imageEq]
  obtain ⟨t,e⟩ := substitute (readings ρ) d.term
  exact ⟨⟨t.proofTree, (corr _).mpr (by simpa using e)⟩, corr⟩

theorem instantiate {x : Nat} {h : Γ.Fresh x} (u : Tm (Γ.extend x A h) B)
    (a : Tm Γ A) : ∃ r, Instantiates u a r := by
  unfold Instantiates
  apply typedImages
  intro y D m
  rcases List.mem_cons.mp m with e|m
  · cases e
    exact ⟨a, by simp⟩
  · refine ⟨.var y m, ?_⟩
    simp [different h m, Tm.expr, Expr.raw, Raw.pointers, Raw.erase, lookup]

theorem discharge : ReadingExpected.discharge.{u} := by
  intro Atom Γ A B x h d a
  obtain ⟨t,e⟩ := instantiate d.term a.term
  exact ⟨t.proofTree, by simpa [Cut, Instantiates] using e⟩

end PC2D1.FND04.Evidence.Reading
