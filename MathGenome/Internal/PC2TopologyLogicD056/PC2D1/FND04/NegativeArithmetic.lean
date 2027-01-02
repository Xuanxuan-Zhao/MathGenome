import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.NegativeArithmetic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.HAEquality
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.NegativeArithmetic
open HA Negative Arithmetic Deductions FOL FirstOrder
open private Deductions.Insertion.renameProof Deductions.Insertion.supply from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
open private Negative.classicalRules from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_05
open private Negative.genSelf Negative.specializeSelf from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_04

variable {P : List Nat} {A B C D : Form P} {S T : Set (Form P)} {k : Bool}
private abbrev Ctx (P : List Nat) := Context (lang P) true

theorem assumptionOf (h : A ∈ S) : Derives k S A :=
  ⟨[(0,A)], by simpa using h, ⟨⟨_, by simp [Distinct], .hyp (.head _)⟩⟩⟩

private theorem relabel {Γ Δ : Ctx P} {p} (h : Checks k Γ p A) (f : Nat → Nat)
    (sub : ∀ i B, (i,B) ∈ Γ → (f i,B) ∈ Δ) : ∃ q, Checks k Δ q A := by
  obtain ⟨d,t⟩ := Deductions.Insertion.renameProof h f
  obtain ⟨_,hn,lo,_⟩ := Deductions.Insertion.supply Δ Language.Term.var d d
  exact ⟨_,t hn lo sub⟩

theorem modus (f : Derives k S (A.imp B)) (a : Derives k S A) : Derives k S B := by
  obtain ⟨Γ,hΓ,⟨⟨p,hp,fp⟩⟩⟩ := f
  obtain ⟨Δ,hΔ,⟨⟨q,hq,aq⟩⟩⟩ := a
  let l := fun i : Nat => 2*i
  let r := fun i : Nat => 2*i+1
  let mapLabel := fun (g : Nat → Nat) (u : Nat × Form P) => (g u.1,u.2)
  let Ω := Γ.map (mapLabel l) ++ Δ.map (mapLabel r)
  have hd : Distinct Ω := by
    unfold Distinct
    rw [List.map_append,List.nodup_append']
    change ((Γ.map (mapLabel l)).map Prod.fst).Nodup ∧ _
    have eq (g : Nat → Nat) (M : Ctx P) :
        (M.map (mapLabel g)).map Prod.fst = (M.map Prod.fst).map g := by
      rw [List.map_map,List.map_map]; rfl
    rw [eq,eq]
    refine ⟨List.Nodup.map (by intro i j h; unfold l at h; omega) hp,
      List.Nodup.map (by intro i j h; unfold r at h; omega) hq, ?_⟩
    intro i hi hj
    obtain ⟨j,_,hj'⟩ := List.mem_map.mp hi
    obtain ⟨m,_,hm⟩ := List.mem_map.mp hj
    unfold l at hj'
    unfold r at hm
    omega
  obtain ⟨_,u⟩ := relabel (Δ := Ω) fp l (fun i E h =>
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,h,rfl⟩)))
  obtain ⟨_,v⟩ := relabel (Δ := Ω) aq r (fun i E h =>
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,h,rfl⟩)))
  refine ⟨Ω,?_,⟨⟨_,hd,.app u v⟩⟩⟩
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact hΓ j hj
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact hΔ j hj

theorem cutSet (h : Derives k S A) (sub : ∀ E ∈ S, Derives k T E) : Derives k T A := by
  obtain ⟨Γ,hΓ,⟨⟨p,hd,hp⟩⟩⟩ := h
  induction Γ generalizing A p with
  | nil => exact ⟨[],by simp,⟨⟨p,hd,hp⟩⟩⟩
  | cons u Γ ih =>
    obtain ⟨i,E⟩ := u
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hd
    exact modus (ih (fun j hj => hΓ j (.tail _ hj)) _ ht (.lam hi hp))
      (sub E (hΓ _ (.head _)))

open private HAEquality.ctx HAEquality.D HAEquality.finish HAEquality.atTerms
  HAEquality.casesD HAEquality.lam HAEquality.hyp HAEquality.ind HAEquality.alt
  HAEquality.predEx HAEquality.row HAEquality.dec HAEquality.E HAEquality.fvZero
  HAEquality.fvSucc from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.HAEquality
open HAEquality
private abbrev Arr (A B : Form P) := HAEquality.D (HAEquality.ctx P) (A.imp B)

private theorem liftArr {Γ : Ctx P} (h : Arr A B) (hd : Distinct Γ)
    (sub : ∀ u ∈ HAEquality.ctx P, u ∈ Γ) : ∃ p, Checks false Γ p (A.imp B) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨_,_,_,hq⟩ := Insertion.weakening (p := p) (Γ := HAEquality.ctx P) (A := A.imp B)
    (k := false) ⟨by simp [Distinct,HAEquality.ctx],hp⟩ hd sub 0
  exact ⟨_,hq⟩

local macro "labels" : tactic => `(tactic| simp [Distinct,Available,HAEquality.ctx])

private theorem mapAnd (h : Arr A C) (g : Arr B D) : Arr (A.conj B) (C.conj D) := by
  apply HAEquality.lam 4 (by labels)
  obtain ⟨_,f⟩ := liftArr (Γ := (4,A.conj B)::HAEquality.ctx P) h (by labels) (fun _ hu => .tail _ hu)
  obtain ⟨_,t⟩ := liftArr (Γ := (4,A.conj B)::HAEquality.ctx P) g (by labels) (fun _ hu => .tail _ hu)
  exact ⟨_,.pair (.app f (.fst (.hyp (.head _)))) (.app t (.snd (.hyp (.head _))))⟩

private theorem mapArrow (h : Arr C A) (g : Arr B D) : Arr (A.imp B) (C.imp D) := by
  apply HAEquality.lam 4 (by labels)
  apply HAEquality.lam 5 (by labels)
  let Γ := (5,C)::(4,A.imp B)::HAEquality.ctx P
  obtain ⟨_,f⟩ := liftArr (Γ := Γ) h (by unfold Γ; labels) (fun _ hu => .tail _ (.tail _ hu))
  obtain ⟨_,t⟩ := liftArr (Γ := Γ) g (by unfold Γ; labels) (fun _ hu => .tail _ (.tail _ hu))
  exact ⟨_,.app t (.app (.hyp (.tail _ (.head _))) (.app f (.hyp (.head _))))⟩

private theorem mapForall (x : Nat) (h : Arr A B) : Arr (.all x A) (.all x B) := by
  apply HAEquality.lam 4 (by labels)
  obtain ⟨_,f⟩ := liftArr (Γ := (4,Formula.all x A)::HAEquality.ctx P) h (by labels) (fun _ hu => .tail _ hu)
  have hf : Fresh x ((4,Formula.all x A)::HAEquality.ctx P) := by
    simp [Fresh,HAEquality.ctx,HAEquality.ind,HAEquality.row,HAEquality.dec,HAEquality.predEx,HAEquality.alt,HAEquality.E,Formula.neg,Formula.fv,HAEquality.fvZero,HAEquality.fvSucc]
    exact fun a b => ⟨a,b⟩
  exact ⟨_,Negative.genSelf hf (.app f (Negative.specializeSelf (x := x) (.hyp (.head _))))⟩

private theorem doubleIn (A : Form P) : Arr A A.neg.neg := by
  exact HAEquality.lam 4 (by labels) (HAEquality.lam 5 (by labels)
    ⟨_,.app (A := A) (.hyp (.head _)) (.hyp (.tail _ (.head _)))⟩)

private theorem eqOut (s t : Tm P) : Arr (HAEquality.E s t).neg.neg (HAEquality.E s t) := by
  refine HAEquality.casesD (HAEquality.atTerms s t) 4 (by labels)
    (HAEquality.lam 5 (by labels) (HAEquality.hyp 4 (by simp))) ?_
  apply HAEquality.lam 5 (by labels)
  exact ⟨_,.abort (.app (A := (HAEquality.E s t).neg) (.hyp (.head _))
    (.hyp (.tail _ (.head _))))⟩

private theorem negOut (A : Form P) : Arr A.neg.neg.neg A.neg := by
  apply HAEquality.lam 4 (by labels)
  apply HAEquality.lam 5 (by labels)
  exact ⟨_,.app (A := A.neg.neg) (.hyp (.tail _ (.head _))) (.lam (i := 6)
    (by labels) (.app (A := A) (.hyp (.head _)) (.hyp (.tail _ (.head _)))))⟩

private theorem equivFrom {extra : Set (Form P)}
    (base : ∀ E ∈ extra, Arr E (translate E) ∧ Arr (translate E) E)
    (h : NegativeFrom extra A) : Arr A (translate A) ∧ Arr (translate A) A := by
  induction h with
  | equal s t => exact ⟨doubleIn _,eqOut s t⟩
  | bot =>
    have hb : Arr (P := P) .bot .bot := HAEquality.lam 4 (by labels) ⟨_,.hyp (.head _)⟩
    exact ⟨hb,hb⟩
  | base h => exact base _ h
  | conj _ _ f g => exact ⟨mapAnd f.1 g.1,mapAnd f.2 g.2⟩
  | imp _ _ f g => exact ⟨mapArrow f.2 g.1,mapArrow f.1 g.2⟩
  | all x _ f => exact ⟨mapForall x f.1,mapForall x f.2⟩

theorem negativeEquiv (A : Form []) (h : HA.Negative A) :
    HA.HA ∅ (A.imp (translate A)) ∧ HA.HA ∅ ((translate A).imp A) := by
  obtain ⟨f,g⟩ := equivFrom (extra := ∅) (by simp) h
  exact ⟨HAEquality.finish f,HAEquality.finish g⟩

theorem negativeXEquiv (A : Form [1]) (h : NegativeX A) :
    HAX ∅ (A.imp (translate A)) ∧ HAX ∅ ((translate A).imp A) := by
  have base : ∀ E ∈ {E | ∃ t, E = (HA.X t).neg},
      Arr E (translate E) ∧ Arr (translate E) E := by
    rintro _ ⟨t,rfl⟩
    exact ⟨doubleIn (HA.X t).neg,negOut (HA.X t)⟩
  obtain ⟨f,g⟩ := equivFrom base h
  exact ⟨HAEquality.finish f,HAEquality.finish g⟩

theorem translateClosure (A : Form P) :
    translate (universalClosure A) = universalClosure (translate A) := by
  unfold universalClosure
  rw [Negative.free]
  generalize A.fv.sort (· ≤ ·) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr,translate,ih]

theorem translateInduction (x : Nat) (A : Form P) :
    translate (HA.inductionAxiom x A) = HA.inductionAxiom x (translate A) := by
  simp only [HA.inductionAxiom,translateClosure,translate,Formula.inst,Negative.substitution]

private theorem basicNegative (h : A ∈ basic P) : NegativeFrom ∅ A := by
  simp only [basic,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .all _ (.imp (.equal _ _) .bot)
  · exact .all _ (.all _ (.imp (.equal _ _) (.equal _ _)))
  · exact .all _ (.equal _ _)
  · exact .all _ (.all _ (.equal _ _))
  · exact .all _ (.equal _ _)
  · exact .all _ (.all _ (.equal _ _))

theorem translatedAxiom (h : A ∈ axioms P) : derives false ∅ (translate A) := by
  rcases h with hb|⟨x,E,rfl⟩
  · have f := (equivFrom (by simp) (basicNegative hb)).1
    exact modus (HAEquality.finish f) (assumptionOf (.inl (.inl hb)))
  · rw [translateInduction]
    exact assumptionOf (.inl (.inr ⟨x,translate E,rfl⟩))

theorem comparison (Γ : Set (Form P)) (C : Form P) :
    derives true Γ C ↔ derives false (translate '' Γ) (translate C) := by
  constructor
  · intro h
    apply cutSet ((Negative.consequence _ _).mp h)
    rintro _ ⟨E,he,rfl⟩
    rcases he with ha|hg
    · apply cutSet (translatedAxiom ha)
      intro B hB
      exact assumptionOf (.inl (by simpa using hB))
    · exact assumptionOf (.inr ⟨E,hg,rfl⟩)
  · rintro ⟨Δ,hΔ,⟨⟨p,hd,hp⟩⟩⟩
    have pure {E : Form P} (d : Nonempty (Deduction true [] E)) : derives true Γ E :=
      ⟨[],by simp,d⟩
    apply modus (pure (Negative.recovery C).2)
    have hc : Derives true (axioms P ∪ translate '' Γ) (translate C) :=
      ⟨Δ,hΔ,⟨⟨p,hd,Negative.classicalRules hp⟩⟩⟩
    apply cutSet hc
    rintro B (hb|⟨E,he,rfl⟩)
    · exact assumptionOf (.inl hb)
    · exact modus (pure (Negative.recovery E).1) (assumptionOf (.inr he))

end PC2D1.FND04.NegativeArithmetic
