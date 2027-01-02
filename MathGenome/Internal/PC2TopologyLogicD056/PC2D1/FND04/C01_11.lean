import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_10
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.Frames
open FirstOrder PC2D1.FND04.FOL PC2D1.FND04.Deductions
open private N Elim allRanks View view from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_10
universe u v
variable {L : Language.{u,v}} {Γ : Context L false} {p : Tree L false} {A B : Formula L false}

private theorem majorN {E : Frame L} (s : Strategy Γ A Normal p) (hf : Fits Γ E A B)
    (hm : NormalMinors E) : Strategy Γ B Normal (plug E p) :=
  s.lift (plug E) (fun h => .major h hf)
    fun {_} h n => allRanks L A.rank le_rfl h n hf hm

private theorem normalizeTree (h : Checks false Γ p A) : Strategy Γ A Normal p := by
  induction h with
  | hyp h => exact .done (.hyp h) (.neutral .hyp)
  | @pair Γ p q A B _ hq f g =>
    exact f.lift (fun t => .pair t q) (fun m => .pairL m hq) fun {_} u v =>
      g.lift (.pair _) (fun m => .pairR u m) fun {_} w z => .done (.pair u w) (.pair v z)
  | fst _ f => exact majorN f .fst trivial
  | snd _ f => exact majorN f .snd trivial
  | inl _ f =>
    exact f.lift (fun t => .inl t _) (fun m => .inl m)
      fun {_} u v => .done (.inl u) (.inl v)
  | inr _ f =>
    exact f.lift (.inr _) (fun m => .inr m)
      fun {_} u v => .done (.inr u) (.inr v)
  | lam hi _ f =>
    exact f.lift (.lam _ _) (fun m => .lam hi m)
      fun {_} u v => .done (.lam hi u) (.lam v)
  | gen ha hb _ f =>
    exact f.lift (.gen _ _ _) (fun m => .gen ha hb m)
      fun {_} u v => .done (.gen ha hb u) (.gen v)
  | pack _ f =>
    exact f.lift (.pack _ _ _) (fun m => .pack m)
      fun {_} u v => .done (.pack u) (.pack v)
  | spec t _ f => exact majorN f (.spec t) trivial
  | abort _ f => exact majorN f .abort trivial
  | app h _ f g =>
    exact g.lift (.app _) (fun m => .minor h m) fun {_} u v => majorN f (.app u) v
  | @split Γ d i p j q A B C hd hi _ hj hq f g l =>
    exact g.lift (fun t => .split d i t j q) (fun m => .splitL hd hi m hj hq) fun {_} u v =>
      l.lift (.split d i _ j) (fun m => .splitR hd hi u hj m) fun {_} w z =>
        majorN f (.split hi u hj w) ⟨v,z⟩
  | unpack hd ha hb hc hi _ f g =>
    exact g.lift (.unpack _ _ _) (fun m => .unpackBody hd ha hb hc hi m)
      fun {_} u v => majorN f (.unpack ha hb hc hi u) v
  | alpha _ e f => exact f.conv e
  | raa e | refl e | replace e => cases e

theorem normalization (h : Typed false Γ p A) : NormalReduct Γ A p :=
  (normalizeTree h.2).reduct h.1

theorem recorded (h : Checks false Γ p A) : ∃ U S, Record Γ p A U S := by
  induction h with
  | hyp h => exact ⟨_,_,.hyp h⟩
  | pair _ _ f g => exact ⟨_,_,.pair f.choose_spec.choose_spec g.choose_spec.choose_spec⟩
  | fst _ f => exact ⟨_,_,.fst f.choose_spec.choose_spec⟩
  | snd _ f => exact ⟨_,_,.snd f.choose_spec.choose_spec⟩
  | inl _ f => exact ⟨_,_,.inl f.choose_spec.choose_spec⟩
  | inr _ f => exact ⟨_,_,.inr f.choose_spec.choose_spec⟩
  | lam hi _ f => exact ⟨_,_,.lam hi f.choose_spec.choose_spec⟩
  | gen ha hb _ f => exact ⟨_,_,.gen ha hb f.choose_spec.choose_spec⟩
  | pack _ f => exact ⟨_,_,.pack f.choose_spec.choose_spec⟩
  | spec t _ f => exact ⟨_,_,.spec t f.choose_spec.choose_spec⟩
  | abort _ f => exact ⟨_,_,.abort f.choose_spec.choose_spec⟩
  | app _ _ f g => exact ⟨_,_,.app f.choose_spec.choose_spec g.choose_spec.choose_spec⟩
  | split _ hi _ hj _ f g l =>
    exact ⟨_,_,.split f.choose_spec.choose_spec hi g.choose_spec.choose_spec hj l.choose_spec.choose_spec⟩
  | unpack _ ha hb hc hi _ f g =>
    exact ⟨_,_,.unpack f.choose_spec.choose_spec ha hb hc hi g.choose_spec.choose_spec⟩
  | alpha _ e f => exact ⟨_,_,.alpha f.choose_spec.choose_spec e⟩
  | raa e | refl e | replace e => cases e

variable {U W : Context L false} {S : List (Formula L false)} {P : Formula L false → Prop}

private def Leaves (P : Formula L false → Prop) (Γ U : Context L false) :=
  ∀ h ∈ U, h ∈ Γ → P h.2

private theorem Leaves.left (h : Leaves P Γ (U ++ W)) : Leaves P Γ U :=
  fun z hz => h z (List.mem_append_left _ hz)

private theorem Leaves.right (h : Leaves P Γ (U ++ W)) : Leaves P Γ W :=
  fun z hz => h z (List.mem_append_right _ hz)

private theorem Leaves.bind {i : Nat} (h : Leaves P Γ (U.filter (·.1 != i)))
    (hi : Available i Γ) (a : P A) : Leaves P ((i,A)::Γ) U := by
  intro z hz m
  rcases List.mem_cons.mp m with rfl | m
  · exact a
  · apply h z _ m
    refine List.mem_filter.mpr ⟨hz,bne_iff_ne.mpr ?_⟩
    intro e
    exact hi (List.mem_map.mpr ⟨z,m,e⟩)

private theorem Analytic.down (h : Analytic W B A) {D : Formula L false}
    (f : ∀ s, ∃ t, SignedInstance s A t D) : Analytic W B D := by
  rcases h with ⟨s,h⟩ | ⟨z,hz,s,h⟩
  · obtain ⟨t,k⟩ := f s
    exact .inl ⟨t,SubProof.trans h k⟩
  · obtain ⟨t,k⟩ := f s
    exact .inr ⟨z,hz,t,SubProof.trans h k⟩

-- A neutral derivation supplies its own target from its head. Only
-- the normal mode needs a path to the target as an input.
private theorem traceNodes (h : Record Γ p A U S) {k : Bool} :
    Shape k p → Leaves (Analytic W B) Γ U → (k = false → Analytic W B A) →
    Analytic W B A ∧ ∀ D ∈ S, Analytic W B D := by
  induction h generalizing k <;> intro n l a <;>
    simp only [List.forall_mem_cons, List.forall_mem_append]
  case hyp m =>
    have t := l _ (List.mem_singleton_self _) m
    exact ⟨t,t,by simp⟩
  case pair _ _ f g =>
    obtain ⟨e,u,v⟩ := view n
    have t := a e
    exact ⟨t,t,(f u l.left (fun _ => t.down fun _ => ⟨_,.conjL .root⟩)).2,
      (g v l.right (fun _ => t.down fun _ => ⟨_,.conjR .root⟩)).2⟩
  case fst _ f =>
    obtain ⟨t,w⟩ := f (show Neutral _ from view n) l (by simp)
    have r := t.down fun _ => ⟨_,.conjL .root⟩
    exact ⟨r,r,w⟩
  case snd _ f =>
    obtain ⟨t,w⟩ := f (show Neutral _ from view n) l (by simp)
    have r := t.down fun _ => ⟨_,.conjR .root⟩
    exact ⟨r,r,w⟩
  case inl _ f =>
    obtain ⟨e,u⟩ := view n
    have t := a e
    exact ⟨t,t,(f u l (fun _ => t.down fun _ => ⟨_,.disjL .root⟩)).2⟩
  case inr _ f =>
    obtain ⟨e,u⟩ := view n
    have t := a e
    exact ⟨t,t,(f u l (fun _ => t.down fun _ => ⟨_,.disjR .root⟩)).2⟩
  case lam hi _ f =>
    obtain ⟨e,u⟩ := view n
    have t := a e
    exact ⟨t,t,(f u (l.bind hi (t.down fun _ => ⟨_,.impL .root⟩))
      (fun _ => t.down fun _ => ⟨_,.impR .root⟩)).2⟩
  case app _ _ f g =>
    obtain ⟨u,v⟩ := view n
    obtain ⟨t,w⟩ := f u l.left (by simp)
    have r := t.down fun _ => ⟨_,.impR .root⟩
    exact ⟨r,r,w,(g v l.right (fun _ => t.down fun _ => ⟨_,.impL .root⟩)).2⟩
  case abort _ f =>
    obtain ⟨e,u⟩ := view n
    exact ⟨a e,a e,(f u l (by simp)).2⟩
  case gen _ _ _ f =>
    obtain ⟨e,u⟩ := view n
    have t := a e
    exact ⟨t,t,(f u l (fun _ => t.down fun _ => ⟨_,.all _ .root⟩)).2⟩
  case spec r _ f =>
    obtain ⟨t,w⟩ := f (show Neutral _ from view n) l (by simp)
    have y := t.down fun _ => ⟨_,.all r .root⟩
    exact ⟨y,y,w⟩
  case pack _ f =>
    obtain ⟨e,u⟩ := view n
    have t := a e
    exact ⟨t,t,(f u l (fun _ => t.down fun _ => ⟨_,.ex _ .root⟩)).2⟩
  case split _ hi _ hj _ f g j =>
    obtain ⟨e,u,v,w⟩ := view n
    obtain ⟨t,y⟩ := f u l.left.left (by simp)
    have r := a e
    exact ⟨r,r,⟨y,(g v (l.left.right.bind hi (t.down fun _ => ⟨_,.disjL .root⟩))
      (fun _ => r)).2⟩,(j w (l.right.bind hj (t.down fun _ => ⟨_,.disjR .root⟩))
      (fun _ => r)).2⟩
  case unpack _ _ _ _ hi _ f g =>
    obtain ⟨e,u,v⟩ := view n
    obtain ⟨t,y⟩ := f u l.left (by simp)
    have r := a e
    exact ⟨r,r,y,(g v (l.right.bind hi (t.down fun _ => ⟨_,.ex _ .root⟩))
      (fun _ => r)).2⟩
  case alpha _ e f =>
    obtain ⟨t,w⟩ := f n l (fun z => (a z).down fun _ => ⟨_,.alpha .root (Eq.symm e)⟩)
    have r := t.down fun _ => ⟨_,.alpha .root e⟩
    exact ⟨r,r,w⟩

theorem subformula (h : Record Γ p A U S) (n : Normal p) :
    ∀ D ∈ S, Analytic U A D :=
  (traceNodes h n (fun z hz _ => .inr ⟨z,hz,_,.root⟩) (fun _ => .inl ⟨_,.root⟩)).2

end PC2D1.FND04.Frames
