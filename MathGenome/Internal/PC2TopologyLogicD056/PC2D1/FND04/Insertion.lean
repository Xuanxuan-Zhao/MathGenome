import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Insertion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Deductions

namespace PC2D1.FND04.Deductions.Insertion
open FirstOrder Function PC2D1.FND04.FOL SubProof
universe u v
variable {L : Language.{u,v}} {e k : Bool} {Γ Δ Θ : Context L e}
  {A B C : Formula L e} {p q : Tree L e} {i n m d a : Nat}
  {σ : Nat → Term L} {ρ : Nat → Tree L e}
local notation "V" => Language.Term.var

private def Low (n : Nat) (Δ : Context L e) :=
  ∀ h ∈ Δ, h.1 < n ∧ ∀ y ∈ h.2.fv, y < n

private theorem Low.mono (h : Low n Δ) (l : n ≤ m) : Low m Δ :=
  fun j hj => ⟨lt_of_lt_of_le (h j hj).1 l, fun y hy => lt_of_lt_of_le ((h j hj).2 y hy) l⟩

private theorem Low.av (h : Low n Δ) : Available n Δ := by
  intro he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  exact (lt_irrefl _) (h j hj).1

private theorem Low.fr (h : Low n Δ) : Fresh n Δ :=
  fun j hj he => (lt_irrefl _) ((h j hj).2 _ he)

private def Small (d n : Nat) (σ : Nat → Term L) :=
  ∀ x < d, ∀ y ∈ (σ x).varFinset, y < n

private def cap (s : Finset Nat) := s.sup id + 1

private theorem below {s : Finset Nat} {x : Nat} (h : x ∈ s) : x < cap s :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) h)

private theorem Small.form (h : Small d n σ) (l : cap A.fv ≤ d) :
    ∀ y ∈ (A.subst σ).fv, y < n := by
  intro y hy
  obtain ⟨x,hx,he⟩ := (free _ _ _).mp hy
  exact h x (lt_of_lt_of_le (below hx) l) y he

/-- The interval [n,m) supplies binders in the host. Replacements
must still check under any extension using names below m. -/
private structure Env (k : Bool) (Γ Δ : Context L e) (ρ : Nat → Tree L e)
    (σ : Nat → Term L) (n m d : Nat) : Prop where
  low : Low n Δ
  small : Small d n σ
  room : n + d ≤ m
  use : ∀ j D, (j,D) ∈ Γ → ∀ Ξ : Context L e, (∀ h ∈ Δ, h ∈ Ξ) →
    Low m Ξ → Checks k Ξ (ρ j) (D.subst σ)

private theorem Env.shrink (h : Env k Γ Δ ρ σ n m d) {r} (l : r ≤ d) :
    Env k Γ Δ ρ σ n m r :=
  ⟨h.low,fun x hx => h.small x (lt_of_lt_of_le hx l),
   le_trans (Nat.add_le_add_left l _) h.room,h.use⟩

private theorem Env.step (h : Env k Γ Δ ρ σ n m (d+1)) :
    Env k Γ Δ ρ σ (n+1) m d :=
  ⟨h.low.mono (Nat.le_succ _),fun x hx y hy =>
    Nat.lt_succ_of_lt (h.small x (Nat.lt_succ_of_lt hx) y hy),by have := h.room; omega,h.use⟩

private theorem Env.change (h : Env k Γ Δ ρ σ n m d) (ha : Fresh a Γ) (hn : i < n) :
    Env k Γ Δ ρ (update σ a (V i)) n m d := by
  refine ⟨h.low, ?_, h.room, ?_⟩
  · intro x hx y hy
    by_cases he : x = a
    · simp [he] at hy
      exact hy.symm ▸ hn
    rw [update_of_ne he] at hy
    exact h.small x hx y hy
  · intro j D hj Ξ sub lo
    refine .alpha (h.use j D hj Ξ sub lo) (congruence _ _ _ _ rfl ?_)
    intro x hx
    exact (update_of_ne (show x ≠ a from fun he => ha _ hj (he ▸ hx)) _ _).symm

private theorem Env.bind (h : Env k Γ Δ ρ σ (n+1) m d) (hi : Available i Γ)
    (hb : ∀ y ∈ B.fv, y < n+1) (he : B.Alpha (A.subst σ)) :
    Env k ((i,A)::Γ) ((n,B)::Δ) (update ρ i (.hyp n)) σ (n+1) m d := by
  refine ⟨?_, h.small,h.room,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨Nat.lt_succ_self _,hb⟩
    exact h.low j hj
  · intro j D hj Ξ sub lo
    rcases List.mem_cons.mp hj with heq | hj
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      rw [update_self]
      exact .alpha (.hyp (sub _ (.head _))) he
    · have hne : j ≠ i := fun eq => hi (List.mem_map.mpr ⟨_,hj,eq⟩)
      rw [update_of_ne hne]
      exact h.use j D hj Ξ (fun z hz => sub z (.tail _ hz)) lo

private theorem Env.push (h : Env k Γ Δ ρ σ n m d) (hi : Available i Γ)
    {r} (l : r+1 ≤ d) (b : cap A.fv ≤ d) :
    Env k ((i,A)::Γ) ((n,A.subst σ)::Δ) (update ρ i (.hyp n)) σ (n+1) m r :=
  (h.shrink l).step.bind hi (fun y hy => Nat.lt_succ_of_lt (h.small.form b y hy)) rfl

private theorem eigen (B : Formula L e) (x a n : Nat) (σ : Nat → Term L)
    (ha : a ∉ B.fv.erase x) :
    ((B.inst x (V a)).subst (update σ a (V n))).Alpha
      ((B.subst (update σ x (V (B.binderName x σ)))).inst (B.binderName x σ) (V n)) := by
  let y := B.binderName x σ
  let τ := update σ a (V n)
  have same : ∀ z ∈ B.fv.erase x, τ z = σ z :=
    fun z hz => update_of_ne (fun (he : z = a) => ha (he ▸ hz)) _ _
  have hc := commute B x y (V a) τ (by
    intro z hz
    rw [same z hz]
    exact fresh B x σ z hz)
  have ht : (V a : Term L).subst τ = V n := by simp [τ]
  rw [ht] at hc
  unfold Formula.Alpha at *
  refine hc.trans ?_
  apply congruence _ _ _ _ _ (fun _ _ => rfl)
  apply congruence _ _ _ _ rfl
  intro z hz
  by_cases h : z = x
  · simp [h,y]
  rw [update_of_ne h,update_of_ne h]
  exact same z (Finset.mem_erase.mpr ⟨h,hz⟩)

private theorem instanceLow {x : Nat} (h : ∀ y ∈ (Formula.ex x B).fv, y < n) :
    ∀ y ∈ (B.inst x (V n)).fv, y < n+1 := by
  intro y hy
  obtain ⟨z,hz,hm⟩ := (free B (single x (V n)) y).mp hy
  by_cases he : z = x
  · simp [single,he] at hm
    omega
  simp [single,update_of_ne he] at hm
  subst y
  exact Nat.lt_succ_of_lt (h z (Finset.mem_erase.mpr ⟨he,hz⟩))

private theorem transfer (hp : Checks k Γ p A) :
    ∃ d : Nat, ∀ {Δ : Context L e} {ρ σ n m}, Env k Γ Δ ρ σ n m d →
      Checks k Δ (p.splice ρ σ n) (A.subst σ) := by
  induction hp with
  | hyp h =>
    refine ⟨0, ?_⟩
    intro Δ ρ σ n m H
    exact H.use _ _ h Δ (fun _ h => h) (H.low.mono (by have := H.room; omega))
  | pair _ _ ih jh =>
    obtain ⟨r,f⟩ := ih
    obtain ⟨s,g⟩ := jh
    refine ⟨r+s, ?_⟩
    intro Δ ρ σ n m H
    exact .pair (f (H.shrink (by omega))) (g (H.shrink (by omega)))
  | fst _ ih =>
    obtain ⟨r,f⟩ := ih
    exact ⟨r, fun H => .fst (f H)⟩
  | snd _ ih =>
    obtain ⟨r,f⟩ := ih
    exact ⟨r, fun H => .snd (f H)⟩
  | inl _ ih =>
    obtain ⟨r,f⟩ := ih
    exact ⟨r, fun H => .inl (f H)⟩
  | inr _ ih =>
    obtain ⟨r,f⟩ := ih
    exact ⟨r, fun H => .inr (f H)⟩
  | @split Γ t i p j q A B C _ hi _ hj _ ih jh kh =>
    obtain ⟨r,f⟩ := ih
    obtain ⟨s,g⟩ := jh
    obtain ⟨u,l⟩ := kh
    refine ⟨r+s+u+1+cap A.fv+cap B.fv, ?_⟩
    intro Δ ρ σ n m H
    exact .split (f (H.shrink (by omega))) H.low.av
      (g (H.push hi (by omega) (by omega))) H.low.av
      (l (H.push hj (by omega) (by omega)))
  | @lam Γ i A p B hi _ ih =>
    obtain ⟨r,f⟩ := ih
    refine ⟨r+1+cap A.fv, ?_⟩
    intro Δ ρ σ n m H
    exact .lam H.low.av (f (H.push hi (by omega) (by omega)))
  | app _ _ ih jh =>
    obtain ⟨r,f⟩ := ih
    obtain ⟨s,g⟩ := jh
    refine ⟨r+s, ?_⟩
    intro Δ ρ σ n m H
    exact .app (f (H.shrink (by omega))) (g (H.shrink (by omega)))
  | abort _ ih =>
    obtain ⟨r,f⟩ := ih
    exact ⟨r, fun H => .abort (f H)⟩
  | @gen Γ x B a p ha hb _ ih =>
    obtain ⟨r,f⟩ := ih
    refine ⟨r+1+cap (Formula.all x B).fv, ?_⟩
    intro Δ ρ σ n m H
    have lo := H.small.form (A := Formula.all x B) (by omega)
    exact .gen H.low.fr (fun he => (lt_irrefl _) (lo _ he))
      (.alpha (f ((H.shrink (r := r+1) (by omega)).step.change ha (Nat.lt_succ_self n)))
        (eigen B x a n σ hb))
  | @spec Γ p x B t _ ih =>
    obtain ⟨r,f⟩ := ih
    refine ⟨r, ?_⟩
    intro Δ ρ σ n m H
    exact .alpha (.spec (t.subst σ) (f H)) (Eq.symm (commute B x _ t σ (fresh B x σ)))
  | @pack Γ x B t p _ ih =>
    obtain ⟨r,f⟩ := ih
    refine ⟨r, ?_⟩
    intro Δ ρ σ n m H
    exact .pack (.alpha (f H) (commute B x _ t σ (fresh B x σ)))
  | @unpack Γ t x B a i p C _ ha hb hc hi _ ih jh =>
    obtain ⟨r,f⟩ := ih
    obtain ⟨s,g⟩ := jh
    refine ⟨r+s+1+cap C.fv+cap (Formula.ex x B).fv, ?_⟩
    intro Δ ρ σ n m H
    have lo := H.small.form (A := Formula.ex x B) (by omega)
    have lc := H.small.form (A := C) (by omega)
    have h := (H.shrink (r := s+1) (by omega)).step.change ha (Nat.lt_succ_self n)
    let y := B.binderName x σ
    let D := B.subst (update σ x (V y))
    have l : ∀ z ∈ (Formula.ex y D).fv, z < n := lo
    refine .unpack (f (H.shrink (by omega))) H.low.fr
      (fun he => (lt_irrefl _) (lo _ he)) (fun he => (lt_irrefl _) (lc _ he)) H.low.av
      (.alpha (g (h.bind hi (instanceLow l) (Eq.symm (eigen B x a n σ hb)))) ?_)
    apply congruence _ _ _ _ rfl
    intro z hz
    exact update_of_ne (show z ≠ a from fun he => hc (he ▸ hz)) _ _
  | @raa Γ i A p hk hi _ ih =>
    obtain ⟨r,f⟩ := ih
    refine ⟨r+1+cap A.neg.fv, ?_⟩
    intro Δ ρ σ n m H
    exact .raa hk H.low.av (f (H.push hi (by omega) (by omega)))
  | refl h t =>
    refine ⟨0, ?_⟩
    intro Δ ρ σ n m H
    exact .refl h (t.subst σ)
  | @replace Γ x B t p u w h _ _ ih jh =>
    obtain ⟨r,f⟩ := ih
    obtain ⟨s,g⟩ := jh
    refine ⟨r+s, ?_⟩
    intro Δ ρ σ n m H
    exact .alpha (.replace h (f (H.shrink (by omega)))
      (.alpha (g (H.shrink (by omega))) (commute B x _ u σ (fresh B x σ))))
      (Eq.symm (commute B x _ w σ (fresh B x σ)))
  | alpha _ he ih =>
    obtain ⟨r,f⟩ := ih
    refine ⟨r, ?_⟩
    intro Δ ρ σ n m H
    exact .alpha (f H) (congruence _ _ σ σ he (fun _ _ => rfl))

private theorem supply (Δ : Context L e) (σ : Nat → Term L) (d b : Nat) :
    ∃ n ≥ b, Low n Δ ∧ Small d n σ := by
  classical
  let S := Δ.toFinset.biUnion fun h => insert h.1 h.2.fv
  let T := (Finset.range d).biUnion fun x => (σ x).varFinset
  refine ⟨b + cap S + cap T, by omega, ?_, ?_⟩
  · intro h hh
    have bound : ∀ y ∈ insert h.1 h.2.fv, y < cap S := fun y hy =>
      below (Finset.mem_biUnion.mpr ⟨h,List.mem_toFinset.mpr hh,hy⟩)
    exact ⟨by have := bound _ (Finset.mem_insert_self ..); omega,
      fun y hy => by have := bound y (Finset.mem_insert_of_mem hy); omega⟩
  · intro x hx y hy
    have : y < cap T := below (Finset.mem_biUnion.mpr ⟨x,Finset.mem_range.mpr hx,hy⟩)
    omega

private theorem renameProof (hp : Checks k Γ p A) (f : Nat → Nat) :
    ∃ d : Nat, ∀ {Δ : Context L e} {n : Nat}, d ≤ n → Low n Δ →
      (∀ j B, (j,B) ∈ Γ → (f j,B) ∈ Δ) →
      Checks k Δ (p.splice (Tree.hyp ∘ f) V n) A := by
  obtain ⟨d,t⟩ := transfer hp
  refine ⟨d, ?_⟩
  intro Δ n hn lo sub
  have H : Env k Γ Δ (Tree.hyp ∘ f) V n (n+d) d := by
    refine ⟨lo, ?_, le_rfl, ?_⟩
    · intro x hx y hy
      simp at hy
      omega
    · intro j B hj Ξ hΞ _
      rw [identity]
      exact .hyp (hΞ _ (sub _ _ hj))
  simpa only [identity] using t H

theorem weakening {L : Language.{u,v}} {e k : Bool} {Γ Δ : Context L e} {p A} (hp : Typed k Γ p A) (hd : Distinct Δ) (sub : ∀ h ∈ Γ, h ∈ Δ)
    (b : Nat) : ∃ n ≥ b, Typed k Δ (p.splice Tree.hyp V n) A := by
  obtain ⟨d,t⟩ := renameProof hp.2 id
  obtain ⟨n,hn,lo,_⟩ := supply Δ V d (b+d)
  exact ⟨n, by omega, hd, t (by omega) lo (fun _ _ hj => sub _ hj)⟩

theorem parameters {L : Language.{u,v}} {e k : Bool} {Γ : Context L e} {p A} (hp : Typed k Γ p A) (σ : Nat → Term L) (b : Nat) :
    ∃ n ≥ b, Typed k (Γ.map fun h => (h.1, h.2.subst σ))
      (p.splice Tree.hyp σ n) (A.subst σ) := by
  let Δ := Γ.map fun h => (h.1,h.2.subst σ)
  obtain ⟨d,t⟩ := transfer hp.2
  obtain ⟨n,hn,lo,sm⟩ := supply Δ σ d b
  refine ⟨n,hn,?_,t (m := n+d) ⟨lo,sm,le_rfl,?_⟩⟩
  · unfold Distinct
    rw [List.map_map]
    exact hp.1
  · intro j B hj Ξ hΞ _
    exact .hyp (hΞ _ (List.mem_map.mpr ⟨_,hj,rfl⟩))

theorem insertion {L : Language.{u,v}} {e k : Bool} {Γ Θ Δ : Context L e} {p q A C i}
    (hp : Typed k Γ p C) (hi : (i,A) ∈ Γ) (hq : Typed k Θ q A)
    (hd : Distinct Δ) (f g : Nat → Nat)
    (hf : ∀ j B, (j,B) ∈ Γ → j ≠ i → (f j,B) ∈ Δ)
    (hg : ∀ j B, (j,B) ∈ Θ → (g j,B) ∈ Δ)
    (b : Nat) : ∃ n ≥ b, ∃ r : Nat, ∀ m ≥ r,
      Typed k Δ (p.splice (update (Tree.hyp ∘ f) i
        (q.splice (Tree.hyp ∘ g) V m)) V n) C := by
  obtain ⟨d,t⟩ := transfer hp.2
  obtain ⟨s,u⟩ := renameProof hq.2 g
  obtain ⟨n,hn,lo,sm⟩ := supply Δ V d b
  refine ⟨n,hn,n+d+s,?_⟩
  intro m hm
  let ρ := update (Tree.hyp ∘ f) i (q.splice (Tree.hyp ∘ g) V m)
  have H : Env k Γ Δ ρ V n m d := by
    refine ⟨lo,sm,by omega,?_⟩
    intro j B hj Ξ hΞ l
    rw [identity]
    unfold ρ
    by_cases he : j = i
    · subst j
      have eq : (i,B) = (i,A) := List.inj_on_of_nodup_map hp.1 hj hi rfl
      rw [update_self,(Prod.mk.inj eq).2]
      exact u (by omega) l (fun z D hz => hΞ _ (hg z D hz))
    rw [update_of_ne he]
    exact .hyp (hΞ _ (hf j B hj he))
  exact ⟨hd, by simpa only [identity] using t H⟩

end PC2D1.FND04.Deductions.Insertion
