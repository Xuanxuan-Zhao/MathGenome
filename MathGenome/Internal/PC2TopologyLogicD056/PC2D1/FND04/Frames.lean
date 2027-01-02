import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Frames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Filter.AtTopBot.Basic

namespace PC2D1.FND04.Frames
namespace Interface
def Frame := @PC2D1.FND04.Frames.Frame
def plug := @PC2D1.FND04.Frames.plug
def Fits := @PC2D1.FND04.Frames.Fits
def Shape := @PC2D1.FND04.Frames.Shape
def Neutral := @PC2D1.FND04.Frames.Neutral
def Normal := @PC2D1.FND04.Frames.Normal
def insertProof := @PC2D1.FND04.Frames.insertProof
def branch := @PC2D1.FND04.Frames.branch
def refresh := @PC2D1.FND04.Frames.refresh
def Move := @PC2D1.FND04.Frames.Move
def Step := @PC2D1.FND04.Frames.Step
end Interface
open FirstOrder Function PC2D1.FND04.FOL PC2D1.FND04.Deductions SubProof Filter
open PC2D1.FND04.Deductions.Insertion
open private Low Low.av Low.fr Low.mono Small Env transfer renameProof supply instanceLow cap below
  from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
universe u v
variable {L : Language.{u,v}}
local notation "V" => Language.Term.var
local notation "T" => Tree L false
local notation "G" => Context L false
local notation "F" => Formula L false
local notation "J" => @Checks L false false
variable {Γ Δ : Context L false} {p q : Tree L false} {A B C D : Formula L false} {a i x n : Nat} {E : Frame L}

theorem shapeRename {k} (h : Shape k p) (f : Nat → Nat) (σ : Nat → Term L) (n : Nat) :
    Shape k (p.splice (Tree.hyp ∘ f) σ n) := by
  have upd (g : Nat → Nat) (j m : Nat) :
      update (Tree.hyp (L := L) (e := false) ∘ g) j (.hyp m) = Tree.hyp ∘ update g j m := by
    funext z
    by_cases hz : z = j <;> simp [hz]
  induction h generalizing f σ n with
  | hyp => exact .hyp
  | fst _ h => exact .fst (h ..)
  | snd _ h => exact .snd (h ..)
  | app _ _ h g => exact .app (h ..) (g ..)
  | spec _ h => exact .spec (h ..)
  | neutral _ h => exact .neutral (h ..)
  | pair _ _ h g => exact .pair (h ..) (g ..)
  | inl _ h => exact .inl (h ..)
  | inr _ h => exact .inr (h ..)
  | lam _ h => simp only [Tree.splice, upd]; exact .lam (h ..)
  | gen _ h => exact .gen (h ..)
  | pack _ h => exact .pack (h ..)
  | split _ _ _ h g l => simp only [Tree.splice, upd]; exact .split (h ..) (g ..) (l ..)
  | unpack _ _ h g => simp only [Tree.splice, upd]; exact .unpack (h ..) (g ..)
  | abort _ h => exact .abort (h ..)

theorem substitution {L : Language.{u,v}} {p : Tree L false} {k} (h : Shape k p)
    (σ : Nat → Term L) (n : Nat) : Shape k (p.splice Tree.hyp σ n) :=
  shapeRename h id σ n

theorem Fits.apply (h : Fits Γ E A B) (hp : J Γ p A) : J Γ (plug E p) B := by
  induction h with
  | fst => exact .fst hp
  | snd => exact .snd hp
  | app h => exact .app hp h
  | spec t => exact .spec t hp
  | split a b c d => exact .split hp a b c d
  | unpack a b c d e => exact .unpack hp a b c d e
  | abort => exact .abort hp
  | conv _ a b ih => exact .alpha (ih (.alpha hp a)) b

private theorem fixed {σ : Nat → Term L} (h : ∀ z ∈ A.fv, σ z = V z) :
    (A.subst σ).Alpha A := by
  have he := congruence A A σ V rfl h
  rwa [identity] at he

private theorem instChange (ha : a ∉ B.fv.erase x) (t : Term L) :
    ((B.inst x (V a)).subst (single a t)).Alpha (B.inst x t) := by
  unfold Formula.inst Formula.Alpha
  refine Eq.trans (composition _ _ _) (congruence _ _ _ _ rfl ?_)
  intro z hz
  by_cases h : z = x
  · simp [single,h]
  have hn : z ≠ a := fun eq => ha (eq ▸ Finset.mem_erase.mpr ⟨h,hz⟩)
  simp [single,h,hn]

open private Env.mk Env.bind Env.change from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion

private def Ext (Γ Δ : G) := ∀ h ∈ Γ, h ∈ Δ

private theorem base {d m} (l : Low n Δ) (sub : Ext Γ Δ) (hd : d ≤ n) (hm : n+d ≤ m) :
    Env false Γ Δ Tree.hyp V n m d := by
  refine Env.mk l ?_ hm ?_
  · intro x hx y hy
    simp at hy
    omega
  · intro j D hj Ξ hΞ _
    rw [identity]
    exact .hyp (hΞ _ (sub _ hj))

private theorem bounded (s : Finset Nat) : ∀ᶠ n : Nat in atTop, ∀ z ∈ s, z < n :=
  eventually_atTop.mpr ⟨cap s, fun _ hn _ hz => lt_of_lt_of_le (below hz) hn⟩

private theorem lowEventually (Γ : G) : ∀ᶠ n : Nat in atTop, Low n Γ := by
  obtain ⟨n,_,l,_⟩ := supply Γ V 0 0
  exact eventually_atTop.mpr ⟨n,fun _ hn => Low.mono l hn⟩

private theorem ordinary (hi : Available i Γ) (hp : J ((i,A)::Γ) p C) :
    ∀ᶠ n : Nat in atTop, ∀ Δ : G, Ext Γ Δ → Low n Δ →
      J ((n,A)::Δ) (branch p i V n) C := by
  obtain ⟨d,h⟩ := transfer hp
  filter_upwards [eventually_ge_atTop d, bounded A.fv] with n hd hb
  intro Δ sub l
  have H := base (Low.mono l (Nat.le_succ _)) sub (Nat.le_succ_of_le hd) (le_refl _)
  have he : A.Alpha (A.subst V) := by rw [identity]; rfl
  simpa only [identity,branch] using h (Env.bind H hi (fun z hz => Nat.lt_succ_of_lt (hb z hz)) he)

private theorem unchanged (ha : a ∉ C.fv) (t : Term L) : (C.subst (single a t)).Alpha C :=
  fixed (fun z hz => update_of_ne (fun (e : z = a) => ha (e ▸ hz)) _ _)

private theorem eigenBranch (ha : Fresh a Γ) (hb : a ∉ (Formula.ex x B).fv)
    (hc : a ∉ C.fv) (hi : Available i Γ) (hp : J ((i,B.inst x (V a))::Γ) p C) :
    ∀ᶠ n : Nat in atTop, ∀ Δ : G, Ext Γ Δ → Low n Δ →
      J ((n,B.inst x (V n))::Δ) (branch p i (single a (V n)) n) C := by
  obtain ⟨d,h⟩ := transfer hp
  filter_upwards [eventually_ge_atTop d, bounded (Formula.ex x B).fv] with n hd bl
  intro Δ sub l
  have H := base (Low.mono l (Nat.le_succ _)) sub (Nat.le_succ_of_le hd) (le_refl _)
  have H' := Env.change H ha (Nat.lt_succ_self n)
  exact .alpha (h (Env.bind H' hi (instanceLow bl) (Eq.symm (instChange hb (V n)))))
    (unchanged hc (V n))

private theorem frameWeak (hf : Fits Γ E C D) :
    ∀ᶠ n : Nat in atTop, ∀ Δ : G, Ext Γ Δ → Low n Δ → Fits Δ (refresh n E) C D := by
  induction hf with
  | fst => exact Eventually.of_forall fun _ _ _ _ => .fst
  | snd => exact Eventually.of_forall fun _ _ _ _ => .snd
  | spec t => exact Eventually.of_forall fun _ _ _ _ => .spec t
  | abort => exact Eventually.of_forall fun _ _ _ _ => .abort
  | app h =>
    obtain ⟨d,f⟩ := renameProof h id
    filter_upwards [eventually_ge_atTop d] with n hn
    exact fun Δ sub l => .app (f hn l (fun _ _ hj => sub _ hj))
  | split hi hp hj hq =>
    filter_upwards [ordinary hi hp,ordinary hj hq] with n u v
    exact fun Δ sub l => .split (Low.av l) (u Δ sub l) (Low.av l) (v Δ sub l)
  | @unpack a i p x B C ha hb hc hi hp =>
    filter_upwards [eigenBranch ha hb hc hi hp,bounded (Formula.ex x B).fv,bounded C.fv] with n u v w
    exact fun Δ sub l => .unpack (Low.fr l) (fun h => (lt_irrefl _) (v _ h))
      (fun h => (lt_irrefl _) (w _ h)) (Low.av l) (u Δ sub l)
  | conv _ h g ih =>
    filter_upwards [ih] with n u
    exact fun Δ sub l => .conv (u Δ sub l) h g

private theorem grafting {σ : Nat → Term L} (hi : Available i Γ) (hp : J ((i,A)::Γ) p C)
    (hq : J Γ q (A.subst σ)) (fixΓ : ∀ h ∈ Γ, (h.2.subst σ).Alpha h.2)
    (fixC : (C.subst σ).Alpha C) :
    ∀ᶠ n : Nat in atTop, J Γ (insertProof p i q σ n) C := by
  obtain ⟨d,t⟩ := transfer hp
  obtain ⟨s,u⟩ := renameProof hq id
  obtain ⟨b,bd,lo,sm⟩ := supply Γ σ d (d+s)
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (d+s)] with n hb hn
  refine .alpha (t (m := n+n) (Env.mk (Low.mono lo hb) ?_ (by omega) ?_)) fixC
  · exact fun x hx y hy => lt_of_lt_of_le (sm x hx y hy) hb
  · intro j D hj Ξ sub l
    rcases List.mem_cons.mp hj with he | hj
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [update_self]
      exact u (by omega) l (fun _ _ h => sub _ h)
    · have hne : j ≠ i := fun eq => hi (List.mem_map.mpr ⟨_,hj,eq⟩)
      rw [update_of_ne hne]
      exact .alpha (.hyp (sub _ hj)) (Eq.symm (fixΓ _ hj))

private theorem betaMove (hi : Available i Γ) (hp : J ((i,A)::Γ) p C) (hq : J Γ q A) :
    ∀ᶠ n : Nat in atTop, J Γ (insertProof p i q V n) C :=
  grafting hi hp (by rw [identity]; exact hq) (by intros; rw [identity]; rfl)
    (by rw [identity]; rfl)

private theorem universalMove {t : Term L} (ha : Fresh a Γ) (hb : a ∉ (Formula.all x B).fv)
    (hp : J Γ p (B.inst x (V a))) :
    ∀ᶠ n : Nat in atTop, J Γ (p.splice Tree.hyp (single a t) n) (B.inst x t) := by
  obtain ⟨d,h⟩ := transfer hp
  obtain ⟨b,_,lo,sm⟩ := supply Γ (single a t) d 0
  filter_upwards [eventually_ge_atTop b] with n hn
  refine .alpha (h (m := n+d) (Env.mk (Low.mono lo hn) ?_ le_rfl ?_)) (instChange hb t)
  · exact fun z hz y hy => lt_of_lt_of_le (sm z hz y hy) hn
  · intro j D hj Ξ sub _
    exact .alpha (.hyp (sub _ hj)) (Eq.symm (unchanged (ha _ hj) t))

private theorem pushed (hf : Fits Γ E C D) :
    ∀ᶠ n : Nat in atTop, ∀ A : F, (∀ z ∈ A.fv, z < n+1) →
      Fits ((n,A)::Γ) (refresh (n+n) E) C D := by
  obtain ⟨b,h⟩ := eventually_atTop.mp (frameWeak hf)
  filter_upwards [lowEventually Γ,eventually_ge_atTop (b+1)] with n l hn
  intro A hA
  refine h (n+n) (by omega) _ (fun _ hj => .tail _ hj) ?_
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact ⟨by dsimp; omega,fun z hz => lt_of_lt_of_le (hA z hz) (by omega)⟩
  exact Low.mono l (show n ≤ n+n by omega) j hj

theorem Move.checks {r} (m : Move Γ p C r) :
    J Γ p C ∧ ∀ᶠ n : Nat in atTop, J Γ (r n) C := by
  induction m with
  | fstPair h g => exact ⟨.fst (.pair h g),Eventually.of_forall fun _ => h⟩
  | sndPair h g => exact ⟨.snd (.pair h g),Eventually.of_forall fun _ => g⟩
  | beta hi hp hq => exact ⟨.app (.lam hi hp) hq,betaMove hi hp hq⟩
  | left hd hi hp hj hq => exact ⟨.split (.inl hd) hi hp hj hq,betaMove hi hp hd⟩
  | right hd hi hp hj hq => exact ⟨.split (.inr hd) hi hp hj hq,betaMove hj hq hd⟩
  | universal t ha hb hp => exact ⟨.spec t (.gen ha hb hp),universalMove ha hb hp⟩
  | @existential Γ x B t d a i p C hd ha hb hc hi hp =>
    exact ⟨.unpack (.pack hd) ha hb hc hi hp, grafting hi hp
      (.alpha hd (Eq.symm (instChange hb t))) (fun j hj => unchanged (ha j hj) t)
      (unchanged hc t)⟩
  | @casesThrough Γ E d i p j q A B C D hd hi hp hj hq hf =>
    refine ⟨hf.apply (.split hd hi hp hj hq),?_⟩
    filter_upwards [ordinary hi hp,ordinary hj hq,lowEventually Γ,pushed hf,
      bounded A.fv,bounded B.fv] with n l r lo f u v
    exact .split hd (Low.av lo)
      ((f A (fun z hz => Nat.lt_succ_of_lt (u z hz))).apply (l Γ (fun _ h => h) lo))
      (Low.av lo)
      ((f B (fun z hz => Nat.lt_succ_of_lt (v z hz))).apply (r Γ (fun _ h => h) lo))
  | @unpackThrough Γ E d x B a i p C D hd ha hb hc hi hp hf =>
    refine ⟨hf.apply (.unpack hd ha hb hc hi hp),?_⟩
    filter_upwards [eigenBranch ha hb hc hi hp,lowEventually Γ,pushed hf,
      bounded (Formula.ex x B).fv,bounded D.fv] with n l lo f u v
    exact .unpack hd (Low.fr lo) (fun h => (lt_irrefl _) (u _ h))
      (fun h => (lt_irrefl _) (v _ h)) (Low.av lo)
      ((f _ (instanceLow u)).apply (l Γ (fun _ h => h) lo))
  | collapse hd hf => exact ⟨hf.apply (.abort hd),Eventually.of_forall fun _ => .abort hd⟩
  | major _ hf ih => exact ⟨hf.apply ih.1,ih.2.mono fun _ h => hf.apply h⟩
  | minor hp _ ih => exact ⟨.app hp ih.1,ih.2.mono fun _ h => .app hp h⟩
  | pairL _ hq ih => exact ⟨.pair ih.1 hq,ih.2.mono fun _ h => .pair h hq⟩
  | pairR hp _ ih => exact ⟨.pair hp ih.1,ih.2.mono fun _ h => .pair hp h⟩
  | inl _ ih => exact ⟨.inl ih.1,ih.2.mono fun _ h => .inl h⟩
  | inr _ ih => exact ⟨.inr ih.1,ih.2.mono fun _ h => .inr h⟩
  | lam hi _ ih => exact ⟨.lam hi ih.1,ih.2.mono fun _ h => .lam hi h⟩
  | gen ha hb _ ih => exact ⟨.gen ha hb ih.1,ih.2.mono fun _ h => .gen ha hb h⟩
  | pack _ ih => exact ⟨.pack ih.1,ih.2.mono fun _ h => .pack h⟩
  | splitL hd hi _ hj hq ih =>
    exact ⟨.split hd hi ih.1 hj hq,ih.2.mono fun _ h => .split hd hi h hj hq⟩
  | splitR hd hi hp hj _ ih =>
    exact ⟨.split hd hi hp hj ih.1,ih.2.mono fun _ h => .split hd hi hp hj h⟩
  | unpackBody hd ha hb hc hi _ ih =>
    exact ⟨.unpack hd ha hb hc hi ih.1,ih.2.mono fun _ h => .unpack hd ha hb hc hi h⟩
  | alpha _ he ih => exact ⟨.alpha ih.1 he,ih.2.mono fun _ h => .alpha h he⟩

theorem preservation {L : Language.{u,v}} {Γ : Context L false} {p C r}
    (hd : Distinct Γ) (m : Move Γ p C r) : Typed false Γ p C ∧
    ∃ b : Nat, ∀ n ≥ b, Typed false Γ (r n) C ∧ Step Γ C p (r n) := by
  refine ⟨⟨hd,m.checks.1⟩,eventually_atTop.mp ?_⟩
  filter_upwards [m.checks.2,bounded (p.names ∪ C.fv),lowEventually Γ] with n h u v
  exact ⟨⟨hd,h⟩,r,n,m,rfl,u,v,hd,h⟩

end PC2D1.FND04.Frames
