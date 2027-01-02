import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ScaleOrders
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01
import Mathlib.SetTheory.Ordinal.Rank

namespace PC2D1.FND06.ScaleOrders
open PC2D1.FND05.SequenceTrees (Baire body initial length_initial)
open ProjectiveScale Projective D01_01 C06_01 GameRules
universe u v

theorem enumeration : ∃ s, Enumeration s := by
  let e : List ℕ ≃ ℕ := (show List ℕ ≃ List ℕ from ⟨List.reverse,List.reverse,List.reverse_reverse,List.reverse_reverse⟩).trans Equiv.listNatEquivNat
  refine ⟨e.symm, (e.symm_apply_eq.mpr rfl), ?_⟩
  intro i j h
  have aux (a b : List ℕ) : Encodable.encode a ≤ Encodable.encode (b ++ a) := by
    induction b with
    | nil => exact le_rfl
    | cons x b ih =>
      rw [List.cons_append, Encodable.encode_list_cons]
      exact ih.trans ((Nat.right_le_pair ..).trans (Nat.le_succ _))
  have H : e (e.symm i) ≤ e (e.symm j) := by
    obtain ⟨b,hb⟩ := h
    change Encodable.encode (e.symm i).reverse ≤ Encodable.encode (e.symm j).reverse
    rw [← hb, List.reverse_append]
    exact aux _ _
  simpa using H

private def track (d : ℕ) (x : Baire) : Baire := fun k => x (2*k+d)

private theorem extract {A : Set Baire} {p : Player}
    {S : FND05.SequenceTrees.Tree ℕ} (h : Winning (full A) p S)
    (d : ℕ) (hd : d ≤ 1) (hp : p = if d = 0 then .I else .II) :
    ∃ f, Causal d f ∧ ∀ a, ∃ x ∈ body S, track d x = f a ∧ track (1-d) x = a := by
  have get (a : Baire) : ∃ x ∈ body S, track (1-d) x = a := by
    let g := fun t : List ℕ => a (t.length / 2)
    have k := follows_strategy A (other p) g
    have ex : ∃ x, x ∈ body S ∩ body (follows (other p) g) := by
      cases p with
      | I => exact (interaction (full A) _ _ h.1 k).exists
      | II =>
        rw [Set.inter_comm]
        exact (interaction (full A) _ _ k h.1).exists
    obtain ⟨x,hx,hy⟩ := ex
    refine ⟨x,hx,funext fun i => ?_⟩
    let n := 2*i+(1-d)
    have t : turn (initial x n) = other p := by
      rw [hp, turn, length_initial]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl|rfl <;>
        simp [n, other, Nat.add_mod]
    have z := hy (n+1) (initial x n) (x n) (by rw [snoc]) t
    change x n = _
    rw [z]
    unfold g
    rw [length_initial, show n / 2 = i by unfold n; omega]
  choose x hx tx using get
  refine ⟨fun a => track d (x a), ?_, fun a => ⟨_,hx a,rfl,tx a⟩⟩
  intro a b k hab
  have agree (n : ℕ) (hn : n ≤ 2*k+d) : x a n = x b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : n % 2 = d
      · have eq : initial (x a) n = initial (x b) n := by
          unfold initial
          exact congrArg List.ofFn (funext fun j => ih j.val j.isLt (by omega))
        have ht : turn (initial (x a) n) = p := by rw [turn,length_initial,e,hp]
        apply ((strategy_iff ..).mp h.1).2.2.2.2 _ (hx a n) ht |>.unique
        · rw [← snoc]; exact hx a _
        · rw [eq, ← snoc]; exact hx b _
      · have E (c : Baire) : x c n = c (n/2) := by
          have t := congrFun (tx c) (n/2)
          unfold track at t
          rwa [show 2*(n/2)+(1-d) = n by omega] at t
        rw [E, E, hab _ (by omega)]
  exact agree _ le_rfl

private theorem simultaneous (f : ℕ → Baire → Baire) (hf : ∀ i, Causal 0 (f i)) :
    ∃ a : ℕ → Baire, ∀ i, a i = f i (a (i+1)) := by
  let v : ℕ → ℕ → Baire := Nat.rec (fun _ _ => 0) (fun _ w i => f i (w (i+1)))
  have stable (k m n i : ℕ) (hm : k < m) (hn : k < n) : v m i k = v n i k := by
    induction k using Nat.strong_induction_on generalizing m n i with
    | h k ih =>
      cases m with
      | zero => omega
      | succ m =>
        cases n with
        | zero => omega
        | succ n =>
          exact hf i (v m (i+1)) (v n (i+1)) k (fun j hj => ih j hj _ _ _ (by omega) (by omega))
  refine ⟨fun i k => v (k+1) i k, fun i => funext fun k => ?_⟩
  exact hf i (v k (i+1)) _ k (fun j hj => stable j k (j+1) _ hj (by omega))

private theorem meet {f g : Baire → Baire} (hf : Causal 0 f) (hg : Causal 1 g) :
    ∃ a, a = f (g a) := by
  have hc : Causal 0 (f ∘ g) := fun a b k h =>
    hf _ _ _ (fun j hj => hg _ _ _ (fun l hl => h l (by omega)))
  obtain ⟨x,hx⟩ := simultaneous (fun _ => f ∘ g) (fun _ => hc)
  have eq (k i j : ℕ) : x i k = x j k := by
    induction k using Nat.strong_induction_on generalizing i j with
    | h k ih =>
      exact (congrFun (hx i) k).trans ((hc _ _ k (fun l hl => ih l hl _ _)).trans
        (congrFun (hx j) k).symm)
  exact ⟨x 0, (hx 0).trans (congrArg (f ∘ g) (funext fun k => eq k 1 0))⟩

private theorem ranking {Y : Type u} (r : Y → Y → Prop)
    (tr : ∀ x y z, r x y → r y z → r x z)
    (wf : WellFounded (fun x y => ¬ r y x)) :
    ∃ ψ : Y → Ordinal.{u}, ∀ x y, ψ x ≤ ψ y ↔ r x y := by
  let q := fun x y => ¬ r y x
  let : WellFounded q := wf
  refine ⟨WellFounded.rank q, fun x y => ⟨fun h => by
    by_contra e
    exact (WellFounded.rank_lt_of_rel (r := q) e).not_ge h, fun h => ?_⟩⟩
  rw [WellFounded.rank_eq q x]
  apply Ordinal.iSup_le
  intro b
  exact Order.succ_le_of_lt (WellFounded.rank_lt_of_rel (r := q)
    (fun k => b.property (tr _ _ _ h k)))

private theorem pairRanks {Y : Type u} (ψ : ℕ → Y → Ordinal.{u}) (i : ℕ) :
    ∃ ρ : Y → Ordinal.{u}, ∀ x y, ρ x ≤ ρ y ↔
      ψ 0 x < ψ 0 y ∨ (ψ 0 x ≤ ψ 0 y ∧ ψ i x ≤ ψ i y) := by
  apply ranking
  · rintro x y z (a|⟨a,b⟩) (c|⟨c,d⟩)
    · exact .inl (a.trans c)
    · exact .inl (a.trans_le c)
    · exact .inl (a.trans_lt c)
    · exact .inr ⟨a.trans c,b.trans d⟩
  · have w : WellFounded (Prod.Lex (α := Ordinal.{u}) (β := Ordinal.{u}) (· < ·) (· < ·)) :=
      (Prod.lex ⟨_,wellFounded_lt⟩ ⟨_,wellFounded_lt⟩).wf
    apply (w.onFun (f := fun x => (ψ 0 x,ψ i x))).mono
    intro x y h
    change Prod.Lex _ _ (ψ 0 x,ψ i x) (ψ 0 y,ψ i y)
    rcases lt_trichotomy (ψ 0 x) (ψ 0 y) with a|a|a
    · exact .left _ _ a
    · rw [a]
      exact .right _ (lt_of_not_ge fun e => h (.inr ⟨a.ge,e⟩))
    · exact (h (.inl a)).elim

variable {X : Type u} {B : Set (X × Baire)} {φ : ℕ → B → Ordinal.{v}}
  {s : ℕ ≃ List ℕ} {n : ℕ+}

private theorem onDomain (r : Ordinal.{v} → Ordinal.{v} → Prop)
    (i : ℕ) (x y : domain B) (a b : Baire) :
    (i, (x.val, attach (s i) a), (y.val, attach (s i) b)) ∈ comparison B φ r ↔
      r (φ i (point B x (s i) a)) (φ i (point B y (s i) b)) := by
  constructor
  · rintro ⟨_,h|⟨_,h⟩⟩
    · exact (h (y.property _)).elim
    · exact h
  · exact fun h => ⟨x.property _,.inr ⟨y.property _,h⟩⟩

private theorem contAttach (t : List ℕ) : Continuous (attach t) := by
  apply continuous_pi
  intro i
  by_cases h : i < t.length
  · simp only [attach, dite_eq_left h]; exact continuous_const
  · simp only [attach, dite_eq_right h]; exact continuous_apply _

private theorem pull {Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] {A : Set Y} {f : X → Y}
    (h : sigma n A) (hf : Continuous f) : sigma n (f ⁻¹' A) := by
  borelize X Y
  exact sigma_preimage n hf.measurable h

section
variable [TopologicalSpace X] [PolishSpace X]

private theorem reverseWin (pd : PD) (hw : sigma n (comparison B φ (· ≤ ·)))
    (i : ℕ) (x y : domain B) (h : ¬ responds B φ s i x y) :
    ∃ f, Causal 0 f ∧ ∀ b, φ i (point B y (s i) b) < φ i (point B x (s i) (f b)) := by
  let F := fun z : Baire => (i,(x.val,attach (s i) (track 0 z)),(y.val,attach (s i) (track 1 z)))
  have ct (d) : Continuous (track d) := continuous_pi fun _ => continuous_apply _
  have cf : Continuous F := continuous_const.prodMk
    ((continuous_const.prodMk ((contAttach _).comp (ct 0))).prodMk
      (continuous_const.prodMk ((contAttach _).comp (ct 1))))
  let A := F ⁻¹' comparison B φ (· ≤ ·)
  have H : Determined (full Aᶜ) :=
    pd _ ⟨n,.inr (show sigma n (Aᶜ)ᶜ by rw [compl_compl]; exact pull hw cf)⟩
  obtain ⟨p,S,hS⟩ := H
  cases p with
  | I =>
    obtain ⟨f,hf,hg⟩ := extract (A := Aᶜ) (p := .I) hS 0 (by decide) rfl
    refine ⟨f,hf,fun b => ?_⟩
    obtain ⟨z,hz,e,t⟩ := hg b
    have k : z ∉ A := hS.2 z hz
    rw [← e, ← t] -- replace the two output streams
    exact lt_of_not_ge fun l => k ((onDomain (φ := φ) (s := s) _ i x y _ _).mpr l)
  | II =>
    obtain ⟨f,hf,hg⟩ := extract (A := Aᶜ) (p := .II) hS 1 (by decide) rfl
    apply False.elim
    apply h
    refine ⟨f,hf,fun a => ?_⟩
    obtain ⟨z,hz,e,t⟩ := hg a
    have k : z ∉ Aᶜ := hS.2 z hz
    rw [← e, ← t]
    exact (onDomain (φ := φ) (s := s) _ i x y _ _).mp (not_not.mp k)

private theorem ordersExist (pd : PD) (hw : sigma n (comparison B φ (· ≤ ·)))
    (s : ℕ ≃ List ℕ) : ∃ ψ, Orders B φ s ψ := by
  have tr (i) (x y z : domain B) : responds B φ s i x y → responds B φ s i y z →
      responds B φ s i x z := by
    rintro ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨g ∘ f,fun a b k h => hg _ _ _ (fun j hj =>
      hf _ _ _ (fun l hl => h l (by omega))),fun a => (ef a).trans (eg _)⟩
  have wf (i) : WellFounded (fun x y => ¬ responds B φ s i y x) := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨x,hx⟩
    choose f hf ef using fun j => reverseWin pd hw i _ _ (hx j)
    obtain ⟨a,ha⟩ := simultaneous f hf
    let v := fun j => φ i (point B (x j) (s i) (a j))
    obtain ⟨j,hj⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) v
    apply hj
    unfold v
    rw [ha j]
    exact ef j _
  choose ψ hψ using fun i => ranking _ (tr i) (wf i)
  refine ⟨ψ,fun i => ⟨fun x => ⟨id,fun a b k h => h k (by omega),fun _ => le_rfl⟩,
    tr i,?_,wf i,hψ i⟩⟩
  intro x y
  rw [← hψ, ← hψ]
  exact le_total _ _
end

private def play (d : ℕ) (c a : Baire) : Baire :=
  fun k => c (Equiv.listNatEquivNat (initial a (k+d)))

private theorem playCausal (d : ℕ) (c : Baire) : Causal d (play d c) := by
  intro a b k h
  unfold play initial
  rw [show (fun j : Fin (k+d) => a j.val) = (fun j => b j.val) from
    funext fun j => h _ j.isLt]

private theorem code {d : ℕ} {f : Baire → Baire} (hf : Causal d f) :
    ∃ c, play d c = f := by
  let e := Equiv.listNatEquivNat
  refine ⟨fun n => f (attach (e.symm n) 0) ((e.symm n).length - d), ?_⟩
  funext a k
  change f (attach (e.symm (e _)) _) ((e.symm (e _)).length - d) = _
  rw [e.symm_apply_apply,length_initial,Nat.add_sub_cancel]
  apply hf
  intro j hj
  simp [attach,initial,hj]

private theorem playCont (d : ℕ) : Continuous (fun z : Baire × Baire => play d z.1 z.2) := by
  apply continuous_pi
  intro k
  let g := fun a : Baire => Equiv.listNatEquivNat (initial a (k+d))
  have cg : Continuous g := by
    let h := fun t : Fin (k+d) → ℕ => Equiv.listNatEquivNat (List.ofFn t)
    exact (continuous_of_discreteTopology (f := h)).comp
      (continuous_pi fun i => continuous_apply i.val)
  have ev : Continuous (fun z : ℕ × Baire => z.2 z.1) :=
    continuous_prod_of_discrete_left.mpr fun i => continuous_apply i
  exact ev.comp ((cg.comp continuous_snd).prodMk continuous_fst)

private def test (B : Set (X × Baire)) (φ : ℕ → B → Ordinal.{v})
    (s : ℕ ≃ List ℕ) (d : ℕ) (r : Ordinal.{v} → Ordinal.{v} → Prop) :
    Set (ℕ × X × X) :=
  {p | ∀ f, Causal d f → ∃ a,
    (p.1,(p.2.1,attach (s p.1) (f a)),(p.2.2,attach (s p.1) a)) ∈ comparison B φ r}

private theorem allPi [TopologicalSpace X] [PolishSpace X] {A : Set (X × Baire)}
    (h : sigma n A) : pi (n+1) (domain A) := by
  apply (sigma_succ n _).mpr
  refine ⟨Aᶜ,show sigma n (Aᶜ)ᶜ by rwa [compl_compl],?_⟩
  ext x
  simp [domain,Set.mem_image]

private theorem testPi [TopologicalSpace X] [PolishSpace X] (s : ℕ ≃ List ℕ) (d : ℕ)
    {r : Ordinal.{v} → Ordinal.{v} → Prop} (h : sigma n (comparison B φ r)) :
    pi (n+1) (test B φ s d r) := by
  let F := fun z : ((ℕ × X × X) × Baire) × Baire =>
    let p := z.1.1
    (p.1,(p.2.1,attach (s p.1) (play d z.1.2 z.2)),(p.2.2,attach (s p.1) z.2))
  have ca : Continuous (fun t : ℕ × Baire => attach (s t.1) t.2) :=
    continuous_prod_of_discrete_left.mpr fun i => contAttach (s i)
  have cf : Continuous F := by
    unfold F
    dsimp only
    exact continuous_fst.fst.fst.prodMk
      ((continuous_fst.fst.snd.fst.prodMk (ca.comp (continuous_fst.fst.fst.prodMk
        ((playCont d).comp (continuous_fst.snd.prodMk continuous_snd))))).prodMk
       (continuous_fst.fst.snd.snd.prodMk (ca.comp
         (continuous_fst.fst.fst.prodMk continuous_snd))))
  have H := allPi (sigma_projection n (pull h cf))
  suffices test B φ s d r = domain (Prod.fst '' (F ⁻¹' comparison B φ r)) by rwa [this]
  ext p
  constructor
  · intro ht c
    obtain ⟨a,ha⟩ := ht _ (playCausal d c)
    exact ⟨((p,c),a),ha,rfl⟩
  · intro ht f hf
    obtain ⟨c,rfl⟩ := code hf
    obtain ⟨⟨q,a⟩,ha,e⟩ := ht c
    change q = (p,c) at e
    subst q
    exact ⟨a,ha⟩

private theorem interPi [TopologicalSpace X] [PolishSpace X] {A D : Set X}
    (a : pi n A) (b : pi n D) : pi n (A ∩ D) := by
  rw [Set.inter_eq_iInter]
  apply pi_iInter
  rintro (_|_)
  · exact b
  · exact a

private theorem unionPi [TopologicalSpace X] [PolishSpace X] {A D : Set X}
    (a : pi n A) (b : pi n D) : pi n (A ∪ D) := by
  rw [Set.union_eq_iUnion]
  apply pi_iUnion
  rintro (_|_)
  · exact b
  · exact a

private theorem pullPi {Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] {A : Set Y} {f : X → Y}
    (h : pi n A) (hf : Continuous f) : pi n (f ⁻¹' A) := by
  borelize X Y
  exact pi_preimage n hf.measurable h

variable {ψ ρ : ℕ → domain B → Ordinal.{u}}

private theorem weakTest [TopologicalSpace X] [PolishSpace X]
    (pd : PD) (hw : sigma n (comparison B φ (· ≤ ·))) (ho : Orders B φ s ψ)
    (i : ℕ) (x y : domain B) :
    (i,x.val,y.val) ∈ test B φ s 0 (· ≤ ·) ↔ ψ i x ≤ ψ i y := by
  rw [(ho i).2.2.2.2]
  constructor
  · intro ht
    by_contra hn
    obtain ⟨f,hf,he⟩ := reverseWin pd hw i _ _ hn
    obtain ⟨a,ha⟩ := ht f hf
    exact (he a).not_ge ((onDomain (φ := φ) (s := s) (· ≤ ·) i x y _ _).mp ha)
  · rintro ⟨g,hg,he⟩ f hf
    obtain ⟨a,ha⟩ := meet hf hg
    refine ⟨g a,(onDomain (φ := φ) (s := s) (· ≤ ·) i x y _ _).mpr ?_⟩
    rw [← ha]
    exact he a

private theorem strictTest (ho : Orders B φ s ψ) (i : ℕ) (x y : domain B) :
    (i,x.val,y.val) ∈ test B φ s 1 (· < ·) ↔ ψ i x < ψ i y := by
  rw [← not_le,(ho i).2.2.2.2]
  constructor
  · rintro ht ⟨f,hf,he⟩
    obtain ⟨a,ha⟩ := ht f hf
    exact ((onDomain (φ := φ) (s := s) (· < ·) i x y _ _).mp ha).not_ge (he a)
  · intro hn f hf
    by_contra! h
    apply hn
    refine ⟨f,hf,fun a => le_of_not_gt fun e => h a ?_⟩
    exact (onDomain (φ := φ) (s := s) (· < ·) i x y _ _).mpr e

private theorem pairedStrict (hp : Paired B ψ ρ) (i : ℕ) (x y : domain B) :
    ρ i x < ρ i y ↔ ψ 0 x < ψ 0 y ∨ (ψ 0 x ≤ ψ 0 y ∧ ψ i x < ψ i y) := by
  rw [← not_le,hp]
  rcases lt_trichotomy (ψ 0 x) (ψ 0 y) with h|h|h
  · simp [h,h.not_ge,h.not_gt]
  · simp [h]
  · simp [h,h.not_ge,h.not_gt]

private theorem extended [TopologicalSpace X] [PolishSpace X]
    (pd : PD) (hs : Enumeration s) (hw : sigma n (comparison B φ (· ≤ ·)))
    (hl : sigma n (comparison B φ (· < ·))) (ho : Orders B φ s ψ)
    {T : Set (ℕ × X × X)} (ht : pi (n+1) T)
    {r : Ordinal.{u} → Ordinal.{u} → Prop}
    (hr : ∀ i x y, r (ρ i x) (ρ i y) ↔ ψ 0 x < ψ 0 y ∨
        (ψ 0 x ≤ ψ 0 y ∧ (i,x.val,y.val) ∈ T)) :
    pi (n+1) (comparison (domain B) ρ r) := by
  have hb : sigma n B := by
    let f := fun p : X × Baire => (0,p,p)
    have e : B = f ⁻¹' comparison B φ (· ≤ ·) := by
      ext p
      exact ⟨fun h => ⟨h,.inr ⟨h,le_rfl⟩⟩,fun h => h.choose⟩
    rw [e]
    exact pull hw (continuous_const.prodMk (continuous_id.prodMk continuous_id))
  let left := fun p : ℕ × X × X => p.2.1
  let root := fun p : ℕ × X × X => (0,p.2)
  have cr : Continuous root := continuous_const.prodMk continuous_snd
  let W := test B φ s 0 (· ≤ ·)
  let L := test B φ s 1 (· < ·)
  have good : pi (n+1) ((left ⁻¹' domain B) ∩ ((root ⁻¹' L) ∪ ((root ⁻¹' W) ∩ T))) :=
    interPi (pullPi (allPi hb) continuous_snd.fst)
      (unionPi (pullPi (testPi s 1 hl) cr) (interPi (pullPi (testPi s 0 hw) cr) ht))
  convert good using 1
  ext ⟨i,x,y⟩
  change (∃ hx : x ∈ domain B, y ∉ domain B ∨
    ∃ hy : y ∈ domain B, r (ρ i ⟨x,hx⟩) (ρ i ⟨y,hy⟩)) ↔
    x ∈ domain B ∧ ((0,x,y) ∈ L ∨ (0,x,y) ∈ W ∧ (i,x,y) ∈ T)
  by_cases hx : x ∈ domain B
  · by_cases hy : y ∈ domain B
    · have a := strictTest ho 0 ⟨x,hx⟩ ⟨y,hy⟩
      have b := weakTest pd hw ho 0 ⟨x,hx⟩ ⟨y,hy⟩
      have E := (hr i ⟨x,hx⟩ ⟨y,hy⟩).trans (or_congr a.symm (and_congr_left' b.symm))
      constructor
      · rintro ⟨_,h|⟨_,h⟩⟩
        · exact (h hy).elim
        · exact ⟨hx,E.mp h⟩
      · exact fun h => ⟨hx,.inr ⟨hy,E.mpr h.2⟩⟩
    · have fail : (0,x,y) ∈ L := by
        change ¬ ∀ a, (y,a) ∈ B at hy
        obtain ⟨a,ha⟩ := not_forall.mp hy
        intro f _
        refine ⟨a,hx _,.inl ?_⟩
        change (y,attach (s 0) a) ∉ B
        rw [hs.1, show attach [] a = a by funext k; simp [attach]]
        exact ha
      exact iff_of_true ⟨hx,.inl hy⟩ ⟨hx,.inl fail⟩
  · exact iff_of_false (fun h => hx h.choose) (fun h => hx h.1)

theorem scaleOrders {Y : Type u} [TopologicalSpace Y] [PolishSpace Y] (pd : PD)
    (n : ℕ+) (D : Set (Y × Baire)) (φ : ℕ → D → Ordinal.{v}) (s : ℕ ≃ List ℕ)
    (hs : Enumeration s) (hw : sigma n (comparison D φ (· ≤ ·)))
    (hl : sigma n (comparison D φ (· < ·))) :
    ∃ ψ ρ : ℕ → domain D → Ordinal.{u}, Orders D φ s ψ ∧ Paired D ψ ρ ∧
      pi (n+1) (comparison (domain D) ρ (· ≤ ·)) ∧
      pi (n+1) (comparison (domain D) ρ (· < ·)) := by
  obtain ⟨ψ,ho⟩ := ordersExist pd hw s
  choose ρ hp using pairRanks ψ
  refine ⟨ψ,ρ,ho,hp,extended pd hs hw hl ho (testPi s 0 hw) ?_,
    extended pd hs hw hl ho (testPi s 1 hl) ?_⟩
  · intro i x y
    rw [weakTest pd hw ho i x y]
    exact hp i x y
  · intro i x y
    rw [strictTest ho i x y]
    exact pairedStrict hp i x y

end PC2D1.FND06.ScaleOrders
