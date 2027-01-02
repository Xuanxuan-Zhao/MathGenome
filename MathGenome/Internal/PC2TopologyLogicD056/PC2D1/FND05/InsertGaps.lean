import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.InsertGaps
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_01
import Mathlib.Data.Nat.Nth

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.InsertGaps
open EffectiveSyntax Presentation Enumeration C04_01
noncomputable section
set_option maxHeartbeats 800000

private lemma absent : Primrec₂ (fun (l : List ℕ) (x : ℕ) => decide (x ∉ l)) := by
  have h : PrimrecRel (fun (l : List ℕ) (x : ℕ) => x ∈ l) :=
    Primrec.eq.exists_mem_list.of_eq (by simp)
  exact h.not.decide

lemma infiniteK : K.Infinite := by
  intro hf
  let l := hf.toFinset.toList
  apply C02_02.diagonal.2.1
  refine ⟨fun x => cond (decide (x ∉ l)) 0 1,
    Computable.cond (absent.to_comp.comp (.const l) .id) (.const _) (.const _), ?_⟩
  intro x
  by_cases h : x ∈ K <;> simp [l,h]

private def accum (f : ℕ → ℕ) (g : List ℕ → ℕ) : ℕ → List ℕ :=
  Nat.rec [] (fun _ l => f (g l) :: l)

theorem enumeration : Expected.enumeration := by
  refine ⟨infiniteK, ?_⟩
  obtain ⟨f,hf,hr⟩ := (C02_01.totalRanges.2 K).mp ⟨C02_02.diagonal.1.1,infiniteK.nonempty⟩
  let p := fun a : List ℕ × ℕ => decide (f a.2 ∉ a.1)
  have hp : Computable p := absent.to_comp.comp .fst (hf.comp .snd)
  have hex (l : List ℕ) : ∃ n, p (l,n) = true := by
    obtain ⟨x,hx,hout⟩ := infiniteK.exists_notMem_finset l.toFinset
    rw [← hr] at hx
    obtain ⟨n,rfl⟩ := hx
    exact ⟨n,by simpa [p] using hout⟩
  obtain ⟨G,hG,H⟩ := (U.ofComp (X := fun _ : Unit => ∅) hp).find (fun _ => hex)
  let g := G ()
  have hg : Computable g := (ordinary g).mp (by
    exact hG.eq (fun i a => by cases i; rfl))
  let L := accum f g
  have hc : Computable L :=
    Computable.nat_rec (h := fun (_ : ℕ) (a : ℕ × List ℕ) => f (g a.2) :: a.2)
      .id (.const []) (Primrec.list_cons.to_comp.comp
        (hf.comp (hg.comp (Computable.snd.comp .snd))) (Computable.snd.comp .snd)).to₂
  let t := g ∘ L
  let k := f ∘ t
  have mem (s x : ℕ) : x ∈ L s ↔ ∃ i < s, k i = x := by
    induction s with
    | zero => simp [L,accum]
    | succ s ih =>
      change x ∈ k s :: L s ↔ _
      rw [List.mem_cons,ih]
      constructor
      · rintro (hx|⟨i,hi,rfl⟩)
        · exact ⟨s,by omega,hx.symm⟩
        · exact ⟨i,by omega,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        by_cases e : i = s
        · exact .inl (by rw [e])
        · exact .inr ⟨i,by omega,rfl⟩
  have fresh (s) : k s ∉ L s := of_decide_eq_true (H () (L s)).1
  have earlier (s m) (hm : m < t s) : ∃ i < s, k i = f m := by
    rw [← mem]
    by_contra hn
    exact hm.not_ge ((H () (L s)).2 m (decide_eq_true hn))
  have ne (i j) (h : i < j) : k i ≠ k j :=
    fun he => fresh j ((mem j _).mpr ⟨i,h,he⟩)
  have inj : Function.Injective k := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => ne j i h e.symm)
      (le_of_not_gt fun h => ne i j h e)
  have ht : StrictMono t := by
    intro i j hij
    by_contra! h
    rcases h.eq_or_lt with he|hl
    · exact ne i j hij (congrArg f he.symm)
    obtain ⟨a,ha,he⟩ := earlier i (t j) hl
    exact ne a j (ha.trans hij) he
  refine ⟨k,hf.comp (hg.comp hc),inj,?_,f,t,hf,hr,hg.comp hc,fun s => ⟨rfl,earlier s⟩⟩
  rw [← hr]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨t i,rfl⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨a,_,ha⟩ := earlier (i+1) i (lt_of_lt_of_le (Nat.lt_succ_self _) (ht.id_le _))
    exact ⟨a,ha⟩
@[simp] lemma evenKey (k : ℕ → ℕ) (n : ℕ) : key k (2*n) = 2*n := by
  simp [key]

@[simp] lemma oddKey (k : ℕ → ℕ) (n : ℕ) : key k (2*n+1) = 2*k n+1 := by
  have hd : (2*n+1)/2 = n := by omega
  simp [key, hd]

lemma parity (x : ℕ) : ∃ n, x = 2*n ∨ x = 2*n+1 := ⟨x/2, by omega⟩

variable {k : ℕ → ℕ}

lemma key_inj (h : Function.Injective k) : Function.Injective (key k) := by
  intro x y
  obtain ⟨m,rfl|rfl⟩ := parity x
  all_goals obtain ⟨n,rfl|rfl⟩ := parity y
  all_goals simp only [evenKey,oddKey]; intro he
  all_goals first | omega | exact congrArg (fun i => 2*i+1) (h (by omega : k m = k n))

lemma omegaCopy (h : Function.Injective k) : copy (structureOf (before k)) usual := by
  let : Infinite (Set.range (key k)) := (Set.infinite_range_of_injective (key_inj h)).to_subtype
  let e := Nat.Subtype.orderIsoOfNat (Set.range (key k))
  let d := _root_.Equiv.ofInjective (key k) (key_inj h)
  refine ⟨@Language.Equiv.mk lang ℕ ℕ (structureOf (before k)) usual
    (d.trans e.symm.toEquiv) (fun g => Empty.elim g) ?_⟩
  intro n r
  cases r
  intro a
  exact e.symm.lt_iff_lt (x := d (a 0)) (y := d (a 1))

lemma adj (h : Set.range k = K) (n : ℕ) :
    (¬ ∃ x, before k (2*n) x ∧ before k x (2*n+2)) ↔ n ∉ K := by
  rw [← h]
  apply not_congr
  simp only [before, show 2*n+2 = 2*(n+1) by omega, evenKey]
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨m,rfl|rfl⟩ := parity x
    · rw [evenKey] at hx hy
      omega
    · rw [oddKey] at hx hy
      exact ⟨m, by omega⟩
  · rintro ⟨m,rfl⟩
    exact ⟨2*m+1, by rw [oddKey]; omega⟩

private lemma variableTerm {D : Type} (t : lang.Term (D ⊕ Fin 0)) :
    ∃ x : D, t = .var (.inl x) := by
  cases t with
  | var a =>
    cases a with
    | inl x => exact ⟨x,rfl⟩
    | inr x => exact Fin.elim0 x
  | func g _ => exact Empty.elim g

private lemma transport {D E : Type} (S : Signature lang) (r : ℕ → ℕ → Prop)
    (d : D ↪ ℕ) (e : E ↪ ℕ) (f : D → E) (hf : ∀ x, e (f x) = d x) :
    diagram S d (structureOf (fun a b => r (d a) (d b))) true ⊆
    diagram S e (structureOf (fun a b => r (e a) (e b))) true := by
  rintro _ ⟨p,rfl,hp,hr⟩
  cases hp rfl with
  | equal t u =>
    obtain ⟨x,rfl⟩ := variableTerm t
    obtain ⟨y,rfl⟩ := variableTerm u
    change x = y at hr
    subst y
    let v : lang.Term (E ⊕ Fin 0) := .var (.inl (f x))
    refine ⟨.equal v v,?_,fun _ => .equal _ _,rfl⟩
    simp [v,Term.bdEqual,fc,tc,vc,hf]
  | rel g ts =>
    cases g
    choose x hx using fun i => variableTerm (ts i)
    rw [show ts = fun i => .var (.inl (x i)) from funext hx] at hr ⊢
    let vs : Fin 2 → lang.Term (E ⊕ Fin 0) := fun i => .var (.inl (f (x i)))
    refine ⟨.rel Symbol.lt vs,?_,fun _ => .rel _ _,?_⟩
    · simp [vs,Relations.boundedFormula,fc,tc,vc,hf]
    · change r (e (f (x 0))) (e (f (x 1)))
      rw [hf,hf]
      exact hr

lemma computableDiagram (S : Signature lang) (w : ℕ → ℕ) (h : Computable w) :
    fullComputable S (structureOf (fun x y => w x < w y)) := by
  let r := fun x y => w x < w y
  let B : Model lang := ⟨fun _ => true, ⟨0,rfl⟩, structureOf (fun a b => r a.val b.val)⟩
  have he : fullAtomic S (structureOf r) = atomic S B :=
    Set.Subset.antisymm
      (transport S r (.refl _) ⟨Subtype.val,Subtype.val_injective⟩
        (fun n => (⟨n,rfl⟩ : B.domain)) (fun _ => rfl))
      (transport S r ⟨Subtype.val,Subtype.val_injective⟩ (.refl _)
        (fun a : B.domain => a.val) (fun _ => rfl))
  change Computable (Oracle.bit (fullAtomic S (structureOf r)))
  rw [he]
  let R := fun a : Args => decide (w (a.2.getD 0 0) < w (a.2.getD 1 0))
  have hR : Computable R := Primrec.nat_lt.decide.to_comp.comp
    (h.comp ((Primrec.list_getD 0).to_comp.comp .snd (.const 0)))
    (h.comp ((Primrec.list_getD 0).to_comp.comp .snd (.const 1)))
  apply (ordinary (answer S B)).mp
  apply (diagrams S (fun _ : Unit => ∅) (fun _ => B) (U.ofComp (.const true))).mpr
  refine ⟨fun _ _ => 0,fun _ => R,U.ofComp (.const _),U.ofComp hR,fun _ =>
    ⟨fun g => Empty.elim g,?_⟩⟩
  intro n g
  cases g
  intro a
  change R (_,args Subtype.val a) = true ↔ w (a 0).val < w (a 1).val
  simp [R,args,List.ofFn_succ,List.getD,Fin.succ_zero_eq_one]

lemma key_comp (h : Computable k) : Computable (key k) := by
  have c := Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp Computable.id (.const 2)) (.const 0)
  have d := h.comp (Primrec.nat_div.to_comp.comp Computable.id (.const 2))
  apply (Computable.cond c Computable.id
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 2) d) (.const 1))).of_eq
  intro x
  by_cases hx : x % 2 = 0 <;> simp [key,hx]

lemma noIso (h : Set.range k = K) :
    ¬ ∃ e : Iso (structureOf (before k)) usual, Computable (isoFn e) := by
  rintro ⟨e,he⟩
  let f := isoFn e
  have lt (a b) : f a < f b ↔ before k a b :=
    @Language.Equiv.map_rel' lang ℕ ℕ (structureOf (before k)) usual e 2 Symbol.lt ![a,b]
  have surj : Function.Surjective f :=
    (@Language.Equiv.toEquiv lang ℕ ℕ (structureOf (before k)) usual e).surjective
  have test (n) : f (2*n) + 1 < f (2*n+2) ↔ n ∈ K := by
    have H := not_congr (adj h n)
    rw [not_not,not_not] at H
    rw [← H]
    constructor
    · intro hn
      obtain ⟨x,hx⟩ := surj (f (2*n)+1)
      exact ⟨x,(lt _ _).mp (by rw [hx]; omega),(lt _ _).mp (by rw [hx]; exact hn)⟩
    · rintro ⟨x,hx,hy⟩
      exact Nat.succ_le_of_lt ((lt _ _).mpr hx) |>.trans_lt ((lt _ _).mpr hy)
  apply C02_02.diagonal.2.1
  have dbl : Computable (fun n : ℕ => 2*n) := Primrec.nat_mul.to_comp.comp (.const _) .id
  refine ⟨fun n => cond (decide (f (2*n)+1 < f (2*n+2))) 1 0,
    Computable.cond (Primrec.nat_lt.decide.to_comp.comp
      (Primrec.nat_add.to_comp.comp (he.comp dbl) (.const 1))
      (he.comp (Primrec.nat_add.to_comp.comp dbl (.const 2)))) (.const _) (.const _),?_⟩
  intro n
  constructor
  · intro hn
    simp [(test n).mpr hn]
  · intro hn
    simp [mt (test n).mp hn]

theorem construction : Expected.construction := by
  intro k hk
  exact ⟨evenKey k,oddKey k,fun x => (Set.finite_Iio (key k x)).preimage
    (key_inj hk.2.1).injOn,adj hk.2.2.1,omegaCopy hk.2.1,
    fun S => computableDiagram S _ (key_comp hk.1),noIso hk.2.2.1⟩

lemma signature_exists : Nonempty (Signature lang) := by
  refine ⟨⟨⟨fun g => Empty.elim g,fun _ g => Empty.elim g,fun _ => 0,
    .const _,?_⟩,⟨fun _ => 0,?_,fun c => if c = 0 then 3 else 0,
    (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 3) (.const 0)).to_comp,?_⟩⟩⟩
  · intro c n
    constructor
    · intro h
      omega
    · rintro ⟨g,_⟩
      exact Empty.elim g
  · intro n a b _
    cases a
    cases b
    rfl
  · intro c n
    constructor
    · intro h
      split at h
      · have : n = 2 := by omega
        subst n
        exact ⟨Symbol.lt,by omega⟩
      · omega
    · rintro ⟨g,rfl⟩
      cases g
      rfl

theorem obstruction : Expected.obstruction := by
  refine ⟨signature_exists,fun S => ⟨computableDiagram S id Computable.id,?_⟩⟩
  intro h
  obtain ⟨k,hk⟩ := enumeration.2
  obtain ⟨_,_,_,_,hc,hd,hn⟩ := construction k hk
  exact hn (h.2 _ hc (hd S))

end
end PC2D1.FND05.InsertGaps
