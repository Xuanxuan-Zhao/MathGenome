import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01

open FirstOrder FirstOrder.Language Encodable
namespace PC2D1.FND05.C04_01
open EffectiveSyntax Presentation Oracle OracleBlocks FND04.PairData FND04.Pair
noncomputable section
universe u v w
variable {L : Language.{u,v}} {I : Type w} {X : I → Set ℕ}
variable {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
set_option maxHeartbeats 1200000

theorem U.ofComp {f : α → β} (h : Computable f) : U X (fun _ => f) := by
  let g (n : ℕ) := ((decode (α := α) n).map (fun a => encode (f a))).getD 0
  have hg : Computable g := Computable.option_getD
    (Computable.option_map Computable.decode ((Computable.encode.comp h).comp Computable.snd).to₂)
    (.const 0)
  obtain ⟨e,he⟩ := (C01_02.total (fun x : Fin 1 → ℕ => g (x 0))).mpr
    (hg.comp (Computable.fin_app.comp .id (.const 0)))
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  refine ⟨k e, fun i a => ?_⟩
  have hh := he (fun _ => encode a)
  simp [Register.phiTuple,List.ofFn_succ,tupleT,g] at hh
  rw [phi,(hk e).2,hh]
  exact Part.mem_some _

theorem U.comp {f : I → α → β} {g : I → β → γ} (hg : U X g) (hf : U X f) :
    U X (fun i a => g i (f i a)) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  exact ⟨c d e,fun i a => by rw [hc,Part.eq_some_iff.mpr (hd i a),Part.bind_some]; exact he i _⟩

theorem U.map {f : I → α → β} {g : β → γ} (hf : U X f) (hg : Computable g) :
    U X (fun i a => g (f i a)) := (U.ofComp hg).comp hf

theorem U.pre {f : I → β → γ} {g : α → β} (hf : U X f) (hg : Computable g) :
    U X (fun i a => f i (g a)) := hf.comp (.ofComp hg)

theorem U.pair {f : I → α → β} {g : I → α → γ} (hf : U X f) (hg : U X g) :
    U X (fun i a => (f i a,g i a)) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  obtain ⟨c,hc⟩ := (composition (phi d) (phi e) ⟨d,fun _ _ => rfl⟩ ⟨e,fun _ _ => rfl⟩).2
  obtain ⟨b,hb⟩ := basic.1 _ (Primrec₂.natPair.comp fstT_pr sndT_pr)
  obtain ⟨k,_,hk⟩ := OraclePrograms.strictComposition
  refine ⟨k c b, fun i a => ?_⟩
  simp [hk,hc,hb,Part.eq_some_iff.mpr (hd i a),Part.eq_some_iff.mpr (he i a),encode_prod_val]

theorem U.eq {f g : I → α → β} (hf : U X f) (h : ∀ i a, f i a = g i a) : U X g :=
  (show f = g from funext fun i => funext (h i)) ▸ hf

theorem ordinary : Expected.ordinary := by
  intro α β _ _ f
  refine ⟨?_,U.ofComp⟩
  rintro ⟨e,h⟩
  have hh : Primrec₂ (fun _ : Unit => full ∅) := by
    convert (Primrec.const (some false) : Primrec (fun _ : Unit × ℕ => some false)).to₂ using 1
    funext i n; simp [full,bit]
  have hc : Computable₂ (fun a : α => bounded e (full ∅) (encode a)) := by
    apply (output_pr.to_comp.comp ((Oracle.uniform _ hh).2.to_comp.comp
      ((Computable.const e).pair ((Computable.const ()).pair
        ((Computable.encode.comp Computable.fst).pair Computable.snd))))).to₂.of_eq
    exact fun a => (correspondence _ _ _ _).2
  apply Computable.encode_iff.mp
  apply (Partrec.rfindOpt hc).of_eq_tot
  intro a
  have hd := Nat.rfindOpt_dom.mpr (show ∃ s y, y ∈ bounded e (full ∅) (encode a) s from by
    obtain ⟨s,hs⟩ := (mem_eval_iff _ _ _ _).mp (h () a)
    exact ⟨s,_,hs⟩)
  obtain ⟨s,hs⟩ := Nat.rfindOpt_spec (Part.get_mem hd)
  exact (Part.mem_unique ((mem_eval_iff _ _ _ _).mpr ⟨s,hs⟩) (h () a)) ▸ Part.get_mem hd


theorem U.search {f : I → α × ℕ → Bool} {g : I → α → ℕ} (hf : U X f)
    (h : ∀ i a, f i (a,g i a) = true ∧ ∀ m < g i a, f i (a,m) = false) : U X g := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨b,hb⟩ := basic.1 _ (Primrec₂.natPair.comp fstT_pr sndT_pr)
  obtain ⟨t,ht⟩ := basic.1 _ (Primrec.nat_sub.comp (.const 1) .id)
  obtain ⟨k,_,hk⟩ := OraclePrograms.strictComposition
  obtain ⟨e,he⟩ := minimization (phi (k b (k d t))) ⟨_,fun _ _ => rfl⟩
  refine ⟨e,fun i a => ?_⟩
  rw [he]
  apply Nat.mem_rfind.mpr
  have H (m : ℕ) := Part.eq_some_iff.mpr (hd i (a,m))
  simp only [encode_prod_val,encode_nat] at H
  constructor
  · simp [hk,hb,ht,H,(h i a).1]
  · intro m hm
    simp [hk,hb,ht,H,(h i a).2 m hm]

theorem U.iter {z : I → α → β} {s : I → α × ℕ × β → β} (hz : U X z) (hs : U X s)
    (g : I → α → ℕ → β) (h0 : ∀ i a, g i a 0 = z i a)
    (h1 : ∀ i a n, g i a (n+1) = s i (a,n,g i a n)) :
    U X (fun i (p : α × ℕ) => g i p.1 p.2) := by
  obtain ⟨d,hd⟩ := hz
  obtain ⟨e,he⟩ := hs
  obtain ⟨b,hb⟩ := basic.1 _ (Primrec₂.natPair.comp fstT_pr
    ((Primrec₂.natPair.comp fstT_pr sndT_pr).comp sndT_pr))
  obtain ⟨k,_,hk⟩ := OraclePrograms.strictComposition
  obtain ⟨c,hc⟩ := recursion (phi d) (phi (k b e)) ⟨_,fun _ _ => rfl⟩ ⟨_,fun _ _ => rfl⟩
  have hi (i : I) (a : α) (n : ℕ) :
      iteration (phi d) (phi (k b e)) (X i) (encode a) n = Part.some (encode (g i a n)) := by
    induction n with
    | zero => rw [h0,iteration,Part.eq_some_iff.mpr (hd i a)]
    | succ n ih =>
      rw [iteration,ih,Part.bind_some,h1,hk,hb,Part.bind_some]
      simpa [encode_prod_val] using Part.eq_some_iff.mpr (he i (a,n,g i a n))
  obtain ⟨t,ht⟩ := U.ofComp (X := X) (pairT_pr.to_comp.comp
    (Computable.encode.comp (Computable.fst (α := α) (β := ℕ))) Computable.snd)
  refine ⟨k t c,fun i p => ?_⟩
  rw [hk, Part.eq_some_iff.mpr (ht i p),Part.bind_some,hc]
  simp [hi]

theorem U.find {f : I → α × ℕ → Bool} (hf : U X f)
    (h : ∀ i a, ∃ n, f i (a,n) = true) :
    ∃ g : I → α → ℕ, U X g ∧ ∀ i a, f i (a,g i a) = true ∧
      ∀ n, f i (a,n) = true → g i a ≤ n := by
  classical
  refine ⟨fun i a => Nat.find (h i a),hf.search ?_,fun i a =>
    ⟨Nat.find_spec (h i a),fun _ => Nat.find_min' (h i a)⟩⟩
  exact fun i a => ⟨Nat.find_spec (h i a),fun _ hm =>
    Bool.eq_false_iff.mpr (Nat.find_min (h i a) hm)⟩

theorem quotients : Expected.quotients := by
  intro L S I X B E hd ha he hc
  obtain ⟨f,r,hf,hr,hop⟩ := ha
  let t (i : I) (a : ℕ × ℕ) := !(B i).test a.1 || ((B i).test a.2 && E i (a.2,a.1))
  have ht : U X t :=
    ((hd.pre Computable.fst).map Primrec.not.to_comp |>.pair
      (((hd.pre Computable.snd).pair (he.pre (Computable.snd.pair Computable.fst))).map
        Primrec.and.to_comp)).map Primrec.or.to_comp
  have hex (i : I) (a : ℕ) : ∃ n, t i (a,n) = true := by
    refine ⟨a,?_⟩
    by_cases h : (B i).test a = true
    · simp [t,h,(hc i).1.refl (⟨a,h⟩ : (B i).domain)]
    · simp [t,h]
  obtain ⟨p,hp,h⟩ := ht.find hex
  have least (i : I) (a : (B i).domain) :
      (B i).test (p i a.val) = true ∧ E i (p i a.val,a.val) = true ∧
      ∀ b : (B i).domain, E i (b.val,a.val) = true → p i a.val ≤ b.val := by
    have hh := (h i a.val).1
    simp [t,a.property] at hh
    exact ⟨hh.1,hh.2,fun b hb => (h i a.val).2 b.val (by simp [t,a.property,b.property,hb])⟩
  let red (i : I) (a : (B i).domain) : (B i).domain := ⟨_,(least i a).1⟩
  have er (i : I) (a : (B i).domain) : E i ((red i a).val,a.val) = true := (least i a).2.1
  have le (i : I) (a b : (B i).domain) (hab : E i (a.val,b.val) = true) :
      p i a.val ≤ p i b.val :=
    (least i a).2.2 (red i b) ((hc i).1.trans (er i b) ((hc i).1.symm hab))
  have ker (i : I) (a b : (B i).domain) :
      p i a.val = p i b.val ↔ E i (a.val,b.val) = true := by
    constructor
    · intro hab
      have e : red i a = red i b := Subtype.ext hab
      exact (hc i).1.trans ((hc i).1.symm (er i a)) (e.symm ▸ er i b : E i ((red i a).val,b.val) = true)
    · exact fun hab => le_antisymm (le i a b hab) (le i b a ((hc i).1.symm hab))
  let d (i : I) (a : ℕ) := (B i).test a && (p i a == a)
  let D (i : I) := {a // d i a = true}
  let inc (i : I) (a : D i) : (B i).domain := ⟨a.val,(Bool.and_eq_true _ _ |>.mp a.property).1⟩
  let π (i : I) (a : (B i).domain) : D i :=
    ⟨p i a.val,Bool.and_eq_true _ _ |>.mpr ⟨(least i a).1,beq_iff_eq.mpr
      ((ker i (red i a) a).mpr (er i a))⟩⟩
  let Q (i : I) : Model L :=
    { test := d i
      inhabited := by
        obtain ⟨a,ha⟩ := (B i).inhabited
        exact ⟨_,(π i ⟨a,ha⟩).property⟩
      interp := {
        funMap := fun g a => π i (@Structure.funMap L _ (B i).interp _ g (inc i ∘ a))
        RelMap := fun g a => @Structure.RelMap L _ (B i).interp _ g (inc i ∘ a) } }
  refine ⟨Q,p,hp,((hd.pair ((hp.pair (.ofComp Computable.id)).map Primrec.beq.to_comp)).map
    Primrec.and.to_comp),⟨_,_,hp.comp hf,hr,fun i => ⟨?_,?_⟩⟩,fun i =>
    ⟨least i,fun x => by simp [Q,d],ker i,π i,?_,fun _ => rfl,?_,?_⟩⟩
  · intro n g a
    exact congrArg (p i) ((hop i).1 g (inc i ∘ a))
  · intro n g a
    exact (hop i).2 g (inc i ∘ a)
  · intro a
    exact ⟨inc i a,Subtype.ext (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp a.property).2)⟩
  · intro n g a
    apply Subtype.ext
    exact (ker i _ _).mpr ((hc i).2.1 g a (red i ∘ a) (fun j => (hc i).1.symm (er i _)))
  · intro n g a
    exact (hc i).2.2 g (red i ∘ a) a (fun j => er i _)

lemma encode_bit (Y : Set ℕ) (a : ℕ) : encode (bit Y a) = characteristic Y a := by
  unfold characteristic
  cases bit Y a <;> rfl

theorem U.changeOracle {Y : I → Set ℕ} {f : I → α → β}
    (hf : U Y f) (hy : U X (fun i => bit (Y i))) : U X f := by
  obtain ⟨d,hd⟩ := hy
  obtain ⟨e,he⟩ := hf
  obtain ⟨k,_,hk⟩ := OraclePrograms.substitution
  refine ⟨k d e,fun i a => ?_⟩
  rw [hk d e _ (Y i) (fun x => by rw [← encode_bit]; exact hd i x)]
  exact he i a

theorem U.ask : U X (fun i => bit (X i)) := by
  obtain ⟨e,he⟩ := basic.2
  exact ⟨e,fun i a => by simp [he,encode_bit]⟩

theorem U.bits {Y : I → Set ℕ} (h : ∃ d, ∀ i, computes d (X i) (characteristic (Y i))) :
    U X (fun i => bit (Y i)) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun i a => by rw [encode_bit]; exact hd i a⟩

@[simp] lemma bit_true (Y : Set ℕ) (a : ℕ) : bit Y a = true ↔ a ∈ Y := by simp [bit]

theorem U.joinBits {Y Z : I → Set ℕ} (h : U X (fun i => bit (Y i)))
    (k : U X (fun i => bit (Z i))) : U X (fun i => bit (join (Y i) (Z i))) := by
  have div := Primrec.nat_div.to_comp.comp Computable.id (.const 2)
  have even := Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp Computable.id (.const 2)) (.const 0)
  apply (((U.ofComp even).pair ((h.pre div).pair (k.pre div))).map
    (Computable.cond .fst (.comp .fst .snd) (.comp .snd .snd))).eq
  intro i a
  apply Bool.eq_iff_iff.mpr
  by_cases ha : a % 2 = 0
  · simp [ha,bit_true]
    unfold join
    constructor
    · exact fun h => .inl ⟨a/2,h,by (try dsimp only at *); omega⟩
    · rintro (⟨b,hb,hb'⟩|⟨b,hb,hb'⟩)
      · rwa [show a/2 = b by (try dsimp only at *); omega]
      · (try dsimp only at *); omega
  · simp [ha,bit_true]
    unfold join
    constructor
    · exact fun h => .inr ⟨a/2,h,by (try dsimp only at *); omega⟩
    · rintro (⟨b,hb,hb'⟩|⟨b,hb,hb'⟩)
      · (try dsimp only at *); omega
      · rwa [show a/2 = b by (try dsimp only at *); omega]

lemma projectionsJoin (Y Z : I → Set ℕ) :
    U (fun i => join (Y i) (Z i)) (fun i => bit (Y i)) ∧
    U (fun i => join (Y i) (Z i)) (fun i => bit (Z i)) := by
  have m := Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  constructor
  · apply (U.ask.pre m).eq
    intro i a
    apply Bool.eq_iff_iff.mpr
    simp [bit_true]
    simp [join]
    rintro b _ hb
    omega
  · apply (U.ask.pre (Computable.succ.comp m)).eq
    intro i a
    apply Bool.eq_iff_iff.mpr
    simp [bit_true]
    simp [join]
    rintro b _ hb
    omega

def through {A B C : L.Structure ℕ} (f : Iso B A) (g : Iso C A) : Iso B C :=
  @Language.Equiv.comp L ℕ ℕ B A ℕ C (@Language.Equiv.symm L ℕ ℕ C A g) f

lemma U.throughIso {A B C : I → L.Structure ℕ}
    (f : ∀ i, Iso (B i) (A i)) (g : ∀ i, Iso (C i) (A i))
    (hf : U X (fun i => isoFn (f i))) (hg : U X (fun i => isoFn (g i))) :
    U X (fun i => isoFn (through (f i) (g i))) := by
  apply (((hf.pre Computable.fst).pair (hg.pre Computable.snd)).map Primrec.beq.to_comp).search
  intro i a
  let e := @Language.Equiv.toEquiv L ℕ ℕ (C i) (A i) (g i)
  change (isoFn (f i) a == e (e.symm (isoFn (f i) a))) = true ∧
    ∀ m < e.symm (isoFn (f i) a), (isoFn (f i) a == e m) = false
  refine ⟨by simp, fun m hm => Bool.eq_false_iff.mpr fun he => ?_⟩
  exact hm.ne (by rw [beq_iff_eq.mp he,e.symm_apply_apply])

lemma selfCopy (A : L.Structure ℕ) : copy A A := ⟨@Language.Equiv.refl L ℕ A⟩

lemma toLE {Y X : Set ℕ} (h : U (fun _ : Unit => X) (fun _ => bit Y)) : turingLE Y X := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun n => by rw [← encode_bit]; exact he () n⟩

lemma toU {Y X : Set ℕ} (h : turingLE Y X) : U (fun _ : Unit => X) (fun _ => bit Y) := by
  obtain ⟨e,he⟩ := h
  exact U.bits ⟨e,fun _ => he⟩

lemma fromU {X : Set ℕ} {f : ℕ → ℕ} (h : U (fun _ : Unit => X) (fun _ => f)) :
    functionReducible f X := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he ()⟩

lemma liftU {X : Set ℕ} {f : ℕ → ℕ} (h : functionReducible f X) :
    U (fun _ : Unit => X) (fun _ => f) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun _ => he⟩

theorem categoricity : Expected.categoricity := by
  intro L S A ha
  let D := fullAtomic S
  have rel (h : relativelyCategorical S A) (Y : Set ℕ) (B C : L.Structure ℕ)
      (hb : copy B A) (hc : copy C A) (yb : turingLE (D B) Y) (yc : turingLE (D C) Y) :
      ∃ f : Iso B C, functionReducible (isoFn f) Y := by
    obtain ⟨f,hf⟩ := h.2 B hb
    obtain ⟨g,hg⟩ := h.2 C hc
    exact ⟨through f g,fromU (U.throughIso (fun _ => f) (fun _ => g)
      ((liftU hf).changeOracle (toU yb)) ((liftU hg).changeOracle (toU yc)))⟩
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨rel,?_⟩⟩
  · rintro ⟨_,e,h⟩
    refine ⟨ha,fun B hb => ?_⟩
    obtain ⟨f,hf⟩ := h B hb
    exact ⟨f,e,hf⟩
  · intro h
    refine ⟨ha,fun B hb cb => ?_⟩
    obtain ⟨f,hf⟩ := h.2 B hb
    exact ⟨f,(ordinary _).mp ((liftU hf).changeOracle (.ofComp cb))⟩
  · intro h B C hb hc cb cc
    obtain ⟨f,hf⟩ := h.2 B hb cb
    obtain ⟨g,hg⟩ := h.2 C hc cc
    exact ⟨through f g,(ordinary _).mp (U.throughIso (fun _ => f) (fun _ => g)
      (.ofComp hf) (.ofComp hg))⟩
  · exact fun h => ⟨ha,fun B hb cb => h B A hb (selfCopy A) cb ha⟩
  · intro h B C hb hc
    have p := projectionsJoin (fun _ : Unit => D B) (fun _ => D C)
    exact rel h _ B C hb hc (toLE p.1) (toLE p.2)
  · intro h
    refine ⟨ha,fun B hb => ?_⟩
    obtain ⟨f,hf⟩ := h B A hb (selfCopy A)
    exact ⟨f,fromU ((liftU hf).changeOracle (U.ask.joinBits (.ofComp ha)))⟩
  · rintro ⟨_,e,h⟩
    let J := {p : L.Structure ℕ × L.Structure ℕ // copy p.1 A ∧ copy p.2 A}
    choose f hf using fun j : J => h j.val.1 j.property.1
    choose g hg using fun j : J => h j.val.2 j.property.2
    have p := projectionsJoin (fun j : J => D j.val.1) (fun j => D j.val.2)
    have uf : U (fun j : J => D j.val.1) (fun j => isoFn (f j)) := ⟨e,hf⟩
    have ug : U (fun j : J => D j.val.2) (fun j => isoFn (g j)) := ⟨e,hg⟩
    obtain ⟨k,hk⟩ := U.throughIso f g (uf.changeOracle p.1) (ug.changeOracle p.2)
    exact ⟨k,fun B C hb hc => ⟨through (f ⟨(B,C),hb,hc⟩) (g ⟨(B,C),hb,hc⟩),hk ⟨(B,C),hb,hc⟩⟩⟩
  · rintro ⟨e,h⟩
    let J := {B : L.Structure ℕ // copy B A}
    choose f hf using fun j : J => h j.val A j.property (selfCopy A)
    have uf : U (fun j : J => join (D j.val) (D A)) (fun j => isoFn (f j)) := ⟨e,hf⟩
    obtain ⟨k,hk⟩ := uf.changeOracle (X := fun j => D j.val) (U.ask.joinBits (.ofComp ha))
    exact ⟨ha,k,fun B hb => ⟨f ⟨B,hb⟩,hk ⟨B,hb⟩⟩⟩
  · exact fun h => ⟨ha,fun B hb => h (D B) B A hb (selfCopy A)
      (toLE U.ask) (toLE (.ofComp ha))⟩

open Computable

def allNames (d : ℕ → Bool) (l : List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => allNames d l n && d (l.getD n 0)

theorem checkList {d : I → ℕ → Bool} (hd : U X d) :
    U X (fun i (l : List ℕ) => allNames (d i) l l.length) := by
  let step (i : I) (p : List ℕ × ℕ × Bool) := p.2.2 && d i (p.1.getD p.2.1 0)
  have hs : U X step :=
    ((U.ofComp (snd.comp snd)).pair (hd.pre ((Primrec.list_getD 0).to_comp.comp fst
      (fst.comp snd)))).map Primrec.and.to_comp
  exact (U.iter (U.ofComp (const true)) hs (fun i => allNames (d i))
    (fun _ _ => rfl) (fun _ _ _ => rfl)).pre (Computable.id.pair list_length)

lemma allNames_iff (d : ℕ → Bool) (l : List ℕ) :
    allNames d l l.length = true ↔ ∀ j : Fin l.length, d (l.get j) = true := by
  have h (n : ℕ) : allNames d l n = true ↔ ∀ m < n, d (l.getD m 0) = true := by
    induction n with
    | zero => simp [allNames]
    | succ n ih => rw [allNames,Bool.and_eq_true,ih,Nat.forall_lt_succ_right]
  rw [h]
  exact ⟨fun H j => by simpa [List.getD,j.isLt] using H j j.isLt,
    fun H m hm => by simpa [List.getD,hm] using H ⟨m,hm⟩⟩

def encodedArgs (l : List ℕ) := EffectiveSyntax.pack (l.map free)
lemma encodedArgs_comp : Computable encodedArgs :=
  pack_pr.to_comp.comp (Primrec.list_map Primrec.id
    (node_pr.comp ((Primrec.const 1).pair (Primrec.snd.pair (.const 0)))).to₂).to_comp

variable (S : Signature L) (B : Model L)
abbrev Tm := L.Term (B.domain ⊕ Fin 0)
def name (x : B.domain) : Tm B := .var (.inl x)
def val (t : Tm B) : B.domain :=
  letI := B.interp
  t.realize (Sum.elim id default)
def code (t : Tm B) := tc S (vc Subtype.val) t

lemma atomic_iff (p : L.Formula B.domain) (hp : p.IsAtomic) :
    answer S B (fc S Subtype.val p) = true ↔
    (letI := B.interp; p.Realize id) := by
  rw [answer,bit_true]
  constructor
  · rintro ⟨q,hq,_,hr⟩
    have eq : q = p := fc_inj S Subtype.val_injective hq
    subst q
    exact hr
  · exact fun h => ⟨p,rfl,fun _ => hp,h⟩

def fnQuery (a : Args) (b : ℕ) := node 5 (node 3 a.1 (encodedArgs a.2)) (free b)
def relQuery (a : Args) := node 6 a.1 (encodedArgs a.2)

lemma names_code {n} (a : Fin n → B.domain) :
    encodedArgs (args Subtype.val a) =
      EffectiveSyntax.pack (List.ofFn fun j => code S B (name B (a j))) := by
  rw [encodedArgs,args,List.map_ofFn]
  rfl

lemma fn_iff {n} (g : L.Functions n) (a : Fin n → B.domain) (b : B.domain) :
    answer S B (fnQuery (S.fn.num g,args Subtype.val a) b.val) = true ↔
    (letI := B.interp; Structure.funMap g a = b) := by
  unfold fnQuery
  dsimp only
  rw [names_code S B]
  exact atomic_iff S B _ (.equal (.func g (name B ∘ a)) (name B b))

lemma rel_iff {n} (g : L.Relations n) (a : Fin n → B.domain) :
    answer S B (relQuery (S.rel.num g,args Subtype.val a)) = true ↔
    (letI := B.interp; Structure.RelMap g a) := by
  unfold relQuery
  dsimp only
  rw [names_code S B]
  exact atomic_iff S B _ (.rel g (name B ∘ a))

def legal (a : Args) :=
  (S.fn.test a.1 == a.2.length+1) && allNames B.test a.2 a.2.length

lemma legal_iff (a : Args) : legal S B a = true ↔
    ∃ (n : ℕ) (g : L.Functions n) (x : Fin n → B.domain), a = (S.fn.num g,args Subtype.val x) := by
  rw [legal,Bool.and_eq_true,beq_iff_eq,S.fn.exactArity,allNames_iff]
  constructor
  · rintro ⟨⟨g,hg⟩,hx⟩
    refine ⟨_,g,fun j => ⟨_,hx j⟩,?_⟩
    exact Prod.ext hg.symm (List.ofFn_get _).symm
  · rintro ⟨n,g,x,rfl⟩
    constructor
    · apply (S.fn.exactArity _ _).mp
      simp [arity,args]
    · intro j
      have h : (args Subtype.val x).get j ∈ args Subtype.val x := List.get_mem _ _
      obtain ⟨k,hk⟩ := List.mem_ofFn.mp h
      rw [← hk]
      exact (x k).property

lemma fromDiagram (M : I → Model L) (hd : U X (fun i => (M i).test))
    (ha : U X (fun i => answer S (M i))) : Access S X M := by
  have hl : U X (fun i => legal S (M i)) :=
    ((U.ofComp (Primrec.beq.to_comp.comp (S.fn.comp.comp fst)
      (succ.comp (list_length.comp snd)))).pair ((checkList hd).pre snd)).map Primrec.and.to_comp
  let t (i : I) (p : Args × ℕ) :=
    !(legal S (M i) p.1) || ((M i).test p.2 && answer S (M i) (fnQuery p.1 p.2))
  have q : Computable₂ fnQuery :=
    (node_pr.to_comp.comp ((const 5).pair ((node_pr.to_comp.comp
      ((const 3).pair ((fst.comp fst).pair (encodedArgs_comp.comp (snd.comp fst))))).pair
      (free_comp.comp snd)))).to₂
  have ht : U X t :=
    (((hl.pre fst).map Primrec.not.to_comp).pair
      (((hd.pre snd).pair (ha.pre q)).map Primrec.and.to_comp)).map Primrec.or.to_comp
  have hex (i : I) (a : Args) : ∃ b, t i (a,b) = true := by
    by_cases h : legal S (M i) a = true
    · obtain ⟨n,g,x,rfl⟩ := (legal_iff S (M i) a).mp h
      letI := (M i).interp
      exact ⟨(Structure.funMap g x).val,by
        simp [t,(Structure.funMap g x).property,(fn_iff S (M i) g x (Structure.funMap g x)).mpr rfl]⟩
    · exact ⟨0,by simp [t,h]⟩
  obtain ⟨f,hf,h⟩ := ht.find hex
  have qr : Computable relQuery :=
    node_pr.to_comp.comp ((const 6).pair (fst.pair (encodedArgs_comp.comp snd)))
  refine ⟨_,_,hf,ha.pre qr,fun i => ⟨?_,fun g a => rel_iff S (M i) g a⟩⟩
  intro n g x
  let a := (S.fn.num g,args Subtype.val x)
  have hl' := (legal_iff S (M i) a).mpr ⟨_,g,x,rfl⟩
  have hh := (h i a).1
  simp only [t,hl',Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
  exact congrArg Subtype.val ((fn_iff S (M i) g x ⟨_,hh.1⟩).mp hh.2).symm

lemma U.foldCode (z : α) {s : I → Input α → α} (hs : U X s) :
    U X (fun i => fold z (s i)) := by
  let tab (i : I) (_ : Unit) (n : ℕ) := (List.range n).map (fold z (s i))
  let next (i : I) (p : Unit × ℕ × List α) :=
    let u := p.2.1.pred.unpair
    let v := u.2.unpair
    let l := p.2.2
    l ++ [bif p.2.1 == 0 then z else s i (u.1,v.1,v.2,l.getD v.1 z,l.getD v.2 z)]
  have hn : U X next := by
    have n : Computable (fun p : Unit × ℕ × List α => p.2.1) := fst.comp snd
    have l : Computable (fun p : Unit × ℕ × List α => p.2.2) := snd.comp snd
    have u := unpair.comp (pred.comp n)
    have v := unpair.comp (snd.comp u)
    have a := fst.comp v
    have b := snd.comp v
    have w := hs.pre ((fst.comp u).pair (a.pair (b.pair
      (((Primrec.list_getD z).to_comp.comp l a).pair ((Primrec.list_getD z).to_comp.comp l b)))))
    exact ((U.ofComp l).pair (((U.ofComp (Primrec.beq.to_comp.comp n (const 0))).pair w).map
      (Computable.cond fst (const z) snd))).map list_concat
  have eq (i : I) (a : Unit) (n : ℕ) :
      tab i a (n+1) = next i (a,n,tab i a n) := by
    simp only [tab,List.range_succ,List.map_append,List.map_singleton,next]
    congr 2
    cases n with
    | zero => simp
    | succ m =>
      have l := Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m))
      have r := Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m))
      conv => lhs; rw [fold]
      simp [List.getD,l,r]
  have ht := U.iter (U.ofComp (const [])) hn tab (fun _ _ => rfl) eq
  apply (((ht.pre ((const ()).pair succ)).pair (U.ofComp Computable.id)).map
    (Primrec.list_getD z).to_comp).eq
  intro i n
  simp [tab,List.getD]

/-- Flags distinguish valid terms, valid argument lists and true atoms.
Values in unflagged fields are immaterial. -/
abbrev Data := Bool × ℕ × Bool × List ℕ × Bool
abbrev Info := Input Data
def zeroData : Data := (false,0,true,[],false)
def query (p : Info) : Args := (p.2.1,p.2.2.2.2.2.2.2.1)
def finishStep (p : Info) (h : Bool × ℕ × ℕ × ℕ × Bool) : Data :=
  let k := p.1
  let a := p.2.1
  let b := p.2.2.1
  let l := p.2.2.2.1
  let r := p.2.2.2.2
  let n := r.2.2.2.1.length + 1
  (((k == 1 && b == 0 && h.1) || (k == 3 && r.2.2.1 && h.2.1 == n)),
   (bif k == 1 then a else h.2.2.2.1),
   (k == 0 && l.1 && r.2.2.1),
   (l.2.1 :: r.2.2.2.1),
   ((k == 5 && l.1 && r.1 && l.2.1 == r.2.1) ||
    (k == 6 && r.2.2.1 && h.2.2.1 == n && h.2.2.2.2)))

def evalStep (f : Args → ℕ) (r : Args → Bool) (p : Info) : Data :=
  finishStep p (B.test p.2.1,S.fn.test p.2.1,S.rel.test p.2.1,f (query p),r (query p))

lemma finish_comp : Computable₂ finishStep := by
  have p : Computable (fun x : Info × Bool × ℕ × ℕ × ℕ × Bool => x.1) := fst
  have h : Computable (fun x : Info × Bool × ℕ × ℕ × ℕ × Bool => x.2) := snd
  have k := fst.comp p
  have a := fst.comp (snd.comp p)
  have b := fst.comp (snd.comp (snd.comp p))
  have l := fst.comp (snd.comp (snd.comp (snd.comp p)))
  have r := snd.comp (snd.comp (snd.comp (snd.comp p)))
  have rl := snd.comp (snd.comp r)
  have n := succ.comp (list_length.comp (fst.comp (snd.comp rl)))
  have h₂ := snd.comp h
  have h₃ := snd.comp h₂
  have h₄ := snd.comp h₃
  have eq := (Primrec.beq (α := ℕ)).to_comp
  have bAnd := Primrec.and.to_comp
  have bOr := Primrec.or.to_comp
  have tag (t : ℕ) := eq.comp k (const t)
  have lv := fst.comp (snd.comp l)
  exact (bOr.comp (bAnd.comp (bAnd.comp (tag 1) (eq.comp b (const 0))) (fst.comp h))
      (bAnd.comp (bAnd.comp (tag 3) (fst.comp rl)) (eq.comp (fst.comp h₂) n))).pair
    ((Computable.cond (tag 1) a (fst.comp h₄)).pair
    ((bAnd.comp (bAnd.comp (tag 0) (fst.comp l)) (fst.comp rl)).pair
    ((list_cons.comp lv (fst.comp (snd.comp rl))).pair
    (bOr.comp (bAnd.comp (bAnd.comp (bAnd.comp (tag 5) (fst.comp l)) (fst.comp r))
      (eq.comp lv (fst.comp (snd.comp r))))
      (bAnd.comp (bAnd.comp (bAnd.comp (tag 6) (fst.comp rl))
        (eq.comp (fst.comp h₃) n)) (snd.comp h₄))))))

lemma eval_comp (M : I → Model L) {f : I → Args → ℕ} {r : I → Args → Bool}
    (hd : U X (fun i => (M i).test)) (hf : U X f) (hr : U X r) :
    U X (fun i => fold zeroData (evalStep S (M i) (f i) (r i))) := by
  have a : Computable (fun p : Info => p.2.1) := fst.comp snd
  have q : Computable query := a.pair (fst.comp (snd.comp (snd.comp (snd.comp
    (snd.comp (snd.comp (snd.comp snd)))))))
  exact U.foldCode _ (((U.ofComp Computable.id).pair ((hd.pre a).pair
    ((U.ofComp (S.fn.comp.comp a)).pair ((U.ofComp (S.rel.comp.comp a)).pair
    ((hf.pre q).pair (hr.pre q)))))).map finish_comp)

def Sound (c : ℕ) (d : Data) : Prop :=
  (d.1 = true → ∃ t : Tm B, code S B t = c ∧ (val B t).val = d.2.1) ∧
  (d.2.2.1 = true → ∃ (n : ℕ) (ts : Fin n → Tm B),
    EffectiveSyntax.pack (List.ofFn (code S B ∘ ts)) = c ∧
    args Subtype.val (val B ∘ ts) = d.2.2.2.1) ∧
  (d.2.2.2.2 = true → answer S B c = true)

variable {f : Args → ℕ} {r : Args → Bool}
lemma step_sound (h : Operations S B f r) (k a b : ℕ) (l u : Data)
    (hl : Sound S B a l) (hu : Sound S B b u) :
    Sound S B (node k a b) (evalStep S B f r (k,a,b,l,u)) := by
  letI := B.interp
  simp only [Sound,evalStep,finishStep,query,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,?_,?_⟩
  · rintro (⟨⟨rfl,rfl⟩,ha⟩|⟨⟨rfl,hb⟩,ha⟩)
    · exact ⟨name B ⟨a,ha⟩,rfl,rfl⟩
    · obtain ⟨n,ts,ht,he⟩ := hu.2.1 hb
      rw [← he] at ha ⊢
      simp only [args,List.length_ofFn] at ha
      obtain ⟨g,rfl⟩ := (S.fn.exactArity _ _).mp ha
      refine ⟨.func g ts,?_,(h.1 g (val B ∘ ts)).symm⟩
      unfold code
      rw [tc]
      exact congrArg (node 3 _) ht
  · rintro ⟨⟨rfl,ha⟩,hb⟩
    obtain ⟨t,ht,he⟩ := hl.1 ha
    obtain ⟨n,ts,hs,hv⟩ := hu.2.1 hb
    refine ⟨n+1,Fin.cons t ts,?_,?_⟩
    · rw [List.ofFn_succ]
      simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ]
      exact congrArg₂ (node 0) ht hs
    · rw [args,List.ofFn_succ]
      simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ]
      exact congrArg₂ List.cons he hv
  · rintro (⟨⟨⟨rfl,ha⟩,hb⟩,he⟩|⟨⟨⟨rfl,hb⟩,ha⟩,hr⟩)
    · obtain ⟨t,ht,et⟩ := hl.1 ha
      obtain ⟨s,hs,es⟩ := hu.1 hb
      rw [← ht,← hs]
      exact (atomic_iff S B _ (.equal t s)).mpr
        (show val B t = val B s from Subtype.ext (et.trans (he.trans es.symm)))
    · obtain ⟨n,ts,ht,he⟩ := hu.2.1 hb
      rw [← he] at ha hr
      simp only [args,List.length_ofFn] at ha
      obtain ⟨g,rfl⟩ := (S.rel.exactArity _ _).mp ha
      rw [← ht]
      exact (atomic_iff S B _ (.rel g ts)).mpr ((h.2 g (val B ∘ ts)).mp hr)

def runEval (f : Args → ℕ) (r : Args → Bool) := fold zeroData (evalStep S B f r)

lemma sound (h : Operations S B f r) (c : ℕ) : Sound S B c (runEval S B f r c) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    cases c with
    | zero =>
      rw [runEval,fold_zero]
      refine ⟨by simp [zeroData],fun _ => ⟨0,Fin.elim0,?_,?_⟩,by simp [zeroData]⟩ <;>
        simp [EffectiveSyntax.pack,args,zeroData]
    | succ m =>
      obtain ⟨i,z,e⟩ : ∃ i z, Nat.pair i z = m := ⟨_,_,Nat.pair_unpair m⟩
      obtain ⟨a,b,e'⟩ : ∃ a b, Nat.pair a b = z := ⟨_,_,Nat.pair_unpair z⟩
      subst m z
      change Sound S B (node i a b) (runEval S B f r (node i a b))
      rw [runEval,fold_node]
      exact step_sound S B h _ _ _ _ _
        (ih a (Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))))
        (ih b (Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))))

def Good (f : Args → ℕ) (r : Args → Bool) (t : Tm B) :=
  let d := runEval S B f r (code S B t)
  d.1 = true ∧ d.2.1 = (val B t).val

lemma goodList (l : List (Tm B)) (hl : ∀ t ∈ l, Good S B f r t) :
    let d := runEval S B f r (EffectiveSyntax.pack (l.map (code S B)))
    d.2.2.1 = true ∧ d.2.2.2.1 = l.map (fun t => (val B t).val) := by
  induction l with
  | nil => simp [EffectiveSyntax.pack,runEval,zeroData]
  | cons t l ih =>
    have ht := hl t (by simp)
    have h := ih (fun u hu => hl u (by simp [hu]))
    change (runEval S B f r (node 0 (code S B t)
      (EffectiveSyntax.pack (l.map (code S B))))).2.2.1 = true ∧ _
    simp only [Good,runEval] at ht h
    simp only [runEval,List.map_cons,show ∀ a l, EffectiveSyntax.pack (a :: l) =
      node 0 a (EffectiveSyntax.pack l) from fun _ _ => rfl,fold_node,evalStep,finishStep]
    simp [ht.1,ht.2,h.1,h.2]

lemma goodArgs {n} (ts : Fin n → Tm B) (ht : ∀ j, Good S B f r (ts j)) :
    let d := runEval S B f r (EffectiveSyntax.pack (List.ofFn fun i => code S B (ts i)))
    d.2.2.1 = true ∧ d.2.2.2.1 = args Subtype.val (val B ∘ ts) := by
  have h := goodList S B (f := f) (r := r) (List.ofFn ts) (by
    intro t h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact ht j)
  rw [List.map_ofFn,List.map_ofFn] at h
  exact h

lemma goodTerm (h : Operations S B f r) (t : Tm B) : Good S B f r t := by
  letI := B.interp
  induction t with
  | var j =>
    cases j with
    | inr j => exact Fin.elim0 j
    | inl x =>
      simp [Good,code,tc,vc,free,runEval,evalStep,finishStep,val,x.property]
  | func g ts ih =>
    have hh := goodArgs S B ts ih
    simp only [runEval,code] at hh
    simp only [Good,code,tc,runEval,fold_node,evalStep,finishStep,query,hh.1,hh.2]
    rw [h.1 g (val B ∘ ts)]
    exact ⟨by simp [arity,args],rfl⟩

lemma eval_answer (h : Operations S B f r) (c : ℕ) :
    (runEval S B f r c).2.2.2.2 = answer S B c := by
  letI := B.interp
  apply Bool.eq_iff_iff.mpr
  refine ⟨(sound S B h c).2.2,?_⟩
  rw [answer,bit_true]
  rintro ⟨p,rfl,hp,hr⟩
  cases hp rfl with
  | equal t u =>
    have ht := goodTerm S B h t
    have hu := goodTerm S B h u
    have he : val B t = val B u := hr
    simp only [Good,runEval,code] at ht hu
    change (runEval S B f r (node 5 (code S B t) (code S B u))).2.2.2.2 = true
    simp [runEval,code,evalStep,finishStep,ht.1,hu.1,ht.2,hu.2,he]
  | rel g ts =>
    have hh := goodArgs S B ts (fun j => goodTerm S B h _)
    have he := (h.2 g (val B ∘ ts)).mpr hr
    change (runEval S B f r (node 6 (S.rel.num g)
      (EffectiveSyntax.pack (List.ofFn fun j => code S B (ts j))))).2.2.2.2 = true
    simp only [runEval] at hh
    simp only [runEval,fold_node,evalStep,finishStep,query,hh.1,hh.2,he]
    simp [arity,args]

theorem diagrams : Expected.diagrams := by
  intro L S I X M hd
  refine ⟨fromDiagram S M hd,?_⟩
  rintro ⟨f,r,hf,hr,h⟩
  exact ((eval_comp S M hd hf hr).map (snd.comp (snd.comp (snd.comp snd)))).eq
    (fun i => eval_answer S (M i) (h i))

end
end PC2D1.FND05.C04_01
