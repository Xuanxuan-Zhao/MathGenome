import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SmoothEnvelope
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EffectiveBases
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.SmoothEnvelope
open EffectiveBases FND05 SequenceTrees Lightface C05_01 C05_02 BorelSyntax
open FND04.PairData FND04.Pair FastCodes OracleBlocks TreeNormalForm
open private synced packWitness from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
set_option maxHeartbeats 1500000
variable {s : Set Baire} {z : Base} {E : Setoid (Point s)}
abbrev Pred := ℕ → Baire → Prop
def S (z : Base) (P : Pred) := Sigma11 (m := 1) (r := 1) z (fun a x => P (a 0) (x 0))
variable {P Q : Pred}

lemma S.and (h : S z P) (g : S z Q) : S z (fun i x => P i x ∧ Q i x) :=
  (finite z _ _ h g).1
lemma S.or (h : S z P) (g : S z Q) : S z (fun i x => P i x ∨ Q i x) :=
  (finite z _ _ h g).2
lemma S.congr (h : S z P) (g : ∀ i x, P i x ↔ Q i x) : S z Q :=
  sigmaEq h fun a x => g (a 0) (x 0)

def oneN (i : ℕ) : Numbers 1 := Fin.cons i Fin.elim0
lemma S.sub (h : S z P) {f : ℕ → ℕ} (hf : Primrec f) :
    S z (fun i x => P (f i) x) :=
  pullSigma (m := 1) (r := 1) h (fun a => oneN (f (a.1 0))) Prod.snd
    ((hdHead.map hf).cons (a := fun _ => (Fin.elim0 : Numbers 0)) (C.const _ _))
    (parts z 1 1)

lemma constS {A : Set Baire} (h : Sigma11 z (reals A)) : S z (fun _ x => x ∈ A) :=
  pullSigma (m := 1) (r := 1) h (fun _ => Fin.elim0) Prod.snd (C.const _ _) (parts z 1 1)

def pick (i : Fin 2) := EffectiveBases.select (fun _ : Fin 1 => i)
lemma pickPack (i : Fin 2) (x : Power s 2) : pick i (pack x) = pack (coord x i) :=
  selectPack _ x

lemma pickRC {m r} (j : Fin r) (i : Fin 2) :
    RC (ctx z m r) (fun a => pick i (a.2 j)) := by
  let H := ctx z m r
  apply combine (x := fun a : Args m r => fun _ : Fin 1 => columns 0 2 (a.2 j) i)
  intro b
  have u := ((C.last H).bin (C.const _ 2) Primrec.nat_mul).bin
    (C.const _ i.val) Primrec.nat_add
  simpa only [RC,columns,address,Nat.zero_add] using
    (C.pull (D := H.more) (parts z m r j) (fun a => (a.1,a.2*2+i.val)) (fun _ => rfl)
      ((C.input H).lift.pair u))

lemma S.pick (h : S z P) (i : Fin 2) : S z (fun n x => P n (SmoothEnvelope.pick i x)) :=
  pullSigma (m := 1) (r := 1) h Prod.fst (fun a _ => SmoothEnvelope.pick i (a.2 0))
    (C.input _) (fun _ => pickRC 0 i)

def cat (x y : Point s) : Power s 2 := ![x 0,y 0]
@[simp] lemma leftCat (x y : Point s) : coord (cat x y) 0 = x :=
  funext fun j => congrArg x (Subsingleton.elim _ j)
@[simp] lemma rightCat (x y : Point s) : coord (cat x y) 1 = y :=
  funext fun j => congrArg y (Subsingleton.elim _ j)

def clip (s : Set Baire) (P : Pred) (n : ℕ) : Set (Point s) := pack ⁻¹' {x | P n x}

lemma satS (he : basic z (pairs E.r)) (h : S z P) :
    S z (fun n x => x ∈ pack '' sat E (clip s P n)) := by
  have u := (constS he).and (h.pick 0)
  have t := pullSigma (m := 1) (r := 2) u Prod.fst (fun a _ => a.2 0)
    (C.input _) (fun _ => parts z 1 2 0)
  have g := pullSigma (m := 1) (r := 2) (selectGraph (fun _ : Fin 1 => (1 : Fin 2)) z)
    (fun _ => Fin.elim0) Prod.snd (C.const _ _) (parts z 1 2)
  apply sigmaEq (C05_01.projection z _ (finite z _ _ t g).1)
  intro a x
  change (∃ w, (w ∈ pack '' pairs E.r ∧ P (a 0) (pick 0 w)) ∧ pick 1 w = x 0) ↔ _
  constructor
  · rintro ⟨_,⟨⟨v,hv,rfl⟩,p⟩,e⟩
    rw [pickPack] at p e
    exact ⟨_,⟨_,p,hv⟩,e⟩
  · rintro ⟨y,⟨b,hb,r⟩,ey⟩
    refine ⟨pack (cat b y),⟨⟨_,?_,rfl⟩,?_⟩,?_⟩
    · simpa [pairs] using r
    · rw [pickPack,leftCat]
      exact hb
    · rw [pickPack,rightCat,ey]

/-- Substitute a numerical parameter in the program before synchronization. -/
lemma sections (h : S z P) : ∃ k : ℕ → ℕ, Primrec k ∧
    ∀ i, sectionAt z (k i) = {x | P i x} := by
  obtain ⟨e,he⟩ := TreeNormalForm.analytic z _ h
  have pr := pairT_pr.comp (Primrec.const e) (pairT_pr.comp fstT_pr (sndT_pr.comp sndT_pr))
  obtain ⟨k,hk,g⟩ := ((Generated.pr _ pr).bind generatedInterpreter).uniform.parameters
  have up (i X j) : Oracle.phi (k i) X (pairT (num Fin.elim0) j) =
      Oracle.phi e X (pairT i j) := by simp [g]
  have pn : Primrec (fun i => num (oneN i)) := by
    simp only [num,oneN,List.ofFn_succ,List.ofFn_zero,Fin.cons_zero,tupleT]
    exact Primrec.id
  refine ⟨fun i => k (num (oneN i)),hk.comp pn,fun i => Set.ext fun x => ?_⟩
  change universal (m := 0) (r := 1) z (Fin.cons _ Fin.elim0) (fun _ => x) ↔ P i x
  refine Iff.trans ?_ (he (oneN i) (fun _ => x)).symm
  simp only [universal,Fin.cons_zero,Fin.tail_cons,← TreeNormalForm.projection e]
  have eq (y W) : accepts (k (num (oneN i))) (num Fin.elim0) (oracle z)
      (data (r := 1) (fun _ => x) y) W ↔
      accepts e (num (oneN i)) (oracle z) (data (r := 1) (fun _ => x) y) W := by
    simp only [accepts,up]
  simp only [← eq, TreeNormalForm.projection (k _)]
  constructor
  · rintro ⟨w,p⟩
    let y := fun j => fstT (w j)
    let W := fun j => fstT (sndT (w j))
    let c := fun j => sndT (sndT (w j))
    refine ⟨y,W,c,(synced _ _ _ _ _ _ _).mp ?_⟩
    have ew : packWitness y W c = w := by
      funext j
      unfold packWitness y W c
      rw [(reconstruction (sndT (w j))).1,(reconstruction (w j)).1]
    rwa [ew]
  · rintro ⟨y,W,c,p⟩
    exact ⟨packWitness y W c,(synced _ _ _ _ _ _ _).mpr p⟩

structure Book (z : Base) where
  yes : Pred
  no : Pred
  pos : S z yes
  neg : S z no
  dual : ∀ i, legal z i → ∀ x, no i x ↔ ¬ yes i x
  sep : ∀ i, legal z i → sectionAt z (fstT i) ⊆ {x | yes i x} ∧
    Disjoint {x | yes i x} (sectionAt z (sndT i))
  full : ∀ A, Delta11 z (reals A) → ∃ i, legal z i ∧ ∀ x, yes i x ↔ x ∈ A

lemma books (z) : Nonempty (Book z) := by
  obtain ⟨_,_,_,_,_,_,g⟩ := EffectiveBases.coding
  obtain ⟨D,_,t,p,q⟩ := g z
  let f (b : Prop) (i : ℕ) (x : Baire) := test D b (oneN i) (fun _ => x)
  have eq (i) (v : Valid z (D i)) (b x) : f b i x ↔ (x ∈ denotes ⟨_,v⟩ ↔ b) :=
    testCorrect v _ rfl _ _
  refine ⟨f True,f False,t True,t False,?_,?_,?_⟩
  · intro i hi x
    obtain ⟨v,_⟩ := p i hi
    simp [eq i v]
  · intro i hi
    obtain ⟨v,l,r,_⟩ := p i hi
    have e : {x | f True i x} = denotes ⟨_,v⟩ := Set.ext fun x => (eq i v True x).trans (by simp)
    rw [e]
    exact ⟨l,r⟩
  · intro A h
    obtain ⟨i,hi,v,rfl⟩ := (q A).mp h
    exact ⟨i,hi,fun x => (eq i v True x).trans (by simp)⟩

lemma imageClip (s : Set Baire) (P : Pred) (n x) :
    x ∈ pack '' clip s P n ↔ x ∈ Set.range (@pack s 1) ∧ P n x := by
  constructor
  · rintro ⟨v,p,rfl⟩
    exact ⟨⟨v,rfl⟩,p⟩
  · rintro ⟨⟨v,rfl⟩,p⟩
    exact ⟨v,p,rfl⟩

lemma Book.uniform (b : Book z) (hd : domain z s) {f : ℕ → ℕ} (hf : Primrec f)
    (h : ∀ n, legal z (f n)) :
    Delta11 (m := 1) (r := 1) z (fun a x => x 0 ∈ pack '' clip s b.yes (f (a 0))) := by
  constructor
  · exact ((constS (hd 1).1).and (b.pos.sub hf)).congr fun i x => (imageClip _ _ _ _).symm
  · have t := constS (A := (Set.range (@pack s 1))ᶜ) (hd 1).2
    apply sigmaEq (t.or (b.neg.sub hf))
    intro a x
    change (_ ∈ _ᶜ ∨ b.no (f (a 0)) (x 0)) ↔ ¬ x 0 ∈ pack '' clip s b.yes (f (a 0))
    rw [imageClip,b.dual _ (h _),Set.mem_compl_iff]
    tauto

lemma Book.eff (b : Book z) (hd : domain z s) {i} (hi : legal z i) :
    effective z (clip s b.yes i) := by
  have h := b.uniform hd (.const i) (fun _ => hi)
  exact ⟨pullSigma (m := 0) (r := 1) h.1 (fun _ => oneN 0) Prod.snd (C.const _ _) (parts z 0 1),
    pullSigma (m := 0) (r := 1) h.2 (fun _ => oneN 0) Prod.snd (C.const _ _) (parts z 0 1)⟩

lemma satBasic (he : basic z (pairs E.r)) {A : Set (Point s)} (ha : basic z A) :
    basic z (sat E A) := by
  have h := satS he (constS ha)
  have eq : clip s (fun _ x => x ∈ pack '' A) 0 = A := Set.preimage_image_eq _ inj
  rw [← eq]
  exact pullSigma (m := 0) (r := 1) h (fun _ => oneN 0) Prod.snd (C.const _ _) (parts z 0 1)

lemma Book.step (b : Book z) {A B : Set (Point s)} {e d}
    (ha : sectionAt z e = pack '' A) (hb : sectionAt z d = pack '' B)
    (h : Disjoint A B) :
    legal z (pairT e d) ∧ A ⊆ clip s b.yes (pairT e d) ∧
      Disjoint (clip s b.yes (pairT e d)) B := by
  have u : legal z (pairT e d) := by
    unfold legal
    rw [(projections _ _).1,(projections _ _).2,ha,hb]
    exact Set.disjoint_image_of_injective inj h
  obtain ⟨l,r⟩ := b.sep _ u
  rw [(projections _ _).1,ha] at l
  rw [(projections _ _).2,hb] at r
  exact ⟨u,fun x hx => l ⟨x,hx,rfl⟩,Set.disjoint_left.mpr
    fun x hx hy => Set.disjoint_left.mp r hx ⟨x,hy,rfl⟩⟩

lemma unionDelta {C : ℕ → Set (Point s)}
    (h : Delta11 (m := 1) (r := 1) z (fun a x => x 0 ∈ pack '' C (a 0))) :
    effective z (⋃ i, C i) := by
  unfold effective
  rw [Set.image_iUnion]
  constructor
  · apply sigmaEq (((C05_01.numbers z _).1 h.1).1)
    intro a x
    simp [reals]
  · apply sigmaEq (((C05_01.numbers z _).1 h.2).2)
    intro a x
    simp [reals]

theorem separation : Expected.separation := by
  intro s z E hd he A B ha hb hn
  obtain ⟨b⟩ := books z
  obtain ⟨e,ea⟩ := (indexed z _).mp (satBasic he ha)
  obtain ⟨d,eb⟩ := (indexed z _).mp (satBasic he hb)
  obtain ⟨k,hk,ek⟩ := sections (satS he b.pos)
  let nextIndex := fun i => pairT (k i) d
  let f := fun n : ℕ => nextIndex^[n] (pairT e d)
  let C := fun i => clip s b.yes (f i)
  have hf : Primrec f := Primrec.nat_iterate .id (.const _) (h := fun _ => nextIndex)
    ((pairT_pr.comp hk (.const d)).comp₂ .right)
  have fs (n) : f (n+1) = pairT (k (f n)) d := Function.iterate_succ_apply' _ _ _
  have start := b.step ea eb (Set.disjoint_left.mpr (by
    rintro v ⟨x,hx,r⟩ ⟨y,hy,t⟩
    exact hn x hx y hy (E.trans r (E.symm t))))
  have step (n) (h : Disjoint (C n) (sat E B)) :
      legal z (f (n+1)) ∧ sat E (C n) ⊆ C (n+1) ∧ Disjoint (C (n+1)) (sat E B) := by
    unfold C
    rw [fs]
    apply b.step (ek (f n)) eb
    apply Set.disjoint_left.mpr
    rintro v ⟨x,hx,r⟩ ⟨y,hy,t⟩
    exact Set.disjoint_left.mp h hx ⟨y,hy,E.trans t (E.symm r)⟩
  have dis (n) : Disjoint (C n) (sat E B) := by
    induction n with
    | zero => exact start.2.2
    | succ n ih => exact (step n ih).2.2
  have ok (n) : legal z (f n) := by
    cases n with
    | zero => exact start.1
    | succ n => exact (step n (dis n)).1
  have sub (n) : sat E (C n) ⊆ C (n+1) := (step n (dis n)).2.1
  have u := b.uniform hd hf ok
  have v := unionDelta (C := C) u
  have closed (x y) (r : E.r x y) (p : x ∈ ⋃ i, C i) : y ∈ ⋃ i, C i := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp p
    exact Set.mem_iUnion.mpr ⟨i+1,sub i ⟨x,hi,r⟩⟩
  refine ⟨C,u,start.2.1,sub,dis,?_,?_,fun x y r => ⟨closed x y r,closed y x (E.symm r)⟩,
    v,(C05_04.suslinKleene z _).mpr v⟩
  · exact fun x hx => Set.mem_iUnion.mpr ⟨0,start.2.1 ⟨x,hx,E.refl x⟩⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (dis i) hi ⟨x,hy,E.refl x⟩

lemma complBasic (hd : domain z s) {A : Set (Point s)} (ha : effective z A) :
    basic z Aᶜ := by
  unfold EffectiveBases.basic
  rw [show Aᶜ = Set.univ \ A by ext; simp,Set.image_sdiff inj,Set.image_univ]
  exact (finite z _ _ (hd 1).1 ha.2).1

lemma rectangles (hd : domain z s) (x y : Point s) :
    envelope z E x y ↔ ∀ A B : Set (Point s), basic z A → basic z B →
      x ∈ A → y ∈ B → ∃ u ∈ A, ∃ v ∈ B, E.r u v := by
  let : TopologicalSpace (Point s) := tau z s 1
  have t := (EffectiveBases.topology z s hd 1).2.1
  unfold envelope
  rw [(t.prod t).mem_closure_iff]
  constructor
  · intro h A B ha hb hx hy
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,r⟩ := h _ ⟨A,ha,B,hb,rfl⟩ ⟨hx,hy⟩
    exact ⟨u,hu,v,hv,r⟩
  · rintro h _ ⟨A,ha,B,hb,rfl⟩ ⟨hx,hy⟩
    obtain ⟨u,hu,v,hv,r⟩ := h A B ha hb hx hy
    exact ⟨(u,v),⟨hu,hv⟩,r⟩

theorem agreement : Expected.agreement := by
  intro s z E hd he x y
  rw [rectangles hd]
  constructor
  · intro h A ha hi
    constructor
    · intro hx
      by_contra hy
      obtain ⟨u,hu,v,hv,r⟩ := h A Aᶜ ha.1 (complBasic hd ha) hx hy
      exact hv ((hi u v r).mp hu)
    · intro hy
      by_contra hx
      obtain ⟨u,hu,v,hv,r⟩ := h Aᶜ A (complBasic hd ha) ha.1 hx hy
      exact hu ((hi u v r).mpr hv)
  · intro h A B ha hb hx hy
    by_contra hn
    obtain ⟨C,_,_,_,_,l,r,i,d,_⟩ := separation z E hd he A B ha hb
      (fun u hu v hv e => hn ⟨u,hu,v,hv,e⟩)
    exact Set.disjoint_left.mp r ((h _ d i).mp (l hx)) hy

lemma ordinary {A : Set Baire} (ha : Sigma11 z (reals A)) : Analytic.analytic A := by
  obtain ⟨T,_,e⟩ := (trees z _).mp ha
  refine (C02_01.analytic_iff_closed _).mpr
    ⟨_,(D03_01.closedPaths (T Fin.elim0)).preimage D03_01.packCont,?_⟩
  ext x
  have h := (Iff.of_eq (congrFun (congrFun e Fin.elim0) (fun _ => x))).trans
    (D03_01.projectRows _ _ _)
  exact h.trans ⟨fun ⟨w,p⟩ => ⟨(x,w),p,rfl⟩,fun ⟨⟨u,w⟩,p,q⟩ => by
    change u = x at q
    subst u
    exact ⟨w,p⟩⟩

theorem smooth : Expected.smooth := by
  intro s z E hs hd he
  have : PolishSpace s := hs.polishSpace
  have h := agreement z E hd he
  have eq : Equivalence (envelope z E) :=
    ⟨fun x => (h x x).mpr fun _ _ _ => Iff.rfl,
     fun {x y} p => (h y x).mpr fun A d i => ((h x y).mp p A d i).symm,
     fun {x y w} p q => (h x w).mpr fun A d i =>
       ((h x y).mp p A d i).trans ((h y w).mp q A d i)⟩
  let T := {A : Set (Point s) | effective z A ∧ invariant E A}
  have ht : T.Countable := (EffectiveBases.topology z s hd 1).1.mono fun _ ha => ha.1.1
  have hu : T.Nonempty := by
    refine ⟨Set.univ,?_,fun _ _ _ => Iff.rfl⟩
    unfold effective
    rw [Set.image_univ]
    exact hd 1
  obtain ⟨f,hf⟩ := ht.exists_surjective hu
  have fam : C04_01.HasSeparatingFamily ⟨_,eq⟩ := by
    refine ⟨fun n => (f n).val,fun n => ?_,fun x y => ?_⟩
    · have d := (f n).property.1
      have m := (D03_01.borelTest _).mpr ⟨ordinary d.1,ordinary (A := (pack '' (f n).val)ᶜ) d.2⟩
      rw [← BorelSpace.measurable_eq (α := Baire)] at m
      simpa only [Set.preimage_image_eq _ inj] using m.preimage (cont (s := s) (k := 1)).measurable
    · refine (h x y).trans ⟨fun p n => p _ (f n).property.1 (f n).property.2,?_⟩
      intro p A d i
      obtain ⟨n,hn⟩ := hf ⟨A,d,i⟩
      simpa only [hn] using p n
  exact ⟨eq,fam,(C04_01.smooth_iff _).mpr fam⟩

lemma existsS (h : S z P) : S z (fun i _ => ∃ w, P i w) := by
  exact C05_01.projection z _ (pullSigma (m := 1) (r := 2) h Prod.fst
    (fun a _ => a.2 0) (C.input _) (fun _ => parts z 1 2 0))

lemma illegalS (z) : S z (fun i _ => ¬ legal z i) :=
  pullSigma (m := 1) (r := 1) (legalPi z) Prod.fst (fun _ => Fin.elim0)
    (C.input _) (fun i => Fin.elim0 i)

namespace Book
variable (b : Book z)

def breach (E : Setoid (Point s)) (i : ℕ) :=
  ∃ w, w ∈ pack '' pairs E.r ∧ b.yes i (pick 0 w) ∧ b.no i (pick 1 w)
def same (i : ℕ) (w : Baire) :=
  (b.yes i (pick 0 w) ∧ b.yes i (pick 1 w)) ∨
  (b.no i (pick 0 w) ∧ b.no i (pick 1 w))

lemma breach_iff {i} (hi : legal z i) :
    b.breach E i ↔ ¬ invariant E (clip s b.yes i) := by
  constructor
  · rintro ⟨_,⟨v,r,rfl⟩,p,q⟩ h
    rw [pickPack] at p q
    exact (b.dual _ hi _).mp q ((h _ _ r).mp p)
  · intro hn
    by_contra h
    have step (x y) (r : E.r x y) (hx : x ∈ clip s b.yes i) : y ∈ clip s b.yes i := by
      by_contra hy
      apply h
      refine ⟨pack (cat x y),⟨_,?_,rfl⟩,?_,?_⟩
      · simpa [pairs] using r
      · rw [pickPack,leftCat]
        exact hx
      · rw [pickPack,rightCat,b.dual _ hi]
        exact hy
    exact hn fun x y r => ⟨step x y r,step y x (E.symm r)⟩

lemma same_iff {i} (hi : legal z i) (v : Power s 2) :
    b.same i (pack v) ↔
      (coord v 0 ∈ clip s b.yes i ↔ coord v 1 ∈ clip s b.yes i) := by
  simp only [same,pickPack,b.dual _ hi,clip,Set.mem_preimage,Set.mem_ofPred_eq]
  tauto

lemma packedAgreement (hd : domain z s) (he : basic z (pairs E.r)) (v : Power s 2) :
    (∀ i, ¬ legal z i ∨ b.breach E i ∨ b.same i (pack v)) ↔
      envelope z E (coord v 0) (coord v 1) := by
  rw [agreement z E hd he]
  constructor
  · intro h A ha hi
    obtain ⟨i,l,p⟩ := b.full _ ha
    have e : clip s b.yes i = A := by
      unfold clip
      rw [show {x | b.yes i x} = pack '' A from Set.ext p,Set.preimage_image_eq _ inj]
    rw [← e] at hi ⊢
    exact (b.same_iff l v).mp (((h i).resolve_left (not_not.mpr l)).resolve_left
      (fun r => (b.breach_iff l).mp r hi))
  · intro h i
    by_cases l : legal z i
    · right
      by_cases r : invariant E (clip s b.yes i)
      · exact Or.inr ((b.same_iff l v).mpr (h _ (b.eff hd l) r))
      · exact Or.inl ((b.breach_iff l).mpr r)
    · exact Or.inl l

end Book

theorem analytic : Expected.analytic := by
  intro s z E hd he
  obtain ⟨b⟩ := books z
  have bad : S z (fun i _ => b.breach E i) :=
    existsS ((constS he).and ((b.pos.pick 0).and (b.neg.pick 1)))
  have matchS : S z b.same := ((b.pos.pick 0).and (b.pos.pick 1)).or
    ((b.neg.pick 0).and (b.neg.pick 1))
  have allS := ((C05_01.numbers z _).1 ((illegalS z).or (bad.or matchS))).2
  apply sigmaEq (finite z _ _ (hd 2).1 allS).1
  intro a x
  change (x 0 ∈ Set.range (@pack s 2) ∧
    ∀ i, ¬ legal z i ∨ b.breach E i ∨ b.same i (x 0)) ↔ _
  constructor
  · rintro ⟨⟨v,e⟩,h⟩
    rw [← e] at h
    exact ⟨v,(b.packedAgreement hd he v).mp h,e⟩
  · rintro ⟨v,h,e⟩
    refine ⟨⟨v,e⟩,?_⟩
    rw [← e]
    exact (b.packedAgreement hd he v).mpr h
end
end PC2D1.FND06.SmoothEnvelope
