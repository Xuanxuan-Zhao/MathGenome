import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ChangeBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DomainCopy
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth PC2D1.FND06.DomainCopy
universe u v w z t l
namespace PC2D1.FND06.ChangeBase
noncomputable section
variable {M : Type u} {Q : Type v} {B : Base M Q}


/-- Supply the two local conditions used to read the support coding. -/
theorem supportOfAxioms [Nonempty M]
    (pair : Core.satisfies B.r Core.pairingAx default)
    (sep : ∀ n (p : Form (Option (Fin n))), Core.satisfies B.r (Core.separation p) default) :
    SupportFragment B :=
  ⟨pair,fun n p v => (separationSemantics B.r p).mp (sep n p) B.support v⟩

theorem weakSupport [Nonempty M] (Z : SetTheory.models B.r SetTheory.weakTheory) :
    SupportFragment B :=
  supportOfAxioms (Z _ (by simp [SetTheory.weakTheory]))
    (fun n p => Z _ (.inl (.inr ⟨n,p,rfl⟩)))

theorem zfSupport [Nonempty M] (Z : SetTheory.models B.r Core.ZF) :
    SupportFragment B :=
  supportOfAxioms (Z _ (by simp [Core.ZF]))
    (fun n p => Z _ (.inl (.inr ⟨n,p,rfl⟩)))

/-- In a set fragment only the Collection and Choice instances on the
coded input domain used by the truth lemma are needed. -/
theorem localFragment [Nonempty Q] (Z : SetTheory.models B.s SetTheory.weakTheory)
    (D : Decoders B) (I : B.instances (needed B)) : Fragment B :=
  fragmentOfInstances D I (fun n p => Z _ (.inl (.inr ⟨n,Core.exist p,rfl⟩)))

theorem supplyingFragment [Nonempty M] (Z : SetTheory.models B.r Core.ZFC) :
    Fragment (supplier B) :=
  Codes.fragment (B := supplier B) ⟨rfl,rfl,fun _ => rfl⟩
    (fun p h => Z p (.inr h)) (Z _ (.inl rfl))

theorem transfer : transferExpected.{u,v} := by
  intro M Q B H E
  let up : B.Input → (supplier B).Input := fun X => ⟨_, (H _).mp X.property⟩
  let down : (supplier B).Input → B.Input := fun X => ⟨_, (H _).mpr X.property⟩
  let e : B.Action := E.image ∘ up
  have m (n) (A : (Fin n → B.K) → Prop) (D : (Fin n → B.Lg) → Prop) :
      B.Maps e n A D ↔ (supplier B).Maps E.image n A D := by
    cases n with
    | zero => rfl
    | succ n =>
      constructor
      · rintro ⟨X,h,k⟩
        exact ⟨up X,h,k⟩
      · rintro ⟨X,h,k⟩
        exact ⟨down X,h,k⟩
  have L := E.laws
  have law : Preserves B e := by
    constructor
    · exact fun n => (m _ _ _).mpr (L.top n)
    · exact fun a => (m _ _ _).mpr (L.fixed a)
    · exact fun X a => L.membership (up X) a
    · exact fun h => (m _ _ _).mpr (L.neg ((m _ _ _).mp h))
    · exact fun h k => (m _ _ _).mpr (L.inter ((m _ _ _).mp h) ((m _ _ _).mp k))
    · exact fun h f => (m _ _ _).mpr (L.subst ((m _ _ _).mp h) f)
    · exact (m _ _ _).mpr L.equality
    · exact (m _ _ _).mpr L.order
    · exact fun n => (m _ _ _).mpr (L.coding n)
    · exact fun h i => (m _ _ _).mpr (L.bounded ((m _ _ _).mp h) i)
  refine ⟨⟨e,law⟩,fun X Y h => congrArg E.image (show up X = Y from Subtype.ext h),?_⟩
  intro g G
  refine ⟨fun X => G.1 (up X),?_⟩
  intro z hz
  obtain ⟨X,h⟩ := G.2 z hz
  exact ⟨down X,h⟩

theorem ambient : ambientExpected.{u,v,w} := by
  intro M _ Q B A E P Z H
  obtain ⟨F,h,g⟩ := transfer A E.toShort
  exact ⟨F,h,ambientUltrapower P Z H F E.graph (g _ E.codes)⟩

theorem traces {X : Type w} {Y : Type z} {s : X → X → Prop} {r : Y → Y → Prop}
    {D : X → Y → Prop} (H : Diagram s r D) : Traces (M := M) s r D := by
  intro e c d he hc hd x y h hy
  have hx : Acc s x := by
    induction hy generalizing x with
    | intro y _ ih =>
      refine Acc.intro x ?_
      intro z hz
      obtain ⟨b,hb⟩ := H.left h z hz
      exact ih b ((H.mem hb h).mp hz) z hb
  have eq := H.collapse e he c d hc hd h hx hy
  refine ⟨hx,eq,fun A => ?_⟩
  ext a
  change (a ∈ A ∧ ∃ b, s b x ∧ c b = a) ↔ (a ∈ A ∧ ∃ b, r b y ∧ d b = a)
  rw [← hc x hx,← hd y hy,eq]

theorem ranks : ranksExpected.{u,v,w,z} := by
  intro M Q B E F U R D k i H K ρ δ c d j h hc hj hd hh
  let S : Shared F E R := {
    k := Equiv.refl _
    l := Equiv.refl _
    common := D
    cut := k
    coord := i
    images := by
      intro X Y e a b
      have eq : X.val = Y.val := by
        ext x
        obtain ⟨m,n,rfl⟩ := B.small.onto x
        exact e m n
      rw [U X Y eq]
      rfl }
  obtain ⟨g,f,p⟩ := compareRanks S H K ρ δ c d j h hc hj hd hh
  refine ⟨S,rfl,rfl,g,?_,p⟩
  intro V W T T' A
  obtain ⟨L,o,r,_,v,_⟩ := f V W T T' A 2
  exact ⟨f V W T T' A,L,o,r,v _ _ k (T.mono 1 _ (T.power 0 _ T.start)),
    fun x y a b _ => v x y a (T.mono 1 _ (T.power 0 x b)),traces o⟩

open private firstCoord coords from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem pairUnique {r : M → M → Prop} {a b c d p : M}
    (h : Core.kuratowski r a b p) (g : Core.kuratowski r c d p) : a = c ∧ b = d := by
  have e := (firstCoord g a).mp ((firstCoord h a).mpr rfl)
  subst c
  have u := (coords g b).mp ((coords h b).mpr (.inr rfl))
  have v := (coords h d).mp ((coords g d).mpr (.inr rfl))
  exact ⟨rfl,u.elim (fun x => v.elim (fun y => x.trans y.symm) Eq.symm) id⟩

/- We need the same syntax on both sides of each elementary map.
On the ground domain we obtain two projection graphs by selection.
At the support we use the forward graph from the base. Internal ordinal
minimality on the separated disagreement set proves uniqueness in both
presentations, including in externally ill-founded models. -/
namespace OrdCode
variable {α : Type} {r : M → M → Prop} {b : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))

def maximumF (x y z : α) : Form α :=
  (Core.eq z x ⊓ (Core.eq y x ⊔ Core.mem y x)) ⊔ (Core.eq z y ⊓ Core.mem x y)

def beforeF (x y a d : α) : Form α :=
  Core.exist (Core.exist (maximumF (↑₂ x) (↑₂ y) v1 ⊓
    (maximumF (↑₂ a) (↑₂ d) v0 ⊓
    (Core.mem v1 v0 ⊔ (Core.eq v1 v0 ⊓
      (Core.mem (↑₂ x) (↑₂ a) ⊔ (Core.eq (↑₂ x) (↑₂ a) ⊓ Core.mem (↑₂ y) (↑₂ d))))))))

def entryF (j : TupleForm 5) (f g x y z : α) : Form α :=
  Formula.relabel ![f,g,x,y,z] j

def entry (r : M → M → Prop) (j : TupleForm 5) (f g x y z : M) :=
  Core.truth r j ![f,g,x,y,z]

def validF (j : TupleForm 5) (b f g : α) : Form α :=
  Core.ball b (Core.ball (↑₁ b) (Core.bex (↑₂ b) (entryF j (↑₃ f) (↑₃ g) v2 v1 v0))) ⊓
  (Core.ball b (Core.bex (↑₁ b) (Core.bex (↑₂ b) (entryF j (↑₃ f) (↑₃ g) v1 v0 v2))) ⊓
  Core.ball b (Core.ball (↑₁ b) (Core.ball (↑₂ b)
    (Core.ball (↑₃ b) (Core.ball (some (↑₃ b)) (Core.ball (some (some (↑₃ b)))
     ((entryF j (↑₆ f) (↑₆ g) v5 v4 v3).imp
       ((entryF j (↑₆ f) (↑₆ g) v2 v1 v0).imp
         ((Core.mem v3 v0).iff (beforeF v5 v4 v2 v1))))))))))

def Valid (r : M → M → Prop) (b : M) (e : M → M → M → Prop) :=
  (∀ x, r x b → ∀ y, r y b → ∃ z, r z b ∧ e x y z) ∧
  (∀ z, r z b → ∃ x, r x b ∧ ∃ y, r y b ∧ e x y z) ∧
  ∀ x, r x b → ∀ y, r y b → ∀ z, r z b → ∀ a, r a b → ∀ d, r d b → ∀ w, r w b →
    e x y z → e a d w → (r z w ↔ PairBefore r x y a d)

theorem memR (r : M → M → Prop) (x y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (Core.mem x y) s ↔ r (s x) (s y) := Iff.rfl
theorem eqR (r : M → M → Prop) (x y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (Core.eq x y) s ↔ s x = s y := Iff.rfl

theorem entryR (r : M → M → Prop) (j : TupleForm 5) (f g x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (entryF j f g x y z) s ↔
      entry r j (s f) (s g) (s x) (s y) (s z) := by
  let _ := Core.interpret r
  unfold entryF entry Core.truth
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  obtain ⟨i,h⟩ := i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem validR (r : M → M → Prop) (j : TupleForm 5) (b f g : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (validF j b f g) s ↔
      Valid r (s b) (entry r j (s f) (s g)) := by
  let _ := Core.interpret r
  simp only [validF,Core.ball,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_iff,entryR,memR,Option.elim,beforeF,maximumF,
    Formula.realize_sup,eqR]
  rfl

def mismatch (j : TupleForm 5) : Form (Option (Fin 5)) :=
  Core.bex (some 0) (Core.bex (some (some 0))
    (entryF j (↑₃ 1) (↑₃ 2) v1 v0 v2 ⊓ (entryF j (↑₃ 3) (↑₃ 4) v1 v0 v2).not))

def Sep (r : M → M → Prop) (b : M) :=
  ∀ n (p : Form (Option (Fin n))) (v : Fin n → M),
    ∃ d, ∀ x, r x d ↔ r x b ∧ Core.truth r p (fun i => i.elim x v)

theorem subset (D : Sep r b) (j : TupleForm 5) (f g h k : M) :
    ∃ d, ∀ z, r z d ↔ r z b ∧ ∃ x, r x b ∧ ∃ y, r y b ∧
      entry r j f g x y z ∧ ¬entry r j h k x y z := by
  obtain ⟨d,hd⟩ := D 5 (mismatch j) ![b,f,g,h,k]
  refine ⟨d,fun z => (hd z).trans ?_⟩
  let _ := Core.interpret r
  simp only [Core.truth,mismatch,Core.bex,existClause,Formula.realize_inf,
    Formula.realize_not,memR,entryR,Option.elim]
  rfl

variable {j : TupleForm 5} {f g h k : M}

theorem uniqueness (o : IsOrdinal r b) (D : Sep r b)
    (A : Valid r b (entry r j f g)) (B : Valid r b (entry r j h k)) :
    ∀ x, r x b → ∀ y, r y b → ∀ z, r z b →
      entry r j f g x y z → entry r j h k x y z := by
  let _ : Nonempty M := ⟨b⟩
  obtain ⟨_,minim,irr,tri,_⟩ := (ordinalRealize r (fun _ => b) ()).2.1.mp o
  obtain ⟨d,hd⟩ := subset D j f g h k
  intro i hi l hl m hm hm'
  by_contra no
  obtain ⟨z,hz,least⟩ := minim d (fun t u => ((hd t).mp u).1)
    ⟨m,(hd m).mpr ⟨hm,i,hi,l,hl,hm',no⟩⟩
  obtain ⟨hz',x,hx,y,hy,e,ne⟩ := (hd z).mp hz
  have prev (w) (hw : r w b) (lt : r w z) (a) (ha : r a b) (c) (hc : r c b)
      (u : entry r j f g a c w) : entry r j h k a c w := by
    by_contra n
    exact least w ((hd w).mpr ⟨hw,a,ha,c,hc,u,n⟩) lt
  obtain ⟨w,hw,t⟩ := B.1 x hx y hy
  rcases tri z hz' w hw with rfl|lt|lt
  · exact ne t
  · obtain ⟨a,ha,c,hc,v⟩ := B.2.1 z hz'
    obtain ⟨u,hu,p⟩ := A.1 a ha c hc
    have before := (B.2.2 _ ha _ hc _ hz' _ hx _ hy _ hw v t).mp lt
    have uz := (A.2.2 _ ha _ hc _ hu _ hx _ hy _ hz' p e).mpr before
    have q := prev u hu uz a ha c hc p
    have self := (B.2.2 _ ha _ hc _ hu _ ha _ hc _ hz' q v).mp uz
    exact irr z hz' ((B.2.2 _ ha _ hc _ hz' _ ha _ hc _ hz' v v).mpr self)
  · obtain ⟨a,ha,c,hc,v⟩ := A.2.1 w hw
    have q := prev w hw lt a ha c hc v
    have before := (A.2.2 _ ha _ hc _ hw _ hx _ hy _ hz' v e).mp lt
    exact irr w hw ((B.2.2 _ ha _ hc _ hw _ hx _ hy _ hw q t).mpr before)

def Presents (C : Coding r b) (j : TupleForm 5) :=
  ∃ f g, ∀ x y z : Below r b, entry r j f g x.val y.val z.val ↔ C.pair x y = z

theorem valid {C : Coding r b}
    (e : ∀ x y z : Below r b, entry r j f g x.val y.val z.val ↔ C.pair x y = z) :
    Valid r b (entry r j f g) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    let z := C.pair ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨z.val,z.property,(e ⟨x,hx⟩ ⟨y,hy⟩ z).mpr rfl⟩
  · intro z hz
    obtain ⟨x,y,p⟩ := C.onto ⟨z,hz⟩
    exact ⟨_,x.property,_,y.property,(e x y ⟨z,hz⟩).mpr p⟩
  · intro x hx y hy z hz a ha d hd w hw p q
    have m := C.order ⟨x,hx⟩ ⟨y,hy⟩ ⟨a,ha⟩ ⟨d,hd⟩
    rw [(e ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩).mp p,(e ⟨a,ha⟩ ⟨d,hd⟩ ⟨w,hw⟩).mp q] at m
    exact m

def pairF (j : TupleForm 5) (b x y z : α) : Form α :=
  Core.mem z b ⊓ Core.exist (Core.exist
    (validF j (↑₂ b) v1 v0 ⊓ entryF j v1 v0 (↑₂ x) (↑₂ y) (↑₂ z)))

theorem pairR {C : Coding r b} (D : Sep r b) (P : Presents C j) (a x y z : α)
    (s : α → M) (ha : s a = b) (i l : Below r b) (hx : s x = i.val) (hy : s y = l.val) :
    @Formula.Realize L M (Core.interpret r) α (pairF j a x y z) s ↔
      s z = (C.pair i l).val := by
  let _ := Core.interpret r
  simp only [pairF,Formula.realize_inf,memR,existClause,validR,entryR,Option.elim,ha,hx,hy]
  obtain ⟨f,g,e⟩ := P
  constructor
  · rintro ⟨hz,h,k,H,m⟩
    exact congrArg Subtype.val ((e i l ⟨s z,hz⟩).mp
      (uniqueness C.ord D H (valid e) _ i.property _ l.property _ hz m)).symm
  · intro h
    rw [h]
    exact ⟨(C.pair i l).property,f,g,valid e,(e i l _).mpr rfl⟩

def tupleF (j : TupleForm 5) : (n : ℕ) → {α : Type} → α → α → (Fin (n+1) → α) → Form α
  | 0,_,_,z,t => Core.eq z (t 0)
  | n+1,_,a,z,t => Core.exist
    (tupleF j n (some a) none (fun i => some (t i.castSucc)) ⊓
      pairF j (some a) none (some (t (Fin.last _))) (some z))

theorem tupleR {C : Coding r b} (D : Sep r b) (P : Presents C j)
    (n : ℕ) (a z : α) (t : Fin (n+1) → α) (s : α → M) (ha : s a = b)
    (i : Fin (n+1) → Below r b) (ht : ∀ k, s (t k) = (i k).val) :
    @Formula.Realize L M (Core.interpret r) α (tupleF j n a z t) s ↔
      s z = (tuple C.pair n i).val := by
  let _ := Core.interpret r
  induction n generalizing α with
  | zero => simp only [tupleF,PreExtender.tuple,eqR,ht]
  | succ n ih =>
    rw [tupleF,existClause]
    let l := tuple C.pair n (fun k => i k.castSucc)
    let v := fun x : M => fun m : Option α => m.elim x s
    have u (x : M) := ih (some a) none (fun k => some (t k.castSucc)) (v x) ha
      (fun k => i k.castSucc) (fun k => ht _)
    have p := pairR D P (some a) none (some (t (Fin.last _))) (some z) (v l.val) ha l
      (i (Fin.last _)) rfl (ht _)
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨e,g⟩ := Formula.realize_inf.mp h
      have ex : x = l.val := (u x).mp e
      subst x
      exact p.mp g
    · intro h
      exact ⟨l.val,Formula.realize_inf.mpr ⟨(u _).mpr rfl,p.mpr h⟩⟩

abbrev SyntaxOfTuples := ∀ n : ℕ, Form (Option (Option (Fin (n+1))))

def Reads (r : M → M → Prop) (b : M) {K : Type v} (p : K → K → K) (i : K → M)
    (q : SyntaxOfTuples) :=
  ∀ n (t : Fin (n+1) → K) a,
    Core.truth r (q n) (fun j => j.elim b (fun k => k.elim a (i ∘ t))) ↔ r (i (tuple p n t)) a

def testF (j : TupleForm 5) : SyntaxOfTuples := fun n =>
  Core.exist (tupleF j n v1 v0 (fun i => ↑₃ i) ⊓ Core.mem v0 v2)

theorem reads {C : Coding r b} (D : Sep r b) (P : Presents C j) :
    Reads r b C.pair Subtype.val (testF j) := by
  intro n t a
  let _ := Core.interpret r
  unfold Core.truth testF
  rw [existClause]
  let s := fun x : M => fun m : Option (Option (Option (Fin (n+1)))) =>
    m.elim x (fun i => i.elim b (fun k => k.elim a (Subtype.val ∘ t)))
  have e (x : M) := tupleR D P n v1 v0 (fun i => ↑₃ i) (s x) rfl t (fun _ => rfl)
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨p,q⟩ := Formula.realize_inf.mp h
    have h' : x = (tuple C.pair n t).val := (e x).mp p
    subst x
    exact q
  · exact fun h => ⟨_,Formula.realize_inf.mpr ⟨(e _).mpr rfl,h⟩⟩

def projections : TupleForm 5 := Core.eval 0 4 2 ⊓ Core.eval 1 4 3
def forward : TupleForm 5 := Core.exist
  (Core.pair (some 2) (some 3) none ⊓ Core.eval (some 0) none (some 4))

theorem supportPresentation (Z : SupportFragment B) : Presents B.large forward := by
  let _ : Nonempty M := ⟨B.κ⟩
  let _ := Core.interpret B.r
  have pair (x y : M) : ∃ p, Core.kuratowski B.r x y p := by
    have mk := (pairingSemantics B.r).mp Z.1
    obtain ⟨i,hi⟩ := mk x x
    obtain ⟨k,hk⟩ := mk x y
    obtain ⟨p,hp⟩ := mk i k
    exact ⟨p,i,hi,k,hk,hp⟩
  obtain ⟨h,hh⟩ := B.ambientCode
  refine ⟨h,h,?_⟩
  intro x y z
  unfold entry Core.truth forward
  rw [existClause]
  let s := fun p : M => fun m : Option (Fin 5) => m.elim p ![h,h,x.val,y.val,z.val]
  have e (p) := (graphFormulas B.r (s p) (some 2) (some 3) none).1
  have g (p) := (graphFormulas B.r (s p) (some 0) none (some 4)).2.1
  constructor
  · rintro ⟨p,u⟩
    obtain ⟨u,v⟩ := Formula.realize_inf.mp u
    obtain ⟨a,b,k,l⟩ := (hh p z.val).mp ((g p).mp v)
    have eq : x.val = a.val ∧ y.val = b.val := pairUnique ((e p).mp u) k
    rw [Subtype.ext eq.1,Subtype.ext eq.2]
    exact Subtype.ext l
  · intro u
    obtain ⟨p,k⟩ := pair x.val y.val
    exact ⟨p,Formula.realize_inf.mpr ⟨(e p).mpr k,
      (g p).mpr ((hh p z.val).mpr ⟨x,y,k,congrArg Subtype.val u⟩)⟩⟩

theorem supportReads (Z : SupportFragment B) :
    Reads B.r B.support B.large.pair Subtype.val (testF forward) := reads Z.2 (supportPresentation Z)

theorem groundSep (H : Fragment B) : Sep B.s B.cut := by
  intro n p v
  let q := Formula.relabel (fun i => i.elim (.inl (0 : Fin 1)) Sum.inr) p
  obtain ⟨d,hd,e⟩ := H.separate (n := 0) q v
  refine ⟨d,fun x => ?_⟩
  by_cases h : B.s x B.cut
  · obtain ⟨i,hi⟩ := B.identify.surjective ⟨x,h⟩
    have eq : ground i = x := congrArg Subtype.val hi
    rw [and_iff_right h,← eq]
    refine (e (fun _ => i)).trans ?_
    let _ := Core.interpret B.s
    unfold q Core.truth
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext m
    cases m <;> rfl
  · exact iff_of_false (fun u => h (hd x u)) (fun u => h u.1)

theorem proj (H : Fragment B) (m : Fin 2) :
    ∃ f : Fn B, ∀ t : Fin 2 → B.K, value f (B.small.pair (t 0) (t 1)) = ground (t m) := by
  let p : Form (Option (Fin 2 ⊕ Unit)) := Core.eq none (some (.inl m))
  obtain ⟨_,f,hf,h⟩ := H.select (n := 1) p (fun _ => B.cut) (fun t => ⟨ground (t m),rfl⟩)
  refine ⟨⟨f,hf⟩,fun t => ?_⟩
  obtain ⟨y,_,hy,e⟩ := h t
  exact ((hf.1.2 _ (B.identify (B.small.pair (t 0) (t 1))).property).unique
    (readVal ⟨f,hf⟩ _) hy).trans (show y = ground (t m) from e)

theorem groundReads (H : Fragment B) :
    Reads B.s B.cut B.small.pair ground (testF projections) := by
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ := Core.interpret B.s
  obtain ⟨f,hf⟩ := proj H 0
  obtain ⟨g,hg⟩ := proj H 1
  have e (a c z : B.K) :
      entry B.s projections f.val g.val (ground a) (ground c) (ground z) ↔
      B.small.pair a c = z := by
    unfold entry projections Core.truth
    rw [Formula.realize_inf,evalReal,evalReal]
    change Core.graphValue B.s f.val (ground z) (ground a) ∧
      Core.graphValue B.s g.val (ground z) (ground c) ↔ _
    obtain ⟨i,k,rfl⟩ := B.small.onto z
    have p := readVal f (B.small.pair i k)
    have q := readVal g (B.small.pair i k)
    have u : value f (B.small.pair i k) = ground i := hf ![i,k]
    have v : value g (B.small.pair i k) = ground k := hg ![i,k]
    rw [u] at p
    rw [v] at q
    constructor
    · rintro ⟨l,r⟩
      have s := (f.property.1.2 _ (B.identify _).property).unique l p
      have t := (g.property.1.2 _ (B.identify _).property).unique r q
      rw [B.identify.injective (Subtype.ext s),B.identify.injective (Subtype.ext t)]
    · intro w
      obtain ⟨rfl,rfl⟩ := B.small.inj _ _ _ _ w
      exact ⟨p,q⟩
  have P : Presents B.ground projections := by
    refine ⟨f.val,g.val,?_⟩
    intro x y z
    obtain ⟨a,rfl⟩ := B.identify.surjective x
    obtain ⟨c,rfl⟩ := B.identify.surjective y
    obtain ⟨d,rfl⟩ := B.identify.surjective z
    rw [← B.samePair, B.identify.injective.eq_iff]
    exact e _ _ _
  intro n t a
  have m := reads (groundSep H) P n (B.identify ∘ t) a
  have eq : tuple B.ground.pair n (B.identify ∘ t) = B.identify (tuple B.small.pair n t) := by
    clear m
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [PreExtender.tuple, B.samePair, Function.comp_apply]
      rw [← ih (fun i => t i.castSucc)]
      rfl
  rw [eq] at m
  exact m
end OrdCode
open OrdCode
variable {N : Type t} {P : Type l} {C : Base N P} {π : Q → P} {σ : M → N}
variable {α : Type} [Finite α] {n : ℕ}
theorem elementaryFinite [Nonempty M] [Nonempty N] {r : M → M → Prop} {s : N → N → Prop}
    (h : SetTheory.elementary r s σ) (p : Form α) (x : α → M) :
    Core.truth r p x ↔ Core.truth s p (σ ∘ x) := by
  classical
  let _ := Fintype.ofFinite α
  let e := Fintype.equivFin α
  have g := h (Formula.relabel e p) (x ∘ e.symm)
  let _ := Core.interpret r
  let _ := Core.interpret s
  unfold Core.satisfies at g
  unfold Core.truth
  simpa only [Formula.realize_relabel,Function.comp_assoc,Equiv.symm_comp_self,
    Function.comp_id] using g

variable (S : Square B C π σ)
include S
theorem moveFn (x : Fn B) : Core.graphOn C.s (π x.val) C.cut := by
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ : Nonempty P := ⟨C.cut⟩
  rw [← S.cut]
  let v := ![x.val,B.cut]
  exact (graphFormulas C.s (π ∘ v) 0 1 0).2.2.1.mp
    ((S.left (Core.functionGraph 0 1) v).mp
      ((graphFormulas B.s v 0 1 0).2.2.1.mpr x.property))

theorem moveSeed (b : B.Lg) : C.r (σ b.val) C.support := by
  rw [← S.support]
  have h := S.right (Core.mem (0 : Fin 2) 1) ![b.val,B.support]
  change B.r b.val B.support ↔ C.r (σ b.val) (σ B.support) at h
  exact h.mp b.property

omit S in
def allOn (p : Form (Fin n ⊕ α)) : Form (Option α) :=
  Formula.iAlls (Fin n) ((Formula.iInf fun i : Fin n =>
    Core.mem (.inr i) (.inl none)).imp
      (Formula.relabel (Sum.elim Sum.inr (Sum.inl ∘ some)) p))

omit S [Finite α] in
theorem allOnReal (B : Base M Q) (p : Form (Fin n ⊕ α)) (a : α → Q) :
    Core.truth B.s (allOn p) (fun i => i.elim B.cut a) ↔
      ∀ x : Fin n → B.K, Core.truth B.s p (Sum.elim (ground ∘ x) a) := by
  let _ := Core.interpret B.s
  unfold Core.truth allOn
  simp only [Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iInf,
    Formula.realize_relabel]
  have eq (x : Fin n → B.K) :
      Sum.elim (fun i : Option α => i.elim B.cut a) (ground ∘ x) ∘
        Sum.elim Sum.inr (Sum.inl ∘ some) = Sum.elim (ground ∘ x) a := by
    funext i
    cases i <;> rfl
  constructor
  · intro h x
    rw [← eq x]
    exact h _ fun i => (B.identify (x i)).property
  · intro h v hv
    let x : Fin n → B.K := fun i => B.identify.symm ⟨v i,hv i⟩
    have e : ground ∘ x = v := by
      funext i
      simp [x,ground]
    have g := h x
    rw [← eq x,e] at g
    exact g

theorem moveAll (p : Form (Fin n ⊕ α)) (a : α → Q)
    (h : ∀ x : Fin n → B.K, Core.truth B.s p (Sum.elim (ground ∘ x) a)) :
    ∀ x : Fin n → C.K, Core.truth C.s p (Sum.elim (ground ∘ x) (π ∘ a)) := by
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ : Nonempty P := ⟨C.cut⟩
  apply (allOnReal C p _).mp
  have g := (elementaryFinite S.left (allOn p) _).mp ((allOnReal B p a).mpr h)
  have e : π ∘ (fun i : Option α => i.elim B.cut a) =
      (fun i => i.elim C.cut (π ∘ a)) := by
    funext i
    cases i
    · exact S.cut
    · rfl
  rwa [e] at g

omit S in
def checkForm (q : SyntaxOfTuples) (p : TupleForm (n+1)) :
    Form (Fin (n+1) ⊕ Option (Option (Fin (n+1)))) :=
  (Formula.relabel (fun i => i.elim (.inr none) (fun k => k.elim (.inr (some none)) Sum.inl)) (q n)).iff
    (Formula.relabel (fun i => i.elim (.inr (some none)) (Sum.map id (some ∘ some)))
      (decoded (id : Fin (n+1) → _) (Formula.relabel some p)))

omit S in
theorem checkReal {q : SyntaxOfTuples} (h : Reads B.s B.cut B.small.pair ground q)
    (p : TupleForm (n+1)) (f : Fin (n+1) → Fn B) (x : Q)
    (t : Fin (n+1) → B.K) :
    Core.truth B.s (checkForm q p) (Sum.elim (ground ∘ t)
      (fun i => i.elim B.cut (fun k => k.elim x (Subtype.val ∘ f)))) ↔
    (B.s (ground (tuple B.small.pair n t)) x ↔
      Core.truth B.s p (fun i => value (f i) (t i))) := by
  let _ := Core.interpret B.s
  unfold Core.truth checkForm
  rw [Formula.realize_iff,Formula.realize_relabel,Formula.realize_relabel]
  let v := Sum.elim (ground ∘ t) (fun i : Option (Option (Fin (n+1))) => i.elim B.cut (fun k => k.elim x (Subtype.val ∘ f)))
  have e : v ∘ (fun i : Option (Option (Fin (n+1))) => i.elim (.inr none) (fun k => k.elim (.inr (some none)) Sum.inl)) =
      (fun i => i.elim B.cut (fun k => k.elim x (ground ∘ t))) := by funext i; rcases i with _|(_|_) <;> rfl
  have d : v ∘ (fun i : Option (Fin (n+1) ⊕ Fin (n+1)) =>
      i.elim (.inr (some none)) (Sum.map id (some ∘ some))) =
      (fun i => i.elim x (Sum.elim (ground ∘ t) (Subtype.val ∘ f))) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  rw [e,d]
  exact iff_congr (h n t x) ((decodedReal id (Formula.relabel some p) f t x).trans
    Formula.realize_relabel)

theorem moveCheck {q : SyntaxOfTuples} (h : Reads B.s B.cut B.small.pair ground q)
    (h' : Reads C.s C.cut C.small.pair ground q)
    (p : TupleForm (n+1)) (f : Fin (n+1) → Fn B) (g : Fin (n+1) → Fn C)
    (e : ∀ i, (g i).val = π (f i).val) (x : Q)
    (a : ∀ t, B.s (ground (tuple B.small.pair n t)) x ↔
      Core.truth B.s p (fun i => value (f i) (t i))) :
    ∀ t, C.s (ground (tuple C.small.pair n t)) (π x) ↔
      Core.truth C.s p (fun i => value (g i) (t i)) := by
  let v := fun i : Option (Option (Fin (n+1))) => i.elim B.cut (fun k => k.elim x (Subtype.val ∘ f))
  have b := moveAll S (checkForm q p) v (fun t => (checkReal h p f x t).mpr (a t))
  have eq : π ∘ v = (fun i => i.elim C.cut (fun k => k.elim (π x) (Subtype.val ∘ g))) := by
    funext i
    rcases i with _|(_|i)
    · exact S.cut
    · rfl
    · exact (e i).symm
  rw [eq] at b
  exact fun t => (checkReal h' p g _ t).mp (b t)

theorem moveHit {q : SyntaxOfTuples} (h : Reads B.r B.support B.large.pair Subtype.val q)
    (h' : Reads C.r C.support C.large.pair Subtype.val q)
    (a : B.Lg → C.Lg) (e : ∀ b, (a b).val = σ b.val)
    (b : Fin (n+1) → B.Lg) (x : M) :
    B.r (tuple B.large.pair n b).val x ↔
      C.r (tuple C.large.pair n (a ∘ b)).val (σ x) := by
  let _ : Nonempty M := ⟨B.κ⟩
  let _ : Nonempty N := ⟨C.κ⟩
  rw [← h n b x,← h' n (a ∘ b) (σ x),elementaryFinite S.right]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|i)
  · exact S.support
  · rfl
  · exact (e (b i)).symm

theorem moveGraph {g x y} (h : Core.graphValue B.r g x y) :
    Core.graphValue C.r (σ g) (σ x) (σ y) := by
  let _ : Nonempty M := ⟨B.κ⟩
  let _ : Nonempty N := ⟨C.κ⟩
  let v := ![g,x,y]
  exact (graphFormulas C.r (σ ∘ v) 0 1 2).2.1.mp
    ((S.right (Core.eval 0 1 2) v).mp ((graphFormulas B.r v 0 1 2).2.1.mpr h))

omit S in
theorem graphEntry {F : Short B} {g x y} (G : Graph F g) (h : Core.graphValue B.r g x y) :
    ∃ X : B.Input, Names x X.val ∧ Names y (F.image X) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨X,a,d,u,v,k⟩ := G.2 p hp
  obtain ⟨rfl,rfl⟩ := pairUnique e k
  exact ⟨X,u,v⟩

omit S in
theorem testValue {F : Short B} {A D} (h : B.Maps F.image n A D) (a : Fin n → B.Lg) :
    Test F A a ↔ D a :=
  ⟨fun ⟨_,m,v⟩ => h.unique m ▸ v,fun v => ⟨_,h,v⟩⟩

variable {F : Short B} {G : Short C} {g : M}
variable (H : Fragment B) (K : Fragment C) (U : Graph F g) (V : Graph G (σ g))
  (f : Fn B → Fn C) (a : B.Lg → C.Lg)
  (ef : ∀ x, (f x).val = π x.val) (ea : ∀ b, (a b).val = σ b.val)
include H K U V ef ea

theorem movePositive (p : TupleForm (n+1)) (x : Fin (n+1) → Fn B) (b : Fin (n+1) → B.Lg) :
    Test F (fun t => Core.truth B.s p (fun i => value (x i) (t i))) b ↔
    Test G (fun t => Core.truth C.s p (fun i => value (f (x i)) (t i))) (a ∘ b) := by
  obtain ⟨D,m⟩ := mapsAll H F p x
  rw [testValue m]
  obtain ⟨X,hx,hd⟩ := m
  obtain ⟨u,d,hu,hd',hg⟩ := U.1 X
  obtain ⟨Y,hy,hz⟩ := graphEntry V (moveGraph S hg)
  obtain ⟨r,hr,hr'⟩ := X.property
  have ss : SubsetName B r u := ⟨hr,hu.1,fun i => (hr' i).symm.trans (hu.2 i).symm⟩
  have qb := groundReads H
  have qc := groundReads K
  have ql := supportReads S.supply
  have ql' := supportReads S.supply'
  have m' := moveCheck S qb qc p x (f ∘ x) (fun i => ef _) r
    (fun t => (hr' _).symm.trans (hx t).symm)
  have rel := (S.subsets _ _ ss).2.2
  have t' : C.Maps G.image (n+1)
      (fun t => Core.truth C.s p (fun i => value (f (x i)) (t i)))
      (fun t => tuple C.large.pair n t ∈ G.image Y) :=
    ⟨Y,fun t => (m' t).symm.trans ((rel _).trans (hy.2 _)),fun _ => Iff.rfl⟩
  rw [testValue t']
  exact (hd b).trans ((hd'.2 _).symm.trans ((moveHit S ql ql' a ea b d).trans (hz.2 _)))

def moved (f : Fn B → Fn C) (a : B.Lg → C.Lg) (x : Rep B) : Rep C := (f x.1,a x.2)

variable (ρ : Rep B → Ordinal.{w}) (δ : Rep C → Ordinal.{z})

theorem moveTruth (p : TupleForm n) (x : Fin n → Rep B) :
    Core.truth (edge F ρ) p (name F ρ ∘ x) ↔
    Core.truth (edge G δ) p (name G δ ∘ moved f a ∘ x) := by
  rw [los H,los K]
  cases n with
  | succ n => exact movePositive S H K U V f a ef ea p (Prod.fst ∘ x) (Prod.snd ∘ x)
  | zero =>
    obtain ⟨D,m⟩ := mapsAll H F p (fun i => (x i).1)
    obtain ⟨D',m'⟩ := mapsAll K G p (fun i => ((moved f a ∘ x) i).1)
    rw [testValue m,testValue m']
    have e : Prod.snd ∘ x = Fin.elim0 := Subsingleton.elim _ _
    have e' : Prod.snd ∘ moved f a ∘ x = Fin.elim0 := Subsingleton.elim _ _
    rw [e,e']
    refine Iff.trans (Iff.symm m) (Iff.trans ?_ m')
    refine Iff.trans (S.left p _) ?_
    apply iff_of_eq
    apply congrArg (Core.truth C.s p)
    exact Subsingleton.elim _ _

theorem moveEqual (x y : Rep B) :
    name F ρ x = name F ρ y ↔ name G δ (moved f a x) = name G δ (moved f a y) := by
  have h := moveTruth S H K U V f a ef ea ρ δ (Core.eq (0 : Fin 2) 1) ![x,y]
  exact h

omit H K U V ea in
theorem moveConstant (x : Fn B) (y : Q) (h : ∀ i, value x i = y) :
    ∀ i, value (f x) i = π y := by
  let p : Form (Fin 1 ⊕ Fin 2) := Core.eval (.inr 0) (.inl 0) (.inr 1)
  let v := ![x.val,y]
  have m : ∀ t : Fin 1 → B.K, Core.truth B.s p (Sum.elim (ground ∘ t) v) := by
    intro t
    let _ : Nonempty Q := ⟨y⟩
    apply (evalReal B.s _ _ _ _).mpr
    change Core.graphValue B.s x.val (ground (t 0)) y
    rw [← h (t 0)]
    exact readVal _ _
  intro i
  let _ : Nonempty P := ⟨C.cut⟩
  have w := moveAll S p v m (fun _ => i)
  have g : Core.graphValue C.s (π x.val) (ground i) (π y) :=
    (evalReal C.s (β := Fin 1 ⊕ Fin 2) (.inr 0) (.inl 0) (.inr 1)
      (Sum.elim (ground ∘ (fun _ : Fin 1 => i)) (π ∘ v))).mp w
  rw [← ef] at g
  exact ((f x).property.1.2 _ (C.identify i).property).unique (readVal _ _) g

omit H K U V ea in
theorem moveIdentity (x : Fn B) (h : ∀ i, value x i = ground i) :
    ∀ i, value (f x) i = ground i := by
  let p : Form (Fin 1 ⊕ Unit) := Core.eval (.inr ()) (.inl 0) (.inl 0)
  let v := fun _ : Unit => x.val
  have m : ∀ t : Fin 1 → B.K, Core.truth B.s p (Sum.elim (ground ∘ t) v) := by
    intro t
    let _ : Nonempty Q := ⟨B.cut⟩
    apply (evalReal B.s _ _ _ _).mpr
    have g := readVal x (t 0)
    rw [h] at g
    exact g
  intro i
  let _ : Nonempty P := ⟨C.cut⟩
  have w := moveAll S p v m (fun _ => i)
  have g : Core.graphValue C.s (π x.val) (ground i) (ground i) :=
    (evalReal C.s (β := Fin 1 ⊕ Unit) (.inr ()) (.inl 0) (.inl 0)
      (Sum.elim (ground ∘ (fun _ : Fin 1 => i)) (π ∘ v))).mp w
  rw [← ef] at g
  exact ((f x).property.1.2 _ (C.identify i).property).unique (readVal _ _) g

omit S H K U V ef ea
/- Construct the target action directly from the moved graph. Shape
controls the domain and functionality on represented subsets. Each
positive arity operation has its own first-order preservation formula.
Nullary cases are recovered separately by propositional reasoning. -/
namespace Image
open Core
variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))

def Shape (B : Base M Q) (g : M) :=
  (∀ x, Sub B.r x B.κ → ∃ y d, graphValue B.r g y d ∧ ∀ i, B.r i x ↔ B.r i y) ∧
  (∀ z, B.r z g → ∃ x d, kuratowski B.r x d z) ∧
  (∀ x d, graphValue B.r g x d → Sub B.r x B.κ ∧ Sub B.r d B.support ∧
    (∀ i, B.r i B.κ → (B.r i d ↔ B.r i x)) ∧
    ∀ y e, graphValue B.r g y e → (∀ i, B.r i B.κ → (B.r i x ↔ B.r i y)) →
      ∀ i, B.r i B.support → (B.r i d ↔ B.r i e))

def shapeF (b l g : α) : Form α :=
  Core.univ ((Core.ball v0 (Core.mem v0 (↑₂ b))).imp
    (Core.exist (Core.exist (Core.eval (↑₃ g) v1 v0 ⊓
      Core.univ ((Core.mem v0 v3).iff (Core.mem v0 v2)))))) ⊓
  (Core.ball g (Core.exist (Core.exist (Core.pair v1 v0 v2))) ⊓
  Core.univ (Core.univ ((Core.eval (↑₂ g) v1 v0).imp
    (Core.ball v1 (Core.mem v0 (↑₃ b)) ⊓
    (Core.ball v0 (Core.mem v0 (↑₃ l)) ⊓
    (Core.ball (↑₂ b) ((Core.mem v0 v1).iff (Core.mem v0 v2)) ⊓
      Core.univ (Core.univ ((Core.eval (↑₄ g) v1 v0).imp
        ((Core.ball (↑₄ b) ((Core.mem v0 v4).iff (Core.mem v0 v2))).imp
          (Core.ball (↑₄ l) ((Core.mem v0 v3).iff (Core.mem v0 v1))))))))))))

theorem kurR (r : M → M → Prop) [Nonempty M] (x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (Core.pair x y z) s ↔
      kuratowski r (s x) (s y) (s z) := (graphFormulas r s x y z).1

theorem shapeReal (B : Base M Q) (g : M) :
    Core.truth B.r (shapeF (0 : Fin 3) 1 2) ![B.κ,B.support,g] ↔ Shape B g := by
  let _ : Nonempty M := ⟨g⟩
  let _ := Core.interpret B.r
  simp only [Core.truth,shapeF,Core.ball,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,evalReal,kurR,memR,Option.elim]
  rfl

theorem shapeOf {E : Short (supplier B)} (h : Graph E g) : Shape B g := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    let X : (supplier B).Input := ⟨{i | B.r i.val x},x,hx,fun _ => Iff.rfl⟩
    obtain ⟨y,d,hy,_,e⟩ := h.1 X
    refine ⟨y,d,e,fun i => ⟨fun p => (hy.2 ⟨i,hx _ p⟩).mpr p,fun p =>
      (hy.2 ⟨i,hy.1 _ p⟩).mp p⟩⟩
  · intro z hz
    obtain ⟨_,x,d,_,_,p⟩ := h.2 z hz
    exact ⟨x,d,p⟩
  intro x d e
  obtain ⟨X,hx,hd⟩ := graphEntry h e
  refine ⟨hx.1,hd.1,fun i hi => ?_,?_⟩
  · exact (hd.2 ((supplier B).lift ⟨i,hi⟩)).trans
      ((E.laws.membership X ⟨i,hi⟩).trans (hx.2 ⟨i,hi⟩).symm)
  intro y l m p i hi
  obtain ⟨Y,hy,hl⟩ := graphEntry h m
  have eq : X = Y := Subtype.ext (Set.ext fun a =>
    (hx.2 a).symm.trans ((p _ a.property).trans (hy.2 a)))
  subst Y
  exact (hd.2 ⟨i,hi⟩).trans (hl.2 ⟨i,hi⟩).symm

abbrev Input (B : Base M Q) := (supplier B).Input
abbrev Action (B : Base M Q) := (supplier B).Action

def Good (B : Base M Q) (g : M) (e : Action B) :=
  (∀ X : Input B, ∃ x d, Names x X.val ∧ Names d (e X) ∧ graphValue B.r g x d) ∧
  (∀ x d, graphValue B.r g x d → ∃ X : Input B, Names x X.val ∧ Names d (e X))

theorem goodOf {E : Short (supplier B)} (h : Graph E g) : Good B g E.image :=
  ⟨h.1,fun _ _ e => graphEntry h e⟩

theorem buildAction (h : Shape B g) : ∃ e : Action B, Good B g e := by
  have t (X : Input B) : ∃ x d, Names x X.val ∧ graphValue B.r g x d := by
    obtain ⟨y,hy,v⟩ := X.property
    obtain ⟨x,d,p,w⟩ := h.1 y hy
    exact ⟨x,d,⟨(h.2.2 _ _ p).1,fun i => (w i.val).symm.trans (v i).symm⟩,p⟩
  choose x d hx hd using t
  let e : Action B := fun X => {i | B.r i.val (d X)}
  refine ⟨e,fun X => ⟨_,_,hx X,⟨(h.2.2 _ _ (hd X)).2.1,fun _ => Iff.rfl⟩,hd X⟩,?_⟩
  intro y z p
  obtain ⟨a,b,_,c⟩ := h.2.2 y z p
  let X : Input B := ⟨{i | B.r i.val y},y,a,fun _ => Iff.rfl⟩
  exact ⟨X,⟨a,fun _ => Iff.rfl⟩,b,fun i =>
    c _ _ (hd X) (fun u hu => ((hx X).2 ⟨u,hu⟩).symm) _ i.property⟩

abbrev Op (n : ℕ) := Form (Fin n ⊕ Fin 4)
def run (r : M → M → Prop) {b : M} (p : Op n) (l i x y : M)
    (t : Fin n → Below r b) :=
  Core.truth r p (Sum.elim (Subtype.val ∘ t) ![l,i,x,y])

def codedF (n : ℕ) (l x : α) (t : Fin (n+1) → α) : Form α :=
  Formula.relabel (fun m => m.elim l (fun u => u.elim x t)) (testF forward n)

theorem codedR (Z : SupportFragment B) (n : ℕ) (l x : α) (t : Fin (n+1) → α)
    (s : α → M) (h : s l = B.support) (v : Fin (n+1) → B.Lg)
    (e : ∀ i, s (t i) = (v i).val) :
    @Formula.Realize L M (Core.interpret B.r) α (codedF n l x t) s ↔
      B.r (tuple B.large.pair n v).val (s x) := by
  let _ := Core.interpret B.r
  refine Formula.realize_relabel.trans (Iff.trans ?_ (supportReads Z n v (s x)))
  apply iff_of_eq
  unfold Core.truth
  congr 1
  funext i
  rcases i with _|(_|k)
  · exact h
  · rfl
  · exact e k

theorem liftTuple (B : Base M Q) (n) (t : Fin (n+1) → B.K) :
    (tuple B.large.pair n (B.lift ∘ t)).val = (tuple B.small.pair n t).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : tuple B.large.pair n (fun i => B.lift (t i.castSucc)) =
        B.lift (tuple B.small.pair n (fun i => t i.castSucc)) :=
      Subtype.ext (ih (fun i => t i.castSucc))
    simp only [PreExtender.tuple,Function.comp_apply,e]
    exact (B.restrictPair _ _).symm

def describes (p : Op (n+1)) (b l i x y z : α) : Form α :=
  Formula.iAlls (Fin (n+1)) ((Formula.iInf fun k : Fin (n+1) =>
    Core.mem (.inr k) (.inl b)).imp
      ((Formula.relabel (Sum.elim Sum.inr (Sum.inl ∘ ![l,i,x,y])) p).iff
        (codedF n (.inl l) (.inl z) Sum.inr)))

theorem descReal (Z : SupportFragment B) (p : Op (n+1)) (b l i x y z : α) (s : α → M)
    (h : s l = B.support) (a : M) (hb : s b = a)
    (inc : ∀ v, B.r v a → B.r v B.support) :
    @Formula.Realize L M (Core.interpret B.r) α (describes p b l i x y z) s ↔
      ∀ t : Fin (n+1) → Below B.r a,
        run B.r p B.support (s i) (s x) (s y) t ↔
          B.r (tuple B.large.pair n (fun k => ⟨(t k).val,inc _ (t k).property⟩)).val (s z) := by
  let _ := Core.interpret B.r
  unfold describes
  simp only [Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iInf,memR,Sum.elim_inl,
    Sum.elim_inr,Formula.realize_iff,Formula.realize_relabel,hb]
  have eq (t : Fin (n+1) → Below B.r a) :
      Sum.elim s (Subtype.val ∘ t) ∘ Sum.elim Sum.inr (Sum.inl ∘ ![l,i,x,y]) =
      Sum.elim (Subtype.val ∘ t) ![B.support,s i,s x,s y] := by
    funext k
    rcases k with k|⟨k,hk⟩
    · rfl
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact h
    all_goals rfl
  have c (t : Fin (n+1) → Below B.r a) := codedR Z n (Sum.inl l) (Sum.inl z)
    Sum.inr (Sum.elim s (Subtype.val ∘ t)) h
    (fun k => ⟨(t k).val,inc _ (t k).property⟩) (fun _ => rfl)
  constructor
  · intro m t
    have q := m (Subtype.val ∘ t) (fun k => (t k).property)
    rw [eq t] at q
    exact q.trans (c t)
  · intro m v hv
    let t : Fin (n+1) → Below B.r a := fun k => ⟨v k,hv k⟩
    have q := (m t).trans (c t).symm
    unfold run Core.truth at q
    rw [← eq t] at q
    exact q

def lawF (p : Op (n+1)) (b l g i x d y e : α) : Form α :=
  Core.exist (Core.exist
    (Core.eval (↑₂ g) v1 v0 ⊓
      (describes p (↑₂ b) (↑₂ l) (↑₂ i) (↑₂ x) (↑₂ y) v1 ⊓
       describes p (↑₂ l) (↑₂ l) (↑₂ i) (↑₂ d) (↑₂ e) v0)))

theorem lawReal (Z : SupportFragment B) {w : Action B} (G : Good B g w)
    (p : Op (n+1)) (b l u i x d y e : α) (s : α → M)
    (hb : s b = B.κ) (hl : s l = B.support) (hg : s u = g) :
    @Formula.Realize L M (Core.interpret B.r) α (lawF p b l u i x d y e) s ↔
      (supplier B).Maps w (n+1)
        (run B.r p B.support (s i) (s x) (s y))
        (run B.r p B.support (s i) (s d) (s e)) := by
  let _ : Nonempty M := ⟨g⟩
  let _ := Core.interpret B.r
  unfold lawF
  rw [existClause]
  let v := fun (a c : M) (k : Option (Option α)) => k.elim c (fun j => j.elim a s)
  have small (a c) := descReal Z p (↑₂ b) (↑₂ l) (↑₂ i) (↑₂ x) (↑₂ y) v1 (v a c)
    hl B.κ hb B.incl
  have large (a c) := descReal Z p (↑₂ l) (↑₂ l) (↑₂ i) (↑₂ d) (↑₂ e) v0 (v a c)
    hl B.support hl (fun _ h => h)
  have ev (a c) :
      @Formula.Realize L M (Core.interpret B.r) _ (Core.eval (↑₂ u) v1 v0) (v a c) ↔
        graphValue B.r g a c := by
    rw [evalReal,← hg]
    rfl
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨c,t⟩ := (existClause _ _).mp h
    obtain ⟨r,k⟩ := Formula.realize_inf.mp t
    obtain ⟨m,o⟩ := Formula.realize_inf.mp k
    obtain ⟨X,hx,hd⟩ := G.2 _ _ ((ev a c).mp r)
    refine ⟨X,fun t => ((small a c).mp m t).trans ?_,fun t =>
      ((large a c).mp o t).trans (hd.2 _)⟩
    change B.r (tuple B.large.pair n (B.lift ∘ t)).val a ↔ _
    exact (iff_of_eq (congrArg (fun i => B.r i a) (liftTuple B n t))).trans (hx.2 _)
  · rintro ⟨X,hx,hd⟩
    obtain ⟨a,c,m,o,r⟩ := G.1 X
    refine ⟨a,(existClause _ _).mpr ⟨c,Formula.realize_inf.mpr ⟨(ev a c).mpr r,
      Formula.realize_inf.mpr ⟨(small a c).mpr ?_,(large a c).mpr ?_⟩⟩⟩⟩
    · intro t
      refine (hx t).trans ?_
      change _ ↔ B.r (tuple B.large.pair n (B.lift ∘ t)).val a
      rw [liftTuple]
      exact (m.2 _).symm
    · exact fun t => (hd t).trans (o.2 _).symm

def schemeF (p : Op (n+1)) (b l g : α) : Form α :=
  Core.ball b (Core.univ (Core.univ (Core.univ (Core.univ
    ((Core.eval (↑₅ g) v3 v2).imp ((Core.eval (↑₅ g) v1 v0).imp
      (lawF p (↑₅ b) (↑₅ l) (↑₅ g) v4 v3 v2 v1 v0)))))))

def Scheme (B : Base M Q) (g : M) (w : Action B) (p : Op (n+1)) :=
  ∀ i, B.r i B.κ → ∀ x d y e, graphValue B.r g x d → graphValue B.r g y e →
    (supplier B).Maps w (n+1)
      (run B.r p B.support i x y) (run B.r p B.support i d e)

theorem schemeReal (Z : SupportFragment B) {w : Action B} (G : Good B g w)
    (p : Op (n+1)) :
    Core.truth B.r (schemeF p (0 : Fin 3) 1 2) ![B.κ,B.support,g] ↔ Scheme B g w p := by
  let _ : Nonempty M := ⟨g⟩
  let _ := Core.interpret B.r
  simp only [Core.truth,schemeF,Core.ball,univClause,Formula.realize_imp,evalReal,
    memR,Option.elim]
  unfold Scheme
  refine forall_congr' fun i => imp_congr_right fun hi => forall_congr' fun x =>
    forall_congr' fun d => forall_congr' fun y => forall_congr' fun e =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact lawReal Z G p _ _ _ _ _ _ _ _ _ rfl rfl rfl

theorem moveThree (S : Square B C π σ) (p : TupleForm 3) (g : M) :
    Core.truth B.r p ![B.κ,B.support,g] ↔ Core.truth C.r p ![C.κ,C.support,σ g] := by
  refine Iff.trans (S.right p ![B.κ,B.support,g]) ?_
  apply iff_of_eq
  apply congrArg (Core.truth C.r p)
  funext i
  obtain ⟨i,h⟩ := i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact S.critical
  · exact S.support
  · rfl

inductive Rule : ℕ → Type
  | top (n : ℕ) : Rule n
  | fixed : Rule 0
  | neg (n : ℕ) : Rule n
  | meet (n : ℕ) : Rule n
  | subst {n m : ℕ} (f : Fin (n+1) → Fin (m+1)) : Rule m
  | equal : Rule 1
  | order : Rule 1
  | coding (n : ℕ) : Rule (n+1)
  | bounded {n : ℕ} (i : Fin (n+1)) : Rule n

def act {r : M → M → Prop} {b : M} (A : Coding r b) (i : M) (X Y : Set (Below r b)) :
    {n : ℕ} → Rule n → (Fin (n+1) → Below r b) → Prop
  | _,.top _,_ => True
  | _,.fixed,t => r (t 0).val i
  | _,.neg n,t => ¬tuple A.pair n t ∈ X
  | _,.meet n,t => tuple A.pair n t ∈ X ∧ tuple A.pair n t ∈ Y
  | _,.subst (n := n) f,t => tuple A.pair n (t ∘ f) ∈ X
  | _,.equal,t => t 0 = t 1
  | _,.order,t => r (t 0).val (t 1).val
  | _,.coding n,t => codeGraph A.pair n t
  | _,.bounded (n := n) j,t => project (fun x y => r x.val y.val) j
      (fun u => tuple A.pair (n+1) u ∈ X) t

def formula : {n : ℕ} → Rule n → Op (n+1)
  | _,.top _ => Core.eq (.inr 0) (.inr 0)
  | _,.fixed => Core.mem (.inl 0) (.inr 1)
  | _,.neg n => (codedF n (.inr 0) (.inr 2) Sum.inl).not
  | _,.meet n => codedF n (.inr 0) (.inr 2) Sum.inl ⊓ codedF n (.inr 0) (.inr 3) Sum.inl
  | _,.subst (n := n) f => codedF n (.inr 0) (.inr 2) (Sum.inl ∘ f)
  | _,.equal => Core.eq (.inl 0) (.inl 1)
  | _,.order => Core.mem (.inl 0) (.inl 1)
  | _,.coding n => tupleF forward n (.inr 0) (.inl (Fin.last _)) (fun i => .inl i.castSucc)
  | _,.bounded (n := n) j => Core.bex (.inl j)
      (codedF (n+1) (some (.inr 0)) (some (.inr 2))
        (Fin.snoc (α := fun _ => _) (fun i => some (.inl i)) none))

variable {b : M} {A : Coding B.r b}
def Extends (B : Base M Q) {b : M} (A : Coding B.r b)
    (l : Below B.r b → B.Lg) :=
  (∀ i, (l i).val = i.val) ∧ ∀ n t,
    (tuple B.large.pair n (l ∘ t)).val = (tuple A.pair n t).val

theorem runAct (Z : SupportFragment B) (l : Below B.r b → B.Lg) (h : Extends B A l)
    (i : M) {X Y : Set (Below B.r b)} {x y : M} (hx : Names x X) (hy : Names y Y)
    (p : Rule n) :
    run (b := b) B.r (formula p) B.support i x y = act A i X Y p := by
  let _ := Core.interpret B.r
  funext t
  apply propext
  let s := Sum.elim (Subtype.val ∘ t) ![B.support,i,x,y]
  have hit {k} (f : Fin (k+1) → Fin (n+1)) (z : Fin 4) {D}
      (hz : Names (s (.inr z)) (D : Set (Below B.r b))) :
      Formula.Realize (codedF k (.inr 0) (.inr z) (Sum.inl ∘ f)) s ↔
        tuple A.pair k (t ∘ f) ∈ D := by
    refine (codedR Z _ _ _ _ s rfl (l ∘ t ∘ f) (fun j => (h.1 _).symm)).trans ?_
    rw [h.2 k (t ∘ f)]
    exact hz.2 _
  cases p with
  | top => exact iff_true_intro rfl
  | fixed => rfl
  | neg n => exact Formula.realize_not.trans (not_congr (hit id 2 hx))
  | meet n => exact Formula.realize_inf.trans (and_congr (hit id 2 hx) (hit id 3 hy))
  | subst f => exact hit f 2 hx
  | equal => exact Subtype.val_injective.eq_iff
  | order => rfl
  | coding n =>
    have u := tupleR Z.2 (supportPresentation Z) n (.inr 0) (.inl (Fin.last _))
      (fun j => .inl j.castSucc) s rfl (l ∘ (fun j => t j.castSucc)) (fun _ => (h.1 _).symm)
    rw [h.2] at u
    exact u.trans (eq_comm.trans Subtype.val_injective.eq_iff)
  | bounded j =>
    unfold run Core.truth
    rw [formula,Core.bex,existClause]
    have step (z : Below B.r b) :
        Formula.Realize (codedF (_+1) (some (.inr 0)) (some (.inr 2))
          (Fin.snoc (α := fun _ => _) (fun k => some (.inl k)) none))
          (fun k => k.elim z.val s) ↔
        tuple A.pair (_+1) (Fin.snoc (α := fun _ => Below B.r b) t z) ∈ X := by
      let v := Fin.snoc (α := fun _ => Below B.r b) t z
      refine (codedR Z _ _ _ _ _ rfl (l ∘ v) ?_).trans ?_
      · intro k
        rw [Function.comp_apply,h.1]
        refine Fin.lastCases ?_ (fun a => ?_) k <;> simp [v,s]
      · rw [h.2]
        exact hx.2 _
    constructor
    · rintro ⟨z,q⟩
      obtain ⟨lt,m⟩ := Formula.realize_inf.mp q
      have lt' : B.r z (t j).val := lt
      let a : Below B.r b := ⟨z,SeedOrdinal.transitive A.ord _ (t j).property _ lt'⟩
      exact ⟨a,lt',(step a).mp m⟩
    · rintro ⟨a,lt,m⟩
      exact ⟨a.val,Formula.realize_inf.mpr ⟨lt,(step a).mpr m⟩⟩

def Obeys (B : Base M Q) (w : Action B) (p : Rule n) :=
  ∀ (i : B.K) (X Y : Input B), (supplier B).Maps w (n+1)
    (act B.small i.val X.val Y.val p) (act B.large i.val (w X) (w Y) p)

theorem schemeIff (Z : SupportFragment B) {w : Action B} (G : Good B g w)
    (p : Rule n) : Scheme B g w (formula p) ↔ Obeys B w p := by
  have step (i : B.K) (X Y : Input B) (x d y e)
      (hx : Names x X.val) (hd : Names d (w X)) (hy : Names y Y.val) (he : Names e (w Y)) :
      (supplier B).Maps w (n+1)
        (run B.r (formula p) B.support i.val x y) (run B.r (formula p) B.support i.val d e) ↔
      (supplier B).Maps w (n+1)
        (act B.small i.val X.val Y.val p) (act B.large i.val (w X) (w Y) p) := by
    have m := runAct (A := B.small) Z B.lift ⟨fun _ => rfl,liftTuple B⟩ i.val hx hy p
    have o := runAct (A := B.large) Z id ⟨fun _ => rfl,fun _ _ => rfl⟩ i.val hd he p
    exact iff_of_eq (congrArg₂ ((supplier B).Maps w (n+1)) m o)
  constructor
  · intro h i X Y
    obtain ⟨x,d,hx,hd,u⟩ := G.1 X
    obtain ⟨y,e,hy,he,v⟩ := G.1 Y
    exact (step i X Y x d y e hx hd hy he).mp (h _ i.property x d y e u v)
  · intro h i hi x d y e u v
    obtain ⟨X,hx,hd⟩ := G.2 _ _ u
    obtain ⟨Y,hy,he⟩ := G.2 _ _ v
    exact (step ⟨i,hi⟩ X Y x d y e hx hd hy he).mpr (h _ X Y)

theorem obeys (E : Short (supplier B)) (p : Rule n) : Obeys B E.image p := by
  intro i X Y
  cases p with
  | top n => exact E.laws.top _
  | fixed => exact E.laws.fixed i
  | neg n => exact E.laws.neg (E.maps_input X n)
  | meet n => exact E.laws.inter (E.maps_input X n) (E.maps_input Y n)
  | subst f => exact E.laws.subst (E.maps_input X _) f
  | equal => exact E.laws.equality
  | order => exact E.laws.order
  | coding n => exact E.laws.coding n
  | bounded j => exact E.laws.bounded (E.maps_input X _) j

theorem recover {w : Action B} (G : Good B g w) (s : Shape B g)
    (i : B.K) (L : ∀ {n} (p : Rule n), Obeys B w p) :
    ∃ E : Short (supplier B), Graph E g := by
  let T : Input B := ⟨Set.univ,B.κ,fun _ h => h,fun a => iff_of_true trivial a.property⟩
  have tm (n : ℕ) : (supplier B).Maps w n (fun _ => True) (fun _ => True) := by
    cases n with
    | zero => exact Iff.rfl
    | succ n => exact L (.top n) i T T
  have rewriteMap {n : ℕ} {A D} (m : (supplier B).Maps w (n+1) A D) :
      ∃ X : Input B, A = (fun t => tuple B.small.pair n t ∈ X.val) ∧
        D = (fun t => tuple B.large.pair n t ∈ w X) := by
    obtain ⟨X,h,k⟩ := m
    exact ⟨X,funext fun t => propext (h t),funext fun t => propext (k t)⟩
  have law : Preserves (supplier B) w := by
    refine ⟨tm,fun j => L .fixed j T T,?_,?_,?_,?_,L .equal i T T,L .order i T T,
      fun n => L (.coding n) i T T,?_⟩
    · intro X a
      obtain ⟨x,d,hx,hd,m⟩ := G.1 X
      exact (hd.2 _).symm.trans (((s.2.2 _ _ m).2.2.1 _ a.property).trans (hx.2 a))
    · intro n A D m
      cases n with
      | zero => exact not_congr m
      | succ n =>
        obtain ⟨X,rfl,rfl⟩ := rewriteMap m
        exact L (.neg n) i X T
    · intro n A D R S h k
      cases n with
      | zero => exact and_congr h k
      | succ n =>
        obtain ⟨X,rfl,rfl⟩ := rewriteMap h
        obtain ⟨Y,rfl,rfl⟩ := rewriteMap k
        exact L (.meet n) i X Y
    · intro n m A D h f
      cases n with
      | zero =>
        have ha (t : Fin m → (supplier B).K) : t ∘ f = Fin.elim0 := Subsingleton.elim _ _
        have hd (t : Fin m → (supplier B).Lg) : t ∘ f = Fin.elim0 := Subsingleton.elim _ _
        simp_rw [ha,hd]
        change A Fin.elim0 ↔ D Fin.elim0 at h
        rw [h]
        by_cases q : D Fin.elim0
        · simp only [q]
          exact tm m
        · have neg : (supplier B).Maps w m (fun _ => ¬ True) (fun _ => ¬ True) := by
            cases m with
            | zero => exact Iff.rfl
            | succ k =>
              obtain ⟨X,u,v⟩ := rewriteMap (tm (k+1))
              exact (iff_of_eq (congrArg₂ ((supplier B).Maps w (k+1))
                (funext fun t => congrArg Not (congrFun u t)) (funext fun t => congrArg Not (congrFun v t)))).mpr
                  (L (.neg k) i X T)
          simpa only [q,not_true_eq_false] using neg
      | succ n =>
        obtain ⟨X,rfl,rfl⟩ := rewriteMap h
        cases m with
        | zero => exact Fin.elim0 (f 0)
        | succ m => exact L (.subst f) i X T
    · intro n A D h j
      cases n with
      | zero => exact Fin.elim0 j
      | succ n =>
        obtain ⟨X,rfl,rfl⟩ := rewriteMap h
        exact L (.bounded j) i X T
  refine ⟨⟨w,law⟩,G.1,?_⟩
  intro z hz
  obtain ⟨x,d,p⟩ := s.2.1 z hz
  obtain ⟨X,u,v⟩ := G.2 x d ⟨z,hz,p⟩
  exact ⟨X,x,d,u,v,p⟩

theorem moveShape (S : Square B C π σ) (g : M) : Shape B g ↔ Shape C (σ g) :=
  (shapeReal B g).symm.trans ((moveThree S (shapeF 0 1 2) g).trans (shapeReal C (σ g)))

theorem moveScheme (S : Square B C π σ) {e : Action B} {w : Action C}
    (h : Good B g e) (G : Good C (σ g) w) (p : Op (n+1)) :
    Scheme B g e p ↔ Scheme C (σ g) w p :=
  (schemeReal S.supply h p).symm.trans
    ((moveThree S (schemeF p 0 1 2) g).trans (schemeReal S.supply' G p))

theorem movedShort (S : Square B C π σ) (E : Extender (supplier B)) :
    ∃ E' : Short (supplier C), Graph E' (σ E.graph) := by
  have hs := (moveShape S E.graph).mp (shapeOf E.codes)
  obtain ⟨w,G⟩ := buildAction hs
  let a : (supplier B).Lg := ⟨B.κ,B.lt⟩
  obtain ⟨t,_⟩ := point (E := E.toShort) (E.laws.top 1) (a := fun _ => a) trivial
  have e := S.right (Core.mem (0 : Fin 2) 1) ![(t 0).val,B.κ]
  change B.r (t 0).val B.κ ↔ C.r (σ (t 0).val) (σ B.κ) at e
  rw [S.critical] at e
  apply recover G hs ⟨_,e.mp (t 0).property⟩
  intro n p
  exact (schemeIff S.supply' G p).mp
    ((moveScheme S (goodOf E.codes) G (formula p)).mp
      ((schemeIff S.supply (goodOf E.codes) p).mpr (obeys E.toShort p)))
end Image

theorem square : squareExpected.{u,v,w,z,t,l} := by
  intro M Q N P B C π σ S H K E ρ δ
  obtain ⟨E',hE⟩ := Image.movedShort S E
  obtain ⟨F,hF,u⟩ := transfer S.source E.toShort
  obtain ⟨G,hG,v⟩ := transfer S.target E'
  have U := u _ E.codes
  have V := v _ hE
  let f : Fn B → Fn C := fun x => ⟨π x.val,moveFn S x⟩
  let a : B.Lg → C.Lg := fun b => ⟨σ b.val,moveSeed S b⟩
  have ef (x) : (f x).val = π x.val := rfl
  have ea (b) : (a b).val = σ b.val := rfl
  have surj (y : Ult F ρ) : ∃ x, name F ρ x = y := by
    obtain ⟨_,x,rfl⟩ := y
    exact ⟨x,rfl⟩
  choose r hr using surj
  let k := name G δ ∘ moved f a ∘ r
  have eq (x : Rep B) : k (name F ρ x) = name G δ (moved f a x) :=
    (moveEqual S H K U V f a ef ea ρ δ _ x).mp (hr _)
  refine ⟨F,G,hF,V,f,a,k,ef,ea,fun x b => eq (x,b),?_,?_,?_,?_⟩
  · intro n p s
    have e : name F ρ ∘ r ∘ s = s := funext fun i => hr _
    have h := moveTruth S H K U V f a ef ea ρ δ p (r ∘ s)
    rw [e] at h
    exact h
  · intro c d hc hd x b e
    rw [eq]
    apply (same K G δ _ _).mpr
    apply (eqIff K G _ _).mpr
    exact (bigTrue G).mono fun w _ =>
      (moveConstant S f ef (c x) x (hc x) (w (a b))).trans (hd _ (w e)).symm
  · intro I J hI hJ b
    rw [eq]
    apply (same K G δ _ _).mpr
    apply (eqIff K G _ _).mpr
    exact (bigTrue G).mono fun w _ =>
      (moveIdentity S f ef I hI (w (a b))).trans (hJ _).symm
  · intro A
    refine ⟨{p | ∃ x ∈ A, x.val = p.1 ∧ (k x).val = p.2},fun x y => ⟨?_,?_⟩⟩
    · rintro ⟨b,hb,e,t⟩
      have : b = x := Subtype.ext e
      subst b
      exact ⟨hb,Subtype.ext t.symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨x,h,rfl,rfl⟩

open Reflection Codes
universe m
section
variable {W : Type m} [Nonempty W] {r : W → W → Prop}

def liftRel (r : W → W → Prop) (p q g x y : W) :=
  ∃ z, r z x ∧ ∃ i j, Core.kuratowski r i j z ∧ ∃ u v,
    Core.graphValue r p i u ∧ Core.graphValue r q j v ∧
    ∃ w, Core.kuratowski r u v w ∧ Core.graphValue r g w y

theorem liftDef (p q g : W) : Def₂ r (liftRel r p q g) := by
  intro β x y
  unfold liftRel
  repeat' first | apply pairD | apply graphC | apply D.mem | apply D.ex | apply D.and

theorem restrictionRange {X : Type v} {i j : X → W}
    (Z : Core.modelsZF r) (h : Restrictions r i j) (A : W) (hA : ∀ p, r p A → ∃ x, i x = p) :
    ∃ g D, Core.graphOn r g A ∧ (∀ x, r (i x) A → Core.graphValue r g (i x) (j x)) ∧
      (∀ x, r (i x) A → r (j x) D) ∧ ∀ y, r y D → ∃ x, j x = y := by
  obtain ⟨g,hg,e⟩ := h A hA
  obtain ⟨D,v⟩ := (existsRange _ Z g).exists
  have m (x) (hx : r (i x) A) := (e _ _).mpr ⟨hx,x,rfl,rfl⟩
  refine ⟨g,D,hg,m,fun x hx => (v _).mpr ⟨_,m x hx⟩,?_⟩
  intro y hy
  obtain ⟨p,hp⟩ := (v y).mp hy
  obtain ⟨_,x,_,e⟩ := (e p y).mp hp
  exact ⟨x,e.symm⟩
end

/-- Take the union of the source Scott names before restricting the
given maps. The product of their two ranges bounds all pairs whose
target Scott names are needed. Thus no choice of a representative
inside the ambient model enters the definition of the graph. -/
theorem codes : codesExpected.{u,v,w,z,t,l,m} := by
  intro M Q N P B C F G ρ δ f a k eq W _ r Z i j i' j' c d sc pi sig target A hA
  obtain ⟨T,hT⟩ := (unionSemantics r).mp (Z _ (by simp [Core.ZF])) A
  obtain ⟨L,hL⟩ := (existsDomain _ Z T).exists
  obtain ⟨R,hR⟩ := (existsRange _ Z T).exists
  have get (z) (hz : r z T) : ∃ u b, Core.kuratowski r (i u) (j b) z := by
    obtain ⟨x,hx,m⟩ := (hT z).mp hz
    obtain ⟨y,rfl⟩ := hA x hx
    obtain ⟨u,b,p,_⟩ := (sc y).2 z m
    exact ⟨u,b,p⟩
  have left (x) (hx : r x L) : ∃ u, i u = x := by
    obtain ⟨y,z,hz,p⟩ := (hL x).mp hx
    obtain ⟨u,b,k⟩ := get z hz
    exact ⟨u,(pairUnique k p).1⟩
  have right (y) (hy : r y R) : ∃ b, j b = y := by
    obtain ⟨x,z,hz,p⟩ := (hR y).mp hy
    obtain ⟨u,b,k⟩ := get z hz
    exact ⟨b,(pairUnique k p).2⟩
  obtain ⟨p,U,hp,pu,hu,lu⟩ := restrictionRange Z pi L left
  obtain ⟨q,V,hq,qv,hv,lv⟩ := restrictionRange Z sig R right
  obtain ⟨D,hD⟩ := (existsProduct _ Z U V).exists
  have allD (z) (hz : r z D) : ∃ u b, Core.kuratowski r (i' u) (j' b) z := by
    obtain ⟨x,hx,y,hy,h⟩ := (hD z).mp hz
    obtain ⟨s,rfl⟩ := lu x hx
    obtain ⟨t,rfl⟩ := lv y hy
    exact ⟨f s,a t,h⟩
  obtain ⟨g,hg,ag⟩ := target D allD
  have step (x) (hx : r (c x) A) (z) (hz : r z (c x)) :
      ∃ u b, Core.kuratowski r (i u) (j b) z ∧ r (i u) L ∧ r (j b) R ∧
        ∃ w, Core.kuratowski r (i' (f u)) (j' (a b)) w ∧ r w D ∧
          Core.graphValue r g w (d (k x)) := by
    obtain ⟨u,b,e,ex⟩ := (sc x).2 z hz
    have t := (hT z).mpr ⟨_,hx,hz⟩
    have l := (hL _).mpr ⟨_,z,t,e⟩
    have m := (hR _).mpr ⟨_,z,t,e⟩
    obtain ⟨w,hw⟩ := (pairExists _ Z (i' (f u)) (j' (a b))).exists
    have wd := (hD w).mpr ⟨_,hu u l,_,hv b m,hw⟩
    exact ⟨u,b,e,l,m,w,hw,wd,(ag _ _).mpr ⟨wd,f u,a b,hw,by rw [ex,eq]⟩⟩
  have real (x) (hx : r (c x) A) (y) : liftRel r p q g (c x) y ↔ y = d (k x) := by
    constructor
    · rintro ⟨z,hz,s,t,e,u,v,es,et,w,ew,eg⟩
      obtain ⟨m,b,em,hm,hb,l,el,hl,gl⟩ := step x hx z hz
      obtain ⟨rfl,rfl⟩ := pairUnique e em
      have eu := (hp.1.2 _ hm).unique es (pu m hm)
      have ev := (hq.1.2 _ hb).unique et (qv b hb)
      subst u v
      have wl := (pairEquality _ Z _ _ _ _ _ _ ew el).mpr ⟨rfl,rfl⟩
      subst w
      exact (hg.1.2 _ hl).unique eg gl
    · rintro rfl
      obtain ⟨z,hz⟩ := (sc x).1
      obtain ⟨m,b,em,hm,hb,l,el,hl,gl⟩ := step x hx z hz
      exact ⟨z,hz,_,_,em,_,_,pu m hm,qv b hb,l,el,gl⟩
  have total (x) (hx : r x A) : ∃! y, liftRel r p q g x y := by
    obtain ⟨u,rfl⟩ := hA x hx
    exact ⟨_,(real u hx _).mpr rfl,fun y h => (real u hx y).mp h⟩
  obtain ⟨b,hb,t⟩ := restriction Z (liftDef p q g) A total
  refine ⟨b,hb,fun x y => (t x y).trans (and_congr_right fun hx => ?_)⟩
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := hA x hx
    exact ⟨u,rfl,(real u hx y).mp h⟩
  · rintro ⟨u,rfl,h⟩
    exact (real u hx y).mpr h
end
end PC2D1.FND06.ChangeBase
