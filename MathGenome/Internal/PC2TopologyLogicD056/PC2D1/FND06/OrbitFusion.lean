import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OrbitFusion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RelativeMeager

namespace PC2D1.FND06.OrbitFusion
open EffectiveBases SmoothEnvelope ConstrainedBaire RelativeMeager FND05 SequenceTrees Lightface Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {s : Set Baire} {z : Base} {E : Setoid (Point s)} {k n : ℕ}


open C05_01 FastCodes in
lemma pullBasic (hd : domain z s) (j : Fin n → Fin k)
    {B : Set (Power s n)} (hb : basic z B) :
    basic z {x : Power s k | x ∘ j ∈ B} := by
  let H := ctx z 0 1
  have rc : RC H (fun a => EffectiveBases.select j (a.2 0)) := by
    apply combine (x := fun a : Args 0 1 => fun b : Fin n => columns 0 k (a.2 0) (j b))
    intro b
    have t := ((C.last H).bin (C.const _ k) Primrec.nat_mul).bin
      (C.const _ (j b).val) Primrec.nat_add
    simpa only [RC,columns,address,Nat.zero_add] using
      (C.pull (D := H.more) (parts z 0 1 0) (fun a => (a.1,a.2*k+(j b).val)) (fun _ => rfl)
        ((C.input H).lift.pair t))
  have p := pullSigma (m := 0) (r := 1) hb Prod.fst
    (fun a _ => EffectiveBases.select j (a.2 0)) (C.input _) (fun _ => rc)
  apply sigmaEq (C05_01.finite z _ _ (hd k).1 p).1
  intro a x
  change (x 0 ∈ Set.range (@pack s k) ∧ select j (x 0) ∈ pack '' B) ↔ _
  constructor
  · rintro ⟨⟨v,hv⟩,b,hb,e⟩
    rw [← hv,selectPack] at e
    rw [inj e] at hb
    exact ⟨v,hb,hv⟩
  · rintro ⟨v,hv,e⟩
    exact ⟨⟨v,e⟩,_,hv,((selectPack j v).symm.trans (congrArg _ e))⟩

lemma allBasic {I : Type} [Finite I] (hd : domain z s) (P : I → Power s k → Prop)
    (h : ∀ i, basic z {x | P i x}) : basic z {x | ∀ i, P i x} := by
  suffices ∀ t : Set I, t.Finite → basic z {x | ∀ i ∈ t, P i x} by
    simpa using this Set.univ Set.finite_univ
  intro t ht
  induction t, ht using Set.Finite.induction_on with
  | empty => simpa using (univBasic (k := k) hd)
  | @insert i t _ _ ih =>
    simpa [Set.ofPred_and] using interB hd (h i) ih

abbrev V (n : ℕ) := Fin n → Bool
def pt (x : s) : Point s := fun _ => x
@[simp] lemma pt_zero (x : Point s) : pt (x 0) = x :=
  funext fun _ => congrArg x (Subsingleton.elim _ _)

variable {I : Type} [Finite I]
def Nice (z : Base) (A : Set (I → s)) :=
  ∀ k (j : I → Fin k), basic z {x : Power s k | x ∘ j ∈ A}

lemma projectNice {A : Set (I → s)} (ha : Nice z A) (i : I) :
    basic z ((fun x => pt (x i)) '' A) := by
  let e := Finite.equivFin I
  have h := projectCoordinates (fun _ : Fin 1 => e i) _ (ha _ e)
  convert h using 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x ∘ e.symm,by simpa [Function.comp_def] using hx,by funext; simp [Function.comp_def,pt]⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v ∘ e,hv,rfl⟩

def box (A : Set (I → s)) (U : I → Set (Point s)) :=
  {x ∈ A | ∀ i, pt (x i) ∈ U i}

lemma boxNice (hd : domain z s) {A : Set (I → s)} (ha : Nice z A)
    {U : I → Set (Point s)} (hu : ∀ i, basic z (U i)) : Nice z (box A U) := by
  intro k j
  exact interB hd (ha k j) (allBasic hd (fun i x => pt (x (j i)) ∈ U i)
    (fun i => coordinateBasic hd (j i) (hu i)))


def Rich (z : Base) (E : Setoid (Point s)) (W : Point s → Point s → Prop) :=
  ∀ A B : Set (Point s), basic z A → basic z B → A ⊆ bad z E → B ⊆ bad z E →
    (∃ x ∈ A, ∃ y ∈ B, E.r x y) →
    ∃ C D : Set (Point s), basic z C ∧ basic z D ∧ C ⊆ A ∧ D ⊆ B ∧
      (∃ x ∈ C, ∃ y ∈ D, E.r x y) ∧
      ∀ x ∈ C, ∀ y ∈ D, envelope z E x y → W x y

/-- Finite intersections of the residual open sets, with the diagonal removed. -/
lemma windows (hs : IsClosed s) (hd : domain z s) (he : basic z (pairs E.r))
    (hn : basic z (pairs E.r)ᶜ) (neq : envelope z E ≠ E.r) :
    ∃ W : ℕ → Point s → Point s → Prop, (∀ n, Rich z E (W n)) ∧
      (∀ n x y, W n x y → x ≠ y) ∧
      ∀ x y, E.r x y → ∃ m, ∀ n ≥ m, ¬ W n x y := by
  obtain ⟨_,bz,_,me⟩ := relative z E hs hd he hn neq
  obtain ⟨eq,_⟩ := smooth z E hs hd he
  let : TopologicalSpace (Point s) := tau z s 1
  let P := rect z E (bad z E) (bad z E)
  let D := {p : P | p.val.1 ≠ p.val.2}
  have b := (EffectiveBases.topology z s hd 1).2.1
  have cv : Continuous (fun p : P => p.val) := continuous_subtype_val
  have od : IsOpen D := by
    have c := fineEval hd
    have e : D = {p : P | p.val.1 0 ≠ p.val.2 0} := by
      ext p
      exact not_congr ⟨fun e => congrFun e 0,fun e => by simpa using congrArg pt e⟩
    rw [e]
    exact isOpen_ne_fun (c.comp cv.fst)
      (c.comp cv.snd)
  have dd : Dense D := by
    apply dense_iff_inter_open.mpr
    rintro U ⟨V,o,rfl⟩ ⟨p,hp⟩
    by_contra no
    obtain ⟨_,⟨A,ha,B,hb,rfl⟩,mem,sub⟩ :=
      (b.prod b).exists_subset_of_mem_open (show p.val ∈ V from hp) o
    have e : p.val.1 = p.val.2 := by
      by_contra h
      exact no ⟨p,hp,h⟩
    apply saturation hd he hn eq (interB hd (interB hd ha hb) bz)
      (fun _ h => h.2) ⟨p.val.1,⟨mem.1,e.symm ▸ mem.2⟩,p.property.2.1⟩
    intro x hx y hy f
    by_cases h : x = y
    · exact h ▸ E.refl _
    exact (no ⟨⟨(x,y),f,hx.2,hy.2⟩,sub ⟨hx.1.1,hy.1.2⟩,h⟩).elim
  obtain ⟨S,os,ds,cs,sub⟩ := mem_residual_iff.mp
    (show {p : P | E.r p.val.1 p.val.2}ᶜ ∈ residual P from me)
  obtain ⟨U,hu⟩ := (cs.insert D).exists_eq_range (Set.insert_nonempty _ _)
  have good (n) : IsOpen (U n) ∧ Dense (U n) := by
    have h : U n ∈ insert D S := hu.symm ▸ Set.mem_range_self n
    rcases h with e|h
    · rw [e]; exact ⟨od,dd⟩
    exact ⟨os _ h,ds _ h⟩
  let R (n : ℕ) := {p : P | p ∈ D ∧ ∀ i ≤ n, p ∈ U i}
  have gr (n) : IsOpen (R n) ∧ Dense (R n) := by
    induction n with
    | zero =>
      have e : R 0 = D ∩ U 0 := by ext; simp [R]
      rw [e]
      exact ⟨od.inter (good _).1,dd.inter_of_isOpen_left (good _).2 od⟩
    | succ n ih =>
      have e : R (n+1) = R n ∩ U (n+1) := by
        ext p
        exact ⟨fun h => ⟨⟨h.1,fun i hi => h.2 i (by omega)⟩,h.2 _ le_rfl⟩,
          fun h => ⟨h.1.1,fun i hi => if d : i = n+1 then d.symm ▸ h.2 else h.1.2 i (by omega)⟩⟩
      rw [e]
      exact ⟨ih.1.inter (good _).1,ih.2.inter_of_isOpen_left (good _).2 ih.1⟩
  refine ⟨fun n x y => ∃ p ∈ R n, p.val = (x,y),?_,?_,?_⟩
  · rintro n A B ha hb az bZ ⟨x,hx,y,hy,h⟩
    obtain ⟨p,pm,pr⟩ := (gr n).2.inter_open_nonempty _
      (((b.isOpen ha).prod (b.isOpen hb)).preimage cv)
      ⟨⟨(x,y),subF hd h,az hx,bZ hy⟩,hx,hy⟩
    obtain ⟨V,o,ev⟩ := (gr n).1
    rw [← ev] at pr
    obtain ⟨_,⟨C,hc,L,hl,rfl⟩,mem,inc⟩ :=
      (b.prod b).exists_subset_of_mem_open (show p.val ∈ V from pr) o
    refine ⟨A ∩ C,B ∩ L,interB hd ha hc,interB hd hb hl,Set.inter_subset_left,
      Set.inter_subset_left,(rectangles hd _ _).mp p.property.1 _ _ (interB hd ha hc)
        (interB hd hb hl) ⟨pm.1,mem.1⟩ ⟨pm.2,mem.2⟩,?_⟩
    intro u a v d f
    exact ⟨⟨(u,v),f,az a.1,bZ d.1⟩,ev ▸ (show _ ∈ Subtype.val ⁻¹' V from inc ⟨a.2,d.2⟩),rfl⟩
  · rintro n x y ⟨p,h,e⟩
    have t : p.val.1 ≠ p.val.2 := h.1
    rw [e] at t
    exact t
  · intro x y h
    by_contra! g
    obtain ⟨_,_,p,_,e⟩ := g 0
    apply sub (a := p) _ (by change E.r p.val.1 p.val.2; rw [e]; exact h)
    apply Set.mem_sInter.mpr
    intro A ha
    obtain ⟨i,rfl⟩ := (show A ∈ Set.range U by rw [← hu]; exact .inr ha)
    obtain ⟨n,le,q,r,eq'⟩ := g i
    exact (show q = p from Subtype.ext (eq'.trans e.symm)) ▸ r.2 i le


def Joint (E : Setoid (Point s)) (x y : I → s) :=
  ∀ i j, E.r (pt (x i)) (pt (y j))

/-- After each restriction the two boxes still admit a jointly equivalent realization. -/
lemma cross (hd : domain z s) {A : Set (I → s)} (ha : Nice z A)
    (az : ∀ x ∈ A, ∀ i, pt (x i) ∈ bad z E)
    (ae : ∀ x ∈ A, Joint E x x) (ne : A.Nonempty)
    {W} (rich : Rich z E W) (t : Set (I × I)) (ft : t.Finite) :
    ∃ U L : I → Set (Point s), (∀ i, basic z (U i)) ∧ (∀ i, basic z (L i)) ∧
      (∃ x ∈ box A U, ∃ y ∈ box A L, Joint E x y) ∧
      ∀ p ∈ t, ∀ a ∈ U p.1, ∀ b ∈ L p.2, envelope z E a b → W a b := by
  classical
  induction t, ft using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x,h⟩ := ne
    exact ⟨fun _ => Set.univ,fun _ => Set.univ,fun _ => univBasic hd,fun _ => univBasic hd,
      ⟨x,⟨h,fun _ => trivial⟩,x,⟨h,fun _ => trivial⟩,ae x h⟩,fun _ h => h.elim⟩
  | @insert p t _ _ ih =>
    obtain ⟨U,L,bu,bl,⟨x,hx,y,hy,j⟩,old⟩ := ih
    obtain ⟨C,D,bc,bd,sc,sd,⟨a,ac,b,bd₀,e⟩,safe⟩ :=
      rich _ _ (projectNice (boxNice hd ha bu) p.1) (projectNice (boxNice hd ha bl) p.2)
        (by rintro _ ⟨u,h,rfl⟩; exact az u h.1 _)
        (by rintro _ ⟨v,h,rfl⟩; exact az v h.1 _)
        ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,j p.1 p.2⟩
    obtain ⟨u,hu,rfl⟩ := sc ac
    obtain ⟨v,hv,rfl⟩ := sd bd₀
    refine ⟨fun i => U i ∩ (if i = p.1 then C else Set.univ),
      fun i => L i ∩ (if i = p.2 then D else Set.univ),
      fun i => interB hd (bu i) (by split; exact bc; exact univBasic hd),
      fun i => interB hd (bl i) (by split; exact bd; exact univBasic hd),
      ⟨u,⟨hu.1,fun i => ⟨hu.2 i,?_⟩⟩,v,⟨hv.1,fun i => ⟨hv.2 i,?_⟩⟩,
        fun i l => E.trans (ae u hu.1 i _) (E.trans e (ae v hv.1 _ l))⟩,?_⟩
    · split
      · subst i
        exact ac
      · trivial
    · split
      · subst i
        exact bd₀
      · trivial
    · rintro q (rfl|h) a ⟨a₀,a₁⟩ b ⟨b₀,b₁⟩ f
      · exact safe a (by simpa using a₁) b (by simpa using b₁) f
      · exact old q h a a₀ b b₀ f


variable {F : Fusion z s 1} {G : Fusion z s 2}
abbrev Record (G : Fusion z s 2) := Σ k, G.State k
/-- A fresh record for every ordered pair gives a direct edge at the start of any
common tail. Older records persist whenever the two children append the same bit. -/
structure Layer (E : Setoid (Point s)) (F : Fusion z s 1) (G : Fusion z s 2) (n : ℕ) where
  node : V n → F.State n
  edges : V n → V n → Set (Record G)
  fin : ∀ i j, (edges i j).Finite
  fresh : ∀ i j, ⟨0,G.start⟩ ∈ edges i j
  val : V n → s
  good : ∀ i, pt (val i) ∈ bad z E
  inside : ∀ i, pt (val i) ∈ F.region (node i)
  joint : Joint E val val
  holds : ∀ i j, ∀ a ∈ edges i j, cat (pt (val i)) (pt (val j)) ∈ G.region a.2

def configs (L : Layer E F G n) : Set (V n → s) :=
  {x | (∀ i, pt (x i) ∈ bad z E ∩ F.region (L.node i)) ∧ Joint E x x ∧
    ∀ i j, ∀ a : ↥(L.edges i j), cat (pt (x i)) (pt (x j)) ∈ G.region a.val.2}

lemma niceConfigs (hd : domain z s) (he : basic z (pairs E.r)) (bz : basic z (bad z E))
    (L : Layer E F G n) : Nice z (configs L) := by
  intro k j
  have pair (i l : V n) {B : Set (Power s 2)} (hb : basic z B) :
      basic z {x : Power s k | cat (pt (x (j i))) (pt (x (j l))) ∈ B} := by
    have e (x : Power s k) : cat (pt (x (j i))) (pt (x (j l))) = x ∘ ![j i,j l] := by
      funext b; fin_cases b <;> rfl
    simp_rw [e]
    exact pullBasic hd _ hb
  apply interB hd
    (allBasic hd (fun i x => pt (x (j i)) ∈ bad z E ∩ F.region (L.node i))
      (fun i => coordinateBasic hd _ (interB hd bz (F.isBasic _))))
  apply interB hd
    (allBasic hd (fun i x => ∀ l, E.r (pt (x (j i))) (pt (x (j l)))) (fun i =>
      allBasic hd (fun l x => E.r (pt (x (j i))) (pt (x (j l))))
        (fun l => by simpa [pairs] using pair i l he)))
  let : ∀ i l, Finite ↥(L.edges i l) := fun i l => (L.fin i l).to_subtype
  exact allBasic hd (fun i x => ∀ l, ∀ a : ↥(L.edges i l),
      cat (pt (x (j i))) (pt (x (j l))) ∈ G.region a.val.2) (fun i =>
    allBasic hd (fun l x => ∀ a : ↥(L.edges i l),
      cat (pt (x (j i))) (pt (x (j l))) ∈ G.region a.val.2) (fun l =>
      allBasic hd (fun a : ↥(L.edges i l) => fun x =>
        cat (pt (x (j i))) (pt (x (j l))) ∈ G.region a.val.2)
        (fun a => pair i l (G.isBasic _))))


def prev (i : V (n+1)) : V n := fun j => i j.castSucc
def bit (i : V (n+1)) := i (Fin.last n)

structure Advances (W : Point s → Point s → Prop) (T : Set (Point s))
    (L : Layer E F G n) (M : Layer E F G (n+1)) : Prop where
  nodes : ∀ i, F.step (L.node (prev i)) (M.node i)
  tests : ∀ i j, ∀ a ∈ F.region (M.node i), ∀ b ∈ F.region (M.node j), (a ∈ T ↔ b ∈ T)
  separates : ∀ i j, bit i = false → bit j = true →
    ∀ a ∈ F.region (M.node i), ∀ b ∈ F.region (M.node j), envelope z E a b → W a b
  copies : ∀ i j, bit i = bit j → ∀ k (a : G.State k), ⟨k,a⟩ ∈ L.edges (prev i) (prev j) →
    ∃ b : G.State (k+1), ⟨k+1,b⟩ ∈ M.edges i j ∧ G.step a b ∧ G.region b ⊆ pairs E.r

lemma extendEdges (he : basic z (pairs E.r)) (L : Layer E F G n)
    (x : V (n+1) → s) (joint : Joint E x x)
    (old : ∀ i j, bit i = bit j → ∀ a ∈ L.edges (prev i) (prev j),
      cat (pt (x i)) (pt (x j)) ∈ G.region a.2) (i j : V (n+1)) :
    ∃ R : Set (Record G), R.Finite ∧ ⟨0,G.start⟩ ∈ R ∧
      (∀ a ∈ R, cat (pt (x i)) (pt (x j)) ∈ G.region a.2) ∧
      (bit i = bit j → ∀ k (a : G.State k), ⟨k,a⟩ ∈ L.edges (prev i) (prev j) →
        ∃ b : G.State (k+1), ⟨k+1,b⟩ ∈ R ∧ G.step a b ∧ G.region b ⊆ pairs E.r) := by
  let y := cat (pt (x i)) (pt (x j))
  have hy : y ∈ pairs E.r := by simpa [y,pairs] using joint i j
  have h0 : y ∈ G.region G.start := by rw [G.initial]; trivial
  by_cases e : bit i = bit j
  · let A := L.edges (prev i) (prev j)
    have r (a : A) := G.refineAt a.val.2 _ he y ⟨old i j e _ a.property,hy⟩
    choose b hb using r
    let f (a : A) : Record G := ⟨a.val.1+1,b a⟩
    let : Finite A := (L.fin _ _).to_subtype
    refine ⟨insert ⟨0,G.start⟩ (Set.range f),(Set.finite_range f).insert _,.inl rfl,?_,?_⟩
    · rintro _ (rfl|⟨a,rfl⟩)
      · exact h0
      exact (hb a).2.1
    · intro _ k a ha
      let t : A := ⟨⟨k,a⟩,ha⟩
      exact ⟨b t,.inr ⟨t,rfl⟩,(hb t).1,fun _ h => ((hb t).2.2 h).2⟩
  · exact ⟨{⟨0,G.start⟩},Set.finite_singleton _,rfl,by rintro _ rfl; exact h0,
      fun h => (e h).elim⟩

lemma extendLayer (hd : domain z s) (he : basic z (pairs E.r)) (bz : basic z (bad z E))
    {W} (rich : Rich z E W) {T} (eff : effective z T) (inv : invariant E T)
    (L : Layer E F G n) : ∃ M, Advances W T L M := by
  classical
  have ne : (configs L).Nonempty :=
    ⟨L.val,fun i => ⟨L.good i,L.inside i⟩,L.joint,fun i j a => L.holds i j _ a.property⟩
  obtain ⟨U,D,bu,bd,⟨u,hu,v,hv,e⟩,safe⟩ :=
    cross hd (niceConfigs hd he bz L) (fun _ h i => (h.1 i).1)
      (fun _ h => h.2.1) ne rich Set.univ Set.finite_univ
  let x (i : V (n+1)) := if bit i then v (prev i) else u (prev i)
  let B (i : V (n+1)) := if bit i then D (prev i) else U (prev i)
  have joint : Joint E x x := by
    intro i j
    unfold x
    split <;> split
    · exact hv.1.2.1 _ _
    · exact E.symm (e _ _)
    · exact e _ _
    · exact hu.1.2.1 _ _
  have old (i j : V (n+1)) (h : bit i = bit j) (a) (ha : a ∈ L.edges (prev i) (prev j)) :
      cat (pt (x i)) (pt (x j)) ∈ G.region a.2 := by
    unfold x
    rw [h]
    split
    · exact hv.1.2.2 _ _ ⟨a,ha⟩
    · exact hu.1.2.2 _ _ ⟨a,ha⟩
  choose R hr using extendEdges he L x joint old
  have mem (i) : pt (x i) ∈ bad z E ∩ F.region (L.node (prev i)) ∧ pt (x i) ∈ B i := by
    unfold x B
    split
    · exact ⟨hv.1.1 _,hv.2 _⟩
    · exact ⟨hu.1.1 _,hu.2 _⟩
  let test (i) := if pt (x i) ∈ T then T else Tᶜ
  have testB (i) : basic z (test i) := by
    unfold test; split; exact eff.1; exact complBasic hd eff
  have run (i) := F.refineAt (L.node (prev i)) _
    (interB hd (interB hd (by unfold B; split; exact bd _; exact bu _ : basic z (B i)) bz)
      (testB i)) (pt (x i)) ⟨(mem i).1.2,⟨(mem i).2,(mem i).1.1⟩,by
        unfold test; split <;> assumption⟩
  choose node h using run
  let M : Layer E F G (n+1) :=
    ⟨node,R,fun i j => (hr i j).1,fun i j => (hr i j).2.1,x,fun i => (mem i).1.1,
      fun i => (h i).2.1,joint,fun i j => (hr i j).2.2.1⟩
  refine ⟨M,fun i => (h i).1,?_,?_,fun i j => (hr i j).2.2.2⟩
  · have same (i) (a) (ha : a ∈ F.region (node i)) : a ∈ T ↔ pt (x i) ∈ T := by
      have m := ((h i).2.2 ha).2.2
      unfold test at m
      split at m
      · exact iff_of_true m (by assumption)
      · exact iff_of_false m (by assumption)
    exact fun i j a ha b hb =>
      (same i a ha).trans ((inv _ _ (joint i j)).trans (same j b hb).symm)
  · intro i j hi hj a ha b hb
    apply safe (prev i,prev j) (Set.mem_univ _)
    · simpa [B,hi] using ((h i).2.2 ha).2.1.1
    · simpa [B,hj] using ((h j).2.2 hb).2.1.1


lemma thread {A : ℕ → Type} (R : ∀ n, A n → A (n+1) → Prop)
    (a : A 0) (h : ∀ n x, ∃ y, R n x y) :
    ∃ f : ∀ n, A n, ∀ n, R n (f n) (f (n+1)) := by
  choose g hg using h
  let f : ∀ n, A n := Nat.rec (motive := A) a g
  exact ⟨f,fun n => hg n (f n)⟩

def path (x : Cantor) (n : ℕ) : V n := fun i => x i.val

variable {W : ℕ → Point s → Point s → Prop} {T : ℕ → Set (Point s)}
    {L : ∀ n, Layer E F G n} {f : Cantor → Point s}

/-- Compare the continuing pair witness and the vertex witnesses at the same
realizing configurations, using the digit bounds in the coding space. -/
lemma commonTail (step : ∀ n, Advances (W n) (T n) (L n) (L (n+1)))
    (mem : ∀ x n, f x ∈ F.region ((L n).node (path x n)))
    (x y : Cantor) (m : ℕ) (hm : ∀ i ≥ m, x i = y i) : E.r (f x) (f y) := by
  let R (k) := (L (m+k)).edges (path x (m+k)) (path y (m+k))
  let A (k) := {a : G.State k // (⟨k,a⟩ : Record G) ∈ R k}
  have next (k) (a : A k) : ∃ b : A (k+1), G.step a.val b.val ∧ G.region b.val ⊆ pairs E.r := by
    obtain ⟨b,hb,h,g⟩ := (step (m+k)).copies (path x (m+k+1)) (path y (m+k+1))
      (hm _ (Nat.le_add_right _ _)) k a.val a.property
    exact ⟨⟨b,hb⟩,h,g⟩
  obtain ⟨a,ha⟩ := thread (A := A)
    (fun _ u v => G.step u.val v.val ∧ G.region v.val ⊆ pairs E.r)
    ⟨G.start,(L m).fresh _ _⟩ next
  obtain ⟨w,hw,_⟩ := G.limit (fun k => (a k).val) (fun k => (ha k).1)
  have ew := (ha 0).2 (hw 1)
  have eq (b : Cantor) (i : Fin 2)
      (h : ∀ u v : Point s, cat u v i = (if i = 0 then u else v) 0)
      (hb : b = if i = 0 then x else y) : coord w i = f b := by
    funext l
    apply Subtype.ext
    funext j
    let k := j+1
    let N := m+k
    let p (c : Cantor) := pt ((L N).val (path c N))
    have d := G.small (a k).val w (cat (p x) (p y)) (hw k)
      ((L N).holds _ _ _ (a k).property) i j (by omega)
    have e : cat (p x) (p y) i = p b l := by
      rw [h,hb]
      split <;> rfl
    rw [e] at d
    exact d.trans (F.small _ _ _ ((L N).inside (path b N)) (mem b N) l j (by omega))
  change E.r (coord w 0) (coord w 1) at ew
  rw [eq x 0 (by intros; rfl) rfl,eq y 1 (by intros; rfl) rfl] at ew
  exact ew

lemma branchContinuous (mem : ∀ x n, f x ∈ F.region ((L n).node (path x n))) :
    Continuous f := by
  apply continuous_pi
  intro i
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  let N := j+1
  let g (v : V N) := ((L N).val v).val j
  have c : Continuous (fun x : Cantor => path x N) :=
    continuous_pi fun l => continuous_apply l.val
  have e : (fun x => (f x i).val j) = g ∘ (fun x => path x N) := by
    funext x
    exact F.small _ _ _ (mem x N) ((L N).inside _) i j (Nat.lt_succ_self _)
  change Continuous (fun x => (f x i).val j)
  rw [e]
  exact (continuous_of_discreteTopology (f := g)).comp c


theorem reduction : Expected.reduction := by
  intro s z E hs hd he hn neq
  obtain ⟨⟨u,hu⟩,bz,_⟩ := relative z E hs hd he hn neq
  obtain ⟨W,rich,off,avoid⟩ := windows hs hd he hn neq
  obtain ⟨F⟩ := fusion z hd 1
  obtain ⟨G⟩ := fusion z hd 2
  let S := {B : Set (Point s) | effective z B ∧ invariant E B}
  have cs : S.Countable := (EffectiveBases.topology z s hd 1).1.mono fun _ h => h.1.1
  have ns : S.Nonempty := by
    refine ⟨Set.univ,?_,fun _ _ _ => Iff.rfl⟩
    unfold SmoothEnvelope.effective
    rw [Set.image_univ]
    exact hd 1
  obtain ⟨T,et⟩ := cs.exists_eq_range ns
  have test (n) : T n ∈ S := by rw [et]; exact Set.mem_range_self _
  let first : Layer E F G 0 := {
    node := fun _ => F.start
    edges := fun _ _ => {⟨0,G.start⟩}
    fin := fun _ _ => Set.finite_singleton _
    fresh := fun _ _ => rfl
    val := fun _ => u 0
    good := fun _ => by simpa using hu
    inside := fun _ => by rw [F.initial]; trivial
    joint := fun _ _ => E.refl _
    holds := by
      rintro i j a (rfl : a = ⟨0,G.start⟩)
      change _ ∈ G.region G.start
      rw [G.initial]
      trivial }
  obtain ⟨L,step⟩ := thread (A := Layer E F G)
    (fun n => Advances (W n) (T n)) first
    (fun n => extendLayer hd he bz (rich n) (test n).1 (test n).2)
  have lim (x : Cantor) := F.limit (fun n => (L n).node (path x n))
    (fun n => (step n).nodes (path x (n+1)))
  choose f hf using lim
  have mem (x n) := (hf x).1 n
  have env (x y) : envelope z E (f x) (f y) := by
    apply (agreement z E hd he _ _).mpr
    intro B b i
    obtain ⟨n,rfl⟩ := (show B ∈ Set.range T by rw [← et]; exact ⟨b,i⟩)
    exact (step n).tests _ _ _ (mem x _) _ (mem y _)
  have sep (x y : Cantor) (n : ℕ) (a : x n = false) (b : y n = true) :
      W n (f x) (f y) :=
    (step n).separates (path x (n+1)) (path y (n+1)) a b _ (mem x _) _ (mem y _) (env x y)
  have diff (x y : Cantor) (n : ℕ) (h : x n ≠ y n) :
      W n (f x) (f y) ∨ W n (f y) (f x) := by
    cases a : x n <;> cases b : y n
    · exact (h (a.trans b.symm)).elim
    · exact .inl (sep x y n a b)
    · exact .inr (sep y x n b a)
    · exact (h (a.trans b.symm)).elim
  refine ⟨f,branchContinuous mem,?_,?_⟩
  · intro x y e
    funext n
    by_contra h
    rcases diff x y n h with g|g
    · exact off _ _ _ g e
    · exact off _ _ _ g e.symm
  · intro x y
    constructor
    · rintro ⟨m,h⟩
      exact commonTail step mem x y m h
    · intro h
      obtain ⟨m,hm⟩ := avoid _ _ h
      obtain ⟨k,hk⟩ := avoid _ _ (E.symm h)
      refine ⟨max m k,?_⟩
      intro n le
      by_contra ne
      exact (diff x y n ne).elim (hm n (by omega)) (hk n (by omega))

end
end PC2D1.FND06.OrbitFusion

