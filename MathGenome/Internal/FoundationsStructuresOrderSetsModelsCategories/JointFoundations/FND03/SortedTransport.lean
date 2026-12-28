import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SortedTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Sorted
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SatExt
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BackForth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_03
import Mathlib.ModelTheory.Ultraproducts

open FirstOrder Cardinal Filter Set
namespace JointFoundations.FND03.Sorted
universe u v w z i k t
variable {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}
  {V : Type i} {τ : V → L.S} {Γ : List L.S}
  {X : Type t} [H : (tagged L).Structure X]

structure Coding (M : Model L) (X : Type t) [H : (tagged L).Structure X] where
  send : ∀ s, M.D s → X
  inj : ∀ s, Function.Injective (send s)
  fixed : ∀ s x, project L s x = x ↔ ∃ y, send s y = x
  op : ∀ {n a s} (f : L.Func n a s) (x : Assignment M a),
    project L s (H.funMap (TaggedFunc.op f) (fun j => send _ (x j))) = send s (M.func f x)
  rel : ∀ {n a} (R : L.Rel n a) (x : Assignment M a),
    H.RelMap ⟨a,R⟩ (fun j => send _ (x j)) ↔ M.rel R x

variable (C : Coding M X)

lemma Coding.term {α : Type*} (r : V → α) (a : Assignment M τ) (b : α → X)
    (h : ∀ j, b (r j) = C.send _ (a j)) {s} (p : Term L τ s) :
    (translateTerm r p).realize b = C.send _ (eval M a p) := by
  induction p with
  | var j => exact h j
  | app f x ih =>
    simp only [translateTerm, projTerm, Language.Term.realize, ih, eval]
    exact C.op f _

lemma Coding.form (a : Assignment M τ) (p : BFormula L τ Γ)
    (e : Bound M Γ) (b : Fin Γ.length → X) (hb : ∀ j, b j.rev = C.send _ (e j)) :
    (translate p).Realize (fun j => C.send _ (a j)) b ↔ Satisfies M a p e := by
  induction p with
  | bot => exact Iff.rfl
  | eq t r =>
    have h {s} (q : Term L (context (L := L) τ _) s) := C.term (Sum.map id Fin.rev) (env M a e)
      (Sum.elim (fun j => C.send _ (a j)) b) (by rintro (j|j); exact rfl; exact hb j) q
    simp only [translate, Language.BoundedFormula.Realize, h t, h r, Satisfies]
    exact (C.inj _).eq_iff
  | rel R x =>
    have h {s} (q : Term L (context (L := L) τ _) s) := C.term (Sum.map id Fin.rev) (env M a e)
      (Sum.elim (fun j => C.send _ (a j)) b) (by rintro (j|j); exact rfl; exact hb j) q
    simp only [translate, Language.BoundedFormula.Realize, h, Satisfies]
    exact C.rel R _
  | imp p q ip iq =>
    exact imp_congr (ip e b hb) (iq e b hb)
  | @ex Γ s p ih =>
    have aux (x : M.D s) := ih (cons M x e) (Fin.snoc b (C.send s x)) (by
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp [cons]; rfl
      · simp [cons, Fin.rev_succ, hb]; rfl)
    rw [translate, Language.BoundedFormula.realize_ex, Satisfies]
    simp only [Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_bdEqual,
      projTerm, Language.Term.realize, Sum.elim_inr, Fin.snoc_last]
    constructor
    · rintro ⟨y,hy,hp⟩
      obtain ⟨x,rfl⟩ := (C.fixed s y).mp hy
      exact ⟨x,(aux x).mp hp⟩
    · rintro ⟨x,hx⟩
      exact ⟨_, (C.fixed s _).mpr ⟨x,rfl⟩, (aux x).mpr hx⟩

lemma Coding.holds (p : Formula L τ) (a : Assignment M τ) :
    Language.Formula.Realize (translate p) (fun j => C.send _ (a j)) ↔ Holds M p a :=
  C.form a p _ _ (fun j => Fin.elim0 j)

noncomputable def untag (M : Model L) (s : L.S) (x : Ambient M) : M.D s :=
  @Classical.epsilon _ (M.inhabitedSort s) (fun y => tag M s y = x)

lemma tag_inj (M : Model L) (s) : Function.Injective (tag M s) := by
  intro a b h
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

@[simp] lemma untag_tag (s) (x : M.D s) : untag M s (tag M s x) = x :=
  tag_inj M s (@Classical.epsilon_spec_aux _ (M.inhabitedSort s)
    (fun y => tag M s y = tag M s x) ⟨x,rfl⟩)

@[instance_reducible] noncomputable def canonical (M : Model L) : (tagged L).Structure (Ambient M) where
  funMap := by
    intro n f
    change TaggedFunc L n at f
    cases f with
    | proj s => exact fun x => tag M s (untag M s (x 0))
    | op f => exact fun x => tag M _ (M.func f (fun j => untag M _ (x j)))
  RelMap := fun R x => M.rel R.2 (fun j => untag M _ (x j))

section
variable (M)
attribute [local instance] canonical

lemma canonical_valid : Valid L (Ambient M) := by
  intro s x
  change tag M s (untag M s (tag M s (untag M s x))) = _
  rw [untag_tag]
  rfl

noncomputable def canonicalCoding : Coding M (Ambient M) where
  send := tag M
  inj := tag_inj M
  fixed := by
    intro s x
    refine ⟨fun h => ⟨_,h⟩, ?_⟩
    rintro ⟨y,rfl⟩
    exact congrArg (tag M s) (untag_tag s y)
  op := by
    intro n a s f x
    change tag M s (untag M s (tag M s (M.func f (fun j => untag M _ (tag M _ (x j)))))) = _
    simp only [untag_tag]
  rel := by
    intro n a R x
    change M.rel R (fun j => untag M _ (tag M _ (x j))) ↔ _
    simp only [untag_tag]

end

def decoded [Nonempty X] (h : Valid L X) : Coding (recover L X h) X where
  send := fun _ x => x.val
  inj := fun _ => Subtype.val_injective
  fixed := fun _ x => ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  op := fun _ _ => rfl
  rel := fun _ _ => Iff.rfl

attribute [local instance] canonical

theorem encode : ∀ {L : Signature.{u,v}}
    (M : Model.{u,v,w} L),
  ∃ _ : (tagged L).Structure (Ambient M), Valid L (Ambient M) ∧
    (∀ s x, project L s x = x ↔ ∃ y, tag M s y = x) ∧
    ∀ (V : Type i) (τ : V → L.S) (p : Formula L τ) (a : Assignment M τ),
      (translate p).Realize (fun j => tag M (τ j) (a j)) (fun j => Fin.elim0 j) ↔ Holds M p a := by
  intro L M
  exact ⟨canonical M, canonical_valid M, (canonicalCoding M).fixed,
    fun _ _ p a => (canonicalCoding M).holds p a⟩

theorem decode : ∀ {L : Signature.{u,v}} {V : Type i} {τ : V → L.S}
    (X : Type w) [Nonempty X] [(tagged L).Structure X]
    (h : Valid L X) (p : Formula L τ) (a : Assignment (recover L X h) τ),
    (translate p).Realize (fun j => (a j).val) (fun j => Fin.elim0 j) ↔ Holds (recover L X h) p a := by
  intro L V τ X _ _ h p a
  exact (decoded h).holds p a

def idemSentence (L : Signature) (s : L.S) : (tagged L).Sentence :=
  let x : (tagged L).Term (Empty ⊕ Fin 1) := .var (.inr 0)
  ((projTerm s (projTerm s x)).bdEqual (projTerm s x)).all

open FirstOrder.Language in
lemma idem_iff (s : L.S) :
    X ⊨ idemSentence L s ↔ ∀ x : X, project L s (project L s x) = project L s x := by
  simp [idemSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    projTerm, Term.realize, project, Fin.snoc]

lemma valid_map {Y : Type*} [(tagged L).Structure Y]
    (f : X ↪ₑ[tagged L] Y) : Valid L X ↔ Valid L Y :=
  forall_congr' fun s => (idem_iff s).symm.trans ((f.map_sentence _).trans (idem_iff s))

lemma map_project {Y : Type*} [(tagged L).Structure Y]
    (f : X ↪ₑ[tagged L] Y) (s : L.S) (x : X) :
    f (project L s x) = project L s (f x) :=
  f.map_fun (TaggedFunc.proj s) (fun _ => x)

lemma Coding.elementary {Y : Type*} [(tagged L).Structure Y]
    (D : Coding N Y) (e : X ↪ₑ[tagged L] Y) (f : Map M N)
    (hf : ∀ s x, D.send s (f s x) = e (C.send s x)) : Elementary f := by
  intro p
  rw [← C.holds, ← D.holds]
  simp only [hf]
  exact (e.map_formula _ _).symm

lemma eventual_mem {α : Type*} (x : α) :
    ∀ᶠ q : Finset α in (Ultrafilter.of atTop).toFilter, x ∈ q := by
  classical
  exact Eventually.filter_mono (Ultrafilter.of_le _)
    (eventually_atTop.2 ⟨{x}, fun _ h => h (Finset.mem_singleton_self _)⟩)

theorem compact : ∀ {L : Signature.{u,v}} {V : Type i} {τ : V → L.S}
    (T : Set (Formula L τ)),
  (∀ q : Set (Formula L τ), q.Finite → q ⊆ T →
    ∃ (M : Model.{u,v,w} L) (a : Assignment M τ), ∀ p ∈ q, Holds M p a) →
  ∃ (M : Model.{u,v,max u v w i} L) (a : Assignment M τ), ∀ p ∈ T, Holds M p a := by
  classical
  intro L V τ T ht
  have h (q : Finset T) := ht (Subtype.val '' (q : Set T))
    (q.finite_toSet.image _) (by rintro _ ⟨p,_,rfl⟩; exact p.property)
  choose M a ha using h
  let U := Ultrafilter.of (atTop : Filter (Finset T))
  let D := fun q => Ambient (M q)
  let X := Filter.Product U.toFilter D
  let : ∀ q, (tagged L).Structure (D q) := fun q => canonical (M q)
  have hv : Valid L X := by
    intro s
    apply (idem_iff s).mp
    exact (Language.Ultraproduct.sentence_realize (u := U) (M := D) _).mpr
      (Eventually.of_forall fun q => (idem_iff s).mpr (canonical_valid (M q) s))
  let b : V → ∀ q, D q := fun j q => tag (M q) _ (a q j)
  let c : V → X := fun j => classOf U.toFilter (b j)
  have hc (j : V) : project L (τ j) (c j) = c j := by
    let x : (tagged L).Term V := .var j
    have H := Language.Ultraproduct.realize_formula_cast (u := U) (M := D)
      ((projTerm (τ j) x).equal x) b
    apply H.mpr
    exact Eventually.of_forall fun q => ((canonicalCoding (M q)).fixed _ _).mpr ⟨a q j,rfl⟩
  refine ⟨recover L X hv, fun j => ⟨_, hc j⟩, ?_⟩
  intro p hp
  apply ((decoded hv).holds _ _).mp
  apply (Language.Ultraproduct.realize_formula_cast (u := U) (M := D) (translate p) b).mpr
  exact (eventual_mem (⟨p,hp⟩ : T)).mono fun q hq =>
    ((canonicalCoding (M q)).holds p (a q)).mpr (ha q p ⟨_,hq,rfl⟩)

section
variable (S : (tagged L).ElementarySubstructure (Ambient M))

lemma submodel (A : Set (Element M)) (hA : some '' A ⊆ S) :
    ∃ (N : Model.{u,v,max u w} L) (f : Map N M), Elementary f ∧ MapsInto f A ∧
      #(Element N) ≤ #S ∧ #S ≤ #(Element N) + 1 := by
  have hv := (valid_map S.subtype).mpr (canonical_valid M)
  let N := recover L S hv
  have aux (s : L.S) (x : N.D s) : ∃ y, tag M s y = S.subtype x.val := by
    apply ((canonicalCoding M).fixed _ _).mp
    rw [← map_project, x.property]
  choose f hf using aux
  have tagged_mem (s : L.S) (x : M.D s) (hx : tag M s x ∈ S) :
      ∃ b : N.D s, b.val.val = tag M s x := by
    let y : S := ⟨_,hx⟩
    have hy : project L s y = y := by
      apply S.subtype.injective
      rw [map_project]
      exact ((canonicalCoding M).fixed _ _).mpr ⟨x,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  refine ⟨N,f,(decoded hv).elementary (canonicalCoding M) S.subtype f hf, ?_, ?_, ?_⟩
  · rintro ⟨s,x⟩ hx
    obtain ⟨b,hb⟩ := tagged_mem s x (hA ⟨_,hx,rfl⟩)
    exact ⟨b, tag_inj M s ((hf s b).trans hb)⟩
  · apply mk_le_of_injective (f := fun x : Element N => x.2.val)
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    change x.val = y.val at h
    have he := (hf s x).trans ((congrArg S.subtype h).trans (hf t y).symm)
    have st := (Sigma.mk.inj (Option.some.inj he)).1
    subst t
    rw [show x = y from Subtype.ext h]
  · let g : Element N → Ambient M := fun x => x.2.val.val
    have hs : (S : Set (Ambient M)) ⊆ insert none (range g) := by
      rintro (_|⟨s,x⟩) hx
      · exact mem_insert _ _
      obtain ⟨b,hb⟩ := tagged_mem s x hx
      exact mem_insert_of_mem _ ⟨⟨s,b⟩,hb⟩
    exact (mk_le_mk_of_subset hs).trans (mk_insert_le.trans (add_le_add mk_range_le le_rfl))

end

theorem downward : ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L}
    (A : Set (Element M)),
  ∃ (N : Model.{u,v,max u w} L) (f : Map N M), Elementary f ∧ MapsInto f A ∧
    lift.{max u v} #(Element N) ≤
      max (max (lift.{max u w} (tagged L).card) (lift.{max u v} #A)) ℵ₀ := by
  intro L M A
  obtain ⟨S,hS,hs⟩ := downwardBound (L := tagged L) (some '' A)
  obtain ⟨N,f,hf,ha,hn,_⟩ := submodel S A hS
  exact ⟨N,f,hf,ha,(lift_le.mpr hn).trans (hs.trans
    (max_le_max (max_le_max le_rfl (lift_le.mpr mk_image_le)) le_rfl))⟩

theorem downwardSize : ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L}
    (A : Set (Element M)) (κ : Cardinal.{k}), ℵ₀ ≤ κ →
  lift.{k} (tagged L).card ≤ lift.{max u v} κ →
  lift.{k} #A ≤ lift.{max u w} κ → lift.{max u w} κ ≤ lift.{k} #(Element M) →
  ∃ (N : Model.{u,v,max u w} L) (f : Map N M), Elementary f ∧ MapsInto f A ∧
    lift.{k} #(Element N) = lift.{max u w} κ := by
  intro L M A κ hk hl ha hm
  obtain ⟨S,hS,hs⟩ := downwardExact (L := tagged L) (some '' A) κ hk hl
    ((lift_le.mpr mk_image_le).trans ha)
    (hm.trans (lift_le.mpr (mk_le_of_injective (f := some) (fun _ _ => Option.some.inj))))
  obtain ⟨N,f,hf,hA,hn,hn'⟩ := submodel S A hS
  refine ⟨N,f,hf,hA,le_antisymm ((lift_le.mpr hn).trans hs.le) ?_⟩
  by_contra! h
  have he := hs.ge.trans (lift_le.mpr hn')
  rw [lift_add,lift_one] at he
  exact (add_one_lt_of_lt (by simpa using lift_le.{max u w}.mpr hk) h).not_ge he

open FirstOrder.Language FirstOrder.Language.Structure in
lemma ambientLimit {K : Language.{u,v}} {X : Type w} [K.Structure X] [Nonempty X]
    {κ : Cardinal.{k}} (hs : IsSaturated K X κ) (b : V → X) (hv : HasCardinalLT V κ)
    {I : Type t} (U : Ultrafilter I) (x : I → X) :
    ∃ y : X, ∀ p : K.Formula (Option V),
      p.Realize (fun j => j.elim y b) ↔ ∀ᶠ i in U.toFilter, p.Realize (fun j => j.elim (x i) b) := by
  let A := range b
  let D := fun _ : I => X
  let Y := U.toFilter.Product D
  let : K[[A]].Structure Y := Ultraproduct.«structure» (L := K[[A]]) (u := U) (M := D)
  have ha : HasCardinalLT A κ := hv.of_surjective (rangeFactorization b)
    rangeFactorization_surjective
  have : Y ⊨ namedTheory K A := by
    constructor
    intro p hp
    exact (Ultraproduct.sentence_realize (M := D) (u := U) p).mpr (Eventually.of_forall fun _ => hp)
  let c : Fin 1 → Y := fun _ => classOf U.toFilter (D := D) x
  obtain ⟨d,hd⟩ := hs.2 A ha ((namedTheory K A).typeOf c)
  refine ⟨d 0, fun p => ?_⟩
  let r : Option V → A ⊕ Fin 1 := fun j => j.elim (.inr 0) (fun v => .inl (rangeFactorization b v))
  let q : K[[A]].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm (p.relabel r)
  have aux (a : Fin 1 → X) : q.Realize a ↔ p.Realize (fun j => j.elim (a 0) b) := by
    refine (variablesToNames (L := K) a default (p.relabel r)).trans ?_
    refine Formula.realize_relabel.trans ?_
    have E : Sum.elim (fun j : A => (↑(K.con j) : X)) a ∘ r =
        (fun j : Option V => j.elim (a 0) b) := by funext j; cases j <;> rfl
    rw [E]
  rw [← aux d, ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory K A), hd,
    Theory.CompleteType.formula_mem_typeOf]
  exact (Ultraproduct.realize_formula_cast (u := U) (M := D) q (fun _ => x)).trans
    (eventually_congr (Eventually.of_forall fun i => aux (fun _ => x i)))

lemma finiteWitness {A : Set (Element M)} {s : L.S} {p : Set (OneFormula M A s)}
    (hp : PartialType M A s p) :
    ∃ b : Finset p → M.D s, ∀ φ ∈ p,
      ∀ᶠ q in (Ultrafilter.of (atTop : Filter (Finset p))).toFilter,
        Holds M φ (push M (τ := fun j : A => j.val.1) (fun j => j.val.2) (b q)) := by
  have h (q : Finset p) := hp (Subtype.val '' (q : Set p))
    (q.finite_toSet.image _) (by rintro _ ⟨φ,_,rfl⟩; exact φ.property)
  choose b hb using h
  exact ⟨b,fun φ hφ => (eventual_mem (⟨φ,hφ⟩ : p)).mono fun q hq => hb q φ ⟨_,hq,rfl⟩⟩

theorem restrictSaturated : ∀ {L : Signature.{u,v}}
    (X : Type w) [Nonempty X] [(tagged L).Structure X]
    (h : Valid L X) (κ : Cardinal.{k}), JointFoundations.FND03.IsSaturated (tagged L) X κ →
    Saturated (recover L X h) κ := by
  intro L X _ _ h κ hs A hA s p hp
  let M := recover L X h
  obtain ⟨x,hx⟩ := finiteWitness hp.1
  let b := fun j : A => j.val.2.val
  let U := Ultrafilter.of (atTop : Filter (Finset p))
  obtain ⟨y,hy⟩ := ambientLimit hs b hA U (fun q => (x q).val)
  let t : (tagged L).Term (Option A) := .var none
  have fy : project L s y = y :=
    (hy ((projTerm s t).equal t)).mpr (Eventually.of_forall fun q => (x q).property)
  have E (a : M.D s) : (fun j => (push M (τ := fun j : A => j.val.1)
      (fun j => j.val.2) a j).val) = (fun j : Option A => j.elim a.val b) := by
    funext j
    cases j <;> rfl
  refine ⟨⟨y,fy⟩,fun φ hφ => ?_⟩
  erw [← decode X h, E ⟨y,fy⟩]
  apply (hy (translate φ)).mpr
  exact (hx φ hφ).mono fun q hq => by
    erw [← E (x q)]
    exact (decode X h _ _).mpr hq

theorem satExtension : ∀ {L : Signature.{u,v}}
    (M : Model.{u,v,w} L) (κ : Cardinal.{k}), ℵ₀ ≤ κ →
  ∃ (N : Model.{u,v,max u v w k} L) (f : Map M N), Elementary f ∧ Saturated N κ := by
  intro L M κ hk
  obtain ⟨X,H,ne,⟨e⟩,hs⟩ := saturatedExtension (tagged L) (Ambient M) κ hk
  have hv := (valid_map e).mp (canonical_valid M)
  have h (s) (x : M.D s) : project L s (e (tag M s x)) = e (tag M s x) := by
    rw [← map_project]
    exact congrArg e (((canonicalCoding M).fixed s _).mpr ⟨x,rfl⟩)
  exact ⟨recover L X hv,fun s x => ⟨_,h s x⟩,
    (canonicalCoding M).elementary (decoded hv) e _ (fun _ _ => rfl),
    restrictSaturated X hv κ hs⟩

lemma holds_neg (p : Formula L τ) (a : Assignment M τ) :
    Holds M p.neg a ↔ ¬Holds M p a := Iff.rfl

theorem diagram : ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L}
    (f : Map M N),
  (∀ p : Formula L (fun x : Element M => x.1), Holds M p (names M) →
    Holds N p (fun x => f x.1 x.2)) ↔ Elementary f := by
  intro L M N f
  refine ⟨fun h p => ⟨h p, fun hp => ?_⟩, fun h p => (h p).mp⟩
  by_contra hn
  exact (holds_neg _ _).mp (h p.neg hn) hp

section Rename
variable {W : Type k} {σ : W → L.S} {Δ : List L.S}

structure Ren (τ : V → L.S) (σ : W → L.S) where
  idx : V → W
  sort : ∀ j, σ (idx j) = τ j

def Ren.OK (r : Ren (L := L) τ σ) (a : Assignment M τ) (b : Assignment M σ) :=
  ∀ j, HEq (b (r.idx j)) (a j)

def Ren.term (r : Ren (L := L) τ σ) : ∀ {s}, Term L τ s → Term L σ s
  | _, .var j => (r.sort j) ▸ (Term.var (r.idx j) : Term L σ (σ (r.idx j)))
  | _, .app f t => .app f (fun j => r.term (t j))

lemma Ren.eval {r : Ren (L := L) τ σ} {a : Assignment M τ} {b : Assignment M σ}
    (h : r.OK a b) {s} (t : Term L τ s) :
    Sorted.eval M b (r.term t) = Sorted.eval M a t := by
  induction t with
  | var j =>
    rw [term, Sorted.eval]
    have aux {s : L.S} (e : σ (r.idx j) = s) (x : M.D s)
        (hx : HEq (b (r.idx j)) x) :
        Sorted.eval M b (e ▸ (Term.var (r.idx j) : Term L σ (σ (r.idx j))) : Term L σ s) = x := by
      subst s
      exact eq_of_heq hx
    exact aux _ _ (h j)
  | app f t ih => simp only [term, Sorted.eval, ih]

abbrev Ctx (τ : V → L.S) (Γ : List L.S) := context (L := L) τ Γ

def shift (V : Type*) (n : ℕ) : V ⊕ Fin n → V ⊕ Fin (n+1) := Sum.map id Fin.succ

lemma shift_sort (s : L.S) (j : V ⊕ Fin Γ.length) :
    Ctx (L := L) τ (s :: Γ) (shift V _ j) = Ctx (L := L) τ Γ j := by
  cases j <;> rfl

def under (r : Ren (L := L) (Ctx (L := L) τ Γ) (Ctx (L := L) σ Δ)) (s : L.S) :
    Ren (L := L) (Ctx (L := L) τ (s :: Γ)) (Ctx (L := L) σ (s :: Δ)) where
  idx := Sum.elim (fun j => shift W _ (r.idx (.inl j)))
    (Fin.cases (.inr 0) (fun j => shift W _ (r.idx (.inr j))))
  sort := by
    rintro (j|j)
    · exact (shift_sort s _).trans (r.sort (.inl j))
    · refine Fin.cases ?_ (fun l => ?_) j
      · rfl
      · exact (shift_sort s _).trans (r.sort (.inr l))

lemma shift_env (a : Assignment M τ) (e : Bound M Γ) {s : L.S} (x : M.D s)
    (j : V ⊕ Fin Γ.length) :
    HEq (env M a (cons M x e) (shift V _ j)) (env M a e j) := by
  cases j <;> rfl

def rename : ∀ {Γ}, BFormula L τ Γ → ∀ {Δ},
    Ren (L := L) (Ctx (L := L) τ Γ) (Ctx (L := L) σ Δ) → BFormula L σ Δ
  | _, .bot, _, _ => .bot
  | _, .eq t q, _, r => .eq (r.term t) (r.term q)
  | _, .rel R t, _, r => .rel R (fun j => r.term (t j))
  | _, .imp p q, _, r => .imp (rename p r) (rename q r)
  | _, .ex s p, _, r => .ex s (rename p (under r s))

lemma rename_sat (p : BFormula L τ Γ) (a : Assignment M τ) (b : Assignment M σ)
    (e : Bound M Γ) (d : Bound M Δ)
    (r : Ren (L := L) (Ctx (L := L) τ Γ) (Ctx (L := L) σ Δ))
    (h : r.OK (env M a e) (env M b d)) :
    Satisfies M b (rename p r) d ↔ Satisfies M a p e := by
  induction p generalizing Δ with
  | bot => exact Iff.rfl
  | eq t q => simp only [rename, Satisfies, Ren.eval h]
  | rel R t => simp only [rename, Satisfies, Ren.eval h]
  | imp p q ip iq => exact imp_congr (ip e d r h) (iq e d r h)
  | ex s p ih =>
    rw [rename,Satisfies,Satisfies]
    apply exists_congr
    intro x
    apply ih
    rintro (j|j)
    · exact (shift_env b d x _).trans (h (.inl j))
    · refine Fin.cases ?_ (fun l => ?_) j
      · rfl
      · exact (shift_env b d x _).trans (h (.inr l))

def reindex (r : Ren (L := L) τ σ) (p : Formula L τ) : Formula L σ :=
  rename p ⟨Sum.elim (fun j => .inl (r.idx j)) Fin.elim0,
    by rintro (j|j); exact r.sort j; exact Fin.elim0 j⟩

lemma reindex_holds (r : Ren (L := L) τ σ) (p : Formula L τ)
    (a : Assignment M τ) (b : Assignment M σ) (h : r.OK a b) :
    Holds M (reindex r p) b ↔ Holds M p a := by
  unfold Holds reindex
  apply rename_sat
  rintro (j|j)
  · exact h j
  · exact Fin.elim0 j

def abstractOne (s : L.S) (p : Formula L (extend τ s)) : Formula L τ :=
  .ex s (rename p ⟨Sum.elim (fun j => j.elim (.inr 0) Sum.inl) Fin.elim0,
    by rintro (_|j); · rename_i a; cases a <;> rfl
       exact Fin.elim0 j⟩)

lemma abstractOne_holds (s : L.S) (p : Formula L (extend τ s)) (a : Assignment M τ) :
    Holds M (abstractOne s p) a ↔ ∃ x : M.D s, Holds M p (push M a x) := by
  unfold Holds abstractOne
  rw [Satisfies]
  apply exists_congr
  intro x
  apply rename_sat
  rintro (j|j)
  · cases j <;> rfl
  · exact Fin.elim0 j

end Rename

theorem elementary_apply : ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L} {V : Type i} {τ : V → L.S}
    (f : Map M N), Elementary f →
  ∀ (a : Assignment M τ), Agree (N := N) (τ := τ) a (fun j => f _ (a j)) := by
  intro L M N V τ f hf a p
  let r : Ren (L := L) τ (fun x : Element M => x.1) := ⟨fun j => ⟨_,a j⟩, fun _ => rfl⟩
  exact (reindex_holds r p a (names M) (fun _ => HEq.rfl)).symm.trans
    ((hf (reindex r p)).trans (reindex_holds r p _ _ (fun _ => HEq.rfl)))

/-- Realize the complete type obtained by taking the ultrafilter limit
of the truth values of all formulas over A. -/
lemma sortedLimit {κ : Cardinal.{k}} (hs : Saturated N κ)
    (A : Set (Element N)) (ha : HasCardinalLT A κ)
    {I : Type t} (U : Ultrafilter I) {s : L.S} (x : I → N.D s) :
    ∃ y : N.D s, ∀ p : OneFormula N A s,
      Holds N p (push N (τ := fun j : A => j.val.1) (fun j => j.val.2) y) ↔
        ∀ᶠ i in U.toFilter,
          Holds N p (push N (τ := fun j : A => j.val.1) (fun j => j.val.2) (x i)) := by
  let a := fun j : A => j.val.2
  let b := fun y : N.D s => push N (τ := fun j : A => j.val.1) a y
  let P : Set (OneFormula N A s) := {p | ∀ᶠ i in U.toFilter, Holds N p (b (x i))}
  have neg (p : OneFormula N A s) (h : p ∉ P) : p.neg ∈ P :=
    Ultrafilter.eventually_not.mpr h
  have hp : CompleteType N A s P := by
    constructor
    · intro q hq hsub
      let := hq.to_subtype
      have he : ∀ᶠ i in U.toFilter, ∀ p : q, Holds N p.val (b (x i)) :=
        eventually_all.mpr fun p => hsub p.property
      obtain ⟨i,hi⟩ := he.exists
      exact ⟨x i,fun p h => hi ⟨p,h⟩⟩
    · intro q hsub hq p h
      by_contra hn
      obtain ⟨y,hy⟩ := hq {p,p.neg} (finite_singleton _ |>.insert _)
        (insert_subset h (singleton_subset_iff.mpr (hsub (neg p hn))))
      exact (holds_neg _ _).mp (hy p.neg (by simp)) (hy p (by simp))
  obtain ⟨y,hy⟩ := hs A ha s P hp
  refine ⟨y,fun p => ⟨fun h => ?_, hy p⟩⟩
  by_contra hn
  exact (holds_neg _ _).mp (hy p.neg (neg p hn)) h

lemma sortedLimitVars {κ : Cardinal.{k}} (hs : Saturated N κ)
    (b : Assignment N τ) (hv : HasCardinalLT V κ)
    {I : Type t} (U : Ultrafilter I) {s : L.S} (x : I → N.D s) :
    ∃ y : N.D s, ∀ p : Formula L (extend τ s),
      Holds N p (push N b y) ↔ ∀ᶠ i in U.toFilter, Holds N p (push N b (x i)) := by
  let f : V → Element N := fun j => ⟨_,b j⟩
  let A := range f
  have ha := hv.of_surjective (rangeFactorization f) rangeFactorization_surjective
  obtain ⟨y,hy⟩ := sortedLimit hs A ha U x
  let r : Ren (L := L) (extend τ s) (extend (fun j : A => j.val.1) s) :=
    ⟨Option.map (rangeFactorization f), by intro j; cases j <;> rfl⟩
  refine ⟨y,fun p => ?_⟩
  have e (z : N.D s) := reindex_holds r p (push N b z)
    (push N (τ := fun j : A => j.val.1) (fun j => j.val.2) z) (by intro j; cases j <;> rfl)
  exact (e y).symm.trans ((hy _).trans (eventually_congr (Eventually.of_forall fun i => e (x i))))

lemma holds_conj (p r : Formula L τ) (a : Assignment M τ) :
    Holds M (p.conj r) a ↔ Holds M p a ∧ Holds M r a := by
  change (¬(Holds M p a → ¬Holds M r a)) ↔ _
  simp

lemma finite_conj (q : Set (Formula L τ)) (hq : q.Finite) :
    ∃ p : Formula L τ, (∀ a : Assignment M τ, Holds M p a ↔ ∀ r ∈ q, Holds M r a) ∧
      (∀ b : Assignment N τ, Holds N p b ↔ ∀ r ∈ q, Holds N r b) := by
  induction q, hq using Set.Finite.induction_on with
  | empty =>
    refine ⟨.top, ?_, ?_⟩ <;> intro a <;>
      exact iff_of_true (fun h => h) (by simp)
  | @insert r q _ _ ih =>
    obtain ⟨p,hm,hn⟩ := ih
    refine ⟨r.conj p, ?_, ?_⟩
    · intro a
      rw [holds_conj,hm,Set.forall_mem_insert]
    · intro b
      rw [holds_conj,hn,Set.forall_mem_insert]

theorem forth : ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L} {V : Type i} {τ : V → L.S}
    (κ : Cardinal.{k}), ℵ₀ ≤ κ → Saturated N κ →
  HasCardinalLT V κ → ∀ (a : Assignment M τ) (b : Assignment N τ), Agree a b →
    ∀ (s : L.S) (x : M.D s), ∃ y : N.D s, Agree (push M a x) (push N b y) := by
  intro L M N V τ κ _ hs hv a b hab s x
  let T : Set (Formula L (extend τ s)) := {p | Holds M p (push M a x)}
  have h (q : Finset T) : ∃ y : N.D s, ∀ p ∈ Subtype.val '' (q : Set T),
      Holds N p (push N b y) := by
    obtain ⟨p,hm,hn⟩ := finite_conj (M := M) (N := N) _ (q.finite_toSet.image Subtype.val)
    have he : Holds M (abstractOne s p) a := (abstractOne_holds _ _ _).mpr
      ⟨x, (hm _).mpr (by rintro _ ⟨r,_,rfl⟩; exact r.property)⟩
    obtain ⟨y,hy⟩ := (abstractOne_holds _ _ _).mp ((hab _).mp he)
    exact ⟨y,(hn _).mp hy⟩
  choose z hz using h
  obtain ⟨y,hy⟩ := sortedLimitVars hs b hv (Ultrafilter.of atTop) z
  have pos (p : Formula L (extend τ s)) (hp : p ∈ T) : Holds N p (push N b y) :=
    (hy p).mpr ((eventual_mem (⟨p,hp⟩ : T)).mono fun q hq => hz q p ⟨_,hq,rfl⟩)
  refine ⟨y,fun p => ⟨pos p,fun h => ?_⟩⟩
  by_contra hn
  exact (holds_neg _ _).mp (pos p.neg hn) h

theorem back : ∀ {L : Signature.{u,v}} {M : Model.{u,v,w} L} {N : Model.{u,v,z} L} {V : Type i} {τ : V → L.S}
    (κ : Cardinal.{k}), ℵ₀ ≤ κ → Saturated M κ →
  HasCardinalLT V κ → ∀ (a : Assignment M τ) (b : Assignment N τ), Agree a b →
    ∀ (s : L.S) (y : N.D s), ∃ x : M.D s, Agree (push M a x) (push N b y) := by
  intro L M N V τ κ hk hs hv a b hab s y
  obtain ⟨x,hx⟩ := forth κ hk hs hv b a (fun p => (hab p).symm) s y
  exact ⟨x,fun p => (hx p).symm⟩


private lemma evalCastVar (D : Model L) (c : Assignment D τ) (i : V) {s : L.S} (hs : τ i = s) (x : D.D s) :
          eval D (env D c (Γ := []) (fun k => Fin.elim0 k))
            (hs ▸ (Term.var (τ := context (L := L) τ []) (Sum.inl i) : Term L (context (L := L) τ []) (τ i)) :
              Term L (context (L := L) τ []) s) = x ↔
            (⟨_,c i⟩ : Element D) = ⟨s,x⟩ := by
        subst s
        exact ⟨fun hx => congrArg (Sigma.mk (τ i)) hx,
          fun hx => eq_of_heq (Sigma.mk.inj hx).2⟩

/-- An indexed correspondence preserving formulas is functional and
injective on tagged elements, even if its enumeration has repetitions. -/
lemma Agree.eq_iff {a : Assignment M τ} {b : Assignment N τ} (h : Agree a b) (i j : V) :
    (⟨_,a i⟩ : Element M) = ⟨_,a j⟩ ↔ (⟨_,b i⟩ : Element N) = ⟨_,b j⟩ := by
  by_cases e : τ i = τ j
  · let t : Term L (context (L := L) τ []) (τ j) :=
      e ▸ (Term.var (τ := context (L := L) τ []) (Sum.inl i) : Term L (context (L := L) τ []) (τ i))
    let p : Formula L τ := .eq t (Term.var (τ := context (L := L) τ []) (Sum.inl j))
    exact (evalCastVar M a i e (a j)).symm.trans ((h p).trans (evalCastVar N b i e (b j)))
  · exact iff_of_false (fun he => e (Sigma.mk.inj he).1) (fun he => e (Sigma.mk.inj he).1)

lemma Elementary.injective {f : Map M N} (h : Elementary f) (s : L.S) :
    Function.Injective (f s) := by
  intro x y he
  have e := (Agree.eq_iff h ⟨s,x⟩ ⟨s,y⟩).mpr (congrArg (Sigma.mk s) he)
  exact eq_of_heq (Sigma.mk.inj e).2

end JointFoundations.FND03.Sorted
