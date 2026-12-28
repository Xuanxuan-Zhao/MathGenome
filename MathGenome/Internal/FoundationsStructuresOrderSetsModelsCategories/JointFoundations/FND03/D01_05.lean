import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SuperCount
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SimpleLaws
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.StableSimple
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DivTree
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set Order
universe u v
namespace JointFoundations.FND03
namespace Spectrum
open private coherent from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LongExtract
open private typeEq ofTypeEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
open BF Witness Relative Kim Filter
variable {L : Language.{u,v}} {T : L.Theory} {M N : Type (max u v)}
  [L.Structure M] [Nonempty M] [L.Structure N] [Nonempty N]
  {κ μ : Cardinal.{max u v}} {A B : Set M} {m n : ℕ} {γ : Type} [Finite γ]

/-- Use stability itself to bound the colors, after enumerating each finite block. -/
private lemma extract (hm : IsAmbient T M κ) (st : StabilityCardinal T μ)
    (hl : extractionLength μ ≤ κ) (ha : A.Finite) (s : κ.ord.ToType → γ → M) :
    ∃ r : ℕ → γ → M, IsIndiscernibleOver L A r ∧
      ∀ n, ∃ x : Fin n → κ.ord.ToType, StrictMono x ∧ ∀ y : Fin n → ℕ, StrictMono y →
        (namedTheory L A).typeOf (subtuple r y) =
          (namedTheory L A).typeOf (subtuple s x) := by
  classical
  have ht : tau L ≤ μ := by simpa using st.1
  have inf := (show ℵ₀ ≤ tau L from le_max_right _ _).trans ht
  let := ha.fintype
  have : M ⊨ T := hm.2.1
  let := Fintype.ofFinite γ
  let d (n : ℕ) := Fintype.card (Fin n × γ)
  let e (n : ℕ) : (Fin n × γ) ≃ Fin (d n) := Fintype.equivFin _
  have hc (n : ℕ) : #(TypesOver L A (d n)) ≤ μ := by
    simpa using! st.finiteArity hm.1 (Theory.ModelType.of T M) A
      (by simpa using (mk_le_aleph0 (α := ↥A)).trans inf) (d n)
  let f (n : ℕ) (x : {x : Fin n → κ.ord.ToType // StrictMono x}) : TypesOver L A (d n) :=
    (namedTheory L A).typeOf (subtuple s x.val ∘ (e n).symm)
  obtain ⟨a,h⟩ := coherent inf (by simpa using hl) hc f
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let t (i : ℕ) (p : ℕ × γ) := s (a i p.1) p.2
  obtain ⟨q,hq⟩ := ultralimit_type L[[A]] U t
  obtain ⟨b,hb⟩ := hm.2.2.2.1.realizeSmallTuple (mk_le_aleph0.trans_lt hm.2.2.1)
    (DR.countSmall hm.2.2.1) q
  let r := Function.curry b
  suffices H : ∀ n, ∃ x : Fin n → κ.ord.ToType, StrictMono x ∧ ∀ y : Fin n → ℕ, StrictMono y →
        (namedTheory L A).typeOf (subtuple r y) =
          (namedTheory L A).typeOf (subtuple s x) by
    refine ⟨r,?_,H⟩
    intro n y z hy hz
    obtain ⟨_,_,he⟩ := H n
    exact (he y hy).trans (he z hz).symm
  intro n
  obtain ⟨x,hx,hy⟩ := h n
  refine ⟨x,hx,fun y iy => SetLike.ext fun σ => ?_⟩
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  let g (p : Fin n × γ) := (y p.1,p.2)
  have lim := hq (Formula.equivSentence (φ.relabel g))
  rw [← hb] at lim
  simp only [Theory.CompleteType.formula_mem_typeOf,Formula.realize_relabel] at lim ⊢
  refine lim.trans ((eventually_congr ?_).trans eventually_const)
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [hy y iy] with i hi
  obtain ⟨hi,he⟩ := hi
  have test := congrArg (fun p : TypesOver L A (d n) =>
    Formula.equivSentence (φ.relabel (e n)) ∈ p) he
  simpa only [f,Theory.CompleteType.formula_mem_typeOf,Formula.realize_relabel,
    Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using! Iff.of_eq test

private lemma successive (hm : IsAmbient T M κ) (simple : SimpleTheory T)
    (ha : #A < κ) (b : γ → M) :
    ∃ s : κ.ord.ToType → γ → M, ∀ i,
      (namedTheory L A).typeOf (s i) = (namedTheory L A).typeOf b ∧
      IndependentOver L κ A (s i) (⋃ j < i, range (s j)) := by
  let I := κ.ord.ToType
  have start : IndependentOver L κ A b ∅ := by
    apply independent_iff_nonforking.mpr
    rw [union_empty]
    exact extensionBase hm simple _
  have step (i : I) (g : ∀ j : I, j < i → γ → M) :
      ∃ x : γ → M, (namedTheory L A).typeOf x = (namedTheory L A).typeOf b ∧
        IndependentOver L κ A x (⋃ j, ⋃ hj : j < i, range (g j hj)) := by
    let D := ⋃ j, ⋃ hj : j < i, range (g j hj)
    let f : ↥(Iio i) × γ → M := fun p => g p.1.val p.1.property p.2
    have sub : D ⊆ range f := by
      intro x hx
      obtain ⟨j,hj,k,rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨(⟨j,hj⟩,k),rfl⟩
    have hd : #D < κ := by
      apply (mk_le_mk_of_subset sub).trans_lt
      have hi : #(↥(Iio i)) < κ := by simpa [I] using mk_Iio_lt i (by simp [I])
      simpa [Below] using (prodSmall hm hi (small hm γ)).rng f
    obtain ⟨x,hx,h⟩ := independent_extension (C := D) hm.2.2.2.1
      (by rw [empty_union]; exact (mk_union_le _ _).trans_lt (add_lt_of_lt hm.2.2.1.le ha hd))
      (small hm _) start
    rw [union_empty] at hx
    rw [empty_union] at h
    exact ⟨x,hx,h⟩
  choose f hf using step
  let s := (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).fix f
  refine ⟨s,fun i => ?_⟩
  have eq : s i = f i (fun j _ => s j) := WellFounded.fix_eq _ _ _
  rw [eq]
  exact hf i (fun j _ => s j)

private lemma sequence (hm : IsAmbient T M κ) (st : StabilityCardinal T μ)
    (hl : extractionLength μ ≤ κ) (simple : SimpleTheory T)
    (ha : A.Finite) (b : γ → M) :
    ∃ s : ℕ → γ → M, s 0 = b ∧ IsIndiscernibleOver L A s ∧
      ∀ (n : ℕ) (j : Fin n → γ), IsMorleySequence L κ A (fun i => s i ∘ j) := by
  let := ha.fintype
  have sm : #A < κ := mk_le_aleph0.trans_lt hm.2.2.1
  obtain ⟨t,ht⟩ := successive hm simple sm b
  obtain ⟨r,ir,hr⟩ := extract hm st hl ha t
  obtain ⟨x,_,hx⟩ := hr 1
  obtain ⟨e,fix,he⟩ := move hm sm (small hm _) (hx _ (one 0))
  have h0 := (byAuto e fix (show ⇑e ∘ r 0 = t (x 0) from funext fun j =>
    congrFun he (0,j))).trans (ht (x 0)).1
  obtain ⟨f,hf,ef⟩ := move hm sm (small hm _) h0
  let s := fun i => ⇑f ∘ r i
  have si : IsIndiscernibleOver L A s := by
    intro n y z hy hz
    exact (byAuto f hf (x := subtuple r y) rfl).symm.trans
      ((ir n y z hy hz).trans (byAuto f hf (x := subtuple r z) rfl))
  have proj (n : ℕ) (j : Fin n → γ) : IsIndiscernibleOver L A (fun i => s i ∘ j) := by
    intro l a c ha hc
    apply typeEq
    intro φ
    have test := ofTypeEq (si l a c ha hc) (φ.relabel (Prod.map id j))
    rw [Formula.realize_relabel,Formula.realize_relabel] at test
    exact test
  refine ⟨s,ef,si,fun n j => ⟨proj n j,fun i => ?_⟩⟩
  obtain ⟨z,hz,hz'⟩ := hr (i+1)
  let y : Fin (i+1) → ℕ := Fin.val
  have eqs : (namedTheory L A).typeOf (subtuple t z) = (namedTheory L A).typeOf (subtuple s y) :=
    (hz' y Fin.val_strictMono).symm.trans (byAuto f hf rfl)
  obtain ⟨g,hg,eg⟩ := move hm sm (small hm _) eqs
  have ge (l : Fin (i+1)) : ⇑g ∘ t (z l) = s l.val := funext fun k => congrFun eg (l,k)
  have ih := (independent_map g).mp (ht (z (Fin.last i))).2
  rw [show g '' A = A from (image_congr hg).trans (image_id A),ge] at ih
  rintro ⟨d,ψ,c,hc,hd⟩
  suffices ind : IndependentOver L κ A (s i ∘ j) (⋃ l < i, range (s l ∘ j)) from
    independent_iff_nonforking.mp ind ⟨d,ψ,c,hc,1,fun _ => d,fun _ => ψ,
      fun _ => Subtype.val ∘ c,fun _ => hd,fun _ h => ⟨0,h⟩⟩
  refine independent_mono ih ?_ j
  intro m hm'
  obtain ⟨l,hl,k,rfl⟩ := mem_iUnion₂.mp hm'
  let q : Fin (i+1) := ⟨l,by omega⟩
  exact ⟨_,mem_iUnion₂.mpr ⟨z q,hz (show q < Fin.last i from hl),mem_range_self (j k)⟩,
    congrFun (ge q) (j k)⟩

omit [Nonempty M] [Nonempty N] in
/-- Finite disjunctive entailment is elementary in the joint parameter tuple. -/
private lemma cover {δ : Type*} {x : δ → M} {y : δ → N} (h : Match L x y)
    (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → δ)
    {d : ℕ} {l : Fin d → ℕ} (ψ : ∀ i, L.Formula (Fin m ⊕ Fin (l i)))
    (c : ∀ i, Fin (l i) → δ)
    (cov : ∀ a : Fin m → M, φ.Realize (Sum.elim a (x ∘ b)) →
      ∃ i, (ψ i).Realize (Sum.elim a (x ∘ c i))) :
    ∀ a : Fin m → N, φ.Realize (Sum.elim a (y ∘ b)) →
      ∃ i, (ψ i).Realize (Sum.elim a (y ∘ c i)) := by
  classical
  let form {r : ℕ} (θ : L.Formula (Fin m ⊕ Fin r)) (p : Fin r → δ) :=
    θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ p) : _ → δ ⊕ Fin m)
  have test {X : Type (max u v)} [L.Structure X] (z : δ → X) (a : Fin m → X)
      {r : ℕ} (θ : L.Formula (Fin m ⊕ Fin r)) (p : Fin r → δ) :
      (form θ p).Realize (Sum.elim z a) ↔ θ.Realize (Sum.elim a (z ∘ p)) := by
    apply Formula.realize_relabel.trans
    exact iff_of_eq (congrArg θ.Realize (funext fun i => by cases i <;> rfl))
  have H := h (((form φ b).imp (Formula.iSup fun i => form (ψ i) (c i))).iAlls (Fin m))
  simp only [Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iSup,test] at H
  exact H.mp cov

private lemma pushDiv (e : M ↪ₑ[L] N) {ρ : Cardinal.{max u v}} (hk : κ ≤ ρ)
    {φ : L.Formula (Fin m ⊕ Fin n)} {b : Fin n → M} (h : DividesOver L κ A φ b) :
    DividesOver L ρ (e '' A) φ (e ∘ b) := by
  obtain ⟨I,o,inf,hi,s,i,ho,rfl,ir,k,pos,bad⟩ := h
  refine ⟨I,o,inf,hi.trans_le hk,fun j => e ∘ s j,i,ho,rfl,?_,k,pos,fun j hj => ?_⟩
  · intro d x y hx hy
    apply over.mpr
    choose f hf he using fun a : ↥(e '' A) => a.property
    let g : ↥(e '' A) → A := fun a => ⟨f a,hf a⟩
    let p := Sum.map g (id : Fin d × Fin n → _)
    have eq (z : Fin d → I) :
        Sum.elim (Subtype.val : ↥(e '' A) → N) (subtuple (fun j => e ∘ s j) z) =
          e ∘ (Sum.elim Subtype.val (subtuple s z) ∘ p) := by
      funext j
      cases j with
      | inl a => exact (he a).symm
      | inr => rfl
    intro ψ
    rw [eq,eq,e.map_formula,e.map_formula]
    exact (over.mp (ir d x y hx hy)).comp p ψ
  · exact DivTree.moveBad φ (subtuple s j) (e ∘ subtuple s j)
      (fun ψ => (e.map_formula ψ _).symm) (bad j hj)

/-- Bundle the disjunct parameters together before extraction. Each projection
is Morley over the finite base, so Kim's lemma applies simultaneously. -/
private lemma forkToDiv (hm : IsAmbient T M κ) (st : StabilityCardinal T μ)
    (hl : extractionLength μ ≤ κ) (hs : succ (tau L) < κ) (ha : A.Finite)
    {φ : L.Formula (Fin m ⊕ Fin n)} {b : Fin n → M} (h : ForksOver L κ A φ b) :
    DividesOver L κ A φ b := by
  classical
  obtain ⟨d,l,ψ,c,div,cov⟩ := h
  let γ := Fin n ⊕ (Σ i, Fin (l i))
  let a : γ → M := Sum.elim b (fun p => c p.1 p.2)
  let p (i : Fin d) (j : Fin (l i)) : γ := .inr ⟨i,j⟩
  let q : Fin n → γ := Sum.inl
  have simple := stableSimple (T := T) ⟨μ,st⟩
  obtain ⟨s,h0,ir,mor⟩ := sequence hm st hl simple ha a
  let := ha.fintype
  have bad (i : Fin d) := kimLemma hm hs simple A (mk_le_aleph0.trans_lt hm.2.2.1)
    (ψ i) _ (mor _ (p i)) (by rw [h0]; exact div i)
  choose k _ fail using bad
  obtain ⟨r,pos,pig⟩ := Simple.finitePigeonhole k
  refine ⟨ULift.{max u v} ℕ,inferInstance,inferInstance,by simpa using hm.2.2.1,
    fun j => s j.down ∘ q,⟨0⟩,fun i => Nat.zero_le i.down,by simp only [h0]; rfl,?_,r,pos,?_⟩
  · intro t x y hx hy
    exact (mor _ q).1 t (ULift.down ∘ x) (ULift.down ∘ y)
      (fun _ _ h => hx h) (fun _ _ h => hy h)
  rintro j hj ⟨z,hz⟩
  let y := ULift.down ∘ j
  have step (t : Fin r) : ∃ i, (ψ i).Realize (Sum.elim z (s (y t) ∘ p i)) :=
    cover (raw ((congrArg (fun x => (namedTheory L A).typeOf x) h0.symm).trans
      (single ir 0 (y t)))) φ q ψ p cov z (hz t)
  choose f hf using step
  obtain ⟨i,g,inj,eq⟩ := pig f
  refine fail i (y ∘ g) ((ULift.down_injective.comp hj).comp inj) ⟨z,fun t => ?_⟩
  have h := hf (g t)
  rw [eq t] at h
  exact h

private lemma impossible (hm : IsAmbient T M κ)
    (event : ∀ ν ≥ μ, StabilityCardinal T ν) (C : DivTree.Chain L M m) : False := by
  obtain ⟨ν,hν,hc,hp⟩ := largeBranching μ
  let J := ν.ord.ToType
  have hj : #J = ν := by simp [J]
  rw [← hj] at hν hc hp
  obtain ⟨X,S,ne,D,t,hD,_,_,many,_⟩ := dividingTree C J hc hp
  have : X ⊨ T := ((t.copy []).theory_model_iff T).mp hm.2.1
  apply many.not_ge
  simpa using! (event _ hν.le).finiteArity hm.1 (Theory.ModelType.of T X) D
    (by simpa using hD) m

/-- Build the chain in the enlarged model, keeping the finite subsets indexed
by their preimages so that the original forking hypothesis remains applicable. -/
private lemma chain (e : M ↪ₑ[L] N) {ρ : Cardinal.{max u v}}
    (hm : IsAmbient T N ρ) (event : ∀ ν ≥ μ, StabilityCardinal T ν)
    (hk : κ ≤ ρ) (hl : extractionLength μ ≤ ρ) (hs : succ (tau L) < ρ)
    (a : Fin m → M)
    (fork : ∀ A : Set M, A ⊆ B → A.Finite →
      TypeForksOver L κ A ((namedTheory L B).typeOf a)) : False := by
  classical
  let S := {A : Set M // A ⊆ B ∧ A.Finite}
  have step (A : S) : ∃ d, ∃ φ : L.Formula (Fin m ⊕ Fin d), ∃ b : Fin d → M,
      (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim (e ∘ a) (e ∘ b)) ∧
      DividesOver L ρ (e '' A.val) φ (e ∘ b) := by
    obtain ⟨d,φ,b,hb,hr,l,r,ψ,c,div,cov⟩ := forks_typeOf_iff.mp
      (fork A.val A.property.1 A.property.2)
    refine ⟨d,φ,b,hb,?_,forkToDiv hm (event _ le_rfl) hl hs (A.property.2.image e)
      ⟨l,r,ψ,fun i => e ∘ c i,fun i => pushDiv e hk (div i),?_⟩⟩
    · rw [show Sum.elim (e ∘ a) (e ∘ b) = e ∘ Sum.elim a b by funext j; cases j <;> rfl]
      exact (e.map_formula _ _).mpr hr
    · have test : Match L (id : M → M) e := fun θ => (e.map_formula θ id).symm
      exact cover test φ b ψ c cov
  choose d φ b hb using step
  let add (A : S) : S :=
    ⟨A.val ∪ range (b A), union_subset A.property.1 (range_subset_iff.mpr (hb A).1),
      A.property.2.union (finite_range _)⟩
  let F : ℕ → S := Nat.rec ⟨∅,empty_subset _,finite_empty⟩ (fun _ A => add A)
  have witness (i : ℕ) : ∃ k : ℕ, 0 < k ∧
      ∃ (I : Type (max u v)) (_ : LinearOrder I) (_ : Infinite I)
        (s : I → Fin (d (F i)) → N) (j : I), (∀ l, j ≤ l) ∧ s j = e ∘ b (F i) ∧
        IsIndiscernibleOver L (e '' (F i).val) s ∧
        ∀ g : Fin k → I, Function.Injective g →
          ¬ ∃ x : Fin m → N, ∀ r, (φ (F i)).Realize (Sum.elim x (s (g r))) := by
    obtain ⟨I,o,inf,_,s,j,hj,eq,ir,k,pos,bad⟩ := (hb (F i)).2.2
    exact ⟨k,pos,I,o,inf,s,j,hj,eq,ir,bad⟩
  choose k hk' using witness
  exact impossible hm event (m := m) {
    F := fun i => e '' (F i).val
    finite := fun i => (F i).property.2.image e
    mono := monotone_nat_of_le_succ (fun _ => image_mono subset_union_left)
    d := fun i => d (F i)
    φ := fun i => φ (F i)
    b := fun i => e ∘ b (F i)
    mem := fun i j => ⟨_,Or.inr ⟨j,rfl⟩,rfl⟩
    consistent := fun _ => ⟨e ∘ a,fun i _ => (hb (F i)).2.1⟩
    k := k
    pos := fun i => (hk' i).1
    witness := fun i => (hk' i).2 }

private lemma ofEventual (ht : CompleteWithInfiniteModel T)
    (event : ∀ ν ≥ μ, StabilityCardinal T ν) : Superstable T := by
  refine ⟨⟨μ,event _ le_rfl⟩,?_⟩
  intro M S ne κ hm B hB m p
  obtain ⟨a,rfl⟩ := hm.2.2.2.1.realizeSmallTuple hB (small hm _) p
  by_contra h
  let ρ := max κ (max (extractionLength μ) (succ (succ (tau L))))
  have hk : κ ≤ ρ := le_max_left _ _
  have hi := hm.2.2.1.trans_le hk
  obtain ⟨N,SN,nn,⟨e⟩,sat,hom⟩ := ambientExtension L M ρ hi.le
  have amb : IsAmbient T N ρ := ⟨ht,(e.theory_model_iff T).mp hm.2.1,hi,sat,
    fun D hD f hf => hom D f hf (by simpa using hD)⟩
  exact chain (B := B) e amb event hk ((le_max_left _ _).trans (le_max_right _ _))
    ((lt_succ _).trans_le ((le_max_right _ _).trans (le_max_right _ _))) a
    (fun A sub fin => Classical.byContradiction fun nf => h ⟨A,sub,fin,nf⟩)

end Spectrum

theorem superstabilitySpectrum {L : Language.{u,v}} {T : L.Theory}
    (ht : CompleteWithInfiniteModel T) :
    (Superstable T ↔ ∃ μ : Cardinal.{max u v}, ∀ ν ≥ μ, StabilityCardinal T ν) ∧
    (Superstable T → ∀ (M : Theory.ModelType.{u,v,max u v} T) (B : Set M) (n : ℕ),
      #(TypesOver L B n) ≤ #B + 2 ^ tau L) := by
  refine ⟨⟨?_,fun ⟨_,h⟩ => Spectrum.ofEventual ht h⟩,superstableTypeBound ht⟩
  intro hs
  refine ⟨2 ^ tau L,fun ν hν => ?_⟩
  have htν := (cantor (tau L)).le.trans hν
  refine ⟨lift_le.mpr htν,fun M B hB => ?_⟩
  rw [lift_id] at hB ⊢
  exact (superstableTypeBound ht hs M B 1).trans
    (add_le_of_le ((le_max_right _ _).trans htν) hB hν)

end JointFoundations.FND03
