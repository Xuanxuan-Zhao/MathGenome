import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.OExchange
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SatExt
open FirstOrder FirstOrder.Language Cardinal Set Filter Topology
universe u v w z t
namespace JointFoundations.FND03
namespace Dimension
open Unary
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
  {A : Set M} {n d : ℕ} {κ : Cardinal.{z}}
set_option linter.unusedSectionVars false

theorem closureExchange [Nonempty M] (o : OMinimal L M) :
    (∀ A : Set M, acl L A = dcl L A) ∧ IsPregeometryOn univ (dcl L (M := M)) := by
  have := o.1.1
  exact ⟨acl_eq_dcl o,dclGeometry o⟩

variable [TopologicalSpace M] [OrderTopology M] [Nonempty M]

lemma small (h : Large L A κ) {S : Set M} (hs : S.Finite) :
    lift.{z} #↥(S ∪ A) < lift.{w} κ := by
  have b : lift.{max u v} #↥(S ∪ A) ≤ threshold L A := by
    refine (lift_le.mpr (mk_union_le S A)).trans ?_
    rw [lift_add]
    have ht : ℵ₀ ≤ threshold L A := le_max_of_le_right (le_max_left _ _)
    calc
      _ ≤ threshold L A + threshold L A := add_le_add
        ((lift_le.mpr hs.countable.le_aleph0).trans (by simpa using ht)) (le_max_left _ _)
      _ = _ := by rw [add_eq_max ht,max_self]
  have r := (lift_le.{z}.mpr b).trans_lt h
  apply lift_lt.{_,max u v}.mp
  simpa only [lift_lift, lift_umax] using r

/-- Realize a cluster point of types from the right of a. Every definable
singleton is eventually avoided, so no bound on the size of its closure is needed. -/
lemma fresh (o : OMinimal L M) (h : Large L A κ) (sat : IsSaturated L M κ)
    {S : Set M} (hs : S.Finite) {a b : M} (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∉ dcl L (S ∪ A) := by
  have := o.1.2.1
  have := o.1.2.2.2.1
  let B := insert a (insert b S) ∪ A
  let T := namedTheory L B
  let f : M → TypesOver L B 1 := fun x => T.typeOf (fun _ => x)
  obtain ⟨p,hp⟩ := exists_clusterPt_of_compactSpace (map f (𝓝[>] a))
  obtain ⟨y,rfl⟩ := sat.2 B (small h ((hs.insert b).insert a)) p
  have ev (U : Set M) (hu : B.Definable₁ L U) (he : U ∈ 𝓝[>] a) : y 0 ∈ U := by
    obtain ⟨φ,hφ⟩ := hu
    have eq (v : Fin 1 → M) : v 0 ∈ U ↔ T.typeOf v ∈ T.typesWith (Formula.equivSentence φ) :=
      (Set.ext_iff.mp hφ v).trans Theory.CompleteType.formula_mem_typeOf.symm
    apply (eq y).mpr
    by_contra hn
    have h1 := (CompleteType.isClosed_typesWith (T := T) (Formula.equivSentence φ)).isOpen_compl.mem_nhds hn
    have h2 : T.typesWith (Formula.equivSentence φ) ∈ map f (𝓝[>] a) :=
      mem_map.mpr (mem_of_superset he (fun x hx => (eq (fun _ => x)).mp hx))
    obtain ⟨q,hq,hq'⟩ := hp.nonempty_of_mem (inter_mem_inf h1 h2)
    exact hq hq'
  refine ⟨y 0,ev _ ?_ (Ioo_mem_nhdsGT hab),?_⟩
  · have ha := L.definableFun_const (Fin 1) (show a ∈ B by simp [B])
    have hb := L.definableFun_const (Fin 1) (show b ∈ B by simp [B])
    have pr : B.DefinableFun L (fun v : Fin 1 → M => v 0) := .proj L
    exact Definable.inter ((ltF (A := B) o (0 : Fin 2) 1 : B.Definable L
      {v : Fin 2 → M | v 0 < v 1}).preimage_map
        (F := fun v : Fin 1 → M => ![a,v 0]) (by intro i; fin_cases i; exact ha; exact pr))
      ((ltF (A := B) o (0 : Fin 2) 1 : B.Definable L {v : Fin 2 → M | v 0 < v 1}).preimage_map
        (F := fun v : Fin 1 → M => ![v 0,b]) (by intro i; fin_cases i; exact pr; exact hb))
  · intro hy
    have hd : B.Definable₁ L {y 0} := Definable.mono hy (by unfold B; grind)
    apply ev {y 0}ᶜ (Definable.compl hd) _ rfl
    rcases lt_or_ge a (y 0) with hl|hl
    · exact mem_of_superset (Ioo_mem_nhdsGT hl) (fun x hx => hx.2.ne)
    exact mem_of_superset self_mem_nhdsWithin (fun x hx => (hl.trans_lt hx).ne')

lemma boxIndependent (o : OMinimal L M) (h : Large L A κ) (sat : IsSaturated L M κ)
    (a b : Power M d) (hab : ∀ j, a j < b j) :
    ∃ y : Power M d, (∀ j, a j < y j ∧ y j < b j) ∧
      ClIndependent (fun X => dcl L (X ∪ A)) (range y) ∧ (range y).ncard = d := by
  induction d with
  | zero =>
    refine ⟨a,fun i => Fin.elim0 i,?_,?_⟩
    · simp [ClIndependent]
    simp
  | succ d ih =>
    obtain ⟨y,hy,hi,hc⟩ := ih (baseTuple a) (baseTuple b) (fun i => hab i.castSucc)
    obtain ⟨x,hx,hn⟩ := fresh o h sat (finite_range y) (hab (Fin.last d))
    have g := dclGeometry o
    have ne : x ∉ range y := fun hm => hn (g.extensive (subset_univ _) (Or.inl hm))
    refine ⟨Fin.snoc y x,?_,?_⟩
    · intro j
      cases j using Fin.lastCases with
      | last => simpa using hx
      | cast i => simpa [baseTuple] using hy i
    rw [Fin.range_snoc,ncard_insert_of_notMem ne,hc]
    refine ⟨?_,rfl⟩
    intro z hz hm
    rcases hz with rfl|hz
    · exact hn (g.mono (by grind) (subset_univ _) hm)
    have hz' := g.exchange (X := (range y \ {z}) ∪ A) (y := x)
      (subset_univ _) trivial trivial (g.mono (by grind) (subset_univ _) hm) (hi z hz)
    exact hn (g.mono (by grind) (subset_univ _) hz')

lemma compare (o : OMinimal L M) {I B : Set M}
    (hi : ClIndependent (fun X => dcl L (X ∪ A)) I) (hb : B.Finite)
    (hs : I ⊆ dcl L (B ∪ A)) : I.ncard ≤ B.ncard := by
  have g := (dclGeometry o).induced (subset_univ (univ : Set M)) (subset_univ A)
  have hc := g.finiteComparison (subset_univ I) (fun x hx hm => hi x hx hm.1)
    (subset_univ B) hb (fun x hx => ⟨hs hx,trivial⟩)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hc
  have := hb.to_subtype
  exact Nat.card_le_card_of_injective e e.injective

lemma aboveBox (o : OMinimal L M) (h : Large L A κ) (sat : IsSaturated L M κ)
    {X : Set (Power M n)} (hd : d ∈ projections X) :
    ∃ x ∈ X, d ≤ tupleRank L A x := by
  obtain ⟨i,_,a,b,hab,hp⟩ := hd
  obtain ⟨y,hy,hi,hc⟩ := boxIndependent o h sat a b hab
  obtain ⟨x,hx,rfl⟩ := hp y hy
  obtain ⟨⟨B,hB⟩,hr⟩ := tupleRank_spec o A x
  refine ⟨x,hx,?_⟩
  rw [(hr B hB).2,← hc]
  exact compare o hi ((finite_range x).subset hB.prop.1)
    ((range_comp_subset_range _ _).trans (hr B hB).1)

lemma boxOfOpen (o : OMinimal L M) {C : Set (Power M n)} (i : Fin d → Fin n)
    (ho : IsOpen ((fun x => x ∘ i) '' C)) (hne : C.Nonempty) : BoxProjection C i := by
  have := o.1.2.2.1
  have := o.1.2.2.2.1
  obtain ⟨x,hx⟩ := hne.image (fun x => x ∘ i)
  have h := ho.mem_nhds hx
  rw [nhds_pi] at h
  obtain ⟨_,_,t,ht,hs⟩ := Filter.mem_pi.mp h
  choose a b hab hsub using fun j => mem_nhds_iff_exists_Ioo_subset.mp (ht j)
  exact ⟨a,b,fun j => (hab j).1.trans (hab j).2,fun y hy => hs (fun j _ => hsub j (hy j))⟩

lemma cellBounds (o : OMinimal L M) {C : Set (Power M n)} {F : Set (Fin n)}
    (hc : Cell L A C F) :
    F.ncard ∈ projections C ∧ ∀ x ∈ C, tupleRank L A x ≤ F.ncard := by
  obtain ⟨hd,hn,_⟩ := cellTopology o hc
  obtain ⟨k,i,hi,rfl,_,ho,_,_,g,_,hg⟩ := cellProjection o hc
  rw [ncard_range_of_injective hi.injective,Nat.card_fin]
  refine ⟨⟨i,hi.injective,boxOfOpen o i ho hn⟩,?_⟩
  intro x hx
  let B := range (x ∘ i) ∪ A
  have sp : range x ⊆ dcl L B := by
    rintro _ ⟨j,rfl⟩
    have u : Form L B (fun v : Fin n → M => v ∈ C ∧ ∀ l, v (i l) = x (i l)) := by
      apply conjF (hd.mono subset_union_right)
      apply Cont.eachF
      intro l
      exact (DefinableFun.proj L).ofPred_eq_const (Or.inl ⟨l,rfl⟩ : x (i l) ∈ B)
    have eq : {v : Fin n → M | v ∈ C ∧ ∀ l, v (i l) = x (i l)} = {x} := by
      ext v
      exact ⟨fun hv => hg.1.injOn hv.1 hx (funext hv.2),by rintro rfl; exact ⟨hx,fun _ => rfl⟩⟩
    unfold Form at u
    rw [eq] at u
    have r := u.image_comp (fun _ : Fin 1 => j)
    change B.Definable L {v : Fin 1 → M | v 0 = x j}
    convert r using 1
    ext v
    rw [image_singleton,mem_singleton_iff]
    exact ⟨fun h => funext (fun l => by fin_cases l; exact h),fun h => congrFun h 0⟩
  obtain ⟨⟨I,hI⟩,hr⟩ := tupleRank_spec o A x
  rw [(hr I hI).2]
  refine (compare o hI.prop.2 (finite_range (x ∘ i)) (hI.prop.1.trans sp)).trans ?_
  simpa only [Nat.card_fin,Nat.card_coe_set_eq] using (Nat.card_le_card_of_surjective _
    (Set.rangeFactorization_surjective (f := x ∘ i)))

variable {X : Set (Power M n)} {P : Set (Set (Power M n))}

lemma decompose (o : OMinimal L M) (hd : A.Definable L X) :
    (∃ P, Cylindrical L A P ∧ Compatible P X) ∧ ∃ Q, Partition L A X Q := by
  obtain ⟨P,hp,h,_⟩ := cellDecomposition o A n {X} ∅ (finite_singleton _) finite_empty
    (by rintro _ rfl; exact hd) (by simp)
  have hx := h X rfl
  refine ⟨⟨P,hp,hx⟩,?_⟩
  obtain ⟨Q,hq,e⟩ := hx
  obtain ⟨hf,_,hdj,hc⟩ := Cont.part hp
  exact ⟨Q,hf.subset hq,e.symm,fun _ h1 _ h2 => hdj (hq h1) (hq h2),fun C hC => hc C (hq hC)⟩

lemma countSub (o : OMinimal L M) (hp : Partition L A X P) :
    counts L A P ⊆ projections X := by
  rintro _ ⟨C,hc,F,hF,rfl⟩
  obtain ⟨i,hi,a,b,hab,h⟩ := (cellBounds o hF).1
  refine ⟨i,hi,a,b,hab,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := h y hy
  exact ⟨x,hp.2.1 ▸ mem_sUnion.mpr ⟨C,hc,hx⟩,rfl⟩

lemma rankBound (o : OMinimal L M) (hp : Partition L A X P) {x} (hx : x ∈ X) :
    ∃ k ∈ counts L A P, tupleRank L A x ≤ k := by
  rw [← hp.2.1] at hx
  obtain ⟨C,hc,hx⟩ := mem_sUnion.mp hx
  obtain ⟨F,hF⟩ := hp.2.2.2 C hc
  exact ⟨_,⟨C,hc,F,hF,rfl⟩,(cellBounds o hF).2 x hx⟩

theorem saturatedDimension {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] [Nonempty M] (o : OMinimal L M)
    {A : Set M} {n : ℕ} {X : Set (Power M n)} (hd : A.Definable L X) (hn : X.Nonempty)
    {κ : Cardinal.{z}} (h : Large L A κ) (sat : IsSaturated L M κ) :
    ∃ k, Geometric L A X k ∧ IsGreatest (tupleRank L A '' X) k := by
  obtain ⟨hc,P,hp⟩ := decompose o hd
  have bd : BddAbove (projections X) := by
    refine ⟨n,?_⟩
    rintro k ⟨i,hi,_⟩
    simpa using Fintype.card_le_of_injective i hi
  obtain ⟨z,hz⟩ := hn
  obtain ⟨d,hD,_⟩ := rankBound o hp hz
  have mx : IsGreatest (projections X) (sSup (projections X)) :=
    ⟨Nat.sSup_mem ⟨d,countSub o hp hD⟩ bd,fun _ h' => le_csSup bd h'⟩
  obtain ⟨x,hx,hk⟩ := aboveBox o h sat mx.1
  have upper (y) (hy : y ∈ X) : tupleRank L A y ≤ sSup (projections X) := by
    obtain ⟨j,hj,r⟩ := rankBound o hp hy
    exact r.trans (mx.2 (countSub o hp hj))
  refine ⟨_,⟨mx,hc,?_⟩,⟨⟨x,hx,le_antisymm (upper x hx) hk⟩,?_⟩⟩
  · intro Q hq
    obtain ⟨j,hj,r⟩ := rankBound o hq hx
    have eq := le_antisymm (mx.2 (countSub o hq hj)) (hk.trans r)
    exact ⟨eq ▸ hj,fun _ h' => mx.2 (countSub o hq h')⟩
  rintro _ ⟨y,hy,rfl⟩
  exact upper y hy

section Transfer
variable {N : Type t} [L.Structure N] {e : M ↪ₑ[L] N}
  {ι β : Type}

/-- The set upstairs is definable over the embedded parameters and restricts
to the given set downstairs. Elementarity makes this extension unique. -/
def Trace (e : M ↪ₑ[L] N) (A : Set M) (C : Set (ι → M)) (D : Set (ι → N)) :=
  (e '' A).Definable L D ∧ ∀ x, e ∘ x ∈ D ↔ x ∈ C

lemma extend (e : M ↪ₑ[L] N) {C : Set (ι → M)} (hc : A.Definable L C) :
    ∃ D, Trace e A C D := by
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp hc
  let j : A → ↥(e '' A) := fun a => ⟨_,mem_image_of_mem e a.property⟩
  let ψ := φ.relabel (Sum.map j (id : ι → ι))
  refine ⟨_,definable_iff_exists_formula_sum.mpr ⟨ψ,rfl⟩,fun x => ?_⟩
  simp only [mem_ofPred_eq,ψ,Formula.realize_relabel]
  have eq : Sum.elim (Subtype.val : ↥(e '' A) → N) (e ∘ x) ∘ Sum.map j id =
      e ∘ Sum.elim (Subtype.val : A → M) x := by funext i; cases i <;> rfl
  rw [eq,e.map_formula]

lemma witness [Finite β] {Q : Set (β → N)} (hd : (range e).Definable L Q)
    (hne : Q.Nonempty) : ∃ y : β → M, e ∘ y ∈ Q := by
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp hd
  let p : range e → M := fun x => x.property.choose
  have eq : e ∘ p = (Subtype.val : range e → N) := funext fun x => x.property.choose_spec
  obtain ⟨y,hy⟩ := Formula.realize_iExs.mp ((e.map_formula (φ.iExs β) p).mp
    (by rw [eq]; exact Formula.realize_iExs.mpr hne))
  refine ⟨y,?_⟩
  have he := (e.map_formula φ _).mpr hy
  have r : e ∘ Sum.elim p y = Sum.elim (Subtype.val : range e → N) (e ∘ y) := by
    funext i
    cases i with
    | inl a => exact congrFun eq a
    | inr => rfl
  rw [r] at he
  exact he

/-- For quantifier induction we allow all parameters from the old model.
The witness lemma ensures that existential quantification commutes with restriction. -/
def Rel (e : M ↪ₑ[L] N) (P : (ι → M) → Prop) (Q : (ι → N) → Prop) :=
  Form L (range e) Q ∧ ∀ x, Q (e ∘ x) ↔ P x

variable {P₁ P₂ : (ι → M) → Prop} {Q₁ Q₂ : (ι → N) → Prop}

lemma Trace.rel {C : Set (β → M)} {D : Set (β → N)} (h : Trace e A C D) (i : β → ι) :
    Rel e (fun v => v ∘ i ∈ C) (fun v => v ∘ i ∈ D) :=
  ⟨(h.1.mono (image_subset_range _ _)).preimage_comp i,fun x => h.2 (x ∘ i)⟩

lemma Rel.neg (h : Rel e P₁ Q₁) : Rel e (fun v => ¬ P₁ v) (fun v => ¬ Q₁ v) :=
  ⟨negF h.1,fun x => not_congr (h.2 x)⟩
lemma both (h : Rel e P₁ Q₁) (k : Rel e P₂ Q₂) :
    Rel e (fun v => P₁ v ∧ P₂ v) (fun v => Q₁ v ∧ Q₂ v) :=
  ⟨conjF h.1 k.1,fun x => and_congr (h.2 x) (k.2 x)⟩
lemma impliesR (h : Rel e P₁ Q₁) (k : Rel e P₂ Q₂) :
    Rel e (fun v => P₁ v → P₂ v) (fun v => Q₁ v → Q₂ v) :=
  ⟨impF h.1 k.1,fun x => imp_congr (h.2 x) (k.2 x)⟩

lemma allR [Finite ι] (h : Rel e P₁ Q₁) : (∀ x, P₁ x) ↔ ∀ y, Q₁ y := by
  refine ⟨fun hp y => ?_,fun hq x => (h.2 x).mp (hq _)⟩
  by_contra hn
  obtain ⟨x,hx⟩ := witness h.neg.1 ⟨y,hn⟩
  exact hx ((h.2 x).mpr (hp x))

lemma someR [Finite ι] [Finite β] {P : (ι → M) → (β → M) → Prop}
    {Q : (ι → N) → (β → N) → Prop}
    (h : Rel e (fun v : ι ⊕ β → M => P (v ∘ Sum.inl) (v ∘ Sum.inr))
      (fun v => Q (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Rel e (fun v => ∃ x, P v x) (fun v => ∃ x, Q v x) := by
  refine ⟨Definable.exists_of_finite h.1,fun v => ?_⟩
  have hd : (range e).Definable L {y | Q (e ∘ v) y} := by
    apply Definable.preimage_map (F := fun y => Sum.elim (e ∘ v) y) _ h.1
    rintro (i|i)
    · exact L.definableFun_const β (mem_range_self (v i))
    exact DefinableFun.proj L
  constructor
  · intro he
    obtain ⟨x,hx⟩ := witness hd he
    exact ⟨x,(h.2 (Sum.elim v x)).mp hx⟩
  rintro ⟨x,hx⟩
  exact ⟨_,(h.2 (Sum.elim v x)).mpr hx⟩

lemma everyR [Finite ι] [Finite β] {P : (ι → M) → (β → M) → Prop}
    {Q : (ι → N) → (β → N) → Prop}
    (h : Rel e (fun v : ι ⊕ β → M => P (v ∘ Sum.inl) (v ∘ Sum.inr))
      (fun v => Q (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Rel e (fun v => ∀ x, P v x) (fun v => ∀ x, Q v x) := by
  simpa only [not_exists,not_not] using
    (someR (P := fun v x => ¬ P v x) (Q := fun v x => ¬ Q v x) h.neg).neg

lemma eachR {P : (ι → M) → Fin d → Prop} {Q : (ι → N) → Fin d → Prop}
    (h : ∀ j, Rel e (fun v => P v j) (fun v => Q v j)) :
    Rel e (fun v => ∀ j, P v j) (fun v => ∀ j, Q v j) :=
  ⟨Cont.eachF (fun j => (h j).1),fun v => forall_congr' fun j => (h j).2 v⟩

lemma eqR (e : M ↪ₑ[L] N) (i j : ι) :
    Rel e (fun v => v i = v j) (fun v => v i = v j) :=
  ⟨(DefinableFun.proj L).ofPred_eq (DefinableFun.proj L),fun _ => e.injective.eq_iff⟩

lemma singleR [Finite ι] {P : (ι → M) → M → Prop} {Q : (ι → N) → N → Prop}
    (h : Rel e (fun v : ι ⊕ Unit → M => P (v ∘ Sum.inl) (v (.inr ())))
      (fun v => Q (v ∘ Sum.inl) (v (.inr ())))) :
    Rel e (fun v => ∃ x, P v x) (fun v => ∃ x, Q v x) := by
  have r := someR (P := fun v (x : Unit → M) => P v (x ()))
    (Q := fun v (x : Unit → N) => Q v (x ())) h
  refine ⟨exF h.1,fun v => ?_⟩
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (r.2 v).mp ⟨fun _ => x,hx⟩
    exact ⟨y (),hy⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,hy⟩ := (r.2 v).mpr ⟨fun _ => x,hx⟩
  exact ⟨y (),hy⟩

lemma univR [Finite ι] {P : (ι → M) → M → Prop} {Q : (ι → N) → N → Prop}
    (h : Rel e (fun v : ι ⊕ Unit → M => P (v ∘ Sum.inl) (v (.inr ())))
      (fun v => Q (v ∘ Sum.inl) (v (.inr ())))) :
    Rel e (fun v => ∀ x, P v x) (fun v => ∀ x, Q v x) := by
  simpa only [not_exists,not_not] using
    (singleR (P := fun v x => ¬ P v x) (Q := fun v x => ¬ Q v x) h.neg).neg

lemma Trace.unique {C : Set (Power M n)} {D E : Set (Power N n)}
    (h : Trace e A C D) (k : Trace e A C E) : D = E := by
  have sub {U V : Set (Power N n)} (u : Trace e A C U) (v : Trace e A C V) : U ⊆ V :=
    (allR (impliesR (u.rel id) (v.rel id))).mp (fun _ => id)
  exact Subset.antisymm (sub h k) (sub k h)

variable [LinearOrder N] [TopologicalSpace N] [OrderTopology N] [Nonempty N]
    {C : Set (Power M n)} {D : Set (Power N n)} {f : Power M n → M} {g : Power N n → N}

lemma ltR (oe : StrictMono e) (on' : OMinimal L N) (i j : ι) :
    Rel e (fun v => v i < v j) (fun v => v i < v j) :=
  ⟨ltF on' _ _,fun _ => oe.lt_iff_lt⟩

lemma projectionTransfer (oe : StrictMono e) (on' : OMinimal L N) (h : Trace e A C D)
    (i : Fin d → Fin n) : BoxProjection C i ↔ BoxProjection D i := by
  unfold BoxProjection
  simp only [funext_iff,Function.comp_apply]
  apply not_iff_not.mp
  simp only [not_exists]
  apply allR (e := e)
  apply everyR
  apply Rel.neg
  apply both
  · apply eachR
    intro j
    exact ltR oe on' _ _
  apply everyR
  apply impliesR
  · apply eachR
    intro j
    exact both (ltR oe on' _ _) (ltR oe on' _ _)
  apply someR
  apply both
  · exact h.rel Sum.inr
  apply eachR
  intro j
  exact eqR e _ _

lemma snocRel {G : Set (Power N (n+1))} (h : Trace e A (scalarGraph C f) G)
    (i : Fin n → ι) (j : ι) :
    Rel e (fun v => v ∘ i ∈ C ∧ v j = f (v ∘ i))
      (fun v => Fin.snoc (v ∘ i) (v j) ∈ G) := by
  refine ⟨?_,fun v => ?_⟩
  · have hd := (h.1.mono (image_subset_range _ _)).preimage_comp (Fin.snoc i j : Fin (n+1) → ι)
    unfold Form
    convert hd using 1
    ext v
    change Fin.snoc (v ∘ i) (v j) ∈ G ↔ v ∘ Fin.snoc i j ∈ G
    rw [Fin.comp_snoc]
  · change Fin.snoc (e ∘ (v ∘ i)) (e (v j)) ∈ G ↔ _
    rw [← Fin.comp_snoc,h.2]
    have b : baseTuple (Fin.snoc (v ∘ i) (v j)) = v ∘ i := by funext l; simp [baseTuple]
    simp only [scalarGraph,mem_ofPred_eq,b,Fin.snoc_last]

lemma graphTransfer (h : Trace e A C D) (hf : DefScalar L A C f) :
    ∃ g, Trace e A (scalarGraph C f) (scalarGraph D g) := by
  obtain ⟨G,hg⟩ := extend e hf
  have total : ∀ x : Power N n, x ∈ D → ∃ y, Fin.snoc x y ∈ G := by
    apply (allR (e := e) (impliesR (h.rel id) (singleR
      (P := fun v y => v ∈ C ∧ y = f v)
      (Q := fun v y => Fin.snoc v y ∈ G) (snocRel hg Sum.inl _)))).mp
    exact fun x hx => ⟨_,hx,rfl⟩
  have uniq : ∀ x : Power N n, ∀ y z : N, Fin.snoc x y ∈ G → Fin.snoc x z ∈ G → y = z := by
    have r : (∀ x : Power M n, ∀ y z : M, (x ∈ C ∧ y = f x) → (x ∈ C ∧ z = f x) → y = z) ↔
        ∀ x : Power N n, ∀ y z : N, Fin.snoc x y ∈ G → Fin.snoc x z ∈ G → y = z := by
      apply allR (e := e)
      apply univR
      apply univR
      exact impliesR (snocRel hg (Sum.inl ∘ Sum.inl) _)
        (impliesR (snocRel hg (Sum.inl ∘ Sum.inl) _) (eqR e _ _))
    exact r.mp (fun _ _ _ hy hz => hy.2.trans hz.2.symm)
  have sub : ∀ v ∈ G, baseTuple v ∈ D :=
    (allR (impliesR (hg.rel id) (h.rel Fin.castSucc))).mp (fun _ hv => hv.1)
  choose! g hg' using total
  have eq : G = scalarGraph D g := by
    ext v
    constructor
    · intro hv
      have hx := sub v hv
      exact ⟨hx,uniq _ _ _ (by rwa [show Fin.snoc (baseTuple v) (v (Fin.last n)) = v from
        Fin.snoc_init_self v]) (hg' _ hx)⟩
    intro hv
    have r := hg' (baseTuple v) hv.1
    rw [← hv.2,show Fin.snoc (baseTuple v) (v (Fin.last n)) = v from Fin.snoc_init_self v] at r
    exact r
  exact ⟨g,eq ▸ hg⟩

lemma scalarR (h : Trace e A (scalarGraph C f) (scalarGraph D g)) (i : Fin n → ι) (j : ι) :
    Rel e (fun v => v ∘ i ∈ C ∧ v j = f (v ∘ i))
      (fun v => v ∘ i ∈ D ∧ v j = g (v ∘ i)) := by
  refine ⟨Cont.scalarF (h.1.mono (image_subset_range _ _)) i j,fun v => ?_⟩
  have b (x : Power N n) (y : N) : baseTuple (Fin.snoc x y) = x := by
    funext l; simp [baseTuple]
  simpa only [scalarGraph,mem_ofPred_eq,b,Fin.snoc_last] using (snocRel h i j).2 v

open Cont in
lemma tubeR [Finite ι] (oe : StrictMono e) (on' : OMinimal L N)
    (h : Trace e A (scalarGraph C f) (scalarGraph D g)) (i : Fin n → ι) (j k : ι) :
    Rel e (fun v => tube C f (v ∘ i) (v j) (v k))
      (fun v => tube D g (v ∘ i) (v j) (v k)) := by
  unfold tube
  apply singleR
  exact both (scalarR h (Sum.inl ∘ i) _) (both (ltR oe on' _ _) (ltR oe on' _ _))

open Cont in
lemma contBox (o : OMinimal L M) :
    ContinuousOn f C ↔ ∀ x : Power M n, ∀ l r, tube C f x l r →
      ∃ a b : Power M n, (∀ i, a i < x i ∧ x i < b i) ∧
        ∀ y, (∀ i, a i < y i ∧ y i < b i) → y ∈ C → tube C f y l r := by
  have := o.1.2.2.1
  have := o.1.2.2.2.1
  constructor
  · rintro hc x l r ⟨_,⟨hx,rfl⟩,hl,hr⟩
    have h := (hc x hx).preimage_mem_nhdsWithin (Ioo_mem_nhds hl hr)
    obtain ⟨s,hs,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
    rw [nhds_pi] at hs
    obtain ⟨_,_,t,ht,hs⟩ := Filter.mem_pi.mp hs
    choose a b hab hsub' using fun j => mem_nhds_iff_exists_Ioo_subset.mp (ht j)
    exact ⟨a,b,hab,fun y hy hcy => ⟨_,⟨hcy,rfl⟩,hsub ⟨hs (fun i _ => hsub' i (hy i)),hcy⟩⟩⟩
  intro hc x hx
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨l,r,hy,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨a,b,hab,hh⟩ := hc x l r ⟨_,⟨hx,rfl⟩,hy⟩
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨Set.pi univ (fun j => Ioo (a j) (b j)),?_,?_⟩
  · rw [nhds_pi]
    exact pi_mem_pi finite_univ (fun j _ => Ioo_mem_nhds (hab j).1 (hab j).2)
  rintro y ⟨h1,h2⟩
  obtain ⟨_,⟨_,rfl⟩,ht⟩ := hh y (fun j => h1 j trivial) h2
  exact sub ht

lemma contTransfer (o : OMinimal L M) (oe : StrictMono e) (on' : OMinimal L N)
    (h : Trace e A C D) (hg : Trace e A (scalarGraph C f) (scalarGraph D g))
    (hc : ContinuousOn f C) : ContinuousOn g D := by
  suffices r : ContinuousOn f C ↔ ContinuousOn g D from r.mp hc
  rw [contBox o,contBox on']
  apply allR (e := e)
  apply univR
  apply univR
  apply impliesR (tubeR oe on' hg (Sum.inl ∘ Sum.inl) _ _)
  apply someR
  apply someR
  apply both
  · apply eachR
    intro j
    exact both (ltR oe on' _ _) (ltR oe on' _ _)
  apply everyR
  apply impliesR
  · apply eachR
    intro j
    exact both (ltR oe on' _ _) (ltR oe on' _ _)
  exact impliesR (h.rel Sum.inr) (tubeR oe on' hg Sum.inr _ _)

open private intNE low high from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CellTopology

def Faces {α : Type*} [LinearOrder α] (S : Set (Power α n))
    (a : Power α n → WithBotTop α) (x : Power α n) (y : α) (lower : Bool) :=
  x ∈ S ∧ if lower then a x < WithBotTop.coe y else WithBotTop.coe y < a x

lemma faceDef {a : Power N n → WithBotTop N} (on' : OMinimal L N)
    (h : Trace e A C D) (ha : Endpoint L (e '' A) D a) (lower : Bool) :
    Form L (range e) (fun v : Fin n ⊕ Unit → N =>
      Faces D a (v ∘ Sum.inl) (v (.inr ())) lower) := by
  have hd := h.1.mono (image_subset_range _ _)
  rcases ha with ha|ha|⟨g,hg,_,he⟩
  · have eq (x) (y : N) : Faces D a x y lower ↔ x ∈ D ∧ lower = true := by
      unfold Faces
      apply and_congr_right
      intro hx
      rw [ha x hx]
      cases lower <;> simp [low]
    simp_rw [eq]
    cases lower
    · simp only [Bool.false_eq_true,and_false]
      exact definable_empty
    simp only [and_true]
    exact hd.preimage_comp Sum.inl
  · have eq (x) (y : N) : Faces D a x y lower ↔ x ∈ D ∧ lower = false := by
      unfold Faces
      apply and_congr_right
      intro hx
      rw [ha x hx]
      cases lower <;> simp [high]
    simp_rw [eq]
    cases lower
    · simp only [and_true]
      exact hd.preimage_comp Sum.inl
    simp only [Bool.true_eq_false,and_false]
    exact definable_empty
  · have eq (x) (y : N) : Faces D a x y lower ↔
        ∃ z, (x ∈ D ∧ z = g x) ∧ if lower then z < y else y < z := by
      unfold Faces
      simp only [and_assoc,exists_and_left]
      apply and_congr_right
      intro hx
      rw [he x hx]
      cases lower <;> simp [WithBotTop.coe_lt_coe]
    simp_rw [eq]
    apply exF
    apply conjF (Cont.scalarF (hg.mono (image_subset_range _ _)) (Sum.inl ∘ Sum.inl) _)
    cases lower <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> exact ltF on' _ _

lemma endpointTransfer (o : OMinimal L M) (oe : StrictMono e) (on' : OMinimal L N)
    (h : Trace e A C D) {a : Power M n → WithBotTop M} (ha : Endpoint L A C a) :
    ∃ b, Endpoint L (e '' A) D b ∧ ∀ lower,
      Rel e (fun v : Fin n ⊕ Unit → M => Faces C a (v ∘ Sum.inl) (v (.inr ())) lower)
        (fun v => Faces D b (v ∘ Sum.inl) (v (.inr ())) lower) := by
  suffices r : ∃ b, Endpoint L (e '' A) D b ∧ ∀ x ∈ C, ∀ y : M,
      (b (e ∘ x) < WithBotTop.coe (e y) ↔ a x < WithBotTop.coe y) ∧
      (WithBotTop.coe (e y) < b (e ∘ x) ↔ WithBotTop.coe y < a x) by
    obtain ⟨b,hb,hr⟩ := r
    refine ⟨b,hb,fun l => ⟨faceDef on' h hb l,fun v => ?_⟩⟩
    unfold Faces
    change (e ∘ (v ∘ Sum.inl) ∈ D ∧ _) ↔ _
    rw [h.2]
    apply and_congr_right
    intro hx
    cases l
    · exact (hr _ hx _).2
    exact (hr _ hx _).1
  rcases ha with ha|ha|⟨f,hf,hc,he⟩
  · refine ⟨fun _ => ⊥,.inl (fun _ _ => rfl),fun x hx y => ?_⟩
    simp [ha x hx,low]
  · refine ⟨fun _ => ⊤,.inr (.inl (fun _ _ => rfl)),fun x hx y => ?_⟩
    simp [ha x hx,high]
  obtain ⟨g,hg⟩ := graphTransfer h hf
  refine ⟨fun x => WithBotTop.coe (g x),.inr (.inr ⟨g,hg.1,contTransfer o oe on' h hg hc,
    fun _ _ => rfl⟩),fun x hx y => ?_⟩
  have eq : e (f x) = g (e ∘ x) :=
    ((scalarR hg Sum.inl (Sum.inr ())).2 (Sum.elim x (fun _ => f x)) |>.mpr ⟨hx,rfl⟩).2
  simp only [he x hx,← eq,WithBotTop.coe_lt_coe,oe.lt_iff_lt,and_self]

lemma cellTransfer (o : OMinimal L M) (oe : StrictMono e) (on' : OMinimal L N)
    {F : Set (Fin n)} (hc : Cell L A C F) :
    ∃ D, Trace e A C D ∧ Cell L (e '' A) D F := by
  induction hc with
  | zero => exact ⟨univ,⟨definable_univ,fun _ => Iff.rfl⟩,.zero⟩
  | graph _ f hf hc ih =>
    obtain ⟨D,h,hd⟩ := ih
    obtain ⟨g,hg⟩ := graphTransfer h hf
    exact ⟨_,hg,.graph hd g hg.1 (contTransfer o oe on' h hg hc)⟩
  | @band n C F _ a b ha hb hab ih =>
    obtain ⟨D,h,hd⟩ := ih
    obtain ⟨a',ha',ra⟩ := endpointTransfer o oe on' h ha
    obtain ⟨b',hb',rb⟩ := endpointTransfer o oe on' h hb
    have r := both (ra true) (rb false)
    have lt : ∀ x ∈ D, a' x < b' x := by
      have ex : ∀ x ∈ D, ∃ y, Faces D a' x y true ∧ Faces D b' x y false := by
        apply (allR (impliesR (h.rel id) (singleR
          (P := fun x y => Faces C a x y true ∧ Faces C b x y false)
          (Q := fun x y => Faces D a' x y true ∧ Faces D b' x y false) r))).mp
        intro x hx
        obtain ⟨y,hy⟩ := intNE o (hab x hx)
        exact ⟨y,⟨hx,hy.1⟩,hx,hy.2⟩
      intro x hx
      obtain ⟨y,hy,hz⟩ := ex x hx
      exact lt_trans (show a' x < WithBotTop.coe y from hy.2) hz.2
    have cell := Cell.band hd a' b' ha' hb' lt
    refine ⟨_,⟨(cellTopology on' cell).1,fun x => ?_⟩,cell⟩
    have eq := r.2 (Sum.elim (baseTuple x) (fun _ => x (Fin.last n)))
    change ((baseTuple (e ∘ x) ∈ D ∧ a' (baseTuple (e ∘ x)) < WithBotTop.coe (e (x (Fin.last n)))) ∧
      (baseTuple (e ∘ x) ∈ D ∧ WithBotTop.coe (e (x (Fin.last n))) < b' (baseTuple (e ∘ x)))) ↔
      ((baseTuple x ∈ C ∧ a (baseTuple x) < WithBotTop.coe (x (Fin.last n))) ∧
      (baseTuple x ∈ C ∧ WithBotTop.coe (x (Fin.last n)) < b (baseTuple x))) at eq
    simp only [strip,mem_ofPred_eq,openInterval,Function.comp_apply]
    tauto

lemma partitionTransfer (o : OMinimal L M) (oe : StrictMono e) (on' : OMinimal L N)
    (h : Trace e A X D) (hp : Partition L A X P) :
    ∃ f : Set (Power M n) → Set (Power N n),
      Partition L (e '' A) D (f '' P) ∧ ∀ C ∈ P,
        (∀ x, e ∘ x ∈ f C ↔ x ∈ C) ∧ ∀ F, Cell L A C F → Cell L (e '' A) (f C) F := by
  have ex (C) (hc : C ∈ P) : ∃ E, Trace e A C E := by
    obtain ⟨F,hF⟩ := hp.2.2.2 C hc
    exact extend e (cellTopology o hF).1
  choose! f hf using ex
  have cells (C) (hc : C ∈ P) (F) (hF : Cell L A C F) : Cell L (e '' A) (f C) F := by
    obtain ⟨E,he,hE⟩ := cellTransfer o oe on' hF
    rwa [(hf C hc).unique he]
  refine ⟨f,⟨hp.1.image f,?_,?_,?_⟩,fun C hc => ⟨(hf C hc).2,cells C hc⟩⟩
  · apply Trace.unique _ h
    constructor
    · have := hp.1.to_subtype
      have eq : ⋃₀ (f '' P) = ⋃ C : P, f C := by ext; simp
      rw [eq]
      exact definable_iUnion_of_finite (fun C => (hf _ C.property).1)
    intro x
    constructor
    · intro hx
      obtain ⟨_,⟨C,hc,rfl⟩,hm⟩ := mem_sUnion.mp hx
      rw [← hp.2.1]
      exact mem_sUnion.mpr ⟨C,hc,(hf C hc).2 x |>.mp hm⟩
    intro hx
    rw [← hp.2.1] at hx
    obtain ⟨C,hc,hm⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨_,mem_image_of_mem f hc,(hf C hc).2 x |>.mpr hm⟩
  · rintro _ ⟨C,hc,rfl⟩ _ ⟨E,he,rfl⟩ hne
    have dis := Set.disjoint_left.mp (hp.2.2.1 hc he (fun r => hne (congrArg f r)))
    exact Set.disjoint_left.mpr (fun {x} =>
      (allR (impliesR ((hf C hc).rel id) ((hf E he).rel id).neg)).mp
        (fun _ ha hb => dis ha hb) x)
  rintro _ ⟨C,hc,rfl⟩
  obtain ⟨F,hF⟩ := hp.2.2.2 C hc
  exact ⟨F,cells C hc F hF⟩

/-- Lift the partition and locate a maximal-rank point in a lifted cell.
Use that cell's original free coordinates to obtain attainment downstairs. -/
lemma geometricTransfer (o : OMinimal L M) (oe : StrictMono e) (on' : OMinimal L N)
    (h : Trace e A X D) (hd : A.Definable L X) {k : ℕ} (hg : Geometric L (e '' A) D k)
    (hr : IsGreatest (tupleRank L (e '' A) '' D) k) : Geometric L A X k := by
  have eq : projections X = projections D := by
    ext d
    exact exists_congr fun i => and_congr_right fun _ => projectionTransfer oe on' h i
  have mx : IsGreatest (projections X) k := eq.symm ▸ hg.1
  refine ⟨mx,(decompose o hd).1,fun P hp => ⟨?_,fun _ h' => mx.2 (countSub o hp h')⟩⟩
  obtain ⟨x,hx,hk⟩ := hr.1
  obtain ⟨f,hp',hf⟩ := partitionTransfer o oe on' h hp
  rw [← hp'.2.1] at hx
  obtain ⟨_,⟨C,hc,rfl⟩,hm⟩ := mem_sUnion.mp hx
  obtain ⟨F,hF⟩ := hp.2.2.2 C hc
  have hle := (cellBounds on' ((hf C hc).2 F hF)).2 x hm
  rw [hk] at hle
  exact ⟨C,hc,F,hF,le_antisymm (mx.2 (countSub o hp ⟨C,hc,F,hF,rfl⟩)) hle⟩

end Transfer

lemma largeImage {N : Type (max u v w)} [L.Structure N] (e : M ↪ₑ[L] N) :
    Large L (e '' A) (Order.succ (threshold L A)) := by
  have h := mk_image_le_lift (s := A) (f := e)
  rw [lift_id'.{w,max u v},lift_umax.{w,max u v}] at h
  unfold Large threshold
  rw [lift_id,lift_id,lift_id'.{max u v,w},lift_umax.{max u v,w}]
  exact lt_of_le_of_lt (max_le_max h le_rfl) (Order.lt_succ _)

theorem extensionDimension :
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {n : ℕ} {X : Set (Power M n)}, A.Definable L X → X.Nonempty →
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (_ : LinearOrder N) (_ : TopologicalSpace N) (_ : OrderTopology N)
      (e : M ↪ₑ[L] N) (κ : Cardinal.{max u v w}) (Y : Set (Power N n)) (k : ℕ),
      StrictMono e ∧ OMinimal L N ∧ Large L (e '' A) κ ∧ IsSaturated L N κ ∧
      (e '' A).Definable L Y ∧ (∀ x, e ∘ x ∈ Y ↔ x ∈ X) ∧
      (∀ d (i : Fin d → Fin n), BoxProjection X i ↔ BoxProjection Y i) ∧
      (∀ P, Partition L A X P → ∃ f : Set (Power M n) → Set (Power N n),
        Partition L (e '' A) Y (f '' P) ∧ ∀ C ∈ P,
          (∀ x, e ∘ x ∈ f C ↔ x ∈ C) ∧ ∀ F, Cell L A C F → Cell L (e '' A) (f C) F) ∧
      Geometric L A X k ∧ Geometric L (e '' A) Y k ∧ IsGreatest (tupleRank L (e '' A) '' Y) k := by
  intro L M str ord top ot o A n X hd hn
  have := o.1.1
  let κ := Order.succ (threshold L A)
  have hk : ℵ₀ ≤ κ := le_trans (le_max_of_le_right (le_max_left _ _)) (Order.le_succ _)
  obtain ⟨N,s,ne,⟨e⟩,sat⟩ := saturatedExtension L M κ hk
  obtain ⟨R,hR⟩ := o.1.exists_namesLT
  obtain ⟨ordN,hr,on'⟩ := elementaryOMinimal o R hR N e.elementarilyEquivalent
  let topN := Preorder.topology N
  let otN : OrderTopology N := ⟨rfl⟩
  have oe : StrictMono e := by
    intro x y hxy
    apply (hr _ _).mp
    have eq : e ∘ ![x,y] = ![e x,e y] := by funext j; fin_cases j <;> rfl
    rw [← eq,e.map_formula]
    exact (hR _ _).mpr hxy
  obtain ⟨Y,h⟩ := extend e hd
  obtain ⟨x,hx⟩ := hn
  have hy : Y.Nonempty := ⟨_,(h.2 x).mpr hx⟩
  have hl : Large L (e '' A) κ := largeImage e
  obtain ⟨k,hg,hrk⟩ := saturatedDimension on' h.1 hy hl sat
  exact ⟨N,s,ne,ordN,topN,otN,e,κ,Y,k,oe,on',hl,sat,h.1,h.2,
    fun _ i => projectionTransfer oe on' h i,fun _ hp => partitionTransfer o oe on' h hp,
    geometricTransfer o oe on' h hd hg hrk,hg,hrk⟩

end Dimension
end JointFoundations.FND03
