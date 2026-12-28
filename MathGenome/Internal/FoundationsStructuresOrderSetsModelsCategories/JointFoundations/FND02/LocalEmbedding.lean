import Mathlib.Basic.Finite.Sum
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalFilter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClosedHull
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.LocalPower Core.Hereditary Codes Codes.Grid
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
namespace PowerProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {B k K A U a b : M}

abbrev Part (E : M → M → Prop) (B : M) := {x // E x B}
abbrev rel (E : M → M → Prop) (B : M) (x y : Part E B) := E x.val y.val

omit [Nonempty M] in
lemma separate (D : Domain E k K B) (ha : E a B) (P : M → Prop)
    {n : ℕ} (p : Form (Option (Fin n))) (v : Fin n → Part E B)
    (law : ∀ x : Part E B, truth (rel E B) p (fun i => i.elim x v) ↔ P x.val) :
    ∃ c, E c B ∧ ∀ x, E x c ↔ E x a ∧ P x := by
  let _ : Nonempty (Part E B) := ⟨⟨a,ha⟩⟩
  have m := D.2.2.2.2.2.2 inferInstance
  obtain ⟨c,hc⟩ := (separationSemantics (rel E B) p).mp
    (m.2.2.2.2.2.2.2.1 p) ⟨a,ha⟩ v
  refine ⟨c.val,c.property,fun x => ⟨fun hx => ?_,fun h => ?_⟩⟩
  · let t : Part E B := ⟨x,D.1 _ c.property x hx⟩
    have h := (hc t).mp hx
    exact ⟨h.1,(law t).mp h.2⟩
  · let t : Part E B := ⟨x,D.1 _ ha x h.1⟩
    exact (hc t).mpr ⟨h.1,(law t).mpr h.2⟩

omit [Nonempty M] in
lemma algebra (D : Domain E k K B)
    (hA : ∀ a, E a A ↔ E a B ∧ setIncl E a k) : Local.algebra E k A := by
  have hk := D.2.2.1
  let _ : Nonempty (Part E B) := ⟨⟨k,hk⟩⟩
  refine ⟨fun a ha => ((hA a).mp ha).2,(hA k).mpr ⟨hk,fun _ h => h⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨s,hs,law⟩ := separate D hk (fun y => y = x)
      (Core.eq none (some (0 : Fin 1))) (fun _ => ⟨x,D.1 k hk x hx⟩) (by
        intro y
        change Core.satisfies (rel E B) _ _ ↔ _
        rw [sat_eq]
        exact Subtype.ext_iff)
    refine ⟨s,(hA s).mpr ⟨hs,fun y hy => ((law y).mp hy).1⟩,fun y => ?_⟩
    exact (law y).trans ⟨And.right,fun e => ⟨e.symm ▸ hx,e⟩⟩
  · intro a ha
    obtain ⟨c,hc,law⟩ := separate D hk (fun x => ¬ E x a)
      (Core.mem none (some (0 : Fin 1))).not (fun _ => ⟨a,((hA a).mp ha).1⟩) (by
        intro x
        change Core.satisfies (rel E B) _ _ ↔ _
        rw [sat_not]
        rfl)
    exact ⟨c,(hA c).mpr ⟨hc,fun x hx => ((law x).mp hx).1⟩,law⟩
  · intro a b ha hb
    obtain ⟨ha,ak⟩ := (hA a).mp ha
    obtain ⟨c,hc,law⟩ := separate D ha (fun x => E x b)
      (Core.mem none (some (0 : Fin 1))) (fun _ => ⟨b,((hA b).mp hb).1⟩) (by
        intro x
        exact memClause ..)
    exact ⟨c,(hA c).mpr ⟨hc,fun x hx => ak x ((law x).mp hx).1⟩,law⟩

lemma algebraSize (H : modelsZF E) (D : Domain E k K B)
    (hA : ∀ a, E a A ↔ E a B ∧ setIncl E a k) : isCardOf E A k := by
  have up := injectionTrans H (inclusionInjection H (a := A) (b := B)
    fun a ha => ((hA a).mp ha).1) (sizeInjections H D.2.1.2.1).1
  have low : injectsInto E k A := by
    let p : Form (Option (Option (Fin 1))) := Core.unordered (some none) (some none) none
    refine (buildInjection H k A (fun x y => twoSet E x x y) p (fun _ => k)
      (fun x y => ClosedProof.twoLaw (E := E) (fun i : Option (Option (Fin 1)) => i.elim y
        (fun j => j.elim x (fun _ => k))) (some none) (some none) none) ?_ ?_ ?_).1
    · intro x hx
      obtain ⟨s,_,hs⟩ := (algebra D hA).2.2.1 x hx
      refine ⟨s,fun t => (hs t).trans or_self_iff.symm,fun y hy => extSet H fun t => ?_⟩
      exact (hy t).trans (or_self_iff.trans (hs t).symm)
    · intro x y hx hy
      obtain ⟨s,hs,q⟩ := (algebra D hA).2.2.1 x hx
      have eq : y = s := extSet H fun t => (hy t).trans (or_self_iff.trans (q t).symm)
      exact eq.symm ▸ hs
    · intro x y z _ _ u v
      exact or_self_iff.mp ((v x).mp ((u x).mpr (.inl rfl)))
  refine ⟨D.2.1.1,cantorBernstein E H A k up low,fun t ht st => ?_⟩
  have inj := injectionTrans H (sizeInjections H D.2.1.2.1).1 low
  exact D.2.1.2.2 t ht (cantorBernstein E H B t
    (injectionTrans H inj (sizeInjections H st).1)
    (injectionTrans H (sizeInjections H st).2 (inclusionInjection H
      fun a ha => ((hA a).mp ha).1)))

omit [Nonempty M] in
lemma pairAbsolute (tr : transSet E B) (x y z : Part E B) :
    kuratowski (rel E B) x y z ↔ kuratowski E x.val y.val z.val := by
  have two (a b c : Part E B) :
      twoSet (rel E B) a b c ↔ twoSet E a.val b.val c.val := by
    constructor
    · intro h t
      constructor
      · intro ht
        exact ((h ⟨t,tr _ c.property _ ht⟩).mp ht).imp
          (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (rfl|rfl)
        · exact (h a).mpr (.inl rfl)
        · exact (h b).mpr (.inr rfl)
    · intro h t
      exact (h t.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨_,(two _ _ _).mp ha,_,(two _ _ _).mp hb,(two _ _ _).mp h⟩
  · rintro ⟨a,ha,b,hb,h⟩
    let s : Part E B := ⟨a,tr _ z.property _ ((h a).mpr (.inl rfl))⟩
    let t : Part E B := ⟨b,tr _ z.property _ ((h b).mpr (.inr rfl))⟩
    exact ⟨s,(two x x s).mpr ha,t,(two x y t).mpr hb,(two s t z).mpr h⟩

omit [Nonempty M] in
lemma evalAbsolute (tr : transSet E B) (f x y : Part E B) :
    graphValue (rel E B) f x y ↔ graphValue E f.val x.val y.val := by
  constructor
  · rintro ⟨z,hz,q⟩
    exact ⟨_,hz,(pairAbsolute tr x y z).mp q⟩
  · rintro ⟨z,hz,q⟩
    exact ⟨⟨z,tr _ f.property _ hz⟩,hz,(pairAbsolute tr x y _).mpr q⟩

open FirstOrder.Language

noncomputable def testForm {n} (p : TupleForm n) : Form (Option (Fin n)) :=
  Formula.iExs (Fin n) ((Formula.iInf fun i : Fin n =>
    Core.eval (.inl (some i)) (.inl none) (.inr i)) ⊓ Formula.relabel Sum.inr p)

lemma testLaw {n} (p : TupleForm n) (f : Fin n → M) (x : M) :
    Core.satisfies E (testForm p) (fun j => j.elim x f) ↔
      ∃ s : Fin n → M, (∀ i, graphValue E (f i) x (s i)) ∧ Core.satisfies E p s := by
  let _ := interpret E
  unfold testForm Core.satisfies
  rw [Formula.realize_iExs]
  apply exists_congr
  intro s
  rw [Formula.realize_inf,Formula.realize_iInf,Formula.realize_relabel]
  exact and_congr (forall_congr' fun i => sat_eval (E := E) _ _ _ _) Iff.rfl

omit [Nonempty M] in
lemma testsExist (D : Domain E k K B)
    (hA : ∀ a, E a A ↔ E a B ∧ setIncl E a k) {n} (p : TupleForm n)
    (f : Fin n → M) (hf : ∀ i, E (f i) B) :
    ∃ t, E t A ∧ ∀ ξ, E ξ t ↔ E ξ k ∧
      ∃ s : Fin n → Part E B, (∀ i, graphValue E (f i) ξ (s i).val) ∧
        inside E {x | E x B} p s := by
  let _ : Nonempty (Part E B) := ⟨⟨k,D.2.2.1⟩⟩
  let g : Fin n → Part E B := fun i => ⟨f i,hf i⟩
  obtain ⟨t,ht,h⟩ := separate D D.2.2.1
    (fun ξ => ∃ s : Fin n → Part E B, (∀ i, graphValue E (f i) ξ (s i).val) ∧
      inside E {x | E x B} p s) (testForm p) g (by
        intro x
        exact (testLaw (E := rel E B) p g x).trans (exists_congr fun s =>
          and_congr (forall_congr' fun i => evalAbsolute D.1 (g i) x (s i)) Iff.rfl))
  exact ⟨t,(hA t).mpr ⟨ht,fun x hx => ((h x).mp hx).1⟩,h⟩

lemma representatives (H : modelsZF E) (B k : M) :
    ∃ F, ∀ f, E f F ↔ E f B ∧ graphOn E f k :=
  cut H B (fun f => graphOn E f k) (Core.functionGraph none (some (0 : Fin 1)))
    (fun _ => k) (fun _ => Core.Hull.graphLaw ..)

omit [Nonempty M] in
lemma coordsIn (tr : transSet E B) {x y z : M} (hz : E z B) (q : kuratowski E x y z) :
    E x B ∧ E y B := by
  obtain ⟨s,_,t,ht,h⟩ := q
  have sub := tr _ (tr _ hz t ((h t).mpr (.inr rfl)))
  exact ⟨sub x ((ht x).mpr (.inl rfl)),sub y ((ht y).mpr (.inr rfl))⟩

omit [Nonempty M] in
lemma graphAbsolute (tr : transSet E B) (f a : Part E B) :
    graphOn (rel E B) f a ↔ graphOn E f.val a.val := by
  have vv {x y} (v : graphValue E f.val x y) : E x B ∧ E y B := by
    obtain ⟨z,hz,q⟩ := v
    exact coordsIn tr (tr _ f.property _ hz) q
  constructor
  · intro h
    have total (x) (hx : E x a.val) : ∃! y, graphValue E f.val x y := by
      let t : Part E B := ⟨x,tr _ a.property x hx⟩
      obtain ⟨y,hy,uy⟩ := h.1.2 t hx
      refine ⟨_,(evalAbsolute tr f t y).mp hy,fun z hz => ?_⟩
      exact congrArg Subtype.val (uy ⟨z,(vv hz).2⟩ ((evalAbsolute tr f t _).mpr hz))
    refine ⟨⟨fun x => ⟨fun hx => (total x hx).exists,?_⟩,total⟩,?_⟩
    · rintro ⟨y,hy⟩
      exact (h.1.1 ⟨x,(vv hy).1⟩).mpr ⟨⟨y,(vv hy).2⟩,(evalAbsolute tr f _ _).mpr hy⟩
    · intro z hz
      obtain ⟨x,hx,y,q⟩ := h.2 ⟨z,tr _ f.property _ hz⟩ hz
      exact ⟨_,hx,_,(pairAbsolute tr x y _).mp q⟩
  · intro h
    have total (x) (hx : rel E B x a) : ∃! y, graphValue (rel E B) f x y := by
      obtain ⟨y,hy,uy⟩ := h.1.2 x.val hx
      exact ⟨⟨y,(vv hy).2⟩,(evalAbsolute tr f x _).mpr hy,
        fun z hz => Subtype.ext (uy _ ((evalAbsolute tr f x z).mp hz))⟩
    refine ⟨⟨fun x => ⟨fun hx => (total x hx).exists,?_⟩,total⟩,?_⟩
    · rintro ⟨y,hy⟩
      exact (h.1.1 x.val).mpr ⟨_,(evalAbsolute tr f x y).mp hy⟩
    · intro z hz
      obtain ⟨x,hx,y,q⟩ := h.2 z.val hz
      have c := coordsIn tr z.property q
      exact ⟨⟨x,c.1⟩,hx,⟨y,c.2⟩,(pairAbsolute tr _ _ z).mpr q⟩

open private pairImage pairImageSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

open Core.ClassRec

lemma internalGraph (H : modelsZF E) (tr : transSet E B) [Nonempty (Part E B)]
    (m : modelsMinus (rel E B)) {n} (p : Rel n) (v : Fin n → Part E B)
    (d : Part E B) (fn : ∀ x, rel E B x d → ∃! y, instanceRel (rel E B) p v x y) :
    ∃ f, graphOn (rel E B) f d ∧ ∀ x, rel E B x d → ∀ y,
      graphValue (rel E B) f x y ↔ instanceRel (rel E B) p v x y := by
  have pair (x y : Part E B) : ∃ z, kuratowski (rel E B) x y z := by
    have make := (pairingSemantics (rel E B)).mp m.2.2.1
    obtain ⟨s,hs⟩ := make x x
    obtain ⟨t,ht⟩ := make x y
    obtain ⟨z,hz⟩ := make s t
    exact ⟨z,s,hs,t,ht,hz⟩
  have total (x) (hx : rel E B x d) : ∃! z, instanceRel (rel E B) (pairImage p) v x z := by
    obtain ⟨y,hy,uy⟩ := fn x hx
    obtain ⟨z,hz⟩ := pair x y
    refine ⟨z,(pairImageSpec p v x z).mpr ⟨y,hy,hz⟩,fun w hw => ?_⟩
    obtain ⟨u,hu,q⟩ := (pairImageSpec p v x w).mp hw
    rw [uy u hu] at q
    exact Subtype.ext ((pairEquality E H _ _ _ _ _ _ ((pairAbsolute tr x y w).mp q)
      ((pairAbsolute tr x y z).mp hz)).mpr ⟨rfl,rfl⟩)
  obtain ⟨f,hf⟩ := (replacementSemantics (rel E B) (pairImage p)).mp
    (m.2.2.2.2.2.2.2.2.1 _) d v total
  have law (z) : rel E B z f ↔ ∃ x, rel E B x d ∧
      ∃ y, instanceRel (rel E B) p v x y ∧ kuratowski (rel E B) x y z :=
    (hf z).trans (exists_congr fun x => and_congr_right' (pairImageSpec p v x z))
  have val (x y) : graphValue (rel E B) f x y ↔
      rel E B x d ∧ instanceRel (rel E B) p v x y := by
    constructor
    · rintro ⟨z,hz,q⟩
      obtain ⟨u,hu,t,ht,r⟩ := (law z).mp hz
      obtain ⟨e,g⟩ := (pairEquality E H _ _ _ _ _ _ ((pairAbsolute tr x y z).mp q)
        ((pairAbsolute tr u t z).mp r)).mp rfl
      rw [show x = u from Subtype.ext e,show y = t from Subtype.ext g]
      exact ⟨hu,ht⟩
    · rintro ⟨hx,h⟩
      obtain ⟨z,hz⟩ := pair x y
      exact ⟨z,(law z).mpr ⟨x,hx,y,h,hz⟩,hz⟩
  have law' (x) (hx : rel E B x d) (y) := (val x y).trans (and_iff_right hx)
  have single (x) (hx : rel E B x d) : ∃! y, graphValue (rel E B) f x y :=
    (existsUnique_congr (law' x hx)).mpr (fn x hx)
  refine ⟨f,⟨⟨fun x => ⟨fun hx => (single x hx).exists,?_⟩,single⟩,?_⟩,law'⟩
  · rintro ⟨y,hy⟩
    exact ((val x y).mp hy).1
  · intro z hz
    obtain ⟨x,hx,y,_,q⟩ := (law z).mp hz
    exact ⟨x,hx,y,q⟩

def fiberForm {n} (p : Rel n) : Rel (n+1) :=
  Core.univ ((Core.mem none (some none)).iff
    (Core.mem none (some (some (some 0))) ⊓
      Core.applyReplacement p (some (some none)) none (fun i => some (some (some i.succ)))))

lemma fiberLaw {n} (p : Rel n) (v : Fin n → M) (b x t : M) :
    instanceRel E (fiberForm p) (Fin.cons b v) x t ↔
    ∀ y, E y t ↔ E y b ∧ instanceRel E p v x y := by
  simp only [fiberForm,instanceRel,sat_all,Core.Truth.sat_iff,sat_inf,memClause,sat_apply,
    Option.elim,Fin.cons_zero,Function.comp_def,Fin.cons_succ]

/- Collection bounds all the witnesses. Separation cuts out the fibers inside that bound,
then Replacement and Choice give a single graph in the transitive model. -/
lemma selectWitness (H : modelsZF E) (tr : transSet E B) [Nonempty (Part E B)]
    (m : modelsMinus (rel E B)) {n} (p : Rel n) (v : Fin n → Part E B)
    (d : Part E B) (tot : ∀ x, rel E B x d → ∃ y, instanceRel (rel E B) p v x y) :
    ∃ f, graphOn (rel E B) f d ∧ ∀ x, rel E B x d →
      ∃ y, graphValue (rel E B) f x y ∧ instanceRel (rel E B) p v x y := by
  obtain ⟨b,hb⟩ := m.2.2.2.2.2.2.2.2.2 p v d tot
  have fn (x) (_ : rel E B x d) :
      ∃! t, instanceRel (rel E B) (fiberForm p) (Fin.cons b v) x t := by
    let q : Form (Option (Fin (n+1))) :=
      Core.applyReplacement p (some 0) none (fun i => some i.succ)
    obtain ⟨t,ht⟩ := (separationSemantics (rel E B) q).mp
      (m.2.2.2.2.2.2.2.1 q) b (Fin.cons x v)
    have law : ∀ y, rel E B y t ↔ rel E B y b ∧ instanceRel (rel E B) p v x y := by
      simpa only [q,sat_apply,Function.comp_def,Option.elim,Fin.cons_zero,Fin.cons_succ] using ht
    refine ⟨t,(fiberLaw p v b x t).mpr law,fun u hu => ?_⟩
    exact (extensionalitySemantics (rel E B)).mp m.1 u t
      fun y => ((fiberLaw p v b x u).mp hu y).trans (law y).symm
  obtain ⟨g,hg,val⟩ := internalGraph H tr m (fiberForm p) (Fin.cons b v) d fn
  have law (x) (hx : rel E B x d) (t) (ht : graphValue (rel E B) g x t) :=
    (fiberLaw p v b x t).mp ((val x hx t).mp ht)
  have ne (x) (hx : rel E B x d) (t) (ht : graphValue (rel E B) g x t) :
      ∃ y, rel E B y t := by
    obtain ⟨y,hy,h⟩ := hb x hx
    exact ⟨y,(law x hx t ht y).mpr ⟨hy,h⟩⟩
  obtain ⟨f,hf,pick⟩ := (choiceSemantics (rel E B)).mp m.2.2.2.2.2.2.1 d g ⟨hg,ne⟩
  refine ⟨f,hf,fun x hx => ?_⟩
  obtain ⟨t,ht⟩ := (hg.1.1 x).mp hx
  obtain ⟨y,hy,h⟩ := pick x hx t ht
  exact ⟨y,h,((law x hx t ht y).mp hy).2⟩

noncomputable def witnessForm {n} (p : Form (Option (Fin n))) : Rel n :=
  Formula.iExs (Fin n) ((Formula.iInf fun i : Fin n =>
    Core.eval (.inl (some (some i))) (.inl (some none)) (.inr i)) ⊓
      Formula.relabel (fun i => i.elim (.inl none) Sum.inr) p)

lemma witnessLaw {n} (p : Form (Option (Fin n))) (f : Fin n → M) (x y : M) :
    instanceRel E (witnessForm p) f x y ↔
      ∃ s : Fin n → M, (∀ i, graphValue E (f i) x (s i)) ∧
        Core.satisfies E p (fun i => i.elim y s) := by
  let _ := interpret E
  unfold instanceRel witnessForm Core.satisfies
  rw [Formula.realize_iExs]
  apply exists_congr
  intro s
  rw [Formula.realize_inf,Formula.realize_iInf,Formula.realize_relabel]
  refine and_congr (forall_congr' fun i => sat_eval (E := E) _ _ _ _) ?_
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

def totalForm {n} (p : Rel n) : Rel n :=
  (Formula.relabel some (Core.exist p)).imp p

lemma totalLaw {n} (p : Rel n) (v : Fin n → M) (x y : M) :
    instanceRel E (totalForm p) v x y ↔
      ((∃ z, instanceRel E p v x z) → instanceRel E p v x y) := by
  let _ := interpret E
  simp only [totalForm,instanceRel,Core.satisfies,Formula.realize_imp,
    Formula.realize_relabel,existClause,Function.comp_def,Option.elim]

lemma witnesses (H : modelsZF E) (D : Domain E k K B)
    {n} (p : Form (Option (Fin n))) (f : Fin n → M) (hf : ∀ i, E (f i) B) :
    ∃ g, E g B ∧ graphOn E g k ∧ ∀ ξ, E ξ k →
      ∀ s : Fin n → Part E B, (∀ i, graphValue E (f i) ξ (s i).val) →
      (∀ i, graphOn E (f i) k) →
      inside E {x | E x B} (Core.exist p) s →
      ∃ y : Part E B, graphValue E g ξ y.val ∧
        inside E {x | E x B} p (fun i => i.elim y s) := by
  let d : Part E B := ⟨k,D.2.2.1⟩
  let _ : Nonempty (Part E B) := ⟨d⟩
  let v : Fin n → Part E B := fun i => ⟨f i,hf i⟩
  have tot (x) (_ : rel E B x d) :
      ∃ y, instanceRel (rel E B) (totalForm (witnessForm p)) v x y := by
    by_cases h : ∃ z, instanceRel (rel E B) (witnessForm p) v x z
    · obtain ⟨z,hz⟩ := h
      exact ⟨z,(totalLaw _ _ _ _).mpr fun _ => hz⟩
    · exact ⟨d,(totalLaw _ _ _ _).mpr fun e => (h e).elim⟩
  obtain ⟨g,hg,sel⟩ := selectWitness H D.1 (D.2.2.2.2.2.2 inferInstance)
    (totalForm (witnessForm p)) v d tot
  refine ⟨g.val,g.property,(graphAbsolute D.1 g d).mp hg,fun ξ hξ s hs onF he => ?_⟩
  let x : Part E B := ⟨ξ,D.2.2.2.1 ξ hξ⟩
  obtain ⟨y,hy,h⟩ := sel x hξ
  obtain ⟨z,hz⟩ := (sat_ex (E := rel E B) s p).mp he
  have ex : ∃ z, instanceRel (rel E B) (witnessForm p) v x z :=
    ⟨z,(witnessLaw p v x z).mpr ⟨s,fun i => (evalAbsolute D.1 (v i) x (s i)).mpr (hs i),hz⟩⟩
  obtain ⟨t,ht,hp⟩ := (witnessLaw p v x y).mp ((totalLaw _ v x y).mp h ex)
  have e : t = s := funext fun i => Subtype.ext (((onF i).1.2 ξ hξ).unique
    ((evalAbsolute D.1 (v i) x (t i)).mp (ht i)) (hs i))
  subst t
  exact ⟨y,(evalAbsolute D.1 g x y).mp hy,hp⟩

variable {F N π e : M}

/- The code is a set in B. The external evaluation function only reads this graph. -/
structure Rep (E : M → M → Prop) (k B : M) where
  code : M
  mem : E code B
  fn : graphOn E code k
  atIndex : Part E k → Part E B
  law : ∀ x, graphValue E code x.val (atIndex x).val

omit [Nonempty M] in
lemma represent (tr : transSet E B) {f : M} (hf : E f B) (fn : graphOn E f k) :
    ∃ r : Rep E k B, r.code = f := by
  have h (x : Part E k) : ∃ y : Part E B, graphValue E f x.val y.val := by
    obtain ⟨y,z,hz,q⟩ := (fn.1.1 x.val).mp x.property
    exact ⟨⟨y,(coordsIn tr (tr _ hf _ hz) q).2⟩,z,hz,q⟩
  exact ⟨⟨f,hf,fn,fun x => (h x).choose,fun x => (h x).choose_spec⟩,rfl⟩

def Test (E : M → M → Prop) (k A t : M) (P : Part E k → Prop) :=
  E t A ∧ setIncl E t k ∧ ∀ x : Part E k, E x.val t ↔ P x

def Trace (E : M → M → Prop) (k A U : M) (P : Part E k → Prop) (Q : Prop) :=
  ∃ t, Test E k A t P ∧ (Q ↔ E t U)

variable {α : Type}

omit [Nonempty M] in
lemma testOf (D : Domain E k K B) (hA : ∀ a, E a A ↔ E a B ∧ setIncl E a k)
    [Finite α] (p : Form α) (r : α → Rep E k B) :
    ∃ t, Test E k A t (fun x => inside E {y | E y B} p (fun i => (r i).atIndex x)) := by
  obtain ⟨n,⟨g⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨t,ht,h⟩ := testsExist D hA (Formula.relabel g p)
    (fun i => (r (g.symm i)).code) (fun i => (r _).mem)
  refine ⟨t,ht,((hA t).mp ht).2,fun x => ?_⟩
  let s := fun i => (r (g.symm i)).atIndex x
  have eq : inside E {y | E y B} (Formula.relabel g p) s ↔
      inside E {y | E y B} p (fun i => (r i).atIndex x) := by
    let _ := interpret (rel E B)
    change (Formula.relabel g p).Realize s ↔ p.Realize (fun i => (r i).atIndex x)
    simp only [Formula.realize_relabel,Function.comp_def,s,Equiv.symm_apply_apply]
  refine (h x.val).trans ⟨?_,fun u => ⟨x.property,s,fun i => (r _).law x,eq.mpr u⟩⟩
  rintro ⟨_,v,hv,hp⟩
  have vs : v = s := funext fun i => Subtype.ext
    (((r (g.symm i)).fn.1.2 x.val x.property).unique (hv i) ((r _).law x))
  exact eq.mp (vs ▸ hp)

lemma counterRep (H : modelsZF E) (D : Domain E k K B) [Finite α]
    (p : Form (Option α)) (r : α → Rep E k B) :
    ∃ g : Rep E k B, ∀ x : Part E k,
      (∃ y : Part E B, inside E {z | E z B} p
        (fun i => i.elim y (fun j => (r j).atIndex x))) →
      inside E {z | E z B} p (fun i => i.elim (g.atIndex x) (fun j => (r j).atIndex x)) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
  let q := Formula.relabel (Option.map e) p
  obtain ⟨f,hf,fn,h⟩ := witnesses H D q (fun i => (r (e.symm i)).code) (fun i => (r _).mem)
  obtain ⟨g,rfl⟩ := represent D.1 hf fn
  refine ⟨g,fun x => ?_⟩
  let s := fun i => (r (e.symm i)).atIndex x
  let _ : Nonempty (Part E B) := ⟨g.atIndex x⟩
  have law (y : Part E B) : Core.satisfies (rel E B) q (fun i => i.elim y s) ↔
      inside E {z | E z B} p (fun i => i.elim y (fun j => (r j).atIndex x)) := by
    let _ := interpret (rel E B)
    change (Formula.relabel (Option.map e) p).Realize (fun i => i.elim y s) ↔ p.Realize (fun i => i.elim y (fun j => (r j).atIndex x))
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> simp [s,Option.elim]
  rintro ⟨y,hy⟩
  obtain ⟨z,hz,hp⟩ := h x.val x.property s (fun i => (r _).law x) (fun i => (r _).fn)
    ((sat_ex (E := rel E B) s q).mpr ⟨y,(law y).mpr hy⟩)
  have eq : z = g.atIndex x := Subtype.ext ((fn.1.2 x.val x.property).unique hz (g.law x))
  exact eq ▸ (law z).mp hp

/- For the formula induction we need only the two atomic cases and surjectivity.
The collapse supplies these facts in collapseProjection below. -/
structure Context (E : M → M → Prop) (k K B A e U N : M)
    (c : Rep E k B → Part E N) [Nonempty M] : Prop where
  reg : Patterns.Reg E k
  samples : Patterns.Samples E k A e U
  dom : Domain E k K B
  alg : ∀ a, E a A ↔ E a B ∧ setIncl E a k
  onto : Function.Surjective c
  eq : ∀ r s, Trace E k A U (fun x => r.atIndex x = s.atIndex x) (c r = c s)
  mem : ∀ r s, Trace E k A U (fun x => rel E B (r.atIndex x) (s.atIndex x))
    (rel E N (c r) (c s))

variable {c : Rep E k B → Part E N} (C : Context E k K B A e U N c)
include C

lemma impTrace {P Q : Part E k → Prop} {a b : Prop}
    (p : Trace E k A U P a) (q : Trace E k A U Q b)
    (t : ∃ t, Test E k A t (fun x => P x → Q x)) :
    Trace E k A U (fun x => P x → Q x) (a → b) := by
  obtain ⟨i,hi,pi⟩ := p
  obtain ⟨j,hj,qj⟩ := q
  obtain ⟨l,hl⟩ := t
  obtain ⟨x,hx,u,v,w⟩ := Patterns.testThree C.reg C.samples hi.1 hj.1 hl.1
  exact ⟨l,hl,(imp_congr (pi.trans (u.trans (hi.2.2 ⟨x,hx⟩)))
    (qj.trans (v.trans (hj.2.2 ⟨x,hx⟩)))).trans (w.trans (hl.2.2 ⟨x,hx⟩)).symm⟩

lemma allTrace (P : Part E k → Part E B → Prop) (Q : Part E N → Prop)
    (ih : ∀ r, Trace E k A U (fun x => P x (r.atIndex x)) (Q (c r)))
    (t : ∃ t, Test E k A t (fun x => ∀ y, P x y))
    (w : ∃ r : Rep E k B, ∀ x, (∃ y, ¬ P x y) → ¬ P x (r.atIndex x)) :
    Trace E k A U (fun x => ∀ y, P x y) (∀ y, Q y) := by
  obtain ⟨i,hi⟩ := t
  have point (r : Rep E k B) : ∃ x, (E i U ↔ ∀ y, P x y) ∧ (Q (c r) ↔ P x (r.atIndex x)) := by
    obtain ⟨j,hj,h⟩ := ih r
    obtain ⟨x,hx,u,v,_⟩ := Patterns.testThree C.reg C.samples hi.1 hj.1 hi.1
    exact ⟨⟨x,hx⟩,u.trans (hi.2.2 ⟨x,hx⟩),h.trans (v.trans (hj.2.2 ⟨x,hx⟩))⟩
  refine ⟨i,hi,⟨fun h => ?_,fun h y => ?_⟩⟩
  · obtain ⟨r,hr⟩ := w
    obtain ⟨x,u,v⟩ := point r
    exact u.mpr fun y => by_contra fun hy => hr x ⟨y,hy⟩ (v.mp (h _))
  · obtain ⟨r,rfl⟩ := C.onto y
    obtain ⟨x,u,v⟩ := point r
    exact v.mpr (u.mp h _)

omit C in
def openLast {m} (p : L.BoundedFormula α (m+1)) : Form (Option (α ⊕ Fin m)) :=
  Formula.relabel (Sum.elim (some ∘ Sum.inl)
    (Fin.lastCases none (fun i => some (.inr i)))) p.toFormula

omit C [Nonempty M] in
lemma lastLaw {m} (p : L.BoundedFormula α (m+1)) (s : α ⊕ Fin m → M) (y : M) :
    letI := interpret E
    (openLast p).Realize (fun i => i.elim y s) ↔
      p.Realize (s ∘ Sum.inl) (Fin.snoc (s ∘ Sum.inr) y) := by
  let _ := interpret E
  simp only [openLast,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp [Option.elim]

omit C [Nonempty M] in
lemma varTerm {β : Type} (t : L.Term β) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i,rfl⟩
  | func f => nomatch f

/- For a universal quantifier, counterRep selects a counterexample wherever one exists.
The sampling property then reduces the transfer to tests at a common coordinate. -/
lemma matrixTrace [Finite α] {m} (p : L.BoundedFormula α m)
    (r : α ⊕ Fin m → Rep E k B) :
    letI := interpret (rel E B)
    letI := interpret (rel E N)
    Trace E k A U (fun x => p.toFormula.Realize (fun i => (r i).atIndex x))
      (p.toFormula.Realize (c ∘ r)) := by
  let _ := interpret (rel E B)
  let _ := interpret (rel E N)
  induction p with
  | falsum =>
    obtain ⟨t,ht⟩ := testOf C.dom C.alg (⊥ : Form _) r
    refine ⟨t,ht,⟨fun h => False.elim h,fun h => ?_⟩⟩
    obtain ⟨x,hx,u,_⟩ := Patterns.testThree C.reg C.samples ht.1 ht.1 ht.1
    exact (ht.2.2 ⟨x,hx⟩).mp (u.mp h)
  | equal t u =>
    obtain ⟨i,rfl⟩ := varTerm t
    obtain ⟨j,rfl⟩ := varTerm u
    exact C.eq (r i) (r j)
  | rel l ts =>
    let i := Fin.cast l.down.symm 0
    let j := Fin.cast l.down.symm 1
    obtain ⟨a,ha⟩ := varTerm (ts i)
    obtain ⟨b,hb⟩ := varTerm (ts j)
    simp only [BoundedFormula.toFormula,Formula.realize_rel]
    change Trace E k A U (fun x => rel E B ((ts i).realize (fun z => (r z).atIndex x))
      ((ts j).realize (fun z => (r z).atIndex x)))
      (rel E N ((ts i).realize (c ∘ r)) ((ts j).realize (c ∘ r)))
    rw [ha,hb]
    exact C.mem (r a) (r b)
  | imp p q ip iq =>
    exact impTrace C (ip r) (iq r) (testOf C.dom C.alg (p.imp q).toFormula r)
  | @all m p ih =>
    let s := fun x : Part E k => fun i => (r i).atIndex x
    let P := fun x y => p.Realize (s x ∘ Sum.inl) (Fin.snoc (s x ∘ Sum.inr) y)
    let Q := fun y => p.Realize ((c ∘ r) ∘ Sum.inl) (Fin.snoc ((c ∘ r) ∘ Sum.inr) y)
    simp only [BoundedFormula.realize_toFormula,BoundedFormula.realize_all]
    apply allTrace C P Q
    · intro g
      let v := Sum.elim (r ∘ Sum.inl) (Fin.snoc (r ∘ Sum.inr) g)
      have h := ih v
      have a (x : Part E k) : (fun i => (v i).atIndex x) ∘ Sum.inr =
          Fin.snoc (s x ∘ Sum.inr) (g.atIndex x) := by
        funext i
        cases i using Fin.lastCases <;> simp [v,s]
      have b : (c ∘ v) ∘ Sum.inr = Fin.snoc ((c ∘ r) ∘ Sum.inr) (c g) := by
        funext i
        cases i using Fin.lastCases <;> simp [v]
      simp only [BoundedFormula.realize_toFormula,a,b] at h
      exact h
    · have h := testOf C.dom C.alg p.all.toFormula r
      unfold Core.inside truth at h
      simp only [BoundedFormula.realize_toFormula,BoundedFormula.realize_all] at h
      exact h
    · obtain ⟨g,h⟩ := counterRep C.reg.H C.dom (openLast p).not r
      refine ⟨g,fun x hx => ?_⟩
      obtain ⟨y,hy⟩ := hx
      intro hp
      exact h x ⟨y,fun e => hy ((lastLaw (E := rel E B) p (s x) y).mp e)⟩
        ((lastLaw (E := rel E B) p (s x) _).mpr hp)

lemma formulaTrace (p : Form α) (r : α → Rep E k B) :
    Trace E k A U (fun x => Core.inside E {z | E z B} p (fun i => (r i).atIndex x))
      (Core.inside E {z | E z N} p (c ∘ r)) := by
  classical
  let _ := interpret (rel E B)
  let _ := interpret (rel E N)
  let q : Form p.freeVarFinset := p.restrictFreeVar id
  let s := Sum.elim (fun i : p.freeVarFinset => r i.val) (Fin.elim0 : Fin 0 → Rep E k B)
  have h := matrixTrace C q s
  simp only [BoundedFormula.realize_toFormula] at h
  have law {T : Type w} [L.Structure T] (f : Rep E k B → T) :
      BoundedFormula.Realize q (f ∘ s ∘ Sum.inl) (f ∘ s ∘ Sum.inr) ↔ p.Realize (f ∘ r) := by
    rw [show f ∘ s ∘ Sum.inr = (default : Fin 0 → T) from Subsingleton.elim _ _]
    exact BoundedFormula.realize_restrictFreeVar (φ := p) (f := id) (v := f ∘ s ∘ Sum.inl)
      (f ∘ r) (fun _ => rfl)
  have a (x : Part E k) := law (fun g => g.atIndex x)
  have b := law c
  simp only [Function.comp_def] at a b h
  simp only [a,b] at h
  exact h

lemma los (hF : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (map : ∀ r y, graphValue E π r.code y → (c r).val = y) : Los E k B A U F N π := by
  intro n p f v hf hv
  have rr (i) : ∃ r : Rep E k B, r.code = f i :=
    represent C.dom.1 ((hF _).mp (hf i)).1 ((hF _).mp (hf i)).2
  let r := fun i => (rr i).choose
  have rf (i) : (r i).code = f i := (rr i).choose_spec
  have eq : c ∘ r = v := funext fun i => Subtype.ext (map (r i) _ (by rw [rf]; exact hv i))
  obtain ⟨t,ht,h⟩ := formulaTrace C p r
  rw [eq] at h
  refine ⟨t,ht.1,fun x => ?_,h⟩
  constructor
  · intro hx
    let u : Part E k := ⟨x,ht.2.1 x hx⟩
    refine ⟨u.property,fun i => (r i).atIndex u,fun i => ?_,(ht.2.2 u).mp hx⟩
    rw [← rf]
    exact (r i).law u
  · rintro ⟨hx,s,hs,hp⟩
    let u : Part E k := ⟨x,hx⟩
    have e : s = fun i => (r i).atIndex u := by
      funext i
      apply Subtype.ext
      exact ((r i).fn.1.2 x hx).unique (by rw [rf]; exact hs i) ((r i).law u)
    rw [e] at hp
    exact (ht.2.2 u).mpr hp

lemma elementary (p : Form α) (v : α → Part E B) (u : α → Part E N)
    (h : ∀ i, ∃ r : Rep E k B, c r = u i ∧ ∀ x, r.atIndex x = v i) :
    Core.inside E {z | E z B} p v ↔ Core.inside E {z | E z N} p u := by
  let r := fun i => (h i).choose
  have eq : c ∘ r = u := funext fun i => (h i).choose_spec.1
  obtain ⟨t,ht,hp⟩ := formulaTrace C p r
  obtain ⟨x,hx,w,_⟩ := Patterns.testThree C.reg C.samples ht.1 ht.1 ht.1
  have e : (fun i => (r i).atIndex ⟨x,hx⟩) = v :=
    funext fun i => (h i).choose_spec.2 _
  have law := (hp.trans (w.trans (ht.2.2 ⟨x,hx⟩))).symm
  simpa only [eq,e] using law

/- Keep the sampling property of the local filter construction so we can realize
any three Boolean decisions at the same index. -/
omit C in
lemma sampledFilter (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (hi : Core.satisfies E (stronglyInaccessible ()) (fun _ => k))
    (tp : Core.satisfies E (treeProperty ()) (fun _ => k)) (D : Domain E k K B) :
    ∃ A U e, (∀ a, E a A ↔ E a B ∧ setIncl E a k) ∧ Local.result E k A U ∧
      Patterns.Samples E k A e U := by
  obtain ⟨A,hA⟩ := cut H B (fun a => setIncl E a k)
    (Core.subset none (some (0 : Fin 1))) (fun _ => k) (by
      intro a
      simp only [Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim,setIncl])
  have R := Patterns.regularData H ac hi
  have L := algebra D hA
  obtain ⟨e,he,re,ie⟩ := (algebraSize H D hA).2.1
  obtain ⟨U,S⟩ := Patterns.sampleSets R tp he re ie
  obtain ⟨pr,mx⟩ := Patterns.maximal R S L
  exact ⟨A,U,e,hA,⟨pr,mx,fun _ sub sm => Patterns.intersections R S sub sm ie,
    fun _ ha => Patterns.uniform R S L ha⟩,S⟩

/- Extract exactly the hypotheses needed for localEmbedding from a closed hull,
retaining the collapse graph for tracking additional parameters. -/
omit C in
lemma domainOfHull {o p h : M} {D : Machine E o} {P : Core.Truth.Programs}
    (res : Closed.Result E D P k K p h) :
    ∃ X r B j, Omega.incl E p X ∧
      (∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y) ∧ Collapse.setIso E X r B j ∧
      graphValue E j k k ∧ (∀ x, E x k → graphValue E j x x) ∧
      (∀ x, E x K → graphValue E j x x) ∧ Domain E k K B := by
  obtain ⟨_,X,r,B,j,_,_,_,_,sub,_,_,_,_,er,iso,card,fk,fx,fK,cl,hk,ik,iK,minus⟩ := res
  exact ⟨X,r,B,j,sub,er,iso,fk,fx,fK,fun x hx y hy => iso.2.1 x hx y hy,
    card,hk,ik,iK,cl,minus⟩

omit C in
lemma constantRep (H : modelsZF E) (D : Domain E k K B) (a : Part E B) :
    ∃ r : Rep E k B, ∀ x, r.atIndex x = a := by
  let _ : Nonempty (Part E B) := ⟨a⟩
  let d : Part E B := ⟨k,D.2.2.1⟩
  let p : Rel 1 := Core.eq none (some (some 0))
  have fn (x) (_ : rel E B x d) : ∃! y, instanceRel (rel E B) p (fun _ => a) x y :=
    ⟨a,show a = a from rfl,fun _ h => h⟩
  obtain ⟨f,hf,h⟩ := internalGraph H D.1 (D.2.2.2.2.2.2 inferInstance) p (fun _ => a) d fn
  have onF := (graphAbsolute D.1 f d).mp hf
  refine ⟨⟨f.val,f.property,onF,fun _ => a,fun x => ?_⟩,fun x => rfl⟩
  let i : Part E B := ⟨x.val,D.1 _ d.property _ x.property⟩
  exact (evalAbsolute D.1 f i a).mp ((h i x.property a).mpr (show a = a from rfl))

def Diag (E : M → M → Prop) (k π a b : M) :=
  ∃ f, graphValue E π f b ∧ ∀ ξ, E ξ k → graphValue E f ξ a

def diagForm : Rel 2 :=
  Core.exist (Core.eval (some (some (some 0))) none (some none) ⊓
    Core.ball (some (some (some 1))) (Core.eval (some none) none (some (some (some none)))))

omit C in
lemma diagLaw (k π a b : M) :
    instanceRel E diagForm ![π,k] a b ↔ Diag E k π a b := by
  simp only [diagForm,instanceRel,sat_ex,sat_inf,Core.ball,sat_all,sat_imp,memClause,
    sat_eval,Option.elim,Diag]
  rfl

lemma diagValue (hF : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (hπ : graphOn E π F) (map : ∀ r y, graphValue E π r.code y → (c r).val = y)
    (a b : M) (h : Diag E k π a b) :
    E a B ∧ E b N ∧ ∃ r : Rep E k B, (c r).val = b ∧ ∀ x, (r.atIndex x).val = a := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨hb,fn⟩ := (hF f).mp ((hπ.1.1 f).mpr ⟨b,hf⟩)
  obtain ⟨r,rfl⟩ := represent C.dom.1 hb fn
  have val (x : Part E k) := (fn.1.2 x.val x.property).unique (r.law x) (u _ x.property)
  obtain ⟨i,hi⟩ := C.reg.ne
  have eq := map r b hf
  exact ⟨val ⟨i,hi⟩ ▸ (r.atIndex ⟨i,hi⟩).property,eq ▸ (c r).property,r,eq,val⟩

lemma diagonal (hF : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (hπ : graphOn E π F) (map : ∀ r y, graphValue E π r.code y → (c r).val = y) :
    ∃ j, graphOn E j B ∧ (∀ a b, graphValue E j a b ↔ Diag E k π a b) ∧
      (∀ a b, graphValue E j a b → E b N) ∧
      ∀ {β : Type} (p : Form β) (v : β → Part E B) (u : β → Part E N),
        (∀ i, graphValue E j (v i).val (u i).val) →
        (Core.inside E {x | E x B} p v ↔ Core.inside E {x | E x N} p u) := by
  have fn (a) (ha : E a B) : ∃! b, Diag E k π a b := by
    obtain ⟨r,hr⟩ := constantRep C.reg.H C.dom ⟨a,ha⟩
    obtain ⟨b,hb⟩ := (hπ.1.1 r.code).mp ((hF _).mpr ⟨r.mem,r.fn⟩)
    refine ⟨b,⟨r.code,hb,fun i hi => ?_⟩,fun y hy => ?_⟩
    · have h := r.law ⟨i,hi⟩
      rw [hr] at h
      exact h
    · obtain ⟨_,_,s,eq,val⟩ := diagValue C hF hπ map a y hy
      obtain ⟨t,ht,w⟩ := C.eq s r
      obtain ⟨x,hx,u,_⟩ := Patterns.testThree C.reg C.samples ht.1 ht.1 ht.1
      have same := w.mpr (u.mpr ((ht.2.2 ⟨x,hx⟩).mpr
        ((Subtype.ext (val ⟨x,hx⟩) : s.atIndex ⟨x,hx⟩ = ⟨a,ha⟩).trans (hr _).symm)))
      exact eq.symm.trans ((congrArg Subtype.val same).trans (map r b hb))
  obtain ⟨j,hj,law⟩ := Patterns.makeGraph C.reg.H B (Diag E k π) diagForm ![π,k]
    (diagLaw k π) fn
  have d (a b) := (law a b).trans (and_iff_right_of_imp
    fun h => (diagValue C hF hπ map a b h).1)
  refine ⟨j,hj,d,fun a b h => (diagValue C hF hπ map a b ((d a b).mp h)).2.1,?_⟩
  intro β p v u h
  apply elementary C p v u
  intro i
  obtain ⟨_,_,r,eq,val⟩ := diagValue C hF hπ map _ _ ((d _ _).mp (h i))
  exact ⟨r,Subtype.ext eq,fun x => Subtype.ext (val x)⟩

omit C

def Large (E : M → M → Prop) (k U : M) (P : Part E k → Prop) :=
  ∃ t, E t U ∧ ∀ x : Part E k, E x.val t → P x

structure Data (E : M → M → Prop) (k K B A e U F : M) [Nonempty M] : Prop where
  reg : Patterns.Reg E k
  samples : Patterns.Samples E k A e U
  dom : Domain E k K B
  alg : ∀ a, E a A ↔ E a B ∧ setIncl E a k
  result : Local.result E k A U
  reps : ∀ f, E f F ↔ E f B ∧ graphOn E f k

variable (D : Data E k K B A e U F)
include D

lemma largeTogether {P Q R : Part E k → Prop} (p : Large E k U P) (q : Large E k U Q)
    (h : ∀ x, P x → Q x → R x) : Large E k U R := by
  obtain ⟨a,ha,pa⟩ := p
  obtain ⟨b,hb,qb⟩ := q
  obtain ⟨d,hd,w⟩ := D.result.1.2.2.2.2 a b ha hb
  exact ⟨d,hd,fun x hx => h x (pa x ((w _).mp hx).1) (qb x ((w _).mp hx).2)⟩

lemma largeTrace {P : Part E k → Prop} {Q : Prop} (t : ∃ t, Test E k A t P)
    (h : Q ↔ Large E k U P) : Trace E k A U P Q := by
  obtain ⟨a,ha⟩ := t
  refine ⟨a,ha,h.trans ⟨?_,fun u => ⟨a,u,fun x hx => (ha.2.2 x).mp hx⟩⟩⟩
  rintro ⟨b,hb,pb⟩
  refine D.result.1.2.2.2.1 b a hb ha.1 (fun x hx => ?_)
  have hk := ((D.alg b).mp (D.samples.sub b hb)).2 x hx
  exact (ha.2.2 ⟨x,hk⟩).mpr (pb ⟨x,hk⟩ hx)

omit D in
def pointRel (E : M → M → Prop) (m : Bool) (x y : M) :=
  if m then E x y else x = y

def compares (E : M → M → Prop) (U : M) (m : Bool) (f g : M) :=
  ∃ t, E t U ∧ ∀ i, E i t → ∃ x y, graphValue E f i x ∧ graphValue E g i y ∧ pointRel E m x y

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up2" x:max => some (some x)
local notation "up4" x:max => some (some (some (some x)))

def compareForm (m : Bool) (u f g : α) : Form α :=
  Core.bex u (Core.ball v0 (Core.exist (Core.exist
    (Core.eval (up4 f) v2 v1 ⊓ Core.eval (up4 g) v2 v0 ⊓
      (if m then Core.mem v1 v0 else Core.eq v1 v0)))))

omit D in
lemma compareLaw (m : Bool) (u f g : α) (v : α → M) :
    Core.satisfies E (compareForm m u f g) v ↔ compares E (v u) m (v f) (v g) := by
  cases m <;> simp only [compareForm,Core.bex,Core.ball,sat_all,sat_imp,sat_ex,sat_inf,
    sat_eval,memClause,sat_eq,Option.elim,compares,pointRel,Bool.false_eq_true,and_assoc,↓reduceIte]

lemma compareLarge (m : Bool) (r s : Rep E k B) :
    compares E U m r.code s.code ↔ Large E k U
      (fun i => pointRel E m (r.atIndex i).val (s.atIndex i).val) := by
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨t,ht,fun i hi => ?_⟩
    obtain ⟨x,y,hx,hy,w⟩ := h i.val hi
    rw [(r.fn.1.2 i.val i.property).unique hx (r.law i),
        (s.fn.1.2 i.val i.property).unique hy (s.law i)] at w
    exact w
  · rintro ⟨t,ht,h⟩
    refine ⟨t,ht,fun i hi => ?_⟩
    let x : Part E k := ⟨i,((D.alg t).mp (D.samples.sub _ ht)).2 i hi⟩
    exact ⟨_,_,r.law x,s.law x,h x hi⟩

lemma asRep {f} (h : E f F) : ∃ r : Rep E k B, r.code = f :=
  represent D.dom.1 ((D.reps f).mp h).1 ((D.reps f).mp h).2

lemma reflexive {f} (h : E f F) : compares E U false f f := by
  obtain ⟨r,rfl⟩ := asRep D h
  exact (compareLarge D false r r).mpr ⟨k,D.result.1.2.1,fun _ _ => rfl⟩

lemma substituteLeft {f g t} (m : Bool) (hf : E f F) (hg : E g F) (ht : E t F)
    (eq : compares E U false f g) (h : compares E U m f t) : compares E U m g t := by
  obtain ⟨r,rfl⟩ := asRep D hf
  obtain ⟨s,rfl⟩ := asRep D hg
  obtain ⟨v,rfl⟩ := asRep D ht
  exact (compareLarge D m s v).mpr (largeTogether D ((compareLarge D false r s).mp eq)
    ((compareLarge D m r v).mp h) (fun i e p =>
      (show (r.atIndex i).val = (s.atIndex i).val from e) ▸ p))

lemma substituteRight {f g t} (m : Bool) (hf : E f F) (hg : E g F) (ht : E t F)
    (eq : compares E U false f g) (h : compares E U m t f) : compares E U m t g := by
  obtain ⟨r,rfl⟩ := asRep D hf
  obtain ⟨s,rfl⟩ := asRep D hg
  obtain ⟨v,rfl⟩ := asRep D ht
  exact (compareLarge D m v s).mpr (largeTogether D ((compareLarge D false r s).mp eq)
    ((compareLarge D m v r).mp h) (fun i e p =>
      (show (r.atIndex i).val = (s.atIndex i).val from e) ▸ p))

def ClassOf (E : M → M → Prop) (F U f a : M) :=
  ∀ g, E g a ↔ E g F ∧ compares E U false f g

def classForm : Rel 2 :=
  Core.univ ((Core.mem v0 v1).iff (Core.mem v0 (some (up2 0)) ⊓
    compareForm false (some (up2 1)) v2 v0))

lemma classGraph :
    ∃ q, graphOn E q F ∧ ∀ f a, graphValue E q f a ↔ E f F ∧ ClassOf E F U f a := by
  apply Patterns.makeGraph D.reg.H F (ClassOf E F U) classForm ![F,U]
  · intro f a
    simp only [instanceRel,classForm,sat_all,Core.Truth.sat_iff,sat_inf,compareLaw,
      memClause,Option.elim,ClassOf]
    rfl
  · intro f _
    obtain ⟨a,ha⟩ := cut D.reg.H F (compares E U false f)
      (compareForm false (some (0 : Fin 2)) (some 1) v0) ![U,f] (by
        intro g
        simp only [compareLaw,Option.elim]
        rfl)
    exact ⟨a,ha,fun b hb => extSet D.reg.H fun t => (hb t).trans (ha t).symm⟩

lemma sameClass {f g} (hf : E f F) (hg : E g F)
    (ha : ClassOf E F U f a) (hb : ClassOf E F U g b) :
    a = b ↔ compares E U false f g := by
  constructor
  · rintro rfl
    exact ((ha g).mp ((hb g).mpr ⟨hg,reflexive D hg⟩)).2
  · intro eq
    have sym := substituteLeft D false hf hg hf eq (reflexive D hf)
    apply extSet D.reg.H
    intro t
    exact (ha t).trans ((and_congr_right fun ht =>
      ⟨substituteLeft D false hf hg ht eq,substituteLeft D false hg hf ht sym⟩).trans
      (hb t).symm)

variable {q Q R : M}

structure Quot (E : M → M → Prop) (F U q Q R : M) : Prop where
  fn : graphOn E q F
  ran : isRange E q Q
  eq : ∀ f g a b, graphValue E q f a → graphValue E q g b →
    (a = b ↔ compares E U false f g)
  mem : ∀ f g a b, graphValue E q f a → graphValue E q g b →
    (graphValue E R a b ↔ compares E U true f g)

def related (E : M → M → Prop) (U a b : M) :=
  ∃ f, E f a ∧ ∃ g, E g b ∧ compares E U true f g

def relForm (u a b : α) :=
  Core.bex a (Core.bex (some b) (compareForm true (up2 u) v1 v0))

omit D in
lemma relLaw (u a b : α) (s : α → M) :
    Core.satisfies E (relForm u a b) s ↔ related E (s u) (s a) (s b) := by
  simp only [relForm,Core.bex,sat_ex,sat_inf,memClause,compareLaw,Option.elim,related]

/- The quotient consists of sets of equivalent representatives. Its membership
relation is a subset of the internal Cartesian square. -/
lemma quotient : ∃ q Q R, Quot E F U q Q R := by
  obtain ⟨q,hq,law⟩ := classGraph D
  obtain ⟨Q,ran,_⟩ := existsRange E D.reg.H q
  obtain ⟨p,hp,_⟩ := existsProduct E D.reg.H Q Q
  obtain ⟨R,hR⟩ := cut D.reg.H p (fun z => ∃ a b, kuratowski E a b z ∧ related E U a b)
    (Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓ relForm (some (up2 (0 : Fin 1))) v1 v0)))
    (fun _ => U) (by
      intro z
      simp only [sat_ex,sat_inf,sat_pair,relLaw,Option.elim])
  have eq (f g a b) (hf : graphValue E q f a) (hg : graphValue E q g b) :=
    sameClass D ((law _ _).mp hf).1 ((law _ _).mp hg).1
      ((law _ _).mp hf).2 ((law _ _).mp hg).2
  refine ⟨q,Q,R,hq,ran,eq,?_⟩
  intro f g a b fa gb
  obtain ⟨hf,ha⟩ := (law _ _).mp fa
  obtain ⟨hg,hb⟩ := (law _ _).mp gb
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨x,y,t,u⟩ := ((hR z).mp hz).2
    obtain ⟨rfl,rfl⟩ := (pairEquality E D.reg.H _ _ _ _ _ _ h t).mp rfl
    obtain ⟨i,hi,j,hj,ij⟩ := u
    obtain ⟨ih,e1⟩ := (ha i).mp hi
    obtain ⟨jh,e2⟩ := (hb j).mp hj
    have ef := substituteLeft D false hf ih hf e1 (reflexive D hf)
    have eg := substituteLeft D false hg jh hg e2 (reflexive D hg)
    exact substituteRight D true jh hg hf eg (substituteLeft D true ih hf jh ef ij)
  · intro h
    obtain ⟨z,hz,_⟩ := pairExists E D.reg.H a b
    exact ⟨z,(hR z).mpr ⟨(hp z).mpr ⟨a,(ran a).mpr ⟨f,fa⟩,b,(ran b).mpr ⟨g,gb⟩,hz⟩,
      a,b,hz,f,(ha f).mpr ⟨hf,reflexive D hf⟩,g,(hb g).mpr ⟨hg,reflexive D hg⟩,h⟩,hz⟩

lemma memTrace (r s : Rep E k B) :
    Trace E k A U (fun x => rel E B (r.atIndex x) (s.atIndex x))
      (compares E U true r.code s.code) :=
  largeTrace D (testOf D.dom D.alg (Core.mem (0 : Fin 2) 1) ![r,s])
    (compareLarge D true r s)

lemma eqTrace (r s : Rep E k B) :
    Trace E k A U (fun x => r.atIndex x = s.atIndex x)
      (compares E U false r.code s.code) := by
  apply largeTrace D (testOf D.dom D.alg (Core.eq (0 : Fin 2) 1) ![r,s])
  refine (compareLarge D false r s).trans ⟨?_,?_⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨t,ht,fun x hx => Subtype.ext (h x hx)⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨t,ht,fun x hx => congrArg Subtype.val (h x hx)⟩

lemma extensionalOnReps (r s : Rep E k B)
    (h : ∀ t : Rep E k B, compares E U true t.code r.code ↔ compares E U true t.code s.code) :
    compares E U false r.code s.code := by
  let _ : Nonempty (Part E B) := ⟨⟨k,D.dom.2.2.1⟩⟩
  let p : Form (Option (Fin 2)) :=
    ((Core.mem none (some 0)).iff (Core.mem none (some 1))).not
  obtain ⟨t,ht⟩ := counterRep D.reg.H D.dom p ![r,s]
  have law (x : Part E k) (y : Part E B) :
      Core.inside E {z | E z B} p (fun i => i.elim y (fun j => (![r,s] j).atIndex x)) ↔
      ¬ (rel E B y (r.atIndex x) ↔ rel E B y (s.atIndex x)) := by
    change Core.satisfies (rel E B) p _ ↔ _
    simp only [p,sat_not,Core.Truth.sat_iff,memClause,Option.elim]
    rfl
  obtain ⟨a,ha,va⟩ := memTrace D t r
  obtain ⟨b,hb,vb⟩ := memTrace D t s
  obtain ⟨d,hd,vd⟩ := eqTrace D r s
  obtain ⟨i,hi,u,v,w⟩ := Patterns.testThree D.reg D.samples ha.1 hb.1 hd.1
  let x : Part E k := ⟨i,hi⟩
  have same := (va.trans (u.trans (ha.2.2 x))).symm.trans
    ((h t).trans (vb.trans (v.trans (hb.2.2 x))))
  apply vd.mpr
  apply w.mpr
  apply (hd.2.2 x).mpr
  apply (extensionalitySemantics (rel E B)).mp (D.dom.2.2.2.2.2.2 inferInstance).1
  intro y
  by_contra bad
  exact (law x _).mp (ht x ⟨y,(law x y).mpr bad⟩) same

lemma quotientExtensional (Z : Quot E F U q Q R) :
    Collapse.extensional (fun x => E x Q) (graphValue E R) := by
  intro a ha b hb h
  obtain ⟨f,hf⟩ := (Z.ran a).mp ha
  obtain ⟨g,hg⟩ := (Z.ran b).mp hb
  obtain ⟨r,rfl⟩ := asRep D ((Z.fn.1.1 f).mpr ⟨_,hf⟩)
  obtain ⟨s,rfl⟩ := asRep D ((Z.fn.1.1 g).mpr ⟨_,hg⟩)
  apply (Z.eq _ _ _ _ hf hg).mpr
  apply extensionalOnReps D r s
  intro t
  obtain ⟨y,hy⟩ := (Z.fn.1.1 t.code).mp ((D.reps _).mpr ⟨t.mem,t.fn⟩)
  exact (Z.mem _ _ _ _ hy hf).symm.trans ((h y ((Z.ran y).mpr ⟨_,hy⟩)).trans
    (Z.mem _ _ _ _ hy hg))

lemma collapseProjection (Z : Quot E F U q Q R) (wf : Recursion.minimalProperty E Q R) :
    ∃ N π, transSet E N ∧ graphOn E π F ∧ isRange E π N ∧
      ∃ c : Rep E k B → Part E N, Context E k K B A e U N c ∧
        ∀ r y, graphValue E π r.code y → (c r).val = y := by
  obtain ⟨N,j,iso,_,_⟩ := mostowski E D.reg.H Q R wf (quotientExtensional D Z)
  obtain ⟨tr,_,_,ran,inj,mem⟩ := iso.2
  obtain ⟨π,onP,comp⟩ := ClosedProof.compose D.reg.H
    (show Omega.finiteSeq E Q F q from ⟨Z.fn,fun _ _ h => (Z.ran _).mpr ⟨_,h⟩⟩)
    (show Omega.finiteSeq E N Q j from ⟨iso.1,fun _ _ h => (ran _).mpr ⟨_,h⟩⟩)
  have rangeP : isRange E π N := by
    intro y
    refine ⟨fun hy => ?_,fun ⟨_,h⟩ => onP.2 _ _ h⟩
    obtain ⟨a,ha⟩ := (ran y).mp hy
    obtain ⟨f,hf⟩ := (Z.ran a).mp ((iso.1.1.1 a).mpr ⟨_,ha⟩)
    exact ⟨f,(comp f y).mpr ⟨a,hf,ha⟩⟩
  have im (r : Rep E k B) : ∃ y : Part E N, graphValue E π r.code y.val := by
    obtain ⟨y,hy⟩ := (onP.1.1.1 _).mp ((D.reps _).mpr ⟨r.mem,r.fn⟩)
    exact ⟨⟨y,onP.2 _ _ hy⟩,hy⟩
  let c := fun r => (im r).choose
  have map (r) (y) (hy : graphValue E π r.code y) : (c r).val = y :=
    (onP.1.1.2 _ ((D.reps _).mpr ⟨r.mem,r.fn⟩)).unique (im r).choose_spec hy
  have fact (r) := (comp _ _).mp (show graphValue E π r.code (c r).val from (im r).choose_spec)
  refine ⟨N,π,tr,onP.1,rangeP,c,⟨D.reg,D.samples,D.dom,D.alg,?_,?_,?_⟩,map⟩
  · intro y
    obtain ⟨f,hf⟩ := (rangeP _).mp y.property
    obtain ⟨r,rfl⟩ := asRep D ((onP.1.1.1 _).mpr ⟨_,hf⟩)
    exact ⟨r,Subtype.ext (map r y.val hf)⟩
  · intro r s
    obtain ⟨a,ha,ja⟩ := fact r
    obtain ⟨b,hb,jb⟩ := fact s
    obtain ⟨t,ht,h⟩ := eqTrace D r s
    refine ⟨t,ht, Iff.trans ?_ ((Z.eq _ _ _ _ ha hb).trans h)⟩
    constructor
    · intro u
      rw [u] at ja
      exact inj a b _ ja jb
    · rintro rfl
      exact Subtype.ext ((iso.1.1.2 _ ((Z.ran _).mpr ⟨_,ha⟩)).unique ja jb)
  · intro r s
    obtain ⟨a,ha,ja⟩ := fact r
    obtain ⟨b,hb,jb⟩ := fact s
    obtain ⟨t,ht,h⟩ := memTrace D r s
    exact ⟨t,ht,(mem _ _ _ _ ja jb).symm.trans ((Z.mem _ _ _ _ ha hb).trans h)⟩

omit D
open private Enumeration.fromChoice Enumeration.selector from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private indBy restrOn closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

def pickForm {n} (p : Rel n) : Rel (n+2) :=
  Core.exist (Core.applyReplacement (fiberForm p) v2 v0 (fun i => some (up2 i.succ)) ⊓
    Core.eval (some (up2 0)) v0 v1)

lemma pickLaw {n} (p : Rel n) (v : Fin n → M) (b c x y : M) :
    instanceRel E (pickForm p) (Fin.cons c (Fin.cons b v)) x y ↔
    ∃ t, (∀ z, E z t ↔ E z b ∧ instanceRel E p v x z) ∧ graphValue E c t y := by
  unfold instanceRel pickForm
  rw [sat_ex]
  apply exists_congr
  intro t
  rw [sat_inf,sat_apply,sat_eval]
  simp only [Function.comp_def,Option.elim,Fin.cons_zero,Fin.cons_succ]
  exact and_congr_left' (fiberLaw p v b x t)

lemma selectOn (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (a b : M) (P : M → M → Prop) {n} (p : Rel n) (v : Fin n → M)
    (law : ∀ x y, instanceRel E p v x y ↔ P x y)
    (tot : ∀ x, E x a → ∃ y, E y b ∧ P x y) :
    ∃ g, Omega.finiteSeq E b a g ∧ ∀ x y, graphValue E g x y → P x y := by
  obtain ⟨c,hc⟩ := Enumeration.fromChoice H b ac
  let w : Fin (n+2) → M := Fin.cons c (Fin.cons b v)
  have fn (x) (hx : E x a) : ∃! y, instanceRel E (pickForm p) w x y := by
    obtain ⟨t,ht⟩ := cut H b (instanceRel E p v x)
      (Core.applyReplacement p (some 0) none (fun i => some i.succ)) (Fin.cons x v) (by
        intro z
        simp only [sat_apply,Function.comp_def,Option.elim,Fin.cons_zero,Fin.cons_succ])
    obtain ⟨z,hz,h⟩ := tot x hx
    obtain ⟨⟨y,hy,uy⟩,_⟩ := hc t (fun i hi => ((ht _).mp hi).1)
      ⟨z,(ht z).mpr ⟨hz,(law _ _).mpr h⟩⟩
    refine ⟨y,(pickLaw p v b c x y).mpr ⟨t,ht,hy⟩,fun z h => ?_⟩
    obtain ⟨u,hu,q⟩ := (pickLaw p v b c x z).mp h
    have eq := extSet H (a := u) (b := t) fun i => (hu i).trans (ht i).symm
    exact uy z (eq ▸ q)
  obtain ⟨g,⟨hg,h⟩,_⟩ := exactGraph E H (pickForm p) w a fn
  have val (x y) (hy : graphValue E g x y) : E y b ∧ P x y := by
    obtain ⟨hx,q⟩ := (h x y).mp hy
    obtain ⟨t,ht,ct⟩ := (pickLaw p v b c x y).mp q
    obtain ⟨z,hz,pz⟩ := tot x hx
    have yt := (hc t (fun i hi => ((ht _).mp hi).1)
      ⟨z,(ht z).mpr ⟨hz,(law _ _).mpr pz⟩⟩).2 y ct
    exact ((ht y).mp yt).imp_right (law _ _).mp
  exact ⟨g,⟨hg,fun x y u => (val x y u).1⟩,fun x y u => (val x y u).2⟩

include D in
lemma simultaneous {i} (hi : E i k) (P : M → M → Prop) {n} (p : Rel n) (v : Fin n → M)
    (law : ∀ x y, instanceRel E p v x y ↔ P x y)
    (tot : ∀ x, E x i → ∃ y, E y U ∧ P x y) :
    ∃ ξ, E ξ k ∧ ∀ x, E x i → ∃ y, E ξ y ∧ E y U ∧ P x y := by
  obtain ⟨g,hg,h⟩ := selectOn D.reg.H D.reg.ac i U P p v law tot
  obtain ⟨s,hs,_⟩ := existsRange E D.reg.H g
  have sub : setIncl E s U := by
    intro y hy
    obtain ⟨x,hx⟩ := (hs y).mp hy
    exact hg.2 x y hx
  have small := byInj D.reg.H D.reg.ac D.reg.hk.1 hi
    (rangeInj D.reg.H (ordMember D.reg.hk.1 hi) hg.1 hs)
  obtain ⟨t,ht,card,_⟩ := D.result.2.2.1 s sub small
  obtain ⟨ξ,hξ⟩ := Patterns.hasPoint D.reg card
  obtain ⟨hk,all⟩ := (ht ξ).mp hξ
  refine ⟨ξ,hk,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := (hg.1.1.1 x).mp hx
  exact ⟨y,all y ((hs y).mpr ⟨x,hy⟩),hg.2 x y hy,h x y hy⟩

open private closeZero noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def advance : Rel 1 :=
  Core.exist (Core.exist (Core.exist
    (Core.successor v2 v1 ⊓ Core.functionGraph (up4 none) v1 ⊓
      Core.eval (up4 none) v2 v0 ⊓ Core.eval (some (up4 0)) v0 v3)))

lemma advanceLaw (f g y : M) :
    instanceRel E advance (fun _ => g) f y ↔
    ∃ i j x, Omega.nextSet E i j ∧ graphOn E f j ∧ graphValue E f i x ∧ graphValue E g x y := by
  simp only [advance,instanceRel,sat_ex,sat_inf,Compiler.sat_succ,Core.Hull.graphLaw,
    sat_eval,Option.elim,and_assoc]

lemma orbit (H : modelsZF E) {o g a : M} (ho : Omega.leastInductive E o)
    (hg : Omega.finiteSeq E a a g) (ne : ∃ x, E x a) :
    ∃ f, Omega.finiteSeq E a o f ∧ ∀ i x, graphValue E f i x →
      ∃ j y, graphValue E f j y ∧ graphValue E g x y := by
  obtain ⟨b,hb⟩ := ne
  let v : Fin 1 → M := fun _ => g
  obtain ⟨f,hf,_⟩ := (omegaRecursion E H o ho (Codes.total advance) (Fin.cons b v)
    b (fun _ _ _ r _ => total_unique advance b v r)).2.1
  have step (i j x) (hi : E i o) (hj : Omega.nextSet E i j)
      (hx : graphValue E f i x) (xa : E x a) :
      ∃ y, graphValue E f j y ∧ graphValue E g x y := by
    have jo := closeNext H ho.1 hi hj
    have ij := (hj i).mpr (.inr rfl)
    obtain ⟨y,hy,r,hr,h⟩ := hf.2 j jo
    rcases h with h|h
    · exact (h.1 i ij).elim
    have onR := restrOn H hf.1 ((omegaOrder E H o ho).1 j jo) hr
    have rx : graphValue E r i x := by
      obtain ⟨z,hz,p⟩ := hx
      exact ⟨z,(hr z).mpr ⟨hz,i,ij,x,p⟩,p⟩
    obtain ⟨z,hz,uz⟩ := hg.1.1.2 x xa
    have unique (w) (hw : instanceRel E advance v r w) : w = z := by
      obtain ⟨l,d,t,ld,rd,rt,tw⟩ := (advanceLaw r g w).mp hw
      have e : d = j := extSet H fun u => (rd.1.1 u).trans (onR.1.1 u).symm
      subst d
      have li : l = i := by
        rcases (hj l).mp ((ld l).mpr (.inr rfl)) with lt|e
        · rcases (ld i).mp ij with gt|e
          · exact (noLoop H i (((omegaOrder E H o ho).2 i hi).1 l lt i gt)).elim
          · exact e.symm
        · exact e
      subst l
      exact uz _ ((onR.1.2 i ij).unique rt rx ▸ tw)
    have val : instanceRel E (Codes.total advance) (Fin.cons b v) r z :=
      (total_spec ..).mpr (.inl ⟨(advanceLaw r g z).mpr ⟨i,j,x,hj,onR,rx,hz⟩,unique⟩)
    exact ⟨z,(total_unique advance b v r).unique h.2 val ▸ hy,hz⟩
  have good (i) (hi : E i o) : ∃ x, graphValue E f i x ∧ E x a := by
    refine indBy H ho (fun i => ∃ x, graphValue E f i x ∧ E x a)
      (Core.exist (Core.eval (up2 (0 : Fin 2)) v1 v0 ⊓ Core.mem v0 (up2 1))) ![f,a]
      ?_ ?_ ?_ i hi
    · intro t
      simp only [sat_ex,sat_inf,sat_eval,memClause,Option.elim]
      rfl
    · intro z hz
      obtain ⟨x,hx,r,_,h⟩ := hf.2 z (closeZero H ho.1 hz)
      rcases h with h|h
      · exact ⟨x,hx,h.2.symm ▸ hb⟩
      · exact (h.1 hz).elim
    · rintro i j hi hj ⟨x,hx,xa⟩
      obtain ⟨y,hy,h⟩ := step i j x hi hj hx xa
      exact ⟨y,hy,hg.2 _ _ h⟩
  have into (i x) (hx : graphValue E f i x) : E x a := by
    have hi := (hf.1.1.1 i).mpr ⟨_,hx⟩
    obtain ⟨y,hy,ha⟩ := good i hi
    exact (hf.1.1.2 i hi).unique hy hx ▸ ha
  refine ⟨f,⟨hf.1,into⟩,fun i x hx => ?_⟩
  have hi := (hf.1.1.1 i).mpr ⟨_,hx⟩
  obtain ⟨j,_,hj⟩ := ho.1.2 i hi
  exact ⟨j,step i j x hi hj hx (into i x hx)⟩

def descent (E : M → M → Prop) (f g i t : M) :=
  ∃ r s, graphValue E f i r ∧ graphValue E g r s ∧
    ∀ ξ, E ξ t → ∃ x y, graphValue E s ξ x ∧ graphValue E r ξ y ∧ E x y

def descentForm : Rel 2 :=
  Core.exist (Core.exist
    (Core.eval (up4 0) v3 v1 ⊓ Core.eval (up4 1) v1 v0 ⊓
      Core.ball v2 (Core.exist (Core.exist
        (Core.eval v3 v2 v1 ⊓ Core.eval (up4 none) v2 v0 ⊓ Core.mem v1 v0)))))

lemma descentLaw (f g i t : M) :
    instanceRel E descentForm ![f,g] i t ↔ descent E f g i t := by
  simp only [descentForm,instanceRel,sat_ex,sat_inf,sat_eval,Core.ball,sat_all,sat_imp,
    memClause,Option.elim,descent,and_assoc]
  rfl

include D
/- The orbit and the range of its evaluation are sets of the ambient ZFC model.
Use the common index obtained from the small family of membership tests. -/
lemma noDescent {o d g : M} (ho : Omega.leastInductive E o) (ok : E o k)
    (sub : setIncl E d F) (ne : ∃ r, E r d) (hg : Omega.finiteSeq E d d g)
    (down : ∀ r s, graphValue E g r s → compares E U true s r) : False := by
  obtain ⟨f,hf,step⟩ := orbit D.reg.H ho hg ne
  have tot (i) (hi : E i o) : ∃ t, E t U ∧ descent E f g i t := by
    obtain ⟨r,hr⟩ := (hf.1.1.1 i).mp hi
    obtain ⟨s,hs⟩ := (hg.1.1.1 r).mp (hf.2 _ _ hr)
    obtain ⟨t,ht,h⟩ := down _ _ hs
    exact ⟨t,ht,r,s,hr,hs,h⟩
  obtain ⟨ξ,hξ,all⟩ := simultaneous D ok (descent E f g) descentForm ![f,g] (descentLaw f g) tot
  let P := fun i y => ∃ r, graphValue E f i r ∧ graphValue E r ξ y
  let p : Rel 2 := Core.exist (Core.eval (some (up2 0)) v2 v0 ⊓
    Core.eval v0 (some (up2 1)) v1)
  have law (i y) : instanceRel E p ![f,ξ] i y ↔ P i y := by
    simp only [p,instanceRel,sat_ex,sat_inf,sat_eval,Option.elim,P]
    rfl
  have fn (i) (hi : E i o) : ∃! y, P i y := by
    obtain ⟨r,hr,ur⟩ := hf.1.1.2 i hi
    obtain ⟨y,hy,uy⟩ := ((D.reps r).mp (sub _ (hf.2 _ _ hr))).2.1.2 ξ hξ
    exact ⟨y,⟨r,hr,hy⟩,fun z ⟨s,hs,h⟩ => uy z (ur s hs ▸ h)⟩
  obtain ⟨v,hv,h⟩ := Patterns.makeGraph D.reg.H o P p ![f,ξ] law fn
  obtain ⟨b,hb,_⟩ := existsRange E D.reg.H v
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨y,hy⟩ := (hv.1.1 z).mp hz
  obtain ⟨w,hw,min⟩ := minimalMember D.reg.H b ⟨y,(hb _).mpr ⟨z,hy⟩⟩
  obtain ⟨i,hi⟩ := (hb w).mp hw
  have io := (hv.1.1 i).mpr ⟨_,hi⟩
  obtain ⟨t,ht,_,r,s,hr,hs,des⟩ := all i io
  obtain ⟨x,u,hx,hu,xu⟩ := des ξ ht
  have eq := (hv.1.2 i io).unique ((h i u).mpr ⟨io,r,hr,hu⟩) hi
  obtain ⟨j,s',hj,hs'⟩ := step i r hr
  have e := (hg.1.1.2 r (hf.2 _ _ hr)).unique hs' hs
  subst s'
  exact min x ((hb _).mpr ⟨j,(h j x).mpr ⟨(hf.1.1.1 j).mpr ⟨_,hj⟩,s,hj,hx⟩⟩) (eq ▸ xu)

lemma wellFounded {o} (ho : Omega.leastInductive E o) (ok : E o k)
    (Z : Quot E F U q Q R) : Recursion.minimalProperty E Q R := by
  intro b sub ne
  by_contra! bad
  obtain ⟨d,hd⟩ := cut D.reg.H F (fun f => ∃ x, graphValue E q f x ∧ E x b)
    (Core.exist (Core.eval (up2 (0 : Fin 2)) v1 v0 ⊓ Core.mem v0 (up2 1))) ![q,b] (by
      intro f
      simp only [sat_ex,sat_inf,sat_eval,memClause,Option.elim]
      rfl)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨f,hf⟩ := (Z.ran _).mp (sub x hx)
  have nd : ∃ f, E f d := ⟨f,(hd _).mpr ⟨(Z.fn.1.1 _).mpr ⟨_,hf⟩,x,hf,hx⟩⟩
  have tot (r) (hr : E r d) : ∃ s, E s d ∧ compares E U true s r := by
    obtain ⟨_,a,ha,ab⟩ := (hd _).mp hr
    obtain ⟨y,yb,h⟩ := bad a ab
    obtain ⟨s,hs⟩ := (Z.ran _).mp (sub y yb)
    exact ⟨s,(hd _).mpr ⟨(Z.fn.1.1 _).mpr ⟨_,hs⟩,y,hs,yb⟩,(Z.mem _ _ _ _ hs ha).mp h⟩
  obtain ⟨g,hg,down⟩ := selectOn D.reg.H D.reg.ac d d (fun r s => compares E U true s r)
    (compareForm true (up2 (0 : Fin 1)) v0 v1) (fun _ => U)
    (fun r s => compareLaw ..) tot
  exact noDescent D ho ok (fun r hr => ((hd r).mp hr).1) nd hg down

omit D
lemma uncountable (hi : Core.satisfies E (stronglyInaccessible ()) (fun _ => k)) :
    ∃ o, E o k ∧ Omega.leastInductive E o := by
  have h := (sat_inf ..).mp ((sat_inf ..).mp hi).1
  simpa only [Core.bex,Core.omegaSet,Core.inductiveSet,Core.subset,Core.ball,sat_ex,
    sat_inf,memClause,sat_all,sat_imp,sat_empty,Compiler.sat_succ,Option.elim,
    Omega.leastInductive,Omega.inductiveSet,Omega.incl] using h.2

open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
def avoidForm : Rel 3 :=
  Core.exist (Core.eval (some (up2 0)) v2 v0 ⊓ Core.subset v1 (some (up2 1)) ⊓
    Core.ball v1 (Core.eval (up4 2) v0 v1).not)

lemma avoidLaw (f t r i s : M) :
    instanceRel E avoidForm ![f,t,r] i s ↔
      ∃ y, graphValue E f i y ∧ setIncl E s t ∧ ∀ x, E x s → ¬ graphValue E r x y := by
  simp only [avoidForm,instanceRel,sat_ex,sat_inf,sat_eval,Core.subset,Core.ball,
    sat_all,sat_imp,memClause,sat_not,Option.elim,setIncl,and_assoc]
  rfl

/- If no fiber is positive, intersect the positive membership test with each
fiber complement. A common index contradicts the enumeration of the small set. -/
include D in
lemma constantSmall (ha : E a B) (r : Rep E k B) (sm : Patterns.Small E k a)
    (h : Large E k U (fun x => E (r.atIndex x).val a)) :
    ∃ y, E y a ∧ Large E k U (fun x => (r.atIndex x).val = y) := by
  by_contra! bad
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨l,card,lk⟩ := sm
  -- Use the inverse of the given enumeration, so every value lies in a.
  obtain ⟨u,hu,ru,iu⟩ := card.2.1
  obtain ⟨g,hg,inv⟩ := Hartogs.inverse D.reg.H ru iu
  have tot (i) (hi : E i l) :
      ∃ s, E s U ∧ ∃ y, graphValue E g i y ∧ setIncl E s t ∧
        ∀ x, E x s → ¬ graphValue E r.code x y := by
    obtain ⟨y,hy⟩ := (hg.1.1 i).mp hi
    have ya := (hu.1.1 y).mpr ⟨i,(inv i y).mp hy⟩
    have yB' := D.dom.1 _ ha y ya
    obtain ⟨s,hs⟩ := constantRep D.reg.H D.dom ⟨y,yB'⟩
    obtain ⟨d,hd,vd⟩ := eqTrace D r s
    have neg : ¬ E d U := by
      intro pos
      apply bad y ya
      exact ⟨d,pos,fun i hi => congrArg Subtype.val (((hd.2.2 i).mp hi).trans (hs i))⟩
    obtain ⟨b,hb,cb⟩ := (algebra D.dom D.alg).2.2.2.1 d hd.1
    obtain ⟨z,hz,u,v,_⟩ := Patterns.testThree D.reg D.samples hd.1 hb hb
    have pos := v.mpr ((cb z).mpr ⟨hz,fun q => neg (u.mpr q)⟩)
    obtain ⟨w,hw,cw⟩ := D.result.1.2.2.2.2 t b ht pos
    refine ⟨w,hw,y,hy,fun x hx => ((cw x).mp hx).1,fun x hx q => ?_⟩
    obtain ⟨xk,nd⟩ := (cb x).mp ((cw x).mp hx).2
    let j : Part E k := ⟨x,xk⟩
    exact nd ((hd.2.2 j).mpr ((Subtype.ext ((r.fn.1.2 x xk).unique (r.law j) q) :
      r.atIndex j = ⟨y,yB'⟩).trans (hs j).symm))
  obtain ⟨ξ,hξ,all⟩ := simultaneous D lk _ avoidForm ![g,t,r.code] (avoidLaw g t r.code) tot
  obtain ⟨x,hx⟩ := D.result.1.2.2.1 _ ht
  obtain ⟨j,hj⟩ := (hu.1.1 _).mp (h ⟨x,((D.alg t).mp (D.samples.sub _ ht)).2 x hx⟩ hx)
  obtain ⟨s,hs,_,_,_,sub,_⟩ := all j ((ru _).mpr ⟨_,hj⟩)
  let i : Part E k := ⟨ξ,hξ⟩
  obtain ⟨m,hm⟩ := (hu.1.1 _).mp (h i (sub ξ hs))
  have ml := (ru _).mpr ⟨_,hm⟩
  obtain ⟨b,hb,_,z,hz,_,n⟩ := all m ml
  have eq := (hg.1.2 m ml).unique ((inv m _).mpr hm) hz
  exact n ξ hb (eq ▸ r.law i)

structure Projection (E : M → M → Prop) (k K B A e U F N π : M)
    (c : Rep E k B → Part E N) [Nonempty M] : Prop where
  data : Data E k K B A e U F
  ctx : Context E k K B A e U N c
  tr : transSet E N
  fn : graphOn E π F
  map : ∀ r y, graphValue E π r.code y → (c r).val = y

variable (J : Projection E k K B A e U F N π c)
include J

lemma projectionValue (r : Rep E k B) : graphValue E π r.code (c r).val := by
  obtain ⟨y,hy⟩ := (J.fn.1.1 _).mp ((J.data.reps _).mpr ⟨r.mem,r.fn⟩)
  rw [J.map r y hy]
  exact hy

lemma diagOfConstant (r : Rep E k B) (h : ∀ x, (r.atIndex x).val = a) :
    Diag E k π a (c r).val := by
  refine ⟨r.code,projectionValue J r,fun x hx => ?_⟩
  rw [← h ⟨x,hx⟩]
  exact r.law ⟨x,hx⟩

lemma imageMember {x} (h : Diag E k π a b) (r : Rep E k B) (e : (c r).val = x) :
    E x b ↔ Large E k U (fun i => E (r.atIndex i).val a) := by
  obtain ⟨_,_,s,u,v⟩ := diagValue J.ctx J.data.reps J.fn J.map _ _ h
  obtain ⟨t,ht,mem⟩ := J.ctx.mem r s
  obtain ⟨w,hw,cp⟩ := memTrace J.data r s
  have eq : t = w := by
    apply extSet J.data.reg.H
    intro z
    constructor
    · intro hz
      exact (hw.2.2 ⟨z,ht.2.1 z hz⟩).mpr ((ht.2.2 _).mp hz)
    · intro hz
      exact (ht.2.2 ⟨z,hw.2.1 z hz⟩).mpr ((hw.2.2 _).mp hz)
  subst t
  subst x
  subst b
  refine (mem.trans cp.symm).trans ((compareLarge J.data true r s).trans ?_)
  change Large E k U (fun i => E (r.atIndex i).val (s.atIndex i).val) ↔ _
  simp only [v]

lemma diagMem {x y} (h : Diag E k π a b) (g : Diag E k π x y) (hx : E x a) : E y b := by
  obtain ⟨_,_,r,u,v⟩ := diagValue J.ctx J.data.reps J.fn J.map _ _ g
  exact (imageMember J h r u).mpr ⟨k,J.data.result.1.2.1,fun i _ => by change E (r.atIndex i).val a; rw [v]; exact hx⟩

lemma fixedStep (ha : E a B) (sm : Patterns.Small E k a)
    (ih : ∀ x, E x a → Diag E k π x x) : Diag E k π a a := by
  obtain ⟨s,hs⟩ := constantRep J.data.reg.H J.data.dom ⟨a,ha⟩
  have d : Diag E k π a (c s).val := diagOfConstant J s fun i => congrArg Subtype.val (hs i)
  suffices eq : (c s).val = a by rwa [eq] at d
  apply extSet J.data.reg.H
  intro x
  refine ⟨fun hx => ?_,fun hx => diagMem J d (ih x hx) hx⟩
  obtain ⟨r,hr⟩ := J.ctx.onto ⟨x,J.tr _ (c s).property _ hx⟩
  have ex : (c r).val = x := congrArg Subtype.val hr
  obtain ⟨y,hy,t,ht,h⟩ := constantSmall J.data ha r sm ((imageMember J d r ex).mp hx)
  obtain ⟨_,_,u,cu,hu⟩ := diagValue J.ctx J.data.reps J.fn J.map _ _ (ih y hy)
  obtain ⟨w,hw,v⟩ := J.ctx.eq r u
  have eq : c r = c u := by
    apply v.mpr
    apply J.data.result.1.2.2.2.1 t w ht hw.1
    intro z hz
    let i : Part E k := ⟨z,((J.data.alg t).mp (J.data.samples.sub t ht)).2 z hz⟩
    exact (hw.2.2 i).mpr (Subtype.ext ((h i hz).trans (hu i).symm))
  have xy := ex.symm.trans ((congrArg Subtype.val eq).trans cu)
  exact xy.symm ▸ hy

lemma fixedSet (sub : setIncl E a B) (tr : transSet E a)
    (sm : ∀ x, E x a → Patterns.Small E k x) : ∀ x, E x a → Diag E k π x x := by
  obtain ⟨j,_,law,_⟩ := diagonal J.ctx J.data.reps J.fn J.map
  obtain ⟨b,hb⟩ := cut J.data.reg.H a (fun x => ¬ graphValue E j x x)
    (Core.eval (some (0 : Fin 1)) v0 v0).not (fun _ => j) (by
      intro x
      simp only [sat_not,sat_eval,Option.elim])
  intro x hx
  by_contra h
  obtain ⟨y,hy,m⟩ := minimalMember J.data.reg.H b
    ⟨x,(hb _).mpr ⟨hx,fun u => h ((law _ _).mp u)⟩⟩
  obtain ⟨ya,ny⟩ := (hb _).mp hy
  apply ny
  apply (law _ _).mpr
  apply fixedStep J (sub y ya) (sm y ya)
  intro t ht
  apply (law _ _).mp
  by_contra bad
  exact m t ((hb _).mpr ⟨tr y ya t ht,bad⟩) ht

lemma fixedOrdinal : ∀ x, E x k → Diag E k π x x := by
  refine fixedSet J J.data.dom.2.2.2.1 J.data.reg.hk.1.1 (fun x hx => ?_)
  exact byInj J.data.reg.H J.data.reg.ac J.data.reg.hk.1 hx
    (inclusionInjection J.data.reg.H fun _ h => h)

omit J [Nonempty M] in
lemma boundedAbs (tr : transSet E B) (x : Part E B) :
    Core.inside E {z | E z B} (Core.boundedOrdinal ()) (fun _ => x) ↔
      transSet E x.val ∧ ∀ y, E y x.val → transSet E y := by
  let _ : Nonempty (Part E B) := ⟨x⟩
  have law (a : Part E B) : transSet (rel E B) a ↔ transSet E a.val := by
    constructor
    · intro h y hy z hz
      have yb := tr _ a.property y hy
      exact h ⟨y,yb⟩ hy ⟨z,tr _ yb _ hz⟩ hz
    · intro h y hy z hz
      exact h y.val hy z.val hz
  refine (ordinalRealize (rel E B) (fun _ => x) ()).2.2.trans (and_congr (law x) ?_)
  exact ⟨fun h y hy => (law ⟨y,tr _ x.property _ hy⟩).mp (h _ hy),
    fun h y hy => (law y).mpr (h y.val hy)⟩

lemma identityRep : ∃ r : Rep E k B, ∀ i, (r.atIndex i).val = i.val := by
  let d : Part E B := ⟨k,J.data.dom.2.2.1⟩
  let _ : Nonempty (Part E B) := ⟨d⟩
  let p : Rel 1 := Core.eq none (some none)
  have fn (x) (_ : rel E B x d) : ∃! y, instanceRel (rel E B) p (fun _ => d) x y :=
    ⟨x,show x = x from rfl,fun _ h => h⟩
  obtain ⟨f,hf,h⟩ := internalGraph J.data.reg.H J.data.dom.1
    (J.data.dom.2.2.2.2.2.2 inferInstance) p (fun _ => d) d fn
  let t := fun i : Part E k => (⟨i.val,J.data.dom.2.2.2.1 _ i.property⟩ : Part E B)
  refine ⟨⟨f.val,f.property,(graphAbsolute J.data.dom.1 f d).mp hf,t,fun i => ?_⟩,fun i => rfl⟩
  exact (evalAbsolute J.data.dom.1 f (t i) (t i)).mp
    ((h (t i) i.property (t i)).mpr (show t i = t i from rfl))

lemma moves (h : Diag E k π k b) : isOrdSet E b ∧ E k b := by
  have R := J.data.reg
  have ok := R.hk.1
  obtain ⟨hk,hb,_⟩ := diagValue J.ctx J.data.reps J.fn J.map k b h
  obtain ⟨j,_,law,_,el⟩ := diagonal J.ctx J.data.reps J.fn J.map
  have u := (el (Core.boundedOrdinal ()) (fun _ => ⟨k,hk⟩) (fun _ => ⟨b,hb⟩)
    (fun _ => (law _ _).mpr h)).mp ((boundedAbs J.data.dom.1 _).mpr
      ⟨ok.1,fun _ hx => (ordMember ok hx).1⟩)
  have z := (boundedAbs J.tr ⟨b,hb⟩).mp u
  have ob := ordOfTransitiveMembers R.H z.1 z.2
  refine ⟨ob,(ordinalComparison E R.H k b ok ob).2.2.2.2.mpr
    ⟨fun x hx => diagMem J h (fixedOrdinal J x hx) hx,fun eq => ?_⟩⟩
  obtain ⟨r,hr⟩ := identityRep J
  have mem := (imageMember J h r rfl).mpr ⟨k,J.data.result.1.2.1,
    fun i hi => by change E (r.atIndex i).val k; rw [hr]; exact hi⟩
  have lt : E (c r).val k := eq.symm ▸ mem
  obtain ⟨_,_,s,hs,vs⟩ := diagValue J.ctx J.data.reps J.fn J.map _ _ (fixedOrdinal J _ lt)
  obtain ⟨t,ht,v⟩ := J.ctx.eq r s
  have pos := v.mp (Subtype.ext hs.symm)
  obtain ⟨d,hd,ld⟩ := Patterns.above R lt
  have sub : setIncl E t d := by
    intro i hi
    let x : Part E k := ⟨i,ht.2.1 i hi⟩
    have e := (hr x).symm.trans ((congrArg Subtype.val ((ht.2.2 x).mp hi)).trans (vs x))
    exact (show (c r).val = i from e.symm) ▸ ld
  obtain ⟨l,card,hl⟩ := byInj R.H R.ac ok hd (inclusionInjection R.H sub)
  exact (J.data.result.2.2.2 t pos).2 l hl card

omit J
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

def rowForm (s x i y : α) :=
  Core.exist (Core.eval (some s) (some i) v0 ⊓ Core.eval v0 (some x) (some y))

def row (E : M → M → Prop) (s x i y : M) :=
  ∃ f, graphValue E s i f ∧ graphValue E f x y

lemma rowLaw (s x i y : α) (v : α → M) :
    Core.satisfies E (rowForm s x i y) v ↔ row E (v s) (v x) (v i) (v y) := by
  simp only [rowForm,row,sat_ex,sat_inf,sat_eval,Option.elim]

def transposeForm : Rel 2 :=
  Core.functionGraph v0 (up2 1) ⊓ Core.ball (up2 1) (Core.univ
    ((Core.eval v2 v1 v0).iff (rowForm (up4 0) v3 v1 v0)))

def rowGraph (E : M → M → Prop) (s d x g : M) :=
  graphOn E g d ∧ ∀ i, E i d → ∀ y, graphValue E g i y ↔ row E s x i y

lemma transposeLaw (s d x g : M) :
    instanceRel E transposeForm ![s,d] x g ↔ rowGraph E s d x g := by
  simp only [instanceRel,transposeForm,sat_inf,Core.Hull.graphLaw,Core.ball,sat_all,
    sat_imp,Core.Truth.sat_iff,sat_eval,rowLaw,Option.elim,rowGraph]
  rfl

lemma rowExists (H : modelsZF E) (tr : transSet E B) [Nonempty (Part E B)]
    (m : modelsMinus (rel E B)) (s d x : Part E B)
    (hs : graphOn (rel E B) s d)
    (ev : ∀ i f, graphValue (rel E B) s i f → ∃! y, graphValue (rel E B) f x y) :
    ∃! g, rowGraph (rel E B) s d x g := by
  let p : Rel 2 := rowForm (up2 0) (up2 1) v1 v0
  have law (i y) : instanceRel (rel E B) p ![s,x] i y ↔ row (rel E B) s x i y := by
    simp only [instanceRel,p,rowLaw,Option.elim]
    rfl
  have fn (i) (hi : rel E B i d) : ∃! y, instanceRel (rel E B) p ![s,x] i y := by
    obtain ⟨f,hf,uf⟩ := hs.1.2 i hi
    obtain ⟨y,hy,uy⟩ := ev i f hf
    refine ⟨y,(law i y).mpr ⟨f,hf,hy⟩,fun z hz => ?_⟩
    obtain ⟨u,hu,q⟩ := (law i z).mp hz
    exact uy z (uf _ hu ▸ q)
  obtain ⟨g,hg,h⟩ := internalGraph H tr m p ![s,x] d fn
  have val (i) (hi : rel E B i d) (y) := (h i hi y).trans (law i y)
  refine ⟨g,⟨hg,val⟩,fun t ht => Subtype.ext (graphExt H
    ((graphAbsolute tr t d).mp ht.1) ((graphAbsolute tr g d).mp hg) ?_)⟩
  have raw (f : Part E B) (i y) (u : graphValue E f.val i y) : E i B ∧ E y B := by
    obtain ⟨z,hz,q⟩ := u
    exact coordsIn tr (tr _ f.property _ hz) q
  intro i y
  constructor
  · intro u
    let a : Part E B := ⟨i,(raw t i y u).1⟩
    let b : Part E B := ⟨y,(raw t i y u).2⟩
    have q := (evalAbsolute tr t a b).mpr u
    have ha := (ht.1.1.1 a).mpr ⟨_,q⟩
    exact (evalAbsolute tr g a b).mp ((val a ha b).mpr ((ht.2 a ha b).mp q))
  · intro u
    let a : Part E B := ⟨i,(raw g i y u).1⟩
    let b : Part E B := ⟨y,(raw g i y u).2⟩
    have q := (evalAbsolute tr g a b).mpr u
    have ha := (hg.1.1 a).mpr ⟨_,q⟩
    exact (evalAbsolute tr t a b).mp ((ht.2 a ha b).mpr ((val a ha b).mp q))

include J
/- Form the sequence of values at each coordinate inside B, then collect those
sequences in a single graph on k, again inside B. -/
lemma transpose {s d} (hd : E d k) (hs : Omega.finiteSeq E F d s) :
    ∃ r : Rep E k B, (∀ x, graphOn E (r.atIndex x).val d) ∧
      ∀ i f, graphValue E s i f → ∀ x y, graphValue E f x.val y →
        graphValue E (r.atIndex x).val i y := by
  have H := J.data.reg.H
  have T := J.data.dom.1
  let a : Part E B := ⟨k,J.data.dom.2.2.1⟩
  let b : Part E B := ⟨d,T _ a.property d hd⟩
  let t : Part E B := ⟨s,J.data.dom.2.2.2.2.2.1 s
    ⟨d,hd,hs.1,fun i f h => ((J.data.reps f).mp (hs.2 i f h)).1⟩⟩
  let _ : Nonempty (Part E B) := ⟨a⟩
  have m := J.data.dom.2.2.2.2.2.2 inferInstance
  have ht := (graphAbsolute T t b).mpr hs.1
  have onF (i f) (v : graphValue (rel E B) t i f) : graphOn (rel E B) f a :=
    (graphAbsolute T f a).mpr ((J.data.reps _).mp (hs.2 _ _ ((evalAbsolute T t i f).mp v))).2
  have fn (x) (hx : rel E B x a) :
      ∃! g, instanceRel (rel E B) transposeForm ![t,b] x g :=
    (existsUnique_congr (transposeLaw t b x)).mpr
      (rowExists H T m t b x ht (fun i f v => (onF i f v).1.2 x hx))
  obtain ⟨g,hg,h⟩ := internalGraph H T m transposeForm ![t,b] a fn
  obtain ⟨r,hr⟩ := represent T g.property ((graphAbsolute T g a).mp hg)
  let z := fun x : Part E k => (⟨x.val,T _ a.property _ x.property⟩ : Part E B)
  have law (x : Part E k) : rowGraph (rel E B) t b (z x) (r.atIndex x) := by
    apply (transposeLaw ..).mp
    apply (h _ x.property _).mp
    apply (evalAbsolute T g (z x) _).mpr
    rw [← hr]
    exact r.law x
  refine ⟨r,fun x => (graphAbsolute T _ b).mp (law x).1,fun i f hf x y hy => ?_⟩
  let j : Part E B := ⟨i,T _ b.property _ ((hs.1.1.1 i).mpr ⟨_,hf⟩)⟩
  let u : Part E B := ⟨f,((J.data.reps _).mp (hs.2 _ _ hf)).1⟩
  have yB : E y B := by
    obtain ⟨w,hw,q⟩ := hy
    exact (coordsIn T (T _ u.property _ hw) q).2
  let v : Part E B := ⟨y,yB⟩
  exact (evalAbsolute T _ j v).mp (((law x).2 j ((hs.1.1.1 i).mpr ⟨_,hf⟩) v).mpr
    ⟨u,(evalAbsolute T t j u).mpr hf,(evalAbsolute T u (z x) v).mpr hy⟩)

lemma pointwise (p : Form α) (r : α → Rep E k B)
    (h : ∀ x, Core.inside E {z | E z B} p (fun i => (r i).atIndex x)) :
    Core.inside E {z | E z N} p (c ∘ r) := by
  obtain ⟨t,ht,v⟩ := formulaTrace J.ctx p r
  exact v.mpr (J.data.result.1.2.2.2.1 k t J.data.result.1.2.1 ht.1
    fun x hx => (ht.2.2 ⟨x,hx⟩).mpr (h _))

lemma pointGraph (r : Rep E k B) {d} (hd : E d k)
    (h : ∀ x, graphOn E (r.atIndex x).val d) : graphOn E (c r).val d := by
  obtain ⟨_,_,s,cs,hs⟩ := diagValue J.ctx J.data.reps J.fn J.map _ _ (fixedOrdinal J d hd)
  let _ : Nonempty (Part E B) := ⟨⟨k,J.data.dom.2.2.1⟩⟩
  let _ : Nonempty (Part E N) := ⟨c r⟩
  have t := pointwise J (Core.functionGraph (0 : Fin 2) 1) ![r,s] (by
    intro x
    apply (Core.Hull.graphLaw (E := rel E B) _ _ _).mpr
    exact (graphAbsolute J.data.dom.1 (r.atIndex x) (s.atIndex x)).mpr
      (by rw [hs]; exact h x))
  have u : graphOn (rel E N) (c r) (c s) :=
    (Core.Hull.graphLaw (E := rel E N) (c ∘ ![r,s]) 0 1).mp t
  rw [← cs]
  exact (graphAbsolute J.tr _ _).mp u

lemma pointEval (r t : Rep E k B) {i} (hi : E i k)
    (h : ∀ x, graphValue E (r.atIndex x).val i (t.atIndex x).val) :
    graphValue E (c r).val i (c t).val := by
  obtain ⟨_,_,s,cs,hs⟩ := diagValue J.ctx J.data.reps J.fn J.map _ _ (fixedOrdinal J i hi)
  let _ : Nonempty (Part E B) := ⟨⟨k,J.data.dom.2.2.1⟩⟩
  let _ : Nonempty (Part E N) := ⟨c r⟩
  have v := pointwise J (Core.eval (0 : Fin 3) 1 2) ![r,s,t] (by
    intro x
    apply (sat_eval (E := rel E B) _ _ _ _).mpr
    exact (evalAbsolute J.data.dom.1 (r.atIndex x) (s.atIndex x) (t.atIndex x)).mpr
      (by rw [hs]; exact h x))
  have u : graphValue (rel E N) (c r) (c s) (c t) :=
    (sat_eval (E := rel E N) (c ∘ ![r,s,t]) 0 1 2).mp v
  rw [← cs]
  exact (evalAbsolute J.tr _ _ _).mp u

/- Lift an arbitrary short sequence through the projection and transpose its lifts.
The graph and evaluation formulas identify its image using the fixed indices. -/
lemma closed : Closed.ClosedUnder E k N := by
  rintro f ⟨d,hd,hf⟩
  let p : Rel 2 := Core.exist (Core.eval (some (up2 0)) v2 v0 ⊓
    Core.eval (some (up2 1)) v1 v0)
  let P := fun i g => ∃ y, graphValue E f i y ∧ graphValue E π g y
  have law (i g) : instanceRel E p ![f,π] i g ↔ P i g := by
    simp only [p,P,instanceRel,sat_ex,sat_inf,sat_eval,Option.elim]
    rfl
  have tot (i) (hi : E i d) : ∃ g, E g F ∧ P i g := by
    obtain ⟨y,hy⟩ := (hf.1.1.1 i).mp hi
    obtain ⟨r,hr⟩ := J.ctx.onto ⟨y,hf.2 _ _ hy⟩
    have h := projectionValue J r
    rw [hr] at h
    exact ⟨r.code,(J.data.reps _).mpr ⟨r.mem,r.fn⟩,y,hy,h⟩
  obtain ⟨s,hs,val⟩ := selectOn J.data.reg.H J.data.reg.ac d F P p ![f,π] law tot
  obtain ⟨r,hr,w⟩ := transpose J hd hs
  have gr := pointGraph J r hd hr
  have sub (i y) (hy : graphValue E f i y) : graphValue E (c r).val i y := by
    have id' := (hf.1.1.1 i).mpr ⟨y,hy⟩
    obtain ⟨g,hg⟩ := (hs.1.1.1 i).mp id'
    obtain ⟨z,hz,h⟩ := val i g hg
    obtain ⟨t,rfl⟩ := asRep J.data (hs.2 i g hg)
    have eq := (J.map t z h).trans ((hf.1.1.2 _ id').unique hz hy)
    rw [← eq]
    exact pointEval J r t (J.data.reg.hk.1.1 d hd i id') (fun x => w i _ hg x _ (t.law x))
  have eq : f = (c r).val := by
    apply graphExt J.data.reg.H hf.1 gr
    intro i y
    refine ⟨sub i y,fun h => ?_⟩
    have id' := (gr.1.1 i).mpr ⟨y,h⟩
    obtain ⟨z,hz⟩ := (hf.1.1.1 i).mp id'
    exact (gr.1.2 _ id').unique (sub i z hz) h ▸ hz
  rw [eq]
  exact (c r).property

omit J
open Core.Omega Core.Truth

lemma domainOfCodedHull {o p h : M} {D : Machine E o} {P : Programs}
    (res : Closed.CodedResult E D P k K p h) :
    ∃ X r B j, incl E p X ∧
      (∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y) ∧ Collapse.setIso E X r B j ∧
      graphValue E j k k ∧ (∀ x, E x k → graphValue E j x x) ∧
      (∀ x, E x K → graphValue E j x x) ∧ Domain E k K B ∧ Closed.Schemes E D P B := by
  obtain ⟨_,X,r,B,j,_,_,_,_,sub,_,_,_,_,er,iso,card,fk,fx,fK,cl,hk,ik,iK,sch,minus⟩ := res
  exact ⟨X,r,B,j,sub,er,iso,fk,fx,fK,⟨fun x hx y hy => iso.2.1 x hx y hy,
    card,hk,ik,iK,cl,minus⟩,sch⟩

include J

lemma liftConstants {s o : M} (hs : finiteSeq E B o s) :
    ∃ t, finiteSeq E F o t ∧ ∀ ξ, E ξ k → RowAt E t ξ s := by
  let p : Rel 2 := Core.exist (Core.eval (some (up2 0)) v2 v0 ⊓
    Core.ball (some (up2 1)) (Core.eval v2 v0 v1))
  let R := fun i f => ∃ x, graphValue E s i x ∧ ∀ ξ, E ξ k → graphValue E f ξ x
  have law (i f) : instanceRel E p ![s,k] i f ↔ R i f := by
    simp only [p,R,instanceRel,sat_ex,sat_inf,sat_eval,Core.ball,sat_all,sat_imp,
      memClause,Option.elim]
    rfl
  have tot (i) (hi : E i o) : ∃ f, E f F ∧ R i f := by
    obtain ⟨x,hx⟩ := (hs.1.1.1 i).mp hi
    obtain ⟨r,hr⟩ := constantRep J.data.reg.H J.data.dom ⟨x,hs.2 _ _ hx⟩
    refine ⟨r.code,(J.data.reps _).mpr ⟨r.mem,r.fn⟩,x,hx,fun ξ hξ => ?_⟩
    have u := r.law ⟨ξ,hξ⟩
    rw [hr] at u
    exact u
  obtain ⟨t,ht,val⟩ := selectOn J.data.reg.H J.data.reg.ac o F R p ![s,k] law tot
  refine ⟨t,ht,fun ξ hξ i f hf x hx => ?_⟩
  obtain ⟨y,hy,u⟩ := val i f hf
  rw [(hs.1.1.2 _ ((hs.1.1.1 _).mpr ⟨x,hx⟩)).unique hx hy]
  exact u ξ hξ

lemma rowUnique {s t u o ξ : M} (ht : finiteSeq E F o t) (hξ : E ξ k)
    (hs : graphOn E s o) (hu : graphOn E u o)
    (rs : RowAt E t ξ s) (ru : RowAt E t ξ u) : s = u := by
  have eq (i x y) (hx : graphValue E s i x) (hy : graphValue E u i y) : x = y := by
    obtain ⟨f,hf⟩ := (ht.1.1.1 i).mp ((hs.1.1 i).mpr ⟨x,hx⟩)
    exact (((J.data.reps _).mp (ht.2 _ _ hf)).2.1.2 ξ hξ).unique
      (rs i f hf x hx) (ru i f hf y hy)
  apply graphExt J.data.reg.H hs hu
  intro i x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (hu.1.1 i).mp ((hs.1.1 i).mpr ⟨_,hx⟩)
    rwa [eq i x y hx hy]
  · intro hx
    obtain ⟨y,hy⟩ := (hs.1.1 i).mp ((hu.1.1 i).mpr ⟨_,hx⟩)
    rwa [← eq i y x hy hx]

lemma codedElementary {o j b' d : M} {D : Machine E o} {P : Programs}
    (law : ∀ x y, graphValue E j x y ↔ Diag E k π x y)
    (L : CodedLos E D P k B A U F N π b' d) :
    CodedElementary E D P B N j b' d := by
  intro s hs
  obtain ⟨t,ht,rowS⟩ := liftConstants J hs
  obtain ⟨v,hv,along,tests⟩ := L t ht
  refine ⟨v,hv,?_,?_⟩
  · intro i x hx y hy
    obtain ⟨f,hf⟩ := (ht.1.1.1 i).mp ((hs.1.1.1 i).mpr ⟨x,hx⟩)
    exact (law x y).mpr ⟨f,along i f hf y hy,fun ξ hξ => rowS ξ hξ i f hf x hx⟩
  intro z hz
  obtain ⟨a,ha,test,iffU⟩ := tests z hz
  rw [iffU]
  constructor
  · intro truth
    exact J.data.result.1.2.2.2.1 k a J.data.result.1.2.1 ha
      (fun ξ hξ => (test ξ).mpr ⟨hξ,s,hs,rowS ξ hξ,truth⟩)
  · intro pos
    obtain ⟨ξ,hξ⟩ := J.data.result.1.2.2.1 a pos
    obtain ⟨hk,r,hr,rr,h⟩ := (test ξ).mp hξ
    rwa [rowUnique J ht hk hs.1 hr.1 (rowS ξ hk) rr]

omit J
open Core.Hull
open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02

variable {o l u s v h g : M} {Dm : Machine E o} {P : Programs}
local notation "𝓝" => Num E o
local notation "lift3" x:max => some (up2 x)
local notation "lift5" x:max => some (up4 x)

/- The assignments and bound stacks consist of representatives in F. Evaluate both rows at a common coordinate. -/
def AtRows (E : M → M → Prop) (B o n l p s h ξ : M) :=
  ∃ r t, finiteSeq E B o r ∧ RowAt E s ξ r ∧ finiteSeq E B n t ∧ RowAt E h ξ t ∧
    Holds E l p r t

def Transfer (E : M → M → Prop) (B k A U o n l u p s v h g : M) :=
  ∃ a, E a A ∧ (∀ ξ, E ξ k → (E ξ a ↔ AtRows E B o n l p s h ξ)) ∧
    (Holds E u p v g ↔ E a U)

/- Use a definable induction predicate so that depth can be an arbitrary member of the ambient omega. -/
def Below (Dm : Machine E o) (B k A U F N π l u s v : M) (d : 𝓝) :=
  ∀ p : 𝓝, E (depth Dm p).val d.val → ∀ n : 𝓝, ∀ h g,
    finiteSeq E F n.val h → finiteSeq E N n.val g → ClosedProof.Comp E π h g →
    Transfer E B k A U o n.val l u p.val s v h g

def rowAtForm (s ξ r : α) :=
  Core.univ (Core.univ ((Core.eval (up2 s) v1 v0).imp (Core.univ
    ((Core.eval (lift3 r) v2 v0).imp (Core.eval v1 (lift3 ξ) v0)))))

lemma rowAtLaw (w : α → M) (s ξ r : α) :
    Core.satisfies E (rowAtForm s ξ r) w ↔ RowAt E (w s) (w ξ) (w r) := by
  simp only [rowAtForm,sat_all,sat_imp,sat_eval,Option.elim,RowAt]

def rowsForm (B o n l p s h ξ : α) :=
  Core.exist (Core.exist (ClosedProof.seqF (up2 B) (up2 o) v1 ⊓
    (rowAtForm (up2 s) (up2 ξ) v1 ⊓ (ClosedProof.seqF (up2 B) (up2 n) v0 ⊓
    (rowAtForm (up2 h) (up2 ξ) v0 ⊓ holds (up2 l) (up2 p) v1 v0)))))

lemma rowsLaw (w : α → M) (B o n l p s h ξ : α) :
    Core.satisfies E (rowsForm B o n l p s h ξ) w ↔
      AtRows E (w B) (w o) (w n) (w l) (w p) (w s) (w h) (w ξ) := by
  simp only [rowsForm,sat_ex,sat_inf,ClosedProof.seqLaw,rowAtLaw,satHolds,Option.elim,AtRows]

def transferForm (B k A U o n l u p s v h g : α) :=
  Core.bex A (Core.ball (some k) ((Core.mem v0 v1).iff
    (rowsForm (up2 B) (up2 o) (up2 n) (up2 l) (up2 p) (up2 s) (up2 h) v0)) ⊓
    ((holds (some u) (some p) (some v) (some g)).iff (Core.mem v0 (some U))))

lemma transferLaw (w : α → M) (B k A U o n l u p s v h g : α) :
    Core.satisfies E (transferForm B k A U o n l u p s v h g) w ↔
      Transfer E (w B) (w k) (w A) (w U) (w o) (w n) (w l) (w u) (w p)
        (w s) (w v) (w h) (w g) := by
  simp only [transferForm,Core.bex,Core.ball,sat_ex,sat_inf,sat_all,sat_imp,
    Core.Truth.sat_iff,memClause,rowsLaw,satHolds,Option.elim,Transfer]

def belowFormLocal (P : Programs) (w z B k A U F N π l u s v d : α) :=
  Core.ball w ((Core.exist (test P .depth (up2 w) (up2 z) v1 v0 ⊓ Core.mem v0 (up2 d))).imp
    (Core.ball (some w) (Core.univ (Core.univ ((mapEntry v2 (up4 F) v1).imp
      ((mapEntry v2 (up4 N) v0).imp ((ClosedProof.compF (up4 π) v1 v0).imp
        (transferForm (up4 B) (up4 k) (up4 A) (up4 U) (up4 w) v2 (up4 l) (up4 u)
          v3 (up4 s) (up4 v) v1 v0))))))))

variable (T : Core.Truth.Context Dm P)
include T

lemma belowLaw (a : α → M) (w z B k A U F N π l u s v d : α) (i : 𝓝)
    (hw : a w = o) (hz : a z = Dm.ops.zero.val) (hd : a d = i.val) :
    Core.satisfies E (belowFormLocal P w z B k A U F N π l u s v d) a ↔
      Below Dm (a B) (a k) (a A) (a U) (a F) (a N) (a π) (a l) (a u) (a s) (a v) i := by
  have R := T.R
  unfold Machine.represents at R
  simp only [belowFormLocal,Core.ball,sat_all,sat_imp,sat_inf,sat_ex,memClause,
    satMap T,ClosedProof.compLaw,transferLaw,test,show @operation = @call from rfl,
    call_clause,Option.elim,hw,hz,hd,subAll (E := E) (o := o),R,Machine.exec,
    exists_eq_left,Below,depth]

lemma depthInduction (step : ∀ p : 𝓝, Below Dm B k A U F N π l u s v (depth Dm p) →
    ∀ n : 𝓝, ∀ h g, finiteSeq E F n.val h → finiteSeq E N n.val g →
      ClosedProof.Comp E π h g → Transfer E B k A U o n.val l u p.val s v h g) :
    ∀ d, Below Dm B k A U F N π l u s v d := by
  refine indN (base T) (Below Dm B k A U F N π l u s v)
    (belowFormLocal P (some 0) (some 1) (some 2) (some 3) (some 4) (some 5)
      (some 6) (some 7) (some 8) (some 9) (some 10) (some 11) (some 12) none)
    ![o,Dm.ops.zero.val,B,k,A,U,F,N,π,l,u,s,v]
    (fun i => belowLaw T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i rfl rfl rfl)
    (fun _ w => (T.Lw.empty _ w).elim) ?_
  intro i ih p hp
  apply step p
  intro y hy
  rcases ((base T).ltS _ _).mp hp with a|a
  · exact ih y (transLT T hy a)
  · rw [show depth Dm p = i from a] at hy
    exact ih y hy

include J

lemma losFromTransfer {b' d : M} (hb : MembershipStructure E B b')
    (hd : MembershipStructure E N d) (hl : Graph Dm false B b' B l)
    (hu : Graph Dm false N d N u)
    (ind : ∀ s v, finiteSeq E F o s → finiteSeq E N o v → ClosedProof.Comp E π s v →
      ∀ i, Below Dm B k A U F N π l u s v i) :
    CodedLos E Dm P k B A U F N π b' d := by
  intro s hs
  have target : finiteSeq E N F π := by
    refine ⟨J.fn,fun f y hy => ?_⟩
    obtain ⟨r,rfl⟩ := asRep J.data ((J.fn.1.1 _).mpr ⟨_,hy⟩)
    rw [← J.map r _ hy]
    exact (c r).property
  obtain ⟨v,hv,cv⟩ := ClosedProof.compose T.H hs target
  refine ⟨v,hv,?_,?_⟩
  · intro i f hf y hy
    obtain ⟨a,ha,h⟩ := (cv i y).mp hy
    rwa [(hs.1.1.2 _ ((hs.1.1.1 _).mpr ⟨_,hf⟩)).unique hf ha]
  intro p hp
  let z := Dm.ops.zero.val
  have empty (m t) (ht : finiteSeq E m z t) : t = z := by
    apply extSet T.H
    intro i
    exact iff_of_false (fun hi => by
      obtain ⟨j,hj,_⟩ := ht.1.2 i hi
      exact T.Lw.empty _ hj) (T.Lw.empty i)
  have no (i y) : ¬ graphValue E z i y := fun ⟨a,ha,_⟩ => T.Lw.empty a ha
  have cz : ClosedProof.Comp E π z z := fun i y =>
    iff_of_false (no i y) (fun ⟨a,ha,_⟩ => no _ _ ha)
  obtain ⟨a,ha,testA,truth⟩ := ind s v hs hv cv (Dm.ops.succ (depth Dm p)) p
    ((base T).self _) Dm.ops.zero z z (Core.Truth.emptySeq T F) (Core.Truth.emptySeq T N) cz
  refine ⟨a,ha,?_,(trueSpec T hd.1 hu _ _).trans truth⟩
  intro ξ
  constructor
  · intro hx
    have hk := ((J.data.alg a).mp ha).2 _ hx
    obtain ⟨r,t,hr,rowR,ht,_,q⟩ := (testA ξ hk).mp hx
    rw [empty B t ht] at q
    exact ⟨hk,r,hr,rowR,(trueSpec T hb.1 hl _ _).mpr q⟩
  · rintro ⟨hk,r,hr,rowR,q⟩
    exact (testA ξ hk).mpr ⟨r,z,hr,rowR,Core.Truth.emptySeq T B,
      fun i f hf => (no i f hf).elim,(trueSpec T hb.1 hl _ _).mp q⟩


omit T J

def Family (E : M → M → Prop) (k B i s : M) (r : Part E k → M) :=
  ∀ x, finiteSeq E B i (r x) ∧ RowAt E s x.val (r x)

omit [Nonempty M] in
lemma changeTrace {p q : Part E k → Prop} {a b : Prop}
    (pq : ∀ i, p i ↔ q i) (ab : a ↔ b) :
    Trace E k A U p a ↔ Trace E k A U q b := by
  rw [funext (fun i => propext (pq i)),propext ab]

variable {i : M} {r t : Part E k → M}
include J

lemma familyExists (hi : E i k) (hs : finiteSeq E F i s) :
    ∃ r, Family E k B i s r := by
  obtain ⟨a,fn,val⟩ := transpose J hi hs
  refine ⟨fun x => (a.atIndex x).val,fun x => ⟨⟨fn x,?_⟩,?_⟩⟩
  · rintro j y ⟨z,hz,q⟩
    exact (coordsIn J.data.dom.1 (J.data.dom.1 _ (a.atIndex x).property _ hz) q).2
  intro j f hf y hy
  have ji := (hs.1.1.1 _).mpr ⟨_,hf⟩
  obtain ⟨w,rfl⟩ := asRep J.data (hs.2 _ _ hf)
  have eq := ((fn x).1.2 _ ji).unique hy (val j _ hf x _ (w.law x))
  rw [eq]
  exact w.law x

lemma transferIff (hs : finiteSeq E F o s) (hh : finiteSeq E F i h)
    (fr : Family E k B o s r) (ft : Family E k B i h t) (p : M) :
    Transfer E B k A U o i l u p s v h g ↔
      Trace E k A U (fun x => Holds E l p (r x) (t x)) (Holds E u p v g) := by
  have eq (x : Part E k) : AtRows E B o i l p s h x.val ↔ Holds E l p (r x) (t x) := by
    constructor
    · rintro ⟨a,b,ha,ra,hb,rb,q⟩
      rwa [rowUnique J hs x.property (fr x).1.1 ha.1 (fr x).2 ra,
        rowUnique J hh x.property (ft x).1.1 hb.1 (ft x).2 rb]
    · exact fun q => ⟨_,_,(fr x).1,(fr x).2,(ft x).1,(ft x).2,q⟩
  constructor
  · rintro ⟨a,ha,w,z⟩
    exact ⟨a,⟨ha,((J.data.alg a).mp ha).2,fun x => (w x.val x.property).trans (eq x)⟩,z⟩
  · rintro ⟨a,⟨ha,_,w⟩,z⟩
    exact ⟨a,ha,fun x hx => (w ⟨x,hx⟩).trans (eq ⟨x,hx⟩).symm,z⟩

lemma falsity : Trace E k A U (fun _ => False) False := by
  have alg := algebra J.data.dom J.data.alg
  obtain ⟨a,ha,qa⟩ := alg.2.2.2.1 k alg.2.1
  have no (x) (hx : E x a) : False := ((qa x).mp hx).2 ((qa x).mp hx).1
  refine ⟨a,⟨ha,alg.1 _ ha,fun x => iff_false_intro (no _)⟩,False.elim,?_⟩
  intro h
  obtain ⟨x,hx⟩ := J.data.result.1.2.2.1 a h
  exact no x hx

lemma implication {p q : Part E k → Prop} {a b : Prop}
    (hp : Trace E k A U p a) (hq : Trace E k A U q b) :
    Trace E k A U (fun i => p i → q i) (a → b) := by
  apply impTrace J.ctx hp hq
  have alg := algebra J.data.dom J.data.alg
  obtain ⟨x,hx,_⟩ := hp
  obtain ⟨y,hy,_⟩ := hq
  obtain ⟨z,hz,qz⟩ := alg.2.2.2.1 _ hy.1
  obtain ⟨w,hw,qw⟩ := alg.2.2.2.2 _ _ hx.1 hz
  obtain ⟨a,ha,qa⟩ := alg.2.2.2.1 _ hw
  refine ⟨a,ha,alg.1 _ ha,fun i => ?_⟩
  simp [qa,qw,qz,i.property,hx.2.2 i,hy.2.2 i]

include T

lemma appendFamily {n : 𝓝} (hh : finiteSeq E F n.val h) (hg : finiteSeq E N n.val g)
    (ch : ClosedProof.Comp E π h g) (ft : Family E k B n.val h t) (w : Rep E k B) :
    ∃ a b z, finiteSeq E F (Dm.ops.succ n).val a ∧ finiteSeq E N (Dm.ops.succ n).val b ∧
      ClosedProof.Comp E π a b ∧ Family E k B (Dm.ops.succ n).val a z ∧
      appended E g n.val (c w).val b ∧
      ∀ i, appended E (t i) n.val (w.atIndex i).val (z i) := by
  have add (m f y) (hf : finiteSeq E m n.val f) (hy : E y m) :
      ∃ z, appended E f n.val y z ∧ finiteSeq E m (Dm.ops.succ n).val z := by
    obtain ⟨z,q,_⟩ := (((finiteSequences E T.H o T.ho m).2 _ n.property).2 f hf).2.2
      y hy _ (T.Lw.next n)
    exact ⟨z,q⟩
  obtain ⟨a,pa,ha⟩ := add F h w.code hh ((J.data.reps _).mpr ⟨w.mem,w.fn⟩)
  obtain ⟨b,pb,hb⟩ := add N g _ hg (c w).property
  choose z pz hz using fun i => add B (t i) _ (ft i).1 (w.atIndex i).property
  refine ⟨a,b,z,ha,hb,?_,?_,pb,pz⟩
  · intro j y
    rw [ClosedProof.appVal T.H pb,ch]
    simp only [ClosedProof.appVal T.H pa]
    constructor
    · rintro (⟨f,hf,q⟩|⟨rfl,rfl⟩)
      · exact ⟨f,.inl hf,q⟩
      · exact ⟨_,.inr ⟨rfl,rfl⟩,projectionValue J w⟩
    · rintro ⟨f,hf|⟨rfl,rfl⟩,q⟩
      · exact .inl ⟨_,hf,q⟩
      · exact .inr ⟨rfl,(J.map w y q).symm⟩
  intro x
  refine ⟨hz x,fun j f hf y hy => ?_⟩
  rw [ClosedProof.appVal T.H pa] at hf
  rw [ClosedProof.appVal T.H (pz x)] at hy
  rcases hf with hf|⟨rfl,rfl⟩
  · rcases hy with hy|⟨rfl,rfl⟩
    · exact (ft x).2 _ _ hf _ hy
    · exact (noLoop T.H _ ((hh.1.1.1 _).mpr ⟨_,hf⟩)).elim
  rcases hy with hy|⟨_,rfl⟩
  · exact (noLoop T.H _ (((ft x).1.1.1.1 _).mpr ⟨_,hy⟩)).elim
  · exact w.law x


def Body (E : M → M → Prop) (l p s h n y : M) :=
  ∃ a, appended E h n y a ∧ Holds E l p s a

omit J T in
lemma bodyIff (H : modelsZF E) {a n y p : M} (pa : appended E h n y a) :
    Body E l p s h n y ↔ Holds E l p s a := by
  refine ⟨?_,fun t => ⟨_,pa,t⟩⟩
  rintro ⟨b,pb,w⟩
  rwa [show a = b from extSet H fun z => (pa z).trans (pb z).symm]

local notation "nd" a:max x:max y:max => Dm.ops.mkNode (Dm.ops.num a) x y

/- A single representative witnesses failure of the universal quantifier wherever a counterexample exists. Its matrix test is then the universal test. -/
def Selects (Dm : Machine E o) (k B F l : M) :=
  ∀ n x y : Num E o, Dm.accepts false n (Dm.ops.mkNode (Dm.ops.num 4) x y) →
    ∀ s h, finiteSeq E F o s → finiteSeq E F n.val h →
    ∀ r t, Family E k B o s r → Family E k B n.val h t →
    ∃ w : Rep E k B, ∀ i,
      (∃ a : Part E B, ¬ Body E l x.val (r i) (t i) n.val a.val) →
      ¬ Body E l x.val (r i) (t i) n.val (w.atIndex i).val

variable {b' d : M}

lemma universalTransfer (hl : Graph Dm false B b' B l) (hu : Graph Dm false N d N u)
    (sel : Selects Dm k B F l) (hs : finiteSeq E F o s) (hv : finiteSeq E N o v)
    {n x y : 𝓝} (hh : finiteSeq E F n.val h) (hg : finiteSeq E N n.val g)
    (ch : ClosedProof.Comp E π h g) (fr : Family E k B o s r) (ft : Family E k B n.val h t)
    (hc : Dm.accepts false n (nd 4 x y))
    (ih : Below Dm B k A U F N π l u s v (depth Dm (nd 4 x y))) :
    Trace E k A U (fun i => Holds E l (nd 4 x y).val (r i) (t i))
      (Holds E u (nd 4 x y).val v g) := by
  let p := fun i (a : Part E B) => Body E l x.val (r i) (t i) n.val a.val
  let q := fun a : Part E N => Body E u x.val v g n.val a.val
  rw [(node4 T x y).1] at ih
  have lift (w : Rep E k B) : Trace E k A U (fun i => p i (w.atIndex i)) (q (c w)) := by
    obtain ⟨a,b,z,ha,hb,ab,fz,pb,pz⟩ := appendFamily J T hh hg ch ft w
    have zt := (transferIff J hs ha fr fz x.val).mp
      (ih x ((base T).self _) _ a b ha hb ab)
    exact (changeTrace (fun i => bodyIff T.H (pz i)) (bodyIff T.H pb)).mpr zt
  have W := sel n x y hc s h hs hh r t fr ft
  have testAll : ∃ a, Test E k A a (fun i => ∀ b, p i b) := by
    obtain ⟨w,hw⟩ := W
    obtain ⟨a,ha,_⟩ := lift w
    refine ⟨a,ha.1,ha.2.1,fun i => (ha.2.2 i).trans ⟨?_,fun h => h _⟩⟩
    exact fun z b => by_contra fun bad => hw i ⟨b,bad⟩ z
  refine (changeTrace ?_ ?_).mpr (allTrace J.ctx p q lift testAll W)
  · intro i
    rw [nodeAll T hl hc (fr i).1 (ft i).1]
    exact ⟨fun f b => f b.val b.property,fun f b hb => f ⟨b,hb⟩⟩
  · rw [nodeAll T hu hc hv hg]
    exact ⟨fun f b => f b.val b.property,fun f b hb => f ⟨b,hb⟩⟩


omit J in
lemma readUnique {n x : 𝓝} (hs : graphOn E s o) (hh : graphOn E h n.val)
    {a b : M} (ha : readVar Dm s h x a) (hb : readVar Dm s h x b) : a = b := by
  obtain ⟨i,⟨rfl,hi⟩|⟨rfl,hi⟩⟩ := ha <;>
    obtain ⟨j,⟨eq,hj⟩|⟨eq,hj⟩⟩ := hb
  all_goals
    have left := congrArg Dm.ops.left eq
    have right := congrArg Dm.ops.right eq
    simp only [T.Lw.fst,T.Lw.snd] at left right
  · subst j
    exact (hs.1.2 _ i.property).unique hi hj
  · exact ((base T).nz _ left).elim
  · exact ((base T).nz _ left.symm).elim
  · have e := (base T).inj left
    subst j
    exact (hh.1.2 _ ((hh.1.1 _).mpr ⟨_,hi⟩)).unique hi hj

lemma readFamily {n : 𝓝} (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h)
    (fr : Family E k B o s r) (ft : Family E k B n.val h t)
    (cv : ClosedProof.Comp E π s v) (ch : ClosedProof.Comp E π h g)
    (hv : finiteSeq E N o v) (hg : finiteSeq E N n.val g) (x : 𝓝) :
    ((∀ i a, ¬ readVar Dm (r i) (t i) x a) ∧ ∀ b, ¬ readVar Dm v g x b) ∨
    ∃ w : Rep E k B, (∀ i a, readVar Dm (r i) (t i) x a ↔ a = (w.atIndex i).val) ∧
      ∀ b, readVar Dm v g x b ↔ b = (c w).val := by
  by_cases f : ∃ y, readVar Dm s h x y
  · obtain ⟨y,hy⟩ := f
    obtain ⟨w,rfl⟩ := asRep J.data (readIn hs hh hy)
    refine .inr ⟨w,?_,?_⟩
    · intro i a
      have lift {d b z j} (hf : finiteSeq E F d b) (fz : Family E k B d b z)
          (q : graphValue E b j w.code) : graphValue E (z i) j (w.atIndex i).val := by
        obtain ⟨u,hu⟩ := ((fz i).1.1.1.1 j).mp ((hf.1.1.1 _).mpr ⟨_,q⟩)
        rwa [← (w.fn.1.2 _ i.property).unique ((fz i).2 _ _ q _ hu) (w.law i)]
      have z : readVar Dm (r i) (t i) x (w.atIndex i).val := by
        obtain ⟨j,⟨e,q⟩|⟨e,q⟩⟩ := hy
        · exact ⟨j,.inl ⟨e,lift hs fr q⟩⟩
        · exact ⟨j,.inr ⟨e,lift hh ft q⟩⟩
      exact ⟨fun u => readUnique T (fr i).1.1 (ft i).1.1 u z,fun e => e.symm ▸ z⟩
    · intro b
      have z := (ClosedProof.liftRead (D := Dm) cv ch x (c w).val).mpr
        ⟨_,hy,projectionValue J w⟩
      exact ⟨fun u => readUnique T hv.1 hg.1 u z,fun e => e.symm ▸ z⟩
  refine .inl ⟨?_,?_⟩
  · rintro i a ⟨j,⟨e,q⟩|⟨e,q⟩⟩
    · obtain ⟨y,hy⟩ := (hs.1.1.1 _).mp j.property
      exact f ⟨y,j,.inl ⟨e,hy⟩⟩
    · obtain ⟨y,hy⟩ := (hh.1.1.1 _).mp (((ft i).1.1.1.1 _).mpr ⟨_,q⟩)
      exact f ⟨y,j,.inr ⟨e,hy⟩⟩
  · intro b q
    obtain ⟨y,hy,_⟩ := (ClosedProof.liftRead cv ch x b).mp q
    exact f ⟨_,hy⟩

lemma atomTransfer {n : 𝓝} (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h)
    (fr : Family E k B o s r) (ft : Family E k B n.val h t)
    (cv : ClosedProof.Comp E π s v) (ch : ClosedProof.Comp E π h g)
    (hv : finiteSeq E N o v) (hg : finiteSeq E N n.val g)
    (eb : MembershipStructure E B b') (en : MembershipStructure E N d)
    (tag x y : 𝓝) (ne2 : tag ≠ Dm.ops.num 2) (ne3 : tag ≠ Dm.ops.num 3)
    (ne4 : tag ≠ Dm.ops.num 4) :
    Trace E k A U (fun i => Branch Dm B b' B l n (r i) (t i) tag x y)
      (Branch Dm N d N u n v g tag x y) := by
  have read := readFamily J T hs hh fr ft cv ch hv hg
  simp only [Branch,ne2,ne3,ne4,false_and,or_false]
  rcases read x with ⟨h1,h2⟩|⟨a,ha,ha'⟩
  · simpa [h1,h2] using falsity J
  rcases read y with ⟨h1,h2⟩|⟨b,hb,hb'⟩
  · simpa [h1,h2] using falsity J
  simp only [ha,ha',hb,hb',exists_eq_left,exists_and_left]
  by_cases q : tag = Dm.ops.num 0
  · subst tag
    simpa [T.Lw.inject.eq_iff,Subtype.ext_iff] using J.ctx.eq a b
  by_cases z : tag = Dm.ops.num 1
  · simp [z,T.Lw.inject.eq_iff]
    exact (changeTrace (fun i => eb.2 _ _ (a.atIndex i).property (b.atIndex i).property)
      (en.2 _ _ (c a).property (c b).property)).mpr (J.ctx.mem a b)
  simpa [q,z] using falsity J


lemma codedLosOfSelection (ok : E o k)
    (eb : MembershipStructure E B b') (en : MembershipStructure E N d)
    (hl : Graph Dm false B b' B l) (hu : Graph Dm false N d N u)
    (sel : Selects Dm k B F l) :
    CodedLos E Dm P k B A U F N π b' d := by
  apply losFromTransfer J T eb en hl hu
  intro s v hs hv cv
  obtain ⟨r,fr⟩ := familyExists J ok hs
  apply depthInduction T
  intro p ih n h g hh hg ch
  obtain ⟨t,ft⟩ := familyExists J (J.data.reg.hk.1.1 _ ok _ n.property) hh
  apply (transferIff J hs hh fr ft _).mpr
  by_cases hp : Dm.accepts false n p
  · by_cases node : ∃ tag x y, Dm.ops.mkNode tag x y = p
    · obtain ⟨tag,x,y,rfl⟩ := node
      by_cases all : tag = Dm.ops.num 4
      · subst tag
        exact universalTransfer J T hl hu sel hs hv hh hg ch fr ft hp ih
      refine (changeTrace (fun i => (holdsStep T hl hp (fr i).1 (ft i).1).trans
        (nodeBranch T tag x y)) ((holdsStep T hu hp hv hg).trans (nodeBranch T tag x y))).mpr ?_
      by_cases imp : tag = Dm.ops.num 3
      · subst tag
        rw [(node3 T x y).1] at ih
        have bounds (a b : 𝓝) :
            E a.val (Dm.ops.succ (Dm.ops.max a b)).val ∧
            E b.val (Dm.ops.succ (Dm.ops.max a b)).val := by
          by_cases ab : E a.val b.val
          · rw [(T.Lw.maximum a b).1 ab]
            exact ⟨((base T).ltS _ _).mpr (.inl ab),(base T).self _⟩
          rw [(T.Lw.maximum a b).2 ab]
          exact ⟨(base T).self _,((base T).ltS _ _).mpr (leCases T ab)⟩
        have z := bounds (depth Dm x) (depth Dm y)
        have tx := (transferIff J hs hh fr ft _).mp (ih x z.1 n h g hh hg ch)
        have ty := (transferIff J hs hh fr ft _).mp (ih y z.2 n h g hh hg ch)
        simpa [Branch,T.Lw.inject.eq_iff] using implication J tx ty
      apply atomTransfer J T hs hh fr ft cv ch hv hg eb en tag x y _ imp all
      intro unary
      subst tag
      have bad := hp.2.2.resolve_left (by decide)
      change Dm.compute .usesUnary Dm.ops.zero Dm.ops.zero (nd 2 x y) = Dm.ops.zero at bad
      rw [computeNode T] at bad
      simp only [Ops.branch,Machine.Laws.zero_num Dm.ops,
        Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T] at bad
      simp [T.Lw.inject.eq_iff] at bad
    have no {m e a b l : M} : ¬ Core.Truth.Step Dm m e m l n p a b := by
      rintro ⟨tag,x,y,q,_⟩
      exact node ⟨tag,x,y,q⟩
    exact (changeTrace (fun i => iff_false_intro (mt
      (holdsStep T hl hp (fr i).1 (ft i).1).mp no))
      (iff_false_intro (mt (holdsStep T hu hp hv hg).mp no))).mpr (falsity J)
  exact (changeTrace (fun i => iff_false_intro (mt (validOf T hl (ft i).1) hp))
    (iff_false_intro (mt (validOf T hu hg) hp))).mpr (falsity J)


omit J T

omit [Nonempty M] in
lemma pairBound (dom : Domain E k K B) (hb : E b B) :
    ∃ a, E a B ∧ ∀ x y, E x k → E y b → ∃ z, E z a ∧ kuratowski E x y z := by
  let d : Part E B := ⟨k,dom.2.2.1⟩
  let u : Part E B := ⟨b,hb⟩
  let _ : Nonempty (Part E B) := ⟨d⟩
  have m := dom.2.2.2.2.2.2 inferInstance
  have coll := @m.2.2.2.2.2.2.2.2.2
  have make := (pairingSemantics (rel E B)).mp m.2.2.1
  let p : Rel 1 := Core.pair (up2 0) v1 v0
  let q : Rel 1 := Core.ball (up2 0) (Core.bex v1 (Core.pair v3 v1 v0))
  have law (x a : Part E B) : instanceRel (rel E B) q ![u] x a ↔
      ∀ y, rel E B y u → ∃ z, rel E B z a ∧ kuratowski (rel E B) x y z := by
    simp only [instanceRel,q,Core.ball,Core.bex,sat_all,sat_imp,sat_ex,sat_inf,
      memClause,sat_pair,Option.elim]
    rfl
  have tot (x : Part E B) (_ : rel E B x d) : ∃ a, instanceRel (rel E B) q ![u] x a := by
    have pr (y z : Part E B) : instanceRel (rel E B) p ![x] y z ↔
        kuratowski (rel E B) x y z := by
      simp only [instanceRel,p,sat_pair,Option.elim]
      rfl
    have pairs (y : Part E B) (_ : rel E B y u) : ∃ z, instanceRel (rel E B) p ![x] y z := by
      obtain ⟨s,hs⟩ := make x x
      obtain ⟨t,ht⟩ := make x y
      obtain ⟨z,hz⟩ := make s t
      exact ⟨z,(pr y z).mpr ⟨s,hs,t,ht,hz⟩⟩
    obtain ⟨a,ha⟩ := coll p ![x] u pairs
    refine ⟨a,(law x a).mpr fun y hy => ?_⟩
    obtain ⟨z,hz,w⟩ := ha y hy
    exact ⟨z,hz,(pr y z).mp w⟩
  obtain ⟨w,hw⟩ := coll q ![u] d tot
  obtain ⟨a,ha⟩ := (unionSemantics (rel E B)).mp m.2.2.2.1 w
  refine ⟨a.val,a.property,fun x y hx hy => ?_⟩
  let i : Part E B := ⟨x,dom.1 _ d.property _ hx⟩
  let j : Part E B := ⟨y,dom.1 _ hb _ hy⟩
  obtain ⟨t,ht,qt⟩ := hw i hx
  obtain ⟨z,hz,pz⟩ := (law i t).mp qt j hy
  exact ⟨z.val,(ha z).mpr ⟨t,ht,hz⟩,(pairAbsolute dom.1 i j z).mp pz⟩

include J in
lemma choosePairs (R : M → M → Prop) {b a : M} (hb : E b B)
    (tot : ∀ x, E x k → ∃ y, E y b ∧ R x y)
    (bound : ∀ x y, E x k → E y b → ∃ z, E z a ∧ kuratowski E x y z)
    {w : M} (hw : E w B) (cutR : ∀ x y z, E x k → E y b → kuratowski E x y z →
      (E z w ↔ E z a ∧ R x y)) :
    ∃ r : Rep E k B, ∀ x, R x.val (r.atIndex x).val := by
  have tr := J.data.dom.1
  let d : Part E B := ⟨k,J.data.dom.2.2.1⟩
  let u : Part E B := ⟨b,hb⟩
  let t : Part E B := ⟨w,hw⟩
  let _ : Nonempty (Part E B) := ⟨d⟩
  have m := J.data.dom.2.2.2.2.2.2 inferInstance
  let p : Rel 2 := Core.mem v0 (up2 0) ⊓ Core.eval (up2 1) v1 v0
  have law (x y : Part E B) (hx : rel E B x d) :
      instanceRel (rel E B) p ![u,t] x y ↔ E y.val b ∧ R x.val y.val := by
    have eq : instanceRel (rel E B) p ![u,t] x y ↔
        rel E B y u ∧ graphValue (rel E B) t x y := by
      simp only [instanceRel,p,sat_inf,memClause,sat_eval,Option.elim]
      rfl
    rw [eq,evalAbsolute tr]
    refine and_congr_right fun hy => ⟨?_,?_⟩
    · rintro ⟨z,hz,q⟩
      exact ((cutR _ _ _ hx hy q).mp hz).2
    · intro q
      obtain ⟨z,hz,pz⟩ := bound _ _ hx hy
      exact ⟨z,(cutR _ _ _ hx hy pz).mpr ⟨hz,q⟩,pz⟩
  have total (x : Part E B) (hx : rel E B x d) :
      ∃ y, instanceRel (rel E B) p ![u,t] x y := by
    obtain ⟨y,hy,q⟩ := tot _ hx
    exact ⟨⟨y,tr _ hb _ hy⟩,(law x _ hx).mpr ⟨hy,q⟩⟩
  obtain ⟨f,hf,val⟩ := selectWitness J.data.reg.H tr m p ![u,t] d total
  obtain ⟨r,er⟩ := represent tr f.property ((graphAbsolute tr f d).mp hf)
  refine ⟨r,fun x => ?_⟩
  let i : Part E B := ⟨x.val,tr _ d.property _ x.property⟩
  obtain ⟨y,hy,q⟩ := val i x.property
  have v := (evalAbsolute tr f i y).mp hy
  rw [← er] at v
  rw [(r.fn.1.2 _ x.property).unique (r.law x) v]
  exact ((law i y x.property).mp q).2


/- Two presentations of the same relation allow Collection on the two slots and Separation on a set of ordered pairs. -/
def Presented (Dm : Machine E o) (P : Programs) (B b' k : M) (R : M → M → Prop) :=
  (∃ z : Num E o, Dm.accepts false Dm.ops.zero z ∧ ∃ s, finiteSeq E B o s ∧
    ∃ i j : Num E o, ∀ x y, E x k → E y B →
      (matrix E P o B b' z.val s i.val j.val x y ↔ R x y)) ∧
  (∃ z : Num E o, Dm.accepts false Dm.ops.zero z ∧ ∃ s, finiteSeq E B o s ∧
    ∃ i : Num E o, ∀ x y a, E x k → E y B → kuratowski E x y a →
      (matrix E P o B b' z.val s i.val i.val a a ↔ R x y))

def CounterRelation (E : M → M → Prop) (B k l p n : M) (r t : Part E k → M) (x y : M) :=
  ∀ hx : E x k, (∃ a, E a B ∧ ¬ Body E l p (r ⟨x,hx⟩) (t ⟨x,hx⟩) n a) →
    ¬ Body E l p (r ⟨x,hx⟩) (t ⟨x,hx⟩) n y

def Presentations (Dm : Machine E o) (P : Programs) (k B F : M) :=
  ∀ b' l, MembershipStructure E B b' → Graph Dm false B b' B l →
  ∀ n x y : Num E o, Dm.accepts false n (Dm.ops.mkNode (Dm.ops.num 4) x y) →
  ∀ s h, finiteSeq E F o s → finiteSeq E F n.val h →
  ∀ r t, Family E k B o s r → Family E k B n.val h t →
  Presented Dm P B b' k (CounterRelation E B k l x.val n.val r t)

include J T in
lemma losOfPresentations (ok : E o k) (sch : Closed.Schemes E Dm P B)
    (codes : Presentations Dm P k B F) (en : MembershipStructure E N d) :
    ∃ b', MembershipStructure E B b' ∧ CodedLos E Dm P k B A U F N π b' d := by
  obtain ⟨b',sb,ab,scheme⟩ := sch
  have eb : MembershipStructure E B b' := ⟨sb,ab⟩
  obtain ⟨l,hl,_⟩ := graphExists T false B b' B
  obtain ⟨u,hu,_⟩ := graphExists T false N d N
  refine ⟨b',eb,codedLosOfSelection J T ok eb en hl hu ?_⟩
  intro n x y hc s h hs hh r t fr ft
  let R := CounterRelation E B k l x.val n.val r t
  obtain ⟨⟨z,hz,v,hv,i,j,cz⟩,w,hw,q,hq,m,cw⟩ :=
    codes b' l eb hl n x y hc s h hs hh r t fr ft
  have dom := J.data.dom
  have tot (a) (ha : E a k) : ∃ b, E b B ∧ R a b := by
    by_cases ex : ∃ b, E b B ∧ ¬ Body E l x.val (r ⟨a,ha⟩) (t ⟨a,ha⟩) n.val b
    · obtain ⟨b,hb,bad⟩ := ex
      exact ⟨b,hb,fun _ _ => bad⟩
    exact ⟨k,dom.2.2.1,fun _ h => (ex h).elim⟩
  obtain ⟨b,hb,col⟩ := ((scheme z hz v hv i j).2 k dom.2.2.1).2.1 (by
    intro a ha
    obtain ⟨c,hc,p⟩ := tot a ha
    exact ⟨c,hc,(cz a c ha hc).mpr p⟩)
  have onB (a) (ha : E a k) : ∃ c, E c b ∧ R a c := by
    obtain ⟨c,hc,p⟩ := col a ha
    exact ⟨c,hc,(cz a c ha (dom.1 _ hb _ hc)).mp p⟩
  obtain ⟨a,ha,bd⟩ := pairBound dom hb
  obtain ⟨p,hp,cutP⟩ := ((scheme w hw q hq m m).2 a ha).1
  obtain ⟨f,hf⟩ := choosePairs J R hb onB bd hp (fun i j z hi hj pair =>
    (cutP z).trans (and_congr_right' (cw i j z hi (dom.1 _ hb _ hj) pair)))
  refine ⟨f,fun i bad => hf i i.property ?_⟩
  obtain ⟨b,bad⟩ := bad
  exact ⟨b.val,b.property,bad⟩

end PowerProof

open PowerProof in
theorem localEmbedding : Specs.JointFoundations.FND02.localEmbedding_type.{w} := by
  intro M _ E H ac k hi tp n q u R hier K level B dom
  obtain ⟨A,U,e,alg,result,S⟩ := sampledFilter H ac hi tp dom
  obtain ⟨F,reps⟩ := representatives H B k
  have D : Data E k K B A e U F :=
    ⟨Patterns.regularData H ac hi,S,dom,alg,result,reps⟩
  obtain ⟨o,ok,ho⟩ := uncountable hi
  obtain ⟨g,Q,T,Z⟩ := quotient D
  obtain ⟨N,π,tr,fn,ran,c,C,map⟩ := collapseProjection D Z (wellFounded D ho ok Z)
  have J : Projection E k K B A e U F N π c := ⟨D,C,tr,fn,map⟩
  obtain ⟨j,hj,law,into,el⟩ := diagonal C reps fn map
  have small := ((rankSizes E H ac (fun _ => k) () hi q u R hier).2 K level).1
  have fixed := fixedSet J dom.2.2.2.2.1 (hier.2.2.2.1 _ _ level).1 small
  obtain ⟨l,hl⟩ := (hj.1.1 k).mp dom.2.2.1
  exact ⟨A,U,F,N,π,j,alg,result,reps,tr,fn,ran,los C reps map,law,hj,into,el,
    fun x hx => (law x x).mpr (fixed x hx),fun x hx => (law x x).mpr (fixedOrdinal J x hx),
    ⟨l,hl,moves J ((law k l).mp hl)⟩,PowerProof.closed J⟩

open PowerProof in
theorem localEmbeddingOfPresentations {M : Type w} [Nonempty M] (E : M → M → Prop)
    (H : modelsZF E) (ac : Core.satisfies E choiceAx default) (k : M)
    (hi : Core.satisfies E (stronglyInaccessible ()) (fun _ => k))
    (tp : Core.satisfies E (treeProperty ()) (fun _ => k))
    {n} (q : Core.ClassRec.Rel n) (u : Fin n → M) (R : M → M → Prop)
    (hier : hierarchy E R (instanceRel E q u))
    (K : M) (level : instanceRel E q u k K) (B : M) (dom : Domain E k K B)
    (o : M) (ho : Core.Omega.leastInductive E o) (Dm : Machine E o) (P : Core.Truth.Programs)
    (laws : Dm.Laws) (rep : Dm.represents P) (sch : Closed.Schemes E Dm P B)
    (pres : ∀ F, (∀ f, E f F ↔ E f B ∧ graphOn E f k) → Presentations Dm P k B F) :
    CodedConstruction E Dm P k K B := by
  obtain ⟨A,U,e,alg,result,S⟩ := sampledFilter H ac hi tp dom
  obtain ⟨F,reps⟩ := representatives H B k
  have D : Data E k K B A e U F :=
    ⟨Patterns.regularData H ac hi,S,dom,alg,result,reps⟩
  obtain ⟨o',ok',ho'⟩ := uncountable hi
  have eq : o = o' := extSet H fun a => ⟨ho.2 _ ho'.1 a,ho'.2 _ ho.1 a⟩
  have ok : E o k := eq.symm ▸ ok'
  obtain ⟨g,Q,T,Z⟩ := quotient D
  obtain ⟨N,π,tr,fn,ran,c,C,map⟩ := collapseProjection D Z (wellFounded D ho ok Z)
  have J : Projection E k K B A e U F N π c := ⟨D,C,tr,fn,map⟩
  obtain ⟨j,hj,law,into,el⟩ := diagonal C reps fn map
  have small := ((rankSizes E H ac (fun _ => k) () hi q u R hier).2 K level).1
  have fixed := fixedSet J dom.2.2.2.2.1 (hier.2.2.2.1 _ _ level).1 small
  obtain ⟨l,hl⟩ := (hj.1.1 k).mp dom.2.2.1
  obtain ⟨d,hn,en,_⟩ := setSatGuard E H o ho Dm P laws rep N (fun v => v l (into _ _ hl))
  have Tm : Core.Truth.Context Dm P := ⟨H,ho,laws,rep⟩
  obtain ⟨b,eb,L⟩ := losOfPresentations J Tm ok sch (pres F reps) (d := d) ⟨hn,en⟩
  exact ⟨A,U,F,N,π,j,alg,result,reps,tr,fn,ran,los C reps map,law,⟨hj,into,el,
    fun x hx => (law x x).mpr (fixed x hx),fun x hx => (law x x).mpr (fixedOrdinal J x hx),
    ⟨l,hl,moves J ((law k l).mp hl)⟩,PowerProof.closed J⟩,
    b,d,eb,⟨hn,en⟩,L,codedElementary J law L⟩

end JointFoundations.FND02

/- Translate a matrix evaluated on rows to a code with the representatives as parameters. The translation itself uses internal induction. -/
namespace JointFoundations.FND02.PowerProof.Translate
open Core Core.LocalPower Core.Hereditary Codes Codes.Grid Core.Truth Core.Omega Core.Hull
open FirstOrder.Language
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o B e l s h g a : M}
  {D : Machine E o} {P : Programs} {α : Type}
local notation "N" => Codes.Num E o
local notation "Z" => D.ops.zero
local notation "S" => D.ops.succ
local notation "nd" a:max x:max y:max => D.ops.mkNode (D.ops.num a) x y
variable (T : Core.Truth.Context D P) {n m x y : Codes.Num E o}

def Slot (D : Machine E o) (n x : Num E o) :=
  (∃ i, D.ops.pair D.ops.zero i = x) ∨
  (∃ i : Num E o, E i.val n.val ∧ D.ops.pair (D.ops.succ i) D.ops.zero = x)

include T

lemma slotStats (u : Slot D n x) :
    D.ops.variableStep .malformed Z Z x = Z ∧
    ¬ E n.val (D.ops.variableStep .levels Z Z x).val := by
  rcases u with ⟨i,rfl⟩|⟨i,h,rfl⟩
  · simp [Ops.variableStep,T.Lw.fst,(T.Lw.select Z Z _ _).1 rfl,T.Lw.empty _]
  · simp only [Ops.variableStep,T.Lw.fst,T.Lw.snd,
      (T.Lw.select (S i) Z Z Z).2 ((base T).nz i),(T.Lw.select Z Z _ _).1 rfl,true_and]
    exact fun p => ((base T).ltS _ _).mp p |>.elim ((base T).asymm h)
      (fun e => noLoop T.H _ (e ▸ h : E i.val i.val))

lemma underMax (a b : N) (ha : ¬ E n.val a.val) (hb : ¬ E n.val b.val) :
    ¬ E n.val (D.ops.max a b).val := by
  by_cases h : E a.val b.val
  · rwa [(T.Lw.maximum a b).1 h]
  rwa [(T.Lw.maximum a b).2 h]

lemma atomOK (a : Slot D n x) (b : Slot D n y) :
    D.accepts false n (nd 0 x y) ∧ D.accepts false n (nd 1 x y) := by
  obtain ⟨i,j⟩ := slotStats T a
  obtain ⟨k,r⟩ := slotStats T b
  have z := (T.Lw.maximum Z Z).2 (T.Lw.empty _)
  have m := underMax T _ _ j r
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [i,k,z,m]

lemma impOK (a : D.accepts false n x) (b : D.accepts false n y) :
    D.accepts false n (nd 3 x y) := by
  have z := (T.Lw.maximum Z Z).2 (T.Lw.empty _)
  have m := underMax T _ _ a.2.1 b.2.1
  have h := a.2.2.resolve_left (by decide)
  have j := b.2.2.resolve_left (by decide)
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [a.1,b.1,h,j,z,m]

lemma allOK (a : D.accepts false (S n) x) :
    D.accepts false n (nd 4 x Z) := by
  have h := a.2.2.resolve_left (by decide)
  have m : ¬ E n.val (D.ops.pred (D.compute .levels Z Z x)).val := by
    have k := a.2.1
    generalize D.compute .levels Z Z x = d at k ⊢
    rcases (base T).casesN d with rfl|⟨j,rfl⟩
    · rw [show D.ops.pred (base T).z = Z from T.Lw.predZero]
      exact T.Lw.empty _
    rw [show D.ops.pred ((base T).s j) = j from T.Lw.predSucc j]
    exact mt ((base T).sLt n j).mpr k
  simp only [Machine.accepts,computeNode T,Ops.branch]
  simp only [Machine.Laws.zero_num D.ops,Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T]
  simp only [← Machine.Laws.zero_num D.ops]
  simp [a.1,h,m]

lemma botOK (n : N) : D.accepts false n Z := by
  have z (t) : D.compute t Z Z Z = Z := by
    rw [T.Lw.recursion,Ops.step,(T.Lw.select Z Z _ _).1 rfl]
  simp [Machine.accepts,z,T.Lw.empty _]



lemma oldSlot (a : Slot D n x) : Slot D (S n) x := by
  rcases a with h|⟨i,hi,q⟩
  · exact .inl h
  exact .inr ⟨i,((base T).ltS _ _).mpr (.inl hi),q⟩

lemma oldRead {v : M} (p : appended E h n.val a g) (r : readVar D s h x v) :
    readVar D s g x v := by
  obtain ⟨j,q|⟨q,hj⟩⟩ := r
  · exact ⟨j,.inl q⟩
  exact ⟨j,.inr ⟨q,(ClosedProof.appVal T.H p _ _).mpr (.inl hj)⟩⟩

lemma impLaw (hl : Graph D false B e B l) (hs : finiteSeq E B o s) (hh : finiteSeq E B n.val h)
    (a : D.accepts false n x) (b : D.accepts false n y) :
    Holds E l (nd 3 x y).val s h ↔ (Holds E l x.val s h → Holds E l y.val s h) := by
  rw [holdsStep T hl (impOK T a b) hs hh,nodeBranch T]
  simp [Branch,T.Lw.inject.eq_iff]

local notation "U" => Part E B

/- Compile fixed formulas with arbitrary internal free and bound slot numbers. -/
lemma compile (hl : Graph D false B e B l) (eb : MembershipStructure E B e)
    {j : ℕ} (p : L.BoundedFormula α j) (f : α ⊕ Fin j → N) (hf : ∀ i, Slot D n (f i)) :
    letI := interpret (rel E B)
    ∃ z : N, D.accepts false n z ∧
      ∀ s h, finiteSeq E B o s → finiteSeq E B n.val h →
      ∀ (v : α → U) (b : Fin j → U),
      (∀ i, readVar D s h (f i) (Sum.elim v b i).val) →
      (Holds E l z.val s h ↔ p.Realize v b) := by
  let _ := interpret (rel E B)
  induction p generalizing n with
  | falsum => exact ⟨Z,botOK T n,fun s h _ _ _ _ _ => iff_of_false (botFalse T hl s h) id⟩
  | equal a b =>
    obtain ⟨i,rfl⟩ := varTerm a
    obtain ⟨j,rfl⟩ := varTerm b
    have ok := (atomOK T (hf i) (hf j)).1
    refine ⟨_,ok,fun s h hs hh v b r => ?_⟩
    have read (i y) : readVar D s h (f i) y ↔ y = (Sum.elim v b i).val :=
      ⟨fun t => readUnique T hs.1 hh.1 t (r i),fun t => t.symm ▸ r i⟩
    rw [holdsStep T hl ok hs hh,nodeBranch T]
    simp [Branch,T.Lw.inject.eq_iff,read,Subtype.val_inj]
    rfl
  | rel a ts =>
    let i := Fin.cast a.down.symm 0
    let j := Fin.cast a.down.symm 1
    obtain ⟨k,hk⟩ := varTerm (ts i)
    obtain ⟨m,hm⟩ := varTerm (ts j)
    have ok := (atomOK T (hf k) (hf m)).2
    refine ⟨_,ok,fun s h hs hh v b r => ?_⟩
    have read (i y) : readVar D s h (f i) y ↔ y = (Sum.elim v b i).val :=
      ⟨fun t => readUnique T hs.1 hh.1 t (r i),fun t => t.symm ▸ r i⟩
    rw [holdsStep T hl ok hs hh,nodeBranch T]
    change _ ↔ rel E B ((ts i).realize (Sum.elim v b)) ((ts j).realize (Sum.elim v b))
    rw [hk,hm]
    simpa [Branch,T.Lw.inject.eq_iff,read] using eb.2 _ _ (Sum.elim v b k).property
      (Sum.elim v b m).property
  | imp p q ip iq =>
    obtain ⟨x,hx,rx⟩ := ip f hf
    obtain ⟨y,hy,ry⟩ := iq f hf
    refine ⟨_,impOK T hx hy,fun s h hs hh v b r => ?_⟩
    exact (impLaw T hl hs hh hx hy).trans (imp_congr (rx s h hs hh v b r) (ry s h hs hh v b r))
  | @all j p ih =>
    let f' := Sum.elim (f ∘ Sum.inl) (Fin.snoc (f ∘ Sum.inr) (D.ops.pair (S n) Z))
    have ok : ∀ i, Slot D (S n) (f' i) := by
      rintro (i|i)
      · exact oldSlot T (hf (.inl i))
      cases i using Fin.lastCases with
      | last => simp only [f',Sum.elim_inr,Fin.snoc_last]; exact .inr ⟨n,(base T).self n,rfl⟩
      | cast i => simpa [f'] using oldSlot T (hf (.inr i))
    obtain ⟨x,hx,rx⟩ := ih f' ok
    refine ⟨_,allOK T hx,fun s h hs hh v b r => ?_⟩
    rw [nodeAll T hl (allOK T hx) hs hh,BoundedFormula.realize_all]
    have step (y : U) (g) (q : appended E h n.val y.val g) :
        Holds E l x.val s g ↔ p.Realize v (Fin.snoc b y) := by
      apply rx s g hs (appendSeq T hh y.property q)
      rintro (i|i)
      · exact oldRead T q (r (.inl i))
      cases i using Fin.lastCases with
      | last =>
        simp only [f',Sum.elim_inr,Fin.snoc_last]
        exact ⟨n,.inr ⟨rfl,lastRead T q⟩⟩
      | cast i => simpa [f'] using oldRead T q (r (.inr i))
    constructor
    · intro a y
      obtain ⟨g,q,w⟩ := a y.val y.property
      exact (step y g q).mp w
    · intro a y hy
      obtain ⟨g,⟨q,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ n.property).2 h hh).2.2 y hy _ (T.Lw.next n)
      exact ⟨g,q,(step ⟨y,hy⟩ g q).mpr (a _)⟩


local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (u4 x)
local notation "u6" x:max => some (u5 x)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

omit T
variable {W v : M}

/- W records pairs of source and target environments. Each environment consists of an assignment and a stack. -/
def Track (E : M → M → Prop) (W s h v g : M) :=
  ∃ a, kuratowski E s h a ∧ Holds E W a v g
def trackF (W s h v g : α) :=
  Core.exist (Core.pair (some s) (some h) v0 ⊓ holds (some W) v0 (some v) (some g))
lemma trackLaw (b : α → M) (W s h v g : α) :
    Core.satisfies E (trackF W s h v g) b ↔ Track E (b W) (b s) (b h) (b v) (b g) := by
  simp only [trackF,sat_ex,sat_inf,sat_pair,satHolds,Option.elim,Track]

def SeqOK (E : M → M → Prop) (B o n m W : M) :=
  ∀ s h v g, Track E W s h v g →
    finiteSeq E B o s ∧ finiteSeq E B n h ∧ finiteSeq E B o v ∧ finiteSeq E B m g
def seqOKF (B o n m W : α) :=
  Core.univ (Core.univ (Core.univ (Core.univ ((trackF (u4 W) v3 v2 v1 v0).imp
    (ClosedProof.seqF (u4 B) (u4 o) v3 ⊓ (ClosedProof.seqF (u4 B) (u4 n) v2 ⊓
    (ClosedProof.seqF (u4 B) (u4 o) v1 ⊓ ClosedProof.seqF (u4 B) (u4 m) v0)))))))
lemma seqOKLaw (b : α → M) (B o n m W : α) :
    Core.satisfies E (seqOKF B o n m W) b ↔ SeqOK E (b B) (b o) (b n) (b m) (b W) := by
  simp only [seqOKF,sat_all,sat_imp,sat_inf,trackLaw,ClosedProof.seqLaw,Option.elim,SeqOK]

-- An input variable is absent, copied from a slot, or obtained by evaluation.
def Recipe (D : Machine E o) (W : M) (x j k : Num E o) (f : Bool) :=
  ∀ s h v g, Track E W s h v g → ∃ a b,
    readVar D v g j a ∧ readVar D v g k b ∧
    ∀ y, readVar D s h x y ↔ if f then graphValue E a b y else y = a

def Access (D : Machine E o) (W : M) :=
  ∀ x : Num E o, (∀ s h v g, Track E W s h v g → ∀ y, ¬ readVar D s h x y) ∨
    ∃ j k : Num E o, Recipe D W x j k false ∨ Recipe D W x j k true

def recipeF (P : Programs) (o z W x j k : α) (f : Bool) :=
  Core.univ (Core.univ (Core.univ (Core.univ ((trackF (u4 W) v3 v2 v1 v0).imp
    (Core.exist (Core.exist (lookupVar P (u6 o) (u6 z) (u2 v1) (u2 v0) (u6 j) v1 ⊓
      (lookupVar P (u6 o) (u6 z) (u2 v1) (u2 v0) (u6 k) v0 ⊓ Core.univ
        ((lookupVar P (u3 (u4 o)) (u3 (u4 z)) (u3 v3) (u3 v2) (u3 (u4 x)) v0).iff
          (if f then Core.eval v2 v1 v0 else Core.eq v0 v2))))))))))

def accessF (P : Programs) (o z W : α) :=
  Core.ball o (Core.univ (Core.univ (Core.univ (Core.univ ((trackF (u5 W) v3 v2 v1 v0).imp
    (Core.univ (lookupVar P (u6 o) (u6 z) (some v3) (some v2) (some v4) v0).not))))) ⊔
    Core.bex (some o) (Core.bex (u2 o)
      (recipeF P (u3 o) (u3 z) (u3 W) v2 v1 v0 false ⊔ recipeF P (u3 o) (u3 z) (u3 W) v2 v1 v0 true)))

include T
lemma recipeLaw (a : α → M) (w z W x j k : α) (f : Bool) (i p q : N)
    (hw : a w = o) (hz : a z = D.ops.zero.val) (hx : a x = i.val) (hj : a j = p.val) (hk : a k = q.val) :
    Core.satisfies E (recipeF P w z W x j k f) a ↔ Recipe D (a W) i p q f := by
  cases f <;> simp only [recipeF,sat_all,sat_imp,trackLaw,sat_ex,sat_inf,Core.Truth.sat_iff,
    sat_eq,sat_eval,Option.elim,Recipe,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    refine forall_congr' fun s => forall_congr' fun h => forall_congr' fun v =>
      forall_congr' fun g => imp_congr_right fun _ => exists_congr fun b =>
      exists_congr fun c => and_congr (lookupSpec T _ _ _ _ _ _ _ p (by exact hw) (by exact hz) (by exact hj))
        (and_congr (lookupSpec T _ _ _ _ _ _ _ q (by exact hw) (by exact hz) (by exact hk)) (forall_congr' fun y =>
          iff_congr (lookupSpec T _ _ _ _ _ _ _ i (by exact hw) (by exact hz) (by exact hx)) Iff.rfl))

lemma accessLaw (a : α → M) (w z W : α) (hw : a w = o) (hz : a z = D.ops.zero.val) :
    Core.satisfies E (accessF P w z W) a ↔ Access D (a W) := by
  simp only [accessF,Core.ball,sat_all,sat_imp,memClause,sat_or,sat_bex,sat_not,trackLaw,Option.elim,
    hw,subAll (E := E) (o := o),subEx (E := E) (o := o),Access]
  refine forall_congr' fun i => or_congr ?_ (exists_congr fun j => exists_congr fun k =>
    or_congr (recipeLaw T _ _ _ _ _ _ _ _ i j k (by exact hw) (by exact hz) rfl rfl rfl)
      (recipeLaw T _ _ _ _ _ _ _ _ i j k (by exact hw) (by exact hz) rfl rfl rfl))
  exact forall_congr' fun s => forall_congr' fun h => forall_congr' fun v =>
    forall_congr' fun g => imp_congr_right fun _ => forall_congr' fun y =>
      not_congr (lookupSpec T _ _ _ _ _ _ _ i (by exact hw) (by exact hz) rfl)



def Sim (D : Machine E o) (l W : M) (m p : Num E o) :=
  ∃ q : Num E o, D.accepts false m q ∧
    ∀ s h v g, Track E W s h v g → (Holds E l p.val s h ↔ Holds E l q.val v g)

/- At every smaller depth, any matrix admits a simulation on every compatible set of environments. -/
def Good (D : Machine E o) (B l : M) (d : Num E o) :=
  ∀ p : Num E o, E (depth D p).val d.val → ∀ n m : Num E o, ∀ W,
    SeqOK E B o n.val m.val W → Access D W → Sim D l W m p

def simF (P : Programs) (o z l W m p : α) :=
  Core.bex o (validAt P false (some o) (some z) (some m) v0 ⊓
    Core.univ (Core.univ (Core.univ (Core.univ ((trackF (u5 W) v3 v2 v1 v0).imp
      ((holds (u5 l) (u5 p) v3 v2).iff (holds (u5 l) v4 v1 v0)))))))

def goodF (P : Programs) (w z B l d : α) :=
  Core.ball w ((Core.exist (test P .depth (u2 w) (u2 z) v1 v0 ⊓ Core.mem v0 (u2 d))).imp
    (Core.ball (some w) (Core.ball (u2 w) (Core.univ
      ((seqOKF (u4 B) (u4 w) v2 v1 v0).imp ((accessF P (u4 w) (u4 z) v0).imp
        (simF P (u4 w) (u4 z) (u4 l) v0 v1 v3)))))))

lemma simLaw (a : α → M) (w z l W m p : α) (i j : N)
    (hw : a w = o) (hz : a z = D.ops.zero.val) (hm : a m = i.val) (hp : a p = j.val) :
    Core.satisfies E (simF P w z l W m p) a ↔ Sim D (a l) (a W) i j := by
  simp only [simF,sat_bex,sat_inf,sat_all,sat_imp,trackLaw,Core.Truth.sat_iff,
    satHolds,Option.elim,hw,subEx (E := E) (o := o),hp,Sim]
  refine exists_congr fun q => and_congr ?_ Iff.rfl
  exact accepts_clause T.R false _ _ _ _ _ i q (by exact hw) (by exact hz) (by exact hm) rfl

lemma goodLaw (a : α → M) (w z B l d : α) (i : N)
    (hw : a w = o) (hz : a z = D.ops.zero.val) (hd : a d = i.val) :
    Core.satisfies E (goodF P w z B l d) a ↔ Good D (a B) (a l) i := by
  have R := T.R
  unfold Machine.represents at R
  simp only [goodF,Core.ball,sat_all,sat_imp,sat_inf,sat_ex,memClause,seqOKLaw,
    test,show @operation = @call from rfl,call_clause,Option.elim,hw,hz,hd,
    subAll (E := E) (o := o),R,Machine.exec,exists_eq_left,Good,depth]
  exact forall_congr' fun p => imp_congr_right fun _ => forall_congr' fun n =>
    forall_congr' fun m => forall_congr' fun W => imp_congr_right fun _ =>
      imp_congr (accessLaw T _ _ _ _ (by exact hw) (by exact hz))
        (simLaw T _ _ _ _ _ _ _ m p (by exact hw) (by exact hz) rfl rfl)

open private cut seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

lemma buildTrack (n m : N) (B : M) (R : M → M → M → M → Prop) {j}
    (p : Form (Option (Option (Option (Option (Fin j)))))) (b : Fin j → M)
    (law : ∀ s h v g, Core.satisfies E p (fun i => i.elim g (fun i => i.elim v
      (fun i => i.elim h (fun i => i.elim s b)))) ↔ R s h v g)
    (ok : ∀ s h v g, R s h v g →
      finiteSeq E B o s ∧ finiteSeq E B n.val h ∧ finiteSeq E B o v ∧ finiteSeq E B m.val g) :
    ∃ W, SeqOK E B o n.val m.val W ∧ ∀ s h v g, Track E W s h v g ↔ R s h v g := by
  obtain ⟨f,hf,_⟩ := existsMaps E T.H o B
  obtain ⟨a,ha,_⟩ := (finiteSequences E T.H o T.ho B).1
  obtain ⟨w,hw,_⟩ := existsProduct E T.H f a
  obtain ⟨d,hd,_⟩ := existsProduct E T.H w w
  let Q := fun z => ∃ s h v g, R s h v g ∧ ∃ a, kuratowski E s h a ∧ Key E a v g z
  let q : Form (Option (Fin j)) :=
    Core.exist (Core.exist (Core.exist (Core.exist
      (Formula.relabel (Option.map (Option.map (Option.map (Option.map some)))) p ⊓
        Core.exist (Core.pair v4 v3 v0 ⊓ key v0 v2 v1 (some v4))))))
  have qlaw (z) : Core.satisfies E q (fun i => i.elim z b) ↔ Q z := by
    simp only [q,sat_ex,sat_inf,sat_pair,satKey,Option.elim,Q]
    refine exists_congr fun s => exists_congr fun h => exists_congr fun v =>
      exists_congr fun g => and_congr ?_ Iff.rfl
    let _ := interpret E
    unfold Core.satisfies
    rw [Formula.realize_relabel]
    refine Iff.trans ?_ (law s h v g)
    apply iff_of_eq
    apply congrArg (Formula.Realize p)
    funext i
    rcases i with _|(_|(_|(_|i))) <;> rfl
  obtain ⟨W,hW⟩ := cut T.H d Q q b qlaw
  have val (s h v g) : Track E W s h v g ↔ R s h v g := by
    constructor
    · rintro ⟨i,pi,z,hz,pz⟩
      obtain ⟨_,s',h',v',g',r,j,pj,qj⟩ := (hW z).mp hz
      obtain ⟨rfl,rfl,rfl⟩ := keyInj T pz qj
      obtain ⟨rfl,rfl⟩ := Arithmetic.coords T.H pi pj
      exact r
    · intro r
      obtain ⟨hs,hh,hv,hg⟩ := ok _ _ _ _ r
      obtain ⟨i,pi,_⟩ := pairExists E T.H s h
      obtain ⟨z,pz⟩ := makeKey T i v g
      refine ⟨i,pi,z,(hW z).mpr ⟨?_,s,h,v,g,r,i,pi,pz⟩,pz⟩
      obtain ⟨j,pj,qj⟩ := pz
      exact (hd z).mpr ⟨i,(hw i).mpr ⟨s,(hf s).mpr ((seqIff T.H _ _ _).mp hs),
        h,(ha h).mpr ⟨_,n.property,hh⟩,pi⟩,j,(hw j).mpr ⟨v,(hf v).mpr ((seqIff T.H _ _ _).mp hv),
        g,(ha g).mpr ⟨_,m.property,hg⟩,pj⟩,qj⟩
  exact ⟨W,fun s h v g q => ok s h v g ((val s h v g).mp q),val⟩


def Pushed (E : M → M → Prop) (B n m W s a v b : M) :=
  ∃ h g y, Track E W s h v g ∧ E y B ∧ appended E h n y a ∧ appended E g m y b

/- Pushing the same element onto both stacks preserves access to the old variables and makes the new variable directly readable. -/
lemma push (seq : SeqOK E B o n.val m.val W) (acc : Access D W) :
    ∃ V, SeqOK E B o (S n).val (S m).val V ∧ Access D V ∧
      ∀ s a v b, Track E V s a v b ↔ Pushed E B n.val m.val W s a v b := by
  let p : Form (Option (Option (Option (Option (Fin 4))))) :=
    Core.exist (Core.exist (Core.exist
      (trackF (u3 (u4 0)) (u3 v3) v2 (u3 v1) v1 ⊓
        (Core.mem v0 (u3 (u4 1)) ⊓
          (appendForm v2 (u3 (u4 2)) v0 (u3 v2) ⊓ appendForm v1 (u3 (u4 3)) v0 (u3 v0))))))
  obtain ⟨V,hV,r⟩ := buildTrack T (S n) (S m) B (Pushed E B n.val m.val W)
    p ![W,B,n.val,m.val] (by
      intro s a v b
      simp only [p,sat_ex,sat_inf,trackLaw,memClause,appendForm,sat_all,Core.Truth.sat_iff,
        sat_or,sat_pair,Option.elim,Pushed,appended]
      rfl) (by
      rintro s a v b ⟨h,g,y,q,hy,pa,pb⟩
      obtain ⟨hs,hh,hv,hg⟩ := seq _ _ _ _ q
      exact ⟨hs,appendSeq T hh hy pa,hv,appendSeq T hg hy pb⟩)
  refine ⟨V,hV,?_,r⟩
  intro x
  by_cases j : D.ops.pair (S n) Z = x
  · subst x
    refine .inr ⟨D.ops.pair (S m) Z,D.ops.pair (S m) Z,.inl ?_⟩
    intro s a v b q
    obtain ⟨h,g,y,t,hy,pa,pb⟩ := (r _ _ _ _).mp q
    have rd : readVar D v b (D.ops.pair (S m) Z) y := ⟨m,.inr ⟨rfl,lastRead T pb⟩⟩
    have rx : readVar D s a (D.ops.pair (S n) Z) y := ⟨n,.inr ⟨rfl,lastRead T pa⟩⟩
    obtain ⟨hs,ha,_⟩ := hV _ _ _ _ q
    exact ⟨y,y,rd,rd,fun z => ⟨fun hz => readUnique T hs.1 ha.1 hz rx,by rintro rfl; exact rx⟩⟩
  have eq {s a h y z : M} (pa : appended E h n.val y a) :
      readVar D s a x z ↔ readVar D s h x z := by
    refine ⟨?_,oldRead T pa⟩
    rintro ⟨i,q|⟨e,w⟩⟩
    · exact ⟨i,.inl q⟩
    rcases (ClosedProof.appVal T.H pa _ _).mp w with w|⟨u,_⟩
    · exact ⟨i,.inr ⟨e,w⟩⟩
    have h : i = n := Subtype.ext u
    subst i
    exact (j e).elim
  have lift {i k f} (w : Recipe D W x i k f) : Recipe D V x i k f := by
    intro s a v b q
    obtain ⟨h,g,y,t,hy,pa,pb⟩ := (r _ _ _ _).mp q
    obtain ⟨c,d,hc,hd,u⟩ := w _ _ _ _ t
    exact ⟨c,d,oldRead T pb hc,oldRead T pb hd,fun z => (eq pa).trans (u z)⟩
  rcases acc x with w|⟨i,k,w⟩
  · refine .inl fun s a v b q z => ?_
    obtain ⟨h,g,y,t,hy,pa,pb⟩ := (r _ _ _ _).mp q
    exact mt (eq pa).mp (w _ _ _ _ t z)
  exact .inr ⟨i,k,w.imp lift lift⟩


variable (hl : Graph D false B e B l) (eb : MembershipStructure E B e)
include hl eb

lemma template (p : Form α) (f : α → N) (hf : ∀ i, Slot D n (f i)) :
    ∃ z : N, D.accepts false n z ∧
      ∀ s h, finiteSeq E B o s → finiteSeq E B n.val h →
      ∀ v : α → U, (∀ i, readVar D s h (f i) (v i).val) →
      (Holds E l z.val s h ↔ truth (rel E B) p v) := by
  obtain ⟨z,hz,q⟩ := compile T hl eb p (Sum.elim f Fin.elim0)
    (Sum.rec hf (fun i => i.elim0))
  refine ⟨z,hz,fun s h hs hh v r => q s h hs hh v Fin.elim0 ?_⟩
  rintro (i|i)
  · exact r i
  exact i.elim0

def getF (f : Bool) (a b x : α) := if f then Core.eval a b x else Core.eq x a

def atomF (f r : Bool) (tag : ℕ) : Form (Fin 4) :=
  Core.exist (Core.exist (getF f (u2 0) (u2 1) v1 ⊓
    (getF r (u2 2) (u2 3) v0 ⊓ (if tag = 0 then Core.eq v1 v0 else Core.mem v1 v0))))

omit hl eb T [Nonempty M] in
lemma slotOf {v a} (q : graphOn E h m.val) (r : readVar D v h x a) : Slot D m x := by
  obtain ⟨i,⟨j,_⟩|⟨j,u⟩⟩ := r
  · exact .inl ⟨i,j⟩
  exact .inr ⟨i,(q.1.1 _).mpr ⟨_,u⟩,j⟩

omit hl eb T [Nonempty M] in
lemma getLaw (tr : Core.transSet E B) [Nonempty (Part E B)] (v : α → U)
    (f : Bool) (a b y : α) :
    Core.satisfies (rel E B) (getF f a b y) v ↔
      if f then graphValue E (v a).val (v b).val (v y).val else (v y).val = (v a).val := by
  cases f
  · exact (sat_eq _ _ _).trans Subtype.ext_iff
  · exact (sat_eval _ _ _ _).trans (evalAbsolute tr _ _ _)

lemma atomSim (tr : Core.transSet E B)
    (seq : SeqOK E B o n.val m.val W) (ne : ∃ s h v g, Track E W s h v g)
    {tag i j k d : N} {f r : Bool}
    (rx : Recipe D W x i j f) (ry : Recipe D W y k d r)
    (ht : tag = D.ops.num 0 ∨ tag = D.ops.num 1)
    (hp : D.accepts false n (D.ops.mkNode tag x y)) :
    Sim D l W m (D.ops.mkNode tag x y) := by
  classical
  let t : ℕ := if tag = D.ops.num 0 then 0 else 1
  have slots : ∀ z, Slot D m (![i,j,k,d] z) := by
    obtain ⟨s,h,v,g,w⟩ := ne
    obtain ⟨_,_,hv,hg⟩ := seq _ _ _ _ w
    obtain ⟨a,b,p,q,_⟩ := rx _ _ _ _ w
    obtain ⟨c,u,o,z,_⟩ := ry _ _ _ _ w
    intro j
    fin_cases j
    · exact slotOf hg.1 p
    · exact slotOf hg.1 q
    · exact slotOf hg.1 o
    · exact slotOf hg.1 z
  obtain ⟨z,hz,law⟩ := template T hl eb (atomF f r t) ![i,j,k,d] slots
  refine ⟨z,hz,fun s h v g w => ?_⟩
  obtain ⟨hs,hh,hv,hg⟩ := seq _ _ _ _ w
  obtain ⟨a,b,pa,pb,ax⟩ := rx _ _ _ _ w
  obtain ⟨c,u,pc,pu,ay⟩ := ry _ _ _ _ w
  let args : Fin 4 → U := ![⟨a,readIn hv hg pa⟩,⟨b,readIn hv hg pb⟩,
    ⟨c,readIn hv hg pc⟩,⟨u,readIn hv hg pu⟩]
  have q := law v g hv hg args (by
    intro i
    fin_cases i
    · exact pa
    · exact pb
    · exact pc
    · exact pu)
  rw [q,holdsStep T hl hp hs hh,nodeBranch T]
  let _ : Nonempty (Part E B) := ⟨args 0⟩
  have eq : (∃ A C, readVar D s h x A ∧ readVar D s h y C ∧
      (if t = 0 then A = C else E A C)) ↔
      Core.satisfies (rel E B) (atomF f r t) args := by
    simp only [atomF,sat_ex,sat_inf,getLaw tr,Option.elim]
    have endLaw (A C : U) : Core.satisfies (rel E B)
        (if t = 0 then Core.eq v1 v0 else Core.mem v1 v0)
        (fun i => i.elim C (fun i => i.elim A args)) ↔
        (if t = 0 then A.val = C.val else E A.val C.val) := by
      split
      · exact (sat_eq ..).trans Subtype.ext_iff
      · exact memClause ..
    constructor
    · rintro ⟨A,C,p,q,v⟩
      exact ⟨⟨A,readIn hs hh p⟩,⟨C,readIn hs hh q⟩,(ax _).mp p,(ay _).mp q,(endLaw _ _).mpr v⟩
    · rintro ⟨A,C,p,q,v⟩
      exact ⟨A.val,C.val,(ax _).mpr p,(ay _).mpr q,(endLaw _ _).mp v⟩
  refine Iff.trans ?_ eq
  have edge (a b) (p : readVar D s h x a) (q : readVar D s h y b) :=
    eb.2 a b (readIn hs hh p) (readIn hs hh q)
  rcases ht with rfl|rfl <;> simp [Branch,T.Lw.inject.eq_iff,t]
  exact exists_congr fun a => and_congr_right fun p => exists_congr fun b =>
    and_congr_right fun q => edge a b p q


omit eb in
lemma simFalse (p : N) (fail : ∀ s h v g, Track E W s h v g → ¬ Holds E l p.val s h) :
    Sim D l W m p :=
  ⟨_,botOK T m,fun s h v g w => iff_of_false (fail s h v g w) (botFalse T hl v g)⟩

lemma simStep (tr : Core.transSet E B) (p : N) (ih : Good D B l (depth D p))
    (seq : SeqOK E B o n.val m.val W) (acc : Access D W) :
    Sim D l W m p := by
  by_cases ne : ∃ s h v g, Track E W s h v g
  case neg => exact simFalse T hl p (fun s h v g w => (ne ⟨s,h,v,g,w⟩).elim)
  by_cases hp : D.accepts false n p
  case neg => exact simFalse T hl p (fun s h v g w => mt (validOf T hl (seq s h v g w).2.1) hp)
  by_cases node : ∃ tag x y, D.ops.mkNode tag x y = p
  case neg =>
    apply simFalse T hl
    intro s h v g w q
    obtain ⟨hs,hh,_⟩ := seq _ _ _ _ w
    obtain ⟨tag,x,y,e,_⟩ := (holdsStep T hl hp hs hh).mp q
    exact node ⟨_,_,_,e⟩
  obtain ⟨tag,x,y,rfl⟩ := node
  by_cases all : tag = D.ops.num 4
  · subst tag
    obtain ⟨V,sv,av,ev⟩ := push T seq acc
    rw [(node4 T x y).1] at ih
    obtain ⟨z,hz,q⟩ := ih x ((base T).self _) _ _ V sv av
    refine ⟨_,allOK T hz,fun s h v g w => ?_⟩
    obtain ⟨hs,hh,hv,hg⟩ := seq _ _ _ _ w
    rw [nodeAll T hl hp hs hh,nodeAll T hl (allOK T hz) hv hg]
    constructor
    · intro u a ha
      obtain ⟨b,pb,hb⟩ := u a ha
      obtain ⟨c,⟨pc,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ m.property).2 g hg).2.2 a ha _ (T.Lw.next m)
      exact ⟨c,pc,(q s b v c ((ev ..).mpr ⟨h,g,a,w,ha,pb,pc⟩)).mp hb⟩
    · intro u a ha
      obtain ⟨c,pc,hc⟩ := u a ha
      obtain ⟨b,⟨pb,_⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ n.property).2 h hh).2.2 a ha _ (T.Lw.next n)
      exact ⟨b,pb,(q s b v c ((ev ..).mpr ⟨h,g,a,w,ha,pb,pc⟩)).mpr hc⟩
  by_cases imp : tag = D.ops.num 3
  · subst tag
    rw [(node3 T x y).1] at ih
    have bounds (a b : N) : E a.val (S (D.ops.max a b)).val ∧ E b.val (S (D.ops.max a b)).val := by
      by_cases ab : E a.val b.val
      · rw [(T.Lw.maximum a b).1 ab]
        exact ⟨((base T).ltS _ _).mpr (.inl ab),(base T).self _⟩
      rw [(T.Lw.maximum a b).2 ab]
      exact ⟨(base T).self _,((base T).ltS _ _).mpr (leCases T ab)⟩
    have z := bounds (depth D x) (depth D y)
    obtain ⟨a,ha,ra⟩ := ih x z.1 n m W seq acc
    obtain ⟨b,hb,rb⟩ := ih y z.2 n m W seq acc
    refine ⟨_,impOK T ha hb,fun s h v g w => ?_⟩
    obtain ⟨hs,hh,hv,hg⟩ := seq _ _ _ _ w
    rw [impLaw T hl hv hg ha hb,holdsStep T hl hp hs hh,nodeBranch T]
    simpa [Branch,T.Lw.inject.eq_iff] using imp_congr (ra s h v g w) (rb s h v g w)
  have unary : tag ≠ D.ops.num 2 := by
    rintro rfl
    have bad := hp.2.2.resolve_left (by decide)
    change D.compute .usesUnary Z Z (nd 2 x y) = Z at bad
    rw [computeNode T] at bad
    simp only [Ops.branch,Machine.Laws.zero_num D.ops,
      Machine.Laws.succ_num,show natOps.succ 0 = 1 from rfl,selTag T] at bad
    simp [T.Lw.inject.eq_iff] at bad
  have yes (s h v g) (w : Track E W s h v g) (q : Holds E l (D.ops.mkNode tag x y).val s h) :
      (tag = D.ops.num 0 ∨ tag = D.ops.num 1) ∧ ∃ a b, readVar D s h x a ∧ readVar D s h y b := by
    obtain ⟨hs,hh,_⟩ := seq _ _ _ _ w
    rw [holdsStep T hl hp hs hh,nodeBranch T] at q
    simp only [Branch,unary,imp,all,false_and,or_false] at q
    obtain ⟨a,b,pa,pb,r⟩ := q
    exact ⟨r.imp And.left And.left,a,b,pa,pb⟩
  by_cases ht : tag = D.ops.num 0 ∨ tag = D.ops.num 1
  case neg => exact simFalse T hl _ fun s h v g w q => ht (yes s h v g w q).1
  rcases acc x with no|⟨i,j,r⟩
  · apply simFalse T hl
    intro s h v g w q
    obtain ⟨a,_,ha,_⟩ := (yes s h v g w q).2
    exact no s h v g w a ha
  rcases acc y with no|⟨k,d,t⟩
  · apply simFalse T hl
    intro s h v g w q
    obtain ⟨_,b,_,hb⟩ := (yes s h v g w q).2
    exact no s h v g w b hb
  rcases r with r|r <;> rcases t with t|t <;> exact atomSim T hl eb tr seq ne r t ht hp

lemma simulate (tr : Core.transSet E B) (p : N)
    (seq : SeqOK E B o n.val m.val W) (acc : Access D W) :
    Sim D l W m p := by
  have ind : ∀ d, Good D B l d := by
    refine indN (base T) (Good D B l) (goodF P (some 0) (some 1) (some 2) (some 3) none)
      ![o,D.ops.zero.val,B,l] (fun i => goodLaw T _ _ _ _ _ _ i rfl rfl rfl)
      (fun _ h => (T.Lw.empty _ h).elim) ?_
    intro i prev x hx n m W seq acc
    apply simStep T hl eb tr x _ seq acc
    intro y hy
    rcases ((base T).ltS _ _).mp hx with h|h
    · exact prev y (transLT T hy h)
    rw [show depth D x = i from h] at hy
    exact prev y hy
  exact ind (S (depth D p)) p ((base T).self _) _ _ W seq acc


omit hl eb
open Core.ClassRec
variable {k K F b : M} {i j : Codes.Num E o}
local notation "nm" a:max => D.ops.num a
local notation "idx" a:max i:max => D.ops.pair (nm a) i
local notation "I" => idx 2 Z
local notation "J" => idx 3 Z

/- Use tags 0 and 1 for free and bound representatives. The two spare slots with tags 2 and 3 carry the scheme arguments. -/
def Packed (D : Machine E o) (s h v : M) :=
  (∀ i : Num E o, ∀ f, graphValue E s i.val f →
    graphValue E v (D.ops.pair (D.ops.num 0) i).val f) ∧
  ∀ i : Num E o, ∀ f, graphValue E h i.val f →
    graphValue E v (D.ops.pair (D.ops.num 1) i).val f

lemma tags {a b : ℕ} {i j : N} (q : (idx a i).val = (idx b j).val) : a = b ∧ i = j := by
  have u := congrArg D.ops.left (show idx a i = idx b j from Subtype.ext q)
  have v := congrArg D.ops.right (show idx a i = idx b j from Subtype.ext q)
  rw [T.Lw.fst,T.Lw.fst] at u
  rw [T.Lw.snd,T.Lw.snd] at v
  exact ⟨T.Lw.inject u,v⟩

def columnF (P : Programs) (o a s i y : α) :=
  Core.ball o ((paired P (some o) (some a) v0 (some i)).imp
    (Core.univ ((Core.eval (u2 s) v1 v0).imp (Core.eq v0 (u2 y)))))

lemma columnLaw (p : α → M) (w a s i y : α) (j : N) (hw : p w = o) (ha : p a = j.val) :
    Core.satisfies E (columnF P w a s i y) p ↔
    ∀ u : N, p i = (D.ops.pair j u).val → ∀ f, graphValue E (p s) u.val f → f = p y := by
  have R := T.R
  unfold Machine.represents at R
  simp only [columnF,Core.ball,sat_all,sat_imp,memClause,paired,show @operation = @call from rfl,
    call_clause,sat_eval,sat_eq,Option.elim,hw,ha,subAll (E := E) (o := o),R,Machine.exec]

lemma pack (ac : Core.satisfies E choiceAx default) (dom : Domain E k K B)
    (reps : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h) :
    ∃ v, finiteSeq E B o v ∧ Packed D s h v := by
  let p : Rel 5 := columnF P (u2 0) (u2 1) (u2 2) v1 v0 ⊓ columnF P (u2 0) (u2 3) (u2 4) v1 v0
  let b := ![o,(nm 0).val,s,(nm 1).val,h]
  let R := fun i y => (∀ u : N, i = (idx 0 u).val → ∀ f, graphValue E s u.val f → f = y) ∧
    ∀ u : N, i = (idx 1 u).val → ∀ f, graphValue E h u.val f → f = y
  have law (i y) : instanceRel E p b i y ↔ R i y := by
    unfold instanceRel p
    rw [sat_inf]
    exact and_congr (columnLaw T _ _ _ _ _ _ (nm 0) rfl rfl)
      (columnLaw T _ _ _ _ _ _ (nm 1) rfl rfl)
  have tot (i) (_ : E i o) : ∃ y, E y B ∧ R i y := by
    by_cases q : ∃ u : N, i = (idx 0 u).val
    · obtain ⟨u,rfl⟩ := q
      obtain ⟨y,hy,uy⟩ := hs.1.1.2 _ u.property
      refine ⟨y,((reps y).mp (hs.2 _ _ hy)).1,?_,fun v e => (by decide : 0 ≠ 1) (tags T e).1 |>.elim⟩
      intro v e f hf
      rw [← (tags T e).2] at hf
      exact uy f hf
    have no (y) (u : N) (e : i = (idx 0 u).val) : ∀ f, graphValue E s u.val f → f = y :=
      (q ⟨_,e⟩).elim
    by_cases r : ∃ u : N, i = (idx 1 u).val ∧ ∃ y, graphValue E h u.val y
    · obtain ⟨u,rfl,y,hy⟩ := r
      refine ⟨y,((reps y).mp (hh.2 _ _ hy)).1,no y,?_⟩
      intro v e f hf
      rw [← (tags T e).2] at hf
      exact (hh.1.1.2 _ ((hh.1.1.1 _).mpr ⟨_,hy⟩)).unique hf hy
    exact ⟨k,dom.2.2.1,no k,fun u e f hf => (r ⟨u,e,f,hf⟩).elim⟩
  obtain ⟨v,hv,col⟩ := selectOn T.H ac o B R p b law tot
  refine ⟨v,hv,?_,?_⟩
  · intro i f hf
    obtain ⟨y,hy⟩ := (hv.1.1.1 _).mp (idx 0 i).property
    rwa [(col _ _ hy).1 i rfl f hf]
  · intro i f hf
    obtain ⟨y,hy⟩ := (hv.1.1.1 _).mp (idx 1 i).property
    rwa [(col _ _ hy).2 i rfl f hf]

def Keeps (E : M → M → Prop) (b i j v : M) :=
  ∀ d, d ≠ i → d ≠ j → ∀ f, graphValue E b d f → graphValue E v d f

lemma keepPack (pb : Packed D s h b) (kp : Keeps E b (I).val (J).val v) :
    Packed D s h v := by
  have lift {a : ℕ} (ha : a ≠ 2) (hb : a ≠ 3) (u : N) :=
    kp (idx a u).val (fun q => ha (tags T q).1) (fun q => hb (tags T q).1)
  exact ⟨fun i f hf => lift (by decide) (by decide) i f (pb.1 i f hf),
    fun i f hf => lift (by decide) (by decide) i f (pb.2 i f hf)⟩


omit T
/- The target stack starts with the coordinate and a proposed witness. The source uses the corresponding rows with the witness appended. -/
def Start (E : M → M → Prop) (B k o n m z u d b i j s h r t v g : M) :=
  finiteSeq E B o r ∧ finiteSeq E B m t ∧ finiteSeq E B o v ∧ finiteSeq E B d g ∧
  Keeps E b i j v ∧ ∃ ξ y a, E ξ k ∧ graphValue E g z ξ ∧ graphValue E g u y ∧
    RowAt E s ξ r ∧ finiteSeq E B n a ∧ RowAt E h ξ a ∧ appended E a n y t

def keepF (b i j v : α) :=
  Core.univ ((Core.eq v0 (some i)).not.imp ((Core.eq v0 (some j)).not.imp
    (Core.univ ((Core.eval (u2 b) v1 v0).imp (Core.eval (u2 v) v1 v0)))))

def startF (B k o n m z u d b i j s h r t v g : α) :=
  ClosedProof.seqF B o r ⊓ (ClosedProof.seqF B m t ⊓ (ClosedProof.seqF B o v ⊓
    (ClosedProof.seqF B d g ⊓ (keepF b i j v ⊓ Core.exist (Core.exist (Core.exist
      (Core.mem v2 (u3 k) ⊓ (Core.eval (u3 g) (u3 z) v2 ⊓ (Core.eval (u3 g) (u3 u) v1 ⊓
      (rowAtForm (u3 s) v2 (u3 r) ⊓ (ClosedProof.seqF (u3 B) (u3 n) v0 ⊓
      (rowAtForm (u3 h) v2 v0 ⊓ appendForm v0 (u3 n) v1 (u3 t)))))))))))))

lemma startLaw (p : α → M) (B k o n m z u d b i j s h r t v g : α) :
    Core.satisfies E (startF B k o n m z u d b i j s h r t v g) p ↔
    Start E (p B) (p k) (p o) (p n) (p m) (p z) (p u) (p d) (p b) (p i) (p j)
      (p s) (p h) (p r) (p t) (p v) (p g) := by
  simp only [startF,keepF,sat_inf,ClosedProof.seqLaw,sat_all,sat_imp,sat_not,sat_eq,
    sat_eval,sat_ex,memClause,rowAtLaw,appendForm,Core.Truth.sat_iff,sat_or,sat_pair,
    Option.elim,Start,Keeps,appended,ne_eq]


include T
lemma checkRead {f y : M} (hs : finiteSeq E B o s) (hh : finiteSeq E B n.val h)
    (rx : readVar D s h x f) :
    readVar D s h x y ↔ y = f :=
  ⟨fun t => readUnique T hs.1 hh.1 t rx,fun t => t.symm ▸ rx⟩

lemma accessStart (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h)
    (pb : Packed D s h b)
    (rep : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (law : ∀ r t v g, Track E W r t v g ↔ Start E B k o n.val (S n).val D.ops.zero.val (nm 1).val (nm 2).val b (I).val (J).val s h r t v g) : Access D W := by
  intro x
  let free := D.ops.pair Z
  let bound := fun i => D.ops.pair (S i) Z
  have ev (i : N) (f : M) (hf : E f F)
      (pr : ∀ r t v g, Track E W r t v g → graphValue E v i.val f ∧
        ∃ y ξ, graphValue E g D.ops.zero.val ξ ∧ E ξ k ∧ graphValue E f ξ y ∧ readVar D r t x y) :
      Recipe D W x (free i) (bound Z) true := by
    intro r t v g w
    obtain ⟨a,c,_⟩ := (law _ _ _ _).mp w
    obtain ⟨q,y,ξ,p,u,z,rx⟩ := pr r t v g w
    refine ⟨f,ξ,⟨i,.inl ⟨rfl,q⟩⟩,⟨Z,.inr ⟨rfl,p⟩⟩,fun d => ?_⟩
    rw [checkRead T a c rx]
    exact ⟨by rintro rfl; exact z,fun hh => (((rep f).mp hf).2.1.2 _ u).unique hh z⟩
  by_cases q : ∃ i, free i = x
  · obtain ⟨i,rfl⟩ := q
    obtain ⟨f,hf⟩ := (hs.1.1.1 _).mp i.property
    refine .inr ⟨free (idx 0 i),bound Z,.inr (ev (idx 0 i) f (hs.2 _ _ hf) ?_)⟩
    intro r t v g w
    obtain ⟨hr,_,_,_,kp,ξ,y,a,hξ,p,_,rr,_⟩ := (law _ _ _ _).mp w
    obtain ⟨z,hz⟩ := (hr.1.1.1 _).mp i.property
    exact ⟨(keepPack T pb kp).1 i _ hf,z,ξ,p,hξ,rr i.val f hf _ hz,i,.inl ⟨rfl,hz⟩⟩
  by_cases l : ∃ i : N, E i.val (S n).val ∧ bound i = x
  · obtain ⟨i,hi,rfl⟩ := l
    rcases ((base T).ltS i n).mp hi with h'|rfl
    · obtain ⟨f,hf⟩ := (hh.1.1.1 _).mp h'
      refine .inr ⟨free (idx 1 i),bound Z,.inr (ev (idx 1 i) f (hh.2 _ _ hf) ?_)⟩
      intro r t v g w
      obtain ⟨_,_,_,_,kp,ξ,y,a,hξ,p,_,_,ha,ra,ap⟩ := (law _ _ _ _).mp w
      obtain ⟨z,hz⟩ := (ha.1.1.1 _).mp h'
      exact ⟨(keepPack T pb kp).2 i _ hf,z,ξ,p,hξ,ra i.val f hf _ hz,i,
        .inr ⟨rfl,(ClosedProof.appVal T.H ap _ _).mpr (.inl hz)⟩⟩
    refine .inr ⟨bound (nm 1),bound (nm 1),.inl ?_⟩
    intro r t v g w
    obtain ⟨hr,ht,_,_,_,ξ,y,a,_,_,p,_,_,_,ap⟩ := (law _ _ _ _).mp w
    have rd : readVar D v g (bound (nm 1)) y := ⟨_,.inr ⟨rfl,p⟩⟩
    exact ⟨y,y,rd,rd,fun _ => checkRead T hr ht ⟨_,.inr ⟨rfl,lastRead T ap⟩⟩⟩
  refine .inl fun r t v g w y rd => ?_
  exact (slotOf ((law _ _ _ _).mp w).2.1.1 rd).elim q l


variable {r t : Part E k → M}
include hl eb
lemma translateBody (tr : Core.transSet E B) (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h)
    (pb : Packed D s h b) (rep : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (fr : Family E k B o s r) (ft : Family E k B n.val h t) (x : N) :
    ∃ q : N, D.accepts false (nm 2) q ∧
      ∀ v g, finiteSeq E B o v → Keeps E b (I).val (J).val v → finiteSeq E B (nm 2).val g →
      ∀ ξ : Part E k, ∀ y, graphValue E g D.ops.zero.val ξ.val → graphValue E g (nm 1).val y →
        (Holds E l q.val v g ↔ Body E l x.val (r ξ) (t ξ) n.val y) := by
  let R := Start E B k o n.val (S n).val D.ops.zero.val (nm 1).val (nm 2).val b (I).val (J).val s h
  let p : Form (Option (Option (Option (Option (Fin 13))))) :=
    startF (u4 0) (u4 1) (u4 2) (u4 3) (u4 4) (u4 5) (u4 6) (u4 7) (u4 8)
      (u4 9) (u4 10) (u4 11) (u4 12) v3 v2 v1 v0
  obtain ⟨W,seq,law⟩ := buildTrack T (S n) (nm 2) B R p
    ![B,k,o,n.val,(S n).val,D.ops.zero.val,(nm 1).val,(nm 2).val,b,(I).val,(J).val,s,h]
    (by intro r t v g; unfold p; rw [startLaw]; rfl)
    (fun _ _ _ _ u => ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩)
  obtain ⟨q,hq,w⟩ := simulate T hl eb tr x seq (accessStart T hs hh pb rep law)
  refine ⟨q,hq,fun v g hv keep hg ξ y hξ hy => ?_⟩
  obtain ⟨a,⟨ap,ha⟩,_⟩ := (((finiteSequences E T.H o T.ho B).2 _ n.property).2
    _ (ft ξ).1).2.2 y (hg.2 _ _ hy) _ (T.Lw.next n)
  exact (w (r ξ) a v g ((law ..).mpr ⟨(fr ξ).1,ha,hv,hg,keep,ξ.val,y,t ξ,ξ.property,
    hξ,hy,(fr ξ).2,(ft ξ).1,(ft ξ).2,ap⟩)).symm.trans (bodyIff T.H ap).symm

def guardF (unary : Bool) : Form (Fin 4) :=
  if unary then Core.pair 0 1 2 else Core.eq 0 2 ⊓ Core.eq 1 3

def Guard (E : M → M → Prop) (unary : Bool) (x y a b : M) :=
  if unary then kuratowski E x y a else x = a ∧ y = b

lemma guardCode (tr : Core.transSet E B) (unary : Bool) :
    ∃ q : N, D.accepts false (nm 2) q ∧
      ∀ v g, finiteSeq E B o v → finiteSeq E B (nm 2).val g →
      ∀ x y a b, graphValue E g D.ops.zero.val x → graphValue E g (nm 1).val y →
        graphValue E v (I).val a → graphValue E v (J).val b →
        (Holds E l q.val v g ↔ Guard E unary x y a b) := by
  let f := ![D.ops.pair (S Z) Z,D.ops.pair (S (nm 1)) Z,D.ops.pair Z (I),D.ops.pair Z (J)]
  have ok : ∀ i, Slot D (nm 2) (f i) := by
    intro i
    fin_cases i
    · exact .inr ⟨nm 0,(T.Lw.lt_num 0 2).mpr (by decide),rfl⟩
    · exact .inr ⟨nm 1,(T.Lw.lt_num 1 2).mpr (by decide),rfl⟩
    · exact .inl ⟨I,rfl⟩
    · exact .inl ⟨J,rfl⟩
  obtain ⟨q,hq,w⟩ := template T hl eb (guardF unary) f ok
  refine ⟨q,hq,fun v g hv hg x y a b hx hy ha hb => ?_⟩
  let args : Fin 4 → U := ![⟨x,hg.2 _ _ hx⟩,⟨y,hg.2 _ _ hy⟩,⟨a,hv.2 _ _ ha⟩,⟨b,hv.2 _ _ hb⟩]
  rw [w v g hv hg args (by
    intro i
    fin_cases i
    · exact ⟨Z,.inr ⟨rfl,hx⟩⟩
    · exact ⟨nm 1,.inr ⟨rfl,hy⟩⟩
    · exact ⟨I,.inl ⟨rfl,ha⟩⟩
    · exact ⟨J,.inl ⟨rfl,hb⟩⟩)]
  let _ : Nonempty (Part E B) := ⟨args 0⟩
  change Core.satisfies (rel E B) _ _ ↔ _
  cases unary
  · simp only [guardF,Guard,Bool.false_eq_true,ite_false,sat_inf,sat_eq,Subtype.ext_iff]
    rfl
  · simp only [guardF,Guard,ite_true,sat_pair]
    exact pairAbsolute tr (args 0) (args 1) (args 2)


omit eb in
lemma forallLaw (hx : D.accepts false (S n) x) (hv : finiteSeq E B o v)
    (hg : finiteSeq E B n.val g) :
    Holds E l (nd 4 x Z).val v g ↔ ∀ y, E y B → ∀ a, appended E g n.val y a →
      Holds E l x.val v a := by
  rw [nodeAll T hl (allOK T hx) hv hg]
  constructor
  · intro f y hy a pa
    obtain ⟨b,pb,hb⟩ := f y hy
    rwa [show a = b from extSet T.H fun z => (pa z).trans (pb z).symm]
  intro f y hy
  obtain ⟨b,⟨pb,_⟩,_⟩ :=
    (((finiteSequences E T.H o T.ho B).2 _ n.property).2 g hg).2.2 y hy _ (T.Lw.next n)
  exact ⟨b,pb,f y hy b pb⟩

/- At each coordinate, if some value fails the body, the guarded value must also fail it. The guard tests the two arguments separately or their ordered pair. -/
lemma wrapCounter {q z : N} (hq : D.accepts false (nm 2) q) (hz : D.accepts false (nm 2) z) :
    ∃ p : N, D.accepts false Z p ∧ ∀ v, finiteSeq E B o v →
      (TrueAt E P false B e B p.val v ↔
        ∀ x, E x B → ∀ g, appended E D.ops.zero.val D.ops.zero.val x g →
          (¬ ∀ y, E y B → ∀ a, appended E g (nm 1).val y a → Holds E l q.val v a) →
          ∀ y, E y B → ∀ a, appended E g (nm 1).val y a →
            Holds E l z.val v a → ¬ Holds E l q.val v a) := by
  have aq := allOK T (n := nm 1) hq
  have bot1 := botOK T (nm 1)
  have bot2 := botOK T (nm 2)
  have outside := impOK T aq bot1
  have inside := impOK T hq bot2
  have guarded := impOK T hz inside
  have ag := allOK T (n := nm 1) guarded
  have step := impOK T outside ag
  refine ⟨_,allOK T (n := Z) step,fun v hv => ?_⟩
  erw [trueSpec T eb.1 hl,forallLaw T hl (n := Z) step hv (Core.Truth.emptySeq T B)]
  refine forall_congr' fun x => imp_congr_right fun hx => forall_congr' fun g =>
    imp_congr_right fun pg => ?_
  have hg := appendSeq T (n := Z) (Core.Truth.emptySeq T B) hx pg
  erw [impLaw T hl hv hg outside ag,impLaw T hl hv hg aq bot1,
    forallLaw T hl (n := nm 1) hq hv hg,forallLaw T hl (n := nm 1) guarded hv hg]
  refine imp_congr (imp_congr Iff.rfl (iff_false_intro (botFalse T hl _ _)))
    (forall_congr' fun y => imp_congr_right fun hy => forall_congr' fun a =>
      imp_congr_right fun pa => ?_)
  have ha := appendSeq T (n := nm 1) hg hy pa
  erw [impLaw T hl hv ha hz inside,impLaw T hl hv ha hq bot2]
  simp only [botFalse T hl,imp_false]

lemma codeCounter (tr : Core.transSet E B) (hs : finiteSeq E F o s) (hh : finiteSeq E F n.val h)
    (pb : Packed D s h b) (rep : ∀ f, E f F ↔ E f B ∧ graphOn E f k)
    (fr : Family E k B o s r) (ft : Family E k B n.val h t) (x : N) (unary : Bool) :
    ∃ p : N, D.accepts false Z p ∧
      ∀ v, finiteSeq E B o v → Keeps E b (I).val (J).val v →
      ∀ a c ξ y, graphValue E v (I).val a → graphValue E v (J).val c →
        E ξ k → E ξ B → E y B → Guard E unary ξ y a c →
        (TrueAt E P false B e B p.val v ↔ CounterRelation E B k l x.val n.val r t ξ y) := by
  obtain ⟨q,hq,body⟩ := translateBody T hl eb tr hs hh pb rep fr ft x
  obtain ⟨z,hz,guard⟩ := guardCode T hl eb tr unary
  obtain ⟨p,hp,spec⟩ := wrapCounter T hl eb hq hz
  refine ⟨p,hp,fun v hv kp a c ξ y va vc hξ ξB yB matchG => ?_⟩
  rw [spec v hv]
  have unique (i j) (u : Guard E unary i j a c) : i = ξ ∧ j = y := by
    cases unary
    · change i = a ∧ j = c at u
      change ξ = a ∧ y = c at matchG
      exact ⟨u.1.trans matchG.1.symm,u.2.trans matchG.2.symm⟩
    · exact Arithmetic.coords T.H u matchG
  have app (g) (pg : appended E D.ops.zero.val D.ops.zero.val ξ g) (d) (hd : E d B) (a')
      (pa : appended E g (nm 1).val d a') :
      finiteSeq E B (nm 2).val a' ∧ graphValue E a' D.ops.zero.val ξ ∧
        graphValue E a' (nm 1).val d := by
    have hg := appendSeq T (n := Z) (Core.Truth.emptySeq T B) ξB pg
    exact ⟨appendSeq T (n := nm 1) hg hd pa,
      (ClosedProof.appVal T.H pa _ _).mpr (.inl (lastRead T (n := Z) pg)),lastRead T (n := nm 1) pa⟩
  have law (g) (pg : appended E D.ops.zero.val D.ops.zero.val ξ g) (d) (hd : E d B) (a')
      (pa : appended E g (nm 1).val d a') :
      Holds E l q.val v a' ↔ Body E l x.val (r ⟨ξ,hξ⟩) (t ⟨ξ,hξ⟩) n.val d := by
    obtain ⟨ha,h1,h2⟩ := app g pg d hd a' pa
    exact body v a' hv kp ha ⟨ξ,hξ⟩ d h1 h2
  constructor
  · intro H _ bad
    obtain ⟨d,hd,failure⟩ := bad
    have add (i : N) (g) (hg : finiteSeq E B i.val g) (d) (hd : E d B) :=
      (((finiteSequences E T.H o T.ho B).2 _ i.property).2 g hg).2.2 d hd _ (T.Lw.next i)
    obtain ⟨g,⟨pg,hg⟩,_⟩ := add Z _ (Core.Truth.emptySeq T B) ξ ξB
    obtain ⟨b',⟨p',_⟩,_⟩ := add (nm 1) g hg d hd
    obtain ⟨a',⟨pa,_⟩,_⟩ := add (nm 1) g hg y yB
    obtain ⟨ha,h1,h2⟩ := app g pg y yB a' pa
    exact mt (law g pg y yB a' pa).mpr (H ξ ξB g pg
      (fun all => failure ((law g pg d hd b' p').mp (all d hd b' p'))) y yB a' pa
      ((guard v a' hv ha ξ y a c h1 h2 va vc).mpr matchG))
  intro R i hi g pg bad j hj a' pa ok satisfied
  have hg := appendSeq T (n := Z) (Core.Truth.emptySeq T B) hi pg
  have ha := appendSeq T (n := nm 1) hg hj pa
  obtain ⟨ei,ej⟩ := unique i j ((guard v a' hv ha i j a c
    ((ClosedProof.appVal T.H pa _ _).mpr (.inl (lastRead T (n := Z) pg)))
    (lastRead T (n := nm 1) pa) va vc).mp ok)
  subst i j
  apply bad
  intro d hd b' pb'
  apply (law g pg d hd b' pb').mpr
  exact by_contra fun failure => R hξ ⟨d,hd,failure⟩ ((law g pg _ yB a' pa).mp satisfied)



omit hl eb
lemma pairMember (dom : Domain E k K B) {x y a : M} (hx : E x B) (hy : E y B)
    (pa : kuratowski E x y a) : E a B := by
  let i : U := ⟨x,hx⟩
  let j : U := ⟨y,hy⟩
  let _ : Nonempty (Part E B) := ⟨i⟩
  have mk := (pairingSemantics (rel E B)).mp (dom.2.2.2.2.2.2 inferInstance).2.2.1
  obtain ⟨s,hs⟩ := mk i i
  obtain ⟨t,ht⟩ := mk i j
  obtain ⟨z,hz⟩ := mk s t
  have eq := (pairExists E T.H x y).unique pa
    ((pairAbsolute dom.1 i j z).mp ⟨s,hs,t,ht,hz⟩)
  rw [eq]
  exact z.property

lemma presentations (A : HProof.Data E k o) (dom : Domain E k K B)
    (rep : ∀ f, E f F ↔ E f B ∧ graphOn E f k) : Presentations D P k B F := by
  intro e l eb hl n x y _ s h hs hh r t fr ft
  obtain ⟨b,hb,pb⟩ := pack T A.ac dom rep hs hh
  have mk := codeCounter T hl eb dom.1 hs hh pb rep fr ft x
  have neq : (J).val ≠ (I).val := fun q => (by decide : 3 ≠ 2) (tags T q).1
  constructor
  · obtain ⟨p,hp,w⟩ := mk false
    refine ⟨p,hp,b,hb,I,J,fun ξ a hξ ha => ?_⟩
    have ξB := dom.1 _ dom.2.2.1 _ hξ
    obtain ⟨v,q,hv⟩ := HProof.updateExists A hb (I).val (J).val ξB ha
    have keep : Keeps E b (I).val (J).val v := fun i hi hj f hf =>
      (q.2 i f).mpr ⟨(hb.1.1.1 i).mpr ⟨_,hf⟩,.inr ⟨hi,.inr ⟨hj,hf⟩⟩⟩
    rw [ClosedProof.matrixAt T.H q]
    exact w v hv keep ξ a ξ a
      ((q.2 _ _).mpr ⟨(I).property,.inl ⟨rfl,rfl⟩⟩)
      ((q.2 _ _).mpr ⟨(J).property,.inr ⟨neq,.inl ⟨rfl,rfl⟩⟩⟩) hξ ξB ha
      (show ξ = ξ ∧ a = a from ⟨rfl,rfl⟩)
  obtain ⟨p,hp,w⟩ := mk true
  refine ⟨p,hp,b,hb,I,fun ξ a z hξ ha pair => ?_⟩
  have ξB := dom.1 _ dom.2.2.1 _ hξ
  have hz := pairMember T dom ξB ha pair
  obtain ⟨v,q,hv⟩ := HProof.updateExists A hb (I).val (I).val hz hz
  have keep : Keeps E b (I).val (J).val v := fun i hi _ f hf =>
    (q.2 i f).mpr ⟨(hb.1.1.1 i).mpr ⟨_,hf⟩,.inr ⟨hi,.inr ⟨hi,hf⟩⟩⟩
  obtain ⟨c,hc⟩ := (hv.1.1.1 _).mp (J).property
  rw [ClosedProof.matrixAt T.H q]
  exact w v hv keep z c ξ a ((q.2 _ _).mpr ⟨(I).property,.inl ⟨rfl,rfl⟩⟩)
    hc hξ ξB ha pair

end JointFoundations.FND02.PowerProof.Translate

namespace JointFoundations.FND02
open Core PowerProof
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem localEmbeddingCoded : Specs.JointFoundations.FND02.localEmbeddingCoded_type.{w} := by
  intro M _ E H ac k hi tp n q u R hier K level B dom o ho D P laws rep sch
  apply localEmbeddingOfPresentations E H ac k hi tp q u R hier K level B dom o ho D P laws rep sch
  intro F reps
  obtain ⟨o',ok',ho'⟩ := uncountable hi
  have eq : o = o' := extSet H fun a => ⟨ho.2 _ ho'.1 a,ho'.2 _ ho.1 a⟩
  have reg := Patterns.regularData H ac hi
  have A : HProof.Data E k o := ⟨H,ac,reg.hk,ho,eq.symm ▸ ok',reg.cf⟩
  exact Translate.presentations ⟨H,ho,laws,rep⟩ A dom reps

end JointFoundations.FND02

