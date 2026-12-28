import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TameInclusion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TameAxioms
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BackForth
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeEmbedding
noncomputable section
namespace JointFoundations.FND03.Valued
open ValuedSyntax VFSort Sorted Interpret RingTranslation FirstOrder Cardinal Filter
universe u v
namespace Inclusion
open private termMap envMap consMap from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLogic
open private finiteWitness from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

section Div
variable {V : Type v} {n : ℕ} {Γ : List VFSort}
abbrev S := signature false
abbrev fs (V : Type v) := fun _ : V => field
abbrev DT (V : Type v) (Γ : List VFSort) := Sorted.Term S (Ctx (L := S) (fs V) Γ) field

def dt (x : V ⊕ Fin n → DT V Γ) : divLanguage.Term (V ⊕ Fin n) → DT V Γ
  | .var i => x i
  | .func f t => .app (Func.vf f) (fun j => dt x (t j))

def move (x : V ⊕ Fin n → DT V Γ) : V ⊕ Fin (n+1) → DT V (field::Γ) :=
  let r : Ren (L := S) (Ctx (L := S) (fs V) Γ) (Ctx (L := S) (fs V) (field::Γ)) :=
    ⟨shift V _, shift_sort (L := S) (τ := fs V) (Γ := Γ) field⟩
  Sum.elim (fun i => r.term (x (.inl i)))
    (Fin.lastCases (motive := fun _ => DT V (field::Γ))
      (Sorted.Term.var (L := S) (τ := Ctx (L := S) (fs V) (field::Γ)) (Sum.inr 0)) (fun i => r.term (x (.inr i))))

def dr : ∀ {n}, Binary n → (Fin n → DT V Γ) → BFormula S (fs V) Γ
  | _, .symbol, t => .rel Rel.le (fun j => .app Func.val (fun _ => t j))

def tr : ∀ {n}, divLanguage.BoundedFormula V n → ∀ {Γ},
    (V ⊕ Fin n → DT V Γ) → BFormula S (fs V) Γ
  | _, .falsum, _, _ => .bot
  | _, .equal t r, _, x => .eq (dt x t) (dt x r)
  | _, .rel r t, _, x => dr r (fun j => dt x (t j))
  | _, .imp p q, _, x => .imp (tr p x) (tr q x)
  | _, .all p, _, x => .all field (tr p (move x))

variable {K : Type u} [Field K] (A : ValuationSubring K)
local notation "DS" => divStructure A
lemma dt_eval (x : V ⊕ Fin n → DT V Γ) (a : V → K) (b : Bound (threeSorted A) Γ)
    (w : Fin n → K) (h : ∀ j, eval (threeSorted A) (env (threeSorted A) (τ := fs V) a b)
      (x j) = Sum.elim a w j) (t : divLanguage.Term (V ⊕ Fin n)) :
    letI := DS
    eval (threeSorted A) (env (threeSorted A) (τ := fs V) a b) (dt x t) =
      t.realize (Sum.elim a w) := by
  letI := DS
  induction t with
  | var j => exact h j
  | func f t ih => simp only [dt,eval,ih,Language.Term.realize_func]; rfl

lemma tr_eval (p : divLanguage.BoundedFormula V n) (x : V ⊕ Fin n → DT V Γ)
    (a : V → K) (b : Bound (threeSorted A) Γ) (w : Fin n → K)
    (h : ∀ j, eval (threeSorted A) (env (threeSorted A) (τ := fs V) a b)
      (x j) = Sum.elim a w j) :
    letI := DS
    Sorted.Satisfies (threeSorted A) a (tr p x) b ↔ p.Realize a w := by
  letI := DS
  induction p generalizing Γ with
  | falsum => rfl
  | equal t r => simp only [tr,Sorted.Satisfies,dt_eval A x a b w h]; rfl
  | rel r t =>
    change Binary _ at r
    cases r
    simp only [tr,dr,Sorted.Satisfies,eval,dt_eval A x a b w h]
    exact value_le_iff A _ _
  | imp p q ip iq => exact imp_congr (ip x b w h) (iq x b w h)
  | all p ih =>
    simp only [tr,BFormula.all,BFormula.neg,Sorted.Satisfies,Language.BoundedFormula.realize_all,
      imp_false,not_exists,not_not]
    apply forall_congr'
    intro y
    apply ih
    let r : Ren (L := S) (Ctx (L := S) (fs V) Γ) (Ctx (L := S) (fs V) (field::Γ)) :=
      ⟨shift V _, shift_sort (L := S) (τ := fs V) (Γ := Γ) field⟩
    have he : r.OK (env (threeSorted A) a b) (env (threeSorted A) a
      (cons (threeSorted A) (s := field) y b)) := by intro j; cases j <;> rfl
    rintro (j|j)
    · exact (Ren.eval he _).trans (h (.inl j))
    · cases j using Fin.lastCases
      · erw [move,Sum.elim_inr,Fin.lastCases_last,Sum.elim_inr,Fin.snoc_last]; rfl
      · erw [move,Sum.elim_inr,Fin.lastCases_castSucc,Sum.elim_inr,Fin.snoc_castSucc,Ren.eval he]
        exact h (.inr _)

def divLift (p : divLanguage.Formula V) : Formula S (fs V) :=
  tr p (Sum.elim (fun j => Sorted.Term.var (L := S) (τ := Ctx (L := S) (fs V) []) (Sum.inl j)) Fin.elim0)

lemma divLift_iff (p : divLanguage.Formula V) (a : V → K) :
    letI := DS
    Holds (threeSorted A) (divLift p) a ↔ p.Realize a := by
  letI := DS
  unfold divLift Holds Language.Formula.Realize
  apply tr_eval
  rintro (j|j)
  · rfl
  · exact j.elim0
end Div

variable {K L E : Type u} [Field K] [Field L] [Field E]
  {A : ValuationSubring K} {B : ValuationSubring L} {C : ValuationSubring E}
  {κ : Cardinal.{u}}

lemma divPreserves (f : Sorted.Map (threeSorted A) (threeSorted B)) (hf : Elementary f) :
    letI := divStructure A
    letI := divStructure B
    Preserves (M := K) (N := L) divLanguage (f field : K → L) := by
  letI := divStructure A
  letI := divStructure B
  intro n p x
  exact (divLift_iff A p x).symm.trans ((elementary_apply f hf (τ := fs (Fin n))
    x (divLift p)).trans (divLift_iff B p _))

open Language.Structure in
/-- Realize a named field type by taking a sorted limit of finite witnesses. -/
lemma divSat (hk : ℵ₀ ≤ κ) (hs : Saturated (threeSorted A) κ) :
    letI := divStructure A
    IsSaturated divLanguage K κ := by
  letI := divStructure A
  refine ⟨hk,?_⟩
  intro P hP p
  let s := Language.Formula.equivSentence ⁻¹' p.toTheory
  have hsat : IsPartialTypeOver divLanguage P s := by
    apply p.isMaximal.1.mono
    exact Set.union_subset p.subset (Set.image_preimage_subset _ _)
  choose x hx using finiteWitness divLanguage[[P]] K s hsat
  let U := Ultrafilter.of (atTop : Filter (Finset s))
  let M := threeSorted A
  let b : Assignment M (fs P) := fun j => j.val
  obtain ⟨y,hy⟩ := sortedLimitVars hs b hP U (s := field) (fun j => x j 0)
  let r : Ren (L := S) (fs (P ⊕ Fin 1)) (extend (fs P) field) :=
    ⟨Sum.elim some (fun _ => none),by rintro (j|j) <;> rfl⟩
  have aux (q : divLanguage[[P]].Formula (Fin 1)) (z : Fin 1 → K) :
      Holds M (reindex r (divLift (Language.BoundedFormula.constantsVarsEquiv q)))
        (push M b (s := field) (z 0)) ↔ q.Realize z := by
    let t : P ⊕ Fin 1 → K := Sum.elim Subtype.val z
    refine (reindex_holds r _ t _ ?_).trans ((divLift_iff A _ t).trans
      (namesToVariables (L := divLanguage) z default q))
    rintro (j|j)
    · rfl
    · rw [Subsingleton.elim j 0]; rfl
  let a : Fin 1 → K := fun _ => y
  have sub : p.toTheory ⊆ ((namedTheory divLanguage P).typeOf a).toTheory := by
    intro φ hφ
    obtain ⟨q,rfl⟩ := Language.Formula.equivSentence.surjective φ
    apply Language.Theory.CompleteType.formula_mem_typeOf.mpr
    apply (aux q a).mp
    apply (hy _).mpr
    exact (eventual_mem (⟨q,hφ⟩ : s)).mono fun i hi => (aux q (x i)).mpr (hx i _ hi)
  refine ⟨a,SetLike.ext fun φ => ⟨fun hφ => ?_, fun hφ => sub hφ⟩⟩
  by_contra hn
  exact ((((namedTheory divLanguage P).typeOf a).not_mem_iff φ).mp
    (sub ((p.not_mem_iff φ).mpr hn))) hφ

section Iso
variable {M N : Model.{0,0,u} S} {V : Type v} {τ : V → VFSort} {Γ : List VFSort}
lemma ontoElementary (f : Sorted.Map M N) (h : Embeds f)
    (ho : ∀ s, Function.Surjective (f s)) : Elementary f := by
  intro p
  have aux {Δ} (q : BFormula S (fun j : Element M => j.1) Δ) (y : Bound M Δ) :
      Sorted.Satisfies M (names M) q y ↔
      Sorted.Satisfies N (fun j => f _ j.2) q (fun i => f _ (y i)) := by
    induction q with
    | bot => rfl
    | eq t r => exact embeds_qf f h _ (.eq t r) trivial _
    | rel R t => exact embeds_qf f h _ (.rel R t) trivial _
    | imp _ _ ih ik => exact imp_congr (ih y) (ik y)
    | ex s q ih =>
      rw [Sorted.Satisfies,Sorted.Satisfies,(ho s).exists]
      exact exists_congr fun z => by rw [consMap]; exact ih _
  refine (aux p (fun j => j.elim0)).trans ?_
  unfold Holds
  apply iff_of_eq
  congr 1
  funext j
  exact j.elim0

lemma pullSat (f : Sorted.Map M N) (h : Elementary f)
    (ho : ∀ s, Function.Surjective (f s)) (hs : Saturated N κ) : Saturated M κ := by
  intro P hP s p hp
  obtain ⟨x,hx⟩ := Sorted.finiteWitness hp.1
  let b : Assignment M (fun j : P => j.val.1) := fun j => j.val.2
  let c : Assignment N (fun j : P => j.val.1) := fun j => f _ (b j)
  let U := Ultrafilter.of (atTop : Filter (Finset p))
  obtain ⟨y,hy⟩ := sortedLimitVars hs c hP U (fun i => f s (x i))
  obtain ⟨z,rfl⟩ := ho s y
  have aux (t : M.D s) : Agree (push M b t) (push N c (f s t)) := by
    have e : push N c (f s t) = fun j => f _ (push M b t j) := by
      funext j; cases j <;> rfl
    rw [e]
    exact elementary_apply f h _
  exact ⟨z,fun q hq => (aux z q).mpr ((hy q).mpr
    ((hx q hq).mono fun i hi => (aux _ q).mp hi))⟩
end Iso

/- Extend the graph of the common base to a total elementary map by maximality. -/
open Set in
lemma extendSide {J : Language.{0,0}} {X Y Z : Type u}
    [J.Structure X] [J.Structure Y] [J.Structure Z] [Nonempty Y] [Nonempty Z]
    {i : X → Y} {j : X → Z} (hi : Preserves J i) (hj : Preserves J j)
    (hs : IsSaturated J Z κ) (hy : HasCardinalLT Y κ) :
    ∃ g : Y ↪ₑ[J] Z, ∀ x, g (i x) = j x := by
  let R := range fun x => (i x,j x)
  have good : BF.Good J R := by
    intro n a b h p
    choose c hc using h
    have e : i ∘ c = a := funext fun k => congrArg Prod.fst (hc k)
    have d : j ∘ c = b := funext fun k => congrArg Prod.snd (hc k)
    rw [← e,← d]
    exact (hi n p c).symm.trans (hj n p c)
  have chain : ∀ c ⊆ {r : Set (Y × Z) | BF.Good J r}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ t ∈ {r : Set (Y × Z) | BF.Good J r}, ∀ r ∈ c, r ⊆ t := by
    intro c hc hd hn
    refine ⟨⋃₀ c,?_,fun r hr => subset_sUnion_of_mem hr⟩
    intro n a b h p
    haveI := hn.to_subtype
    have ex : ∀ k, ∃ r : c, (a k,b k) ∈ r.val := by
      intro k
      obtain ⟨r,hr,hk⟩ := h k
      exact ⟨⟨r,hr⟩,hk⟩
    choose r hr using ex
    obtain ⟨m,hm⟩ := hd.directedOn.directed_val.finite_le r
    exact (show BF.Good J m.val from hc m.property) a b (fun k => hm k (hr k)) p
  obtain ⟨T,sub,hT⟩ := zorn_subset_nonempty _ chain R good
  have ht : BF.Good J T := hT.1
  have small : HasCardinalLT T κ := by
    apply hy.of_injective (fun t : T => t.val.1)
    intro a b e
    exact Subtype.ext (Prod.ext e ((ht.eq a.property b.property).mp e))
  have total (y : Y) : ∃ z, (y,z) ∈ T := by
    obtain ⟨z,hz⟩ := ht.add hs small y
    exact ⟨z,hT.2 hz (subset_insert _ _) (mem_insert _ _)⟩
  choose g hg using total
  exact ⟨⟨g,fun {_} p x => (ht x (g ∘ x) (fun k => hg _) p).symm⟩,
    fun x => (ht.eq (hg _) (sub ⟨x,rfl⟩)).mp rfl⟩

lemma mapRingFunc (f : K →+* L) {n} (g : ringFunc n) (x : Fin n → K) :
    f ((pureModel K).funMap g x) = (pureModel L).funMap g (f ∘ x) := by
  cases g
  · exact map_add f _ _
  · exact map_mul f _ _
  · exact map_neg f _
  · exact map_zero f
  · exact map_one f

lemma inducedEmbeds {f : K →+* L} (i : IsValuedEmbedding A B f) :
    Embeds (inducedSortedMap i) := by
  obtain ⟨hinj,_,hz,_,_,_,hv,hr⟩ := side_embeddings i
  refine ⟨?_,?_,?_⟩
  · intro s
    cases s
    · exact f.injective
    · exact (residueMap i).injective
    · exact WithTop.map_injective hinj
  · intro n a s g x
    change Func false n a s at g
    cases g with
    | vf g => exact mapRingFunc f g x
    | rf g => exact mapRingFunc (residueMap i) g x
    | zero => exact congrArg (fun z : Gamma B => (z : WithTop (Gamma B))) hz
    | infinity => rfl
    | add => exact WithTop.map_add (valueHom i) _ _
    | neg =>
      change Fin 1 → WithTop (Gamma A) at x
      change WithTop.map (valueMap i) (-(x 0 : WithTop (Gamma A))) =
        -WithTop.map (valueMap i) (x 0)
      obtain ⟨y,hy⟩ := SortedVF.valueSurj A (x 0)
      rw [← hy,← value_inv,hv,hv,map_inv₀,value_inv]
    | val => exact hv _
    | res => exact hr _
    | ac e => contradiction
  · intro n a r x
    change Rel n a at r
    cases r
    change Fin 2 → WithTop (Gamma A) at x
    change (x 0 : WithTop (Gamma A)) ≤ x 1 ↔
      WithTop.map (valueMap i) (x 0) ≤ WithTop.map (valueMap i) (x 1)
    obtain ⟨y,hy⟩ := SortedVF.valueSurj A (x 0)
    obtain ⟨z,hz⟩ := SortedVF.valueSurj A (x 1)
    rw [← hy,← hz,hv,hv,← divides_iff_value_le,← divides_iff_value_le]
    exact i _ _

lemma uniqueMap (g : Sorted.Map (threeSorted A) (threeSorted B)) (hg : Embeds g)
    {f : K →+* L} (i : IsValuedEmbedding A B f) (e : ∀ x : K, g field x = f x) :
    g = inducedSortedMap i := by
  funext s x
  cases s with
  | field => exact e x
  | residueField =>
    obtain ⟨y,rfl⟩ := residue_surj A x
    exact (hg.2.1 Func.res (fun _ => y)).trans ((congrArg (residue B) (e y)).trans
      (residueMap_residue i y).symm)
  | group =>
    obtain ⟨y,rfl⟩ := SortedVF.valueSurj A x
    exact (hg.2.1 Func.val (fun _ => y)).trans ((congrArg (value B) (e y)).trans
      ((side_embeddings i).2.2.2.2.2.2.1 y).symm)

lemma recoverMap (g : Sorted.Map (threeSorted A) (threeSorted B)) (hg : Elementary g) :
    ∃ f : K →+* L, ∃ i : IsValuedEmbedding A B f, Elementary (inducedSortedMap i) := by
  letI := divStructure A
  letI := divStructure B
  let e : K ↪ₑ[divLanguage] L := ⟨g field,fun {_} p x => (divPreserves g hg _ p x).symm⟩
  let f : K →+* L := {
    toFun := e
    map_zero' := e.map_fun ringFunc.zero Fin.elim0
    map_one' := e.map_fun ringFunc.one Fin.elim0
    map_add' := fun x y => e.map_fun ringFunc.add ![x,y]
    map_mul' := fun x y => e.map_fun ringFunc.mul ![x,y] }
  have i : IsValuedEmbedding A B f := fun x y => (e.map_rel Binary.symbol ![x,y]).symm
  exact ⟨f,i,uniqueMap g (ofAtomicDiagram g (fun p _ => hg p)) i (fun _ => rfl) ▸ hg⟩

open private models_of_elementary from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLogic
lemma satField (A : ValuationSubring K) (hk : ℵ₀ ≤ κ) :
    ∃ (E : Type u) (_ : Field E) (C : ValuationSubring E) (j : K →+* E)
      (k : IsValuedEmbedding A C j), Elementary (inducedSortedMap k) ∧
      Saturated (threeSorted C) κ := by
  obtain ⟨M,g,hg,hs⟩ := satExtension (threeSorted A) κ hk
  have hm : Models M (SortedVF.common.{u} false) :=
    models_of_elementary hg (fun _ h => h A _)
  obtain ⟨H,hr⟩ := SortedVF.getField M hm
  obtain ⟨C,⟨d⟩⟩ := SortedVF.getData M hm hr
  have eq : threeSorted C = structureOf C d.angular := by
    unfold threeSorted ValuedSyntax.threeSorted; congr 1; funext h; contradiction
  have ex : ∃ f : Sorted.Map (threeSorted C) M, Embeds f ∧ ∀ s, Function.Surjective (f s) := by
    rw [eq]
    exact ⟨d.maps,d.embeds,fun s => (d.bijective s).2⟩
  obtain ⟨f,hf,ho⟩ := ex
  have he := ontoElementary f hf ho
  choose b hb using fun s x => ho s (g s x)
  have eb : Elementary b := by
    intro p
    refine (hg p).trans ?_
    have e := elementary_apply f he (τ := fun x : Element (threeSorted A) => x.1)
      (fun x => b _ x.2) p
    simp only [hb] at e
    exact e.symm
  obtain ⟨j,k,hk'⟩ := recoverMap b eb
  exact ⟨_,H,C,j,k,hk',pullSat f he ho hs⟩

abbrev GT := orderedGroup.Term (Fin 1 ⊕ Fin 1)
def times : ℕ → GT
  | 0 => .func GroupOp.zero Fin.elim0
  | n+1 => .func GroupOp.add ![times n,.var (.inr 0)]

lemma times_eval {G : Type u} [AddCommGroup G] [LE G] (n : ℕ) (x : Fin 1 ⊕ Fin 1 → G) :
    letI := orderedModel G
    (times n).realize x = n • x (.inr 0) := by
  letI := orderedModel G
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih =>
    rw [succ_nsmul,← ih]
    rfl

def divisibleBy (n : ℕ) : orderedGroup.Formula (Fin 1) :=
  Language.Formula.iExs (Fin 1) ((times n).equal (.var (.inl 0)))

lemma div_iff {G : Type u} [AddCommGroup G] [LE G] (n : ℕ) (x : Fin 1 → G) :
    letI := orderedModel G
    (divisibleBy n).Realize x ↔ ∃ y : G, n • y = x 0 := by
  letI := orderedModel G
  rw [divisibleBy, Language.Formula.realize_iExs]
  simp only [Language.Formula.realize_equal,times_eval,Language.Term.realize_var,
    Sum.elim_inr,Sum.elim_inl]
  exact ⟨fun ⟨y,h⟩ => ⟨_,h⟩,fun ⟨y,h⟩ => ⟨fun _ => y,h⟩⟩

lemma torsion {G D₁ : Type u} [AddCommGroup G] [LE G] [AddCommGroup D₁] [LE D₁] [Module.IsTorsionFree ℕ D₁] (i : G →+ D₁) :
    letI := orderedModel G
    letI := orderedModel D₁
    Preserves orderedGroup i →
      Module.IsTorsionFree ℤ (D₁ ⧸ i.range) := by
  letI := orderedModel G
  letI := orderedModel D₁
  intro h
  let D := i.range
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro n x hx
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective D x
  rw [← map_zsmul] at hx
  have m : n • g ∈ D := (QuotientAddGroup.eq_zero_iff _).mp hx
  refine or_iff_not_imp_left.mpr fun hn => (QuotientAddGroup.eq_zero_iff _).mpr ?_
  have t : n.natAbs • g ∈ D := by
    rw [← Nat.cast_smul_eq_nsmul ℤ,Int.natCast_natAbs]
    rcases abs_choice n with e|e
    · rwa [e]
    · rw [e,neg_smul]; exact D.neg_mem m
  obtain ⟨a,ha⟩ := t
  obtain ⟨b,hb⟩ := (div_iff n.natAbs (fun _ => a)).mp
    ((h 1 (divisibleBy n.natAbs) (fun _ => a)).mpr ((div_iff _ _).mpr ⟨g,ha.symm⟩))
  refine ⟨b,smul_right_injective D₁ (Int.natAbs_pos.mpr hn).ne' ?_⟩
  exact (map_nsmul i _ b).symm.trans ((congrArg i hb).trans ha)

def SideMaps {f : K →+* L} (i : IsValuedEmbedding A B f) :=
  letI := orderedModel (Gamma A)
  letI := orderedModel (Gamma B)
  letI := pureModel (Residue A)
  letI := pureModel (Residue B)
  Preserves orderedGroup (valueMap i) ∧ Preserves pureRing (residueMap i)

lemma nextField (rel : Laws.relativeEmbedding.{u,u,u,u})
    {f : K →+* L} (i : IsValuedEmbedding A B f) (p : ℕ) [hp : Fact p.Prime]
    [CharP (Residue B) p] (ha : Tame A) (hb : Tame B) (h : SideMaps i) :
    ∃ (E : Type u) (_ : Field E) (C : ValuationSubring E) (g : L →+* E)
      (l : IsValuedEmbedding B C g), Tame C ∧ CharP (Residue C) p ∧ SideMaps l ∧
      Elementary (M := threeSorted A) (N := threeSorted C)
        (fun s x => inducedSortedMap l s (inducedSortedMap i s x)) := by
  let κ := Order.succ (max (#L) ℵ₀)
  have hk : ℵ₀ ≤ κ := le_trans (le_max_right _ _) (Order.le_succ _)
  have hl : HasCardinalLT L κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr ((le_max_left _ _).trans_lt (Order.lt_succ _))
  obtain ⟨E,H,C,j,k,he,hs⟩ := satField A hk
  letI := divStructure A
  letI := divStructure C
  letI := orderedModel (Gamma A)
  letI := orderedModel (Gamma B)
  letI := orderedModel (Gamma C)
  letI := pureModel (Residue A)
  letI := pureModel (Residue B)
  letI := pureModel (Residue C)
  have hd : Preserves divLanguage j := divPreserves _ he
  let e : K ↪ₑ[divLanguage] E := ⟨j,fun {_} q x => (hd _ q x).symm⟩
  obtain ⟨T,hT⟩ := tame_axioms.{u}
  have hc : Tame C := (hT C).mp ((e.theory_model_iff T).mp ((hT A).mpr ha))
  obtain ⟨sg,sr,_⟩ := saturation C κ (divSat hk hs)
  obtain ⟨kg,kr⟩ := (transfer A C).2 j k hd
  obtain ⟨u,hu⟩ := extendSide h.1 kg sg
    ((hl.of_injective (fun t : Lˣ => (t : L)) Units.val_injective).of_surjective _ (finiteValue_surjective B))
  obtain ⟨v,hv⟩ := extendSide h.2 kr sr
    (hl.of_injective _ (Function.injective_surjInv (residue_surj B)))
  let σ : Gamma B →+ Gamma C := {
    toFun := u
    map_zero' := u.map_fun GroupOp.zero Fin.elim0
    map_add' := fun x y => u.map_fun GroupOp.add ![x,y] }
  have mono : StrictMono σ := by
    intro x y xy
    have le : σ x ≤ σ y := (u.map_rel Binary.symbol ![x,y]).mpr xy.le
    exact lt_of_le_of_ne le (u.injective.ne xy.ne)
  let τ : Residue B →+* Residue C := {
    toFun := v
    map_zero' := v.map_fun ringFunc.zero Fin.elim0
    map_one' := v.map_fun ringFunc.one Fin.elim0
    map_add' := fun x y => v.map_fun ringFunc.add ![x,y]
    map_mul' := fun x y => v.map_fun ringFunc.mul ![x,y] }
  letI := f.toAlgebra
  letI := j.toAlgebra
  obtain ⟨g,l,lg,lr⟩ := rel (K := K) (D := L) (L := E) i k p ha.1 (tame_defectless ha)
    (tame_residue_perfect ha) hb hc.1 (torsion (valueHom i) h.1) κ hk hl hs σ τ mono hu hv
  refine ⟨E,H,C,g.toRingHom,l,hc,CharP.of_ringHom_of_ne_zero τ p hp.out.ne_zero,?_,?_⟩
  · unfold SideMaps
    rw [lg,lr]
    exact ⟨fun _ q x => (u.map_formula q x).symm,fun _ q x => (v.map_formula q x).symm⟩
  · let b : Sorted.Map (threeSorted A) (threeSorted C) :=
      fun s x => inducedSortedMap l s (inducedSortedMap i s x)
    have eq : b = inducedSortedMap k := by
      funext s x
      cases s with
      | field => exact g.commutes x
      | residueField =>
        change residueMap l (residueMap i x) = residueMap k x
        rw [lr]; exact hv _
      | group =>
        change WithTop.map (valueMap l) (WithTop.map (valueMap i) x) = WithTop.map (valueMap k) x
        rw [lg]
        change WithTop (Gamma A) at x
        cases x with
        | top => rfl
        | coe x => exact congrArg (fun z : Gamma C => (z : WithTop (Gamma C))) (hu x)
    change Elementary b
    rw [eq]; exact he

/-- Apply the embedding step at each existential quantifier. The composite
is elementary, so a witness in the extension descends to the original field. -/
lemma compareFormula (rel : Laws.relativeEmbedding.{u,u,u,u})
    {V : Type v} {a : V → VFSort} {Γ : List S.S} (q : BFormula S a Γ)
    {f : K →+* L} (i : IsValuedEmbedding A B f) (p : ℕ) [Fact p.Prime]
    [CharP (Residue B) p] (ha : Tame A) (hb : Tame B) (h : SideMaps i)
    (x : Assignment (threeSorted A) a) (y : Bound (threeSorted A) Γ) :
    Sorted.Satisfies (threeSorted A) x q y ↔ Sorted.Satisfies (threeSorted B)
      (fun j => inducedSortedMap i _ (x j)) q (fun j => inducedSortedMap i _ (y j)) := by
  induction q generalizing K L with
  | bot => rfl
  | eq t r => exact embeds_qf _ (inducedEmbeds i) x (.eq t r) trivial y
  | rel R t => exact embeds_qf _ (inducedEmbeds i) x (.rel R t) trivial y
  | imp _ _ ih ik => exact imp_congr (ih i ha hb h x y) (ik i ha hb h x y)
  | ex s q ih =>
    rw [Sorted.Satisfies,Sorted.Satisfies]
    constructor
    · rintro ⟨b,hb'⟩
      refine ⟨inducedSortedMap i s b,?_⟩
      rw [consMap]
      exact (ih i ha hb h x _).mp hb'
    · rintro ⟨b,hb'⟩
      obtain ⟨E,H,C,g,l,hc,cp,hl,he⟩ := nextField rel i p ha hb h
      apply (elementary_bounded _ he (.ex s q) x y).mpr
      rw [Sorted.Satisfies]
      refine ⟨inducedSortedMap l s b,?_⟩
      have ht := (ih l hb hc hl (fun j => inducedSortedMap i _ (x j))
        (cons (threeSorted B) b (fun j => inducedSortedMap i _ (y j)))).mp hb'
      rw [← consMap] at ht
      exact ht

/- Eliminate the named relations by capture-free substitution of their arguments. -/
section Expansion
variable {J : Signature.{0,0}} {V W : Type} {a : V → J.S} {b : W → J.S}
    {Γ Δ : List J.S} (M : Model.{0,0,u} J)

abbrev Sub (J : Signature.{0,0}) {V W : Type} (a : V → J.S) (b : W → J.S) :=
  ∀ j, Sorted.Term J b (a j)

def subTerm (t : Sub J a b) : ∀ {s}, Sorted.Term J a s → Sorted.Term J b s
  | _, .var j => t j
  | _, .app f r => .app f (fun j => subTerm t (r j))

lemma subTerm_eval (t : Sub J a b) (x : Assignment M a) (y : Assignment M b)
    (h : ∀ j, eval M y (t j) = x j) {s} (r : Sorted.Term J a s) :
    eval M y (subTerm t r) = eval M x r := by
  induction r with
  | var j => exact h j
  | app f r ih => simp only [subTerm,eval,ih]

abbrev CTX (J : Signature.{0,0}) {V : Type} (a : V → J.S) (Γ : List J.S) :=
  Ctx (L := J) a Γ

def liftSub (t : Sub J (CTX J a Γ) (CTX J b Δ)) (s : J.S) :
    Sub J (CTX J a (s::Γ)) (CTX J b (s::Δ)) := by
  let r : Ren (L := J) (CTX J b Δ) (CTX J b (s::Δ)) :=
    ⟨shift W _, shift_sort (L := J) (τ := b) (Γ := Δ) s⟩
  rintro (j|j)
  · exact r.term (t (.inl j))
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact Sorted.Term.var (L := J) (τ := CTX J b (s::Δ)) (Sum.inr 0)
    · exact r.term (t (.inr k))

def subForm : ∀ {Γ}, BFormula J a Γ → ∀ {Δ},
    Sub J (CTX J a Γ) (CTX J b Δ) → BFormula J b Δ
  | _, .bot, _, _ => .bot
  | _, .eq r q, _, t => .eq (subTerm t r) (subTerm t q)
  | _, .rel R r, _, t => .rel R (fun j => subTerm t (r j))
  | _, .imp p q, _, t => .imp (subForm p t) (subForm q t)
  | _, .ex s p, _, t => .ex s (subForm p (liftSub t s))

lemma subForm_eval (p : BFormula J a Γ) (t : Sub J (CTX J a Γ) (CTX J b Δ))
    (x : Assignment M a) (y : Assignment M b) (d : Bound M Γ) (e : Bound M Δ)
    (h : ∀ j, eval M (env M y e) (t j) = env M x d j) :
    Sorted.Satisfies M y (subForm p t) e ↔ Sorted.Satisfies M x p d := by
  induction p generalizing Δ with
  | bot => rfl
  | eq r q => simp only [subForm,Sorted.Satisfies,subTerm_eval M t _ _ h]
  | rel R r => simp only [subForm,Sorted.Satisfies,subTerm_eval M t _ _ h]
  | imp _ _ ip iq => exact imp_congr (ip t d e h) (iq t d e h)
  | ex s p ih =>
    rw [subForm,Sorted.Satisfies,Sorted.Satisfies]
    apply exists_congr
    intro z
    apply ih
    let r : Ren (L := J) (CTX J b Δ) (CTX J b (s::Δ)) :=
      ⟨shift W _, shift_sort (L := J) (τ := b) (Γ := Δ) s⟩
    have hr : r.OK (env M y e) (env M y (cons M z e)) := by intro j; cases j <;> rfl
    rintro (j|j)
    · exact (Ren.eval hr (t (.inl j))).trans (h _)
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · exact (Ren.eval hr (t (.inr k))).trans (h _)

variable (P : Selection J)

def eraseTerm : ∀ {s}, Sorted.Term (Sorted.expanded P) a s → Sorted.Term J a s
  | _, .var j => .var j
  | _, .app f r => .app f.down (fun j => eraseTerm (r j))

lemma eraseTerm_eval (x : Assignment M a) {s} (t : Sorted.Term (Sorted.expanded P) a s) :
    eval M x (eraseTerm P t) = eval (expand P M) x t := by
  induction t with
  | var => rfl
  | app f r ih => simp only [eraseTerm,eval,ih]; rfl

def atom {n} {c : Fin n → J.S} (R : J.Rel n c ⊕ P n c)
    (t : Sub J c (CTX J a Γ)) : BFormula J a Γ :=
  match R with
  | .inl r => .rel r t
  | .inr p => subForm p.val (fun j => by
      rcases j with j|j
      · exact t j
      · exact j.elim0)

lemma atom_eval {n} {c : Fin n → J.S} (R : J.Rel n c ⊕ P n c)
    (t : Sub J c (CTX J a Γ)) (x : Assignment M a) (d : Bound M Γ) :
    Sorted.Satisfies M x (atom P R t) d ↔
      (expand P M).rel (a := c) R (fun j => eval M (env M x d) (t j)) := by
  cases R with
  | inl => rfl
  | inr p =>
    change _ ↔ Holds M p.val (fun j => eval M (env M x d) (t j))
    unfold Holds
    apply subForm_eval
    rintro (j|j)
    · rfl
    · exact j.elim0

def erase : ∀ {Γ}, BFormula (Sorted.expanded P) a Γ → BFormula J a Γ
  | _, .bot => .bot
  | _, .eq t r => .eq (eraseTerm P t) (eraseTerm P r)
  | _, .rel R t => atom P R (fun j => eraseTerm P (t j))
  | _, .imp p q => .imp (erase p) (erase q)
  | _, .ex s p => .ex s (erase p)

lemma erase_eval {a : V → (Sorted.expanded P).S} {Γ : List (Sorted.expanded P).S} (x : Assignment M a) (p : BFormula (Sorted.expanded P) a Γ) (d : Bound M Γ) :
    Sorted.Satisfies M x (erase P p) d ↔ Sorted.Satisfies (expand P M) x p d := by
  have ev {Δ : List (Sorted.expanded P).S} (y : Bound M Δ) {s}
      (t : Sorted.Term (Sorted.expanded P) (context (L := Sorted.expanded P) a Δ) s) :
      eval M (env M x y) (eraseTerm P t) = eval (expand P M) (env (expand P M) x y) t := by
    refine (eraseTerm_eval M P (env M x y) t).trans ?_
    apply congrArg (fun z => eval (expand P M) z t)
    funext j; cases j <;> rfl
  induction p with
  | bot => rfl
  | eq t r =>
      simp only [erase,Sorted.Satisfies]
      erw [ev d r,ev d t]
      rfl
  | rel R t =>
    exact (atom_eval M P R (fun j => eraseTerm P (t j)) x d).trans
      (iff_of_eq (congrArg ((expand P M).rel R) (funext fun j => ev d (t j))))
  | imp _ _ ip iq => exact imp_congr (ip d) (iq d)
  | ex s p ih =>
    exact exists_congr fun z => ih (cons M z d)

lemma expandElementary {N : Model.{0,0,u} J} {g : Sorted.Map M N} (h : Elementary g) :
    Elementary (M := expand P M) (N := expand P N) g := by
  apply (elementary_iff_named _).mpr
  intro n c p x
  exact (erase_eval M P x p (fun j => j.elim0)).symm.trans
    ((elementary_apply g h x (erase P p)).trans (erase_eval N P _ p (fun j => j.elim0)))
end Expansion
end Inclusion

open Inclusion in
theorem tameInclusion_conditional (rel : Laws.relativeEmbedding.{u,u,u,u}) :
    Laws.tameInclusion.{u} := by
  intro K L _ _ A B f i p hp cp ha hb
  let := orderedModel (Gamma A)
  let := orderedModel (Gamma B)
  let := pureModel (Residue A)
  let := pureModel (Residue B)
  let := divStructure A
  let := divStructure B
  intro hg hr
  have he : Elementary (inducedSortedMap i) := by
    intro q
    have ht := compareFormula rel q i p ha hb ⟨hg,hr⟩ (names _) (fun j => j.elim0)
    refine ht.trans ?_
    unfold Holds
    apply iff_of_eq
    congr 1
    funext j
    exact j.elim0
  exact ⟨divPreserves _ he,he,expandElementary _ sidePredicates he⟩

end JointFoundations.FND03.Valued

universe v8_closure_0e8b1f2dfcb30635_u0
theorem _root_.«JointFoundations».«FND03».«Valued».«tameInclusion» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«tameInclusion».{v8_closure_0e8b1f2dfcb30635_u0} :=
  @_root_.«JointFoundations».«FND03».«Valued».«tameInclusion_conditional».{v8_closure_0e8b1f2dfcb30635_u0} (@_root_.«JointFoundations».«FND03».«Valued».«relativeEmbedding».{v8_closure_0e8b1f2dfcb30635_u0, v8_closure_0e8b1f2dfcb30635_u0, v8_closure_0e8b1f2dfcb30635_u0, v8_closure_0e8b1f2dfcb30635_u0})
