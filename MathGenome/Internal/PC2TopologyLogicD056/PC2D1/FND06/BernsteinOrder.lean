import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BernsteinOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.LevelCertificates
import Mathlib.ModelTheory.Ultraproducts
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.BernsteinOrder
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible PC2D1.FND06.CountableLevels
open private innerCoverage from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CountableLevels
open Filter

section Transfer
variable {I : Type} {M : I → Type u} [∀ i, Nonempty (M i)]
  {F : ∀ i, M i → M i → Prop} {X : Type u} [Nonempty X]
  {E : X → X → Prop} {f : Ultrafilter I} {l : (∀ i, M i) → X}

private def Transfer (f : Ultrafilter I) (F : ∀ i, M i → M i → Prop)
    (E : X → X → Prop) (l : (∀ i, M i) → X) : Prop :=
  ∀ {α : Type} (p : Form α) (v : α → ∀ i, M i),
    Core.satisfies E p (l ∘ v) ↔ ∀ᶠ i in f, Core.satisfies (F i) p (fun j => v j i)

private theorem productExists (f : Ultrafilter I) (F : ∀ i, M i → M i → Prop) :
    ∃ (X : Type u) (_ : Nonempty X) (E : X → X → Prop) (l : (∀ i, M i) → X),
      Transfer f F E l := by
  let : ∀ i, L.Structure (M i) := fun i => Core.interpret (F i)
  let A := (f : Filter I).Product M
  let J : L.Structure A := inferInstance
  obtain ⟨R,h⟩ := asMembership J
  refine ⟨A,inferInstance,R,fun x => (x : (f : Filter I).Product M),?_⟩
  intro α p v
  unfold Core.satisfies
  rw [← h]
  exact FirstOrder.Language.Ultraproduct.realize_formula_cast (u := f) p v

variable (H : Transfer f F E l)
include H

private theorem sentence (p : L.Sentence) :
    Core.satisfies E p default ↔ ∀ᶠ i in f, Core.satisfies (F i) p default := by
  simpa only [Subsingleton.elim (l ∘ (Empty.elim : Empty → ∀ i, M i)) default,
    show ∀ i, (fun j : Empty => (Empty.elim j : ∀ i, M i) i) = default from
      fun _ => Subsingleton.elim _ _] using H p Empty.elim

private theorem triple (p : Form (Fin 3)) (a b c : ∀ i, M i) :
    Core.satisfies E p ![l a,l b,l c] ↔
      ∀ᶠ i in f, Core.satisfies (F i) p ![a i,b i,c i] := by
  have h : l ∘ ![a,b,c] = ![l a,l b,l c] := by funext j; fin_cases j <;> rfl
  have k (i : I) : (fun j => (![a,b,c] j) i) = ![a i,b i,c i] := by
    funext j; fin_cases j <;> rfl
  simpa only [h,k] using H p ![a,b,c]

private theorem member (a b : ∀ i, M i) :
    E (l a) (l b) ↔ ∀ᶠ i in f, F i (a i) (b i) :=
  triple H (Core.mem 0 1) a b b

private def restrictLift (H : Transfer f F E l) (m : ∀ i, M i)
    (a : ∀ i, {x | F i x (m i)}) : {x | E x (l m)} :=
  ⟨l (fun i => (a i).val), (member H _ m).mpr (.of_forall fun i => (a i).property)⟩

private theorem restrictTransfer (m : ∀ i, M i)
    [∀ i, Nonempty {x | F i x (m i)}] [Nonempty {x | E x (l m)}] :
    Transfer f (fun i => sub (F i) {x | F i x (m i)})
      (sub E {x | E x (l m)}) (restrictLift H m) := by
  intro α p v
  let w : Option α → ∀ i, M i := fun j => j.elim m (fun k i => (v k i).val)
  have h := H (Core.translate (Core.mem none (some none)) some p) w
  have e : l ∘ w = fun j : Option α =>
      j.elim (l m) (Subtype.val ∘ (restrictLift H m ∘ v)) := by
    funext j; cases j <;> rfl
  rw [e] at h
  refine (setInterpretation E (l m) p (restrictLift H m ∘ v)).trans (h.trans ?_)
  apply eventually_congr
  apply Eventually.of_forall
  intro i
  have d : (fun j => w j i) = fun j : Option α =>
      j.elim (m i) (Subtype.val ∘ fun k => v k i) := by
    funext j; cases j <;> rfl
  rw [d]
  exact (setInterpretation (F i) (m i) p (fun k => v k i)).symm

end Transfer

private def Full (P : Programs) (c : Form (Fin 3)) : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ o, leastInductive E o → ∀ (S : Set M) [Nonempty S], Down E S →
      modelsZF (sub E S) → ∀ a : S, setIncl E a.val o → ∀ y z : S,
        z ∈ relativeL (sub E S) P a → (At (sub E S) true a c y z ↔ At E true a.val c y.val z.val)

private theorem transFormula {M : Type u} [Nonempty M] (E : M → M → Prop) (v : Unit → M) :
    Core.satisfies E (Core.membershipTransitive ()) v ↔ Core.transSet E (v ()) := by
  simp only [Core.membershipTransitive,Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim,
    Core.transSet,setIncl]

private theorem inclFormula {M : Type u} [Nonempty M] (E : M → M → Prop) (v : Fin 3 → M) :
    Core.satisfies E (Core.subset 0 1) v ↔ setIncl E (v 0) (v 1) := by
  simp only [Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim,setIncl]

/-- A failure supplies a single stage witnessing the second argument.
Only this witness needs to survive the ultraproduct. -/
private theorem finiteComparison {P : Programs} {c : Form (Fin 3)} (full : Full.{u} P c) :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ Core.ZF ∧
      ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
        ∀ o, leastInductive E o → ∀ r, setIncl E r o → Comparison E P T c o r := by
  classical
  by_contra no
  let I := Finset (↥Core.ZF)
  have bad (s : I) :
      ∃ (M : Type u) (_ : Nonempty M) (F : M → M → Prop) (o m : M)
        (a y z j n : {x | F x m}),
        let S := {x | F x m}
        letI : Nonempty S := ⟨a⟩
        let J := sub F S
        modelsZF F ∧ leastInductive F o ∧ Core.transSet F m ∧ setIncl F a.val o ∧
        (∀ σ ∈ s, Core.satisfies J σ.val default) ∧
        level J P false true a j n ∧ J z n ∧
        ¬ (At J true a c y z ↔ At F true a.val c y.val z.val) := by
    by_contra fail
    apply no
    refine ⟨s.image Subtype.val,?_,?_⟩
    · intro σ h
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
      exact t.property
    intro M ne F Z o ho r hr m tr hm _
    dsimp only
    intro K cov y z
    obtain ⟨j,n,hj,hz⟩ := cov z
    by_contra h
    exact fail ⟨M,ne,F,o,m,⟨r,hm⟩,y,z,j,n,Z,ho,tr,hr,
      fun σ hs => K _ (Finset.mem_image_of_mem _ hs),hj,hz,h⟩
  choose M ne F o m a y z j n B using bad
  let : ∀ i, Nonempty (M i) := ne
  let f := Ultrafilter.of (atTop : Filter I)
  obtain ⟨X,neX,E,l,H⟩ := productExists f F
  let S := {x | E x (l m)}
  let A := restrictLift H m
  let : Nonempty S := ⟨A a⟩
  let : ∀ i, Nonempty {x | F i x (m i)} := fun i => ⟨a i⟩
  have D : Transfer f (fun i => sub (F i) {x | F i x (m i)}) (sub E S) A := restrictTransfer H m
  have Z : modelsZF E := fun σ h =>
    (sentence H σ).mpr (.of_forall fun i => (B i).1 σ h)
  have K : modelsZF (sub E S) := by
    intro σ h
    apply (sentence D σ).mpr
    have ev := (eventually_ge_atTop ({⟨σ,h⟩} : I)).filter_mono (Ultrafilter.of_le (atTop : Filter I))
    exact ev.mono fun i hi => (B i).2.2.2.2.1 ⟨σ,h⟩ (hi (Finset.mem_singleton_self _))
  have tr : Core.transSet E (l m) := by
    apply (transFormula E (fun _ => l m)).mp
    apply (H (Core.membershipTransitive ()) (fun _ => m)).mpr
    exact .of_forall fun i => (transFormula (F i) (fun _ => m i)).mpr (B i).2.2.1
  have ho : leastInductive E (l o) := by
    apply (omegaReal (E := E) (fun _ => l o) ()).mp
    apply (H (omegaForm ()) (fun _ => o)).mpr
    exact .of_forall fun i => (omegaReal (E := F i) (fun _ => o i) ()).mpr (B i).2.1
  let r := fun i => (a i).val
  have hr : setIncl E (A a).val (l o) := by
    apply (inclFormula E ![l r,l o,l o]).mp
    apply (triple H (Core.subset 0 1) r o o).mpr
    exact .of_forall fun i => (inclFormula (F i) ![r i,o i,o i]).mpr (B i).2.2.2.1
  have hz : A z ∈ relativeL (sub E S) P (A a) := by
    refine ⟨A j,A n,?_,(member D z n).mpr (.of_forall fun i => (B i).2.2.2.2.2.2.1)⟩
    apply (triple D (stage P (param false 0) (param true 0) 1 2) a j n).mpr
    exact .of_forall fun i => (B i).2.2.2.2.2.1
  have agree := full E Z (l o) ho S (fun x t h ht => tr t ht x h) K (A a) hr (A y) (A z) hz
  have eqv := (triple D c a y z).symm.trans (agree.trans
    (triple H c r (fun i => (y i).val) (fun i => (z i).val)))
  obtain ⟨i,h₁,h₂⟩ := ((Ultrafilter.eventually_imp.mpr eqv.mp).and
    (Ultrafilter.eventually_imp.mpr eqv.mpr)).exists
  exact (B i).2.2.2.2.2.2.2 ⟨h₁,h₂⟩

private theorem commonOmega {M : Type u} [Nonempty M] {E : M → M → Prop}
    {S : Set M} [Nonempty S] {P : Programs} {o : M} (Z : modelsZF E)
    (ho : leastInductive E o) (A : Agreement E S P) :
    ∃ w : S, leastInductive (sub E S) w ∧ w.val = o ∧ Stages E S P := by
  obtain ⟨w,h,g,_,_,st⟩ := A
  refine ⟨w,h,?_,st⟩
  exact (extensionalitySemantics E).mp (Z _ (by simp [memZF])) _ _ fun x =>
    ⟨g.2 o ho.1 x,ho.2 w.val g.1 x⟩

theorem bernsteinOrder : Expected.bernsteinOrder.{u} := by
  classical
  obtain ⟨P,T,q,c,hT,H⟩ := PC2D1.FND06.Constructible.construction.{u}
  have full : Full.{u} P c := by
    intro M _ E Z o ho S _ down K a ha y z hz
    obtain ⟨agree,common,build⟩ := H E Z
    obtain ⟨w,hw,eq,st⟩ := commonOmega Z ho (agree S down (fun σ h => K σ (hT h)))
    have real : setIncl (sub E S) a w := fun x h =>
      show E x.val w.val from eq.symm ▸ ha x.val h
    obtain ⟨L,_,_,_,W,_⟩ := (build o ho).2 a.val ha
    obtain ⟨_,_,_,_,V,_⟩ := ((H (sub E S) K).2.2 w hw).2 a real
    obtain ⟨i,n,lev,zn⟩ := hz
    have outer := (st.2.2.2 false true a i).2.2 n |>.mp lev
    have oi := (L.2.1 _ _ outer).1
    obtain ⟨_,b,_,_,gb,gb'⟩ := common S down K a i oi
    -- Both order formulas reduce to evaluation of the very same set graph.
    exact (V.2.2.2.1 i n b lev gb z zn y).trans ((valueIff down b y z).trans
      (W.2.2.2.1 i.val n.val b.val outer gb' z.val zn y.val).symm)
  obtain ⟨U,hU,C⟩ := finiteComparison full
  refine ⟨P,T ∪ U,q,c,?_,?_⟩
  · intro σ h
    exact (Finset.mem_union.mp h).elim (fun t => hT t) (fun t => hU t)
  intro M _ E Z
  obtain ⟨agree,_,build⟩ := H E Z
  refine ⟨fun S _ d K => agree S d (fun σ h => K σ (Finset.mem_union_left _ h)),?_⟩
  intro o ho r hr
  obtain ⟨⟨D,l,rep,_⟩,hier⟩ := build o ho
  obtain ⟨L,K,mem,_,W,_⟩ := hier r hr
  have ctx : Context D P := ⟨Z,ho,l,rep⟩
  refine ⟨?_,K,W,fun ac => stageBounds ctx ac hr,?_⟩
  · intro m tr rm om
    dsimp only
    intro model
    exact C E Z o ho r hr m tr rm om (fun σ h => model σ (Finset.mem_union_right _ h))
  let S := relativeL E P r
  let a : S := ⟨r,mem⟩
  let : Nonempty S := ⟨a⟩
  let J := sub E S
  have ZJ : modelsZF J := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  have ac : Core.satisfies J Core.choiceAx default := K.2.2 _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨w,hw,wo,st⟩ := commonOmega Z ho (agree S K.1 (fun σ h => ZJ σ (hT h)))
  have ha : setIncl J a w := fun x h => show E x.val w.val from wo.symm ▸ hr x.val h
  have cov : ∀ x, x ∈ relativeL J P a := innerCoverage L K st mem
  obtain ⟨agr,_,make⟩ := H J ZJ
  obtain ⟨⟨B,lB,repB,_⟩,levels⟩ := make w hw
  have inner : Context B P := ⟨ZJ,hw,lB,repB⟩
  have laws := (levels a ha).2.2.2.2.1
  have bounds := stageBounds inner ac ha
  have stages := realStages J w a B P T inner ac ha hT agr cov
  exact ⟨inferInstance,w,a,wo,rfl,hw,ha,cov,laws,bounds,stages,
    realOrder inner ac ha q c laws bounds stages⟩

end PC2D1.FND06.BernsteinOrder
