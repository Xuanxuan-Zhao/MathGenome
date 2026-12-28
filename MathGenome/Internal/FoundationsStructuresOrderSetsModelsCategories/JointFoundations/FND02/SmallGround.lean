import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallGround
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Metatheory
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Truth Core.Hull Codes Codes.Grid
namespace Ground
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

-- Precompose with successor. Redirect a hit on the last point to the
-- now unused image of zero.
private theorem lower (H : modelsZF E) (ho : leastInductive E o)
    {n m : M} (nm : nextSet E n m) (j : injectsInto E o m) : injectsInto E o n := by
  classical
  obtain ⟨f,hf,into,inj⟩ := j
  obtain ⟨z,hz,empty⟩ := ho.1.1
  obtain ⟨a,ha⟩ := (hf.1.1 z).mp hz
  let g := fun t => if t = n then a else t
  let R := fun x y => ∃ s t, nextSet E x s ∧ graphValue E f s t ∧ y = g t
  let p : Form (Option (Option (Fin 3))) :=
    exist (exist (Core.successor (some (some (some none))) (some none) ⊓
      (Core.eval (some (some (some (some 0)))) (some none) none ⊓
      ((Core.eq none (some (some (some (some 1)))) ⊓
        Core.eq (some (some none)) (some (some (some (some 2))))) ⊔
       ((Core.eq none (some (some (some (some 1))))).not ⊓ Core.eq (some (some none)) none)))))
  let v : Fin 3 → M := ![f,n,a]
  have spec (x y) : instanceRel E p v x y ↔ R x y := by
    simp only [instanceRel,p,sat_ex,sat_inf,Compiler.sat_succ,sat_eval,sat_or,sat_eq,
      sat_not,Option.elim,R]
    refine exists_congr fun s => exists_congr fun t => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    change (t = n ∧ y = a ∨ ¬ t = n ∧ y = t) ↔ y = g t
    by_cases h : t = n <;> simp [g,h]
  have diff {x s t} (hs : nextSet E x s) (ht : graphValue E f s t) : t ≠ a := by
    rintro rfl
    exact empty x (inj s z _ ht ha ▸ (hs x).mpr (.inr rfl))
  refine (buildInjection H o n R p v spec ?_ ?_ ?_).1
  · intro x hx
    obtain ⟨s,hs,ns⟩ := ho.1.2 x hx
    obtain ⟨t,ht,ut⟩ := hf.1.2 s hs
    refine ⟨g t,⟨s,t,ns,ht,rfl⟩,?_⟩
    rintro y ⟨b,c,nb,hc,rfl⟩
    exact congrArg g (ut c (nextEq H nb ns ▸ hc))
  · rintro x _ _ ⟨s,t,ns,ht,rfl⟩
    unfold g
    split
    · rename_i e
      exact ((nm a).mp (into _ _ ha)).resolve_right (fun h => diff ns ht (e.trans h.symm))
    · exact ((nm t).mp (into _ _ ht)).resolve_right (by assumption)
  · rintro x y _ hx hy ⟨s,t,ns,ht,rfl⟩ ⟨b,c,nb,hc,h⟩
    have tc : t = c := by
      unfold g at h
      split at h <;> split at h
      · exact by subst_vars; rfl
      · exact (diff nb hc h.symm).elim
      · exact (diff ns ht h).elim
      · exact h
    have sb := inj s b t ht (tc.symm ▸ hc)
    subst b
    rcases (nb x).mp ((ns x).mpr (.inr rfl)) with xy|e
    · rcases (ns y).mp ((nb y).mpr (.inr rfl)) with yx|e
      · have ord := (omegaOrder E H o ho).2 x hx
        exact (ord.2.1 (ord.1 y yx x xy)).elim
      · exact e.symm
    · exact e

theorem omegaInitial (H : modelsZF E) (ho : leastInductive E o) : isInitial E o := by
  have ord := omegaOrder E H o ho
  refine ⟨ordOfTransitiveMembers H ord.1 (fun x hx => (ord.2 x hx).1),?_⟩
  let c : ClassCode M := ⟨1,(injectionF (some 0) none).not,fun _ => o⟩
  have spec (x) : x ∈ classSet E c ↔ ¬ injectsInto E o x :=
    (sat_not _ _).trans (not_congr (injectionSpec _ _ _))
  intro t ht h
  refine (spec t).mp (omegaInduction E H o ho c ?_ ?_ t ht) (sizeInjections H h).1
  · intro z hz
    apply (spec z).mpr
    rintro ⟨f,hf,r,_⟩
    obtain ⟨x,hx,_⟩ := ho.1.1
    obtain ⟨y,hy⟩ := (hf.1.1 x).mp hx
    exact hz y (r x y hy)
  · exact fun x y _ n h => (spec y).mpr fun j => (spec x).mp h (lower H ho n j)


variable {m e a f U : M} {D : Machine E o} {P : Programs}

open private Core.Truth.emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02

private theorem transfer (C : Context D P) (hm : membershipGraph E m e)
    (sub : Core.Truth.Sub E false a f a m e m)
    (agree : ∀ r u, Graph D false a f a r → Graph D false m e m u →
      MatrixAgreement D r u a) (σ : L.Sentence) :
    inside E {x | E x m} σ default ↔ inside E {x | E x a} σ default := by
  obtain ⟨r,hr,_⟩ := graphExists C false a f a
  obtain ⟨u,hu,_⟩ := graphExists C false m e m
  obtain ⟨⟨s,hs,_⟩,_⟩ := finiteSat E C.H o C.ho D P C.Lw C.R a f sub.1 0 ⊥ Fin.elim0
  let j : Empty → ℕ := Empty.elim
  let c := D.ops.num (code (tree j σ))
  have ok : D.accepts false D.ops.zero c :=
    (C.Lw.accept_num false 0 _).mpr
      ((treeAgreement.2.2 _ _ _).mpr ⟨_,rfl,formulaAgreement.1 j σ⟩)
  have fa (x y) (hx : E x a) (hy : E y a) : graphValue E f x y ↔ E x y :=
    ((sub.2.2.2 x hx).2 y hy).trans (hm.2 x y (sub.2.2.1 _ hx) (sub.2.2.1 _ hy))
  have sat := standardSat E C.H o C.ho D P C.Lw C.R
  have big := sat m e hm.1 (fun x y => E x.val y.val)
    (fun x y => hm.2 _ _ x.property y.property) σ j default s
    (liftSeq sub.2.2.1 hs) (fun i => nomatch i)
  have small := sat a f sub.1 (fun x y => E x.val y.val)
    (fun x y => fa _ _ x.property y.property) σ j default s hs (fun i => nomatch i)
  rw [trueSpec C hm.1 hu] at big
  rw [trueSpec C sub.1 hr] at small
  exact big.symm.trans ((agree r u hr hu _ _ ok _ _ hs (Core.Truth.emptySeq C a)).symm.trans small)

omit [Nonempty M] in
private theorem transport {g : M} (iso : Collapse.setIso E a f U g)
    (fa : ∀ x y, E x a → E y a → (graphValue E f x y ↔ E x y)) :
    sameSize E a U ∧ ∀ σ : L.Sentence,
      inside E {x | E x a} σ default ↔ inside E {x | E x U} σ default := by
  classical
  obtain ⟨hg,_,dom,tot,ran,inj,rel⟩ := iso
  refine ⟨⟨g,hg,ran,inj⟩,?_⟩
  let A := {x // E x a}
  let B := {x // E x U}
  have h (x : A) : ∃ y : B, graphValue E g x.val y.val := by
    obtain ⟨y,hy,_⟩ := tot x.val x.property
    exact ⟨⟨y,(ran y).mpr ⟨_,hy⟩⟩,hy⟩
  choose l hl using h
  have bij : Function.Bijective l := by
    constructor
    · intro x y eq
      exact Subtype.ext (inj _ _ _ (hl x) (eq.symm ▸ hl y : graphValue E g y.val (l x).val))
    · intro y
      obtain ⟨x,hx⟩ := (ran _).mp y.property
      exact ⟨⟨x,dom _ _ hx⟩,Subtype.ext ((tot x (dom _ _ hx)).unique (hl ⟨x,dom _ _ hx⟩) hx)⟩
  let _ := interpret (fun x y : A => E x.val y.val)
  let _ := interpret (fun x y : B => E x.val y.val)
  let i : A ≃[L] B := {
    toEquiv := Equiv.ofBijective l bij
    map_fun' := fun t => nomatch t
    map_rel' := by
      intro n r v
      let x := v (Fin.cast r.down.symm 0)
      let y := v (Fin.cast r.down.symm 1)
      exact (rel _ _ _ _ (hl x) (hl y)).symm.trans (fa _ _ x.property y.property) }
  exact fun σ => StrongHomClass.realize_sentence i σ

private def asTuple (σ : L.Sentence) : TupleForm 0 := Formula.relabel Empty.elim σ

omit [Nonempty M] in
private theorem asTupleIff (E : M → M → Prop) (σ : L.Sentence) (s : Fin 0 → M) :
    truth E (asTuple σ) s ↔ truth E σ default := by
  let _ := interpret E
  unfold truth asTuple
  rw [Formula.realize_relabel,Unique.eq_default (s ∘ Empty.elim)]

end Ground
open Ground
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

theorem smallGround : Specs.JointFoundations.FND02.smallGround_type.{w} := by
  intro M _ E Z T hT
  have H : modelsZF E := fun σ h => Z σ ((memZFC _).mpr (.inr h))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  have io := omegaInitial H ho
  obtain ⟨P,prog⟩ := internalCodes.{w}
  obtain ⟨D,hd,hp,_⟩ := prog E H o ho
  let Ls := Core.extensionalityAx :: T
  have valid (σ) (h : σ ∈ Ls) : truth E σ default := by
    rcases List.mem_cons.mp h with rfl|ht
    · exact H _ ((memZF _).mpr (.inl rfl))
    rcases hT σ ht with pr|tr
    · let _ := interpret E
      let _ : M ⊨ Core.ZFC := ⟨Z⟩
      exact soundness Core.ZFC σ pr M
    · exact tr
  let tag : L.Sentence → Σ n, TupleForm n := fun σ => ⟨0,asTuple σ⟩
  obtain ⟨_,_,refls⟩ := finiteReflection.{w}.2
  obtain ⟨_,m,_,_,_,_,_,agree,sat⟩ := (refls E H Fin.elim0).2
    (Ls.map tag) o ((Reflection.ordIff E o).mpr io.1) o
  obtain ⟨e,hm,_⟩ := sat o ho D P hd hp
  obtain ⟨z,_,hz⟩ := ho.1.1
  have inc (b : M) : incl E z b := fun x hx => (hz x hx).elim
  obtain ⟨a,_,ia,f,sub,_,mat⟩ := skolemHull E H ac o ho D P hd hp m e hm.1 o io
    (fun _ => id) z (inc m) (inclusionInjection H (inc o))
  have hold (σ) (h : σ ∈ Ls) : inside E {x | E x a} σ default := by
    apply (transfer ⟨H,ho,hd,hp⟩ hm sub mat σ).mp
    apply (asTupleIff (fun x y : {x // E x m} => E x.val y.val) σ Fin.elim0).mp
    apply (agree 0 (asTuple σ) (List.mem_map.mpr ⟨σ,h,rfl⟩) Fin.elim0).mp
    exact (asTupleIff E σ _).mpr (valid σ h)
  have fa (x y) (hx : E x a) (hy : E y a) : graphValue E f x y ↔ E x y :=
    ((sub.2.2.2 x hx).2 y hy).trans (hm.2 x y (sub.2.2.1 _ hx) (sub.2.2.1 _ hy))
  obtain ⟨x,hx⟩ := memberOf sub.1.1
  have wf : Recursion.minimalProperty E a f := by
    intro b ba ne
    obtain ⟨t,ht,minimal⟩ := minimalMember H b ne
    exact ⟨t,ht,fun y hy u => minimal y hy ((fa _ _ (ba _ hy) (ba _ ht)).mp u)⟩
  have ext : Collapse.extensional (fun x => E x a) (graphValue E f) := by
    let _ : Nonempty {x // E x a} := ⟨⟨x,hx⟩⟩
    have ex := (extensionalitySemantics (fun x y : {x // E x a} => E x.val y.val)).mp
      (hold Core.extensionalityAx (List.mem_cons_self ..))
    intro b hb c hc equiv
    exact congrArg Subtype.val (ex ⟨b,hb⟩ ⟨c,hc⟩ fun t =>
      (fa _ _ t.property hb).symm.trans ((equiv _ t.property).trans (fa _ _ t.property hc)))
  obtain ⟨U,g,iso,_⟩ := mostowski E H a f wf ext
  obtain ⟨size,eqv⟩ := transport iso fa
  obtain ⟨y,hy,_⟩ := iso.2.2.2.1 x hx
  exact ⟨o,U,ho,fun v => v y ((iso.2.2.2.2.1 y).mpr ⟨x,hy⟩),
    iso.2.1,injectionTrans H (sizeInjections H size).2 ia,
    fun σ h => (eqv σ).mp (hold σ (List.mem_cons_of_mem _ h))⟩

end JointFoundations.FND02
