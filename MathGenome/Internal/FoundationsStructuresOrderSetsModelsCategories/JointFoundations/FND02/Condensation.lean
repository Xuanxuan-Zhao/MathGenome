import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Condensation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Absolute Core.Truth Core.Omega Core.Constructible Codes Codes.Grid Reflection
open private levelReal accepted heightEx heightOrd later limSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
namespace Condense
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {P : Programs} {F : Finset L.Sentence}
  {o X t B f : M} {D : Machine E o}
set_option maxHeartbeats 800000

abbrev domain (E : M → M → Prop) (t : M) : Set M := {x | E x t}
set_option quotPrecheck false in
local notation "U(" m ")" => ↥(domain E m)
local notation "R(" m ")" => sub E (domain E m)

/-- Extract standard formula instances from agreement on internal codes. -/
theorem standard (C : Context D P) {e g : M} (a : Core.membershipGraph E X e)
    (b : Core.membershipGraph E t g) (inc : incl E X t)
    (ag : TupleAgreement D P false X e X t g t) {n} (p : TupleForm n)
    (s : Fin n → U(X)) :
    truth R(X) p s ↔ truth R(t) p (fun i => ⟨_,inc _ (s i).property⟩) := by
  have subg : Core.Truth.Sub E false X e X t g t := by
    refine ⟨a.1,b.1,inc,?_⟩
    intro x hx
    refine ⟨by simp,?_⟩
    intro y hy
    exact (a.2 _ _ hx hy).trans (b.2 _ _ (inc _ hx) (inc _ hy)).symm
  obtain ⟨q,hq,v⟩ := (finiteSat E C.H o C.ho D P C.Lw C.R X e a.1 n p s).1
  have up : finiteSeq E t o q := ⟨hq.1,fun i y h => inc y (hq.2 i y h)⟩
  exact (standardSat E C.H o C.ho D P C.Lw C.R X e a.1 R(X)
    (fun x y => a.2 _ _ x.property y.property) p Fin.val s q hq v).symm.trans
    (((finiteAgreement C subg).mpr ag _ (accepted C false p Fin.val) q hq).trans
    (standardSat E C.H o C.ho D P C.Lw C.R t g b.1 R(t)
      (fun x y => b.2 _ _ x.property y.property) p Fin.val
      (fun i => ⟨_,inc _ (s i).property⟩) q up v))


theorem sentRel {N : Type w} (R : N → N → Prop) (p : L.Sentence) (s : Fin 0 → N) :
    truth R (Formula.relabel Empty.elim p) s ↔ truth R p default := by
  let _ := Core.interpret R
  unfold truth
  rw [Formula.realize_relabel,show s ∘ (Empty.elim : Empty → Fin 0) = default from
    Subsingleton.elim _ _]

-- Use the exact slots of level, so decoding coverage needs no ZF assumption on the collapse.
private def coverSentence (P : Programs) : L.Sentence :=
  Core.univ (Core.exist (Core.exist
    (Formula.relabel ![some (some none),some none,none]
      (stage P none none (1 : Fin 3) 2) ⊓ Core.mem (some (some none)) none)))

theorem coverIff (E : M → M → Prop) (P : Programs) :
    Core.satisfies E (coverSentence P) default ↔
      ∀ x, ∃ i m, level E P false false x i m ∧ E x m := by
  let _ := Core.interpret E
  simp only [coverSentence,sat_all,sat_ex,sat_inf,memClause,Option.elim]
  refine forall_congr' fun x => exists_congr fun i => exists_congr fun m =>
    and_congr_left' ?_
  unfold level Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  fin_cases j <;> rfl

theorem changeArg (C : Context D P) (a b i m : M) :
    level E P false false a i m ↔ level E P false false b i m := by
  let v := ![a,b,i,m]
  exact (levelReal C v false false 0 2 3).symm.trans (levelReal C v false false 1 2 3)

omit [Nonempty M] in
theorem isoTransfer
    (I : Collapse.iso E (fun x => E x X) E (fun z => E z B) (graphValue E f)) :
    (∀ p : L.Sentence, truth R(X) p default ↔ truth R(B) p default) ∧
    ∀ (x : U(X)) (y : U(B)), graphValue E f x.val y.val →
      (truth R(X) (Core.ordinal (0 : Fin 1)) (fun _ => x) ↔
       truth R(B) (Core.ordinal (0 : Fin 1)) (fun _ => y)) := by
  classical
  choose g hg hu using fun x : U(X) => show ∃ y, graphValue E f x.val y ∧ ∀ z, graphValue E f x.val z → z = y from I.2.2.1 x.val x.property
  let h : U(X) → U(B) := fun x => ⟨g x,(I.2.2.2.1 _).mpr ⟨_,hg x⟩⟩
  have bij : Function.Bijective h := by
    constructor
    · exact fun x y e => Subtype.ext (I.2.2.2.2.1 _ _ _ (hg x)
        (show graphValue E f y.val (g x) from (show g y = g x from congrArg Subtype.val e.symm) ▸ hg y))
    · intro y
      obtain ⟨x,hx⟩ := (I.2.2.2.1 _).mp y.property
      exact ⟨⟨x,I.2.1 _ _ hx⟩,Subtype.ext (hu _ _ hx).symm⟩
  let _ := Core.interpret R(X)
  let _ := Core.interpret R(B)
  let e : U(X) ≃[L] U(B) :=
    { toEquiv := _root_.Equiv.ofBijective h bij
      map_fun' := fun f => nomatch f
      map_rel' := fun r v => (I.2.2.2.2.2 _ _ _ _
        (hg (v (Fin.cast r.down.symm 0))) (hg (v (Fin.cast r.down.symm 1)))).symm }
  constructor
  · intro p
    have l := StrongHomClass.realize_formula e p (v := default)
    rw [show e ∘ (default : Empty → U(X)) = default from Subsingleton.elim _ _] at l
    exact l.symm
  intro x y hx
  have eq : y = e x := Subtype.ext (hu x _ hx)
  subst y
  exact (StrongHomClass.realize_formula e _ (v := fun _ : Fin 1 => x)).symm

open scoped Classical
/-- Reflect the finite fragment and V=L. Continuity and stage agreement will give coverage. -/
theorem reflectFragment (C : Context D P) (hF : (F : L.Theory) ⊆ Core.ZF)
    (abs : ∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) F → Agreement E S P)
    {γ : M} (hγ : isOrdSet E γ) (A : HierarchyLaws E P false false γ)
    (machines : ∀ {N : Type w} [Nonempty N] (R : N → N → Prop), modelsZF R →
      ∃ p, leastInductive R p ∧ ∃ I : Machine R p, I.Laws ∧ I.represents P ∧ I.codeSets) :
    ∃ θ t, E γ θ ∧ isOrdSet E θ ∧ OrdinalRec.limitAt E θ ∧
      level E P false false γ θ t ∧
      ∀ σ ∈ insert (Core.Constructible.vEqualsL P) F, truth R(t) σ default := by
  classical
  obtain ⟨c,T,eq⟩ := Verify.towerOf A
  have model : Core.innerModel E Core.ZF (classSet E c) := by
    rw [eq]
    exact ((hierarchyZF E C.H o C.ho D P C.Lw C.R).2 γ).1.1
  let K := classSet E c
  let a : K := ⟨γ,model.2.1 γ ((Reflection.ordIff E γ).mpr hγ)⟩
  let : Nonempty K := ⟨a⟩
  have H : modelsZF (sub E K) := model.2.2
  obtain ⟨p,hp,I,l,r,_⟩ := machines _ H
  have CI : Context I P := ⟨H,hp,l,r⟩
  obtain ⟨_,_,_,_,_,st⟩ := abs K model.1 (fun σ h => H σ (hF h))
  have vl : Core.satisfies (sub E K) (Core.Constructible.vEqualsL P) default := by
    rw [Core.Constructible.vEqualsL,sat_all]
    intro x
    apply (inL_iff_level CI _ _ a).mpr
    obtain ⟨i,m,oi,g,e⟩ := (T.cover x.val).mp x.property
    let j : K := ⟨i,model.2.1 i ((Reflection.ordIff E i).mpr oi)⟩
    have step := st.2.2.2 false false a j
    obtain ⟨n,hn,_⟩ := step.2.1 oi
    have en : m = n.val := (A.1 i oi).unique g ((step.2.2 n).mp hn)
    exact ⟨j,n,hn,show E x.val n.val from en ▸ e⟩
  let G := insert (Core.Constructible.vEqualsL P) F
  let lift : L.Sentence → Σ n, TupleForm n :=
    fun σ => ⟨0, Formula.relabel Empty.elim σ⟩
  obtain ⟨Q,q,ag⟩ := reflectList C.H T hγ (G.toList.map lift)
  obtain ⟨θ,t,hlim,ot,gt,h,cl⟩ := closedStage C.H T q hγ
  refine ⟨θ,t,gt,ot,((limSpec (E := E) (fun _ => θ) ()).mp hlim).2,h,?_⟩
  intro σ hs
  have u : truth (sub E K) σ default := by
    rcases Finset.mem_insert.mp hs with rfl|k
    · exact vl
    · exact H σ (hF k)
  have inc (x) (hx : E x t) : x ∈ classSet E c := (T.cover x).mpr ⟨θ,t,ot,h,hx⟩
  have mem : lift σ ∈ G.toList.map lift :=
    List.mem_map.mpr ⟨σ,Finset.mem_toList.mpr hs,rfl⟩
  exact (sentRel R(t) σ default).mp ((ag t cl inc 0 _ mem default).mp
    ((sentRel (sub E K) σ _).mpr u))

theorem collapseOf (C : Context D P) [Nonempty U(t)] (tr : Core.transSet E t)
    (el : Core.elementaryMembership E P X t) :
    ∃ B f, graphOn E f X ∧
      Collapse.iso E (fun x => E x X) E (fun z => E z B) (graphValue E f) ∧
      Nonempty U(B) ∧ (∀ σ : L.Sentence, truth R(t) σ default → truth R(B) σ default) ∧
      ∀ (x : U(X)) (y : U(B)), graphValue E f x.val y.val →
        ∃ h : E x.val t,
          isOrdSet R(t) ⟨x.val,h⟩ ↔ isOrdSet R(B) y := by
  obtain ⟨inc,e,g,a,b,ag⟩ :=
    (elementaryMembership_iff E C.H o C.ho D P C.Lw C.R X t).mp el
  have sent (p : L.Sentence) : truth R(t) p default → truth R(X) p default := fun hp =>
    (sentRel R(X) p default).mp ((standard C a b inc ag
      (Formula.relabel (Empty.elim : Empty → Fin 0) p) default).mpr
      ((sentRel R(t) p _).mpr hp))
  obtain ⟨x,hx⟩ := not_forall_not.mp a.1.1
  let : Nonempty U(X) := ⟨⟨x,hx⟩⟩
  have xt : Core.satisfies R(t) Core.extensionalityAx default := by
    apply (extensionalitySemantics _).mpr
    intro u v eq
    apply Subtype.ext
    apply (extensionalitySemantics E).mp (C.H _ (by simp [memZF]))
    intro z
    exact ⟨fun h => (eq ⟨z,tr _ u.property _ h⟩).mp h,
      fun h => (eq ⟨z,tr _ v.property _ h⟩).mpr h⟩
  have ext := (extensionalitySemantics R(X)).mp (sent _ xt)
  have well : Core.Recursion.minimalProperty E X e := by
    intro d hd ne
    obtain ⟨u,hu,k⟩ := (foundationSemantics E).mp (C.H _ (by simp [memZF])) d ne
    exact ⟨u,hu,fun v hv l => k v ((a.2 _ _ (hd v hv) (hd u hu)).mp l) hv⟩
  have ex : Collapse.extensional (fun x => E x X) (graphValue E e) := by
    intro u hu v hv eq
    exact congrArg Subtype.val (ext ⟨u,hu⟩ ⟨v,hv⟩ fun z =>
      (a.2 _ _ z.property hu).symm.trans ((eq _ z.property).trans (a.2 _ _ z.property hv)))
  obtain ⟨B,f,⟨graph,i⟩,_⟩ := mostowski E C.H X e well ex
  have I : Collapse.iso E (fun x => E x X) E (fun z => E z B) (graphValue E f) :=
    ⟨i.1,i.2.1,i.2.2.1,i.2.2.2.1,i.2.2.2.2.1,fun u v y z hu hv =>
      (a.2 u v (i.2.1 _ _ hu) (i.2.1 _ _ hv)).symm.trans (i.2.2.2.2.2 _ _ _ _ hu hv)⟩
  obtain ⟨y,hy,_⟩ := I.2.2.1 x hx
  refine ⟨B,f,graph,I,⟨⟨y,(I.2.2.2.1 _).mpr ⟨x,hy⟩⟩⟩,
    fun σ h => ((isoTransfer I).1 σ).mp (sent σ h),?_⟩
  intro u v h
  refine ⟨inc _ u.property,?_⟩
  let : Nonempty U(B) := ⟨v⟩
  exact (ordinalRealize R(t) (fun _ : Fin 1 => ⟨_,inc _ u.property⟩) 0).2.1.symm.trans
    ((standard C a b inc ag (Core.ordinal (0 : Fin 1)) (fun _ => u)).symm.trans
      (((isoTransfer I).2 u v h).trans (ordinalRealize R(B) (fun _ : Fin 1 => v) 0).2.1))

theorem selected (hF : (F : L.Theory) ⊆ Core.ZF)
    (machines : ∀ {N : Type w} [Nonempty N] (R : N → N → Prop), modelsZF R →
      ∃ p, leastInductive R p ∧ ∃ I : Machine R p, I.Laws ∧ I.represents P ∧ I.codeSets)
    (H : modelsZF E)
    (abs : ∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) F → Agreement E S P) :
    Core.Condensation.Selected E P F := by
  obtain ⟨o,ho,D,l,r,_⟩ := machines E H
  have C : Context D P := ⟨H,ho,l,r⟩
  intro γ hγ
  have A := (constructibleHierarchy E H o ho D P l r γ).2.2.1
  obtain ⟨θ,t,gt,ot,lt,g,ref⟩ := reflectFragment C hF abs hγ A machines
  have facts := A.2.1 θ t g
  have ht := facts.2.2.2.2.2 rfl
  have tr := facts.2.1
  have γt := ((ht γ).mp gt).1
  let nt : Nonempty U(t) := ⟨⟨γ,γt⟩⟩
  have mt : Models R(t) F := fun σ h => ref σ (Finset.mem_insert_of_mem h)
  have at' := abs (domain E t) (fun x y h k => tr y k x h) mt
  obtain ⟨_,_,_,_,_,st⟩ := id at'
  have cov : ∀ x : U(t), ∃ i m, level R(t) P false false x i m ∧ R(t) x m := by
    intro x
    obtain ⟨i,hi,m,hm,hx⟩ := (facts.2.2.2.2.1 lt x.val).mp x.property
    have k := (facts.2.2.2.1 i m hi hm).2.1
    let j : U(t) := ⟨i,((ht i).mp hi).1⟩
    let n : U(t) := ⟨m,k⟩
    exact ⟨j,n,((st.2.2.2 false false x j).2.2 n).mpr
      ((changeArg C γ x.val i m).mp hm),hx⟩
  refine ⟨θ,t,gt,ot,lt,g,⟨nt,mt,at',ref _ (Finset.mem_insert_self ..),?_,cov⟩,?_⟩
  · intro i hi
    have it := (ht _).mpr ⟨i.property,(st.2.2.2 false false i i).1.mp hi⟩
    obtain ⟨j,hj,ij⟩ := later H ot lt it
    let k : U(t) := ⟨j,((ht j).mp hj).1⟩
    exact ⟨k,(st.2.2.2 false false i k).1.mpr ((ht j).mp hj).2,ij⟩
  intro X el
  obtain ⟨B,f,gr,I,nb,transfer,ord⟩ := collapseOf C tr el
  have tb : Core.transSet E B := I.1
  have mb : Models R(B) F := fun σ h => transfer σ (mt σ h)
  obtain ⟨a,_,_,_,_,sb⟩ := abs (domain E B) (fun x y h k => tb y k x h) mb
  have cb := (coverIff R(B) P).mp (transfer _ ((coverIff R(t) P).mpr cov))
  obtain ⟨δ,hd⟩ := heightEx H B
  have od := heightOrd H tb hd
  -- The fragment supplies stages in B. Absoluteness identifies them with ambient stages.
  have earlier (i) (hi : E i δ) :
      ∃ m, level E P false false γ i m ∧ E m B ∧ Core.setIncl E m B := by
    obtain ⟨ib,oi⟩ := (hd i).mp hi
    let j : U(B) := ⟨i,ib⟩
    have s := sb.2.2.2 false false a j
    obtain ⟨m,hm,_⟩ := s.2.1 oi
    exact ⟨m.val,(changeArg C a.val γ _ _).mp ((s.2.2 m).mp hm),m.property,tb _ m.property⟩
  have unionB (x) : E x B ↔ ∃ i, E i δ ∧ ∃ m, level E P false false γ i m ∧ E x m := by
    constructor
    · intro hx
      let y : U(B) := ⟨x,hx⟩
      obtain ⟨i,m,hm,e⟩ := cb y
      have h := (changeArg C x γ i.val m.val).mp ((sb.2.2.2 false false y i).2.2 m |>.mp hm)
      exact ⟨i.val,(hd _).mpr ⟨i.property,(A.2.1 _ _ h).1⟩,m.val,h,e⟩
    rintro ⟨i,hi,m,hm,e⟩
    obtain ⟨n,hn,_,subn⟩ := earlier i hi
    have eq := (A.1 i (ordMember od hi)).unique hm hn
    exact subn x (eq ▸ e)
  obtain ⟨i,hi,_⟩ := (unionB a.val).mp a.property
  -- Every ordinal in B belongs to a stage indexed by a strictly larger ordinal in B.
  have lim := limitTruth od ⟨i,hi⟩ (by
    intro j hj
    obtain ⟨jb,oj⟩ := (hd j).mp hj
    obtain ⟨k,hk,m,hm,e⟩ := (unionB j).mp jb
    exact ⟨k,((A.2.1 k m hm).2.2.2.2.2 rfl j).mpr ⟨e,oj⟩,hk⟩)
  have ld := ((limSpec (E := E) (fun _ => δ) ()).mp lim).2
  obtain ⟨m,hm,_⟩ := A.1 δ od
  have eq : m = B := (extensionalitySemantics E).mp (H _ (by simp [memZF])) m B
    fun x => ((A.2.1 δ m hm).2.2.2.2.1 ld x).trans (unionB x).symm
  refine ⟨B,f,δ,gr,I,hd,od,ld,?_,eq ▸ hm,earlier,unionB⟩
  intro j
  -- The restriction of the collapse to X ∩ θ has range precisely δ.
  have key (u : U(X)) (v : U(B)) (h : graphValue E f u.val v.val) :
      E u.val θ ↔ E v.val δ := by
    obtain ⟨k,p⟩ := ord u v h
    let z : U(t) := ⟨u.val,k⟩
    exact (ht _).trans ((and_iff_right k).trans
      (((st.2.2.2 false false z z).1.symm.trans (p.trans
        (sb.2.2.2 false false a v).1)).trans ((and_iff_right v.property).symm.trans (hd _).symm)))
  constructor
  · intro hj
    have jb := ((hd j).mp hj).1
    obtain ⟨u,h⟩ := (I.2.2.2.1 j).mp jb
    have ux := I.2.1 _ _ h
    exact ⟨u,ux,(key ⟨u,ux⟩ ⟨j,jb⟩ h).mpr hj,h⟩
  rintro ⟨u,ux,ut,h⟩
  exact (key ⟨u,ux⟩ ⟨j,(I.2.2.2.1 _).mpr ⟨u,h⟩⟩ h).mp ut

end Condense

theorem condensation : Specs.JointFoundations.FND02.condensation_type.{w} := by
  obtain ⟨P,F,hF,levels⟩ := constructibleLevels.{w}
  have machines : ∀ {N : Type w} [Nonempty N] (R : N → N → Prop), modelsZF R →
      ∃ p, leastInductive R p ∧ ∃ I : Machine R p, I.Laws ∧ I.represents P ∧ I.codeSets :=
    fun R H => (levels R H).1
  refine ⟨P,F,hF,?_⟩
  intro M _ E H
  have abs := (levels E H).2.2
  refine ⟨machines E H,abs,Condense.selected hF machines H abs,?_⟩
  obtain ⟨o,ho,D,l,r,_⟩ := machines E H
  have C : Context D P := ⟨H,ho,l,r⟩
  let K := {x : M | Core.satisfies E (Core.Constructible.inL P ()) (fun _ => x)}
  have model : Core.innerModel E Core.ZF K := by
    have eq : K = {x | ∃ i m, level E P false false o i m ∧ E x m} :=
      Set.ext fun x => inL_iff_level C (fun _ => x) () o
    rw [eq]
    exact ((hierarchyZF E H o ho D P l r).2 o).1.1
  let n : Nonempty K := ⟨⟨o,model.2.1 o ((Reflection.ordIff E o).mpr (Verify.omegaOrd H ho))⟩⟩
  have hk : modelsZF (sub E K) := model.2.2
  exact ⟨model,n,Condense.selected hF machines hk (levels _ hk).2.2⟩

end JointFoundations.FND02
