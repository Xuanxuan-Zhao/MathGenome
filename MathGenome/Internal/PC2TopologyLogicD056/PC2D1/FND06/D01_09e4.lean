import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09e4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09e2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09d1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalBranch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalEvenSystem
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalJoin
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPrefixes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TwoBranches
set_option Elab.async false
set_option maxHeartbeats 1000000
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.D01_09e4
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration
  InternalEvenSystem D01_09c2
universe u

theorem internalProjection_conditional
    (coh : InternalPrefixes.Expected.coherent.{u})
    (even : TwoBranches.Expected.internalEven.{u}) :
    Expected.internalProjection.{u} := by
  intro M _ W P A H T L L₁ R Γ h dh lt ind con D d x
  obtain ⟨F,N,j,fam⟩ := coh W P A H T L L₁ R Γ h dh lt ind con
  exact ⟨D01_09e2.sound W P A H T L L₁ R Γ h dh lt ind con D d x,
    fun b => (even W P A H T L L₁ R Γ h dh lt ind con F N j fam D d x b).2⟩

theorem coded
    (coh : InternalPrefixes.Expected.coherent.{u})
    (data : InternalEvenSystem.Expected.data.{u})
    (even : TwoBranches.Expected.internalEven.{u})
    {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M)
    (h : assumptions W P A) (dh : Defined W H) (lt : listing W P T)
    (ind : indiscernibles W P H L L₁) (con : construction W P H T L L₁ R Γ)
    (D : M) (d : ∀ a, W.r a D ↔ inV W a P.δ) :
    (∃ e, Bijection W D P.δ e) ∧
      ∀ e, Bijection W D P.δ e → ∃ U, Renamed W e R U ∧
        (∀ x, projects W.r P.ω P.X P.δ U x ↔ projects W.r P.ω P.X D R x) ∧
        modelHomogeneous W.r P.ω P.X P.δ U P.χ ∧
        homogeneous W.r P.ω P.X P.δ U P.χ := by
  obtain ⟨F,N,j,fam⟩ := coh W P A H T L L₁ R Γ h dh lt ind con
  obtain ⟨ex,ren⟩ := data W P A H T L L₁ R Γ h dh lt ind con F N j fam D d
  refine ⟨ex,fun e he => ?_⟩
  obtain ⟨U,r,par,pr,f,_,md⟩ := ren e he
  have m : modelHomogeneous W.r P.ω P.X P.δ U P.χ := by
    refine ⟨N,j,f,par,md,fun x hx => ?_⟩
    have b := D01_09e2.sound W P A H T L L₁ R Γ h dh lt ind con D d x ((pr x).mp hx)
    exact (even W P A H T L L₁ R Γ h dh lt ind con F N j fam D d x b).1
  exact ⟨U,r,pr,m,(D01_09d1.equivalence _ _ _ _ _ _).mpr m⟩

open private System System.mk roots buildFilters allDemands moveValue from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousFilters
open Omega
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {A D e R U n s t v w G I : M}

private theorem graphFor (F : modelsZF W.r) (d : M) (r : M → M → Prop)
    (dr : Def₂ W.r r) (ex : ∀ i, W.r i d → ∃! a, r i a) :
    ∃ g, graphOn W.r g d ∧ ∀ i a, graphValue W.r g i a ↔ W.r i d ∧ r i a := by
  obtain ⟨_,φ,b,h⟩ := D.binary (R := r) (dr true false)
  obtain ⟨g,hg,l⟩ := (exactGraph W.r F φ b d (by
    intro i hi
    obtain ⟨a,ha,uq⟩ := ex i hi
    exact ⟨a,(h _ _).mpr ha,fun x hx => uq x ((h _ _).mp hx)⟩)).exists
  exact ⟨g,hg,fun i a => (l i a).trans (and_congr_right' (h i a))⟩

private def Decodes (W : World M) (e v w : M) :=
  ∃ n, graphOn W.r v n ∧ graphOn W.r w n ∧
    ∀ i b, graphValue W.r v i b → ∃ a, graphValue W.r e a b ∧ graphValue W.r w i a

private theorem decoder (h : assumptions W P A) (he : Bijection W D P.δ e) :
    ∃ I G, (∀ x, W.r x I ↔ word W.r P.ω P.δ x) ∧ graphOn W.r G I ∧ ∀ v w, graphValue W.r G v w ↔
      word W.r P.ω P.δ v ∧ Decodes W e v w := by
  have F := zf h
  obtain ⟨I,hi,_⟩ := (finiteSequences W.r F P.ω (D01_09e1.omega h) P.δ).1
  have dr : Def₂ W.r (Decodes W e) := by
    intro α x y
    unfold Decodes
    repeat' first | refine dGraph _ _ | refine graphD _ _ _ _ | refine dgraph _ _ _
                  | apply Reflection.D.ex | apply Reflection.D.and | apply Reflection.D.all | apply Reflection.D.imp
  obtain ⟨G,g,r⟩ := graphFor F I _ dr (by
    intro v hv
    obtain ⟨n,_,sv⟩ := (hi v).mp hv
    let r (i a : M) := ∃ b, graphValue W.r v i b ∧ graphValue W.r e a b
    have d : Def₂ W.r r := by
      intro α i a
      unfold r
      repeat' first | refine dgraph _ _ _ | apply Reflection.D.ex | apply Reflection.D.and
    obtain ⟨w,gw,l⟩ := graphFor F n r d (by
      intro i hi
      obtain ⟨b,hb⟩ := (sv.1.1.1 i).mp hi
      obtain ⟨a,ha,u⟩ := he.2.2 b (sv.2 _ _ hb)
      refine ⟨a,⟨b,hb,ha⟩,?_⟩
      rintro c ⟨b',hb',hc⟩
      obtain rfl := vals sv.1 hb hb'
      exact u c hc)
    refine ⟨w,⟨n,sv.1,gw,?_⟩,?_⟩
    · intro i b hb
      obtain ⟨a,ha,_⟩ := he.2.2 b (sv.2 _ _ hb)
      exact ⟨a,ha,(l _ _).mpr ⟨(sv.1.1.1 i).mpr ⟨_,hb⟩,b,hb,ha⟩⟩
    · rintro y ⟨m,gm,gy,hy⟩
      obtain rfl := graphDomain F sv.1 gm
      have sub := graphSub F gw (g := y) (by
        intro i _ a ga
        obtain ⟨_,b,hb,ha⟩ := (l _ _).mp ga
        obtain ⟨c,hc,gc⟩ := hy i b hb
        rwa [(he.2.2 b (sv.2 _ _ hb)).unique ha hc])
      exact cutEq F gy ⟨gy,fun _ => id⟩ ⟨gw,sub⟩)
  exact ⟨I,G,hi,g,fun v w => (r v w).trans (and_congr_left' (hi v))⟩

private theorem decodeIncl (F : modelsZF W.r) (he : Bijection W D P.δ e)
    {x y : M} (a : Decodes W e v w) (b : Decodes W e x y)
    (sub : setIncl W.r v x) : setIncl W.r w y := by
  obtain ⟨_,gv,gw,rv⟩ := a
  obtain ⟨_,_,_,rx⟩ := b
  apply graphSub F gw
  intro i hi z hz
  obtain ⟨c,hc⟩ := (gv.1.1 i).mp hi
  obtain ⟨d,hd,gd⟩ := rv i c hc
  obtain ⟨a,ha,ga⟩ := rx i c (gvSub sub hc)
  rwa [vals gw hz gd,(he.2.2 c (he.2.1 d c hd)).unique hd ha]

private theorem decodeNode (F : modelsZF W.r) (he : Bijection W D P.δ e)
    (ren : Renamed W e R U) (a : Decodes W e v w)
    (sv : finiteSeq W.r P.δ n v) (nv : node W.r U n s v) :
    finiteSeq W.r D n w ∧ node W.r R n s w := by
  obtain ⟨m,gm,gw,l⟩ := a
  obtain rfl := graphDomain F sv.1 gm
  obtain ⟨p,hp,gp,rp⟩ := nv
  obtain ⟨q,k,hq,gq,gk,rq⟩ := (ren p).mp hp
  obtain rfl := graphDomain F gp gk
  refine ⟨⟨gw,?_⟩,q,hq,gq,?_⟩
  · intro i z hz
    obtain ⟨b,hb⟩ := (sv.1.1.1 i).mp ((gw.1.1 i).mpr ⟨_,hz⟩)
    obtain ⟨a,ha,ga⟩ := l i b hb
    rw [vals gw hz ga]
    exact (he.1.1.1 a).mpr ⟨b,ha⟩
  · intro i hi
    obtain ⟨x,b,c,hx,hb,hc,pc⟩ := rp i hi
    obtain ⟨x',a,b',ga,ha,g⟩ := rq i hi
    have eq := (pairExists W.r F _ _).unique pc (W.pairs x b)
    obtain ⟨rfl,rfl⟩ := W.pair_injective (eq.symm.trans (vals gp hc g))
    obtain ⟨z,hz,gz⟩ := l i b hb
    obtain rfl := (he.2.2 b (sv.2 _ _ hb)).unique ha hz
    exact ⟨x,a,_,hx,gz,ga,W.pairs _ _⟩

open private table reads emptyWord pushGraph from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousFilters
open FirstOrder FirstOrder.Language
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize

private theorem sectionExists (F : modelsZF W.r) {o : M} (ho : leastInductive W.r o)
    (hn : W.r n o) (D R s : M) : ∃ C, sectionAt W.r D R n s C := by
  obtain ⟨I,hi,_⟩ := ((finiteSequences W.r F _ ho D).2 n hn).1
  have d : Reflection.D W.r (fun f : Fin 3 → M => node W.r R (f 0) (f 1) (f 2)) := by
    unfold node
    repeat' first | refine dGraph _ _ | refine graphD _ _ _ _ | refine dKur _ _ _
                  | refine dparam _ _ | refine Reflection.D.mem _ _ _
                  | apply Reflection.D.ex | apply Reflection.D.and | apply Reflection.D.all
                  | apply Reflection.D.imp
  obtain ⟨C,c⟩ := TypeArchive.cutSet F I (P := node W.r R n s)
    (d.sub ![.inr n,.inr s,.inl ()])
  exact ⟨C,fun y => (c y).trans (and_congr_left' (hi y))⟩

local notation "z0" => none
local notation "z1" => some none
local notation "z2" => some (some none)
local notation "z3" => some (some (some none))
local notation "lift2" x:max => some (some x)
local notation "lift4" x:max => some (some (some (some x)))

private theorem transport {S : Set M} {J : M → S} (j : Core.classEmbedding W.r S J)
    {B C a : M} (ha : W.r a (J B).val) (fix : (J n).val = n)
    (rule : ∀ x, W.r x B → ∃ y, W.r y C ∧ graphValue W.r G x y ∧ graphOn W.r y n ∧
      ∀ p q, graphValue W.r G p q → setIncl W.r p x → setIncl W.r q y) :
    ∃ b, W.r b (J C).val ∧ graphValue W.r (J G).val a b ∧ graphOn W.r b n ∧
      ∀ p q, graphValue W.r (J G).val p q → setIncl W.r p a → setIncl W.r q b := by
  let _ : Nonempty S := Nonempty.map J inferInstance
  have down : Absolute.Down W.r S := fun _ _ hz => j.1 hz
  have tr := j.2.2 (Core.ball (0 : Fin 4) (Core.bex (some 1)
    (Core.eval (lift2 2) z1 z0 ⊓ (Core.functionGraph z0 (lift2 3) ⊓
      Core.univ (Core.univ ((Core.eval (lift4 2) z1 z0).imp
        ((Core.ball z1 (Core.mem z0 (some z3))).imp
          (Core.ball z0 (Core.mem z0 (some z2)))))))))) ![B,C,G,n]
  simp only [Core.satisfies,Core.ball,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_imp,memReal,realEval,realGraph,Option.elim,Function.comp_apply] at tr
  let x : S := ⟨a,j.1 ha (J B).property⟩
  obtain ⟨y,hy,g,r,sub⟩ := tr.mp rule x ha
  refine ⟨y.val,hy,(Absolute.valueIff down (J G) x y).mp g,?_,?_⟩
  · rw [← fix]
    exact (Absolute.graphIff down y (J n)).mp r
  · intro p q gp inc z hz
    obtain ⟨mp,mq⟩ := Absolute.valueMem down (f := J G) gp
    exact sub ⟨p,mp⟩ ⟨q,mq⟩ ((Absolute.valueIff down _ _ _).mpr gp)
      (fun t => inc t.val) ⟨z,j.1 hz mq⟩ hz

private theorem pullback (h : assumptions W P A) (he : Bijection W D P.δ e)
    (ren : Renamed W e R U)
    (pr : ∀ x, projects W.r P.ω P.X P.δ U x ↔ projects W.r P.ω P.X D R x)
    (m : modelHomogeneous W.r P.ω P.X P.δ U P.χ) :
    ∃ μ, filterData W.r P.ω P.X D R P.χ μ ∧
      ∀ x, projects W.r P.ω P.X D R x → simultaneous W.r P.ω D μ x := by
  obtain ⟨N,j,f,par,md,lim⟩ := m
  obtain ⟨tab,dom,z,hz,mz,st⟩ := md
  have F := zf h
  have ho := D01_09e1.omega h
  obtain ⟨card,o,oh,lt⟩ := par.2.2.2.2.2.2
  have lo := (realOmegaSet (E := W.r) () (fun _ => o)).mp oh
  have eq := setExt F (fun t => Iff.intro (ho.2 o lo.1 t) (lo.2 P.ω ho.1 t))
  have ord : isOrdSet W.r P.χ := ((sizeRealize W.r (fun _ => P.χ) () ()).2.2.1.mp card).1
  have sm : W.r P.ω P.χ := eq.symm ▸ lt
  have ac := zfc h _ ((memZFC _).mpr (.inl rfl))
  have c : System W.r P.ω P.X P.δ U P.χ N j f z :=
    System.mk F ac ho ord sm tab dom hz mz (by
      intro n hn s hs
      obtain ⟨m,l⟩ := st n hn s hs
      exact ⟨m.2.1,l⟩)
  obtain ⟨I,G,hi,gG,rg⟩ := decoder h he
  obtain ⟨K,hK,_,_,_⟩ := W.pairs G G
  obtain ⟨L,rl⟩ := table F tab hz (emptyWord F ho hz) mz K
  obtain ⟨X,hX,gf⟩ := dom
  let rel (s b : M) := ∃ a Y, graphValue W.r f s a ∧ reads W.r L z s G Y ∧ graphValue W.r Y a b
  have dr : Def₂ W.r rel := by
    intro α i k
    have l : Reflection.D W.r (fun v : Fin 4 → M => ∃ a Y, graphValue W.r f (v 0) a ∧
        reads W.r L (v 1) (v 0) (v 2) Y ∧ graphValue W.r Y a (v 3)) := by
      unfold reads
      repeat' first | refine dgraph _ _ _ | refine graphD _ _ _ _ | refine dKur _ _ _
                    | apply Reflection.D.ex | apply Reflection.D.and
    exact l.sub ![.inl i,.inr z,.inr G,.inl k]
  have iffRel (s) (ws : word W.r P.ω P.X s) (b) :
      rel s b ↔ ∃ a, graphValue W.r f s a ∧ graphValue W.r (j z s G) a b := by
    have r := rl s ws G ((hK G).mpr (.inl rfl))
    constructor
    · rintro ⟨a,Y,ga,ry,gb⟩
      exact ⟨a,ga,(r Y).mp ry ▸ gb⟩
    · rintro ⟨a,ga,gb⟩
      exact ⟨a,_,ga,(r _).mpr rfl,gb⟩
  have image (n) (hn : W.r n P.ω) (s) (hs : finiteSeq W.r P.X n s) :
      ∃ a b C, graphValue W.r f s a ∧ a ∈ N s ∧ graphValue W.r (j z s G) a b ∧
        b ∈ N s ∧ sectionAt W.r D R n s C ∧ W.r b (j z s C) ∧ graphOn W.r b n ∧
        ∀ p q, graphValue W.r (j z s G) p q → setIncl W.r p a → setIncl W.r q b := by
    obtain ⟨_,_,a,B,ga,ma,hB,ha,_⟩ := st n hn s hs
    obtain ⟨⟨J,ej,hj⟩,fix,_⟩ := roots c ⟨n,hn,hs⟩
    obtain ⟨C,hC⟩ := sectionExists F ho hn D R s
    rw [← ej] at ha
    obtain ⟨b,hb,gb,gr,l⟩ := transport (W := W) (G := G) (C := C) hj ha
      ((ej n).trans (fix n (ord.1 _ sm _ hn))) (by
        intro x hx
        obtain ⟨sx,nx⟩ := (hB x).mp hx
        obtain ⟨y,gy⟩ := (gG.1.1 x).mp ((hi x).mpr ⟨n,hn,sx⟩)
        have dy := ((rg _ _).mp gy).2
        have a := decodeNode F he ren dy sx nx
        exact ⟨y,(hC y).mpr a,gy,a.1.1,fun p q gp => decodeIncl F he ((rg _ _).mp gp).2 dy⟩)
    have mb := hj.1 hb (J C).property
    simp only [ej] at gb hb l
    exact ⟨a,b,C,ga,ma,gb,mb,hC,hb,gr,l⟩
  obtain ⟨f',gf',rf⟩ := graphFor F X rel dr (by
    intro s hs
    have ws := (hX s).mp hs
    obtain ⟨n,hn,sn⟩ := ws
    obtain ⟨a,b,_,ga,_,gb,_⟩ := image n hn s sn
    refine ⟨b,(iffRel s ⟨n,hn,sn⟩ b).mpr ⟨a,ga,gb⟩,?_⟩
    intro d rd
    obtain ⟨a',ga',gd⟩ := (iffRel s ⟨n,hn,sn⟩ d).mp rd
    obtain rfl := vals gf ga ga'
    obtain ⟨J,ej,hj⟩ := (roots c ⟨n,hn,sn⟩).1
    rw [← ej] at gb gd
    exact vals (pushGraph hj gG) gd gb)
  have c' : System W.r P.ω P.X D R P.χ N j f' z := by
    refine System.mk F ac ho ord sm tab ⟨X,hX,gf'⟩ hz mz ?_
    intro n hn s hs
    have ws : word W.r P.ω P.X s := ⟨n,hn,hs⟩
    obtain ⟨a,b,C,ga,ma,gb,mb,hC,hb,gr,_⟩ := image n hn s hs
    obtain ⟨ms,ids,a',_,ga',_,_,_,ext⟩ := st n hn s hs
    obtain rfl := vals gf ga ga'
    have bs := (rf s b).mpr ⟨(hX s).mpr ws,(iffRel s ws b).mpr ⟨a,ga,gb⟩⟩
    refine ⟨ms.2.1,ids,b,C,bs,mb,hC,hb,?_⟩
    intro t wt sub
    obtain ⟨emb,fix,l,comm⟩ := ext t wt sub
    refine ⟨emb,fix,?_,comm⟩
    intro d gd
    obtain ⟨k,hk,ht⟩ := wt
    obtain ⟨p,q,_,gp,_,gq,_,_,_,_,inc⟩ := image k hk t ht
    have bt := (rf t q).mpr ⟨(hX t).mpr ⟨k,hk,ht⟩,
      (iffRel t ⟨k,hk,ht⟩ q).mpr ⟨p,gp,gq⟩⟩
    obtain rfl := vals gf' gd bt
    obtain ⟨⟨J,ej,_⟩,_,com⟩ := roots c ws
    have mg : j z s G ∈ N s := ej G ▸ (J G).property
    have tr := (st k hk t ht).1.2.1
    have ev := moveValue ms.2.1 tr emb mg ma mb gb
    rw [com t ⟨k,hk,ht⟩ sub G] at ev
    refine ⟨?_,inc _ _ ev (l p gp).2⟩
    let src : N s := ⟨b,mb⟩
    let idx : N s := ⟨n,(fix n (ord.1 _ sm _ hn)).1⟩
    let _ : Nonempty (N s) := ⟨src⟩
    let _ : Nonempty (N t) := ⟨⟨_,emb.choose _ mb⟩⟩
    have mv := emb.choose_spec (Core.functionGraph (0 : Fin 2) 1) ![src,idx]
    simp only [Core.inside,Core.truth,realGraph] at mv
    have gi := (Absolute.graphIff (E := W.r) (S := N s)
      ms.2.1 src idx).mpr gr
    have out := (Absolute.graphIff (E := W.r) (S := N t) tr
      ⟨_,emb.choose _ mb⟩ ⟨_,emb.choose _ idx.property⟩).mp (mv.mp gi)
    change graphOn W.r (j s t b) (j s t n) at out
    rwa [(fix n (ord.1 _ sm _ hn)).2] at out
  obtain ⟨μ,fd,rule⟩ := buildFilters c'
  exact ⟨μ,fd,fun x hx => allDemands c' rule hx.1 (lim x ((pr x).mpr hx))⟩

theorem internalHomogeneous_conditional
    (coh : InternalPrefixes.Expected.coherent.{u})
    (data : InternalEvenSystem.Expected.data.{u})
    (even : TwoBranches.Expected.internalEven.{u}) : Expected.internalHomogeneous.{u} := by
  intro M _ W P A H T L L₁ R Γ h dh lt ind con D d
  obtain ⟨ex,r⟩ := coded coh data even W P A H T L L₁ R Γ h dh lt ind con D d
  refine ⟨ex,fun e he => ?_⟩
  obtain ⟨U,ren,pr,m,hom⟩ := r e he
  exact ⟨U,ren,pr,m,hom,pullback h he ren pr m⟩

open HomogeneousModels D01_09c5
open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {o Y S μ δ χ θ δp : M}

omit [Nonempty M] in
private theorem oneMem (W : World M) (a : M) : W.r a (W.num 1) ↔ a = W.num 0 :=
  (W.succ 0 a).trans (or_iff_right (W.zero a))

private theorem zeros (F : modelsZF W.r) (n : M) :
    ∃! t, finiteSeq W.r (W.num 1) n t := by
  obtain ⟨t,g,r⟩ := graphFor F n (fun _ x => x = W.num 0)
    (fun _ b => dzero W b) (fun _ _ => ⟨_,rfl,fun _ h => h⟩)
  refine ⟨t,⟨g,fun i x hx => (oneMem W x).mpr ((r i x).mp hx).2⟩,?_⟩
  intro v sv
  exact cutEq F g ⟨sv.1,graphSub F sv.1 fun i hi x hx =>
    (r _ _).mpr ⟨hi,(oneMem W x).mp (sv.2 _ _ hx)⟩⟩ ⟨g,fun _ => id⟩

private def Principal (W : World M) (n U : M) :=
  ∀ B, W.r B U ↔ ∀ t, W.r t B ↔ finiteSeq W.r (W.num 1) n t

private theorem principalFamily (F : modelsZF W.r) (ho : leastInductive W.r o) (Y : M) :
    ∃ μ I, (∀ s, W.r s I ↔ word W.r o Y s) ∧ graphOn W.r μ I ∧
      ∀ n, W.r n o → ∀ s, finiteSeq W.r Y n s → ∀ U, graphValue W.r μ s U → Principal W n U := by
  obtain ⟨I,hI,_⟩ := (finiteSequences W.r F o ho Y).1
  let rel (s U : M) := ∃ n, graphOn W.r s n ∧ Principal W n U
  have d : Def₂ W.r rel := by
    intro α i y
    unfold rel Principal
    repeat' first | refine dGraph _ _ | refine dSeq _ _ _ | refine Reflection.D.mem _ _ _
                  | apply Reflection.D.ex | apply Reflection.D.all | apply Reflection.D.and | apply diff
  obtain ⟨μ,g,r⟩ := graphFor F I rel d (by
    intro s hs
    obtain ⟨n,hn,sn⟩ := (hI s).mp hs
    obtain ⟨B,hB,_⟩ := ((finiteSequences W.r F o ho (W.num 1)).2 n hn).1
    obtain ⟨U,u⟩ := two F B B
    have p : Principal W n U := by
      intro X
      rw [u,or_self]
      exact ⟨fun e => e.symm ▸ hB,fun a => setExt F fun z => (a z).trans (hB z).symm⟩
    refine ⟨U,⟨n,sn.1,p⟩,?_⟩
    rintro V ⟨k,gk,q⟩
    obtain rfl := graphDomain F sn.1 gk
    exact setExt F fun z => (q z).trans (p z).symm)
  refine ⟨μ,I,hI,g,?_⟩
  intro n _ s sn U gu
  obtain ⟨_,k,gk,q⟩ := (r _ _).mp gu
  obtain rfl := graphDomain F sn.1 gk
  exact q

private theorem principalData (F : modelsZF W.r) (ho : leastInductive W.r o)
    (hn : W.r n o) (p : Principal W n U) (η : M) :
    ∃ B, (∀ t, W.r t B ↔ finiteSeq W.r (W.num 1) n t) ∧ W.r B U ∧
      Core.powerUltrafilter W.r B U ∧ Core.kappaComplete W.r η B U := by
  obtain ⟨B,hB,_⟩ := ((finiteSequences W.r F o ho (W.num 1)).2 n hn).1
  have ub := (p B).mpr hB
  have eq (a) (ha : W.r a U) : a = B :=
    setExt F fun t => ((p a).mp ha t).trans (hB t).symm
  obtain ⟨t,ht,ut⟩ := zeros F n
  have tb := (hB t).mpr ht
  refine ⟨B,hB,ub,⟨⟨⟨?_,ub,?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro a ha
    rw [eq a ha]
    exact fun _ => id
  · intro a b ha sb ab
    rw [eq a ha] at ab
    rwa [show b = B from setExt F fun x => ⟨sb x,ab x⟩]
  · intro a b ha hb
    rw [eq a ha,eq b hb]
    exact ⟨B,ub,fun _ => and_self_iff.symm⟩
  · intro a ha
    rw [eq a ha]
    exact ⟨t,tb⟩
  · intro V proper sub
    apply setExt F
    intro a
    refine ⟨fun ha => ?_,sub a⟩
    obtain ⟨z,hz⟩ := proper.2 a ha
    have e := ut z ((hB z).mp (proper.1.1 a ha z hz))
    subst z
    have ea : a = B := setExt F fun x => ⟨proper.1.1 a ha x,fun hx =>
      (ut x ((hB x).mp hx)).symm ▸ hz⟩
    rwa [ea]
  · intro J sub _
    exact ⟨B,ub,fun x => ⟨fun hx => ⟨hx,fun a ha => (eq a (sub _ ha)).symm ▸ hx⟩,And.left⟩⟩

private theorem zipWords (F : modelsZF W.r) {X Z B : M} (prod : isProduct W.r X Z B)
    (x : finiteSeq W.r X n s) (y : finiteSeq W.r Z n t) :
    ∃ q, finiteSeq W.r B n q ∧ ∀ i, W.r i n → ∃ a b, graphValue W.r s i a ∧
      graphValue W.r t i b ∧ graphValue W.r q i (W.pair a b) := by
  let rel (i z : M) := ∃ a b, graphValue W.r s i a ∧ graphValue W.r t i b ∧ z = W.pair a b
  have d : Def₂ W.r rel := by
    intro α i j
    unfold rel
    repeat' first | refine dgraph _ _ _ | refine dpair F _ _ _ | apply Reflection.D.ex
                  | apply Reflection.D.and
  obtain ⟨q,g,l⟩ := graphFor F n rel d (by
    intro i hi
    obtain ⟨a,ha⟩ := (x.1.1.1 i).mp hi
    obtain ⟨b,hb⟩ := (y.1.1.1 i).mp hi
    refine ⟨_,⟨a,b,ha,hb,rfl⟩,?_⟩
    rintro _ ⟨a',b',ha',hb',rfl⟩
    rw [vals x.1 ha' ha,vals y.1 hb' hb])
  refine ⟨q,⟨g,?_⟩,?_⟩
  · intro i z hz
    obtain ⟨_,a,b,ha,hb,rfl⟩ := (l _ _).mp hz
    exact (prod _).mpr ⟨a,x.2 _ _ ha,b,y.2 _ _ hb,W.pairs _ _⟩
  · intro i hi
    obtain ⟨a,ha⟩ := (x.1.1.1 i).mp hi
    obtain ⟨b,hb⟩ := (y.1.1.1 i).mp hi
    exact ⟨a,b,ha,hb,(l _ _).mpr ⟨hi,a,b,ha,hb,rfl⟩⟩

private theorem fullSystem (Z : SetTheory.models W.r Core.ZFC) (ho : leastInductive W.r o)
    (y0 : ∃ a, W.r a Y) (ys : Core.measureCardinality W.r Y o)
    (ord : isOrdSet W.r (W.num 1)) (uc : Core.uncountableInitialOrdinal W.r δp) :
    ∃ S μ, filterSystem W.r o Y (W.num 1) S δp μ ∧
      ∀ x, finiteSeq W.r Y o x → projects W.r o Y (W.num 1) S x := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨B,prod⟩ := (existsProduct W.r F Y (W.num 1)).exists
  obtain ⟨S,hS,_⟩ := (finiteSequences W.r F o ho B).1
  obtain ⟨μ,I,hI,g,r⟩ := principalFamily F ho Y
  have nodes (n) (hn : W.r n o) (s) (hs : finiteSeq W.r Y n s) (t)
      (ht : finiteSeq W.r (W.num 1) n t) : node W.r S n s t := by
    obtain ⟨q,sq,l⟩ := zipWords F prod hs ht
    refine ⟨q,(hS q).mpr ⟨n,hn,sq⟩,sq.1,?_⟩
    intro i hi
    obtain ⟨a,b,ha,hb,v⟩ := l i hi
    exact ⟨a,b,_,ha,hb,v,W.pairs a b⟩
  have tr : tree W.r o Y (W.num 1) S := by
    constructor
    · intro p hp
      obtain ⟨n,hn,sn⟩ := (hS p).mp hp
      refine ⟨n,hn,sn.1,?_⟩
      intro i c hc
      obtain ⟨a,ha,b,hb,t⟩ := (prod c).mp (sn.2 _ _ hc)
      exact ⟨a,b,ha,hb,t⟩
    · intro p hp n gn k hk q cq
      obtain ⟨m,hm,sm⟩ := (hS p).mp hp
      obtain rfl := graphDomain F gn sm.1
      exact (hS q).mpr ⟨k,(omegaOrder _ F _ ho).1 _ hm _ hk,seqCut sm cq⟩
  have cutZero (n) (hn : W.r n o) (x) (hx : finiteSeq W.r (W.num 1) o x) :
      ∃ t, cut W.r x n t ∧ finiteSeq W.r (W.num 1) n t := by
    obtain ⟨t,c,_⟩ := existsCut F hx.1 ((omegaOrder _ F _ ho).1 n hn)
    exact ⟨t,c,seqCut hx c⟩
  obtain ⟨z,sz,_⟩ := zeros F o
  refine ⟨S,μ,⟨⟨Z,ho,y0,.inr ys,ord,tr,uc⟩,⟨⟨I,hI,g⟩,?_⟩,?_⟩,?_⟩
  · intro n hn s hs U gu
    have p := r n hn s hs U gu
    obtain ⟨C,hC,hu,k⟩ := principalData F ho hn p δp
    refine ⟨⟨C,hC,k⟩,⟨C,fun t => (hC t).trans
      ⟨fun ht => ⟨ht,nodes n hn s hs t ht⟩,And.left⟩,hu⟩,?_⟩
    intro i hi a ca V gv X sx
    have io := (omegaOrder _ F _ ho).1 _ hn _ hi
    have pv := r i io a (seqCut hs ca) V gv
    constructor
    · intro xv
      refine ⟨C,hu,fun v => (hC v).trans ⟨fun sv => ⟨sv,?_⟩,And.left⟩⟩
      obtain ⟨t,ct,_⟩ := existsCut F sv.1 (((omegaOrder _ F _ ho).2 n hn).1 i hi)
      exact ⟨t,ct,((pv X).mp xv t).mpr (seqCut sv ct)⟩
    · rintro ⟨L,hl,l⟩
      obtain ⟨v,hv,_⟩ := zeros F n
      obtain ⟨t,ct,xt⟩ := ((l v).mp (((p L).mp hl v).mpr hv)).2
      refine (pv X).mpr fun u => ⟨sx u,fun su => ?_⟩
      rwa [(zeros F i).unique su (seqCut hv ct)]
  · intro x _ Z' _ req
    refine ⟨z,sz,?_⟩
    intro n hn
    obtain ⟨s,U,C,cs,gu,gc,hc⟩ := req n hn
    obtain ⟨t,ct,st⟩ := cutZero n hn z sz
    have ws := (hI s).mp ((g.1.1 _).mpr ⟨_,gu⟩)
    obtain ⟨k,_,sk⟩ := ws
    obtain rfl := graphDomain F cs.1 sk.1
    exact ⟨C,t,gc,ct,(((r n hn s sk U gu) C).mp hc t).mpr st⟩
  · intro x hx
    refine ⟨hx,z,sz,?_⟩
    intro n hn
    obtain ⟨s,cs,_⟩ := existsCut F hx.1 ((omegaOrder _ F _ ho).1 n hn)
    obtain ⟨t,ct,st⟩ := cutZero n hn z sz
    exact ⟨s,t,cs,ct,nodes n hn s (seqCut hx cs) t st⟩

private theorem sizesOfAlphabet (F : modelsZF W.r) (io : isInitial W.r o)
    (prod : isProduct W.r (W.num 1) o Y) (oo : isOrdSet W.r (W.num 1)) :
    Core.measureCardinality W.r (W.num 1) (W.num 1) ∧ Core.measureCardinality W.r Y o := by
  constructor
  · apply (sizeRealize W.r (fun _ : Bool => W.num 1) false true).2.1.mpr
    refine ⟨oo,?_,?_⟩
    · obtain ⟨g,hg,r⟩ := graphFor F (W.num 1) Eq (fun i j => deq _ i j)
        (fun i _ => ⟨i,rfl,fun _ e => e.symm⟩)
      refine ⟨g,hg,fun y => ⟨fun hy => ⟨_,(r y y).mpr ⟨hy,rfl⟩⟩,?_⟩,
        fun x y z a b => ((r x z).mp a).2.trans ((r y z).mp b).2.symm⟩
      rintro ⟨x,hx⟩
      obtain ⟨hy,rfl⟩ := (r x y).mp hx
      exact hy
    · rintro a ha ⟨g,hg,r,_⟩
      obtain rfl := (oneMem W a).mp ha
      obtain ⟨y,hy⟩ := (hg.1.1 _).mp ((oneMem W _).mpr rfl)
      exact W.zero y ((r y).mpr ⟨_,hy⟩)
  · let rel (x y : M) := x = W.pair (W.num 0) y
    have d : Def₂ W.r rel := by
      intro α i j
      exact (dpair F (0 : Fin 3) 1 2).sub ![.inr (W.num 0),.inl j,.inl i]
    have read (x) (hx : W.r x Y) : ∃ y, W.r y o ∧ rel x y := by
      obtain ⟨z,hz,y,hy,p⟩ := (prod x).mp hx
      obtain rfl := (oneMem W z).mp hz
      exact ⟨y,hy,(pairExists W.r F _ _).unique p (W.pairs _ _)⟩
    obtain ⟨g,hg,r⟩ := graphFor F Y rel d (by
      intro x hx
      obtain ⟨y,_,p⟩ := read x hx
      exact ⟨y,p,fun z q => (W.pair_injective (q.symm.trans p)).2⟩)
    have sy : sameSize W.r Y o := by
      refine ⟨g,hg,fun y => ⟨fun hy => ⟨_,(r _ _).mpr
        ⟨(prod _).mpr ⟨_,(oneMem W _).mpr rfl,y,hy,W.pairs _ _⟩,rfl⟩⟩,?_⟩,
        fun x y z a b => ((r x z).mp a).2.trans ((r y z).mp b).2.symm⟩
      rintro ⟨x,hx⟩
      obtain ⟨h,p⟩ := (r x y).mp hx
      obtain ⟨z,hz,q⟩ := read x h
      rwa [(W.pair_injective (p.symm.trans q)).2]
    obtain ⟨a,b⟩ := sizeInjections F sy
    have back := cantorBernstein W.r F o Y b a
    exact (sizeRealize W.r (fun i : Bool => if i then o else Y) false true).2.1.mpr
      ⟨io.1,sy,fun t ht s => io.2 t ht (sizeTrans F back s)⟩

private theorem trivialInput (Z : SetTheory.models W.r Core.ZFC) (wd : Woodin.IsWoodin W.r δ) :
    ∃ (P : Data M) (A x : M), P.δ = δ ∧ assumptions W P A ∧
      finiteSeq W.r P.X P.ω x ∧ ¬ inB W P A x := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨o,ho,od⟩ := wd.2.1
  have io := omegaInitial F (Z _ (.inl rfl)) ho
  obtain ⟨χ,hχ,_⟩ := hartogsSuccessor W.r F o io
  obtain ⟨δp,hp,_⟩ := hartogsSuccessor W.r F δ wd.1
  obtain ⟨idelta,meas⟩ := D01_09c1.woodinSize W.r Z δ wd
  obtain ⟨κ,ok,kd,mk⟩ := meas o od
  have ik := (sizeRealize W.r (fun _ => κ) () ()).2.2.1.mp mk.1.1
  have cd : W.r χ δ := by
    rcases (ordinalComparison W.r F χ κ hχ.2.1.1 ik.1).1 with lt|eq|gt
    · exact wd.1.1.1 κ kd χ lt
    · exact eq.symm ▸ kd
    · exact (hχ.2.2.2 κ gt ⟨ik,ok⟩).elim
  have dom := (TypeArchive.inaccDomain F idelta (numNat F 0)).1
  obtain ⟨θ,ot,sct,ct⟩ := nextOrd F (asOrd.mpr hχ.2.1.1)
  have td := belowLimit F sct ot dom cd
  have oc := hχ.2.2.1
  have ow := (realOmegaSet (E := W.r) () (fun _ => o)).mpr ho
  have uc : Core.uncountableInitialOrdinal W.r χ :=
    ⟨(sizeRealize _ (fun _ => χ) () ()).2.2.1.mpr hχ.2.1,o,ow,oc⟩
  have up : Core.uncountableInitialOrdinal W.r δp :=
    ⟨(sizeRealize _ (fun _ => δp) () ()).2.2.1.mpr hp.2.1,o,ow,hp.2.1.1.1 _ hp.2.2.1 _ od⟩
  have zo : W.r (W.num 0) o := by
    obtain ⟨z,hz,h⟩ := ho.1.1
    rwa [← setExt F (a := z) (b := W.num 0) fun t => iff_of_false (h t) (W.zero t)]
  have eo : W.r (W.num 1) o := by
    obtain ⟨a,ha,s⟩ := ho.1.2 _ zo
    rwa [← succEq F s (W.succ 0)]
  have o1 := ordMember io.1 eo
  have xV : inV W (W.num 1) o := by
    apply buildV F (asOrd.mpr io.1) eo
    intro y hy
    rw [(oneMem W y).mp hy]
    exact buildV F (asOrd.mpr o1) ((oneMem W _).mpr rfl) (fun y hy => (W.zero y hy).elim)
  obtain ⟨Y,prod⟩ := (existsProduct W.r F (W.num 1) o).exists
  obtain ⟨xsize,ysize⟩ := sizesOfAlphabet F io prod o1
  obtain ⟨S,μ,fs,full⟩ := fullSystem Z ho
    ⟨_,(prod _).mpr ⟨_,(oneMem W _).mpr rfl,_,zo,W.pairs _ _⟩⟩ ysize o1 up
  let Q : Data M := ⟨o,δ,W.num 1,Y,W.num 1,δp,S,μ,χ,θ⟩
  obtain ⟨Xs,hX,_⟩ := (existsMaps W.r F o (W.num 1))
  obtain ⟨Os,hO,_⟩ := (existsMaps W.r F o o)
  obtain ⟨A,hA,_⟩ := existsProduct W.r F Xs Os
  have all (x y) (sx : finiteSeq W.r (W.num 1) o x) (sy : finiteSeq W.r o o y) :
      projected W Q x y := by
    obtain ⟨q,sq,l⟩ := zipWords F prod sx sy
    exact ⟨q,⟨sx,sy,sq,l⟩,full q sq⟩
  have maps (Y B : M) (b : isMaps W.r o Y B) (s) : W.r s B ↔ finiteSeq W.r Y o s := by
    rw [b]
    refine ⟨fun ⟨g,hg⟩ => ⟨g,?_⟩,fun a => ⟨a.1,?_⟩⟩
    · rintro i y ⟨p,hp,k⟩
      obtain ⟨i',_,y',hy',k'⟩ := hg p hp
      obtain ⟨rfl,rfl⟩ := (pairEquality W.r F _ _ _ _ _ _ k k').mp rfl
      exact hy'
    · intro p hp
      obtain ⟨i,hi,y,k⟩ := a.1.2 p hp
      exact ⟨i,hi,y,a.2 i y ⟨p,hp,k⟩,k⟩
  have pres : presents W Q A := by
    intro z
    rw [hA]
    constructor
    · rintro ⟨x,hx,y,hy,k⟩
      exact ⟨x,y,(pairExists W.r F _ _).unique k (W.pairs x y),
        all x y ((maps _ _ hX x).mp hx) ((maps _ _ hO y).mp hy)⟩
    · rintro ⟨x,y,rfl,q,sy,_⟩
      exact ⟨x,(maps _ _ hX x).mpr sy.1,y,(maps _ _ hO y).mpr sy.2.1,W.pairs x y⟩
  obtain ⟨x,sx,_⟩ := zeros F o
  have sy : finiteSeq W.r o o x := ⟨sx.1,fun i y hy => io.1.1 _ eo y (sx.2 i y hy)⟩
  have ot' := (asOrd.mp ot).1 _ ct _ oc
  refine ⟨Q,A,x,rfl,⟨wd,?_,⟨_,(oneMem W _).mpr rfl⟩,.inl ⟨_,eo,xsize⟩,?_,
    hp.2.2.1,fun c dc cp ic => hp.2.2.2 c cp ⟨ic,dc⟩,fs,pres,uc,cd,ot,td,ct,
    ⟨_,(asOrd.mp ot).1 _ ot' _ eo,xsize⟩,o,ot',xV,?_⟩,sx,fun b =>
      b.2 x sy ((pres _).mpr ⟨x,x,rfl,all _ _ sx sy⟩)⟩
  · exact inVMono F dom.1 od xV
  · intro z
    rw [prod]
    constructor
    · rintro ⟨a,ha,b,hb,p⟩
      exact ⟨a,b,ha,hb,(pairExists W.r F _ _).unique p (W.pairs a b)⟩
    · rintro ⟨a,b,ha,hb,rfl⟩
      exact ⟨a,ha,b,hb,W.pairs _ _⟩
  · intro i hi
    obtain ⟨j,hj,s⟩ := ho.1.2 i hi
    exact ⟨j,(s _).mpr (.inr rfl),hj⟩

open InternalJoin InternalOddRound
private theorem separateLines {B T f y : M} (h : assumptions W P A)
    (ev : Even W P B) (od : Odd W P T B f y) : False := by
  have F := zf h
  have zeroOne := (oneMem W _).mpr rfl
  have oneTwo := (W.succ 1 _).mpr (.inr rfl)
  have zeroTwo := (W.succ 1 _).mpr (.inl zeroOne)
  have ne : W.num 0 ≠ W.num 1 := W.num_injective.ne (by decide)
  let rel (i a : M) := (i = W.num 0 ∧ a = W.num 0) ∨ (i = W.num 1 ∧ a = W.num 2)
  have dr : Def₂ W.r rel := by
    intro α i a
    unfold rel
    exact dor ((dzero W i).and (dzero W a)) ((teq i (tconst _)).and (teq a (tconst _)))
  obtain ⟨g,hg,r⟩ := graphFor F (W.num 2) rel dr (by
    intro i hi
    rcases (W.succ 1 i).mp hi with h0|h1
    · rw [(oneMem W _).mp h0]
      exact ⟨_,.inl ⟨rfl,rfl⟩,fun _ h => (h.resolve_right fun k => ne k.1).2⟩
    · rw [h1]
      exact ⟨_,.inr ⟨rfl,rfl⟩,fun _ h => (h.resolve_left fun k => ne k.1.symm).2⟩)
  have gz := (r _ _).mpr ⟨zeroTwo,.inl ⟨rfl,rfl⟩⟩
  have go := (r _ _).mpr ⟨oneTwo,.inr ⟨rfl,rfl⟩⟩
  have tw : Twice W (W.num 1) (W.num 2) := by
    refine ⟨_,g,W.succ 1,hg,gz,go,?_⟩
    intro i hi
    rw [(oneMem W i).mp hi]
    exact ⟨_,_,_,_,W.succ 0,gz,W.succ 0,W.succ 1,go⟩
  have b := (ev _).mpr (.inr ⟨_,succNat h (zeroNat h) (W.succ 0),tw⟩)
  rcases (od.range _).mp b with e|⟨i,n,a,gi,⟨d,l,_,gl,lz,ln,step⟩,a2⟩
  · exact W.num_injective.ne (by decide : 2 ≠ 0) e
  have a1 := succPred F (k := 1) a2
  subst a
  have hn := od.indices.2 _ _ gi
  rcases ((omegaOrder _ F _ (D01_09e1.omega h)).2 n hn).2.2.1 with emp|⟨k,_,kn⟩
  · have e : n = W.num 0 := setExt F fun x => iff_of_false (emp x) (W.zero x)
    subst n
    exact ne (vals gl lz ln)
  · obtain ⟨k',x,u,z,kk,_,xu,uz,v⟩ := step k ((kn _).mpr (.inr rfl))
    obtain rfl := succEq F kn kk
    obtain rfl := vals gl v ln
    have eu := succPred F (k := 0) uz
    subst u
    exact W.zero x ((xu _).mpr (.inr rfl))

private theorem joinedExample (coh : InternalPrefixes.Expected.coherent.{u})
    (join : InternalJoin.Expected.join.{u})
    (Z : SetTheory.models W.r Core.ZFC) (wd : Woodin.IsWoodin W.r δ) :
    ∃ (P : Data M) (A : M) (H : {C // Hierarchy W C}) (T L L₁ R Γ F : M)
      (N : M → Set M) (j : M → M → M → M) (D x t B : M),
      assumptions W P A ∧ Defined W H ∧ listing W P T ∧ indiscernibles W P H L L₁ ∧
      construction W P H T L L₁ R Γ ∧ InternalPrefixes.Family W P T L R Γ F N j ∧
      (∀ a, W.r a D ↔ inV W a P.δ) ∧ finiteSeq W.r P.X P.ω x ∧
      Joined W P T F x t B N j ∧ ¬ TwoBranches.Outcome W P A T D R x B B := by
  obtain ⟨P,A,x,_,h,sx,nb⟩ := trivialInput Z wd
  obtain ⟨H,T,L,L₁,R,Γ,dh,lt,ind,con⟩ := ResponseTree.existsTree W P A h
  obtain ⟨F,N,j,fam⟩ := coh W P A H T L L₁ R Γ h dh lt ind con
  obtain ⟨t,B,jn⟩ := join W P A H T L L₁ R Γ h dh lt ind con F N j fam x sx
  obtain ⟨D,d,_⟩ := id con
  refine ⟨P,A,H,T,L,L₁,R,Γ,F,N,j,D,x,t,B,h,dh,lt,ind,con,fam,d,sx,jn,?_⟩
  rintro (⟨_,_,pr⟩|⟨f,y,odd,_⟩)
  · exact nb (D01_09e2.sound W P A H T L L₁ R Γ h dh lt ind con D d x pr)
  · exact separateLines h jn.even odd

theorem internalExample_conditional
    (coh : InternalPrefixes.Expected.coherent.{u})
    (join : InternalJoin.Expected.join.{u})
    (dich : TwoBranches.Expected.internalDichotomy.{u})
    (cofinal : InternalBranch.Expected.cofinal.{u}) : Expected.internalExample.{u} := by
  intro M _ E Z δ wd
  obtain ⟨W,rfl⟩ := D01_09c3.worldOf (r := E) (fun _ h => Z _ (.inr h))
  obtain ⟨P,A,H,T,L,L₁,R,Γ,F,N,j,D,x,t,B,h,dh,lt,ind,con,fam,d,sx,jn,no⟩ :=
    joinedExample coh join Z wd
  have ho := D01_09e1.omega h
  have bad : Bad W.r P.ω t B := by
    by_contra good
    exact no (dich W P A H T L L₁ R Γ h dh lt ind con F N j fam D d x sx t B jn B jn.cofinal good)
  obtain ⟨C,hC,wf⟩ := cofinal W.r Z P.ω ho t jn.nice
  exact ⟨P.ω,t,B,C,ho,jn.nice,InternalStages.stages W.r Z P.ω ho t P.ω (.inr rfl) jn.nice,
    jn.cofinal,bad,hC,wf,fun eq => wf (eq ▸ bad)⟩

open private universeZFC from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

theorem externalExample_conditional.{v}
    (coh : InternalPrefixes.Expected.coherent.{v+1})
    (join : InternalJoin.Expected.join.{v+1})
    (standard : TwoBranches.Expected.standard.{v}) : Expected.externalExample.{v} := by
  intro δ wd
  have Z := universeZFC.{v}
  obtain ⟨W,eq⟩ := D01_09c3.worldOf (r := D01_09b1.V.{v}.r) (fun _ h => Z _ (.inr h))
  have zw : SetTheory.models W.r Core.ZFC := by rw [eq]; exact Z
  have ww : Woodin.IsWoodin W.r δ := by rw [eq]; exact wd
  obtain ⟨P,A,H,T,L,L₁,R,Γ,F,N,j,D,x,t,B,h,dh,lt,ind,con,fam,d,sx,jn,no⟩ :=
    joinedExample coh join zw ww
  obtain ⟨_,_,U,nice,marked,root,_,⟨p,hp⟩,⟨q,lq,wq⟩,branch⟩ :=
    standard W eq P A H T L L₁ R Γ h dh lt ind con F N j fam D d x sx t B jn
  obtain ⟨lp,C,hc,_,_,out⟩ := branch p
  have cb : C = B := setExt (zf h) fun i => (hc i).trans (hp i).symm
  subst C
  have bad : ¬ WellFounded (PadCompression.diagram p lp).edge := fun wf => no (out wf)
  refine ⟨U,nice,marked,root,fun n =>
    (D01_09b1.ambient U nice marked root n (fun _ _ => trivial)).2.1.1,p,q,lp,lq,bad,wq,?_⟩
  rintro rfl
  exact bad wq

end PC2D1.FND06.D01_09e4

universe v8_closure_0c242d457b0db130_u0
theorem _root_.«PC2D1».«FND06».«D01_09e4».«externalExample» : _root_.«PC2D1».«FND06».«D01_09e4».«Expected».«externalExample».{v8_closure_0c242d457b0db130_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09e4».«externalExample_conditional».{v8_closure_0c242d457b0db130_u0} (@_root_.«PC2D1».«FND06».«InternalPrefixes».«coherent».{(v8_closure_0c242d457b0db130_u0 + 1)}) (@_root_.«PC2D1».«FND06».«InternalJoin».«join».{(v8_closure_0c242d457b0db130_u0 + 1)}) (@_root_.«PC2D1».«FND06».«TwoBranches».«standard».{v8_closure_0c242d457b0db130_u0})
theorem _root_.«PC2D1».«FND06».«D01_09e4».«internalExample» : _root_.«PC2D1».«FND06».«D01_09e4».«Expected».«internalExample».{v8_closure_0c242d457b0db130_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09e4».«internalExample_conditional».{v8_closure_0c242d457b0db130_u0} (@_root_.«PC2D1».«FND06».«InternalPrefixes».«coherent».{v8_closure_0c242d457b0db130_u0}) (@_root_.«PC2D1».«FND06».«InternalJoin».«join».{v8_closure_0c242d457b0db130_u0}) (@_root_.«PC2D1».«FND06».«TwoBranches».«internalDichotomy».{v8_closure_0c242d457b0db130_u0}) (@_root_.«PC2D1».«FND06».«InternalBranch».«cofinal».{v8_closure_0c242d457b0db130_u0})
theorem _root_.«PC2D1».«FND06».«D01_09e4».«internalHomogeneous» : _root_.«PC2D1».«FND06».«D01_09e4».«Expected».«internalHomogeneous».{v8_closure_0c242d457b0db130_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09e4».«internalHomogeneous_conditional».{v8_closure_0c242d457b0db130_u0} (@_root_.«PC2D1».«FND06».«InternalPrefixes».«coherent».{v8_closure_0c242d457b0db130_u0}) (@_root_.«PC2D1».«FND06».«InternalEvenSystem».«data».{v8_closure_0c242d457b0db130_u0}) (@_root_.«PC2D1».«FND06».«TwoBranches».«internalEven».{v8_closure_0c242d457b0db130_u0})
theorem _root_.«PC2D1».«FND06».«D01_09e4».«internalProjection» : _root_.«PC2D1».«FND06».«D01_09e4».«Expected».«internalProjection».{v8_closure_0c242d457b0db130_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09e4».«internalProjection_conditional».{v8_closure_0c242d457b0db130_u0} (@_root_.«PC2D1».«FND06».«InternalPrefixes».«coherent».{v8_closure_0c242d457b0db130_u0}) (@_root_.«PC2D1».«FND06».«TwoBranches».«internalEven».{v8_closure_0c242d457b0db130_u0})
