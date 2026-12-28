import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.StoneSpace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.StoneConverse
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (existClause univClause)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology
open JointFoundations.FND07.Stone
open private memReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace JointFoundations.FND07
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {B z o m j n S h D T : M}

-- The induction ranges over internal natural numbers, even for nonstandard models.
private theorem finiteCoverUnion (H : modelsZF E) {A L Z : M}
    (empty : E Z D) (hz : voidSet E Z)
    (join : ∀ U V, E U D → E V D → ∃ W, E W D ∧ ∀ x, E x W ↔ E x U ∨ E x V)
    (sub : incl E L D) (inside : ∀ U, E U L → incl E U A)
    (fin : isFinite E L) (cov : covers E A L) : E A D := by
  obtain ⟨ω,hw,N,hn,p,g,r⟩ := fin
  let Q := fun k => ∃ U, E U D ∧ incl E U A ∧
    ∀ q, E q k → ∀ V, graphValue E p q V → incl E V U
  have all : Q N := by
    apply indBy H hw Q (k := 3)
      (bex (some 0) (subset none (some (some 1)) ⊓
        ball (some none) (univ ((eval (some (some (some (some 2)))) (some none) none).imp
          (subset none (some (some none))))))) ![D,A,p] _ _ _ N hn
    · let _ := interpret E
      intro k
      simp only [satisfies,Q,bex,subset,ball,existClause,univClause,Formula.realize_inf,
        Formula.realize_imp,memReal,realEval,Option.elim,incl]
      rfl
    · intro k hk
      exact ⟨Z,empty,fun x hx => (hz x hx).elim,fun q hq => (hk q hq).elim⟩
    · rintro k b _ next ⟨U,ud,ua,old⟩
      by_cases e : E k N
      · obtain ⟨V,kv,uniq⟩ := g.1.2 k e
        have vl := (r V).mpr ⟨k,kv⟩
        obtain ⟨W,wd,w⟩ := join U V ud (sub V vl)
        refine ⟨W,wd,fun x hx => ((w x).mp hx).elim (ua x) (inside V vl x),?_⟩
        intro q hq Y qy x xy
        apply (w x).mpr
        rcases (next q).mp hq with prev|rfl
        · exact .inl (old q prev Y qy x xy)
        · exact .inr (uniq Y qy ▸ xy)
      · refine ⟨U,ud,ua,fun q hq Y qy => ?_⟩
        rcases (next q).mp hq with prev|rfl
        · exact old q prev Y qy
        · exact (e ((g.1.1 q).mpr ⟨Y,qy⟩)).elim
  obtain ⟨U,ud,ua,upper⟩ := all
  have eq : A = U := by
    apply extSet H
    intro x
    refine ⟨fun hx => ?_,ua x⟩
    obtain ⟨V,vl,xv⟩ := cov x hx
    obtain ⟨q,qv⟩ := (r V).mp vl
    exact upper q ((g.1.1 q).mpr ⟨V,qv⟩) V qv x xv
  exact eq.symm ▸ ud

private theorem hatsReflect (H : modelsZF E) (bp : booleanPrimeIdealPrinciple E)
    (A : isBooleanAlgebra E B z o m j n) (sp : spectrum E B z o m S)
    (hat : hats E B S h) {a b U : M} (au : graphValue E h a U)
    (bu : graphValue E h b U) : boolLE E m a b := by
  obtain ⟨ha,u⟩ := (hat.2 a U).mp au
  obtain ⟨hb,v⟩ := (hat.2 b U).mp bu
  by_contra bad
  obtain ⟨Y,l,r,i,s,c,two⟩ := existsTwoBoolean E H
  obtain ⟨f,map,fa,fb⟩ := booleanSeparation E H bp B z o m j n A a b ha hb bad Y l r i s c two
  obtain ⟨F,⟨uf,_,truth⟩,_⟩ :=
    (ultrafilterCorrespondence E H B z o m j n A Y l r i s c two).2 f map
  have fu := (u F).mpr ⟨(sp F).mpr uf,(truth a).mpr fa⟩
  have br := (truth b).mp (((v F).mp fu).2)
  exact two.1.1 ((map.1.1.1.2 b hb).unique fb br)

private theorem hatsJoin (H : modelsZF E) (A : isBooleanAlgebra E B z o m j n)
    (sp : spectrum E B z o m S) (hat : hats E B S h)
    {a b c U V W : M} (abc : boolBinaryValue E j a b c)
    (au : graphValue E h a U) (bv : graphValue E h b V) (cw : graphValue E h c W) :
    ∀ F, E F W ↔ E F U ∨ E F V := by
  obtain ⟨ha,u⟩ := (hat.2 a U).mp au
  obtain ⟨hb,v⟩ := (hat.2 b V).mp bv
  obtain ⟨hc,w⟩ := (hat.2 c W).mp cw
  obtain ⟨_,_,_,_,bounds,_,_,_,lub⟩ := A.1.1
  obtain ⟨ac,bc⟩ := (lub a b c ha hb abc c hc).mp (bounds c hc).1
  intro F
  rw [w,u,v]
  constructor
  · rintro ⟨fs,cf⟩
    have uf := (sp F).mp fs
    have prime := (ultrafilterCriteria E H B z o m j n A F uf.1).1.mp uf
    exact (prime.2 a b c ha hb abc cf).imp (fun af => ⟨fs,af⟩) (fun bf => ⟨fs,bf⟩)
  · rintro (⟨fs,af⟩|⟨fs,bf⟩)
    · exact ⟨fs,((sp F).mp fs).1.1.2.2.1 a c af hc ac⟩
    · exact ⟨fs,((sp F).mp fs).1.1.2.2.1 b c bf hc bc⟩

theorem stoneRepresentation : Specs.JointFoundations.FND07.stoneRepresentation_type.{w} := by
  intro M _ E H bp B z o m j n A
  obtain ⟨S,h,D,sp,hat,d⟩ := spectrumExists E H B z o m
  obtain ⟨top,⟨Z,zv,hz⟩,meet,neg,T,un,base,cl⟩ :=
    basisTopology E H B z o m j n A S h D sp hat d
  have st := (spectrumStone E H bp B z o m j n A S h D T sp hat d un).1
  obtain ⟨C,e,i,s,c,ca⟩ := clopenExists E H S T base.1
  have ran {a U : M} (v : graphValue E h a U) : E U C :=
    (ca.1 U).mpr (cl U ((d U).mpr ⟨a,v⟩))
  have ze : Z = e := extSet H fun x => iff_of_false (hz x) (ca.2.1 x)
  refine ⟨S,h,D,T,C,e,i,s,c,sp,hat,d,un,st,base,cl,ca,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,inf,sup,compl⟩ := ca
    refine ⟨⟨hat.1,fun _ _ _ v => ran v,ze ▸ zv,top,?_,?_⟩,?_⟩
    · intro a b t U V W _ _ ab au bv tw
      exact (inf U V W (ran au) (ran bv)).mpr (meet a b t U V W ab au bv tw)
    · intro a b t U V W _ _ ab au bv tw
      exact (sup U V W (ran au) (ran bv)).mpr (hatsJoin H A sp hat ab au bv tw)
    · intro a b U V _ ab au bv
      exact (compl U V (ran au)).mpr (neg a b U V ab au bv)
  · intro a b U ha hb au bu
    exact A.1.1.2.2.2.2.2.1 a b ha hb (hatsReflect H bp A sp hat au bu)
      (hatsReflect H bp A sp hat bu au)
  · intro U uc
    obtain ⟨ut,closed⟩ := (ca.1 U).mp uc
    obtain ⟨K,kd,k⟩ := (un U).mp ut
    obtain ⟨R,tr,_⟩ := (traceTopology E H S T U base.1 closed.1).1
    have compact := compactClosed E H S T U R st.1 closed tr
    obtain ⟨L,lk,fin,cov⟩ := (compactAmbient E H S T U R tr).mp compact K
      (fun V vk => base.2.1 V (kd V vk)) (fun x xu => (k x).mp xu)
    have join : ∀ V W, E V D → E W D → ∃ Y, E Y D ∧ ∀ x, E x Y ↔ E x V ∨ E x W := by
      intro V W vd wd
      obtain ⟨a,av⟩ := (d V).mp vd
      obtain ⟨b,bw⟩ := (d W).mp wd
      obtain ⟨t,ht⟩ := BooleanProof.binary H A.1.1.2.2.2.1
        ⟨a,((hat.2 a V).mp av).1⟩ ⟨b,((hat.2 b W).mp bw).1⟩
      obtain ⟨Y,ty,_⟩ := hat.1.1.2 _ t.property
      exact ⟨Y,(d Y).mpr ⟨_,ty⟩,hatsJoin H A sp hat ((ht _).mpr rfl) av bw ty⟩
    have ud := finiteCoverUnion H ((d Z).mpr ⟨z,zv⟩) hz join
      (fun V vl => kd V (lk V vl)) (fun V vl x xv => (k x).mpr ⟨V,lk V vl,xv⟩) fin cov
    obtain ⟨a,au⟩ := (d U).mp ud
    exact ⟨a,((hat.2 a U).mp au).1,au⟩
  · intro eq
    have emp : voidSet E S := by
      intro F fs
      have pf := ((sp F).mp fs).1
      exact pf.2 (eq.symm ▸ pf.1.2.1)
    refine ⟨emp,fun U => ⟨fun uc => ?_,?_⟩⟩
    · exact extSet H fun x => iff_of_false
        (fun xu => emp x (((ca.1 U).mp uc).2.1 x xu)) (ca.2.1 x)
    · rintro rfl
      exact ca.2.2.1.1.1.1

theorem representationImpliesBPI :
    Specs.JointFoundations.FND07.representationImpliesBPI_type.{w} := stoneConverse

end JointFoundations.FND07
