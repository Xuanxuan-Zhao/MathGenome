import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomDefinability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
import Batteries.Tactic.OpenPrivate

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Core.Recursion Core.Truth JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
open PC2D1.FND06.GroundCodes.Coin
namespace PC2D1.FND06.BorelForcing
open Quotient
open private stepFormula env stepReal trueF trueReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
open private packF packReal universeZFC zfc from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {U W : Set ZFSet.{u}}

private theorem evalInZF [Nonempty U] (Z : modelsZF (rel U)) (o x : U) (c : Code U)
    (wf : minimalProperty (rel U) c.nodes c.edges) :
    ∃ f, Assignment (rel U) o c x f := by
  have tot : totalRule (rel U) stepFormula (env o c x) c.nodes c.edges := by
    intro i _ b _ g _
    simp only [stepReal, GroundCodes.Step]
    by_cases h : Hit (rel U) o c x i g ↔ ¬ rel U i c.neg <;> simp [h]
  obtain ⟨f,hf,_⟩ := (closureAndSetRecursion _ Z).2 stepFormula (env o c x) _ _ wf tot
  exact ⟨f,hf.2.1,fun i hi => by simpa only [stepReal] using hf.2.2 i hi⟩

private theorem transfer [Nonempty U] (Z : modelsZF (rel U)) (d : Down Vmem U)
    (o x : U) (c : Code U) (v : Valid Vmem o.val (liftCode c))
    (ho : leastInductive Vmem o.val) :
    Holds (rel U) o c x ↔ Holds Vmem o.val (liftCode c) x.val := by
  have wf : minimalProperty (rel U) c.nodes c.edges := by
    rintro A subA ⟨i,hi⟩
    obtain ⟨j,hj,m⟩ := v.2.2 A.val ((inclIff d A c.nodes).mp subA) ⟨i.val,hi⟩
    let b : U := ⟨j,d _ _ hj A.property⟩
    exact ⟨b,hj,fun t ht e => m t.val ht ((valueIff d c.edges t b).mp e)⟩
  obtain ⟨g,hg⟩ := evalInZF Z o x c wf
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,assignmentUp d hf,(valueIff d f c.root o).mp e⟩
  rintro ⟨f,hf,e⟩
  have eq := (GroundCodes.recursion _ universeZFC _ ho _ v x.val).unique
    (assignmentUp d (o := o) (c := c) (x := x) (f := g) hg) hf
  exact ⟨g,hg,(valueIff d g c.root o).mpr (eq.symm ▸ e)⟩

local notation "v0" => none
local notation "v1" => some v0
local notation "v2" => some v1
local notation "v3" => some v2
local notation "v4" => some v3
local notation "v5" => some v4
local notation "↑₆" i:max => some (some (some (some (some (some i)))))
local notation "↑₃" i:max => some (some (some i))

private def packedTruth {α : Type} (o x z : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    (packF v5 v4 v3 v2 v1 v0 (↑₆ z) ⊓
      trueF (↑₆ o) v5 v4 v3 v2 v1 v0 v3 (↑₆ x)))))))

private theorem packedReal [Nonempty U] (Z : modelsZF (rel U)) {α : Type}
    (v : α → U) (o x z : α) :
    Core.satisfies (rel U) (packedTruth o x z) v ↔
      ∃ c, Pack (rel U) c (v z) ∧ Holds (rel U) (v o) c (v x) := by
  simp only [packedTruth,sat_ex,sat_inf,packReal,trueReal Z,Option.elim]
  constructor
  · rintro ⟨N,R,r,C,I,D,k,t⟩
    exact ⟨_,k,t⟩
  rintro ⟨⟨N,R,r,C,I,D⟩,k,t⟩
  exact ⟨N,R,r,C,I,D,k,t⟩

private theorem separate [Nonempty U] (Z : modelsZF (rel U)) (P Q f o x : U) :
    ∃ F, ∀ p, rel U p F ↔ rel U p P ∧ ∃ b z, graphValue (rel U) Q b p ∧
      graphValue (rel U) f b z ∧ ∃ c, Pack (rel U) c z ∧ Holds (rel U) o c x := by
  apply cut Z P _ (k := 4)
    (Core.exist (Core.exist (Core.eval (↑₃ 0) v1 v2 ⊓ (Core.eval (↑₃ 1) v1 v0 ⊓
      packedTruth (↑₃ 2) (↑₃ 3) v0)))) ![Q,f,o,x]
  intro p
  simp only [sat_ex,sat_inf,sat_eval,packedReal Z,Option.elim]
  rfl

private def embed (s : W ⊆ U) (t : W) : U := ⟨t.val,s t.property⟩

private def embedCode (s : W ⊆ U) (c : Code W) : Code U :=
  ⟨embed s c.nodes,embed s c.edges,embed s c.root,embed s c.neg,
    embed s c.indices,embed s c.digits⟩

private theorem packUp (dw : Down Vmem W) (du : Down Vmem U) (s : W ⊆ U)
    {c : Code W} {z : W} (p : Pack (rel W) c z) :
    Pack (rel U) (embedCode s c) (embed s z) := by
  have up {a b t : W} (e : kuratowski (rel W) a b t) :
      kuratowski (rel U) (embed s a) (embed s b) (embed s t) :=
    pairDown du (pairUp dw e)
  obtain ⟨a,b,i,j,h,k,l,m,n⟩ := p
  exact ⟨embed s a,embed s b,embed s i,embed s j,up h,up k,up l,up m,up n⟩

/-- The choice of representatives is made in W. In U only set recursion
and separation are needed, even when the point is new over W. -/
theorem randomDefinability {o a : W} {B : Data W} (h : ground W)
    (ho : leastInductive (rel W) o) (_ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .null B)
    (G x : ZFSet.{u}) (g : generic W B.P.val B.R.val G)
    (_hx : finiteSeq Vmem a.val o.val x) (read : Reads W o a B G x)
    (U : Set ZFSet.{u}) (model : SetTheory.transitiveModel Vmem U Core.ZF)
    (s : W ⊆ U) (xu : x ∈ U) : G ∈ U := by
  let y : U := ⟨x,xu⟩
  let : Nonempty W := ⟨o⟩
  let : Nonempty U := ⟨y⟩
  obtain ⟨dw,Z⟩ := groundZF W h
  have du : Down Vmem U := model.2.1
  have H : modelsZF (rel U) := model.2.2
  have V : modelsZF Vmem.{u} := fun σ e => universeZFC σ (Set.mem_insert_of_mem _ e)
  have hw := omegaUp V dw ho (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  have eval (c : Code W) (hc : Valid (rel W) o c) :
      Holds (rel U) (embed s o) (embedCode s c) y ↔ Holds Vmem o.val (liftCode c) x :=
    transfer H du _ _ _ ((interpretation _ universeZFC W
      ⟨⟨o.val,o.property⟩,dw,zfc h⟩ o ho c).1.mp hc) hw
  have graph (m b p : W) :
      graphValue (rel U) (embed s m) (embed s b) (embed s p) ↔ graphValue (rel W) m b p :=
    (valueIff du _ _ _).trans (valueIff dw m b p).symm
  obtain ⟨A,hA⟩ := borelSets Z o a
  obtain ⟨f,hf,desc⟩ := chooseCodes h o a A (fun b m => (hA b).mp m)
  obtain ⟨F,hF⟩ := separate H (embed s B.P) (embed s B.Q) (embed s f) (embed s o) y
  obtain ⟨_,_,_,pos,_,_,_,_,ran,onto,_⟩ := pres
  suffices G = F.val from this.symm ▸ F.property
  apply ZFSet.ext
  intro t
  constructor
  · intro tg
    let p : W := ⟨t,dw _ _ (g.1.1 t tg) B.P.property⟩
    have hp : rel W p B.P := g.1.1 t tg
    obtain ⟨b,q⟩ := onto p ((pos p).mp hp).1
    obtain ⟨z,v⟩ := (hf.1.1 b).mp ((hA b).mpr (ran b p q).2)
    obtain ⟨c,k,den⟩ := desc b z v
    exact (hF (embed s p)).mpr ⟨hp,embed s b,embed s z,(graph _ _ _).mpr q,
      (graph _ _ _).mpr v,embedCode s c,packUp dw du s k,
      (eval c den.1).mpr ((read.1 c p ⟨b,den,q⟩).mp tg)⟩
  intro tf
  let r : U := ⟨t,du _ _ tf F.property⟩
  obtain ⟨hp,b,z,q,v,c,k,e⟩ := (hF r).mp tf
  let p : W := ⟨t,dw _ _ hp B.P.property⟩
  let b' : W := ⟨b.val,(valueMem dw (f := B.Q) ((valueIff du _ _ _).mp q)).1⟩
  let z' : W := ⟨z.val,(valueMem dw (f := f) ((valueIff du _ _ _).mp v)).2⟩
  obtain ⟨c',k',den⟩ := desc b' z' ((graph f b' z').mp v)
  have eq : c = embedCode s c' := packUnique H k (packUp dw du s k')
  subst c
  exact (read.1 c' p ⟨b',den,(graph B.Q b' p).mp q⟩).mpr ((eval c' den.1).mp e)

end PC2D1.FND06.BorelForcing
