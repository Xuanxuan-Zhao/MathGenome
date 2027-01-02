import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.AbsorptionTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.Absorption
open private sepIn orderIn hitReal parts omegaEq add typed freshNat input inputEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
namespace PC2D1.FND06.AbsorptionTree
variable {W : Set ZFSet.{u}} [Nonempty W] {κ : ZFSet.{u}} {k : W}
local notation "E" => rel W

theorem sequencesIn (d : ChainCondition.Data W k) (l A : W)
    (e : A.val = product {l.val}) : sequences l.val ∈ W := by
  let _ := Core.interpret E
  unfold sequences
  rw [← e]
  let φ : Form (Option (Fin 2)) :=
    Core.bex (some 0) (Core.univ
      ((Core.exist (ChainCondition.Data.hitF (some (some (some none))) (some (some (some (some 1)))) (some none) none)).iff (Core.mem none (some none))))
  refine sepIn d.tr d.zf A _ φ ![d.o,l] ?_
  intro p
  simp only [Core.satisfies,φ,Core.bex,existClause,univClause,Formula.realize_iff,
    Formula.realize_inf,hitReal d.tr d.zf,memReal,Option.elim]
  change (∃ n : W, E n d.o ∧ ∀ m : W,
    (∃ a : W, entry l.val m.val a.val ∈ p.val) ↔ E m n) ↔ _
  constructor
  · rintro ⟨n,hn,h⟩
    refine ⟨n.val,d.natUp hn,fun m => ⟨?_,?_⟩⟩
    · rintro ⟨a,t⟩
      obtain ⟨_,hm,ha⟩ := parts d.tr t
      exact (h ⟨m,hm⟩).mp ⟨⟨a,ha⟩,t⟩
    intro hm
    obtain ⟨a,ha⟩ := (h ⟨m,d.down hm⟩).mpr hm
    exact ⟨a.val,ha⟩
  rintro ⟨n,hn,h⟩
  refine ⟨⟨n,d.down (d.omegaSub hn)⟩,d.omegaSub hn,fun m => ⟨?_,?_⟩⟩
  · rintro ⟨a,ha⟩
    exact (h m.val).mp ⟨_,ha⟩
  intro hm
  obtain ⟨a,t⟩ := (h m.val).mpr hm
  exact ⟨⟨a,(parts d.tr t).2.2⟩,t⟩

theorem root (l : ZFSet.{u}) : top ∈ sequences l := by
  refine ZFSet.mem_sep.mpr ⟨(CollapseOrder.API.productOrder {l}).2.1,
    ∅,ZFSet.omega_zero,?_⟩
  simp [top]

theorem carriers (c : context W κ) (l : W) (hl : l.val ∈ indices κ) :
    ∃ A B T U : W, A.val = product {l.val} ∧ B.val = order A.val ∧
      T.val = sequences l.val ∧ U.val = order T.val ∧
      Core.Forcing.isPreorder E T U := by
  obtain ⟨d⟩ := ChainCondition.getData (k := ⟨κ,c.2.choose⟩) c
  have i : ({l.val} : ZFSet) ∈ W := by
    apply d.finiteMem
    · exact (Set.finite_singleton l.val).subset fun _ h => ZFSet.mem_singleton.mp h
    exact fun _ h => (ZFSet.mem_singleton.mp h).symm ▸ l.property
  have f := (Collapse.orders W κ c).2 _ i (fun _ h => (ZFSet.mem_singleton.mp h).symm ▸ hl)
  let A : W := ⟨_,f.2.1⟩
  let T : W := ⟨_,sequencesIn d l A rfl⟩
  let U : W := ⟨_,orderIn d.tr d.zf T⟩
  exact ⟨A,⟨_,f.2.2.1⟩,T,U,rfl,rfl,rfl,rfl,
    preorder W T U top ⟨c.1,T.property,U.property,order_laws (root _)⟩⟩

open private selectDense from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
open private compReal compF from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

section
open Core.Forcing
variable {P R l : W}

theorem coding (d : ChainCondition.Data W k) (reg : regularUncountable E l)
    (sm : SmallForcing.Small E l P) : injectsInto E P l := by
  obtain ⟨m,cm,hm⟩ := sm
  exact injectionTrans d.zf (sizeInjections d.zf cm.2.1).1
    (inclusionInjection d.zf (reg.1.1.1 m hm))

def decides (P R t q : W) :=
  graphValue E R q t ∨ ¬ Core.Forcing.compatible E P R q t

theorem decidingFront (d : ChainCondition.Data W k)
    (po : isPreorder E P R) {p t : W} (hp : E p P) (_ht : E t P) :
    ∃ B : W, antichain E P R B ∧ predenseBelow E P R B p ∧
      ∀ q, E q B → graphValue E R q p ∧ decides P R t q := by
  let _ := Core.interpret E
  obtain ⟨D,hD⟩ := cut d.zf P (fun q => graphValue E R q p ∧ decides P R t q)
    (k := 4) (Core.eval (some 1) none (some 2) ⊓
      (Core.eval (some 1) none (some 3) ⊔ (compF (some 0) (some 1) none (some 3)).not))
    ![P,R,p,t] (by
      intro q
      simp only [Core.satisfies,Formula.realize_inf,Formula.realize_sup,Formula.realize_not,
        compReal,realEval,Option.elim]
      rfl)
  have hd : denseBelow E P R D p := by
    refine ⟨fun q h => ((hD q).mp h).1,hp,?_⟩
    intro q hq qp
    by_cases h : Core.Forcing.compatible E P R q t
    · obtain ⟨s,hs,sq,st⟩ := h
      exact ⟨s,(hD s).mpr ⟨hs,po.2.2.2 s q p hs hq hp sq qp,.inl st⟩,sq⟩
    exact ⟨q,(hD q).mpr ⟨hq,qp,.inr h⟩,po.2.2.1 q hq⟩
  obtain ⟨B,sub,a,b⟩ := selectDense d.zf d.ac po hd
  exact ⟨B,a,b,fun q h => ((hD q).mp (sub q h)).2⟩

end

open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private eqReal power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))
local notation "s₅" x:max => some (some (some (some (some x))))
variable {P R l j p : W}

/-- At input a, choose a predense antichain under p deciding the condition coded by a,
if a codes a condition. -/
def front (P R j p a B : W) :=
  (∀ q, E q B → graphValue E R q p ∧
    ∀ t, E t P → graphValue E j t a → decides P R t q) ∧
  (∀ q, E q B → ∀ r, E r B → Core.Forcing.compatible E P R q r → q = r) ∧
  ∀ q, E q P → graphValue E R q p → ∃ r, E r B ∧ Core.Forcing.compatible E P R q r

def frontF {α : Type} (P R j p a B : α) : Form α :=
  Core.ball B (Core.eval (some R) v0 (some p) ⊓
    Core.ball (some P) ((Core.eval (s₂ j) v0 (s₂ a)).imp
      (Core.eval (s₂ R) v1 v0 ⊔ (compF (s₂ P) (s₂ R) v1 v0).not))) ⊓
  (Core.ball B (Core.ball (some B)
    ((compF (s₂ P) (s₂ R) v1 v0).imp (Core.eq v1 v0))) ⊓
  Core.ball P ((Core.eval (some R) v0 (some p)).imp
    (Core.bex (some B) (compF (s₂ P) (s₂ R) v1 v0))))

theorem frontReal {α : Type} (P R j p a B : α) (v : α → W) :
    @Formula.Realize L W (Core.interpret E) α (frontF P R j p a B) v ↔
      front (v P) (v R) (v j) (v p) (v a) (v B) := by
  let _ := Core.interpret E
  simp only [frontF,Core.ball,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_sup,Formula.realize_not,eqReal,memReal,
    realEval,compReal,Option.elim]
  rfl

theorem frontFamily (d : ChainCondition.Data W k) (po : Core.Forcing.isPreorder E P R)
    (hp : E p P) (l : W)
    (inj : ∀ t u a, graphValue E j t a → graphValue E j u a → t = u) :
    ∃ f, graphOn E f l ∧ ∀ a B, graphValue E f a B → setIncl E B P ∧ front P R j p a B := by
  obtain ⟨U,hU⟩ := power d.zf P
  have ex (a : W) (_ : E a l) : ∃ B, E B U ∧ front P R j p a B := by
    obtain ⟨t,ht,h⟩ : ∃ t, E t P ∧ ∀ u, E u P → graphValue E j u a → u = t := by
      by_cases b : ∃ t, E t P ∧ graphValue E j t a
      · obtain ⟨t,ht,ha⟩ := b
        exact ⟨t,ht,fun u _ g => inj u t a g ha⟩
      exact ⟨p,hp,fun u hu g => (b ⟨u,hu,g⟩).elim⟩
    obtain ⟨B,anti,pred,ext⟩ := decidingFront d po hp ht
    refine ⟨B,(hU B).mpr anti.1,?_,?_,pred.2.2⟩
    · intro q hq
      exact ⟨(ext q hq).1,fun u hu g => (h u hu g).symm ▸ (ext q hq).2⟩
    exact fun q hq r hr c => Classical.byContradiction fun ne => anti.2 q r hq hr ne c
  obtain ⟨f,hf,h⟩ := Arithmetic.uniform d.zf d.ac l U (front P R j p)
    (frontF (s₂ 0) (s₂ 1) (s₂ 2) (s₂ 3) v1 v0) ![P,R,j,p]
    (fun _ _ => frontReal ..) ex
  exact ⟨f,hf,fun a B g => ⟨(hU B).mp (h a B g).1,(h a B g).2⟩⟩

theorem pairReal {α : Type} (x y z : α) (v : α → W) :
    @Formula.Realize L W (Core.interpret E) α (Core.pair x y z) v ↔
      kuratowski E (v x) (v y) (v z) := (graphFormulas E v x y z).1

/-- A subset of the square projecting onto the first coordinate has size l. -/
theorem fiberSize (d : ChainCondition.Data W k) {X S : W}
    (sz : isCardOf E S l) (sub : setIncl E X S)
    (full : ∀ a, E a l → ∃ z, E z X ∧ ∃ b, kuratowski E a b z) :
    sameSize E l X := by
  let _ := Core.interpret E
  obtain ⟨f,g,h⟩ := Arithmetic.uniform d.zf d.ac l X (fun a z => ∃ b, kuratowski E a b z)
    (Core.exist (Core.pair v2 v0 v1)) (Fin.elim0 : Fin 0 → W) (by
      intro a z
      simp only [instanceRel,Core.satisfies,existClause]
      exact exists_congr fun _ => (graphFormulas E _ v2 v0 v1).1) full
  refine cantorBernstein E d.zf l X ⟨f,g,fun a z t => (h a z t).1,?_⟩
    (injectionTrans d.zf (inclusionInjection d.zf sub) (sizeInjections d.zf sz.2.1).1)
  intro a b z u v
  obtain ⟨_,i⟩ := (h a z u).2
  obtain ⟨_,j⟩ := (h b z v).2
  exact (Arithmetic.coords d.zf i j).1

def branchCode (l j f z : W) :=
  ∃ a, E a l ∧ ∃ B, graphValue E f a B ∧ ∃ q, E q B ∧
    ∃ b, graphValue E j q b ∧ kuratowski E a b z

def branchCodeF {α : Type} (l j f z : α) : Form α :=
  Core.bex l (Core.exist (Core.eval (s₂ f) v1 v0 ⊓
    Core.bex v0 (Core.exist (Core.eval (s₄ j) v1 v0 ⊓ Core.pair v3 v0 (s₄ z)))))

theorem branchCodeReal {α : Type} (l j f z : α) (v : α → W) :
    @Formula.Realize L W (Core.interpret E) α (branchCodeF l j f z) v ↔
      branchCode (v l) (v j) (v f) (v z) := by
  let _ := Core.interpret E
  simp only [branchCodeF,Core.bex,existClause,Formula.realize_inf,memReal,realEval,
    pairReal,Option.elim]
  rfl

/-- Enumerate all choices of the next collapse value and a member of its front,
without repetition, by l. -/
theorem enumerateFronts (d : ChainCondition.Data W k) (po : Core.Forcing.isPreorder E P R)
    (hp : E p P) (reg : regularUncountable E l) (inf : ZFSet.omega ⊆ l.val)
    (gj : graphOn E j P) (into : ∀ x y, graphValue E j x y → E y l)
    (inj : ∀ t u a, graphValue E j t a → graphValue E j u a → t = u) :
    ∃ f X, graphOn E f l ∧
      (∀ a B, graphValue E f a B → setIncl E B P ∧ front P R j p a B) ∧
      (∀ z, E z X ↔ branchCode l j f z) ∧ sameSize E l X := by
  obtain ⟨f,g,h⟩ := frontFamily d po hp l inj
  obtain ⟨S,prod,sz⟩ := infiniteSquare E d.zf d.ac l d.o reg.1 d.ho
    (fun _ t => inf (d.natUp t))
  obtain ⟨X,hX⟩ := cut d.zf S (branchCode l j f)
    (branchCodeF (some 0) (some 1) (some 2) none) ![l,j,f] (fun _ => branchCodeReal ..)
  have hx (z) : E z X ↔ branchCode l j f z := by
    refine (hX z).trans (and_iff_right_of_imp ?_)
    rintro ⟨a,ha,B,_,q,_,b,hb,e⟩
    exact (prod z).mpr ⟨a,ha,b,into _ _ hb,e⟩
  refine ⟨f,X,g,h,hx,fiberSize d sz (fun z t => ((hX z).mp t).1) ?_⟩
  intro a ha
  obtain ⟨B,hB⟩ := (g.1.1 a).mp ha
  obtain ⟨q,hq,_⟩ := (h a B hB).2.2.2 p hp (po.2.2.1 p hp)
  obtain ⟨b,hb⟩ := (gj.1.1 q).mp ((h a B hB).1 q hq)
  obtain ⟨z,e,_⟩ := pairExists E d.zf a b
  exact ⟨z,(hx z).mpr ⟨a,ha,B,hB,q,hq,b,hb,e⟩,b,e⟩

open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def split (P R l j p g : W) :=
  graphOn E g l ∧
  (∀ x y z, graphValue E g x z → graphValue E g y z → x = y) ∧
  ∃ f, graphOn E f l ∧
    (∀ a B, graphValue E f a B → setIncl E B P ∧ front P R j p a B) ∧
    ∀ z, branchCode l j f z ↔ ∃ i, graphValue E g i z

def splitF {α : Type} (P R l j p g : α) : Form α :=
  Core.functionGraph g l ⊓
  (Core.univ (Core.univ (Core.univ
    ((Core.eval (s₃ g) v2 v0).imp ((Core.eval (s₃ g) v1 v0).imp (Core.eq v2 v1))))) ⊓
  Core.exist (Core.functionGraph v0 (some l) ⊓
    (Core.univ (Core.univ ((Core.eval v2 v1 v0).imp
      (Core.subset v0 (s₃ P) ⊓ frontF (s₃ P) (s₃ R) (s₃ j) (s₃ p) v1 v0))) ⊓
    Core.univ ((branchCodeF (s₂ l) (s₂ j) v1 v0).iff
      (Core.exist (Core.eval (s₃ g) v0 v1))))))

theorem splitReal {α : Type} (P R l j p g : α) (v : α → W) :
    @Formula.Realize L W (Core.interpret E) α (splitF P R l j p g) v ↔
      split (v P) (v R) (v l) (v j) (v p) (v g) := by
  let _ := Core.interpret E
  simp only [splitF,Core.subset,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_iff,eqReal,memReal,realEval,realGraph,
    frontReal,branchCodeReal,Option.elim]
  rfl

/-- One internal table of enumerations for all possible parent conditions. -/
theorem splitTable (d : ChainCondition.Data W k) (po : Core.Forcing.isPreorder E P R)
    (reg : regularUncountable E l) (inf : ZFSet.omega ⊆ l.val)
    (gj : graphOn E j P) (into : ∀ x y, graphValue E j x y → E y l)
    (inj : ∀ t u a, graphValue E j t a → graphValue E j u a → t = u) :
    ∃ F, graphOn E F P ∧ ∀ p g, graphValue E F p g → split P R l j p g := by
  obtain ⟨S,hS,_⟩ := existsProduct E d.zf l l
  obtain ⟨T,hT,_⟩ := existsProduct E d.zf l S
  obtain ⟨U,hU⟩ := power d.zf T
  have ex (p) (hp : E p P) : ∃ g, E g U ∧ split P R l j p g := by
    obtain ⟨f,X,hf,h,hx,g,hg,ran,one⟩ := enumerateFronts d po hp reg inf gj into inj
    refine ⟨g,(hU g).mpr ?_,hg,one,f,hf,h,fun z => (hx z).symm.trans (ran z)⟩
    intro t ht
    obtain ⟨i,hi,z,e⟩ := hg.2 t ht
    have hz := (hx z).mp ((ran z).mpr ⟨i,t,ht,e⟩)
    obtain ⟨a,ha,_,_,q,_,b,hb,r⟩ := hz
    exact (hT t).mpr ⟨i,hi,z,(hS z).mpr ⟨a,ha,b,into q b hb,r⟩,e⟩
  obtain ⟨F,g,h⟩ := Arithmetic.uniform d.zf d.ac P U (split P R l j)
    (splitF (s₂ 0) (s₂ 1) (s₂ 2) (s₂ 3) v1 v0) ![P,R,l,j]
    (fun _ _ => splitReal ..) ex
  exact ⟨F,g,fun p t v => (h p t v).2⟩

def step (j F p i a q : W) :=
  ∃ g z b, graphValue E F p g ∧ graphValue E g i z ∧ kuratowski E a b z ∧ graphValue E j q b

structure Machine (P R l j F : W) : Prop where
  total : ∀ p i, E p P → E i l → ∃ a q, step j F p i a q
  unique : ∀ p i a q a' q', step j F p i a q → step j F p i a' q' → a = a' ∧ q = q'
  valid : ∀ p i a q, step j F p i a q → E i l ∧ E a l ∧ E q P ∧ graphValue E R q p ∧
    ∀ t, E t P → graphValue E j t a → decides P R t q
  separate : ∀ p i i' a q q', step j F p i a q → step j F p i' a q' →
    Core.Forcing.compatible E P R q q' → i = i'
  cover : ∀ p a t, E p P → E a l → E t P → graphValue E R t p →
    ∃ i q, step j F p i a q ∧ Core.Forcing.compatible E P R t q

omit [Nonempty ↑W] in
theorem singleVal {f A x y z : W} (g : graphOn E f A)
    (a : graphValue E f x y) (b : graphValue E f x z) : y = z :=
  (g.1.2 x ((g.1.1 x).mpr ⟨_,a⟩)).unique a b

theorem machineExists (d : ChainCondition.Data W k) (po : Core.Forcing.isPreorder E P R)
    (reg : regularUncountable E l) (inf : ZFSet.omega ⊆ l.val)
    (sm : SmallForcing.Small E l P) :
    ∃ j F, graphOn E j P ∧ (∀ x y, graphValue E j x y → E y l) ∧ Machine P R l j F := by
  obtain ⟨j,gj,into,inj⟩ := coding d reg sm
  obtain ⟨F,G,H⟩ := splitTable d po reg inf gj into inj
  have unpack {p g i z a b q} (u : graphValue E F p g) (v : graphValue E g i z)
      (w : kuratowski E a b z) (r : graphValue E j q b) {f}
      (ran : ∀ z, branchCode l j f z ↔ ∃ i, graphValue E g i z) :
      E a l ∧ ∃ B, graphValue E f a B ∧ E q B := by
    obtain ⟨a',ha,B,hB,q',hq,b',hb,e⟩ := (ran z).mpr ⟨_,v⟩
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords d.zf w e
    obtain rfl := inj _ _ _ r hb
    exact ⟨ha,B,hB,hq⟩
  refine ⟨j,F,gj,into,?_⟩
  constructor
  · intro p i hp hi
    obtain ⟨g,u⟩ := (G.1.1 p).mp hp
    obtain ⟨gg,_,f,_,_,ran⟩ := H p g u
    obtain ⟨z,v⟩ := (gg.1.1 i).mp hi
    obtain ⟨a,_,_,_,q,_,b,r,w⟩ := (ran z).mpr ⟨i,v⟩
    exact ⟨a,q,g,z,b,u,v,w,r⟩
  · rintro p i a q a' q' ⟨g,z,b,u,v,w,r⟩ ⟨g',z',b',u',v',w',r'⟩
    obtain rfl := singleVal G u u'
    obtain rfl := singleVal (H p g u).1 v v'
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords d.zf w w'
    exact ⟨rfl,inj _ _ _ r r'⟩
  · rintro p i a q ⟨g,z,b,u,v,w,r⟩
    obtain ⟨gg,_,f,_,h,ran⟩ := H p g u
    obtain ⟨ha,B,hB,hq⟩ := unpack u v w r ran
    exact ⟨(gg.1.1 i).mpr ⟨_,v⟩,ha,(h a B hB).1 q hq,(h a B hB).2.1 q hq⟩
  · rintro p i i' a q q' ⟨g,z,b,u,v,w,r⟩ ⟨g',z',b',u',v',w',r'⟩ c
    obtain rfl := singleVal G u u'
    obtain ⟨_,one,f,gf,h,ran⟩ := H p g u
    obtain ⟨_,B,hB,hq⟩ := unpack u v w r ran
    obtain ⟨_,B',hB',hq'⟩ := unpack u v' w' r' ran
    obtain rfl := singleVal gf hB hB'
    obtain rfl := (h a B hB).2.2.1 q hq q' hq' c
    obtain rfl := singleVal gj r r'
    obtain rfl := Arithmetic.peq d.zf w w'
    exact one i i' z v v'
  intro p a t hp ha ht tp
  obtain ⟨g,u⟩ := (G.1.1 p).mp hp
  obtain ⟨_,_,f,gf,h,ran⟩ := H p g u
  obtain ⟨B,hB⟩ := (gf.1.1 a).mp ha
  obtain ⟨q,hq,c⟩ := (h a B hB).2.2.2 t ht tp
  obtain ⟨b,r⟩ := (gj.1.1 q).mp ((h a B hB).1 q hq)
  obtain ⟨z,w,_⟩ := pairExists E d.zf a b
  obtain ⟨i,v⟩ := (ran z).mp ⟨a,ha,B,hB,q,hq,b,r,w⟩
  exact ⟨i,q,⟨g,z,b,u,v,w,r⟩,c⟩

def num (n : ℕ) : ZFSet.{u} := ZFSet.mk (PSet.ofNat n)

theorem numOmega (n : ℕ) : num.{u} n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

theorem omegaNum {x : ZFSet.{u}} (h : x ∈ ZFSet.omega) : ∃ n, x = num n := by
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨⟨n⟩,e⟩ := h
    exact ⟨n,ZFSet.sound e⟩

theorem memNum {x : ZFSet.{u}} {n : ℕ} : x ∈ num n ↔ ∃ m < n, x = num m := by
  induction n with
  | zero => exact iff_of_false (ZFSet.notMem_empty x) (by simp)
  | succ n ih =>
    change x ∈ insert (num n) (num n) ↔ _
    rw [ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (e|⟨m,h,e⟩)
      · exact ⟨n,by omega,e⟩
      exact ⟨m,by omega,e⟩
    rintro ⟨m,h,e⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|t
    · exact Or.inl e
    exact Or.inr ⟨m,t,e⟩

theorem numInj : Function.Injective num.{u} := by
  have ne (m n : ℕ) (h : m < n) : num.{u} m ≠ num n := by
    have t : num.{u} m ∈ num n := memNum.mpr ⟨_,h,rfl⟩
    intro e
    rw [e] at t
    exact (ZFSet.rank_lt_of_mem t).false
  intro m n e
  exact le_antisymm (le_of_not_gt fun t => ne n m t e.symm) (le_of_not_gt fun t => ne m n t e)

def Level (l s : ZFSet.{u}) (n : ℕ) :=
  s ∈ product {l} ∧ ∀ m, (∃ a, entry l m a ∈ s) ↔ m ∈ num n

theorem levels {l s : ZFSet.{u}} : s ∈ sequences l ↔ ∃ n, Level l s n := by
  rw [sequences,ZFSet.mem_sep]
  constructor
  · rintro ⟨hs,x,hx,h⟩
    obtain ⟨n,rfl⟩ := omegaNum hx
    exact ⟨n,hs,h⟩
  rintro ⟨n,hs,h⟩
  exact ⟨hs,num n,numOmega n,h⟩

namespace Level
variable {L s t : ZFSet.{u}} {n m : ℕ}

theorem empty (l : ZFSet.{u}) : Level l ∅ 0 := by
  refine ⟨(CollapseOrder.API.productOrder {l}).2.1,?_⟩
  change ∀ x, (∃ a, entry l x a ∈ (∅ : ZFSet)) ↔ x ∈ (∅ : ZFSet)
  simp

theorem value (h : Level L s n) (i : ℕ) (hi : i < n) :
    ∃ a, entry L (num i) a ∈ s :=
  (h.2 _).mpr (memNum.mpr ⟨_,hi,rfl⟩)

theorem atIndex (h : Level L s n) {z} (hz : z ∈ s) :
    ∃ i < n, ∃ a, z = entry L (num i) a := by
  obtain ⟨l,hl,b,_,a,_,rfl⟩ := (mem_product.mp h.1).2.1 _ hz
  obtain rfl := ZFSet.mem_singleton.mp hl
  obtain ⟨i,hi,rfl⟩ := memNum.mp ((h.2 b).mp ⟨a,hz⟩)
  exact ⟨i,hi,a,rfl⟩

theorem le (h : Level L s n) (g : Level L t m) (sub : s ⊆ t) : n ≤ m := by
  by_contra! b
  obtain ⟨a,ha⟩ := h.value m b
  obtain ⟨i,hi,e⟩ := memNum.mp ((g.2 _).mp ⟨a,sub ha⟩)
  exact hi.ne (numInj e).symm

theorem extend (h : Level L s n) {a} (ha : a ∈ L) :
    Level L (insert (entry L (num n) a) s) (n+1) := by
  have fresh (b) (hb : entry L (num n) b ∈ s) : False := by
    obtain ⟨i,hi,e⟩ := memNum.mp ((h.2 _).mp ⟨_,hb⟩)
    exact hi.ne (numInj e).symm
  refine ⟨add h.1 (ZFSet.mem_singleton.mpr rfl) (numOmega n) ha fresh,?_⟩
  intro x
  change _ ↔ x ∈ insert (num n) (num n)
  rw [ZFSet.mem_insert_iff,← h.2]
  constructor
  · rintro ⟨b,hb⟩
    rcases ZFSet.mem_insert_iff.mp hb with e|t
    · exact Or.inl (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp e).2).1
    exact Or.inr ⟨_,t⟩
  rintro (rfl|⟨b,hb⟩)
  · exact ⟨_,ZFSet.mem_insert _ _⟩
  exact ⟨_,ZFSet.mem_insert_iff.mpr (.inr hb)⟩
end Level

variable {F o : W} {s t u v : ZFSet.{u}} {n m : ℕ} {x y : ℕ → W}
/-- A path reads the input sequence s and writes the collapse sequence t. Only
    states through time n matter. The finite graph of those states is internal. -/
def Run (l j F o : W) (s t : ZFSet.{u}) (n : ℕ) (x : ℕ → W) :=
  Level l.val s n ∧ Level l.val t n ∧ x 0 = o ∧
  ∀ r < n, ∃ i a : W, entry l.val (num r) i.val ∈ s ∧ entry l.val (num r) a.val ∈ t ∧
    step j F (x r) i a (x (r+1))

omit [Nonempty ↑W] in
theorem valEq {L s m : ZFSet.{u}} {a b : W} (h : s ∈ product {L})
    (e : entry L m a.val ∈ s) (f : entry L m b.val ∈ s) : a = b :=
  Subtype.ext ((mem_product.mp h).2.2 _ _ _ _ e f)

namespace Run
omit [Nonempty ↑W]
variable (M : Machine P R l j F) (po : Core.Forcing.isPreorder (rel W) P R)
  (ho : (rel W) o P) (h : Run l j F o s t n x) (g : Run l j F o u v m y)
include M ho h
theorem state (r : ℕ) (hr : r ≤ n) : E (x r) P := by
  cases r with
  | zero => rwa [h.2.2.1]
  | succ r =>
    obtain ⟨i,a,_,_,e⟩ := h.2.2.2 r hr
    exact (M.valid _ _ _ _ e).2.2.1

include po in
theorem mono (a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) : graphValue E R (x b) (x a) := by
  induction b, ab using Nat.le_induction with
  | base => exact po.2.2.1 _ (state M ho h _ bn)
  | succ b ab ih =>
    obtain ⟨i,c,_,_,e⟩ := h.2.2.2 b bn
    exact po.2.2.2 _ _ _ (state M ho h _ bn) (state M ho h b (by omega))
      (state M ho h a (by omega)) (M.valid _ _ _ _ e).2.2.2.1 (ih (by omega))

omit ho in
include g in
theorem forward (sub : s ⊆ u) : n ≤ m ∧ x n = y n ∧ t ⊆ v := by
  have le := h.1.le g.1 sub
  have aux (r : ℕ) (hr : r ≤ n) : x r = y r ∧
      ∀ b < r, ∀ c, entry l.val (num b) c ∈ t → entry l.val (num b) c ∈ v := by
    induction r with
    | zero => exact ⟨h.2.2.1.trans g.2.2.1.symm,fun b hb => (Nat.not_lt_zero b hb).elim⟩
    | succ r ih =>
      obtain ⟨eq,old⟩ := ih (by omega)
      obtain ⟨i,a,hi,ha,e⟩ := h.2.2.2 r hr
      obtain ⟨i',a',hi',ha',e'⟩ := g.2.2.2 r (by omega)
      obtain rfl := valEq g.1.1 (sub hi) hi'
      rw [eq] at e
      obtain ⟨rfl,next⟩ := M.unique _ _ _ _ _ _ e e'
      refine ⟨next,?_⟩
      intro b hb c hc
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|lt
      · rw [(mem_product.mp h.2.1.1).2.2 _ _ _ _ hc ha]
        exact ha'
      exact old b lt c hc
  obtain ⟨eq,sub'⟩ := aux n le_rfl
  refine ⟨le,eq,?_⟩
  intro z hz
  obtain ⟨i,hi,a,rfl⟩ := h.2.1.atIndex hz
  exact sub' i hi a hz

include po g in
theorem reflect (sub : t ⊆ v) (le : graphValue E R (y m) (x n)) : s ⊆ u := by
  have nm := h.2.1.le g.2.1 sub
  have aux (r : ℕ) (hr : r ≤ n) : x r = y r ∧
      ∀ b < r, ∀ c, entry l.val (num b) c ∈ s → entry l.val (num b) c ∈ u := by
    induction r with
    | zero => exact ⟨h.2.2.1.trans g.2.2.1.symm,fun b hb => (Nat.not_lt_zero b hb).elim⟩
    | succ r ih =>
      obtain ⟨eq,old⟩ := ih (by omega)
      obtain ⟨i,a,hi,ha,e⟩ := h.2.2.2 r hr
      obtain ⟨i',a',hi',ha',e'⟩ := g.2.2.2 r (by omega)
      obtain rfl := valEq g.2.1.1 (sub ha) ha'
      rw [eq] at e
      have hm := state M ho g m le_rfl
      obtain rfl := M.separate _ _ _ _ _ _ e e' ⟨y m,hm,
        po.2.2.2 _ _ _ hm (state M ho h n le_rfl) (state M ho h _ hr) le
          (mono M po ho h _ _ hr le_rfl),mono M po ho g _ _ (by omega) le_rfl⟩
      refine ⟨(M.unique _ _ _ _ _ _ e e').2,?_⟩
      intro b hb c hc
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|lt
      · rw [(mem_product.mp h.1.1).2.2 _ _ _ _ hc hi]
        exact hi'
      exact old b lt c hc
  intro z hz
  obtain ⟨i,hi,a,rfl⟩ := h.1.atIndex hz
  exact (aux n le_rfl).2 i hi a hz
end Run

omit [Nonempty ↑W] in
theorem start (l j F o : W) : Run l j F o ∅ ∅ 0 (fun _ => o) :=
  ⟨Level.empty _,Level.empty _,rfl,fun r hr => (Nat.not_lt_zero r hr).elim⟩

omit [Nonempty ↑W] in
theorem push (M : Machine P R l j F) (h : Run l j F o s t n x)
    {i a q} (e : step j F (x n) i a q) :
    ∃ y, Run l j F o (insert (entry l.val (num n) i.val) s)
      (insert (entry l.val (num n) a.val) t) (n+1) y ∧ y (n+1) = q := by
  let y := fun r : ℕ => if r = n+1 then q else x r
  have old (r) (hr : r ≤ n) : y r = x r := ite_eq_right (by omega)
  obtain ⟨hi,ha,_⟩ := M.valid _ _ _ _ e
  refine ⟨y,⟨h.1.extend hi,h.2.1.extend ha,(old 0 (by omega)).trans h.2.2.1,?_⟩,ite_eq_left rfl⟩
  intro r hr
  rw [old r (by omega)]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl|lt
  · exact ⟨i,a,ZFSet.mem_insert _ _,ZFSet.mem_insert _ _,by simpa [y] using e⟩
  obtain ⟨b,c,hb,hc,f⟩ := h.2.2.2 r lt
  rw [old (r+1) lt]
  exact ⟨b,c,ZFSet.mem_insert_iff.mpr (.inr hb),ZFSet.mem_insert_iff.mpr (.inr hc),f⟩

theorem totalRun (d : ChainCondition.Data W k) (M : Machine P R l j F)
    (ho : E o P) (hs : Level l.val s n) :
    ∃ t x, Run l j F o s t n x := by
  have aux (b : ℕ) (hb : b ≤ n) : ∃ u t x, Run l j F o u t b x ∧ u ⊆ s := by
    induction b with
    | zero => exact ⟨_,_,_,start l j F o,fun z hz => (ZFSet.notMem_empty z hz).elim⟩
    | succ b ih =>
      obtain ⟨u,t,x,h,sub⟩ := ih (by omega)
      obtain ⟨i,hi⟩ := hs.value b hb
      have il := (typed hs.1 hi).2.2
      obtain ⟨a,q,e⟩ := M.total _ ⟨i,d.down il⟩ (Run.state M ho h _ le_rfl) il
      obtain ⟨y,g,_⟩ := push M h e
      refine ⟨_,_,_,g,?_⟩
      intro z hz
      rcases ZFSet.mem_insert_iff.mp hz with rfl|hz
      · exact hi
      exact sub hz
  obtain ⟨u,t,x,h,sub⟩ := aux n le_rfl
  have eq : s = u := by
    apply ZFSet.ext
    intro z
    refine ⟨?_,fun e => sub e⟩
    intro e
    obtain ⟨r,hr,a,rfl⟩ := hs.atIndex e
    obtain ⟨b,hb⟩ := h.1.value r hr
    rw [(mem_product.mp hs.1).2.2 _ _ _ _ e (sub hb)]
    exact hb
  exact eq.symm ▸ (show ∃ t x, Run l j F o u t n x from ⟨_,_,h⟩)

theorem support {L : ZFSet.{u}} (h : u ∈ product {L}) :
    ∃ n : ℕ, ∀ z ∈ u, ∃ i < n, ∃ a, z = entry L (num i) a := by
  have aux (s : Set ZFSet.{u}) (f : s.Finite) (sub : s ⊆ u.toSet) :
      ∃ n : ℕ, ∀ z ∈ s, ∃ i < n, ∃ a, z = entry L (num i) a := by
    induction s, f using Set.Finite.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert z s _ _ ih =>
      obtain ⟨n,hn⟩ := ih (fun _ e => sub (.inr e))
      obtain ⟨l,hl,b,hb,a,_,rfl⟩ := (mem_product.mp h).2.1 z (sub (.inl rfl))
      obtain rfl := ZFSet.mem_singleton.mp hl
      obtain ⟨m,rfl⟩ := omegaNum hb
      refine ⟨n+m+1,?_⟩
      rintro x (rfl|hx)
      · exact ⟨m,by omega,a,rfl⟩
      obtain ⟨i,hi,e⟩ := hn _ hx
      exact ⟨i,by omega,e⟩
  exact aux _ (mem_product.mp h).1 (fun _ e => e)

theorem denseRun (d : ChainCondition.Data W k) (M : Machine P R l j F)
    (po : Core.Forcing.isPreorder E P R) (ho : E o P)
    (gj : graphOn E j P) (into : ∀ x y, graphValue E j x y → E y l)
    (hp : E p P) (topP : graphValue E R p o) (hu : u ∈ product {l.val}) :
    ∃ s t n x, Run l j F o s t n x ∧ u ⊆ t ∧ graphValue E R (x n) p := by
  obtain ⟨b,hb⟩ := (gj.1.1 p).mp hp
  have aux (r : ℕ) : ∃ s t x, Run l j F o s t r x ∧
      (∀ i < r, ∀ a, entry l.val (num i) a ∈ u → entry l.val (num i) a ∈ t) ∧
      Core.Forcing.compatible E P R p (x r) := by
    induction r with
    | zero =>
      exact ⟨_,_,_,start l j F o,fun i hi => (Nat.not_lt_zero i hi).elim,
        p,hp,po.2.2.1 p hp,topP⟩
    | succ r ih =>
      obtain ⟨s,t,x,h,sub,w,hw,wp,wx⟩ := ih
      obtain ⟨a,ha,eq⟩ : ∃ a : W, E a l ∧ ∀ z, entry l.val (num r) z ∈ u → z = a.val := by
        by_cases e : ∃ z, entry l.val (num r) z ∈ u
        · obtain ⟨z,hz⟩ := e
          have hl := (typed hu hz).2.2
          exact ⟨⟨z,d.down hl⟩,hl,fun _ g => (mem_product.mp hu).2.2 _ _ _ _ g hz⟩
        exact ⟨b,into _ _ hb,fun z g => (e ⟨z,g⟩).elim⟩
      obtain ⟨i,q,e,v,hv,vw,vq⟩ := M.cover _ a w (Run.state M ho h _ le_rfl) ha hw wx
      obtain ⟨y,g,ey⟩ := push M h e
      refine ⟨_,_,_,g,?_,v,hv,po.2.2.2 _ _ _ hv hw hp vw wp,by rwa [ey]⟩
      intro m hm z hz
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl|lt
      · rw [eq _ hz]
        exact ZFSet.mem_insert _ _
      exact ZFSet.mem_insert_iff.mpr (.inr (sub m lt z hz))
  obtain ⟨n,hn⟩ := support hu
  obtain ⟨s,t,x,h,sub,w,hw,wp,wx⟩ := aux n
  obtain ⟨i,q,e,v,hv,vw,vq⟩ := M.cover _ b w (Run.state M ho h _ le_rfl) (into _ _ hb) hw wx
  obtain ⟨y,g,ey⟩ := push M h e
  refine ⟨_,_,_,_,g,?_,?_⟩
  · intro z hz
    obtain ⟨r,hr,a,rfl⟩ := hn _ hz
    exact ZFSet.mem_insert_iff.mpr (.inr (sub r hr a hz))
  rw [ey]
  exact ((M.valid _ _ _ _ e).2.2.2.2 p hp hb).resolve_right
    (fun no => no ⟨v,hv,vq,po.2.2.2 _ _ _ hv hw hp vw wp⟩)

def numeral (d : ChainCondition.Data W k) (n : ℕ) : W :=
  ⟨num n,d.down (d.omegaSub (numOmega n))⟩

def functional (f : W) := ∀ a b c, graphValue E f a b → graphValue E f a c → b = c

theorem finiteTrace (d : ChainCondition.Data W k) (x : ℕ → W) (n : ℕ) :
    ∃ f, functional f ∧ ∀ r ≤ n, graphValue E f (numeral d r) (x r) := by
  let g : Fin (n+1) → ZFSet.{u} := fun i => ZFSet.pair (num i.val) (x i.val).val
  have mem : ZFSet.range g ∈ W := by
    apply d.finiteMem
    · exact (Set.finite_range g).subset (fun _ h => ZFSet.mem_range.mp h)
    intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨w,e,_⟩ := pairExists E d.zf (numeral d i.val) (x i.val)
    rw [show g i = w.val from ((d.pairIff _ _ _).mp e).symm]
    exact w.property
  let f : W := ⟨_,mem⟩
  have val {a b : W} (t : graphValue E f a b) : ∃ r : ℕ, num r = a.val ∧ x r = b := by
    obtain ⟨z,hz,e⟩ := t
    obtain ⟨i,eq⟩ := ZFSet.mem_range.mp (show z.val ∈ ZFSet.range g from hz)
    obtain ⟨u,v⟩ := ZFSet.pair_inj.mp (eq.trans ((d.pairIff _ _ _).mp e))
    exact ⟨_,u,Subtype.ext v⟩
  refine ⟨f,?_,?_⟩
  · intro a b c t u
    obtain ⟨i,e,rfl⟩ := val t
    obtain ⟨m,h,rfl⟩ := val u
    rw [numInj (e.trans h.symm)]
  intro r hr
  obtain ⟨w,e,_⟩ := pairExists E d.zf (numeral d r) (x r)
  exact ⟨w,ZFSet.mem_range.mpr ⟨⟨r,by omega⟩,((d.pairIff _ _ _).mp e).symm⟩,e⟩

def succRel (a b : W) := ∀ z, E z b ↔ E z a ∨ z = a

theorem succIff (d : ChainCondition.Data W k) (n : ℕ) (b : W) :
    succRel (numeral d n) b ↔ b = numeral d (n+1) := by
  constructor
  · intro h
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    change z ∈ b.val ↔ z ∈ insert (num n) (num n)
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      exact ((h ⟨z,d.down hz⟩).mp hz).elim Or.inr (fun e => Or.inl (congrArg Subtype.val e))
    rintro (rfl|hz)
    · exact (h _).mpr (.inr rfl)
    exact (h ⟨z,d.down (a := numeral d n) hz⟩).mpr (.inl hz)
  rintro rfl z
  change z.val ∈ insert (num n) (num n) ↔ _
  rw [ZFSet.mem_insert_iff]
  exact ⟨fun h => h.elim (fun e => Or.inr (Subtype.ext e)) Or.inl,
    fun h => h.elim Or.inr (fun e => Or.inl (congrArg Subtype.val e))⟩

def domainAt (l s N : W) :=
  ∀ m : W, (∃ a : W, entry l.val m.val a.val ∈ s.val) ↔ E m N

theorem domainIff (d : ChainCondition.Data W k) {S : W} (hs : S.val ∈ product {l.val}) :
    domainAt l S (numeral d n) ↔ Level l.val S.val n := by
  constructor
  · intro h
    refine ⟨hs,fun b => ⟨?_,?_⟩⟩
    · rintro ⟨a,e⟩
      obtain ⟨_,hb,ha⟩ := parts d.tr e
      exact (h ⟨b,hb⟩).mp ⟨⟨a,ha⟩,e⟩
    intro hb
    obtain ⟨a,e⟩ := (h ⟨b,d.down (a := numeral d n) hb⟩).mpr hb
    exact ⟨_,e⟩
  intro h m
  constructor
  · rintro ⟨a,e⟩
    exact (h.2 _).mp ⟨_,e⟩
  intro hm
  obtain ⟨a,e⟩ := (h.2 _).mpr hm
  exact ⟨⟨a,(parts d.tr e).2.2⟩,e⟩

def tick (l j F S T f r : W) :=
  ∃ b, succRel r b ∧ ∃ p q i a : W, graphValue E f r p ∧ graphValue E f b q ∧
    entry l.val r.val i.val ∈ S.val ∧ entry l.val r.val a.val ∈ T.val ∧ step j F p i a q

def trace (O Z l j F o S T p : W) :=
  ∃ N, E N O ∧ domainAt l S N ∧ domainAt l T N ∧
    ∃ f, functional f ∧ graphValue E f Z o ∧ graphValue E f N p ∧ ∀ r, E r N → tick l j F S T f r

theorem traceIff (d : ChainCondition.Data W k) {S T : W}
    (hs : S.val ∈ product {l.val}) (ht : T.val ∈ product {l.val}) :
    trace d.o (numeral d 0) l j F o S T p ↔
      ∃ n x, Run l j F o S.val T.val n x ∧ x n = p := by
  classical
  constructor
  · rintro ⟨N,hN,h,g,f,one,init,last,steps⟩
    obtain ⟨n,e⟩ := omegaNum (d.natUp hN)
    obtain rfl : N = numeral d n := Subtype.ext e
    let x : ℕ → W := fun r =>
      if t : ∃ y, graphValue E f (numeral d r) y then t.choose else o
    have eq (r y) (v : graphValue E f (numeral d r) y) : x r = y := by
      have t : ∃ y, graphValue E f (numeral d r) y := ⟨_,v⟩
      rw [show x r = t.choose from dite_eq_left t]
      exact one _ _ _ t.choose_spec v
    refine ⟨n,x,⟨(domainIff d hs).mp h,(domainIff d ht).mp g,eq _ _ init,?_⟩,eq _ _ last⟩
    intro r hr
    obtain ⟨b,hb,u,v,i,a,hu,hv,hi,ha,t⟩ :=
      steps (numeral d r) (memNum.mpr ⟨r,hr,rfl⟩)
    obtain rfl := (succIff d r b).mp hb
    exact ⟨i,a,hi,ha,by rw [eq _ _ hu,eq _ _ hv]; exact t⟩
  rintro ⟨n,x,h,rfl⟩
  obtain ⟨f,one,vals⟩ := finiteTrace d x n
  refine ⟨numeral d n,d.omegaSub (numOmega n),(domainIff d hs).mpr h.1,
    (domainIff d ht).mpr h.2.1,f,one,h.2.2.1 ▸ vals 0 (by omega),vals n le_rfl,?_⟩
  intro r hr
  obtain ⟨m,hm,e⟩ := memNum.mp (show r.val ∈ num n from hr)
  obtain rfl : r = numeral d m := Subtype.ext e
  obtain ⟨i,a,hi,ha,t⟩ := h.2.2.2 m hm
  exact ⟨_,(succIff d m _).mpr rfl,_,_,i,a,vals m (by omega),vals _ hm,hi,ha,t⟩

section Formulas
variable {α : Type}
local notation "v4" => some (some (some (some none)))

def stepF (j F p i a q : α) : Form α :=
  Core.exist (Core.exist (Core.exist
    (Core.eval (s₃ F) (s₃ p) v2 ⊓ (Core.eval v2 (s₃ i) v1 ⊓
      (Core.pair (s₃ a) v0 v1 ⊓ Core.eval (s₃ j) (s₃ q) v0)))))

theorem stepReal (j F p i a q : α) (v : α → W) :
    @Formula.Realize L W (Core.interpret E) α (stepF j F p i a q) v ↔
      step (v j) (v F) (v p) (v i) (v a) (v q) := by
  let _ := Core.interpret E
  simp only [stepF,existClause,Formula.realize_inf,realEval,pairReal,Option.elim]
  rfl

def tickF (l j F S T f r : α) : Form α :=
  Core.exist (Core.successor (some r) v0 ⊓
    Core.exist (Core.exist (Core.exist (Core.exist
      (Core.eval (s₅ f) (s₅ r) v3 ⊓ (Core.eval (s₅ f) v4 v2 ⊓
       (ChainCondition.Data.hitF (s₅ S) (s₅ l) (s₅ r) v1 ⊓
        (ChainCondition.Data.hitF (s₅ T) (s₅ l) (s₅ r) v0 ⊓
          stepF (s₅ j) (s₅ F) v3 v1 v0 v2))))))))

theorem tickReal (d : ChainCondition.Data W k) (l j F S T f r : α) (v : α → W) :
    @Formula.Realize L W (Core.interpret E) α (tickF l j F S T f r) v ↔
      tick (v l) (v j) (v F) (v S) (v T) (v f) (v r) := by
  let _ := Core.interpret E
  simp only [tickF,Core.successor,existClause,univClause,Formula.realize_inf,
    Formula.realize_iff,Formula.realize_sup,realEval,memReal,eqReal,hitReal d.tr d.zf,
    stepReal,Option.elim]
  rfl

def domainF (l S N : α) : Form α :=
  Core.univ ((Core.exist (ChainCondition.Data.hitF (s₂ S) (s₂ l) v1 v0)).iff
    (Core.mem v0 (some N)))

def functionalF (f : α) : Form α :=
  Core.univ (Core.univ (Core.univ
    ((Core.eval (s₃ f) v2 v1).imp ((Core.eval (s₃ f) v2 v0).imp (Core.eq v1 v0)))))

def traceF (O Z l j F o S T p : α) : Form α :=
  Core.bex O (domainF (some l) (some S) v0 ⊓
    (domainF (some l) (some T) v0 ⊓
    Core.exist (functionalF v0 ⊓ (Core.eval v0 (s₂ Z) (s₂ o) ⊓
      (Core.eval v0 v1 (s₂ p) ⊓
       Core.ball v1 (tickF (s₃ l) (s₃ j) (s₃ F) (s₃ S) (s₃ T) v1 v0))))))

theorem traceReal (d : ChainCondition.Data W k) (O Z l j F o S T p : α) (v : α → W) :
    @Formula.Realize L W (Core.interpret E) α (traceF O Z l j F o S T p) v ↔
      trace (v O) (v Z) (v l) (v j) (v F) (v o) (v S) (v T) (v p) := by
  let _ := Core.interpret E
  simp only [traceF,domainF,functionalF,Core.bex,Core.ball,existClause,univClause,
    Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,realEval,memReal,
    eqReal,hitReal d.tr d.zf,tickReal d,Option.elim]
  rfl
end Formulas

open private relation from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03
open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
open private topOf from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Products

variable {A B T U D S : W}

def label (l j F o a b : W) :=
  ∃ t : W, ∃ n x, Run l j F o a.val t.val n x ∧ kuratowski E (x n) t b

theorem labelGraph (d : ChainCondition.Data W k) (ea : A.val = product {l.val})
    (et : T.val = sequences l.val) (D j F o : W) :
    ∃ f, (∀ z, E z f → ∃ a, E a T ∧ ∃ b, kuratowski E a b z) ∧
      ∀ a b, graphValue E f a b ↔ E a T ∧ E b D ∧ label l j F o a b := by
  let _ := Core.interpret E
  let H := fun a b => ∃ t, E t A ∧ ∃ p, kuratowski E p t b ∧
    trace d.o (numeral d 0) l j F o a t p
  obtain ⟨f,sub,val⟩ := relation d.zf T D H (k := 7)
    (Core.bex (s₂ 0) (Core.exist (Core.pair v0 v1 v2 ⊓
      traceF (s₄ 1) (s₄ 2) (s₄ 3) (s₄ 4) (s₄ 5) (s₄ 6) v3 v1 v0)))
    ![A,d.o,numeral d 0,l,j,F,o] (by
      intro a b
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal]
      refine exists_congr fun t => and_congr_right' (exists_congr fun p => and_congr ?_ ?_)
      · exact (graphFormulas E _ v0 v1 v2).1
      exact traceReal d (s₄ 1) (s₄ 2) (s₄ 3) (s₄ 4) (s₄ 5) (s₄ 6) v3 v1 v0 _)
  refine ⟨f,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,b,_,e⟩ := sub z hz
    exact ⟨a,ha,b,e⟩
  intro a b
  refine (val a b).trans ?_
  apply and_congr_right
  intro ha
  have hs : a.val ∈ product {l.val} :=
    (ZFSet.mem_sep.mp (show a.val ∈ sequences l.val from et ▸ (show a.val ∈ T.val from ha))).1
  apply and_congr_right'
  constructor
  · rintro ⟨t,ht,p,e,h⟩
    have ht' : t.val ∈ product {l.val} := ea ▸ (show t.val ∈ A.val from ht)
    obtain ⟨n,x,g,rfl⟩ := (traceIff d hs ht').mp h
    exact ⟨t,n,x,g,e⟩
  rintro ⟨t,n,x,g,e⟩
  exact ⟨t,show t.val ∈ A.val by rw [ea]; exact g.2.1.1,
    _,e,(traceIff d hs g.2.1.1).mpr ⟨_,_,g,rfl⟩⟩

theorem orderIff (d : ChainCondition.Data W k) {X Y a b : W} (ey : Y.val = order X.val)
    (ha : E a X) (hb : E b X) : graphValue E Y a b ↔ b.val ⊆ a.val := by
  rw [(inclLift d.tr).graph]
  change ForceData.stronger Y.val a.val b.val ↔ _
  rw [ey,stronger_iff]
  exact ⟨fun h => h.2.2,fun h => ⟨ha,hb,h⟩⟩

theorem labelUnique (M : Machine P R l j F) (d : ChainCondition.Data W k)
    {a b c : W} (u : label l j F o a b) (v : label l j F o a c) : b = c := by
  obtain ⟨s,n,x,h,e⟩ := u
  obtain ⟨t,m,y,g,f⟩ := v
  obtain ⟨nm,eq,st⟩ := Run.forward M h g (fun _ z => z)
  obtain ⟨mn,_,ts⟩ := Run.forward M g h (fun _ z => z)
  obtain rfl := le_antisymm nm mn
  obtain rfl : s = t := Subtype.ext (ZFSet.ext fun _ => ⟨fun hz => st hz,fun hz => ts hz⟩)
  rw [eq] at e
  exact Arithmetic.peq d.zf e f

theorem labelOrder (d : ChainCondition.Data W k) (M : Machine P R l j F)
    (po : Core.Forcing.isPreorder E P R) (ho : E o P)
    (ea : A.val = product {l.val}) (eb : B.val = order A.val)
    (rect : Products.rectangle W P R A B D S)
    {a b c e : W} (hb : E b D) (he : E e D)
    (u : label l j F o a b) (v : label l j F o c e) :
    c.val ⊆ a.val ↔ graphValue E S b e := by
  obtain ⟨s,n,x,h,r⟩ := u
  obtain ⟨t,m,y,g,f⟩ := v
  have hs : s.val ∈ A.val := by rw [ea]; exact h.2.1.1
  have ht : t.val ∈ A.val := by rw [ea]; exact g.2.1.1
  rw [rect.2.2 _ _ _ _ _ _ hb he r f,orderIff d eb (a := s) (b := t) hs ht]
  constructor
  · intro sub
    obtain ⟨le,eq,sub'⟩ := Run.forward M g h sub
    rw [eq]
    exact ⟨Run.mono M po ho h _ _ le le_rfl,sub'⟩
  exact fun h' => Run.reflect M po ho g h h'.2 h'.1

theorem embedding (d : ChainCondition.Data W k) (M : Machine P R l j F)
    (po : Core.Forcing.isPreorder E P R) (topP : Core.Forcing.greatest E P R o)
    (gj : graphOn E j P) (into : ∀ a b, graphValue E j a b → E b l)
    (ea : A.val = product {l.val}) (eb : B.val = order A.val)
    (et : T.val = sequences l.val) (eu : U.val = order T.val)
    (pre : Core.Forcing.isPreorder E T U)
    (rect : Products.rectangle W P R A B D S) :
    ∃ f, Dense.Emb E T U D S f := by
  obtain ⟨f,sub,val⟩ := labelGraph d ea et D j F o
  have dst {s t n x} (h : Run l j F o s t n x) :
      ∃ w b : W, w.val = t ∧ E b D ∧ kuratowski E (x n) w b := by
    have ht : t ∈ A.val := by rw [ea]; exact h.2.1.1
    let w : W := ⟨_,d.down ht⟩
    obtain ⟨b,e,_⟩ := pairExists E d.zf (x n) w
    exact ⟨w,b,rfl,(rect.1 b).mpr ⟨_,Run.state M topP.1 h _ le_rfl,w,ht,e⟩,e⟩
  have total (a) (ha : E a T) : ∃! b, graphValue E f a b := by
    obtain ⟨n,hs⟩ := levels.mp (show a.val ∈ sequences l.val by rw [← et]; exact ha)
    obtain ⟨t,x,h⟩ := totalRun d M topP.1 hs
    obtain ⟨w,b,rfl,hb,e⟩ := dst h
    have lab : label l j F o a b := ⟨w,n,x,h,e⟩
    exact ⟨b,(val a b).mpr ⟨ha,hb,lab⟩,fun c g =>
      labelUnique M d ((val a c).mp g).2.2 lab⟩
  refine ⟨f,pre,rect.2.1,⟨⟨fun a => ⟨fun ha => (total a ha).exists,
    fun ⟨_,e⟩ => ((val ..).mp e).1⟩,total⟩,sub⟩,fun e => ((val ..).mp e).2.1,?_,?_⟩
  · intro a b c z ab cz
    obtain ⟨ha,hb,h⟩ := (val ..).mp ab
    obtain ⟨hc,hz,g⟩ := (val ..).mp cz
    exact (orderIff d eu ha hc).trans (labelOrder d M po topP.1 ea eb rect hb hz h g)
  intro b hb
  obtain ⟨p,hp,u,hu,e⟩ := (rect.1 b).mp hb
  obtain ⟨s,t,n,x,h,inc,le⟩ := denseRun d M po topP.1 gj into hp (topP.2 p hp)
    (show u.val ∈ product {l.val} by rw [← ea]; exact hu)
  obtain ⟨w,c,rfl,hc,r⟩ := dst h
  have hs : s ∈ T.val := by rw [et]; exact levels.mpr ⟨_,h.1⟩
  let a : W := ⟨_,d.down hs⟩
  have hw : E w A := by change w.val ∈ A.val; rw [ea]; exact h.2.1.1
  exact ⟨a,c,(val ..).mpr ⟨hs,hc,w,n,x,h,r⟩,
    (rect.2.2 _ _ _ _ _ _ hc hb r e).mpr ⟨le,(orderIff d eb hw hu).mpr inc⟩⟩

theorem result : Expected.result.{u} := by
  intro W _ κ l P R o c hl reg forc sm
  obtain ⟨d⟩ := ChainCondition.getData (k := ⟨κ,c.2.choose⟩) c
  have po := preorder W P R o.val forc
  obtain ⟨j,F,gj,into,M⟩ := machineExists d po reg (ZFSet.mem_sep.mp hl).2.2 sm
  obtain ⟨A,B,T,U,ea,eb,et,eu,pre⟩ := carriers c l hl
  exact ⟨A,B,T,U,ea,eb,et,eu,fun _ _ rect =>
    embedding d M po (topOf (o := o) forc) gj into ea eb et eu pre rect⟩

end PC2D1.FND06.AbsorptionTree
