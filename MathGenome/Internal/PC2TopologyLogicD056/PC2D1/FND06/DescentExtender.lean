import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentExtender
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase

open JointFoundations.FND02 FirstOrder.Language
namespace PC2D1.FND06.DescentExtender
open PreExtender ExtenderTruth ChangeBase OrdCode Image Core
universe u
noncomputable section
variable {α : Type} {M Q : Type u} {B : Base M Q}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "↑₇" x:max => some (some (some (some (some (some (some x))))))

def paired (r : M → M → Prop) (l x y z : M) :=
  r z l ∧ ∃ f g, Valid r l (entry r forward f g) ∧ entry r forward f g x y z

theorem pairedR (r : M → M → Prop) (l x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (pairF forward l x y z) s ↔
      paired r (s l) (s x) (s y) (s z) := by
  let _ := Core.interpret r
  simp only [pairF,Formula.realize_inf,memR,existClause,validR,entryR,Option.elim,paired]

theorem pairedLarge (Z : SupportFragment B) (x y z : B.Lg) :
    paired B.r B.support x.val y.val z.val ↔ z = B.large.pair x y := by
  let s := ![B.support,x.val,y.val,z.val]
  exact (pairedR B.r 0 1 2 3 s).symm.trans
    ((pairR Z.2 (supportPresentation Z) 0 1 2 3 s rfl x y rfl rfl).trans Subtype.ext_iff.symm)

theorem fnR (r : M → M → Prop) [Nonempty M] (a b : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (Core.functionGraph a b) s ↔
      graphOn r (s a) (s b) := (graphFormulas r s a b a).2.2.1

def hitF (up : Bool) (g A i y : α) : Form α :=
  Core.exist (Core.eval (some A) (some i) v0 ⊓
    (if up then Core.exist (Core.exist
      (Core.eval (↑₃ g) v1 v0 ⊓ (Core.mem (↑₃ y) v0 ⊓
        Core.univ ((Core.mem v0 v3).iff (Core.mem v0 v2)))))
    else Core.mem (some y) v0))

def hit (r : M → M → Prop) (up : Bool) (g A i y : M) :=
  ∃ a, graphValue r A i a ∧
    (if up then ∃ x d, graphValue r g x d ∧ r y d ∧ ∀ t, r t a ↔ r t x
    else r y a)

theorem hitR (r : M → M → Prop) [Nonempty M] (up : Bool) (g A i y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (hitF up g A i y) s ↔
      hit r up (s g) (s A) (s i) (s y) := by
  let _ := Core.interpret r
  cases up <;> simp only [hitF,hit, Bool.false_eq_true,ite_false,ite_true,existClause,
    Formula.realize_inf,evalReal,univClause,Formula.realize_iff,memR,Option.elim]

def branchF (up : Bool) (g A w a l : α) : Form α :=
  Core.exist (Core.exist (Core.functionGraph v1 (↑₂ w) ⊓ (Core.functionGraph v0 (↑₂ w) ⊓
    Core.ball (↑₂ w) (Core.bex (↑₃ a) (Core.bex (some (↑₃ a))
      (Core.eval v4 v2 v1 ⊓ (Core.eval v3 v2 v0 ⊓ (hitF up (↑₅ g) (↑₅ A) v2 v0 ⊓
       ((Core.univ (Core.mem v0 v3).not).imp (Core.eq v0 v1) ⊓
        Core.univ ((Core.univ ((Core.mem v0 v4).iff (Core.mem v0 v1 ⊔ Core.eq v0 v1))).imp
          (Core.bex (some (↑₅ a)) (Core.eval (some v4) v1 v0 ⊓
            pairF forward (↑₇ l) v0 v3 v2))))))))))))

def rawBranch (r : M → M → Prop) (up : Bool) (g A w a l : M) :=
  ∃ b c, graphOn r b w ∧ graphOn r c w ∧
    ∀ i, r i w → ∃ x, r x a ∧ ∃ y, r y a ∧
      graphValue r b i x ∧ graphValue r c i y ∧ hit r up g A i y ∧
      ((∀ j, ¬ r j i) → y = x) ∧
      ∀ j, (∀ z, r z i ↔ r z j ∨ z = j) →
        ∃ p, r p a ∧ graphValue r c j p ∧ paired r l p x y

theorem branchR (r : M → M → Prop) [Nonempty M] (up : Bool) (g A w a l : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (branchF up g A w a l) s ↔
      rawBranch r up (s g) (s A) (s w) (s a) (s l) := by
  let _ := Core.interpret r
  simp only [branchF,Core.ball,Core.bex,existClause,Formula.realize_inf,fnR,
    univClause,Formula.realize_imp,memR,evalReal,hitR,Formula.realize_not,
    eqR,Formula.realize_iff,Formula.realize_sup,pairedR,Option.elim]
  rfl

theorem branchIff {r : M → M → Prop} {a l g A w : M} {up : Bool}
    (C : Coding r a) (test : M → Below r a → Prop)
    (t : ∀ i y, hit r up g A i y.val ↔ test i y)
    (p : ∀ x y z : Below r a, paired r l x.val y.val z.val ↔ z = C.pair x y) :
    rawBranch r up g A w a l ↔ Branch C w test := by
  unfold rawBranch Branch
  refine exists_congr fun b => exists_congr fun c => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨x,hx,y,hy,v,u,m,e,k⟩
    refine ⟨⟨x,hx⟩,⟨y,hy⟩,v,u,(t i ⟨y,hy⟩).mp m,fun h => Subtype.ext (e h),?_⟩
    intro j hj
    obtain ⟨d,hd,o,q⟩ := k j hj
    exact ⟨⟨d,hd⟩,o,(p ⟨d,hd⟩ ⟨x,hx⟩ ⟨y,hy⟩).mp q⟩
  · rintro ⟨x,y,v,u,m,e,k⟩
    refine ⟨_,x.property,_,y.property,v,u,(t i y).mpr m,fun h => congrArg Subtype.val (e h),?_⟩
    intro j hj
    obtain ⟨d,o,q⟩ := k j hj
    exact ⟨_,d.property,o,(p d x y).mpr q⟩

variable {E : Short (supplier B)} {g : M}

theorem inputNames (a : M) :
    (∀ z, B.r z a → B.r z B.κ) ↔ ∃ X : (supplier B).Input, Names a X.val := by
  constructor
  · intro h
    exact ⟨⟨{i | B.r i.val a},a,h,fun _ => Iff.rfl⟩,h,fun _ => Iff.rfl⟩
  · rintro ⟨_,h⟩
    exact h.1

theorem hitLarge (G : Graph E g) (A i : M) (y : B.Lg) :
    hit B.r true g A i y.val ↔
    ∃ a, graphValue B.r A i a ∧ ∃ X : (supplier B).Input, Names a X.val ∧ y ∈ E.image X := by
  simp only [hit,ite_true]
  constructor
  · rintro ⟨a,v,x,d,h,m,e⟩
    obtain ⟨X,hx,hd⟩ := (goodOf G).2 x d h
    exact ⟨a,v,X,⟨fun z hz => hx.1 z ((e z).mp hz),fun z =>
      (e z.val).trans (hx.2 z)⟩,(hd.2 y).mp m⟩
  · rintro ⟨a,v,X,ha,m⟩
    obtain ⟨x,d,hx,hd,h⟩ := G.1 X
    refine ⟨a,v,x,d,h,(hd.2 y).mpr m,fun z => ⟨fun u => ?_,fun u => ?_⟩⟩
    · exact (hx.2 ⟨z,ha.1 z u⟩).mpr ((ha.2 ⟨z,ha.1 z u⟩).mp u)
    · exact (ha.2 ⟨z,hx.1 z u⟩).mpr ((hx.2 ⟨z,hx.1 z u⟩).mp u)

def omegaF (w : α) : Form α := Formula.relabel (fun _ => w) (Core.Choice.leastInductive ())

theorem omegaR (r : M → M → Prop) [Nonempty M] (w : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (omegaF w) s ↔
      Core.satisfies r (Core.Choice.leastInductive ()) (fun _ => s w) := by
  let _ := Core.interpret r
  unfold omegaF Core.satisfies
  rw [Formula.realize_relabel]
  rfl

def completeF (k l g : α) : Form α :=
  Core.exist (omegaF v0 ⊓ Core.univ ((Core.functionGraph v0 v1).imp
    ((Core.ball v1 (Core.exist (Core.eval v2 v1 v0 ⊓
      Core.ball v0 (Core.mem v0 (↑₅ k))))).imp
        ((branchF true (↑₂ g) v0 v1 (↑₂ l) (↑₂ l)).imp
          (branchF false (↑₂ g) v0 v1 (↑₂ k) (↑₂ l))))))

theorem completeReal (Z : SupportFragment B) (G : Graph E g) :
    Core.truth B.r (completeF (0 : Fin 3) 1 2) ![B.κ,B.support,g] ↔
      InternalComplete E := by
  let _ : Nonempty M := ⟨g⟩
  let _ := Core.interpret B.r
  simp only [Core.truth,completeF,existClause,Formula.realize_inf,omegaR,univClause,
    Formula.realize_imp,fnR,Core.ball,evalReal,memR,branchR,Option.elim]
  unfold InternalComplete
  refine exists_congr fun w => and_congr_right fun _ => forall_congr' fun A =>
    imp_congr_right fun _ => imp_congr ?_ (imp_congr ?_ ?_)
  · exact forall_congr' fun i => imp_congr_right fun _ => exists_congr fun a =>
      and_congr_right fun _ => inputNames (B := B) a
  · exact branchIff B.large _ (hitLarge G A) (pairedLarge Z)
  · apply branchIff B.small
    · intro i y
      simp only [hit,Bool.false_eq_true,ite_false]
      rfl
    · intro x y z
      refine (pairedLarge Z (B.lift x) (B.lift y) (B.lift z)).trans ?_
      rw [Subtype.ext_iff,Subtype.ext_iff,B.restrictPair]
      rfl

theorem inhabitedCritical (B : Base M Q) (g : M) :
    Core.truth B.r (Core.exist (Core.mem none (some (0 : Fin 3)))) ![B.κ,B.support,g] ↔
      ∃ x, B.r x B.κ := by
  let _ : Nonempty M := ⟨g⟩
  let _ := Core.interpret B.r
  simp only [Core.truth,existClause,memR,Option.elim]
  rfl

theorem reflect : expected.{u} := by
  intro X Y S P B C _ _ _ _ π σ sq F g hg
  have hc : Graph F.toShort (σ g) := hg.symm ▸ F.codes
  have hs := (moveShape sq g).mpr (shapeOf hc)
  obtain ⟨w,G⟩ := buildAction hs
  let a : (supplier C).Lg := ⟨C.κ,C.lt⟩
  obtain ⟨t,_⟩ := point (E := F.toShort) (F.laws.top 1) (a := fun _ => a) trivial
  obtain ⟨x,hx⟩ := (inhabitedCritical B g).mp
    ((moveThree sq _ g).mpr ((inhabitedCritical C (σ g)).mpr ⟨_,(t 0).property⟩))
  have law : ∀ {n} (p : Rule n), Obeys B w p := by
    intro n p
    exact (schemeIff sq.supply G p).mp
      ((moveScheme sq G (goodOf hc) (formula p)).mpr
        ((schemeIff sq.supply' (goodOf hc) p).mpr (obeys F.toShort p)))
  obtain ⟨e,he⟩ := recover G hs ⟨x,hx⟩ law
  have complete : InternalComplete e := (completeReal sq.supply he).mp
    ((moveThree sq _ g).mpr ((completeReal sq.supply' hc).mpr F.complete))
  exact ⟨⟨e,g,he,complete⟩,rfl⟩

end
end PC2D1.FND06.DescentExtender
