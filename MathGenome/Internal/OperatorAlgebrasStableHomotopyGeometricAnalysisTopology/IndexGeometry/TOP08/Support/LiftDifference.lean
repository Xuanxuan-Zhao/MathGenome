import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftGeometricClasses
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftWhitneyJoin
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftDifference
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP08.Difference
open Ordered Stable
set_option backward.isDefEq.respectTransparency false

theorem rotation : Rotation := by
  intro Y E F T _ _ _ _ _ N v u w c hv hu hw nv nu hc
  let a := fun t : I => Real.cos (Real.pi / 2 * t.val)
  let b := fun t : I => Real.sin (Real.pi / 2 * t.val)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have unit (t : I) : a t ^ 2 + b t ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  refine ⟨a,b,ha,hb,unit,?_,?_,?_,?_⟩
  · exact (hc.comp (continuous_snd.prodMk ((((ha.comp continuous_fst).smul
      (hv.comp continuous_snd)).sub ((hb.comp continuous_fst).smul
      (hu.comp continuous_snd))).prodMk (hw.comp continuous_snd)))).prodMk
      (((hb.comp continuous_fst).smul (hv.comp continuous_snd)).add
        ((ha.comp continuous_fst).smul (hu.comp continuous_snd)))
  · intro y; simp [a,b]
  · intro y; simp [a,b]
  intro t y
  refine ⟨(N y).sub_mem ((N y).smul_mem _ (nv y)) ((N y).smul_mem _ (nu y)),
    (N y).add_mem ((N y).smul_mem _ (nv y)) ((N y).smul_mem _ (nu y)), ?_⟩
  constructor
  · rintro ⟨p,q⟩
    constructor
    · calc
        v y = (a t ^ 2 + b t ^ 2) • v y := by rw [unit,one_smul]
        _ = a t • (a t • v y - b t • u y) + b t • (b t • v y + a t • u y) := by module
        _ = 0 := by rw [p,q,smul_zero,smul_zero,add_zero]
    · calc
        u y = (a t ^ 2 + b t ^ 2) • u y := by rw [unit,one_smul]
        _ = a t • (b t • v y + a t • u y) - b t • (a t • v y - b t • u y) := by module
        _ = 0 := by rw [p,q,smul_zero,smul_zero,sub_zero]
  · rintro ⟨p,q⟩; simp [p,q]

open FamilyExtension SSet.modelCategoryQuillen
open private ends endpoint from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
open private edge edge_nat squareFill unique swap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftTowerShift

variable {X V G : Base} {j : V ⟶ G} {s t : X ⟶ G} [KanComplex G]

private def Moves (i k : Fin 2) (P : X ⊗ Δ[1] ⟶ G) (a : Lift j s) (b : Lift j t) : Prop :=
  a.vector = b.vector ∧ ∃ H : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ G,
    edge i ≫ H = a.path ∧ edge k ≫ H = b.path ∧
    (ι₀ : X ⟶ _) ▷ Δ[1] ≫ H = fst _ _ ≫ a.vector ≫ j ∧
    (ι₁ : X ⟶ _) ▷ Δ[1] ≫ H = P

omit [KanComplex G] in
private lemma flipMove {i k : Fin 2} {P : X ⊗ Δ[1] ⟶ G} {a : Lift j s} {b : Lift j t}
    (h : Moves i k P a b) : Moves k i P b a := by
  obtain ⟨e,H,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨e.symm,H,h₂,h₁,by rw [← e,h₃],h₄⟩

private lemma move (i k : Fin 2) (P : X ⊗ Δ[1] ⟶ G)
    (hi : edge i ≫ P = s) (hk : edge k ≫ P = t) (a : Lift j s) :
    ∃ b : Lift j t, Moves i k P a b := by
  obtain ⟨H,h,d₀,d₁⟩ := squareFill i a.path (fst _ _ ≫ a.vector ≫ j) P
    a.start (a.finish.trans hi.symm)
  refine ⟨⟨a.vector,edge k ≫ H,?_,?_⟩,rfl,H,h,rfl,d₀,d₁⟩
  · rw [← Category.assoc,edge_nat,Category.assoc,d₀]; rfl
  · rw [← Category.assoc,edge_nat,Category.assoc,d₁,hk]

private lemma moveUnique {i k : Fin 2} {P : X ⊗ Δ[1] ⟶ G}
    {a : Lift j s} {b c : Lift j t} (hb : Moves i k P a b) (hc : Moves i k P a c) :
    Connects b c := by
  obtain ⟨eb,B,hB,gB,uB,vB⟩ := hb
  obtain ⟨ec,C,hC,gC,uC,vC⟩ := hc
  have := Telescope.monoEnds X
  obtain ⟨H,h₀,h₁,d⟩ := unique i (X ◁ ends) B C (hB.trans hC.symm)
    (Telescope.pair_ext (uB.trans uC.symm) (vB.trans vC.symm))
  let K := (edge k : X ⊗ Δ[1] ⟶ _) ▷ Δ[1] ≫ H
  have rel (l : Fin 2) :
      (edge l : X ⟶ _) ▷ Δ[1] ≫ K = fst _ _ ≫ edge l ≫ b.path := by
    rw [← gB]
    exact congrArg (((endpoint l : X ⟶ _) ≫ edge k) ▷ Δ[1] ≫ ·)
      d |>.trans (by rfl)
  refine ⟨⟨fst _ _ ≫ a.vector,swap X ≫ K,?_,?_⟩,by simp [eb],by simp [ec],?_,?_⟩
  · exact (rel 0).trans (by rw [show (edge 0 : X ⟶ _) = ι₀ from rfl,b.start,eb,Category.assoc])
  · exact (rel 1).trans (by rw [show (edge 1 : X ⟶ _) = ι₁ from rfl,b.finish])
  · change ι₀ ≫ K = b.path
    unfold K
    rw [← Category.assoc,ι₀_comp,Category.assoc,h₀,gB]
  · change ι₁ ≫ K = c.path
    unfold K
    rw [← Category.assoc,ι₁_comp,Category.assoc,h₁,gC]

omit [KanComplex G] in
private lemma restrictMove {Y : Base} {i k : Fin 2} {P : X ⊗ Δ[1] ⟶ G}
    {a : Lift j s} {b : Lift j t} (h : Moves i k P a b) (f : Y ⟶ X) :
    Moves i k (f ▷ Δ[1] ≫ P) (a.res f) (b.res f) := by
  obtain ⟨e,H,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨congrArg (f ≫ ·) e,(f ▷ Δ[1]) ▷ Δ[1] ≫ H,?_,?_,?_,?_⟩
  · rw [← Category.assoc,← edge_nat,Category.assoc,h₁]; rfl
  · rw [← Category.assoc,← edge_nat,Category.assoc,h₂]; rfl
  · rw [← comp_whiskerRight_assoc,ι₀_comp,comp_whiskerRight_assoc,h₃,
      whiskerRight_fst_assoc,← Category.assoc f]; rfl
  · rw [← comp_whiskerRight_assoc,ι₁_comp,comp_whiskerRight_assoc,h₄]

omit [KanComplex G] in
private lemma endMove {i k : Fin 2} {P : X ⊗ Δ[1] ⟶ G}
    {a : Lift j (fst X Δ[1] ≫ s)} {b : Lift j (fst X Δ[1] ≫ t)}
    (h : Moves i k (fst X Δ[1] ▷ Δ[1] ≫ P) a b)
    (f : X ⟶ X ⊗ Δ[1]) (hf : f ≫ fst _ _ = 𝟙 X)
    (l : Lift j s) (hv : f ≫ a.vector = l.vector) (hp : f ▷ Δ[1] ≫ a.path = l.path) :
    ∃ r : Lift j t, Moves i k P l r ∧ f ≫ b.vector = r.vector ∧ f ▷ Δ[1] ≫ b.path = r.path := by
  obtain ⟨e,H,h₁,h₂,h₃,h₄⟩ := restrictMove h f
  simp only [Lift.res,← comp_whiskerRight_assoc,hf,id_whiskerRight,Category.id_comp,hv,hp] at e h₁ h₂ h₃ h₄
  refine ⟨⟨f ≫ b.vector,f ▷ Δ[1] ≫ b.path,?_,?_⟩,⟨e,H,h₁,h₂,h₃,h₄⟩,rfl,rfl⟩
  · rw [← Category.assoc,ι₀_comp,Category.assoc,b.start,Category.assoc]
  · rw [← Category.assoc,ι₁_comp,Category.assoc,b.finish,← Category.assoc,hf,Category.id_comp]

private lemma respects (i k : Fin 2) (P : X ⊗ Δ[1] ⟶ G)
    (hi : edge i ≫ P = s) (hk : edge k ≫ P = t)
    {a a' : Lift j s} {b b' : Lift j t} (h : Moves i k P a b) (h' : Moves i k P a' b')
    (c : Connects a a') : (Quot.mk Connects b : LClasses j t) = Quot.mk _ b' := by
  obtain ⟨d,d₀,d₁,p₀,p₁⟩ := c
  obtain ⟨z,hz⟩ := move i k (fst X Δ[1] ▷ Δ[1] ≫ P)
    (show _ = fst _ _ ≫ s by rw [← Category.assoc,← edge_nat,Category.assoc,hi])
    (show _ = fst _ _ ≫ t by rw [← Category.assoc,← edge_nat,Category.assoc,hk]) d
  obtain ⟨l,hl,vl,pl⟩ := endMove hz ι₀ (ι₀_fst _) a d₀ p₀
  obtain ⟨r,hr,vr,pr⟩ := endMove hz ι₁ (ι₁_fst _) a' d₁ p₁
  exact (Quot.sound (moveUnique h hl)).trans ((Quot.sound
    (show Connects l r from ⟨z,vl,vr,pl,pr⟩)).trans (Quot.sound (moveUnique hr h')))

private lemma inducedMove (i k : Fin 2) (P : X ⊗ Δ[1] ⟶ G)
    (hi : edge i ≫ P = s) (hk : edge k ≫ P = t) (j : V ⟶ G) :
    ∃ F : LClasses j s → LClasses j t, ∀ a b, Moves i k P (a : Lift j s) (b : Lift j t) →
      F (Quot.mk _ a) = Quot.mk _ b := by
  choose f hf using fun a : Lift j s => move i k P hi hk a
  refine ⟨Quot.lift (fun a => Quot.mk _ (f a))
    (fun a b h => respects i k P hi hk (hf a) (hf b) h),?_⟩
  intro a b h
  exact Quot.sound (moveUnique (hf a) h)

theorem change : Change := by
  intro X V G j _ s t P hi hk
  obtain ⟨F,hF⟩ := inducedMove 0 1 P hi hk j
  obtain ⟨R,hR⟩ := inducedMove 1 0 P hk hi j
  refine ⟨⟨F,R,?_,?_⟩,move 0 1 P hi hk,?_,hF⟩
  · intro x
    induction x using Quot.inductionOn with
    | h a =>
      obtain ⟨b,h⟩ := move 0 1 P hi hk a
      rw [hF a b h,hR b a (flipMove h)]
  · intro x
    induction x using Quot.inductionOn with
    | h b =>
      obtain ⟨a,h⟩ := move 1 0 P hk hi b
      rw [hR b a h,hF a b (flipMove h)]
  · intro b
    obtain ⟨a,h⟩ := move 1 0 P hk hi b
    exact ⟨a,flipMove h⟩

private def meet (X : Base) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] where
  app m := ↾fun x => (x.1.1, stdSimplex.objMk
    (stdSimplex.asOrderHom x.1.2 ⊓ stdSimplex.asOrderHom x.2))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

omit [KanComplex G] in
private lemma unitMove (r : Lift j s) : Along r.path (identityLift j r.vector) r := by
  refine ⟨rfl,meet X ≫ r.path,?_,?_,?_,?_⟩
  all_goals rw [← Category.assoc]
  · change _ = fst _ _ ≫ r.vector ≫ j
    rw [← r.start,← Category.assoc]
    congr 1
    apply NatTrans.ext
    funext m
    obtain ⟨⟨m⟩⟩ := m
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    apply Prod.ext
    · rfl
    apply SSet.stdSimplex.ext
    intro l
    exact (show ∀ z : Fin 2, min z 0 = 0 by decide) (t l)
  · suffices ι₁ ≫ meet X = 𝟙 _ by rw [this,Category.id_comp]
    apply NatTrans.ext
    funext m
    obtain ⟨⟨m⟩⟩ := m
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    apply Prod.ext
    · rfl
    apply SSet.stdSimplex.ext
    intro l
    exact (show ∀ z : Fin 2, min z 1 = z by decide) (t l)
  · change _ = fst _ _ ≫ r.vector ≫ j
    rw [← r.start,← Category.assoc]
    congr 1
  · suffices (ι₁ : X ⟶ _) ▷ Δ[1] ≫ meet X = 𝟙 _ by rw [this,Category.id_comp]
    apply NatTrans.ext
    funext m
    obtain ⟨⟨m⟩⟩ := m
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    apply Prod.ext
    · rfl
    apply SSet.stdSimplex.ext
    intro l
    exact (show ∀ z : Fin 2, min 1 z = z by decide) (t l)

theorem reference : Reference := by
  intro X V G j _ s r
  obtain ⟨e,_,h,he⟩ := change j r.path r.start r.finish
  refine ⟨e,he _ _ (unitMove r),?_⟩
  intro b
  obtain ⟨a,ha⟩ := h b
  exact ⟨a,ha,he _ _ ha⟩

namespace Stages
open private congrConnects from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.StableReduction
open Comparison Extension
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {s : X ⟶ Stable.BG t}

abbrev tower (k : vectorStages U ⟶ compactStages t) := Functor.whiskerLeft reindex k

abbrev AtRank (π : ∀ n, E n ⟶ sphereStage n) (k : vectorStages U ⟶ compactStages t)
    (n : ULift.{1} ℕ) (f : X ⟶ (reindex ⋙ compactStages t).obj n) :=
  Quot (Concordant (π := π (n.down+1)) (J := (tower k).app n) (z := f))

/-- A geometric representative at a finite rank. The order and sphere
family are those in the classifying tower for J. -/
structure Representative (π : ∀ n, E n ⟶ sphereStage n)
    (k : vectorStages U ⟶ compactStages t) (s : X ⟶ Stable.BG t) where
  n : ULift.{1} ℕ
  f : X ⟶ (reindex ⋙ compactStages t).obj n
  agrees : f ≫ colimit.ι (reindex ⋙ compactStages t) n = s
  data : AtRank π k n f

variable (h : TransitionData t E π)
include h

def compareAt (k : vectorStages U ⟶ compactStages t)
    (n : ULift.{1} ℕ) (f : X ⟶ (reindex ⋙ compactStages t).obj n) :
    LClasses ((tower k).app n) f ≃ AtRank π k n f :=
  (Comparison.classes (h.1 (n.down+1)) ((tower k).app n) f).choose

lemma compareAt_mk (n : ULift.{1} ℕ) (f : X ⟶ (reindex ⋙ compactStages t).obj n)
    (l : Lift ((tower k).app n) f) (a : Comparison.Reduction (π (n.down+1)) ((tower k).app n) f)
    (ha : Records l a) : compareAt h k n f (Quot.mk _ l) = Quot.mk _ a :=
  (Comparison.classes (h.1 (n.down+1)) ((tower k).app n) f).choose_spec l a ha

def convertRep (a : Rep (tower k) s) : Representative π k s :=
  ⟨a.index,a.ref,a.over,compareAt h k a.index a.ref (Quot.mk _ a.data)⟩

lemma surj : Function.Surjective (convertRep (k := k) (s := s) h) := by
  rintro ⟨n,f,w,d⟩
  obtain ⟨q,hq⟩ := (compareAt h k n f).surjective d
  induction q using Quot.inductionOn with
  | h l => exact ⟨⟨n,f,w,l⟩,by unfold convertRep; dsimp only; rw [hq]⟩

def TogetherAt (a b : Representative π k s) : Prop :=
  ∃ l m : Rep (tower k) s, convertRep h l = a ∧ convertRep h m = b ∧ Together l m

variable [X.Finite]
omit [X.Finite] in
lemma same (a b : Rep (tower k) s) (e : convertRep h a = convertRep h b) :
    Quot.mk Together a = Quot.mk Together b := by
  obtain ⟨i,f,w,d⟩ := a
  obtain ⟨j,g,v,l⟩ := b
  simp only [convertRep, Representative.mk.injEq] at e
  obtain ⟨rfl,eg,ed⟩ := e
  cases eg
  have eq := (compareAt h k i f).injective (eq_of_heq ed)
  let F : LClasses ((tower k).app i) f → Quot (Together (J := tower k) (z := s)) :=
    Quot.lift (fun x => Quot.mk _ (⟨i,f,w,x⟩ : Rep (tower k) s)) (by
      intro a b hab
      apply Quot.sound
      refine ⟨i,𝟙 _,𝟙 _,rfl,?_⟩
      refine (congrConnects (a := a) (b := b) ?_ ?_ ?_ ?_ ?_).mp hab
      all_goals simp [stage])
  exact congrArg F eq

theorem stableClasses (k : vectorStages U ⟶ compactStages t) (s : X ⟶ Stable.BG t) :
    ∃ e : LClasses (induced k) s ≃ Quot (TogetherAt (k := k) (s := s) h),
      ∀ a : Rep (tower k) s, e (Quot.mk _ a.realize) = Quot.mk _ (convertRep h a) := by
  obtain ⟨e,he⟩ := towerClasses U t k s
  let g := Function.surjInv (surj (k := k) (s := s) h)
  have hg : ∀ x, convertRep h (g x) = x := Function.surjInv_eq (surj h)
  let F := Quot.map (ra := Together) (rb := TogetherAt h) (convertRep (k := k) (s := s) h)
    (fun a b u => ⟨a,b,rfl,rfl,u⟩)
  let R : Quot (TogetherAt (k := k) (s := s) h) → Quot (Together (J := tower k) (z := s)) :=
    Quot.lift (fun x => Quot.mk _ (g x)) (by
      rintro _ _ ⟨a,b,rfl,rfl,u⟩
      exact (same h _ a (hg _)).trans ((Quot.sound u).trans (same h _ b (hg _)).symm))
  have li : Function.LeftInverse R F := by
    intro q
    induction q using Quot.inductionOn with
    | h a => exact same h _ a (hg _)
  have ri : Function.RightInverse R F := by
    intro q
    induction q using Quot.inductionOn with
    | h a => exact congrArg (Quot.mk _) (hg a)
  refine ⟨e.symm.trans ⟨F,R,li,ri⟩,?_⟩
  intro a
  rw [← he a,Equiv.trans_apply,e.symm_apply_apply]
  rfl
end Stages

open private contract contract_start contract_finish contract_fixed
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension

/- The trivialization path itself represents zero when it comes
from an identification of the vector coordinate. -/
omit [KanComplex G] in
theorem linearPath {v w : X ⟶ V} (j : V ⟶ G) (H : SSet.Homotopy v w) :
    ∃ a : Lift j (w ≫ j), a.vector = v ∧ a.path = H.h ≫ j ∧
      Connects a (identityLift j w) := by
  let a : Lift j (w ≫ j) := ⟨v,H.h ≫ j,by simp,by simp⟩
  refine ⟨a,rfl,rfl,⟨H.h,contract X ≫ H.h ≫ j,?_,?_⟩,H.h₀,H.h₁,?_,?_⟩
  · rw [← Category.assoc,contract_start,Category.id_comp]
  · rw [← Category.assoc,contract_finish,Category.assoc,H.h₁_assoc]
  · have e : (ι₀ : X ⟶ _) ▷ Δ[1] ≫ contract X = 𝟙 _ := by
      apply NatTrans.ext
      funext m
      obtain ⟨⟨m⟩⟩ := m
      apply ConcreteCategory.hom_ext
      rintro ⟨x,t⟩
      apply Prod.ext
      · rfl
      apply SSet.stdSimplex.ext
      intro l
      exact (show ∀ z : Fin 2, max 0 z = z by decide) (t l)
    rw [← Category.assoc,e,Category.id_comp]
  · rw [← Category.assoc,contract_fixed,Category.assoc,H.h₁_assoc]; rfl

/-- Transport across an identification of reference vectors, preserving
the vector of every input representative. In particular this computes
the pointed parametrization for a stably trivial reference vector. -/
theorem identified (r : Lift j s) (w : X ⟶ V) (H : SSet.Homotopy r.vector w) :
    ∃ e : LClasses j s ≃ LClasses j (w ≫ j),
      e (Quot.mk _ r) = Quot.mk _ (identityLift j w) ∧
      ∀ a : Lift j s, ∃ b : Lift j (w ≫ j),
        e (Quot.mk _ a) = Quot.mk _ b ∧ b.vector = a.vector := by
  obtain ⟨a,ha,_,c⟩ := linearPath j H
  obtain ⟨F,f,hF⟩ := reference r
  obtain ⟨R,hm,_,hb⟩ := change j a.path (a.start.trans (congrArg (· ≫ j) ha)) a.finish
  have g : Along a.path (identityLift j r.vector) a := by rw [← ha]; exact unitMove a
  refine ⟨F.symm.trans R,?_,?_⟩
  · rw [Equiv.trans_apply,← f,F.symm_apply_apply,hb _ _ g]
    exact Quot.sound c
  · intro l
    obtain ⟨d,h,hd⟩ := hF l
    obtain ⟨b,eb⟩ := hm d
    refine ⟨b,?_,eb.1.symm.trans h.1⟩
    rw [Equiv.trans_apply,← hd,F.symm_apply_apply,hb _ _ eb]

namespace Stages
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {s : X ⟶ Stable.BG t}

def baseRep (r : Lift (induced k) s) (n : ULift.{1} ℕ)
    (v : X ⟶ (reindex ⋙ vectorStages U).obj n)
    (hv : v ≫ colimit.ι (reindex ⋙ vectorStages U) n = r.vector) :
    Rep (tower k) (r.vector ≫ induced k) where
  index := n
  ref := v ≫ (tower k).app n
  «over» := by rw [← hv,Category.assoc,Category.assoc]; exact congrArg (v ≫ ·) (ι_colimMap (tower k) n).symm
  data := identityLift _ v

lemma baseRealize (r : Lift (induced k) s) (n : ULift.{1} ℕ)
    (v : X ⟶ (reindex ⋙ vectorStages U).obj n)
    (hv : v ≫ colimit.ι (reindex ⋙ vectorStages U) n = r.vector) :
    (baseRep r n v hv).realize = identityLift (induced k) r.vector := by
  have e := (baseRep r n v hv).over
  unfold identityLift Rep.realize
  congr 1
  · change (fst X Δ[1] ≫ (baseRep r n v hv).ref) ≫ _ = _
    rw [Category.assoc,e]

/-- Move the reference lift to the identity at a cofinal even stage.
Every input lift has a representative with exactly its original vector
and a square comparing its original path with the finite comparison. -/
theorem finiteNormalForm [X.Finite] (h : TransitionData t E π)
    (r : Lift (induced k) s) (lower : ℕ) :
    ∃ (n : ULift.{1} ℕ) (v : X ⟶ (reindex ⋙ vectorStages U).obj n)
      (hv : v ≫ colimit.ι (reindex ⋙ vectorStages U) n = r.vector),
      lower ≤ n.down ∧ Even (n.down + 3) ∧
      ∃ e : LClasses (induced k) s ≃
        Quot (TogetherAt (k := k) (s := r.vector ≫ induced k) h),
        e (Quot.mk _ r) = Quot.mk _ (convertRep h (baseRep r n v hv)) ∧
        ∀ a : Lift (induced k) s, ∃ b : Rep (tower k) (r.vector ≫ induced k),
          Along r.path b.realize a ∧ e (Quot.mk _ a) = Quot.mk _ (convertRep h b) := by
  obtain ⟨i,u,hu⟩ := Stable.factor (A := reindex ⋙ vectorStages U) r.vector
  let n : ULift.{1} ℕ := ⟨2 * (lower + i.down) + 1⟩
  let f := homOfLE (show i ≤ n from (show i.down ≤ 2 * (lower + i.down) + 1 by omega))
  let v := u ≫ (reindex ⋙ vectorStages U).map f
  have hv : v ≫ colimit.ι (reindex ⋙ vectorStages U) n = r.vector := by
    unfold v
    rw [Category.assoc,colimit.w,hu]
  have : KanComplex (Stable.BG t) := kanLimit _ (fun i => stageConditions.2 t i.down)
  obtain ⟨F,hF,d⟩ := reference r
  obtain ⟨R,hR⟩ := stableClasses h k (r.vector ≫ induced k)
  refine ⟨n,v,hv,by dsimp [n]; omega,⟨lower + i.down + 2,by dsimp [n]; omega⟩,
    F.symm.trans R,?_,?_⟩
  · rw [Equiv.trans_apply,← hF,F.symm_apply_apply,← baseRealize r n v hv,hR]
  · intro a
    obtain ⟨l,p,q⟩ := d a
    obtain ⟨b,rfl⟩ := Stable.onto (tower k) (r.vector ≫ induced k) l
    exact ⟨b,p,by rw [Equiv.trans_apply,← q,F.symm_apply_apply,hR]⟩
end Stages

namespace Fibre
open MonoidalClosed
omit [KanComplex G]

abbrev Paths (G : Base) := (ihom (Δ[1] : Base)).obj G

def evaluate (G : Base) : Paths G ⊗ Δ[1] ⟶ G :=
  (β_ _ _).hom ≫ (ihom.ev _).app G

private lemma evaluate_comp (P : X ⟶ Paths G) :
    P ▷ Δ[1] ≫ evaluate G = (β_ _ _).hom ≫ uncurry P := by
  rw [evaluate,BraidedCategory.braiding_naturality_left_assoc,uncurry_eq]

def endpoints (G : Base) : Paths G ⟶ G ⊗ G :=
  CartesianMonoidalCategory.lift (ι₀ ≫ evaluate G) (ι₁ ≫ evaluate G)

def marked (j : V ⟶ G) (p : Δ[0] ⟶ V) : V ⟶ G ⊗ G :=
  CartesianMonoidalCategory.lift j ((stdSimplex.isTerminalObj₀.from V ≫ p) ≫ j)

/-- The simplicial homotopy fibre of j at j(p), using paths from j(v) to j(p). -/
def space (j : V ⟶ G) (p : Δ[0] ⟶ V) : Base :=
  pullback (marked j p) (endpoints G)

variable {p : Δ[0] ⟶ V}

private lemma marked_snd (f : X ⟶ V) :
    f ≫ marked j p ≫ snd G G = (stdSimplex.isTerminalObj₀.from X ≫ p) ≫ j := by
  rw [marked,lift_snd,← Category.assoc,← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) (stdSimplex.isTerminalObj₀.from X)]

/-- A map to the fibre exhibits both its vector and the whole nullhomotopy. -/
def read (f : X ⟶ space j p) :
    Lift j ((stdSimplex.isTerminalObj₀.from X ≫ p) ≫ j) where
  vector := f ≫ pullback.fst _ _
  path := (f ≫ pullback.snd _ _) ▷ Δ[1] ≫ evaluate G
  start := by
    rw [ι₀_comp_assoc,Category.assoc,Category.assoc]
    have h := pullback.condition_assoc (f := marked j p) (g := endpoints G) (fst G G)
    simp only [marked,endpoints,lift_fst] at h
    exact congrArg (f ≫ ·) h.symm
  finish := by
    rw [ι₁_comp_assoc,← marked_snd (j := j) (p := p) (f ≫ pullback.fst _ _),
      Category.assoc,Category.assoc,pullback.condition_assoc,
      show endpoints G ≫ snd G G = ι₁ ≫ evaluate G from lift_snd _ _]

theorem read_bijective (X : Base) (j : V ⟶ G) (p : Δ[0] ⟶ V) :
    Function.Bijective (read (X := X) (j := j) (p := p)) := by
  constructor
  · intro f g e
    apply pullback.hom_ext
    · exact congrArg Lift.vector e
    · have h := congrArg Lift.path e
      simp only [read,evaluate_comp] at h
      exact uncurry_injective ((cancel_epi _).mp h)
  · rintro ⟨v,H,h₀,h₁⟩
    let P : X ⟶ Paths G := curry ((β_ X Δ[1]).inv ≫ H)
    have hP : P ▷ Δ[1] ≫ evaluate G = H := by rw [evaluate_comp]; simp [P]
    have e : v ≫ marked j p = P ≫ endpoints G := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc,Category.assoc,marked,endpoints,lift_fst,lift_fst,
          ← ι₀_comp_assoc,hP,h₀]
      · rw [Category.assoc,Category.assoc,marked_snd,endpoints,lift_snd,
          ← ι₁_comp_assoc,hP,h₁]
    exact ⟨pullback.lift v P e,by simp only [read,pullback.lift_fst,pullback.lift_snd,hP]⟩

private lemma lift_ext {a b : Lift j s}
    (v : a.vector = b.vector) (h : a.path = b.path) : a = b := by
  cases a
  cases b
  cases v
  cases h
  rfl

private lemma restrict_eq {Y : Base} (H : Y ⟶ space j p) (i : X ⟶ Y) (f : X ⟶ space j p) :
    i ≫ H = f ↔ i ≫ (read H).vector = (read f).vector ∧
      i ▷ Δ[1] ≫ (read H).path = (read f).path := by
  have hv : (read (i ≫ H)).vector = i ≫ (read H).vector := Category.assoc _ _ _
  have hp : (read (i ≫ H)).path = i ▷ Δ[1] ≫ (read H).path := by
    simp only [read,Category.assoc,comp_whiskerRight]
  rw [← hv,← hp,← (read_bijective X j p).injective.eq_iff]
  exact ⟨fun h => ⟨congrArg Lift.vector h,congrArg Lift.path h⟩,fun h => lift_ext h.1 h.2⟩

theorem homotopy_iff (f g : X ⟶ space j p) :
    Nonempty (SSet.Homotopy f g) ↔ Connects (read f) (read g) := by
  have e : fst X Δ[1] ≫ ((stdSimplex.isTerminalObj₀.from X ≫ p) ≫ j) =
      (stdSimplex.isTerminalObj₀.from (X ⊗ Δ[1]) ≫ p) ≫ j := by
    rw [← Category.assoc,← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (fst X Δ[1] ≫ _) (stdSimplex.isTerminalObj₀.from _)]
  unfold Connects
  rw [e]
  constructor
  · rintro ⟨H⟩
    obtain ⟨hv,hl⟩ := (restrict_eq H.h ι₀ f).mp H.h₀
    obtain ⟨hw,hr⟩ := (restrict_eq H.h ι₁ g).mp H.h₁
    exact ⟨read H.h,hv,hw,hl,hr⟩
  · rintro ⟨a,hv,hw,hl,hr⟩
    obtain ⟨H,rfl⟩ := (read_bijective _ j p).surjective a
    apply Stable.Reduction.unOver (p := terminal.from X) (q := terminal.from _)
    exact ⟨H,(restrict_eq H ι₀ f).mpr ⟨hv,hl⟩,(restrict_eq H ι₁ g).mpr ⟨hw,hr⟩,
      terminalIsTerminal.hom_ext _ _⟩

/-- In the constant-target case the lift quotient is precisely [X, hofib j]. -/
def classes (X : Base) (j : V ⟶ G) (p : Δ[0] ⟶ V) :
    Quot (fun f g : X ⟶ space j p => Nonempty (SSet.Homotopy f g)) ≃
      LClasses j ((stdSimplex.isTerminalObj₀.from X ≫ p) ≫ j) :=
  Quot.congr (Equiv.ofBijective read (read_bijective X j p)) homotopy_iff

/-- The point of the fibre with vector p and constant path gives the
identity lift on every base. -/
theorem pointed (j : V ⟶ G) (p : Δ[0] ⟶ V) :
    ∃ o : Δ[0] ⟶ space j p, ∀ X : Base,
      classes X j p (Quot.mk _ (stdSimplex.isTerminalObj₀.from X ≫ o)) =
        Quot.mk _ (identityLift j (stdSimplex.isTerminalObj₀.from X ≫ p)) := by
  obtain ⟨o,ho⟩ := (read_bijective Δ[0] j p).surjective
    (identityLift j (stdSimplex.isTerminalObj₀.from Δ[0] ≫ p))
  refine ⟨o,fun X => ?_⟩
  let u := stdSimplex.isTerminalObj₀.from X
  have e : u ≫ stdSimplex.isTerminalObj₀.from Δ[0] ≫ p = u ≫ p := by
    rw [← Category.assoc,stdSimplex.isTerminalObj₀.hom_ext (u ≫ _) u]
  change Quot.mk Connects (read (u ≫ o)) = _
  apply congrArg (Quot.mk Connects)
  apply lift_ext
  · change u ≫ (read o).vector = _
    rw [ho]
    exact e
  · change u ▷ Δ[1] ≫ (read o).path = _
    rw [ho]
    dsimp only [identityLift]
    rw [whiskerRight_fst_assoc,← Category.assoc u,e]

end Fibre

section Assembly

variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}

/-- Classify geometric comparisons over a chosen representative of the reference
vector. The source formula holds for every representative of a lift class. -/
private lemma classifyAt [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (ht : TransitionData t E π) (hk : UnitSphere.Classifies π t U k)
    {m : ℕ} (v : X ⟶ Geometry.Stage U m) {a : X ⟶ BO U} (hv : v ≫ stageMap U m = a) :
    ∃ e : Geometry.Classes U v ≃ LClasses (induced k) (a ≫ induced k),
      (∀ x, Geometry.IsIdentity x → e x = Quot.mk _ (identityLift (induced k) a)) ∧
      ∀ x (l : Lift (induced k) (a ≫ induced k)), e x = Quot.mk _ l →
        Geometry.HasVector x l.vector := by
  subst a
  obtain ⟨e,point,source⟩ := Geometry.classification hu ht hk v
  refine ⟨e,point,?_⟩
  intro x l h
  obtain ⟨d,rfl⟩ := Quot.exists_rep x
  exact ⟨d,rfl,Quot.sound (source d l h)⟩

/-- First compare with the reference along its specified path. In the geometric
model subtract its vector bundle by joining with a complement. The inverse
joins with the reference bundle and transports back along the same path. -/
theorem parametrization : Parametrization := by
  intro E π t U k hu ht hk X _ s r p
  obtain ⟨m,n,v,q,η,hv,hq,trivialSum,D,point,sums⟩ := Geometry.difference hu r.vector p
  have : KanComplex (Stable.BG t) := kanLimit _ (fun i => stageConditions.2 t i.down)
  obtain ⟨F,base,along⟩ := reference r
  obtain ⟨A,refPoint,refVector⟩ := classifyAt hu ht hk v hv
  obtain ⟨B,zeroPoint,zeroVector⟩ := classifyAt hu ht hk q hq
  refine ⟨η,trivialSum,F.symm.trans (A.symm.trans (D.trans B)),?_,?_⟩
  · have h := Geometry.identity_isIdentity U v
    rw [Equiv.trans_apply,← base,F.symm_apply_apply,Equiv.trans_apply,
      ← refPoint _ h,A.symm_apply_apply,Equiv.trans_apply]
    exact zeroPoint _ ((point _).mp h)
  · intro a
    obtain ⟨l,hl,el⟩ := along a
    let x := A.symm (Quot.mk _ l)
    obtain ⟨b,eb⟩ := Quot.exists_rep (B (D x))
    refine ⟨b,?_,sums x a.vector b.vector ?_ (zeroVector _ b eb.symm)⟩
    · rw [Equiv.trans_apply,← el,F.symm_apply_apply]
      exact eb.symm
    · rw [← hl.1]
      exact refVector x l (A.apply_symm_apply _)

/-- The pointed result expressed directly as homotopy classes of simplicial
maps into the fibre of the stable compactification map. -/
theorem fibreParametrization [X.Finite] (hu : TOP05.GrassSpec.ordinaryTower.{0} ℝ U)
    (ht : TransitionData t E π) (hk : UnitSphere.Classifies π t U k)
    {s : X ⟶ Stable.BG t} (r : Lift (induced k) s) (p : Δ[0] ⟶ BO U) :
    ∃ (o : Δ[0] ⟶ Fibre.space (induced k) p) (η : X ⟶ BO U),
      SumClass r.vector η (stdSimplex.isTerminalObj₀.from X ≫ p) ∧
      ∃ e : LClasses (induced k) s ≃
          Quot (fun f g : X ⟶ Fibre.space (induced k) p => Nonempty (SSet.Homotopy f g)),
        e (Quot.mk _ r) = Quot.mk _ (stdSimplex.isTerminalObj₀.from X ≫ o) ∧
        ∀ a : Lift (induced k) s, ∃ f : X ⟶ Fibre.space (induced k) p,
          e (Quot.mk _ a) = Quot.mk _ f ∧
          SumClass a.vector η (Fibre.read f).vector ∧
          SumClass (Fibre.read f).vector r.vector a.vector := by
  obtain ⟨o,ho⟩ := Fibre.pointed (induced k) p
  obtain ⟨η,hs,e,he,h⟩ := parametrization hu ht hk r p
  let F := Fibre.classes X (induced k) p
  refine ⟨o,η,hs,e.trans F.symm,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.symm_apply_eq,he]
    exact (ho X).symm
  · intro a
    obtain ⟨b,hb,h₁,h₂⟩ := h a
    obtain ⟨f,rfl⟩ := (Fibre.read_bijective X (induced k) p).surjective b
    refine ⟨f,?_,h₁,h₂⟩
    rw [Equiv.trans_apply,Equiv.symm_apply_eq]
    exact hb

end Assembly
end IndexGeometry.TOP08.Difference
