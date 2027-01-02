import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.StableReduction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftTowerShift

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace IndexGeometry.TOP08.Difference.Shift
open Ordered Stable
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 320000

section Transport
open FamilyExtension SSet.modelCategoryQuillen HomotopicalAlgebra
open private vertex vertex_anodyne atZero two ends endpoint both ends_ext prismLift
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension

variable {A W X V G : Base} {j : V ⟶ G} {s t : X ⟶ G} [KanComplex G]

private def edge (i : Fin 2) : W ⟶ W ⊗ Δ[1] := atZero ≫ W ◁ vertex i

private lemma edge_nat (i : Fin 2) (f : A ⟶ W) :
    f ≫ edge i = edge i ≫ f ▷ Δ[1] := rfl

private lemma fill (i : Fin 2) (u : A ⟶ W) [Mono u]
    (a : W ⟶ G) (b : A ⊗ Δ[1] ⟶ G) (e : u ≫ a = edge i ≫ b) :
    ∃ d : W ⊗ Δ[1] ⟶ G, edge i ≫ d = a ∧ u ▷ Δ[1] ≫ d = b := by
  let q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Base) u (vertex i)
  have hp : Fibration (terminal.from G) := inferInstanceAs (KanComplex G)
  have hl := anodyneExtensions_pushoutObjObjι q (vertex_anodyne i) _
    ((HomotopicalAlgebra.fibration_iff _).mp hp)
  obtain ⟨d,h,k,_⟩ := prismLift q hl (fst _ _ ≫ a) b (terminal.from _)
    (by rw [whiskerRight_fst_assoc,e]; rfl)
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  exact ⟨d,congrArg (atZero ≫ ·) h,k⟩

private lemma unique (i : Fin 2) (u : A ⟶ W) [Mono u]
    (a b : W ⊗ Δ[1] ⟶ G) (e : edge i ≫ a = edge i ≫ b)
    (h : u ▷ Δ[1] ≫ a = u ▷ Δ[1] ≫ b) :
    ∃ H : (W ⊗ Δ[1]) ⊗ Δ[1] ⟶ G, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
      (u ▷ Δ[1]) ▷ Δ[1] ≫ H = fst _ _ ≫ u ▷ Δ[1] ≫ a := by
  let q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Base) u (vertex i)
  have hp : Fibration (terminal.from G) := inferInstanceAs (KanComplex G)
  have he : q.ι ≫ a = q.ι ≫ b := by
    apply q.hom_ext
    · rw [q.inl_ι_assoc,q.inl_ι_assoc]
      exact congrArg ((fst W (Δ[0] : Base)) ≫ ·) e
    · rw [q.inr_ι_assoc,q.inr_ι_assoc]; exact h
  obtain ⟨H,h₀,h₁,_,hr⟩ := relativeLift (anodyneExtensions_pushoutObjObjι q (vertex_anodyne i))
    hp (b := terminal.from _) (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _) he
  refine ⟨H,h₀,h₁,?_⟩
  have hr' := congrArg (q.inr ▷ Δ[1] ≫ ·) hr
  simp only [← comp_whiskerRight_assoc,whiskerRight_fst_assoc,q.inr_ι,q.inr_ι_assoc] at hr'
  exact hr'

private lemma squareFill (i : Fin 2) (a p q : X ⊗ Δ[1] ⟶ G)
    (e : ι₀ ≫ a = edge i ≫ p) (d : ι₁ ≫ a = edge i ≫ q) :
    ∃ H : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ G, edge i ≫ H = a ∧
      (ι₀ : X ⟶ _) ▷ Δ[1] ≫ H = p ∧ (ι₁ : X ⟶ _) ▷ Δ[1] ≫ H = q := by
  have := Telescope.monoEnds X
  have w : X ◁ ends ≫ a = edge i ≫ Telescope.pair p q := ends_ext e d
  obtain ⟨H,h,r⟩ := fill i _ _ _ w
  exact ⟨H,h,congrArg ((endpoint 0 : X ⟶ _) ▷ Δ[1] ≫ ·) r,
    congrArg ((endpoint 1 : X ⟶ _) ▷ Δ[1] ≫ ·) r⟩

variable {j' : V ⟶ G} {v : X ⟶ V}
private def Moves (i k : Fin 2) (P : V ⊗ Δ[1] ⟶ G) (a : Lift j (v ≫ j))
    (b : Lift j' (v ≫ j')) : Prop :=
  b.vector = a.vector ∧ ∃ H : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ G,
    edge i ≫ H = a.path ∧ edge k ≫ H = b.path ∧
    (ι₀ : X ⟶ _) ▷ Δ[1] ≫ H = a.vector ▷ Δ[1] ≫ P ∧
    (ι₁ : X ⟶ _) ▷ Δ[1] ≫ H = v ▷ Δ[1] ≫ P

private lemma move (i k : Fin 2) (P : V ⊗ Δ[1] ⟶ G)
    (hi : edge i ≫ P = j) (hk : edge k ≫ P = j') (a : Lift j (v ≫ j)) :
    ∃ b : Lift j' (v ≫ j'), Moves i k P a b := by
  obtain ⟨H,h,d₀,d₁⟩ := squareFill i a.path (a.vector ▷ Δ[1] ≫ P) (v ▷ Δ[1] ≫ P)
    (by rw [← Category.assoc,← edge_nat,Category.assoc,hi,a.start])
    (by rw [← Category.assoc,← edge_nat,Category.assoc,hi,a.finish])
  refine ⟨⟨a.vector,edge k ≫ H,?_,?_⟩,rfl,H,h,rfl,d₀,d₁⟩
  · rw [← Category.assoc,edge_nat,Category.assoc,d₀,← Category.assoc,← edge_nat,Category.assoc,hk]
  · rw [← Category.assoc,edge_nat,Category.assoc,d₁,← Category.assoc,← edge_nat,Category.assoc,hk]

private def swap (X : Base) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ (X ⊗ Δ[1]) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

private lemma moveUnique {i k : Fin 2} {P : V ⊗ Δ[1] ⟶ G}
    {a : Lift j (v ≫ j)} {b c : Lift j' (v ≫ j')} (hb : Moves i k P a b) (hc : Moves i k P a c) :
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

private def rebase (a : Lift j s) (e : s = t) : Lift j t :=
  ⟨a.vector,a.path,a.start,a.finish.trans e⟩

omit [KanComplex G] in
private lemma atEnd {i k : Fin 2} {P : V ⊗ Δ[1] ⟶ G}
    {a : Lift j ((fst X Δ[1] ≫ v) ≫ j)} {b : Lift j' ((fst X Δ[1] ≫ v) ≫ j')}
    (h : Moves i k P a b) (f : X ⟶ X ⊗ Δ[1]) (hf : f ≫ fst _ _ = 𝟙 X)
    (l : Lift j (v ≫ j)) (hv : f ≫ a.vector = l.vector) (hp : f ▷ Δ[1] ≫ a.path = l.path) :
    ∃ r : Lift j' (v ≫ j'), Moves i k P l r ∧ f ≫ b.vector = r.vector ∧ f ▷ Δ[1] ≫ b.path = r.path := by
  obtain ⟨e,H,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨rebase (b.res f) (by rw [Category.assoc,← Category.assoc f,hf,Category.id_comp]),
    ⟨by change f ≫ b.vector = _; rw [e,hv],(f ▷ Δ[1]) ▷ Δ[1] ≫ H,?_,?_,?_,?_⟩,rfl,rfl⟩
  · rw [← Category.assoc,← edge_nat,Category.assoc,h₁,hp]
  · rw [← Category.assoc,← edge_nat,Category.assoc,h₂]; rfl
  · rw [← comp_whiskerRight_assoc,ι₀_comp,comp_whiskerRight_assoc,h₃,← comp_whiskerRight_assoc,hv]
  · rw [← comp_whiskerRight_assoc,ι₁_comp,comp_whiskerRight_assoc,h₄,← comp_whiskerRight_assoc,
      ← Category.assoc,hf,Category.id_comp]

private lemma inducedMove (i k : Fin 2) (P : V ⊗ Δ[1] ⟶ G)
    (hi : edge i ≫ P = j) (hk : edge k ≫ P = j') (v : X ⟶ V) :
    ∃ F : LClasses j (v ≫ j) → LClasses j' (v ≫ j'), ∀ a b, Moves i k P
      (a : Lift j (v ≫ j)) (b : Lift j' (v ≫ j')) → F (Quot.mk _ a) = Quot.mk _ b := by
  choose f hf using fun a : Lift j (v ≫ j) => move i k P hi hk a
  refine ⟨Quot.lift (fun a => Quot.mk _ (f a)) ?_,fun a b h => Quot.sound (moveUnique (hf a) h)⟩
  rintro a b ⟨d,d₀,d₁,p₀,p₁⟩
  obtain ⟨z,hz⟩ := move i k P hi hk (v := fst _ _ ≫ v) (rebase d (Category.assoc _ _ _).symm)
  obtain ⟨l,hl,vl,pl⟩ := atEnd hz ι₀ (ι₀_fst _) a d₀ p₀
  obtain ⟨r,hr,vr,pr⟩ := atEnd hz ι₁ (ι₁_fst _) b d₁ p₁
  exact (Quot.sound (moveUnique (hf a) hl)).trans ((Quot.sound
    (show Connects l r from ⟨rebase z (Category.assoc _ _ _),vl,vr,pl,pr⟩)).trans
      (Quot.sound (moveUnique hr (hf b))))

omit [KanComplex G] in
private lemma flipMove {i k : Fin 2} {P : V ⊗ Δ[1] ⟶ G}
    {a : Lift j (v ≫ j)} {b : Lift j' (v ≫ j')} (h : Moves i k P a b) : Moves k i P b a := by
  obtain ⟨e,H,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨e.symm,H,h₂,h₁,by rw [e,h₃],h₄⟩

end Transport

section Maps
variable {X V W G Y : Base} {j : V ⟶ G} {l : W ⟶ Y} {s : X ⟶ G} {z : X ⟶ Y}
private def send (u : V ⟶ W) (w : G ⟶ Y) (e : j ≫ w = u ≫ l)
    (d : s ≫ w = z) (a : Lift j s) : Lift l z :=
  ⟨a.vector ≫ u,a.path ≫ w,by rw [← Category.assoc,a.start,Category.assoc,e,Category.assoc],
    by rw [← Category.assoc,a.finish,d]⟩

private def push (u : V ⟶ W) (w : G ⟶ Y) (e : j ≫ w = u ≫ l)
    (d : s ≫ w = z) : LClasses j s → LClasses l z :=
  Quot.map (send u w e d) (by
    rintro a b ⟨c,p,q,r,t⟩
    refine ⟨send u w e (show (fst _ _ ≫ s) ≫ w = fst _ _ ≫ z by rw [Category.assoc,d]) c,
      ?_,?_,?_,?_⟩
    all_goals simp only [send,← Category.assoc,p,q,r,t])

private def post (w : G ⟶ Y) {v : X ⟶ V} (a : Lift j (v ≫ j)) :
    Lift (j ≫ w) (v ≫ j ≫ w) :=
  ⟨a.vector,a.path ≫ w,by rw [← Category.assoc,a.start,Category.assoc],
    by rw [← Category.assoc,a.finish,Category.assoc]⟩

private lemma postMap (w : G ⟶ Y) (v : X ⟶ V) (j : V ⟶ G) :
    ∃ F : LClasses j (v ≫ j) → LClasses (j ≫ w) (v ≫ j ≫ w),
      ∀ a, F (Quot.mk _ a) = Quot.mk _ (post w a) := by
  refine ⟨push (𝟙 V) w (by simp) (Category.assoc _ _ _),fun a => congrArg (Quot.mk _) ?_⟩
  simp [send,post]

private lemma preMap (u : V ⟶ W) (v : X ⟶ V) (l : W ⟶ Y)
    (v' : X ⟶ W) (h : v' = v ≫ u) :
    ∃ F : LClasses (u ≫ l) (v ≫ u ≫ l) → LClasses l (v' ≫ l),
      ∀ a, ∃ b, F (Quot.mk _ a) = Quot.mk _ b ∧ b.vector = a.vector ≫ u ∧ b.path = a.path := by
  have e : (u ≫ l) ≫ 𝟙 Y = u ≫ l := by simp
  have d : (v ≫ u ≫ l) ≫ 𝟙 Y = v' ≫ l := by simp [h]
  exact ⟨push u (𝟙 Y) e d,fun a => ⟨send u (𝟙 Y) e d a,rfl,rfl,Category.comp_id _⟩⟩
end Maps

variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Data π k) (v : X ⟶ (vectorStages U).obj m)

private lemma ref_comp {l : ℕ} (h : m ≤ n) (g : n ≤ l) :
    refAt (U := U) v h ≫ (vectorStages U).map (homOfLE g) =
      refAt (U := U) v (h.trans g) := by
  rw [refAt,Category.assoc,← Functor.map_comp]; rfl

private abbrev SC (k : vectorStages U ⟶ compactStages t) (h : m ≤ n) :=
  LClasses (k.app n) (refAt (U := U) v h ≫ k.app n)
private abbrev FC (h : m ≤ n) := LClasses (D.f n) (refAt (U := U) v h ≫ D.f n)
private abbrev Mid (h : m ≤ n) :=
  Lift (D.f n ≫ t n) (refAt (U := U) v h ≫ D.f n ≫ t n)

private def Back (h : m ≤ n) (a : Strict (k := k) v h) (b : AtStage D v (Nat.le.step h)) :=
  ∃ c : Mid D v h, Moves 1 0 (D.K n).map a c ∧
    b.vector = c.vector ≫ nextMap (vectorStages U) n ∧
    Box b.path c.path (c.vector ▷ Δ[1] ≫ (D.P n).map)
      (refAt (U := U) v h ▷ Δ[1] ≫ (D.P n).map)

private lemma forward (h : m ≤ n) :
    ∃ A : FC D v h → SC v k h, ∀ a : AtStage D v h, (∃ b, Matches D v h a b) ∧
      ∀ b, Matches D v h a b → A (Quot.mk _ a) = Quot.mk _ b := by
  have : KanComplex (sphereStage (n+1)) := FamilyExtension.horns _
  obtain ⟨F,hF⟩ := postMap (t n) (refAt (U := U) v h) (D.f n)
  obtain ⟨G,hG⟩ := inducedMove 0 1 _ (D.K n).start (D.K n).finish (refAt (U := U) v h)
  refine ⟨G ∘ F,fun a => ⟨move 0 1 _ (D.K n).start (D.K n).finish (post (t n) a),?_⟩⟩
  intro b hb
  rw [Function.comp_apply,hF]
  exact hG _ _ hb

private lemma backward (h : m ≤ n) :
    ∃ B : SC v k h → FC D v (Nat.le.step h), ∀ a : Strict (k := k) v h,
      (∃ b, Back D v h a b) ∧ ∀ b, Back D v h a b → B (Quot.mk _ a) = Quot.mk _ b := by
  have : KanComplex (sphereStage (n+1)) := FamilyExtension.horns _
  let r := refAt (U := U) v h
  obtain ⟨F,hF⟩ := inducedMove 1 0 _ (D.K n).finish (D.K n).start r
  obtain ⟨G,hG⟩ := inducedMove 1 0 _ (D.P n).finish (D.P n).start r
  obtain ⟨J,hJ⟩ := preMap (nextMap (vectorStages U) n) r (D.f (n+1))
    (refAt (U := U) v (Nat.le.step h)) (ref_comp v h (Nat.le_succ n)).symm
  refine ⟨J ∘ G ∘ F,fun a => ⟨?_,?_⟩⟩
  · obtain ⟨c,hc⟩ := move 1 0 _ (D.K n).finish (D.K n).start (v := r) a
    obtain ⟨d,hd⟩ := move 1 0 _ (D.P n).finish (D.P n).start c
    obtain ⟨b,hb,eb,pb⟩ := hJ d
    refine ⟨b,c,hc,eb.trans (by rw [hd.1]),?_⟩
    · rw [pb]
      obtain ⟨H,y,x,z,w⟩ := hd.2
      exact ⟨H,x,y,z,w⟩
  · rintro b ⟨c,hc,eb,H,x,y,z,w⟩
    have ev : refAt (U := U) v (Nat.le.step h) = r ≫ nextMap (vectorStages U) n :=
      (ref_comp v h (Nat.le_succ n)).symm
    let d : Lift (nextMap (vectorStages U) n ≫ D.f (n+1))
        (r ≫ nextMap (vectorStages U) n ≫ D.f (n+1)) :=
      ⟨c.vector,b.path,by rw [b.start,eb,Category.assoc],by rw [b.finish,ev,Category.assoc]⟩
    have hd : Moves 1 0 (D.P n).map c d := ⟨rfl,H,y,x,z,w⟩
    obtain ⟨b',hb,eb',pb'⟩ := hJ d
    rw [Function.comp_apply,Function.comp_apply,hF _ _ hc,hG _ _ hd,hb]
    exact congrArg (Quot.mk _) (by
      cases b'; cases b; simp only [d,Lift.mk.injEq] at eb eb' pb' ⊢
      exact ⟨eb'.trans eb.symm,pb'⟩)

private lemma hasStep (h : m ≤ n) (a : AtStage D v h) :
    ∃ b, Step D v h a b := by
  have : KanComplex (sphereStage (n+1)) := FamilyExtension.horns _
  obtain ⟨d,hd⟩ := move 1 0 _ (D.P n).finish (D.P n).start (v := refAt (U := U) v h)
    (post (t n) a)
  obtain ⟨e,H,y,x,z,w⟩ := hd
  change d.vector = a.vector at e
  exact ⟨⟨a.vector ≫ nextMap (vectorStages U) n,d.path,by rw [d.start,e,Category.assoc],
    by rw [d.finish,← ref_comp v h (Nat.le_succ n),Category.assoc]⟩,rfl,H,x,y,z,w⟩

private lemma sw₀ (X : Base) : ι₀ ≫ swap X = (ι₀ : X ⟶ _) ▷ Δ[1] := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  rfl
private lemma sw₁ (X : Base) : ι₁ ≫ swap X = (ι₁ : X ⟶ _) ▷ Δ[1] := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  rfl
private lemma ws₀ (X : Base) : (ι₀ : X ⟶ _) ▷ Δ[1] ≫ swap X = ι₀ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  rfl
private lemma ws₁ (X : Base) : (ι₁ : X ⟶ _) ▷ Δ[1] ≫ swap X = ι₁ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  rfl

private lemma slice {W Y : Base} (d : X ⊗ Δ[1] ⟶ W) (T : W ⊗ Δ[1] ⟶ Y) :
    Box ((ι₀ ≫ d) ▷ Δ[1] ≫ T) ((ι₁ ≫ d) ▷ Δ[1] ≫ T) (d ≫ ι₀ ≫ T) (d ≫ ι₁ ≫ T) := by
  refine ⟨swap X ≫ d ▷ Δ[1] ≫ T,?_,?_,?_,?_⟩
  · rw [← Category.assoc,sw₀,comp_whiskerRight_assoc]
  · rw [← Category.assoc,sw₁,comp_whiskerRight_assoc]
  · rw [← Category.assoc,ws₀,← Category.assoc,ι₀_comp,Category.assoc]
  · rw [← Category.assoc,ws₁,← Category.assoc,ι₁_comp,Category.assoc]

/-- Extend a bottom comparison over a two-parameter family of endpoints.
The right edge and the diagonal have exactly the same final comparison. -/
private lemma triangle {Y : Base} [KanComplex Y] {a b : X ⊗ Δ[1] ⟶ Y}
    (p q : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y) (h : Box a b (ι₀ ≫ p) (ι₀ ≫ q)) :
    ∃ c, Box a c (Stable.diag X ≫ p) (Stable.diag X ≫ q) ∧
      Box b c ((ι₁ : X ⟶ _) ▷ Δ[1] ≫ p) ((ι₁ : X ⟶ _) ▷ Δ[1] ≫ q) := by
  obtain ⟨B,h₀,h₁,u,w⟩ := h
  obtain ⟨H,e,l,r⟩ := squareFill 0 (swap X ≫ B) p q
    (by rw [← Category.assoc,sw₀,u]; rfl) (by rw [← Category.assoc,sw₁,w]; rfl)
  let T := swap (X ⊗ Δ[1]) ≫ H
  have s : (ι₀ : X ⊗ Δ[1] ⟶ _) ▷ Δ[1] ≫ T = swap X ≫ B := by
    unfold T; rw [← Category.assoc,ws₀]; exact e
  have a₀ : ι₀ ≫ T = p := by unfold T; rw [← Category.assoc,sw₀,l]
  have a₁ : ι₁ ≫ T = q := by unfold T; rw [← Category.assoc,sw₁,r]
  have v₀ : ι₀ ≫ Stable.diag X = (ι₀ ≫ ι₀ : X ⟶ _) := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  have v₁ : ι₁ ≫ Stable.diag X = (ι₁ ≫ ι₁ : X ⟶ _) := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  refine ⟨(ι₁ ≫ ι₁ : X ⟶ (X ⊗ Δ[1]) ⊗ Δ[1]) ▷ Δ[1] ≫ T,?_,?_⟩
  · have z := slice (Stable.diag X) T
    rw [v₀,v₁,comp_whiskerRight_assoc,s,← Category.assoc,ws₀,h₀,a₀,a₁] at z
    exact z
  · have z := slice ((ι₁ : X ⟶ _) ▷ Δ[1]) T
    rw [ι₀_comp,ι₁_comp,comp_whiskerRight_assoc,s,← Category.assoc,ws₁,h₁,a₀,a₁] at z
    exact z

open private ends endpoint from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension

variable (k)
private lemma natural {l : ℕ} (g : n ≤ l) :
    k.app n ≫ (compactStages t).map (homOfLE g) =
    (vectorStages U).map (homOfLE g) ≫ k.app l := (k.naturality _).symm

private lemma ref_nat {l : ℕ} (h : m ≤ n) (g : n ≤ l) :
    (refAt (U := U) v h ≫ k.app n) ≫ (compactStages t).map (homOfLE g) =
    refAt (U := U) v (h.trans g) ≫ k.app l := by
  rw [Category.assoc,natural,← Category.assoc,ref_comp]

private def advance {l : ℕ} (h : m ≤ n) (g : n ≤ l) : SC v k h → SC v k (h.trans g) :=
  push _ _ (natural k g) (ref_nat k v h g)

private def upLift {l : ℕ} (h : m ≤ n) (g : n ≤ l) (a : Strict (k := k) v h) :
    Strict (k := k) v (h.trans g) :=
  send _ _ (natural k g) (ref_nat k v h g) a

private lemma next_eq (t : Transitions) (n : ℕ) : nextMap (compactStages t) n = t (n+1) := by
  unfold nextMap compactStages
  rw [Functor.ofSequence_map_homOfLE_succ]

variable {k}

private lemma sameEnd {V G : Base} [KanComplex G] {j : V ⟶ G} {s : X ⟶ G}
    (a b : Lift j s) (e : b.vector = a.vector) {p q r : X ⊗ Δ[1] ⟶ G}
    (ha : Box r a.path p q) (hb : Box r b.path p q) : Connects a b := by
  obtain ⟨B,hB,gB,uB,vB⟩ := ha
  obtain ⟨C,hC,gC,uC,vC⟩ := hb
  have := Telescope.monoEnds X
  obtain ⟨H,h₀,h₁,d⟩ := unique 0 (X ◁ ends) B C (hB.trans hC.symm)
    (Telescope.pair_ext (uB.trans uC.symm) (vB.trans vC.symm))
  let K := (ι₁ : X ⊗ Δ[1] ⟶ _) ▷ Δ[1] ≫ H
  have rel (l : Fin 2) :
      (edge l : X ⟶ _) ▷ Δ[1] ≫ K = fst _ _ ≫ edge l ≫ a.path := by
    rw [← gB]
    exact congrArg (((endpoint l : X ⟶ _) ≫ ι₁) ▷ Δ[1] ≫ ·) d |>.trans (by rfl)
  refine ⟨⟨fst _ _ ≫ a.vector,swap X ≫ K,?_,?_⟩,by simp,by simp [e],?_,?_⟩
  · exact (rel 0).trans (by rw [show (edge 0 : X ⟶ _) = ι₀ from rfl,a.start,Category.assoc])
  · exact (rel 1).trans (by rw [show (edge 1 : X ⟶ _) = ι₁ from rfl,a.finish])
  · change ι₀ ≫ K = a.path
    unfold K
    rw [← Category.assoc,ι₀_comp,Category.assoc,h₀,gB]
  · change ι₁ ≫ K = b.path
    unfold K
    rw [← Category.assoc,ι₁_comp,Category.assoc,h₁,gC]

private lemma boxPost {G Y : Base} {a b p q : X ⊗ Δ[1] ⟶ G} (w : G ⟶ Y)
    (h : Box a b p q) : Box (a ≫ w) (b ≫ w) (p ≫ w) (q ≫ w) := by
  obtain ⟨H,e,f,g,d⟩ := h
  exact ⟨H ≫ w,by rw [← Category.assoc,e],by rw [← Category.assoc,f],
    by rw [← Category.assoc,g],by rw [← Category.assoc,d]⟩

private def panel (n : ℕ) (x : X ⟶ (vectorStages U).obj n) :=
  (x ▷ Δ[1]) ▷ Δ[1] ≫ D.L n

private lemma panelBot (x : X ⟶ (vectorStages U).obj n) :
    ι₀ ≫ panel D n x = (x ▷ Δ[1] ≫ (D.P n).map) ≫ t (n+1) := by
  rw [panel,← Category.assoc,ι₀_comp,Category.assoc,D.bottom,Category.assoc]

private lemma panelRight (x : X ⟶ (vectorStages U).obj n) :
    (ι₁ : X ⟶ _) ▷ Δ[1] ≫ panel D n x = (x ▷ Δ[1] ≫ (D.K n).map) ≫ t (n+1) := by
  rw [panel,← comp_whiskerRight_assoc,ι₁_comp,comp_whiskerRight_assoc,D.right,Category.assoc]

private lemma panelDiag (x : X ⟶ (vectorStages U).obj n) :
    Stable.diag X ≫ panel D n x = (x ≫ nextMap (vectorStages U) n) ▷ Δ[1] ≫ (D.K (n+1)).map := by
  have e : Stable.diag X ≫ (x ▷ Δ[1]) ▷ Δ[1] = x ▷ Δ[1] ≫ Stable.diag _ := rfl
  rw [panel,← Category.assoc,e,Category.assoc,D.diagonal,comp_whiskerRight_assoc]

private lemma backUp (h : m ≤ n) {a : Strict (k := k) v h} {b : AtStage D v (Nat.le.step h)}
    (hb : Back D v h a b) :
    ∃ d, Matches D v (Nat.le.step h) b d ∧
      Quot.mk Connects d = Quot.mk _ (upLift k v h (Nat.le_succ n) a) := by
  have : KanComplex (sphereStage (n+1+1)) := FamilyExtension.horns _
  obtain ⟨c,hc,eb,H⟩ := hb
  obtain ⟨ea,R,r₀,r₁,u,w⟩ := flipMove hc
  have hr : Box c.path a.path (c.vector ▷ Δ[1] ≫ (D.K n).map)
      (refAt (U := U) v h ▷ Δ[1] ≫ (D.K n).map) := ⟨R,r₀,r₁,u,w⟩
  obtain ⟨p,hp,hq⟩ := triangle (a := b.path ≫ t (n+1)) (b := c.path ≫ t (n+1))
    (panel D n c.vector) (panel D n (refAt (U := U) v h))
    (by rw [panelBot,panelBot]; exact boxPost _ H)
  rw [panelRight,panelRight] at hq
  rw [panelDiag,panelDiag,← eb,show refAt (U := U) v h ≫ nextMap (vectorStages U) n = _ from ref_comp v h (Nat.le_succ n)] at hp
  have sides : ι₀ ≫ p = b.vector ≫ k.app (n+1) ∧
      ι₁ ≫ p = refAt (U := U) v (Nat.le.step h) ≫ k.app (n+1) := by
    obtain ⟨T,_,d,l,r⟩ := hp
    rw [← d,← Category.assoc,← Category.assoc ι₁]
    constructor
    · rw [← ι₁_comp,Category.assoc,l,← Category.assoc,ι₁_comp,Category.assoc]
      exact congrArg (b.vector ≫ ·) (D.K (n+1)).finish
    · rw [← ι₁_comp,Category.assoc,r,← Category.assoc,ι₁_comp,Category.assoc]
      exact congrArg (refAt (U := U) v (Nat.le.step h) ≫ ·) (D.K (n+1)).finish
  let d : Strict (k := k) v (Nat.le.step h) := ⟨b.vector,p,sides.1,sides.2⟩
  have : KanComplex ((compactStages t).obj n.succ) := stageConditions.2 t _
  refine ⟨d,⟨rfl,hp⟩,Quot.sound (sameEnd _ _ ?_ hq ?_)⟩
  · change a.vector ≫ nextMap (vectorStages U) n = b.vector
    rw [ea,eb]
  · change Box _ (a.path ≫ nextMap (compactStages t) n) _ _
    rw [next_eq]
    exact boxPost _ hr

variable (k)
private abbrev target := (v ≫ stageMap U m) ≫ induced k
private abbrev Global := LClasses (induced k) (target k v)
private abbrev gi (t : Transitions) (n : ℕ) :=
  colimit.ι (reindex ⋙ compactStages t) (ULift.up n)

private lemma colcomp (A : ℕ ⥤ Base) {l : ℕ} (g : n ≤ l) :
    A.map (homOfLE g) ≫ colimit.ι (reindex ⋙ A) (ULift.up l) =
    colimit.ι (reindex ⋙ A) (ULift.up n) :=
  colimit.w (reindex ⋙ A) (homOfLE (show ULift.up n ≤ ULift.up l from g))

private lemma stage_nat (n : ℕ) :
    stageMap U n ≫ induced k = k.app n ≫ gi t n :=
  ι_colimMap (Functor.whiskerLeft reindex k) (ULift.up n)

private lemma refCol (h : m ≤ n) :
    (refAt (U := U) v h ≫ k.app n) ≫ gi t n = target k v := by
  rw [Category.assoc,← stage_nat,refAt,Category.assoc,← Category.assoc _ (stageMap _ _),
    show (vectorStages U).map (homOfLE h) ≫ stageMap U n = stageMap U m from colcomp _ h]
  exact (Category.assoc _ _ _).symm

private def rep (h : m ≤ n) (a : Strict (k := k) v h) :
    Rep (Functor.whiskerLeft reindex k) (target k v) :=
  ⟨ULift.up n,_,refCol k v h,a⟩

private def includeClass (h : m ≤ n) : SC v k h → Global k v :=
  push _ _ (stage_nat k n).symm (refCol k v h)

private lemma include_mk (h : m ≤ n) (a : Strict (k := k) v h) :
    includeClass k v h (Quot.mk _ a) = Quot.mk _ (rep k v h a).realize := rfl

private lemma include_advance {l : ℕ} (h : m ≤ n) (g : n ≤ l) (a : SC v k h) :
    includeClass k v (h.trans g) (advance k v h g a) = includeClass k v h a := by
  induction a using Quot.inductionOn with
  | h a =>
    change Quot.mk Connects (send _ _ (stage_nat k l).symm (refCol k v (h.trans g))
      (upLift k v h g a)) = Quot.mk _ (send _ _ (stage_nat k n).symm (refCol k v h) a)
    apply congrArg (Quot.mk _)
    simp only [upLift,send,Category.assoc,stageMap,gi,colcomp]

private lemma advance_trans {l r : ℕ} (h : m ≤ n) (g : n ≤ l) (p : l ≤ r) (a : SC v k h) :
    advance k v (h.trans g) p (advance k v h g a) = advance k v h (g.trans p) a := by
  induction a using Quot.inductionOn with
  | h a =>
    change Quot.mk Connects (upLift k v _ p (upLift k v h g a)) =
      Quot.mk _ (upLift k v h (g.trans p) a)
    apply congrArg (Quot.mk _)
    simp [upLift,send,← Functor.map_comp]

private lemma descendFixed [X.Finite] (a : Lift (induced k) (target k v)) :
    ∃ (n : ℕ) (h : m ≤ n) (b : Strict (k := k) v h),
      b.vector ≫ stageMap U n = a.vector ∧ b.path ≫ gi t n = a.path := by
  obtain ⟨l,g,b,d,e⟩ := descendOver (Functor.whiskerLeft reindex k)
    _ (refCol k v (le_refl m)).symm a
  have h : m ≤ l.down := (show ULift.up m ≤ l from leOfHom g)
  exact ⟨l.down,h,rebase b (ref_nat k v (le_refl m) h),d,e⟩

variable {k}
private def Compatible {Z : Type 1} (F : ∀ {n}, (h : m ≤ n) → SC v k h → Z) : Prop :=
  ∀ {n : ℕ} (h : m ≤ n) (a : SC v k h),
    F (Nat.le.step h) (advance k v h (Nat.le_succ n) a) = F h a

section Cocone
variable {Z : Type 1} (F : ∀ {n}, (h : m ≤ n) → SC v k h → Z) (hf : Compatible v (k := k) F)
include hf
private lemma iterate {l : ℕ} (h : m ≤ n) (g : n ≤ l) (a : SC v k h) :
    F (h.trans g) (advance k v h g a) = F h a := by
  induction g with
  | refl =>
    apply congrArg (F h)
    induction a using Quot.inductionOn with
    | h a =>
      change Quot.mk Connects (upLift k v h (le_refl n) a) = Quot.mk _ a
      apply congrArg (Quot.mk _)
      simp [upLift,send]
  | @step l g ih =>
    rw [← advance_trans k v h g (Nat.le_succ l)]
    exact (hf _ _).trans ih

open Filter
private lemma agree [X.Finite] {l : ℕ} (h : m ≤ n) (g : m ≤ l)
    (a : Strict (k := k) v h) (b : Strict (k := k) v g)
    (p : a.vector ≫ stageMap U n = b.vector ≫ stageMap U l)
    (q : a.path ≫ gi t n = b.path ≫ gi t l) :
    F h (Quot.mk _ a) = F g (Quot.mk _ b) := by
  have d := eventuallyEqual (A := reindex ⋙ vectorStages U) (i := ULift.up n) (l := ULift.up l)
    a.vector b.vector p
  have e := eventuallyEqual (A := reindex ⋙ compactStages t) (i := ULift.up n) (l := ULift.up l)
    a.path b.path q
  obtain ⟨r,u,w,s,t'⟩ := (d.and (e.and ((eventually_ge_atTop (ULift.up n)).and
    (eventually_ge_atTop (ULift.up l))))).exists
  have sn : n ≤ r.down := s
  have sl : l ≤ r.down := t'
  rw [← iterate v F hf h sn,← iterate v F hf g sl]
  apply congrArg (F (h.trans sn))
  change Quot.mk Connects (upLift k v h sn a) = Quot.mk _ (upLift k v g sl b)
  apply congrArg (Quot.mk _)
  simp only [upLift,send,Lift.mk.injEq]
  exact ⟨u (homOfLE s) (homOfLE t'),w (homOfLE s) (homOfLE t')⟩

omit hf in
private lemma prism [X.Finite] {a b : Lift (induced k) (target k v)} (c : Connects a b) :
    ∃ (n : ℕ) (h : m ≤ n) (l r : Strict (k := k) v h),
      F h (Quot.mk _ l) = F h (Quot.mk _ r) ∧
      l.vector ≫ stageMap U n = a.vector ∧ l.path ≫ gi t n = a.path ∧
      r.vector ≫ stageMap U n = b.vector ∧ r.path ≫ gi t n = b.path := by
  obtain ⟨d,e,f,p,q⟩ := c
  obtain ⟨n,h,z,u,w⟩ := descendFixed k (fst X Δ[1] ≫ v)
    (rebase d (by simp [target]))
  let y : Lift (k.app n) (fst X Δ[1] ≫ refAt (U := U) v h ≫ k.app n) :=
    rebase z (by simp [refAt])
  let l : Strict (k := k) v h := rebase (y.res ι₀) (by simp)
  let r : Strict (k := k) v h := rebase (y.res ι₁) (by simp)
  refine ⟨n,h,l,r,congrArg (F h) (Quot.sound (show Connects l r from ⟨y,rfl,rfl,rfl,rfl⟩)),
    ?_,?_,?_,?_⟩
  · exact (Category.assoc _ z.vector _).trans ((congrArg (ι₀ ≫ ·) u).trans e)
  · exact (Category.assoc _ z.path _).trans ((congrArg ((ι₀ : X ⟶ _) ▷ Δ[1] ≫ ·) w).trans p)
  · exact (Category.assoc _ z.vector _).trans ((congrArg (ι₁ ≫ ·) u).trans f)
  · exact (Category.assoc _ z.path _).trans ((congrArg ((ι₁ : X ⟶ _) ▷ Δ[1] ≫ ·) w).trans q)

private lemma extend [X.Finite] :
    ∃ G : Global k v → Z, ∀ {n : ℕ} (h : m ≤ n) (a : SC v k h),
      G (includeClass k v h a) = F h a := by
  choose N H A hv hp using descendFixed k v
  let R := Rep (Functor.whiskerLeft reindex k) (target k v)
  let f := fun a : R => F (H a.realize) (Quot.mk _ (A a.realize))
  have sound : ∀ a b : R, Together a b → f a = f b := by
    intro a b c
    obtain ⟨n,h,l,r,e,u,w,s,t'⟩ := prism v F ((together_iff a b).mp c)
    exact (agree v F hf _ _ _ l ((hv _).trans u.symm) ((hp _).trans w.symm)).trans
      (e.trans (agree v F hf _ _ r _ (s.trans (hv _).symm) (t'.trans (hp _).symm)))
  obtain ⟨E',hE⟩ := towerClasses U t k (target k v)
  refine ⟨(Quot.lift f sound) ∘ E'.symm,?_⟩
  intro n h a
  induction a using Quot.inductionOn with
  | h a =>
    rw [include_mk,Function.comp_apply,← hE,E'.symm_apply_apply]
    exact agree v F hf _ h _ a (hv (rep k v h a).realize) (hp (rep k v h a).realize)
end Cocone

private lemma vectorHom {s : X ⟶ Stable.BG t} {a b : Lift (induced k) s}
    (e : Quot.mk Connects a = Quot.mk _ b) : Nonempty (SSet.Homotopy a.vector b.vector) := by
  have : KanComplex (BO U) := kanLimit _ (fun i => JointFoundations.FND08.singularKan (PlaneSpace i.down))
  apply Cylinder.single
  have h := Quot.eq.mp e
  clear e
  induction h with
  | rel a b c =>
    obtain ⟨d,p,q,_⟩ := c
    refine .rel _ _ ⟨⟨d.vector,p,q,?_⟩⟩
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.property
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ x y => exact .trans _ _ _ x y

private def put (h : m ≤ n) (a : FC D v h) : Classes D v :=
  Quot.mk _ ⟨n,h,a⟩

private lemma interleave [X.Finite] :
    ∃ e : Classes D v ≃ Global k v, ∀ {n} (h : m ≤ n) (a : AtStage D v h)
      (b : Strict (k := k) v h), Matches D v h a b →
      e (mk D v h a) = Quot.mk _ (rep k v h b).realize := by
  choose A hA using fun (n : ℕ) (h : m ≤ n) => forward D v h
  choose B hB using fun (n : ℕ) (h : m ≤ n) => backward D v h
  have ab (n : ℕ) (h : m ≤ n) (a : SC v k h) :
      A _ (Nat.le.step h) (B n h a) = advance k v h (Nat.le_succ n) a := by
    induction a using Quot.inductionOn with
    | h a =>
      obtain ⟨b,hb⟩ := (hB n h a).1
      obtain ⟨d,hd,e⟩ := backUp D v h hb
      rw [(hB n h a).2 b hb,(hA _ _ b).2 d hd]
      exact e
  have step (n : ℕ) (h : m ≤ n) (a : AtStage D v h) (b : AtStage D v (Nat.le.step h))
      (hb : Step D v h a b) : B n h (A n h (Quot.mk _ a)) = Quot.mk _ b := by
    obtain ⟨c,hc⟩ := (hA n h a).1
    rw [(hA n h a).2 c hc]
    apply (hB n h c).2
    exact ⟨post (t n) a,flipMove (i := 0) (k := 1) hc,hb⟩
  have ba (n : ℕ) (h : m ≤ n) (a : FC D v h) :
      put D v (Nat.le.step h) (B n h (A n h a)) = put D v h a := by
    induction a using Quot.inductionOn with
    | h a =>
      obtain ⟨b,hb⟩ := hasStep D v h a
      rw [step n h a b hb]
      exact (Quot.sound (Rel.step h a b hb)).symm
  let f : Node D v → Global k v := fun x => includeClass k v x.hm (A _ x.hm x.val)
  have hf : ∀ a b, Rel D v a b → f a = f b := by
    rintro _ _ ⟨h,a,b,hb⟩
    change includeClass k v h (A _ h (Quot.mk _ a)) =
      includeClass k v (Nat.le.step h) (A _ _ (Quot.mk _ b))
    rw [← step _ h a b hb,ab,include_advance]
  let g := fun {n : ℕ} (h : m ≤ n) (a : SC v k h) => put D v (Nat.le.step h) (B n h a)
  have hg : Compatible v (k := k) g := by
    intro n h a
    unfold g
    rw [← ab n h a]
    exact ba _ _ _
  obtain ⟨R,hR⟩ := extend v g hg
  refine ⟨⟨Quot.lift f hf,R,?_,?_⟩,?_⟩
  · intro x
    induction x using Quot.inductionOn with
    | h x =>
      obtain ⟨n,h,a⟩ := x
      change R (includeClass k v h (A n h a)) = put D v h a
      rw [hR]
      exact ba _ _ _
  · intro x
    induction x using Quot.inductionOn with
    | h x =>
      obtain ⟨n,h,a,p,q⟩ := descendFixed k v x
      have ex : (rep k v h a).realize = x := by
        cases x
        simp only [rep,Rep.realize,stabilize,Lift.mk.injEq]
        exact ⟨p,q⟩
      rw [← ex,← include_mk,hR]
      change includeClass k v (Nat.le.step h) (A _ _ (B _ _ (Quot.mk _ a))) = _
      rw [ab,include_advance]
  · intro n h a b hb
    change includeClass k v h (A _ h (Quot.mk _ a)) = _
    rw [(hA n h a).2 b hb,include_mk]

private lemma matchId (h : m ≤ n) :
    Matches D v h (identityLift (D.f n) (refAt (U := U) v h))
      (identityLift (k.app n) (refAt (U := U) v h)) := by
  let x := refAt (U := U) v h
  refine ⟨rfl,(fst X Δ[1] ≫ x) ▷ Δ[1] ≫ (D.K n).map,?_,?_,?_,?_⟩
  · rw [← Category.assoc,ι₀_comp,Category.assoc,(D.K n).start]
    simp [identityLift,x]
  · rw [← Category.assoc,ι₁_comp,Category.assoc,(D.K n).finish]
    simp [identityLift,x]
  · rw [← comp_whiskerRight_assoc,← Category.assoc,ι₀_fst,Category.id_comp]; rfl
  · rw [← comp_whiskerRight_assoc,← Category.assoc,ι₁_fst,Category.id_comp]

private lemma pointed (h : m ≤ n) :
    (rep k v h (identityLift (k.app n) (refAt (U := U) v h))).realize =
      identityLift (induced k) (v ≫ stageMap U m) := by
  have e : refAt (U := U) v h ≫ stageMap U n = v ≫ stageMap U m := by
    rw [refAt,Category.assoc]
    exact congrArg (v ≫ ·) (colcomp (vectorStages U) h)
  simp only [rep,Rep.realize,stabilize,identityLift,Lift.mk.injEq]
  refine ⟨e,?_⟩
  change (fst _ _ ≫ refAt (U := U) v h ≫ k.app n) ≫ gi t n = _
  rw [Category.assoc,refCol k v h]

theorem classification : Theorem := by
  intro E π t U k _ _ hc
  constructor
  · obtain ⟨f,i,H,P,K,s,o,l⟩ := hc
    choose L b r d using l
    exact ⟨⟨f,i,H,P,K,s,o,L,b,r,d⟩⟩
  intro D X _ m v
  obtain ⟨e,he⟩ := interleave D v
  refine ⟨e,fun n h => ⟨?_,?_⟩⟩
  · rw [he _ _ _ (matchId D v h),pointed v h]
  intro a
  obtain ⟨_,hA⟩ := forward D v h
  obtain ⟨b,hb⟩ := (hA a).1
  refine ⟨⟨b,hb⟩,hasStep D v h a,fun d hd => ⟨(rep k v h d).realize,
    congrArg (· ≫ stageMap U n) hd.1,rfl,he h a d hd⟩,?_⟩
  intro c ec
  rw [he h a b hb] at ec
  rw [← hb.1]
  exact vectorHom ec

end IndexGeometry.TOP08.Difference.Shift
