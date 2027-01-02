import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberNaturalControl
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomFiberControl

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Roofs
open CategoryTheory.Limits HomotopicalAlgebra OrthogonalComparison OrthogonalSpec
open ConvolutionSpec LevelSpec Filtration Filtration.Reedy Controlled
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits
local instance : HasLimitsOfSize.{0,0} Sp.{0} := LevelModel.orthLimits
local instance : orthWeak.{0}.HasTwoOutOfThreeProperty := StableModel.stableTwo restriction
local instance : TF.IsStableUnderBaseChange := by
  obtain ⟨G,_,h,_⟩ := LevelModel.both.{0}.2.2.2.2.1
  unfold TF
  rw [← h.1]
  infer_instance

local instance : TF.IsMultiplicative := by
  obtain ⟨G,_,h,_⟩ := LevelModel.both.{0}.2.2.2.2.1
  unfold TF
  rw [← h.1]
  exact { id_mem := fun _ _ => (gens G).rlp.id_mem _, comp_mem := fun f g hf hg i => (gens G).rlp.comp_mem _ _ (hf i) (hg i) }

variable {X Y Z U : Reedy.Diagram}

structure Roof (X Y : Reedy.Diagram) where
  A : Reedy.Diagram
  B : Reedy.Diagram
  p : A ⟶ X
  j : Y ⟶ B
  f : A ⟶ B
  hp : TF p
  hj : TC j

def Step (r s : Roof X Y) : Prop :=
  ∃ (a : r.A ⟶ s.A) (b : r.B ⟶ s.B),
    a ≫ s.p = r.p ∧ r.j ≫ b = s.j ∧ r.f ≫ b = a ≫ s.f

abbrev Classes (X Y : Reedy.Diagram) := Quot (Step (X := X) (Y := Y))
abbrev cl (r : Roof X Y) : Classes X Y := Quot.mk Step r

variable (D : DayModel)

def strict (f : X ⟶ Y) : Roof X Y where
  A := X
  B := Y
  p := 𝟙 _
  j := 𝟙 _
  f := f
  hp := TF.id_mem _
  hj := by
    let := D.mc
    have : TC.ContainsIdentities := by
      unfold TC
      rw [← D.hc,← D.hw]
      change ((trivialCofibrations Sp.{0}).functorCategory Index).ContainsIdentities
      exact ⟨fun _ _ => (trivialCofibrations Sp.{0}).id_mem _⟩
    exact TC.id_mem _

def post (r : Roof X Y) (u : Y ⟶ Z) : Roof X Z where
  A := r.A
  B := pushout r.j u
  p := r.p
  j := pushout.inr _ _
  f := r.f ≫ pushout.inl _ _
  hp := r.hp
  hj := by
    let := D.mc
    have : TC.IsStableUnderCobaseChange := by
      unfold TC
      rw [← D.hc,← D.hw]
      change ((trivialCofibrations Sp.{0}).functorCategory Index).IsStableUnderCobaseChange
      infer_instance
    exact MorphismProperty.pushout_inr _ _ r.hj

lemma post_step {r s : Roof X Y} (e : Step r s) (u : Y ⟶ Z) :
    Step (post D r u) (post D s u) := by
  obtain ⟨a,b,ha,hb,hf⟩ := e
  refine ⟨a,pushout.desc (b ≫ pushout.inl s.j u) (pushout.inr s.j u)
    (by rw [← Category.assoc,hb,pushout.condition]),ha,?_,?_⟩
  · exact pushout.inr_desc _ _ _
  · dsimp only [post]
    rw [Category.assoc,pushout.inl_desc,← Category.assoc,hf,Category.assoc]

def act (u : Y ⟶ Z) : Classes X Y → Classes X Z :=
  Quot.lift (fun r => cl (post D r u)) (fun _ _ e => Quot.sound (post_step D e u))

lemma act_square (r : Roof X Y) (s : Roof X Z) (u : Y ⟶ Z)
    (a : r.A ⟶ s.A) (b : r.B ⟶ s.B)
    (ha : a ≫ s.p = r.p) (hb : r.j ≫ b = u ≫ s.j)
    (hf : r.f ≫ b = a ≫ s.f) : act D u (cl r) = cl s := by
  change cl (post D r u) = cl s
  apply Quot.sound
  refine ⟨a,pushout.desc b s.j hb,ha,pushout.inr_desc _ _ _,?_⟩
  dsimp only [post]
  rw [Category.assoc,pushout.inl_desc,hf]

def homs (X : Reedy.Diagram) : Reedy.Diagram ⥤ Type 1 where
  obj := Classes X
  map u := TypeCat.ofHom (act D u)
  map_id Y := by
    ext x
    induction x using Quot.inductionOn with
    | _ r => exact act_square D r r (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) (by simp)
  map_comp {Y Z U} u v := by
    ext x
    induction x using Quot.inductionOn with
    | _ r =>
      let b := pushout.desc (pushout.inl r.j (u ≫ v)) (v ≫ pushout.inr r.j (u ≫ v))
        (by rw [pushout.condition,Category.assoc])
      refine (act_square D (post D r u) (post D r (u ≫ v)) v (𝟙 _) b
        (Category.id_comp _) (pushout.inr_desc _ _ _) ?_).symm
      dsimp only [post,b]
      rw [Category.id_comp,Category.assoc,pushout.inl_desc]

abbrev fac := Generator.factorData.functorCategory Index
abbrev splitMap (v : Y ⟶ Z) := fac.factorizationData v

def back (r : Roof X Z) {w : Y ⟶ Z} (hw : W w) : Roof X Y where
  A := pullback r.f (splitMap (w ≫ r.j)).p
  B := (splitMap (w ≫ r.j)).Z
  p := pullback.fst _ _ ≫ r.p
  j := (splitMap (w ≫ r.j)).i
  f := pullback.snd _ _
  hp := TF.comp_mem _ _ (MorphismProperty.pullback_fst _ _ (splitMap _).hp) r.hp
  hj := by
    let c := splitMap (w ≫ r.j)
    intro i
    refine ⟨c.hi i,orthWeak.of_postcomp (c.i.app i) (c.p.app i) (weakTF c.hp i) ?_⟩
    change orthWeak ((c.i ≫ c.p).app i)
    rw [c.fac]
    exact orthWeak.comp_mem _ _ (hw i) (r.hj i).2

lemma back_step (r : Roof X Z) (s : Roof X U) {w : Y ⟶ Z} {v : Y ⟶ U}
    (hw : W w) (hv : W v) (a : r.A ⟶ s.A) (b : r.B ⟶ s.B)
    (ha : a ≫ s.p = r.p) (hb : (w ≫ r.j) ≫ b = v ≫ s.j)
    (hf : r.f ≫ b = a ≫ s.f) :
    Step (back r hw) (back s hv) := by
  let l : Arrow.mk (w ≫ r.j) ⟶ Arrow.mk (v ≫ s.j) :=
    Arrow.homMk (𝟙 Y) b ((Category.id_comp _).trans hb.symm)
  let m := fac.mapZ l
  have i : (splitMap (w ≫ r.j)).i ≫ m = (splitMap (v ≫ s.j)).i :=
    (fac.i_mapZ l).trans (Category.id_comp _)
  have t : (splitMap (w ≫ r.j)).p ≫ b = m ≫ (splitMap (v ≫ s.j)).p :=
    (fac.mapZ_p l).symm
  refine ⟨pullback.map _ _ _ _ a m b hf t,m,?_,i,?_⟩
  · dsimp only [back,pullback.map]
    rw [← Category.assoc,pullback.lift_fst,Category.assoc,ha]
  · exact (pullback.lift_snd _ _ _).symm

def retreat {w : Y ⟶ Z} (hw : W w) : Classes X Z → Classes X Y :=
  Quot.lift (fun r => cl (back r hw)) (by
    rintro r s ⟨a,b,ha,hb,hf⟩
    exact Quot.sound (back_step r s hw hw a b ha (by rw [Category.assoc,hb]) hf))

lemma forward_back {w : Y ⟶ Z} (hw : W w) (r : Roof X Z) :
    act D w (cl (back r hw)) = cl r := by
  exact act_square D _ _ w (pullback.fst _ _) (splitMap (w ≫ r.j)).p rfl
    (splitMap _).fac pullback.condition.symm

lemma back_forward {w : Y ⟶ Z} (hw : W w) (r : Roof X Y) :
    cl (back (post D r w) hw) = cl r := by
  letI := D.mc
  have : orthWeak.{0}.ContainsIdentities := by rw [← D.hw]; infer_instance
  have e : W (𝟙 Y) := fun _ => orthWeak.id_mem _
  have h : Step (back r e) (back (post D r w) hw) :=
    back_step r (post D r w) e hw (𝟙 _) (pushout.inl r.j w) (Category.id_comp _)
      (by rw [Category.id_comp,pushout.condition]; rfl) (Category.id_comp _).symm
  refine (Quot.sound h).symm.trans ?_
  have h' := forward_back D e r
  exact ((congrArg (fun f => f (cl (back r e))) ((homs D X).map_id Y)).symm.trans h')

lemma inverts (X : Reedy.Diagram) : W.IsInvertedBy (homs D X) := by
  intro Y Z w hw
  refine ⟨TypeCat.ofHom (retreat hw),?_,?_⟩
  · ext x
    induction x using Quot.inductionOn with
    | _ r => exact back_forward D hw r
  · ext x
    induction x using Quot.inductionOn with
    | _ r => exact forward_back D hw r

lemma strict_act (f : X ⟶ Y) :
    (homs D X).map f (cl (strict D (𝟙 X))) = cl (strict D f) :=
  act_square D _ _ f (𝟙 _) f (Category.id_comp _) (by simp [strict]) (by simp [strict])

/-- Equality in the localization is witnessed by a zigzag of commuting
strict diagrams with fixed endpoints. -/
theorem zigzag (f g : X ⟶ Y) (e : W.Q.map f = W.Q.map g) :
    Relation.EqvGen Step (strict D f) (strict D g) := by
  have h := congrArg (Localization.Construction.lift (homs D X) (inverts D X)).map e
  rw [Spans.lift_map,Spans.lift_map] at h
  apply Quot.eqvGen_exact
  change cl (strict D f) = cl (strict D g)
  rw [← strict_act D f,← strict_act D g,h]

def Represents (r : Roof X Y) (m : W.Q.obj X ⟶ W.Q.obj Y) : Prop :=
  W.Q.map r.p ≫ m ≫ W.Q.map r.j = W.Q.map r.f

lemma Represents.post {r : Roof X Y} {m : W.Q.obj X ⟶ W.Q.obj Y}
    (e : Represents r m) (u : Y ⟶ Z) :
    Represents (Roofs.post D r u) (m ≫ W.Q.map u) := by
  dsimp only [Represents,Roofs.post]
  rw [Category.assoc m,← W.Q.map_comp,← pushout.condition,W.Q.map_comp,
    ← Category.assoc m,← Category.assoc,e,W.Q.map_comp]

lemma Represents.back {r : Roof X Z} {m : W.Q.obj X ⟶ W.Q.obj Z}
    (e : Represents r m) {w : Y ⟶ Z} (hw : W w) :
    Represents (Roofs.back r hw) (m ≫ (Localization.isoOfHom W.Q W w hw).inv) := by
  let c := splitMap (w ≫ r.j)
  have : IsIso (W.Q.map c.p) := W.Q_inverts _ (weakTF c.hp)
  let t := Localization.isoOfHom W.Q W w hw
  let l := pullback.fst r.f c.p
  let b := pullback.snd r.f c.p
  change W.Q.map (l ≫ r.p) ≫ (m ≫ t.inv) ≫ W.Q.map c.i = W.Q.map b
  rw [← cancel_mono (W.Q.map c.p),Category.assoc,Category.assoc,← W.Q.map_comp,
    c.fac,W.Q.map_comp w r.j,Category.assoc m,show W.Q.map w = t.hom from rfl,
    Iso.inv_hom_id_assoc,W.Q.map_comp,Category.assoc,e,← W.Q.map_comp,← W.Q.map_comp]
  exact congrArg W.Q.map pullback.condition

include D in
theorem represent (m : W.Q.obj X ⟶ W.Q.obj Y) : ∃ r : Roof X Y, Represents r m := by
  let P : StructuredArrow (W.Q.obj X) W.Q → Prop := fun b =>
    ∃ r : Roof X b.right, Represents r b.hom
  refine Localization.induction_structuredArrow W.Q W P ?_ ?_ ?_ (StructuredArrow.mk m)
  · refine ⟨strict D (𝟙 X),?_⟩
    change W.Q.map (𝟙 X) ≫ 𝟙 _ ≫ W.Q.map (𝟙 X) = W.Q.map (𝟙 X)
    simp
  · rintro A B u b ⟨r,e⟩
    exact ⟨_,e.post D u⟩
  · rintro A B u hu b ⟨r,e⟩
    exact ⟨_,e.back hu⟩

lemma right_weak (r : Roof X Y) : W r.j := fun i => (r.hj i).2

/-- The identity element of the functor of roofs detects every
representative of a fixed localized morphism. -/
lemma class_of_rep {m : W.Q.obj X ⟶ W.Q.obj Y} {r : Roof X Y} (hr : Represents r m) :
    (Localization.Construction.lift (homs D X) (inverts D X)).map m
      (cl (strict D (𝟙 X))) = cl r := by
  let q : Roof X r.A := ⟨r.A,r.A,r.p,𝟙 _,𝟙 _,r.hp,(strict D (𝟙 r.A)).hj⟩
  have hp : (homs D X).map r.p (cl q) = cl (strict D (𝟙 X)) :=
    act_square D q _ r.p r.p r.p (Category.comp_id _) (by simp [q,strict]) (by simp [q,strict])
  let s : Roof X r.B := ⟨r.A,r.B,r.p,𝟙 _,r.f,r.hp,(strict D (𝟙 r.B)).hj⟩
  have hf : (homs D X).map r.f (cl q) = cl s :=
    act_square D q s _ (𝟙 _) r.f (Category.id_comp _) (by simp [q,s]) (by simp [q,s])
  have hj : (homs D X).map r.j (cl r) = cl s :=
    act_square D r s _ (𝟙 _) (𝟙 _) (Category.id_comp _) (by simp [s]) (by simp [s])
  have h := congrArg (Localization.Construction.lift (homs D X) (inverts D X)).map hr
  rw [Functor.map_comp,Functor.map_comp,Spans.lift_map,Spans.lift_map,Spans.lift_map] at h
  have := inverts D X r.j (right_weak r)
  apply (ConcreteCategory.bijective_of_isIso ((homs D X).map r.j)).1
  rw [← hp,hj,← hf]
  exact ConcreteCategory.congr_hom h (cl q)

include D in
theorem compare {m : W.Q.obj X ⟶ W.Q.obj Y} {r s : Roof X Y}
    (hr : Represents r m) (hs : Represents s m) :
    Relation.EqvGen Step r s :=
  Quot.eqvGen_exact ((class_of_rep D hr).symm.trans (class_of_rep D hs))

def pre (r : Roof Y Z) (u : X ⟶ Y) : Roof X Z where
  A := pullback u r.p
  B := r.B
  p := pullback.fst _ _
  j := r.j
  f := pullback.snd _ _ ≫ r.f
  hp := MorphismProperty.pullback_fst _ _ r.hp
  hj := r.hj

lemma Represents.pre {r : Roof Y Z} {m : W.Q.obj Y ⟶ W.Q.obj Z}
    (e : Represents r m) (u : X ⟶ Y) :
    Represents (Roofs.pre r u) (W.Q.map u ≫ m) := by
  dsimp only [Represents,Roofs.pre]
  rw [Category.assoc,← Category.assoc,← W.Q.map_comp,pullback.condition,W.Q.map_comp,
    Category.assoc,e,W.Q.map_comp]

lemma Step.weak {r s : Roof X Y} (a : r.A ⟶ s.A) (b : r.B ⟶ s.B)
    (ha : a ≫ s.p = r.p) (hb : r.j ≫ b = s.j) : W a ∧ W b := by
  constructor
  · intro i
    apply orthWeak.of_postcomp _ (s.p.app i) (weakTF s.hp i)
    change orthWeak ((a ≫ s.p).app i)
    rw [ha]
    exact weakTF r.hp i
  · intro i
    apply orthWeak.of_precomp (r.j.app i) _ (right_weak r i)
    change orthWeak ((r.j ≫ b).app i)
    rw [hb]
    exact right_weak s i

lemma Step.forward {r s : Roof X Y} {m : W.Q.obj X ⟶ W.Q.obj Y}
    (h : Step r s) : Represents r m ↔ Represents s m := by
  obtain ⟨a,b,ha,hb,hf⟩ := h
  obtain ⟨wa,wb⟩ := Step.weak a b ha hb
  have := W.Q_inverts _ wa
  have := W.Q_inverts _ wb
  unfold Represents
  rw [← cancel_mono (W.Q.map b),← cancel_epi (W.Q.map a)]
  rw [Category.assoc,Category.assoc,← W.Q.map_comp r.j,hb,← W.Q.map_comp r.f,hf,
    W.Q.map_comp,← Category.assoc (W.Q.map a),← W.Q.map_comp a s.p,ha]

open Enriched BottSpaceSpec ThomFunctorSpec
local notation "Jd" => Realized.post derived Interchange.canonical.weak

variable {B : BU} {M : Realization B} {E : Exhaustion B}

abbrev baseArrow {P Q : Base B} (u : Over P Q) (M : Realization B) (E : Exhaustion B) :
    Xof M E P ⟶ Xof M E Q :=
  Functor.whiskerRight (onBase M E u) derived

/-- The comparison is between strict maps with two different resolutions
of the source and target. No choices have to be natural in the base. -/
theorem operation_zigzags (a : Operation M E) :
    ∃ r : ∀ P : Base B, Roof (Xof M E P) (Xof M E P),
      (∀ P, Represents (r P) ((Jd).map (a.iso P).hom)) ∧
      (∀ P i, orthQ.map ((r P).f.app i) = orthQ.map (((r P).p ≫ (r P).j).app i)) ∧
      ∀ {P Q : Base B} (u : Over P Q),
        Relation.EqvGen Step (post D (r P) (baseArrow u M E)) (pre (r Q) (baseArrow u M E)) := by
  choose r hr using fun P => represent D (X := Xof M E P) (Y := Xof M E P) ((Jd).map (a.iso P).hom)
  refine ⟨r,hr,?_,?_⟩
  · intro P i
    have eq := congrArg (Reedy.evaluate i).map (hr P)
    rw [Functor.map_comp,Functor.map_comp,eval_node _ i (a.node P i.down)] at eq
    erw [Category.id_comp,← Functor.map_comp,← W.Q.map_comp,evaluate_map,evaluate_map] at eq
    exact eq.symm
  · intro P Q u
    have e := congrArg (Jd).map (a.natural u)
    rw [Functor.map_comp,Functor.map_comp,post_map] at e
    apply compare D ((hr P).post D (baseArrow u M E))
    rw [← show W.Q.map (baseArrow u M E) ≫ (Jd).map (a.iso Q).hom =
      (Jd).map (a.iso P).hom ≫ W.Q.map (baseArrow u M E) from e]
    exact (hr Q).pre _
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Roofs

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Extension
open CategoryTheory.Limits OrthogonalSpec Filtration Filtration.Reedy
open BottSpaceSpec ThomFunctorSpec Controlled Roofs OrthogonalComparison ConvolutionSpec
open TelescopeSpec (next)
open JointGeometry.Spectra.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Compatible
variable [Preadditive ThomFunctorSpec.H] {A B C D F G : Index ⥤ ThomFunctorSpec.H}
  {b : Edges A B} {c : Edges C D} {d : Edges F G}

lemma refl (b : Edges A B) : Compatible b b (𝟙 _) (𝟙 _) := by
  exact ⟨fun _ => 0,fun _ => by simp⟩

lemma comp {s : A ⟶ C} {t : B ⟶ D} {u : C ⟶ F} {v : D ⟶ G}
    (h : Compatible b c s t) (k : Compatible c d u v) :
    Compatible b d (s ≫ u) (t ≫ v) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨fun i => x i ≫ v.app i + s.app i ≫ y i,fun i => ?_⟩
  have e := congrArg (· ≫ v.app (next i)) (hx i)
  have a := congrArg (s.app i ≫ ·) (hy i)
  simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.assoc,
    v.naturality] at e a
  simp only [NatTrans.comp_app,Preadditive.add_comp,Preadditive.comp_add,Category.assoc,
    s.naturality_assoc]
  rw [← sub_add_sub_cancel _ (s.app i ≫ c i ≫ v.app (next i)),e,a]
  abel

lemma rev (s : A ≅ C) (t : B ≅ D) (h : Compatible b c s.hom t.hom) :
    Compatible c b s.inv t.inv := by
  obtain ⟨x,hx⟩ := h
  refine ⟨fun i => -(s.inv.app i ≫ x i ≫ t.inv.app i),fun i => ?_⟩
  have e := congrArg (fun f => s.inv.app i ≫ f ≫ t.inv.app (next i)) (hx i)
  simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.assoc,
    t.inv.naturality,Iso.hom_inv_id_app,Category.comp_id,Iso.inv_hom_id_app_assoc] at e
  rw [Preadditive.neg_comp,Preadditive.comp_neg,neg_sub_neg,Category.assoc,Category.assoc,
    s.inv.naturality_assoc]
  simpa only [neg_sub] using congrArg Neg.neg e

lemma out (b : Edges A B) (s : A ≅ C) (t : B ≅ D) :
    Compatible b (fun i => s.inv.app i ≫ b i ≫ t.hom.app (next i)) s.hom t.hom := by
  exact ⟨fun _ => 0,fun i => by simp⟩
end Compatible

variable (D : DayModel) (S : ThomFunctorSpec.H ≌ ThomFunctorSpec.H)
abbrev N (X : Reedy.Diagram) := nodes X ⋙ L
abbrev Nmap {X Y : Reedy.Diagram} (u : X ⟶ Y) : N X ⟶ N Y :=
  Functor.whiskerRight (nodeMap u) L
abbrev SN (S : ThomFunctorSpec.H ≌ ThomFunctorSpec.H) (X : Reedy.Diagram) := N X ⋙ S.functor
abbrev SNmap (S : ThomFunctorSpec.H ≌ ThomFunctorSpec.H) {X Y : Reedy.Diagram} (u : X ⟶ Y) : SN S X ⟶ SN S Y :=
  Functor.whiskerRight (Nmap u) S.functor

lemma N_comp {X Y Z : Reedy.Diagram} (u : X ⟶ Y) (v : Y ⟶ Z) :
    Nmap (u ≫ v) = Nmap u ≫ Nmap v := by
  ext i : 2
  simp only [Nmap,nodeMap,Functor.whiskerRight_app,Functor.map_comp,NatTrans.comp_app]

lemma SN_comp {X Y Z : Reedy.Diagram} (u : X ⟶ Y) (v : Y ⟶ Z) :
    SNmap S (u ≫ v) = SNmap S u ≫ SNmap S v := by
  unfold SNmap
  rw [N_comp,Functor.whiskerRight_comp]

/-- A rule on strict parallel pairs, needed only for equal node maps. -/
def Same {X Y : Reedy.Diagram} (f g : X ⟶ Y) :=
  ∀ i, orthQ.map (f.app i) = orthQ.map (g.app i)

structure Rule [Preadditive ThomFunctorSpec.H] (S : ThomFunctorSpec.H ≌ ThomFunctorSpec.H) where
  edge : ∀ {X Y : Reedy.Diagram} (f g : X ⟶ Y), Same f g → Edges (SN S X) (N Y)
  square : ∀ {X Y X' Y' : Reedy.Diagram} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (e : Same f g) (e' : Same f' g') (s : X ⟶ X') (t : Y ⟶ Y'),
    f ≫ t = s ≫ f' → g ≫ t = s ≫ g' →
      Compatible (edge f g e) (edge f' g' e') (SNmap S s) (Nmap t)

variable {X Y X' Y' : Reedy.Diagram}

def src (r : Roof X Y) : SN S r.A ≅ SN S X :=
  Functor.isoWhiskerRight (sourceIso D r.p (weakTF r.hp)) S.functor

def tgt (r : Roof X Y) : N r.B ≅ N Y :=
  (sourceIso D r.j (right_weak r)).symm

variable [Preadditive H] {S} (R : Rule S)

def Normal (r : Roof X Y) (g : X ⟶ Y) (e : Same r.f (r.p ≫ g ≫ r.j)) :
    Edges (SN S X) (N Y) :=
  fun i => (src D S r).inv.app i ≫ R.edge _ _ e i ≫ (tgt D r).hom.app (next i)

lemma normal_square {r : Roof X Y} {r' : Roof X' Y'} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (e : Same r.f (r.p ≫ g ≫ r.j)) (e' : Same r'.f (r'.p ≫ g' ≫ r'.j))
    (u : X ⟶ X') (v : Y ⟶ Y') (s : r.A ⟶ r'.A) (t : r.B ⟶ r'.B)
    (hg : g ≫ v = u ≫ g') (hs : s ≫ r'.p = r.p ≫ u)
    (ht : r.j ≫ t = v ≫ r'.j) (hf : r.f ≫ t = s ≫ r'.f) :
    Compatible (Normal D R r g e) (Normal D R r' g' e') (SNmap S u) (Nmap v) := by
  have h := R.square e e' s t hf (by
    rw [Category.assoc,Category.assoc,ht,← Category.assoc g,hg,
      ← Category.assoc s,hs,Category.assoc,Category.assoc])
  have k := ((Compatible.rev (src D S r) (tgt D r)
    (Compatible.out (R.edge _ _ e) _ _)).comp h).comp
    (Compatible.out (R.edge _ _ e') (src D S r') (tgt D r'))
  have a : (src D S r).inv ≫ SNmap S s ≫ (src D S r').hom = SNmap S u := by
    rw [← cancel_epi (src D S r).hom,Iso.hom_inv_id_assoc]
    change SNmap S s ≫ SNmap S r'.p = SNmap S r.p ≫ SNmap S u
    rw [← SN_comp,hs,SN_comp]
  have b : (tgt D r).inv ≫ Nmap t ≫ (tgt D r').hom = Nmap v := by
    rw [← cancel_mono (tgt D r').inv,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    change Nmap r.j ≫ Nmap t = Nmap v ≫ Nmap r'.j
    rw [← N_comp,ht,N_comp]
  rw [Category.assoc,Category.assoc (tgt D r).inv,a,b] at k
  exact k

lemma step_same {r s : Roof X Y} (h : Step r s) (g : X ⟶ Y) :
    Same r.f (r.p ≫ g ≫ r.j) ↔ Same s.f (s.p ≫ g ≫ s.j) := by
  obtain ⟨a,b,ha,hb,hf⟩ := h
  obtain ⟨wa,wb⟩ := Step.weak a b ha hb
  unfold Same
  apply forall_congr'
  intro i
  have := orthWeak.Q_inverts _ (wa i)
  have := orthWeak.Q_inverts _ (wb i)
  have x : (r.p ≫ g ≫ r.j) ≫ b = a ≫ s.p ≫ g ≫ s.j := by
    rw [Category.assoc,Category.assoc,hb,← Category.assoc a,ha]
  rw [← cancel_mono (orthQ.map (b.app i)),← cancel_epi (orthQ.map (a.app i))]
  simp only [← orthQ.map_comp]
  exact Iff.of_eq (congrArg₂ Eq (congrArg orthQ.map (NatTrans.congr_app hf i))
    (congrArg orthQ.map (NatTrans.congr_app x i)))

lemma N_id (X : Reedy.Diagram) : Nmap (𝟙 X) = 𝟙 _ := by
  ext i : 2
  simp only [Nmap,nodeMap,Functor.whiskerRight_app,NatTrans.id_app]
  erw [replace.map_id,NatTrans.id_app,restriction.map_id,L.map_id]
  rfl

lemma SN_id (X : Reedy.Diagram) : SNmap S (𝟙 X) = 𝟙 _ := by
  ext i : 2
  simp only [SNmap,N_id,Functor.whiskerRight_app,NatTrans.id_app]
  exact S.functor.map_id _

lemma normal_chain {r s : Roof X Y} (h : Relation.EqvGen Step r s) (g : X ⟶ Y) :
    (Same r.f (r.p ≫ g ≫ r.j) ↔ Same s.f (s.p ≫ g ≫ s.j)) ∧
    ∀ e e', Compatible (Normal D R r g e) (Normal D R s g e') (𝟙 _) (𝟙 _) := by
  induction h with
  | rel r s h =>
    refine ⟨step_same h g,fun e e' => ?_⟩
    obtain ⟨a,b,ha,hb,hf⟩ := h
    simpa only [SN_id,N_id] using normal_square D R e e' (𝟙 _) (𝟙 _) a b
      (by simp) (by simpa using ha) (by simpa using hb) hf
  | refl r => exact ⟨Iff.rfl,fun _ _ => Compatible.refl _⟩
  | symm r s h ih =>
    exact ⟨ih.1.symm,fun e e' => Compatible.rev (Iso.refl _) (Iso.refl _) (ih.2 e' e)⟩
  | trans r s t h k ih ik =>
    refine ⟨ih.1.trans ik.1,fun e e' => ?_⟩
    have m := ih.1.mp e
    simpa only [Category.id_comp] using (ih.2 e m).comp (ik.2 m e')

local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits
local instance : HasLimitsOfSize.{0,0} Sp.{0} := LevelModel.orthLimits

lemma through {r : Roof X X} {s : Roof Y Y} (u : X ⟶ Y)
    (e : Same r.f (r.p ≫ 𝟙 X ≫ r.j)) (e' : Same s.f (s.p ≫ 𝟙 Y ≫ s.j))
    (hz : Relation.EqvGen Step (Roofs.post D r u) (Roofs.pre s u)) :
    Compatible (Normal D R r (𝟙 X) e) (Normal D R s (𝟙 Y) e') (SNmap S u) (Nmap u) := by
  have h : Same (Roofs.post D r u).f
      ((Roofs.post D r u).p ≫ u ≫ (Roofs.post D r u).j) := by
    intro i
    dsimp only [Roofs.post]
    rw [← pushout.condition,← Category.assoc,NatTrans.comp_app,NatTrans.comp_app,
      Functor.map_comp,Functor.map_comp,e i,Category.id_comp]
  have c := normal_chain D R hz u
  have k := c.1.mp h
  have a := normal_square D R e h (𝟙 X) u (𝟙 _) (pushout.inl r.j u)
    rfl (by simp [Roofs.post]) pushout.condition (by simp [Roofs.post])
  have b := normal_square D R k e' u (𝟙 Y) (pullback.snd u s.p) (𝟙 _)
    rfl pullback.condition.symm (by simp [Roofs.pre]) (by simp [Roofs.pre])
  simpa only [SN_id,N_id,Category.id_comp,Category.comp_id] using
    (a.comp (c.2 h k)).comp b

open Enriched
local notation "Jd" => Realized.post derived Interchange.canonical.weak

theorem natural_errors {B : BU} {M : Realization B} {E : Exhaustion B} (a : Operation M E) :
    ∃ r : ∀ P : Base B, Roof (Xof M E P) (Xof M E P),
      (∀ P, Represents (r P) ((Jd).map (a.iso P).hom)) ∧
      ∃ e : ∀ P, Same (r P).f ((r P).p ≫ 𝟙 _ ≫ (r P).j),
      ∀ {P Q : Base B} (u : Over P Q), Compatible
        (Normal D R (r P) (𝟙 _) (e P)) (Normal D R (r Q) (𝟙 _) (e Q))
        (SNmap S (baseArrow u M E)) (Nmap (baseArrow u M E)) := by
  obtain ⟨r,hr,hn,hz⟩ := operation_zigzags D a
  have e (P) : Same (r P).f ((r P).p ≫ 𝟙 _ ≫ (r P).j) := by
    rw [Category.id_comp]
    exact hn P
  exact ⟨r,hr,e,fun {_ _} u => through D R _ (e _) (e _) (hz u)⟩

namespace Defect
open JointGeometry.StableModels.SuspensionGeometry.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
variable (S : ThomFunctorSpec.H ≌ ThomFunctorSpec.H)
  (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
  {A B C F U V : ConvenientSpectrum.{0}} {f : A ⟶ B} {g : C ⟶ F} {k : U ⟶ V}

def splitAt (hf : L.map f = 0) := (splitting S α hf).choose

lemma exists_error (hf : L.map f = 0) (hg : L.map g = 0) (s : A ⟶ C) (t : B ⟶ F)
    (h : f ≫ t = s ≫ g) :
    ∃ x, x ≫ incl g = splitAt S α hf ≫ mapCone s t h -
      S.functor.map (L.map s) ≫ splitAt S α hg := by
  apply lift_diff S α
  unfold splitAt
  rw [Category.assoc,map_bd,← Category.assoc,(splitting S α hf).choose_spec,
    Category.id_comp,Category.assoc,(splitting S α hg).choose_spec,Category.comp_id]

def err (hf : L.map f = 0) (hg : L.map g = 0) (s : A ⟶ C) (t : B ⟶ F)
    (h : f ≫ t = s ≫ g) := (exists_error S α hf hg s t h).choose

lemma err_comp (hf : L.map f = 0) (hg : L.map g = 0) (hk : L.map k = 0)
    (s : A ⟶ C) (t : B ⟶ F) (h : f ≫ t = s ≫ g)
    (u : C ⟶ U) (v : F ⟶ V) (j : g ≫ v = u ≫ k) :
    err S α hf hk (s ≫ u) (t ≫ v) (by rw [← Category.assoc,h,Category.assoc,j,Category.assoc]) =
    err S α hf hg s t h ≫ L.map v + S.functor.map (L.map s) ≫ err S α hg hk u v j := by
  obtain ⟨r,hr⟩ := (((Triangles.exactness (inferInstance : Preadditive ThomFunctorSpec.H) k).1 _).1
    (𝟙 _)).mp (by dsimp only; rw [Category.comp_id]; exact hk)
  change incl k ≫ r = 𝟙 _ at hr
  have : Mono (incl k ≫ r) := by rw [hr]; infer_instance
  have := mono_of_mono (incl k) r
  rw [← cancel_mono (incl k),Preadditive.add_comp,Category.assoc (err _ _ hf hg _ _ _),
    Category.assoc (S.functor.map (L.map s)),← map_incl u v j,
    ← Category.assoc (err _ _ hf hg _ _ _)]
  unfold err
  rw [(exists_error S α hf hk _ _ _).choose_spec,(exists_error S α hf hg _ _ _).choose_spec,
    (exists_error S α hg hk _ _ _).choose_spec,Preadditive.sub_comp,Preadditive.comp_sub,
    Category.assoc (splitAt S α hf),Controlled.map_comp,Category.assoc (S.functor.map (L.map s)),
    L.map_comp,S.functor.map_comp,Category.assoc (S.functor.map (L.map s))]
  abel

open JointGeometry.StableModels.Specs
abbrev Q := spectrification.{0}.choose
abbrev η : 𝟭 _ ⟶ Q := spectrification.{0}.choose_spec.choose
instance (X : ConvenientSpectrum.{0}) : IsIso (L.map (η.app X)) :=
  convenientStableEquivalence.Q_inverts _ (spectrification.{0}.choose_spec.choose_spec X).2

def projection (X : ConvenientSpectrum.{0}) : cone (diagonal (Q.obj X)) ⟶ L.obj X := subMap (Q.obj X) ≫ inv (L.map (η.app X))
lemma project_nat (u : A ⟶ B) :
    L.map (diffMap (Q.map u)) ≫ projection B = projection A ≫ L.map u := by
  unfold projection
  rw [← Category.assoc,sub_nat,Category.assoc,Category.assoc]
  congr 1
  rw [← cancel_mono (L.map (η.app B)),Category.assoc,IsIso.inv_hom_id,Category.comp_id,
    Category.assoc,← L.map_comp,show u ≫ η.app B = η.app A ≫ Q.map u from η.naturality u,L.map_comp,IsIso.inv_hom_id_assoc]

structure Pair where
  src : ConvenientSpectrum.{0}
  dst : ConvenientSpectrum.{0}
  a : Bool → (src ⟶ dst)
  same : L.map (a true) = L.map (a false)

def delta (x : Pair) := diff (fun j => x.a j ≫ η.app x.dst)
lemma zero (x : Pair) : L.map (delta x) = 0 :=
  diff_zero _ (spectrification.{0}.choose_spec.choose_spec _).1
    (by rw [L.map_comp,L.map_comp,x.same])

variable {x y z : Pair}
def Sq (x y : Pair) (s : x.src ⟶ y.src) (t : x.dst ⟶ y.dst) :=
  ∀ j, x.a j ≫ t = s ≫ y.a j

lemma Sq.lift {s : x.src ⟶ y.src} {t : x.dst ⟶ y.dst} (h : Sq x y s t) :
    delta x ≫ diffMap (Q.map t) = s ≫ delta y :=
  diff_sq _ _ _ _ (fun j => by
    rw [Category.assoc,← η.naturality,Functor.id_map,← Category.assoc,h j,Category.assoc])

def defect (s : x.src ⟶ y.src) (t : x.dst ⟶ y.dst) (h : Sq x y s t) :=
  err S α (zero x) (zero y) s _ h.lift ≫ projection y.dst

lemma defect_comp (s : x.src ⟶ y.src) (t : x.dst ⟶ y.dst) (h : Sq x y s t)
    (u : y.src ⟶ z.src) (v : y.dst ⟶ z.dst) (j : Sq y z u v) (e : Sq x z (s ≫ u) (t ≫ v)) :
    defect S α _ _ e = defect S α s t h ≫ L.map v +
      S.functor.map (L.map s) ≫ defect S α u v j := by
  have a := congrArg (· ≫ projection z.dst)
    (err_comp S α (zero x) (zero y) (zero z) s _ h.lift u _ j.lift)
  simp only [diff_comp,← Q.map_comp,Preadditive.add_comp,Category.assoc,project_nat] at a
  unfold defect
  rw [Category.assoc]
  exact a

lemma interchange {w : Pair}
    {s : x.src ⟶ y.src} {t : x.dst ⟶ y.dst} (h : Sq x y s t)
    {u : y.src ⟶ z.src} {v : y.dst ⟶ z.dst} (j : Sq y z u v)
    {a : x.src ⟶ w.src} {b : x.dst ⟶ w.dst} (l : Sq x w a b)
    {c : w.src ⟶ z.src} {d : w.dst ⟶ z.dst} (m : Sq w z c d)
    (h₁ : s ≫ u = a ≫ c) (h₂ : t ≫ v = b ≫ d) :
    defect S α s t h ≫ L.map v - S.functor.map (L.map a) ≫ defect S α c d m =
    defect S α a b l ≫ L.map d - S.functor.map (L.map s) ≫ defect S α u v j := by
  have e : Sq x z (s ≫ u) (t ≫ v) := fun i => by
    rw [← Category.assoc,h i,Category.assoc,j i,Category.assoc]
  have e' : Sq x z (a ≫ c) (b ≫ d) := by rw [← h₁,← h₂]; exact e
  have q := defect_comp S α _ _ h _ _ j e
  simp only [h₁,h₂] at q
  rw [defect_comp S α _ _ l _ _ m e'] at q
  rw [sub_eq_sub_iff_add_eq_add]
  exact q.symm

def atNode {f g : X ⟶ Y} (e : Same f g) (i : Index) : Pair where
  src := (nodes X).obj i
  dst := (nodes Y).obj i
  a := fun j => if j then (nodeMap f).app i else (nodeMap g).app i
  same := equal_nodes D f g e i

lemma along {f g : X ⟶ Y} (e : Same f g) (i : Index) :
    Sq (atNode D e i) (atNode D e (next i)) ((nodes X).map (TelescopeSpec.step i))
      ((nodes Y).map (TelescopeSpec.step i)) := by
  intro j
  cases j
  · exact ((nodeMap g).naturality _).symm
  · exact ((nodeMap f).naturality _).symm

lemma across {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (e : Same f g) (e' : Same f' g')
    (s : X ⟶ X') (t : Y ⟶ Y') (h : f ≫ t = s ≫ f') (k : g ≫ t = s ≫ g') (i : Index) :
    Sq (atNode D e i) (atNode D e' i) ((nodeMap s).app i) ((nodeMap t).app i) := by
  have aux {a : X ⟶ Y} {b : X' ⟶ Y'} (q : a ≫ t = s ≫ b) :
      (nodeMap a).app i ≫ (nodeMap t).app i = (nodeMap s).app i ≫ (nodeMap b).app i := by
    have hh := congrArg (fun m => (nodeMap m).app i) q
    simp only [nodeMap,Functor.whiskerRight_app,Functor.map_comp,NatTrans.comp_app] at hh
    exact hh
  intro j
  cases j
  · exact aux k
  · exact aux h

def rule : Rule S where
  edge _ _ e i := defect S α _ _ (along D e i)
  square e e' s t h k := by
    refine ⟨fun i => defect S α _ _ (across D e e' s t h k i),fun i => ?_⟩
    exact interchange S α (along D e i) (across D e e' s t h k (next i))
      (across D e e' s t h k i) (along D e' i)
      ((nodeMap s).naturality _) ((nodeMap t).naturality _)

include α in
lemma test_split {q : A ⟶ B} {I : Index ⥤ ThomFunctorSpec.H} {c : Cocone I}
    (hc : TelescopeSpec.Tel I c) (eq : c.pt = L.obj A)
    (m : ∀ i, S.functor.obj (I.obj i) ⟶ cone q)
    (hm : ∀ i, m i ≫ bd S α q = S.functor.map (c.ι.app i ≫ eqToHom eq))
    (b : ∀ i, S.functor.obj (I.obj i) ⟶ L.obj B)
    (hb : ∀ i, m i - S.functor.map (I.map (TelescopeSpec.step i)) ≫ m (next i) =
      b i ≫ incl q) (Z : ThomFunctorSpec.H) (v : L.obj B ⟶ Z) :
    L.map q ≫ v = 0 ↔ ∃ x, TelescopeSpec.delta (I ⋙ S.functor) Z x =
      fun i => b i ≫ v := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (((Triangles.exactness (inferInstance : Preadditive ThomFunctorSpec.H) q).1 Z).1 v).mp h
    change incl q ≫ r = v at hr
    refine ⟨fun i => m i ≫ r,?_⟩
    funext i
    change m i ≫ r - S.functor.map (I.map (TelescopeSpec.step i)) ≫ m (next i) ≫ r = _
    rw [← Category.assoc,← Preadditive.sub_comp,hb,Category.assoc,hr]
  rintro ⟨x,hx⟩
  obtain ⟨U,V,g,a,e,he⟩ := postBridge S α q Z v
  change ∀ i, S.functor.obj (I.obj i) ⟶ Z at x
  let l : Z ⟶ cone g := e.hom ≫ incl g
  have coh (i) : m i ≫ a.mid - x i ≫ l =
      S.functor.map (I.map (TelescopeSpec.step i)) ≫ (m (next i) ≫ a.mid - x (next i) ≫ l) := by
    have h := congrFun hx i
    change x i - S.functor.map (I.map (TelescopeSpec.step i)) ≫ x (next i) = b i ≫ v at h
    rw [Preadditive.comp_sub,sub_eq_sub_iff_sub_eq_sub,← Category.assoc,← Preadditive.sub_comp,hb,
      ← Category.assoc (S.functor.map _),← Preadditive.sub_comp,h,Category.assoc,a.left,he]
    simp only [l,Category.assoc]
  obtain ⟨u,hu⟩ := factor_suspended S hc (Z := cone g) _ coh
  let iso := eqToIso eq ≪≫ a.src
  have hi : IsIso (u ≫ bd S α g ≫ S.functor.map iso.inv) := by
    apply detect_suspended S hc
    intro i
    rw [← Category.assoc,hu,← Category.assoc,Preadditive.sub_comp,Category.assoc,a.right,
      ← Category.assoc,hm]
    have hl : l ≫ bd S α g = 0 := by unfold l; rw [Category.assoc,incl_bd,comp_zero]
    rw [Category.assoc (x i),hl,comp_zero,sub_zero,← Functor.map_comp,Category.assoc]
    change S.functor.map (c.ι.app i ≫ iso.hom) ≫ _ = _
    rw [Functor.map_comp,Category.assoc,← Functor.map_comp,Iso.hom_inv_id,S.functor.map_id,Category.comp_id]
  have : IsIso ((u ≫ bd S α g) ≫ S.functor.map iso.inv) := by rw [Category.assoc]; exact hi
  have : IsIso (u ≫ bd S α g) := IsIso.of_isIso_comp_right _ (S.functor.map iso.inv)
  have : Epi (bd S α g) := epi_of_epi u _
  rw [← cancel_mono e.hom,Category.assoc,← he,a.sq,zero_of_split S α g,comp_zero,zero_comp]

include α in
lemma test_rule {f g : X ⟶ Y} (e : Same f g) (Z : ThomFunctorSpec.H) (v : L.obj (vertex Y) ⟶ Z) :
    L.map (vertexMap f) ≫ v = L.map (vertexMap g) ≫ v ↔
    ∃ x, TelescopeSpec.delta (SN S X) Z x =
      fun i => (rule D S α).edge f g e i ≫ L.map (inclusion Y (next i)) ≫ v := by
  have hc : TelescopeSpec.Tel _ (L.mapCocone (summit X)) :=
    Telescope.preserve _ _ D.loc.symm (colimit.cocone (replace.obj X)) (colimitTel D X)
  let w (j : Bool) := (if j then vertexMap f else vertexMap g) ≫ η.app (vertex Y)
  let q := diff w
  let T (i : Index) := diffMap (Q.map (inclusion Y i))
  let p := atNode D e
  have sq (i) : delta (p i) ≫ T i = inclusion X i ≫ q := by
    apply diff_sq
    intro j
    unfold w
    rw [Category.assoc,← η.naturality,Functor.id_map,← Category.assoc,← Category.assoc]
    congr 1
    have h (u : X ⟶ Y) : (nodeMap u).app i ≫ inclusion Y i = inclusion X i ≫ vertexMap u := by
      unfold nodeMap Controlled.inclusion vertexMap
      rw [Functor.whiskerRight_app,← restriction.map_comp,← restriction.map_comp,include_natural]
    cases j
    · exact h g
    · exact h f
  let t (i) := mapCone _ _ (sq i)
  let m (i) : S.functor.obj ((N X).obj i) ⟶ cone q := splitAt S α (zero (p i)) ≫ t i
  let b (i) := err S α (zero (p i)) (zero (p (next i))) _ _ (along D e i).lift ≫ L.map (T (next i))
  have hm (i) : m i ≫ bd S α q = S.functor.map (L.map (inclusion X i)) := by
    unfold m t splitAt
    erw [Category.assoc,map_bd,← Category.assoc,(splitting S α (zero (p i))).choose_spec,Category.id_comp]
  have hb (i) : m i - S.functor.map ((N X).map (TelescopeSpec.step i)) ≫ m (next i) =
      b i ≫ incl q := by
    have leg (U : Reedy.Diagram) : (nodes U).map (TelescopeSpec.step i) ≫ inclusion U (next i) = inclusion U i :=
      (summit U).w _
    have lt : diffMap (Q.map ((nodes Y).map (TelescopeSpec.step i))) ≫ T (next i) = T i := by
      unfold T
      rw [diff_comp,← Q.map_comp,leg]
    unfold b err
    rw [Category.assoc,← map_incl _ _ (sq _),← Category.assoc _ (incl _) _,
      (exists_error S α (zero (p i)) (zero (p (next i))) _ _ (along D e i).lift).choose_spec,Preadditive.sub_comp,
      Category.assoc (splitAt S α (zero (p i))),Controlled.map_comp,Category.assoc (S.functor.map _) (splitAt _ _ _) _]
    simp only [leg,lt]
    rfl
  have h := test_split S α (q := q) hc rfl m (fun i => by rw [eqToHom_refl,Category.comp_id]; exact hm i)
    b hb Z (projection (vertex Y) ≫ v)
  have tip : L.map q ≫ projection (vertex Y) = L.map (vertexMap f) - L.map (vertexMap g) := by
    unfold projection q
    rw [← Category.assoc,diff_sub]
    unfold w
    rw [Preadditive.sub_comp,L.map_comp,L.map_comp,Category.assoc,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id,Category.comp_id]
    rfl
  rw [← Category.assoc,tip,Preadditive.sub_comp,sub_eq_zero] at h
  refine h.trans ?_
  have proj (i) : L.map (T i) ≫ projection (vertex Y) ≫ v =
      projection _ ≫ L.map (Controlled.inclusion Y i) ≫ v := by
    unfold T
    rw [← Category.assoc,project_nat,Category.assoc]
  have hfun : (fun i => b i ≫ projection (vertex Y) ≫ v) =
      (fun i => (rule D S α).edge f g e i ≫ L.map (Controlled.inclusion Y (next i)) ≫ v) := by
    funext i
    unfold b
    rw [Category.assoc,proj]
    exact (Category.assoc _ _ _).symm
  rw [hfun]

variable {B : BU} {M : Realization B} {E : Exhaustion B}
include α in
theorem controlled_natural (a : Operation M E) :
    ∃ b : ∀ P, Edges (SN S (Xof M E P)) (N (Xof M E P)),
      (∀ {P Q : Base B} (u : Over P Q), Compatible (b P) (b Q)
        (SNmap S (baseArrow u M E)) (Nmap (baseArrow u M E))) ∧
      ∀ P (Z : ThomFunctorSpec.H) (v : M.T P ⟶ Z), value D a P ≫ v = v ↔
        ∃ x, TelescopeSpec.delta (SN S (Xof M E P)) Z x =
          fun i => b P i ≫ (stageIso M E P).hom.app (next i) ≫ M.arrow (inc E P (next i)) ≫ v := by
  obtain ⟨r,hr,e,nat⟩ := natural_errors D (rule D S α) a
  refine ⟨fun P => Normal D (rule D S α) (r P) (𝟙 _) (e P),nat,?_⟩
  intro P Z v
  have hp := vertex_iso (r P).p (weakTF (r P).hp)
  have hj := vertex_iso (r P).j (right_weak (r P))
  let t := inv (L.map (vertexMap (r P).j)) ≫ (tipIso M E P).hom
  have h := test_rule D S α (e P) Z (t ≫ v)
  have ef : L.map (vertexMap (r P).f) ≫ t =
      L.map (vertexMap (r P).p) ≫ (tipIso M E P).hom ≫ value D a P :=
    tip_roof D a P _ _ _ (right_weak (r P)) (hr P)
  have eg : L.map (vertexMap ((r P).p ≫ 𝟙 _ ≫ (r P).j)) ≫ t =
      L.map (vertexMap (r P).p) ≫ (tipIso M E P).hom := by
    unfold t vertexMap
    rw [Category.id_comp,total.map_comp,restriction.map_comp,L.map_comp,Category.assoc,
      IsIso.hom_inv_id_assoc]
  rw [← Category.assoc,ef,← Category.assoc (L.map (vertexMap ((r P).p ≫ _))),eg,
    Category.assoc,Category.assoc,Category.assoc,cancel_epi,cancel_epi] at h
  refine h.trans ((delta_transport (src D S (r P)) Z _).trans ?_)
  have ht (i) : L.map (Controlled.inclusion (r P).B i) ≫ t =
      ((tgt D (r P)).hom.app i ≫ (stageIso M E P).hom.app i) ≫ M.arrow (inc E P i) :=
    target_leg D P _ (right_weak (r P)) i
  simp only [← Category.assoc (L.map (Controlled.inclusion _ _)) t,ht]
  simp only [Normal,Category.assoc]

end Defect
variable {B : BU} {M : Realization B} {E : Exhaustion B}

lemma stage_natural {P Q : Base B} (u : Over P Q) :
    Nmap (baseArrow u M E) ≫ (stageIso M E Q).hom =
      (stageIso M E P).hom ≫ act M E u := by
  ext i : 2
  let f := baseArrow u M E
  change L.map (restriction.map ((replace.map f).app i)) ≫
    L.map (restriction.map ((project (Xof M E Q)).app i)) ≫ roundTrip.hom.app _ =
    (L.map (restriction.map ((project (Xof M E P)).app i)) ≫ roundTrip.hom.app _) ≫
      L.map ((onBase M E u).app i)
  rw [← Category.assoc,← L.map_comp,← restriction.map_comp,
    show (replace.map f).app i ≫ _ = _ from NatTrans.congr_app (project_natural f) i,
    NatTrans.comp_app,restriction.map_comp,L.map_comp,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (roundTrip.hom.naturality ((onBase M E u).app i))

theorem natural_control (a : Operation M E) (S : ThomFunctorSpec.H ≌ ThomFunctorSpec.H)
    (α : JointGeometry.StableModels.SuspensionGeometry.Specs.suspensionFunctor ⋙ L ≅ L ⋙ S.functor) :
    ∃ z, ControlTests D a S z ∧ NaturalControl S z := by
  obtain ⟨b,hb,ht⟩ := Defect.controlled_natural D S α a
  let T := stageIso M E
  let U := fun P => Functor.isoWhiskerRight (T P) S.functor
  refine ⟨fun P i => (U P).inv.app i ≫ b P i ≫ (T P).hom.app (next i),?_,?_⟩
  · intro P Z v
    refine (ht P Z v).trans ((delta_transport (U P) Z _).trans ?_)
    simp only [T,Category.assoc]
    rfl
  intro P Q u
  have h := ((Compatible.rev (U P) (T P) (Compatible.out (b P) _ _)).comp (hb u)).comp
    (Compatible.out (b Q) (U Q) (T Q))
  have e : (T P).inv ≫ Nmap (baseArrow u M E) ≫ (T Q).hom = act M E u := by
    unfold T
    rw [stage_natural,Iso.inv_hom_id_assoc]
  have k : (U P).inv ≫ SNmap S (baseArrow u M E) ≫ (U Q).hom =
      Functor.whiskerRight (act M E u) S.functor := by
    have h' := congrArg (fun m => Functor.whiskerRight m S.functor) e
    simp only [Functor.whiskerRight_comp] at h'
    exact h'
  rw [Category.assoc,Category.assoc (T P).inv,e,k] at h
  exact h

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Extension

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Extension

theorem naturalControlValue : naturalControlSpec := by
  intro B M E D a
  refine ⟨value D a, value_iff D a, fun u => value_natural D a u, ?_⟩
  intro p S α
  exact natural_control D a S α

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Extension
