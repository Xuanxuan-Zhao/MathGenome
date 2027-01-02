import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberEdges
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorDerived
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorUnitDiagrams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomConnectedDetection

noncomputable section
open CategoryTheory Localization.Construction
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration Filtration.Reedy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {B : BU} {M : Realization B} {E : Exhaustion B}

abbrev SystemDiagram := Index ⥤ OrthogonalSpec.Seq.{0}

def cutoff (i : Index) : Index ⥤ Index where
  obj j := min i j
  map f := homOfLE (min_le_min le_rfl (leOfHom f))

def truncateAt (i : Index) : SW.Localization ⥤ SW.Localization :=
  lift ((Functor.whiskeringLeft _ _ _).obj (cutoff i) ⋙ SW.Q) (W := SW)
    (fun _ _ _ h => SW.Q_inverts _ (fun j => h (min i j)))

def constantDiagram : OrderedSmash.W.Localization ⥤ SW.Localization :=
  lift (Functor.const Index ⋙ SW.Q) (W := OrderedSmash.W)
    (fun _ _ _ h => SW.Q_inverts _ (fun _ => h))

theorem truncate_map (i : Index) {X Y : SystemDiagram} (f : X ⟶ Y) :
    (truncateAt i).map (SW.Q.map f) = SW.Q.map (Functor.whiskerLeft (cutoff i) f) :=
  Spans.lift_map _ _ f

theorem eval_map (i : Index) {X Y : SystemDiagram} (f : X ⟶ Y) :
    (Spans.evalD OrderedSmash.W i.down).map (SW.Q.map f) = OrderedSmash.W.Q.map (f.app i) :=
  Spans.lift_map _ _ f

theorem const_map {X Y : OrthogonalSpec.Seq.{0}} (f : X ⟶ Y) :
    constantDiagram.map (OrderedSmash.W.Q.map f) = SW.Q.map ((Functor.const Index).map f) :=
  Spans.lift_map _ _ f

def advance (i : Index) (X : SystemDiagram) : cutoff i ⋙ X ⟶ X where
  app j := X.map (homOfLE (min_le_right i j))
  naturality j k f := by
    dsimp only [Functor.comp_map]
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl

def stopAt (i : Index) (X : SystemDiagram) :
    cutoff i ⋙ X ⟶ (Functor.const Index).obj (X.obj i) where
  app j := X.map (homOfLE (min_le_left i j))
  naturality j k f := by
    dsimp only [Functor.comp_map,Functor.const]
    rw [Category.comp_id,← Functor.map_comp]
    rfl

def advanceAll (i : Index) : SW.Q ⋙ truncateAt i ⟶ SW.Q ⋙ 𝟭 _ where
  app X := SW.Q.map (advance i X)
  naturality X Y f := by
    change (truncateAt i).map (SW.Q.map f) ≫ SW.Q.map (advance i Y) =
      SW.Q.map (advance i X) ≫ SW.Q.map f
    rw [truncate_map,← Functor.map_comp,← Functor.map_comp]
    apply congrArg SW.Q.map
    exact NatTrans.ext (funext fun j => (f.naturality (homOfLE (min_le_right i j))).symm)

def stopAll (i : Index) :
    SW.Q ⋙ truncateAt i ⟶ SW.Q ⋙ Spans.evalD OrderedSmash.W i.down ⋙ constantDiagram where
  app X := SW.Q.map (stopAt i X)
  naturality X Y f := by
    change (truncateAt i).map (SW.Q.map f) ≫ SW.Q.map (stopAt i Y) =
      SW.Q.map (stopAt i X) ≫ constantDiagram.map ((Spans.evalD OrderedSmash.W i.down).map (SW.Q.map f))
    rw [truncate_map,eval_map i]
    change _ = _ ≫ constantDiagram.map (OrderedSmash.W.Q.map (f.app i))
    rw [const_map,← Functor.map_comp,← Functor.map_comp]
    apply congrArg SW.Q.map
    exact NatTrans.ext (funext fun j => (f.naturality (homOfLE (min_le_left i j))).symm)

/-- Each finite truncation fixes the full map to the constant diagram. -/
theorem Operation.truncated (a : Operation M E) (P : Base B) (i : Index) :
    SW.Q.map (advance i (filtered M E P)) ≫ (a.iso P).hom ≫ SW.Q.map (legs M E P) =
      SW.Q.map (advance i (filtered M E P)) ≫ SW.Q.map (legs M E P) := by
  let X := filtered M E P
  have h := (natTransExtension (advanceAll i)).naturality (a.iso P).hom
  have k := (natTransExtension (stopAll i)).naturality (a.iso P).hom
  rw [natTransExtension_app,NatTransExtension.app_eq] at h k
  change (truncateAt i).map (a.iso P).hom ≫ SW.Q.map (advance i X) =
    SW.Q.map (advance i X) ≫ (a.iso P).hom at h
  change (truncateAt i).map (a.iso P).hom ≫ SW.Q.map (stopAt i X) =
    SW.Q.map (stopAt i X) ≫ constantDiagram.map
      ((Spans.evalD OrderedSmash.W i.down).map (a.iso P).hom) at k
  rw [a.node,constantDiagram.map_id] at k
  have k' : (truncateAt i).map (a.iso P).hom ≫ SW.Q.map (stopAt i X) = SW.Q.map (stopAt i X) :=
    k.trans (Category.comp_id _)
  have t : advance i X ≫ legs M E P =
      stopAt i X ≫ (Functor.const Index).map (M.map (inc E P i)) := by
    apply NatTrans.ext
    funext j
    change M.map (grow E P (min_le_right i j)) ≫ M.map (inc E P j) =
      M.map (grow E P (min_le_left i j)) ≫ M.map (inc E P i)
    rw [← M.compose,← M.compose]
    rfl
  rw [← Category.assoc,← h,Category.assoc,← Functor.map_comp,t,Functor.map_comp,
    ← Category.assoc,k']

theorem Operation.covered (a : Operation M E) (P : Base B) (i : Index)
    (h : ∀ x, P.f x ∈ E.sets i) :
    (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P) := by
  let d := advance i (filtered M E P)
  have hi : ∀ j, IsIso (d.app j) := by
    intro j
    have mem (x : (part E P j).X) : x.val ∈ P.f ⁻¹' E.sets (min i j) := by
      rcases le_total i j with l|l
      · rw [min_eq_left l]; exact h _
      · rw [min_eq_right l]; exact x.property
    let r : Over (part E P j) (part E P (min i j)) :=
      ⟨⟨fun x => ⟨x.val, mem x⟩,continuous_subtype_val.subtype_mk mem⟩,fun _ => rfl⟩
    change IsIso (M.map (grow E P (min_le_right i j)))
    refine ⟨M.map r,?_,?_⟩ <;> rw [← M.compose] <;> exact M.identity _
  let : ∀ j, IsIso (d.app j) := hi
  have : IsIso d := NatIso.isIso_of_isIso_app d
  exact (cancel_epi (SW.Q.map d)).mp (a.truncated P i)

theorem legs_natural {P Q : Base B} (u : Over P Q) :
    onBase M E u ≫ legs M E Q = legs M E P ≫ (Functor.const Index).map (M.map u) := by
  apply NatTrans.ext
  funext i
  change M.map (Filtration.push E u i) ≫ M.map (inc E Q i) =
    M.map (inc E P i) ≫ M.map u
  rw [← M.compose,← M.compose]
  rfl

theorem Operation.restrict (a : Operation M E) {P Q : Base B} (u : Over P Q)
    (h : (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P)) :
    SW.Q.map (onBase M E u) ≫ (a.iso Q).hom ≫ SW.Q.map (legs M E Q) =
      SW.Q.map (onBase M E u) ≫ SW.Q.map (legs M E Q) := by
  rw [← Category.assoc,a.natural,Category.assoc,← Functor.map_comp,legs_natural,
    Functor.map_comp,← Category.assoc,h]

theorem Operation.parts (a : Operation M E) (P : Base B) (i : Index) :
    SW.Q.map (onBase M E (inc E P i)) ≫ (a.iso P).hom ≫ SW.Q.map (legs M E P) =
      SW.Q.map (onBase M E (inc E P i)) ≫ SW.Q.map (legs M E P) :=
  a.restrict _ (a.covered _ i (fun x => x.property))

open Set JointTopology.Bundles.Grass
open scoped unitInterval

theorem connectedHull (F : BottSystem B) (K : Set B.Space) (h : IsCompact K) :
    ∃ S : Set B.Space, IsCompact S ∧ IsPathConnected S ∧ B.pt ∈ S ∧ K ⊆ S := by
  obtain ⟨j,_,fac⟩ := F.finite
  let T := insert B.pt K
  let : CompactSpace T := isCompact_iff_compactSpace.mp (h.insert B.pt)
  obtain ⟨r,N,g,e⟩ := fac (⟨Subtype.val,continuous_subtype_val⟩ : C(T,B.Space))
  obtain ⟨a,_⟩ := (g ⟨B.pt,mem_insert _ _⟩).represented
  obtain ⟨m,hm,hz,_⟩ := a.orth
  let f : (Fin r → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun x i => a.eval x i.val
      map_add' := by intros; ext i; simp
      map_smul' := by intros; ext i; simp }
  have hf : Function.Injective f := by
    intro x y he
    apply a.inj
    funext i
    by_cases hi : i < m
    · exact congrFun he ⟨i,hi⟩
    · rw [hz x i (le_of_not_gt hi),hz y i (le_of_not_gt hi)]
  have hr : r ≤ m := by
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let := Grassmann.connected.{0}.1 r N (hr.trans (WithTop.coe_le_coe.mp hm))
  let := Schubert.compact_planes ℂ r N
  have sub : T ⊆ range (j r N) := fun x hx => ⟨g ⟨x,hx⟩,DFunLike.congr_fun e ⟨x,hx⟩⟩
  exact ⟨_,isCompact_range (j r N).continuous,isPathConnected_range (j r N).continuous,
    sub (mem_insert _ _),(subset_insert _ _).trans sub⟩

/-- Lift the projected path and then correct its endpoint within the fiber. -/
theorem connectedPreimage (P : Base B) (hp : ConnectedTest P) {S : Set B.Space}
    (hs : IsPathConnected S) : IsPathConnected (P.f ⁻¹' S) := by
  obtain ⟨y,hy⟩ := hs.nonempty
  obtain ⟨x⟩ := (hp.2.2 y).nonempty
  have hx : P.f x.val ∈ S := x.property.symm ▸ hy
  refine ⟨x.val,hx,?_⟩
  intro z hz
  obtain ⟨p,hpS⟩ := hs.joinedIn _ hx _ hz
  obtain ⟨k,hk,ek⟩ := hp.2.1 Unit (.const _ x.val) (p.toContinuousMap.comp .fst)
    (fun _ => p.source.symm)
  have last : P.f (k (1,())) = P.f z := (ek 1 ()).trans p.target
  have left : JoinedIn (P.f ⁻¹' S) x.val (k (1,())) := by
    refine ⟨⟨⟨fun t => k (t,()),k.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      hk (),rfl⟩,fun t => ?_⟩
    change P.f (k (t,())) ∈ S
    rw [ek]
    exact hpS t
  obtain ⟨q⟩ := (hp.2.2 (P.f z)).joined ⟨k (1,()),last⟩ ⟨z,rfl⟩
  refine left.trans ⟨⟨⟨fun t => (q t).val,continuous_subtype_val.comp q.continuous⟩,
    congrArg Subtype.val q.source,congrArg Subtype.val q.target⟩,fun t => ?_⟩
  change P.f (q t).val ∈ S
  rw [(q t).property]
  exact hz

theorem connectedEnlargement (F : BottSystem B) (E : Exhaustion B) :
    ∃ D : Exhaustion B, (∀ i, E.sets i ⊆ D.sets i) ∧
      ∀ (P : Base B), ConnectedTest P → ∀ i, PathConnectedSpace (part D P i).X := by
  choose S hc using fun n : ℕ => connectedHull F _ (E.compact ⟨n⟩)
  let D : Exhaustion B :=
    ⟨fun i => accumulate S i.down,fun _ _ h => monotone_accumulate h,
      fun i => isCompact_accumulate (fun n => (hc n).1) i.down,by
        intro K hK
        obtain ⟨i,hi⟩ := E.captures K hK
        exact ⟨i,hi.trans ((hc i.down).2.2.2.trans subset_accumulate)⟩⟩
  refine ⟨D,fun i => (hc i.down).2.2.2.trans subset_accumulate,?_⟩
  intro P hp i
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply connectedPreimage P hp (S := accumulate S i.down)
  refine ⟨B.pt,subset_accumulate (hc i.down).2.2.1,?_⟩
  intro z hz
  obtain ⟨n,hn,hy⟩ := mem_accumulate.mp hz
  exact ((hc n).2.1.joinedIn _ (hc n).2.2.1 _ hy).mono
    (subset_accumulate.trans (monotone_accumulate hn))

/-- Reindex the original diagram late enough to contain the larger stages. -/
structure Delay (E D : Exhaustion B) where
  idx : Index → Index
  mono : Monotone idx
  late : ∀ i, i ≤ idx i
  fits : ∀ i, D.sets i ⊆ E.sets (idx i)

namespace Delay
variable {D : Exhaustion B}

theorem exists_delay (E D : Exhaustion B) : Nonempty (Delay E D) := by
  choose r hr using fun n : ℕ => E.captures _ (D.compact ⟨n⟩)
  let t (n : ℕ) := (Finset.range (n+1)).sup (fun k => (r k).down)
  have ht : Monotone t := by
    intro i j h
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  refine ⟨⟨fun i => ⟨max i.down (t i.down)⟩,
    fun _ _ h => max_le_max h (ht h),fun i => le_max_left _ _,?_⟩⟩
  intro i
  apply (hr i.down).trans
  apply E.mono
  exact le_trans (Finset.le_sup (f := fun k => (r k).down)
    (Finset.mem_range.mpr (Nat.lt_succ_self i.down))) (le_max_right _ _)

variable (s : Delay E D)

def reindex : Index ⥤ Index where
  obj := s.idx
  map f := homOfLE (s.mono (leOfHom f))

def act : SW.Localization ⥤ SW.Localization :=
  lift ((Functor.whiskeringLeft _ _ _).obj s.reindex ⋙ SW.Q) (W := SW)
    (fun _ _ _ h => SW.Q_inverts _ (fun j => h (s.idx j)))

theorem act_map {X Y : SystemDiagram} (f : X ⟶ Y) :
    s.act.map (SW.Q.map f) = SW.Q.map (Functor.whiskerLeft s.reindex f) :=
  Spans.lift_map _ _ f

def transition (X : SystemDiagram) : X ⟶ s.reindex ⋙ X where
  app i := X.map (homOfLE (s.late i))
  naturality i j f := by
    dsimp only [Functor.comp_map]
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl

def transitions : SW.Q ⋙ 𝟭 _ ⟶ SW.Q ⋙ s.act where
  app X := SW.Q.map (s.transition X)
  naturality X Y f := by
    change SW.Q.map f ≫ SW.Q.map (s.transition Y) =
      SW.Q.map (s.transition X) ≫ s.act.map (SW.Q.map f)
    rw [act_map,← Functor.map_comp,← Functor.map_comp]
    apply congrArg SW.Q.map
    exact NatTrans.ext (funext fun i => (f.naturality (homOfLE (s.late i))).symm)

theorem natural {X Y : SystemDiagram} (f : SW.Q.obj X ⟶ SW.Q.obj Y) :
    f ≫ SW.Q.map (s.transition Y) = SW.Q.map (s.transition X) ≫ s.act.map f := by
  have h := (natTransExtension s.transitions).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

variable (M) (P : Base B)

def intoLate : filtered M D P ⟶ s.reindex ⋙ filtered M E P where
  app i := M.map (P := part D P i) (Q := part E P (s.idx i))
    ⟨⟨fun x => ⟨x.val,s.fits i x.property⟩,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩
  naturality i j f := by
    dsimp only [Functor.comp_map,filtered]
    rw [← M.compose,← M.compose]
    rfl

def intoLarger (h : ∀ i, E.sets i ⊆ D.sets i) : filtered M E P ⟶ filtered M D P where
  app i := M.map (P := part E P i) (Q := part D P i)
    ⟨⟨fun x => ⟨x.val,h i x.property⟩,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩
  naturality i j f := by
    dsimp only [filtered]
    rw [← M.compose,← M.compose]
    rfl

theorem factor (h : ∀ i, E.sets i ⊆ D.sets i) :
    s.transition (filtered M E P) = intoLarger M P h ≫ s.intoLate M P := by
  apply NatTrans.ext
  funext i
  dsimp only [transition,NatTrans.comp_app,intoLarger,intoLate,filtered]
  rw [← M.compose]
  rfl

/-- A single equality out of the enlarged sequence suffices. No detection by
the individual stages of that sequence is used. -/
theorem detect (h : ∀ i, E.sets i ⊆ D.sets i) {Z : OrthogonalSpec.Seq.{0}}
    (f g : SW.Q.obj (filtered M E P) ⟶ SW.Q.obj ((Functor.const Index).obj Z)) :
    f = g ↔ SW.Q.map (s.intoLate M P) ≫ s.act.map f =
      SW.Q.map (s.intoLate M P) ≫ s.act.map g := by
  refine ⟨fun e => by rw [e],fun e => ?_⟩
  have t : s.transition ((Functor.const Index).obj Z) = 𝟙 ((Functor.const Index).obj Z) := by
    apply NatTrans.ext
    rfl
  have u := s.natural f
  have v := s.natural g
  rw [t,SW.Q.map_id,Category.comp_id,s.factor M P h,SW.Q.map_comp,Category.assoc] at u v
  exact u.trans ((congrArg (SW.Q.map (intoLarger M P h) ≫ ·) e).trans v.symm)

end Delay

namespace Delay
variable {D : Exhaustion B} (s : Delay E D)
variable {P Q : Base B} {Z Y : OrthogonalSpec.Seq.{0}}

/-- Change the exhaustion on the domain of a localized cocone. -/
def pull (f : SW.Q.obj (filtered M E P) ⟶ SW.Q.obj ((Functor.const Index).obj Z)) :
    SW.Q.obj (filtered M D P) ⟶ SW.Q.obj ((Functor.const Index).obj Z) :=
  SW.Q.map (s.intoLate M P) ≫ s.act.map f

theorem pull_legs (M : Realization B) (P : Base B) :
    s.pull (SW.Q.map (legs M E P)) = SW.Q.map (legs M D P) := by
  rw [pull,act_map,← SW.Q.map_comp]
  apply congrArg SW.Q.map
  apply NatTrans.ext
  funext i
  dsimp only [NatTrans.comp_app,intoLate,Functor.whiskerLeft_app,legs]
  rw [← M.compose]
  rfl

theorem pull_natural (u : Over P Q)
    (f : SW.Q.obj (filtered M E P) ⟶ SW.Q.obj ((Functor.const Index).obj Z))
    (g : SW.Q.obj (filtered M E Q) ⟶ SW.Q.obj ((Functor.const Index).obj Y))
    (v : Z ⟶ Y)
    (e : SW.Q.map (onBase M E u) ≫ g = f ≫ SW.Q.map ((Functor.const Index).map v)) :
    SW.Q.map (onBase M D u) ≫ s.pull g = s.pull f ≫ SW.Q.map ((Functor.const Index).map v) := by
  have t : onBase M D u ≫ s.intoLate M Q =
      s.intoLate M P ≫ Functor.whiskerLeft s.reindex (onBase M E u) := by
    apply NatTrans.ext
    funext i
    dsimp only [NatTrans.comp_app,onBase,intoLate,Functor.whiskerLeft_app]
    rw [← M.compose,← M.compose]
    rfl
  rw [pull,pull,← Category.assoc,← SW.Q.map_comp,t,SW.Q.map_comp,
    ← act_map,Category.assoc,← s.act.map_comp,e,s.act.map_comp,act_map,Category.assoc]
  rfl
end Delay

namespace Operation
variable {D : Exhaustion B} (a : Operation M E) (s : Delay E D)

def shifted (P : Base B) :=
  s.pull ((a.iso P).hom ≫ SW.Q.map (legs M E P))

theorem shifted_natural {P Q : Base B} (u : Over P Q) :
    SW.Q.map (onBase M D u) ≫ a.shifted s Q =
      a.shifted s P ≫ SW.Q.map ((Functor.const Index).map (M.map u)) := by
  apply s.pull_natural
  rw [← Category.assoc,a.natural,Category.assoc,← SW.Q.map_comp,legs_natural,
    SW.Q.map_comp,Category.assoc]

theorem shifted_parts (P : Base B) (i : Index) :
    SW.Q.map (onBase M D (inc D P i)) ≫ a.shifted s P =
      SW.Q.map (onBase M D (inc D P i)) ≫ SW.Q.map (legs M D P) := by
  have t : a.shifted s (part D P i) = SW.Q.map (legs M D (part D P i)) := by
    rw [shifted,a.covered (part D P i) (s.idx i) (fun x => s.fits i x.property),s.pull_legs]
  rw [a.shifted_natural,t,← SW.Q.map_comp,← SW.Q.map_comp,legs_natural]

theorem shifted_iff (h : ∀ i, E.sets i ⊆ D.sets i) (P : Base B) :
    (a.iso P).hom ≫ SW.Q.map ((tower E P).cone M).ι = SW.Q.map ((tower E P).cone M).ι ↔
      a.shifted s P = SW.Q.map (legs M D P) := by
  change (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P) ↔ _
  rw [← s.pull_legs M P]
  exact s.detect M P h _ _

end Operation

variable (F : BottSystem B) (M : Realization B) (w : M.Invariance)

/-- The exact statement required at the exhaustion chosen by the construction. -/
def FixesConnected : Prop :=
  let E := (construction F M w).exhaustion
  ∀ (a : Operation M E) (P : Base B), ConnectedTest P →
    (a.iso P).hom ≫ SW.Q.map ((tower E P).cone M).ι = SW.Q.map ((tower E P).cone M).ι

theorem connectedReduction :
    let E := (construction F M w).exhaustion
    ∃ (D : Exhaustion B) (s : Delay E D),
      (∀ P : Base B, ConnectedTest P → ∀ i, PathConnectedSpace (part D P i).X) ∧
      (FixesConnected F M w ↔ ∀ (a : Operation M E) (P : Base B), ConnectedTest P →
        a.shifted s P = SW.Q.map (legs M D P)) := by
  let E := (construction F M w).exhaustion
  obtain ⟨D,h,c⟩ := connectedEnlargement F E
  obtain ⟨s⟩ := Delay.exists_delay E D
  exact ⟨D,s,c,fun b a P hp => (a.shifted_iff s h P).mp (b a P hp),
    fun b a P hp => (a.shifted_iff s h P).mpr (b a P hp)⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Filtration Filtration.Reedy Enriched
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {B : BU} {M : Realization B} {E : Exhaustion B}

namespace Realized
/-- Postcomposition, for any functor preserving the specified weak equivalences. -/
def post {C D : Type*} [Category* C] [Category* D]
    {U : MorphismProperty C} {V : MorphismProperty D}
    (G : C ⥤ D) (h : Spans.Preserves U V G) :
    (Spans.WD U).Localization ⥤ (Spans.WD V).Localization :=
  lift ((Functor.whiskeringRight Index _ _).obj G ⋙ (Spans.WD V).Q) (W := Spans.WD U)
    (fun _ _ _ e => (Spans.WD V).Q_inverts _ (fun i => h _ (e i)))

theorem post_map {C D : Type*} [Category* C] [Category* D]
    {U : MorphismProperty C} {V : MorphismProperty D}
    (G : C ⥤ D) (h : Spans.Preserves U V G) {X Y : Index ⥤ C} (f : X ⟶ Y) :
    (post G h).map ((Spans.WD U).Q.map f) =
      (Spans.WD V).Q.map (Functor.whiskerRight f G) := Spans.lift_map _ _ f

local notation "J" => post derived Interchange.canonical.weak
local notation "R" => post restriction (U := Spans.O) (V := OrderedSmash.W) (fun _ _ _ h => h)

/-- Use the pointwise unit and the projection at the level of whole diagrams. -/
def compare : J ⋙ R ≅ 𝟭 SW.Localization := by
  let T := Functor.whiskeringRight Index Seq.{0} Seq.{0}
  let e := (localizedIso SW.Q SW (T.map (Functor.whiskerLeft replacement kanAdjunction.unit))
    (fun X i => Quillen.unitStable _ (replaced (X.obj i)).1)).symm ≪≫
    localizedIso SW.Q SW (T.map projection) (fun X i => (replaced (X.obj i)).2)
  refine Spans.extendIso SW _ _ (fun X => e.app X) ?_
  intro X Y f
  rw [CategoryTheory.Functor.comp_map,post_map,post_map]
  exact e.hom.naturality f

theorem faithful {X Y : SW.Localization} {f g : X ⟶ Y} (e : (J).map f = (J).map g) : f = g := by
  have eq : (J ⋙ R).map f = (J ⋙ R).map g := congrArg (R).map e
  have t := compare.hom.naturality f
  rw [eq,compare.hom.naturality] at t
  exact ((cancel_epi (compare.hom.app X)).mp t).symm

variable (D : DayModel) (a : Operation M E) (P : Base B)
abbrev stages (M : Realization B) (E : Exhaustion B) (P : Base B) :=
  model M (tower E P)

def value : M.T P ⟶ M.T P :=
  D.e.functor.preimage ((resolved M D P).iso.inv ≫
    Augmented.descend (A := stages M E P) (B := stages M E P) ((J).map (a.iso P).hom) ≫
    (resolved M D P).iso.hom)

theorem value_iff :
    value D a P = 𝟙 _ ↔ (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P) := by
  let X := stages M E P
  let b := (J).map (a.iso P).hom
  have t : value D a P = 𝟙 _ ↔
      Augmented.descend (A := X) (B := X) b ≫ orthQ.map (𝟙 X.cone.pt) =
        orthQ.map (𝟙 X.cone.pt) := by
    rw [← D.e.functor.map_injective.eq_iff,value,D.e.functor.map_preimage,
      D.e.functor.map_id,← cancel_epi (resolved M D P).iso.hom,
      Iso.hom_inv_id_assoc,Category.comp_id,
      orthQ.map_id,Category.comp_id,← cancel_mono (resolved M D P).iso.hom,Category.id_comp]
  have j : UnitCocone.legsTo X (𝟙 X.cone.pt) =
      Functor.whiskerRight (legs M E P) derived ≫
        (Functor.constComp Index (M.obj P).E derived).hom := by
    apply NatTrans.ext
    funext i
    change X.cone.ι.app i ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact (Category.comp_id _).symm
  have q : value D a P = 𝟙 _ ↔
      b ≫ W.Q.map (UnitCocone.legsTo X (𝟙 X.cone.pt)) =
        W.Q.map (UnitCocone.legsTo X (𝟙 X.cone.pt)) :=
    t.trans ⟨UnitCocone.roof_of_descend (X := X) (Y := X) b _ _,
      UnitCocone.descend_roof (X := X) (Y := X) b _ _⟩
  rw [j,W.Q.map_comp,← Category.assoc,cancel_mono] at q
  rw [q]
  exact ⟨fun h => faithful (by rw [CategoryTheory.Functor.map_comp,post_map]; exact h),
    fun h => by have k := congrArg (J).map h; rw [CategoryTheory.Functor.map_comp,post_map] at k; exact k⟩


variable {P Q : Base B}
theorem value_natural (u : Over P Q) :
    M.arrow u ≫ value D a Q = value D a P ≫ M.arrow u := by
  let f := Functor.whiskerRight (onBase M E u) derived
  have sq (i : Index) :
      (stages M E P).cone.ι.app i ≫ derived.map (M.map u) =
        f.app i ≫ (stages M E Q).cone.ι.app i := by
    change derived.map (M.map (inc E P i)) ≫ derived.map (M.map u) =
      derived.map (M.map (Filtration.push E u i)) ≫ derived.map (M.map (inc E Q i))
    rw [← derived.map_comp,← derived.map_comp,← M.compose,← M.compose]
    rfl
  have comm := congrArg (J).map (a.natural u)
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,post_map] at comm
  have t := Augmented.descend_natural (A := stages M E P) (B := stages M E P)
    (C := stages M E Q) (E := stages M E Q) ((J).map (a.iso P).hom) ((J).map (a.iso Q).hom)
    f f _ _ sq sq comm
  apply D.e.functor.map_injective
  rw [D.e.functor.map_comp,D.e.functor.map_comp,value,value,D.e.functor.map_preimage,
    D.e.functor.map_preimage,← cancel_epi (resolved M D P).iso.hom,← Category.assoc,
    ← resolvedNatural,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,t,
    Category.assoc,resolvedNatural,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]

theorem invariant_iff (u : Over P Q) (hu : IsIso (M.arrow u)) :
    value D a P = 𝟙 _ ↔ value D a Q = 𝟙 _ := by
  constructor
  · intro e
    rw [← cancel_epi (M.arrow u),value_natural,e,Category.id_comp,Category.comp_id]
  · intro e
    rw [← cancel_mono (M.arrow u),← value_natural,e,Category.id_comp,Category.comp_id]

open scoped unitInterval

def BoundedUpToHomotopy (P : Base B) : Prop :=
  ∃ g : C(P.X,B.Space), P.f.Homotopic g ∧ ∃ K : Set B.Space, IsCompact K ∧ ∀ x, g x ∈ K

theorem fixed_of_bounded (w : M.Invariance) (hb : BoundedUpToHomotopy P) :
    value D a P = 𝟙 _ := by
  obtain ⟨g,⟨H⟩,K,hK,hg⟩ := hb
  let C : Base B := ⟨I × P.X,H.toContinuousMap⟩
  let Q : Base B := ⟨P.X,g⟩
  let i : Over P C := ⟨sectionAt _ 0,H.map_zero_left⟩
  let j : Over Q C := ⟨sectionAt _ 1,H.map_one_left⟩
  obtain ⟨k,hk⟩ := E.captures K hK
  rw [invariant_iff D a i (w i (sectionWeak _ 0)),← invariant_iff D a j (w j (sectionWeak _ 1)),
    value_iff]
  exact a.covered Q k (fun x => hk (hg x))

theorem fixed_on_map (w : M.Invariance) (u : Over P Q) (hb : BoundedUpToHomotopy P) :
    M.arrow u ≫ value D a Q = M.arrow u := by
  rw [value_natural,fixed_of_bounded D a w hb,Category.id_comp]

open CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs

section
variable [p : Preadditive H]

/-- Postcomposition acts on the same sequence of maps for all targets. The
representative is chosen once, before a target or a morphism to it is given. -/
theorem simultaneous {A : Index ⥤ H} {c : Cocone A} (hc : TelescopeSpec.Tel A c)
    (S : H ≌ H) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
    {T : H} (d : c.pt ⟶ T) (h : ∀ i, c.ι.app i ≫ d = 0) :
    ∃ y : ∀ i, S.functor.obj (A.obj i) ⟶ T, ∀ (Z : H) (u : T ⟶ Z),
      d ≫ u = 0 ↔ ∃ x, TelescopeSpec.delta (A ⋙ S.functor) Z x = fun i => y i ≫ u := by
  obtain ⟨X,Y,f,j,k,t,⟨hj⟩,⟨hk⟩,step,leg⟩ := hc
  have := Telescope.additiveEquiv S
  let g := L.map (convenientCofiberInclusion f)
  let b := L.map (convenientBoundary f)
  let sf := L.map (convenientSuspendedMap f)
  have van : g ≫ t.hom ≫ d = 0 := by
    apply Cofan.IsColimit.hom_ext hk
    intro i
    change k i ≫ g ≫ t.hom ≫ d = k i ≫ 0
    rw [← Category.assoc g,← Category.assoc,comp_zero]
    exact (congrArg (· ≫ d) (leg i)).trans (h i)
  obtain ⟨_,e₁,e₂⟩ := Triangles.exactness p f
  obtain ⟨l,hl⟩ := ((e₁ T).1 (t.hom ≫ d)).mp van
  change b ≫ l = t.hom ≫ d at hl
  let v := α.inv.app X ≫ l
  refine ⟨fun i => S.functor.map (j i) ≫ v,?_⟩
  intro Z u
  have factor : d ≫ u = 0 ↔ ∃ m : S.functor.obj (L.obj Y) ⟶ Z,
      S.functor.map (L.map f) ≫ m = v ≫ u := by
    rw [← cancel_epi t.hom,comp_zero,← Category.assoc,← hl,Category.assoc]
    change b ≫ l ≫ u = 0 ↔ _
    rw [show b ≫ l ≫ u = 0 ↔ _ from (e₂ Z).1 (l ≫ u)]
    have r : S.functor.map (L.map f) ≫ α.inv.app Y = α.inv.app X ≫ sf :=
      α.inv.naturality f
    constructor
    · rintro ⟨m,hm⟩
      change sf ≫ m = l ≫ u at hm
      refine ⟨α.inv.app Y ≫ m,?_⟩
      rw [← Category.assoc,r,Category.assoc,hm,← Category.assoc]
    · rintro ⟨m,hm⟩
      refine ⟨α.hom.app Y ≫ m,?_⟩
      change sf ≫ α.hom.app Y ≫ m = _
      rw [← cancel_epi (α.inv.app X),← Category.assoc,← r,
        Category.assoc,Iso.inv_hom_id_app_assoc,hm]
      exact Category.assoc _ _ _
  let j' := isColimitCofanMkObjOfIsColimit S.functor A.obj j hj
  let k' := isColimitCofanMkObjOfIsColimit S.functor A.obj k hk
  have comm (m : S.functor.obj (L.obj Y) ⟶ Z) (i : Index) :
      S.functor.map (j i) ≫ S.functor.map (L.map f) ≫ m =
        TelescopeSpec.delta (A ⋙ S.functor) Z (fun n => S.functor.map (k n) ≫ m) i := by
    rw [← Category.assoc,← S.functor.map_comp,step,S.functor.map_sub,
      S.functor.map_comp,Preadditive.sub_comp,Category.assoc]
    rfl
  rw [factor]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨fun n => S.functor.map (k n) ≫ m,?_⟩
    funext i
    rw [← comm,hm]
    exact (Category.assoc (S.functor.map (j i)) v u).symm
  · rintro ⟨x,hx⟩
    let m := Cofan.IsColimit.desc k' x
    have r : (fun n => S.functor.map (k n) ≫ m) = x :=
      funext fun i => Cofan.IsColimit.fac k' x i
    refine ⟨m,?_⟩
    apply Cofan.IsColimit.hom_ext j'
    intro i
    exact (comm m i).trans (by rw [r,hx]; exact Category.assoc _ _ _)


/-- The same obstruction represents all tests after transport to any other
base, and all postcompositions with arbitrary stable morphisms. -/
theorem obstruction (w : M.Invariance) (X : Tower P)
    (hb : ∀ i, BoundedUpToHomotopy (X.stage i))
    (S : H ≌ H) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor) :
    let A := X.diagram M ⋙ L ⋙ S.functor
    ∃ y : ∀ i, A.obj i ⟶ M.T P,
      ((a.iso P).hom ≫ SW.Q.map ((tower E P).cone M).ι = SW.Q.map ((tower E P).cone M).ι ↔
        ∃ x, TelescopeSpec.delta A (M.T P) x = y) ∧
      ∀ (Q : Base B) (r : M.T P ⟶ M.T Q), r ≫ value D a Q = value D a P ≫ r →
        ∀ (Z : H) (u : M.T Q ⟶ Z), r ≫ value D a Q ≫ u = r ≫ u ↔
          ∃ x, TelescopeSpec.delta A Z x = fun i => y i ≫ r ≫ u := by
  have h (i) : M.arrow (X.incl i) ≫ (value D a P - 𝟙 _) = 0 := by
    rw [Preadditive.comp_sub,fixed_on_map D a w _ (hb i),Category.comp_id,sub_self]
  obtain ⟨y,hy⟩ := simultaneous (X.telescope M) S α (value D a P - 𝟙 _) h
  refine ⟨y,?_,?_⟩
  · have t := hy (M.T P) (𝟙 _)
    simp only [Category.comp_id,sub_eq_zero] at t
    exact (value_iff D a P).symm.trans t
  · intro Q r hr Z u
    rw [← Category.assoc,hr,Category.assoc]
    have t := hy Z (r ≫ u)
    change (value D a P - 𝟙 (M.T P)) ≫ r ≫ u = 0 ↔ ∃ x,
      TelescopeSpec.delta (X.diagram M ⋙ L ⋙ S.functor) Z x = fun i => y i ≫ r ≫ u at t
    rw [Preadditive.sub_comp,Category.id_comp,sub_eq_zero] at t
    exact t

end

/-- A homotopy of classifying maps can be used contravariantly to alter an
underlying map to a lifting target. Every choice of lift has the same stable
arrow, determined by the two cylinder inclusions. -/
theorem realize_transport (w : M.Invariance) (hq : Lifts Q)
    (g : C(P.X,Q.X)) (H : (Q.f.comp g).Homotopy P.f) :
    let C : Base B := ⟨I × P.X,H.toContinuousMap⟩
    let Start : Base B := ⟨P.X,Q.f.comp g⟩
    let i : Over Start C := ⟨sectionAt _ 0,H.map_zero_left⟩
    let j : Over P C := ⟨sectionAt _ 1,H.map_one_left⟩
    let v : Over Start Q := ⟨g,fun _ => rfl⟩
    letI := w i (sectionWeak _ 0)
    let r := M.arrow j ≫ inv (M.arrow i) ≫ M.arrow v
    (∃ u : Over P Q, g.Homotopic u.g ∧ M.arrow u = r) ∧
      r ≫ value D a Q = value D a P ≫ r := by
  let C : Base B := ⟨I × P.X,H.toContinuousMap⟩
  let Start : Base B := ⟨P.X,Q.f.comp g⟩
  let i : Over Start C := ⟨sectionAt _ 0,H.map_zero_left⟩
  let j : Over P C := ⟨sectionAt _ 1,H.map_one_left⟩
  let v : Over Start Q := ⟨g,fun _ => rfl⟩
  have := w i (sectionWeak _ 0)
  obtain ⟨k,hk,ek⟩ := hq P.X g H.toContinuousMap (fun x => (H.map_zero_left x).symm)
  let t : Over C Q := ⟨k,fun z => ek z.1 z.2⟩
  let u := j.thenMap t
  have e : M.arrow i ≫ M.arrow t = M.arrow v := by
    unfold Realization.arrow
    rw [← L.map_comp,← M.compose,show i.thenMap t = v from overExt hk]
  have f : M.arrow u = M.arrow j ≫ inv (M.arrow i) ≫ M.arrow v := by
    rw [← e,IsIso.inv_hom_id_assoc]
    unfold Realization.arrow u
    rw [M.compose,L.map_comp]
  refine ⟨⟨u,⟨⟨k,hk,fun _ => rfl⟩⟩,f⟩,?_⟩
  change (M.arrow j ≫ inv (M.arrow i) ≫ M.arrow v) ≫ value D a Q = _
  rw [← f,value_natural]


open UnitDescent

section
variable [p : Preadditive H] (w : M.Invariance) (G : Exhaustion B)

/-- The relative object for the disjoint union of ALL stages. -/
abbrev rel (M : Realization B) (G : Exhaustion B) (P : Base B) :=
  M.relative (fold G P)

abbrev toRel (M : Realization B) (G : Exhaustion B) (P : Base B) :
    M.T P ⟶ rel M G P :=
  L.map (convenientCofiberInclusion (M.map (fold G P)))

abbrev boundary (M : Realization B) (G : Exhaustion B) (P : Base B) :=
  L.map (convenientBoundary (M.map (fold G P)))

include w in
theorem onFamily (P : Base B) : value D a (family G P) = 𝟙 _ := by
  apply Union.joint M (part G P)
  intro i
  refine Eq.trans ?_ (Category.comp_id _).symm
  exact fixed_on_map D a w (Union.injection (part G P) i)
    ⟨_,ContinuousMap.Homotopic.refl _,G.sets i,G.compact i,fun x => x.property⟩

include w in
theorem exists_relative (P : Base B) :
    ∃ l : rel M G P ⟶ M.T P, toRel M G P ≫ l = value D a P - 𝟙 _ := by
  obtain ⟨l,hl,_⟩ := relative_test M G P (value D a P) (𝟙 _) (by
    rw [value_natural,onFamily D a w,Category.id_comp,Category.comp_id])
  exact ⟨l,hl⟩

def familyMap (u : Over P Q) : Over (family G P) (family G Q) :=
  ⟨⟨fun z => ⟨z.1,(Filtration.push G u z.1).g z.2⟩,
    continuous_sigma (fun i => continuous_sigmaMk.comp (Filtration.push G u i).g.continuous)⟩,
    fun z => (Filtration.push G u z.1).over z.2⟩

open JointGeometry.StableExcision.Specs StableConesSpec
open private cofiberBoundary_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

section
variable {X Y X' Y' X'' Y'' : ConvenientSpectrum.{0}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}
    (s : X ⟶ X') (t : Y ⟶ Y') (h : f ≫ t = s ≫ g)

def induced : convenientMappingCofiber f ⟶ convenientMappingCofiber g :=
  haveI := StableCones.reflectionIso f
  ⟨inv (reflection f) ≫ cofiberMap s.hom t.hom
    (congrArg (fun l => l.hom) h) ≫ reflection g⟩

lemma induced_face : reflection f ≫ (induced s t h).hom =
    cofiberMap s.hom t.hom (congrArg (fun l => l.hom) h) ≫ reflection g := by
  have := StableCones.reflectionIso f
  exact IsIso.hom_inv_id_assoc _ _

lemma induced_comp (s' : X' ⟶ X'') (t' : Y' ⟶ Y'') (h' : g ≫ t' = s' ≫ k) :
    induced s t h ≫ induced s' t' h' =
      induced (s ≫ s') (t ≫ t') (by rw [← Category.assoc,h,Category.assoc,h',Category.assoc]) := by
  have := StableCones.reflectionIso f
  apply ObjectProperty.hom_ext _
  apply (cancel_epi (reflection f)).mp
  change reflection f ≫ (induced s t h).hom ≫ (induced s' t' h').hom = _
  rw [← Category.assoc,induced_face,Category.assoc,induced_face,induced_face,← Category.assoc]
  apply congrArg (· ≫ reflection k)
  apply SpectrumMap.ext
  intro n x
  refine Quot.inductionOn x ?_
  rintro (y | ⟨r,z⟩) <;> rfl

lemma induced_bd :
    induced s t h ≫ convenientBoundary g = convenientBoundary f ≫ convenientSuspendedMap s := by
  have := StableCones.reflectionIso f
  have e {U V : ConvenientSpectrum.{0}} (l : U ⟶ V) :
      reflection l ≫ (convenientBoundary l).hom = cofiberBoundary l.hom :=
    spectrumReflectionDesc_fac _ (F := convenientSuspension U) _
  apply ObjectProperty.hom_ext _
  apply (cancel_epi (reflection f)).mp
  change reflection f ≫ (induced s t h).hom ≫ (convenientBoundary g).hom =
    reflection f ≫ (convenientBoundary f).hom ≫ suspendedMap s.hom
  rw [← Category.assoc,induced_face,Category.assoc,e,← Category.assoc,e]
  exact (cofiberBoundary_natural _ _ _).symm

lemma induced_leg :
    convenientCofiberInclusion f ≫ induced s t h = t ≫ convenientCofiberInclusion g := by
  apply ObjectProperty.hom_ext _
  change (cofiberInclusion f.hom ≫ reflection f) ≫ (induced s t h).hom = _
  rw [Category.assoc,induced_face]
  rfl
end

variable (M) in
def relativeMap (u : Over P Q) : rel M G P ⟶ rel M G Q :=
  L.map (induced (f := M.map (fold G P)) (g := M.map (fold G Q))
    (M.map (familyMap G u)) (M.map u) (by rw [← M.compose,← M.compose]; rfl))

theorem relativeMap_comp {U : Base B} (u : Over P Q) (v : Over Q U) :
    relativeMap M G u ≫ relativeMap M G v = relativeMap M G (u.thenMap v) := by
  unfold relativeMap
  rw [← L.map_comp,induced_comp]
  simp only [← M.compose]
  rfl

theorem relativeMap_leg (u : Over P Q) :
    toRel M G P ≫ relativeMap M G u = M.arrow u ≫ toRel M G Q := by
  unfold toRel Realization.arrow relativeMap
  rw [← L.map_comp,← L.map_comp,induced_leg]

theorem relativeMap_bd (u : Over P Q) :
    relativeMap M G u ≫ boundary M G Q = boundary M G P ≫
      L.map (convenientSuspendedMap (M.map (familyMap G u))) := by
  unfold boundary relativeMap
  rw [← L.map_comp,← L.map_comp,induced_bd]

theorem relative_square (u : Over P Q) :
    ∃ m : rel M G P ⟶ rel M G Q,
      toRel M G P ≫ m = M.arrow u ≫ toRel M G Q ∧
      m ≫ boundary M G Q = boundary M G P ≫
        L.map (convenientSuspendedMap (M.map (familyMap G u))) := by
  exact ⟨_,relativeMap_leg G u,relativeMap_bd G u⟩

include w in
/-- Simultaneous relative lifts commute modulo the boundary. This holds for
every comparison of cones inducing the given map on their bases. -/
theorem relative_family :
    ∃ l : ∀ P : Base B, rel M G P ⟶ M.T P,
      (∀ P, toRel M G P ≫ l P = value D a P - 𝟙 _) ∧
      (∀ P, (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P) ↔
        ∃ b, boundary M G P ≫ b = l P) ∧
      ∀ {P Q : Base B} (u : Over P Q) (m : rel M G P ⟶ rel M G Q),
        toRel M G P ≫ m = M.arrow u ≫ toRel M G Q →
        ∃ b, boundary M G P ≫ b = m ≫ l Q - l P ≫ M.arrow u := by
  choose l hl using exists_relative D a w G
  refine ⟨l,hl,?_,?_⟩
  · intro P
    rw [← value_iff D,← sub_eq_zero,← hl]
    exact ((Triangles.exactness p (M.map (fold G P))).2.1 (M.T P)).1 (l P)
  · intro P Q u m h
    apply (((Triangles.exactness p (M.map (fold G P))).2.1 (M.T Q)).1 _).mp
    change toRel M G P ≫ (m ≫ l Q - l P ≫ M.arrow u) = 0
    rw [Preadditive.comp_sub,← Category.assoc,h,Category.assoc,hl,← Category.assoc,
      hl,Preadditive.comp_sub,Preadditive.sub_comp,value_natural,
      Category.id_comp,Category.comp_id,sub_self]

end


section
variable [p : Preadditive H]

/-- A counterexample forces a strict descending chain in the cohomology
of one connected stage and a single nonzero class with all the stated
postcomposition tests. -/
theorem connected_failure (F : BottSystem B) (w : M.Invariance) (hp : ConnectedTest P)
    (bad : (a.iso P).hom ≫ SW.Q.map ((tower E P).cone M).ι ≠ SW.Q.map ((tower E P).cone M).ι)
    (S : H ≌ H) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor) :
    ¬ BoundedUpToHomotopy P ∧
    ∃ G : Exhaustion B, (∀ i, E.sets i ⊆ G.sets i) ∧
      (∀ i, PathConnectedSpace (part G P i).X) ∧
      let A := (tower G P).diagram M ⋙ L ⋙ S.functor
      (∃ i : ℕ, ∃ n : ℕ → ℕ, ∃ h : ∀ m, i ≤ n m, StrictMono n ∧
        StrictAnti (fun m => Restrictions.image A (M.T P) (h m))) ∧
      ∃ y : ∀ i, A.obj i ⟶ M.T P, (¬ ∃ x, TelescopeSpec.delta A (M.T P) x = y) ∧
        ∀ (Q : Base B) (u : Over P Q) (Z : H) (v : M.T Q ⟶ Z),
          M.arrow u ≫ value D a Q ≫ v = M.arrow u ≫ v ↔
          ∃ x, TelescopeSpec.delta A Z x = fun i => y i ≫ M.arrow u ≫ v := by
  refine ⟨fun h => bad ((value_iff D a P).mp (fixed_of_bounded D a w h)),?_⟩
  obtain ⟨G,hG,cG⟩ := connectedEnlargement F E
  have hb (i) : BoundedUpToHomotopy ((tower G P).stage i) :=
    ⟨_,ContinuousMap.Homotopic.refl _,G.sets i,G.compact i,fun x => x.property⟩
  obtain ⟨y,e,t⟩ := obstruction D a w (tower G P) hb S α
  have ne := mt e.mpr bad
  refine ⟨G,hG,cG P hp,Restrictions.strict_chain _ _ ?_,y,ne,?_⟩
  · intro s
    exact ne (Restrictions.delta_surjective _ _ s y)
  · exact fun Q u => t Q (M.arrow u) (value_natural D a u)
end

section
open TelescopeSpec (step next)
variable [p : Preadditive H] (G : Exhaustion B)

lemma suspendedThen {U : Base B} (u : Over P Q) (v : Over Q U) :
    suspendedArrow M u ≫ suspendedArrow M v = suspendedArrow M (u.thenMap v) := by
  unfold suspendedArrow
  rw [M.compose,Functor.map_comp]

def slot (P : Base B) {i j : Index} (h : i ≤ j) :
    Over (part G P i) (family G (part G P i)) :=
  ⟨⟨fun x => ⟨j,⟨x,G.mono h x.property⟩⟩,
    continuous_sigmaMk.comp (continuous_id.subtype_mk _)⟩,fun _ => rfl⟩

include p in
lemma boundary_cancel (P : Base B) (i : Index) {X : H}
    (a b : X ⟶ rel M G (part G P i))
    (h : a ≫ boundary M G (part G P i) = b ≫ boundary M G (part G P i)) : a = b := by
  let U := part G P i
  obtain ⟨e,d,_⟩ := Triangles.exactness p (M.map (fold G U))
  have z : M.arrow (fold G U) ≫ toRel M G U = 0 :=
    ((e _).2 _).mpr ⟨𝟙 _,Category.id_comp _⟩
  have t : M.arrow (slot G P (i := i) le_rfl) ≫ M.arrow (fold G U) = 𝟙 _ := by
    rw [← arrowThen]
    change L.map (M.map (ThomFunctorSpec.Over.id U)) = _
    rw [M.identity,L.map_id]
    rfl
  have z' : toRel M G U = 0 := by
    rw [← Category.id_comp (toRel M G U),← t,Category.assoc,z,comp_zero]
  obtain ⟨u,hu⟩ := ((d X).2 (a - b)).mp (by
    change (a - b) ≫ boundary M G U = 0
    rw [Preadditive.sub_comp,h,sub_self])
  change u ≫ toRel M G U = a - b at hu
  rw [z',comp_zero] at hu
  exact sub_eq_zero.mp hu.symm

variable (M) in
include p in
lemma edge_lift (P : Base B) (i : Index) :
    ∃ l : (suspensionFunctor ⋙ L).obj (M.obj (part G P i)).E ⟶ rel M G (part G P i),
      l ≫ boundary M G (part G P i) =
        suspendedArrow M (slot G P (i := i) le_rfl) -
        suspendedArrow M (slot G P (leOfHom (TelescopeSpec.step i))) := by
  apply (((Triangles.exactness p (M.map (fold G (part G P i)))).2.2 _).2 _).mp
  change (_ - _) ≫ suspendedArrow M (fold G (part G P i)) = 0
  rw [Preadditive.sub_comp,suspendedThen,suspendedThen,sub_eq_zero]
  rfl

def edge (M : Realization B) (G : Exhaustion B) (P : Base B) (i : Index) :=
  (edge_lift (M := M) G P i).choose ≫ relativeMap M G (inc G P i)

lemma edge_boundary (P : Base B) (i : Index) :
    edge M G P i ≫ boundary M G P =
      suspendedArrow M (Union.injection (part G P) i) -
      suspendedArrow M (grow G P (leOfHom (TelescopeSpec.step i))) ≫
        suspendedArrow M (Union.injection (part G P) (TelescopeSpec.next i)) := by
  unfold edge
  rw [Category.assoc,relativeMap_bd]
  change _ ≫ boundary M G _ ≫ suspendedArrow M _ = _
  rw [← Category.assoc,(edge_lift (M := M) G P i).choose_spec,Preadditive.sub_comp,
    suspendedThen,suspendedThen,suspendedThen]
  rfl

lemma edge_natural (u : Over P Q) (i : Index) :
    edge M G P i ≫ relativeMap M G u =
      suspendedArrow M (Filtration.push G u i) ≫ edge M G Q i := by
  let v := Filtration.push G u i
  have hv : (edge_lift (M := M) G P i).choose ≫ relativeMap M G v =
      suspendedArrow M v ≫ (edge_lift (M := M) G Q i).choose := by
    apply boundary_cancel G Q i
    rw [Category.assoc,relativeMap_bd,Category.assoc]
    change _ ≫ boundary M G _ ≫ suspendedArrow M _ = _
    rw [← Category.assoc,(edge_lift (M := M) G P i).choose_spec,
      (edge_lift (M := M) G Q i).choose_spec,Preadditive.sub_comp,
      Preadditive.comp_sub,suspendedThen,suspendedThen,suspendedThen,suspendedThen]
    rfl
  unfold edge
  rw [Category.assoc,relativeMap_comp,← Category.assoc,← hv,Category.assoc,relativeMap_comp]
  rfl

lemma edge_delta {Z : H} (l : rel M G P ⟶ Z)
    (h : ∃ b, boundary M G P ≫ b = l) :
    ∃ x, TelescopeSpec.delta (suspendedParts M G P) Z x =
      fun i => edge M G P i ≫ l := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨fun j => suspendedArrow M (Union.injection (part G P) j) ≫ b,?_⟩
  funext i
  rw [← Category.assoc,edge_boundary,Preadditive.sub_comp,Category.assoc]
  rfl

open JointGeometry.StableWedges JointGeometry.StableWedges.Specs
open scoped Classical DirectSum

/-- Compare the stable sum with a strict sum. Stable groups of the strict
wedge and of a stable coproduct are computed by the same direct sum. -/
lemma sum_iso {Idx : Type} {A : Idx → ConvenientSpectrum.{0}} {X : H} {Y : ConvenientSpectrum.{0}}
    {b : ∀ i, L.obj (A i) ⟶ X} (hb : IsColimit (Cofan.mk X b))
    {k : ∀ i, A i ⟶ Y} (hk : IsColimit (Cofan.mk Y k)) :
    ∃ w : X ≅ L.obj Y, ∀ i, b i ≫ w.hom = L.map (k i) := by
  let r := (strictWedgeCoproduct A).coconePointUniqueUpToIso hk
  let u := Cofan.IsColimit.desc hb (fun i => L.map (convenientWedgeSummand A i))
  have hu (i) : b i ≫ u = L.map (convenientWedgeSummand A i) :=
    Cofan.IsColimit.fac hb _ i
  have : IsIso u := by
    apply Telescope.detect
    intro j
    let T := Triangles.P j
    let d := DirectSum.map fun i => ((Triangles.πfac j).inv.app (A i)).hom
    have bd : Function.Bijective d := by
      have bi (i) := ((Triangles.πfac j).symm.app (A i)).addCommGroupIsoToAddEquiv.bijective
      exact ⟨(DirectSum.map_injective _).mpr (fun i => (bi i).1),
        (DirectSum.map_surjective _).mpr (fun i => (bi i).2)⟩
    let v := DirectSum.toAddMonoid fun i => (T.map (b i)).hom
    have bv : Function.Bijective v := Compactness.piCoproduct hb j
    let z := (Triangles.πfac j).hom.app (convenientWedge A)
    have bz : Function.Bijective z := ((Triangles.πfac j).app _).addCommGroupIsoToAddEquiv.bijective
    have e : z.hom.comp ((T.map u).hom.comp (v.comp d)) = wedgePiComparison A j := by
      apply DirectSum.addHom_ext
      intro i x
      have t : (Triangles.πfac j).inv.app (A i) ≫ T.map (b i) ≫ T.map u ≫ z =
          (Sequential.stableGroupFunctor j).map (convenientWedgeSummand A i) := by
        rw [← Category.assoc (T.map (b i)),← T.map_comp,hu]
        exact (by
          change (Triangles.πfac j).inv.app _ ≫ (L ⋙ Triangles.P j).map _ ≫
            (Triangles.πfac j).hom.app _ = _
          rw [NatTrans.naturality,Iso.inv_hom_id_app_assoc])
      change z.hom ((T.map u).hom (v (d (DirectSum.of _ i x)))) = wedgePiComparison A j (DirectSum.of _ i x)
      unfold v d wedgePiComparison
      erw [DirectSum.map_of,DirectSum.toAddMonoid_of,DirectSum.toAddMonoid_of]
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom t) x
    have be := Union.wedge_groups A j
    rw [← e] at be
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (Function.Bijective.of_comp_iff _ (bv.comp bd)).mp
      ((Function.Bijective.of_comp_iff' bz _).mp be)
  refine ⟨asIso u ≪≫ L.mapIso r,fun i => ?_⟩
  change b i ≫ u ≫ L.map r.hom = _
  rw [← Category.assoc,hu,← L.map_comp]
  exact congrArg L.map ((strictWedgeCoproduct A).comp_coconePointUniqueUpToIso_hom hk ⟨i⟩)

lemma compact_detect {X Y : H} (u : X ⟶ Y)
    (h : ∀ A : H, CompactSpec.Compact A → Function.Bijective (fun a : A ⟶ X => a ≫ u)) :
    IsIso u := by
  apply Telescope.detect
  intro j
  let A := L.obj (convenientShift j Triangles.sphereSeq.{0})
  have hc : CompactSpec.Compact A := Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
  obtain ⟨x,hx⟩ := Triangles.repAll.{0} j
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  rw [← Function.Bijective.of_comp_iff _ (hx X)]
  have eq : (fun a : A ⟶ X => (Triangles.P j).map u ((Triangles.P j).map a x)) =
      fun a : A ⟶ X => (Triangles.P j).map (a ≫ u) x := by
    funext a
    rw [Functor.map_comp,ConcreteCategory.comp_apply]
  simp only [Function.comp_def]
  rw [eq]
  exact ((hx Y).comp (h A hc) : Function.Bijective
    (fun a : A ⟶ X => (Triangles.P j).map (a ≫ u) x))

lemma suspend_factor (S : H ≌ H) {X Y Z A : H} (f : X ⟶ Y) (g : Y ⟶ Z)
    (e : ∀ U : H, Function.Exact (fun x : U ⟶ X => x ≫ f) (fun y : U ⟶ Y => y ≫ g))
    (v : A ⟶ S.functor.obj Y) (hv : v ≫ S.functor.map g = 0) :
    ∃ t : A ⟶ S.functor.obj X, t ≫ S.functor.map f = v := by
  have := Telescope.additiveEquiv S
  let a := S.counitIso.app A
  let b := S.functor.preimage (a.hom ≫ v)
  have hb : S.functor.map b = a.hom ≫ v := S.functor.map_preimage _
  have z : b ≫ g = 0 := by
    apply S.functor.map_injective
    rw [Functor.map_comp,hb,Category.assoc,hv,comp_zero,Functor.map_zero]
  obtain ⟨t,ht⟩ := (e _ b).mp z
  change t ≫ f = b at ht
  exact ⟨a.inv ≫ S.functor.map t,by
    rw [Category.assoc,← Functor.map_comp,ht,hb,Iso.inv_hom_id_assoc]⟩

lemma boundary_compact (P : Base B) {A : H} (ha : CompactSpec.Compact A)
    (x y : A ⟶ rel M G P) (h : x ≫ boundary M G P = y ≫ boundary M G P) : x = y := by
  obtain ⟨e,d,_⟩ := Triangles.exactness p (M.map (fold G P))
  obtain ⟨u,hu⟩ := ((d A).2 (x - y)).mp (by
    change (x - y) ≫ boundary M G P = 0
    rw [Preadditive.sub_comp,h,sub_self])
  change u ≫ toRel M G P = x - y at hu
  obtain ⟨i,t,ht⟩ := (Telescope.compactMaps _ _ ((tower G P).telescope M) A ha).1 u
  have eq : (t ≫ M.arrow (Union.injection (part G P) i)) ≫ M.arrow (fold G P) = u := by
    rw [Category.assoc,← arrowThen]
    exact ht
  have z : u ≫ toRel M G P = 0 := ((e A).2 u).mpr ⟨_,eq⟩
  exact sub_eq_zero.mp (hu.symm.trans z)


lemma edge_iso (P : Base B) (S : H ≌ H) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
    {X Y : ConvenientSpectrum.{0}} (f : X ⟶ Y)
    (j : ∀ i, M.T (part G P i) ⟶ L.obj X) (k : ∀ i, M.T (part G P i) ⟶ L.obj Y)
    (hj : IsColimit (Cofan.mk _ j)) (hk : IsColimit (Cofan.mk _ k))
    (hf : ∀ i, j i ≫ L.map f = k i -
      M.arrow (grow G P (leOfHom (TelescopeSpec.step i))) ≫ k (TelescopeSpec.next i))
    (t : L.obj (convenientMappingCofiber f) ≅ M.T P)
    (ht : ∀ i, k i ≫ L.map (convenientCofiberInclusion f) ≫ t.hom = M.arrow (inc G P i)) :
    ∃ h : S.functor.obj (L.obj X) ≅ rel M G P, ∀ i, S.functor.map (j i) ≫ h.hom =
      α.inv.app (M.obj (part G P i)).E ≫ edge M G P i := by
  have := Telescope.additiveEquiv S
  let A := filtered M G P ⋙ L
  obtain ⟨w,hw⟩ := sum_iso hk (Union.strict_sum M (part G P))
  let g := L.map (convenientCofiberInclusion f)
  have leg : w.hom ≫ M.arrow (fold G P) = g ≫ t.hom := by
    apply Cofan.IsColimit.hom_ext hk
    intro i
    change k i ≫ w.hom ≫ _ = k i ≫ g ≫ t.hom
    rw [← Category.assoc,hw,ht]
    exact (arrowThen M (Union.injection (part G P) i) (fold G P)).symm
  let d := boundary M G P ≫ α.hom.app (M.obj (family G P)).E
  let hj' := isColimitCofanMkObjOfIsColimit S.functor A.obj j hj
  let hk' := isColimitCofanMkObjOfIsColimit S.functor A.obj k hk
  let l := fun i => α.inv.app (M.obj (part G P i)).E ≫ edge M G P i
  let h := Cofan.IsColimit.desc hj' l
  have hh (i) : S.functor.map (j i) ≫ h = l i := Cofan.IsColimit.fac hj' _ i
  have nat {U V : Base B} (u : Over U V) :
      suspendedArrow M u ≫ α.hom.app (M.obj V).E =
        α.hom.app (M.obj U).E ≫ S.functor.map (M.arrow u) := α.hom.naturality (M.map u)
  have hd : h ≫ d = S.functor.map (L.map f) ≫ S.functor.map w.hom := by
    apply Cofan.IsColimit.hom_ext hj'
    intro i
    change S.functor.map (j i) ≫ h ≫ d =
      S.functor.map (j i) ≫ S.functor.map (L.map f) ≫ S.functor.map w.hom
    rw [← Category.assoc,hh,← Category.assoc (S.functor.map (j i)),← Functor.map_comp,← Functor.map_comp,
      hf,Preadditive.sub_comp,Category.assoc (M.arrow _),hw,hw]
    unfold l d
    rw [Category.assoc,← Category.assoc (edge M G P i),edge_boundary,
      Preadditive.sub_comp,Category.assoc]
    erw [nat (Union.injection (part G P) i),nat (Union.injection (part G P) (TelescopeSpec.next i)),← Category.assoc (suspendedArrow M _),
      nat,Category.assoc,Preadditive.comp_sub,Iso.inv_hom_id_app_assoc,
      Iso.inv_hom_id_app_assoc,Functor.map_sub,Functor.map_comp]
    rfl
  have iso : IsIso h := by
    apply compact_detect
    intro U hu
    constructor
    · intro x y e
      change x ≫ h = y ≫ h at e
      have z : (x-y) ≫ S.functor.map (L.map f) = 0 := by
        rw [← cancel_mono (S.functor.map w.hom),Category.assoc,← hd,← Category.assoc,
          Preadditive.sub_comp,e,sub_self,zero_comp,zero_comp]
      exact sub_eq_zero.mp (Telescope.compactMono (D := A ⋙ S.functor) hj' hk'
        (S.functor.map (L.map f)) (fun i => by
          rw [← Functor.map_comp,hf,Functor.map_sub,Functor.map_comp]; rfl) hu _ z)
    · intro x
      have z : x ≫ d ≫ S.functor.map (M.arrow (fold G P)) = 0 := by
        have z' : boundary M G P ≫ suspendedArrow M (fold G P) = 0 :=
          (((Triangles.exactness p (M.map (fold G P))).2.2 _).2 _).mpr
            ⟨𝟙 _,Category.id_comp _⟩
        unfold d
        rw [Category.assoc,← nat,← Category.assoc (boundary M G P),z',zero_comp,comp_zero]
      have zz : (x ≫ d ≫ S.functor.map w.inv) ≫ S.functor.map g = 0 := by
        rw [← cancel_mono (S.functor.map t.hom),Category.assoc,← Functor.map_comp,← leg,
          Functor.map_comp,Category.assoc,Category.assoc,← Category.assoc (S.functor.map w.inv),← Functor.map_comp,
          Iso.inv_hom_id,S.functor.map_id,Category.id_comp,z,zero_comp]
      obtain ⟨r,hr⟩ := suspend_factor S (L.map f) g
        (fun V => ((Triangles.exactness p f).1 V).2) _ zz
      refine ⟨r,boundary_compact G P hu _ _ ?_⟩
      apply (cancel_mono (α.hom.app (M.obj (family G P)).E)).mp
      rw [Category.assoc (r ≫ h), Category.assoc x]
      change (r ≫ h) ≫ d = x ≫ d
      rw [Category.assoc,hd,← Category.assoc,hr,Category.assoc,Category.assoc,
        ← Functor.map_comp,Iso.inv_hom_id,S.functor.map_id]
      exact congrArg (x ≫ ·) (Category.comp_id d)
  exact ⟨asIso h,hh⟩


lemma edge_delta_iff {Z : H} (l : rel M G P ⟶ Z) :
    (∃ b, boundary M G P ≫ b = l) ↔
    ∃ x, TelescopeSpec.delta (suspendedParts M G P) Z x =
      fun i => edge M G P i ≫ l := by
  refine ⟨edge_delta G l,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨S,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
  obtain ⟨X,Y,f,j,k,t,⟨hj⟩,⟨hk⟩,hf,ht⟩ := (tower G P).telescope M
  obtain ⟨h,hh⟩ := edge_iso (M := M) G P S α f j k hj hk hf t ht
  obtain ⟨w,hw⟩ := sum_iso hk (Union.strict_sum M (part G P))
  let A := filtered M G P ⋙ L
  let hj' := isColimitCofanMkObjOfIsColimit S.functor A.obj j hj
  let hk' := isColimitCofanMkObjOfIsColimit S.functor A.obj k hk
  let m := Cofan.IsColimit.desc hk' (fun i => α.inv.app (M.obj (part G P i)).E ≫ x i)
  let b := α.hom.app (M.obj (family G P)).E ≫ S.functor.map w.inv ≫ m
  have hb (i) : suspendedArrow M (Union.injection (part G P) i) ≫ b = x i := by
    have n := α.hom.naturality (M.map (Union.injection (part G P) i))
    change suspendedArrow M _ ≫ α.hom.app (M.obj (family G P)).E =
      α.hom.app (M.obj (part G P i)).E ≫ S.functor.map (L.map _) at n
    have e : S.functor.map (k i) ≫ m =
        α.inv.app (M.obj (part G P i)).E ≫ x i := Cofan.IsColimit.fac hk' _ i
    unfold b
    rw [← Category.assoc,n,Category.assoc,← hw,Functor.map_comp,Category.assoc,
      ← Category.assoc (S.functor.map w.hom),← Functor.map_comp,Iso.hom_inv_id,
      S.functor.map_id,Category.id_comp,e,Iso.hom_inv_id_app_assoc]
  refine ⟨b,?_⟩
  apply (cancel_epi h.hom).mp
  apply Cofan.IsColimit.hom_ext hj'
  intro i
  change S.functor.map (j i) ≫ h.hom ≫ boundary M G P ≫ b =
    S.functor.map (j i) ≫ h.hom ≫ l
  rw [← Category.assoc,← Category.assoc,hh,Category.assoc,Category.assoc,
    ← Category.assoc (edge M G P i),edge_boundary,Preadditive.sub_comp,Category.assoc,hb,hb]
  rw [← Category.assoc (S.functor.map (j i)) h.hom l,hh,Category.assoc (α.inv.app _) (edge M G P i) l]
  exact congrArg (α.inv.app (M.obj (part G P i)).E ≫ ·) (congrFun hx i)


/-- Pullback along any over-map and arbitrary postcomposition test the
same family of representatives. -/
theorem edge_tests (w : M.Invariance) :
    ∃ y : ∀ (P : Base B) i, (suspendedParts M G P).obj i ⟶ M.T P,
      ∀ {P Q : Base B} (u : Over P Q) (Z : H) (v : M.T Q ⟶ Z),
        (M.arrow u ≫ value D a Q ≫ v = M.arrow u ≫ v ↔
          ∃ x, TelescopeSpec.delta (suspendedParts M G P) Z x =
            fun i => suspendedArrow M (Filtration.push G u i) ≫ y Q i ≫ v) ∧
        (M.arrow u ≫ value D a Q ≫ v = M.arrow u ≫ v ↔
          ∃ x, TelescopeSpec.delta (suspendedParts M G P) Z x =
            fun i => y P i ≫ M.arrow u ≫ v) := by
  obtain ⟨l,hl,_⟩ := relative_family D a w G
  refine ⟨fun P i => edge M G P i ≫ l P,?_⟩
  intro P Q u Z v
  have test (m : rel M G P ⟶ Z)
      (hm : toRel M G P ≫ m = M.arrow u ≫ value D a Q ≫ v - M.arrow u ≫ v) :
      M.arrow u ≫ value D a Q ≫ v = M.arrow u ≫ v ↔
        ∃ x, TelescopeSpec.delta (suspendedParts M G P) Z x =
          fun i => edge M G P i ≫ m := by
    rw [← sub_eq_zero,← hm,← edge_delta_iff]
    exact ((Triangles.exactness p (M.map (fold G P))).2.1 Z).1 m
  constructor
  · have e := test (relativeMap M G u ≫ l Q ≫ v) (by
      rw [← Category.assoc,relativeMap_leg,Category.assoc,← Category.assoc (toRel M G Q),
        hl,Preadditive.sub_comp,Category.id_comp,Preadditive.comp_sub])
    simpa only [← Category.assoc,edge_natural] using e
  · have e := test (l P ≫ M.arrow u ≫ v) (by
      rw [← Category.assoc,hl,Preadditive.sub_comp,Category.id_comp,← Category.assoc,
        ← value_natural D a u,Category.assoc])
    simpa only [Category.assoc] using e

/-- The same relative lifts give representatives for all bases. Under any
over-map the two induced families agree modulo the telescope differential. -/
theorem edge_family (w : M.Invariance) :
    ∃ l : ∀ P : Base B, rel M G P ⟶ M.T P,
      (∀ P, toRel M G P ≫ l P = value D a P - 𝟙 _) ∧
      (∀ P, (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P) ↔
        ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x =
          fun i => edge M G P i ≫ l P) ∧
      ∀ {P Q : Base B} (u : Over P Q),
        ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T Q) x =
          fun i => suspendedArrow M (Filtration.push G u i) ≫ edge M G Q i ≫ l Q -
            (edge M G P i ≫ l P) ≫ M.arrow u := by
  obtain ⟨l,hl,e,t⟩ := relative_family D a w G
  refine ⟨l,hl,fun P => (e P).trans (edge_delta_iff G _),?_⟩
  intro P Q u
  obtain ⟨x,hx⟩ := edge_delta G _ (t u _ (relativeMap_leg G u))
  refine ⟨x,hx.trans ?_⟩
  funext i
  rw [Preadditive.comp_sub,← Category.assoc,edge_natural,Category.assoc,Category.assoc]

include D in
/-- One choice of relative lifts works for every base and every over-map. -/
theorem naturalEdges (w : M.Invariance) :
    ∃ y, EdgeConditions M E a G y := by
  obtain ⟨l,_,e,t⟩ := edge_family D a G w
  exact ⟨fun P i => edge M G P i ≫ l P, e, fun u => t u⟩
end

include D in
theorem naturalValue :
    ∃ v : ∀ P : Base B, M.T P ⟶ M.T P,
      (∀ P, v P = 𝟙 _ ↔ (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P)) ∧
      ∀ {P Q : Base B} (u : Over P Q), M.arrow u ≫ v Q = v P ≫ M.arrow u :=
  ⟨value D a, value_iff D a, fun u => value_natural D a u⟩

end Realized
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence
