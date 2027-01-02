import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleTriangulation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PowerRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PowerSlotDeformation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PowerStableClasses
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open Topology TopologicalSpace
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.PowerAssembly
open PowerSpec
open private continuous_to_kification continuous_from_kification_id
  compactlyGenerated_kification compactlyGenerated_interval_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {X Y : BasedSpace.{u}}

theorem fiber_relabel (g : X → Y) (hg : g X.point = Y.point) (a : Raw X) (y : Y) :
    fiber (relabel (Y := Y) g a) y =
      ⨆ x : X, ⨆ (_ : g x = y ∧ y ≠ Y.point), fiber a x := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun x => iSup_le fun h =>
    Submodule.span_le.mpr ?_)
  · rintro v ⟨i, hy, hi, rfl⟩
    have hx : a.2.2.label i ≠ X.point := by
      intro e
      exact hy ((show g (a.2.2.label i) = y from hi).symm.trans ((congrArg g e).trans hg))
    exact (le_iSup₂ (f := fun x (_ : g x = y ∧ y ≠ Y.point) => fiber a x)
      (a.2.2.label i) ⟨hi, hy⟩) (Submodule.subset_span ⟨i,hx,rfl,rfl⟩)
  · rintro v ⟨i, _, hi, rfl⟩
    exact Submodule.subset_span ⟨i,h.2,(congrArg g hi).trans h.1,rfl⟩

def map (g : X → Y) (hg : g X.point = Y.point) : Config X → Config Y :=
  Quotient.lift (fun a => proj Y (relabel (Y := Y) g a)) (by
    intro a b h
    apply Quotient.sound
    change fiber _ = fiber _
    funext y
    rw [fiber_relabel g hg, fiber_relabel g hg, show fiber a = fiber b from h])

theorem map_empty (g : X → Y) (hg : g X.point = Y.point) :
    map g hg (empty X) = empty Y := by
  apply Quotient.sound
  change fiber _ = fiber _
  funext y
  simp [fiber, relabel]

theorem map_const (c : Config X) :
    map (fun _ : X => Y.point) rfl c = empty Y := by
  induction c using Quotient.inductionOn with
  | _ a =>
    apply Quotient.sound
    change fiber _ = fiber _
    funext y
    simp [fiber, relabel]
    exact fun _ h e => (h e.symm).elim

private abbrev stageTop (X : BasedSpace.{u}) (k N : ℕ) :=
  TopologicalSpace.induced (fun a : Stage X k N => (a.label, a.frame)) inferInstance

private theorem intoStage {A : Type*} {B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [UCompactlyGeneratedSpace.{u} A] (f : A → B) (hf : Continuous f) :
    Continuous[inferInstance, compactlyGenerated.{u} B] f := by
  refine @continuous_from_uCompactlyGeneratedSpace.{u} A B _ (compactlyGenerated.{u} B) _ f ?_
  intro K a
  exact continuous_to_kification (K := K) ⟨f ∘ a,hf.comp a.continuous⟩

open private compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem continuous_family {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (g : K → X → Y)
    (hg : Continuous (fun p : K × X => g p.1 p.2)) (hb : ∀ t, g t X.point = Y.point) :
    Continuous (fun p : K × Config X => map (g p.1) (hb p.1) p.2) := by
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X))).continuous_lift_prod_right
  suffices h : Continuous (fun p : K × Raw X => relabel (Y := Y) (g p.1) p.2) from
    continuous_quotient_mk'.comp h
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro k

  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro N
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  let F : K × Stage X k N → Stage Y k N := fun p => ⟨g p.1 ∘ p.2.label,p.2.frame⟩
  have h : Continuous F := by
    have : UCompactlyGeneratedSpace.{u} (Stage X k N) :=
      @compactlyGenerated_kification.{u} _ (stageTop X k N)
    have : UCompactlyGeneratedSpace.{u} (K × Stage X k N) := by
      have : UCompactlyGeneratedSpace.{u} (Stage X k N × ULift.{u} K) :=
        compactlyGenerated_prod_compact _
      let e : Stage X k N × ULift.{u} K ≃ₜ K × Stage X k N :=
        (Homeomorph.prodCongr (Homeomorph.refl _) Homeomorph.ulift).trans (Homeomorph.prodComm _ _)
      exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
    have ht : Continuous (fun a : Stage X k N => (a.label,a.frame)) :=
      @Continuous.comp _ _ _ _ (stageTop X k N) _ _ _ continuous_induced_dom
        (@continuous_from_kification_id _ (stageTop X k N))
    have hf : Continuous[inferInstance,stageTop Y k N] F := by
      apply continuous_induced_rng.mpr
      exact (continuous_pi fun i => hg.comp (continuous_fst.prodMk
        (((continuous_apply i).comp ht.fst).comp continuous_snd))).prodMk (ht.snd.comp continuous_snd)
    exact @intoStage _ _ _ (stageTop Y k N) _ F hf
  exact continuous_sigmaMk.comp (continuous_sigmaMk.comp h)

def suspend (X : BasedSpace.{u}) : BasedMap (suspension (space X)) (space (suspension X)) :=
  suspDesc ⟨_, continuous_family (Y := suspension X) (suspMk X) (continuous_suspMk X)
    (fun _ => suspMk_eq_point (.inr (.inr rfl)))⟩ (by
      rintro ⟨t,c⟩ (ht|ht|hc)
      · have e : suspMk X t = fun _ => (suspension X).point :=
          funext fun _ => suspMk_eq_point (.inl ht)
        change map (suspMk X t) (suspMk_eq_point (.inr (.inr rfl))) c = empty (suspension X)
        simp only [e]
        exact map_const (X := X) (Y := suspension X) c
      · have e : suspMk X t = fun _ => (suspension X).point :=
          funext fun _ => suspMk_eq_point (.inr (.inl ht))
        change map (suspMk X t) (suspMk_eq_point (.inr (.inr rfl))) c = empty (suspension X)
        simp only [e]
        exact map_const (X := X) (Y := suspension X) c
      · change c = empty X at hc
        subst c
        exact map_empty (suspMk X t) (suspMk_eq_point (.inr (.inr rfl))))

theorem assembly : PowerSpec.assembly.{u} :=
  fun X => ⟨adjoint (suspend X), fun _ _ => rfl⟩

theorem assembly_unique {f g : Assembly X} (hf : IsAssembly f) (hg : IsAssembly g) : f = g := by
  apply BasedMap.ext
  intro c
  obtain ⟨a,rfl⟩ := Quotient.exists_rep (show Config X from c)
  exact loop_ext fun t => (hf a t).trans (hg a t).symm

def functorMap (f : BasedMap X Y) : BasedMap (space X) (space Y) where
  hom := ⟨map f f.point_eq, (continuous_family (K := I) (fun _ => f)
    (f.hom.continuous.comp continuous_snd) (fun _ => f.point_eq)).comp
      ((continuous_const (y := (0 : I))).prodMk continuous_id)⟩
  point_eq := map_empty _ f.point_eq

theorem at_map (f : BasedMap X Y) (c : Config X) (y : Y) :
    atLabel (map f f.point_eq c) y =
      ⨆ x : X, ⨆ (_ : f x = y ∧ y ≠ Y.point), atLabel c x := by
  induction c using Quotient.inductionOn with
  | _ a => exact fiber_relabel f f.point_eq a y

theorem at_injective : Function.Injective (@atLabel X) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact fun h => Quotient.sound h

theorem at_point (c : Config X) : atLabel c X.point = ⊥ := by
  induction c using Quotient.inductionOn with
  | _ a =>
    change fiber a X.point = ⊥
    simp [fiber]

theorem functor_id (c : Config X) : map (BasedMap.id X) (BasedMap.id X).point_eq c = c := by
  induction c using Quotient.inductionOn with
  | _ a => rfl

theorem functor_comp {Z : BasedSpace.{u}} (g : BasedMap Y Z) (f : BasedMap X Y) (c : Config X) :
    functorMap (g.comp f) c = functorMap g (functorMap f c) := by
  induction c using Quotient.inductionOn with
  | _ a => rfl

variable {J : Type u} (D : J → BasedSpace.{u})
open Classical in
def branch (i j : J) : BasedMap (D j) (D i) :=
  if h : j = i then h ▸ BasedMap.id (D j) else BasedMap.const _ _

def collapse (i : J) : BasedMap (wedgeSpace D) (D i) := by
  let g : PUnit ⊕ (Σ j, D j) → D i :=
    Sum.elim (fun _ => (D i).point) (fun p => branch D i p.1 p.2)
  refine ⟨⟨Quot.lift g ?_, ?_⟩,rfl⟩
  · rintro _ _ ⟨j,rfl,rfl⟩
    exact (branch D i j).point_eq
  · apply continuous_quot_lift
    exact continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun j =>
      (branch D i j).hom.continuous⟩

theorem collapse_inc (i : J) (x : D i) : collapse D i (wedgeInclusion D i x) = x := by
  change branch D i i x = x
  simp [branch, BasedMap.id]

theorem collapse_unique (i : J) (x : D i) (hx : x ≠ (D i).point)
    (w : wedgeSpace D) (h : collapse D i w = x) : w = wedgeInclusion D i x := by
  obtain ⟨a,rfl⟩ := Quot.exists_rep (show Quot (wedgeRel D) from w)
  rcases a with _ | ⟨j,y⟩
  · exact (hx h.symm).elim
  · by_cases hj : j = i
    · subst j
      change collapse D i (wedgeInclusion D i y) = x at h
      rw [collapse_inc] at h
      subst y
      rfl
    · change branch D i j y = x at h
      rw [branch, dite_eq_right hj] at h
      exact (hx h.symm).elim

def restrict : C(Config (wedgeSpace D), ∀ j, Config (D j)) :=
  ⟨fun c j => functorMap (collapse D j) c,
    continuous_pi fun j => (functorMap (collapse D j)).hom.continuous⟩

theorem restrict_label (c : Config (wedgeSpace D)) (j : J) (x : D j) (hx : x ≠ (D j).point) :
    atLabel (restrict D c j) x = atLabel c (wedgeInclusion D j x) := by
  change atLabel (map (collapse D j) (collapse D j).point_eq c) x = _
  rw [at_map]
  refine le_antisymm (iSup_le fun w => iSup_le fun h => ?_) ?_
  · rw [collapse_unique D j x hx w h.1]
  · exact le_iSup₂_of_le (wedgeInclusion D j x) ⟨collapse_inc D j x,hx⟩ le_rfl

theorem joined_empty [PathConnectedSpace X] (c : Config X) : Joined c (empty X) := by
  obtain ⟨⟨k,N,a⟩,rfl⟩ := Quotient.exists_rep c
  let p := (PathConnectedSpace.joined a.label (fun _ => X.point)).somePath
  let F : I → Stage X k N := fun t => ⟨p t,a.frame⟩
  have hF : Continuous F := by
    apply @intoStage _ _ _ (stageTop X k N)
    exact continuous_induced_rng.mpr (p.continuous.prodMk continuous_const)
  refine ⟨⟨⟨fun t => proj X ⟨k,N,F t⟩,continuous_quotient_mk'.comp
    (continuous_sigmaMk.comp (continuous_sigmaMk.comp hF))⟩,?_,?_⟩⟩
  · change proj X ⟨k,N,p 0,a.frame⟩ = _
    rw [p.source]
    rfl
  · change proj X ⟨k,N,p 1,a.frame⟩ = _
    rw [p.target]
    exact map_const (X := X) (Y := X) (proj X ⟨k,N,a⟩)

theorem connected_config [PathConnectedSpace X] : PathConnectedSpace (Config X) :=
  ⟨⟨empty X⟩, fun a b => (joined_empty a).trans (joined_empty b).symm⟩

theorem connected_positive (n : ℕ) : PathConnectedSpace (Config (sphere (n+1))) := by
  let B := sphere n
  have h (c : suspension B) : Joined c (suspension B).point := by
    obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep
      (show Quot (collapseRel fun p : I × B => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = B.point) from c)
    have hc : Continuous fun u => suspMk B u x :=
      (continuous_suspMk B).comp (continuous_id.prodMk continuous_const)
    have jt : Joined t (0 : I) := ⟨⟨⟨fun s => t * unitInterval.symm s, by fun_prop⟩, by simp, by simp⟩⟩
    have hj := jt.map hc
    rw [suspMk_eq_point (Or.inl rfl)] at hj
    exact hj
  have : PathConnectedSpace (suspension B) :=
    ⟨⟨(suspension B).point⟩,fun a b => (h a).trans (h b).symm⟩
  exact connected_config (X := suspension B)

theorem restrict_injective : Function.Injective (restrict D) := by
  intro a b e
  apply at_injective
  funext w
  obtain ⟨p,rfl⟩ := Quot.exists_rep (show Quot (wedgeRel D) from w)
  rcases p with _ | ⟨i,x⟩
  · exact (at_point a).trans (at_point b).symm
  · change atLabel a (wedgeInclusion D i x) = atLabel b (wedgeInclusion D i x)
    by_cases hx : x = (D i).point
    · rw [hx, BasedMap.point_eq, at_point, at_point]
    · rw [← restrict_label D a i x hx, ← restrict_label D b i x hx, e]

theorem collapse_section (i : J) (c : Config (D i)) :
    restrict D (functorMap (wedgeInclusion D i) c) i = c := by
  have h : (collapse D i).comp (wedgeInclusion D i) = BasedMap.id (D i) :=
    BasedMap.ext (collapse_inc D i)
  change functorMap (collapse D i) (functorMap (wedgeInclusion D i) c) = c
  rw [← functor_comp, h]
  exact functor_id c

theorem special_subsingleton [Subsingleton J] :
    JointTopology.Homotopy.HPi.Spec.weakEquivalence (restrict D) := by
  suffices h : ∃ g : C((∀ j, Config (D j)),Config (wedgeSpace D)),
      Function.RightInverse g (restrict D) by
    obtain ⟨g,hg⟩ := h
    let e : Config (wedgeSpace D) ≃ₜ (∀ j, Config (D j)) :=
      { toFun := restrict D
        invFun := g
        left_inv := fun x => restrict_injective D (hg _)
        right_inv := hg
        continuous_toFun := (restrict D).continuous
        continuous_invFun := g.continuous }
    exact P202.Topology.homeomorph_weakHomotopyEquivalence e
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨ContinuousMap.const _ (empty _), fun _ => Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨i⟩ := h
    refine ⟨⟨fun a => functorMap (wedgeInclusion D i) (a i),
      (functorMap (wedgeInclusion D i)).hom.continuous.comp (continuous_apply i)⟩,?_⟩
    intro a
    funext j
    rw [Subsingleton.elim j i]
    exact collapse_section D i (a i)

section Completion
variable {A : Type*} [TopologicalSpace A]
abbrev Target := space (sphere 1)
abbrev LoopClass (A : Type*) [TopologicalSpace A] := Quotient (classes A L)
abbrev loopClass (a : C(A,L)) : LoopClass A := Quotient.mk _ a

def onClasses (f : Assembly (sphere 0)) : Quotient (classes A M) → LoopClass A :=
  Quotient.map (fun a => f.hom.comp a) fun _ _ h =>
    (ContinuousMap.Homotopic.refl f.hom).comp h

def concatenate (a b : C(A,L)) : C(A,L) :=
  ⟨fun x => (asPath (a x)).trans (asPath (b x)),
    Path.continuous_trans.comp (a.continuous.prodMk b.continuous)⟩

def reverse (a : C(A,L)) : C(A,L) :=
  ⟨fun x => (asPath (a x)).symm,Path.continuous_symm.comp a.continuous⟩

def plus : LoopClass A → LoopClass A → LoopClass A :=
  Quotient.map₂ concatenate (by
    rintro a c ⟨h⟩ b d ⟨k⟩
    exact ⟨⟨concatenate h.toContinuousMap k.toContinuousMap,fun x => by
      exact congrArg₂ (fun u v : L => (asPath u).trans (asPath v)) (h.map_zero_left x)
        (k.map_zero_left x), fun x => congrArg₂ (fun u v : L => (asPath u).trans (asPath v))
          (h.map_one_left x) (k.map_one_left x)⟩⟩)

def minus : LoopClass A → LoopClass A :=
  Quotient.map reverse (by
    rintro a b ⟨h⟩
    exact ⟨⟨reverse h.toContinuousMap,fun x => by
      exact congrArg (fun u : L => (asPath u).symm) (h.map_zero_left x),
      fun x => congrArg (fun u : L => (asPath u).symm) (h.map_one_left x)⟩⟩)

abbrev baseMap (A : Type*) [TopologicalSpace A] : C(A,Target) :=
  ContinuousMap.const A Target.point

def familyPath (a : C(A,L)) : Path (baseMap A) (baseMap A) where
  toContinuousMap := (show C(I × A,Target) from
    ⟨fun p => asPath (a p.2) p.1,(show Continuous (fun q : Path Target.point Target.point × I => q.1 q.2) from continuous_eval).comp
      ((a.continuous.comp continuous_snd).prodMk continuous_fst)⟩).curry
  source' := ContinuousMap.ext fun x => (asPath (a x)).source
  target' := ContinuousMap.ext fun x => (asPath (a x)).target

theorem familyPath_add (a b : C(A,L)) :
    familyPath (concatenate a b) = (familyPath a).trans (familyPath b) := by
  apply Path.ext
  funext t
  apply ContinuousMap.ext
  intro x
  change ((asPath (a x)).trans (asPath (b x))) t = ((familyPath a).trans (familyPath b)) t x
  rw [Path.trans_apply,Path.trans_apply]
  split <;> rfl

theorem loopClass_eq [LocallyCompactSpace A] {a b : C(A,L)}
    (h : (familyPath a).Homotopic (familyPath b)) : loopClass a = loopClass b := by
  obtain ⟨H⟩ := h
  let g : C((I × A) × I,Target) := ⟨fun p => H (p.1.1,p.2) p.1.2,
    continuous_eval.comp ((H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))⟩
  apply Quotient.sound
  refine ⟨⟨⟨fun p => (⟨g.curry p,?_,?_⟩ : Path Target.point Target.point),
    continuous_induced_rng.mpr g.curry.continuous⟩,?_,?_⟩⟩
  · exact congrArg (fun f : C(A,Target) => f p.2) (H.source p.1)
  · exact congrArg (fun f : C(A,Target) => f p.2) (H.target p.1)
  · intro x
    exact loop_ext fun t => congrArg (fun f : C(A,Target) => f x) (H.map_zero_left t)
  · intro x
    exact loop_ext fun t => congrArg (fun f : C(A,Target) => f x) (H.map_one_left t)

local instance : Zero (LoopClass A) := ⟨loopClass (ContinuousMap.const A L.point)⟩
local instance : Add (LoopClass A) := ⟨plus⟩
local instance : Neg (LoopClass A) := ⟨minus⟩

@[instance_reducible] def loopGroup [LocallyCompactSpace A] : AddGroup (LoopClass A) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    apply loopClass_eq (a := concatenate (concatenate a b) c) (b := concatenate a (concatenate b c))
    simp only [familyPath_add]
    exact Path.Homotopic.trans_assoc _ _ _
  zero_add := by
    rintro ⟨a⟩
    apply loopClass_eq (a := concatenate (ContinuousMap.const A L.point) a) (b := a)
    rw [familyPath_add]
    exact Path.Homotopic.refl_trans _
  add_zero := by
    rintro ⟨a⟩
    apply loopClass_eq (a := concatenate a (ContinuousMap.const A L.point)) (b := a)
    rw [familyPath_add]
    exact Path.Homotopic.trans_refl _
  neg_add_cancel := by
    rintro ⟨a⟩
    apply loopClass_eq (a := concatenate (reverse a) a) (b := ContinuousMap.const A L.point)
    rw [familyPath_add]
    exact Path.Homotopic.symm_trans _

theorem commutative_of_differences {B G : Type*} [AddCommMonoid B] [AddGroup G]
    (f : B →+ G) (gen : ∀ y, ∃ a b, y = f a - f b) : ∀ x y : G, x + y = y + x := by
  have hc (a b : B) : AddCommute (f a) (f b) := by
    change f a + f b = f b + f a
    rw [← map_add,add_comm,map_add]
  intro x y
  obtain ⟨a,b,rfl⟩ := gen x
  obtain ⟨c,d,rfl⟩ := gen y
  simp only [sub_eq_add_neg]
  exact ((hc a c).add_right (hc a d).neg_right).add_left
    ((hc b c).add_right (hc b d).neg_right).neg_left

open P202.Cellular
theorem compact_test (A : Type*) [TopologicalSpace A] [CWStructure A]
    [Finite (Σ n, Cell A n)] : CompactSpace A := by
  have h : (⋃ d : Σ n, Cell A n, closedCell A d.1 d.2) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ n, ⋃ c : Cell A n, openCell A n c := by
      rw [CWStructure.cover]
      trivial
    obtain ⟨n,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,t,rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨n,c⟩,interiorInclusion n t,rfl⟩
  constructor
  rw [← h]
  exact isCompact_iUnion fun d => isCompact_range (characteristic A d.1 d.2).continuous

abbrev SourceClass (A : Type*) [TopologicalSpace A] := Quotient (classes A M)

/-- Reduction to block addition on the source, additivity of assembly,
generation and the forward stabilization implication. -/
theorem completion_criterion (f : Assembly (sphere 0))
    (h : ∀ (A : Type u) [TopologicalSpace A] [CWStructure A] [Finite (Σ n, Cell A n)],
      ∃ _ : AddCommMonoid (SourceClass A),
        (∀ a b : C(A,M), ∃ c : C(A,M),
          (∀ x, atLabel (X := sphere 0) (c x) true =
            (atLabel (X := sphere 0) (a x) true).map (block 0) ⊔
            (atLabel (X := sphere 0) (b x) true).map (block 1)) ∧
          Quotient.mk (classes A M) c = Quotient.mk _ a + Quotient.mk _ b) ∧
        (∀ a b : SourceClass A, onClasses f (a + b) = plus (onClasses f a) (onClasses f b)) ∧
        (∀ y : LoopClass A, ∃ a b, plus y (onClasses f b) = onClasses f a) ∧
        ∀ a b : SourceClass A, onClasses f a = onClasses f b → ∃ c, a + c = b + c) :
    Completes.{u} f := by
  intro A t cw fin
  have : CompactSpace A := compact_test A
  let : AddGroup (LoopClass A) := loopGroup
  obtain ⟨m,hm,ha,hg,he⟩ := h A
  let := m
  let F : SourceClass A →+ LoopClass A :=
    { toFun := onClasses f
      map_add' := ha
      map_zero' := by
        apply add_right_cancel (b := onClasses f (0 : SourceClass A))
        rw [zero_add]
        exact (ha 0 0).symm.trans (congrArg (onClasses f) (zero_add _)) }
  have gen : ∀ y, ∃ a b, y = F a - F b := by
    intro y
    obtain ⟨a,b,e⟩ := hg y
    exact ⟨a,b,eq_sub_iff_add_eq.mpr e⟩
  let G : AddCommGroup (LoopClass A) :=
    { loopGroup with add_comm := commutative_of_differences F gen }
  refine ⟨m,G,hm,fun a b => ⟨concatenate a b,fun _ => rfl,rfl⟩,
    F,fun _ => rfl,gen,fun a b => ⟨he a b,?_⟩⟩
  rintro ⟨c,hc⟩
  apply add_right_cancel (b := F c)
  rw [← map_add, ← map_add, hc]

end Completion

section Coordinates
open scoped ComplexConjugate
abbrev Op := Vec →ₗ[ℂ] Vec
def dot (N : ℕ) (v w : Vec) := ∑ i ∈ Finset.range N, conj (v i) * w i
def Bdd (N : ℕ) (v : Vec) := ∀ i, N ≤ i → v i = 0

theorem dot_extend {m n : ℕ} (h : m ≤ n) {v w : Vec} (hv : Bdd m v) :
    dot n v w = dot m v w := by
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  simp [hv i (le_of_not_gt (mt Finset.mem_range.mpr hi))]

def co (t : I) : ℂ := (Real.cos (t.val * (Real.pi / 2)) : ℝ)
def si (t : I) : ℂ := (Real.sin (t.val * (Real.pi / 2)) : ℝ)
@[simp] theorem co_zero : co 0 = 1 := by simp [co]
@[simp] theorem si_zero : si 0 = 0 := by simp [si]
@[simp] theorem co_one : co 1 = 0 := by simp [co]
@[simp] theorem si_one : si 1 = 1 := by simp [si]
@[simp] theorem star_co (t) : conj (co t) = co t := Complex.conj_ofReal _
@[simp] theorem star_si (t) : conj (si t) = si t := Complex.conj_ofReal _
theorem unit_cs (t) : co t ^ 2 + si t ^ 2 = 1 := by
  unfold co si
  exact_mod_cast Real.cos_sq_add_sin_sq _
@[fun_prop] theorem cont_co : Continuous co := by unfold co; fun_prop
@[fun_prop] theorem cont_si : Continuous si := by unfold si; fun_prop

def rot (n : ℕ) (t : I) : Op where
  toFun v i := if i = n then co t * v n - si t * v (2*n+1)
    else if i = 2*n+1 then si t * v n + co t * v (2*n+1) else v i
  map_add' := by
    intro v w
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro a v
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

theorem dot_rot {n N : ℕ} (h : 2*n+1 < N) (t : I) (v w : Vec) :
    dot N (rot n t v) (rot n t w) = dot N v w := by
  let S := Finset.range N
  have hn : n ∈ S := Finset.mem_range.mpr (by omega)
  have hm : 2*n+1 ∈ S.erase n := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr h⟩
  unfold dot
  rw [← Finset.add_sum_erase _ _ hn, ← Finset.add_sum_erase _ (fun i => conj (v i) * w i) hn,
    ← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ (fun i => conj (v i) * w i) hm,
    ← add_assoc, ← add_assoc]
  congr 1
  · simp [rot,show 2*n+1 ≠ n by omega]
    linear_combination (conj (v n) * w n + conj (v (2*n+1)) * w (2*n+1)) * unit_cs t
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_erase.mp hi
    simp [rot,hi,(Finset.mem_erase.mp hj).1]

def move : ℕ → I → Op
  | 0, _ => LinearMap.id
  | n+1, t => (move n t).comp (rot n t)

theorem move_stable {m n : ℕ} (h : m ≤ n) {v : Vec} (hv : Bdd m v) (t : I) :
    move n t v = move m t v := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have e : rot n t v = v := by
      funext i
      by_cases e : i = n
      · subst i; simp [rot,hv n h,hv (2*n+1) (by omega)]
      by_cases d : i = 2*n+1
      · subst i; simp [rot,hv n h,hv (2*n+1) (by omega)]
      simp [rot,e,d]
    rw [move,LinearMap.comp_apply,e,ih]

theorem move_dot {n N : ℕ} (h : 2*n ≤ N) (t : I) (v w : Vec) :
    dot N (move n t v) (move n t w) = dot N v w := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    rw [move,LinearMap.comp_apply,LinearMap.comp_apply,ih (by omega),dot_rot (by omega)]

theorem move_tail {n i : ℕ} (h : 2*n ≤ i) (t : I) (v : Vec) : move n t v i = v i := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [move,LinearMap.comp_apply,ih (by omega)]
    simp [rot,show i ≠ n by omega,show i ≠ 2*n+1 by omega]

theorem move_zero (n : ℕ) (v : Vec) : move n 0 v = v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [move,LinearMap.comp_apply,ih]
    funext i
    simp [rot]
    split_ifs <;> subst_vars <;> rfl

theorem move_one_aux (n : ℕ) (v : Vec) (hv : ∀ j, n ≤ j → j < 2*n → v j = 0)
    (i : ℕ) (hi : i < 2*n) : move n 1 v i = block 1 v i := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rw [move,LinearMap.comp_apply]
    have h : v (2*n+1) = 0 := hv _ (by omega) (by omega)
    by_cases e : i < 2*n
    · have h' : ∀ j, n ≤ j → j < 2*n → rot n 1 v j = 0 := by
        intro j hj hj'
        by_cases eq : j = n
        · simp [eq,rot,h]
        simp [rot,eq,show j ≠ 2*n+1 by omega,hv j (by omega) (by omega)]
      rw [ih _ h' e]
      simp [block,rot,show i / 2 ≠ n by omega,show i / 2 ≠ 2*n+1 by omega]
    rw [move_tail (by omega)]
    rcases (show i = 2*n ∨ i = 2*n+1 by omega) with rfl|rfl
    · by_cases z : n = 0
      · subst n; simp [rot,block,h]
      simp [rot,block,show 2*n ≠ n by omega,hv (2*n) (by omega) (by omega)]
    · simp [rot,block,show 2*n+1 ≠ n by omega,show (2*n+1)/2 = n by omega,
        show (2*n+1)%2 = 1 by omega]

theorem move_one {n : ℕ} (v : Vec) (hv : Bdd n v) : move n 1 v = block 1 v := by
  funext i
  by_cases hi : i < 2*n
  · exact move_one_aux n v (fun j h _ => hv j h) i hi
  rw [move_tail (by omega),hv i (by omega)]
  simp [block,hv (i/2) (by omega)]

theorem move_cont (n : ℕ) : Continuous (fun p : I × Vec => move n p.1 p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have h : Continuous fun p : I × Vec => rot n p.1 p.2 := by
      apply continuous_pi
      intro i
      simp only [rot,LinearMap.coe_mk,AddHom.coe_mk]
      split_ifs <;> fun_prop
    exact ih.comp (continuous_fst.prodMk h)

theorem frame_vec_cont {k n : ℕ} (i : Fin k) :
    Continuous (fun a : Stage X k n => a.frame.vec i) := by
  have ht : Continuous (fun a : Stage X k n => (a.label,a.frame)) :=
    @Continuous.comp _ _ _ _ (stageTop X k n) _ _ _ continuous_induced_dom
      (@continuous_from_kification_id _ (stageTop X k n))
  exact (continuous_apply i).comp (continuous_induced_dom.comp ht.snd)

theorem label_cont {k n : ℕ} : Continuous (fun a : Stage X k n => a.label) :=
  (@Continuous.comp _ _ _ _ (stageTop X k n) _ _ _ continuous_induced_dom
      (@continuous_from_kification_id _ (stageTop X k n))).fst

instance stageCG {k n : ℕ} : UCompactlyGeneratedSpace.{u} (Stage X k n) :=
  @compactlyGenerated_kification.{u} _ (stageTop X k n)

instance rawCG : UCompactlyGeneratedSpace.{u} (Raw X) := by unfold Raw; infer_instance

theorem stage_cont {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {k n : ℕ} (F : A → Stage X k n) (hl : Continuous fun a => (F a).label)
    (hv : ∀ i, Continuous fun a => (F a).frame.vec i) : Continuous F :=
  @intoStage _ _ _ (stageTop X k n) _ F (continuous_induced_rng.mpr
    (hl.prodMk (continuous_induced_rng.mpr (continuous_pi hv))))

structure Motion where
  size : ℕ → ℕ
  act : ℕ → I → Op
  cont : ∀ n, Continuous fun p : I × Vec => act n p.1 p.2
  stable : ∀ {m n}, m ≤ n → ∀ {v}, Bdd m v → ∀ t, act n t v = act m t v
  bound : ∀ n t v, Bdd n v → Bdd (size n) (act n t v)
  iso : ∀ n t v w, Bdd n v → Bdd n w → dot (size n) (act n t v) (act n t w) = dot n v w

def shift : Motion where
  size n := 2*n
  act := move
  cont := move_cont
  stable := by intros m n h v hv t; exact move_stable h hv t
  bound := fun _ _ _ hv i hi => (move_tail hi _ _).trans (hv _ (by omega))
  iso := fun _ _ _ _ hv _ => (move_dot le_rfl _ _ _).trans (dot_extend (by omega) hv)

namespace Motion
variable (H : Motion)
def raw (t : I) (a : Raw X) : Raw X :=
  ⟨a.1, H.size a.2.1, a.2.2.label, fun i => H.act a.2.1 t (a.2.2.frame.vec i),
    fun i => H.bound _ _ _ (a.2.2.frame.bound i),
    fun i j => (H.iso _ _ _ _ (a.2.2.frame.bound i) (a.2.2.frame.bound j)).trans
      (a.2.2.frame.orth i j)⟩

theorem fiber_raw (t : I) (a : Raw X) (x : X) {N} (h : a.2.1 ≤ N) :
    fiber (H.raw t a) x = (fiber a x).map (H.act N t) := by
  unfold fiber
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i,hx,hi,rfl⟩
    exact ⟨_,⟨i,hx,hi,rfl⟩,H.stable h (a.2.2.frame.bound i) t⟩
  · rintro ⟨_,⟨i,hx,hi,rfl⟩,rfl⟩
    exact ⟨i,hx,hi,(H.stable h (a.2.2.frame.bound i) t).symm⟩

def run (t : I) : Config X → Config X :=
  Quotient.lift (fun a => proj X (H.raw t a)) (by
    intro a b e
    apply Quotient.sound
    change fiber _ = fiber _
    funext x
    rw [H.fiber_raw t a x (le_max_left _ b.2.1),H.fiber_raw t b x (le_max_right a.2.1 _),
      show fiber a = fiber b from e])

theorem at_run {t : I} {F : Op} (h : ∀ n v, Bdd n v → H.act n t v = F v)
    (c : Config X) (x : X) : atLabel (H.run t c) x = (atLabel c x).map F := by
  induction c using Quotient.inductionOn with
  | _ a =>
    change fiber (H.raw t a) x = (fiber a x).map F
    unfold fiber
    rw [Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨i,hx,hi,rfl⟩
      exact ⟨_,⟨i,hx,hi,rfl⟩,(h _ _ (a.2.2.frame.bound i)).symm⟩
    · rintro ⟨_,⟨i,hx,hi,rfl⟩,rfl⟩
      exact ⟨i,hx,hi,h _ _ (a.2.2.frame.bound i)⟩

theorem continuous_run : Continuous fun p : I × Config X => H.run p.1 p.2 := by
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X))).continuous_lift_prod_right
  suffices h : Continuous (fun p : I × Raw X => H.raw p.1 p.2) from
    continuous_quotient_mk'.comp h
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro k
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro n
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  have : UCompactlyGeneratedSpace.{u} (I × Stage X k n) := compactlyGenerated_interval_prod
  let F : I × Stage X k n → Stage X k (H.size n) := fun p => (H.raw p.1 (X := X) ⟨k,n,p.2⟩).2.2
  have h : Continuous F :=
    stage_cont F (show Continuous (fun p : I × Stage X k n => p.2.label) from label_cont.comp continuous_snd) fun i =>
      (H.cont n).comp (continuous_fst.prodMk ((frame_vec_cont i).comp continuous_snd))
  exact continuous_sigmaMk.comp (continuous_sigmaMk.comp h)

end Motion

theorem shift_zero (c : Config X) : shift.run 0 c = c := by
  apply at_injective
  funext x
  rw [shift.at_run (F := LinearMap.id) (fun n v _ => move_zero n v),Submodule.map_id]

theorem shift_one (c : Config X) (x : X) :
    atLabel (shift.run 1 c) x = (atLabel c x).map (block 1) :=
  shift.at_run (fun _ => move_one) c x

theorem block_bdd {n : ℕ} {v : Vec} (hv : Bdd n v) (b : ℕ) : Bdd (2*n) (block b v) := by
  intro i hi
  simp [block,hv (i/2) (by omega)]

theorem dot_pair (N : ℕ) (v w : Vec) :
    dot (2*N) v w = ∑ i ∈ Finset.range N,
      (conj (v (2*i)) * w (2*i) + conj (v (2*i+1)) * w (2*i+1)) := by
  unfold dot
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ,add_assoc]

@[simp] theorem block_e (b i : ℕ) (v : Vec) : block b v (2*i) = if 0 = b then v i else 0 := by
  simp [block]
@[simp] theorem block_o (b i : ℕ) (v : Vec) : block b v (2*i+1) = if 1 = b then v i else 0 := by
  simp [block,show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega]

theorem block_cont (b : ℕ) : Continuous (block b) := by
  apply continuous_pi
  intro i
  simp only [block,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> fun_prop

def mix (t : I) : Op := co t • block 0 + si t • block 1

def turn : Motion where
  size n := 2*n
  act _ := mix
  cont _ := by
    have := block_cont 0
    have := block_cont 1
    simp only [mix,LinearMap.add_apply,LinearMap.smul_apply]
    exact (cont_co.comp continuous_fst |>.smul ((block_cont 0).comp continuous_snd)).add
      ((cont_si.comp continuous_fst).smul ((block_cont 1).comp continuous_snd))
  stable := by intros; rfl
  bound := by
    intro n t v hv i hi
    simp [mix,block_bdd hv 0 i hi,block_bdd hv 1 i hi]
  iso := by
    intro n t v w _ _
    rw [dot_pair]
    apply Finset.sum_congr rfl
    intro i _
    simp [mix]
    linear_combination (conj (v i) * w i) * unit_cs t

theorem turn_one (c : Config X) : turn.run 1 c = shift.run 1 c := by
  apply at_injective
  funext x
  rw [shift_one,turn.at_run (F := block 1) (by intros; simp [turn,mix])]

theorem turn_zero (c : Config X) (x : X) :
    atLabel (turn.run 0 c) x = (atLabel c x).map (block 0) :=
  turn.at_run (by intros; simp [turn,mix]) c x

def append {k l : ℕ} {T : Type*} (a : Fin k → T) (b : Fin l → T) (i : Fin (k+l)) :=
  Sum.elim a b (finSumFinEquiv.symm i)

def combine {k l m n : ℕ} (a : Stage X k m) (b : Stage X l n) :
    Stage X (k+l) (2*max m n) where
  label := append a.label b.label
  frame := {
    vec := append (block 0 ∘ a.frame.vec) (block 1 ∘ b.frame.vec)
    bound := by
      intro i
      unfold append
      cases finSumFinEquiv.symm i with
      | inl j =>
        exact block_bdd (n := max m n) (v := a.frame.vec j)
          (fun i h => a.frame.bound j i (le_trans (le_max_left _ _) h)) 0
      | inr j =>
        exact block_bdd (n := max m n) (v := b.frame.vec j)
          (fun i h => b.frame.bound j i (le_trans (le_max_right _ _) h)) 1
    orth := by
      intro i j
      change dot (2*max m n) _ _ = _
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          rw [dot_pair]
          simpa [append,dot] using
            (dot_extend (w := a.frame.vec j) (le_max_left m n) (a.frame.bound i)).trans
              (a.frame.orth i j)
        | inr j => simp [dot_pair,append,show Fin.castAdd l i ≠ Fin.natAdd k j by intro e; have he := congrArg Fin.val e; simp at he; omega]
      | inr i =>
        cases j with
        | inl j => simp [dot_pair,append,show Fin.natAdd k i ≠ Fin.castAdd l j by intro e; have he := congrArg Fin.val e; simp at he; omega]
        | inr j =>
          rw [dot_pair]
          simpa [append,dot] using
            (dot_extend (w := b.frame.vec j) (le_max_right m n) (b.frame.bound i)).trans
              (b.frame.orth i j) }

def sumRaw (a b : Raw X) : Raw X :=
  ⟨_,_,combine a.2.2 b.2.2⟩

theorem sum_fiber (a b : Raw X) (x : X) :
    fiber (sumRaw a b) x = (fiber a x).map (block 0) ⊔ (fiber b x).map (block 1) := by
  unfold fiber
  rw [Submodule.map_span,Submodule.map_span,← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨i,hx,hi,rfl⟩
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j =>
      simp only [sumRaw,combine,append,Equiv.symm_apply_apply,Sum.elim_inl] at hi ⊢
      exact Or.inl ⟨_,⟨j,hx,hi,rfl⟩,rfl⟩
    | inr j =>
      simp only [sumRaw,combine,append,Equiv.symm_apply_apply,Sum.elim_inr] at hi ⊢
      exact Or.inr ⟨_,⟨j,hx,hi,rfl⟩,rfl⟩
  · rintro (⟨_,⟨j,hx,hi,rfl⟩,rfl⟩|⟨_,⟨j,hx,hi,rfl⟩,rfl⟩)
    · exact ⟨finSumFinEquiv (.inl j),hx,by simp [sumRaw,combine,append,hi],
        by simp [sumRaw,combine,append]⟩
    · exact ⟨finSumFinEquiv (.inr j),hx,by simp [sumRaw,combine,append,hi],
        by simp [sumRaw,combine,append]⟩

def unionBlocks : Config X → Config X → Config X :=
  Quotient.lift₂ (fun a b => proj X (sumRaw a b)) (by
    intro a b c d ha hb
    apply Quotient.sound
    change fiber _ = fiber _
    funext x
    rw [sum_fiber,sum_fiber,show fiber a = fiber c from ha, show fiber b = fiber d from hb])

theorem at_union (a b : Config X) (x : X) :
    atLabel (unionBlocks a b) x = (atLabel a x).map (block 0) ⊔ (atLabel b x).map (block 1) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact sum_fiber a b x

theorem combine_cont {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {k l m n} {a : A → Stage X k m} {b : A → Stage X l n}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun p => combine (a p) (b p) := by
  apply stage_cont
  · apply continuous_pi
    intro i
    simp only [combine,append]
    cases finSumFinEquiv.symm i with
    | inl j => exact (continuous_apply j).comp (label_cont.comp ha)
    | inr j => exact (continuous_apply j).comp (label_cont.comp hb)
  · intro i
    simp only [combine,append]
    cases finSumFinEquiv.symm i with
    | inl j => exact (block_cont 0).comp ((frame_vec_cont j).comp ha)
    | inr j => exact (block_cont 1).comp ((frame_vec_cont j).comp hb)

open private continuous_kprod_lift_left continuous_kprod_lift_right
  compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem raw_param {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : Raw X × A → B)
    (h : ∀ k n, Continuous fun p : Stage X k n × A => g (⟨k,n,p.1⟩,p.2)) :
    Continuous g := by
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro k
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  exact continuous_sigma (h k)

theorem union_kcont :
    Continuous[compactlyGenerated.{u} (Config X × Config X),inferInstance]
      (fun p : Config X × Config X => unionBlocks p.1 p.2) := by
  apply continuous_kprod_lift_left (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X)))
  apply continuous_kprod_lift_right (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X)))
  apply continuous_from_compactlyGenerated
  intro K g
  suffices h : Continuous (fun p : Raw X × K => proj X (sumRaw p.1 (g p.2).2)) from
    h.comp ((continuous_fst.comp g.continuous).prodMk continuous_id)
  apply raw_param
  intro k m
  have : UCompactlyGeneratedSpace.{u} (Stage X k m × K) := compactlyGenerated_prod_compact K
  apply continuous_from_uCompactlyGeneratedSpace
  intro P a
  suffices h : Continuous (fun p : Raw X × P => proj X (sumRaw ⟨k,m,(a p.2).1⟩ p.1)) from
    h.comp ((continuous_snd.comp (g.continuous.comp (continuous_snd.comp a.continuous))).prodMk
      continuous_id)
  apply raw_param
  intro l n
  have : UCompactlyGeneratedSpace.{u} (Stage X l n × P) := compactlyGenerated_prod_compact P
  have hc := combine_cont (continuous_fst.comp (a.continuous.comp
    (continuous_snd (X := Stage X l n)))) (continuous_fst (Y := P) (X := Stage X l n))
  have hr : Continuous (fun p : Stage X l n × P => (⟨k+l,2*max m n,combine (a p.2).1 p.1⟩ : Raw X)) :=
    continuous_sigmaMk.comp (continuous_sigmaMk.comp hc)
  exact continuous_quotient_mk'.comp hr

theorem union_cont {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {a b : A → Config X} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => unionBlocks (a p) (b p) :=
  @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (Config X × Config X)) _ _ _
    union_kcont (intoStage _ (ha.prodMk hb))

theorem at_empty (x : X) : atLabel (empty X) x = ⊥ := by
  change fiber _ _ = _
  simp [fiber]

theorem union_empty (c : Config X) : unionBlocks c (empty X) = turn.run 0 c := by
  apply at_injective
  funext x
  rw [at_union,turn_zero,at_empty,Submodule.map_bot,sup_bot_eq]

theorem empty_union (c : Config X) : unionBlocks (empty X) c = shift.run 1 c := by
  apply at_injective
  funext x
  rw [at_union,shift_one,at_empty,Submodule.map_bot,bot_sup_eq]

theorem move_hom (H : Motion) {A : Type*} [TopologicalSpace A] (a b d : C(A,Config X))
    (ha : ∀ x, H.run 0 (d x) = a x) (hb : ∀ x, H.run 1 (d x) = b x) : a.Homotopic b :=
  ⟨⟨⟨fun p => H.run p.1 (d p.2),H.continuous_run.comp
    (continuous_fst.prodMk (d.continuous.comp continuous_snd))⟩,ha,hb⟩⟩

def part (b : ℕ) : Op where
  toFun v i := v (2*i+b)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def inter (v w : Vec) : Vec := block 0 v + block 1 w

@[simp] theorem part_inter_zero (v w) : part 0 (inter v w) = v := by
  funext i
  simp [part,inter]
@[simp] theorem part_inter_one (v w) : part 1 (inter v w) = w := by
  funext i
  simp [part,inter]

theorem dot_split (n : ℕ) (v w) :
    dot (2*n) v w = dot n (part 0 v) (part 0 w) + dot n (part 1 v) (part 1 w) := by
  rw [dot_pair,Finset.sum_add_distrib]
  rfl

theorem dot_inter (n : ℕ) (v w x y) :
    dot (2*n) (inter v w) (inter x y) = dot n v x + dot n w y := by
  simp [dot_split]

theorem part_bdd {n} {v} (hv : Bdd n v) (b) : Bdd n (part b v) :=
  fun i hi => hv _ (show n ≤ 2*i+b by omega)

theorem inter_bdd {n} {v w} (hv : Bdd n v) (hw : Bdd n w) : Bdd (2*n) (inter v w) := by
  intro i hi
  simp [inter,block_bdd hv 0 i hi,block_bdd hw 1 i hi]

theorem bdd_mono {n m} {v} (hv : Bdd n v) (h : n ≤ m) : Bdd m v :=
  fun i hi => hv i (h.trans hi)

def swapOp : Op := (block 0).comp (part 1) + (block 1).comp (part 0)

def assocOp : Op := (block 0).comp ((part 0).comp (part 0)) +
  (block 1).comp ((block 0).comp ((part 1).comp (part 0)) + (block 1).comp (part 1))

theorem swap_dot (n) (v w : Vec) (hv : Bdd n v) :
    dot (2*n) (swapOp v) (swapOp w) = dot n v w := by
  rw [← dot_extend (m := n) (n := 2*n) (by omega) hv,dot_split (v := v)]
  exact (dot_inter n (part 1 v) (part 0 v) (part 1 w) (part 0 w)).trans (add_comm _ _)

theorem assoc_dot (n) (v w : Vec) (hv : Bdd n v) :
    dot (2*(2*n)) (assocOp v) (assocOp w) = dot n v w := by
  change dot _ (inter _ (inter _ _)) (inter _ (inter _ _)) = _
  rw [dot_inter,dot_inter]
  simp only [LinearMap.comp_apply]
  rw [dot_extend (m := n) (by omega) (part_bdd (part_bdd hv 0) 0)]
  conv_rhs =>
    rw [← dot_extend (m := n) (n := 2*n) (by omega) hv,dot_split,
      ← dot_extend (m := n) (n := 2*n) (by omega) (part_bdd hv 0),dot_split]
  exact (add_assoc _ _ _).symm

theorem part_cont (b) : Continuous (part b) :=
  continuous_pi fun i => continuous_apply (2*i+b)

structure Reindex where
  op : Op
  size : ℕ → ℕ
  grows : ∀ n, n ≤ size n
  bound : ∀ n v, Bdd n v → Bdd (size n) (op v)
  iso : ∀ n v w, Bdd n v → dot (size n) (op v) (op w) = dot n v w
  cont : Continuous op

def exchange : Reindex where
  op := swapOp
  size n := 2*n
  grows := by intro; omega
  bound := fun _ _ h => inter_bdd (part_bdd h 1) (part_bdd h 0)
  iso := swap_dot
  cont := ((block_cont 0).comp (part_cont 1)).add ((block_cont 1).comp (part_cont 0))

def reassociate : Reindex where
  op := assocOp
  size n := 2*(2*n)
  grows := by intro; omega
  bound := by
    intro n v h
    exact inter_bdd (bdd_mono (part_bdd (part_bdd h 0) 0) (by omega))
      (inter_bdd (part_bdd (part_bdd h 0) 1) (part_bdd h 1))
  iso := assoc_dot
  cont := ((block_cont 0).comp ((part_cont 0).comp (part_cont 0))).add
    ((block_cont 1).comp (((block_cont 0).comp ((part_cont 1).comp (part_cont 0))).add
      ((block_cont 1).comp (part_cont 1))))

def Reindex.path (P : Reindex) : Motion where
  size n := 2*P.size n
  act _ t := co t • block 0 + si t • ((block 1).comp P.op)
  cont _ := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply]
    exact (cont_co.comp continuous_fst |>.smul ((block_cont 0).comp continuous_snd)).add
      ((cont_si.comp continuous_fst).smul ((block_cont 1).comp (P.cont.comp continuous_snd)))
  stable := by intros; rfl
  bound := by
    intro n t v hv i hi
    simp [block_bdd (bdd_mono hv (P.grows n)) 0 i hi,block_bdd (P.bound n v hv) 1 i hi]
  iso := by
    intro n t v w hv _
    rw [dot_pair]
    calc
      _ = co t ^ 2 * dot (P.size n) v w + si t ^ 2 * dot (P.size n) (P.op v) (P.op w) := by
        unfold dot
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp
        ring
      _ = _ := by rw [P.iso _ _ _ hv,dot_extend (P.grows n) hv,← add_mul,unit_cs,one_mul]

def motionMap (H : Motion) (t : I) {A : Type*} [TopologicalSpace A] (a : C(A,Config X)) : C(A,Config X) :=
  ⟨fun x => H.run t (a x),H.continuous_run.comp
    ((continuous_const (y := t)).prodMk a.continuous)⟩

abbrev shiftMap {A : Type*} [TopologicalSpace A] (a : C(A,Config X)) := motionMap shift 1 a
abbrev evenMap {A : Type*} [TopologicalSpace A] (a : C(A,Config X)) := motionMap turn 0 a

theorem shift_hom {A : Type*} [TopologicalSpace A] (a : C(A,Config X)) :
    a.Homotopic (shiftMap a) := move_hom shift _ _ a (fun _ => shift_zero _) (fun _ => rfl)

theorem even_hom {A : Type*} [TopologicalSpace A] (a : C(A,Config X)) :
    a.Homotopic (evenMap a) :=
  (shift_hom a).trans (move_hom turn (evenMap a) (shiftMap a) a
    (fun _ => rfl) (fun _ => turn_one _)).symm

theorem reindex_hom (P : Reindex) {A : Type*} [TopologicalSpace A] (a b : C(A,Config X))
    (h : ∀ x y, atLabel (b x) y = (atLabel (a x) y).map P.op) : a.Homotopic b := by
  refine (even_hom a).trans ((move_hom P.path _ (shiftMap b) a ?_ ?_).trans (shift_hom b).symm)
  · intro x
    apply at_injective
    funext y
    change _ = atLabel (turn.run 0 (a x)) y
    rw [turn_zero,P.path.at_run (F := block 0) (by intros; simp [Reindex.path])]
  · intro x
    apply at_injective
    funext y
    change _ = atLabel (shift.run 1 (b x)) y
    rw [shift_one,h,← Submodule.map_comp,P.path.at_run (F := (block 1).comp P.op)
      (by intros; simp [Reindex.path])]

@[simp] theorem part_even (b) (v : Vec) :
    part 0 (block b v) = if 0 = b then v else 0 := by
  funext i
  simp [part]
  split <;> rfl

@[simp] theorem part_odd (b) (v : Vec) :
    part 1 (block b v) = if 1 = b then v else 0 := by
  funext i
  simp [part]
  split <;> rfl

theorem swap_maps :
    swapOp.comp (block 0) = block 1 ∧ swapOp.comp (block 1) = block 0 := by
  constructor <;> apply LinearMap.ext <;> intro v <;> simp [swapOp]

theorem assoc_maps :
    assocOp.comp ((block 0).comp (block 0)) = block 0 ∧
    assocOp.comp ((block 0).comp (block 1)) = (block 1).comp (block 0) ∧
    assocOp.comp (block 1) = (block 1).comp (block 1) := by
  refine ⟨?_,?_,?_⟩ <;> apply LinearMap.ext <;> intro v <;> simp [assocOp]

variable {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
def blockMap (a b : C(A,Config X)) : C(A,Config X) :=
  ⟨fun p => unionBlocks (a p) (b p),union_cont a.continuous b.continuous⟩

theorem block_congr {a b c d : C(A,Config X)} (h : a.Homotopic c) (k : b.Homotopic d) :
    (blockMap a b).Homotopic (blockMap c d) := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := k
  have : UCompactlyGeneratedSpace.{u} (I × A) := compactlyGenerated_interval_prod
  exact ⟨⟨blockMap H.toContinuousMap K.toContinuousMap,
    fun x => congrArg₂ unionBlocks (H.map_zero_left x) (K.map_zero_left x),
    fun x => congrArg₂ unionBlocks (H.map_one_left x) (K.map_one_left x)⟩⟩

theorem block_comm (a b : C(A,Config X)) : (blockMap a b).Homotopic (blockMap b a) := by
  apply reindex_hom exchange
  intro x y
  change atLabel (unionBlocks (b x) (a x)) y =
    (atLabel (unionBlocks (a x) (b x)) y).map swapOp
  rw [at_union,at_union,Submodule.map_sup,← Submodule.map_comp,← Submodule.map_comp,
    swap_maps.1,swap_maps.2,sup_comm]

theorem block_assoc (a b c : C(A,Config X)) :
    (blockMap (blockMap a b) c).Homotopic (blockMap a (blockMap b c)) := by
  apply reindex_hom reassociate
  intro x y
  change atLabel (unionBlocks (a x) (unionBlocks (b x) (c x))) y =
    (atLabel (unionBlocks (unionBlocks (a x) (b x)) (c x)) y).map assocOp
  simp only [at_union,Submodule.map_sup,← Submodule.map_comp,assoc_maps.1,assoc_maps.2.1,
    assoc_maps.2.2,sup_assoc]

end Coordinates

theorem map_union (f : BasedMap X Y) (a b : Config X) :
    map f f.point_eq (unionBlocks a b) = unionBlocks (map f f.point_eq a) (map f f.point_eq b) := by
  apply at_injective
  funext y
  simp only [at_map,at_union,Submodule.map_iSup,iSup_sup_eq]

theorem assembly_union (f : Assembly X) (hf : IsAssembly f) (a b : Config X) (t : I) :
    asPath (f (unionBlocks a b)) t = unionBlocks (X := suspension X)
      (asPath (f a) t) (asPath (f b) t) := by
  let g : BasedMap X (suspension X) := ⟨⟨suspMk X t,(continuous_suspMk X).comp
    (continuous_const.prodMk continuous_id)⟩,suspMk_eq_point (.inr (.inr rfl))⟩
  have h (c : Config X) : asPath (f c) t = map g g.point_eq c := by
    induction c using Quotient.inductionOn with
    | _ c => exact hf c t
  rw [h,h,h,map_union]

section Addition
open P202.Cellular
variable {A : Type*} [TopologicalSpace A]

theorem cwCG [CWStructure A] : UCompactlyGeneratedSpace.{0} A := by
  apply uCompactlyGeneratedSpace_of_isClosed
  intro s h
  exact (CWStructure.weak_topology s).mpr fun n c =>
    h (CompHaus.of (Disk n)) (characteristic A n c)

variable [UCompactlyGeneratedSpace.{0} A]
abbrev sourceClass (a : C(A,M)) : SourceClass A := Quotient.mk _ a

def blockPlus : SourceClass A → SourceClass A → SourceClass A :=
  Quotient.map₂ (blockMap (X := sphere 0)) fun _ _ h _ _ k => block_congr h k

local instance : Zero (SourceClass A) := ⟨sourceClass (ContinuousMap.const A M.point)⟩
local instance : Add (SourceClass A) := ⟨blockPlus⟩

theorem block_right (a : C(A,M)) :
    (blockMap (X := sphere 0) a (ContinuousMap.const A M.point)).Homotopic a := by
  have e : blockMap (X := sphere 0) a (ContinuousMap.const A M.point) =
      evenMap (X := sphere 0) a := ContinuousMap.ext fun x => union_empty _
  rw [e]
  exact (even_hom _).symm

theorem block_left (a : C(A,M)) :
    (blockMap (X := sphere 0) (ContinuousMap.const A M.point) a).Homotopic a :=
  (block_comm _ _).trans (block_right a)

@[instance_reducible] def sourceMonoid : AddCommMonoid (SourceClass A) where
  nsmul := nsmulRec
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound (block_assoc (X := sphere 0) a b c)
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound (block_comm (X := sphere 0) a b)
  zero_add := by
    rintro ⟨a⟩
    exact Quotient.sound (block_left a)
  add_zero := by
    rintro ⟨a⟩
    exact Quotient.sound (block_right a)

def loopBlocks (a b : C(A,L)) : C(A,L) := by
  have : UCompactlyGeneratedSpace.{0} (I × A) := compactlyGenerated_interval_prod
  have : UCompactlyGeneratedSpace.{0} (A × I) :=
    uCompactlyGeneratedSpace_of_coinduced (Homeomorph.prodComm I A).continuous
      (Homeomorph.prodComm I A).isQuotientMap.eq_coinduced
  let evalLoop (a : C(A,L)) : C(A × I,Config (sphere 1)) :=
    ⟨fun p => asPath (a p.1) p.2,(show Continuous (fun q : Path Target.point Target.point × I =>
      q.1 q.2) from continuous_eval).comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let F := blockMap (evalLoop a) (evalLoop b)
  have ee : unionBlocks (X := sphere 1) Target.point Target.point = Target.point := by
    apply at_injective
    funext x
    change atLabel (unionBlocks (empty _) (empty _)) x = atLabel (empty _) x
    rw [at_union,at_empty,Submodule.map_bot,bot_sup_eq,Submodule.map_bot]
  refine ⟨fun x => (⟨F.curry x,?_,?_⟩ : Path Target.point Target.point),
    continuous_induced_rng.mpr F.curry.continuous⟩
  · exact (congrArg₂ (unionBlocks (X := sphere 1)) (asPath (a x)).source
      (asPath (b x)).source).trans ee
  · exact (congrArg₂ (unionBlocks (X := sphere 1)) (asPath (a x)).target
      (asPath (b x)).target).trans ee

def loopOp : LoopClass A → LoopClass A → LoopClass A :=
  Quotient.map₂ loopBlocks (by
    rintro a c ⟨h⟩ b d ⟨k⟩
    have : UCompactlyGeneratedSpace.{0} (I × A) := compactlyGenerated_interval_prod
    refine ⟨⟨loopBlocks h.toContinuousMap k.toContinuousMap,?_,?_⟩⟩
    · intro x
      apply loop_ext
      intro t
      exact congrArg₂ (fun u v : L => unionBlocks (X := sphere 1) (asPath u t) (asPath v t))
        (h.map_zero_left x) (k.map_zero_left x)
    · intro x
      apply loop_ext
      intro t
      exact congrArg₂ (fun u v : L => unionBlocks (X := sphere 1) (asPath u t) (asPath v t))
        (h.map_one_left x) (k.map_one_left x))

theorem interchange (a b c d : LoopClass A) :
    loopOp (plus a b) (plus c d) = plus (loopOp a c) (loopOp b d) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  obtain ⟨c,rfl⟩ := Quotient.exists_rep c
  obtain ⟨d,rfl⟩ := Quotient.exists_rep d
  apply congrArg (loopClass (A := A)) (a₁ := loopBlocks (concatenate a b) (concatenate c d))
    (a₂ := concatenate (loopBlocks a c) (loopBlocks b d))
  apply ContinuousMap.ext
  intro x
  apply loop_ext
  intro t
  change unionBlocks (X := sphere 1) (((asPath (a x)).trans (asPath (b x))) t)
    (((asPath (c x)).trans (asPath (d x))) t) =
      ((asPath (loopBlocks a c x)).trans (asPath (loopBlocks b d x))) t
  rw [Path.trans_apply,Path.trans_apply,Path.trans_apply]
  split <;> rfl

theorem onClasses_blocks (f : Assembly (sphere 0)) (hf : IsAssembly f) (a b : SourceClass A) :
    onClasses f (a+b) = loopOp (onClasses f a) (onClasses f b) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  exact congrArg loopClass (show f.hom.comp (blockMap (X := sphere 0) a b) =
    loopBlocks (f.hom.comp a) (f.hom.comp b) from
    ContinuousMap.ext fun x => loop_ext fun t => assembly_union f hf (a x) (b x) t)

theorem assembly_add [LocallyCompactSpace A] (f : Assembly (sphere 0)) (hf : IsAssembly f)
    (a b : SourceClass A) : onClasses f (a+b) = plus (onClasses f a) (onClasses f b) := by
  let : AddCommMonoid (SourceClass A) := sourceMonoid
  let : AddGroup (LoopClass A) := loopGroup
  have h0 : onClasses f (0 : SourceClass A) = 0 :=
    congrArg loopClass (show f.hom.comp (ContinuousMap.const A M.point) =
      ContinuousMap.const A L.point from ContinuousMap.ext fun _ => f.point_eq)
  have h := interchange (onClasses f a) (onClasses f (0 : SourceClass A))
    (onClasses f (0 : SourceClass A)) (onClasses f b)
  rw [← onClasses_blocks f hf,← onClasses_blocks f hf,add_zero,zero_add,h0] at h
  change loopOp (onClasses f a + 0) (0 + onClasses f b) = _ at h
  rw [add_zero,zero_add,← onClasses_blocks f hf] at h
  exact h
end Addition

open P202.Cellular in
theorem completion_of_stabilization
    (f : Assembly (sphere 0)) (hf : IsAssembly f)
    (gen : ∀ (A : Type u) [TopologicalSpace A] [CWStructure A] [Finite (Σ n, Cell A n)]
      (y : LoopClass A), ∃ a b, plus y (onClasses f b) = onClasses f a)
    (stab : ∀ (A : Type u) [TopologicalSpace A] [CWStructure A] [Finite (Σ n, Cell A n)],
      letI := cwCG (A := A)
      ∀ a b : SourceClass A, onClasses f a = onClasses f b →
        ∃ c, blockPlus a c = blockPlus b c) : PowerSpec.completion.{u} := by
  refine ⟨f,hf,completion_criterion f ?_⟩
  intro A _ _ _
  have := cwCG (A := A)
  have := compact_test A
  exact ⟨sourceMonoid,fun a b => ⟨blockMap (X := sphere 0) a b,
    fun _ => at_union _ _ _,rfl⟩,assembly_add f hf,gen A,stab A⟩

section Split
open scoped ComplexConjugate Classical

def color (t : I) (b : Bool) : Op := if b then mix t else block 0

theorem color_dot (t : I) (b d : Bool) (n : ℕ) (v w : Vec) :
    dot (2*n) (color t b v) (color t d w) =
      (if b = d then 1 else co t) * dot n v w := by
  rw [dot_pair]
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases b <;> cases d <;> simp [color,mix]
  all_goals first | ring1 | linear_combination (conj (v i) * w i) * unit_cs t

def painted {k n : ℕ} (t : I) (s : Fin k → Bool) (a : Stage X k n) : Stage X k (2*n) where
  label := a.label
  frame := {
    vec := fun i => color t (s i) (a.frame.vec i)
    bound := by
      intro i
      cases s i
      · exact block_bdd (a.frame.bound i) 0
      · exact turn.bound _ t _ (a.frame.bound i)
    orth := by
      intro i j
      change dot (2*n) _ _ = _
      rw [color_dot,show dot n (a.frame.vec i) (a.frame.vec j) = _ from a.frame.orth i j]
      by_cases h : i = j <;> simp [h] }

def paintRaw (s : X → Bool) (t : I) (a : Raw X) : Raw X :=
  ⟨_,_,painted t (s ∘ a.2.2.label) a.2.2⟩

theorem painted_fiber {k n} (t : I) (s : Fin k → Bool) (a : Stage X k n) (x : X) (b : Bool)
    (hs : ∀ i, x ≠ X.point → a.label i = x → s i = b) :
    fiber (X := X) ⟨_,_,painted t s a⟩ x =
      (fiber (X := X) ⟨k,n,a⟩ x).map (color t b) := by
  unfold fiber
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i,hx,hi,rfl⟩
    exact ⟨_,⟨i,hx,hi,rfl⟩,by simp only [painted,hs i hx hi]⟩
  · rintro ⟨_,⟨i,hx,hi,rfl⟩,rfl⟩
    exact ⟨i,hx,hi,by simp only [painted,hs i hx hi]⟩

theorem paint_fiber (s : X → Bool) (t : I) (a : Raw X) (x : X) :
    fiber (paintRaw s t a) x = (fiber a x).map (color t (s x)) :=
  painted_fiber t _ a.2.2 x _ fun _ _ hi => congrArg s hi

def paint (s : X → Bool) (t : I) : Config X → Config X :=
  Quotient.lift (fun a => proj X (paintRaw s t a)) (by
    intro a b e
    apply Quotient.sound
    change fiber _ = fiber _
    funext x
    rw [paint_fiber,paint_fiber,show fiber a = fiber b from e])

theorem at_paint (s : X → Bool) (t : I) (c : Config X) (x : X) :
    atLabel (paint s t c) x = (atLabel c x).map (color t (s x)) := by
  induction c using Quotient.inductionOn with
  | _ a => exact paint_fiber s t a x

theorem painted_cont {k n} (s : Fin k → Bool) :
    Continuous (fun p : I × Stage X k n => proj X ⟨_,_,painted p.1 s p.2⟩) := by
  have : UCompactlyGeneratedSpace.{u} (I × Stage X k n) := compactlyGenerated_interval_prod
  have h : Continuous (fun p : I × Stage X k n => painted p.1 s p.2) := by
    apply stage_cont
    · exact (label_cont (X := X) (n := n)).comp continuous_snd
    intro i
    change Continuous fun p : I × Stage X k n => color p.1 (s i) (p.2.frame.vec i)
    unfold color
    cases s i
    · simp only [Bool.false_eq_true,ite_false]
      exact (block_cont 0).comp ((frame_vec_cont i).comp continuous_snd)
    · simp only [ite_true]
      have hm : Continuous fun p : I × Vec => mix p.1 p.2 := turn.cont 0
      have he := hm.comp ((continuous_fst (X := I) (Y := Stage X k n)).prodMk
        ((frame_vec_cont (X := X) (n := n) i).comp continuous_snd))
      exact he
  exact continuous_quotient_mk'.comp (continuous_sigmaMk.comp (continuous_sigmaMk.comp h))

theorem paint_cont (s : X → Bool)
    (hc : ∀ b, IsClosed {x : X | x = X.point ∨ s x = b}) :
    Continuous (fun p : I × Config X => paint s p.1 p.2) := by
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X))).continuous_lift_prod_right
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply raw_param
  intro k n
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  let U (b : Fin k → Bool) := {p : I × Stage X k n | ∀ i, p.2.label i = X.point ∨ s (p.2.label i) = b i}
  apply (locallyFinite_of_finite U).continuous
  · apply Set.eq_univ_of_forall
    intro p
    exact Set.mem_iUnion.mpr ⟨s ∘ p.2.label, fun _ => .inr rfl⟩
  · intro b
    unfold U
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => (hc (b i)).preimage
      (((continuous_apply i).comp label_cont).comp continuous_snd)
  · intro b
    apply (painted_cont (X := X) (n := n) b).continuousOn.congr
    intro p hp
    apply Quotient.sound
    change fiber (paintRaw s p.1 ⟨k,n,p.2⟩) = fiber (X := X) ⟨_,_,painted p.1 b p.2⟩
    funext x
    rw [paint_fiber,painted_fiber _ _ _ _ (s x)]
    intro i hx hi
    exact ((hp i).resolve_left (fun e => hx (hi.symm.trans e))).symm.trans (congrArg s hi)

def cfgMap (f : BasedMap X Y) : C(Config X,Config Y) := (functorMap f).hom

theorem split_hom (s : X → Bool) (hc : ∀ b, IsClosed {x : X | x = X.point ∨ s x = b})
    (p q : BasedMap X X)
    (hp : ∀ x, p x = if s x then X.point else x)
    (hq : ∀ x, q x = if s x then x else X.point) :
    (ContinuousMap.id (Config X)).Homotopic (blockMap (cfgMap p) (cfgMap q)) := by
  refine (even_hom _).trans ⟨⟨⟨_,paint_cont s hc⟩,?_,?_⟩⟩
  · intro c
    apply at_injective
    funext x
    change atLabel (paint s 0 c) x = atLabel (turn.run 0 c) x
    rw [at_paint,turn_zero]
    cases s x <;> simp [color,mix]
  intro c
  apply at_injective
  funext x
  by_cases hx : x = X.point
  · rw [hx,at_point,at_point]
  change atLabel (paint s 1 c) x =
    atLabel (unionBlocks (map p p.point_eq c) (map q q.point_eq c)) x
  rw [at_paint,at_union,at_map,at_map]
  have aux (r : BasedMap X X) (b : Bool)
      (hr : ∀ y, r y = if s y = b then y else X.point) :
      (⨆ y : X, ⨆ (_ : r y = x ∧ x ≠ X.point),atLabel c y) =
        if s x = b then atLabel c x else ⊥ := by
    apply le_antisymm
    · refine iSup_le fun y => iSup_le fun h => ?_
      have e := h.1
      rw [hr] at e
      split at e
      · subst y; simp_all only [ite_true,le_refl]
      · exact (hx e.symm).elim
    · split
      next e => exact le_iSup₂_of_le x ⟨by simp [hr,e],hx⟩ le_rfl
      exact bot_le
  rw [aux p false (by intro y; rw [hp]; cases s y <;> rfl),aux q true hq]
  cases s x <;> simp [color,mix]

end Split

section Wedge
open scoped Classical
abbrev W := wedgeSpace D
abbrev WC := Config (W D)

def keep (S : Set J) : BasedMap (W D) (W D) := by
  let g : PUnit ⊕ (Σ j, D j) → W D :=
    Sum.elim (fun _ => (W D).point) (fun p =>
      if p.1 ∈ S then wedgeInclusion D p.1 p.2 else (W D).point)
  refine ⟨⟨Quot.lift g ?_,?_⟩,rfl⟩
  · rintro _ _ ⟨j,rfl,rfl⟩
    simp [g,W]
  · apply continuous_quot_lift
    apply continuous_sum_dom.mpr
    refine ⟨continuous_const,continuous_sigma ?_⟩
    intro j
    change Continuous fun a : D j => if j ∈ S then wedgeInclusion D j a else (W D).point
    by_cases h : j ∈ S
    · simp only [ite_eq_left h]; exact (wedgeInclusion D j).hom.continuous
    simp only [ite_eq_right h]
    exact continuous_const

theorem keep_inc (S : Set J) (i : J) (x : D i) :
    keep D S (wedgeInclusion D i x) = if i ∈ S then wedgeInclusion D i x else (W D).point := rfl

theorem wedge_cases {P : W D → Prop} (hp : P (W D).point)
    (hi : ∀ j x, P (wedgeInclusion D j x)) (x : W D) : P x := by
  obtain ⟨a,rfl⟩ := Quot.exists_rep (show Quot (wedgeRel D) from x)
  rcases a with _|⟨j,y⟩
  · exact hp
  exact hi j y

theorem keep_comp (S T : Set J) : (keep D S).comp (keep D T) = keep D (S ∩ T) := by
  apply BasedMap.ext
  refine wedge_cases D ?_ ?_
  · exact (BasedMap.point_eq _).trans (BasedMap.point_eq _).symm
  intro i x
  change keep D S (keep D T (wedgeInclusion D i x)) = _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [keep_inc,hs,ht,show (W D).point = (wedgeSpace D).point from rfl]

theorem keep_one (j : J) : keep D {j} = (wedgeInclusion D j).comp (collapse D j) := by
  apply BasedMap.ext
  refine wedge_cases D ?_ ?_
  · exact (BasedMap.point_eq _).trans (BasedMap.point_eq _).symm
  intro i x
  change _ = wedgeInclusion D j (branch D j i x)
  by_cases e : i = j
  · subst i; simp [keep_inc,branch,BasedMap.id]
  simp [keep_inc,branch,e,BasedMap.const,W]

theorem base_closed [∀ j, T1Space (D j)] : IsClosed ({(W D).point} : Set (W D)) := by
  have e : ({(W D).point} : Set (W D)) =
      ⋂ i, collapse D i ⁻¹' {(D i).point} := by
    ext x
    simp only [Set.mem_singleton_iff,Set.mem_iInter,Set.mem_preimage]
    constructor
    · rintro rfl i; exact BasedMap.point_eq _
    refine wedge_cases D (P := fun x => (∀ i, collapse D i x = (D i).point) →
      x = (W D).point) (fun _ => rfl) ?_ x
    intro i y h
    rw [← collapse_inc D i y, h i]
    exact BasedMap.point_eq _
  rw [e]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (collapse D i).hom.continuous

theorem keep_split [∀ j, T1Space (D j)] (j : J) :
    (ContinuousMap.id (WC D)).Homotopic
      (blockMap (cfgMap (keep D {j}ᶜ)) (cfgMap (keep D {j}))) := by
  let p := keep D {j}ᶜ
  let q := keep D {j}
  let s : W D → Bool := fun x => decide (p x = (W D).point)
  have choice (x : W D) :
      (p x = (W D).point ∧ q x = x) ∨ (p x = x ∧ q x = (W D).point) := by
    revert x
    refine wedge_cases D ?_ ?_
    · exact Or.inl ⟨p.point_eq,q.point_eq⟩
    intro i y
    by_cases h : i = j <;> simp [p,q,keep_inc,h]
  apply split_hom s
  · intro b
    cases b
    · have e : {x | x = (W D).point ∨ s x = false} = q ⁻¹' {(W D).point} := by
        ext x
        simp only [s,Set.mem_ofPred_eq,decide_eq_false_iff_not,Set.mem_preimage,Set.mem_singleton_iff]
        rcases choice x with h|h <;> simp [h.1,h.2]
        exact Classical.em _
      rw [e]
      exact (base_closed D).preimage q.hom.continuous
    · have e : {x | x = (W D).point ∨ s x = true} = p ⁻¹' {(W D).point} := by
        ext x
        simp only [s,Set.mem_ofPred_eq,decide_eq_true_eq,Set.mem_preimage,Set.mem_singleton_iff]
        exact or_iff_right_of_imp fun h => h.symm ▸ p.point_eq
      rw [e]
      exact (base_closed D).preimage p.hom.continuous
  · intro x
    change p x = _
    rcases choice x with h|h <;> simp [s,h.1]
  · intro x
    change q x = _
    rcases choice x with h|h <;> simp [s,h.1,h.2]
    exact Eq.symm

theorem cfg_comp {Z : BasedSpace.{u}} (g : BasedMap Y Z) (f : BasedMap X Y) :
    (cfgMap g).comp (cfgMap f) = cfgMap (g.comp f) :=
  ContinuousMap.ext fun c => (functor_comp g f c).symm

theorem cfg_id (X : BasedSpace.{u}) : cfgMap (BasedMap.id X) = ContinuousMap.id (Config X) :=
  ContinuousMap.ext fun c => functor_id c

theorem cfg_const (X Y : BasedSpace.{u}) :
    cfgMap (BasedMap.const X Y) = ContinuousMap.const _ (empty Y) :=
  ContinuousMap.ext fun c => map_const c

theorem block_post {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    (f : BasedMap X Y) (g h : C(A,Config X)) :
    (cfgMap f).comp (blockMap g h) = blockMap ((cfgMap f).comp g) ((cfgMap f).comp h) :=
  ContinuousMap.ext fun x => map_union f (g x) (h x)

theorem block_pre {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [UCompactlyGeneratedSpace.{u} A] [UCompactlyGeneratedSpace.{u} B]
    (g h : C(A,Config X)) (f : C(B,A)) :
    (blockMap g h).comp f = blockMap (g.comp f) (h.comp f) := rfl

theorem block_right_hom {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    (a : C(A,Config X)) :
    (blockMap a (ContinuousMap.const A (empty X))).Homotopic a := by
  have e : blockMap a (ContinuousMap.const A (empty X)) = evenMap a :=
    ContinuousMap.ext fun x => union_empty _
  rw [e]
  exact (even_hom _).symm

theorem keep_insert [∀ j, T1Space (D j)] (j : J) (S : Finset J) (hj : j ∉ S) :
    (cfgMap (keep D ↑(insert j S))).Homotopic
      (blockMap (cfgMap (keep D ↑S)) ((cfgMap (wedgeInclusion D j)).comp (cfgMap (collapse D j)))) := by
  have h := (keep_split D j).comp (ContinuousMap.Homotopic.refl (cfgMap (keep D ↑(insert j S))))
  have e : ({j}ᶜ : Set J) ∩ ↑(insert j S) = ↑S := by
    ext i
    by_cases hi : i = j <;> simp [hi,hj]
  have d : ({j} : Set J) ∩ ↑(insert j S) = {j} := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  rw [block_pre,cfg_comp,cfg_comp,keep_comp,keep_comp,e,d,keep_one] at h
  rw [cfg_comp]
  exact h

open JointGeometry.CWReplacement.OmegaAdjoints
open private kified forgetKification forgetKification_weakEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints

def productSpace : BasedSpace.{u} := based (∀ j, Config (D j)) (fun j => empty (D j))
abbrev KP := kified (productSpace D)

instance kpCG : UCompactlyGeneratedSpace.{u} (KP D) :=
  @compactlyGenerated_kification.{u} (∀ j, Config (D j)) _

def coord (i : J) : C(KP D, Config (D i)) :=
  ⟨fun p => (show ∀ i, Config (D i) from p) i,
    (continuous_apply i).comp (forgetKification (productSpace D)).hom.continuous⟩

def projK : C(WC D,KP D) :=
  ⟨restrict D,intoStage (restrict D) (restrict D).continuous⟩

theorem incl_proj (i : J) :
    (cfgMap (collapse D i)).comp (cfgMap (wedgeInclusion D i)) = ContinuousMap.id _ :=
  ContinuousMap.ext fun _ => collapse_section D i _

theorem incl_other {i j : J} (h : i ≠ j) :
    (cfgMap (collapse D i)).comp (cfgMap (wedgeInclusion D j)) =
      ContinuousMap.const _ (empty (D i)) := by
  have e : (collapse D i).comp (wedgeInclusion D j) = BasedMap.const _ _ := by
    apply BasedMap.ext
    intro x
    change branch D i j x = _
    rw [branch,dite_eq_right h.symm]
  rw [cfg_comp,e,cfg_const]

def factor (S : Finset J) (i : J) : C(KP D,Config (D i)) :=
  if i ∈ S then coord D i else ContinuousMap.const _ (empty (D i))

theorem finite_inverse [∀ j, T1Space (D j)] (S : Finset J) :
    ∃ g : C(KP D,WC D), (g.comp (projK D)).Homotopic (cfgMap (keep D ↑S)) ∧
      ∀ i, ((cfgMap (collapse D i)).comp g).Homotopic (factor D S i) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : keep D ↑(∅ : Finset J) = BasedMap.const _ _ := by
      apply BasedMap.ext
      refine wedge_cases D ?_ ?_
      · rfl
      intro j x
      simp [keep_inc,BasedMap.const,W]
    refine ⟨ContinuousMap.const _ (empty (W D)),?_,?_⟩
    · rw [e,cfg_const]
      exact ContinuousMap.Homotopic.refl _
    intro i
    simp only [factor,Finset.notMem_empty,ite_false]
    have h : (cfgMap (collapse D i)).comp (ContinuousMap.const (KP D) (empty (W D))) =
        ContinuousMap.const _ (empty (D i)) := ContinuousMap.ext fun _ =>
      (functorMap (collapse D i)).point_eq
    rw [h]
  | @insert j S hj ih =>
    obtain ⟨g,hg,he⟩ := ih
    let b := (cfgMap (wedgeInclusion D j)).comp (coord D j)
    refine ⟨blockMap g b,?_,?_⟩
    · rw [block_pre]
      exact (block_congr hg (ContinuousMap.Homotopic.refl _)).trans (keep_insert D j S hj).symm
    intro i
    rw [block_post]
    by_cases e : i = j
    · subst i
      have eq : (cfgMap (collapse D j)).comp b = coord D j := by
        unfold b
        rw [← ContinuousMap.comp_assoc,incl_proj]
        rfl
      rw [eq]
      have hh := he j
      simp only [factor,ite_eq_right hj] at hh
      simp only [factor,Finset.mem_insert_self,ite_true]
      exact (block_congr hh (ContinuousMap.Homotopic.refl _)).trans
        ((block_comm _ _).trans (block_right_hom _))
    · have eq : (cfgMap (collapse D i)).comp b = ContinuousMap.const _ (empty (D i)) := by
        unfold b
        rw [← ContinuousMap.comp_assoc,incl_other D e]
        rfl
      rw [eq]
      have h : factor D (insert j S) i = factor D S i := by simp [factor,e]
      rw [h]
      exact (block_right_hom _).trans (he i)

theorem restrictK_weak [Finite J] [∀ j, T1Space (D j)] :
    JointTopology.Homotopy.HPi.Spec.weakEquivalence (projK D) := by
  let := Fintype.ofFinite J
  have e : keep D ↑(Finset.univ : Finset J) = BasedMap.id _ := by
    apply BasedMap.ext
    refine wedge_cases D ?_ ?_
    · rfl
    intro j x
    simp [keep_inc,BasedMap.id]
  obtain ⟨g,hg,hp⟩ := finite_inverse D Finset.univ
  rw [e,cfg_id] at hg
  apply JointTopology.Homotopy.HWeakLaws.ofHomotopyInverse
  refine ⟨g,hg,?_⟩
  have h (i : J) : ((cfgMap (collapse D i)).comp g).Homotopic (coord D i) := by
    simpa [factor] using hp i
  let H := fun i => (h i).some
  have : UCompactlyGeneratedSpace.{u} (I × KP D) := compactlyGenerated_interval_prod
  exact ⟨⟨⟨fun p i => H i p,intoStage (fun p i => H i p) (continuous_pi fun i =>
    (H i).continuous)⟩,fun x => funext fun i => (H i).map_zero_left x,
    fun x => funext fun i => (H i).map_one_left x⟩⟩

theorem special : PowerSpec.special.{u} := by
  intro J h Y hy
  have t : ∀ j, T1Space (Y j) := by
    intro j
    let := (hy j).some.val
    infer_instance
  exact ⟨restrict Y,restrict_label Y,P202.Topology.weakHomotopyEquivalence_comp
    (projK Y) (forgetKification (productSpace Y)).hom
    (restrictK_weak Y) (forgetKification_weakEquivalence _)⟩

end Wedge

namespace Bar
open CategoryTheory Opposite KTheoryFoundations ReducedBarSpec
open scoped Simplicial Classical
variable {l m n : SimplexCategory}

def Cross (f : m ⟶ n) (i : Fin n.len) (j : Fin m.len) : Prop :=
  f.toOrderHom j.castSucc ≤ i.castSucc ∧ i.castSucc < f.toOrderHom j.succ

theorem unique_cross {f : m ⟶ n} {i : Fin n.len} {j k : Fin m.len}
    (hj : Cross f i j) (hk : Cross f i k) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact (hj.2.not_ge ((f.toOrderHom.monotone (show j.succ ≤ k.castSucc from Fin.succ_le_castSucc_iff.mpr h)).trans hk.1)).elim
  · exact h
  · exact (hk.2.not_ge ((f.toOrderHom.monotone (show k.succ ≤ j.castSucc from Fin.succ_le_castSucc_iff.mpr h)).trans hj.1)).elim

theorem cross_comp {f : l ⟶ m} {g : m ⟶ n} {i : Fin n.len} {k : Fin l.len} :
    Cross (f ≫ g) i k ↔ ∃ j, Cross g i j ∧ Cross f j k := by
  let a := f.toOrderHom k.castSucc
  let b := f.toOrderHom k.succ
  change g.toOrderHom a ≤ i.castSucc ∧ i.castSucc < g.toOrderHom b ↔ _
  constructor
  · rintro ⟨ha,hb⟩
    let S := Finset.univ.filter fun j => g.toOrderHom j ≤ i.castSucc
    have hS : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    let r := S.max' hS
    have hr : g.toOrderHom r ≤ i.castSucc := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hmax : ∀ j, g.toOrderHom j ≤ i.castSucc → j ≤ r :=
      fun j h => S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hlt : r < b := lt_of_not_ge fun h => hb.not_ge ((g.toOrderHom.monotone h).trans hr)
    let j : Fin m.len := ⟨r.val,by omega⟩
    have hh : j.castSucc = r := rfl
    refine ⟨j,⟨hr,lt_of_not_ge fun h => ?_⟩,hmax a ha,?_⟩
    · have := hmax j.succ h
      exact j.castSucc_lt_succ.not_ge this
    · change j.castSucc < b
      exact hlt
  · rintro ⟨j,hg,hf⟩
    exact ⟨(g.toOrderHom.monotone hf.1).trans hg.1,
      hg.2.trans_le (g.toOrderHom.monotone (show j.succ ≤ b from by
        have h : j.castSucc < b := hf.2
        exact h))⟩

def cut (f : m ⟶ n) (i : Fin n.len) : Option (Fin m.len) :=
  if h : ∃ j, Cross f i j then some h.choose else none

theorem cut_some (f : m ⟶ n) (i : Fin n.len) (j : Fin m.len) :
    cut f i = some j ↔ Cross f i j := by
  unfold cut
  split
  next h =>
    simp only [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,unique_cross h.choose_spec⟩
  next h => simp [show ¬Cross f i j from fun e => h ⟨_,e⟩]

theorem cut_comp (f : l ⟶ m) (g : m ⟶ n) (i : Fin n.len) :
    cut (f ≫ g) i = (cut g i).bind (cut f) := by
  apply Option.ext
  intro k
  simp only [cut_some,cross_comp,Option.bind_eq_some_iff]

variable (B : BasedSpace.{0})
abbrev labels (n : SimplexCategory) := wedgeSpace (fun _ : Fin n.len => B)
abbrev inc {n : SimplexCategory} (i : Fin n.len) : BasedMap B (labels B n) :=
  wedgeInclusion (fun _ => B) i

def onLabel {n : SimplexCategory} (j : Option (Fin n.len)) : BasedMap B (labels B n) :=
  match j with
  | none => BasedMap.const _ _
  | some i => inc B i

def pull (f : m ⟶ n) : BasedMap (labels B n) (labels B m) := by
  let g : PUnit ⊕ (Σ _ : Fin n.len, B) → labels B m :=
    Sum.elim (fun _ => (labels B m).point)
      (fun p => onLabel B (n := m) (cut f p.1) p.2)
  refine ⟨⟨Quot.lift g ?_,?_⟩,rfl⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact BasedMap.point_eq _
  · apply continuous_quot_lift
    exact continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun i =>
      (onLabel B (n := m) (cut f i)).hom.continuous⟩

theorem pull_inc (f : m ⟶ n) (i : Fin n.len) (x : B) :
    pull B f (inc B (n := n) i x) = onLabel B (n := m) (cut f i) x := rfl

theorem pull_comp (f : l ⟶ m) (g : m ⟶ n) :
    pull B (f ≫ g) = (pull B f).comp (pull B g) := by
  apply BasedMap.ext
  refine wedge_cases (fun _ : Fin n.len => B) ?_ ?_
  · rfl
  intro i x
  change pull B (f ≫ g) (inc B (n := n) i x) =
    pull B f (pull B g (inc B (n := n) i x))
  rw [pull_inc,pull_inc,cut_comp]
  cases cut g i <;> rfl

theorem pull_id (n : SimplexCategory) : pull B (𝟙 n) = BasedMap.id _ := by
  apply BasedMap.ext
  refine wedge_cases (fun _ : Fin n.len => B) ?_ ?_
  · rfl
  intro i x
  change pull B (𝟙 n) (inc B (n := n) i x) = _
  rw [pull_inc,(cut_some _ _ i).mpr ⟨le_rfl,i.castSucc_lt_succ⟩]
  rfl

def diagram : SimplicialSpace.{0} where
  obj n := TopCat.of (Config (labels B n.unop))
  map f := TopCat.ofHom (cfgMap (pull B f.unop))
  map_id n := by
    change TopCat.ofHom (cfgMap (pull B (𝟙 n.unop))) = _
    rw [pull_id,cfg_id]
    rfl
  map_comp f g := by
    change TopCat.ofHom (cfgMap (pull B (g.unop ≫ f.unop))) = _
    rw [pull_comp,← cfg_comp]
    rfl

theorem cut_edge {n : ℕ} (i j : Fin n) :
    cut (SimplexCategory.mkOfSucc i) j = if j = i then some 0 else none := by
  have h : cut (SimplexCategory.mkOfSucc i) j = some 0 ↔ j = i := by
    rw [cut_some]
    change i.castSucc ≤ j.castSucc ∧ j.castSucc < i.succ ↔ _
    rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_le_castSucc_iff]
    exact ⟨fun p => le_antisymm p.2 p.1,by rintro rfl; exact ⟨le_rfl,le_rfl⟩⟩
  split
  next e => exact h.mpr e
  next e =>
    cases hc : cut (SimplexCategory.mkOfSucc i) j with
    | none => rfl
    | some a =>
      have : a = 0 := Subsingleton.elim _ _
      subst a
      exact (e (h.mp hc)).elim

abbrev family (k : ℕ) (_ : Fin k) := B

theorem pull_edge {k : ℕ} (i : Fin k) :
    pull B (SimplexCategory.mkOfSucc i) =
      (inc B (n := ⦋1⦌) 0).comp (collapse (family B k) i) := by
  apply BasedMap.ext
  refine wedge_cases (family B k) ?_ ?_
  · exact (BasedMap.point_eq _).trans (BasedMap.point_eq _).symm
  intro j x
  change pull B (SimplexCategory.mkOfSucc i) (inc B (n := ⦋k⦌) j x) =
    inc B (n := ⦋1⦌) 0 (branch (family B k) i j x)
  rw [pull_inc,cut_edge]
  by_cases h : j = i
  · subst j; simp [branch,BasedMap.id,onLabel]
  simp [h,branch,BasedMap.const,onLabel,inc]

def oneEquiv : Config B ≃ₜ Config (labels B ⦋1⦌) where
  toFun := cfgMap (inc B (n := ⦋1⦌) 0)
  invFun := cfgMap (collapse (family B 1) 0)
  left_inv := collapse_section (family B 1) 0
  right_inv := by
    intro c
    apply restrict_injective (family B 1)
    funext i
    rw [Subsingleton.elim i 0]
    exact collapse_section (family B 1) 0 _
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

def edgeMap (k : ℕ) : C((diagram B).obj (op ⦋k⦌), Fin k → (diagram B).obj (op ⦋1⦌)) :=
  ⟨fun x i => (diagram B).map (SimplexCategory.mkOfSucc i).op x,
    continuous_pi fun i => ((diagram B).map (SimplexCategory.mkOfSucc i).op).hom.continuous⟩

open JointGeometry.CWReplacement.OmegaAdjoints
open private forgetKification forgetKification_weakEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints
theorem edge_weak [T1Space B] (k : ℕ) :
    JointTopology.Homotopy.HPi.Spec.weakEquivalence (edgeMap B k) := by
  let e : (Fin k → Config B) ≃ₜ (Fin k → Config (labels B ⦋1⦌)) :=
    Homeomorph.piCongrRight fun _ => oneEquiv B
  have eq : edgeMap B k = (⟨e,e.continuous⟩ : C((Fin k → Config B),Fin k → Config (labels B ⦋1⦌))).comp (restrict (family B k)) := by
    apply ContinuousMap.ext
    intro x
    funext i
    change cfgMap (pull B (SimplexCategory.mkOfSucc i)) x = _
    rw [pull_edge,← cfg_comp]
    rfl
  rw [eq]
  exact P202.Topology.weakHomotopyEquivalence_comp _ _
    (P202.Topology.weakHomotopyEquivalence_comp (projK (family B k))
      (forgetKification (productSpace (family B k))).hom
      (restrictK_weak _) (forgetKification_weakEquivalence _))
    (P202.Topology.homeomorph_weakHomotopyEquivalence e)

theorem row_zero (a b : (diagram B).obj (op ⦋0⦌)) : a = b :=
  restrict_injective (family B 0) (Subsingleton.elim _ _)

def model : ReducedSimplicialBar.{0} where
  rows := diagram B ⋙ TopCat.toSSet
  zeroUnique n := by
    let Z := (diagram B).obj (op ⦋0⦌)
    let z : Z := empty (labels B ⦋0⦌)
    refine ⟨⟨(Z.toSSetObjEquiv n).symm (ContinuousMap.const _ z)⟩,?_⟩
    intro a
    apply (Z.toSSetObjEquiv n).injective
    exact ContinuousMap.ext fun x => row_zero B _ _

def productSing (Z : TopCat.{0}) (k : ℕ) :
    TopCat.toSSet.obj (TopCat.of (Fin k → Z)) ≅
      DerivedBarSegalComparisonSpec.simplicialPower (TopCat.toSSet.obj Z) k :=
  NatIso.ofComponents (fun n =>
    { hom := ↾fun a i => (Z.toSSetObjEquiv n).symm
        ⟨fun x => (TopCat.toSSetObjEquiv (TopCat.of (Fin k → Z)) n a x) i,
          (continuous_apply i).comp (ContinuousMap.continuous _)⟩
      inv := ↾fun a => (TopCat.toSSetObjEquiv (TopCat.of (Fin k → Z)) n).symm
        ⟨fun x i => Z.toSSetObjEquiv n (a i) x,
          continuous_pi fun i => ContinuousMap.continuous _⟩
      hom_inv_id := by
        ext a
        apply (TopCat.toSSetObjEquiv (TopCat.of (Fin k → Z)) n).injective
        rfl
      inv_hom_id := by
        ext a
        funext i
        apply (Z.toSSetObjEquiv n).injective
        rfl }) (by intros; rfl)

theorem segal_eq (k : ℕ) :
    segalMap (model B) k = TopCat.toSSet.map (TopCat.ofHom (edgeMap B k)) ≫
      (productSing ((diagram B).obj (op ⦋1⦌)) k).hom := by
  rfl

open KTheoryFoundations.Homotopy.SingularPathPullback
open JointTopology.Homotopy.HPi.Spec

theorem counit_weak (Z : TopCat.{0}) : weakEquivalence (sSetTopAdj.counit.app Z).hom :=
  (KTheoryFoundations.Topology.whiteheadCompatibility _).mp (singularCounit_weakEquivalence Z)

theorem sing_weak {Z T : TopCat.{0}} (f : Z ⟶ T) (h : weakEquivalence f.hom) :
    weakEquivalence (SSet.toTop.map (TopCat.toSSet.map f)).hom := by
  apply P202.Topology.weakHomotopyEquivalence_of_comp _ (sSetTopAdj.counit.app T).hom
    (counit_weak T)
  change weakEquivalence (((TopCat.toSSet ⋙ SSet.toTop).map f ≫ sSetTopAdj.counit.app T).hom)
  rw [sSetTopAdj.counit.naturality]
  exact P202.Topology.weakHomotopyEquivalence_comp _ _ (counit_weak Z) h

theorem segal [T1Space B] : IsSegal (model B) := by
  intro k
  rw [segal_eq]
  erw [Functor.map_comp]
  apply (KTheoryFoundations.Topology.whiteheadCompatibility _).mpr
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso (productSing ((diagram B).obj (op ⦋1⦌)) k))
  exact P202.Topology.weakHomotopyEquivalence_comp _ _
    (sing_weak (TopCat.ofHom (edgeMap B k)) (edge_weak B k))
    (P202.Topology.homeomorph_weakHomotopyEquivalence e)

abbrev row (k : ℕ) := (realizedRows (model B)).space.obj (op ⦋k⦌)

def evalRow (k : ℕ) : C(row B k, (diagram B).obj (op ⦋k⦌)) :=
  (sSetTopAdj.counit.app ((diagram B).obj (op ⦋k⦌))).hom.comp
    ⟨id, @continuous_from_kification_id (SSet.toTop.obj (TopCat.toSSet.obj ((diagram B).obj (op ⦋k⦌)))) _⟩

theorem evalRow_weak (k : ℕ) : weakEquivalence (evalRow B k) := by
  let Z := (diagram B).obj (op ⦋k⦌)
  let T := SSet.toTop.obj (TopCat.toSSet.obj Z)
  let t : T := KTheoryFoundations.TopologyModelSpec.vertex
    ((TopCat.toSSetObj₀Equiv (X := Z)).symm (empty (labels B ⦋k⦌)))
  exact P202.Topology.weakHomotopyEquivalence_comp _ _
    (forgetKification_weakEquivalence (based T t)) (counit_weak Z)

def fromEdge : C(row B 1,Config B) :=
  (cfgMap (collapse (family B 1) 0)).comp (evalRow B 1)

theorem fromEdge_weak : weakEquivalence (fromEdge B) :=
  P202.Topology.weakHomotopyEquivalence_comp _ _ (evalRow_weak B 1)
    (P202.Topology.homeomorph_weakHomotopyEquivalence (oneEquiv B).symm)

theorem grouplike [PathConnectedSpace (Config B)] :
    BarDeloopingSpec.IsGrouplike (model B) := by
  have h (a b : row B 1) : Joined a b := by
    apply (P202.Topology.higherComponents.{0,0}.1 _ a b).mp
    apply (fromEdge_weak B).1.injective
    exact (P202.Topology.higherComponents.{0,0}.1 _ _ _).mpr (PathConnectedSpace.joined _ _)
  let R := realizedRows (model B)
  let p : row B 2 := R.space.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op R.zero
  intro a
  exact ⟨a,p,p,h _ _,h _ _,h _ _,h _ _,h _ _,h _ _⟩

local instance rowCG (X : ReducedSimplicialBar.{0}) :
    CompactlyGeneratedSpace ((realizedRows X).space.obj (op ⦋1⦌)) :=
  kification_cg (SSet.toTop.obj (X.rows.obj (op ⦋1⦌)))

theorem delooping [T1Space B] [PathConnectedSpace (Config B)] :
    weakEquivalence (completionUnit (realizedRows (model B))) :=
  (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
    (KTheoryFoundations.Topology.barDelooping (model B) (segal B) (grouplike B))

def step (i : Fin n.len) : n ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun a => if a ≤ i.castSucc then 0 else 1,by
    intro a b h
    dsimp only
    by_cases ha : a ≤ i.castSucc
    · rw [ite_eq_left ha]; exact Fin.zero_le _
    rw [ite_eq_right ha,ite_eq_right (fun hb => ha (h.trans hb))]⟩

theorem step_comp (f : m ⟶ n) (i : Fin n.len) (j : Fin m.len) (h : cut f i = some j) :
    f ≫ step i = step j := by
  obtain ⟨a,b⟩ := (cut_some f i j).mp h
  ext k : 3
  change (if f.toOrderHom k ≤ i.castSucc then (0 : Fin 2) else 1) =
    (if k ≤ j.castSucc then 0 else 1)
  have e : f.toOrderHom k ≤ i.castSucc ↔ k ≤ j.castSucc := by
    constructor
    · intro hk
      exact le_of_not_gt fun h' => b.not_ge
        ((f.toOrderHom.monotone (show j.succ ≤ k from h')).trans hk)
    · exact fun hk => (f.toOrderHom.monotone hk).trans a
  simp only [e]

theorem step_const (f : m ⟶ n) (i : Fin n.len) (h : cut f i = none) :
    ∃ a, f ≫ step i = SimplexCategory.const _ _ a := by
  by_cases e : f.toOrderHom 0 ≤ i.castSucc
  · refine ⟨0,?_⟩
    ext k : 3
    change (if f.toOrderHom k ≤ i.castSucc then (0 : Fin 2) else 1) = 0
    apply ite_eq_left
    by_contra hk
    have hc : Cross (SimplexCategory.mkOfLe (n := m.len) 0 k (Fin.zero_le _) ≫ f) i 0 :=
      ⟨e,lt_of_not_ge hk⟩
    obtain ⟨j,hj,_⟩ := cross_comp.mp hc
    rw [(cut_some f i j).mpr hj] at h
    contradiction
  · refine ⟨1,?_⟩
    ext k : 3
    change (if f.toOrderHom k ≤ i.castSucc then (0 : Fin 2) else 1) = 1
    exact ite_eq_right fun hk => e ((f.toOrderHom.monotone (Fin.zero_le k)).trans hk)

def time (i : Fin n.len) : C(simplex.obj n,I) :=
  ⟨fun t => (TopCat.stdSimplexHomeomorphI.{0} (simplex.map (step i) t).down).down,
    continuous_uliftDown.comp (TopCat.stdSimplexHomeomorphI.continuous.comp
      (continuous_uliftDown.comp (simplex.map (step i)).hom.continuous))⟩

theorem time_comp (f : m ⟶ n) (i : Fin n.len) (j : Fin m.len) (h : cut f i = some j)
    (t : simplex.obj m) : time i (simplex.map f t) = time j t := by
  have e : simplex.map (step i) (simplex.map f t) = simplex.map (step j) t := by
    rw [← step_comp f i j h,Functor.map_comp]; rfl
  simp only [time,ContinuousMap.coe_mk,e]

open Convexity
theorem time_end (f : m ⟶ n) (i : Fin n.len) (h : cut f i = none) (t : simplex.obj m) :
    time i (simplex.map f t) = 0 ∨ time i (simplex.map f t) = 1 := by
  obtain ⟨a,ha⟩ := step_const f i h
  have e : simplex.map (step i) (simplex.map f t) = ULift.up (StdSimplex.single a) := by
    rw [← TopCat.comp_app,← Functor.map_comp]
    rw [ha,SimplexCategory.const_fac_thru_zero,Functor.map_comp]
    have z : simplex.map (SimplexCategory.const m ⦋0⦌ 0) t = ULift.up (StdSimplex.single 0) :=
      Subsingleton.elim _ _
    rw [TopCat.comp_app,z]
    change ULift.up (StdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ a) (StdSimplex.single 0)) = _
    rw [StdSimplex.map_single]; rfl
  simp only [time,ContinuousMap.coe_mk,e]
  change Fin 2 at a
  fin_cases a
  · left; exact congrArg ULift.down TopCat.stdSimplexHomeomorphI_vertex_zero
  · right; exact congrArg ULift.down TopCat.stdSimplexHomeomorphI_vertex_one

def sample (t : simplex.obj n) : BasedMap (labels B n) (suspension B) := by
  let g : PUnit ⊕ (Σ _ : Fin n.len, B) → suspension B :=
    Sum.elim (fun _ => (suspension B).point) (fun p => suspMk B (time p.1 t) p.2)
  refine ⟨⟨Quot.lift g ?_,?_⟩,rfl⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact suspMk_eq_point (.inr (.inr rfl))
  · apply continuous_quot_lift
    exact continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun i =>
      (continuous_suspMk B).comp ((continuous_const (y := time i t)).prodMk continuous_id)⟩

local instance simplexCompact (n : SimplexCategory) : CompactSpace (simplex.{0}.obj n) :=
  inferInstanceAs (CompactSpace (ULift.{0} (StdSimplex ℝ (Fin (n.len+1)))))
local instance simplexHausdorff (n : SimplexCategory) : T2Space (simplex.{0}.obj n) :=
  let : T2Space (StdSimplex ℝ (Fin (n.len+1))) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  inferInstanceAs (T2Space (ULift.{0} (StdSimplex ℝ (Fin (n.len+1)))))

theorem sample_cont (n : SimplexCategory) :
    Continuous fun p : simplex.{0}.obj n × labels B n => sample B p.1 p.2 := by
  have : LocallyCompactSpace (simplex.{0}.obj n) := by infer_instance
  apply (isQuotientMap_quot_mk (r := wedgeRel (family B n.len))).continuous_lift_prod_right
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply (Homeomorph.sumProdDistrib).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  refine ⟨continuous_const,?_⟩
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  exact continuous_sigma fun i => (continuous_suspMk B).comp
    (((time (n := n) i).continuous.comp continuous_snd).prodMk continuous_fst)

theorem sample_natural (f : m ⟶ n) (t : simplex.obj m) :
    (sample B t).comp (pull B f) = sample B (simplex.map f t) := by
  apply BasedMap.ext
  refine wedge_cases (family B n.len) ?_ ?_
  · rfl
  intro i x
  change sample B t (pull B f (inc B (n := n) i x)) = suspMk B (time i (simplex.map f t)) x
  rw [pull_inc]
  cases e : cut f i with
  | some j => rw [time_comp f i j e]; rfl
  | none =>
    have h := time_end f i e t
    rw [suspMk_eq_point (h.imp_right Or.inl)]
    rfl

abbrev R := realizedRows (model B)
abbrev ev (n : SimplexCategory) : C((R B).space.obj (op n), Config (labels B n)) :=
  evalRow B n.len

theorem ev_natural (f : m ⟶ n) (a : (R B).space.obj (op n)) :
    ev B m ((R B).space.map f.op a) = cfgMap (pull B f) (ev B n a) := by
  exact congrArg (fun g : (TopCat.toSSet ⋙ SSet.toTop).obj ((diagram B).obj (op n)) ⟶
    (diagram B).obj (op m) => g a) (sSetTopAdj.counit.naturality ((diagram B).map f.op))

def ofK {A T : TopCat.{0}} (g : C(A,T)) : TopologyModelSpec.kification A ⟶ T :=
  @TopCat.ofHom (TopologyModelSpec.kification A) T (TopologyModelSpec.kification A).str T.str
    ⟨fun x => g x,by exact continuous_from_kification (A := A) (B := T) g.continuous⟩

def evaluate (n : SimplexCategory) :
    kProd ((diagram B).obj (op n)) (simplex.obj n) ⟶ TopCat.of (Config (suspension B)) := by
  have h := continuous_family (X := labels B n) (Y := suspension B)
    (fun t : simplex.obj n => sample B t) (sample_cont B n) (fun t => (sample B t).point_eq)
  exact ofK (A := TopCat.of (Config (labels B n) × simplex.obj n))
    (T := TopCat.of (Config (suspension B))) ⟨_, h.comp continuous_swap⟩

open CategoryTheory.Limits

/-- Evaluation of the ordinary topological bar via the cuts of a simplex. -/
def assembleSimplex : realize (diagram B) ⟶ TopCat.of (Config (suspension B)) :=
  coend.desc (F := realizationDiagram (diagram B)) (evaluate B) (by
    intro m n f
    ext p : 1
    change cfgMap (sample B p.2) (cfgMap (pull B f) p.1) =
      cfgMap (sample B (simplex.map f p.2)) p.1
    erw [← ContinuousMap.comp_apply,cfg_comp,sample_natural])

theorem assembleSimplex_apply (n : SimplexCategory) (x : (diagram B).obj (op n)) (t : simplex.obj n) :
    assembleSimplex B (characteristic (diagram B) n (x,t)) = cfgMap (sample B t) x := by
  change (coend.ι (realizationDiagram (diagram B)) n ≫ assembleSimplex B) (x,t) = _
  unfold assembleSimplex
  erw [coend.ι_desc]
  rfl

def rowCounit : (R B).space ⟶ diagram B where
  app n := @TopCat.ofHom ((R B).space.obj n) ((diagram B).obj n)
    ((R B).space.obj n).str ((diagram B).obj n).str (ev B n.unop)
  naturality _ _ f := by
    ext p : 1
    exact ev_natural B f.unop p

theorem rowCounit_weak (n : SimplexCategoryᵒᵖ) :
    weakEquivalence ((rowCounit B).app n).hom := evalRow_weak B n.unop.len

def comparison : realize (R B).space ⟶ TopCat.of (Config (suspension B)) :=
  realizeMap (rowCounit B) ≫ assembleSimplex B

theorem comparison_apply (n : SimplexCategory) (x : (R B).space.obj (op n)) (t : simplex.obj n) :
    comparison B (characteristic (R B).space n (x,t)) =
      cfgMap (sample B t) (ev B n x) := by
  rw [comparison,TopCat.comp_app,realizeMap_characteristic,assembleSimplex_apply]
  rfl

theorem comparison_weak_of_factors
    (hr : weakEquivalence (realizeMap (rowCounit B)).hom)
    (ha : weakEquivalence (assembleSimplex B).hom) : weakEquivalence (comparison B).hom :=
  P202.Topology.weakHomotopyEquivalence_comp _ _ hr ha

def position (t : I) : simplex.{0}.obj ⦋1⦌ :=
  ULift.up (TopCat.stdSimplexHomeomorphI.{0}.symm (ULift.up t))

theorem time_position (t : I) : time (n := ⦋1⦌) 0 (position t) = t := by
  have e : step (n := ⦋1⦌) 0 = 𝟙 _ := SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  simp only [time,ContinuousMap.coe_mk,e]
  erw [simplex.map_id,TopCat.id_app]
  exact congrArg ULift.down (TopCat.stdSimplexHomeomorphI.{0}.apply_symm_apply (ULift.up t))

def put (t : I) : BasedMap B (suspension B) :=
  ⟨⟨suspMk B t,(continuous_suspMk B).comp (continuous_const.prodMk continuous_id)⟩,
    suspMk_eq_point (.inr (.inr rfl))⟩

theorem sample_position (t : I) :
    sample B (position t) = (put B t).comp (collapse (family B 1) 0) := by
  apply BasedMap.ext
  refine wedge_cases (family B 1) ?_ ?_
  · exact (BasedMap.point_eq _).trans (BasedMap.point_eq _).symm
  intro i x
  rw [Subsingleton.elim i 0]
  change suspMk B (time (n := ⦋1⦌) 0 (position t)) x =
    suspMk B t (collapse (family B 1) 0 (wedgeInclusion (family B 1) 0 x))
  rw [time_position,collapse_inc]

theorem comparison_edge (x : row B 1) (t : I) :
    comparison B (edge (R B) x t) =
      asPath (adjoint (suspend B) (fromEdge B x)) t := by
  change comparison B (characteristic (R B).space ⦋1⦌ (x,position t)) = _
  rw [comparison_apply,sample_position,← cfg_comp]
  rfl

theorem comparison_based : comparison B (basepoint (R B)) = empty (suspension B) := by
  let x := monoidalUnit (R B)
  rw [← (edge_endpoints (R B) x).1, comparison_edge]
  exact (asPath (adjoint (suspend B) (fromEdge B x))).source

def basedComparison : TopologyModelSpec.BasedMap (basepoint (R B)) (empty (suspension B)) :=
  ⟨(comparison B).hom,comparison_based B⟩

open KTheoryFoundations.Topology.ReducedBarRealizationComparison
open private loopMap_weakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison

theorem assembly_of_comparison [T1Space B] [PathConnectedSpace (Config B)]
    (h : weakEquivalence (comparison B).hom) : weakEquivalence (adjoint (suspend B)).hom := by
  apply JointTopology.Homotopy.HWeakLaws.cancelRight (fromEdge B) _ (fromEdge_weak B)
  have w := (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
    (loopMap_weakEquivalence (A := realize (R B).space) (B := TopCat.of (Config (suspension B)))
      (basedComparison B) ((KTheoryFoundations.Topology.whiteheadCompatibility _).mpr h))
  have e : (adjoint (suspend B)).hom.comp (fromEdge B) =
      (TopologyModelSpec.loopMap (basedComparison B)).map.comp (completionUnit (R B)) :=
    ContinuousMap.ext fun x => loop_ext fun t => (comparison_edge B x t).symm
  erw [e]
  exact P202.Topology.weakHomotopyEquivalence_comp _ _ (delooping B) w

theorem sphere_cg (n : ℕ) : IsCGWH (sphere n) := by
  induction n with
  | zero => exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} Bool),
      weakHausdorff_of_t2 (A := Bool)⟩
  | succ n ih => exact suspension_isCGWH _ ih

theorem sphere_t1 (n : ℕ) : T1Space (sphere n) := by
  have := (sphere_cg n).1
  constructor
  intro x
  exact UCompactlyGeneratedSpace.isClosed fun K f =>
    (sphere_cg n).2 K f (ContinuousMap.const K x)

theorem positive_of_comparison
    (h : ∀ n : ℕ, weakEquivalence (comparison (sphere (n+1))).hom) : PowerSpec.positive := by
  rintro (_|n) hn
  · omega
  have := sphere_t1 (n+1)
  have := connected_positive n
  exact ⟨adjoint (suspend _),fun _ _ => rfl,assembly_of_comparison _ (h n)⟩

open P202.ShuffleTriangulation

theorem time_tail (t : simplex.obj n) (i : Fin n.len) :
    (time i t : ℝ) = simplexTail t.down i := by
  have h := tail_map (n := 1) (step i).toOrderHom t.down 0
  have e : (Finset.univ.filter fun j : Fin 2 => 0 < j.val) = {1} := by decide
  rw [e, Finset.sum_singleton] at h
  refine h.trans ?_
  unfold simplexTail
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (if 0 < (if k ≤ i.castSucc then (0 : Fin 2) else 1).val then _ else _) = _
  have hval : i.castSucc.val = i.val := rfl
  split_ifs <;> first | rfl | omega

theorem time_anti (t : simplex.obj n) : Antitone (fun i => time i t) := by
  intro i j hij
  change (time j t : ℝ) ≤ time i t
  rw [time_tail,time_tail]
  exact simplexTail_antitone _ hij

theorem time_ext {t u : simplex.obj n} (h : ∀ i, time i t = time i u) : t = u := by
  apply ULift.ext
  apply weights_eq_of_tails_eq
  intro i
  exact (time_tail t i).symm.trans ((congrArg Subtype.val (h i)).trans (time_tail u i))

theorem time_exists {k : ℕ} (a : Fin k → I) (ha : Antitone a) :
    ∃ t : simplex.{0}.obj ⦋k⦌, ∀ i, time i t = a i := by
  obtain ⟨z,h⟩ := exists_simplex_of_antitone (fun i => (a i : ℝ))
    (fun _ _ e => ha e) (fun i => (a i).2.1) (fun i => (a i).2.2)
  exact ⟨ULift.up z,fun i => Subtype.ext ((time_tail.{0} (n := ⦋k⦌) (ULift.up z) i).trans
    (congrFun h i))⟩

def Regular (z : simplex.{0}.obj m) : Prop :=
  StrictAnti (fun j => time j z) ∧ ∀ j, 0 < time j z ∧ time j z < 1

theorem refine_time (t : simplex.{0}.obj n) (z : simplex.{0}.obj m) (hz : Regular z)
    (cover : ∀ i, 0 < time i t → time i t < 1 → ∃ j, time j z = time i t) :
    ∃ f : m ⟶ n, simplex.map f z = t := by
  let b : Fin (m.len+1) → I := Fin.snoc (α := fun _ => I) (fun i => time i z) 0
  have bl : b (Fin.last _) = 0 := Fin.snoc_last _ _
  have bc (i : Fin m.len) : b i.castSucc = time i z := Fin.snoc_castSucc _ _ _
  have hb : StrictAnti b := by
    intro i j
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact fun h => (lt_irrefl _ h).elim
      | cast i => rw [bl,bc]; exact fun _ => (hz.2 i).1
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact fun h => ((Fin.le_last _).not_gt h).elim
      | cast i => rw [bc,bc]; exact fun h => hz.1 (Fin.castSucc_lt_castSucc_iff.mp h)
  let S (j : Fin (m.len+1)) := Finset.univ.filter fun i => b j < time i t
  let f : m ⟶ n := SimplexCategory.Hom.mk ⟨fun j => ⟨(S j).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (S j))⟩,by
      intro j k hj
      change (S j).card ≤ (S k).card
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt (hb.antitone hj) (Finset.mem_filter.mp hi).2⟩⟩
  refine ⟨f,time_ext fun i => Subtype.ext ?_⟩
  rw [time_tail]
  unfold simplexTail
  rw [show (simplex.map f z).down = StdSimplex.map f.toOrderHom z.down from rfl,tail_map]
  have hf (k : Fin (m.len+1)) : i.val < (f.toOrderHom k).val ↔ b k < time i t :=
    Tuple.lt_card_gt_iff_apply_gt_of_antitone (time_anti t)
  simp_rw [hf]
  rcases (show 0 ≤ time i t from unitInterval.nonneg _).eq_or_lt with h|h
  · rw [← h]
    simp [show ∀ k, ¬ b k < 0 from fun k => (unitInterval.nonneg _).not_gt]
  rcases (show time i t ≤ 1 from unitInterval.le_one _).eq_or_lt with e|e
  · have hb1 (k) : b k < 1 := by
      induction k using Fin.lastCases with
      | last => rw [bl]; exact zero_lt_one
      | cast k => rw [bc]; exact (hz.2 k).2
    rw [e]
    simp only [hb1,ite_true]
    exact z.down.total_of_fintype
  obtain ⟨j,hj⟩ := cover i h e
  rw [← hj, time_tail]
  unfold simplexTail
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← bc, hb.lt_iff_gt]
  rfl

theorem common_time (t : simplex.{0}.obj n) (u : simplex.{0}.obj l) :
    ∃ (r : SimplexCategory) (z : simplex.{0}.obj r) (f : r ⟶ n) (g : r ⟶ l),
      Regular z ∧ simplex.map f z = t ∧ simplex.map g z = u := by
  let S := ((Finset.univ.image fun i => time i t) ∪
    (Finset.univ.image fun j => time j u)).filter (fun x => 0 < x ∧ x < 1)
  let a (i : Fin S.card) := S.orderEmbOfFin rfl i.rev
  have ha : StrictAnti a := fun _ _ h =>
    (S.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr h)
  obtain ⟨z,hz⟩ := time_exists a ha.antitone
  have reg : Regular z := by
    constructor
    · intro i j h
      dsimp only
      rw [hz,hz]
      exact ha h
    intro i
    rw [hz]
    exact (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i.rev)).2
  have all (x : I) (hx : x ∈ S) : ∃ j, time j z = x := by
    have hx' : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [S.range_orderEmbOfFin]; exact hx
    obtain ⟨j,rfl⟩ := hx'
    exact ⟨j.rev,by rw [hz]; simp [a]⟩
  obtain ⟨f,hf⟩ := refine_time t z reg fun i h k => all _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),h,k⟩)
  obtain ⟨g,hg⟩ := refine_time u z reg fun i h k => all _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),h,k⟩)
  exact ⟨_,z,f,g,reg,hf,hg⟩

theorem chart_exists (x : realize (diagram B)) :
    ∃ (n : SimplexCategory) (a : (diagram B).obj (op n)) (t : simplex.obj n),
      characteristic (diagram B) n (a,t) = x := by
  let : TopologicalSpace Prop := ⊤
  let F : realize (diagram B) ⟶ TopCat.of Prop := TopCat.ofHom
    ⟨fun y => ∃ (n : SimplexCategory) (a : (diagram B).obj (op n)) (t : simplex.obj n),
      characteristic (diagram B) n (a,t) = y, continuous_top⟩
  let G : realize (diagram B) ⟶ TopCat.of Prop := TopCat.ofHom (ContinuousMap.const _ True)
  have h : F = G := by
    apply coend.hom_ext
    intro n
    ext p : 1
    exact propext ⟨fun _ => trivial,fun _ => ⟨n,p.1,p.2,rfl⟩⟩
  change F x
  rw [h]
  exact trivial

open private eq_collapse from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem sample_inj (t : simplex.{0}.obj n) (h : Regular t) :
    Function.Injective (sample B t) := by
  let s := fun p : I × B => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = B.point
  have base (i : Fin n.len) (x : B) (e : s (time i t,x)) :
      inc B (n := n) i x = (labels B n).point := by
    have hx := (e.resolve_left (h.2 i).1.ne').resolve_left (h.2 i).2.ne
    change x = B.point at hx
    rw [hx,BasedMap.point_eq]
  have bp (x : labels B n) (e : sample B t x = (suspension B).point) :
      x = (labels B n).point := by
    revert e
    refine wedge_cases (P := fun w => sample B t w = (suspension B).point → w = (labels B n).point) (family B n.len) (fun _ => rfl) ?_ x
    intro i a he
    rcases (eq_collapse s (time i t,a) (0,B.point)).mp he with he|he
    · exact base i a (.inl (congrArg Prod.fst he))
    exact base i a he.1
  change ∀ ⦃x y : labels B n⦄, sample B t x = sample B t y → x = y
  intro x
  refine wedge_cases (P := fun w => ∀ ⦃y⦄, sample B t w = sample B t y → w = y) (family B n.len) ?_ ?_ x
  · exact fun y e => (bp y (e.symm.trans (sample B t).point_eq)).symm
  intro i a y
  refine wedge_cases (P := fun w => sample B t (inc B (n := n) i a) = sample B t w → inc B (n := n) i a = w) (family B n.len) (fun e => bp _ (e.trans (sample B t).point_eq)) ?_ y
  intro j b e
  rcases (eq_collapse s (time i t,a) (time j t,b)).mp e with he|he
  · obtain ⟨rfl,rfl⟩ : i = j ∧ a = b :=
      ⟨h.1.injective (congrArg Prod.fst he),congrArg Prod.snd he⟩
    rfl
  exact (base i a he.1).trans (base j b he.2).symm

theorem cfg_inj (f : BasedMap X Y) (hf : Function.Injective f) :
    Function.Injective (cfgMap f) := by
  have e (a : Config X) (x : X) : atLabel (cfgMap f a) (f x) = atLabel a x := by
    change atLabel (map f f.point_eq a) (f x) = _
    by_cases h : x = X.point
    · rw [h,BasedMap.point_eq,at_point,at_point]
    rw [at_map]
    refine le_antisymm (iSup₂_le fun y hy => ?_) (le_iSup₂_of_le x
      ⟨rfl,fun he => h (hf (he.trans f.point_eq.symm))⟩ le_rfl)
    rw [hf hy.1]
  intro a b h
  apply at_injective
  funext x
  rw [← e a,← e b,h]

theorem assemble_inj : Function.Injective (assembleSimplex B) := by
  intro x y
  obtain ⟨n,a,t,rfl⟩ := chart_exists B x
  obtain ⟨l,b,u,rfl⟩ := chart_exists B y
  obtain ⟨r,z,f,g,hz,rfl,rfl⟩ := common_time t u
  rw [← characteristic_relation,← characteristic_relation (diagram B) g]
  intro e
  rw [assembleSimplex_apply,assembleSimplex_apply] at e
  rw [cfg_inj _ (sample_inj B z hz) e]

theorem ordered_times {k : ℕ} (a : Fin k → I) :
    ∃ (perm : Fin k → Fin k) (t : simplex.{0}.obj ⦋k⦌), ∀ i, time (perm i) t = a i := by
  let e := Tuple.sort (fun i => OrderDual.toDual (a i))
  have h : Antitone (a ∘ e) := Tuple.monotone_sort (fun i => OrderDual.toDual (a i))
  obtain ⟨t,ht⟩ := time_exists _ h
  refine ⟨e.symm,t,fun i => ?_⟩
  rw [ht,Function.comp_apply,Equiv.apply_symm_apply]

theorem sphere_cover (d : ℕ) :
    ∃ (P : CompHaus.{0}) (q : C(P,sphere d)), Function.Surjective q := by
  induction d with
  | zero => exact ⟨CompHaus.of Bool, ContinuousMap.id Bool,Function.surjective_id⟩
  | succ d ih =>
    obtain ⟨P,q,hq⟩ := ih
    refine ⟨CompHaus.of (I × P),⟨fun p => suspMk (sphere d) p.1 (q p.2),
      (continuous_suspMk _).comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))⟩,?_⟩
    intro c
    obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep
      (show Quot (collapseRel fun p : I × sphere d =>
        p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (sphere d).point) from c)
    obtain ⟨y,rfl⟩ := hq x
    exact ⟨(t,y),rfl⟩

abbrev Params (P : CompHaus.{0}) (k : ℕ) :=
  (Fin k → Fin k) × simplex.{0}.obj ⦋k⦌ × (Fin k → P)

variable {P : CompHaus.{0}} {k N : ℕ}
def slots (q : C(P,B)) (p : Params P k) (i : Fin k) : labels B ⦋k⦌ :=
  inc B (n := ⦋k⦌) (p.1 i) (q (p.2.2 i))

theorem slots_cont (q : C(P,B)) (i : Fin k) : Continuous (fun p : Params P k => slots B q p i) := by
  let e : Fin k × P → labels B ⦋k⦌ := fun x => inc B (n := ⦋k⦌) x.1 (q x.2)
  have he : Continuous e := continuous_prod_of_discrete_left.mpr fun j =>
    (inc B (n := ⦋k⦌) j).hom.continuous.comp q.continuous
  apply he.comp (f := fun p : Params P k => (p.1 i, p.2.2 i))
  exact ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd.snd)

def points (q : C(P,B)) (p : Params P k) (i : Fin k) : suspension B :=
  sample B p.2.1 (slots B q p i)

theorem points_cont (q : C(P,B)) (i : Fin k) :
    Continuous (fun p : Params P k => points B q p i) := by
  apply (sample_cont B ⦋k⦌).comp (f := fun p : Params P k => (p.2.1, slots B q p i)) (continuous_snd.fst.prodMk (slots_cont B q i))

theorem points_surj (q : C(P,B)) (hq : Function.Surjective q) :
    Function.Surjective (points B (k := k) q) := by
  intro a
  have h (i : Fin k) : ∃ (t : I) (x : P), suspMk B t (q x) = a i := by
    obtain ⟨⟨t,x⟩,hx⟩ := Quot.exists_rep
      (show Quot (collapseRel fun p : I × B => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = B.point) from a i)
    obtain ⟨y,rfl⟩ := hq x
    exact ⟨t,y,hx⟩
  choose times vals hv using h
  obtain ⟨perm,t,ht⟩ := ordered_times times
  refine ⟨(perm,t,vals),funext fun i => ?_⟩
  change suspMk B (time (perm i) t) (q (vals i)) = _
  rw [ht,hv]

theorem assemble_surj (q : C(P,B)) (hq : Function.Surjective q) :
    Function.Surjective (assembleSimplex B) := by
  intro c
  obtain ⟨⟨k,N,a⟩,rfl⟩ := Quotient.exists_rep (show Config (suspension B) from c)
  obtain ⟨p,hp⟩ := points_surj B q hq a.label
  refine ⟨characteristic (diagram B) ⦋k⦌
    (proj _ ⟨k,N,slots B q p,a.frame⟩,p.2.1),?_⟩
  erw [assembleSimplex_apply]
  change proj (suspension B) ⟨k,N,points B q p,a.frame⟩ = _
  rw [hp]
  rfl

theorem lift_cont (q : C(P,B)) {K : CompHaus.{0}} (p : C(K,Params P k))
    (a : C(K,Stage (suspension B) k N)) :
    Continuous fun x : K => characteristic (diagram B) ⦋k⦌
      (proj _ ⟨k,N, slots B q (p x),(a x).frame⟩,(p x).2.1) := by
  let b : K → Stage (labels B ⦋k⦌) k N := fun x => ⟨slots B q (p x),(a x).frame⟩
  have hb : Continuous b := stage_cont b
    (continuous_pi fun i => (slots_cont B q i).comp p.continuous)
    (fun i => (frame_vec_cont (X := suspension B) i).comp a.continuous)
  let c : C(K, (diagram B).obj (op ⦋k⦌) × simplex.{0}.obj ⦋k⦌) :=
    ⟨fun x => (proj _ ⟨k,N,b x⟩,(p x).2.1),
      (continuous_quotient_mk'.comp (continuous_sigmaMk.comp (continuous_sigmaMk.comp hb))).prodMk
        p.continuous.snd.fst⟩
  exact (characteristic (diagram B) ⦋k⦌).hom.continuous.comp
    (continuous_test (B := TopCat.of ((diagram B).obj (op ⦋k⦌) × simplex.{0}.obj ⦋k⦌)) c)

theorem inv_test (q : C(P,B)) (hq : Function.Surjective q)
    (hw : WeakHausdorff.{0} (suspension B))
    (g : Config (suspension B) → realize (diagram B)) (hg : Function.LeftInverse g (assembleSimplex B))
    (K : CompHaus.{0}) (a : C(K,Stage (suspension B) k N)) :
    Continuous fun x : K => g (proj _ ⟨k,N,a x⟩) := by
  let S : Set (K × Params P k) := fun y => points B q y.2 = (a y.1).label
  have hS : IsClosed S := by
    have e : S = ⋂ i, (fun y : K × Params P k => points B q y.2 i = (a y.1).label i : Set (K × Params P k)) := by
      ext y
      erw [Set.mem_iInter]
      exact funext_iff
    rw [e]
    exact isClosed_iInter fun i => hw (CompHaus.of (K × Params P k))
      ⟨_,(points_cont B q i).comp continuous_snd⟩
      ⟨_,((continuous_apply i).comp (label_cont.comp a.continuous)).comp continuous_fst⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let r : C(S,K) := ⟨fun y => y.val.1,continuous_subtype_val.fst⟩
  have hr : Function.Surjective r := by
    intro x
    obtain ⟨p,hp⟩ := points_surj B q hq (a x).label
    exact ⟨⟨(x,p),hp⟩,rfl⟩
  apply (r.continuous.isClosedMap.isQuotientMap r.continuous hr).continuous_iff.mpr
  let p : C(S,Params P k) := ⟨fun y => y.val.2,continuous_subtype_val.snd⟩
  refine (lift_cont B q (K := CompHaus.of S) p (a.comp r)).congr ?_
  intro y
  dsimp only [Function.comp_apply]
  refine (hg _).symm.trans ?_
  erw [assembleSimplex_apply]
  change g (proj _ ⟨k,N,points B q (p y),(a (r y)).frame⟩) = _
  rw [show points B q (p y) = (a (r y)).label from y.property]

def assemblyHomeo (q : C(P,B)) (hq : Function.Surjective q)
    (hw : WeakHausdorff.{0} (suspension B)) :
    realize (diagram B) ≃ₜ Config (suspension B) where
  toEquiv := Equiv.ofBijective (assembleSimplex B) ⟨assemble_inj B,assemble_surj B q hq⟩
  continuous_toFun := (assembleSimplex B).hom.continuous
  continuous_invFun := by
    let e := Equiv.ofBijective (assembleSimplex B) ⟨assemble_inj B,assemble_surj B q hq⟩
    change Continuous e.symm
    apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber (suspension B)))).continuous_iff.mpr
    apply continuous_sigma
    intro k
    apply continuous_sigma
    intro N
    apply continuous_from_uCompactlyGeneratedSpace.{0}
    exact inv_test B q hq hw e.symm e.left_inv

theorem assemble_weak (d : ℕ) : weakEquivalence (assembleSimplex (sphere d)).hom := by
  obtain ⟨P,q,hq⟩ := sphere_cover d
  exact P202.Topology.homeomorph_weakHomotopyEquivalence
    (assemblyHomeo _ q hq (sphere_cg (d+1)).2)

theorem positive_of_realize_counit
    (h : ∀ n : ℕ, weakEquivalence (realizeMap (rowCounit (sphere (n+1)))).hom) :
    PowerSpec.positive :=
  positive_of_comparison fun n => comparison_weak_of_factors _ (h n) (assemble_weak _)

/-- Every slot except the repeated vertex is crossed by a cut pulled back
along the degeneracy. -/
theorem cross_degeneracy {k : ℕ} (i j : Fin (k+1)) (h : j ≠ i) :
    ∃ a : Fin k, cut (SimplexCategory.σ i) a = some j := by
  rcases lt_or_gt_of_ne h with h|h
  · let a : Fin k := ⟨j.val,by omega⟩
    refine ⟨a,(cut_some _ _ _).mpr ?_⟩
    change i.predAbove j.castSucc ≤ a.castSucc ∧ a.castSucc < i.predAbove j.succ
    rw [Fin.predAbove_castSucc_of_le _ _ h.le,Fin.predAbove_succ_of_lt _ _ h]
    exact ⟨le_rfl,show j.val < j.val + 1 from Nat.lt_succ_self _⟩
  · let a : Fin k := ⟨j.val - 1,by omega⟩
    refine ⟨a,(cut_some _ _ _).mpr ?_⟩
    change i.predAbove j.castSucc ≤ a.castSucc ∧ a.castSucc < i.predAbove j.succ
    rw [Fin.predAbove_castSucc_of_lt _ _ h,Fin.predAbove_succ_of_le _ _ h.le]
    exact ⟨le_rfl,show j.val - 1 < j.val from by omega⟩

theorem collapse_degeneracy {k : ℕ} (i : Fin (k+1)) :
    (collapse (family B (k+1)) i).comp (pull B (SimplexCategory.σ i)) =
      BasedMap.const _ _ := by
  apply BasedMap.ext
  refine wedge_cases (family B k) ?_ ?_
  · rfl
  intro j x
  change collapse (family B (k+1)) i
    (pull B (SimplexCategory.σ i) (inc B (n := ⦋k⦌) j x)) = B.point
  rw [pull_inc]
  cases e : cut (SimplexCategory.σ i) j with
  | none => rfl
  | some a =>
    have ne : a ≠ i := by
      rintro rfl
      have hc := (cut_some _ _ _).mp e
      change a.predAbove a.castSucc ≤ j.castSucc ∧ j.castSucc < a.predAbove a.succ at hc
      rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self] at hc
      exact hc.2.not_ge hc.1
    change branch (family B (k+1)) i a x = _
    rw [branch,dite_eq_right ne]
    rfl

theorem fixes_config (p : BasedMap X X) (c : Config X)
    (h : ∀ x, atLabel c x ≠ ⊥ → p x = x) : cfgMap p c = c := by
  apply at_injective
  funext y
  change atLabel (map p p.point_eq c) y = _
  rw [at_map]
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · by_cases e : atLabel c x = ⊥
    · exact e.le.trans bot_le
    rw [(h x e).symm.trans hx.1]
  by_cases e : atLabel c y = ⊥
  · exact e.le.trans bot_le
  exact le_iSup₂_of_le y ⟨h y e,fun hy => e (hy ▸ at_point c)⟩ le_rfl

theorem degeneracy_range {k : ℕ} (i : Fin (k+1)) (c : Config (labels B ⦋k+1⦌)) :
    c ∈ Set.range ((diagram B).map (SimplexCategory.σ i).op) ↔
      ∀ x : B, x ≠ B.point → atLabel c (inc B (n := ⦋k+1⦌) i x) = ⊥ := by
  constructor
  · rintro ⟨a,rfl⟩ x hx
    erw [← restrict_label (family B (k+1)) _ i x hx]
    change atLabel (functorMap (collapse (family B (k+1)) i)
      (functorMap (pull B (SimplexCategory.σ i)) a)) x = _
    erw [← functor_comp,collapse_degeneracy]
    change atLabel (map (X := labels B ⦋k⦌) (Y := B) (fun _ => B.point) rfl a) x = _
    erw [map_const,at_empty]
  let d := pull B (SimplexCategory.δ i.castSucc)
  let s := pull B (SimplexCategory.σ i)
  have hd : d.comp s = BasedMap.id _ := by
    unfold d s
    rw [← pull_comp,SimplexCategory.δ_comp_σ_self,pull_id]
  intro hc
  refine ⟨cfgMap d c,?_⟩
  change functorMap s (functorMap d c) = c
  rw [← functor_comp]
  apply fixes_config
  refine wedge_cases (family B (k+1)) ?_ ?_
  · exact fun _ => (s.comp d).point_eq
  intro j x h
  by_cases e : x = B.point
  · subst x
    rw [BasedMap.point_eq,BasedMap.point_eq]
  by_cases hj : j = i
  · subst j
    exact (h (hc x e)).elim
  obtain ⟨a,ha⟩ := cross_degeneracy i j hj
  have he : s (inc B (n := ⦋k⦌) a x) = wedgeInclusion (family B (k+1)) j x := by
    unfold s
    rw [pull_inc,ha]
    rfl
  rw [← he]
  change s ((d.comp s) _) = _
  rw [hd]
  rfl

theorem realize_counit_weak (d : ℕ) :
    weakEquivalence (realizeMap (rowCounit (sphere (d+1)))).hom := by
  let B := sphere (d+1)
  refine PowerRealization.realize_weak (model B) (diagram B) (rowCounit B)
    (rowCounit_weak B) (fun n => (PowerSlot.deformation d n.unop.len).1)
    (fun n => (PowerSlot.deformation d n.unop.len).2.1) ?_
  intro n S
  obtain ⟨u,H,hu,h0,hfix,h1⟩ := (PowerSlot.deformation d n).2.2 S
  dsimp only
  refine ⟨u,H,?_,h0,?_,?_⟩
  · intro c
    refine (hu c).trans ?_
    cases n with
    | zero => exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun h => False.elim h⟩
    | succ k => exact exists_congr fun i => and_congr_right fun _ => (degeneracy_range B i c).symm
  · intro t c h
    apply hfix t c
    cases n with
    | zero => exact False.elim h
    | succ k =>
      obtain ⟨i,hi,hc⟩ := h
      exact ⟨i,hi,(degeneracy_range B i c).mp hc⟩
  · intro c hc
    obtain ⟨i,hi,h⟩ := h1 c hc
    cases n with
    | zero => exact Fin.elim0 i
    | succ k => exact ⟨i,hi,(degeneracy_range B i _).mpr h⟩

end Bar

theorem positive : PowerSpec.positive :=
  Bar.positive_of_realize_counit Bar.realize_counit_weak

theorem eq_blockMap {A : Type u} [TopologicalSpace A] [UCompactlyGeneratedSpace.{0} A]
    (a b r : C(A,M)) (hr : ∀ x, atLabel (X := sphere 0) (r x) true =
        (atLabel (X := sphere 0) (a x) true).map (block 0) ⊔
        (atLabel (X := sphere 0) (b x) true).map (block 1)) :
    r = blockMap (X := sphere 0) a b := by
  apply ContinuousMap.ext
  intro x
  apply at_injective (X := sphere 0)
  funext y
  change Bool at y
  cases y
  · exact (at_point _).trans (at_point _).symm
  · exact (hr x).trans (at_union (X := sphere 0) (a x) (b x) true).symm

theorem completion : PowerSpec.completion.{u} := by
  obtain ⟨f,hf⟩ := assembly (sphere 0)
  refine completion_of_stabilization f hf ?_ ?_
  · intro A _ _ _ y
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨a,b,z,hz,H⟩ := PowerStableClasses.stableGeneration f hf A y
      have e : z = concatenate y (f.hom.comp b) := ContinuousMap.ext hz
      subst z
      exact ⟨Quotient.mk _ a,Quotient.mk _ b,Quotient.sound H⟩
  · intro A _ _ _
    let := cwCG (A := A)
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b h
    have h' : (f.hom.comp a).Homotopic (f.hom.comp b) := Quotient.exact h
    obtain ⟨c,r,s,H,hr,hs⟩ := PowerStableClasses.stableEquality f hf A a b h'
    rw [eq_blockMap a c r hr,eq_blockMap b c s hs] at H
    exact ⟨Quotient.mk _ c,Quotient.sound H⟩

end IndexGeometry.TOP05.PowerAssembly
