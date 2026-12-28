import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOriginalLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayer
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202.Cellular P202Specs.PrismHomotopy
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.HOriginalLayer
open HCG HReplacements.Spec HLayer C4_2.Spec
open HReplacements (continuous_forgetK continuous_toK continuous_pathSource continuous_constantPath continuous_pathProj)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem replacement : Spec.replacement.{u} := by
  intro E B _ _ _ _ s hs
  let M := mappingPath s
  let w (z : M) := forgetK (forgetK z).val.2
  have hw : Continuous w := continuous_forgetK.comp (continuous_subtype_val.comp continuous_forgetK).snd
  let ev : C(M × I,B) := ⟨fun x => w x.1 x.2,(hw.comp continuous_fst).eval continuous_snd⟩
  obtain ⟨F,h0,h⟩ := hs M ⟨_,ev.continuous.comp continuous_forgetK⟩
    ⟨_,continuous_pathSource s⟩ (fun z => (forgetK z).property.symm)
  let L : C(M × I,E) := ⟨_,F.continuous.comp (HCGMaps.product M I)⟩
  have hl (z : M) (t : I) : s (L (z,t)) = w z t := h z t
  let W (x : M × I) : C(I,B) :=
    ⟨fun t => w x.1 (max x.2 t), (w x.1).continuous.comp (continuous_const.max continuous_id)⟩
  have hc : Continuous W := ContinuousMap.continuous_of_continuous_uncurry _
    ((hw.comp continuous_fst.fst).eval (continuous_fst.snd.max continuous_snd))
  let := HCGMaps.generatedProduct M I
  have start (x : M × I) : W x 0 = s (L x) :=
    (congrArg (w x.1) (max_eq_left (show (0 : I) ≤ x.2 from x.2.property.1))).trans
      (hl x.1 x.2).symm
  let R : C(M × I,M) :=
    ⟨fun x => forgetK.symm ⟨(L x,forgetK.symm (W x)),start x⟩,
      continuous_toK (Continuous.subtype_mk (L.continuous.prodMk (continuous_toK hc)) _)⟩
  have c := continuous_constantPath s
  refine ⟨c,⟨⟨⟨fun z => L (z,1), L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun z => hl z 1, ⟨_,L.continuous.comp ((c.comp continuous_fst).prodMk continuous_snd)⟩,
    fun e => h0 (constantPath s e),fun _ => rfl,fun e t => hl (constantPath s e) t,
    R,?_,?_,?_⟩⟩⟩
  · intro z
    apply forgetK.injective
    apply Subtype.ext
    exact Prod.ext (h0 z) (forgetK.injective (ContinuousMap.ext fun t =>
      congrArg (w z) (max_eq_right (show (0 : I) ≤ t from t.property.1))))
  · intro z
    apply forgetK.injective
    apply Subtype.ext
    exact Prod.ext rfl (forgetK.injective (ContinuousMap.ext fun t =>
      (congrArg (w z) (max_eq_left (show t ≤ (1 : I) from t.property.2))).trans (hl z 1).symm))
  · intro z t
    exact congrArg (w z) (max_eq_right (show t ≤ (1 : I) from t.property.2))

variable {E B X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
  [CWStructure B] {s : C(E,B)} {q : C(X,B)} (p : ℕ) (a : Cell B p)

def onStage (f : C(E,X)) (h : ∀ e, q (f e) = s e) : stage s p ⟶ stage q p where
  map := TopCat.ofHom ⟨fun e => ⟨f e.val,by rw [h]; exact e.property⟩,
    by apply Continuous.subtype_mk; exact (f.continuous.comp continuous_subtype_val)⟩
  mapsTo := fun e he => show q (f e.val) ∈ skeletonLT B p by rw [h]; exact he

def onPull (f : C(E,X)) (h : ∀ e, q (f e) = s e) : pull s p a ⟶ pull q p a where
  map := TopCat.ofHom ⟨fun e => forgetK.symm ⟨(f (forgetK e).val.1,(forgetK e).val.2),
    (h _).trans (forgetK e).property⟩, by
      have c := continuous_subtype_val.comp (continuous_forgetK
        (X := {x : E × ↥(Disk p) // s x.1 = characteristic B p a x.2}))
      exact continuous_toK (((f.continuous.comp c.fst).prodMk c.snd).subtype_mk _)⟩
  mapsTo := fun _ he => he

def stageH (f : stage s p ⟶ stage s p) (L : C(E × I,E))
    (h : ∀ e t, s (L (e,t)) = s e) (h0 : ∀ e, L (e,0) = e)
    (h1 : ∀ e : (stage s p).space, L (e.val,1) = (f.map e).val) : PairHomotopy (𝟙 _) f where
  homotopy := ⟨⟨fun y => ⟨L (y.2.val,y.1),by rw [h]; exact y.2.property⟩,
    by apply Continuous.subtype_mk; exact (L.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))⟩,
    fun e => Subtype.ext (h0 _), fun e => Subtype.ext (h1 e)⟩
  preserves := by
    intro t e
    change s (L (e.val.val,t)) ∈ skeletonLT B p
    rw [h]
    exact e.property

def pullH (f : pull s p a ⟶ pull s p a) (L : C(E × I,E))
    (h : ∀ e t, s (L (e,t)) = s e) (h0 : ∀ e, L (e,0) = e)
    (h1 : ∀ e : (pull s p a).space, (L ((forgetK e).val.1,1),(forgetK e).val.2) = (forgetK (f.map e)).val) :
    PairHomotopy (𝟙 _) f := by
  let D := (pull s p a).space
  let R : C(D × I,D) :=
    ⟨fun y => forgetK.symm ⟨(L ((forgetK y.1).val.1,y.2),(forgetK y.1).val.2),
      (h _ _).trans (forgetK y.1).property⟩, by
      let : CompactlyGeneratedSpace D := HCG.generatedK {x : E × ↥(Disk p) // s x.1 = characteristic B p a x.2}
      let := HCGMaps.generatedProduct D I
      have c : Continuous fun y : D × I => (forgetK y.1).val :=
        continuous_subtype_val.comp (continuous_forgetK.comp continuous_fst)
      exact continuous_toK (((L.continuous.comp (c.fst.prodMk continuous_snd)).prodMk c.snd).subtype_mk _)⟩
  exact ⟨⟨⟨_,R.continuous.comp continuous_swap⟩,
    fun e => forgetK.injective (Subtype.ext (Prod.ext (h0 _) rfl)),
    fun e => forgetK.injective (Subtype.ext (h1 e))⟩,fun _ e => e.property⟩

def project (s : C(E,B)) (p : ℕ) (a : Cell B p) : pull s p a ⟶ stage s p where
  map := TopCat.ofHom ⟨fun x => ⟨(forgetK x).val.1,by
    rw [show s (forgetK x).val.1 = _ from (forgetK x).property]
    exact (diskToSkeleton B CWStructure.boundary_lands p a (forgetK x).val.2).property⟩,
    by apply Continuous.subtype_mk; exact (continuous_subtype_val.comp continuous_forgetK).fst⟩
  mapsTo := by
    intro x hx
    change s (forgetK x).val.1 ∈ skeletonLT B p
    rw [show s (forgetK x).val.1 = _ from (forgetK x).property]
    have hz : (forgetK x).val.2.val ∈ Sphere p := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hx
    exact CWStructure.boundary_lands p a (Set.mem_univ ⟨_,hz⟩)

variable (s)
def endpoint : C(mappingPath s,B) := ⟨_,continuous_pathProj s⟩
abbrev A := pull (endpoint s) p a
abbrev T := diskProduct p (fiber s p a)

theorem genT : CompactlyGeneratedSpace (T s p a).space := by
  let X := fiber s p a
  let Y := bigDisk.{u} p
  let : CompactlyGeneratedSpace (X × Y) :=
    HCGMaps.generatedProduct (hofib s (characteristic B p a (origin p))) (ULift.{u} (Disk p))
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Z _ f test
  have h : Continuous (f ∘ Prod.swap : X × Y → Z) :=
    continuous_from_uCompactlyGeneratedSpace.{u} _ fun K k =>
      test K ⟨_,continuous_swap.comp k.continuous⟩
  exact h.comp continuous_swap

theorem genA : CompactlyGeneratedSpace (A s p a).space :=
  HCG.generatedK {x : mappingPath s × ↥(Disk p) // endpoint s x.1 = characteristic B p a x.2}

def out : T s p a ⟶ A s p a where
  map := TopCat.ofHom ⟨fun y => forgetK.symm ⟨(appendSpoke s p a y.1.down y.2,y.1.down),
    endpoint_appendSpoke s p a _ _⟩, by
      let : CompactlyGeneratedSpace (bigDisk.{u} p × fiber s p a) := genT s p a
      apply continuous_toK
      apply Continuous.subtype_mk
      exact (continuous_appendSpoke s p a).prodMk (continuous_uliftDown.comp continuous_fst)⟩
  mapsTo := fun _ h => h

def z (y : (A s p a).space) := (forgetK y).val.2
def pt (y : (A s p a).space) : hofib s (characteristic B p a (z s p a y)) :=
  forgetK.symm ⟨(forgetK y).val.1,(forgetK y).property⟩
theorem cz : Continuous (z s p a) := (continuous_subtype_val.comp continuous_forgetK).snd
theorem cp : Continuous fun y => (forgetK (pt s p a y)).val :=
  (continuous_subtype_val.comp continuous_forgetK).fst

def back : A s p a ⟶ T s p a where
  map := TopCat.ofHom ⟨fun y => (ULift.up (z s p a y),
    move s (spoke p a (z s p a y)).symm (pt s p a y)), by
      let := genA s p a
      exact (continuous_uliftUp.comp (cz s p a)).prodMk
        (C4_2.continuousFiber s (C4_2.continuousMove s (pt s p a) (cp s p a)
          (jointSpoke p a (cz s p a)).rev))⟩
  mapsTo := fun _ h => h

theorem outQuasi : QuasiIso (relFunctor.map (out s p a)) := by
  apply relative_inverse _ (back s p a)
  · let D := (T s p a).space
    let : CompactlyGeneratedSpace D := genT s p a
    let := HCGMaps.generatedProduct D I
    let b := characteristic B p a (origin p)
    let x : D → hofib s b := fun y => y.2
    have hx : Continuous fun y => (forgetK (x y)).val :=
      continuous_subtype_val.comp (continuous_forgetK.comp continuous_snd)
    have h := (C4_2.jointTrack s x hx).cancel
      (jointSpoke p a (z := fun y : D => y.1.down) (continuous_uliftDown.comp continuous_fst))
    let R (y : D) (l : Path (s (pathSource s (forgetK (x y)).val)) b) : D :=
      (y.1,pack s (pathSource s (forgetK (x y)).val) l)
    have hh : ContinuousMap.HomotopicWith (out s p a ≫ back s p a).map.hom
        (ContinuousMap.id D) (fun f => ∀ y, (f y).1 = y.1) := by
      refine C4_2.realize h R ?_ _ _ (fun _ => rfl) (fun _ => rfl)
        (fun y u : D => u.1 = y.1) (fun _ _ => rfl)
      intro W hW
      exact continuous_fst.fst.prodMk
        (C4_2.continuousFiber (X := D × I) s (C4_2.continuousPack (X := D × I) s
          ((continuous_pathSource s).comp (hx.comp continuous_fst)) hW))
    let H := hh.some
    refine ⟨H.toHomotopy.symm, ?_⟩
    intro t y
    change ‖(H (unitInterval.symm t,y.val)).1.down.val‖ = 1
    rw [show (H (unitInterval.symm t,y.val)).1 = y.val.1 from H.prop' _ _]
    exact y.property
  · let D := (A s p a).space
    let : CompactlyGeneratedSpace D := genA s p a
    let := HCGMaps.generatedProduct D I
    let x := pt s p a
    let b := fun y : D => characteristic B p a (z s p a y)
    have h := (C4_2.jointTrack s x (cp s p a)).cancel (jointSpoke p a (cz s p a)).rev
    simp only [Path.symm_symm] at h
    let R (y : D) (l : Path (s (pathSource s (forgetK (x y)).val)) (b y)) : D :=
      forgetK.symm ⟨((forgetK (pack s (pathSource s (forgetK (x y)).val) l)).val,
        z s p a y),l.target⟩
    have hh : ContinuousMap.HomotopicWith (back s p a ≫ out s p a).map.hom
        (ContinuousMap.id D) (fun f => ∀ y, z s p a (f y) = z s p a y) := by
      refine C4_2.realize h R ?_ _ _ (fun _ => rfl) (fun _ => rfl)
        (fun y u : D => z s p a u = z s p a y) (fun _ _ => rfl)
      intro W hW
      let V (q : D × I) : {y : mappingPath s × ↥(Disk p) // endpoint s y.1 = characteristic B p a y.2} :=
        ⟨((forgetK (pack s (pathSource s (forgetK (x q.1)).val) (W q))).val, z s p a q.1),(W q).target⟩
      refine continuous_toK (g := V) ?_
      unfold V
      apply Continuous.subtype_mk
      exact (C4_2.continuousPack (X := D × I) s
        ((continuous_pathSource s).comp ((cp s p a).comp continuous_fst)) hW).prodMk
          ((cz s p a).comp continuous_fst)
    let H := hh.some
    refine ⟨H.toHomotopy.symm, ?_⟩
    intro t y
    change ‖(z s p a (H (unitInterval.symm t,y.val))).val‖ = 1
    rw [show z s p a (H (unitInterval.symm t,y.val)) = z s p a y.val from H.prop' _ _]
    exact y.property

theorem originalSplits [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    (hs : C1_5.Spec.IsHurewiczFibration.{u,u,u} s) : splits (project s p) := by
  obtain ⟨hc,⟨r⟩⟩ := replacement s hs
  let i : C(E,mappingPath s) := ⟨_,hc⟩
  have hi : ∀ e, endpoint s (i e) = s e := fun _ => rfl
  have hr : ∀ y, s (r.r y) = endpoint s y := r.over
  have hv : QuasiIso (relFunctor.map (onStage p i hi)) :=
    relative_inverse _ (onStage p r.r hr)
      (stageH p _ r.left r.leftOver r.left0 (fun e => r.left1 e.val))
      (stageH p _ r.right r.rightOver r.right0 (fun e => r.right1 e.val))
  have hu (b : Cell B p) : QuasiIso (relFunctor.map (onPull p b i hi)) :=
    relative_inverse _ (onPull p b r.r hr)
      (pullH p b _ r.left r.leftOver r.left0 (fun e => Prod.ext (r.left1 _) rfl))
      (pullH p b _ r.right r.rightOver r.right0 (fun e => Prod.ext (r.right1 _) rfl))
  apply (splits_square (project s p) (project (endpoint s) p)
    (fun b => onPull p b i hi) (onStage p i hi) (fun _ => rfl) hu hv).mpr
  apply (splits_square (diskMap s p) (project (endpoint s) p)
    (out s p) (𝟙 (layer s p)) (fun _ => by rw [Category.comp_id]; rfl)
    (outQuasi s p) (by change QuasiIso (relFunctor.map (𝟙 (layer s p))); rw [relFunctor.map_id]; infer_instance)).mp
  exact geometric s p

open private upgrade from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.EZ

theorem comparison : Spec.comparison.{u} := by
  intro E B _ _ _ _ _ s hs p
  refine ⟨project s p, fun _ _ => rfl, ?_⟩
  let F := fun a => relC (pull s p a)
  let t : ∀ a, F a ⟶ relC (stage s p) := fun a => relFunctor.map (project s p a)
  let iso (n : ℤ) := PreservesCoproduct.iso (eval (ModuleCat.{u} ℤ) (.down ℤ) n) F
  have proj (n : ℤ) : Projective ((∐ F).X n) := by
    let h (i : Cell B p) : Projective ((F i).X n) :=
      P202.RelativeCupProduct.ordinary_relative_projective ℤ (pull s p i) n
    exact Projective.of_iso (iso n).symm (inferInstanceAs (Projective (∐ fun i => (F i).X n)))
  have neg (n : ℤ) (hn : n < 0) : IsZero ((∐ F).X n) := by
    refine IsZero.of_iso ?_ (iso n)
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro i
    exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (pull s p i) n hn).1.eq_of_src _ _
  let hrel (n : ℤ) := P202.RelativeCupProduct.ordinary_relative_projective ℤ (stage s p) n
  have hq : QuasiIso (Sigma.desc t) := originalSplits s p hs
  obtain ⟨e,he⟩ := upgrade ℤ neg
    (fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (stage s p) n hn).1) (Sigma.desc t)
  have hi (a) : Sigma.ι F a ≫ e.hom = t a := by rw [he, Sigma.ι_comp_desc]
  intro D
  constructor
  · intro g
    refine ⟨e.inv ≫ Sigma.desc g,fun a => ?_⟩
    have h := (e.homotopyHomInvId.compRightId (Sigma.desc g)).compLeft (Sigma.ι F a)
    rw [Category.assoc, ← Category.assoc, hi, Sigma.ι_comp_desc] at h
    exact ⟨h⟩
  · intro h k hk
    have H : Nonempty (Homotopy (e.hom ≫ h) (e.hom ≫ k)) := by
      apply sumHomotopy
      intro a
      rw [← Category.assoc, ← Category.assoc, hi]
      exact (hk a).some
    have w := H.some.compLeft e.inv
    rw [← Category.assoc, ← Category.assoc] at w
    exact ⟨(e.homotopyInvHomId.compRightId h).symm.trans
      (w.trans (e.homotopyInvHomId.compRightId k))⟩

end JointTopology.Homotopy.HOriginalLayer
