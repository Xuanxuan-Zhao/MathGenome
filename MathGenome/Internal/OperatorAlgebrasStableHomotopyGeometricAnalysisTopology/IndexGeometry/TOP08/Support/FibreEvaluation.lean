import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreStableCone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreThomTower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreFilteredPairing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreCellularPages

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily ThomFamilies FibreEvaluationSpec
open FibreStableCone (lift_stage track_up lat0 lat1 axis extMap extLat nil curve build
  curve_cont curve_axis reverse up up_lat cyl0 cyl1 cyl_axis factor null_boundary
  clip clip_zero clip_one clip_val)
universe u
variable {X : TopCat.{u}} {D E : Sectioned X} {A : Set X}

def induced (f : MapRel D E A) : BasedMap D.reduced E.reduced :=
  descend D (E.collapse.comp f.map) fun x =>
    (congrArg E.collapse (f.based x)).trans (section_mk E x)

theorem induced_track {f g : MapRel D E A} (h : Track f g) :
    (induced f).hom.HomotopicRel (induced g).hom {D.reduced.point} := by
  obtain ⟨H,h₀,h₁,_,hs,_⟩ := h
  let v := plusInterval (Z := D.total) (U := E.reduced.space)
    (E.collapse.comp H) E.reduced.point
  let w : C(I × D.reduced,E.reduced) := liftInterval (r := D.SectionRel) v (by
    intro t _ _ h
    cases h with
    | sectionPt x => exact (congrArg E.collapse (hs t x)).trans (section_mk E x))
  refine ⟨⟨⟨w,?_,?_⟩,?_⟩⟩
  · exact sectionInd D rfl (fun z => congrArg E.collapse (h₀ z))
  · exact sectionInd D rfl (fun z => congrArg E.collapse (h₁ z))
  · rintro i _ (rfl : _ = D.reduced.point)
    rfl

theorem induced_raise {f : MapRel D E A} {g : MapRel D.suspend E.suspend A}
    (h : Raises f g) : Suspends (D := D) (E := E) (induced f) (induced g) := by
  intro e e' he he' lat lat' z
  have pt : e' (induced g D.suspend.reduced.point) =
      suspMap (induced f) (e D.suspend.reduced.point) := by
    rw [BasedMap.point_eq,he',he,BasedMap.point_eq]
  induction z using sectionInd D.suspend with
  | pt => exact pt
  | mk z =>
    induction z using Quot.ind with
    | _ a =>
      rcases a with x|⟨t,z⟩
      · change e' (induced g (D.suspend.collapse (D.suspend.sec x))) = _
        rw [section_mk]
        exact pt.trans (congrArg (fun a => suspMap (induced f) (e a)) (section_mk D.suspend x).symm)
      · change e' (E.suspend.collapse (g.map (D.latitude (t,z)))) =
          suspMap (induced f) (e (D.suspend.collapse (D.latitude (t,z))))
        rw [h,lat',lat,suspMap_mk]
        rfl

def evaluate (D E : Sectioned X) (A : Set X) : Stable D E A → ThomClasses D E :=
  Quot.lift (fun p : Rep D E A => Quot.mk (ThomMove D E) ⟨p.1,induced p.2⟩) (by
    intro _ _ h
    cases h with
    | track h => exact Quot.sound (.track (induced_track h))
    | raise h => exact Quot.sound (.raise (induced_raise h)))

theorem evaluation : FibreEvaluationSpec.evaluation.{u} := by
  intro X D E A
  refine ⟨lift_stage,evaluate D E A,?_⟩
  intro n f
  exact ⟨induced f,rfl,fun _ => rfl,fun z hz =>
    (congrArg (stage E n).collapse (f.vanishes z hz)).trans (section_mk _ _)⟩

variable (D) (B : BasedSpace.{u})

lemma axis_zero {b : B} {z : D.reduced} (h : b = B.point ∨ z = D.reduced.point) :
    smashPair B D.reduced b z = (parameterSmash B D.reduced).point :=
  Quot.sound ⟨h,.inl rfl⟩

def unpack : BasedMap (tensor D B).reduced (parameterSmash B D.reduced) := by
  let v : C(B × D.total,parameterSmash B D.reduced) :=
    ⟨fun p => smashPair B D.reduced p.1 (D.collapse p.2),
      continuous_quot_mk.comp (continuous_fst.prodMk (D.collapse.continuous.comp continuous_snd))⟩
  refine descend _ ⟨Quot.lift (Sum.elim (fun _ => (parameterSmash B D.reduced).point) v) ?_,
    continuous_quot_lift _ (continuous_sumElim.mpr ⟨continuous_const,v.continuous⟩)⟩ (fun _ => rfl)
  intro _ _ h
  cases h with
  | base z => exact axis_zero D B (.inl rfl)
  | sec b x => exact axis_zero D B (.inr (section_mk D x))

variable [LocallyCompactSpace B]

def pack : BasedMap (parameterSmash B D.reduced) (tensor D B).reduced := by
  let F := tensor D B
  let v := F.collapse.comp (pair D B)
  let w : C(B × (D.total ⊕ (PUnit : Type u)),F.reduced) :=
    ⟨fun z => z.2.elim (fun a => v (z.1,a)) (fun _ => F.reduced.point),
      ((continuous_sumElim.2 ⟨v.continuous,continuous_const⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,a|a⟩ <;> rfl)⟩
  have law (b : B) (x y) (h : D.SectionRel x y) : w (b,x) = w (b,y) := by
    cases h with
    | sectionPt x =>
      exact (congrArg F.collapse (show pair D B (b,D.sec x) = F.sec x from
        Quot.sound (.sec b x))).trans (section_mk F x)
  let m : C(B × D.reduced,F.reduced) :=
    ⟨fun p => Quot.lift (fun a => w (p.1,a)) (law p.1) p.2,
      isQuotientMap_quot_mk.continuous_lift_prod_right w.continuous⟩
  have zero (z : B × D.reduced) (h : z.1 = B.point ∨ z.2 = D.reduced.point) :
      m z = F.reduced.point := by
    rcases z with ⟨b,z⟩
    change b = B.point ∨ z = D.reduced.point at h
    rcases h with rfl|rfl
    · induction z using sectionInd D with
      | pt => rfl
      | mk z =>
        exact (congrArg F.collapse (show pair D B (B.point,z) = F.sec (D.proj z) from
          Quot.sound (.base z))).trans (section_mk F _)
    · rfl
  exact ⟨⟨Quot.lift m (fun a b h => (zero a h.1).trans (zero b h.2).symm),
    continuous_quot_lift _ m.continuous⟩,rfl⟩

theorem parameterLaw : FibreEvaluationSpec.parameterLaw.{u} := by
  intro X D B h
  let e : (tensor D B).reduced ≃ₜ parameterSmash B D.reduced :=
    ⟨⟨unpack D B,pack D B,by
      intro z
      induction z using sectionInd (tensor D B) with
      | pt => rfl
      | mk z =>
        induction z using Quot.ind with
        | _ a =>
          rcases a with x|⟨b,z⟩
          · exact (section_mk (tensor D B) x).symm
          · rfl,by
      intro z
      induction z using Quot.ind with
      | _ a =>
        rcases a with ⟨b,z⟩
        induction z using sectionInd D with
        | pt => exact (axis_zero D B (b := b) (.inr rfl)).symm
        | mk => rfl⟩,(unpack D B).hom.continuous,(pack D B).hom.continuous⟩
  exact ⟨e,rfl,fun _ _ => rfl⟩

section Witness
variable {D E : Sectioned X} {A : Set X}

def conditions (D E : Sectioned X) (A : Set X) (m : C(D.total,E.total)) : Prop :=
  (∀ z, E.proj (m z) = D.proj z) ∧ (∀ x, m (D.sec x) = E.sec x) ∧
  (∀ z, D.proj z ∈ A → m z = E.sec (D.proj z))

theorem track_iff {f g : MapRel D E A} :
    Track f g ↔ f.map.HomotopicWith g.map (conditions D E A) := by
  constructor
  · rintro ⟨H,h,k,l,m,n⟩
    exact ⟨⟨⟨H,h,k⟩,fun t => ⟨l t,m t,n t⟩⟩⟩
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap,H.map_zero_left,H.map_one_left,
      fun t => (H.prop t).1,fun t => (H.prop t).2.1,fun t => (H.prop t).2.2⟩

def nextRep (p : Rep D E A) : Rep D E A := ⟨p.1+1,(lift_stage p.2).choose⟩

lemma sameRefl (p : Rep D E A) : SameStage D E A p p :=
  .related (track_iff.mpr (.refl _ ⟨p.2.over,p.2.based,p.2.vanishes⟩))

lemma sameTrans {p q r : Rep D E A} (h : SameStage D E A p q) (k : SameStage D E A q r) :
    SameStage D E A p r := by
  cases h with
  | related h =>
    cases k with
    | related k => exact .related (track_iff.mpr ((track_iff.mp h).trans (track_iff.mp k)))

lemma sameIter {p q : Rep D E A} (h : SameStage D E A p q) (n : ℕ) :
    SameStage D E A (nextRep^[n] p) (nextRep^[n] q) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    generalize nextRep^[n] p = a, nextRep^[n] q = b at ih ⊢
    cases ih with
    | related k => exact .related (track_up k (lift_stage _).choose_spec (lift_stage _).choose_spec)

def common (D E : Sectioned X) (A : Set X) : Setoid (Rep D E A) where
  r p q := ∃ i j : ℕ, SameStage D E A (nextRep^[i] p) (nextRep^[j] q)
  iseqv := by
    refine ⟨fun p => ⟨0,0,sameRefl p⟩,?_,?_⟩
    · rintro p q ⟨i,j,h⟩
      refine ⟨j,i,?_⟩
      generalize nextRep^[i] p = a, nextRep^[j] q = b at h ⊢
      cases h with
      | related k => exact .related (track_iff.mpr (track_iff.mp k).symm)
    · rintro p q r ⟨i,j,h⟩ ⟨k,l,h'⟩
      refine ⟨k+i,j+l,?_⟩
      rw [Function.iterate_add_apply,Function.iterate_add_apply]
      have hh := sameIter h k
      rw [← Function.iterate_add_apply nextRep k j, Nat.add_comm k j,
        Function.iterate_add_apply] at hh
      exact sameTrans hh (sameIter h' j)

lemma mkIter (p : Rep D E A) (i : ℕ) :
    Quot.mk (Move D E A) p = Quot.mk (Move D E A) (nextRep^[i] p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Quot.sound (.raise (lift_stage _).choose_spec))

lemma common_witness {a b : Rep D E A}
    (eq : Quot.mk (Move D E A) a = Quot.mk _ b) : (common D E A).r a b := by
  let π : Stable D E A → Quotient (common D E A) := Quot.lift (Quotient.mk _) (by
    intro p q h
    apply Quotient.sound
    cases h with
    | track h => exact ⟨0,0,.related h⟩
    | @raise n f g h =>
      have hf : Track f f := track_iff.mpr (.refl _ ⟨f.over,f.based,f.vanishes⟩)
      exact ⟨1,0,.related (track_up hf (lift_stage f).choose_spec h)⟩)
  exact Quotient.exact (s := common D E A) (congrArg π eq)

theorem finiteWitness : FibreEvaluationSpec.finiteWitness.{u} := by
  intro X D E A
  refine ⟨nextRep,fun _ f => ⟨_,(lift_stage f).choose_spec,rfl⟩,?_⟩
  intro p q
  constructor
  · exact common_witness
  · rintro ⟨i,j,h⟩
    refine (mkIter p i).trans (Eq.trans ?_ (mkIter q j).symm)
    generalize nextRep^[i] p = a, nextRep^[j] q = b at h ⊢
    cases h with
    | related k => exact Quot.sound (.track k)

end Witness

theorem relativeEvaluation : FibreEvaluationSpec.relativeEvaluation.{u} := by
  intro X D A
  let S := restrict D A
  let j := descend S (U := D.reduced)
    (D.collapse.comp ⟨fun z => z.val,continuous_subtype_val⟩) (fun x => section_mk D x.val)
  refine ⟨j,fun _ => rfl,?_⟩
  intro E f h
  let v := plusInterval (Z := S.total) (U := E.reduced.space)
    (E.collapse.comp h.H) E.reduced.point
  let w : C(I × S.reduced,E.reduced) := liftInterval (r := S.SectionRel) v (by
    intro t _ _ r
    cases r with
    | sectionPt x => exact (congrArg E.collapse (h.axis t x)).trans (section_mk E _))
  have h₀ (z : S.reduced) : w (0,z) = induced f (j z) := by
    induction z using sectionInd S with
    | pt => rfl
    | mk z => exact congrArg E.collapse (h.start z)
  have h₁ (z : S.reduced) : w (1,z) = E.reduced.point := by
    induction z using sectionInd S with
    | pt => rfl
    | mk z => exact (congrArg E.collapse (h.finish z)).trans (section_mk E _)
  exact ⟨TOP05.Cofiber.glue j (induced f) w h₀ h₁ (fun _ => rfl),
    fun _ => rfl,fun _ _ => rfl⟩

namespace Pinch
variable {D E : Sectioned X} {A : Set X}
open unitInterval
set_option maxHeartbeats 800000

lemma contFamily (F : I → MapRel D.suspend E A)
    (h : Continuous (fun z : (I × D.total) × I => (F z.1.1).map (D.latitude (z.2,z.1.2)))) :
    Continuous (fun z : I × D.suspend.total => (F z.1).map z.2) := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  have hw : Continuous (fun z : I × I × D.total =>
      (F z.1).map (D.latitude (z.2.1,z.2.2))) :=
    h.comp ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst)
  apply ((continuous_sumElim.mpr ⟨E.sec.continuous.comp continuous_snd,hw⟩).comp
    Homeomorph.prodSumDistrib.continuous).congr
  rintro ⟨t,x|z⟩
  · exact ((F t).based x).symm
  · rfl

lemma familyTrack (F : I → MapRel D E A)
    (h : Continuous (fun z : I × D.total => (F z.1).map z.2)) :
    Track (F 0) (F 1) :=
  ⟨⟨_,h⟩,fun _ => rfl,fun _ => rfl,fun i => (F i).over,
    fun i => (F i).based,fun i => (F i).vanishes⟩

lemma asFamily {f g : MapRel D E A} (h : Track f g) :
    ∃ F : I → MapRel D E A, F 0 = f ∧ F 1 = g ∧
      Continuous (fun z : I × D.total => (F z.1).map z.2) := by
  obtain ⟨H,h₀,h₁,ho,hs,hv⟩ := h
  exact ⟨fun i => ⟨⟨fun z => H (i,z),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ho i,hs i,hv i⟩,extMap h₀,extMap h₁,H.continuous⟩

def join (f g : MapRel D.suspend E A) : MapRel D.suspend E A :=
  build D E A (fun z => (curve f z).trans (curve g z))
    (Path.trans_continuous_family _ (curve_cont f) _ (curve_cont g))
    (by
      intro z t
      rw [Path.trans_apply]
      split
      · exact f.over (D.latitude (_,z))
      · exact g.over (D.latitude (_,z)))
    (by
      intro x t
      rw [Path.trans_apply]
      split
      · exact curve_axis f _ _
      · exact curve_axis g _ _)
    (by
      intro z hz t
      rw [Path.trans_apply]
      split
      · exact f.vanishes (D.latitude (_,z)) hz
      · exact g.vanishes (D.latitude (_,z)) hz)

lemma join_lat (f g : MapRel D.suspend E A) (t : I) (z : D.total) :
    (join f g).map (D.latitude (t,z)) =
      if (t : ℝ) ≤ 1/2 then f.map (D.latitude (Set.projIcc 0 1 zero_le_one (2*t),z))
      else g.map (D.latitude (Set.projIcc 0 1 zero_le_one (2*t-1),z)) := rfl

lemma join_track {f g a b : MapRel D.suspend E A} (h : Track f a) (k : Track g b) :
    Track (join f g) (join a b) := by
  obtain ⟨F,rfl,rfl,hF⟩ := asFamily h
  obtain ⟨G,rfl,rfl,hG⟩ := asFamily k
  apply familyTrack (fun t => join (F t) (G t))
  apply contFamily (fun t => join (F t) (G t))
  have hc : Continuous (fun z : (I × D.total) × I => (z.1.1,D.latitude (z.2,z.1.2))) :=
    continuous_fst.fst.prodMk (D.latitude.continuous.comp (continuous_snd.prodMk continuous_fst.snd))
  exact Path.trans_continuous_family (fun z : I × D.total => curve (F z.1) z.2)
    (hF.comp hc) (fun z : I × D.total => curve (G z.1) z.2) (hG.comp hc)

def basePath : Path (0 : I) 1 := ⟨.id _,rfl,rfl⟩

lemma retime (f g h : MapRel D.suspend E A) {a b : I}
    {p q : Path a b} (H : p.Homotopy q)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hg : ∀ t z, g.map (D.latitude (t,z)) = f.map (D.latitude (p t,z)))
    (hh : ∀ t z, h.map (D.latitude (t,z)) = f.map (D.latitude (q t,z))) :
    Track g h := by
  have endpoint (z : D.total) (i : I) (hi : i = 0 ∨ i = 1) :
      curve f z i = E.sec (D.proj z) := by
    rcases hi with rfl|rfl
    · exact (curve f z).source
    · exact (curve f z).target
  let P (s : I) (z : D.total) : Path (E.sec (D.proj z)) (E.sec (D.proj z)) :=
    ⟨(curve f z).toContinuousMap.comp (H.eval s).toContinuousMap,
      (congrArg (curve f z) (H.source s)).trans (endpoint z _ ha),
      (congrArg (curve f z) (H.target s)).trans (endpoint z _ hb)⟩
  let F (s : I) := build D E A (P s)
    ((curve_cont f).comp (continuous_fst.prodMk ((H.eval s).continuous.comp continuous_snd)))
    (fun z t => f.over (D.latitude (H (s,t),z)))
    (fun x t => curve_axis f x (H (s,t)))
    (fun z hz t => f.vanishes (D.latitude (H (s,t),z)) hz)
  have h₀ : g = F 0 := by
    apply extLat
    intro t z
    change _ = f.map (D.latitude (H (0,t),z))
    rw [show H (0,t) = p t from H.map_zero_left t,hg]
  have h₁ : h = F 1 := by
    apply extLat
    intro t z
    change _ = f.map (D.latitude (H (1,t),z))
    rw [show H (1,t) = q t from H.map_one_left t,hh]
  rw [h₀,h₁]
  apply familyTrack F
  apply contFamily F
  exact (curve_cont f).comp (continuous_fst.snd.prodMk
    (H.continuous.comp (continuous_fst.fst.prodMk continuous_snd)))

lemma right_unit (f : MapRel D.suspend E A) :
    Track (join f (nil _ _ _)) f := by
  apply retime f _ _ (Path.Homotopy.transRefl basePath) (.inl rfl) (.inr rfl) _ (fun _ _ => rfl)
  intro t z
  change ((curve f z).trans (Path.refl _)) t = curve f z ((basePath.trans (Path.refl _)) t)
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  · exact (curve f z).target.symm

lemma left_unit (f : MapRel D.suspend E A) :
    Track (join (nil _ _ _) f) f := by
  apply retime f _ _ (Path.Homotopy.reflTrans basePath) (.inl rfl) (.inr rfl) _ (fun _ _ => rfl)
  intro t z
  change ((Path.refl _).trans (curve f z)) t = curve f z (((Path.refl _).trans basePath) t)
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact (curve f z).source.symm
  · rfl

lemma cancel (f : MapRel D.suspend E A) :
    Track (nil _ _ _) (join f (reverse f)) := by
  refine retime f _ _ (Path.Homotopy.reflTransSymm basePath) (.inl rfl) (.inl rfl)
    (fun _ z => (curve f z).source.symm) ?_
  intro t z
  change ((curve f z).trans (curve f z).symm) t = curve f z ((basePath.trans basePath.symm) t)
  rw [Path.trans_apply,Path.trans_apply]
  split <;> rfl

def slice (D : Sectioned X) (s : I) : MapRel D D.suspend ∅ :=
  ⟨⟨fun z => D.latitude (s,z), D.latitude.continuous.comp
    (continuous_const.prodMk continuous_id)⟩,fun _ => rfl,axis D s,fun _ h => h.elim⟩

lemma slice_end (D : Sectioned X) (s : I) (hs : s = 0 ∨ s = 1) (z : D.suspend.total) :
    (up (slice D s)).map z = D.suspend.suspend.sec (D.suspend.proj z) := by
  induction z using Quot.ind with
  | _ w =>
    rcases w with x|⟨t,z⟩
    · exact (up (slice D s)).based x
    · refine (up_lat (slice D s) t z).trans ?_
      change D.suspend.latitude (t,D.latitude (s,z)) = D.suspend.suspend.sec (D.proj z)
      rcases hs with rfl|rfl
      · rw [lat0,axis]
      · rw [lat1,axis]

def swap (D : Sectioned X) : MapRel D.suspend.suspend D.suspend.suspend ∅ := by
  let F := fun s => up (slice D s)
  have hc : Continuous (fun z : I × D.suspend.total => (F z.1).map z.2) := by
    apply contFamily F
    refine (D.suspend.latitude.continuous.comp (continuous_snd.prodMk
      (D.latitude.continuous.comp continuous_fst))).congr ?_
    intro z
    exact (up_lat (slice D z.1.1) z.2 z.1.2).symm
  let p (z : D.suspend.total) : Path (D.suspend.suspend.sec (D.suspend.proj z))
      (D.suspend.suspend.sec (D.suspend.proj z)) :=
    ⟨⟨fun s => (F s).map z,hc.comp (continuous_id.prodMk continuous_const)⟩,
      slice_end D 0 (.inl rfl) z,slice_end D 1 (.inr rfl) z⟩
  exact build _ _ ∅ p (hc.comp continuous_swap) (fun z t => (F t).over z)
    (fun x t => (F t).based x) (fun _ h => h.elim)

def turn (f : MapRel D.suspend.suspend E A) : MapRel D.suspend.suspend E A :=
  ⟨f.map.comp (swap D).map,fun z => (f.over _).trans ((swap D).over z),
    fun x => (congrArg f.map ((swap D).based x)).trans (f.based x),
    fun z h => (f.vanishes _ (by rw [(swap D).over]; exact h)).trans
      (congrArg E.sec ((swap D).over z))⟩

lemma turn_lat (f : MapRel D.suspend.suspend E A) (s t : I) (z : D.total) :
    (turn f).map (D.suspend.latitude (s,D.latitude (t,z))) =
      f.map (D.suspend.latitude (t,D.latitude (s,z))) :=
  congrArg f.map (up_lat (slice D s) t z)

lemma turn_track {f g : MapRel D.suspend.suspend E A} (h : Track f g) :
    Track (turn f) (turn g) := by
  obtain ⟨F,rfl,rfl,hF⟩ := asFamily h
  exact familyTrack (fun t => turn (F t))
    (hF.comp (continuous_fst.prodMk ((swap D).map.continuous.comp continuous_snd)))

lemma extSq {f g : MapRel D.suspend.suspend E A}
    (h : ∀ s t z, f.map (D.suspend.latitude (s,D.latitude (t,z))) =
      g.map (D.suspend.latitude (s,D.latitude (t,z)))) : f = g := by
  apply extLat
  intro s z
  induction z using Quot.ind with
  | _ w =>
    rcases w with x|⟨t,z⟩
    · change f.map (D.suspend.latitude (s,D.suspend.sec x)) =
        g.map (D.suspend.latitude (s,D.suspend.sec x))
      rw [axis,f.based,g.based]
    · exact h s t z

def horizontal (f g : MapRel D.suspend.suspend E A) := turn (join (turn f) (turn g))

lemma horizontal_lat (f g : MapRel D.suspend.suspend E A) (s t : I) (z : D.total) :
    (horizontal f g).map (D.suspend.latitude (s,D.latitude (t,z))) =
      if (t : ℝ) ≤ 1/2 then f.map (D.suspend.latitude
        (s,D.latitude (Set.projIcc 0 1 zero_le_one (2*t),z)))
      else g.map (D.suspend.latitude (s,D.latitude (Set.projIcc 0 1 zero_le_one (2*t-1),z))) := by
  unfold horizontal
  rw [turn_lat,join_lat,turn_lat,turn_lat]

lemma interchange (f g h k : MapRel D.suspend.suspend E A) :
    horizontal (join f g) (join h k) = join (horizontal f h) (horizontal g k) := by
  apply extSq
  intro s t z
  rw [horizontal_lat,join_lat,join_lat,join_lat,horizontal_lat,horizontal_lat]
  split_ifs <;> rfl

lemma up_join (f g : MapRel D.suspend E A) :
    up (join f g) = horizontal (up f) (up g) := by
  apply extSq
  intro s t z
  rw [horizontal_lat,up_lat,up_lat,up_lat,join_lat]
  split <;> rfl

def rel (D E : Sectioned X) (A : Set X) : Setoid (MapRel D E A) where
  r := Track
  iseqv := ⟨fun f => track_iff.mpr (.refl _ ⟨f.over,f.based,f.vanishes⟩),
    fun h => track_iff.mpr (track_iff.mp h).symm,
    fun h k => track_iff.mpr ((track_iff.mp h).trans (track_iff.mp k))⟩

abbrev Classes (D E : Sectioned X) (A : Set X) := Quotient (rel D E A)
def mk (f : MapRel D E A) : Classes D E A := Quotient.mk _ f

def vertical (x y : Classes D.suspend E A) : Classes D.suspend E A :=
  Quotient.liftOn₂ x y (fun f g => mk (join f g))
    (fun _ _ _ _ h k => Quotient.sound (join_track h k))

def across (x y : Classes D.suspend.suspend E A) : Classes D.suspend.suspend E A :=
  Quotient.liftOn₂ x y (fun f g => mk (horizontal f g))
    (fun _ _ _ _ h k => Quotient.sound (turn_track (join_track (turn_track h) (turn_track k))))

lemma vUnit : EckmannHilton.IsUnital (vertical (D := D) (E := E) (A := A)) (mk (nil _ _ _)) := by
  refine ⟨{ left_id := ?_, right_id := ?_ }⟩
  · intro x
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (left_unit f)
  · intro x
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (right_unit f)

lemma turn_turn (f : MapRel D.suspend.suspend E A) : turn (turn f) = f := by
  apply extSq
  intro s t z
  rw [turn_lat,turn_lat]

lemma hUnit : EckmannHilton.IsUnital (across (D := D) (E := E) (A := A)) (mk (nil _ _ _)) := by
  have ez : turn (nil D.suspend.suspend E A) = nil _ _ _ :=
    extMap fun z => congrArg E.sec ((swap D).over z)
  refine ⟨{ left_id := ?_, right_id := ?_ }⟩
  · intro x
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    change mk (turn (join (turn (nil _ _ _)) (turn f))) = mk f
    rw [ez]
    exact (show mk _ = mk (turn (turn f)) from
      Quotient.sound (turn_track (left_unit (turn f)))).trans (congrArg mk (turn_turn f))
  · intro x
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    change mk (turn (join (turn f) (turn (nil _ _ _)))) = mk f
    rw [ez]
    exact (show mk _ = mk (turn (turn f)) from
      Quotient.sound (turn_track (right_unit (turn f)))).trans (congrArg mk (turn_turn f))

lemma exchange (a b c d : Classes D.suspend.suspend E A) :
    across (vertical a b) (vertical c d) = vertical (across a c) (across b d) := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep a
  obtain ⟨g,rfl⟩ := Quotient.exists_rep b
  obtain ⟨h,rfl⟩ := Quotient.exists_rep c
  obtain ⟨k,rfl⟩ := Quotient.exists_rep d
  exact congrArg mk (interchange f g h k)

lemma sameOp : (across (D := D) (E := E) (A := A)) = vertical :=
  EckmannHilton.mul hUnit vUnit exchange

@[instance_reducible] def doubleGroup (D E : Sectioned X) (A : Set X) :
    AddCommGroup (Classes D.suspend.suspend E A) := by
  letI : AddZeroClass (Classes D.suspend.suspend E A) :=
    { add := vertical
      zero := mk (nil _ _ _)
      zero_add := vUnit.left_id
      add_zero := vUnit.right_id }
  letI : AddCommMonoid (Classes D.suspend.suspend E A) :=
    EckmannHilton.addCommMonoid hUnit exchange
  have hi (x : Classes D.suspend.suspend E A) : ∃ y, y + x = 0 := by
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    refine ⟨mk (reverse f),?_⟩
    rw [add_comm]
    exact (show mk (nil _ _ _) = mk (join f (reverse f)) from Quotient.sound (cancel f)).symm
  letI : Neg (Classes D.suspend.suspend E A) := ⟨fun x => (hi x).choose⟩
  exact { (inferInstance : AddCommMonoid (Classes D.suspend.suspend E A)) with
    neg := fun x => (hi x).choose
    zsmul := zsmulRec
    neg_add_cancel := fun x => (hi x).choose_spec }

variable (D E : Sectioned X) (A : Set X)
def Level (n : ℕ) := Classes (stage D (n+2)) (stage E (n+2)) A
instance levelGroup (n : ℕ) : AddCommGroup (Level D E A n) :=
  doubleGroup (stage D n) (stage E (n+2)) A

def step (n : ℕ) : Level D E A n →+ Level D E A (n+1) where
  toFun x := Quotient.liftOn (s := rel (stage D (n+2)) (stage E (n+2)) A) x
    (fun f => mk (up f))
    (fun f g h => Quotient.sound (track_up h (lift_stage f).choose_spec (lift_stage g).choose_spec))
  map_zero' := by
    change mk (up (nil (stage D (n+2)) (stage E (n+2)) A)) = mk (nil _ _ _)
    apply congrArg mk
    apply extLat
    intro t z
    rw [up_lat]
    exact axis _ t _
  map_add' := by
    intro x y
    obtain ⟨f,rfl⟩ := Quotient.exists_rep (s := rel (stage D (n+2)) (stage E (n+2)) A) x
    obtain ⟨g,rfl⟩ := Quotient.exists_rep (s := rel (stage D (n+2)) (stage E (n+2)) A) y
    change mk (up (join f g)) = vertical (mk (up f)) (mk (up g))
    erw [up_join f g,← sameOp (D := stage D (n+1))]
    rfl

def transition (i j : ℕ) (h : i ≤ j) : Level D E A i →+ Level D E A j :=
  Nat.leRec (motive := fun n _ => Level D E A i →+ Level D E A n)
    (AddMonoidHom.id _) (fun {n} _ f => (step D E A n).comp f) h

lemma trans_id (i) (x : Level D E A i) : transition D E A i i le_rfl x = x := by
  unfold transition
  rw [Nat.leRec_self]
  rfl

lemma trans_step {i j} (h : i ≤ j) (x : Level D E A i) :
    transition D E A i (j+1) (Nat.le.step h) x = step D E A j (transition D E A i j h x) := by
  unfold transition
  rw [Nat.leRec_succ]
  rfl

instance directed : DirectedSystem (Level D E A) (transition D E A · · ·) := by
  constructor
  · exact fun {_} => trans_id D E A _
  · intro k j i hij hjk x
    induction hjk with
    | refl => exact trans_id D E A _ _
    | step h ih => rw [trans_step D E A h,trans_step D E A (hij.trans h),ih]

abbrev Limit := DirectLimit (Level D E A) (transition D E A)

def inc (i : ℕ) (x : Level D E A i) : Limit D E A := ⟦⟨i,x⟩⟧

lemma inc_step (i) (x : Level D E A i) :
    inc D E A (i+1) (step D E A i x) = inc D E A i x := by
  have h := DirectLimit.mk_apply (f := transition D E A) i (i+1) x (Nat.le_succ i)
  erw [trans_step D E A (le_refl i),trans_id] at h
  exact h

def into (n : ℕ) (f : MapRel (stage D n) (stage E n) A) : Limit D E A :=
  inc D E A n (mk (up (up f)))

lemma into_up (n : ℕ) (f : MapRel (stage D n) (stage E n) A) :
    into D E A (n+1) (up f) = into D E A n f :=
  inc_step D E A n (mk (up (up f)))

def encode : Stable D E A → Limit D E A :=
  Quot.lift (fun p : Rep D E A => into D E A p.1 p.2) (by
    intro p q h
    cases h with
    | @track n f g h =>
      have k : Track (up f) (up g) := track_up h (lift_stage _).choose_spec (lift_stage _).choose_spec
      exact congrArg (inc D E A n) (Quotient.sound (track_up k (lift_stage _).choose_spec
        (lift_stage _).choose_spec))
    | @raise n f g h =>
      have e : g = up f := extLat (fun t z => (h t z).trans (up_lat f t z).symm)
      subst g
      exact (into_up D E A n f).symm)

def fromLevel (i : ℕ) (x : Level D E A i) : Stable D E A :=
  Quotient.liftOn (s := rel (stage D (i+2)) (stage E (i+2)) A) x
    (cls (D := D) (E := E) (i+2)) (fun _ _ h => Quot.sound (.track h))

lemma from_step (i : ℕ) (x : Level D E A i) :
    fromLevel D E A i x = fromLevel D E A (i+1) (step D E A i x) := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep (s := rel (stage D (i+2)) (stage E (i+2)) A) x
  exact Quot.sound (.raise (lift_stage f).choose_spec)

def decode : Limit D E A → Stable D E A :=
  DirectLimit.lift (transition D E A) (fromLevel D E A) (by
    intro i j h x
    induction h with
    | refl => rw [trans_id]
    | step h ih => rw [trans_step D E A h]; exact ih.trans (from_step D E A _ _))

lemma encode_late (i : ℕ) (f : MapRel (stage D (i+2)) (stage E (i+2)) A) :
    encode D E A (cls (D := D) (E := E) (i+2) f) = inc D E A i (mk f) :=
  (inc_step D E A (i+1) (step D E A i (mk f))).trans (inc_step D E A i (mk f))

def comparison : Stable D E A ≃ Limit D E A where
  toFun := encode D E A
  invFun := decode D E A
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ p =>
      rcases p with ⟨n,f⟩
      symm
      exact (show cls (D := D) (E := E) n f = cls (D := D) (E := E) (n+1) (up f)
        from Quot.sound (.raise (lift_stage f).choose_spec)).trans
          (Quot.sound (.raise (lift_stage (up f)).choose_spec))
  right_inv := by
    intro x
    obtain ⟨i,y,rfl⟩ := DirectLimit.exists_eq_mk (transition D E A) x
    obtain ⟨f,rfl⟩ := Quotient.exists_rep (s := rel (stage D (i+2)) (stage E (i+2)) A) y
    exact encode_late D E A i f

@[instance_reducible] def stableGroup := (comparison D E A).addCommGroup

lemma up_nil : up (nil D E A) = nil _ _ _ := by
  apply extLat
  intro t z
  rw [up_lat]
  exact axis _ t _

lemma zero_formula (n : ℕ) :
    cls (D := D) (E := E) n (nil (stage D n) (stage E n) A) = (stableGroup D E A).zero := by
  change _ = (comparison D E A).symm 0
  apply (comparison D E A).injective
  rw [Equiv.apply_symm_apply]
  change inc D E A n (mk (up (up (nil (stage D n) (stage E n) A)))) = 0
  erw [up_nil,up_nil]
  exact (DirectLimit.zero_def (f := transition D E A) n).symm

lemma sum_formula (n : ℕ) (f g : MapRel (stage D (n+2)) (stage E (n+2)) A) :
    (stableGroup D E A).add (cls (D := D) (E := E) (n+2) f)
      (cls (D := D) (E := E) (n+2) g) = cls (D := D) (E := E) (n+2) (join f g) := by
  change (comparison D E A).symm ((comparison D E A) (cls (D := D) (E := E) (n+2) f) + (comparison D E A) (cls (D := D) (E := E) (n+2) g)) = _
  apply (comparison D E A).injective
  rw [Equiv.apply_symm_apply]
  exact ((congrArg₂ (· + ·) (encode_late D E A n f) (encode_late D E A n g)).trans
    (DirectLimit.add_def (f := transition D E A) n (mk f) (mk g))).trans
      (encode_late D E A n (join f g)).symm

end Pinch

theorem group_law {X : TopCat.{u}} (D E : Sectioned X) (A : Set X) :
    GroupLaw D E A (Pinch.stableGroup D E A) := by
  constructor
  · intro n f hf
    have he : f = nil _ _ _ := extMap hf
    subst f
    exact Pinch.zero_formula D E A n
  · intro n f g
    exact ⟨Pinch.join f g,Pinch.sum_formula D E A n f g,Pinch.join_lat f g⟩

theorem sectionGroups : FibreEvaluationSpec.sectionGroups.{u} :=
  fun D E A => ⟨_,group_law D E A⟩

namespace Towers
open Pinch
open P202.Cellular
attribute [local instance] stableGroup
set_option maxHeartbeats 900000

variable {D E F G : Sectioned X} {A B C : Set X}

def liftMap (v : MapRel E F ∅) : ∀ n, MapRel (stage E n) (stage F n) ∅
  | 0 => v
  | n+1 => up (liftMap v n)

def post (h : B ⊆ A) (v : MapRel E F ∅) (f : MapRel D E A) : MapRel D F B :=
  ⟨v.map.comp f.map,fun z => (v.over _).trans (f.over z),
    fun x => (congrArg v.map (f.based x)).trans (v.based x),
    fun z hz => (congrArg v.map (f.vanishes z (h hz))).trans (v.based _)⟩

lemma post_track (h : B ⊆ A) (v : MapRel E F ∅) {f g : MapRel D E A}
    (k : Track f g) : Track (post h v f) (post h v g) := by
  obtain ⟨H,rfl,rfl,hH⟩ := asFamily k
  exact familyTrack (fun i => post h v (H i)) (v.map.continuous.comp hH)

def pushFn (D : Sectioned X) (h : B ⊆ A) (v : MapRel E F ∅) : Stable D E A → Stable D F B :=
  Quot.lift (fun p : Rep D E A =>
    cls (D := D) (E := F) p.1 (post h (liftMap v p.1) p.2)) (by
      intro p q r
      cases r with
      | track k => exact Quot.sound (.track (post_track _ _ k))
      | @raise n f g k =>
        apply Quot.sound
        apply Move.raise
        intro t z
        change (up (liftMap v n)).map (g.map ((stage D n).latitude (t,z))) = _
        rw [k,up_lat]
        rfl)

lemma pair_late (x y : Stable D E A) :
    ∃ (n : ℕ) (f g : MapRel (stage D (n+2)) (stage E (n+2)) A),
      x = cls (D := D) (E := E) (n+2) f ∧ y = cls (D := D) (E := E) (n+2) g := by
  obtain ⟨n,f,g,h,k⟩ := DirectLimit.exists_eq_mk₂ (transition D E A)
    (encode D E A x) (encode D E A y)
  obtain ⟨f,rfl⟩ := Quotient.exists_rep (s := rel (stage D (n+2)) (stage E (n+2)) A) f
  obtain ⟨g,rfl⟩ := Quotient.exists_rep (s := rel (stage D (n+2)) (stage E (n+2)) A) g
  exact ⟨n,f,g,(Pinch.comparison D E A).injective (h.trans (encode_late D E A n f).symm),
    (Pinch.comparison D E A).injective (k.trans (encode_late D E A n g).symm)⟩

lemma post_join (h : B ⊆ A) (v : MapRel E F ∅) (f g : MapRel D.suspend E A) :
    post h v (Pinch.join f g) = Pinch.join (post h v f) (post h v g) := by
  apply extLat
  intro t z
  change v.map ((Pinch.join f g).map (D.latitude (t,z))) = _
  rw [join_lat,join_lat]
  split <;> rfl

def push (D : Sectioned X) (h : B ⊆ A) (v : MapRel E F ∅) : Stable D E A →+ Stable D F B where
  toFun := pushFn D h v
  map_zero' := by
    have ez : cls (D := D) (E := E) 0 (nil D E A) = 0 := zero_formula D E A 0
    rw [← ez]
    exact (group_law D F B).1 0 (post h v (nil D E A)) (fun z => v.based (D.proj z))
  map_add' := by
    intro x y
    obtain ⟨n,f,g,rfl,rfl⟩ := pair_late x y
    change pushFn D h v ((stableGroup D E A).add _ _) =
      (stableGroup D F B).add (cls (D := D) (E := F) (n+2) (post h (liftMap v (n+2)) f))
        (cls (D := D) (E := F) (n+2) (post h (liftMap v (n+2)) g))
    rw [sum_formula,sum_formula]
    exact congrArg (cls (D := D) (E := F) (n+2)) (post_join h (liftMap v (n+2)) f g)

def ops : Operations.{u} where
  group := stableGroup
  law := group_law
  liftMap := liftMap
  start _ := rfl
  step v n := (lift_stage (liftMap v n)).choose_spec
  push {_} D {_ _ _ _} h v := push D h v
  formula {_} _D {_ _ _ _} h v n f := ⟨post h (liftMap v n) f,rfl,fun _ => rfl⟩

lemma lift_id (E : Sectioned X) (n : ℕ) : liftMap (ident E) n = ident (stage E n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [liftMap,ih]
    apply extLat
    exact fun t z => up_lat _ t z

lemma lift_comp (v : MapRel E F ∅) (w : MapRel F G ∅) (n : ℕ) :
    liftMap (post (Set.Subset.refl ∅) w v) n =
      post (Set.Subset.refl ∅) (liftMap w n) (liftMap v n) :=
  extMap (FibreSectionModel.Layer.lift_comp ops w v n)

lemma push_id (x : Stable D E A) : push D (Set.Subset.refl A) (ident E) x = x := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n,f⟩
    change cls (D := D) (E := E) n (post _ (liftMap (ident E) n) f) = _
    rw [lift_id]
    exact congrArg (cls (D := D) (E := E) n) (show post (Set.Subset.refl A)
      (ident (stage E n)) f = f from extMap fun _ => rfl)

lemma push_comp (h : B ⊆ A) (k : C ⊆ B) (v : MapRel E F ∅) (w : MapRel F G ∅)
    (x : Stable D E A) :
    push D k w (push D h v x) = push D (k.trans h) (post (Set.Subset.refl ∅) w v) x := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n,f⟩
    change _ = cls (D := D) (E := G) n (post (k.trans h)
      (liftMap (post (Set.Subset.refl ∅) w v) n) f)
    rw [lift_comp]
    rfl

lemma sk_mono [CWStructure X] {i j : ℤ} (h : i ≤ j) : skeleton X i ⊆ skeleton X j := by
  intro x hx
  obtain ⟨n,hn,hc⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨n,hn.trans h,hc⟩

lemma sk_neg [CWStructure X] {i : ℤ} (h : i < 0) : skeleton X i = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨n,hn,_⟩ := Set.mem_iUnion₂.mp hx
  omega

def secImage (D E : Sectioned X) (S : Set X) : AddSubgroup (Stable D E ∅) :=
  (push D (Set.empty_subset S) (ident E)).range

lemma sec_anti (D E : Sectioned X) {S T : Set X} (h : S ⊆ T) :
    secImage D E T ≤ secImage D E S := by
  rintro _ ⟨x,rfl⟩
  refine ⟨push D h (ident E) x,?_⟩
  exact push_comp h (Set.empty_subset S) (ident E) (ident E) x

lemma sec_full (D E : Sectioned X) : secImage D E ∅ = ⊤ := by
  apply top_unique
  exact fun x _ => ⟨x,push_id x⟩

lemma sec_trivial (D E : Sectioned X) {S : Set X} (h : ∀ x, x ∈ S) : secImage D E S = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  have he : x = 0 := by
    induction x using Quot.ind with
    | _ p =>
      rcases p with ⟨n,f⟩
      exact (group_law D E S).1 n f (fun z => f.vanishes z (h _))
  rw [he,map_zero]
  exact zero_mem _

variable {Y : TopCat.{u}} (p : C(Y,X)) (U : Sectioned pt.{u}) (m : ℕ)

def thomImage (S : Set X) : AddSubgroup (Stable U (stage (atPt (space p)) m) ∅) :=
  (push U (Set.Subset.refl ∅) (liftMap (ptMap (thomIn p S)) m)).range

lemma thom_mono {S T : Set X} (h : S ⊆ T) :
    thomImage p U m S ≤ thomImage p U m T := by
  rintro _ ⟨x,rfl⟩
  let v := (Skeletal.changeStage p h).map
  have eq : (thomIn p T).comp v = thomIn p S :=
    (ThomFamilies.functorial.2 (Skeletal.changeStage p h) (Skeletal.attach p T)).symm
  refine ⟨push U (Set.Subset.refl ∅) (liftMap (ptMap v) m) x,?_⟩
  change push U (Set.Subset.refl ∅) (liftMap (ptMap (thomIn p T)) m)
    (push U _ _ x) = push U (Set.Subset.refl ∅) (liftMap (ptMap (thomIn p S)) m) x
  erw [push_comp,← lift_comp,← eq]
  rfl

end Towers

namespace ReductionMaps
open Pinch
attribute [local instance] stableGroup
set_option maxHeartbeats 900000
variable {D E : Sectioned X} {A : Set X}

structure PointModel (U : BasedSpace.{u}) (F : Sectioned pt.{u}) where
  e : U ≃ₜ F.total
  based : e U.point = F.sec .unit

variable {U : BasedSpace.{u}} {F : Sectioned pt.{u}}

def suspendModel (m : PointModel U F) : PointModel (suspension U) F.suspend := by
  let V := based F.suspend.total (F.suspend.sec .unit)
  let out : BasedMap (suspension U) V :=
    suspDesc ⟨fun z => F.latitude (z.1,m.e z.2),
      F.latitude.continuous.comp (continuous_fst.prodMk (m.e.continuous.comp continuous_snd))⟩
      (by
        rintro ⟨t,z⟩ (h|h|h)
        · change t = 0 at h
          subst t
          exact lat0 (m.e z)
        · change t = 1 at h
          subst t
          exact lat1 (m.e z)
        · change z = U.point at h
          subst z
          exact (congrArg (fun a => F.latitude (t,a)) m.based).trans (axis F t _))
  let v : C(I × F.total,suspension U) :=
    ⟨fun z => suspMk U z.1 (m.e.symm z.2),
      (continuous_suspMk _).comp (continuous_fst.prodMk (m.e.symm.continuous.comp continuous_snd))⟩
  let back : C(F.suspend.total,suspension U) :=
    ⟨Quot.lift (Sum.elim (fun _ => (suspension U).point) v) (by
      intro _ _ h
      cases h with
      | left z => exact suspMk_eq_point (X := U) (x := m.e.symm z) (.inl rfl)
      | right z => exact suspMk_eq_point (X := U) (x := m.e.symm z) (.inr (.inl rfl))
      | axis t x =>
        exact suspMk_eq_point (X := U) (t := t) (x := m.e.symm (F.sec x))
          (.inr (.inr (m.e.symm_apply_eq.mpr m.based.symm)))),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨continuous_const,v.continuous⟩)⟩
  refine ⟨⟨⟨out,back,?_,?_⟩,out.hom.continuous,back.continuous⟩,out.point_eq⟩
  · intro z
    induction z using TOP05.Cofiber.susInd U with
    | h t z => exact congrArg (suspMk U t) (m.e.symm_apply_apply z)
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with x|⟨t,z⟩
      · exact out.point_eq
      · exact congrArg (fun a => F.latitude (t,a)) (m.e.apply_symm_apply z)

def model (D : Sectioned X) : ∀ n, PointModel (stage D n).reduced (reducedStage D n)
  | 0 => ⟨Homeomorph.refl _,rfl⟩
  | n+1 => ⟨(FibreModel.suspEquiv (stage D n)).trans (suspendModel (model D n)).e,
      (suspendModel (model D n)).based⟩

def reduction (D : Sectioned X) : Reduction D where
  e n := (model D n).e
  zero _ := rfl
  based n := (model D n).based
  lat _ _ _ := rfl

variable (r : Reduction D) (s : Reduction E)

def conjugate (n : ℕ) (f : MapRel (stage D n) (stage E n) A) :
    MapRel (reducedStage D n) (reducedStage E n) ∅ where
  map := ⟨fun z => s.e n (induced f ((r.e n).symm z)), (s.e n).continuous.comp ((induced f).hom.continuous.comp (r.e n).symm.continuous)⟩
  «over» _ := rfl
  based x := by
    change s.e n (induced f ((r.e n).symm ((reducedStage D n).sec .unit))) = _
    rw [← r.based, Homeomorph.symm_apply_apply, BasedMap.point_eq,s.based]
  vanishes _ h := h.elim

lemma conjugate_apply (n : ℕ) (f : MapRel (stage D n) (stage E n) A) (z) :
    (conjugate r s n f).map (r.e n z) = s.e n (induced f z) := by
  change s.e n (induced f ((r.e n).symm (r.e n z))) = _
  rw [Homeomorph.symm_apply_apply]

lemma conjugate_track (n : ℕ) {f g : MapRel (stage D n) (stage E n) A} (h : Track f g) :
    Track (conjugate r s n f) (conjugate r s n g) := by
  obtain ⟨H⟩ := induced_track h
  let w : C(I × (reducedStage D n).total,(reducedStage E n).total) :=
    ⟨fun z => s.e n (H (z.1,(r.e n).symm z.2)),
      (s.e n).continuous.comp (H.continuous.comp (continuous_fst.prodMk
        ((r.e n).symm.continuous.comp continuous_snd)))⟩
  refine ⟨w,fun z => congrArg (s.e n) (H.map_zero_left _),
    fun z => congrArg (s.e n) (H.map_one_left _),fun _ _ => rfl,?_,fun _ _ h => h.elim⟩
  intro t x
  change s.e n (H (t,(r.e n).symm ((reducedStage D n).sec .unit))) = _
  rw [← r.based,Homeomorph.symm_apply_apply,H.eq_fst t (Set.mem_singleton _),
    BasedMap.point_eq,s.based]

lemma lat_apply (n : ℕ) (f : MapRel (stage D (n+1)) (stage E (n+1)) A) (t : I)
    (z : (stage D n).total) :
    (conjugate r s (n+1) f).map ((reducedStage D n).latitude
      (t,r.e n ((stage D n).collapse z))) =
      s.e (n+1) ((stage E (n+1)).collapse (f.map ((stage D n).latitude (t,z)))) := by
  rw [← r.lat]
  exact conjugate_apply r s _ f _

lemma reduced_ind (n : ℕ) {P : (reducedStage D n).total → Prop}
    (base : P ((reducedStage D n).sec .unit))
    (mk : ∀ z, P (r.e n ((stage D n).collapse z))) (w) : P w := by
  obtain ⟨z,rfl⟩ := (r.e n).surjective w
  induction z using sectionInd (stage D n) with
  | pt => rw [r.based]; exact base
  | mk z => exact mk z

lemma conjugate_raise (n : ℕ) {f : MapRel (stage D n) (stage E n) A}
    {g : MapRel (stage D (n+1)) (stage E (n+1)) A} (h : Raises f g) :
    Raises (conjugate r s n f) (conjugate r s (n+1) g) := by
  intro t w
  induction w using reduced_ind r n with
  | base =>
    change (conjugate r s (n+1) g).map ((reducedStage D n).latitude
      (t,(reducedStage D n).sec .unit)) = _
    rw [axis, (conjugate r s n f).based,axis]
    exact (conjugate r s (n+1) g).based _
  | mk z =>
    erw [lat_apply,h,s.lat,conjugate_apply]
    rfl

lemma conjugate_join (n : ℕ) (f g : MapRel (stage D (n+1)) (stage E (n+1)) A) :
    conjugate r s (n+1) (Pinch.join f g) =
      Pinch.join (conjugate r s (n+1) f) (conjugate r s (n+1) g) := by
  apply extLat
  intro t w
  induction w using reduced_ind r n with
  | base =>
    rw [axis]
    exact ((conjugate r s (n+1) (Pinch.join f g)).based _).trans
      ((Pinch.join (conjugate r s (n+1) f) (conjugate r s (n+1) g)).based _).symm
  | mk z =>
    erw [lat_apply,join_lat,join_lat,lat_apply,lat_apply]
    split <;> rfl

def descendStable (A : Set X) : Stable D E A → Stable (atPt D.reduced) (atPt E.reduced) ∅ :=
  Quot.lift (fun p : Rep D E A => cls (D := atPt D.reduced) (E := atPt E.reduced)
    p.1 (conjugate r s p.1 p.2)) (by
      intro _ _ h
      cases h with
      | track h => exact Quot.sound (.track (conjugate_track r s _ h))
      | raise h => exact Quot.sound (.raise (conjugate_raise r s _ h)))

lemma descend_add (x y : Stable D E A) :
    descendStable r s A (x+y) = descendStable r s A x + descendStable r s A y := by
  obtain ⟨n,f,g,rfl,rfl⟩ := Towers.pair_late x y
  change descendStable r s A ((stableGroup D E A).add _ _) =
    (stableGroup (atPt D.reduced) (atPt E.reduced) ∅).add
      (cls (D := atPt D.reduced) (E := atPt E.reduced) (n+2) (conjugate r s (n+2) f))
      (cls (D := atPt D.reduced) (E := atPt E.reduced) (n+2) (conjugate r s (n+2) g))
  rw [sum_formula,sum_formula]
  exact congrArg (cls (D := atPt D.reduced) (E := atPt E.reduced) (n+2))
    (conjugate_join r s (n+1) f g)

private lemma zero_aux {M : Type*} [AddCommGroup M] (x : M) (h : x = x+x) : x = 0 :=
  add_left_cancel (h.symm.trans (add_zero x).symm)

def hom (A : Set X) : Stable D E A →+ Stable (atPt D.reduced) (atPt E.reduced) ∅ where
  toFun := descendStable r s A
  map_add' := descend_add r s
  map_zero' := by
    have h := descend_add r s (0 : Stable D E A) 0
    rw [zero_add] at h
    exact zero_aux _ h

end ReductionMaps

namespace Puppe
open Pinch Towers FibreCone
attribute [local instance] stableGroup
set_option maxHeartbeats 700000
variable {U D E W : Sectioned X}

abbrev comp (f : MapRel D E ∅) (v : MapRel U D ∅) :=
  post (Set.Subset.refl ∅) f v

lemma pre_track (v : MapRel U D ∅) {f g : MapRel D E ∅} (h : Track f g) :
    Track (comp f v) (comp g v) := by
  obtain ⟨F,rfl,rfl,hF⟩ := asFamily h
  exact familyTrack (fun t => comp (F t) v)
    (hF.comp (continuous_fst.prodMk (v.map.continuous.comp continuous_snd)))

lemma lift_pre (v : MapRel U D ∅) {f : MapRel D E ∅}
    {g : MapRel D.suspend E.suspend ∅} (h : Raises f g) :
    Raises (comp f v) (comp g (up v)) := by
  intro t z
  change g.map ((up v).map (U.latitude (t,z))) = _
  rw [up_lat,h]
  rfl

def preRep (v : MapRel U D ∅) (p : Rep D E ∅) : Rep U E ∅ :=
  ⟨p.1,comp p.2 (liftMap v p.1)⟩

def preFn (E : Sectioned X) (v : MapRel U D ∅) : Stable D E ∅ → Stable U E ∅ :=
  Quot.lift (fun p => Quot.mk _ (preRep v p)) (by
    intro p q h
    cases h with
    | @track n f g h => exact Quot.sound (.track (pre_track (liftMap v n) h))
    | @raise n f g h => exact Quot.sound (.raise (lift_pre (liftMap v n) h)))

lemma pre_join (v : MapRel U D ∅) (f g : MapRel D.suspend E ∅) :
    comp (Pinch.join f g) (up v) = Pinch.join (comp f (up v)) (comp g (up v)) := by
  apply extLat
  intro t z
  change (Pinch.join f g).map ((up v).map (U.latitude (t,z))) = _
  rw [up_lat,join_lat,join_lat]
  split
  · exact congrArg f.map (up_lat v _ z).symm
  · exact congrArg g.map (up_lat v _ z).symm

def pre (E : Sectioned X) (v : MapRel U D ∅) : Stable D E ∅ →+ Stable U E ∅ where
  toFun := preFn E v
  map_zero' := by
    have ez : cls (D := D) (E := E) 0 (nil D E ∅) = 0 := zero_formula D E ∅ 0
    rw [← ez]
    exact (group_law U E ∅).1 0 (comp (nil D E ∅) v) (fun z => congrArg E.sec (v.over z))
  map_add' := by
    intro x y
    obtain ⟨n,f,g,rfl,rfl⟩ := pair_late x y
    change preFn E v ((stableGroup D E ∅).add _ _) =
      (stableGroup U E ∅).add (cls (D := U) (E := E) (n+2) (comp f (liftMap v (n+2))))
        (cls (D := U) (E := E) (n+2) (comp g (liftMap v (n+2))))
    rw [sum_formula,sum_formula]
    exact congrArg (cls (D := U) (E := E) (n+2)) (pre_join (liftMap v (n+1)) f g)

def action : Precomposition ops.{u} where
  pre := pre
  formula _E v n f := ⟨comp f (liftMap v n),rfl,fun _ => rfl⟩

lemma pre_comp (v : MapRel U D ∅) (w : MapRel D W ∅) (x : Stable W E ∅) :
    pre E v (pre E w x) = pre E (comp w v) x :=
  (FibreSectionModel.Layer.pre_comp ops action E w v x).symm

lemma pre_zero (v : MapRel U D ∅) (h : Track v (nil _ _ _)) (x : Stable D E ∅) :
    pre E v x = 0 := by
  have aux (n : ℕ) : Track (liftMap v n) (nil _ _ _) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      exact track_up ih (lift_stage _).choose_spec (fun t z => (axis (stage D n) t _).symm)
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n,f⟩
    have e : comp f (nil (stage U n) (stage D n) ∅) = nil _ _ _ :=
      extMap fun z => f.based _
    refine Eq.trans ?_ (zero_formula U E ∅ n)
    apply Quot.sound
    apply Move.track
    rw [← e]
    exact post_track (Set.Subset.refl ∅) f (aux n)

lemma pre_next (v : MapRel U D ∅) (p : Rep D E ∅) :
    preRep v (nextRep p) = nextRep (preRep v p) := by
  rcases p with ⟨n,f⟩
  have e : comp (up f) (up (liftMap v n)) = up (comp f (liftMap v n)) :=
    extLat (fun t z => (lift_pre (liftMap v n) (lift_stage f).choose_spec t z).trans
      (up_lat _ t z).symm)
  exact congrArg (fun g => Sigma.mk (β := fun i => MapRel (stage U i) (stage E i) ∅) (n+1) g) e

lemma pre_iter (v : MapRel U D ∅) (p : Rep D E ∅) (k : ℕ) :
    preRep v (nextRep^[k] p) = nextRep^[k] (preRep v p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pre_next,ih]

lemma nil_iter (U E : Sectioned X) (k : ℕ) :
    nextRep^[k] (⟨0,nil U E ∅⟩ : Rep U E ∅) =
      ⟨k,nil (stage U k) (stage E k) ∅⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    exact congrArg (fun g => Sigma.mk (β := fun i => MapRel (stage U i) (stage E i) ∅)
      (k+1) g) (up_nil _ _ _)

lemma null_rep (v : MapRel U D ∅) (x : Stable D E ∅) (hx : pre E v x = 0) :
    ∃ (n : ℕ) (f : MapRel (stage D n) (stage E n) ∅),
      x = cls (D := D) (E := E) n f ∧ Track (comp f (liftMap v n)) (nil _ _ _) := by
  induction x using Quot.ind with
  | _ p =>
    have h : Quot.mk (Move U E ∅) (preRep v p) = Quot.mk _ ⟨0,nil U E ∅⟩ :=
      hx.trans (zero_formula U E ∅ 0).symm
    obtain ⟨i,j,k⟩ := common_witness h
    rw [← pre_iter,nil_iter] at k
    have e := mkIter p i
    generalize nextRep^[i] p = w at e k
    rcases w with ⟨n,f⟩
    refine ⟨n,f,e,?_⟩
    unfold preRep at k
    cases k with
    | related t => exact t

lemma extension (v : MapRel U D ∅) (f : MapRel D E ∅)
    (h : Track (comp f v) (nil _ _ _)) :
    ∃ g : MapRel (cone v) E ∅, comp g (incl v) = f := by
  obtain ⟨H,h₀,h₁,ho,hs,_⟩ := h
  exact ⟨FibreSectionModel.Layer.fromCone v f H h₀ h₁ hs ho,extMap (fun _ => rfl)⟩

lemma susp_cone (v : MapRel U D ∅) :
    ∃ e : MapRel (cone v).suspend (cone (up v)) ∅,
      comp e (up (incl v)) = incl (up v) := by
  obtain ⟨a,_,ha,_⟩ := FibreSectionModel.Layer.interchange v (up v) (lift_stage v).choose_spec
  exact ⟨a,extLat fun t z => (congrArg a.map (up_lat (incl v) t z)).trans (ha t z)⟩

lemma compare (v : MapRel U D ∅) (n : ℕ) :
    ∃ e : MapRel (stage (cone v) n) (cone (liftMap v n)) ∅,
      comp e (liftMap (incl v) n) = incl (liftMap v n) := by
  induction n with
  | zero => exact ⟨ident _,extMap (fun _ => rfl)⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨a,ha⟩ := susp_cone (liftMap v n)
    refine ⟨comp a (up e),?_⟩
    have hh : comp (up e) (up (liftMap (incl v) n)) = up (incl (liftMap v n)) := by
      rw [← he]
      exact extLat (fun t z => (lift_pre _ (lift_stage e).choose_spec t z).trans
        (up_lat _ t z).symm)
    change comp a (comp (up e) (up (liftMap (incl v) n))) = incl (up (liftMap v n))
    rw [hh,ha]

lemma exact_pre (v : MapRel U D ∅) (x : Stable D E ∅) :
    pre E v x = 0 ↔ ∃ y, pre E (incl v) y = x := by
  constructor
  · intro hx
    obtain ⟨n,f,rfl,hf⟩ := null_rep v x hx
    obtain ⟨g,hg⟩ := extension (liftMap v n) f hf
    obtain ⟨e,he⟩ := compare v n
    refine ⟨cls (D := cone v) (E := E) n (comp g e),?_⟩
    change cls (D := D) (E := E) n (comp g (comp e (liftMap (incl v) n))) = _
    rw [he,hg]
  · rintro ⟨y,rfl⟩
    rw [pre_comp]
    exact pre_zero _ ⟨cyl v,cyl0 v,cyl1 v,fun _ _ => rfl,cyl_axis v,fun _ _ h => h.elim⟩ y

lemma boundary_zero (v : MapRel U D ∅) (x : Stable U.suspend E ∅) :
    pre E (incl v) (pre E (boundary v) x) = 0 := by
  rw [pre_comp]
  exact pre_zero _ (show Track (nil D U.suspend ∅) (nil _ _ _) from (rel _ _ _).refl _) x

lemma pre_homotopic {v w : MapRel U D ∅} (h : Track v w) (x : Stable D E ∅) :
    pre E v x = pre E w x :=
  FibreSectionModel.Layer.pre_track ops action E h x

variable (v : MapRel U D ∅)

lemma exact_cone (x : Stable (cone v) E ∅) :
    pre E (incl v) x = 0 ↔ ∃ y, pre E (boundary v) y = x := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := (exact_pre (incl v) x).mp h
    obtain ⟨w,hw⟩ := factor v
    exact ⟨pre E w y,(pre_comp (boundary v) w y).trans (pre_homotopic hw y).symm⟩
  · rintro ⟨y,rfl⟩
    exact boundary_zero v y

abbrev rotated := cone (boundary v)

def rotate : MapRel D.suspend (rotated v) ∅ := by
  let p (z : D.total) : Path ((rotated v).sec (D.proj z)) ((rotated v).sec (D.proj z)) :=
    ⟨⟨fun t => cyl (boundary v) (t,(incl v).map z),
      (cyl _).continuous.comp (continuous_id.prodMk continuous_const)⟩,
      cyl0 (boundary v) ((incl v).map z),cyl1 (boundary v) ((incl v).map z)⟩
  exact build D (rotated v) ∅ p
    ((cyl _).continuous.comp (continuous_snd.prodMk ((incl v).map.continuous.comp continuous_fst)))
    (fun _ _ => rfl) (fun x t => cyl_axis (boundary v) t x) (fun _ h => h.elim)

def turnSquare (a s : I) (z : U.total) :=
  cyl (boundary v) (clip (2*a) * s,cyl v (clip (2-2*a) * s,z))

lemma square_cont :
    Continuous (fun p : (I × U.total) × I => turnSquare v p.1.1 p.2 p.1.2) := by
  have hc : Continuous clip := continuous_projIcc (h := zero_le_one)
  unfold turnSquare
  exact (cyl (boundary v)).continuous.comp
    (((hc.comp (by fun_prop)).mul continuous_snd).prodMk
      ((cyl v).continuous.comp (((hc.comp (by fun_prop)).mul continuous_snd).prodMk continuous_fst.snd)))

lemma square_zero (a : I) (z : U.total) :
    turnSquare v a 0 z = (rotated v).sec (U.proj z) := by
  unfold turnSquare
  rw [mul_zero,mul_zero,cyl0,cyl0]
  exact congrArg (rotated v).sec (v.over z)

lemma square_one (a : I) (z : U.total) :
    turnSquare v a 1 z = (rotated v).sec (U.proj z) := by
  unfold turnSquare
  rw [mul_one,mul_one]
  by_cases h : 1 ≤ 2*(a : ℝ)
  · rw [show clip (2*a) = 1 from Set.projIcc_of_right_le _ h,cyl1]
    rfl
  · have k : 1 ≤ 2-2*(a : ℝ) := by linarith
    rw [show clip (2-2*a) = 1 from Set.projIcc_of_right_le _ k,cyl1,cyl_axis]

lemma square_axis (a s : I) (x : X) :
    turnSquare v a s (U.sec x) = (rotated v).sec x := by
  unfold turnSquare
  rw [cyl_axis,cyl_axis]

lemma rotation : Track (incl (boundary v)) (comp (rotate v) (up v)) := by
  let p (a : I) (z : U.total) :
      Path ((rotated v).sec (U.proj z)) ((rotated v).sec (U.proj z)) :=
    ⟨⟨fun s => turnSquare v a s z,(square_cont v).comp
      ((continuous_const.prodMk continuous_const).prodMk continuous_id)⟩,
      square_zero v a z,square_one v a z⟩
  let F (a : I) := build U (rotated v) ∅ (p a) ((square_cont v).comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
    (fun _ _ => rfl) (fun x s => square_axis v a s x) (fun _ h => h.elim)
  have h₂ : clip 2 = 1 := Set.projIcc_of_right_le _ (by norm_num)
  have h₀ : incl (boundary v) = F 0 := by
    apply extLat
    intro s z
    change _ = turnSquare v 0 s z
    unfold turnSquare
    rw [show ((0 : I) : ℝ) = 0 from rfl,mul_zero,sub_zero,clip_zero,h₂,zero_mul,one_mul,cyl0]
    rfl
  have h₁ : comp (rotate v) (up v) = F 1 := by
    apply extLat
    intro s z
    change (rotate v).map ((up v).map (U.latitude (s,z))) = turnSquare v 1 s z
    unfold turnSquare
    rw [show ((1 : I) : ℝ) = 1 from rfl,mul_one,sub_self,clip_zero,h₂,zero_mul,one_mul,cyl0,up_lat]
    rfl
  rw [h₀,h₁]
  exact familyTrack F (contFamily F (square_cont v))

lemma exact_susp (x : Stable U.suspend E ∅) :
    pre E (boundary v) x = 0 ↔ ∃ y, pre E (up v) y = x := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := (exact_pre (boundary v) x).mp h
    exact ⟨pre E (rotate v) y,(pre_comp (up v) (rotate v) y).trans
      (pre_homotopic (rotation v) y).symm⟩
  · rintro ⟨y,rfl⟩
    rw [pre_comp]
    exact pre_zero _ (null_boundary v) y

end Puppe

end IndexGeometry.TOP08.FibreEvaluation

end

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily ThomFamilies FibreEvaluationSpec
open FibreStableCone (lift_stage track_up lat0 lat1 axis extMap extLat nil curve build
  curve_cont curve_axis reverse up up_lat cyl0 cyl1 cyl_axis factor null_boundary
  clip clip_zero clip_one clip_val)
universe u
variable {X : TopCat.{u}} {D E F G : Sectioned X} {A : Set X}

namespace Shift
open Pinch Towers Puppe
attribute [local instance] stableGroup
set_option maxHeartbeats 500000

lemma relabel_track (a : D = F) (b : E = G) {f g : MapRel D E A} (h : Track f g) :
    Track (renameMap a b f) (renameMap a b g) := by
  cases a; cases b; exact h

lemma relabel_up (a : D = F) (b : E = G) (f : MapRel D E A) :
    renameMap (congrArg Sectioned.suspend a) (congrArg Sectioned.suspend b) (up f) =
      up (renameMap a b f) := by
  cases a; cases b; rfl

lemma relabel_join (a : D = F) (b : E = G) (f g : MapRel D.suspend E A) :
    renameMap (congrArg Sectioned.suspend a) b (Pinch.join f g) =
      Pinch.join (renameMap (congrArg Sectioned.suspend a) b f)
        (renameMap (congrArg Sectioned.suspend a) b g) := by
  cases a; cases b; rfl

lemma relabel_twice (a : D = F) (b : E = G) (f : MapRel D E A) :
    renameMap a.symm b.symm (renameMap a b f) = f := by
  cases a; cases b; rfl

lemma up_eq {f : MapRel D E A} {g : MapRel D.suspend E.suspend A} (h : Raises f g) :
    g = up f := extLat (fun t z => (h t z).trans (up_lat f t z).symm)

def down (D E : Sectioned X) (A : Set X) :
    Stable D.suspend E.suspend A → Stable D E A :=
  Quot.lift (fun p : Rep D.suspend E.suspend A =>
    cls (D := D) (E := E) (p.1+1) (renameMap (tail_eq D p.1) (tail_eq E p.1) p.2)) (by
    intro _ _ h
    cases h with
    | @track n f g h => exact Quot.sound (.track (relabel_track _ _ h))
    | @raise n f g h =>
      have he : renameMap (tail_eq D (n+1)) (tail_eq E (n+1)) g =
          up (renameMap (tail_eq D n) (tail_eq E n) f) := by
        rw [up_eq h]
        exact relabel_up (tail_eq D n) (tail_eq E n) f
      apply Quot.sound
      apply Move.raise
      rw [he]
      exact (lift_stage _).choose_spec)

def forward (D E : Sectioned X) (A : Set X) :
    Stable D E A → Stable D.suspend E.suspend A :=
  Quot.lift (fun p : Rep D E A =>
    cls (D := D.suspend) (E := E.suspend) p.1
      (renameMap (tail_eq D p.1).symm (tail_eq E p.1).symm (up p.2))) (by
    intro _ _ h
    cases h with
    | @track n f g h =>
      exact Quot.sound (.track (relabel_track _ _ (track_up h (lift_stage _).choose_spec
        (lift_stage _).choose_spec)))
    | @raise n f g h =>
      have he : renameMap (tail_eq D (n+1)).symm (tail_eq E (n+1)).symm (up g) =
          up (renameMap (tail_eq D n).symm (tail_eq E n).symm (up f)) := by
        rw [up_eq h]
        exact relabel_up (tail_eq D n).symm (tail_eq E n).symm (up f)
      apply Quot.sound
      apply Move.raise
      rw [he]
      exact (lift_stage _).choose_spec)

def equiv (D E : Sectioned X) (A : Set X) :
    Stable D.suspend E.suspend A ≃+ Stable D E A where
  toFun := down D E A
  invFun := forward D E A
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ p =>
      rcases p with ⟨n,f⟩
      symm
      apply Quot.sound
      apply Move.raise
      have h : renameMap (tail_eq D (n+1)).symm (tail_eq E (n+1)).symm
          (up (renameMap (tail_eq D n) (tail_eq E n) f)) = up f :=
        (relabel_up (tail_eq D n).symm (tail_eq E n).symm _).trans
          (congrArg up (relabel_twice _ _ f))
      rw [h]
      exact (lift_stage f).choose_spec
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ p =>
      rcases p with ⟨n,f⟩
      symm
      apply Quot.sound
      apply Move.raise
      have h := relabel_twice (tail_eq D n).symm (tail_eq E n).symm (up f)
      erw [h]
      exact (lift_stage f).choose_spec
  map_add' := by
    intro x y
    obtain ⟨n,f,g,rfl,rfl⟩ := pair_late x y
    change down D E A ((stableGroup D.suspend E.suspend A).add _ _) =
      (stableGroup D E A).add
        (cls (D := D) (E := E) (n+1+2) (renameMap (tail_eq D (n+2)) (tail_eq E (n+2)) f))
        (cls (D := D) (E := E) (n+1+2) (renameMap (tail_eq D (n+2)) (tail_eq E (n+2)) g))
    rw [sum_formula,sum_formula]
    exact congrArg (cls (D := D) (E := E) (n+1+2))
      (relabel_join (tail_eq D (n+1)) (tail_eq E (n+2)) f g)

def cancel : Cancellation ops.{u} := ⟨equiv,fun _ _ _ _ _ => rfl⟩

end Shift

namespace Staircase
open Pinch Towers Puppe SectionDegree FibreCone
attribute [local instance] stableGroup
set_option maxHeartbeats 600000

lemma align_comm (v : MapRel D F ∅) (E : Sectioned X) (a b c d : ℕ)
    (h : Step a b c d) (x : Stable (stage F a) (stage E b) ∅) :
    align ops Shift.cancel D E a b c d h (pre (stage E b) (liftMap v a) x) =
      pre (stage E d) (up (liftMap v c)) (align ops Shift.cancel F E a b c d h x) :=
  FibreSectionModel.Layer.naturalAlign ops action Shift.cancel v E a b c d h x

lemma ex_ij (v : MapRel D F ∅) (E : Sectioned X) (n : ℤ) :
    Function.Exact (restriction ops action E v n) (toLayer ops action Shift.cancel E v n) := by
  intro x
  let f := align ops Shift.cancel D E _ _ _ _ (indices n)
  let g := align ops Shift.cancel F E _ _ _ _ (indices n)
  let w := liftMap v (-(n+1)).toNat
  let Z := stage E (n+1).toNat
  refine (exact_susp (E := Z) w (f x)).trans ?_
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := g.surjective y
    exact ⟨z,f.injective ((align_comm v E _ _ _ _ (indices n) z).trans hy)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨g z,(align_comm v E _ _ _ _ (indices n) z).symm⟩

lemma ex_jk (v : MapRel D F ∅) (E : Sectioned X) (n : ℤ) :
    Function.Exact (toLayer ops action Shift.cancel E v n) (connecting ops action E v n) := by
  intro x
  let f := align ops Shift.cancel D E _ _ _ _ (indices n)
  let w := liftMap v (-(n+1)).toNat
  refine (exact_cone (E := stage E (n+1).toNat) w x).trans ?_
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := f.surjective y
    exact ⟨z,hy⟩
  · rintro ⟨z,hz⟩
    exact ⟨f z,hz⟩

lemma ex_ki (v : MapRel D F ∅) (E : Sectioned X) (n : ℤ) :
    Function.Exact (connecting ops action E v n) (restriction ops action E v (n+1)) :=
  fun x => exact_pre (E := stage E (n+1).toNat) (liftMap v (-(n+1)).toNat) x

lemma pre_id (x : Stable D E ∅) : pre E (ident D) x = x :=
  FibreSectionModel.Layer.pre_id ops action E x

lemma restriction_id (n : ℤ) (x : degree ops D E n) :
    restriction ops action E (ident D) n x = x := by
  change pre (stage E n.toNat) (liftMap (ident D) (-n).toNat) x = _
  rw [lift_id]
  exact pre_id _

lemma restriction_comp (v : MapRel D F ∅) (w : MapRel F G ∅) (n : ℤ)
    (x : degree ops G E n) :
    restriction ops action E v n (restriction ops action E w n x) =
      restriction ops action E (comp w v) n x := by
  change _ = pre (stage E n.toNat) (liftMap (comp w v) (-n).toNat) x
  rw [lift_comp]
  exact pre_comp (liftMap v _) (liftMap w _) x

end Staircase

namespace Assembly
open AdvancedHomologicalAlgebra CategoryTheory TOP05.Couples

open FibreThomTower (exact_pair)
variable (T : Diagram.{u}) (h : T.Laws)

def couple : Couple.{u} where
  D := T.D
  E := T.E
  i p q n e := by subst q; exact AddCommGrpCat.ofHom (T.i p n)
  j p q n e := by
    have he : p = q := by omega
    subst he; exact AddCommGrpCat.ofHom (T.j p n)
  k p q n m e l := by subst q m; exact AddCommGrpCat.ofHom (T.k p n)
  exact_ij p q a n e l := by
    have ha : p = a := by omega
    subst ha e
    exact exact_pair _ _ (h.ij p n)
  exact_jk p a b n m e l r := by
    have ha : p = a := by omega
    subst ha l r
    exact exact_pair _ _ (h.jk p n)
  exact_ki p q n m e l := by
    subst q m
    exact exact_pair _ _ (h.ki p n)

def target : Target (couple T h) where
  A := T.total
  f := T.forget
  compat := h.compat
  exhaustive n := ⟨0,fun p hp => h.low p hp n⟩
  bounded n := by
    obtain ⟨d,hd⟩ := h.high
    exact ⟨d+1,fun p hp => hd p (by omega) n⟩

include h in
theorem converges : T.Converges := by
  let C := couple T h
  let B := target T h
  obtain ⟨S⟩ := (prove_construction C).2.2
  refine ⟨C,B,S,?_,?_⟩
  · exact ⟨fun _ _ => AddEquiv.refl _,fun _ _ => AddEquiv.refl _,fun _ => AddEquiv.refl _,
      fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  · intro p n
    obtain ⟨le,N,hN⟩ := prove_convergence C S B p n
    exact ⟨le,N,fun t ht => (hN t ht).2⟩

end Assembly

namespace Staircase
open Pinch Puppe Towers Relative SectionDegree P202.Cellular
attribute [local instance] stableGroup
set_option maxHeartbeats 600000

def emptyInverse (D : Sectioned X) : MapRel (obj D ∅) D ∅ := by
  let f : C((obj D ∅).total,D.total) :=
    ⟨Quot.lift (Sum.elim id (fun z => z.2.val)) (by
      intro _ _ r
      cases r with
      | bottom z | top z => exact z.property.elim
      | axis _ x => exact x.property.elim),
      continuous_quot_lift _ (continuous_sumElim.mpr
        ⟨continuous_id,continuous_subtype_val.comp continuous_snd⟩)⟩
  refine ⟨f,?_,fun _ => rfl,fun _ h => h.elim⟩
  intro z
  induction z using Quot.ind with
  | _ a => cases a <;> rfl

lemma low (D E : Sectioned X) (A : Set X) (h : A = ∅) (n : ℤ) :
    Function.Bijective (restriction ops action E (includeBase D A) n) := by
  subst A
  have h₁ : comp (emptyInverse D) (includeBase D ∅) = ident D := extMap fun _ => rfl
  have h₂ : comp (includeBase D ∅) (emptyInverse D) = ident _ := by
    apply extMap
    intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · rfl
      · exact z.property.elim
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨restriction ops action E (emptyInverse D) n,fun x => ?_,fun x => ?_⟩
  · rw [restriction_comp,h₂,restriction_id]
  · rw [restriction_comp,h₁,restriction_id]

lemma contract (D : Sectioned X) (A : Set X) (h : ∀ x, x ∈ A) :
    Track (ident (obj D A)) (nil _ _ _) := by
  let j : C(D.total,part D A) := ⟨fun z => ⟨z,h _⟩,continuous_id.subtype_mk _⟩
  let b : C(I × D.total,(obj D A).total) :=
    ⟨fun z => cylinder D A (z.1,j z.2),
      (cylinder D A).continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))⟩
  let c : C(I × I × part D A,(obj D A).total) :=
    ⟨fun z => cylinder D A (max z.1 z.2.1,z.2.2),(cylinder D A).continuous.comp
      ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
  have ax (t : I) (x : X) : b (t,D.sec x) = (obj D A).sec x :=
    Quot.sound (Relative.Rel.axis t ⟨x,h x⟩)
  let raw : C(I × (D.total ⊕ (I × part D A)),(obj D A).total) :=
    ⟨fun z => z.2.elim (fun a => b (z.1,a)) (fun a => c (z.1,a)),
      ((continuous_sumElim.2 ⟨b.continuous,c.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,_|_⟩ <;> rfl)⟩
  let H : C(I × (obj D A).total,(obj D A).total) :=
    liftInterval (r := Relative.Rel D A) raw (by
      intro t _ _ r
      cases r with
      | bottom z =>
        exact congrArg (fun s => cylinder D A (s,z))
          (max_eq_left (show (0 : I) ≤ t from t.property.1))
      | top z =>
        change cylinder D A (max t 1,z) = b (t,D.sec (D.proj z.val))
        rw [max_eq_right (show t ≤ (1 : I) from t.property.2),ax]
        exact Quot.sound (.top z)
      | axis i x => exact (ax (max t i) x.val).trans (ax t x.val).symm)
  refine ⟨H,?_,?_,?_,ax,fun _ _ hh => hh.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · exact Quot.sound (.bottom (j z))
      · exact congrArg (fun t => cylinder D A (t,z))
          (max_eq_right (show (0 : I) ≤ s from s.property.1))
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · exact Quot.sound (.top (j z))
      · change cylinder D A (max 1 s,z) = (obj D A).sec (D.proj z.val)
        rw [max_eq_left (show s ≤ (1 : I) from s.property.2)]
        exact Quot.sound (.top z)
  · intro t z
    induction z using Quot.ind with
    | _ a => cases a <;> rfl

lemma trivial_degree (D E : Sectioned X) (h : Track (ident D) (nil _ _ _))
    (n : ℤ) (x : degree ops D E n) : x = 0 := by
  have aux (a : ℕ) : Track (ident (stage D a)) (nil _ _ _) := by
    induction a with
    | zero => exact h
    | succ a ih =>
      exact track_up ih (fun _ _ => rfl) (fun t _ => (axis (stage D a) t _).symm)
  exact (pre_id (D := stage D (-n).toNat) (E := stage E n.toNat) x).symm.trans
    (pre_zero _ (aux _) x)

lemma laws [CWStructure X] [Finite (Σ n, Cell X n)] (D E : Sectioned X) :
    (sectionDiagram ops action Shift.cancel D E).Laws := by
  refine ⟨fun p n => ex_ij (advance D p) E n,fun p n => ex_jk (advance D p) E n,
    fun p n => ex_ki (advance D p) E n,?_,?_,?_⟩
  · intro p n x
    have h : comp (advance D p) (includeBase D (skeleton X (p-1))) =
        includeBase D (skeleton X (p+1-1)) := extMap fun _ => rfl
    exact (restriction_comp (E := E) (includeBase D (skeleton X (p-1))) (advance D p) n x).trans
      (congrArg (fun v => restriction ops action E v n x) h)
  · intro p hp n
    exact low D E _ (sk_neg (by omega)) n
  · obtain ⟨d,_,hd⟩ := Skeletal.dimension X
    exact ⟨d,fun p hp => trivial_degree _ E (contract D _ (hd (p-1) (by omega)))⟩

end Staircase

namespace Staircase
open Relative Pinch Towers SectionDegree
attribute [local instance] stableGroup

open FilteredPairing.Transport (flatten)

lemma normalized (D E : Sectioned X) (l k : ℕ) (a b : ℤ) :
    Nonempty (degree ops (stage D l) (stage E k) (a-b) ≃+
      Stable (stage D (l+(b-a).toNat)) (stage E (k+(-(b-a)).toNat)) ∅) := by
  unfold degree
  rw [flatten,flatten,neg_sub,neg_sub]
  exact ⟨AddEquiv.refl _⟩

end Staircase

theorem relativeModel : FibreEvaluationSpec.relativeModel.{u} := by
  intro X D E A
  obtain ⟨e,base,side,_⟩ := FibreSectionModel.restrictionModel D E A
  exact ⟨e,base,side⟩

namespace CovariantLift
open Pinch Puppe Towers FibreCone
attribute [local instance] stableGroup
set_option maxHeartbeats 700000

lemma lift_boundary (v : MapRel D E ∅) (f : MapRel F D ∅)
    (h : Track (comp v f) (nil _ _ _)) :
    ∃ g : MapRel F.suspend (cone v) ∅, Track (comp (boundary v) g) (up f) := by
  obtain ⟨H,h₀,h₁,ho,hs,_⟩ := h
  let p (z : F.total) : Path ((cone v).sec (F.proj z)) ((incl v).map (v.map (f.map z))) :=
    ⟨⟨fun t => (incl v).map (H (unitInterval.symm t,z)), (incl v).map.continuous.comp
      (H.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))⟩,
      by simp only [unitInterval.symm_zero]; exact congrArg (incl v).map (h₁ z),
      by simp only [unitInterval.symm_one]; exact congrArg (incl v).map (h₀ z)⟩
  let q (z : F.total) : Path ((incl v).map (v.map (f.map z))) ((cone v).sec (F.proj z)) :=
    ⟨⟨fun t => cyl v (t,f.map z),(cyl v).continuous.comp (continuous_id.prodMk continuous_const)⟩,
      cyl0 v _,(cyl1 v _).trans (congrArg (cone v).sec (f.over z))⟩
  have hc : Continuous ↿(fun z => (p z).trans (q z)) :=
    Path.trans_continuous_family p ((incl v).map.continuous.comp (H.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst))) q
      ((cyl v).continuous.comp (continuous_snd.prodMk (f.map.continuous.comp continuous_fst)))
  have hOver (z : F.total) (t : I) : (cone v).proj (((p z).trans (q z)) t) = F.proj z := by
    rw [Path.trans_apply]
    split
    · exact ho _ z
    · exact f.over z
  have ax (x : X) (t : I) : ((p (F.sec x)).trans (q (F.sec x))) t = (cone v).sec x := by
    rw [Path.trans_apply]
    split
    · exact congrArg (incl v).map (hs _ x)
    · change cyl v (_,f.map (F.sec x)) = _
      rw [f.based,cyl_axis]
  let g := build F (cone v) ∅ (fun z => (p z).trans (q z)) hc hOver ax (fun _ h => h.elim)
  have e : comp (boundary v) g = Pinch.join (nil _ _ _) (up f) := by
    apply extLat
    intro t z
    change (boundary v).map (((p z).trans (q z)) t) = ((Path.refl _).trans (curve (up f) z)) t
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact congrArg D.suspend.sec (ho _ z)
    · exact (up_lat f _ z).symm
  exact ⟨g,e.symm ▸ left_unit (up f)⟩

abbrev send (F : Sectioned X) (v : MapRel D E ∅) := push F (Set.Subset.refl ∅) v

def imageRep (v : MapRel D E ∅) (r : Rep F D ∅) : Rep F E ∅ :=
  ⟨r.1,comp (liftMap v r.1) r.2⟩

lemma image_iter (v : MapRel D E ∅) (r : Rep F D ∅) (k : ℕ) :
    imageRep v (nextRep^[k] r) = nextRep^[k] (imageRep v r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    generalize nextRep^[k] r = s
    rcases s with ⟨n,f⟩
    apply congrArg (fun g => Sigma.mk (β := fun i => MapRel (stage F i) (stage E i) ∅) (n+1) g)
    apply extLat
    intro t z
    change (up (liftMap v n)).map ((up f).map ((stage F n).latitude (t,z))) =
      (up (comp (liftMap v n) f)).map ((stage F n).latitude (t,z))
    rw [up_lat,up_lat,up_lat]
    rfl

lemma null_image (v : MapRel D E ∅) (x : Stable F D ∅) (hx : send F v x = 0) :
    ∃ (n : ℕ) (f : MapRel (stage F n) (stage D n) ∅),
      x = cls (D := F) (E := D) n f ∧ Track (comp (liftMap v n) f) (nil _ _ _) := by
  induction x using Quot.ind with
  | _ p =>
    have h : Quot.mk (Move F E ∅) (imageRep v p) = Quot.mk _ ⟨0,nil F E ∅⟩ :=
      hx.trans (zero_formula F E ∅ 0).symm
    obtain ⟨i,j,k⟩ := common_witness h
    rw [← image_iter,nil_iter] at k
    have e := mkIter p i
    generalize nextRep^[i] p = w at e k
    rcases w with ⟨n,f⟩
    refine ⟨n,f,e,?_⟩
    unfold imageRep at k
    cases k with
    | related t => exact t

lemma lifted_zero (v : MapRel D E ∅) (f : MapRel F D ∅)
    (g : MapRel F.suspend (cone v) ∅) (h : Track (comp (boundary v) g) (up f)) :
    Track (comp (up v) (up f)) (nil _ _ _) := by
  have hn : comp (nil (cone v) E.suspend ∅) g = nil _ _ _ :=
    extMap fun z => congrArg E.suspend.sec (g.over z)
  have ht := pre_track g (null_boundary v)
  rw [hn] at ht
  exact track_iff.mpr ((track_iff.mp (post_track (Set.Subset.refl ∅) (up v) h)).symm.trans
    (track_iff.mp ht))

end CovariantLift

open CovariantLift Puppe Pinch Towers FibreCone in
theorem kernelWitness : FibreStableCone.KernelWitness Towers.ops.{u} := by
  intro X F D E v x
  constructor
  · intro h
    obtain ⟨n,f,rfl,hf⟩ := null_image v x h
    obtain ⟨g,hg⟩ := lift_boundary _ _ hf
    exact ⟨n,f,g,comp (boundary (liftMap v n)) g,up f,rfl,(lift_stage _).choose_spec,hg,
      fun _ => rfl⟩
  · rintro ⟨n,f,g,a,b,rfl,hb,ht,ha⟩
    have ea : a = comp (boundary (liftMap v n)) g := extMap ha
    rw [ea,Shift.up_eq hb] at ht
    have h := lifted_zero (liftMap v n) f g ht
    have e : cls (D := F) (E := D) n f = cls (D := F) (E := D) (n+1) (up f) :=
      Quot.sound (.raise (lift_stage f).choose_spec)
    rw [e]
    exact (show cls (D := F) (E := E) (n+1) (comp (up (liftMap v n)) (up f)) =
      cls (D := F) (E := E) (n+1) (nil _ _ _) from Quot.sound (.track h)).trans
      (zero_formula F E ∅ (n+1))

/-- Both exact couples and the pairing use this same suspension and group law. -/
theorem coneLaws : FibreStableCone.StableConeLaws Towers.ops.{u} Shift.cancel :=
  FibreStableCone.laws _ _ kernelWitness

namespace Towers
open P202.Cellular
attribute [local instance] Pinch.stableGroup
open FibreThomTower (fullStage emptyStage) in
theorem bounded : bounds ops.{u} := by
  intro X inst fin
  obtain ⟨d,hd,hdim⟩ := Skeletal.dimension X
  refine ⟨d,hd,?_,?_⟩
  · intro D E
    change Antitone (fun j : ℤ => secImage D E (skeleton X (j-1))) ∧
      (∀ j : ℤ, j ≤ 0 → secImage D E (skeleton X (j-1)) = ⊤) ∧
      ∀ j > d, secImage D E (skeleton X (j-1)) = ⊥
    refine ⟨fun _ _ h => sec_anti _ _ (sk_mono (by omega)),?_,?_⟩
    · intro j hj
      rw [sk_neg (by omega),sec_full]
    · intro j hj
      exact sec_trivial D E (hdim _ (by omega))
  · intro Y p k i
    let U := sphereSource.{u} (i+k)
    let m := (-(i+(k : ℤ))).toNat
    change Monotone (fun j : ℤ => thomImage p U m (skeleton X j)) ∧
      (∀ j : ℤ, j < 0 → thomImage p U m (skeleton X j) = ⊥) ∧
      ∀ j ≥ d, thomImage p U m (skeleton X j) = ⊤
    refine ⟨fun _ _ h => thom_mono _ _ _ (sk_mono h),?_,?_⟩
    · intro j hj
      rw [sk_neg hj]
      apply bot_unique
      rintro _ ⟨x,rfl⟩
      have hx := emptyStage ops Shift.cancel coneLaws p (i+k).toNat m x
      rw [show x = 0 from hx,map_zero]
      exact zero_mem _
    · intro j hj
      apply top_unique
      exact fun x _ => (fullStage ops Shift.cancel coneLaws p (hdim j hj)
        (i+k).toNat m).surjective x

end Towers

theorem filtrations : FibreEvaluationSpec.filtrations.{u} := ⟨Towers.ops,Towers.bounded⟩

theorem cofiberExact : FibreEvaluationSpec.cofiberExact.{u} :=
  ⟨Towers.ops,Puppe.action,Towers.bounded,fun _ v =>
    ⟨Puppe.exact_susp v,Puppe.exact_cone v,Puppe.exact_pre v⟩⟩

theorem cancellation : FibreEvaluationSpec.cancellation.{u} :=
  ⟨Towers.ops,Towers.bounded,⟨Shift.cancel⟩⟩

theorem covariantWitness : FibreEvaluationSpec.covariantWitness.{u} :=
  ⟨Towers.ops,Towers.bounded,kernelWitness⟩

theorem generic : SectionModel.generic Towers.ops.{u} Puppe.action Shift.cancel := by
  intro X inst fin D E
  have h := Staircase.laws D E
  exact ⟨h,Assembly.converges _ h⟩

theorem sectionSequence : FibreEvaluationSpec.sectionSequence.{u} :=
  ⟨Towers.ops,Puppe.action,Shift.cancel,Towers.bounded,generic⟩

end IndexGeometry.TOP08.FibreEvaluation
end

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily FibreEvaluationSpec SectionModel
open Towers (ops)
open Puppe (action)
open Shift (cancel)
universe u
variable {X U V : TopCat.{u}} {D E : Sectioned X}

open ReductionMaps in
/-- On the common group law, reduction is additive even for a prescribed
strict zero locus. The same homeomorphisms work for all representatives. -/
theorem reductionFormula (D E : Sectioned X) (A : Set X) :
    letI := ops.group D E A
    letI := ops.group (atPt D.reduced) (atPt E.reduced) ∅
    ∃ (r : Reduction D) (s : Reduction E)
      (ev : Stable D E A →+ Stable (atPt D.reduced) (atPt E.reduced) ∅),
      ∀ n (f : MapRel (stage D n) (stage E n) A),
        ∃ g : MapRel (reducedStage D n) (reducedStage E n) ∅,
          ev (cls (D := D) (E := E) n f) =
            cls (D := atPt D.reduced) (E := atPt E.reduced) n g ∧
          ∀ z, g.map (r.e n ((stage D n).collapse z)) =
            s.e n ((stage E n).collapse (f.map z)) := by
  refine ⟨reduction D,reduction E,hom (reduction D) (reduction E) A,?_⟩
  intro n f
  exact ⟨conjugate (reduction D) (reduction E) n f,rfl,
    fun z => conjugate_apply (reduction D) (reduction E) n f ((stage D n).collapse z)⟩

theorem additiveEvaluation : FibreEvaluationSpec.additiveEvaluation.{u} :=
  ⟨ops,Towers.bounded,reductionFormula⟩

theorem representatives : FilteredPairing.Representatives ops.{u} := by
  intro X D E
  obtain ⟨r,s,ev,h⟩ := reductionFormula D E ∅
  exact ⟨ev,r,s,h⟩

def naturalEvaluation : FilteredPairing.Natural ops.{u} action :=
  Classical.choice (FibreFilteredPairing.naturality ops action representatives)

end IndexGeometry.TOP08.FibreEvaluation
end

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluation.Parameter
open ThomFamily FibreEvaluationSpec SectionModel
open FibreStableCone (up up_lat comp axis lat0 lat1 extMap)
open FibreSectionModel.Layer (descend sumMap fromLat lat_ind)
open FibreFilteredPairing (insertParameter)
open CellPages (tensorBase tensorSec)
open Towers (ops)
universe u
variable {X : TopCat.{u}} (D : Sectioned X) (B : BasedSpace.{u})

/-- Move the parameter past one suspension, retaining the base projection. -/
def move : Maps (tensor D B).suspend (tensor D.suspend B) := by
  let F := tensor D.suspend B
  let a : C(I × X,F.total) := ⟨fun z => F.sec z.2,F.sec.continuous.comp continuous_snd⟩
  let b : C(I × B × D.total,F.total) :=
    ⟨fun z => pair D.suspend B (z.2.1,D.latitude (z.1,z.2.2)),
      (pair D.suspend B).continuous.comp (continuous_snd.fst.prodMk
        (D.latitude.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let H := descend (r := Axis D B) (sumMap a b) (by
    intro t _ _ r
    cases r with
    | base z => exact tensorBase B _ (D.latitude (t,z))
    | sec w x =>
      exact (congrArg (fun z => pair D.suspend B (w,z)) (axis D t x)).trans (tensorSec B _ _ _))
  refine fromLat (tensor D B) F H ?_ ?_ (fun _ _ => rfl) ?_
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨w,z⟩
      · rfl
      · exact (congrArg (fun a => pair D.suspend B (w,a)) (lat0 z)).trans (tensorSec B _ _ _)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨w,z⟩
      · rfl
      · exact (congrArg (fun a => pair D.suspend B (w,a)) (lat1 z)).trans (tensorSec B _ _ _)
  · intro t z
    induction z using Quot.ind with
    | _ z => cases z <;> rfl

def out : ∀ n, Maps (stage (tensor D B) n) (tensor (stage D n) B)
  | 0 => ident _
  | n+1 => comp (move (stage D n) B) (up (out n))

abbrev insert (n : ℕ) (b : B) := ops.liftMap (insertParameter D B b) n

lemma out_insert (n : ℕ) (b : B) (z : (stage D n).total) :
    (out D B n).map ((insert D B n b).map z) = pair (stage D n) B (b,z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    revert z
    apply lat_ind
    · intro x
      exact (congrArg (out D B _).map ((insert D B _ b).based x)).trans
        (((out D B _).based x).trans (tensorSec B _ _ _).symm)
    · intro t z
      change (move (stage D n) B).map ((up (out D B n)).map
        ((up (insert D B n b)).map ((stage D n).latitude (t,z)))) = _
      rw [up_lat,up_lat,ih]
      rfl

lemma generators (n : ℕ) {p : (stage (tensor D B) n).total → Prop}
    (a : ∀ x, p ((stage (tensor D B) n).sec x))
    (b : ∀ w z, p ((insert D B n w).map z)) : ∀ z, p z := by
  induction n with
  | zero =>
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨w,z⟩
      · exact a x
      · exact b w z
  | succ n ih =>
    apply lat_ind _ a
    intro t
    apply ih
    · intro x
      rw [FibreSectionModel.Layer.la]
      exact a x
    · intro w z
      exact Eq.mp (congrArg p (up_lat (insert D B n w) t z))
        (show p ((up (insert D B n w)).map ((stage D n).latitude (t,z))) from
          b w ((stage D n).latitude (t,z)))

variable [LocallyCompactSpace B]
lemma insertion_cont (n : ℕ) :
    Continuous (fun z : B × (stage D n).total => (insert D B n z.1).map z.2) := by
  induction n with
  | zero => exact (pair D B).continuous
  | succ n ih =>
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    have h : Continuous (fun z : B × I × (stage D n).total =>
        (stage (tensor D B) n).latitude (z.2.1,(insert D B n z.1).map z.2.2)) :=
      (stage (tensor D B) n).latitude.continuous.comp
        (continuous_snd.fst.prodMk (ih.comp (continuous_fst.prodMk continuous_snd.snd)))
    apply ((continuous_sumElim.mpr
      ⟨(stage (tensor D B) (n+1)).sec.continuous.comp continuous_snd,h⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr
    rintro ⟨w,x|⟨t,z⟩⟩
    · exact ((insert D B (n+1) w).based x).symm
    · exact (up_lat (insert D B n w) t z).symm

def into (n : ℕ) : Maps (tensor (stage D n) B) (stage (tensor D B) n) :=
  FibreFilteredPairing.Free.assemble B ⟨_,insertion_cont D B n⟩
    (fun b z => (insert D B n b).over z)
    (by
      have e (i : ℕ) : ∀ z, (insert D B i B.point).map z =
          (stage (tensor D B) i).sec ((stage D i).proj z) := by
        induction i with
        | zero => exact tensorBase B D
        | succ i ih =>
          apply lat_ind
          · intro x
            exact ((insert D B (i+1) B.point).based x).trans
              (congrArg (stage (tensor D B) (i+1)).sec ((stage D (i+1)).law x).symm)
          · intro t z
            exact (up_lat (insert D B i B.point) t z).trans
              ((congrArg (fun a => (stage (tensor D B) i).latitude (t,a)) (ih z)).trans (axis _ _ _))
      exact e n)
    (fun b x => (insert D B n b).based x)

lemma left (n : ℕ) (z) : (into D B n).map ((out D B n).map z) = z := by
  revert z
  refine generators D B n (p := fun z => (into D B n).map ((out D B n).map z) = z) ?_ ?_
  · intro x
    rw [(out D B n).based,(into D B n).based]
  · intro w z
    rw [out_insert]
    rfl

lemma right (n : ℕ) (z) : (out D B n).map ((into D B n).map z) = z := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with x|⟨w,z⟩
    · exact (out D B n).based x
    · exact out_insert D B n w z

def moveParameter (n : ℕ) (E : Sectioned X) :
    Maps (stage (tensor D B) n) E ≃ Maps (tensor (stage D n) B) E where
  toFun f := comp f (into D B n)
  invFun f := comp f (out D B n)
  left_inv f := extMap fun z => congrArg f.map (left D B n z)
  right_inv f := extMap fun z => congrArg f.map (right D B n z)

open FilteredPairing
/-- All shifts and all additional simultaneous suspensions are allowed.
The spectrum map evaluates a generator by the same finite representative. -/
theorem parameterSpectrum [CompactSpace B] [T1Space B] (n : ℕ) (E : Sectioned X) :
    ∃ (e : Maps (stage (tensor D B) n) E ≃
          WithParameter (suspensionSpectrum B) (stage D n) (free E))
      (M : Smash (suspensionSpectrum B) (stage D n).reduced)
      (T : Spectrum.{u}) (r : ∀ j, T.stage j ≃ₜ ((free E).obj j).reduced),
      (∀ j, r j (T.stage j).point = ((free E).obj j).reduced.point) ∧
      (∀ j t z, r (j+1) (T.structureMap j
          (suspMk _ t ((r j).symm ((stage E j).collapse z)))) =
        (stage E (j+1)).collapse ((stage E j).latitude (t,z))) ∧
      ∀ f, (∀ b z, (e f).val 0 b z = f.map ((insert D B n b).map z)) ∧
        ∃! g : SpectrumMap M.S T, ∀ j b z,
          r j (g.level j (M.gen j b ((stage D n).collapse z))) =
            (stage E j).collapse ((e f).val j b z) := by
  obtain ⟨e,he⟩ := FibreFilteredPairing.prolong (stage D n) E B
    inferInstance inferInstance inferInstance
  obtain ⟨M,T,r,pt,step,ev⟩ := FibreFilteredPairing.spectrum (stage D n)
    (suspensionSpectrum B) (free E)
  exact ⟨(moveParameter D B n E).trans e,M,T,r,pt,step,fun f =>
    ⟨he (moveParameter D B n E f),ev _⟩⟩

end IndexGeometry.TOP08.FibreEvaluation.Parameter
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily FibreEvaluationSpec SectionModel
open Towers (ops)
open Puppe (action)
open Shift (cancel)
open SectionDegree (ab)
open FibreStableCone (comp)
open FilteredPairing (Outputs StableEvaluation Filtered)
universe u
variable {X U V : TopCat.{u}} {D E F : Sectioned X}
set_option maxHeartbeats 850000

/-- The inverse goes over the endpoint of the path. It therefore remains an
inverse on restrictions, and is used in both finite and stable evaluation. -/
structure EvaluationData (q : C(V,X)) where
  j : Maps (paths (fibreCone q)) (fibreCone q)
  retract : Track (ident (fibreCone q)) (comp j (unitMap (fibreCone q)))
  sectionTrack : Track (ident (paths (fibreCone q))) (comp (unitMap (fibreCone q)) j)
  output : Outputs ops q
  finite : ∀ (D : Sectioned X) n (f : Maps D (target q n)),
    Nonempty (Filtered ops cancel q j output n f)
  stable : ∀ n, StableEvaluation ops action q output n

def evaluationData (q : C(V,X)) (hq : Fibration q) : EvaluationData q :=
  Classical.choice (show Nonempty (EvaluationData q) by
    obtain ⟨j,Y,hj,hY,h⟩ := FibreFilteredPairing.filteredEvaluation ops cancel coneLaws q hq
    exact ⟨⟨j,hj,hY,Y,h,fun k => Classical.choice (FibreFilteredPairing.stable ops action q Y k)⟩⟩)

section
open Towers
attribute [local instance] Pinch.stableGroup

lemma track_post {v w : Maps E F} (h : Track v w) {A : Set X} (x : Stable D E A) :
    push D (Set.Subset.refl A) v x = push D (Set.Subset.refl A) w x := by
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨n,f⟩ := x
    obtain ⟨H,a,b,c,d,_⟩ := FibreSectionModel.Layer.upTrack ops h n
    refine Quot.sound (.track ⟨H.comp (ContinuousMap.fst.prodMk (f.map.comp ContinuousMap.snd)),
      fun z => a _,fun z => b _,fun t z => (c t _).trans (f.over z),?_,?_⟩)
    · intro t x
      exact (congrArg (fun z => H (t,z)) (f.based x)).trans (d t x)
    · intro t z hz
      exact (congrArg (fun w => H (t,w)) (f.vanishes z hz)).trans (d t _)

lemma post_inverse (v : Maps E F) (w : Maps F E) (h : Track (ident E) (comp w v))
    (n : ℕ) {A : Set X} (x : Stable D (stage E n) A) :
    push D (Set.Subset.refl A) (liftMap w n) (push D (Set.Subset.refl A) (liftMap v n) x) = x := by
  have e : Track (liftMap (ident E) n) (liftMap (comp w v) n) :=
    FibreSectionModel.Layer.upTrack ops h n
  change Track _ (liftMap (post (Set.Subset.refl ∅) w v) n) at e
  rw [lift_id,lift_comp] at e
  rw [push_comp]
  exact (track_post e x).symm.trans (push_id x)

/-- Passing to the path target preserves all the relative stable groups.
This also applies with the relative cone as the whole source. -/
def EvaluationData.removePaths {q : C(V,X)} (M : EvaluationData q)
    (D : Sectioned X) (n : ℕ) (A : Set X) :
    Stable D (target q n) A ≃+ Stable D (stage (fibreCone q) n) A where
  toFun := push D (Set.Subset.refl A) (liftMap M.j n)
  invFun := push D (Set.Subset.refl A) (liftMap (unitMap (fibreCone q)) n)
  map_add' := map_add _
  left_inv := post_inverse _ _ M.sectionTrack n
  right_inv := post_inverse _ _ M.retract n
end

variable (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (B : BasedSpace.{u})

/-- Combine the two fixed rank shifts with the degree shift. -/
def grading (a b : ℤ) :
    SectionDegree.degree ops (source p l B) (target q k) (a-b) ≃+
      normalized ops p q k l B (b-a) := by
  unfold SectionDegree.degree normalized source target
  rw [FilteredPairing.Transport.flatten,FilteredPairing.Transport.flatten,neg_sub,neg_sub]

theorem grading_zero (x : SectionDegree.degree ops (source p l B) (target q k) (0-0)) :
    grading p q k l B 0 0 x = x := by rfl

section
variable [CWStructure X] [Finite (Σ n, Cell X n)]

/-- The data of the two sequences, with no axioms about a cohomology
theory or about fibrancy of an arbitrary suspension. -/
def sections : SectionTower ops action cancel p q k l B :=
  { Classical.choice (FibreSectionModel.tower ops action cancel generic p q k l B)
    with shift := grading p q k l B }

def thom : FibreThomTower.ThomTower ops cancel p k :=
  Classical.choice (FibreThomTower.construct ops cancel coneLaws p k)

open CellPages
open CellPages.LocalComparison (system cohomologyEquiv homologyEquiv)
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)

/-- Use the same coefficient systems for the disk coordinates, transported
differentials, and the singular description of the second pages. -/
def SecondPages : Prop :=
    let S := sections p q k l unitParam
    let T := thom q l
    ∃ ω : ∀ n, DiskOrientation.{u} n, ∀ b : ℤ,
      ∃ (M : Coordinates (mapsAt ops p q k l b)) (N : Coordinates (thomAt ops q l b)),
        mapTransport ops action p q k l b M ∧ thomTransport ops q l b N ∧
        Nonempty (CoLayers ops action p q k l b cancel S M ω) ∧
        Nonempty (ChLayers ops q l b cancel T N ω) ∧
        (∀ a : ℕ,
          Nonempty ((S.S.page 1 a (a-b)).G ≃+
            Top03Specs.LocalSingular.cohomology (system M.sys) a) ∧
          Nonempty ((T.pages.page 1 (-↑a) (-↑a-b)).G ≃+
            Top03Specs.LocalSingular.homology (system N.sys) a)) ∧
        ∀ i : ℤ, i < 0 → Subsingleton (S.S.page 1 i (i-b)).G ∧
          Subsingleton (T.pages.page 1 (-i) (-i-b)).G

theorem secondPages (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (oq : Orientation q l) :
    SecondPages p q k l := by
  unfold SecondPages
  intro S T
  obtain ⟨ω,hω⟩ := prove_computation ops action cancel p q k l hp hq op oq S T
  refine ⟨ω,?_⟩
  intro b
  obtain ⟨M,N,hm,hn,hM,hN,h,neg⟩ := hω b
  refine ⟨M,N,hm,hn,hM,hN,?_,neg⟩
  intro a
  obtain ⟨⟨e⟩,⟨f⟩,⟨g⟩,⟨j⟩⟩ := h a
  exact ⟨⟨(e.trans f).trans (cohomologyEquiv M a).symm⟩,
    ⟨(g.trans j).trans (homologyEquiv N a).symm⟩⟩

attribute [local instance] Pinch.stableGroup
/-- The exact couple targets in the source's homotopy grading. -/
def Abutments : Prop :=
    (∀ a b : ℤ,
      letI : AddCommGroup (Sections p q k l (b-a) B ∅) :=
        ops.group (stage (tensor (fibreCone p) B) (l+(b-a).toNat))
          (stage (fibreCone q) (k+(-(b-a)).toNat)) ∅
      Nonempty ((sections p q k l B).T.A (a-b) ≃+ Sections p q k l (b-a) B ∅)) ∧
    ∀ a b : ℤ, Nonempty ((thom q l).target.A (-a-b) ≃+ thomPi q l (a+b))

theorem abutments (M : EvaluationData q) :
    Abutments p q k l B := by
  constructor
  · obtain ⟨_,_,t,_⟩ := (sections p q k l B).presents
    intro a b
    unfold Sections
    exact ⟨((t (a-b)).trans (grading p q k l B a b)).trans
      (M.removePaths (stage (tensor (fibreCone p) B) (l+(b-a).toNat))
        (k+(-(b-a)).toNat) ∅)⟩
  · obtain ⟨_,_,t,_⟩ := (thom q l).presents
    intro a b
    rw [show -a-b = -(a+b) by omega]
    have e : ∀ n : ℤ, Nonempty ((thom q l).target.A n ≃+ thomPi q l (-n)) :=
      fun n => ⟨t n⟩
    have e' := e (-(a+b))
    rw [neg_neg] at e'
    exact e'

end
end IndexGeometry.TOP08.FibreEvaluation
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily FibreEvaluationSpec SectionModel
open FilteredPairing (reduce restrictMap R pairing input)
open Relative (obj includeBase part cylinder)
open FibreStableCone (nil comp up up_lat extMap)
open Towers (ops)
open Puppe (action)
open SectionDegree (ab)
universe u
variable {X U V : TopCat.{u}} {D E : Sectioned X} {A S : Set X}
set_option maxHeartbeats 850000

namespace Restriction

lemma null_reduction (v : Maps D E) (h : Track v (nil D E ∅)) :
    Track (reduce v) (nil _ _ _) := by
  obtain ⟨H⟩ := induced_track h
  refine ⟨H.toHomotopy.toContinuousMap,H.map_zero_left,?_,fun _ _ => rfl,
    fun t _ => H.prop t _ (Set.mem_singleton _),fun _ _ e => e.elim⟩
  intro z
  refine (H.map_one_left z).trans ?_
  induction z using ThomFamilies.sectionInd D with
  | pt => rfl
  | mk z => exact ThomFamilies.section_mk E _

lemma cylinder_null (D : Sectioned X) (h : S ⊆ A) :
    Track (restrictMap (includeBase D A) S) (nil _ _ _) := by
  let i : C((restrict D S).total,part D A) :=
    ⟨fun z => ⟨z.val,h z.property⟩,continuous_subtype_val.subtype_mk _⟩
  let H : C(I × (restrict D S).total,(restrict (obj D A) S).total) :=
    ⟨fun z => ⟨cylinder D A (z.1,i z.2),z.2.property⟩,
      ((cylinder D A).continuous.comp (continuous_fst.prodMk
        (i.continuous.comp continuous_snd))).subtype_mk _⟩
  exact ⟨H,fun z => Subtype.ext (Quot.sound (.bottom (i z))),
    fun z => Subtype.ext (Quot.sound (.top (i z))),fun _ _ => rfl,
    fun t x => Subtype.ext (Quot.sound (.axis t ⟨x.val,h x.property⟩)),fun _ _ e => e.elim⟩

/-- A restriction of a suspension can be reduced first when the subspace is closed.
The comparison is natural on the latitude generators, including their axes. -/
lemma suspend_null (v : Maps D E) (hs : IsClosed S)
    (hv : Track (reduce (restrictMap v S)) (nil _ _ _)) :
    Track (reduce (restrictMap (up v) S)) (nil _ _ _) := by
  obtain ⟨e,e₀,le⟩ := FibreFilteredPairing.restrictedSuspension D S hs
  obtain ⟨f,f₀,lf⟩ := FibreFilteredPairing.restrictedSuspension E S hs
  let j : Maps (R (restrict D.suspend S)) (R (restrict D S)).suspend :=
    ⟨⟨e,e.continuous⟩,fun _ => rfl,fun _ => e₀,fun _ h => h.elim⟩
  let r : Maps (R (restrict E S)).suspend (R (restrict E.suspend S)) :=
    ⟨⟨f.symm,f.symm.continuous⟩,fun _ => rfl,fun _ => f.symm_apply_eq.mpr f₀.symm,fun _ h => h.elim⟩
  have eq : reduce (restrictMap (up v) S) =
      comp r (comp (up (reduce (restrictMap v S))) j) := by
    apply extMap
    have pt := (comp r (comp (up (reduce (restrictMap v S))) j)).based PUnit.unit
    intro z
    refine ThomFamilies.sectionInd (restrict D.suspend S) (P := fun z =>
      (reduce (restrictMap (up v) S)).map z = (comp r (comp (up (reduce (restrictMap v S))) j)).map z) pt.symm ?_ z
    clear z
    rintro ⟨z,hz⟩
    induction z using Quot.ind with
    | _ a =>
      rcases a with x|⟨t,z⟩
      · change (reduce (restrictMap (up v) S)).map
          ((restrict D.suspend S).collapse ((restrict D.suspend S).sec ⟨x,hz⟩)) =
          (comp r (comp (up (reduce (restrictMap v S))) j)).map
            ((restrict D.suspend S).collapse ((restrict D.suspend S).sec ⟨x,hz⟩))
        rw [ThomFamilies.section_mk]
        exact pt.symm
      · let a : part D S := ⟨z,hz⟩
        let b : part E S := (restrictMap v S).map a
        change input E.suspend S ⟨(up v).map (D.latitude (t,z)),_⟩ =
          f.symm ((up (reduce (restrictMap v S))).map
            (e (input D.suspend S ⟨D.latitude (t,z),hz⟩)))
        apply f.eq_symm_apply.mpr
        have ee : (⟨(up v).map (D.latitude (t,z)),show _ from
            ((up v).over _).symm ▸ hz⟩ : part E.suspend S) =
            ⟨E.latitude (t,b.val),b.property⟩ := Subtype.ext (up_lat v t z)
        rw [ee,lf,le t a]
        exact (up_lat (reduce (restrictMap v S)) t (input D S a)).symm
  have tr := FibreSectionModel.Layer.upTrack ops hv 1
  change Track (up (reduce (restrictMap v S))) (up (nil _ _ _)) at tr
  rw [Pinch.up_nil] at tr
  rw [eq]
  have t := FibreSectionModel.Layer.trComp tr r j
  have et : comp r (comp (nil _ _ _) j) = nil _ _ _ := extMap fun _ => r.based _
  exact et ▸ t

lemma inclusion_null (D : Sectioned X) (hs : IsClosed S) (h : S ⊆ A) (n : ℕ) :
    Track (reduce (restrictMap (ops.liftMap (includeBase D A) n) S)) (nil _ _ _) := by
  induction n with
  | zero => exact null_reduction _ (cylinder_null D h)
  | succ n ih => exact suspend_null _ hs ih

end Restriction

/-- The evaluation is zero on every closed portion of the trivialized
subcomplex. The nullhomotopy comes from the actual cone coordinate. -/
theorem EvaluationData.relative {q : C(V,X)} (M : EvaluationData q)
    (D : Sectioned X) (hs : IsClosed S) (h : S ⊆ A) (r s : ℕ)
    (x : ab ops (stage (obj D A) r) (target q s)) :
    pairing (M.stable s) M.j (stage D r) S hs
      (action.pre _ (ops.liftMap (includeBase D A) r) x) = 0 := by
  rw [(FibreFilteredPairing.compatibility ops action q M.output s (M.stable s) M.j).1]
  exact Puppe.pre_zero _ (Restriction.inclusion_null D hs h r) _

end IndexGeometry.TOP08.FibreEvaluation
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily FibreEvaluationSpec SectionModel
open FilteredPairing FilteredPairing.Transport
open FibreThomTower (pos neg shifts src grp sub diagram)
open FibreFilteredPairing (thomInput closedSkeleton)
open Towers (ops)
open Puppe (action)
open Shift (cancel)
universe u
variable {X U V : TopCat.{u}} [CWStructure X]
  (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (B : BasedSpace.{u})
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Pinch.stableGroup

theorem stepInclusion (X : TopCat.{u}) [CWStructure X] (i : ℤ) :
    skeleton X (-(i+1)) ⊆ skeleton X (-i) := Towers.sk_mono (by omega)

/-- Insert a parameter into the actual source Thom tower. The middle
map evaluates on the quotient cone, and the last map uses the same
change of suspension indices as the two connecting homomorphisms. -/
def OnThomRow (i n n' : ℤ) (b : B)
    (m : Morph ops (origin (tensor (fibreCone p) B) (stepInclusion X i))
      (dest q (stepInclusion X i)) (pos k n) (neg k n) (pos l n') (neg l n')) : Prop :=
  let A := skeleton X (-(i+1))
  let C := skeleton X (-i)
  let h := stepInclusion X i
  let D := tensor (fibreCone p) B
  let F := diagram ops cancel p k
  let G := diagram ops cancel q l
  ∃ (c : Thom.Action ops cancel (sub p h) (subspace D h)
         (thomInput p B b A) (thomInput p B b C) _ _ _ _ (shifts k n))
    (t : grp ops (pos k (n+1)) (neg k (n+1)) (origin D h).U →+
         grp ops (pos l (n'+1)) (neg l (n'+1)) (dest q h).U),
    let left := m.left.comp (FibreThomTower.induced ops (thomInput p B b A) (pos k n) (neg k n))
    let right := m.right.comp (FibreThomTower.induced ops (thomInput p B b C) (pos k n) (neg k n))
    let middle := m.middle.comp (FibreStableCone.post ops (src (pos k n)) c.map)
    let next := t.comp (FibreThomTower.induced ops (thomInput p B b A) (pos k (n+1)) (neg k (n+1)))
    (∀ x, t (FibreThomTower.align ops cancel (origin D h).U _ _ _ _ (shifts k n) x) =
      FibreThomTower.align ops cancel (dest q h).U _ _ _ _ (shifts l n') (m.last x)) ∧
    (∀ x, right (F.i i n x) = G.i i n' (left x)) ∧
    (∀ x, middle (F.j i n x) = G.j i n' (right x)) ∧
    ∀ x, next (F.k i n x) = G.k i n' (middle x)

theorem onThomRow (i n n' : ℤ) (b : B)
    (m : Morph ops (origin (tensor (fibreCone p) B) (stepInclusion X i))
      (dest q (stepInclusion X i)) (pos k n) (neg k n) (pos l n') (neg l n')) :
    OnThomRow p q k l B i n n' b m := by
  let h := stepInclusion X i
  obtain ⟨c⟩ := FibreFilteredPairing.inputCompatibility ops cancel coneLaws p B b h
    _ _ _ _ (shifts k n)
  obtain ⟨t,ht,ht'⟩ := FibreFilteredPairing.alignedBoundary ops cancel _ _ _ _ _ _ m
    _ _ _ _ (shifts k n) (shifts l n')
  refine ⟨c,t,ht,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact (congrArg m.right (c.i x)).trans (m.i _)
  · exact (congrArg m.middle (c.j x)).trans (m.j _)
  · exact (congrArg t (c.k x).symm).trans (ht' _)

variable [Finite (Σ n, Cell X n)]
/-- A stable section of homotopy degree v-u acts from total degree
-n to -n+(v-u). At arbitrarily late stages the maps on the two
skeleta and on the intervening cone come from one representative.
The two routes retain the transposition on suspended boundaries. -/
def EvaluationData.SkeletalAction (M : EvaluationData q) (i u v n : ℤ) : Prop :=
    let A := skeleton X (-(i+1))
    let C := skeleton X (-i)
    let h := stepInclusion X i
    let D := tensor (fibreCone p) B
    let r := l + (v-u).toNat
    let s := k + (-(v-u)).toNat
    let n' := n-(v-u)
    let a := pos k n
    let b := neg k n
    let c := pos l n'
    let d := neg l n'
    ∃ ev : (sectionDiagram ops action cancel (source p l B) (target q k)).total (u-v) →
        Morph ops (origin D h) (dest q h) a b c d,
      ∀ x, (∀ y : B, OnThomRow p q k l B i n n' y (ev x)) ∧
      ∀ m : ℕ, ∃ (t z : ℕ) (_ : m ≤ t)
        (f : Maps (stage (stage D r) t) (stage (target q s) t))
        (α : Change ops (origin D h) a b z (r+t)) (β : Change ops (dest q h) c d z (s+t)),
        grading p q k l B u v x = cls (D := stage D r) (E := target q s) t f ∧
        Route ops cancel (origin D h) a b α ∧ Route ops cancel (dest q h) c d β ∧
        let F := renameMap (flatten D r t) (flatten (fibreCone q) s t)
          (FibreStableCone.comp (ops.liftMap (ops.liftMap M.j s) t) f)
        ∃ j : Face ops (origin D h) (dest q h) (r+t) (s+t),
          (∀ w y, j.l.map (atWord (origin D h).U _ w (input D A y)) =
            (M.output.out _).val A (F.map (atWord D _ w y.val))) ∧
          (∀ w y, j.g.map (atWord (origin D h).V _ w (input D C y)) =
            (M.output.out _).val C (F.map (atWord D _ w y.val))) ∧
          Realizes α β (ev x) j

theorem EvaluationData.skeleta (M : EvaluationData q) (i u v n : ℤ) :
    M.SkeletalAction p q k l B i u v n := by
  unfold EvaluationData.SkeletalAction
  intro A C h D r s n' a b c d
  obtain ⟨ev,he⟩ := FibreFilteredPairing.sectionAction ops action cancel coneLaws
    p q k l B (sections p q k l B) M.j M.output (closedSkeleton X _) (closedSkeleton X _)
      h u v n
  exact ⟨ev,fun x => ⟨fun y => onThomRow p q k l B i n n' y (ev x),he x⟩⟩

end IndexGeometry.TOP08.FibreEvaluation
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily FibreEvaluationSpec SectionModel FilteredPairing
open Towers (ops)
open Puppe (action)
open Shift (cancel)
open FibreFilteredPairing (thomInput)
universe u
variable {X U V : TopCat.{u}} {D E : Sectioned X} (B : BasedSpace.{u})

namespace Parameter
def onSmash {K L : BasedSpace.{u}} (f : BasedMap K L) :
    BasedMap (parameterSmash B K) (parameterSmash B L) := by
  let g : C(B × K,parameterSmash B L) :=
    ⟨fun z => smashPair B L z.1 (f z.2),
      continuous_quot_mk.comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))⟩
  have ax (z : B × K) (h : z.1 = B.point ∨ z.2 = K.point) :
      g z = (parameterSmash B L).point :=
    Quot.sound ⟨h.imp_right (fun e => (congrArg f e).trans f.point_eq),.inl rfl⟩
  exact ⟨⟨Quot.lift g (fun a b h => (ax a h.1).trans (ax b h.2).symm),
    continuous_quot_lift _ g.continuous⟩,Quot.sound ⟨.inl rfl,.inl rfl⟩⟩

lemma invertSmash {K L : BasedSpace.{u}} (f : BasedMap K L) (g : BasedMap L K)
    (e : Function.LeftInverse g f) : Function.LeftInverse (onSmash B g) (onSmash B f) := by
  intro z
  induction z using Quot.ind with
  | _ z => exact congrArg (smashPair B K z.1) (e z.2)

open FibreFilteredPairing.Restriction in
/-- The inputs of the skeletal pairing are precisely the inclusions at
parameters in the smash with the Thom space of the pullback. -/
theorem restrictedSmash [LocallyCompactSpace B] (p : C(U,X)) (A : Set X) (h : IsClosed A) :
    ∃ e : (restrict (tensor (fibreCone p) B) A).reduced ≃ₜ parameterSmash B (thomOn p A),
      e (restrict (tensor (fibreCone p) B) A).reduced.point =
        (parameterSmash B (thomOn p A)).point ∧
      ∀ b z, e ((thomInput p B b A).map z) = smashPair B (thomOn p A) b z := by
  obtain ⟨e,ep,he⟩ := FibreFilteredPairing.restrictedTensor parameterLaw
    (fibreCone p) A h B inferInstance
  let r := away p A h
  let s := FibreFilteredPairing.Restriction.into p A
  let t : parameterSmash B (restrict (fibreCone p) A).reduced ≃ₜ
      parameterSmash B (thomOn p A) :=
    ⟨⟨onSmash B r,onSmash B s,invertSmash B r s (FibreFilteredPairing.Restriction.left p A h),
        invertSmash B s r (FibreFilteredPairing.Restriction.right p A h)⟩,
      (onSmash B r).hom.continuous,(onSmash B s).hom.continuous⟩
  refine ⟨e.trans t,(congrArg t ep).trans (onSmash B r).point_eq,?_⟩
  intro b z
  let j := reduce (restrictMap (FibreFilteredPairing.insertParameter (fibreCone p) B b) A)
  have hx (w) : e (j.map w) = smashPair B (restrict (fibreCone p) A).reduced b w := by
    refine ThomFamilies.sectionInd (restrict (fibreCone p) A)
      (P := fun w => e (j.map w) = smashPair B (restrict (fibreCone p) A).reduced b w)
      ?_ (he b) w
    exact ep.trans (axis_zero _ B (.inr rfl)).symm
  exact (congrArg t (hx (s z))).trans
    (congrArg (smashPair B (thomOn p A) b) (FibreFilteredPairing.Restriction.right p A h z))

/-- The relative representative evaluates the selected homotopy on
the whole cylinder, including after moving the parameter across n shifts. -/
theorem relativeParameter [LocallyCompactSpace B] (n : ℕ) (A : Set X)
    (f : Maps (stage (tensor D B) n) E) (H : Trivialization (moveParameter D B n E f) A) :
    let W := stage D n
    let F := tensor W B
    ∃ (j : BasedMap (restrict F A).reduced F.reduced)
      (e : F.reduced ≃ₜ parameterSmash B W.reduced) (g : BasedMap (mappingCone j) E.reduced),
      (∀ z, j ((restrict F A).collapse z) = F.collapse z.val) ∧
      (∀ b z, e (F.collapse (pair W B (b,z))) = smashPair B W.reduced b (W.collapse z)) ∧
      (∀ b z, g (coneInclusion j (e.symm (smashPair B W.reduced b (W.collapse z)))) =
        E.collapse (f.map ((insert D B n b).map z))) ∧
      (∀ t z, g (coneCylinder j (t,(restrict F A).collapse z)) = E.collapse (H.H (t,z))) ∧
      ∀ z, g (coneInclusion j z) = (reduce (moveParameter D B n E f)).map z :=
  FibreFilteredPairing.finite parameterLaw relativeEvaluation (stage D n) E B
    inferInstance A (moveParameter D B n E f) H

end Parameter

variable {q : C(V,X)} (M : EvaluationData q)
/-- Passing from a representative to its stable class agrees with
evaluation on each closed set. In degree zero this is the map T(h). -/
theorem EvaluationData.class_zero (k : ℕ) (f : Maps D (target q k))
    (F : Filtered ops cancel q M.j M.output k f) (A : Set X) (ha : IsClosed A) :
    pairing (M.stable k) M.j D A ha (cls (D := D) (E := target q k) 0 f) =
    cls (D := R (restrict D A)) (E := outputStage q k A) 0 (F.atSet A ha) := by
  unfold pairing
  erw [AddMonoidHom.comp_apply,FibreStableCone.post_cls]
  obtain ⟨g,hg,eg⟩ := (M.stable k).formula D A ha 0
    (FibreStableCone.comp (ops.liftMap (ops.liftMap M.j k) 0) f)
  refine hg.trans (congrArg (cls (D := R (restrict D A)) (E := outputStage q k A) 0) ?_)
  apply FibreStableCone.extMap
  intro z
  refine ThomFamilies.sectionInd (restrict D A)
    (P := fun z => g.map z = (F.atSet A ha).map z)
    ((g.based .unit).trans ((F.atSet A ha).based .unit).symm) ?_ z
  intro y
  exact (eg () y).trans (((M.stable k).start A _).trans (F.formula A ha y).symm)

end IndexGeometry.TOP08.FibreEvaluation
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily FibreEvaluationSpec SectionModel FilteredPairing
open Relative SectionDegree
open Towers (ops)
open Puppe (action)
open Shift (cancel)
universe u
variable {X U V : TopCat.{u}} {q : C(V,X)} {D E : Sectioned X}
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace EvaluationData
variable (M : EvaluationData q)

def atTarget {W : Sectioned X} {s : ℕ} (e : W = target q s)
    (D : Sectioned X) (A : Set X) (ha : IsClosed A) :
    ab ops D W →+ subAb ops D q s A := by
  subst W
  exact pairing (M.stable s) M.j D A ha

lemma atTarget_pre {W : Sectioned X} {s : ℕ} (e : W = target q s)
    (v : Maps D E) (A : Set X) (ha : IsClosed A) (x : ab ops E W) :
    M.atTarget e D A ha (action.pre W v x) =
      action.pre (outputStage q s A) (reduce (restrictMap v A)) (M.atTarget e E A ha x) := by
  subst W
  exact (FibreFilteredPairing.compatibility ops action q M.output s (M.stable s) M.j).1 v A ha x

def evaluated (k m : ℕ) (D : Sectioned X) (A : Set X) (ha : IsClosed A) :
    ab ops D (stage (target q k) m) →+ subAb ops D q (k+m) A :=
  M.atTarget (Transport.flatten (paths (fibreCone q)) k m) D A ha

lemma evaluated_pre (k m : ℕ) (v : Maps D E) (A : Set X) (ha : IsClosed A)
    (x : ab ops E (stage (target q k) m)) :
    M.evaluated k m D A ha (action.pre _ v x) =
      action.pre (outputStage q (k+m) A) (reduce (restrictMap v A))
        (M.evaluated k m E A ha x) :=
  M.atTarget_pre _ v A ha x

/-- Compatibility on both faces of the section exact couple at every
closed set. The connecting map on the section side reverses the
cylinder coordinate. The same comparison works before restriction. -/
def SectionBoundary (D : Sectioned X) (k : ℕ) {A C : Set X} (h : A ⊆ C) (n : ℤ) : Prop :=
    ∃ j : Comparison ops action cancel D (target q k) h n,
    let m := (-(n+1)).toNat
    let W := stage (localObj D h) m
    let F := stage (obj D C) m
    let E := target q k
    let T := stage E (n+1).toNat
    (∀ x, naturalEvaluation.ev F T (connecting ops action E (change D h) n (j.iso x)) =
      action.pre (R T) (reduce j.delta)
        (naturalEvaluation.ev W.suspend T (align ops cancel (localObj D h) E _ _ _ _ (indices n) x))) ∧
    (∀ w z, (reduce j.delta).map (F.collapse
      (atWord (obj D C) m w ((includeBase D C).map z))) = W.suspend.reduced.point) ∧
    (∀ w t z, (reduce j.delta).map (F.collapse
      (atWord (obj D C) m w (cylinder D C (t,z)))) =
      W.suspend.collapse (W.latitude (unitInterval.symm t,atWord (localObj D h) m w (piece D h z)))) ∧
    ∀ S (hs : IsClosed S),
    (∀ x, M.evaluated k (n+1).toNat F S hs (connecting ops action E (change D h) n (j.iso x)) =
      action.pre _ (reduce (restrictMap j.delta S))
        (M.evaluated k (n+1).toNat W.suspend S hs
          (align ops cancel (localObj D h) E _ _ _ _ (indices n) x))) ∧
    ∀ x, M.evaluated k n.toNat (stage (localObj D h) (-n).toNat) S hs
      (j.iso.symm (toLayer ops action cancel E (change D h) n x)) =
      action.pre _ (reduce (restrictMap (ops.liftMap j.res (-n).toNat) S))
        (M.evaluated k n.toNat (stage (obj D A) (-n).toNat) S hs x)

theorem sectionBoundary (D : Sectioned X) (k : ℕ) {A C : Set X} (h : A ⊆ C) (n : ℤ) :
    M.SectionBoundary D k h n := by
  obtain ⟨j,eq,base,side,_⟩ := FibreFilteredPairing.signedLayers ops action cancel
    naturalEvaluation D (target q k) h n
  refine ⟨j,eq,base,side,fun S hs => ⟨?_,?_⟩⟩
  · intro x
    rw [j.k]
    exact M.evaluated_pre _ _ _ _ _ _
  · intro x
    rw [← j.j,j.iso.symm_apply_apply]
    exact M.evaluated_pre _ _ _ _ _ _

variable [CWStructure X] [Finite (Σ n, Cell X n)]
/-- Relative vanishing on the filtration of the section sequence, using
the finite nullhomotopy description of its image. -/
theorem filtration_zero (p : C(U,X)) (k l : ℕ) (B : BasedSpace.{u}) (a n : ℤ)
    (x : degree ops (source p l B) (target q k) n)
    (hx : filtered (source p l B) (target q k) ops (sections p q k l B).J
      (skeleton X (a-1)) n x) :
    M.evaluated k n.toNat (stage (source p l B) (-n).toNat)
      (skeleton X (a-1)) (FibreFilteredPairing.closedSkeleton X _) x = 0 := by
  obtain ⟨y,rfl⟩ := ((sections p q k l B).filtration a n x).mpr hx
  refine (M.evaluated_pre k n.toNat (ops.liftMap (includeBase (source p l B)
    (skeleton X (a-1))) (-n).toNat) _ (FibreFilteredPairing.closedSkeleton X _) y).trans ?_
  exact Puppe.pre_zero _ (Restriction.inclusion_null _ (FibreFilteredPairing.closedSkeleton X _)
    (Set.Subset.refl _) _) _
end EvaluationData

end IndexGeometry.TOP08.FibreEvaluation
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP08.FibreEvaluation.Composition
open ThomFamily FibreEvaluationSpec SectionModel
open FibreStableCone (post comp up)
open FilteredPairing.Transport (flatten)
open Towers (ops)
open Shift (cancel)
open SectionDegree (ab)
universe u
variable {X : TopCat.{u}} {D E F : Sectioned X}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup

def raiseBoth (D E : Sectioned X) :
    ∀ n : ℕ, Stable D E ∅ ≃+ Stable (stage D n) (stage E n) ∅
  | 0 => .refl _
  | n+1 => (raiseBoth D E n).trans (cancel.drop (stage D n) (stage E n) ∅).symm

lemma unshift (n r : ℕ) (f : Maps (stage (stage D n) r) (stage (stage E n) r)) :
    (raiseBoth D E n).symm (cls (D := stage D n) (E := stage E n) r f) =
      cls (D := D) (E := E) (n+r) (renameMap (flatten D n r) (flatten E n r) f) := by
  induction n generalizing r with
  | zero =>
    have e : ∀ (s : ℕ) (h : r = s),
        cls (D := D) (E := E) r f =
          cls (D := D) (E := E) s (renameMap (congrArg (stage D) h) (congrArg (stage E) h) f) := by
      rintro _ rfl
      rfl
    exact e _ (Nat.zero_add r).symm
  | succ n ih =>
    change (raiseBoth D E n).symm (cancel.drop (stage D n) (stage E n) ∅
      (cls (D := (stage D n).suspend) (E := (stage E n).suspend) r f)) = _
    rw [cancel.formula,ih]
    have e : ∀ s (h : n+(r+1) = s),
        cls (D := D) (E := E) (n+(r+1))
          (renameMap (flatten D n (r+1)) (flatten E n (r+1))
            (renameMap (tail_eq (stage D n) r) (tail_eq (stage E n) r) f)) =
        cls (D := D) (E := E) s (renameMap (((tail_eq (stage D n) r).trans
          (flatten D n (r+1))).trans (congrArg (stage D) h))
          (((tail_eq (stage E n) r).trans (flatten E n (r+1))).trans (congrArg (stage E) h)) f) := by
      rintro _ rfl
      apply congrArg (cls (D := D) (E := E) _)
      exact rename_twice _ _ _ _ _
    exact e _ (by omega)
where
  rename_twice {D E U V W Z : Sectioned X} (a : D = U) (b : E = V) (c : U = W) (d : V = Z)
      (v : Maps D E) :
      renameMap c d (renameMap a b v) = renameMap (a.trans c) (b.trans d) v := by
    cases a; cases b; cases c; cases d; rfl

lemma at_stage (n : ℕ) (v : Maps (stage D n) (stage E n)) :
    raiseBoth D E n (cls (D := D) (E := E) n v) =
      cls (D := stage D n) (E := stage E n) 0 v :=
  (raiseBoth D E n).eq_symm_apply.mp (unshift n 0 v).symm

def applyMap (D : Sectioned X) (n : ℕ) (g : Maps (stage E n) (stage F n)) :
    Stable D E ∅ →+ Stable D F ∅ :=
  (raiseBoth D F n).symm.toAddMonoidHom.comp
    ((post ops (stage D n) g).comp (raiseBoth D E n).toAddMonoidHom)

/-- Compose on the suspension limit. The representative of the
postcomposing map determines how far to raise the first factor. -/
def act (D : Sectioned X) : Stable E F ∅ → (Stable D E ∅ →+ Stable D F ∅) :=
  Quot.lift (fun p : Rep E F ∅ => applyMap D p.1 p.2) (by
    intro _ _ h
    apply AddMonoidHom.ext
    intro x
    cases h with
    | @track n g g' h =>
      exact congrArg (raiseBoth D F n).symm (track_post h (A := ∅) (raiseBoth D E n x))
    | @raise n g g' h =>
      rw [Shift.up_eq h]
      let T := stage D n
      let R := cancel.drop T (stage E n) ∅
      symm
      exact congrArg (raiseBoth D F n).symm ((coneLaws.natural T g (R.symm
        (raiseBoth D E n x))).trans (congrArg (post ops T g) (R.apply_symm_apply _))))

lemma act_cls (n : ℕ) (g : Maps (stage E n) (stage F n)) (f : Maps (stage D n) (stage E n)) :
    act D (cls (D := E) (E := F) n g) (cls (D := D) (E := E) n f) =
      cls (D := D) (E := F) n (comp g f) := by
  change (raiseBoth D F n).symm (post ops (stage D n) g
    (raiseBoth D E n (cls (D := D) (E := E) n f))) = _
  rw [at_stage,FibreStableCone.post_cls]
  exact unshift n 0 _

end IndexGeometry.TOP08.FibreEvaluation.Composition
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP08.FibreEvaluation.Composition
open ThomFamily FibreEvaluationSpec SectionModel
open FibreStableCone (post comp up lift_stage)
open FilteredPairing.Transport (flatten)
open Towers (ops)
open Shift (cancel)
open SectionDegree (ab)
universe u
variable {X : TopCat.{u}} {D E F : Sectioned X}
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup

lemma commonStage (x : Stable D E ∅) (y z : Stable E F ∅) :
    ∃ (n : ℕ) (f : Maps (stage D n) (stage E n)) (g h : Maps (stage E n) (stage F n)),
      x = cls (D := D) (E := E) n f ∧ y = cls (D := E) (E := F) n g ∧
      z = cls (D := E) (E := F) n h := by
  obtain ⟨m,g,h,rfl,rfl⟩ := Towers.pair_late y z
  obtain ⟨n,hn,f,rfl⟩ := FibreFilteredPairing.late ops D E x (m+2)
  obtain ⟨g',e⟩ := FibreFilteredPairing.StablePair.sync ops _ g _ hn
  obtain ⟨h',k⟩ := FibreFilteredPairing.StablePair.sync ops _ h _ hn
  exact ⟨n,f,g',h',rfl,e,k⟩

lemma act_add (x : Stable D E ∅) (y z : Stable E F ∅) :
    act D (y+z) x = act D y x + act D z x := by
  obtain ⟨n,f,g,h,rfl,rfl,rfl⟩ := commonStage x y z
  have twice {U V : Sectioned X} (v : Maps (stage U n) (stage V n)) :
      cls (D := U) (E := V) n v = cls (D := U) (E := V) (n+2) (up (up v)) :=
    (show cls (D := U) (E := V) n v = cls (D := U) (E := V) (n+1) (up v)
      from Quot.sound (.raise (lift_stage v).choose_spec)).trans
        (Quot.sound (.raise (lift_stage (up v)).choose_spec))
  rw [twice f,twice g,twice h]
  change act D ((Pinch.stableGroup E F ∅).add _ _) _ = (Pinch.stableGroup D F ∅).add _ _
  rw [Pinch.sum_formula, act_cls, act_cls, act_cls, Pinch.sum_formula]
  exact congrArg (cls (D := D) (E := F) (n+2)) (Puppe.pre_join (up f) (up (up g)) (up (up h)))

def compose (D E F : Sectioned X) :
    Stable E F ∅ →+ (Stable D E ∅ →+ Stable D F ∅) where
  toFun := act D
  map_add' y z := AddMonoidHom.ext fun x => act_add x y z
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    exact (add_left_cancel (show act D (0 : Stable E F ∅) x + act D (0 : Stable E F ∅) x =
      act D (0 : Stable E F ∅) x + 0 from
      (act_add x (0 : Stable E F ∅) 0).symm.trans (by rw [add_zero,add_zero])))

lemma finiteComposite (x : Stable D E ∅) (y : Stable E F ∅) (m : ℕ) :
    ∃ n ≥ m, ∃ (f : Maps (stage D n) (stage E n)) (g : Maps (stage E n) (stage F n)),
      x = cls (D := D) (E := E) n f ∧ y = cls (D := E) (E := F) n g ∧
      compose D E F y x = cls (D := D) (E := F) n (comp g f) := by
  obtain ⟨r,hr,g,rfl⟩ := FibreFilteredPairing.late ops E F y m
  obtain ⟨n,hn,f,rfl⟩ := FibreFilteredPairing.late ops D E x r
  obtain ⟨g',e⟩ := FibreFilteredPairing.StablePair.sync ops _ g _ hn
  rw [e]
  exact ⟨n,hr.trans hn,f,g',rfl,rfl,act_cls n g' f⟩

/-- Simultaneous suspension and identification of the two stages. -/
def change (D E : Sectioned X) (n : ℕ) {D' E' : Sectioned X}
    (d : stage D n = D') (e : stage E n = E') :
    Stable D E ∅ ≃+ Stable D' E' ∅ := by
  subst D' E'
  exact raiseBoth D E n

def adjust (D E : Sectioned X) (a b c d : ℕ) (h : a+d = c+b) :
    Stable (stage D a) (stage E b) ∅ ≃+ Stable (stage D c) (stage E d) ∅ :=
  (change (stage D a) (stage E b) c (flatten D a c) (flatten E b c)).trans
    (change (stage D c) (stage E d) a
      ((flatten D c a).trans (congrArg (stage D) (Nat.add_comm c a)))
      ((flatten E d a).trans (congrArg (stage E) (by omega)))).symm

end IndexGeometry.TOP08.FibreEvaluation.Composition
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP08.FibreEvaluation.ThomMap
open ThomFamily FibreEvaluationSpec SectionModel
open ThomFamilies.FibreModel (coneIn coneOut)
open FibreStableCone (post comp)
open FilteredPairing (R reduce)
open Towers (ops)
open Puppe (action)
open Shift (cancel)
open ReductionMaps (reduction)
universe u
variable {X U V : TopCat.{u}} {D E : Sectioned X}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup

def enter (D : Sectioned X) (n : ℕ) : Maps (stage (R D) n) (R (stage D n)) where
  map := ⟨((reduction D).e n).symm,((reduction D).e n).symm.continuous⟩
  «over» _ := rfl
  based _ := ((reduction D).e n).symm_apply_eq.mpr ((reduction D).based n).symm
  vanishes _ e := e.elim

def leave (D : Sectioned X) (n : ℕ) : Maps (R (stage D n)) (stage (R D) n) where
  map := ⟨(reduction D).e n,((reduction D).e n).continuous⟩
  «over» _ := rfl
  based _ := (reduction D).based n
  vanishes _ e := e.elim

variable (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (B : BasedSpace.{u})
open FibreFilteredPairing (insertParameter)

/-- Input and output coordinates use the quotient by the section at the
specified suspension heights. -/
def input (b : B) (r : ℕ) :
    Maps (stage (atPt (space p)) r) (R (stage (tensor (fibreCone p) B) r)) :=
  comp (enter _ r) (ops.liftMap
    (comp (reduce (insertParameter (fibreCone p) B b)) (ptMap (coneIn p))) r)

def output (s : ℕ) : Maps (R (stage (fibreCone q) s)) (stage (atPt (space q)) s) :=
  comp (ops.liftMap (ptMap (coneOut q)) s) (leave (fibreCone q) s)

def fromQuotient {K : Sectioned pt.{u}} (r s : ℕ)
    (e : Maps K (R (stage (tensor (fibreCone p) B) r))) :
    Stable (stage (tensor (fibreCone p) B) r) (stage (fibreCone q) s) ∅ →+
      Stable K (stage (atPt (space q)) s) ∅ :=
  (post ops K (output q s)).comp ((action.pre _ e).comp
    (naturalEvaluation.ev (stage (tensor (fibreCone p) B) r) (stage (fibreCone q) s)))

lemma fromQuotient_cls {K : Sectioned pt.{u}} (r s : ℕ)
    (e : Maps K (R (stage (tensor (fibreCone p) B) r)))
    (f : Maps (stage (tensor (fibreCone p) B) r) (stage (fibreCone q) s)) :
    fromQuotient p q B r s e (cls (D := stage (tensor (fibreCone p) B) r)
        (E := stage (fibreCone q) s) 0 f) =
      cls (D := K) (E := stage (atPt (space q)) s) 0
        (comp (output q s) (comp (reduce f) e)) :=
  congrArg (fun x => post ops K (output q s) (action.pre _ e x))
    (naturalEvaluation.degreeZero f)

abbrev degreeMap (K L : BasedSpace.{u}) (k l : ℕ) (i : ℤ) :=
  Stable (stage (atPt K) (l+i.toNat)) (stage (atPt L) (k+(-i).toNat)) ∅

@[instance_reducible] def sectionGroup (i : ℤ) : AddCommGroup (Sections p q k l i B ∅) :=
  ops.group _ _ ∅

attribute [local instance] sectionGroup

def atParameter (i : ℤ) (b : B) :
    Sections p q k l i B ∅ →+ degreeMap (space p) (space q) k l i :=
  fromQuotient p q B _ _ (input p B b _)

def point (K : BasedSpace.{u}) (b : B) : BasedMap K (parameterSmash B K) :=
  ⟨⟨smashPair B K b,continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩,
    Quot.sound ⟨.inr rfl,.inl rfl⟩⟩

variable [LocallyCompactSpace B]

def parameterInput (r : ℕ) : Maps (stage (atPt (parameterSmash B (space p))) r)
    (R (stage (tensor (fibreCone p) B) r)) :=
  comp (enter _ r) (ops.liftMap (ptMap ((pack (fibreCone p) B).comp
    (Parameter.onSmash B (coneIn p)))) r)

def smash (i : ℤ) : Sections p q k l i B ∅ →+
    degreeMap (parameterSmash B (space p)) (space q) k l i :=
  fromQuotient p q B _ _ (parameterInput p B _)

lemma atPoint (b : B) (r : ℕ) :
    comp (parameterInput p B r) (ops.liftMap (ptMap (point B (space p) b)) r) =
      input p B b r := by
  let D := fibreCone p
  let g := ptMap ((pack D B).comp (Parameter.onSmash B (coneIn p)))
  let v := ptMap (point B (space p) b)
  have e : comp g v = comp (reduce (insertParameter D B b)) (ptMap (coneIn p)) := by
    apply FibreStableCone.extMap
    intro z
    have eq (w : D.reduced) :
        pack D B (smashPair B D.reduced b w) = (reduce (insertParameter D B b)).map w := by
      refine ThomFamilies.sectionInd D (P := fun w =>
        pack D B (smashPair B D.reduced b w) = (reduce (insertParameter D B b)).map w)
        rfl (fun _ => rfl) w
    exact eq (coneIn p z)
  exact congrArg (comp (enter (tensor D B) r))
    ((FibreThomTower.lift_comp ops g v r).symm.trans (congrArg (fun w => ops.liftMap w r) e))

theorem specializes (i : ℤ) (b : B) (h : Sections p q k l i B ∅) :
    action.pre _ (ops.liftMap (ptMap (point B (space p) b)) (l+i.toNat)) (smash p q k l B i h) =
      atParameter p q k l B i b h := by
  let r := l+i.toNat
  let s := k+(-i).toNat
  let v := ops.liftMap (ptMap (point B (space p) b)) r
  let x := naturalEvaluation.ev (stage (tensor (fibreCone p) B) r) (stage (fibreCone q) s) h
  refine (FibreFilteredPairing.prePost ops action v (output q s)
    (action.pre _ (parameterInput p B r) x)).symm.trans ?_
  exact congrArg (post ops _ (output q s)) ((Puppe.pre_comp v (parameterInput p B r) x).trans
    (congrArg (fun a => action.pre _ a x) (atPoint p B b r)))

end IndexGeometry.TOP08.FibreEvaluation.ThomMap
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP08.FibreEvaluation.ThomMap
open ThomFamily FibreEvaluationSpec SectionModel
open FibreStableCone (comp)
open FilteredPairing (reduce)
open FilteredPairing.Transport (flatten)
open IndexGeometry.TOP08.FibreEvaluation.Composition
open Towers (ops)
open Puppe (action)
open Shift (cancel)
universe u
variable {X U V : TopCat.{u}} (p : C(U,X)) (q : C(V,X)) (k l : ℕ)
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup sectionGroup

/-- Raise the Thom input and the map to the same middle suspension,
compose, then remove simultaneous suspensions. The result adds the
homotopy degrees, even if the input or the result has negative degree. -/
def applyThom (i n : ℤ) : degreeMap (space p) (space q) k l i →+
    (thomPi p k n →+ thomPi q l (n+i)) := by
  let a := (n+k).toNat
  let b := (-(n+k)).toNat
  let r := l+i.toNat
  let s := k+(-i).toNat
  let W := atPt (TOP05.Spaces.plus pt.{u})
  let D := atPt (space p)
  let E := atPt (space q)
  let left := change (stage W a) (stage D b) r (flatten W a r) (flatten D b r)
  let right := change (stage D r) (stage E s) b
    ((flatten D r b).trans (congrArg (stage D) (Nat.add_comm r b))) (flatten E s b)
  let endMap := adjust W E (a+r) (s+b) (n+i+l).toNat (-(n+i+l)).toNat (by
    unfold a b r s
    omega)
  let mul := (compose (stage W (a+r)) (stage D (b+r)) (stage E (s+b))).comp
    right.toAddMonoidHom
  refine ⟨⟨fun h => endMap.toAddMonoidHom.comp ((mul h).comp left.toAddMonoidHom),?_⟩,?_⟩
  · apply AddMonoidHom.ext
    intro x
    change endMap (mul 0 (left x)) = 0
    rw [map_zero,AddMonoidHom.zero_apply,map_zero]
  · intro h g
    apply AddMonoidHom.ext
    intro x
    change endMap (mul (h+g) (left x)) = endMap (mul h (left x)) + endMap (mul g (left x))
    rw [map_add,AddMonoidHom.add_apply,map_add]

def evaluation (B : BasedSpace.{u}) (b : B) (i n : ℤ) : Sections p q k l i B ∅ →+
    (thomPi p k n →+ thomPi q l (n+i)) :=
  (applyThom p q k l i n).comp (atParameter p q k l B i b)

/-- For h of degree zero, the value on a is the composite T(h) a.
On a finite h, T(h) is given here by the actual two section quotients. -/
theorem degreeZero (B : BasedSpace.{u}) (b : B) (n : ℤ)
    (h : Maps (source p l B) (stage (fibreCone q) k)) (a : thomPi p k n) :
    evaluation p q k l B b 0 n
      (cls (D := source p l B) (E := stage (fibreCone q) k) 0 h) a =
    applyThom p q k l 0 n (cls (D := stage (atPt (space p)) l)
      (E := stage (atPt (space q)) k) 0
      (comp (output q k) (comp (reduce h) (input p B b l)))) a :=
  congrArg (fun x => applyThom p q k l 0 n x a) (fromQuotient_cls p q B l k (input p B b l) h)

open CellPages SectionDegree
/-- Omitting the unit smash and the path replacement gives exactly
the normalized groups of maps between the two original cones. -/
theorem unparametrized [CWStructure X] [Finite (Σ n, Cell X n)] (hq : Fibration q)
    (a b : ℤ) :
    Nonempty ((sections p q k l unitParam).T.A (a-b) ≃+
      ab ops (stage (fibreCone p) (l+(b-a).toNat)) (stage (fibreCone q) (k+(-(b-a)).toNat))) := by
  obtain ⟨e⟩ := (abutments p q k l unitParam (evaluationData q hq)).1 a b
  have h := (DiskModel.unitTensor (fibreCone p)).shift ops (l+(b-a).toNat)
  exact ⟨e.trans (h.sourceIso ops action _).some⟩

end IndexGeometry.TOP08.FibreEvaluation.ThomMap
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP08.FibreEvaluation.EvaluationData
open ThomFamily FibreEvaluationSpec SectionModel FilteredPairing SectionDegree
open FibreStableCone (post comp)
open FibreFilteredPairing.StablePair (generators word_proj liftWord)

open Towers (ops)
open Puppe (action)
universe u
variable {X V : TopCat.{u}} {D E : Sectioned X} {q : C(V,X)} (M : EvaluationData q)
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

def inclusion (D : Sectioned X) (A : Set X) : Maps (R (restrict D A)) (R D) :=
  ptMap (ThomFamilies.descend (restrict D A) (U := D.reduced)
    (D.collapse.comp ⟨fun z => z.val,continuous_subtype_val⟩)
    (fun x => ThomFamilies.section_mk D x.val))

lemma word_reduce (r : Reduction D) (n : ℕ) (w : Word n) (z : D.total) :
    atWord (R D) n w (D.collapse z) = r.e n ((stage D n).collapse (atWord D n w z)) := by
  induction n with
  | zero => exact (r.zero _).symm
  | succ n ih =>
    exact (congrArg (fun y => (reducedStage D n).latitude (w.1,y)) (ih w.2)).trans
      (r.lat n w.1 (atWord D n w.2 z)).symm

lemma in_output (A : Set X) (k : ℕ) (z : (stage (fibreCone q) k).total)
    (hz : (stage (fibreCone q) k).proj z ∈ A) :
    (ops.liftMap (ptMap (thomIn q A)) k).map ((M.output.out k).val A z) =
    (ThomMap.output q k).map ((stage (fibreCone q) k).collapse z) := by
  induction k with
  | zero =>
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨t,v⟩
      · exact congrArg (ops.liftMap (ptMap (thomIn q A)) 0).map (M.output.centre_eq A ⟨x,hz⟩)
      · exact congrArg (ops.liftMap (ptMap (thomIn q A)) 0).map ((M.output.out 0).axis A x)
      · exact congrArg (ops.liftMap (ptMap (thomIn q A)) 0).map (M.output.radius_eq A t v hz)
  | succ k ih =>
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,z⟩
      · change (ops.liftMap (ptMap (thomIn q A)) (k+1)).map ((M.output.out (k+1)).val A ((stage (fibreCone q) (k+1)).sec x)) =
          (ThomMap.output q (k+1)).map ((stage (fibreCone q) (k+1)).collapse ((stage (fibreCone q) (k+1)).sec x))
        erw [ThomFamilies.section_mk,(M.output.out (k+1)).axis,MapRel.based]
        exact ((ThomMap.output q (k+1)).based .unit).symm
      · change (ops.liftMap (ptMap (thomIn q A)) (k+1)).map
          ((M.output.out (k+1)).val A ((stage (fibreCone q) k).latitude (t,z))) = _
        erw [M.output.lat,ops.step,ih z hz]
        exact (ops.step (ptMap (ThomFamilies.FibreModel.coneOut q)) k t
          ((ReductionMaps.reduction (fibreCone q)).e k ((stage (fibreCone q) k).collapse z))).symm

lemma in_levels (A : Set X) (k : ℕ) (r : Reduction (stage (fibreCone q) k)) (n : ℕ)
    (z : (stage (stage (fibreCone q) k) n).total)
    (hz : (stage (stage (fibreCone q) k) n).proj z ∈ A) :
    (ops.liftMap (ops.liftMap (ptMap (thomIn q A)) k) n).map
      (((M.stable k).levels A n).val z) =
    (ops.liftMap (ThomMap.output q k) n).map (r.e n ((stage (stage (fibreCone q) k) n).collapse z)) := by
  induction n with
  | zero =>
    rw [(M.stable k).start,r.zero]
    exact M.in_output A k z hz
  | succ n ih =>
    induction z using Quot.ind with
    | _ z =>
      let T := stage (stage (fibreCone q) k) n
      rcases z with x|⟨t,z⟩
      · change (ops.liftMap (ops.liftMap (ptMap (thomIn q A)) k) (n+1)).map (((M.stable k).levels A (n+1)).val (T.suspend.sec x)) =
          (ops.liftMap (ThomMap.output q k) (n+1)).map (r.e (n+1) (T.suspend.collapse (T.suspend.sec x)))
        erw [ThomFamilies.section_mk,r.based,MapRel.based,Coordinates.axis,MapRel.based]
      · change (ops.liftMap (ops.liftMap (ptMap (thomIn q A)) k) (n+1)).map (((M.stable k).levels A (n+1)).val (T.latitude (t,z))) =
          (ops.liftMap (ThomMap.output q k) (n+1)).map (r.e (n+1) (T.suspend.collapse (T.latitude (t,z))))
        erw [(M.stable k).step,r.lat,ops.step,ops.step,ih z hz]

/-- The stable evaluation on a closed subset maps to the restriction
of the global quotient evaluation under the Thom inclusion. -/
theorem total (D : Sectioned X) (k : ℕ) (A : Set X) (ha : IsClosed A)
    (x : ab ops D (stage (fibreCone q) k)) :
    post ops (R (restrict D A)) (ops.liftMap (ptMap (thomIn q A)) k)
      ((M.stable k).eval D A ha x) =
    post ops (R (restrict D A)) (ThomMap.output q k) (action.pre _ (inclusion D A)
      (naturalEvaluation.ev D (stage (fibreCone q) k) x)) := by
  obtain ⟨r,s,model⟩ := naturalEvaluation.formula D (stage (fibreCone q) k)
  obtain ⟨n,_,f,rfl⟩ := FibreFilteredPairing.late ops D (stage (fibreCone q) k) x 0
  obtain ⟨g,hg,eg⟩ := (M.stable k).formula D A ha n f
  obtain ⟨j,hj,ej⟩ := model n f
  obtain ⟨t,ht,et⟩ := action.formula _ (inclusion D A) n j
  erw [hg,hj,ht,FibreStableCone.post_cls,FibreStableCone.post_cls]
  apply congrArg (cls (D := R (restrict D A)) (E := stage (atPt (space q)) k) n)
  apply FibreStableCone.extMap
  refine generators D A n ?_ ?_
  · rw [MapRel.based,MapRel.based]
  · intro w z
    have hz : (stage (stage (fibreCone q) k) n).proj (f.map (atWord D n w z.val)) ∈ A := by
      rw [f.over,word_proj]
      exact z.property
    have hv := M.in_levels A k s n _ hz
    have he : t.map (atWord (R (restrict D A)) n w (input D A z)) =
        s.e n ((stage (stage (fibreCone q) k) n).collapse (f.map (atWord D n w z.val))) := by
      rw [et,liftWord]
      exact (congrArg j.map (word_reduce r n w z.val)).trans (ej _)
    exact ((congrArg _ (eg w z)).trans hv).trans (congrArg _ he.symm)

end IndexGeometry.TOP08.FibreEvaluation.EvaluationData
end

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP08.FibreEvaluation
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree
open Towers (ops)
open Puppe (action)
open Shift (cancel)
open CellPages (unitParam)
universe u
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
  (p : C(U,X)) (q : C(V,X)) (k l : ℕ)
attribute [local instance] Pinch.stableGroup ThomMap.sectionGroup
set_option maxHeartbeats 1100000

/-- The two towers and their pairing use a single group law, action
and cancellation. The path comparison is needed only on the fibration
side. Orientation enters the calculation of the coefficient systems. -/
theorem construction :
    (∀ B : BasedSpace.{u},
      let T := sectionDiagram ops action cancel (source p l B) (stage (fibreCone q) k)
      T.Laws ∧ T.Converges ∧ ∀ a b : ℤ,
        Nonempty (T.total (a-b) ≃+ Sections p q k l (b-a) B ∅)) ∧
    (∀ B : BasedSpace.{u},
      let T := sectionDiagram ops action cancel (source p l B) (target q k)
      T.Laws ∧ T.Presents (sections p q k l B).C (sections p q k l B).T ∧
      ∀ a n x, x ∈ (T.forget a n).range ↔
        filtered (source p l B) (target q k) ops (sections p q k l B).J
          (skeleton X (a-1)) n x) ∧
    (∀ r n, ((FibreThomTower.diagram ops cancel q l).forget r n).range =
      thomFil ops q l (-n) (-r)) ∧
    (Fibration q →
      ∃ M : EvaluationData q, (∀ B, Abutments p q k l B) ∧
        (∀ a b : ℤ, Nonempty ((sections p q k l unitParam).T.A (a-b) ≃+
          ab ops (stage (fibreCone p) (l+(b-a).toNat))
            (stage (fibreCone q) (k+(-(b-a)).toNat)))) ∧
        (∀ B i u v n, M.SkeletalAction p q k l B i u v n) ∧
        (∀ B {A C : Set X} (h : A ⊆ C) n, M.SectionBoundary (source p l B) k h n) ∧
        ∀ B (a n : ℤ) (x : ab ops (stage (source p l B) (-n).toNat) (stage (target q k) n.toNat)),
          filtered (source p l B) (target q k) ops (sections p q k l B).J
            (skeleton X (a-1)) n x →
          M.evaluated k n.toNat (stage (source p l B) (-n).toNat)
            (skeleton X (a-1)) (FibreFilteredPairing.closedSkeleton X _) x = 0) ∧
    (Spherical p k → Spherical q l → Orientation p k → Orientation q l → SecondPages p q k l) := by
  refine ⟨?_,fun B => ⟨(sections p q k l B).laws,(sections p q k l B).presents,
    (sections p q k l B).filtration⟩,(thom q l).filtration,?_,secondPages p q k l⟩
  · intro B T
    obtain ⟨laws,conv⟩ := generic X (source p l B) (stage (fibreCone q) k)
    exact ⟨laws,conv,Staircase.normalized _ _ l k⟩
  · intro hq
    let M := evaluationData q hq
    exact ⟨M,fun B => abutments p q k l B M,ThomMap.unparametrized p q k l hq,
      fun B => M.skeleta p q k l B,
      fun B _ _ h => M.sectionBoundary (source p l B) k h,
      fun B => M.filtration_zero p k l B⟩

theorem normalizedSequence : FibreEvaluationSpec.normalizedSequence.{u} :=
  ⟨ops,action,cancel,Towers.bounded,fun p q k l => (construction p q k l).1⟩

end IndexGeometry.TOP08.FibreEvaluation
end
