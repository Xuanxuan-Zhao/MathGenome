import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Maps.Proper.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreFilteredPairing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreThomTower

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreFilteredPairing
open ThomFamily FibreEvaluationSpec SectionModel FibreCone SectionDegree
open FilteredPairing ThomFamilies FibreSectionModel.Layer
universe u
variable {X : TopCat.{u}} {D E F : Sectioned X} (O : Operations.{u})
  (P : Precomposition O)

lemma extMap {f g : Maps D E} (h : ∀ z, f.map z = g.map z) : f = g := by
  cases f; cases g
  congr 1
  exact ContinuousMap.ext h

lemma reducedExt {F : Sectioned pt.{u}} (r : Reduction D) (n : ℕ) {f g : Maps (reducedStage D n) F}
    (h : ∀ z, f.map (r.e n ((stage D n).collapse z)) =
      g.map (r.e n ((stage D n).collapse z))) : f = g := by
  apply extMap
  intro z
  obtain ⟨z,rfl⟩ := (r.e n).surjective z
  induction z using sectionInd (stage D n) with
  | pt => rw [r.based,f.based,g.based]
  | mk z => exact h z

lemma reduction_unique (r s : Reduction D) (n : ℕ) (z : (stage D n).total) :
    r.e n ((stage D n).collapse z) = s.e n ((stage D n).collapse z) := by
  induction n with
  | zero => rw [r.zero,s.zero]
  | succ n ih =>
    revert z
    apply lat_ind
    · intro x
      erw [section_mk,r.based,s.based]
    · intro t z
      unfold lat
      rw [r.lat,s.lat,ih]

lemma lift_reduce (v : Maps D E) (r : Reduction D) (s : Reduction E)
    (n : ℕ) (z : (stage D n).total) :
    (O.liftMap (reduce v) n).map (r.e n ((stage D n).collapse z)) =
      s.e n ((stage E n).collapse ((O.liftMap v n).map z)) := by
  induction n with
  | zero => rw [O.start,O.start,r.zero,s.zero]; rfl
  | succ n ih =>
    revert z
    apply lat_ind
    · intro x
      erw [section_mk,r.based,MapRel.based,MapRel.based,section_mk,s.based]
    · intro t z
      unfold lat
      erw [r.lat,O.step (reduce v) n,ih,O.step v n,s.lat]

theorem naturality : FilteredPairing.naturality.{u} := by
  intro O P h
  unfold Representatives at h
  choose ev hev using @h
  refine ⟨⟨fun D E => ev D E,fun D E => hev D E,?_,?_,?_⟩⟩
  · intro X D E f
    obtain ⟨r,s,a⟩ := hev D E
    obtain ⟨g,b,c⟩ := a 0 f
    have e : g = reduce f := by
      apply reducedExt r 0
      intro z
      rw [c,s.zero,r.zero]
      rfl
    exact b.trans (congrArg (cls (D := R D) (E := R E) 0) e)
  · intro X D E F v x
    obtain ⟨r,t,a⟩ := hev D F
    obtain ⟨s,t',b⟩ := hev E F
    change Stable E F ∅ at x
    induction x using Quot.ind with
    | _ x =>
      obtain ⟨n,f⟩ := x
      obtain ⟨g,hg,c⟩ := P.formula F v n f
      obtain ⟨g',hg',d⟩ := a n g
      obtain ⟨f',hf',e⟩ := b n f
      obtain ⟨k,hk,l⟩ := P.formula (R F) (reduce v) n f'
      have eq : g' = k := by
        apply reducedExt r n
        intro z
        rw [d,c,l,lift_reduce O v r s,e,reduction_unique t t']
      exact (congrArg (ev D F) hg).trans (hg'.trans
        ((congrArg (cls (D := R D) (E := R F) n) eq).trans
          (hk.symm.trans (congrArg (P.pre (R F) (reduce v)) hf'.symm))))
  · intro X D E F v x
    obtain ⟨r,t,a⟩ := hev D F
    obtain ⟨r',s,b⟩ := hev D E
    change Stable D E ∅ at x
    induction x using Quot.ind with
    | _ x =>
      obtain ⟨n,f⟩ := x
      obtain ⟨g,hg,c⟩ := O.formula D (Set.Subset.refl ∅) v n f
      obtain ⟨g',hg',d⟩ := a n g
      obtain ⟨f',hf',e⟩ := b n f
      obtain ⟨k,hk,l⟩ := O.formula (R D) (Set.Subset.refl ∅) (reduce v) n f'
      have eq : g' = k := by
        apply reducedExt r n
        intro z
        rw [d,c,l,reduction_unique r r',e,lift_reduce O v s t]
      exact (congrArg (ev D F) hg).trans (hg'.trans
        ((congrArg (cls (D := R D) (E := R F) n) eq).trans
          (hk.symm.trans (congrArg (FibreStableCone.post O (R D) (reduce v)) hf'.symm))))

variable (v : Maps D E)

def coneOut : Maps (R (cone v)) (cone (reduce v)) := by
  let b := ((incl (reduce v)).map.comp E.collapse)
  let k : C(I × D.total,(cone (reduce v)).total) :=
    ⟨fun z => cyl (reduce v) (z.1,D.collapse z.2),
      (cyl _).continuous.comp (continuous_fst.prodMk (D.collapse.continuous.comp continuous_snd))⟩
  let a : C((cone v).total,(cone (reduce v)).total) :=
    ⟨Quot.lift (Sum.elim b k) (by
      intro _ _ e
      cases e with
      | bottom z => exact cBot (reduce v) (D.collapse z)
      | top z =>
        change cyl (reduce v) (1,D.collapse z) = (incl (reduce v)).map (E.collapse (E.sec _))
        rw [section_mk]
        exact cTop _ _
      | axis t x =>
        change cyl (reduce v) (t,D.collapse (D.sec x)) = (incl (reduce v)).map (E.collapse (E.sec x))
        rw [section_mk,section_mk]
        exact cAxis (reduce v) t .unit),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨b.continuous,k.continuous⟩)⟩
  let U := based (cone (reduce v)).total ((cone (reduce v)).sec .unit)
  let g := descend (cone v) (U := U) a (by
    intro x
    exact congrArg (incl (reduce v)).map (section_mk E x))
  exact ⟨g.hom,fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩

def coneBack : Maps (cone (reduce v)) (R (cone v)) := by
  let k := plusInterval (Z := D.total) (U := (cone v).reduced.space)
    ((cone v).collapse.comp (cyl v)) (cone v).reduced.point
  let l : C(I × D.reduced,(cone v).reduced) := liftInterval (r := D.SectionRel) k (by
    intro t _ _ h
    cases h with
    | sectionPt x => exact (congrArg (cone v).collapse (cAxis v t x)).trans (section_mk _ _))
  refine fromCone (reduce v) (reduce (incl v)) l ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · exact sectionInd D rfl (fun z => congrArg (cone v).collapse (cBot v z))
  · exact sectionInd D rfl (fun z =>
      (congrArg (cone v).collapse (cTop v z)).trans (section_mk _ _))

theorem cones : FilteredPairing.cones.{u} := by
  intro X D E v
  refine ⟨⟨coneOut v,coneBack v,?_,?_,fun _ => rfl,fun _ _ => rfl,?_⟩⟩
  · exact sectionInd (cone v) rfl (cone_ind v (fun _ => rfl) (fun _ _ => rfl))
  · apply cone_ind
    · exact sectionInd E rfl (fun _ => rfl)
    · intro t
      refine sectionInd D ?_ ?_
      · exact (cAxis (reduce v) t .unit).symm
      · intro z; rfl
  · intro r
    refine sectionInd (cone v) ?_ ?_
    · exact (r.based 1).symm
    · apply cone_ind
      · intro z
        change _ = r.e 1 (D.suspend.collapse (D.suspend.sec _))
        erw [section_mk,r.based]
        rfl
      · intro t z
        change _ = r.e 1 (D.suspend.collapse (D.latitude (t,z)))
        erw [r.lat 0 t z,r.zero]
        rfl

namespace Parameter
variable (B U : BasedSpace.{u})

structure Probe where
  K : TopCat.{u}
  lc : LocallyCompactSpace K
  a : C(K,B)

def points (p : Probe B) (z : p.K × U) := smashPair B U (p.a z.1) z.2

def space : BasedSpace.{u} :=
  @based (parameterSmash B U)
    (⨆ p : Probe B, TopologicalSpace.coinduced (points B U p) inferInstance)
    (parameterSmash B U).point

def mk (b : B) (z : U) : space B U := smashPair B U b z

lemma zero (b : B) (z : U) (h : b = B.point ∨ z = U.point) :
    mk B U b z = (space B U).point := Quot.sound ⟨h,.inl rfl⟩

lemma test : Tested B (mk B U) := by
  intro K h a
  exact continuous_iSup_rng (t₂ := fun p : Probe B =>
    TopologicalSpace.coinduced (points B U p) inferInstance)
    (i := ⟨K,h,a⟩) continuous_coinduced_rng

lemma criterion {Y : Type u} [TopologicalSpace Y] (f : space B U → Y) :
    Continuous f ↔ Tested B (fun b z => f (mk B U b z)) := by
  constructor
  · intro h K _ a
    exact h.comp (test B U K a)
  · intro h
    apply continuous_iSup_dom.mpr
    intro p
    let _ := p.lc
    exact continuous_coinduced_dom.mpr (h p.K p.a)

lemma universal (Y : BasedSpace.{u}) (f : B → U → Y) (h : Tested B f)
    (e : ∀ b z, b = B.point ∨ z = U.point → f b z = Y.point) :
    ∃! g : BasedMap (space B U) Y, ∀ b z, g (mk B U b z) = f b z := by
  let g : space B U → Y := Quot.lift (Function.uncurry f)
    (fun a b h => (e _ _ h.1).trans (e _ _ h.2).symm)
  refine ⟨⟨⟨g,(criterion B U g).mpr h⟩,e _ _ (.inl rfl)⟩,fun _ _ => rfl,?_⟩
  intro v hv
  exact BasedMap.ext (Quot.ind fun z => hv z.1 z.2)

lemma ordinary [LocallyCompactSpace B] :
    ∃ e : space B U ≃ₜ parameterSmash B U,
      ∀ b z, e (mk B U b z) = smashPair B U b z := by
  have h : @Continuous (space B U) (parameterSmash B U) inferInstance inferInstance (fun x : space B U => (x : parameterSmash B U)) := by
    apply (criterion B U _).mpr
    intro K _ a
    exact (show Continuous (fun z : B × U => smashPair B U z.1 z.2) from continuous_quot_mk).comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)
  have k : @Continuous (parameterSmash B U) (space B U) inferInstance inferInstance (fun x : parameterSmash B U => (x : space B U)) :=
    isQuotientMap_quot_mk.continuous_iff.mpr (test B U B.space (.id _))
  exact ⟨⟨Equiv.refl _,h,k⟩,fun _ _ => rfl⟩

variable (C' : BasedSpace.{u}) (s : BasedMap (suspension B) C')

def act (t : I) : space B U → space C' U :=
  Quot.lift (fun z : B × U => mk C' U (s (suspMk B t z.1)) z.2) (by
    have a (z : B × U) (h : z.1 = B.point ∨ z.2 = U.point) :
        mk C' U (s (suspMk B t z.1)) z.2 = (space C' U).point := by
      apply zero
      exact h.imp_left fun e => (congrArg s (suspMk_eq_point (.inr (.inr e)))).trans s.point_eq
    exact fun x y h => (a x h.1).trans (a y h.2).symm)

lemma act_cont : Continuous (fun z : I × space B U => act B U C' s z.1 z.2) := by
  have h (K : TopCat.{u}) [LocallyCompactSpace K] (a : C(K,B)) :
      Continuous (fun z : (K × U) × I =>
        act B U C' s z.2 (mk B U (a z.1.1) z.1.2)) := by
    let d : C(TopCat.of (I × K),C') :=
      ⟨fun z => s (suspMk B z.1 (a z.2)),s.hom.continuous.comp
        ((continuous_suspMk B).comp (continuous_fst.prodMk (a.continuous.comp continuous_snd)))⟩
    exact (test C' U (TopCat.of (I × K)) d).comp
      ((continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd)
  have c (x : space B U) : Continuous (fun t => act B U C' s t x) := by
    induction x using Quot.ind with
    | _ z =>
      exact (h pt.{u} (.const _ z.1)).comp
        ((continuous_const (y := (PUnit.unit,z.2))).prodMk continuous_id)
  let g : space B U → C(I,space C' U) := fun x => ⟨_,c x⟩
  have cg : Continuous g := by
    apply (criterion B U g).mpr
    intro K _ a
    exact ContinuousMap.continuous_of_continuous_uncurry _ (h K a)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨g,cg⟩).comp continuous_swap

def structureMap : BasedMap (suspension (space B U)) (space C' U) := by
  refine suspDesc ⟨_,act_cont B U C' s⟩ ?_
  rintro ⟨t,x⟩ h
  change t = 0 ∨ t = 1 ∨ x = (space B U).point at h
  rcases h with h|h|h
  · induction x using Quot.ind with
    | _ z => exact zero C' U _ z.2 (.inl ((congrArg s
        (suspMk_eq_point (x := z.1) (.inl h))).trans s.point_eq))
  · induction x using Quot.ind with
    | _ z => exact zero C' U _ z.2 (.inl ((congrArg s
        (suspMk_eq_point (x := z.1) (.inr (.inl h)))).trans s.point_eq))
  · subst x
    exact zero C' U _ U.point (.inr rfl)

def model (A : Spectrum.{u}) : Smash A U where
  S := ⟨fun n => space (A.stage n) U,fun n => structureMap _ U _ (A.structureMap n)⟩
  gen n := mk (A.stage n) U
  axis n := zero (A.stage n) U
  universal n := universal (A.stage n) U
  continuous n := test (A.stage n) U
  step _ _ _ _ := rfl
  ordinary n h := @ordinary (A.stage n) U h
end Parameter

variable {B : Spectrum.{u}} {Q : Family (X := X)} (f : WithParameter B D Q)

def value (n : ℕ) (b : B.stage n) : D.reduced → (Q.obj n).reduced :=
  Quot.lift (Sum.elim (fun z => (Q.obj n).collapse (f.val n b z))
    (fun _ => (Q.obj n).reduced.point)) (by
    intro _ _ h
    cases h with
    | sectionPt x =>
      exact (congrArg (Q.obj n).collapse (f.axis n b x)).trans (section_mk _ _))

lemma valueTest (n : ℕ) : Tested (B.stage n) (value f n) := by
  intro K _ a
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  have h := (Q.obj n).collapse.continuous.comp (f.continuous n K a)
  exact ((continuous_sumElim.mpr ⟨h,continuous_const (y := (Q.obj n).reduced.point)⟩).comp
    Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨k,z|z⟩ <;> rfl)

lemma valueAxis (n : ℕ) (b : B.stage n) (z : D.reduced)
    (h : b = (B.stage n).point ∨ z = D.reduced.point) :
    value f n b z = (Q.obj n).reduced.point := by
  rcases h with rfl|rfl
  · exact sectionInd D (P := fun x => value f n (B.stage n).point x = (Q.obj n).reduced.point) rfl (fun w =>
      (congrArg (Q.obj n).collapse (f.base n w)).trans (section_mk _ _)) z
  · rfl

lemma targetStep (v : Maps D.suspend E) :
    ∃ g : BasedMap (suspension D.reduced) E.reduced, ∀ t z,
      g (suspMk _ t (D.collapse z)) = E.collapse (v.map (D.latitude (t,z))) := by
  obtain ⟨e,h,k⟩ := quotientSuspension D
  let a : BasedMap (suspension D.reduced) D.suspend.reduced :=
    ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩
  let b := descend D.suspend (U := E.reduced) (E.collapse.comp v.map)
    (fun x => (congrArg E.collapse (v.based x)).trans (section_mk _ _))
  refine ⟨b.comp a,fun t z => ?_⟩
  change b (e.symm _) = _
  rw [← k,e.symm_apply_apply]
  rfl

theorem spectrum : FilteredPairing.spectrum.{u} := by
  intro X D B Q
  choose s hs using fun n => targetStep (Q.step n)
  let T : Spectrum.{u} := ⟨fun n => (Q.obj n).reduced,s⟩
  let M := Parameter.model D.reduced B
  refine ⟨M,T,fun _ => Homeomorph.refl _,fun _ => rfl,hs,?_⟩
  intro f
  choose g hg using fun n => (M.universal n (Q.obj n).reduced (value f n)
    (valueTest f n) (valueAxis f n)).exists
  have commute (n : ℕ) (t : I) (x : M.S.stage n) :
      g (n+1) (M.S.structureMap n (suspMk _ t x)) = s n (suspMk _ t (g n x)) := by
    induction x using Quot.ind with
    | _ z =>
      obtain ⟨b,z⟩ := z
      change g (n+1) (M.S.structureMap n (suspMk _ t (M.gen n b z))) =
        s n (suspMk _ t (g n (M.gen n b z)))
      rw [M.step,hg,hg]
      induction z using sectionInd D with
      | pt => exact ((congrArg (s n) (suspMk_eq_point
          (t := t) (x := (Q.obj n).reduced.point) (.inr (.inr rfl)))).trans
          (s n).point_eq).symm
      | mk z =>
        change (Q.obj (n+1)).collapse (f.val _ _ z) =
          s n (suspMk _ t ((Q.obj n).collapse (f.val n b z)))
        rw [hs,f.step]
  refine ⟨⟨g,commute⟩,fun n b z => hg n b (D.collapse z),?_⟩
  intro k hk
  apply SpectrumMap.ext
  intro n x
  induction x using Quot.ind with
  | _ z =>
    obtain ⟨b,z⟩ := z
    change k.level n (M.gen n b z) = g n (M.gen n b z)
    induction z using sectionInd D with
    | pt => rw [M.axis n b _ (.inr rfl),(k.level n).point_eq,(g n).point_eq]
    | mk z => exact (hk n b z).trans (hg n b (D.collapse z)).symm

theorem finite : FilteredPairing.finite.{u} := by
  intro pl rel X D E B lc A f H
  obtain ⟨e,_,he⟩ := pl D B lc
  obtain ⟨j,hj,h⟩ := rel (tensor D B) A
  obtain ⟨g,hg,hc⟩ := h E f H
  refine ⟨j,e,g,hj,he,?_,hc,?_⟩
  · intro b z
    rw [← he,e.symm_apply_apply,hg]
  · refine sectionInd (tensor D B) ?_ hg
    exact (congrArg g (coneInclusion j).point_eq).trans g.point_eq

open Relative in
theorem signedLayers : FilteredPairing.signedLayers.{u} := by
  intro O P L N X D E A B h n
  obtain ⟨C⟩ := FibreSectionModel.layers O P L D E h n
  refine ⟨C,?_,?_,?_,?_⟩
  · intro x
    rw [C.k]
    exact N.pre _ _
  · intro w z
    exact (congrArg (stage (localObj D h) (-(n+1)).toNat).suspend.collapse
      (C.delta_base w z)).trans (section_mk _ _)
  · intro w t z
    exact congrArg (stage (localObj D h) (-(n+1)).toNat).suspend.collapse (C.delta_cyl w t z)
  · intro x
    rw [← C.j,C.iso.symm_apply_apply]
    exact N.pre _ _

namespace Thom
open FibreThomTower FibreStableCone
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem compatibility : FilteredPairing.Thom.compatibility.{u} := by
  intro O L H U V W Z v w f g comm a b c d h
  have eq : FibreStableCone.comp g v = FibreStableCone.comp w f := extMap comm
  have sq := congrArg (fun r => O.liftMap r b) eq
  dsimp only at sq
  rw [FibreThomTower.lift_comp,FibreThomTower.lift_comp] at sq
  let v' := O.liftMap v b
  let w' := O.liftMap w b
  let f' := O.liftMap f b
  let g' := O.liftMap g b
  have point (z) : g'.map (v'.map z) = w'.map (f'.map z) :=
    congrArg (fun r => r.map z) sq
  let k : C(I × (stage U b).total,(cone w').total) :=
    ⟨fun z => cyl w' (z.1,f'.map z.2),
     (cyl w').continuous.comp (continuous_fst.prodMk (f'.map.continuous.comp continuous_snd))⟩
  let m := fromCone v' (FibreStableCone.comp (incl w') g') k
    (fun z => (cBot w' _).trans (congrArg (incl w').map (point z).symm))
    (fun z => cTop w' (f'.map z))
    (fun t x => by
      change cyl w' (t,f'.map ((stage U b).sec x)) = _
      rw [f'.based]
      exact cAxis _ _ _) (fun _ _ => rfl)
  refine ⟨⟨m,fun _ => rfl,fun _ _ => rfl,?_,?_,?_⟩⟩
  · intro x
    rw [induced_comp O L H,induced_comp O L H,eq]
  · intro x
    unfold quotient induced
    exact (H.composition (src a) m (incl v') x).trans (H.composition (src a) (incl w') g' x).symm
  · intro x
    have bd : FibreStableCone.comp (boundary w') m =
        FibreStableCone.comp (O.liftMap f' 1) (boundary v') := by
      apply extMap
      apply cone_ind
      · intro z
        exact ((O.liftMap f' 1).based .unit).symm
      · intro t z
        exact (upLat O f' t z).symm
    change FibreThomTower.align O L W a b c d h
        (post O (src a) (boundary w') (post O (src a) m x)) =
      induced O f c d (FibreThomTower.align O L U a b c d h
        (post O (src a) (boundary v') x))
    rw [H.composition,bd,← H.composition]
    exact align_nat O L H f a b c d h _
end Thom

namespace Free
open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable (A : BasedSpace.{u})

def q (z : I × A) := suspMk A z.1 z.2

lemma props [CompactSpace A] [T1Space A] :
    CompactSpace (suspension A) ∧ T1Space (suspension A) ∧ IsProperMap (q A) := by
  let s : I × A → Prop := fun z => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = A.point
  have hs : IsClosed {z | s z} :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_singleton (x := A.point)).preimage continuous_snd))
  have hq : Topology.IsQuotientMap (q A) := isQuotientMap_quot_mk
  have closed : IsClosedMap (q A) := by
    intro C hc
    rw [← hq.isCoinducing.isClosed_preimage]
    have e : q A ⁻¹' (q A '' C) = C ∪ {z | s z ∧ ∃ y ∈ C, s y} := by
      ext z
      change (∃ y ∈ C, q A y = q A z) ↔ z ∈ C ∨ s z ∧ ∃ y ∈ C, s y
      constructor
      · rintro ⟨y,hy,h⟩
        rcases (eq_collapse s y z).mp h with rfl|a
        · exact .inl hy
        · exact .inr ⟨a.2,y,hy,a.1⟩
      · rintro (h|⟨hz,y,hy,a⟩)
        · exact ⟨z,h,rfl⟩
        · exact ⟨y,hy,Quot.sound ⟨a,hz⟩⟩
    rw [e]
    by_cases a : ∃ y ∈ C, s y
    · simpa only [a,and_true] using hc.union hs
    · simp only [a,and_false,Set.ofPred_false,Set.union_empty,hc]
  have t : T1Space (suspension A) := by
    constructor
    intro z
    obtain ⟨x,rfl⟩ := hq.surjective z
    simpa only [Set.image_singleton] using closed {x} isClosed_singleton
  exact ⟨hq.surjective.compactSpace hq.continuous,t,
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨hq.continuous,closed,fun y => (isClosed_singleton.preimage hq.continuous).isCompact⟩⟩

def assemble (w : C(A × D.total,E.total))
    (ov : ∀ b z, E.proj (w (b,z)) = D.proj z)
    (base : ∀ z, w (A.point,z) = E.sec (D.proj z))
    (ax : ∀ b x, w (b,D.sec x) = E.sec x) : Maps (tensor D A) E := by
  refine ⟨⟨Quot.lift (Sum.elim E.sec w) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨E.sec.continuous,w.continuous⟩)⟩,?_,fun _ => rfl,fun _ h => h.elim⟩
  · intro _ _ h
    cases h with
    | base z => exact base z
    | sec b x => exact ax b x
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨b,z⟩
      · exact E.law x
      · exact ov b z

lemma baseEq (f : Maps (tensor D A) E) (z : D.total) :
    f.map (pair D A (A.point,z)) = E.sec (D.proj z) :=
  (congrArg f.map (show pair D A (A.point,z) = (tensor D A).sec (D.proj z)
    from Quot.sound (.base z))).trans (f.based _)

lemma axisEq (f : Maps (tensor D A) E) (b : A) (x : X) :
    f.map (pair D A (b,D.sec x)) = E.sec x :=
  (congrArg f.map (show pair D A (b,D.sec x) = (tensor D A).sec x
    from Quot.sound (.sec b x))).trans (f.based _)

def raiseParameter [CompactSpace A] [T1Space A] (f : Maps (tensor D A) E) :
    Maps (tensor D (suspension A)) E.suspend := by
  let v (z : D.total) (y : I × A) := E.latitude (y.1,f.map (pair D A (y.2,z)))
  have hv (z : D.total) (y : I × A) (h : y.1 = 0 ∨ y.1 = 1 ∨ y.2 = A.point) :
      v z y = E.suspend.sec (D.proj z) := by
    unfold v
    rcases h with h|h|h
    · rw [h]
      exact (l0 _).trans (congrArg E.suspend.sec (f.over _))
    · rw [h]
      exact (l1 _).trans (congrArg E.suspend.sec (f.over _))
    · rw [h,baseEq]
      exact la _ _
  let w : suspension A × D.total → E.suspend.total := fun z =>
    Quot.lift (v z.2) (fun a b h => (hv _ a h.1).trans (hv _ b h.2).symm) z.1
  have hw : Continuous w := by
    have h := (props A).2.2.prodMap (isProperMap_id (X := D.total))
    have surj : Function.Surjective (Prod.map (q A) (id : D.total → D.total)) := by
      rintro ⟨z,y⟩
      induction z using Quot.ind with
      | _ z => exact ⟨(z,y),rfl⟩
    apply (h.isClosedMap.isQuotientMap h.continuous surj).continuous_iff.mpr
    exact E.latitude.continuous.comp (continuous_fst.fst.prodMk (f.map.continuous.comp
      ((pair D A).continuous.comp (continuous_fst.snd.prodMk continuous_snd))))
  refine assemble (suspension A) ⟨w,hw⟩ ?_ (fun z => hv z (0,A.point) (.inl rfl)) ?_
  · intro b z
    induction b using Quot.ind with
    | _ y => exact f.over (pair D A (y.2,z))
  · intro b x
    induction b using Quot.ind with
    | _ y =>
      change E.latitude (y.1,f.map (pair D A (y.2,D.sec x))) = _
      rw [axisEq]
      exact la _ _

variable [CompactSpace A] [T1Space A]

abbrev level (n : ℕ) := (suspensionSpectrum A).stage n

lemma compact (n : ℕ) : CompactSpace (level A n) ∧ T1Space (level A n) := by
  induction n with
  | zero => exact ⟨inferInstanceAs (CompactSpace A),inferInstanceAs (T1Space A)⟩
  | succ n ih =>
    have := ih.1
    have := ih.2
    exact ⟨(props (level A n)).1,(props (level A n)).2.1⟩

def propagate (f : Maps (tensor D A) E) :
    ∀ n, Maps (tensor D (level A n)) (stage E n)
  | 0 => f
  | n+1 =>
    letI := (compact A n).1
    letI := (compact A n).2
    raiseParameter (level A n) (propagate f n)

def extend (f : Maps (tensor D A) E) : WithParameter (suspensionSpectrum A) D (free E) where
  val n b z := (propagate A f n).map (pair D _ (b,z))
  continuous n _ _ a := (propagate A f n).map.continuous.comp ((pair D _).continuous.comp
    ((a.continuous.comp continuous_fst).prodMk continuous_snd))
  «over» n _ _ := (propagate A f n).over _
  base _ := baseEq _ _
  axis _ := axisEq _ _
  step _ _ _ _ := rfl

end Free

open Free in
theorem prolong : FilteredPairing.prolong.{u} := by
  intro X D E A c t lc
  let back : WithParameter (suspensionSpectrum A) D (free E) → Maps (tensor D A) E :=
    fun f => assemble A ⟨fun z => f.val 0 z.1 z.2, f.continuous 0 A.space (.id _)⟩
      (f.over 0) (f.base 0) (f.axis 0)
  refine ⟨⟨extend A,back,?_,?_⟩,fun _ _ _ => rfl⟩
  · intro f
    apply extMap
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|z
      · exact (f.based x).symm
      · rfl
  · intro f
    have he (n : ℕ) (b : level A n) (z : D.total) :
        (extend A (back f)).val n b z = f.val n b z := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change suspension (level A n) at b
        induction b using Quot.ind with
        | _ y =>
          exact ((extend A (back f)).step n y.1 y.2 z).trans
            ((congrArg (fun x => ((free E).step n).map
              (((free E).obj n).latitude (y.1,x))) (ih y.2)).trans (f.step n y.1 y.2 z).symm)
    have e : (extend A (back f)).val = f.val := funext fun n => funext fun b => funext (he n b)
    generalize extend A (back f) = g at e ⊢
    cases g; cases f; congr

theorem pathReduction : FilteredPairing.pathReduction.{u} := by
  intro X E
  obtain ⟨_,H,h0,h1,fix⟩ := FibreSectionModel.replace E
  let j := ptMap (descend (paths E) (U := E.reduced)
    ⟨fun z => E.collapse z.val.1,E.collapse.continuous.comp continuous_subtype_val.fst⟩
    (section_mk E))
  let v := plusInterval (Z := (paths E).total) (U := (paths E).reduced.space)
    ((paths E).collapse.comp H) (paths E).reduced.point
  let w := liftInterval (r := (paths E).SectionRel) v (by
    intro t _ _ h
    cases h with
    | sectionPt x =>
      have hx : H (t,(paths E).sec x) = (paths E).sec x := by
        rw [← (unitMap E).based,fix]
      exact (congrArg (paths E).collapse hx).trans (section_mk _ _))
  refine ⟨j,fun _ => rfl,sectionInd E rfl (fun _ => rfl),
    w,?_,?_,fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · refine sectionInd (paths E) rfl ?_
    intro z
    exact congrArg (paths E).collapse (h0 z)
  · refine sectionInd (paths E) rfl ?_
    intro z
    exact congrArg (paths E).collapse (h1 z)

include O in
lemma late (D E : Sectioned X) (x : Stable D E ∅) (m : ℕ) :
    ∃ n ≥ m, ∃ f : Maps (stage D n) (stage E n), x = cls (D := D) (E := E) n f := by
  induction m with
  | zero =>
    induction x using Quot.ind with
    | _ y => exact ⟨y.1,Nat.zero_le _,y.2,rfl⟩
  | succ m ih =>
    obtain ⟨n,h,f,rfl⟩ := ih
    refine ⟨n+1,Nat.succ_le_succ h,O.liftMap f 1,Quot.sound (.raise ?_)⟩
    exact upLat O f

theorem ranks : FilteredPairing.ranks.{u} := by
  intro O P L N X U V _ p q k l B S a b x D E m
  obtain ⟨n,h,f,e⟩ := late O D E (S.shift a b x) m
  obtain ⟨r,s,law⟩ := N.formula D E
  obtain ⟨g,hg,t⟩ := law n f
  exact ⟨n,h,f,r,s,g,e,(congrArg (N.ev D E) e).trans hg,t⟩

open Relative in
theorem onPair : FilteredPairing.onPair.{u} := by
  intro X D E A B h f
  let a := FibreSectionModel.pairEquiv D E h f
  let u : Maps (restrict D B) (restrict E B) :=
    ⟨⟨fun z => ⟨a.f z,(a.fibreMap z).symm ▸ z.property⟩,a.f.continuous.subtype_mk _⟩,
      fun z => Subtype.ext (a.fibreMap z),fun x => Subtype.ext (a.based x),fun _ e => e.elim⟩
  let k : C(I × part D A,(restrict E B).total) :=
    ⟨fun z => ⟨a.H z,(a.fibre z.1 z.2).symm ▸ h z.2.property⟩,a.H.continuous.subtype_mk _⟩
  let C : Set (TopCat.of B) := {x | x.val ∈ A}
  let d : C((restrict (restrict D B) C).total, part D A) :=
    ⟨fun z => ⟨z.val.val,z.property⟩,by
      have e : Continuous (fun z : (restrict D B).total => z.val) := continuous_subtype_val
      have e' : Continuous (fun z : (restrict (restrict D B) C).total => z.val) := continuous_subtype_val
      exact (e.comp e').subtype_mk _⟩
  let H : Trivialization u C :=
    ⟨⟨fun z => k (z.1,d z.2),k.continuous.comp
      (continuous_fst.prodMk (d.continuous.comp continuous_snd))⟩,
      fun z => Subtype.ext (a.start (d z)),fun z => Subtype.ext (a.stop (d z)),
      fun t z => Subtype.ext (a.fibre t (d z)),
      fun t x => Subtype.ext (a.axis t ⟨x.val.val,x.property⟩)⟩
  let Y := (restrict E B).reduced
  let b := (restrict E B).collapse.comp u.map
  let l := (restrict E B).collapse.comp k
  let w : C((localObj D h).total,Y) :=
    ⟨Quot.lift (Sum.elim (Sum.elim (fun _ => Y.point) b) l) (by
      intro _ _ r
      cases r with
      | based x =>
        exact (congrArg (restrict E B).collapse (u.based x)).trans (section_mk _ _)
      | bottom z =>
        exact congrArg (restrict E B).collapse
          (show k (0,z) = u.map (emb D h z) from Subtype.ext (a.start z))
      | top z =>
        exact (congrArg (restrict E B).collapse
          (show k (1,z) = (restrict E B).sec ⟨D.proj z.val,h z.property⟩ from
            Subtype.ext (a.stop z))).trans (section_mk _ _)
      | axis t x =>
        exact (congrArg (restrict E B).collapse
          (show k (t,axisPoint D A x) = (restrict E B).sec ⟨x.val,h x.property⟩ from
            Subtype.ext (a.axis t x))).trans (section_mk _ _)),
      continuous_quot_lift _ (continuous_sumElim.mpr
        ⟨continuous_sumElim.mpr ⟨continuous_const,b.continuous⟩,l.continuous⟩)⟩
  exact ⟨u,ptMap (descend _ (U := Y) w (fun _ => rfl)),H,fun _ => rfl,
    fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

namespace Transport
open Set
variable {V : TopCat.{u}} (q : C(V,X))
local notation "Dq" => (fibreCone q)
local notation "Pq" => (paths (fibreCone q))

def height : C((fibreCone q).total,I) :=
  ⟨Quot.lift (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) Prod.fst) (by
    intro _ _ h; cases h <;> rfl),continuous_quot_lift _
    (continuous_sumElim.mpr ⟨continuous_sumElim.mpr ⟨continuous_const,continuous_const⟩,
      continuous_fst⟩)⟩

def inside := (height q) ⁻¹' Ioo 0 1
lemma opened : IsOpen (inside q) := isOpen_Ioo.preimage (height q).continuous

def label : (fibreCone q).total → Option V :=
  Quot.lift (Sum.elim (fun _ => none)
    (fun z : I × V => if z.1 ∈ Ioo 0 1 then some z.2 else none)) (by
      intro _ _ h
      cases h <;> simp)

lemma existsLabel (z : inside q) : ∃ v, label q z.val = some v ∧
    z.val = radius q (height q z.val,v) := by
  obtain ⟨z,h⟩ := z
  change height q z ∈ Ioo 0 1 at h
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,v⟩
    · exact (lt_irrefl _ h.1).elim
    · exact (lt_irrefl _ h.2).elim
    · exact ⟨v,ite_eq_left h,rfl⟩

def extract (z : inside q) := (existsLabel q z).choose

lemma radial (z : inside q) : z.val = radius q (height q z.val,extract q z) :=
  (existsLabel q z).choose_spec.2

lemma extract_proj (z : inside q) : q (extract q z) = (fibreCone q).proj z.val :=
  congrArg (fibreCone q).proj (radial q z).symm

lemma extract_cont : Continuous (extract q) := by
  rw [continuous_def]
  intro U hU
  suffices ho : IsOpen {z | ∃ v ∈ U, label q z = some v} by
    convert ho.preimage (continuous_subtype_val (p := fun z => z ∈ inside q)) using 1
    ext z
    change extract q z ∈ U ↔ ∃ v ∈ U, label q z.val = some v
    rw [(existsLabel q z).choose_spec.1]
    simp [extract]
  change IsOpen (X := Quot (FibreConeRel q)) {z | ∃ v ∈ U, label q z = some v}
  rw [← isQuotientMap_quot_mk.isCoinducing.isOpen_preimage]
  have h : IsOpen (Sum.inr '' ((Ioo (0 : I) 1) ×ˢ U) : Set ((X ⊕ X) ⊕ (I × V))) :=
    Topology.IsOpenEmbedding.inr.isOpenMap _ (isOpen_Ioo.prod hU)
  convert h using 1
  ext z
  rcases z with x|⟨t,v⟩
  · simp [label]
  · simp [label,and_comm]

def squeeze (s t : I) : I := Set.projIcc 0 1 zero_le_one
  ((t : ℝ) + s * (t - 1/2 : ℝ))

@[fun_prop] lemma squeeze_cont : Continuous (fun p : I × I => squeeze p.1 p.2) := by
  unfold squeeze
  fun_prop

lemma lo (t : I) (h : (t : ℝ) ≤ 1/4) : squeeze 1 t = 0 := by
  unfold squeeze
  apply Subtype.ext
  simp [Set.projIcc]; right; linarith

lemma hi (t : I) (h : 3/4 ≤ (t : ℝ)) : squeeze 1 t = 1 := by
  unfold squeeze
  apply Subtype.ext
  simp [Set.projIcc]; rw [min_eq_left (by linarith),max_eq_right (by norm_num)]

lemma squeeze0 (t : I) : squeeze 0 t = t := by
  simp [squeeze]

lemma bot (t : I) : squeeze t 0 = 0 := by
  apply Subtype.ext
  simp [squeeze,Set.projIcc]; exact Or.inr t.property.1

lemma top (t : I) : squeeze t 1 = 1 := by
  apply Subtype.ext
  simp [squeeze,Set.projIcc]; rw [min_eq_left (by linarith [t.property.1]),max_eq_right (by norm_num)]

def shrink : C(I × (fibreCone q).total,(fibreCone q).total) := by
  let b : C(X ⊕ X,(fibreCone q).total) :=
    ⟨Sum.elim (centre q) (fibreCone q).sec,continuous_sumElim.mpr
      ⟨(centre q).continuous,(fibreCone q).sec.continuous⟩⟩
  let k : C(I × I × V,(fibreCone q).total) :=
    ⟨fun z => radius q (squeeze z.1 z.2.1,z.2.2),(radius q).continuous.comp
      ((squeeze_cont.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)⟩
  let w : C(I × ((X ⊕ X) ⊕ (I × V)),(fibreCone q).total) :=
    ⟨fun z => z.2.elim b (fun a => k (z.1,a)),
     ((continuous_sumElim.mpr ⟨b.continuous.comp continuous_snd,k.continuous⟩).comp
       Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|x⟩ <;> rfl)⟩
  refine liftInterval (r := FibreConeRel q) w ?_
  intro s _ _ h
  cases h with
  | bottom v =>
    change radius q (squeeze s 0,v) = _
    rw [bot]
    exact Quot.sound (.bottom v)
  | top v =>
    change radius q (squeeze s 1,v) = _
    rw [top]
    exact Quot.sound (.top v)

lemma start (z : (fibreCone q).total) : shrink q (0,z) = z := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,v⟩
    · rfl
    · rfl
    · exact congrArg (fun s => radius q (s,v)) (squeeze0 t)

lemma same (s : I) (z : (fibreCone q).total) :
    (fibreCone q).proj (shrink q (s,z)) = (fibreCone q).proj z := by
  induction z using Quot.ind with
  | _ z => rcases z with (x|x)|⟨t,v⟩ <;> rfl

abbrev PathObj := (paths (fibreCone q)).total
def mid : Set (PathObj q) := {z | z.val.1 ∈ inside q}
lemma midOpen : IsOpen (mid q) := (opened q).preimage continuous_subtype_val.fst

def inner (z : mid q) : inside q := ⟨z.val.val.1,z.property⟩
def ev : C(I × PathObj q,X) :=
  ⟨fun z => z.2.val.2 z.1,continuous_eval.comp
    (continuous_snd.subtype_val.snd.prodMk continuous_fst)⟩

structure Lift where
  H : C(I × mid q,V)
  init : ∀ z, H (0,z) = extract q (inner q z)
  live : ∀ t z, q (H (t,z)) = ev q (t,z.val)

lemma obtainLift (h : Fibration q) : Nonempty (Lift q) := by
  obtain ⟨H,a,b⟩ := h (TopCat.of (mid q))
    ⟨fun z => ev q (z.1,z.2.val),(ev q).continuous.comp
      (continuous_fst.prodMk continuous_snd.subtype_val)⟩
    ⟨fun z => extract q (inner q z),(extract_cont q).comp
      (by
        have c : Continuous (fun z : PathObj q => z.val.1) := continuous_subtype_val.fst
        exact (c.comp (show Continuous (fun z : mid q => z.val) from continuous_subtype_val)).subtype_mk _)⟩
    (fun z => (extract_proj q (inner q z)).trans z.val.property)
  exact ⟨⟨H,a,b⟩⟩

variable (L : Lift q)
open scoped Classical

def move (z : I × PathObj q) : (fibreCone q).total :=
  if h : z.2 ∈ mid q then
    radius q (squeeze 1 (height q z.2.val.1),L.H (z.1,⟨z.2,h⟩))
  else if height q z.2.val.1 = 0 then centre q (ev q z)
  else (fibreCone q).sec (ev q z)

lemma overMove (z : I × PathObj q) :
    (fibreCone q).proj (move q L z) = ev q z := by
  unfold move
  split
  · exact L.live _ _
  · split <;> rfl

lemma left (z : I × PathObj q) (a : (height q z.2.val.1 : ℝ) ≤ 1/4) :
    move q L z = centre q (ev q z) := by
  unfold move
  split
  next h =>
    rw [lo _ a,← L.live z.1 ⟨z.2,h⟩]
    exact Quot.sound (.bottom _)
  next h =>
    split
    · rfl
    next b =>
      exact (h ⟨lt_of_le_of_ne (show (0 : I) ≤ height q z.2.val.1 from (height q z.2.val.1).property.1) (Ne.symm b),
        show (height q z.2.val.1 : ℝ) < 1 by linarith⟩).elim

lemma right (z : I × PathObj q) (a : 3/4 ≤ (height q z.2.val.1 : ℝ)) :
    move q L z = (fibreCone q).sec (ev q z) := by
  unfold move
  split
  next h =>
    rw [hi _ a,← L.live z.1 ⟨z.2,h⟩]
    exact Quot.sound (.top _)
  next =>
    split
    next b => rw [b] at a; norm_num at a
    · rfl

lemma cont : Continuous (move q L) := by
  have c : Continuous (fun z : I × PathObj q => (height q z.2.val.1 : ℝ)) :=
    continuous_subtype_val.comp ((height q).continuous.comp continuous_snd.subtype_val.fst)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases a : (height q z.2.val.1 : ℝ) < 1/4
  · apply ((centre q).continuous.comp (ev q).continuous).continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt c (continuous_const (y := 1/4))).mem_nhds a] with w hw
    exact left q L w (le_of_lt hw)
  by_cases b : 3/4 < (height q z.2.val.1 : ℝ)
  · apply ((fibreCone q).sec.continuous.comp (ev q).continuous).continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const (y := 3/4)) c).mem_nhds b] with w hw
    exact right q L w (le_of_lt hw)
  have m : z.2 ∈ mid q := ⟨show 0 < (height q z.2.val.1 : ℝ) by linarith,
    show (height q z.2.val.1 : ℝ) < 1 by linarith⟩
  have on : ContinuousOn (move q L) (Prod.snd ⁻¹' mid q) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let T : Set (I × PathObj q) := Prod.snd ⁻¹' mid q
    have e : Continuous (fun y : T => (⟨y.val.2,y.property⟩ : mid q)) :=
      continuous_subtype_val.snd.subtype_mk _
    have k := (height q).continuous.comp
      ((show Continuous (fun z : PathObj q => z.val.1) from continuous_subtype_val.fst).comp (show Continuous (fun y : T => y.val.2) from continuous_subtype_val.snd))
    apply ((radius q).continuous.comp ((squeeze_cont.comp
      ((continuous_const (y := (1 : I))).prodMk k)).prodMk
        (L.H.continuous.comp (continuous_subtype_val.fst.prodMk e)))).congr
    intro y
    change _ = move q L y.val
    unfold move
    rw [dite_eq_left (show y.val.2 ∈ mid q from y.property)]
    rfl
  exact on.continuousAt (((midOpen q).preimage continuous_snd).mem_nhds m)

lemma move0 (z : PathObj q) : move q L (0,z) = shrink q (1,z.val.1) := by
  by_cases h : z ∈ mid q
  · unfold move
    rw [dite_eq_left h,L.init]
    exact congrArg (fun a => shrink q (1,a)) (radial q ⟨z.val.1,h⟩).symm
  have a : ev q (0,z) = (fibreCone q).proj z.val.1 := z.property.symm
  have b : z.val.1 = centre q ((fibreCone q).proj z.val.1) ∨
      z.val.1 = (fibreCone q).sec ((fibreCone q).proj z.val.1) := by
    change z.val.1 ∉ inside q at h
    generalize z.val.1 = x at h ⊢
    induction x using Quot.ind with
    | _ x =>
      rcases x with (x|x)|⟨t,v⟩
      · exact .inl rfl
      · exact .inr rfl
      · change ¬ ((0 : I) < t ∧ t < 1) at h
        by_cases e : t = 0
        · subst t; exact .inl (Quot.sound (.bottom v))
        · have e' : t = 1 := le_antisymm t.property.2
            (le_of_not_gt (fun l => h ⟨lt_of_le_of_ne t.property.1 (Ne.symm e),l⟩))
          subst t
          exact .inr (Quot.sound (.top v))
  rcases b with e|e
  · rw [left q L _ (by change (height q z.val.1 : ℝ) ≤ _; rw [e]; change (0:ℝ) ≤ _; norm_num),a]
    exact congrArg (fun a => shrink q (1,a)) e.symm
  · rw [right q L _ (by change _ ≤ (height q z.val.1 : ℝ); rw [e]; change _ ≤ (1:ℝ); norm_num),a]
    exact congrArg (fun a => shrink q (1,a)) e.symm

lemma secMove (t : I) (x : X) :
    move q L (t,(paths (fibreCone q)).sec x) = (fibreCone q).sec x :=
  right q L _ (show (3:ℝ)/4 ≤ 1 by norm_num)

def inverseMap : Maps Pq Dq :=
  ⟨⟨fun z => move q L (1,z),(cont q L).comp (continuous_const.prodMk continuous_id)⟩,
    fun z => overMove q L (1,z),secMove q L 1,fun _ h => h.elim⟩

lemma retract : Track (ident Dq)
    (FibreStableCone.comp (inverseMap q L) (unitMap Dq)) := by
  let b : Maps Dq Dq := ⟨⟨fun z => shrink q (1,z),(shrink q).continuous.comp
    (continuous_const.prodMk continuous_id)⟩,same q 1,fun _ => rfl,fun _ h => h.elim⟩
  apply trJoin (g := b)
  · exact ⟨shrink q,start q,fun _ => rfl,same q,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · refine ⟨⟨fun z => move q L (z.1,(unitMap Dq).map z.2),
      (cont q L).comp (continuous_fst.prodMk ((unitMap Dq).map.continuous.comp continuous_snd))⟩,
      fun z => move0 q L _,fun _ => rfl,fun t z => overMove q L (t,(unitMap Dq).map z),
      ?_,fun _ _ h => h.elim⟩
    intro t x
    change move q L (t,(unitMap Dq).map ((fibreCone q).sec x)) = _
    rw [MapRel.based,secMove]

def first : C(I × PathObj q, PathObj q) :=
  ⟨fun z => ⟨(shrink q (z.1,z.2.val.1),z.2.val.2),(same q _ _).trans z.2.property⟩,
    (((shrink q).continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _⟩

def tailPath : C((I × PathObj q) × I,X) :=
  ⟨fun z => z.1.2.val.2 (max z.1.1 z.2),continuous_eval.comp
    (continuous_fst.snd.subtype_val.snd.prodMk (continuous_fst.fst.max continuous_snd))⟩

def second : C(I × PathObj q,PathObj q) :=
  ⟨fun z => ⟨(move q L z,(tailPath q).curry z),
    (overMove q L z).trans (congrArg z.2.val.2 (max_eq_left (show (0:I) ≤ z.1 from z.1.property.1)).symm)⟩,
    ((cont q L).prodMk (tailPath q).curry.continuous).subtype_mk _⟩

lemma sectionTrack : Track (ident Pq)
    (FibreStableCone.comp (unitMap Dq) (inverseMap q L)) := by
  let b : Maps Pq Pq := ⟨⟨fun z => first q (1,z),(first q).continuous.comp
    (continuous_const.prodMk continuous_id)⟩,fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩
  apply trJoin (g := b)
  · exact ⟨first q,fun z => Subtype.ext (Prod.ext (start q _) rfl),
      fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · refine ⟨second q L,?_,?_,?_,?_,fun _ _ h => h.elim⟩
    · intro z
      exact Subtype.ext (Prod.ext (move0 q L z) (ContinuousMap.ext fun t =>
        congrArg z.val.2 (max_eq_right (show (0:I) ≤ t from t.property.1))))
    · intro z
      exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
        (congrArg z.val.2 (max_eq_left (show t ≤ (1:I) from t.property.2))).trans (overMove q L (1,z)).symm))
    · intro t z
      exact congrArg z.val.2 (max_eq_right (show t ≤ (1:I) from t.property.2))
    · intro t x
      exact Subtype.ext (Prod.ext (secMove q L t x) (ContinuousMap.ext fun _ => rfl))
end Transport

open Transport in
theorem pathInverse : FilteredPairing.pathInverse.{u} := by
  intro X V q h
  obtain ⟨L⟩ := obtainLift q h
  exact ⟨inverseMap q L,retract q L,sectionTrack q L⟩


namespace Closed
open scoped Classical
open Set
variable {V : TopCat.{u}} (q : C(V,X))

lemma criterion {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]
    (f : Z → Y) (A : Set Z) (h : ∀ t : Set Y, IsClosed t → IsClosed (A ∩ f ⁻¹' t)) :
    ContinuousOn f A := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  exact ⟨_,h t ht,by rw [inter_assoc,inter_comm A,inter_assoc,inter_self]⟩

def bottom (A : Set X) (x : X) : thomOn q A :=
  if h : x ∈ A then coneInclusion (plusMap (partProjection q A)) (.inl ⟨x,h⟩)
  else (thomOn q A).point

def side (A : Set X) (z : I × V) : thomOn q A :=
  if h : q z.2 ∈ A then
    coneCylinder (plusMap (partProjection q A)) (z.1,.inl ⟨(⟨q z.2,h⟩,z.2),rfl⟩)
  else (thomOn q A).point

def out (A : Set X) : (fibreCone q).total → thomOn q A :=
  Quot.lift (Sum.elim (Sum.elim (bottom q A) (fun _ => (thomOn q A).point)) (side q A)) (by
    intro _ _ h
    cases h with
    | bottom v =>
      change side q A (0,v) = bottom q A (q v)
      by_cases a : q v ∈ A
      · unfold side bottom; erw [dite_eq_left a,dite_eq_left a]
        exact coneCylinder_zero _ _
      · simp [side,bottom,a]
    | top v =>
      change side q A (1,v) = (thomOn q A).point
      by_cases a : q v ∈ A
      · unfold side; erw [dite_eq_left a]
        exact coneCylinder_one _ _
      · simp [side,a])

lemma out_cont (A : Set X) (hA : IsClosed A) :
    ContinuousOn (out q A) ((fibreCone q).proj ⁻¹' A) := by
  have b : ContinuousOn (bottom q A) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((coneInclusion (plusMap (partProjection q A))).hom.continuous.comp
      continuous_inl).congr (fun z => by change _ = bottom q A z.val; unfold bottom; erw [dite_eq_left z.property]; rfl)
  have s : ContinuousOn (side q A) ((q ∘ Prod.snd) ⁻¹' A : Set (I × V)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let T : Set (I × V) := (q ∘ Prod.snd) ⁻¹' A
    let d : C(T,pullTotal q (Skeletal.inc A)) :=
      ⟨fun z => ⟨(⟨q z.val.2,z.property⟩,z.val.2),rfl⟩,
        (((q.continuous.comp continuous_subtype_val.snd).subtype_mk _).prodMk
          continuous_subtype_val.snd).subtype_mk _⟩
    apply ((coneCylinder (plusMap (partProjection q A))).continuous.comp
      (continuous_subtype_val.fst.prodMk (continuous_inl.comp d.continuous))).congr
    intro z
    change _ = side q A z.val
    unfold side; erw [dite_eq_left z.property]; rfl
  apply criterion
  intro t ht
  change IsClosed (X := Quot (FibreConeRel q)) _
  erw [← isQuotientMap_quot_mk.isCoinducing.isClosed_preimage,isClosed_sum_iff,isClosed_sum_iff]
  exact ⟨⟨b.preimage_isClosed_of_isClosed hA ht,
    hA.inter (ht.preimage (continuous_const (y := (thomOn q A).point)))⟩,
    s.preimage_isClosed_of_isClosed (hA.preimage (q.continuous.comp continuous_snd)) ht⟩

lemma out_nat {A B : Set X} (h : A ⊆ B) (z) (hz : (fibreCone q).proj z ∈ A) :
    (FibreThomTower.sub q h).map (out q A z) = out q B z := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,v⟩
    · change x ∈ A at hz
      change _ = bottom q B x
      change (FibreThomTower.sub q h).map (bottom q A x) = _
      unfold bottom; erw [dite_eq_left hz,dite_eq_left (h hz)]
      rfl
    · rfl
    · change q v ∈ A at hz
      change (FibreThomTower.sub q h).map (side q A (t,v)) = side q B (t,v)
      unfold side; erw [dite_eq_left hz,dite_eq_left (h hz)]
      rfl

def step {Y : Sectioned pt.{u}} (f : D.total → Y.total)
    (ax : ∀ x, f (D.sec x) = Y.sec .unit) :
    D.suspend.total → Y.suspend.total :=
  Quot.lift (Sum.elim (fun _ => Y.suspend.sec .unit)
    (fun z : I × D.total => Y.latitude (z.1,f z.2))) (by
    intro _ _ h
    cases h with
    | left z => exact l0 (f z)
    | right z => exact l1 (f z)
    | axis t x =>
      change Y.latitude (t,f (D.sec x)) = _
      rw [ax]
      exact la _ _)

lemma step_cont {Y : Sectioned pt.{u}} (f : D.total → Y.total)
    (ax : ∀ x, f (D.sec x) = Y.sec .unit) (A : Set X) (hA : IsClosed A)
    (hf : ContinuousOn f (D.proj ⁻¹' A)) :
    ContinuousOn (step (D := D) (Y := Y) f ax) (D.suspend.proj ⁻¹' A) := by
  apply criterion
  intro t ht
  change IsClosed (X := Quot D.SuspRel) _
  erw [← isQuotientMap_quot_mk.isCoinducing.isClosed_preimage,isClosed_sum_iff]
  have c : ContinuousOn (fun z : I × D.total => Y.latitude (z.1,f z.2))
      ((D.proj ∘ Prod.snd) ⁻¹' A) :=
    Y.latitude.continuous.comp_continuousOn
      (continuous_fst.continuousOn.prodMk (hf.comp continuous_snd.continuousOn (fun _ h => h)))
  exact ⟨hA.inter (ht.preimage (continuous_const (y := Y.suspend.sec .unit))),
    c.preimage_isClosed_of_isClosed (hA.preimage (D.proj.continuous.comp continuous_snd)) ht⟩

def family (O : Operations.{u}) :
    ∀ n, Output (stage (fibreCone q) n) (outputStage q n) (outputMap O q n)
  | 0 => ⟨out q,out_cont q,fun _ _ => rfl,by
      intro A B h z hz
      unfold outputMap
      rw [O.start]
      exact out_nat q h z hz⟩
  | n+1 => by
    let a := family O n
    refine ⟨fun A => step (D := stage (fibreCone q) n) (Y := outputStage q n A)
      (a.val A) (a.axis A),fun A hA => step_cont _ _ _ hA (a.cont A hA),
      fun _ _ => rfl,?_⟩
    intro A B h z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,z⟩
      · intro _
        exact (outputMap O q (n+1) h).based .unit
      · intro hz
        exact (O.step (FibreThomTower.sub q h) n t (a.val A z)).trans
          (congrArg (fun w => (outputStage q n B).latitude (t,w)) (a.natural h z hz))

end Closed

theorem outputs : FilteredPairing.outputs.{u} := by
  intro O X V q
  refine ⟨⟨Closed.family q O,?_,?_,fun _ _ _ _ => rfl⟩⟩
  · intro A x
    change Closed.bottom q A x.val = _
    unfold Closed.bottom; erw [dite_eq_left x.property]
  · intro A t v h
    change Closed.side q A (t,v) = _
    unfold Closed.side; erw [dite_eq_left h]


theorem filteredEvaluation : FilteredPairing.filteredEvaluation.{u} := by
  intro O L H X V q h
  obtain ⟨j,hj,kj⟩ := pathInverse q h
  obtain ⟨Y⟩ := outputs O q
  refine ⟨j,Y,hj,kj,?_⟩
  intro D n f
  let v := FibreStableCone.comp (O.liftMap j n) f
  have make (A : Set X) (ha : IsClosed A) :
      ∃ g : Maps (FilteredPairing.R (restrict D A)) (outputStage q n A),
        ∀ z, g.map ((restrict D A).collapse z) = (Y.out n).val A (v.map z.val) := by
    let Z := outputStage q n A
    let U := based Z.total (Z.sec .unit)
    let w : C((restrict D A).total,U) :=
      ⟨fun z => (Y.out n).val A (v.map z.val),
        ((Y.out n).cont A ha).comp_continuous
          (v.map.continuous.comp continuous_subtype_val) (fun z => by
            change (stage (fibreCone q) n).proj (v.map z.val) ∈ A
            rw [v.over]; exact z.property)⟩
    let g := descend (restrict D A) (U := U) w (fun x =>
      (congrArg ((Y.out n).val A) (v.based x.val)).trans ((Y.out n).axis _ _))
    exact ⟨⟨g.hom,fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩,fun _ => rfl⟩
  choose g hg using make
  have sq {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (h : A ⊆ B) :
      ∀ z, (g B hb).map ((subspace D h).map z) =
        (outputMap O q n h).map ((g A ha).map z) := by
    refine sectionInd (restrict D A) ?_ ?_
    · exact ((g B hb).based .unit).trans ((congrArg (outputMap O q n h).map
        ((g A ha).based .unit)).trans ((outputMap O q n h).based .unit)).symm
    · intro z
      change (g B hb).map ((restrict D B).collapse ⟨z.val,h z.property⟩) = _
      erw [hg B hb,hg A ha]
      exact ((Y.out n).natural h (v.map z.val) (by rw [v.over]; exact z.property)).symm
  exact ⟨⟨g,hg,sq,fun ha hb h => Thom.compatibility O L H _ _ _ _ (sq ha hb h)⟩⟩


open P202.Cellular in
theorem closedSkeleton : FilteredPairing.closedSkeleton.{u} := by
  intro X _ _ j
  have e : skeleton X j = skeletonLT X (j+1).toNat := by
    ext x
    simp only [skeleton,skeletonLT,Set.mem_iUnion]
    apply exists_congr; intro n; simp only [exists_prop]; exact and_congr (by omega) Iff.rfl
  rw [e]
  exact (Replacement.finiteStage X _).1.isClosed

namespace StablePair
open Relative
variable {A B : Set X}

lemma generators (D : Sectioned X) (A : Set X) (n : ℕ)
    {p : (stage (FilteredPairing.R (restrict D A)) n).total → Prop}
    (a : p ((stage (FilteredPairing.R (restrict D A)) n).sec .unit))
    (b : ∀ w z, p (atWord (FilteredPairing.R (restrict D A)) n w (input D A z))) :
    ∀ z, p z := by
  induction n with
  | zero => exact sectionInd (restrict D A) a (b ())
  | succ n ih =>
    apply lat_ind
    · exact fun _ => a
    · intro t
      apply ih
      · rw [la]; exact a
      · exact fun w z => b (t,w) z

lemma word_proj (D : Sectioned X) (n : ℕ) (w : Word n) (z : D.total) :
    (stage D n).proj (atWord D n w z) = D.proj z := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih w.2

set_option maxHeartbeats 1000000
lemma extendWord (D : Sectioned X) (A : Set X) (n : ℕ)
    {Y : Type u} [TopologicalSpace Y] (y : Y)
    (f : C(part (stage D n) A,Y)) (ax : ∀ x, f (axisPoint (stage D n) A x) = y) :
    ∃ g : C((stage (FilteredPairing.R (restrict D A)) n).total,Y),
      g ((stage (FilteredPairing.R (restrict D A)) n).sec .unit) = y ∧
      ∀ w z, g (atWord (FilteredPairing.R (restrict D A)) n w (input D A z)) =
        f ⟨atWord D n w z.val,(word_proj D n w z.val).symm ▸ z.property⟩ := by
  induction n generalizing Y with
  | zero =>
    exact ⟨(descend (restrict D A) (U := based Y y) f ax).hom,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let T := stage D n
    let Z := stage (FilteredPairing.R (restrict D A)) n
    let l : C(part T A × I,part T.suspend A) :=
      ⟨fun z => ⟨T.latitude (z.2,z.1.val),z.1.property⟩,
        (T.latitude.continuous.comp (continuous_snd.prodMk continuous_fst.subtype_val)).subtype_mk _⟩
    let k := (f.comp l).curry
    have e (x) : k (axisPoint T A x) = ContinuousMap.const I y := by
      apply ContinuousMap.ext
      intro t
      exact (congrArg f (show l (axisPoint T A x,t) = axisPoint T.suspend A x from
        Subtype.ext (la t x.val))).trans (ax x)
    obtain ⟨g,hg,gg⟩ := ih (ContinuousMap.const I y) k e
    let b : C(I × Z.total,Y) :=
      ⟨fun z => g z.2 z.1,continuous_eval.comp
        ((g.continuous.comp continuous_snd).prodMk continuous_fst)⟩
    have ends (t : I) (ht : t = 0 ∨ t = 1) : ∀ z, b (t,z) = y := by
      refine generators D A n (congrArg (fun a : C(I,Y) => a t) hg) ?_
      intro w z
      change g _ t = y
      rw [gg]
      let d : part T A := ⟨atWord D n w z.val,(word_proj D n w z.val).symm ▸ z.property⟩
      have p : l (d,t) = axisPoint T.suspend A ⟨T.proj d.val,d.property⟩ := by
        apply Subtype.ext
        rcases ht with rfl|rfl
        · exact l0 d.val
        · exact l1 d.val
      exact (congrArg f p).trans (ax _)
    let r : C(Z.suspend.total,Y) :=
      ⟨Quot.lift (Sum.elim (fun _ => y) b) (by
        intro _ _ h
        cases h with
        | left z => exact ends 0 (.inl rfl) z
        | right z => exact ends 1 (.inr rfl) z
        | axis t x => exact congrArg (fun a : C(I,Y) => a t) hg),
        continuous_quot_lift _ (continuous_sumElim.mpr ⟨continuous_const,b.continuous⟩)⟩
    exact ⟨r,rfl,fun w z => congrArg (fun a : C(I,Y) => a w.1) (gg w.2 z)⟩

variable {U : Sectioned pt.{u}} (c : Coordinates E U)
  (hc : ContinuousOn c.val (E.proj ⁻¹' A))

def levels : ∀ n, Coordinates (stage E n) (stage U n)
  | 0 => c
  | n+1 => ⟨Closed.step (D := stage E n) (Y := stage U n) (levels n).val
      (levels n).axis,fun _ => rfl⟩

include hc in
lemma continuousLevels (h : IsClosed A) (n : ℕ) :
    ContinuousOn (levels c n).val ((stage E n).proj ⁻¹' A) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    exact Closed.step_cont (D := stage E n) (Y := stage U n) _ (levels c n).axis _ h ih

variable (h : IsClosed A)
local notation "inD" => (FilteredPairing.R (restrict D A))
include hc h in
lemma existsMap (n : ℕ) (f : Maps (stage D n) (stage E n)) :
    ∃ g : Maps (stage inD n) (stage U n), ∀ w z,
      g.map (atWord inD n w (input D A z)) =
        (levels c n).val (f.map (atWord D n w z.val)) := by
  let u : C(part (stage D n) A,(stage U n).total) :=
    ⟨fun z => (levels c n).val (f.map z.val),
     (continuousLevels c hc h n).comp_continuous (f.map.continuous.comp continuous_subtype_val)
       (fun z => by change (stage E n).proj (f.map z.val) ∈ A; rw [f.over]; exact z.property)⟩
  obtain ⟨g,b,e⟩ := extendWord D A n ((stage U n).sec .unit) u (fun x =>
    (congrArg (levels c n).val (f.based x.val)).trans ((levels c n).axis _))
  exact ⟨⟨g,fun _ => rfl,fun _ => b,fun _ a => a.elim⟩,e⟩

def imageMap (n : ℕ) (f : Maps (stage D n) (stage E n)) :=
  (existsMap c hc h n f).choose

lemma formula (n : ℕ) (f : Maps (stage D n) (stage E n)) (w z) :
    (imageMap c hc h n f).map (atWord inD n w (input D A z)) =
      (levels c n).val (f.map (atWord D n w z.val)) :=
  (existsMap c hc h n f).choose_spec _ _

lemma imageTrack (n : ℕ) (f g : Maps (stage D n) (stage E n)) (t : Track f g) :
    Track (imageMap c hc h n f) (imageMap c hc h n g) := by
  obtain ⟨H,a,b,l,k,_⟩ := t
  let w : C(part (stage D n) A × I,(stage U n).total) :=
    ⟨fun z => (levels c n).val (H (z.2,z.1.val)),
      (continuousLevels c hc h n).comp_continuous
        (H.continuous.comp (continuous_snd.prodMk continuous_fst.subtype_val))
        (fun z => by change (stage E n).proj (H (z.2,z.1.val)) ∈ A; rw [l]; exact z.1.property)⟩
  obtain ⟨r,d,e⟩ := extendWord D A n (ContinuousMap.const I ((stage U n).sec .unit))
    w.curry (fun x => ContinuousMap.ext fun s =>
      (congrArg (levels c n).val (k s x.val)).trans ((levels c n).axis _))
  refine ⟨⟨fun z => r z.2 z.1,continuous_eval.comp
    ((r.continuous.comp continuous_snd).prodMk continuous_fst)⟩,
    ?_,?_,fun _ _ => rfl,fun s _ => congrArg (fun p : C(I,(stage U n).total) => p s) d,
    fun _ _ e => e.elim⟩
  · refine generators D A n ?_ ?_
    · exact (congrArg (fun p : C(I,(stage U n).total) => p 0) d).trans
        ((imageMap c hc h n f).based _).symm
    · intro i z
      exact (congrArg (fun p : C(I,(stage U n).total) => p 0) (e i z)).trans
        ((congrArg (levels c n).val (a _)).trans (formula c hc h n f i z).symm)
  · refine generators D A n ?_ ?_
    · exact (congrArg (fun p : C(I,(stage U n).total) => p 1) d).trans
        ((imageMap c hc h n g).based _).symm
    · intro i z
      exact (congrArg (fun p : C(I,(stage U n).total) => p 1) (e i z)).trans
        ((congrArg (levels c n).val (b _)).trans (formula c hc h n g i z).symm)

lemma imageRaise (n : ℕ) (f : Maps (stage D n) (stage E n))
    (g : Maps (stage D (n+1)) (stage E (n+1))) (e : Raises f g) :
    Raises (imageMap c hc h n f) (imageMap c hc h (n+1) g) := by
  intro t
  refine generators D A n ?_ ?_
  · erw [show (stage inD n).latitude (t,(stage inD n).sec .unit) = _ from la (D := stage inD n) t .unit,
      MapRel.based,MapRel.based]
    exact (la (D := stage U n) t .unit).symm
  · intro w z
    exact (formula c hc h (n+1) g (t,w) z).trans
      ((congrArg (levels c (n+1)).val (e t _)).trans
        (congrArg (fun x => (stage U n).latitude (t,x)) (formula c hc h n f w z).symm))

def imageFn : Stable D E ∅ → Stable inD U ∅ :=
  Quot.lift (fun p => cls (D := inD) (E := U) p.1 (imageMap c hc h p.1 p.2)) (by
    intro _ _ m
    cases m with
    | track t => exact Quot.sound (.track (imageTrack c hc h _ _ _ t))
    | raise t => exact Quot.sound (.raise (imageRaise c hc h _ _ _ t)))

include O in
lemma sync (n : ℕ) (f : Maps (stage D n) (stage E n)) (m : ℕ) (hm : n ≤ m) :
    ∃ g : Maps (stage D m) (stage E m),
      cls (D := D) (E := E) n f = cls (D := D) (E := E) m g := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨f,rfl⟩
  | succ i _ ih =>
    obtain ⟨g,e⟩ := ih
    exact ⟨O.liftMap g 1,e.trans (Quot.sound (.raise (upLat O g)))⟩

lemma imageAdd (x y : ab O D E) :
    imageFn c hc h (D := D) (x + y) =
      (O.group inD U ∅).add (imageFn c hc h x) (imageFn c hc h y) := by
  obtain ⟨n,_,f,e⟩ := late O D E x 0
  obtain ⟨m,_,g,i⟩ := late O D E y 0
  let r := n+m
  obtain ⟨a,ha⟩ := sync O n f (r+2) (by omega)
  obtain ⟨b,hb⟩ := sync O m g (r+2) (by omega)
  obtain ⟨d,hd,k⟩ := (O.law D E ∅).2 r a b
  obtain ⟨d',hd',k'⟩ := (O.law inD U ∅).2 r (imageMap c hc h (r+2) a) (imageMap c hc h (r+2) b)
  have eq : imageMap c hc h (r+2) d = d' := by
    apply extMap
    refine generators D A (r+2) ?_ ?_
    · exact (MapRel.based _ _).trans (MapRel.based _ _).symm
    · intro w z
      rw [formula]
      change (levels c (r+2)).val (d.map ((stage D (r+1)).latitude
        (w.1,atWord D (r+1) w.2 z.val))) = d'.map ((stage inD (r+1)).latitude
        (w.1,atWord inD (r+1) w.2 (input D A z)))
      erw [k,k']
      split
      · exact (formula c hc h (r+2) a (_,w.2) z).symm
      · exact (formula c hc h (r+2) b (_,w.2) z).symm
  subst d'
  change Stable D E ∅ at x y
  subst x y
  erw [ha,hb]
  exact (congrArg (imageFn c hc h (D := D)) hd).trans hd'.symm

def imageHom : ab O D E →+ ab O inD U :=
  AddMonoidHom.mk' (imageFn c hc h) (imageAdd O c hc h)

lemma liftWord (v : Maps D E) (n : ℕ) (w : Word n) (z : D.total) :
    (O.liftMap v n).map (atWord D n w z) = atWord E n w (v.map z) := by
  induction n with
  | zero => rw [O.start]; rfl
  | succ n ih =>
    exact (O.step v n w.1 _).trans (congrArg (lat (stage E n) w.1) (ih w.2))

variable {V : Sectioned pt.{u}} (d : Coordinates E V) (j : Maps U V)
  (hd : ContinuousOn d.val (E.proj ⁻¹' B))
  (nat : ∀ z, E.proj z ∈ A → j.map (c.val z) = d.val z)

include nat in
lemma naturalLevels (n : ℕ) (z : (stage E n).total) (hz : (stage E n).proj z ∈ A) :
    (O.liftMap j n).map ((levels c n).val z) = (levels d n).val z := by
  induction n with
  | zero => rw [O.start]; exact nat z hz
  | succ n ih =>
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,z⟩
      · exact (O.liftMap j (n+1)).based .unit
      · exact (O.step j n t _).trans (congrArg (lat (stage V n) t) (ih z hz))

include nat in
lemma square (i : A ⊆ B) (b : IsClosed B) (x : ab O D E) :
    P.pre V (subspace D i) (imageHom O d hd b x) =
      FibreStableCone.post O inD j (imageHom O c hc h x) := by
  change Stable D E ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨n,f⟩ := x
    obtain ⟨g,eg,vg⟩ := P.formula V (subspace D i) n (imageMap d hd b n f)
    obtain ⟨r,er,vr⟩ := O.formula inD (Set.Subset.refl ∅) j n (imageMap c hc h n f)
    have eq : g = r := by
      apply extMap
      refine generators D A n ((g.based .unit).trans (r.based .unit).symm) ?_
      intro w z
      erw [vg,vr,liftWord,formula c hc h]
      let z' : part D B := ⟨z.val,i z.property⟩
      exact (formula d hd b n f w z').trans
        (naturalLevels O c d j nat n (f.map (atWord D n w z.val)) (by
          rw [f.over,word_proj]; exact z.property)).symm
    subst g
    exact eg.trans er.symm
end StablePair

open StablePair in
theorem stable : FilteredPairing.stable.{u} := by
  intro O P X V q Y k
  let c (A : Set X) : Coordinates (stage (fibreCone q) k) (outputStage q k A) :=
    ⟨(Y.out k).val A,(Y.out k).axis A⟩
  refine ⟨⟨fun A => levels (c A),fun _ _ => rfl,fun _ _ _ _ => rfl,
    fun D A h => imageHom O (c A) ((Y.out k).cont A h) h,?_,?_⟩⟩
  · intro D A h n f
    exact ⟨imageMap (c A) ((Y.out k).cont A h) h n f,rfl,
      formula (c A) ((Y.out k).cont A h) h n f⟩
  · intro D A B ha hb h x
    exact square O P (c A) ((Y.out k).cont A ha) ha (c B) (outputMap O q k h)
      ((Y.out k).cont B hb) ((Y.out k).natural h) h hb x


lemma prePost {G : Sectioned X} (v : Maps D E) (w : Maps F G) (x : ab O E F) :
    FibreStableCone.post O D w (P.pre F v x) =
      P.pre G v (FibreStableCone.post O E w x) := by
  change Stable E F ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨n,f⟩ := x
    obtain ⟨g,hg,eg⟩ := P.formula F v n f
    obtain ⟨r,hr,er⟩ := O.formula D (Set.Subset.refl ∅) w n g
    obtain ⟨l,hl,el⟩ := O.formula E (Set.Subset.refl ∅) w n f
    obtain ⟨s,hs,es⟩ := P.formula _ v n l
    have e : r = s := extMap fun z => by rw [er,eg,es,el]
    subst s
    exact ((congrArg (FibreStableCone.post O D w) hg).trans hr).trans
      (hs.symm.trans (congrArg (P.pre _ v) hl.symm))

open StablePair in
theorem compatibility : FilteredPairing.compatibility.{u} := by
  intro O P X V q Y k e j
  constructor
  · intro D E v A h x
    refine (congrArg (e.eval D A h) (prePost O P v (O.liftMap j k) x)).trans ?_
    suffices ∀ y : Stable E (stage (fibreCone q) k) ∅, e.eval D A h (P.pre (stage (fibreCone q) k) v y) =
      P.pre (outputStage q k A) (reduce (restrictMap v A)) (e.eval E A h y) from
      this (FibreStableCone.post O E (O.liftMap j k) x)
    intro y
    change Stable E (stage (fibreCone q) k) ∅ at y
    induction y using Quot.ind with
    | _ y =>
      obtain ⟨n,f⟩ := y
      obtain ⟨g,hg,eg⟩ := P.formula _ v n f
      obtain ⟨r,hr,er⟩ := e.formula D A h n g
      obtain ⟨l,hl,el⟩ := e.formula E A h n f
      obtain ⟨s,hs,es⟩ := P.formula _ (reduce (restrictMap v A)) n l
      have eq : r = s := by
        apply extMap
        refine generators D A n ((r.based .unit).trans (s.based .unit).symm) ?_
        intro w z
        erw [er,eg,es,liftWord,liftWord]
        exact (el w ((restrictMap v A).map z)).symm
      subst s
      exact ((congrArg (e.eval D A h) hg).trans hr).trans
        (hs.symm.trans (congrArg (P.pre _ _) hl.symm))
  · intro D A B ha hb i x
    exact e.square D ha hb i _

namespace Restriction
open Relative
open scoped Classical
variable {V : TopCat.{u}} (q : C(V,X)) (A : Set X)
local notation "K" => (restrict (fibreCone q) A)

def core : C(TopCat.of A,(restrict (fibreCone q) A).total) :=
  ⟨fun x => ⟨centre q x.val,x.property⟩,
    ((centre q).continuous.comp continuous_subtype_val).subtype_mk _⟩

def ray : C(I × pullTotal q (Skeletal.inc A),(restrict (fibreCone q) A).total) :=
  ⟨fun z => ⟨radius q (z.1,z.2.val.2),
    (show z.2.val.1.val = q z.2.val.2 from z.2.property) ▸ z.2.val.1.property⟩,
   ((radius q).continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.snd)).subtype_mk _⟩

def into : BasedMap (thomOn q A) (restrict (fibreCone q) A).reduced := by
  let b : BasedMap (TOP05.Spaces.plus (TopCat.of A)) (restrict (fibreCone q) A).reduced :=
    ⟨⟨Sum.elim ((restrict (fibreCone q) A).collapse.comp (core q A)) (fun _ => (restrict (fibreCone q) A).reduced.point),
      continuous_sumElim.mpr ⟨((restrict (fibreCone q) A).collapse.comp (core q A)).continuous,continuous_const⟩⟩,rfl⟩
  let w := plusInterval (Z := pullTotal q (Skeletal.inc A)) (U := (restrict (fibreCone q) A).reduced.space)
    ((restrict (fibreCone q) A).collapse.comp (ray q A)) (restrict (fibreCone q) A).reduced.point
  refine TOP05.Cofiber.glue (plusMap (partProjection q A)) b w ?_ ?_ (fun _ => rfl)
  · rintro (z|z)
    · apply congrArg (restrict (fibreCone q) A).collapse
      apply Subtype.ext
      exact (show radius q (0,z.val.2) = centre q (q z.val.2) from Quot.sound (.bottom _)).trans
        (congrArg (centre q) z.property.symm)
    · rfl
  · rintro (z|z)
    · have e : ray q A (1,z) = (restrict (fibreCone q) A).sec z.val.1 := Subtype.ext
        ((show radius q (1,z.val.2) = (fibreCone q).sec (q z.val.2) from
          Quot.sound (.top _)).trans (congrArg (fibreCone q).sec z.property.symm))
      exact (congrArg (restrict (fibreCone q) A).collapse e).trans (section_mk K _)
    · rfl

def away (h : IsClosed A) : BasedMap (restrict (fibreCone q) A).reduced (thomOn q A) :=
  descend K ⟨fun z => Closed.out q A z.val,
    continuousOn_iff_continuous_domRestrict.mp (Closed.out_cont q A h)⟩ (fun _ => rfl)

lemma core_out (x : A) : Closed.out q A (centre q x.val) =
    coneInclusion (plusMap (partProjection q A)) (.inl x) := by
  change Closed.bottom q A x.val = _
  unfold Closed.bottom
  erw [dite_eq_left x.property]

lemma ray_out (t : I) (v : V) (h : q v ∈ A) :
    Closed.out q A (radius q (t,v)) = coneCylinder (plusMap (partProjection q A))
      (t,.inl ⟨(⟨q v,h⟩,v),rfl⟩) := by
  change Closed.side q A (t,v) = _
  unfold Closed.side
  erw [dite_eq_left h]

lemma left (h : IsClosed A) : Function.LeftInverse (into q A) (away q A h) := by
  intro z
  induction z using sectionInd K with
  | pt => rfl
  | mk z =>
    obtain ⟨z,hz⟩ := z
    change into q A (Closed.out q A z) = _
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨t,v⟩
      · exact congrArg (into q A) (core_out q A ⟨x,hz⟩)
      · exact (section_mk K ⟨x,hz⟩).symm
      · exact congrArg (into q A) (ray_out q A t v hz)

lemma right (h : IsClosed A) : Function.RightInverse (into q A) (away q A h) := by
  intro z
  induction z using TOP05.Cofiber.coneInd (plusMap (partProjection q A)) with
  | l x =>
    cases x with
    | inl x => exact core_out q A x
    | inr => rfl
  | r t z =>
    cases z with
    | inr => exact (coneCylinder_point _ _).symm
    | inl z =>
      rcases z with ⟨⟨⟨x,hx⟩,v⟩,e⟩
      change x = q v at e
      subst x
      exact ray_out q A t v hx
end Restriction

open Restriction in
theorem restrictedCone : FilteredPairing.restrictedCone.{u} := by
  intro X V q A h
  exact ⟨⟨⟨away q A h,into q A,left q A h,right q A h⟩,
    (away q A h).hom.continuous,(into q A).hom.continuous⟩,rfl,core_out q A,ray_out q A⟩

namespace RestrictTensor
open Relative
open scoped Classical
variable (D : Sectioned X) (A : Set X) (B : BasedSpace.{u})
local notation "S" => (tensor (restrict D A) B)
local notation "T" => (restrict (tensor D B) A)

def send : BasedMap (tensor (restrict D A) B).reduced (restrict (tensor D B) A).reduced := by
  let c : C(B × (restrict D A).total,(restrict (tensor D B) A).total) :=
    ⟨fun z => ⟨pair D B (z.1,z.2.val),z.2.property⟩,
      ((pair D B).continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _⟩
  let j : C((tensor (restrict D A) B).total,(restrict (tensor D B) A).total) :=
    ⟨Quot.lift (Sum.elim (restrict (tensor D B) A).sec c) (by
      intro _ _ h
      cases h with
      | base z => exact Subtype.ext (Quot.sound (.base z.val))
      | sec b x => exact Subtype.ext (Quot.sound (.sec b x.val))),
     continuous_quot_lift _ (continuous_sumElim.mpr
       ⟨(restrict (tensor D B) A).sec.continuous,c.continuous⟩)⟩
  exact descend S ((restrict (tensor D B) A).collapse.comp j) (section_mk T)

def gen (z : B × D.total) : (tensor (restrict D A) B).reduced :=
  if h : D.proj z.2 ∈ A then (tensor (restrict D A) B).collapse
    (pair (restrict D A) B (z.1,⟨z.2,h⟩)) else (tensor (restrict D A) B).reduced.point

lemma gen_eq (b : B) (z : part D A) :
    gen D A B (b,z.val) = (tensor (restrict D A) B).collapse
      (pair (restrict D A) B (b,z)) := by
  unfold gen
  erw [dite_eq_left z.property]

def unpack : (tensor D B).total → (tensor (restrict D A) B).reduced :=
  Quot.lift (Sum.elim (fun _ => (tensor (restrict D A) B).reduced.point) (gen D A B)) (by
    intro _ _ h
    cases h with
    | base z =>
      change gen D A B (B.point,z) = _
      unfold gen
      split
      next e =>
        exact (congrArg (tensor (restrict D A) B).collapse
          (show pair (restrict D A) B (B.point,⟨z,e⟩) =
            (tensor (restrict D A) B).sec ⟨D.proj z,e⟩ from Quot.sound (.base _))).trans
          (section_mk S _)
      · rfl
    | sec b x =>
      change gen D A B (b,D.sec x) = _
      unfold gen
      split
      next e =>
        have a : x ∈ A := D.law x ▸ e
        exact (congrArg (tensor (restrict D A) B).collapse
          (show pair (restrict D A) B (b,(restrict D A).sec ⟨x,a⟩) =
            (tensor (restrict D A) B).sec ⟨x,a⟩ from Quot.sound (.sec _ _))).trans
          (section_mk S _)
      · rfl)

lemma unpack_cont (ha : IsClosed A) :
    ContinuousOn (unpack D A B) ((tensor D B).proj ⁻¹' A) := by
  have g : ContinuousOn (gen D A B) ((D.proj ∘ Prod.snd) ⁻¹' A) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let C : Set (B × D.total) := (D.proj ∘ Prod.snd) ⁻¹' A
    let r : C(C,(restrict D A).total) :=
      ⟨fun z => ⟨z.val.2,z.property⟩,continuous_subtype_val.snd.subtype_mk _⟩
    apply (((tensor (restrict D A) B).collapse.continuous.comp (pair (restrict D A) B).continuous).comp
      (continuous_subtype_val.fst.prodMk r.continuous)).congr
    intro z
    exact (gen_eq D A B z.val.1 (r z)).symm
  apply Closed.criterion
  intro t ht
  change IsClosed (X := Quot (Axis D B)) _
  erw [← isQuotientMap_quot_mk.isCoinducing.isClosed_preimage,isClosed_sum_iff]
  exact ⟨ha.inter (ht.preimage (continuous_const (y := (tensor (restrict D A) B).reduced.point))),
    g.preimage_isClosed_of_isClosed (ha.preimage (D.proj.continuous.comp continuous_snd)) ht⟩

def receive (ha : IsClosed A) : BasedMap (restrict (tensor D B) A).reduced
    (tensor (restrict D A) B).reduced :=
  descend T ⟨fun z => unpack D A B z.val,
    continuousOn_iff_continuous_domRestrict.mp (unpack_cont D A B ha)⟩ (fun _ => rfl)

def transfer (ha : IsClosed A) :
    (restrict (tensor D B) A).reduced ≃ₜ (tensor (restrict D A) B).reduced := by
  refine ⟨⟨receive D A B ha,send D A B,?_,?_⟩,
    (receive D A B ha).hom.continuous,(send D A B).hom.continuous⟩
  · intro z
    induction z using sectionInd T with
    | pt => rfl
    | mk z =>
      obtain ⟨z,h⟩ := z
      induction z using Quot.ind with
      | _ z =>
        rcases z with x|⟨b,z⟩
        · exact (section_mk T ⟨x,h⟩).symm
        · exact congrArg (send D A B) (gen_eq D A B b ⟨z,h⟩)
  · intro z
    induction z using sectionInd S with
    | pt => rfl
    | mk z =>
      induction z using Quot.ind with
      | _ z =>
        rcases z with x|⟨b,z⟩
        · exact (section_mk S x).symm
        · exact gen_eq D A B b z
end RestrictTensor

open RestrictTensor in
theorem restrictedTensor : FilteredPairing.restrictedTensor.{u} := by
  intro p X D A ha B hb
  obtain ⟨e,h,k⟩ := p (restrict D A) B hb
  exact ⟨(transfer D A B ha).trans e,h,fun b z =>
    (congrArg e (gen_eq D A B b z)).trans (k b z)⟩

namespace RestrictSuspension
open Relative StablePair
open scoped Classical
variable (D : Sectioned X) (A : Set X)
local notation "Z" => (FilteredPairing.R (restrict D A))

def val (z : D.total) : (restrict D A).reduced :=
  if h : D.proj z ∈ A then input D A ⟨z,h⟩ else (restrict D A).reduced.point

lemma val_eq (z : part D A) : val D A z.val = input D A z := by
  unfold val
  erw [dite_eq_left z.property]

lemma axis (x : X) : val D A (D.sec x) = (restrict D A).reduced.point := by
  unfold val
  split
  next h =>
    have a : x ∈ A := D.law x ▸ h
    exact section_mk (restrict D A) ⟨x,a⟩
  · rfl

def forward (h : IsClosed A) : Maps (FilteredPairing.R (restrict D.suspend A))
    (FilteredPairing.R (restrict D A)).suspend := by
  have t : ContinuousOn (val D A) (D.proj ⁻¹' A) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((restrict D A).collapse.continuous.congr fun z => (val_eq D A z).symm)
  let f := Closed.step (D := D) (Y := Z) (val D A) (axis D A)
  have c : ContinuousOn f (D.suspend.proj ⁻¹' A) :=
    Closed.step_cont (D := D) (Y := Z) (val D A) (axis D A) A h t
  let Y := based (FilteredPairing.R (restrict D A)).suspend.total ((FilteredPairing.R (restrict D A)).suspend.sec .unit)
  let v := descend (restrict D.suspend A) (U := Y)
    ⟨fun z => f z.val,continuousOn_iff_continuous_domRestrict.mp c⟩ (fun _ => rfl)
  exact ⟨v.hom,fun _ => rfl,fun _ => rfl,fun _ e => e.elim⟩

lemma latEq (h : IsClosed A) (t : I) (z : part D A) :
    (forward D A h).map (input D.suspend A ⟨D.latitude (t,z.val),z.property⟩) =
      (FilteredPairing.R (restrict D A)).latitude (t,input D A z) :=
  congrArg (lat Z t) (val_eq D A z)
end RestrictSuspension

open RestrictSuspension StablePair Relative in
theorem restrictedSuspension : FilteredPairing.restrictedSuspension.{u} := by
  intro X D A h
  let Z := FilteredPairing.R (restrict D A)
  let T := restrict D.suspend A
  obtain ⟨g,hg,k⟩ := extendWord D A 1 T.reduced.point T.collapse (section_mk T)
  have r (t : I) (z : part D A) : g (Z.latitude (t,input D A z)) =
      input D.suspend A ⟨D.latitude (t,z.val),z.property⟩ := k (t,()) z
  let f := forward D A h
  refine ⟨⟨⟨f.map,g,?_,?_⟩,f.map.continuous,g.continuous⟩,rfl,latEq D A h⟩
  · intro z
    induction z using sectionInd T with
    | pt => exact hg
    | mk z =>
      obtain ⟨z,hz⟩ := z
      induction z using Quot.ind with
      | _ z =>
        rcases z with x|⟨t,z⟩
        · exact hg.trans (section_mk T ⟨x,hz⟩).symm
        · exact (congrArg g (latEq D A h t ⟨z,hz⟩)).trans (r t ⟨z,hz⟩)
  · refine generators D A 1 (congrArg f.map hg) ?_
    intro w z
    exact (congrArg f.map (r w.1 z)).trans (latEq D A h w.1 z)
open FilteredPairing.Transport FibreThomTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem heights : FilteredPairing.Transport.heights := by
  intro k l i n m
  dsimp [FibreThomTower.pos,FibreThomTower.neg]
  refine ⟨by omega, m + (-(-n+(k : ℤ))).toNat + (-(-(n-i)+(l : ℤ))).toNat,
    (-n+(k : ℤ)).toNat + (l+i.toNat) + m + (-(-(n-i)+(l : ℤ))).toNat, ?_⟩
  omega

theorem alignedBoundary : FilteredPairing.Transport.alignedBoundary.{u} := by
  intro O L v w a b c d u a' b' c' d' i j
  let p := FibreThomTower.align O L v.U a b a' b' i
  let q := FibreThomTower.align O L w.U c d c' d' j
  let g := q.toAddMonoidHom.comp (u.last.comp p.symm.toAddMonoidHom)
  have e (x) : g (p x) = q (u.last x) := congrArg (fun z => q (u.last z)) (p.symm_apply_apply x)
  exact ⟨g,e,fun x => (e _).trans (congrArg q (u.k x))⟩

namespace Descent
open FibreStableCone Relative
variable (O : Operations.{u}) (L : Cancellation O) (H : StableConeLaws O L)
  {U V W Z : Sectioned pt.{u}}
local notation "mulMap" => FibreStableCone.comp

include H in
lemma susp_nat (F : Sectioned pt.{u}) (v : Maps U V) (x : ab O F U) :
    suspendClass O L F V (post O F v x) =
      post O F.suspend (O.liftMap v 1) (suspendClass O L F U x) := by
  apply (suspendClass O L F V).symm.injective
  rw [AddEquiv.symm_apply_apply]
  exact ((H.natural F v _).trans
    (congrArg (post O F v) ((suspendClass O L F U).symm_apply_apply x))).symm

include H in
def equivPost (F : Sectioned pt.{u}) (f : Maps U V) (g : Maps V U)
    (l : ∀ z, g.map (f.map z) = z) (r : ∀ z, f.map (g.map z) = z) :
    ab O F U ≃+ ab O F V where
  toFun := post O F f
  invFun := post O F g
  left_inv x := by rw [H.composition,show mulMap g f = ident U from extMap l,H.identity]
  right_inv x := by rw [H.composition,show mulMap f g = ident V from extMap r,H.identity]
  map_add' := (act O F f).map_add

lemma twisted (D : Sectioned pt.{u}) (t : Maps D.suspend.suspend D.suspend.suspend)
    (e : ∀ x y z, t.map (lat _ x (lat D y z)) = lat _ y (lat D x z)) :
    ∀ z, t.map (t.map z) = z := by
  apply lat_ind
  · intro x; rw [t.based,t.based]
  intro s
  apply lat_ind
  · intro x; rw [la,t.based,t.based]
  intro y z
  rw [e,e]

include H in
lemma one (v : Arrow.{u}) (a b : ℕ) : Nonempty (One O L v a b) := by
  let i := O.liftMap v.v b
  let j := O.liftMap v.v (b+1)
  obtain ⟨p,q,p₀,p₁,q₀,q₁⟩ := interchange i j (O.step v.v b)
  obtain ⟨t,et⟩ := swapLat (stage v.U b)
  have lp : ∀ z, q.map (p.map z) = z := by
    apply lat_ind
    · intro x; rw [p.based,q.based]
    intro s
    apply cone_ind
    · intro z; rw [p₀,q₀]
    · intro u z; rw [p₁,q₁]
  have rp : ∀ z, p.map (q.map z) = z := by
    apply cone_ind
    · apply lat_ind
      · intro x
        change p.map (q.map ((cone j).sec x)) = _
        rw [q.based,p.based]; rfl
      · intro s z; rw [q₀,p₀]
    · intro s
      apply lat_ind
      · intro x; rw [cAxis,q.based,p.based]
      · intro u z; rw [q₁,p₁]
  let A := suspendClass O L (src a) (stage v.U b)
  let B := suspendClass O L (src a) (stage v.V b)
  let C := (suspendClass O L (src a) (cone i)).trans (equivPost O L H (src (a+1)) p q lp rp)
  let T := (suspendClass O L (src a) (stage v.U b).suspend).trans
    (equivPost O L H (src (a+1)) t t (twisted _ t et) (twisted _ t et))
  refine ⟨⟨⟨A,B,C,T,?_,?_,?_⟩,p,t,p₀,p₁,et,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
  · intro x
    have ei : O.liftMap i 1 = j := FibreStableCone.extLat fun s z =>
      (upLat O i s z).trans (O.step v.v b s z).symm
    exact (susp_nat O L H _ i x).trans (by rw [ei]; rfl)
  · intro x
    have eq : mulMap p (O.liftMap (incl i) 1) = mulMap (incl j) (ident _) := by
      apply FibreStableCone.extLat
      intro s z
      exact (congrArg p.map (upLat O (incl i) s z)).trans (p₀ s z)
    change post O (src a).suspend p (suspendClass O L (src a) (cone i)
      (post O (src a) (incl i) x)) = _
    erw [susp_nat O L H,H.composition,eq,← H.composition,H.identity]
  · intro x
    have eq : mulMap t (O.liftMap (boundary i) 1) = mulMap (boundary j) p := by
      apply FibreStableCone.extLat
      intro s
      apply cone_ind
      · intro z
        refine (congrArg t.map (upLat O (boundary i) s ((incl i).map z))).trans ?_
        exact ((congrArg t.map (la (D := (stage v.U b).suspend) s .unit)).trans
          (t.based .unit)).trans (congrArg (boundary j).map (p₀ s z).symm)
      · intro u z
        exact (congrArg t.map (upLat O (boundary i) s (cyl i (u,z)))).trans
          ((et s u z).trans (congrArg (boundary j).map (p₁ s u z).symm))
    change post O (src a).suspend t (suspendClass O L (src a) (stage v.U b).suspend
      (post O (src a) (boundary i) x)) = _
    erw [susp_nat O L H,H.composition,eq,← H.composition]
    rfl

variable {v w : Arrow.{u}} {a b c d r s z : ℕ}
include H in
lemma route (v : Arrow.{u}) (a b n : ℕ) :
    ∃ p : Change O v a b (a+n) (b+n), Route O L v a b p := by
  induction n with
  | zero => exact ⟨_,.start⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨e⟩ := one O L H v (a+n) (b+n)
    exact ⟨_,.next h e⟩

include H in
lemma reach (v : Arrow.{u}) (a b z r : ℕ) (hr : b ≤ r) (e : a+r = z+b) :
    ∃ p : Change O v a b z r, Route O L v a b p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show z = a+n by omega]
  exact route O L H v a b n

include H in
lemma conjugate (p : Change O v a b z r) (t : Change O w c d z s)
    (i : Face O v w r s) : ∃ u, Realizes p t u i := by
  let l := t.left.symm.toAddMonoidHom.comp ((act O (src z) i.l).comp p.left.toAddMonoidHom)
  let g := t.right.symm.toAddMonoidHom.comp ((act O (src z) i.g).comp p.right.toAddMonoidHom)
  let m := t.middle.symm.toAddMonoidHom.comp ((act O (src z) i.m).comp p.middle.toAddMonoidHom)
  let k := t.last.symm.toAddMonoidHom.comp ((act O (src z) (O.liftMap i.l 1)).comp p.last.toAddMonoidHom)
  have el (x) : t.left (l x) = post O (src z) i.l (p.left x) := t.left.apply_symm_apply _
  have eg (x) : t.right (g x) = post O (src z) i.g (p.right x) := t.right.apply_symm_apply _
  have em (x) : t.middle (m x) = post O (src z) i.m (p.middle x) := t.middle.apply_symm_apply _
  have ek (x) : t.last (k x) = post O (src z) (O.liftMap i.l 1) (p.last x) := t.last.apply_symm_apply _
  refine ⟨⟨l,g,m,k,?_,?_,?_⟩,el,eg,em,ek⟩
  · intro x
    apply t.right.injective
    rw [eg,t.i,el,p.i]
    unfold induced
    erw [H.composition,H.composition,show mulMap i.g (O.liftMap v.v r) =
      mulMap (O.liftMap w.v s) i.l from extMap i.comm]
  · intro x
    apply t.middle.injective
    rw [em,t.j,eg,p.j]
    unfold quotient
    erw [H.composition,H.composition,show mulMap i.m (incl (O.liftMap v.v r)) =
      mulMap (incl (O.liftMap w.v s)) i.g from extMap i.base]
  · intro x
    apply t.last.injective
    rw [ek,t.k,em,p.k]
    have e : mulMap (boundary (O.liftMap w.v s)) i.m =
        mulMap (O.liftMap i.l 1) (boundary (O.liftMap v.v r)) := by
      apply extMap
      apply cone_ind
      · intro y
        exact (congrArg (boundary _).map (i.base y)).trans ((O.liftMap i.l 1).based .unit).symm
      · intro u y
        exact (congrArg (boundary _).map (i.side u y)).trans (upLat O i.l u y).symm
    unfold delta
    erw [H.composition,H.composition,e]
    rfl

variable {O}
lemma unique {p : Change O v a b z r} {t : Change O w c d z s}
    {u u' : Morph O v w a b c d} {i i' : Face O v w r s}
    (e : Realizes p t u i) (e' : Realizes p t u' i')
    (l : Track i.l i'.l) (g : Track i.g i'.g) (m : Track i.m i'.m) : u = u' := by
  have hl : u.left = u'.left := AddMonoidHom.ext fun x => t.left.injective
    ((e.1 x).trans ((post_track O _ l _).trans (e'.1 x).symm))
  have hg : u.right = u'.right := AddMonoidHom.ext fun x => t.right.injective
    ((e.2.1 x).trans ((post_track O _ g _).trans (e'.2.1 x).symm))
  have hm : u.middle = u'.middle := AddMonoidHom.ext fun x => t.middle.injective
    ((e.2.2.1 x).trans ((post_track O _ m _).trans (e'.2.2.1 x).symm))
  have hk : u.last = u'.last := AddMonoidHom.ext fun x => t.last.injective
    ((e.2.2.2 x).trans ((post_track O _ (upTrack O l 1) _).trans (e'.2.2.2 x).symm))
  cases u; cases u'
  dsimp only at hl hg hm hk
  congr

lemma constant {f : Maps U V} : Track f f :=
  ⟨⟨fun z => f.map z.2,f.map.continuous.comp continuous_snd⟩,fun _ => rfl,fun _ => rfl,
    fun _ => f.over,fun _ => f.based,fun _ _ e => e.elim⟩

variable (O)
include H in
lemma next {p : Change O v a b z r} {t : Change O w c d z s}
    {u : Morph O v w a b c d} {i : Face O v w r s}
    (e : Realizes p t u i) (P : One O L v z r) (T : One O L w z s)
    (j : Face O v w (r+1) (s+1)) (l : Raises i.l j.l) (g : Raises i.g j.g) :
    Realizes (p.trans P.change) (t.trans T.change) u j := by
  have el : O.liftMap i.l 1 = j.l := FibreStableCone.extLat fun x y =>
    (upLat O _ x y).trans (l x y).symm
  have eg : O.liftMap i.g 1 = j.g := FibreStableCone.extLat fun x y =>
    (upLat O _ x y).trans (g x y).symm
  have em : mulMap T.coneMap (O.liftMap i.m 1) = mulMap j.m P.coneMap := by
    apply FibreStableCone.extLat
    intro x
    apply cone_ind
    · intro y
      refine (congrArg T.coneMap.map (upLat O i.m x _)).trans ?_
      unfold lat
      change _ = j.m.map (P.coneMap.map _)
      erw [i.base,T.base,P.base,j.base,g]
    · intro y z'
      refine (congrArg T.coneMap.map (upLat O i.m x _)).trans ?_
      unfold lat
      change _ = j.m.map (P.coneMap.map _)
      erw [i.side,T.side,P.side,j.side,l]
  have ek : mulMap T.twist (O.liftMap (O.liftMap i.l 1) 1) =
      mulMap (O.liftMap j.l 1) P.twist := by
    rw [el]
    apply FibreStableCone.extLat
    intro x
    apply lat_ind
    · intro y
      have hx := la (D := (stage v.U r).suspend) x y
      unfold lat at hx
      erw [hx]
      exact ((mulMap T.twist (O.liftMap j.l 1)).based y).trans
        ((mulMap (O.liftMap j.l 1) P.twist).based y).symm
    · intro y z'
      refine (congrArg T.twist.map (upLat O j.l x _)).trans ?_
      refine Eq.trans ?_ (congrArg (O.liftMap j.l 1).map (P.swap x y z').symm)
      refine Eq.trans ?_ (upLat O j.l y _).symm
      unfold lat
      erw [l,l,T.swap]
      rfl
  unfold Realizes
  simp only [Change.trans,AddEquiv.trans_apply,P.left,P.right,T.left,T.right,
    P.middle,T.middle,P.last,T.last,e.1,e.2.1,e.2.2.1,e.2.2.2]
  refine ⟨?_,?_,?_,?_⟩
  · intro x; rw [susp_nat O L H,el]; rfl
  · intro x; rw [susp_nat O L H,eg]; rfl
  · intro x
    erw [susp_nat O L H,H.composition,em,← H.composition]
    rfl
  · intro x
    erw [susp_nat O L H,H.composition,ek,← H.composition]
    rfl

lemma coneTrack {i i' : Face O v w r s}
    (l : C(I × (stage v.U r).total,(stage w.U s).total))
    (g : C(I × (stage v.V r).total,(stage w.V s).total))
    (l₀ : ∀ x, l (0,x) = i.l.map x) (l₁ : ∀ x, l (1,x) = i'.l.map x)
    (g₀ : ∀ x, g (0,x) = i.g.map x) (g₁ : ∀ x, g (1,x) = i'.g.map x)
    (lb : ∀ t x, l (t,(stage v.U r).sec x) = (stage w.U s).sec x)
    (gb : ∀ t x, g (t,(stage v.V r).sec x) = (stage w.V s).sec x)
    (e : ∀ t x, g (t,(O.liftMap v.v r).map x) = (O.liftMap w.v s).map (l (t,x))) :
    Track i.m i'.m := by
  let u := O.liftMap v.v r
  let y := O.liftMap w.v s
  let a := (incl y).map.comp g
  let b : C(I × I × (stage v.U r).total,(cone y).total) :=
    ⟨fun x => cyl y (x.2.1,l (x.1,x.2.2)), (cyl y).continuous.comp
      (continuous_snd.fst.prodMk (l.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let K := descend (r := FibreCone.Rel u) (sumMap a b) (by
    intro t _ _ h
    cases h with
    | bottom x => exact (cBot y _).trans (congrArg (incl y).map (e t x).symm)
    | top x => exact (cTop y _).trans (congrArg (incl y).map (gb t .unit)).symm
    | axis s x =>
      exact ((congrArg (fun z => cyl y (s,z)) (lb t x)).trans (cAxis y s x)).trans
        (congrArg (incl y).map (gb t x)).symm)
  refine ⟨K,?_,?_,fun _ _ => rfl,fun t x => congrArg (incl y).map (gb t x),fun _ _ h => h.elim⟩
  · exact cone_ind u (fun x => (congrArg (incl y).map (g₀ x)).trans (i.base x).symm)
      (fun t x => (congrArg (fun z => cyl y (t,z)) (l₀ x)).trans (i.side t x).symm)
  · exact cone_ind u (fun x => (congrArg (incl y).map (g₁ x)).trans (i'.base x).symm)
      (fun t x => (congrArg (fun z => cyl y (t,z)) (l₁ x)).trans (i'.side t x).symm)

open StablePair
variable {X Y : TopCat.{u}} (D : Sectioned X) (q : C(Y,X)) (Q : Outputs O q)
  {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (h : A ⊆ B)
abbrev inputObj (D : Sectioned X) (A : Set X) := FilteredPairing.R (restrict D A)
abbrev RepMap (D : Sectioned X) (q : C(Y,X)) (r s : ℕ) :=
  Maps (stage D r) (stage (fibreCone q) s)

include ha in
lemma valueExists (F : RepMap D q r s) :
    ∃ g : Maps (stage (inputObj D A) r) (outputStage q s A),
      ∀ w u, g.map (atWord (inputObj D A) r w (input D A u)) =
        (Q.out s).val A (F.map (atWord D r w u.val)) := by
  let k : C(part (stage D r) A,(outputStage q s A).total) :=
    ⟨fun z => (Q.out s).val A (F.map z.val),
      ((Q.out s).cont A ha).comp_continuous (F.map.continuous.comp continuous_subtype_val)
        (fun z => by change (stage (fibreCone q) s).proj (F.map z.val) ∈ A
                     rw [F.over]; exact z.property)⟩
  obtain ⟨g,b,e⟩ := extendWord D A r ((outputStage q s A).sec .unit) k (fun x =>
    (congrArg ((Q.out s).val A) (F.based x.val)).trans ((Q.out s).axis A _))
  exact ⟨⟨g,fun _ => rfl,fun _ => b,fun _ a => a.elim⟩,e⟩

def valMap (F : RepMap D q r s) := (valueExists O D q Q ha F).choose

lemma valEq (F : RepMap D q r s) (w u) :
    (valMap O D q Q ha F).map (atWord (inputObj D A) r w (input D A u)) =
      (Q.out s).val A (F.map (atWord D r w u.val)) :=
  (valueExists O D q Q ha F).choose_spec w u

lemma valComm (F : RepMap D q r s) (z) :
    (valMap O D q Q hb F).map ((O.liftMap (subspace D h) r).map z) =
      (outputMap O q s h).map ((valMap O D q Q ha F).map z) := by
  revert z
  refine generators D A r ?_ ?_
  · erw [MapRel.based,MapRel.based,MapRel.based,MapRel.based]
  · intro w u
    erw [liftWord,valEq O D q Q ha]
    let y : part D B := ⟨u.val,h u.property⟩
    exact (valEq O D q Q hb F w y).trans ((Q.out s).natural h _ (by
      rw [F.over,word_proj]; exact u.property)).symm

def face (F : RepMap D q r s) : Face O (origin D h) (dest q h) r s := by
  let l := valMap O D q Q ha F
  let g := valMap O D q Q hb F
  let v := O.liftMap (subspace D h) r
  let w := outputMap O q s h
  let k : C(I × (stage (inputObj D A) r).total,(cone w).total) :=
    ⟨fun z => cyl w (z.1,l.map z.2),
      (cyl w).continuous.comp (continuous_fst.prodMk (l.map.continuous.comp continuous_snd))⟩
  let m := fromCone v (mulMap (incl w) g) k
    (fun z => (cBot w _).trans (congrArg (incl w).map (valComm O D q Q ha hb h F z).symm))
    (fun z => cTop w (l.map z))
    (fun t x => by
      change cyl w (t,l.map ((stage (inputObj D A) r).sec x)) = _
      rw [l.based]
      exact cAxis _ _ _) (fun _ _ => rfl)
  exact ⟨l,g,m,valComm O D q Q ha hb h F,fun _ => rfl,fun _ _ => rfl⟩

lemma valRaise (F : RepMap D q r s) (G : RepMap D q (r+1) (s+1)) (e : Raises F G) :
    Raises (valMap O D q Q ha F) (valMap O D q Q ha G) := by
  intro t
  refine generators D A r ?_ ?_
  · erw [show (stage (inputObj D A) r).latitude (t,(stage (inputObj D A) r).sec .unit) = _
      from la (D := stage (inputObj D A) r) t .unit,MapRel.based,MapRel.based]
    exact (la (D := outputStage q s A) t .unit).symm
  · intro w z
    exact (valEq O D q Q ha G (t,w) z).trans
      ((congrArg ((Q.out (s+1)).val A) (e t _)).trans
        ((Q.lat s A t _).trans (congrArg (lat (outputStage q s A) t)
          (valEq O D q Q ha F w z).symm)))

structure FamilyMap (D E : Sectioned X) where
  f : I → Maps D E
  cont : Continuous fun z : I × D.total => (f z.1).map z.2

def valFamily (K : FamilyMap (stage D r) (stage (fibreCone q) s)) :
    FamilyMap (stage (inputObj D A) r) (outputStage q s A) := by
  refine ⟨fun t => valMap O D q Q ha (K.f t),?_⟩
  let k : C(part (stage D r) A × I,(outputStage q s A).total) :=
    ⟨fun z => (Q.out s).val A ((K.f z.2).map z.1.val),
      ((Q.out s).cont A ha).comp_continuous
        (K.cont.comp (continuous_snd.prodMk continuous_fst.subtype_val))
        (fun z => by change (stage (fibreCone q) s).proj ((K.f z.2).map z.1.val) ∈ A
                     rw [MapRel.over]; exact z.1.property)⟩
  obtain ⟨g,b,e⟩ := extendWord D A r (ContinuousMap.const I ((outputStage q s A).sec .unit))
    k.curry (fun x => ContinuousMap.ext fun t =>
      (congrArg ((Q.out s).val A) ((K.f t).based x.val)).trans ((Q.out s).axis A _))
  refine (continuous_eval.comp ((g.continuous.comp continuous_snd).prodMk continuous_fst)).congr ?_
  rintro ⟨t,z⟩
  change g z t = (valMap O D q Q ha (K.f t)).map z
  refine generators D A r (p := fun z => g z t = (valMap O D q Q ha (K.f t)).map z) ?_ ?_ z
  · rw [b,MapRel.based]; rfl
  · intro w u
    exact (congrArg (fun a : C(I,(outputStage q s A).total) => a t) (e w u)).trans
      (valEq O D q Q ha (K.f t) w u).symm

lemma faceTrack {F G : RepMap D q r s} (e : Track F G) :
    let i := face O D q Q ha hb h F
    let j := face O D q Q ha hb h G
    Track i.l j.l ∧ Track i.g j.g ∧ Track i.m j.m := by
  obtain ⟨k,a,b,c,d,_⟩ := e
  let K : FamilyMap (stage D r) (stage (fibreCone q) s) :=
    ⟨fun t => ⟨⟨fun z => k (t,z),k.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      c t,d t,fun _ e => e.elim⟩,k.continuous⟩
  have f : F = K.f 0 := extMap fun x => (a x).symm
  have g : G = K.f 1 := extMap fun x => (b x).symm
  rw [f,g]
  let l := valFamily O D q Q ha K
  let m := valFamily O D q Q hb K
  let u : C(I × (stage (inputObj D A) r).total,(outputStage q s A).total) :=
    ⟨_,l.cont⟩
  let v : C(I × (stage (inputObj D B) r).total,(outputStage q s B).total) :=
    ⟨_,m.cont⟩
  exact ⟨⟨u,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun t => (l.f t).based,fun _ _ a => a.elim⟩,
    ⟨v,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun t => (m.f t).based,fun _ _ a => a.elim⟩,
    coneTrack O u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun t => (l.f t).based) (fun t => (m.f t).based) (fun t => valComm O D q Q ha hb h (K.f t))⟩

section
variable {D₀ E₀ : Sectioned X} {α : Type*}
local notation "R₀" => fun n => Maps (stage D₀ n) (stage E₀ n)
include O in
lemma extendLate (N : ℕ) (g : ∀ n, N ≤ n → (R₀) n → α)
    (ht : ∀ n hn f f', Track f f' → g n hn f = g n hn f')
    (hs : ∀ n hn f f', Raises f f' → g n hn f = g (n+1) (Nat.le_succ_of_le hn) f') :
    ∃ G : Stable D₀ E₀ ∅ → α, ∀ n hn f, G (cls (D := D₀) (E := E₀) n f) = g n hn f := by
  induction N with
  | zero =>
    refine ⟨Quot.lift (fun p => g p.1 (Nat.zero_le _) p.2) ?_,fun _ _ _ => rfl⟩
    intro p p' e
    cases e with
    | track t => exact ht _ _ _ _ t
    | raise t => exact hs _ _ _ _ t
  | succ N ih =>
    let k (n) (h : N ≤ n) (f : (R₀) n) :=
      if e : N+1 ≤ n then g n e f else g (n+1) (Nat.succ_le_succ h) (O.liftMap f 1)
    have kt : ∀ n hn f f', Track f f' → k n hn f = k n hn f' := by
      intro n hn f f' t
      unfold k
      split
      · exact ht _ _ _ _ t
      · exact ht _ _ _ _ (upTrack O t 1)
    have ks : ∀ n hn f f', Raises f f' → k n hn f = k (n+1) (Nat.le_succ_of_le hn) f' := by
      intro n hn f f' t
      unfold k
      rw [dite_eq_left (Nat.succ_le_succ hn)]
      split
      · exact hs _ _ _ _ t
      · have e : O.liftMap f 1 = f' := FibreStableCone.extLat fun x y =>
          (upLat O f x y).trans (t x y).symm
        rw [e]
    obtain ⟨G,e⟩ := ih k kt ks
    refine ⟨G,fun n hn f => (e n (by omega) f).trans ?_⟩
    exact dite_eq_left hn

include O in
lemma descendLate (N : ℕ) (g : ∀ n : ℕ, (R₀) (N+n) → α)
    (ht : ∀ n f f', Track f f' → g n f = g n f')
    (hs : ∀ n f f', Raises f f' → g n f = g (n+1) f') :
    ∃ G : Stable D₀ E₀ ∅ → α, ∀ n f, G (cls (D := D₀) (E := E₀) (N+n) f) = g n f := by
  have ex (m : ℕ) (h : N ≤ m) : ∃ k : (R₀) m → α,
      ∀ n (e : N+n = m), k = e ▸ g n := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨g n,?_⟩
    intro i e
    obtain rfl := Nat.add_left_cancel e
    rfl
  choose k hk using ex
  have e (n) (h : N ≤ N+n) : k (N+n) h = g n := hk _ h n rfl
  have kt : ∀ n hn f f', Track f f' → k n hn f = k n hn f' := by
    intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [e]
    exact ht m
  have ks : ∀ n hn f f', Raises f f' → k n hn f = k (n+1) (Nat.le_succ_of_le hn) f' := by
    intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    erw [e,e (m+1)]
    exact hs m
  obtain ⟨G,Hg⟩ := extendLate O N k kt ks
  exact ⟨G,fun n f => (Hg _ (Nat.le_add_right N n) f).trans (congrFun (e n _) f)⟩
end

lemma renTrack {D E D' E' : Sectioned X} (e : D = D') (t : E = E')
    {f g : Maps D E} (h : Track f g) : Track (renameMap e t f) (renameMap e t g) := by
  subst D' E'
  exact h

lemma renRaise {D E D' E' : Sectioned X} (e : D = D') (t : E = E')
    {f : Maps D E} {g : Maps D.suspend E.suspend} (h : Raises f g) :
    Raises (renameMap e t f)
      (renameMap (congrArg Sectioned.suspend e) (congrArg Sectioned.suspend t) g) := by
  subst D' E'
  exact h

include H in
def sequence (v : Arrow.{u}) (a b z r N : ℕ) (p : Change O v a b z (r+N)) :
    ∀ n, Change O v a b (z+n) (r+(N+n))
  | 0 => p
  | n+1 => (sequence v a b z r N p n).trans (Classical.choice
      (one O L H v (z+n) (r+(N+n)))).change

include H in
lemma along (v : Arrow.{u}) (a b z r N : ℕ) (p : Change O v a b z (r+N))
    (hp : Route O L v a b p) (n : ℕ) :
    Route O L v a b (sequence O L H v a b z r N p n) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact .next ih (Classical.choice (one O L H _ _ _))

end Descent
open Descent FibreStableCone FilteredPairing.Transport in
theorem normalizedAction : FilteredPairing.Transport.normalizedAction.{u} := by
  intro O L H X V D q Q A B ha hb h r s a b c d _ N z hr hs ea ec
  let v := origin D h
  let w := dest q h
  obtain ⟨p,hp⟩ := reach O L H v a b z (r+N) hr ea
  obtain ⟨t,ht⟩ := reach O L H w c d z (s+N) hs ec
  let P := Descent.sequence O L H v a b z r N p
  let T := Descent.sequence O L H w c d z s N t
  let U := stage D r
  let W := stage (fibreCone q) s
  let flat (n : ℕ) (f : Maps (stage U (N+n)) (stage W (N+n))) :=
    renameMap (flatten D r (N+n)) (flatten (fibreCone q) s (N+n)) f
  let J (n : ℕ) (f : Maps (stage U (N+n)) (stage W (N+n))) :=
    face O D q Q ha hb h (flat n f)
  have ex (n : ℕ) (f : Maps (stage U (N+n)) (stage W (N+n))) :
      ∃ u, Realizes (P n) (T n) u (J n f) := conjugate O L H _ _ _
  choose g e using ex
  have tr (n) (f f' : Maps (stage U (N+n)) (stage W (N+n))) (k : Track f f') :
      g n f = g n f' := by
    have a : Track (flat n f) (flat n f') := renTrack _ _ k
    obtain ⟨l,m,o⟩ := faceTrack O D q Q ha hb h a
    exact Descent.unique (e n f) (e n f') l m o
  have up (n) (f : Maps (stage U (N+n)) (stage W (N+n)))
      (f' : Maps (stage U (N+(n+1))) (stage W (N+(n+1)))) (k : Raises f f') :
      g n f = g (n+1) f' := by
    have a' : Raises (flat n f) (flat (n+1) f') :=
      renRaise (flatten D r (N+n)) (flatten (fibreCone q) s (N+n)) k
    have j : Realizes (P (n+1)) (T (n+1)) (g n f) (J (n+1) f') :=
      Descent.next O L H (e n f) (Classical.choice (one O L H v (z+n) (r+(N+n))))
        (Classical.choice (one O L H w (z+n) (s+(N+n)))) (J (n+1) f')
        (valRaise O D q Q ha _ _ a') (valRaise O D q Q hb _ _ a')
    exact Descent.unique j (e (n+1) f') constant constant constant
  obtain ⟨G,eq⟩ := descendLate (D₀ := U) (E₀ := W) O N g tr up
  refine ⟨G,fun n => ⟨P n,T n,along O L H v a b z r N p hp n,
    along O L H w c d z s N t ht n,?_⟩⟩
  intro f
  refine ⟨J n f,valEq O D q Q ha (flat n f),valEq O D q Q hb (flat n f),?_⟩
  rw [eq]
  exact e n f


/-- Precompose with this strict square to take the Thom input in the
tower's pullback model at any fixed parameter, in particular the
non-base point of the zero-sphere. -/
def insertParameter {X : TopCat.{u}} (D : Sectioned X) (B : BasedSpace.{u}) (b : B) :
    Maps D (tensor D B) where
  map := ⟨fun z => pair D B (b,z), (pair D B).continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  «over» _ := rfl
  based x := Quot.sound (.sec b x)
  vanishes _ e := e.elim

def thomInput {X U : TopCat.{u}} (p : C(U,X)) (B : BasedSpace.{u}) (b : B) (A : Set X) :=
  FibreStableCone.comp (reduce (restrictMap (insertParameter (fibreCone p) B b) A))
    (ptMap (Restriction.into p A))

theorem inputCompatibility (O : Operations.{u}) (L : Cancellation O)
    (H : FibreStableCone.StableConeLaws O L) {X U : TopCat.{u}} (p : C(U,X))
    (B : BasedSpace.{u}) (b : B) {A C : Set X} (h : A ⊆ C)
    (a r c d : ℕ) (e : Step a r c d) :
    Nonempty (FilteredPairing.Thom.Action O L (sub p h) (subspace (tensor (fibreCone p) B) h)
      (thomInput p B b A) (thomInput p B b C) a r c d e) := by
  apply Thom.compatibility O L H
  intro z
  induction z using TOP05.Cofiber.coneInd (plusMap (partProjection p A)) with
  | l x => cases x <;> rfl
  | r t z =>
    cases z with
    | inl => rfl
    | inr => rfl

open FibreStableCone Relative P202.Cellular in
theorem sectionAction (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (H : StableConeLaws O L) {X U V : TopCat.{u}} [CWStructure X]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (B : BasedSpace.{u})
    (S : SectionTower O P L p q k l B)
    (j : Maps (paths (fibreCone q)) (fibreCone q)) (Y : Outputs O q)
    {A C : Set X} (ha : IsClosed A) (hc : IsClosed C) (h : A ⊆ C) (u v n : ℤ) :
    let D := tensor (fibreCone p) B
    let r := l + (v-u).toNat
    let s := k + (-(v-u)).toNat
    let a := FibreThomTower.pos k n
    let b := FibreThomTower.neg k n
    let c := FibreThomTower.pos l (n-(v-u))
    let d := FibreThomTower.neg l (n-(v-u))
    ∃ ev : (sectionDiagram O P L (source p l B) (target q k)).total (u-v) →
        Morph O (origin D h) (dest q h) a b c d,
      ∀ x (m : ℕ), ∃ (t z : ℕ) (_ : m ≤ t)
        (f : Maps (stage (stage D r) t) (stage (target q s) t))
        (α : Change O (origin D h) a b z (r+t)) (β : Change O (dest q h) c d z (s+t)),
        S.shift u v x = cls (D := stage D r) (E := target q s) t f ∧
        Route O L (origin D h) a b α ∧ Route O L (dest q h) c d β ∧
        let F := renameMap (flatten D r t) (flatten (fibreCone q) s t)
          (FibreStableCone.comp (O.liftMap (O.liftMap j s) t) f)
        ∃ i : Face O (origin D h) (dest q h) (r+t) (s+t),
          (∀ w y, i.l.map (atWord (origin D h).U _ w (input D A y)) =
            (Y.out _).val A (F.map (atWord D _ w y.val))) ∧
          (∀ w y, i.g.map (atWord (origin D h).V _ w (input D C y)) =
            (Y.out _).val C (F.map (atWord D _ w y.val))) ∧
          Realizes α β (ev x) i := by
  intro D r s a b c d
  obtain ⟨e,N,z,_,hr,hs,ea,ec⟩ := heights k l (v-u) n 0
  obtain ⟨g,hg⟩ := normalizedAction O L H D q Y ha hc h r s a b c d e N z hr hs ea ec
  refine ⟨fun x => g (post O (stage D r) (O.liftMap j s) (S.shift u v x)),?_⟩
  intro x m
  obtain ⟨t,ht,f,hf⟩ := late O (stage D r) (target q s) (S.shift u v x) (N+m)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ t by omega)
  obtain ⟨α,β,hα,hβ,hg'⟩ := hg i
  refine ⟨N+i,z+i,by omega,f,α,β,hf,hα,hβ,?_⟩
  dsimp only
  erw [hf,post_cls]
  exact hg' _
end IndexGeometry.TOP08.FibreFilteredPairing
