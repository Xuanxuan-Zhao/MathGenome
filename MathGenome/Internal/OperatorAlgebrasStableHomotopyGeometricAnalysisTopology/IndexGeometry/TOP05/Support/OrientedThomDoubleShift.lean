import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomDoubleShift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result4_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedCapLayers
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.OrientedThomDoubleShift
open OrientedThomRealizationSpec Cohomology
open OrientedThomDoubleShiftSpec (atLevel)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open JointGeometry.Telescope.Specs hiding Presentation
open OrientedCapLayersSpec
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec
open private forwardShift_isCGWH from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def start {X Y : BasedSpace.{0}} (e : Y = X) : BasedMap X Y :=
  e.symm ▸ BasedMap.id X

lemma start_eval (n : ℕ) (E : U) {X : BasedSpace.{0}} (h : IsCGWH X)
    (a : BasedMap X (E.obj.stage n)) (x : X) :
    (freeExtension n E h a).hom.level n (start (freeAt_stage X h n) x) = a x := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih => exact ih ⟨forwardShift E.obj,forwardShift_isCGWH _ E.property⟩ a

lemma freeSpectrum_ext {X : BasedSpace.{0}} (h : IsCGWH X) (n : ℕ)
    {Y : Spectrum.{0}} (f g : SpectrumMap (freeAt X h n).obj Y)
    (e : ∀ x, f.level n (start (freeAt_stage X h n) x) =
      g.level n (start (freeAt_stage X h n) x)) : f = g := by
  induction n generalizing Y with
  | zero =>
    apply SpectrumMap.ext
    intro k
    induction k with
    | zero => exact e
    | succ k ih =>
      intro x
      change suspension ((freeAt X h 0).obj.stage k) at x
      obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep x
      exact (f.commute k t x).trans ((congrArg (fun z =>
        Y.structureMap k (suspMk (Y.stage k) t z)) (ih x)).trans (g.commute k t x).symm)
  | succ n ih =>
    let drop (u : SpectrumMap (freeAt X h (n+1)).obj Y) :
        SpectrumMap (freeAt X h n).obj (forwardShift Y) :=
      ⟨fun k => u.level (k+1),fun k => u.commute (k+1)⟩
    have d := ih (drop f) (drop g) e
    apply SpectrumMap.ext
    rintro (_|k) x
    · change (PUnit : Type) at x
      cases x
      exact (f.level 0).point_eq.trans (g.level 0).point_eq.symm
    · exact congrArg (fun u : SpectrumMap (freeAt X h n).obj (forwardShift Y) =>
        u.level k x) d
section Shift
variable {X Y : BasedSpace.{0}}

def lower (n : ℕ) (h : IsCGWH X) :
    freeAt (suspension X) (suspension_isCGWH _ h) (n+1) ⟶ freeAt X h n :=
  freeExtension (n+1) _ _ (start (freeAt_stage_succ X h n))

lemma cast_start {Z : BasedSpace.{0}} (e : Z = Y) (f : BasedMap X Y) :
    cast (congrArg (BasedMap X) e.symm) f = (start e).comp f := by cases e; rfl

lemma lower_iso (t : Expected.tailStable.{0}) (n : ℕ) (h : IsCGWH X) :
    IsIso (L.map (lower n h)) := by
  suffices ∀ (Y : BasedSpace.{0}) (g : IsCGWH Y), IsIso (L.map (lower n g)) by
    exact this X h
  intro Y g
  have aux (E : U) (e : E.obj.stage n = Y) : IsIso (L.map (lower n g)) := by
    subst Y
    have a : lower n g = tailInclusion E n := by
      unfold lower tailInclusion approximation
      congr 1
      rw [cast_start (freeAt_stage_succ _ _ _)]; rfl
    rw [a]
    exact convenientStableEquivalence.Q_inverts _ (t E n)
  exact aux (freeAt Y g n) (freeAt_stage _ _ _)

lemma start_susp (n : ℕ) (h : IsCGWH X) (s : Set.Icc (0:ℝ) 1) (x : X) :
    start (freeAt_stage_succ X h n) (suspMk X s x) =
    (freeAt X h n).obj.structureMap n (suspMk _ s (start (freeAt_stage X h n) x)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def liftFree (n : ℕ) (h : IsCGWH X) (g : IsCGWH Y) (a : BasedMap X Y) :
    freeAt X h n ⟶ freeAt Y g n :=
  freeExtension n _ _ ((start (freeAt_stage Y g n)).comp a)

lemma lift_eval (n : ℕ) (h : IsCGWH X) (g : IsCGWH Y) (a : BasedMap X Y) (x : X) :
    (liftFree n h g a).hom.level n (start (freeAt_stage X h n) x) =
      start (freeAt_stage Y g n) (a x) := start_eval _ _ _ _ _

lemma lower_nat (n : ℕ) (h : IsCGWH X) (g : IsCGWH Y) (a : BasedMap X Y) :
    lower n h ≫ liftFree n h g a =
      liftFree (n+1) _ _ (suspMap a) ≫ lower n g := by
  apply ObjectProperty.hom_ext
  apply freeSpectrum_ext _ (n+1)
  intro z
  obtain ⟨⟨s,x⟩,rfl⟩ := Quot.exists_rep z
  change (liftFree n h g a).hom.level (n+1)
    ((lower n h).hom.level (n+1) _) = (lower n g).hom.level (n+1)
      ((liftFree (n+1) _ _ (suspMap a)).hom.level (n+1) _)
  erw [lift_eval,suspMap_mk]
  unfold lower
  erw [start_eval,start_eval,start_susp,start_susp,SpectrumMap.commute,lift_eval]
end Shift

section Models
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} {S : StageSystem T}

section Compare
open ThomLevels
variable {X Y : BasedSpace.{0}} {n : ℕ}
local notation "Fr" => OrientedBasisSpec.Free

/-- The sequential free extension followed by the restriction comparison. -/
def bridge (B : Presentation) (h : IsCGWH X) (A : CofibrantObject C)
    (a : BasedMap X (A.obj.val.level n)) :
    L.obj (freeAt X h n) ⟶ B.res.functor.obj (D.obj A) :=
  L.map (freeExtension n (restrict A.obj) h a) ≫ (B.iso.app A.obj).inv

lemma bridge_nat (B : Presentation) (h : IsCGWH X) (k : IsCGWH Y)
    (A Z : CofibrantObject C) (a : BasedMap X (A.obj.val.level n))
    (z : BasedMap Y (Z.obj.val.level n)) (g : BasedMap X Y) (f : A ⟶ Z)
    (hf : ∀ x, atLevel f n (a x) = z (g x)) :
    bridge B h A a ≫ B.res.functor.map (D.map f) =
      L.map (liftFree n h k g) ≫ bridge B k Z z := by
  have e : freeExtension n (restrict A.obj) h a ≫ restriction.map f.hom =
      liftFree n h k g ≫ freeExtension n (restrict Z.obj) k z := by
    apply ObjectProperty.hom_ext
    apply freeSpectrum_ext h n
    intro x
    exact (congrArg (atLevel f n) (start_eval n (restrict A.obj) h a x)).trans
      ((hf x).trans ((start_eval n (restrict Z.obj) k z (g x)).symm.trans
        (congrArg ((freeExtension n (restrict Z.obj) k z).hom.level n)
          (lift_eval n h k g x).symm)))
  unfold bridge
  rw [Category.assoc]
  erw [← B.iso.inv.naturality f.hom]
  change L.map _ ≫ L.map _ ≫ _ = _
  rw [← Category.assoc,← L.map_comp,e,L.map_comp,Category.assoc]
  rfl

lemma generator_factor {E : U} (g : Generator E n) :
    freeExtension n (restrict g.F.obj) (E.property n) (genMap g) =
      freeExtension n g.P (E.property n) g.gen ≫ g.compare := by
  apply ObjectProperty.hom_ext
  apply freeSpectrum_ext (E.property n) n
  intro x
  exact (start_eval n (restrict g.F.obj) _ (genMap g) x).trans
    (congrArg (g.compare.hom.level n) (start_eval n g.P _ g.gen x).symm)

lemma generator_iso (B : Presentation) {E : U} (g : Generator E n) :
    IsIso (bridge B (E.property n) g.F (genMap g)) := by
  let f := freeExtension n g.P (E.property _) g.gen
  obtain ⟨u,hu,_⟩ := g.universal (approximation E n)
    (start (freeAt_stage _ (E.property n) n))
  have : IsIso f := by
    refine ⟨u,?_,(g.universal g.P g.gen).unique ?_ (fun _ => rfl)⟩
    · apply ObjectProperty.hom_ext
      apply freeSpectrum_ext (E.property _) n
      intro x
      exact (congrArg (u.hom.level n) (start_eval _ g.P _ g.gen x)).trans (hu x)
    · intro x
      exact (congrArg (f.hom.level n) (hu x)).trans (start_eval _ g.P _ g.gen x)
  have : IsIso (L.map g.compare) := convenientStableEquivalence.Q_inverts _ g.weak
  unfold bridge
  rw [generator_factor,L.map_comp]
  infer_instance

lemma bridge_iso (B : Presentation) (K : CW.{0}) (P : Fr n K.val) :
    IsIso (bridge B K.property.1 P.F P.gen) := by
  obtain ⟨w,c,z,hz⟩ := K.property.2.some
  let F : U := ⟨⟨fun _ => K.val,fun _ => ⟨ContinuousMap.const _ K.val.point,rfl⟩⟩,
    fun _ => K.property.1⟩
  have hv : HasVertex K.val := by
    refine ⟨w,c,Set.range_eq_singleton (fun y => ?_)⟩
    rwa [Subsingleton.elim y z]
  obtain ⟨g⟩ := generatorExists (E := F) (n := n) hv B.cof
  obtain ⟨u,hu,_⟩ := g.orthFree P.F.obj P.gen
  obtain ⟨v,hv',_⟩ := P.universal g.F.obj (genMap g)
  let b : g.F ⟶ P.F := ObjectProperty.homMk u
  have : IsIso b := by
    refine ⟨ObjectProperty.homMk v, ?_, ?_⟩
    · apply ObjectProperty.hom_ext
      apply (g.orthFree g.F.obj (genMap g)).unique _ (fun _ => rfl)
      intro x
      exact (congrArg ((show Map _ _ from v).level n) (hu x)).trans (hv' x)
    · apply ObjectProperty.hom_ext
      apply (P.universal P.F.obj P.gen).unique _ (fun _ => rfl)
      intro x
      exact (congrArg ((show Map _ _ from u).level n) (hv' x)).trans (hu x)
  have hid : liftFree n K.property.1 K.property.1 (BasedMap.id K.val) = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    apply freeSpectrum_ext K.property.1 n
    exact lift_eval n _ _ _
  have e := bridge_nat B K.property.1 K.property.1 g.F P.F (genMap g) P.gen
    (BasedMap.id K.val) b hu
  rw [hid,L.map_id,Category.id_comp] at e
  have := generator_iso B g
  rw [← e]
  infer_instance
end Compare

section Steps
variable {X Y : BasedSpace.{0}} {n m : ℕ}

lemma lift_comp {Z : BasedSpace.{0}} (n : ℕ) (h : IsCGWH X) (k : IsCGWH Y)
    (l : IsCGWH Z) (a : BasedMap X Y) (b : BasedMap Y Z) :
    liftFree n h k a ≫ liftFree n k l b = liftFree n h l (b.comp a) := by
  apply ObjectProperty.hom_ext
  apply freeSpectrum_ext h n
  intro x
  exact (congrArg ((liftFree n k l b).hom.level n) (lift_eval n h k a x)).trans
    ((lift_eval n k l b (a x)).trans (lift_eval n h l (b.comp a) x).symm)

/-- Precomposing with the tail inclusion removes the inverse in the telescope step. -/
lemma one_step (E : U) (t : Expected.tailStable.{0}) (n : ℕ)
    (h : IsCGWH X) (a : BasedMap X (E.obj.stage n)) :
    L.map (lower n h) ≫ L.map (liftFree n h (E.property n) a) ≫ step E n (t E) =
    L.map (liftFree (n+1) (suspension_isCGWH _ h) (E.property (n+1))
      ((E.obj.structureMap n).comp (suspMap a))) := by
  have inc : tailInclusion E n = lower n (E.property n) := by
    unfold lower tailInclusion approximation
    rw [cast_start (freeAt_stage_succ _ _ _)]
    rfl
  have tr : tailTransition E n = liftFree (n+1) _ _ (E.obj.structureMap n) := by
    unfold tailTransition liftFree approximation
    rw [cast_start (freeAt_stage _ _ _)]
  have : IsIso (L.map (tailInclusion E n)) := convenientStableEquivalence.Q_inverts _ (t E n)
  rw [← Category.assoc,← L.map_comp,lower_nat,← inc,L.map_comp,Category.assoc]
  unfold step
  erw [IsIso.hom_inv_id_assoc,tr,← L.map_comp,lift_comp]

abbrev twice (h : IsCGWH X) := suspension_isCGWH _ (suspension_isCGWH _ h)

def downTwo (e : m = n+2) (h : IsCGWH X) :
    freeAt (suspension (suspension X)) (twice h) m ⟶ freeAt X h n := by
  subst m
  exact lower (n+1) (suspension_isCGWH _ h) ≫ lower n h

lemma down_iso (e : m = n+2) (t : Expected.tailStable.{0}) (h : IsCGWH X) :
    IsIso (L.map (downTwo e h)) := by
  subst m
  have := lower_iso t n h
  have := lower_iso t (n+1) (suspension_isCGWH _ h)
  change IsIso (L.map (lower (n+1) _ ≫ lower n h))
  rw [L.map_comp]
  infer_instance

lemma down_nat (e : m = n+2) (h : IsCGWH X) (k : IsCGWH Y) (a : BasedMap X Y) :
    L.map (downTwo e h) ≫ L.map (liftFree n h k a) =
    L.map (liftFree m (twice h) (twice k) (suspMap (suspMap a))) ≫ L.map (downTwo e k) := by
  subst m
  rw [← L.map_comp,← L.map_comp]
  apply congrArg L.map
  change (lower (n+1) _ ≫ lower n h) ≫ _ = _ ≫ lower (n+1) _ ≫ lower n k
  rw [Category.assoc,lower_nat,← Category.assoc,lower_nat,Category.assoc]

lemma transport_maps {A B C Z : BasedSpace.{0}} (e : A = Y) (u : B = suspension Y)
    (v : C = Z) (a : BasedMap (suspension A) B) (b : BasedMap (suspension B) C)
    (d : BasedMap (suspension (suspension Y)) Z)
    (ha : HEq a (BasedMap.id (suspension Y))) (hb : HEq b d) (g : BasedMap X Y) :
    b.comp (suspMap (a.comp (suspMap ((start e).comp g)))) =
    (start v).comp (d.comp (suspMap (suspMap g))) := by
  subst A B C
  cases eq_of_heq ha
  cases eq_of_heq hb
  rfl

lemma two_steps (E : U) (t : Expected.tailStable.{0}) (e : m = n+2)
    {Z : BasedSpace.{0}} (h : IsCGWH X) (g : BasedMap X Y)
    (d : BasedMap (suspension (suspension Y)) Z)
    (p : E.obj.stage n = Y) (q : E.obj.stage (n+1) = suspension Y) (r : E.obj.stage m = Z)
    (a : HEq (E.obj.structureMap n) (BasedMap.id (suspension Y)))
    (b : HEq (E.obj.structureMap (n+1)) d) :
    L.map (downTwo e h) ≫ L.map (liftFree n h (E.property n) ((start p).comp g)) ≫
      (Functor.ofSequence (fun j => step E j (t E))).map
        (homOfLE (show n ≤ m by omega)) =
    L.map (liftFree m (twice h) (E.property m)
      ((start r).comp (d.comp (suspMap (suspMap g))))) := by
  subst m
  let F := Functor.ofSequence (fun j => step E j (t E))
  have seq : F.map (homOfLE (show n ≤ n+2 by omega)) =
      step E n (t E) ≫ step E (n+1) (t E) := by
    rw [show homOfLE (show n ≤ n+2 by omega) =
      homOfLE (Nat.le_succ n) ≫ homOfLE (Nat.le_succ (n+1)) from Subsingleton.elim _ _,
      F.map_comp]
    unfold F
    rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
  change L.map (lower (n+1) _ ≫ lower n h) ≫ _ ≫ F.map _ = _
  rw [seq,L.map_comp,Category.assoc,← Category.assoc (L.map (liftFree ..)),
    ← Category.assoc (L.map (lower n h)),one_step,one_step,
    transport_maps p q r _ _ d a b g]

lemma stage_nat (W : MU B) (i : ℕ) (h : IsCGWH X) (P : OrientedBasisSpec.Free (2*i) X)
    (g : BasedMap X (W.A.level i)) (f : P.F ⟶ (W.g i).F)
    (hf : ∀ x, atLevel f (2*i) (P.gen x) = point (W.g i)
      (cast (congrArg (fun Y : BasedSpace.{0} => ↥Y) (W.h i).1.symm) (g x))) :
    bridge B h P.F P.gen ≫ B.res.functor.map (D.map f) =
      L.map (liftFree (2*i) h (W.Y.property _) ((start (W.h i).1).comp g)) ≫
        stageComparison W i := by
  have cast_eq_start {A Y : BasedSpace.{0}} (e : A = Y) (x : Y) :
      cast (congrArg (fun Z : BasedSpace.{0} => ↥Z) e.symm) x = start e x := by
    cases e
    rfl
  have eq := bridge_nat B h (W.Y.property (2*i)) P.F (W.g i).F P.gen (genMap (W.g i))
    ((start (W.h i).1).comp g) f (fun x => (hf x).trans
      (congrArg (point (W.g i)) (cast_eq_start (W.h i).1 (g x))))
  rw [eq]
  unfold bridge stageComparison
  rw [generator_factor,L.map_comp,Category.assoc]
end Steps

/-- Lift the inverse of the two localized tail inclusions through the equivalence. -/
lemma shift_exists (B : Presentation) (t : Expected.tailStable.{0})
    {n m : ℕ} (e : m = n+2) (X : CW.{0}) (P : OrientedBasisSpec.Free n X.val)
    (P' : OrientedBasisSpec.Free m (suspension (suspension X.val))) :
    ∃ u : D.obj P.F ≅ D.obj P'.F,
      L.map (downTwo e X.property.1) ≫ bridge B X.property.1 P.F P.gen ≫
        B.res.functor.map u.hom = bridge B (twice X.property.1) P'.F P'.gen := by
  have := down_iso e t X.property.1
  have := bridge_iso B X P
  have : IsIso (bridge B (twice X.property.1) P'.F P'.gen) :=
    bridge_iso B ⟨_,Incidence.suspObj ⟨_,Incidence.suspObj X⟩⟩ P'
  let l := L.map (downTwo e X.property.1) ≫ bridge B X.property.1 P.F P.gen
  let r := bridge B (twice X.property.1) P'.F P'.gen
  refine ⟨B.res.functor.preimageIso ((asIso l).symm ≪≫ asIso r),?_⟩
  rw [← Category.assoc]
  change l ≫ B.res.functor.map (B.res.functor.preimage (inv l ≫ r)) = r
  rw [Functor.map_preimage,IsIso.hom_inv_id_assoc]

end Models

theorem comparison : OrientedThomDoubleShiftSpec.comparison := by
  intro _ _ _ _ _ _ _ B G W T _ _ i t X Z P R P' R'
  have e : 2*(i+1) = 2*i+2 := by omega
  obtain ⟨u,hu⟩ := shift_exists B t e X P P'
  obtain ⟨v,hv⟩ := shift_exists B t e Z R R'
  have := down_iso e t X.property.1
  have := bridge_iso B X P
  refine ⟨u,v,?_,?_⟩
  · intro a b b' hb hb'
    apply B.res.functor.map_injective
    rw [Functor.map_comp,Functor.map_comp]
    apply (cancel_epi (bridge B X.property.1 P.F P.gen)).mp
    apply (cancel_epi (L.map (downTwo e X.property.1))).mp
    rw [← Category.assoc _ (B.res.functor.map u.hom),← Category.assoc,hu,
      bridge_nat B _ (twice Z.property.1) _ _ _ R'.gen _ _ hb',
      ← Category.assoc _ (B.res.functor.map (D.map b)),bridge_nat B _ Z.property.1 _ _ _ R.gen _ _ hb,
      Category.assoc,← Category.assoc,down_nat,Category.assoc,hv]
  · rintro g f f' hf hf' push ⟨t',hp⟩
    apply B.res.functor.map_injective
    rw [Functor.map_comp,Functor.map_comp]
    apply (cancel_epi (bridge B X.property.1 P.F P.gen)).mp
    apply (cancel_epi (L.map (downTwo e X.property.1))).mp
    have hs := two_steps W.Y t' e X.property.1 g (W.maps i) (W.h i).1 (W.h i).2.1
      (W.h (i+1)).1 (W.h i).2.2.1 (W.h i).2.2.2
    rw [← Category.assoc _ (B.res.functor.map u.hom),← Category.assoc,hu,
      stage_nat W (i+1) _ P' ((W.maps i).comp (suspMap (suspMap g))) f' hf',
      ← Category.assoc _ (B.res.functor.map (D.map f)),stage_nat W i _ P g f hf,
      Category.assoc,hp,← hs,Category.assoc,Category.assoc]
    rfl

end IndexGeometry.TOP05.OrientedThomDoubleShift
