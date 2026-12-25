import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UnitInterval

/-! Point-set values and comparison statements for the reduced loop telescope. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology TopologicalSpace
open scoped unitInterval
open JointGeometry.Spectra.Specs

universe u v

namespace JointGeometry.CWReplacement.LoopTelescopeModel

open JointGeometry.CWReplacement.Specs

set_option allowUnsafeReducibility true in
attribute [local reducible] towerStages

open private continuous_to_kification continuous_from_kification_id
  compactlyGenerated_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

section Telescope

variable {Z W : ℕ → BasedSpace.{u}}
  {a : ∀ k, BasedMap (Z k) (Z (k + 1))}
  {b : ∀ k, BasedMap (W k) (W (k + 1))}

def rawTelescopeStrip (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (k : ℕ) :
    C(I × Z k, rawTelescope Z a) :=
  ⟨fun p => Quot.mk (TelescopeRel Z a) ⟨k, p⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

@[simp] theorem rawTelescopeStrip_seam (k : ℕ) (x : Z k) :
    rawTelescopeStrip a k (1, x) = rawTelescopeStrip a (k + 1) (0, a k x) :=
  Quot.sound (.seam k x)

@[simp] theorem rawTelescopeStrip_basepoint (k : ℕ) (s : I) :
    rawTelescopeStrip a k (s, (Z k).point) = (rawTelescope Z a).point :=
  Quot.sound (.ray k s)

/-- The universal property of the reduced telescope. -/
def rawTelescopeDesc {Y : BasedSpace.{u}} (F : ∀ k, C(I × Z k, Y))
    (hs : ∀ k x, F k (1, x) = F (k + 1) (0, a k x))
    (hp : ∀ k s, F k (s, (Z k).point) = Y.point) :
    BasedMap (rawTelescope Z a) Y where
  hom := ⟨Quot.lift (fun p => F p.1 p.2) (by
      intro _ _ h
      cases h with
      | seam k x => exact hs k x
      | ray k s => exact (hp k s).trans (hp 0 0).symm),
    continuous_quot_lift _ (continuous_sigma fun k => (F k).continuous)⟩
  point_eq := hp 0 0

@[simp] theorem rawTelescopeDesc_strip {Y : BasedSpace.{u}} (F : ∀ k, C(I × Z k, Y))
    (hs) (hp) (k : ℕ) (s : I) (x : Z k) :
    rawTelescopeDesc (a := a) F hs hp (rawTelescopeStrip a k (s, x)) = F k (s, x) := rfl

def rawTelescopeMap (f : ∀ k, BasedMap (Z k) (W k))
    (hc : ∀ k x, f (k + 1) (a k x) = b k (f k x)) :
    BasedMap (rawTelescope Z a) (rawTelescope W b) :=
  rawTelescopeDesc (fun k => (rawTelescopeStrip b k).comp
    ⟨fun p => (p.1, f k p.2), continuous_fst.prodMk ((f k).hom.continuous.comp continuous_snd)⟩)
    (by
      intro k x
      change rawTelescopeStrip b k (1, f k x) = rawTelescopeStrip b (k + 1) (0, f (k + 1) (a k x))
      rw [rawTelescopeStrip_seam, hc])
    (by intro k s; change rawTelescopeStrip b k (s, f k (Z k).point) = _; simp)

@[simp] theorem rawTelescopeMap_strip (f : ∀ k, BasedMap (Z k) (W k)) (hc)
    (k : ℕ) (s : I) (x : Z k) :
    rawTelescopeMap (a := a) (b := b) f hc (rawTelescopeStrip a k (s, x)) =
      rawTelescopeStrip b k (s, f k x) := rfl

private theorem continuous_into_kification {A B : Type u} [tA : TopologicalSpace A]
    [tB : TopologicalSpace B] [hA : UCompactlyGeneratedSpace.{u} A] {f : A → B}
    (hf : Continuous f) : Continuous[tA, compactlyGenerated.{u} B] f :=
  @continuous_from_uCompactlyGeneratedSpace A B tA (compactlyGenerated.{u} B) hA f fun _ g =>
    continuous_to_kification ((⟨f, hf⟩ : C(A, B)).comp g)

private theorem continuous_kification_to_kification {A B : Type u} [tA : TopologicalSpace A]
    [tB : TopologicalSpace B] {f : A → B} (hf : Continuous f) :
    Continuous[compactlyGenerated.{u} A, compactlyGenerated.{u} B] f :=
  @continuous_into_kification A B (compactlyGenerated.{u} A) tB
    compactlyGenerated_kification f (@Continuous.comp A A B (compactlyGenerated.{u} A) tA tB id f hf
      (@continuous_from_kification_id A tA))

def telescopeMap (f : ∀ k, BasedMap (Z k) (W k))
    (hc : ∀ k x, f (k + 1) (a k x) = b k (f k x)) :
    BasedMap (telescope Z a) (telescope W b) :=
  ⟨⟨rawTelescopeMap f hc, @continuous_kification_to_kification (rawTelescope Z a) (rawTelescope W b) _ _ _
      (rawTelescopeMap f hc).hom.continuous⟩,
    (rawTelescopeMap f hc).point_eq⟩

@[simp] theorem telescopeMap_mk (f : ∀ k, BasedMap (Z k) (W k)) (hc)
    (k : ℕ) (s : I) (x : Z k) :
    telescopeMap (a := a) (b := b) f hc (telescopeMk a k s x) =
      telescopeMk b k s (f k x) := rfl

/-- Descend with an interval parameter using the product quotient property. -/
def rawTelescopeInterval {Y : BasedSpace.{u}} (F : ∀ k, C(I × (I × Z k), Y))
    (hs : ∀ t k x, F k (t, 1, x) = F (k + 1) (t, 0, a k x))
    (hp : ∀ t k s, F k (t, s, (Z k).point) = F 0 (t, 0, (Z 0).point)) :
    C(I × rawTelescope Z a, Y) :=
  let g : C(I × CylinderSum Z, Y) :=
    ⟨fun p => F p.2.1 (p.1, p.2.2), by
      let g' : (Σ k : ℕ, (I × Z k) × I) → Y := fun p => F p.1 (p.2.2, p.2.1)
      have hg' : Continuous g' := continuous_sigma fun k => (F k).continuous.comp continuous_swap
      exact (hg'.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap⟩
  liftInterval g (by
    intro t _ _ h
    cases h with
    | seam k x => exact hs t k x
    | ray k s => exact hp t k s)

@[simp] theorem rawTelescopeInterval_strip {Y : BasedSpace.{u}}
    (F : ∀ k, C(I × (I × Z k), Y)) (hs) (hp) (k : ℕ) (s t : I) (x : Z k) :
    rawTelescopeInterval (a := a) F hs hp (t, rawTelescopeStrip a k (s, x)) =
      F k (t, s, x) := rfl

end Telescope

section CompactSubsets

variable {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))}

def nonbaseRepresentative (k : ℕ) (s : I) (x : Z k) : Option (CylinderSum Z) := by
  classical
  exact if x = (Z k).point then none else some ⟨k, s, x⟩

def stripRepresentative (a : ∀ k, BasedMap (Z k) (Z (k + 1)))
    (p : CylinderSum Z) : Option (CylinderSum Z) :=
  if p.2.1 = 1 then nonbaseRepresentative (p.1 + 1) 0 (a p.1 p.2.2)
  else nonbaseRepresentative p.1 p.2.1 p.2.2

def telescopeRepresentative (z : rawTelescope Z a) : Option (CylinderSum Z) :=
  Quot.lift (stripRepresentative a) (by
    intro _ _ h
    cases h with
    | seam k x => simp [stripRepresentative, zero_ne_one]
    | ray k s =>
      by_cases hs : s = 1 <;>
        simp [stripRepresentative, nonbaseRepresentative, hs, zero_ne_one]) z

def fromRepresentative (a : ∀ k, BasedMap (Z k) (Z (k + 1))) :
    Option (CylinderSum Z) → rawTelescope Z a
  | none => (rawTelescope Z a).point
  | some p => rawTelescopeStrip a p.1 p.2

end CompactSubsets

section TelescopeTail

variable {Z : ℕ → BasedSpace.{u}}
  (a : ∀ k, BasedMap (Z k) (Z (k + 1)))

abbrev tailStages (Z : ℕ → BasedSpace.{u}) (k : ℕ) := Z (k + 1)

abbrev tailStep (k : ℕ) :
    BasedMap (tailStages Z k) (tailStages Z (k + 1)) := a (k + 1)

/-- Inclusion of the telescope starting with the second stage. -/
def rawTelescopeTailInclusion :
    BasedMap (rawTelescope (tailStages Z) (tailStep a)) (rawTelescope Z a) :=
  rawTelescopeDesc (fun k => rawTelescopeStrip a (k + 1))
    (fun k x => rawTelescopeStrip_seam (k + 1) x)
    (fun k s => rawTelescopeStrip_basepoint (k + 1) s)

private def tailRetractionOnStrip (k : ℕ) :
    C(I × Z k, rawTelescope (tailStages Z) (tailStep a)) :=
  match k with
  | 0 => (rawTelescopeStrip (tailStep a) 0).comp
      ⟨fun p => (0, a 0 p.2), continuous_const.prodMk ((a 0).hom.continuous.comp continuous_snd)⟩
  | k + 1 => rawTelescopeStrip (tailStep a) k

/-- Collapse the first cylinder to the initial stage of the remaining telescope. -/
def rawTelescopeTailRetraction :
    BasedMap (rawTelescope Z a) (rawTelescope (tailStages Z) (tailStep a)) :=
  rawTelescopeDesc (tailRetractionOnStrip a)
    (by
      rintro (_ | k) x
      · rfl
      · exact rawTelescopeStrip_seam (a := tailStep a) k x)
    (by
      rintro (_ | k) s
      · change rawTelescopeStrip (tailStep a) 0 (0, a 0 (Z 0).point) = _
        rw [BasedMap.point_eq]
        exact rawTelescopeStrip_basepoint 0 0
      · exact rawTelescopeStrip_basepoint k s)

@[simp] theorem rawTelescopeTailRetraction_inclusion :
    (rawTelescopeTailRetraction a).comp (rawTelescopeTailInclusion a) =
      BasedMap.id (rawTelescope (tailStages Z) (tailStep a)) := by
  apply BasedMap.ext
  intro p
  exact Quot.inductionOn p (fun _ => rfl)

private def tailDeformationOnStrip (k : ℕ) : C(I × (I × Z k), rawTelescope Z a) :=
  match k with
  | 0 => (rawTelescopeStrip a 0).comp
      ⟨fun p => (Set.Icc.convexComb p.2.1 1 p.1, p.2.2),
        (Continuous.subtype_mk (by
          change Continuous (fun p : I × (I × Z 0) =>
            (1 - (p.1 : ℝ)) * (p.2.1 : ℝ) + (p.1 : ℝ) * (1 : ℝ))
          fun_prop) _).prodMk (continuous_snd.comp continuous_snd)⟩
  | k + 1 => (rawTelescopeStrip a (k + 1)).comp (ContinuousMap.snd : C(I × (I × Z (k + 1)), _))

private def tailDeformationInterval : C(I × rawTelescope Z a, rawTelescope Z a) :=
  rawTelescopeInterval (tailDeformationOnStrip a)
    (by
      rintro t (_ | k) x
      · change rawTelescopeStrip a 0 (Set.Icc.convexComb 1 1 t, x) = _
        rw [Set.Icc.convexComb_eq]
        exact rawTelescopeStrip_seam 0 x
      · exact rawTelescopeStrip_seam (k + 1) x)
    (by
      rintro t (_ | k) s
      · change rawTelescopeStrip a 0 (Set.Icc.convexComb s 1 t, (Z 0).point) =
          rawTelescopeStrip a 0 (Set.Icc.convexComb 0 1 t, (Z 0).point)
        rw [rawTelescopeStrip_basepoint, rawTelescopeStrip_basepoint]
      · change rawTelescopeStrip a (k + 1) (s, (Z (k + 1)).point) =
          rawTelescopeStrip a 0 (Set.Icc.convexComb 0 1 t, (Z 0).point)
        rw [rawTelescopeStrip_basepoint, rawTelescopeStrip_basepoint])

/-- Moving the first strip towards its top gives the based deformation
onto the tail, including points that are identified on the seam. -/
def rawTelescopeTailDeformation :
    (BasedMap.id (rawTelescope Z a)).hom.HomotopyRel
      ((rawTelescopeTailInclusion a).comp (rawTelescopeTailRetraction a)).hom
      {(rawTelescope Z a).point} where
  toHomotopy :=
    { toFun := tailDeformationInterval a
      continuous_toFun := (tailDeformationInterval a).continuous
      map_zero_left := by
        intro p
        refine Quot.inductionOn p ?_
        rintro ⟨_ | k, s, x⟩
        · change rawTelescopeStrip a 0 (Set.Icc.convexComb s 1 0, x) = _
          rw [Set.Icc.convexComb_zero]
          rfl
        · rfl
      map_one_left := by
        intro p
        refine Quot.inductionOn p ?_
        rintro ⟨_ | k, s, x⟩
        · change rawTelescopeStrip a 0 (Set.Icc.convexComb s 1 1, x) = _
          rw [Set.Icc.convexComb_one]
          exact rawTelescopeStrip_seam 0 x
        · rfl }
  prop' := by
    intro t p hp
    have h : p = (rawTelescope Z a).point := hp
    subst p
    exact rawTelescopeStrip_basepoint 0 (Set.Icc.convexComb 0 1 t)

end TelescopeTail

def rawTelescopeStage {Z : ℕ → BasedSpace.{u}}
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (k : ℕ) : C(Z k, rawTelescope Z a) :=
  (rawTelescopeStrip a k).comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩


section Spectrification

def loopMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) : BasedMap (loops X) (loops Y) where
  hom := ⟨fun p => ⟨f.hom.comp (asPath p).toContinuousMap,
      ((congrArg f (asPath p).source).trans f.point_eq),
      ((congrArg f (asPath p).target).trans f.point_eq)⟩,
    continuous_induced_rng.mpr ((ContinuousMap.continuous_postcomp f.hom).comp continuous_induced_dom)⟩
  point_eq := loop_ext fun _ => f.point_eq

def loopShiftMap {E F : Spectrum.{u}} (f : E ⟶ F) : loopShift E ⟶ loopShift F where
  level n := loopMap (f.level (n + 1))
  commute n t x := by
    apply loop_ext
    intro s
    exact f.commute (n + 1) s (asPath x t)

theorem loopShiftUnit_naturality {E F : Spectrum.{u}} (f : E ⟶ F) :
    loopShiftUnit E ≫ loopShiftMap f = f ≫ loopShiftUnit F :=
  SpectrumMap.ext fun n x => loop_ext fun t => f.commute n t x

def loopTowerMap {E F : Spectrum.{u}} (f : E ⟶ F) :
    (k : ℕ) → loopTower E k ⟶ loopTower F k
  | 0 => f
  | k + 1 => loopShiftMap (loopTowerMap f k)

theorem loopTowerMap_step {E F : Spectrum.{u}} (f : E ⟶ F) (n k : ℕ)
    (x : towerStages E n k) :
    (loopTowerMap f (k + 1)).level n (towerStep E n k x) =
      towerStep F n k ((loopTowerMap f k).level n x) :=
  congrArg (fun p : loopTower E k ⟶ loopTower F (k + 1) => p.level n x)
    (loopShiftUnit_naturality (loopTowerMap f k))

def omegaRawStage (E : Spectrum.{u}) (n : ℕ) : BasedSpace.{u} :=
  rawTelescope (towerStages E n) (towerStep E n)

private def telescopeStructureOnStrip (E : Spectrum.{u}) (n k : ℕ) :
    C(I × (I × towerStages E n k), omegaRawStage E (n + 1)) :=
  (rawTelescopeStrip (towerStep E (n + 1)) k).comp
    ⟨fun p => (p.2.1, (loopTower E k).structureMap n (suspMk _ p.1 p.2.2)),
      (continuous_fst.comp continuous_snd).prodMk
        (((loopTower E k).structureMap n).hom.continuous.comp
          ((continuous_suspMk _).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩

def omegaRawInterval (E : Spectrum.{u}) (n : ℕ) :
    C(I × omegaRawStage E n, omegaRawStage E (n + 1)) :=
  rawTelescopeInterval (telescopeStructureOnStrip E n)
    (by
      intro t k x
      change rawTelescopeStrip (towerStep E (n + 1)) k (1, (loopTower E k).structureMap n (suspMk _ t x)) =
        rawTelescopeStrip (towerStep E (n + 1)) (k + 1) (0, (loopTower E (k + 1)).structureMap n
          (suspMk _ t (towerStep E n k x)))
      rw [rawTelescopeStrip_seam]
      exact congrArg (fun y => rawTelescopeStrip (towerStep E (n + 1)) (k + 1) (0, y))
        ((loopShiftUnit (loopTower E k)).commute n t x))
    (by
      intro t k s
      change rawTelescopeStrip (towerStep E (n + 1)) k (s, (loopTower E k).structureMap n
        (suspMk _ t (towerStages E n k).point)) =
        rawTelescopeStrip (towerStep E (n + 1)) 0 (0,
          (loopTower E 0).structureMap n (suspMk _ t (towerStages E n 0).point))
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), suspMk_eq_point (Or.inr (Or.inr rfl))]
      simp)

open private compactlyGenerated_interval_prod from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private def omegaInterval (E : Spectrum.{u}) (n : ℕ) :
    C(I × omegaStage E n, omegaStage E (n + 1)) := by
  letI : UCompactlyGeneratedSpace.{u} (omegaStage E n) :=
    @compactlyGenerated_kification (omegaRawStage E n) _
  letI : UCompactlyGeneratedSpace.{u} (I × omegaStage E n) :=
    compactlyGenerated_interval_prod
  refine ⟨omegaRawInterval E n,
    @continuous_into_kification (I × omegaStage E n) (omegaRawStage E (n + 1)) _ _ _ _ ?_⟩
  let toRaw : C(omegaStage E n, omegaRawStage E n) :=
    ⟨id, @continuous_from_kification_id (omegaRawStage E n) _⟩
  let mapProduct : C(I × omegaStage E n, I × omegaRawStage E n) :=
    (ContinuousMap.id I).prodMap toRaw
  exact ((omegaRawInterval E n).comp mapProduct).continuous

/-- Point-set spectrification before checking weak Hausdorffness and homotopy groups. -/
def telescopeSpectrum (E : Spectrum.{u}) : Spectrum.{u} where
  stage := omegaStage E
  structureMap n := suspDesc (omegaInterval E n) (by
    rintro ⟨t, p⟩ h
    rcases h with ht | ht | hp
    · change t = 0 at ht
      subst t
      refine Quot.inductionOn p ?_
      rintro ⟨k, s, x⟩
      change rawTelescopeStrip (towerStep E (n + 1)) k (s, (loopTower E k).structureMap n (suspMk _ 0 x)) = _
      rw [suspMk_eq_point (Or.inl rfl), BasedMap.point_eq]
      exact rawTelescopeStrip_basepoint k s
    · change t = 1 at ht
      subst t
      refine Quot.inductionOn p ?_
      rintro ⟨k, s, x⟩
      change rawTelescopeStrip (towerStep E (n + 1)) k (s, (loopTower E k).structureMap n (suspMk _ 1 x)) = _
      rw [suspMk_eq_point (Or.inr (Or.inl rfl)), BasedMap.point_eq]
      exact rawTelescopeStrip_basepoint k s
    · change p = (omegaStage E n).point at hp
      subst p
      change rawTelescopeStrip (towerStep E (n + 1)) 0 (0, E.structureMap n (suspMk _ t (E.stage n).point)) = _
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
      exact rawTelescopeStrip_basepoint 0 0)

def telescopeSpectrumMap {E F : Spectrum.{u}} (f : E ⟶ F) :
    telescopeSpectrum E ⟶ telescopeSpectrum F where
  level n := telescopeMap (fun k => (loopTowerMap f k).level n) (loopTowerMap_step f n)
  commute n t x := by
    refine Quot.inductionOn x ?_
    rintro ⟨k, s, x⟩
    exact congrArg (telescopeMk (towerStep F (n + 1)) k s) ((loopTowerMap f k).commute n t x)

theorem loopTowerMap_id (E : Spectrum.{u}) (k : ℕ) :
    loopTowerMap (𝟙 E) k = 𝟙 (loopTower E k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change loopShiftMap (loopTowerMap (𝟙 E) k) = _
    rw [ih]
    exact SpectrumMap.ext fun _ _ => loop_ext fun _ => rfl

theorem loopTowerMap_comp {E F G : Spectrum.{u}} (f : E ⟶ F) (g : F ⟶ G) (k : ℕ) :
    loopTowerMap (f ≫ g) k = loopTowerMap f k ≫ loopTowerMap g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change loopShiftMap (loopTowerMap (f ≫ g) k) = _
    rw [ih]
    exact SpectrumMap.ext fun _ _ => loop_ext fun _ => rfl

def telescopeSpectrumFunctor : Spectrum.{u} ⥤ Spectrum.{u} where
  obj := telescopeSpectrum
  map := telescopeSpectrumMap
  map_id E := by
    apply SpectrumMap.ext
    intro n x
    refine Quot.inductionOn x ?_
    rintro ⟨k, s, x⟩
    change telescopeMk (towerStep E n) k s ((loopTowerMap (𝟙 E) k).level n x) = _
    rw [loopTowerMap_id]
    rfl
  map_comp f g := by
    rename_i E F G
    apply SpectrumMap.ext
    intro n x
    refine Quot.inductionOn x ?_
    rintro ⟨k, s, x⟩
    change telescopeMk (towerStep G n) k s ((loopTowerMap (f ≫ g) k).level n x) = _
    rw [loopTowerMap_comp]
    rfl

private def firstStage (E : ConvenientSpectrum.{u}) (n : ℕ) :
    BasedMap (E.obj.stage n) (omegaStage E.obj n) := by
  letI : UCompactlyGeneratedSpace.{u} (E.obj.stage n) := (E.property n).1
  refine ⟨⟨telescopeMk (towerStep E.obj n) 0 0,
    @continuous_into_kification (E.obj.stage n) (omegaRawStage E.obj n) _ _ _ _ ?_⟩,
    Quot.sound (.ray 0 0)⟩
  exact (rawTelescopeStrip (towerStep E.obj n) 0).continuous.comp
    (continuous_const.prodMk continuous_id)

def telescopeUnit (E : ConvenientSpectrum.{u}) : E.obj ⟶ telescopeSpectrum E.obj where
  level := firstStage E
  commute _ _ _ := rfl

end Spectrification

section LoopTelescopeAssembly

variable {Z : ℕ → BasedSpace.{u}} (a : ∀ k, BasedMap (Z k) (Z (k + 1)))

private def loopAssemblyOnStrip (k : ℕ) :
    C(I × loops (Z k), loops (rawTelescope Z a)) :=
  let A : C((I × loops (Z k)) × I, rawTelescope Z a) :=
    (rawTelescopeStrip a k).comp
      ⟨fun p => (p.1.1, asPath p.1.2 p.2), by
        have h : Continuous (fun q : Path (Z k).point (Z k).point × I => q.1 q.2) :=
          continuous_eval
        exact (continuous_fst.comp continuous_fst).prodMk
          (h.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  ⟨fun p => ⟨A.curry p,
      by
        change rawTelescopeStrip a k (p.1, asPath p.2 0) = _
        rw [Path.source, rawTelescopeStrip_basepoint],
      by
        change rawTelescopeStrip a k (p.1, asPath p.2 1) = _
        rw [Path.target, rawTelescopeStrip_basepoint]⟩,
    continuous_induced_rng.mpr A.curry.continuous⟩

/-- The assembly map from the telescope of loop spaces into the loop
space of the telescope evaluates in the same cylinder. -/
def loopTelescopeAssembly :
    BasedMap (rawTelescope (fun k => loops (Z k)) (fun k => loopMap (a k)))
      (loops (rawTelescope Z a)) :=
  rawTelescopeDesc (loopAssemblyOnStrip a)
    (fun k p => loop_ext fun t => rawTelescopeStrip_seam k (asPath p t))
    (fun k s => loop_ext fun _ => rawTelescopeStrip_basepoint k s)

def telescopeToRaw (E : Spectrum.{u}) (n : ℕ) :
    BasedMap (omegaStage E n) (omegaRawStage E n) :=
  ⟨⟨id, @continuous_from_kification_id (omegaRawStage E n) _⟩, rfl⟩

def towerAdvance (E : Spectrum.{u}) (n : ℕ) :
    BasedMap (omegaRawStage E n)
      (rawTelescope (fun k => loops (towerStages E (n + 1) k))
        (fun k => loopMap (towerStep E (n + 1) k))) :=
  rawTelescopeMap (towerStep E n) (by
    intro k x
    exact loop_ext fun _ => loop_ext fun _ => rfl)

end LoopTelescopeAssembly

namespace Expected

def rawTelescopeStrip_type :=
  {Z : ℕ → BasedSpace.{u}} → (a : ∀ k, BasedMap (Z k) (Z (k + 1))) → (k : ℕ) → C(I × Z k, rawTelescope Z a)

def rawTelescopeStage_type :=
  {Z : ℕ → BasedSpace.{u}} → (a : ∀ k, BasedMap (Z k) (Z (k + 1))) → (k : ℕ) → C(Z k, rawTelescope Z a)

def telescopeRepresentative_type :=
  {Z : ℕ → BasedSpace.{u}} → {a : ∀ k, BasedMap (Z k) (Z (k + 1))} → rawTelescope Z a → Option (CylinderSum Z)

def fromRepresentative_type :=
  {Z : ℕ → BasedSpace.{u}} → (a : ∀ k, BasedMap (Z k) (Z (k + 1))) → Option (CylinderSum Z) → rawTelescope Z a

def rawTelescopeTailInclusion_type :=
  {Z : ℕ → BasedSpace.{u}} → (a : ∀ k, BasedMap (Z k) (Z (k + 1))) →
    BasedMap (rawTelescope (fun k => Z (k + 1)) (fun k => a (k + 1))) (rawTelescope Z a)

def rawTelescopeTailRetraction_type :=
  {Z : ℕ → BasedSpace.{u}} → (a : ∀ k, BasedMap (Z k) (Z (k + 1))) →
    BasedMap (rawTelescope Z a) (rawTelescope (fun k => Z (k + 1)) (fun k => a (k + 1)))

def rawTelescopeTailDeformation_type :=
  {Z : ℕ → BasedSpace.{u}} → (a : ∀ k, BasedMap (Z k) (Z (k + 1))) →
    (BasedMap.id (rawTelescope Z a)).hom.HomotopyRel
      ((rawTelescopeTailInclusion a).comp (rawTelescopeTailRetraction a)).hom
      {(rawTelescope Z a).point}

def omegaRawStage_type :=
  Spectrum.{u} → ℕ → BasedSpace.{u}

def loopMap_type :=
  {X Y : BasedSpace.{u}} → BasedMap X Y → BasedMap (loops X) (loops Y)

def loopTelescopeAssembly_type :=
  {Z : ℕ → BasedSpace.{u}} → (a : ∀ k, BasedMap (Z k) (Z (k + 1))) →
    BasedMap (rawTelescope (fun k => loops (Z k)) (fun k => loopMap (a k)))
      (loops (rawTelescope Z a))

def towerAdvance_type :=
  (E : Spectrum.{u}) → (n : ℕ) → BasedMap (omegaRawStage E n)
    (rawTelescope (fun k => loops (towerStages E (n + 1) k))
      (fun k => loopMap (towerStep E (n + 1) k)))

def telescopeToRaw_type :=
  (E : Spectrum.{u}) → (n : ℕ) → BasedMap (omegaStage E n) (omegaRawStage E n)

def telescopeSpectrum_type :=
  Spectrum.{u} → Spectrum.{u}

def telescopeSpectrumMap_type :=
  {E F : Spectrum.{u}} → (E ⟶ F) → (telescopeSpectrum E ⟶ telescopeSpectrum F)

def telescopeSpectrumFunctor_type :=
  Spectrum.{u} ⥤ Spectrum.{u}

def telescopeUnit_type :=
  (E : ConvenientSpectrum.{u}) → (E.obj ⟶ telescopeSpectrum E.obj)

def telescopeUnit_stableEquivalence : Prop :=
  ∀ E : ConvenientSpectrum.{u}, stableEquivalence (telescopeUnit E)

def telescopeUnit_naturality : Prop :=
  ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
    telescopeUnit E ≫ telescopeSpectrumMap f.hom = f.hom ≫ telescopeUnit F

def telescopeUnit_level_apply : Prop :=
  ∀ (E : ConvenientSpectrum.{u}) (n : ℕ) (x : E.obj.stage n),
    (telescopeUnit E).level n x = telescopeMk (towerStep E.obj n) 0 0 x

def telescopeSpectrum_structureMap_mk : Prop :=
  ∀ (E : Spectrum.{u}) (n k : ℕ) (s t : I) (x : towerStages E n k),
    (telescopeSpectrum E).structureMap n
        (suspMk _ t (telescopeMk (towerStep E n) k s x)) =
      telescopeMk (towerStep E (n + 1)) k s
        ((loopTower E k).structureMap n (suspMk _ t x))

def telescopeSpectrum_adjoint_assembly : Prop :=
  ∀ (E : Spectrum.{u}) (n : ℕ),
    (loopMap (telescopeToRaw E (n + 1))).comp (adjoint ((telescopeSpectrum E).structureMap n)) =
      ((loopTelescopeAssembly (towerStep E (n + 1))).comp (towerAdvance E n)).comp
        (telescopeToRaw E n)

def loopTelescopeAssembly_piMap_bijective : Prop :=
  ∀ {Z : ℕ → BasedSpace.{u}} [∀ k, T1Space (Z k)] (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (n : ℕ),
    Function.Bijective (piMap (loopTelescopeAssembly a) n)

def rawTelescope_compress_compact : Prop :=
  ∀ {D : Type v} [TopologicalSpace D] [CompactSpace D]
    {Z : ℕ → BasedSpace.{u}} [∀ k, T1Space (Z k)] (a : ∀ k, BasedMap (Z k) (Z (k + 1)))
    (g : C(D, rawTelescope Z a)) (S : Set D),
    (∀ x ∈ S, g x = (rawTelescope Z a).point) →
    ∃ (k : ℕ) (f : C(D, Z k)),
      g.HomotopicRel ((rawTelescopeStage a k).comp f) S ∧ ∀ x ∈ S, f x = (Z k).point

def rawTelescope_compact_bounded : Prop :=
  ∀ {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))} [∀ k, T1Space (Z k)]
    {K : Set (rawTelescope Z a)}, IsCompact K →
      ∃ N : ℕ, K ⊆ ⋃ k ≤ N, range (rawTelescopeStrip a k)

def telescope_compact_bounded : Prop :=
  ∀ {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))} [∀ k, T1Space (Z k)]
    {K : Set (telescope Z a)}, IsCompact K →
      ∃ N : ℕ, K ⊆ ⋃ k ≤ N, range (fun p : I × Z k => telescopeMk a k p.1 p.2)

def telescopeRepresentative_cases : Prop :=
  ∀ {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))} (p : rawTelescope Z a),
    telescopeRepresentative p = none ∨
      ∃ (k : ℕ) (s : I) (x : Z k), s ≠ 1 ∧ x ≠ (Z k).point ∧
        telescopeRepresentative p = some ⟨k, s, x⟩

def from_telescopeRepresentative : Prop :=
  ∀ {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))} (p : rawTelescope Z a),
    fromRepresentative a (telescopeRepresentative p) = p

def rawTelescopeStrip_preimage_basepoint : Prop :=
  ∀ {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))} (k : ℕ),
    rawTelescopeStrip a k ⁻¹' {(rawTelescope Z a).point} =
      (univ ×ˢ {(Z k).point}) ∪ ({1} ×ˢ (a k ⁻¹' {(Z (k + 1)).point}))

def rawTelescopeStrip_preimage_nonbase : Prop :=
  ∀ {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))} {j : ℕ} {t : I} {y : Z j},
    t ≠ 1 → y ≠ (Z j).point → ∀ k : ℕ,
    rawTelescopeStrip a k ⁻¹' {rawTelescopeStrip a j (t, y)} =
      (if h : k = j then {(t, h.symm ▸ y)} else ∅) ∪
      (if h : k + 1 = j ∧ t = 0 then {1} ×ˢ (a k ⁻¹' {h.1.symm ▸ y}) else ∅)

def rawTelescopeFirstStage_closedEmbedding : Prop :=
  ∀ {Z : ℕ → BasedSpace.{u}} {a : ∀ k, BasedMap (Z k) (Z (k + 1))} [∀ k, T1Space (Z k)],
    IsClosedEmbedding (fun x : Z 0 => rawTelescopeStrip a 0 (0, x))

end Expected
end JointGeometry.CWReplacement.LoopTelescopeModel
