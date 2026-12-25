import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_CharacteristicTwo
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StablePreadditivity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StableSuspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_SuspensionPinch
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Shift.Induced
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.CWReplacement.Specs
open scoped Topology Topology.Homotopy unitInterval

universe u

namespace JointGeometry.EM

open JointGeometry.EM.Specs

set_option allowUnsafeReducibility true in
attribute [local reducible] suspensionSpectrum ConvenientSpectrum stableMap representedCohomology
  stableLocalization convenientSuspensionSpectrum quotient subspace
  JointGeometry.SpaceCofibers.subcomplexCellular
open JointGeometry.EMSpaces.Specs (F₂ loopAdjoint)

theorem existsFamily_conditional : Expected.existsFamily.{u} := by
  obtain ⟨K, universal, sigma, homotopyGroups, represents, s, hs, hn, hσ⟩ :=
    JointGeometry.EMSpaces.existsFamily.{u}
  exact ⟨⟨K, universal, sigma, homotopyGroups, represents, s, hs, hn,
    fun n => (hσ n).1, fun n => (hσ n).2⟩⟩

open private cubicalHomotopic_iff_joined cubicalPostcompose cubicalPostcompose_joined
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_HomotopyGroups

private theorem piMap_bijective_of_basedInverse {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : HasBasedInverse f) (k : ℕ) : Function.Bijective (piMap f k) := by
  obtain ⟨g, hleft, hright⟩ := hf
  refine ⟨Function.LeftInverse.injective (g := piMap g k) ?_,
    Function.RightInverse.surjective (g := piMap g k) ?_⟩
  · rintro ⟨p⟩
    apply Quotient.sound
    apply (cubicalHomotopic_iff_joined _ _).mpr
    exact cubicalPostcompose_joined hleft (k + 2) p
  · rintro ⟨p⟩
    apply Quotient.sound
    apply (cubicalHomotopic_iff_joined _ _).mpr
    exact cubicalPostcompose_joined hright (k + 2) p

private theorem adjoint_eq_loopAdjoint {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y) :
    adjoint f = loopAdjoint f := by
  apply BasedMap.ext
  intro x
  apply Path.ext
  funext t
  rfl

open private loopPiMulEquiv from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope

private theorem stablePi_step_isIso (D : Family.{u}) (j : ℤ) (i : ℕ) :
    IsIso ((stablePiDiagram (spectrum D).obj j).map (homOfLE (Nat.le_succ i))) := by
  let E := (spectrum D).obj
  let n := tailStart j + i
  let k := excessDegree j + i
  let s := E.structureMap n
  simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
  apply (ConcreteCategory.isIso_iff_bijective _).2
  have ht : Function.Bijective (piMap (adjoint s) k) :=
    piMap_bijective_of_basedInverse _ (by rw [adjoint_eq_loopAdjoint]; exact D.loopEquiv n) _
  let e := loopPiMulEquiv (E.stage (n + 1)) k
  have h : Function.Bijective (fun x => e (piMap (adjoint s) k x)) :=
    e.bijective.comp ht
  change Function.Bijective (((piMap s (k + 1)).comp
    (suspendPi (E.stage n) k)).toAdditive)
  have hfun : (⇑((piMap s (k + 1)).comp (suspendPi (E.stage n) k))) =
      fun x => e (piMap (adjoint s) k x) := by
    funext x
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun _ => rfl
  change Function.Bijective (⇑((piMap s (k + 1)).comp (suspendPi (E.stage n) k)))
  rwa [hfun]

private def sequenceColimitIsoZero (F : ℕ ⥤ AddCommGrpCat.{u})
    (h : ∀ n, IsIso (F.map (homOfLE (Nat.le_succ n)))) : colimit F ≅ F.obj 0 := by
  have hzero : ∀ n, IsIso (F.map (homOfLE (Nat.zero_le n))) := by
    intro n
    induction n with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from rfl, F.map_id]
      infer_instance
    | succ n ih =>
      let := ih
      let := h n
      rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_succ n), F.map_comp]
      infer_instance
  letI (n : ℕ) := hzero n
  let t : (Functor.const ℕ).obj (F.obj 0) ⟶ F :=
    { app := fun n => F.map (homOfLE (Nat.zero_le n))
      naturality := fun {i j} f => by
        change 𝟙 _ ≫ _ = _
        rw [Category.id_comp, ← F.map_comp]
        exact F.congr_map (Subsingleton.elim _ _) }
  letI (n : ℕ) : IsIso (t.app n) := hzero n
  letI : IsIso t := NatIso.isIso_of_isIso_app t
  exact (HasColimit.isoOfNatIso (asIso t).symm).trans
    ((colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone ℕ (F.obj 0)))

theorem stableHomotopy_conditional : Expected.stableHomotopy.{u} := by
  intro D
  let E := (spectrum D).obj
  let e (j : ℤ) := (sequenceColimitIsoZero (stablePiDiagram E j)
    (stablePi_step_isIso D j)).addCommGroupIsoToAddEquiv
  constructor
  · have hg := (D.homotopyGroups 2).2.1 1 rfl
    obtain ⟨g⟩ := hg
    exact ⟨(e 0).trans g.toAdditive⟩
  · intro j hj
    have hne : (excessDegree j + 1) + 1 ≠ tailStart j + 0 := by
      have hd := tail_degree j 0
      omega
    have h : Subsingleton (stablePiDiagram E j |>.obj 0) :=
      (D.homotopyGroups (tailStart j + 0)).1 (excessDegree j + 1) hne
    exact (e j).injective.subsingleton

open P202Specs.Topology P202.Topology in
private theorem weakHomotopyEquivalence_of_basedInverse {X Y : BasedSpace.{u}}
    (f : BasedMap X Y) (h : HasBasedInverse f) : IsWeakHomotopyEquivalence f.hom := by
  obtain ⟨g, hleft, hright⟩ := h
  have hid (Z : BasedSpace.{u}) : IsWeakHomotopyEquivalence (ContinuousMap.id Z) :=
    homeomorph_weakHomotopyEquivalence (Homeomorph.refl Z)
  have hl : IsWeakHomotopyEquivalence (g.hom.comp f.hom) :=
    (weakHomotopyEquivalence_homotopic_iff hleft.homotopic).mpr (hid X)
  have hr : IsWeakHomotopyEquivalence (f.hom.comp g.hom) :=
    (weakHomotopyEquivalence_homotopic_iff hright.homotopic).mpr (hid Y)
  constructor
  · have hgf := hl.1
    have hfg := hr.1
    rw [componentMap_comp] at hgf hfg
    exact hgf.of_comp_left (Function.Injective.of_comp hfg.injective)
  · intro n x
    let f₀ : PointedMap X Y x (f x) := ⟨f.hom, rfl⟩
    let g₀ : PointedMap Y X (f x) (g (f x)) := ⟨g.hom, rfl⟩
    let f₁ : PointedMap X Y (g (f x)) (f (g (f x))) := ⟨f.hom, rfl⟩
    have hgf : Function.Bijective (higherInduced n (g₀.comp f₀)) := hl.2 n x
    have hfg : Function.Bijective (higherInduced n (f₁.comp g₀)) := hr.2 n (f x)
    rw [higherInduced_comp, MonoidHom.coe_comp] at hgf hfg
    exact hgf.of_comp_left (Function.Injective.of_comp hfg.injective)

private theorem shiftNat_omega (D : Family.{u}) (n : ℕ) :
    IsOmegaSpectrum (convenientShift (n : ℤ) (spectrum D)).obj := by
  change IsOmegaSpectrum (forwardShift^[n] (spectrum D).obj)
  induction n with
  | zero =>
    intro k
    change P202Specs.Topology.IsWeakHomotopyEquivalence (adjoint (D.sigma k)).hom
    rw [adjoint_eq_loopAdjoint]
    exact weakHomotopyEquivalence_of_basedInverse _ (D.loopEquiv k)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro k
    exact ih (k + 1)

open JointGeometry.Homology.Specs (reducedHC)

private theorem homotopyClass_cast {X Y Z : BasedSpace.{u}}
    (h : Y = Z) (f : BasedMap X Z) :
    Equiv.cast (congrArg (basedHomotopyClasses X) h)
      (Quotient.mk _ (show BasedMap X Y from h.symm ▸ f)) = Quotient.mk _ f := by
  cases h
  rfl

private theorem suspensionSpectrum_hom_ext {X : BasedSpace.{u}} {F : Spectrum.{u}}
    (f g : suspensionSpectrum X ⟶ F) (h : f.level 0 = g.level 0) : f = g := by
  apply SpectrumMap.ext
  intro n
  induction n with
  | zero => exact DFunLike.congr_fun (congrArg BasedMap.hom h)
  | succ n ih =>
    intro y
    induction y using Quot.ind with
    | mk z =>
      obtain ⟨t, x⟩ := z
      change f.level (n + 1) ((suspensionSpectrum X).structureMap n
        (suspMk _ t x)) = g.level (n + 1) ((suspensionSpectrum X).structureMap n
        (suspMk _ t x))
      exact (f.commute n t x).trans
        ((congrArg (fun y => F.structureMap n (suspMk _ t y)) (ih x)).trans
          (g.commute n t x).symm)

private theorem classOfMap_natural (D : Family.{u}) {X Y : BasedCW.{u}}
    (f : BasedMap X.toBasedSpace Y.toBasedSpace) (n : ℕ)
    (g : BasedMap Y.toBasedSpace (D.K n).toBasedSpace) :
    stableLocalization.map (suspensionSpectrumMap f) ≫ classOfMap D Y n g =
      classOfMap D X n (g.comp f) := by
  let Z := ((convenientShift (n : ℤ) (spectrum D)).obj.stage 0)
  let h : Z = (D.K n).toBasedSpace := stage_zero_shift_nat D n
  have he {Z W : BasedSpace.{u}} (h : Z = W) (g : BasedMap Y.toBasedSpace W) :
      (show BasedMap X.toBasedSpace Z from h.symm ▸ g.comp f) =
        (show BasedMap Y.toBasedSpace Z from h.symm ▸ g).comp f := by
    cases h
    rfl
  let g' : BasedMap Y.toBasedSpace Z := h.symm ▸ g
  let gf' : BasedMap X.toBasedSpace Z := h.symm ▸ g.comp f
  let F := convenientShift (n : ℤ) (spectrum D)
  let b : convenientSuspensionSpectrum Y ⟶ F :=
    ⟨StableModels.Specs.suspensionSpectrumExtension g'⟩
  let c : convenientSuspensionSpectrum X ⟶ F :=
    ⟨StableModels.Specs.suspensionSpectrumExtension gf'⟩
  have hc : suspensionSpectrumMap f ≫ b = c :=
    ObjectProperty.hom_ext convenientStages
      (suspensionSpectrum_hom_ext _ _ (he h g).symm)
  exact (stableLocalization.map_comp (suspensionSpectrumMap f) b).symm.trans
    (congrArg stableLocalization.map hc)

open private pullback_comp_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

private theorem comparisonNat
    (adj : StableModels.Specs.Expected.suspensionSpectrumAdjunctionOmega.{u})
    (D : Family.{u}) (X : BasedCW.{u}) (n : ℕ) :
    ∃ e : representedCohomology (convenientSuspensionSpectrum X) (spectrum D) n ≃
        reducedHC F₂ X.space n,
      (∀ f : BasedMap X.toBasedSpace (D.K n).toBasedSpace,
        e (classOfMap D X n f) = pullback F₂ n f (D.universal n)) ∧
      Function.Surjective (classOfMap D X n) := by
  obtain ⟨a, ha⟩ := adj X (convenientShift (n : ℤ) (spectrum D)) (shiftNat_omega D n)
  obtain ⟨b, hb⟩ := D.represents n X
  let h := stage_zero_shift_nat D n
  let c : basedHomotopyClasses X.toBasedSpace
      ((convenientShift (n : ℤ) (spectrum D)).obj.stage 0) ≃
      basedHomotopyClasses X.toBasedSpace (D.K n).toBasedSpace :=
    Equiv.cast (congrArg (basedHomotopyClasses X.toBasedSpace) h)
  refine ⟨a.symm.trans (c.trans b), ?_, ?_⟩
  · intro f
    let g : BasedMap X.toBasedSpace ((convenientShift (n : ℤ) (spectrum D)).obj.stage 0) :=
      h.symm ▸ f
    change b (c (a.symm (classOfMap D X n f))) = _
    have he := ha g
    change a (Quotient.mk _ g) = classOfMap D X n f at he
    calc
      b (c (a.symm (classOfMap D X n f))) = b (c (a.symm (a (Quotient.mk _ g)))) :=
        congrArg (fun z => b (c (a.symm z))) he.symm
      _ = b (c (Quotient.mk _ g)) :=
        congrArg (fun z => b (c z)) (a.symm_apply_apply (Quotient.mk _ g))
      _ = b (Quotient.mk _ f) := congrArg b (homotopyClass_cast h f)
      _ = _ := hb f
  · intro x
    obtain ⟨g, hg⟩ := Quotient.mk_surjective (a.symm x)
    let f : BasedMap X.toBasedSpace (D.K n).toBasedSpace := h ▸ g
    have hcast {Z W : BasedSpace.{u}} (h : Z = W) (g : BasedMap X.toBasedSpace Z) :
        (show BasedMap X.toBasedSpace Z from h.symm ▸ (show BasedMap X.toBasedSpace W from h ▸ g)) = g := by
      cases h
      rfl
    refine ⟨f, ?_⟩
    change stableLocalization.map ⟨StableModels.Specs.suspensionSpectrumExtension
        (h.symm ▸ f)⟩ = x
    let extend (g : BasedMap X.toBasedSpace ((convenientShift (n : ℤ) (spectrum D)).obj.stage 0)) :
        representedCohomology (convenientSuspensionSpectrum X) (spectrum D) n :=
      stableLocalization.map ⟨StableModels.Specs.suspensionSpectrumExtension g⟩
    exact (congrArg extend (hcast h g)).trans
      ((ha g).symm.trans ((congrArg a hg).trans (a.apply_symm_apply x)))

/-- The nonnegative comparison with ordinary cohomology and its naturality. -/
theorem comparisonNonnegative
    (adj : StableModels.Specs.Expected.suspensionSpectrumAdjunctionOmega.{u})
    (D : Family.{u}) :
    ∃ e : ∀ (X : BasedCW.{u}) (n : ℕ), representedCohomology
        (convenientSuspensionSpectrum X) (spectrum D) n ≃ reducedHC F₂ X.space n,
      (∀ X (n : ℕ) f, e X n (classOfMap D X n f) = pullback F₂ n f (D.universal n)) ∧
      (∀ {X Y : BasedCW.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (n : ℕ)
        (x : representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) n),
        e X n (stableLocalization.map (suspensionSpectrumMap f) ≫ x) =
          pullback F₂ n f (e Y n x)) := by
  let e X n := (comparisonNat adj D X n).choose
  have he (X : BasedCW.{u}) (n : ℕ) := (comparisonNat adj D X n).choose_spec.1
  refine ⟨e, he, ?_⟩
  intro X Y f n x
  obtain ⟨g, rfl⟩ := (comparisonNat adj D Y n).choose_spec.2 x
  calc
    _ = e X n (classOfMap D X n (g.comp f)) :=
      congrArg (e X n) (classOfMap_natural D f n g)
    _ = pullback F₂ n (g.comp f) (D.universal n) := he X n _
    _ = pullback F₂ n f (pullback F₂ n g (D.universal n)) := pullback_comp_apply f g _ _
    _ = _ := congrArg (fun z => pullback F₂ n f z) (he Y n g).symm

private theorem loops_subsingleton {X : BasedSpace.{u}} (h : Subsingleton X) :
    Subsingleton (loops X) :=
  ⟨fun a b => Path.ext (funext fun t => h.elim (asPath a t) (asPath b t))⟩

private theorem weak_between_subsingletons {X Y : BasedSpace.{u}}
    (hX : Subsingleton X) (hY : Subsingleton Y) (f : BasedMap X Y) :
    P202Specs.Topology.IsWeakHomotopyEquivalence f.hom := by
  let g := BasedMap.const Y X
  have hl : g.comp f = BasedMap.id X := BasedMap.ext fun _ => hX.elim _ _
  have hr : f.comp g = BasedMap.id Y := BasedMap.ext fun _ => hY.elim _ _
  exact weakHomotopyEquivalence_of_basedInverse f
    ⟨g, hl.symm ▸ ContinuousMap.HomotopicRel.refl _, hr.symm ▸ ContinuousMap.HomotopicRel.refl _⟩

private theorem loops_stageZero_subsingleton (D : Family.{u}) :
    Subsingleton (loops (D.K 0).toBasedSpace) := by
  obtain ⟨e, _⟩ := (D.homotopyGroups 0).2.2.2 rfl
  let : DiscreteTopology (JointGeometry.EMSpaces.Specs.discreteCoefficients.{u}) := ⟨rfl⟩
  refine ⟨fun a b => Path.ext (funext fun t => ?_)⟩
  have const (p : loops (D.K 0).toBasedSpace) : asPath p t = (D.K 0).point := by
    apply e.injective
    exact (PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
      (e.continuous.comp (asPath p).continuous)).trans (congrArg e (asPath p).source)
  exact (const a).trans (const b).symm

private theorem backwardShift_omega (E : Spectrum.{u}) (h : IsOmegaSpectrum E)
    (h₀ : Subsingleton (loops (E.stage 0))) : IsOmegaSpectrum (backwardShift E) := by
  intro k
  cases k with
  | zero =>
    exact weak_between_subsingletons (inferInstanceAs (Subsingleton (PUnit : Type u))) h₀ _
  | succ k => exact h k

private theorem shiftNegative_omega (D : Family.{u}) (n : ℕ) :
    IsOmegaSpectrum (convenientShift (.negSucc n) (spectrum D)).obj := by
  change IsOmegaSpectrum (backwardShift^[n + 1] (spectrum D).obj)
  induction n with
  | zero =>
    apply backwardShift_omega (spectrum D).obj (shiftNat_omega D 0)
    exact loops_stageZero_subsingleton D
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine backwardShift_omega _ ih ?_
    rw [Function.iterate_succ_apply']
    exact loops_subsingleton (inferInstanceAs (Subsingleton (PUnit : Type u)))

@[instance_reducible] private def cohomologyNegative_unique
    (adj : StableModels.Specs.Expected.suspensionSpectrumAdjunctionOmega.{u})
    (D : Family.{u}) (X : BasedCW.{u}) (n : ℕ) :
    Unique (representedCohomology (convenientSuspensionSpectrum X) (spectrum D) (.negSucc n)) := by
  let a := (adj X (convenientShift (.negSucc n) (spectrum D)) (shiftNegative_omega D n)).choose
  let Z := (convenientShift (.negSucc n) (spectrum D)).obj.stage 0
  have hZ : Z = zeroSpace := by
    change (backwardShift^[n + 1] (spectrum D).obj).stage 0 = _
    rw [Function.iterate_succ_apply']
    rfl
  have hs : Subsingleton Z := hZ.symm ▸ inferInstanceAs (Subsingleton (PUnit : Type u))
  haveI : Subsingleton (basedHomotopyClasses X.toBasedSpace Z) := by
    constructor
    rintro ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.mk _) (BasedMap.ext fun _ => hs.elim _ _)
  exact ⟨⟨a (Quotient.mk _ (BasedMap.const X.toBasedSpace Z))⟩,
    fun _ => a.surjective.subsingleton.elim _ _⟩

/-- The all-degree ordinary comparison and its naturality, prior to the cofiber comparison. -/
theorem comparisonAll
    (adj : StableModels.Specs.Expected.suspensionSpectrumAdjunctionOmega.{u})
    (D : Family.{u}) :
    ∃ e : Comparison D,
      (∀ X (n : ℕ) f, e X n (classOfMap D X n f) = pullback F₂ n f (D.universal n)) ∧
      (∀ {X Y : BasedCW.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (q : ℤ)
        (x : representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) q),
        e X q (stableLocalization.map (suspensionSpectrumMap f) ≫ x) =
          pullback F₂ q f (e Y q x)) := by
  obtain ⟨eNat, heNat, hNat⟩ := comparisonNonnegative adj D
  let eNeg (X : BasedCW.{u}) (n : ℕ) :
      representedCohomology (convenientSuspensionSpectrum X) (spectrum D) (.negSucc n) ≃
        reducedHC F₂ X.space (.negSucc n) := by
    letI := cohomologyNegative_unique adj D X n
    letI : Nonempty X.space := ⟨X.point⟩
    have h : IsZero (reducedHC F₂ X.space (.negSucc n)) :=
      P202.AlexanderDuality.reducedCohomology_negative F₂ X.space (.negSucc n) (by omega)
    letI : Subsingleton (reducedHC F₂ X.space (.negSucc n)) := ModuleCat.subsingleton_of_isZero h
    letI : Unique (reducedHC F₂ X.space (.negSucc n)) := uniqueOfSubsingleton 0
    exact Equiv.ofUnique _ _
  let e (X : BasedCW.{u}) (q : ℤ) :
      representedCohomology (convenientSuspensionSpectrum X) (spectrum D) q ≃
        reducedHC F₂ X.space q :=
    match q with
    | .ofNat n => eNat X n
    | .negSucc n => eNeg X n
  refine ⟨e, heNat, ?_⟩
  intro X Y f q x
  cases q with
  | ofNat n => exact hNat f n x
  | negSucc n =>
    let : Nonempty X.space := ⟨X.point⟩
    have h := P202.AlexanderDuality.reducedCohomology_negative F₂ X.space (.negSucc n) (by omega)
    exact (ModuleCat.subsingleton_of_isZero h).elim _ _

private theorem eqToHom_cohomology_apply {X Y : BasedSpace.{u}} (h : X = Y)
    (q : ℤ) (x : reducedHC F₂ X.space q) :
    (eqToHom (congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space q) h)) x =
      (congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space q) h ▸ x :
        reducedHC F₂ Y.space q) := by
  cases h
  rfl

private theorem transported_pullback {X X' Y : BasedSpace.{u}} (h : X' = X)
    (f : BasedMap X Y) (q : ℤ) (x : reducedHC F₂ Y.space q) :
    pullback F₂ q (show BasedMap X' Y from h ▸ f) x =
      (eqToHom (congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space q) h.symm))
        (pullback F₂ q f x) := by
  cases h
  rfl

private def suspensionComparison (D : Family.{u}) (e : Comparison D)
    (X Y : BasedCW.{u}) (h : Y.toBasedSpace = suspension X.toBasedSpace) (q : ℤ) :
    representedCohomology (convenientSuspensionSpectrum X) (spectrum D) q ≃
      representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) (q + 1) :=
  (e X q).trans (((D.suspensionIso X q) ≪≫ eqToIso
    (congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space (q + 1)) h.symm)).toLinearEquiv.toEquiv.trans
      (e Y (q + 1)).symm)

private theorem suspensionComparison_commutes (D : Family.{u}) (e : Comparison D)
    (X Y : BasedCW.{u}) (h : Y.toBasedSpace = suspension X.toBasedSpace) (q : ℤ)
    (x : representedCohomology (convenientSuspensionSpectrum X) (spectrum D) q) :
    e Y (q + 1) (suspensionComparison D e X Y h q x) =
      (congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space (q + 1)) h.symm ▸
        (D.suspensionIso X q).hom (e X q x)) := by
  let h' := congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space (q + 1)) h.symm
  let y := (D.suspensionIso X q).hom (e X q x)
  exact ((e Y (q + 1)).apply_symm_apply ((eqToHom h') y)).trans
    (eqToHom_cohomology_apply h.symm (q + 1) y)

private theorem suspensionComparison_onClasses (D : Family.{u}) (e : Comparison D)
    (he : ∀ X (n : ℕ) f, e X n (classOfMap D X n f) = pullback F₂ n f (D.universal n))
    (X Y : BasedCW.{u}) (h : Y.toBasedSpace = suspension X.toBasedSpace) (q : ℤ) :
    IsSuspensionOnClasses D h q (suspensionComparison D e X Y h q) := by
  intro n hq f
  subst q
  change suspensionComparison D e X Y h n (classOfMap D X n f) =
    classOfMap D Y (n + 1) ((D.sigma n).comp (h ▸ suspMap f))
  have hcomp {A B C D : BasedSpace.{u}} (h : A = B) (f : BasedMap B C) (g : BasedMap C D) :
      g.comp (show BasedMap A C from h ▸ f) = (show BasedMap A D from h ▸ g.comp f) := by
    cases h
    rfl
  rw [hcomp h (suspMap f) (D.sigma n)]
  apply (e Y (n + 1 : ℤ)).injective
  let hh := congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space ((n : ℤ) + 1)) h.symm
  let g := (D.sigma n).comp (suspMap f)
  have heq :
      (D.suspensionIso X n).hom (pullback F₂ n f (D.universal n)) =
        pullback F₂ ((n : ℤ) + 1) g (D.universal (n + 1)) := by
    have hnat := congrArg (fun m : reducedHC F₂ (D.K n).space n ⟶
        reducedHC F₂ (suspension X.toBasedSpace).space ((n : ℤ) + 1) =>
        m (D.universal n)) (D.natural f n)
    calc
      _ = pullback F₂ ((n : ℤ) + 1) (suspMap f)
          ((D.suspensionIso (D.K n) n).hom (D.universal n)) := hnat
      _ = pullback F₂ ((n : ℤ) + 1) (suspMap f)
          (pullback F₂ ((n : ℤ) + 1) (D.sigma n) (D.universal (n + 1))) :=
        congrArg (fun z => pullback F₂ ((n : ℤ) + 1) (suspMap f) z)
          (D.universalSuspension n).symm
      _ = _ := (pullback_comp_apply (suspMap f) (D.sigma n) _ _).symm
  calc
    _ = (eqToHom hh) ((D.suspensionIso X n).hom (e X n (classOfMap D X n f))) :=
      (e Y (n + 1 : ℤ)).apply_symm_apply _
    _ = (eqToHom hh) (pullback F₂ ((n : ℤ) + 1) g (D.universal (n + 1))) :=
      congrArg (fun z => (eqToHom hh) z)
        ((congrArg (D.suspensionIso X n).hom (he X n f)).trans heq)
    _ = pullback F₂ ((n : ℤ) + 1) (show BasedMap Y.toBasedSpace (D.K (n + 1)).toBasedSpace from h ▸ g)
          (D.universal (n + 1)) := (transported_pullback h g _ _).symm
    _ = _ := (he Y (n + 1) _).symm

section QuotientCW

open P202.Cellular
open P202.Topology (attachmentPushout continuityTest skeletonLT_mono)

private theorem extendOnDisk {T : Type u} [TopologicalSpace T] [NormalSpace T]
    (C B : Set T) (hC : IsClosed C) (hB : IsClosed B)
    (v : T → ℝ) (w : C(B, ℝ)) (hv : ContinuousOn v C)
    (hh : ∀ z : B, z.val ∈ C → w z = v z) :
    ∃ g : C(T, ℝ), (∀ z : B, g z = w z) ∧ ∀ z ∈ C, g z = v z := by
  classical
  obtain ⟨w', hw'⟩ := ContinuousMap.exists_restrict_eq hB w
  have hw (z : B) : w' z = w z := DFunLike.congr_fun hw' z
  let a := B.piecewise w' v
  have h1 : EqOn a w' B := fun z hz => ite_eq_left hz
  have h2 : EqOn a v C := by
    intro z hz
    by_cases hb : z ∈ B
    · exact (h1 hb).trans ((hw ⟨z, hb⟩).trans (hh ⟨z, hb⟩ hz))
    · exact ite_eq_right hb
  have hcont : ContinuousOn a (B ∪ C) :=
    (w'.continuous.continuousOn.congr h1).union_of_isClosed (hv.congr h2) hB hC
  let va : C(↥(B ∪ C), ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hB.union hC) va
  refine ⟨g, fun z => ?_, fun z hz => ?_⟩
  · exact (DFunLike.congr_fun hg ⟨z, Or.inl z.property⟩).trans ((h1 z.property).trans (hw z))
  · exact (DFunLike.congr_fun hg ⟨z, Or.inr hz⟩).trans (h2 hz)

private theorem extendSkeleton {T : Type u} [TopologicalSpace T] [CWStructure T]
    (C : Set T) (hC : IsClosed C) (v : T → ℝ) (hv : ContinuousOn v C)
    (n : ℕ) (f : C(skeletonLT T n, ℝ)) (hf : ∀ z : skeletonLT T n, z.val ∈ C → f z = v z) :
    ∃ g : C(skeletonLT T (n + 1), ℝ),
      (∀ z, g (oldSkeletonInclusion T n z) = f z) ∧
      ∀ z : skeletonLT T (n + 1), z.val ∈ C → g z = v z := by
  have extDisk (c : Cell T n) :
      ∃ e : C(Disk n, ℝ),
        (∀ z : Sphere n, e (boundaryInclusion n z) = f (attachingMap n c z)) ∧
        ∀ z : Disk n, characteristic T n c z ∈ C → e z = v (characteristic T n c z) := by
    let B : Set (Disk n) := range (boundaryInclusion n)
    have hB : IsClosed B := by
      let : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      exact (isCompact_range (continuous_subtype_val.subtype_mk _)).isClosed
    have hbmem (z : B) : characteristic T n c z ∈ skeletonLT T n := by
      obtain ⟨p, hp⟩ := z.property
      have hh : characteristic T n c z = (attachingMap n c p).val := congrArg (characteristic T n c) hp.symm
      rw [hh]
      exact (attachingMap n c p).property
    let b : C(B, skeletonLT T n) :=
      ⟨fun z => ⟨characteristic T n c z, hbmem z⟩,
        ((characteristic T n c).continuous.comp continuous_subtype_val).subtype_mk hbmem⟩
    obtain ⟨g, hg, hg'⟩ := extendOnDisk ((characteristic T n c) ⁻¹' C) B
      (hC.preimage (characteristic T n c).continuous) hB (v ∘ characteristic T n c)
      (f.comp b) (hv.comp (characteristic T n c).continuous.continuousOn fun _ h => h)
      (fun z hz => hf (b z) hz)
    refine ⟨g, fun z => ?_, hg'⟩
    exact (hg ⟨boundaryInclusion n z, mem_range_self z⟩).trans
      (congrArg f (Subtype.ext rfl))
  choose g hboundary hrestrict using extDisk
  obtain ⟨e, ⟨hold, hnew⟩, _⟩ := attachmentPushout n f g hboundary
  refine ⟨e, hold, ?_⟩
  intro z hz
  obtain ⟨m, hm, c, p, hp⟩ := mem_iUnion.mp z.property |>.imp fun m hm =>
    (mem_iUnion.mp hm).imp fun h hm => (mem_iUnion.mp hm).imp fun c hc => hc
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hm' | heq
  · let y : skeletonLT T n := ⟨z, mem_iUnion₂.mpr ⟨m, hm', mem_iUnion.mpr ⟨c, p, hp⟩⟩⟩
    exact (hold y).trans (hf y hz)
  · subst m
    let p' := interiorInclusion n p
    have he : diskToSkeleton T CWStructure.boundary_lands n c p' = z := Subtype.ext hp
    calc
      e z = e (diskToSkeleton T CWStructure.boundary_lands n c p') := congrArg e he.symm
      _ = g c p' := hnew c p'
      _ = v (characteristic T n c p') := hrestrict c p' (by
        change interiorMap T n c p ∈ C
        rw [hp]
        exact hz)
      _ = v z := congrArg v hp

private theorem extendClosedReal {T : Type u} [TopologicalSpace T] [CWStructure T]
    (C : Set T) (hC : IsClosed C) (v : T → ℝ) (hv : ContinuousOn v C) :
    ∃ f : C(T, ℝ), ∀ x ∈ C, f x = v x := by
  let P (n : ℕ) := { f : C(skeletonLT T n, ℝ) //
    ∀ z : skeletonLT T n, z.val ∈ C → f z = v z }
  let step (n : ℕ) (f : P n) : P (n + 1) :=
    let h := extendSkeleton C hC v hv n f.val f.property
    ⟨h.choose, h.choose_spec.2⟩
  let stages : ∀ n, P n := Nat.rec ⟨ContinuousMap.const _ 0, fun z _ => by
    obtain ⟨m, hm, _⟩ := mem_iUnion₂.mp z.property
    exact (Nat.not_lt_zero m hm).elim⟩ step
  have hstep (n : ℕ) (z : skeletonLT T n) :
      (stages (n + 1)).val (oldSkeletonInclusion T n z) = (stages n).val z :=
    (extendSkeleton C hC v hv n (stages n).val (stages n).property).choose_spec.1 z
  have hcomp (m n : ℕ) (hmn : m ≤ n) (z : skeletonLT T m) :
      (stages n).val ⟨z, skeletonLT_mono hmn z.property⟩ = (stages m).val z := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      exact (hstep n ⟨z, skeletonLT_mono hmn z.property⟩).trans ih
  have hcover (z : T) : ∃ n, z ∈ skeletonLT T n := by
    have hz : z ∈ ⋃ (m : ℕ) (c : Cell T m), openCell T m c := by rw [CWStructure.cover]; trivial
    obtain ⟨m, c, hc⟩ := mem_iUnion₂.mp hz
    exact ⟨m + 1, mem_iUnion₂.mpr ⟨m, Nat.lt_succ_self m, mem_iUnion.mpr ⟨c, hc⟩⟩⟩
  let F (z : T) : ℝ := (stages (hcover z).choose).val ⟨z, (hcover z).choose_spec⟩
  have hF (n : ℕ) (z : skeletonLT T n) : F z = (stages n).val z :=
    (hcomp _ _ (le_max_left (hcover z).choose n) ⟨z, (hcover z).choose_spec⟩).symm.trans
      (hcomp n _ (le_max_right (hcover z).choose n) z)
  refine ⟨⟨F, (continuityTest F).mpr ?_⟩, fun z hz =>
    (stages (hcover z).choose).property ⟨z, (hcover z).choose_spec⟩ hz⟩
  intro n c
  exact ((stages (n + 1)).val.continuous.comp
    ((characteristic T n c).continuous.subtype_mk fun p =>
      (diskToSkeleton T CWStructure.boundary_lands n c p).property)).congr
        (fun p => (hF (n + 1) (diskToSkeleton T CWStructure.boundary_lands n c p)).symm)

open P202Specs.GoodPairQuotient in
private theorem quotient_t2 {X : BasedCW.{u}} (A : BasedPair X) :
    T2Space (quotient A) := by
  classical
  let : T2Space X.toBasedSpace := X.hausdorff
  let := X.cells
  let := JointGeometry.SpaceCofibers.cwStructure X
  let q := quotientMap A
  have separate (x y : X.toBasedSpace) (hx : x ∉ A.subcomplex) (hn : x ≠ y) :
      ∃ U V : Set (quotient A), IsOpen U ∧ IsOpen V ∧ q x ∈ U ∧ q y ∈ V ∧ Disjoint U V := by
    let C : Set X.toBasedSpace := (A.subcomplex : Set X.toBasedSpace) ∪ {y}
    have hC : IsClosed C := A.subcomplex.closed.union isClosed_singleton
    have hxC : x ∉ C := fun h => h.elim hx (fun h => hn h)
    let v : X.toBasedSpace → ℝ := fun z => if z = x then 1 else 0
    have h0 : EqOn v (fun _ => 0) C := by
      intro z hz
      have hne : z ≠ x := fun h => hxC (h ▸ hz)
      exact ite_eq_right hne
    have h1 : EqOn v (fun _ => 1) {x} :=
      fun z hz => ite_eq_left (mem_singleton_iff.mp hz)
    have hc : ContinuousOn v (C ∪ {x}) :=
      (continuous_const.continuousOn.congr h0).union_of_isClosed
        (continuous_const.continuousOn.congr h1) hC isClosed_singleton
    obtain ⟨f, hf⟩ := extendClosedReal (C ∪ {x}) (hC.union isClosed_singleton) v hc
    have f_zero (z : X.toBasedSpace) (hz : z ∈ C) : f z = 0 :=
      (hf z (Or.inl hz)).trans (h0 hz)
    let g : C(quotient A, ℝ) := ⟨Quotient.lift f (by
      intro a b h
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · exact (f_zero a (Or.inl ha)).trans (f_zero b (Or.inl hb)).symm),
      continuous_quot_lift _ f.continuous⟩
    have gx : g (q x) = 1 := (hf x (Or.inr rfl)).trans (h1 rfl)
    have gy : g (q y) = 0 := f_zero y (Or.inr rfl)
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation (show g (q x) ≠ g (q y) by simp [gx, gy])
    exact ⟨g ⁻¹' U, g ⁻¹' V, hU.preimage g.continuous, hV.preimage g.continuous,
      hu, hv, hd.preimage g⟩
  constructor
  intro a b h
  obtain ⟨x, rfl⟩ := P202.GoodPairQuotient.quotientProjection_surjective (pair A) a
  obtain ⟨y, rfl⟩ := P202.GoodPairQuotient.quotientProjection_surjective (pair A) b
  change q x ≠ q y at h
  by_cases hx : x ∈ A.subcomplex
  · have hy : y ∉ A.subcomplex := fun hy => h (Quotient.sound (Or.inr ⟨hx, hy⟩))
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := separate y x hy (ne_of_apply_ne q h.symm)
    exact ⟨V,U,hV,hU,hv,hu,hd.symm⟩
  · exact separate x y hx (ne_of_apply_ne q h)

open private quotientCWStructure collapse_openCell_point
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW
open private cellPartialEquiv cellPartialEquiv_open from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

open P202Specs.GoodPairQuotient in
private def quotientCW {X : BasedCW.{u}} (A : BasedPair X) : BasedCW.{u} := by
  letI := JointGeometry.SpaceCofibers.cwStructure X
  letI : T2Space (quotient A) := quotient_t2 A
  letI : T2Space (quotientSpace (pair A)) := quotient_t2 A
  let P := JointGeometry.SpaceCofibers.toP202Subcomplex X A.subcomplex
  have hP : P.carrier = (A.subcomplex : Set X.toBasedSpace) :=
    JointGeometry.SpaceCofibers.toP202Subcomplex_carrier X _
  let q := quotientProjection (pair A)
  let p := (quotient A).point
  have hq := P202.GoodPairQuotient.quotientProjection_isQuotientMap (pair A)
  have hf (x y : X.toBasedSpace) (h : q x = q y) :
      x = y ∨ (x ∈ P.carrier ∧ y ∈ P.carrier) := by
    rw [hP]
    exact (P202.GoodPairQuotient.quotient_eq_iff (pair A) x y).mp h
  have hp : ∀ x ∈ P.carrier, q x = p := by
    intro x hx
    have hx' : x ∈ (A.subcomplex : Set X.toBasedSpace) := hP ▸ hx
    exact Quotient.sound (Or.inr ⟨hx', A.point_mem⟩)
  have hne : P.carrier.Nonempty := ⟨X.point, hP.symm ▸ A.point_mem⟩
  letI : CWStructure (quotient A) := quotientCWStructure P q p hq hf hp hne
  let cells := JointGeometry.EMSpaces.cwComplexOfCellStructure p
  refine ⟨quotient A, inferInstance, cells, ⟨Sum.inr ⟨rfl⟩, ?_⟩⟩
  change p ∈ cellPartialEquiv p 0 (Sum.inr ⟨rfl⟩) '' Metric.ball 0 1
  rw [cellPartialEquiv_open, collapse_openCell_point P q p hq.continuous]
  exact mem_singleton _

private def subspaceCW {X : BasedCW.{u}} (A : BasedPair X) : BasedCW.{u} := by
  let B := JointGeometry.SpaceCofibers.subcomplexCellular A
  letI : CWStructure (subspace A) := B.cellular
  let cells := JointGeometry.EMSpaces.cwComplexOfCellStructure B.toBasedSpace.point
  refine ⟨subspace A, CWStructure.hausdorff, cells, ?_⟩
  let hx := B.vertex
  obtain ⟨n, hn, c, hc⟩ := mem_iUnion.mp hx |>.imp fun n hn =>
    (mem_iUnion.mp hn).imp fun h hc => (mem_iUnion.mp hc).imp fun c hc => hc
  have hz : n = 0 := by omega
  subst n
  refine ⟨c, ?_⟩
  change B.toBasedSpace.point ∈ cellPartialEquiv B.toBasedSpace.point 0 c '' Metric.ball 0 1
  rwa [cellPartialEquiv_open]

end QuotientCW
section Boundary

open private suspensionBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW

open P202Specs.ChainLES P202Specs.GoodPairQuotient
open JointGeometry.Homology.Specs (Pair reducedCohomologyFunctor reducedHCR)
open JointGeometry.EMSpaces.Specs (IsSuspensionComparison)
open JointGeometry.SpaceCofibers.ConeGeometry
  (coneBaseHomeomorph coneBaseHomeomorph_apply coneContractible comparisonToCone boundaryHomotopy)
open JointGeometry.SpaceCofibers (basedCellular subcomplexCellular goodPair
  reducedQuotientComparison reducedQuotientComparison_projection contractiblePairConnecting)
open JointGeometry.SpaceCofibers.Specs.ConeGeometry (conePair coneBase toSuspension)

open private pairExact coneSuspension coneSuspension_natural comparison_boundary
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalized_suspension_unique (X : BasedCW.{u}) (q : ℤ)
    {s t : reducedHC F₂ X.space q ≅
      reducedHC F₂ (suspension X.toBasedSpace).space (q + 1)}
    (hs : IsSuspensionComparison X q s) (ht : IsSuspensionComparison X q t) : s = t := by
  let A := X.toBasedSpace
  let S := suspension A
  let P := conePair A
  let Q : Pair.{u} := ⟨S.space, {S.point}⟩
  let : T2Space A := X.hausdorff
  let : ContractibleSpace P.space := coneContractible A
  let h := pairExact F₂ P
  obtain ⟨f, b, hf, hb, hs⟩ := hs
  obtain ⟨g, c, hg, hc, ht⟩ := ht
  let B : A.space ≅ P.sub := TopCat.isoOfHomeo (coneBaseHomeomorph A)
  have hb' : b = B.hom := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    exact (hb x).trans (coneBaseHomeomorph_apply A x).symm
  have hc' : c = b := by
    apply TopCat.ext
    intro x
    exact Subtype.ext ((hc x).trans (hb x).symm)
  have hfg : f = g := P202Specs.RelativeSingularChains.PairMap.ext _ _
    (TopCat.ext fun x => (hf x).trans (hg x).symm)
  obtain ⟨v, hv, hs⟩ := hs h
  obtain ⟨w, hw, ht⟩ := ht h
  have hvw : v = w := Iso.ext ((Iso.inv_eq_inv v w).mp (hv.symm.trans hw))
  let left := (reducedCohomologyFunctor F₂ q).map B.hom.op
  let right := v.hom ≫ Foundations.reducedPairCohomologyMap F₂ f (q + 1)
  let δ : reducedHC F₂ P.sub q ⟶ reducedHCR F₂ P (q + 1) := connecting h q (q + 1) (by simp)
  have hs' : left ≫ (s.hom ≫ right) = δ := by
    rw [hb'] at hs
    exact hs
  have ht' : left ≫ (t.hom ≫ right) = δ := by
    rw [hc', hb', ← hfg, ← hvw] at ht
    exact ht
  let : IsIso left := Functor.map_isIso _ (B.hom.op)
  let : IsIso δ := contractiblePairConnecting F₂ P h q
  have : IsIso ((left ≫ s.hom) ≫ right) := by
    rw [Category.assoc, hs']
    infer_instance
  let : IsIso right := IsIso.of_isIso_comp_left (left ≫ s.hom) right
  apply Iso.ext
  exact (cancel_mono right).mp ((cancel_epi left).mp (hs'.trans ht'.symm))

private theorem suspMap_id (X : BasedSpace.{u}) : suspMap (BasedMap.id X) = BasedMap.id _ := by
  apply BasedMap.ext
  intro x
  induction x using Quot.ind
  rfl

open Opposite in
private theorem pullback_id (X : BasedSpace.{u}) (q : ℤ) :
    pullback F₂ q (BasedMap.id X) = 𝟙 (reducedHC F₂ X.space q) :=
  (reducedCohomologyFunctor F₂ q).map_id (op X.space)

private local instance {X : BasedCW.{u}} (A : BasedPair X) :
    T1Space (subcomplexCellular A).toBasedSpace := by
  let : T2Space (subspace A) := (subspaceCW A).hausdorff
  exact inferInstanceAs (T1Space (subspace A))

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pair_suspension_normalized (D : Family.{u}) {X : BasedCW.{u}}
    (A : BasedPair X) (q : ℤ) :
    D.suspensionIso (subspaceCW A) q = coneSuspension F₂ (subcomplexCellular A) q := by
  let B := subspaceCW A
  let : T2Space (subspace A) := B.hausdorff
  let a := basedCellular B
  let b := subcomplexCellular A
  let : T1Space a.toBasedSpace := inferInstanceAs (T1Space (subspace A))
  have h := normalized_suspension_unique B q (D.normalized B q)
    (JointGeometry.EMSpaces.cohomologySuspension_normalized B q)
  have hn := coneSuspension_natural F₂ (A := a) (B := b) (BasedMap.id (subspace A)) q
  change pullback F₂ q (BasedMap.id (subspace A)) ≫
    (coneSuspension F₂ a q).hom = (coneSuspension F₂ b q).hom ≫
      pullback F₂ (q + 1) (suspMap (BasedMap.id (subspace A))) at hn
  rw [suspMap_id, pullback_id, pullback_id, Category.id_comp, Category.comp_id] at hn
  exact h.trans (Iso.ext hn)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem ordinaryComparison_conditional : Expected.ordinaryComparison.{u} := by
  have adj := JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega.{u}
  intro D
  obtain ⟨e, he, hn⟩ := comparisonAll adj D
  refine ⟨e, he, hn, suspensionComparison D e, suspensionComparison_onClasses D e he,
    suspensionComparison_commutes D e, ?_⟩
  intro X A
  let B := subspaceCW A
  let Q := quotientCW A
  let T := suspensionBasedCW B
  let C := comparisonToCone A
  let d : BasedMap Q.toBasedSpace T.toBasedSpace := C.arrow
  refine ⟨B, Q, T, rfl, rfl, rfl, d, boundaryHomotopy A C, ?_⟩
  intro h q
  let v := reducedQuotientComparison F₂ (goodPair A) (q + 1)
  refine ⟨v, reducedQuotientComparison_projection F₂ (goodPair A) (q + 1), ?_⟩
  intro x
  have hd : (D.suspensionIso B q).hom ≫ pullback F₂ (q + 1) d ≫ v.hom =
      connecting h q (q + 1) (by simp) := by
    rw [pair_suspension_normalized D A q]
    exact comparison_boundary F₂ C q
  have hσ : e T (q + 1) (suspensionComparison D e B T rfl q x) =
      (D.suspensionIso B q).hom (e B q x) :=
    suspensionComparison_commutes D e B T rfl q x
  change v.hom (e Q (q + 1) (stableLocalization.map (suspensionSpectrumMap d) ≫
    suspensionComparison D e B T rfl q x)) = connecting h q (q + 1) (by simp) (e B q x)
  calc
    _ = v.hom (pullback F₂ (q + 1) d (e T (q + 1) (suspensionComparison D e B T rfl q x))) :=
      congrArg v.hom (hn d (q + 1) _)
    _ = v.hom (pullback F₂ (q + 1) d ((D.suspensionIso B q).hom (e B q x))) :=
      congrArg (fun z => v.hom (pullback F₂ (q + 1) d z)) hσ
    _ = _ := congrArg (fun f : reducedHC F₂ B.space q ⟶ reducedHCR F₂ (pair A) (q + 1) =>
      f (e B q x)) hd

/-- The normalized ordinary comparison preserves the stable Hom sum. -/
theorem ordinaryComparisonAdditive : Expected.ordinaryComparisonAdditive.{u} := by
  intro D
  obtain ⟨e, he⟩ := ordinaryComparison_conditional D
  obtain ⟨s, hs, hcomm, _⟩ := he.2.2
  refine ⟨e, he, ?_⟩
  intro P X q
  let _ : Preadditive stableCategory.{u} := P
  cases q with
  | ofNat n =>
    intro x y
    let Y := suspensionBasedCW X
    obtain ⟨a, ha⟩ := StableSuspension.existsAddEquiv P D X Y rfl n
    have surj := (comparisonNat JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega
      D X n).choose_spec.2
    have agree (z : representedCohomology (convenientSuspensionSpectrum X) (spectrum D) n) :
        s X Y rfl n z = a z := by
      obtain ⟨f, rfl⟩ := surj z
      exact (hs X Y rfl n n rfl f).trans (ha n rfl f).symm
    let ordinarySuspension := (D.suspensionIso X n).toLinearEquiv
    have commute (z : representedCohomology (convenientSuspensionSpectrum X) (spectrum D) n) :
        ordinarySuspension (e X n z) = e Y ((n : ℤ) + 1) (a z) :=
      (hcomm X Y rfl n z).symm.trans (congrArg (e Y ((n : ℤ) + 1)) (agree z))
    change e X (n : ℤ) (x + y) = e X (n : ℤ) x + e X (n : ℤ) y
    apply ordinarySuspension.injective
    rw [ordinarySuspension.map_add, commute (x + y), commute x, commute y, a.map_add]
    exact SuspensionPinch.preservesAdd D e he P X Y rfl (n + 1) (a x) (a y)
  | negSucc n =>
    intro x y
    let : Nonempty X.space := ⟨X.point⟩
    have h := P202.AlexanderDuality.reducedCohomology_negative F₂ X.space (.negSucc n) (by omega)
    exact (ModuleCat.subsingleton_of_isZero h).elim _ _

end Boundary
section OrbitShifts

-- An isomorphism at every successor step lets a component at zero determine
-- a section in both directions.
private def extendAlongIntegers {A : ℤ → Type*} (step : ∀ n, A n ≃ A (n + 1))
    (a : A 0) (n : ℤ) : A n :=
  n.inductionOn' 0 a (fun i _ z => step i z)
    (fun i _ z => (step (i - 1)).symm ((sub_add_cancel i 1).symm ▸ z))

private theorem extendAlongIntegers_zero {A : ℤ → Type*}
    (step : ∀ n, A n ≃ A (n + 1)) (a : A 0) : extendAlongIntegers step a 0 = a :=
  Int.inductionOn'_self

private theorem extendAlongIntegers_succ {A : ℤ → Type*}
    (step : ∀ n, A n ≃ A (n + 1)) (a : A 0) (n : ℤ) :
    extendAlongIntegers step a (n + 1) = step n (extendAlongIntegers step a n) := by
  by_cases h : 0 ≤ n
  · exact Int.inductionOn'_add_one h
  · have t : n + 1 ≤ 0 := by omega
    have hrec : ∀ i ≤ (0 : ℤ), extendAlongIntegers step a (i - 1) =
        (step (i - 1)).symm ((sub_add_cancel i 1).symm ▸ extendAlongIntegers step a i) :=
      fun _ hi => Int.inductionOn'_sub_one hi
    have hn := hrec (n + 1) t
    have e : n + 1 - 1 = n := add_sub_cancel_right n 1
    have hcast : ∀ (j : ℤ) (hj : j = n) (x : A (n + 1)),
        (hj ▸ (step j).symm
          ((congrArg (fun k : ℤ => k + 1) hj).symm ▸ x) : A n) =
            (step n).symm x := by
      rintro _ rfl _
      rfl
    have hh : (e ▸ extendAlongIntegers step a (n + 1 - 1) : A n) =
        (step n).symm (extendAlongIntegers step a (n + 1)) := by
      rw [hn]
      exact hcast _ e _
    have hd : (e ▸ extendAlongIntegers step a (n + 1 - 1) : A n) =
        extendAlongIntegers step a n := by
      generalize n + 1 - 1 = m at e ⊢
      cases e
      rfl
    exact (step n).symm.injective (by rw [Equiv.symm_apply_apply, ← hh, hd])

/-- Two-sided sequences whose successor is specified by an autoequivalence. -/
private structure ShiftOrbit {C : Type*} [Category* C] (e : C ≌ C) where
  stage : ℤ → C
  advance (n : ℤ) : e.functor.obj (stage n) ≅ stage (n + 1)

namespace ShiftOrbit

variable {C : Type*} [Category* C] {e : C ≌ C}

private structure Map (X Y : ShiftOrbit e) where
  level (n : ℤ) : X.stage n ⟶ Y.stage n
  commute (n : ℤ) :
    e.functor.map (level n) ≫ (Y.advance n).hom =
      (X.advance n).hom ≫ level (n + 1)

@[ext] private theorem Map.ext' {X Y : ShiftOrbit e} {f g : Map X Y}
    (h : ∀ n, f.level n = g.level n) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private instance : Category (ShiftOrbit e) where
  Hom := Map
  id X := ⟨fun _ => 𝟙 _, fun _ => by simp⟩
  comp f g := ⟨fun n => f.level n ≫ g.level n, fun n => by
    rw [Functor.map_comp, Category.assoc, g.commute, ← Category.assoc,
      f.commute, Category.assoc]⟩
  id_comp _ := Map.ext' fun _ => Category.id_comp _
  comp_id _ := Map.ext' fun _ => Category.comp_id _
  assoc _ _ _ := Map.ext' fun _ => Category.assoc _ _ _

private abbrev level {X Y : ShiftOrbit e} (f : X ⟶ Y) (n : ℤ) :
    X.stage n ⟶ Y.stage n := Map.level f n

private def advanceHom (X Y : ShiftOrbit e) (n : ℤ) :
    (X.stage n ⟶ Y.stage n) ≃ (X.stage (n + 1) ⟶ Y.stage (n + 1)) :=
  e.fullyFaithfulFunctor.homEquiv.trans
    ((Y.advance n).homToEquiv.trans (X.advance n).homFromEquiv)

private theorem advanceHom_level {X Y : ShiftOrbit e} (f : X ⟶ Y) (n : ℤ) :
    advanceHom X Y n (level f n) = level f (n + 1) := by
  change (X.advance n).inv ≫ (e.functor.map (level f n) ≫ (Y.advance n).hom) = _
  rw [Map.commute f n, Iso.inv_hom_id_assoc]

private abbrev atStage (e : C ≌ C) (n : ℤ) : ShiftOrbit e ⥤ C where
  obj X := X.stage n
  map f := level f n

private def atZeroFullyFaithful (e : C ≌ C) : (atStage e 0).FullyFaithful where
  preimage {X Y} a := ⟨extendAlongIntegers (advanceHom X Y) a, fun n => by
    rw [extendAlongIntegers_succ]
    change _ = (X.advance n).hom ≫ (X.advance n).inv ≫ _
    rw [Iso.hom_inv_id_assoc]
    rfl⟩
  map_preimage {X Y} a := by
    change extendAlongIntegers (advanceHom X Y) a 0 = a
    exact extendAlongIntegers_zero _ _
  preimage_map {X Y} f := by
    apply Map.ext'
    intro n
    change extendAlongIntegers (advanceHom X Y) (level f 0) n = level f n
    induction n using Int.induction_on with
    | zero => exact extendAlongIntegers_zero _ _
    | succ n ih => rw [extendAlongIntegers_succ, ih, advanceHom_level]
    | pred n ih =>
      apply (advanceHom X Y (-(n : ℤ) - 1)).injective
      rw [← extendAlongIntegers_succ, advanceHom_level, sub_add_cancel]
      exact ih

private def iterateStages (e : C ≌ C) (X : C) (n : ℤ) : C :=
  n.inductionOn' 0 X (fun _ _ => e.functor.obj) (fun _ _ => e.inverse.obj)

private def orbitOf (e : C ≌ C) (X : C) : ShiftOrbit e where
  stage := iterateStages e X
  advance n :=
    if h : 0 ≤ n then
      (eqToIso (Int.inductionOn'_add_one h : iterateStages e X (n + 1) =
        e.functor.obj (iterateStages e X n))).symm
    else
      let hn : n + 1 ≤ 0 := by omega
      let hstep : iterateStages e X n = e.inverse.obj (iterateStages e X (n + 1)) := calc
        iterateStages e X n = iterateStages e X (n + 1 - 1) :=
          congrArg (iterateStages e X) (add_sub_cancel_right n 1).symm
        _ = _ := Int.inductionOn'_sub_one hn
      e.functor.mapIso (eqToIso hstep) ≪≫ e.counitIso.app _

private instance (e : C ≌ C) : (atStage e 0).IsEquivalence where
  faithful := (atZeroFullyFaithful e).faithful
  full := (atZeroFullyFaithful e).full
  essSurj := ⟨fun X => ⟨orbitOf e X, ⟨eqToIso (Int.inductionOn'_self :
    iterateStages e X 0 = X)⟩⟩⟩

private theorem level_eqToHom {X Y : ShiftOrbit e} (h : X = Y) (n : ℤ) :
    level (eqToHom h) n = eqToHom (congrArg (fun A => A.stage n) h) := by
  cases h
  rfl

private abbrev reindexObj (f : ℤ → ℤ) (hf : ∀ n, f (n + 1) = f n + 1)
    (X : ShiftOrbit e) : ShiftOrbit e where
  stage n := X.stage (f n)
  advance n := X.advance (f n) ≪≫ eqToIso (congrArg X.stage (hf n).symm)

private def reindex (e : C ≌ C) (f : ℤ → ℤ)
    (hf : ∀ n, f (n + 1) = f n + 1) : ShiftOrbit e ⥤ ShiftOrbit e where
  obj := reindexObj f hf
  map {X Y} a := ⟨fun n => level a (f n), fun n => by
    simp only [reindexObj, Iso.trans_hom, eqToIso.hom]
    rw [← Category.assoc, Map.commute a (f n), Category.assoc,
      eqToHom_naturality (level a) (hf n).symm, ← Category.assoc]⟩
  map_id _ := Map.ext' fun _ => rfl
  map_comp _ _ := Map.ext' fun _ => rfl

private theorem reindex_id_obj (X : ShiftOrbit e) :
    reindexObj id (fun _ => rfl) X = X := by
  cases X with
  | mk stage advance =>
    have h : (fun n => advance n ≪≫ eqToIso (rfl : stage (n + 1) = stage (n + 1))) =
        advance := by
      funext n
      simp
    change ShiftOrbit.mk stage _ = ShiftOrbit.mk stage advance
    exact congrArg (ShiftOrbit.mk stage) h

private theorem reindex_id (e : C ≌ C) : reindex e id (fun _ => rfl) = 𝟭 (ShiftOrbit e) := by
  refine CategoryTheory.Functor.ext reindex_id_obj fun X Y a => ?_
  apply Map.ext'
  intro n
  change level a n = level (eqToHom (reindex_id_obj X)) n ≫
    level a n ≫ level (eqToHom (reindex_id_obj Y).symm) n
  rw [level_eqToHom (reindex_id_obj X) n, level_eqToHom (reindex_id_obj Y).symm n,
    eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem reindex_comp_obj (f g : ℤ → ℤ)
    (hf : ∀ n, f (n + 1) = f n + 1) (hg : ∀ n, g (n + 1) = g n + 1)
    (X : ShiftOrbit e) :
    reindexObj (f ∘ g) (fun n => (congrArg f (hg n)).trans (hf (g n))) X =
      reindexObj g hg (reindexObj f hf X) := by
  unfold reindexObj
  congr 1
  funext n
  simp only [Function.comp_apply, Iso.trans_assoc, eqToIso_trans]

private theorem reindex_comp (e : C ≌ C) (f g : ℤ → ℤ)
    (hf : ∀ n, f (n + 1) = f n + 1) (hg : ∀ n, g (n + 1) = g n + 1) :
    reindex e (f ∘ g) (fun n => (congrArg f (hg n)).trans (hf (g n))) =
      reindex e f hf ⋙ reindex e g hg := by
  refine CategoryTheory.Functor.ext (reindex_comp_obj f g hf hg) fun X Y a => ?_
  apply Map.ext'
  intro n
  change level a (f (g n)) =
    level (eqToHom (reindex_comp_obj f g hf hg X)) n ≫
      level a (f (g n)) ≫ level (eqToHom (reindex_comp_obj f g hf hg Y).symm) n
  rw [level_eqToHom (reindex_comp_obj f g hf hg X) n,
    level_eqToHom (reindex_comp_obj f g hf hg Y).symm n,
    eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private def translate (e : C ≌ C) (q : ℤ) : ShiftOrbit e ⥤ ShiftOrbit e :=
  reindex e (fun n => q + n) (fun n => (add_assoc q n 1).symm)

private theorem reindex_congr (e : C ≌ C) {f g : ℤ → ℤ} (h : f = g)
    (hf : ∀ n, f (n + 1) = f n + 1) (hg : ∀ n, g (n + 1) = g n + 1) :
    reindex e f hf = reindex e g hg := by
  cases h
  rfl

private theorem translate_zero (e : C ≌ C) : translate e 0 = 𝟭 (ShiftOrbit e) := by
  unfold translate
  exact (reindex_congr e (funext fun n => zero_add n) _ _).trans (reindex_id e)

private theorem translate_add (e : C ≌ C) (q r : ℤ) :
    translate e (q + r) = translate e q ⋙ translate e r := by
  unfold translate
  exact (reindex_congr e (funext (add_assoc q r)) _ _).trans (reindex_comp e _ _ _ _)

-- Reindexing gives equality of functors for the shift laws, so its
-- coherence maps are the isomorphisms induced by those equalities.
private def translationShift (e : C ≌ C) : ShiftMkCore (ShiftOrbit e) ℤ where
  F := translate e
  zero := eqToIso (translate_zero e)
  add q r := eqToIso (translate_add e q r)
  assoc_hom_app q r s X := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]
  zero_add_hom_app n X := by
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_map, eqToHom_trans]
  add_zero_hom_app n X := by
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_trans]

private instance (e : C ≌ C) : HasShift (ShiftOrbit e) ℤ :=
  hasShiftMk _ _ (translationShift e)

private abbrev evaluationEquivalence (e : C ≌ C) : ShiftOrbit e ≌ C :=
  (atStage e 0).asEquivalence

private def transportedFunctor (e : C ≌ C) (q : ℤ) : C ⥤ C :=
  let a := evaluationEquivalence e
  (a.inverse ⋙ translate e q) ⋙ a.functor

private def transportedFunctorIso (e : C ≌ C) (q : ℤ) :
    atStage e 0 ⋙ transportedFunctor e q ≅ shiftFunctor (ShiftOrbit e) q ⋙ atStage e 0 := by
  let a := evaluationEquivalence e
  change a.functor ⋙ ((a.inverse ⋙ translate e q) ⋙ a.functor) ≅
    translate e q ⋙ a.functor
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight a.unitIso.symm _ ≪≫ Functor.leftUnitor _) _

-- Evaluation at zero carries the translation action back to the category
-- with the original suspension equivalence.
@[instance_reducible] private def transportedShift (e : C ≌ C) : HasShift C ℤ :=
  HasShift.induced (atStage e 0) ℤ (transportedFunctor e) (transportedFunctorIso e)

private def evaluationPositive (e : C ≌ C) :
    translate e 1 ⋙ atStage e 0 ≅ atStage e 0 ⋙ e.functor :=
  NatIso.ofComponents (fun X => (X.advance 0).symm) (fun {X Y} f => by
    change level f (0 + 1) ≫ (Y.advance 0).inv = (X.advance 0).inv ≫ e.functor.map (level f 0)
    apply (cancel_mono (Y.advance 0).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, Map.commute f 0, Iso.inv_hom_id_assoc])

private def evaluationNegative (e : C ≌ C) :
    translate e (-1) ⋙ atStage e 0 ≅ atStage e 0 ⋙ e.inverse :=
  NatIso.ofComponents
    (fun X => by
      change X.stage (-1) ≅ e.inverse.obj (X.stage 0)
      exact e.unitIso.app (X.stage (-1)) ≪≫ e.inverse.mapIso (X.advance (-1)))
    (fun {X Y} f => by
      change level f (-1) ≫ e.unit.app (Y.stage (-1)) ≫ e.inverse.map (Y.advance (-1)).hom =
        (e.unit.app (X.stage (-1)) ≫ e.inverse.map (X.advance (-1)).hom) ≫
          e.inverse.map (level f ((-1 : ℤ) + 1))
      have hu := e.unit.naturality_assoc (level f (-1)) (e.inverse.map (Y.advance (-1)).hom)
      simp only [Functor.id_map, Functor.comp_map] at hu
      rw [hu, Category.assoc, ← e.inverse.map_comp, Map.commute f (-1), e.inverse.map_comp])

private def transportedStepIso (e : C ≌ C) (q : ℤ) (F : C ⥤ C)
    (i : translate e q ⋙ atStage e 0 ≅ atStage e 0 ⋙ F) :
    letI := transportedShift e
    shiftFunctor C q ≅ F := by
  let a := evaluationEquivalence e
  change (a.inverse ⋙ translate e q) ⋙ a.functor ≅ F
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a.counitIso _ ≪≫
    Functor.leftUnitor _

end ShiftOrbit

end OrbitShifts

section ShiftDescent

private def functorPower {C : Type*} [Category* C] (F : C ⥤ C) :
    ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => functorPower F n ⋙ F

private def functorPowerComparison {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ C} {T : D ⥤ D} {L : C ⥤ D} (h : F ⋙ L ≅ L ⋙ T) :
    ∀ n : ℕ, functorPower F n ⋙ L ≅ L ⋙ functorPower T n
  | 0 => L.leftUnitor ≪≫ L.rightUnitor.symm
  | n + 1 => Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (functorPower F n) h ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (functorPowerComparison h n) T ≪≫
      Functor.associator _ _ _

private theorem functorPower_obj {C : Type*} [Category* C] {T : Type*} (F : C ⥤ C)
    (g : T → T) (forgetObj : C → T) (h : ∀ X, forgetObj (F.obj X) = g (forgetObj X))
    (n : ℕ) (X : C) : forgetObj ((functorPower F n).obj X) = g^[n] (forgetObj X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change forgetObj (F.obj ((functorPower F n).obj X)) = _
    exact (h _).trans (congrArg g ih)

private def functorPowerShiftIso {C : Type*} [Category* C] [HasShift C ℤ]
    {F : C ⥤ C} {a : ℤ} (i : F ≅ shiftFunctor C a) :
    ∀ n : ℕ, functorPower F n ≅ shiftFunctor C ((n : ℤ) * a)
  | 0 => (shiftFunctorZero' C _ (by simp)).symm
  | n + 1 =>
    Functor.isoWhiskerRight (functorPowerShiftIso i n) F ≪≫
      Functor.isoWhiskerLeft _ i ≪≫
      (shiftFunctorAdd' C _ _ _ (by simp [add_mul])).symm

private def powerShiftObjectIso [HasShift stableCategory.{u} ℤ]
    {F : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}} {a : ℤ}
    (i : F ⋙ stableLocalization ≅ stableLocalization ⋙ shiftFunctor stableCategory a)
    (n : ℕ) (E : ConvenientSpectrum.{u}) :
    stableLocalization.obj ((functorPower F n).obj E) ≅ (stableLocalization.obj E)⟦(n : ℤ) * a⟧ :=
  (functorPowerComparison i n ≪≫
    Functor.isoWhiskerLeft stableLocalization (functorPowerShiftIso (.refl _) n)).app E

/-- The stable suspension equivalence gives coherent shifts with the specified
forward and backward point-set models. -/
theorem existsShiftModel : Nonempty ShiftModel.{u} := by
  obtain ⟨_, T, U, _, ht, hu, _, htm, hum, e, _, ⟨α⟩, ⟨β⟩⟩ :=
    JointGeometry.StableModels.suspensionShiftEquivalence.{u}
  let : HasShift stableCategory.{u} ℤ := ShiftOrbit.transportedShift e
  let t : T ⋙ stableLocalization ≅ stableLocalization ⋙ shiftFunctor stableCategory (1 : ℤ) :=
    α ≪≫ Functor.isoWhiskerLeft stableLocalization
      (ShiftOrbit.transportedStepIso e 1 _ (ShiftOrbit.evaluationPositive e)).symm
  let b : U ⋙ stableLocalization ≅ stableLocalization ⋙ shiftFunctor stableCategory (-1 : ℤ) :=
    β ≪≫ Functor.isoWhiskerLeft stableLocalization
      (ShiftOrbit.transportedStepIso e (-1) _ (ShiftOrbit.evaluationNegative e)).symm
  refine ⟨⟨inferInstance, T, U, ht, hu, @htm, @hum, t, b, ?_⟩⟩
  intro q E
  cases q with
  | ofNat n =>
    have h : (functorPower T n).obj E = convenientShift (Int.ofNat n) E :=
      ObjectProperty.FullSubcategory.ext
        (functorPower_obj T forwardShift (fun E => E.obj) ht n E)
    exact eqToIso (congrArg stableLocalization.obj h.symm) ≪≫ powerShiftObjectIso t n E ≪≫
      eqToIso (congrArg (fun j : ℤ => (stableLocalization.obj E)⟦j⟧) (mul_one (n : ℤ)))
  | negSucc n =>
    have h : (functorPower U (n + 1)).obj E = convenientShift (Int.negSucc n) E :=
      ObjectProperty.FullSubcategory.ext
        (functorPower_obj U backwardShift (fun E => E.obj) hu (n + 1) E)
    have hn : ((n + 1 : ℕ) : ℤ) * (-1) = Int.negSucc n := by omega
    exact eqToIso (congrArg stableLocalization.obj h.symm) ≪≫
      powerShiftObjectIso b (n + 1) E ≪≫
      eqToIso (congrArg (fun j : ℤ => (stableLocalization.obj E)⟦j⟧) hn)

end ShiftDescent

section Operations

private theorem shiftedComp_cast {C : Type*} [Category* C] [HasShift C ℤ]
    {X Y Z : C} {a b c : ℤ} (x : ShiftedHom X Y a) (y : ShiftedHom Y Z b)
    (h : b + a = c) : (h ▸ x.comp y rfl : ShiftedHom X Z c) = x.comp y h := by
  cases h
  rfl

/-- Once additive stable shifts and the exponent of the identity of H are known,
the componentwise algebra and module operations follow from shifted composition. -/
theorem operations_of_preadditiveShift (S : ShiftModel.{u}) [Preadditive stableCategory.{u}]
    (additive : letI := S.shift
      ∀ q : ℤ, (shiftFunctor stableCategory q).Additive)
    (twoId : ∀ D : Family.{u}, (2 : ℕ) • (𝟙 (stableLocalization.obj (spectrum D))) = 0) :
    Expected.operations.{u} := by
  refine ⟨S, fun D => ?_⟩
  let : HasShift stableCategory.{u} ℤ := S.shift
  let (q : ℤ) : (shiftFunctor stableCategory q).Additive := additive q
  let H := stableLocalization.obj (spectrum D)
  let G (E : ConvenientSpectrum.{u}) (q : ℤ) : AddCommGroup (ShiftedClass S D E q) :=
    inferInstanceAs (AddCommGroup (stableLocalization.obj E ⟶ H⟦q⟧))
  have htwo (E : ConvenientSpectrum.{u}) (q : ℤ) (x : ShiftedClass S D E q) :
      (2 : ℕ) • x = 0 := by
    let F := shiftFunctor stableCategory q
    have h : (2 : ℕ) • (𝟙 (F.obj H)) = 0 := by
      rw [← F.map_id, ← Functor.map_nsmul, twoId D, Functor.map_zero]
    calc
      (2 : ℕ) • x = x ≫ ((2 : ℕ) • (𝟙 (F.obj H))) := by
        rw [Preadditive.comp_nsmul, Category.comp_id]
      _ = 0 := by rw [h, Limits.comp_zero]
  let V (E : ConvenientSpectrum.{u}) (q : ℤ) : Module F₂ (ShiftedClass S D E q) :=
    AddCommGroup.zmodModule (htwo E q)
  refine ⟨G, V, ?_, ?_, ?_, ?_, ?_⟩
  · intro E F q f x y
    simp only [Preadditive.comp_add]
  · intro E p q
    let := V E q
    let := V (spectrum D) p
    let := V E (p + q)
    let L (a : ShiftedClass S D (spectrum D) p) :
        ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p + q) :=
      (AddMonoidHom.mk' (operationAction S D a)
        (fun x y => ShiftedHom.add_comp x y a (rfl : p + q = p + q))).toZModLinearMap 2
    let b : ShiftedClass S D (spectrum D) p →ₗ[F₂]
        ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p + q) :=
      (AddMonoidHom.mk' L (fun a b => LinearMap.ext fun x =>
        ShiftedHom.comp_add x a b (rfl : p + q = p + q))).toZModLinearMap 2
    exact ⟨b, fun _ _ => rfl⟩
  · intro E q x
    exact (shiftedComp_cast x (operationUnit S D) (zero_add q)).trans
      (ShiftedHom.comp_mk₀_id x 0 rfl)
  · intro p a
    exact (shiftedComp_cast (operationUnit S D) a (add_zero p)).trans
      (ShiftedHom.mk₀_id_comp 0 rfl a)
  · intro E p q r a b x
    refine (shiftedComp_cast x (operationAction S D a b) (add_assoc p q r)).trans ?_
    exact (ShiftedHom.comp_assoc x b a rfl rfl (add_assoc p q r)).symm

/-- The algebra of stable mod-two operations and its action on cohomology. -/
theorem operations_conditional
    (twoId : JointGeometry.EM.CharacteristicTwo.Specs.Expected.twoId.{u}) :
    Expected.operations.{u} := by
  obtain ⟨S⟩ := existsShiftModel.{u}
  let : Preadditive stableCategory.{u} := Classical.choice StablePreadditivity.existsPreadditive.{u}
  let : HasBinaryProducts stableCategory.{u} := SpectrumProducts.stableHasBinaryProducts
  refine operations_of_preadditiveShift S ?_ (@twoId inferInstance)
  let := S.shift
  intro q
  exact Functor.additive_of_preserves_binary_products (shiftFunctor stableCategory q)

end Operations
end JointGeometry.EM

universe v8_closure_27ec393816bfb0ac_u0
theorem _root_.«JointGeometry».«EM».«existsFamily» : _root_.«JointGeometry».«EM».«Specs».«Expected».«existsFamily».{v8_closure_27ec393816bfb0ac_u0} :=
  @_root_.«JointGeometry».«EM».«existsFamily_conditional».{v8_closure_27ec393816bfb0ac_u0}
theorem _root_.«JointGeometry».«EM».«operations» : _root_.«JointGeometry».«EM».«Specs».«Expected».«operations».{v8_closure_27ec393816bfb0ac_u0} :=
  @_root_.«JointGeometry».«EM».«operations_conditional».{v8_closure_27ec393816bfb0ac_u0} (@_root_.«JointGeometry».«EM».«CharacteristicTwo».«twoId».{v8_closure_27ec393816bfb0ac_u0})
theorem _root_.«JointGeometry».«EM».«ordinaryComparison» : _root_.«JointGeometry».«EM».«Specs».«Expected».«ordinaryComparison».{v8_closure_27ec393816bfb0ac_u0} :=
  @_root_.«JointGeometry».«EM».«ordinaryComparison_conditional».{v8_closure_27ec393816bfb0ac_u0}
theorem _root_.«JointGeometry».«EM».«stableHomotopy» : _root_.«JointGeometry».«EM».«Specs».«Expected».«stableHomotopy».{v8_closure_27ec393816bfb0ac_u0} :=
  @_root_.«JointGeometry».«EM».«stableHomotopy_conditional».{v8_closure_27ec393816bfb0ac_u0}
