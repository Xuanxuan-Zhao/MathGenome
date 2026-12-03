import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.QuillenResolution
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.AdmissibleResolutionLength
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.ShortResolutionComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredNerves
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ULift
import Mathlib.Topology.Homotopy.HSpaces

/-! The resolution filtration and its comparison on the Q-nerve. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace KTheoryFoundations.Resolution

open Specs.D02Short
open QuillenCategory

universe u

open private classifyingMap classifyingMap_comp classifyingMap_id
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private weak_of_homotopic from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
open private qMap_injective loopMap_weak from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.ShortResolutionComparison

private theorem weak_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)}
    (hf : Topology.IsWeakEquivalence f) (hg : Topology.IsWeakEquivalence g) :
    Topology.IsWeakEquivalence (g.comp f) :=
  (Topology.whiteheadCompatibility _).mpr
    (P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility _).mp hf) ((Topology.whiteheadCompatibility _).mp hg))

private theorem weak_bq_unpointed
    {E D : Type u} [SmallCategory E] [SmallCategory D] [Preadditive E] [Preadditive D]
    [HasFiniteBiproducts E] [HasFiniteBiproducts D]
    {A : ExactStructure E} {B : ExactStructure D} {F : E ⥤ D}
    (hF : A.IsExactFunctor B F) (h : Topology.IsWeakEquivalence (QuillenKSpace.bqMap hF).map) :
    Topology.IsWeakEquivalence (classifyingMap (QuillenCategory.map hF)) :=
  weak_of_homotopic ⟨(QuillenKSpace.bqMap_pointing hF).choose.symm⟩ h

open private zeroToIdentityConflation from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.AdmissibleResolutions
open private lengthContainsZero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.AdmissibleResolutionLength

section LoopHomotopy

open scoped unitInterval

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b c d : X}

private def appendPath (a : X) (p : Path b c) : C(Path a b, Path a c) :=
  ⟨fun q ↦ q.trans p, Path.continuous_trans.comp (continuous_id.prodMk continuous_const)⟩

private def reversePath (a b : X) : Path a b ≃ₜ Path b a where
  toFun := Path.symm
  invFun := Path.symm
  left_inv := Path.symm_symm
  right_inv := Path.symm_symm
  continuous_toFun := Path.continuous_symm
  continuous_invFun := Path.continuous_symm

private def prependPath (c : X) (p : Path a b) : C(Path b c, Path a c) :=
  (((reversePath c a : Path c a ≃ₜ Path a c) : C(Path c a, Path a c)).comp
    (appendPath c p.symm)).comp (reversePath b c : C(Path b c, Path c b))

private theorem prependPath_apply (p : Path a b) (q : Path b c) :
    prependPath c p q = p.trans q := by
  change (q.symm.trans p.symm).symm = _
  rw [Path.trans_symm, Path.symm_symm, Path.symm_symm]

private theorem appendPath_refl :
    (appendPath a (Path.refl b)).Homotopic (ContinuousMap.id _) :=
  ⟨⟨⟨fun z ↦ Path.delayReflRight z.1 z.2, Path.continuous_delayReflRight⟩,
    Path.delayReflRight_zero, Path.delayReflRight_one⟩⟩

private theorem prependPath_refl :
    (prependPath b (Path.refl a)).Homotopic (ContinuousMap.id _) :=
  ⟨⟨⟨fun z ↦ Path.delayReflLeft z.1 z.2, Path.continuous_delayReflLeft⟩,
    fun q ↦ (Path.delayReflLeft_zero q).trans (prependPath_apply _ _).symm,
    Path.delayReflLeft_one⟩⟩

private theorem appendPath_homotopic {p q : Path b c} (H : p.Homotopy q) :
    (appendPath a p).Homotopic (appendPath a q) := by
  have hc : Continuous H.eval := Path.continuous_uncurry_iff.mp H.continuous
  exact ⟨⟨⟨fun z ↦ z.2.trans (H.eval z.1),
    Path.continuous_trans.comp (continuous_snd.prodMk (hc.comp continuous_fst))⟩,
    fun w ↦ congrArg w.trans H.eval_zero, fun w ↦ congrArg w.trans H.eval_one⟩⟩

private theorem appendPath_assoc (p : Path b c) (q : Path c d) :
    ((appendPath a q).comp (appendPath a p)).Homotopic (appendPath a (p.trans q)) := by
  let r : I → I := fun t ↦
    ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
  have hr : Continuous r := Path.Homotopy.continuous_transAssocReparamAux.subtype_mk _
  let H (w : Path a b) := Path.Homotopy.reparam (w.trans (p.trans q)) r hr
    (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one)
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun z ↦ (H z.2).eval z.1, ?_⟩, fun w ↦ (H w).eval_zero, ?_⟩⟩
  · apply Path.continuous_uncurry_iff.mp
    let t : (I × Path a b) × I → I := fun z ↦
      ⟨((σ z.1.1 : I) : ℝ) * (z.2 : ℝ) + (z.1.1 : ℝ) * (r z.2 : ℝ),
        show ((σ z.1.1 : I) : ℝ) • (z.2 : ℝ) + (z.1.1 : ℝ) • (r z.2 : ℝ) ∈ I from
          convex_Icc _ _ z.2.2 (r z.2).2 (by unit_interval) (by unit_interval) (by simp)⟩
    have ht : Continuous t := by
      apply Continuous.subtype_mk
      change Continuous (fun z : (I × Path a b) × I ↦
        ((σ z.1.1 : I) : ℝ) * (z.2 : ℝ) + (z.1.1 : ℝ) * (r z.2 : ℝ))
      fun_prop
    change Continuous (fun z : (I × Path a b) × I ↦ (z.1.2.trans (p.trans q)) (t z))
    exact ((appendPath a (p.trans q)).continuous.comp (continuous_snd.comp continuous_fst)).eval ht
  · intro w
    exact (H w).eval_one.trans (Path.Homotopy.trans_assoc_reparam w p q).symm

private theorem appendPath_cancel (p : Path b c) :
    ((appendPath a p.symm).comp (appendPath a p)).Homotopic (ContinuousMap.id _) :=
  (appendPath_assoc p p.symm).trans
    ((appendPath_homotopic (Path.Homotopy.reflTransSymm p).symm).trans appendPath_refl)

private theorem appendPath_hasInverse (p : Path b c) :
    P202Specs.Topology.HasHomotopyInverse (appendPath a p) :=
  ⟨appendPath a p.symm, appendPath_cancel p,
    by simpa only [Path.symm_symm] using appendPath_cancel (a := a) p.symm⟩

private theorem prependPath_hasInverse (p : Path a b) :
    P202Specs.Topology.HasHomotopyInverse (prependPath c p) :=
  P202.Topology.homotopyInverse_comp _ _
    (P202.Topology.homeomorph_hasHomotopyInverse (reversePath b c))
    (P202.Topology.homotopyInverse_comp _ _ (appendPath_hasInverse p.symm)
      (P202.Topology.homeomorph_hasHomotopyInverse (reversePath c a)))

private def transportLoop (p : Path a b) : C(Path a a, Path b b) :=
  (appendPath b p).comp (prependPath a p.symm)

private theorem transportLoop_hasInverse (p : Path a b) :
    P202Specs.Topology.HasHomotopyInverse (transportLoop p) :=
  P202.Topology.homotopyInverse_comp _ _ (prependPath_hasInverse p.symm) (appendPath_hasInverse p)

private def mapLoops (f : C(X, Y)) (x : X) : C(Path x x, Path (f x) (f x)) :=
  (Topology.loopMap (⟨f, rfl⟩ : Topology.BasedMap x (f x))).map

private def timeInterpolation (t s : I) : I :=
  ⟨((σ t : I) : ℝ) * (s : ℝ) + (t : ℝ),
    by
      simpa only [smul_eq_mul, mul_one] using
        (show ((σ t : I) : ℝ) • (s : ℝ) + (t : ℝ) • (1 : ℝ) ∈ I from
          convex_Icc _ _ s.2 (by simp) (by unit_interval) (by unit_interval) (by simp))⟩

private theorem continuous_timeInterpolation : Continuous (fun p : I × I ↦ timeInterpolation p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : I × I ↦ ((σ p.1 : I) : ℝ) * (p.2 : ℝ) + (p.1 : ℝ))
  fun_prop

@[simp] private theorem timeInterpolation_zero (s : I) : timeInterpolation 0 s = s := by
  apply Subtype.ext
  simp [timeInterpolation]

@[simp] private theorem timeInterpolation_one (s : I) : timeInterpolation 1 s = 1 := by
  apply Subtype.ext
  simp [timeInterpolation]

@[simp] private theorem timeInterpolation_end (s : I) : timeInterpolation s 1 = 1 := by
  apply Subtype.ext
  simp [timeInterpolation]

/-- In the cylinder of a homotopy, a loop at the initial point can first
be carried to the terminal point along the vertical path. Sliding the
cylinder coordinate to one then yields postcomposition by the terminal map. -/
private theorem transportLoop_of_homotopy {f g : C(X, Y)} (H : f.Homotopy g) (x : X) :
    ∃ p : Path (f x) (g x), ((transportLoop p).comp (mapLoops f x)).Homotopic (mapLoops g x) := by
  let intervalPath : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  let vertical := intervalPath.prod (Path.refl x)
  let p : Path (f x) (g x) :=
    (vertical.map H.continuous).cast (H.apply_zero x).symm (H.apply_one x).symm
  let padded (q : Path x x) : Path ((1 : I), x) (1, x) :=
    transportLoop vertical ((Path.refl (0 : I)).prod q)
  have hpadded : Continuous padded := by
    apply (transportLoop vertical).continuous.comp
    apply Path.continuous_uncurry_iff.mp
    exact continuous_const.prodMk (continuous_fst.eval continuous_snd)
  let slide (t : I) (q : Path x x) : Path (g x) (g x) :=
    { toFun := fun s ↦ H (timeInterpolation t (padded q s).1, (padded q s).2)
      continuous_toFun := by
        have h := (padded q).continuous
        exact H.continuous.comp ((continuous_timeInterpolation.comp
          (continuous_const.prodMk h.fst)).prodMk h.snd)
      source' := by simp
      target' := by simp }
  have hslide : Continuous (fun z : I × Path x x ↦ slide z.1 z.2) := by
    apply Path.continuous_uncurry_iff.mp
    let eval (z : (I × Path x x) × I) := padded z.1.2 z.2
    have h : Continuous eval := (hpadded.comp (continuous_snd.comp continuous_fst)).eval continuous_snd
    exact H.continuous.comp ((continuous_timeInterpolation.comp
      ((continuous_fst.comp continuous_fst).prodMk h.fst)).prodMk h.snd)
  have h₀ (q : Path x x) : slide 0 q = transportLoop p (mapLoops f x q) := by
    let q' := (Path.refl (0 : I)).prod q
    have he : (q'.map H.continuous).cast (H.apply_zero x).symm (H.apply_zero x).symm =
        mapLoops f x q := by
      ext s
      exact H.apply_zero (q s)
    calc
      slide 0 q = (((vertical.symm.trans q').trans vertical).map H.continuous).cast
          (H.apply_one x).symm (H.apply_one x).symm := by
        ext s
        simp only [slide, padded, transportLoop, ContinuousMap.comp_apply, prependPath_apply,
          appendPath, timeInterpolation_zero, Path.cast_coe, Path.map_coe, Function.comp_apply]
        rfl
      _ = transportLoop p (mapLoops f x q) := by
        rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
        rw [Path.cast_trans _ _ (H.apply_one x).symm (H.apply_zero x).symm (H.apply_one x).symm]
        rw [Path.cast_trans _ _ (H.apply_one x).symm (H.apply_zero x).symm (H.apply_zero x).symm]
        rw [Path.cast_symm, he]
        simp only [p, transportLoop, ContinuousMap.comp_apply, prependPath_apply]
        rfl
  have h₁ (q : Path x x) : slide 1 q = transportLoop (Path.refl (g x)) (mapLoops g x q) := by
    let project : C(I × X, Y) := g.comp ContinuousMap.snd
    have hv : vertical.map project.continuous = Path.refl (g x) := by ext; rfl
    have hq : ((Path.refl (0 : I)).prod q).map project.continuous = mapLoops g x q := by ext; rfl
    let projected : Path (g x) (g x) :=
      ((vertical.symm.trans ((Path.refl (0 : I)).prod q)).trans vertical).map project.continuous
    have hProjected : slide 1 q = projected := by
      ext s
      simp only [slide, padded, transportLoop, ContinuousMap.comp_apply, prependPath_apply,
        appendPath, timeInterpolation_one, ContinuousMap.coe_mk, H.apply_one]
      rfl
    apply hProjected.trans
    unfold projected
    simp only [Path.map_trans, ← Path.map_symm, hv, hq, transportLoop,
      ContinuousMap.comp_apply, prependPath_apply]
    rfl
  have hHomotopy : ((transportLoop p).comp (mapLoops f x)).Homotopic
      ((transportLoop (Path.refl (g x))).comp (mapLoops g x)) :=
    ⟨⟨⟨_, hslide⟩, h₀, h₁⟩⟩
  refine ⟨p, hHomotopy.trans ?_⟩
  have hRefl : (transportLoop (Path.refl (g x))).Homotopic (ContinuousMap.id _) := by
    unfold transportLoop
    rw [Path.refl_symm]
    simpa only [ContinuousMap.id_comp] using
      (appendPath_refl.comp prependPath_refl :
        ((appendPath _ _).comp (prependPath _ _)).Homotopic
          ((ContinuousMap.id _).comp (ContinuousMap.id _)))
  simpa only [ContinuousMap.id_comp] using hRefl.comp (ContinuousMap.Homotopic.refl (mapLoops g x))

private theorem mapLoops_comp {Z : Type u} [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (x : X) : mapLoops (g.comp f) x = (mapLoops g (f x)).comp (mapLoops f x) := by
  ext q t
  rfl

private theorem mapLoops_id (x : X) : mapLoops (ContinuousMap.id X) x = ContinuousMap.id _ := by
  ext q t
  rfl

private theorem mapLoops_hasInverse (f : C(X, Y)) (x : X)
    (hf : P202Specs.Topology.HasHomotopyInverse f) :
    P202Specs.Topology.HasHomotopyInverse (mapLoops f x) := by
  obtain ⟨g, hl, hr⟩ := hf
  obtain ⟨p, hp⟩ := transportLoop_of_homotopy hl.some x
  obtain ⟨q, hq⟩ := transportLoop_of_homotopy hr.some (f x)
  rw [mapLoops_comp, mapLoops_id] at hp hq
  let L := mapLoops f x
  let G := mapLoops g (f x)
  let C : C(Path (g (f x)) (g (f x)), Path x x) := transportLoop p
  let J : C(Path (g (f x)) (g (f x)), Path (f x) (f x)) :=
    (transportLoop q).comp (mapLoops f (g (f x)))
  have hC : P202Specs.Topology.HasHomotopyInverse C := transportLoop_hasInverse p
  obtain ⟨D, hDC, _⟩ := hC
  -- The two inverse homotopies yield a left inverse of G and a left inverse
  -- of L. The latter uses the change of basepoint C after G.
  have hJ : (J.comp G).Homotopic (ContinuousMap.id _) := hq
  have hCL : (C.comp (G.comp L)).Homotopic (ContinuousMap.id _) := hp
  have h₁ : ((D.comp C).comp (G.comp L)).Homotopic (G.comp L) := by
    simpa only [ContinuousMap.id_comp] using hDC.comp (ContinuousMap.Homotopic.refl (G.comp L))
  have h₂ : (D.comp (C.comp (G.comp L))).Homotopic D := by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl D).comp hCL
  have hGL : (G.comp L).Homotopic D := h₁.symm.trans h₂
  let R := C.comp G
  refine ⟨R, hp, ?_⟩
  have h₃ : (G.comp (L.comp R)).Homotopic G :=
    (hGL.comp (ContinuousMap.Homotopic.refl R)).trans (by
      simpa only [R, ContinuousMap.id_comp, ContinuousMap.comp_assoc] using
        hDC.comp (ContinuousMap.Homotopic.refl G))
  have h₄ : ((J.comp G).comp (L.comp R)).Homotopic (L.comp R) := by
    simpa only [ContinuousMap.id_comp] using hJ.comp (ContinuousMap.Homotopic.refl (L.comp R))
  exact h₄.symm.trans (((ContinuousMap.Homotopic.refl J).comp h₃).trans hJ)

private theorem loopMap_hasInverse {x : X} {y : Y} (f : Topology.BasedMap x y)
    (hf : P202Specs.Topology.HasHomotopyInverse f.map) :
    P202Specs.Topology.HasHomotopyInverse (Topology.loopMap f).map := by
  obtain ⟨f, rfl⟩ := f
  exact mapLoops_hasInverse f x hf

end LoopHomotopy

section Filtration

variable {H : Type u} [SmallCategory H] [Preadditive H] [HasFiniteBiproducts H]
    (B : ExactStructure H) (W : ObjectProperty H) [HasZeroObject W.FullSubcategory]

local notation "L" => HasAdmissibleResolutionOfLengthLE B W
local notation "Stage" => LengthSubcategory B W

private class ResolutionHypotheses : Prop where
  extensions : IsClosedUnderConflationExtensions B W
  kernels : IsClosedUnderDeflationKernels B W
  finite : ∀ M, HasFiniteAdmissibleResolution B W M

variable [hW : ResolutionHypotheses B W]

private local instance stageBiproducts (r : ℕ) : HasFiniteBiproducts (Stage r) :=
  lengthHasFiniteBiproducts B W hW.extensions hW.kernels hW.finite r

private abbrev stageExact (r : ℕ) : ExactStructure (Stage r) :=
  lengthExactStructure B W hW.extensions hW.kernels hW.finite r

local notation "Aₙ" => stageExact B W

private abbrev stageInclusion (r : ℕ) : Stage r ⥤ H :=
  lengthSubcategoryInclusion B W r

private abbrev stageTransition {r s : ℕ} (h : r ≤ s) : Stage r ⥤ Stage s :=
  ObjectProperty.ιOfLE (lengthMonotone B W h)

private theorem stageInclusion_exact (r : ℕ) :
    (Aₙ r).IsExactFunctor B (stageInclusion B W r) :=
  ⟨inferInstance, fun {_} h ↦ h⟩

private theorem stageTransition_exact {r s : ℕ} (h : r ≤ s) :
    (Aₙ r).IsExactFunctor (Aₙ s) (stageTransition B W h) :=
  ⟨⟨by intros; rfl⟩, fun {_} h ↦ h⟩

private abbrev qInclusion (r : ℕ) :
    QuillenCategory (Aₙ r) ⥤ QuillenCategory B :=
  QuillenCategory.map (stageInclusion_exact B W r)

private abbrev qTransition {r s : ℕ} (h : r ≤ s) :
    QuillenCategory (Aₙ r) ⥤ QuillenCategory (Aₙ s) :=
  QuillenCategory.map (stageTransition_exact B W h)

private theorem qTransition_id (r : ℕ) :
    qTransition B W (le_refl r) = 𝟭 _ :=
  QuillenCategory.map_id _

private theorem qTransition_comp {r s t : ℕ} (h : r ≤ s) (k : s ≤ t) :
    qTransition B W (h.trans k) =
      qTransition B W h ⋙ qTransition B W k :=
  QuillenCategory.map_comp (stageTransition_exact B W h) (stageTransition_exact B W k)
    (stageTransition_exact B W (h.trans k))

private theorem qTransition_inclusion {r s : ℕ} (h : r ≤ s) :
    qInclusion B W r =
      qTransition B W h ⋙ qInclusion B W s :=
  QuillenCategory.map_comp (stageTransition_exact B W h) (stageInclusion_exact B W s)
    (stageInclusion_exact B W r)

private theorem stageTransition_inImage {r s : ℕ} (hrs : r ≤ s) (X : Stage s) :
    InImage (stageTransition B W hrs) X ↔ L r X.obj := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    obtain ⟨Z, hZ, hZr⟩ := (lengthContainsZero B W r).exists_zero
    let e' : Y.obj ≅ X.obj := (stageInclusion B W s).mapIso e
    let S := ShortComplex.mk (0 : Z ⟶ Y.obj) (𝟙 Y.obj) (zero_comp ..)
    let T := ShortComplex.mk (0 : Z ⟶ X.obj) e'.inv (zero_comp ..)
    have hS : B.IsConflation S := zeroToIdentityConflation B hZ
    have hT : B.IsConflation T :=
      B.conflation_of_iso (S := S) (ShortComplex.isoMk (Iso.refl _) e' (Iso.refl _)
        (by simp [S, T]) (by simp [S, T])) hS
    exact lengthExtensionClosed B W hW.extensions hW.kernels hW.finite r hT hZr Y.property
  · intro hX
    exact ⟨⟨X.obj, hX⟩, ⟨Iso.refl _⟩⟩

private theorem adjacentTransition_weak (r : ℕ) :
    Topology.IsWeakEquivalence (classifyingMap (qTransition B W (Nat.le_succ r))) := by
  let hrs := Nat.le_succ r
  let hF := stageTransition_exact B W hrs
  have hImage := stageTransition_inImage B W hrs
  apply weak_bq_unpointed hF
  refine (shortResolutionComparison_maps hF (fun _ h ↦ h) ?_ ?_ ?_).1
  · intro S hS h₁ h₃
    exact (hImage S.X₂).mpr (lengthExtensionClosed B W hW.extensions hW.kernels hW.finite r
      (S := S.map (stageInclusion B W (r + 1))) hS ((hImage S.X₁).mp h₁) ((hImage S.X₃).mp h₃))
  · rintro X Y i hY ⟨Z, p, w, hS⟩
    exact (hImage X).mpr (lengthSubcategory_admissibleSubobjectClosed B W hW.extensions hW.kernels hW.finite r
      (S := ShortComplex.mk i p w) hS ((hImage Y).mp hY))
  · intro M
    obtain ⟨K, Q, i, p, w, h, hK, hQ⟩ :=
      oneStepResolutionFromPrecedingLength B W r M.obj M.property
    let K' : Stage (r + 1) := ⟨K, lengthMonotone B W hrs K hK⟩
    let Q' : Stage (r + 1) := ⟨Q, lengthMonotone B W hrs Q hQ⟩
    refine ⟨K', Q', ObjectProperty.homMk i, ObjectProperty.homMk p,
      ObjectProperty.hom_ext _ w, (hImage K').mpr hK, (hImage Q').mpr hQ, h⟩

private theorem qTransition_weak {r s : ℕ} (h : r ≤ s) :
    Topology.IsWeakEquivalence (classifyingMap (qTransition B W h)) := by
  induction h with
  | refl =>
    rw [qTransition_id, classifyingMap_id]
    let idMap := ContinuousMap.id (Topology.classifyingSpace.obj (Cat.of (QuillenCategory (Aₙ r))))
    apply (Topology.whiteheadCompatibility _).mpr
    apply P202.Topology.weakHomotopyEquivalence_of_deformation idMap idMap (fun _ ↦ rfl)
    simpa only [idMap, ContinuousMap.id_comp] using ContinuousMap.Homotopy.refl idMap
  | @step s h ih =>
    rw [qTransition_comp B W h (Nat.le_succ s), classifyingMap_comp]
    exact weak_comp ih (adjacentTransition_weak B W s)

private theorem stageLE {r s : ULift.{u} ℕ} (f : r ⟶ s) : r.down ≤ s.down :=
  @leOfHom (ULift.{u} ℕ) _ r s f

private def resolutionDiagram : ULift.{u} ℕ ⥤ Cat.{u,u} where
  obj r := Cat.of (QuillenCategory (Aₙ r.down))
  map f := (qTransition B W (stageLE f)).toCatHom
  map_id r := congrArg Functor.toCatHom (qTransition_id B W r.down)
  map_comp f g := congrArg Functor.toCatHom
    (qTransition_comp B W (stageLE f) (stageLE g))

private def resolutionCocone : Cocone (resolutionDiagram B W) where
  pt := Cat.of (QuillenCategory B)
  ι.app r := (qInclusion B W r.down).toCatHom
  ι.naturality r s f := by
    change (qTransition B W (stageLE f) ⋙ qInclusion B W s.down).toCatHom =
      (qInclusion B W r.down).toCatHom ≫ 𝟙 _
    rw [Category.comp_id]
    exact congrArg Functor.toCatHom (qTransition_inclusion B W (stageLE f)).symm

private def stageObject {r : ℕ} (X : QuillenCategory B) (hX : L r X.obj) :
    QuillenCategory (Aₙ r) :=
  ⟨⟨X.obj, hX⟩⟩

private theorem qInclusion_obj_injective (r : ℕ) :
    Function.Injective (qInclusion B W r).obj := by
  intro X Y h
  have h' : X.obj = Y.obj :=
    ObjectProperty.FullSubcategory.ext (congrArg QuillenObject.obj h)
  cases X
  cases Y
  congr

/-- A stage is embedded on objects and faithful on span classes, hence
injective on all strings of composable arrows. -/
private theorem qInclusion_nerve_mono (r : ℕ) :
    Mono (nerveMap (qInclusion B W r)) := by
  let I := qInclusion B W r
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (mono_iff_injective _).mpr
  intro a b h
  change a ⋙ I = b ⋙ I at h
  have he : ∀ j, a.obj j = b.obj j :=
    fun j ↦ qInclusion_obj_injective B W r (Functor.congr_obj h j)
  refine CategoryTheory.Functor.ext he ?_
  intro i j f
  apply qMap_injective (stageInclusion_exact B W r)
  change I.map (a.map f) = I.map (eqToHom (he i) ≫ b.map f ≫ eqToHom (he j).symm)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h f

/-- The spans for an ambient morphism need the apex and the two witnesses
for admissibility to belong to the stage. All three have finite length. -/
private theorem qMorphism_eventually_lifts {X Y : QuillenCategory B} (f : X ⟶ Y) :
    ∃ r : ℕ, ∀ (s : ℕ), r ≤ s → ∀ (hX : L s X.obj) (hY : L s Y.obj),
      ∃ f' : stageObject B W X hX ⟶ stageObject B W Y hY,
        (qInclusion B W s).map f' = f := by
  obtain ⟨S, rfl⟩ := exists_span f
  obtain ⟨K, i, wi, hi⟩ := S.wl
  obtain ⟨C, p, wp, hp⟩ := S.wr
  obtain ⟨a, ha⟩ := lengthExhaustive B W hW.finite S.apex
  obtain ⟨k, hk⟩ := lengthExhaustive B W hW.finite K
  obtain ⟨c, hc⟩ := lengthExhaustive B W hW.finite C
  refine ⟨max a (max k c), fun s hrs hX hY ↦ ?_⟩
  let U : Stage s := ⟨S.apex, lengthMonotone B W (le_trans (le_max_left ..) hrs) _ ha⟩
  let K' : Stage s := ⟨K, lengthMonotone B W
    (le_trans (le_max_left k c) ((le_max_right a _).trans hrs)) _ hk⟩
  let C' : Stage s := ⟨C, lengthMonotone B W
    (le_trans (le_max_right k c) ((le_max_right a _).trans hrs)) _ hc⟩
  let S' : Span (Aₙ s) (stageObject B W X hX).obj (stageObject B W Y hY).obj :=
    ⟨U, ObjectProperty.homMk S.l, ObjectProperty.homMk S.r,
      ⟨K', ObjectProperty.homMk i, ObjectProperty.hom_ext _ wi, hi⟩,
      ⟨C', ObjectProperty.homMk p, ObjectProperty.hom_ext _ wp, hp⟩⟩
  refine ⟨ofSpan S', ?_⟩
  change (QuillenCategory.map (stageInclusion_exact B W s)).map (ofSpan S') = _
  rw [map_ofSpan]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by exact Category.id_comp _, by exact Category.id_comp _⟩

private theorem qSimplex_lifts {n : ℕ} (a : ComposableArrows (QuillenCategory B) n) :
    ∃ (s : ℕ) (b : ComposableArrows (QuillenCategory (Aₙ s)) n), b ⋙ qInclusion B W s = a := by
  classical
  choose v hv using fun j : Fin (n + 1) ↦ lengthExhaustive B W hW.finite (a.obj j).obj
  let edge (i : Fin n) : a.obj i.castSucc ⟶ a.obj i.succ := a.map' i.val (i.val + 1)
  choose e he using fun i : Fin n ↦ qMorphism_eventually_lifts B W (edge i)
  obtain ⟨s, hs⟩ := ((Set.finite_range v).union (Set.finite_range e)).bddAbove
  let hmem (j : Fin (n + 1)) : L s (a.obj j).obj :=
    lengthMonotone B W (hs (Or.inl ⟨j, rfl⟩)) _ (hv j)
  let ob (j : Fin (n + 1)) := stageObject B W (a.obj j) (hmem j)
  choose f hf using fun i : Fin n ↦ he i s (hs (Or.inr ⟨i, rfl⟩)) (hmem i.castSucc) (hmem i.succ)
  refine ⟨s, ComposableArrows.mkOfObjOfMapSucc ob f, ?_⟩
  refine ComposableArrows.ext (fun j ↦ ?_) ?_
  · change QuillenCategory.of B (a.obj j).obj = a.obj j
    rfl
  · intro i hi
    change (qInclusion B W s).map ((ComposableArrows.mkOfObjOfMapSucc ob f).map' i (i + 1)) = _
    rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi]
    exact (hf ⟨i, hi⟩).trans (by
      change edge ⟨i, hi⟩ = 𝟙 _ ≫ edge ⟨i, hi⟩ ≫ 𝟙 _
      simp)

private theorem qInclusion_weak (r : ℕ) :
    Topology.IsWeakEquivalence (classifyingMap (qInclusion B W r)) := by
  let c := resolutionCocone B W
  change Topology.IsWeakEquivalence (Topology.classifyingSpace.map (c.ι.app (ULift.up r))).hom
  apply FilteredNerves.classifyingUnionWeak c
  · intro s
    exact qInclusion_nerve_mono B W s.down
  · intro n a
    obtain ⟨s, b, hb⟩ := qSimplex_lifts B W (n := n.unop.len) a
    exact ⟨ULift.up s, b, hb⟩
  · intro s t f
    exact qTransition_weak B W (stageLE f)

end Filtration

section Comparison

variable {P H : Type u} [SmallCategory P] [SmallCategory H] [Preadditive P] [Preadditive H]
    [HasFiniteBiproducts P] [HasFiniteBiproducts H]
    {A : ExactStructure P} {B : ExactStructure H} {F : P ⥤ H} [F.Full] [F.Faithful]

private theorem resolution_bq_weak (hF : A.IsExactFunctor B F) (hR : ReflectsConflations hF)
    (hExt : IsClosedUnderConflationExtensions B (InImage F))
    (hKer : IsClosedUnderDeflationKernels B (InImage F))
    (hFinite : ∀ M, HasFiniteAdmissibleResolution B (InImage F) M) :
    Topology.IsWeakEquivalence (QuillenKSpace.bqMap hF).map := by
  let W : ObjectProperty H := InImage F
  let : F.Additive := hF.additive
  let : W.ContainsZero :=
    ⟨⟨F.obj A.zeroObject, F.map_isZero (A.isZero_zeroObject),
      A.zeroObject, ⟨Iso.refl _⟩⟩⟩
  let : ResolutionHypotheses B W := ⟨hExt, hKer, hFinite⟩
  -- The original inclusion factors through the category of length-zero objects.
  let L₀ := HasAdmissibleResolutionOfLengthLE B W 0
  let : HasFiniteBiproducts L₀.FullSubcategory := stageBiproducts B W 0
  let A₀ : ExactStructure L₀.FullSubcategory := stageExact B W 0
  let F₀ : P ⥤ L₀.FullSubcategory :=
    L₀.lift F (fun X ↦ ⟨0, le_rfl, ⟨.nil ⟨X, ⟨Iso.refl _⟩⟩⟩⟩)
  let : F₀.Full := ⟨by
    intro X Y f
    obtain ⟨g, hg⟩ := F.map_surjective f.hom
    exact ⟨g, ObjectProperty.hom_ext _ hg⟩⟩
  let : F₀.Faithful := ⟨by
    intro X Y f g h
    apply F.map_injective
    exact congrArg (fun k : F₀.obj X ⟶ F₀.obj Y ↦ k.hom) h⟩
  have hF₀ : A.IsExactFunctor A₀ F₀ :=
    ⟨⟨by intros; apply ObjectProperty.hom_ext; exact F.map_add⟩, fun {_} h ↦ hF.map_conflation h⟩
  have hR₀ : ReflectsConflations hF₀ := fun S h ↦ hR S h
  have hImage (M : L₀.FullSubcategory) : InImage F₀ M := by
    have hM := (hasAdmissibleResolutionOfLengthLE_zero_iff B W M.obj).mp M.property
    obtain ⟨X, ⟨e⟩⟩ := hM
    exact ⟨X, ⟨L₀.isoMk e⟩⟩
  have hLeft : Topology.IsWeakEquivalence (classifyingMap (QuillenCategory.map hF₀)) := by
    apply weak_bq_unpointed
    refine (shortResolutionComparison_maps hF₀ hR₀ (fun S _ _ _ ↦ hImage S.X₂)
      (fun {_ _} _ _ _ ↦ hImage _) ?_).1
    intro M
    exact ⟨A₀.zeroObject, M, 0, 𝟙 M, zero_comp .., hImage _, hImage _,
      zeroToIdentityConflation A₀ A₀.isZero_zeroObject⟩
  have hQ : QuillenCategory.map hF = QuillenCategory.map hF₀ ⋙ qInclusion B W 0 :=
    QuillenCategory.map_comp hF₀ (stageInclusion_exact B W 0) hF
  apply weak_of_homotopic ⟨(QuillenKSpace.bqMap_pointing hF).choose⟩
  change Topology.IsWeakEquivalence (classifyingMap (QuillenCategory.map hF))
  rw [hQ, classifyingMap_comp]
  exact weak_comp hLeft (qInclusion_weak B W 0)

end Comparison

private theorem pointed_piSucc_bijective {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : Topology.BasedMap x y) (h : Topology.IsWeakEquivalence f.map) (n : ℕ) :
    Function.Bijective (Topology.piSuccMap n f) := by
  obtain ⟨f, rfl⟩ := f
  exact h.2 n x

/-- A full inherited exact subcategory that resolves every object computes
the ambient K-theory via its inclusion. -/
theorem quillenResolution : Specs.D02.QuillenResolution.{u} := by
  intro P H _ _ _ _ _ _ A B F _ _ hF hR hExt hKer hFinite
  have h := resolution_bq_weak hF hR hExt hKer hFinite
  have hInverse := Topology.realizationWhitehead (QuillenKSpace.bqMap hF).map h
  refine ⟨QuillenKSpace.exactMaps hF, h, hInverse, loopMap_weak (QuillenKSpace.bqMap hF) h,
    loopMap_hasInverse (QuillenKSpace.bqMap hF) hInverse, ?_⟩
  intro n
  exact pointed_piSucc_bijective (QuillenKSpace.bqMap hF) h n

end KTheoryFoundations.Resolution
