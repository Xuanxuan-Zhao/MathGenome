import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentDiagramRestriction
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuasifibrationTransfer
import Mathlib.Topology.Connected.TotallyDisconnected
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory
open scoped unitInterval Topology

universe u

namespace KTheoryFoundations.Topology

open CoherentDiagramRestriction (IsHomotopyCartesian isWeakEquivalence_fiberMap)
open QuasifibrationExcisionSpec (StrictFiber strictFiberInclusion IsQuasifibration restrictProjection)
open QuasifibrationTransferSpec (pathSquareFiberMap)
open private fiberPathCoordinate fiberFamily isWeakEquivalence_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentDiagramRestriction

abbrev HasHomotopyLifting := @QuasifibrationTransferSpec.HasHomotopyLifting
abbrev strictSquareFiberMap := @QuasifibrationTransferSpec.strictSquareFiberMap
abbrev sigmaProjection := @QuasifibrationTransferSpec.sigmaProjection

section FibersOfFibrations

open private homotopyEquivalence_isWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

set_option backward.isDefEq.respectTransparency false in
/-- Endpoint evaluation of a lift of the entire homotopy fiber gives a
homotopy inverse to the strict-fiber inclusion of a Hurewicz fibration. -/
theorem strictFiberInclusion_homotopyEquivalence (p : C(A, B)) (h : HasHomotopyLifting p) (y : B) :
    ∃ e : ContinuousMap.HomotopyEquiv (StrictFiber p y) (HomotopyFiber p y),
      e.toFun = strictFiberInclusion p y := by
  let j := strictFiberInclusion p y
  let Q : C(I × HomotopyFiber p y, B) :=
    ⟨fun z ↦ z.2.val.2 z.1, continuous_eval.comp
      (((fiberPathCoordinate p y).continuous.comp continuous_snd).prodMk continuous_fst)⟩
  obtain ⟨L, hL₀, hL⟩ := h (HomotopyFiber p y) (fiberProjection p y) Q
    (fun z ↦ z.property.1.symm)
  let r : C(HomotopyFiber p y, StrictFiber p y) :=
    ⟨fun z ↦ ⟨L (1, z), (hL 1 z).trans z.property.2⟩,
      (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let Ls : C(I × StrictFiber p y, StrictFiber p y) :=
    ⟨fun z ↦ ⟨L (z.1, j z.2), hL z.1 (j z.2)⟩,
      (L.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _⟩
  let P : C(I × HomotopyFiber p y, C(I, B)) :=
    ⟨fun z ↦ ((fiberPath z.2).subpath z.1 1).toContinuousMap, by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval.comp
        (((fiberPathCoordinate p y).continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (Set.Icc.continuous_convexComb_prod.comp
            ((continuous_fst.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))))⟩
  let Lf := fiberFamily L P (fun z ↦ ((fiberPath z.2).subpath z.1 1).source |>.trans (hL z.1 z.2).symm)
    (fun z ↦ ((fiberPath z.2).subpath z.1 1).target |>.trans z.2.property.2)
  refine ⟨⟨j, r, ?_, ?_⟩, rfl⟩
  · apply ContinuousMap.Homotopic.symm
    refine ⟨{ toContinuousMap := Ls
              map_zero_left := fun z ↦ Subtype.ext (hL₀ (j z))
              map_one_left := fun _ ↦ rfl }⟩
  · apply ContinuousMap.Homotopic.symm
    refine ⟨{ toContinuousMap := Lf, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro z
      apply Subtype.ext
      refine Prod.ext (hL₀ z) (ContinuousMap.ext fun t ↦ ?_)
      change (fiberPath z).subpath 0 1 t = z.val.2 t
      rw [Path.subpath_zero_one]
      rfl
    · intro z
      apply Subtype.ext
      refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
      change (fiberPath z).subpath 1 1 t = y
      rw [Path.subpath_self, Path.refl_apply]
      exact z.property.2

theorem isQuasifibration_of_hasHomotopyLifting (p : C(A, B)) (h : HasHomotopyLifting p) :
    IsQuasifibration p := by
  intro y
  obtain ⟨e, he⟩ := strictFiberInclusion_homotopyEquivalence p h y
  change IsWeakEquivalence (strictFiberInclusion p y)
  rw [← he]
  exact homotopyEquivalence_isWeakEquivalence e

end FibersOfFibrations

section StrictFiberSquares

open private weakHomotopyEquivalence_of_precomp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {A₀ A₁ B₀ B₁ : TopCat.{u}}
variable {f₀ : A₀ ⟶ B₀} {f₁ : A₁ ⟶ B₁}
variable {a : A₀ ⟶ A₁} {b : B₀ ⟶ B₁}

theorem strictFiberInclusion_naturality (s : CommSq a f₀ f₁ b) (y : B₀) :
    (pathSquareFiberMap s y).comp (strictFiberInclusion f₀.hom y) =
      (strictFiberInclusion f₁.hom (b y)).comp (strictSquareFiberMap s y) := by
  ext x : 1
  rfl

/-- For two quasifibrations, the strict and path-fiber comparison maps
are weak equivalences under equivalent conditions. -/
theorem squareFiberMap_weakEquivalence_iff (s : CommSq a f₀ f₁ b) (y : B₀)
    (h₀ : IsQuasifibration f₀.hom) (h₁ : IsQuasifibration f₁.hom) :
    IsWeakEquivalence (pathSquareFiberMap s y) ↔ IsWeakEquivalence (strictSquareFiberMap s y) := by
  constructor
  · intro h
    have hc := isWeakEquivalence_comp _ _ (h₀ y) h
    rw [strictFiberInclusion_naturality s y] at hc
    exact (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_of_comp _ _
      ((whiteheadCompatibility _).1 (h₁ (b y))) ((whiteheadCompatibility _).1 hc))
  · intro h
    have hc := isWeakEquivalence_comp _ _ h (h₁ (b y))
    rw [← strictFiberInclusion_naturality s y] at hc
    exact (whiteheadCompatibility _).2 (weakHomotopyEquivalence_of_precomp _ _
      ((whiteheadCompatibility _).1 (h₀ y)) ((whiteheadCompatibility _).1 hc))

/-- Quasifibration transfers across a cartesian square when the map of
strict fibers is a weak equivalence. -/
theorem isQuasifibration_of_cartesianSquare (s : CommSq a f₀ f₁ b) (hs : IsHomotopyCartesian s)
    (ht : ∀ y, IsWeakEquivalence (strictSquareFiberMap s y)) (hq : IsQuasifibration f₁.hom) :
    IsQuasifibration f₀.hom := by
  intro y
  have hc := isWeakEquivalence_comp _ _ (ht y) (hq (b y))
  rw [← strictFiberInclusion_naturality s y] at hc
  exact (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_of_comp _ _
    ((whiteheadCompatibility _).1 (hs y)) ((whiteheadCompatibility _).1 hc))

/-- Weak equivalences on total and base spaces transfer quasifibration
when the comparison on each point-set fiber is a weak equivalence. -/
theorem isQuasifibration_of_weakEquivalenceSquare (s : CommSq a f₀ f₁ b)
    (ha : IsWeakEquivalence a.hom) (hb : IsWeakEquivalence b.hom)
    (ht : ∀ y, IsWeakEquivalence (strictSquareFiberMap s y)) (hq : IsQuasifibration f₁.hom) :
    IsQuasifibration f₀.hom :=
  isQuasifibration_of_cartesianSquare s
    (fun y ↦ isWeakEquivalence_fiberMap _ _ (congrArg TopCat.Hom.hom s.w.symm) y ha hb) ht hq

end StrictFiberSquares

section Lifting

variable {E B D : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace D]

theorem hasHomotopyLifting_prod_id (p : C(E, B)) (hp : HasHomotopyLifting p) :
    HasHomotopyLifting (p.prodMap (ContinuousMap.id D)) := by
  intro T _ b H hb
  obtain ⟨L, hL₀, hL⟩ := hp T (ContinuousMap.fst.comp b) (ContinuousMap.fst.comp H)
    (fun x ↦ congrArg Prod.fst (hb x))
  refine ⟨L.prodMk (ContinuousMap.snd.comp H), fun x ↦ ?_, fun t x ↦ ?_⟩
  · exact Prod.ext (hL₀ x) (congrArg Prod.snd (hb x)).symm
  · exact Prod.ext (hL t x) rfl

theorem hasHomotopyLifting_restrict (p : C(E, B)) (U : Set B) (hp : HasHomotopyLifting p) :
    HasHomotopyLifting (restrictProjection p U) := by
  intro T _ b H hb
  let e : C(p ⁻¹' U, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(U, B) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨L, hL₀, hL⟩ := hp T (e.comp b) (i.comp H) (fun x ↦ congrArg Subtype.val (hb x))
  have hmem (z : I × T) : L z ∈ p ⁻¹' U := by
    change p (L z) ∈ U
    exact (hL z.1 z.2).symm ▸ (H z).property
  let L' : C(I × T, p ⁻¹' U) :=
    ⟨fun z ↦ ⟨L z, hmem z⟩, L.continuous.subtype_mk hmem⟩
  exact ⟨L', fun x ↦ Subtype.ext (hL₀ x), fun t x ↦ Subtype.ext (hL t x)⟩

end Lifting

section SumLifting

variable {J : Type u} {F : J → Type u}

private theorem sigma_mk_cast {j : J} (z : Σ i, F i) (h : z.1 = j) :
    Sigma.mk j (cast (congrArg F h) z.2) = z := by
  obtain ⟨i, x⟩ := z
  change i = j at h
  cases h
  rfl

variable [∀ j, TopologicalSpace (F j)]

/-- Recover the second coordinate of a map whose image is in one summand. -/
private def sigmaComponent {X : Type u} [TopologicalSpace X]
    (f : C(X, Σ i, F i)) (j : J) (h : ∀ x, (f x).1 = j) : C(X, F j) :=
  ⟨fun x ↦ cast (congrArg F (h x)) (f x).2, by
    apply Topology.IsEmbedding.sigmaMk.continuous_iff.mpr
    have he : (Sigma.mk j) ∘ (fun x ↦ cast (congrArg F (h x)) (f x).2) = f :=
      funext fun x ↦ sigma_mk_cast (f x) (h x)
    rw [he]
    exact f.continuous⟩

private theorem sigmaComponent_mk {X : Type u} [TopologicalSpace X]
    (f : C(X, Σ i, F i)) (j : J) (h : ∀ x, (f x).1 = j) (x : X) :
    Sigma.mk j (sigmaComponent f j h x) = f x :=
  sigma_mk_cast (f x) (h x)

theorem hasHomotopyLifting_sigma {E B : J → Type u}
    [∀ j, TopologicalSpace (E j)] [∀ j, TopologicalSpace (B j)]
    (p : ∀ j, C(E j, B j)) (hp : ∀ j, HasHomotopyLifting (p j)) :
    HasHomotopyLifting (sigmaProjection p) := by
  intro T _ b H hb
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  let label (x : T) : J := (b x).1
  have hlabel : Continuous label :=
    (continuous_def.2 fun s _ ↦ isOpen_sigma_fst_preimage s).comp b.continuous
  have hfst : Continuous (Sigma.fst : (Σ j, B j) → J) :=
    continuous_def.2 fun s _ ↦ isOpen_sigma_fst_preimage s
  have hlabelH (t : I) (x : T) : (H (t, x)).1 = label x := by
    have hc : Continuous (fun t : I ↦ (H (t, x)).1) :=
      hfst.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    exact (PreconnectedSpace.constant inferInstance hc (x := t) (y := 0)).trans
      (congrArg Sigma.fst (hb x)).symm
  let U (j : J) : Set T := {x | label x = j}
  have hU (j : J) : IsOpen (U j) :=
    (isOpen_discrete ({j} : Set J)).preimage hlabel
  let bSigma (j : J) : C(U j, Σ i, E i) := b.comp ⟨Subtype.val, continuous_subtype_val⟩
  let HSigma (j : J) : C(I × U j, Σ i, B i) :=
    H.comp ⟨fun z ↦ (z.1, z.2.val), continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  let bPart (j : J) : C(U j, E j) := sigmaComponent (bSigma j) j (fun x ↦ x.property)
  let HPart (j : J) : C(I × U j, B j) :=
    sigmaComponent (HSigma j) j (fun z ↦ (hlabelH z.1 z.2).trans z.2.property)
  have hbPart (j : J) (x : U j) : p j (bPart j x) = HPart j (0, x) := by
    apply sigma_mk_injective
    change sigmaProjection p (Sigma.mk j (bPart j x)) = Sigma.mk j (HPart j (0, x))
    rw [sigmaComponent_mk, sigmaComponent_mk]
    exact hb x
  choose L hL₀ hL using fun j ↦ hp j (U j) (bPart j) (HPart j) (hbPart j)
  let V (j : J) : Set (I × T) := Prod.snd ⁻¹' U j
  let toPart (j : J) : C(V j, I × U j) :=
    ⟨fun z ↦ (z.val.1, ⟨z.val.2, z.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
  let liftPart (j : J) : C(V j, Σ i, E i) :=
    ⟨fun z ↦ ⟨j, L j (toPart j z)⟩, continuous_sigmaMk.comp
      ((L j).continuous.comp (toPart j).continuous)⟩
  have agree (j k : J) (z : I × T) (hj : z ∈ V j) (hk : z ∈ V k) :
      liftPart j ⟨z, hj⟩ = liftPart k ⟨z, hk⟩ := by
    have e : j = k := (show label z.2 = j from hj).symm.trans hk
    cases e
    rfl
  have cover (z : I × T) : ∃ j, V j ∈ 𝓝 z :=
    ⟨label z.2, ((hU _).preimage continuous_snd).mem_nhds (show z ∈ V (label z.2) from rfl)⟩
  let lift := ContinuousMap.liftCover V liftPart agree cover
  have lift_apply (t : I) (x : T) :
      lift (t, x) = Sigma.mk (label x) (L (label x) (t, ⟨x, rfl⟩)) :=
    ContinuousMap.liftCover_coe (⟨(t, x), rfl⟩ : V (label x))
  refine ⟨lift, fun x ↦ ?_, fun t x ↦ ?_⟩
  · rw [lift_apply, hL₀]
    exact sigmaComponent_mk _ _ _ _
  · rw [lift_apply]
    change Sigma.mk (label x) (p (label x) (L (label x) (t, ⟨x, rfl⟩))) = H (t, x)
    rw [hL]
    exact sigmaComponent_mk _ _ _ _

end SumLifting

end KTheoryFoundations.Topology
