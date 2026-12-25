import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_BlockNormalization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_ConeProductDetection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_FiniteCrossSuspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_FiniteComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_ConeProductDetection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_FiniteCrossSuspension
noncomputable section


open CategoryTheory Opposite
open scoped DirectSum TensorProduct

set_option linter.style.haveILetI false

namespace JointGeometry.MOCoalgebra

open scoped unitInterval Function
open Set Topology Metric
open Specs.FiniteStages (finiteInclusion ambientInclusion)

open JointGeometry.MOCoalgebra.Specs Spectra.Specs MO.Specs UniversalBundle
open EMSpaces.Specs (F₂)
open SpaceCofibers.Specs (pullback)
open MOClasses.Specs (evaluate)

open private continuousCollapseMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private continuous_orderedDisk finiteThom_t2 finiteThom_compact absoluteCW zeroFunctionBall
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

/-- The block map descends the ordered block isometry on the product of disks. -/
theorem existsBlockMap (n m N L : ℕ) :
    ∃ β : BasedMap (StagePair n m N L) (T (n + m) (N + L)), IsBlockMap n m N L β := by
  obtain ⟨e, he, hpq⟩ := MO.finiteProductSmash n m N L
  let f : FiniteThom (n + m) (Fin N ⊕ Fin L) → FiniteThom (n + m) (Fin (N + L)) :=
    collapseMap (orderedDisk rfl finSumFinEquiv) (by
      intro p hp
      change squaredLength (p.val.val.2 ∘ finSumFinEquiv.symm) = 1
      rw [squaredLength_reindex]
      exact hp)
  have hf : Continuous f := continuousCollapseMap (continuous_orderedDisk rfl finSumFinEquiv)
  have hg : Continuous (@blockThom n m (Fin N) (Fin L) _ _) :=
    MO.continuousBlockProduct n m N L
  let β : BasedMap (StagePair n m N L) (T (n + m) (N + L)) :=
    ⟨⟨fun x => f (blockThom (e.symm x)), hf.comp (hg.comp e.symm.continuous)⟩, by
      change f (blockThom (e.symm (StagePair n m N L).point)) = _
      rw [← he, e.symm_apply_apply]
      rfl⟩
  refine ⟨β, e, he, hpq, ?_⟩
  intro p q
  change f (blockThom (e.symm (e (diskClass _ (p, q))))) = _
  rw [e.symm_apply_apply]
  rfl

def smashMap {X Y X' Y' : BasedSpace.{0}} [CompactSpace (X × Y)] [T2Space (X × Y)]
    [CompactSpace (X' × Y')] [T2Space (X' × Y')]
    (f : BasedMap X X') (g : BasedMap Y Y') : BasedMap (smash X Y) (smash X' Y') := by
  let S (p : X × Y) := p.1 = X.point ∨ p.2 = Y.point
  let S' (p : X' × Y') := p.1 = X'.point ∨ p.2 = Y'.point
  let F (p : X × Y) := (f p.1, g p.2)
  have hr : ∀ a b, collapseRel S a b → collapseRel S' (F a) (F b) := by
    have h (p : X × Y) : S p → S' (F p) := by
      rintro (hp | hp)
      · exact Or.inl ((congrArg f hp).trans f.point_eq)
      · exact Or.inr ((congrArg g hp).trans g.point_eq)
    exact fun a b hab => ⟨h a hab.1, h b hab.2⟩
  have htop : TopologicalSpace.compactlyGenerated.{0} (X × Y) =
      (inferInstance : TopologicalSpace (X × Y)) := eq_compactlyGenerated.symm
  have htop' : TopologicalSpace.compactlyGenerated.{0} (X' × Y') =
      (inferInstance : TopologicalSpace (X' × Y')) := eq_compactlyGenerated.symm
  have hF : @Continuous (X × Y) (X' × Y') (TopologicalSpace.compactlyGenerated.{0} (X × Y))
      (TopologicalSpace.compactlyGenerated.{0} (X' × Y')) F := by
    rw [htop, htop']
    exact (f.hom.continuous.comp continuous_fst).prodMk (g.hom.continuous.comp continuous_snd)
  exact ⟨⟨Quot.map F hr, @continuous_quot_map (X × Y) (X' × Y')
    (TopologicalSpace.compactlyGenerated.{0} (X × Y))
    (TopologicalSpace.compactlyGenerated.{0} (X' × Y')) _ _ _ hr hF⟩, by
      change smashClass (f X.point) (g Y.point) = _
      rw [f.point_eq, g.point_eq]
      rfl⟩

private theorem smashMap_spec {X Y X' Y' : BasedSpace.{0}} [CompactSpace (X × Y)] [T2Space (X × Y)]
    [CompactSpace (X' × Y')] [T2Space (X' × Y')]
    (f : BasedMap X X') (g : BasedMap Y Y') : InducedSmash f g (smashMap f g) :=
  fun _ _ => rfl

private theorem homotopicThomBlock
    {D : Type} [TopologicalSpace D] {S : D → Prop} {s L R : ℕ}
    {f : D → Disk s (Fin L)} {g : D → Disk s (Fin R)}
    {Z : BasedSpace.{0}} (e : BasedCollapse S ≃ₜ Z)
    (hZ : e (basepoint S) = Z.point) (F G : BasedMap Z (thomStage s))
    (hF : ∀ x, F (e (diskClass S x)) = finiteToUniversalThom s L (diskClass onSphere (f x)))
    (hG : ∀ x, G (e (diskClass S x)) = finiteToUniversalThom s R (diskClass onSphere (g x)))
    (h : FiniteThomHomotopy S f g) : F.hom.Homotopic G.hom := by
  obtain ⟨K, H, hb, h₀, h₁⟩ := h
  let t : C(I × Z, I × BasedCollapse S) :=
    ⟨fun p => (p.1, e.symm p.2), continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
  refine ⟨⟨(finiteInclusion s K).hom.comp (H.comp t), ?_, ?_⟩⟩
  · intro x
    rw [← e.apply_symm_apply x]
    refine Quot.inductionOn (e.symm x) ?_
    rintro (a | d)
    · cases a
      change finiteToUniversalThom s K (H (0, e.symm (e (basepoint S)))) = F (e (basepoint S))
      rw [e.symm_apply_apply, hb, hZ, F.point_eq]
      rfl
    · change finiteToUniversalThom s K (H (0, e.symm (e (diskClass S d)))) = F (e (diskClass S d))
      rw [e.symm_apply_apply, h₀, hF]
  · intro x
    rw [← e.apply_symm_apply x]
    refine Quot.inductionOn (e.symm x) ?_
    rintro (a | d)
    · cases a
      change finiteToUniversalThom s K (H (1, e.symm (e (basepoint S)))) = G (e (basepoint S))
      rw [e.symm_apply_apply, hb, hZ, G.point_eq]
      rfl
    · change finiteToUniversalThom s K (H (1, e.symm (e (diskClass S d)))) = G (e (diskClass S d))
      rw [e.symm_apply_apply, h₁, hG]

private theorem pullback_comp {X Y Z : BasedSpace.{0}} (f : BasedMap X Y) (g : BasedMap Y Z)
    (k : ℤ) : pullback F₂ k (g.comp f) = pullback F₂ k g ≫ pullback F₂ k f := by
  let F := Homology.Specs.reducedCohomologyFunctor F₂ k
  let a : X.space ⟶ Y.space := TopCat.ofHom f.hom
  let b : Y.space ⟶ Z.space := TopCat.ofHom g.hom
  exact F.map_comp b.op a.op

private theorem pullback_homotopic {X Y : BasedSpace.{0}} {f g : BasedMap X Y}
    (h : f.hom.Homotopic g.hom) (k : ℤ) : pullback F₂ k f = pullback F₂ k g := by
  obtain ⟨H⟩ := h
  let prism := P202.PrismHomotopy.reducedPrism F₂ F₂
    (X := X.space) (Y := Y.space) (f := TopCat.ofHom f.hom) (g := TopCat.ofHom g.hom) H
  exact (((P202Specs.CohomologyPairs.dualFunctor F₂ F₂).mapHomotopy prism.op).homologyMap_eq k).symm

private theorem blockMap_diskClasses {n m N L : ℕ}
    {β : BasedMap (StagePair n m N L) (T (n + m) (N + L))}
    (hβ : IsBlockMap n m N L β) (p : Disk n (Fin N)) (q : Disk m (Fin L)) :
    β (smashClass (diskClass onSphere p) (diskClass onSphere q)) =
      diskClass onSphere (productDisk p q) := by
  obtain ⟨e, _, he, hp⟩ := hβ
  rw [← he, hp]

theorem blockAmbientLeft_homotopic
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (hβ : ∀ n m N L, IsBlockMap n m N L (β n m N L))
    (n m N L : ℕ) :
    ∃ f : BasedMap (StagePair n m N L) (StagePair n m (N + 1) L),
      InducedSmash (ambientInclusion n N) (BasedMap.id _) f ∧
      ((finiteInclusion (n + m) (N + L)).comp (β n m N L)).hom.Homotopic
        (((finiteInclusion (n + m) (N + 1 + L)).comp (β n m (N + 1) L)).comp f).hom := by
  let : CompactSpace (T n N) := finiteThom_compact n N
  let : CompactSpace (T n (N + 1)) := finiteThom_compact n (N + 1)
  let : CompactSpace (T m L) := finiteThom_compact m L
  let : T2Space (T n N) := finiteThom_t2 n N
  let : T2Space (T n (N + 1)) := finiteThom_t2 n (N + 1)
  let : T2Space (T m L) := finiteThom_t2 m L
  let f := smashMap (ambientInclusion n N) (BasedMap.id (T m L))
  have hf := smashMap_spec (ambientInclusion n N) (BasedMap.id (T m L))
  obtain ⟨e, hpoint, he, h⟩ := hβ n m N L
  refine ⟨f, hf, homotopicThomBlock e hpoint _ _ ?_ ?_ (MO.blockAmbientCompatibility n m N L).1⟩
  · rintro ⟨p, q⟩
    exact congrArg (finiteToUniversalThom (n + m) (N + L)) (h p q)
  · rintro ⟨p, q⟩
    change finiteToUniversalThom (n + m) (N + 1 + L)
      (β n m (N + 1) L (f (e (diskClass _ (p, q))))) = _
    apply congrArg (finiteToUniversalThom (n + m) (N + 1 + L))
    exact (congrArg (β n m (N + 1) L) ((congrArg f (he p q)).trans (hf _ _))).trans
      (blockMap_diskClasses (hβ n m (N + 1) L) (includeDisk n N p) q)

theorem blockAmbientRight_homotopic
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (hβ : ∀ n m N L, IsBlockMap n m N L (β n m N L))
    (n m N L : ℕ) :
    ∃ f : BasedMap (StagePair n m N L) (StagePair n m N (L + 1)),
      InducedSmash (BasedMap.id _) (ambientInclusion m L) f ∧
      ((finiteInclusion (n + m) (N + L)).comp (β n m N L)).hom.Homotopic
        (((finiteInclusion (n + m) (N + (L + 1))).comp (β n m N (L + 1))).comp f).hom := by
  let : CompactSpace (T n N) := finiteThom_compact n N
  let : CompactSpace (T m (L + 1)) := finiteThom_compact m (L + 1)
  let : CompactSpace (T m L) := finiteThom_compact m L
  let : T2Space (T n N) := finiteThom_t2 n N
  let : T2Space (T m (L + 1)) := finiteThom_t2 m (L + 1)
  let : T2Space (T m L) := finiteThom_t2 m L
  let f := smashMap (BasedMap.id (T n N)) (ambientInclusion m L)
  have hf := smashMap_spec (BasedMap.id (T n N)) (ambientInclusion m L)
  obtain ⟨e, hpoint, he, h⟩ := hβ n m N L
  refine ⟨f, hf, homotopicThomBlock e hpoint _ _ ?_ ?_ (MO.blockAmbientCompatibility n m N L).2⟩
  · rintro ⟨p, q⟩
    exact congrArg (finiteToUniversalThom (n + m) (N + L)) (h p q)
  · rintro ⟨p, q⟩
    change finiteToUniversalThom (n + m) (N + (L + 1))
      (β n m N (L + 1) (f (e (diskClass _ (p, q))))) = _
    apply congrArg (finiteToUniversalThom (n + m) (N + (L + 1)))
    exact (congrArg (β n m N (L + 1)) ((congrArg f (he p q)).trans (hf _ _))).trans
      (blockMap_diskClasses (hβ n m N (L + 1)) p (includeDisk m L q))

private theorem normalizedSuspension_of_basedCW (W : StableModel) (C : BasedCW.{0})
    {X : BasedSpace.{0}} (h : C.toBasedSpace = X) (k : ℤ) :
    ∃ s, IsSuspension W X k s := by
  subst X
  exact ⟨(W.D.suspensionIso C k).toLinearEquiv, C, rfl, fun _ => rfl⟩

private theorem normalizedSuspension_natural (W : StableModel) {X Y : BasedSpace.{0}} (k : ℤ)
    (f : BasedMap X Y)
    {a : Reduced X k ≃ₗ[F₂] Reduced (suspension X) (k + 1)}
    {b : Reduced Y k ≃ₗ[F₂] Reduced (suspension Y) (k + 1)}
    (ha : IsSuspension W X k a) (hb : IsSuspension W Y k b) (x : Reduced Y k) :
    a (pullback F₂ k f x) = pullback F₂ (k + 1) (suspMap f) (b x) := by
  obtain ⟨C, hC, hA⟩ := ha
  obtain ⟨D, hD, hB⟩ := hb
  subst X
  subst Y
  have h₁ (y : Reduced C.toBasedSpace k) := hA y
  have h₂ := hB x
  change a (pullback F₂ k f x) = _
  rw [show a (pullback F₂ k f x) = (W.D.suspensionIso C k).hom (pullback F₂ k f x) from h₁ _]
  rw [show b x = (W.D.suspensionIso D k).hom x from h₂]
  exact congrArg (fun g => g x) (W.D.natural (X := C) (Y := D) f k)

private theorem degreeCast_pullback {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    {p q : ℤ} (h : p = q) (x : Reduced Y p) :
    degreeCast X h (pullback F₂ p f x) = pullback F₂ q f (degreeCast Y h x) := by
  cases h
  rfl

private theorem degreeCast_to_cast (X : BasedSpace.{0}) {p q : ℤ} (h : p = q) (x : Reduced X p) :
    degreeCast X h x = cast (congrArg (fun k : ℤ => (Reduced X k : Type)) h) x := by
  cases h
  rfl

private theorem blockPullback_via_universal {W : StableModel} (r : Restrictions W)
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (q n m N L : ℕ) (x : Grade W q) :
    blockPullback r β q n m N L x =
      pullback F₂ _ ((finiteInclusion (n + m) (N + L)).comp (β n m N L))
        (degreeCast (thomStage (n + m)) (by push_cast; rfl)
          (W.b (n + m) q (evaluate W.E (EM.Specs.spectrum W.D) (n + m) q x))) := by
  have hf : r.finite (n + m) (N + L) = finiteInclusion (n + m) (N + L) :=
    BasedMap.ext (r.finite_eq (n + m) (N + L))
  unfold blockPullback
  rw [r.evaluation]
  unfold JointGeometry.MOCoalgebra.Specs.restriction
  rw [hf, degreeCast_pullback, pullback_comp]
  rfl

theorem blockAmbientLeft_pullback {W : StableModel} (r : Restrictions W)
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (hβ : ∀ n m N L, IsBlockMap n m N L (β n m N L))
    (n m N L : ℕ) :
    ∃ f : BasedMap (StagePair n m N L) (StagePair n m (N + 1) L),
      InducedSmash (r.ambient n N) (BasedMap.id _) f ∧
      ∀ q x, pullback F₂ _ f (blockPullback r β q n m (N + 1) L x) =
        blockPullback r β q n m N L x := by
  obtain ⟨f, hf, h⟩ := blockAmbientLeft_homotopic β hβ n m N L
  have hf' : r.ambient n N = ambientInclusion n N := BasedMap.ext (r.ambient_eq n N)
  refine ⟨f, hf' ▸ hf, ?_⟩
  intro q x
  rw [blockPullback_via_universal, blockPullback_via_universal]
  have hpb := pullback_homotopic h ((n + m + q : ℕ) : ℤ)
  rw [pullback_comp f] at hpb
  exact (congrArg (fun f => f (degreeCast (thomStage (n + m)) (by push_cast; rfl)
    (W.b (n + m) q (evaluate W.E (EM.Specs.spectrum W.D) (n + m) q x)))) hpb).symm

theorem blockAmbientRight_pullback {W : StableModel} (r : Restrictions W)
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (hβ : ∀ n m N L, IsBlockMap n m N L (β n m N L))
    (n m N L : ℕ) :
    ∃ f : BasedMap (StagePair n m N L) (StagePair n m N (L + 1)),
      InducedSmash (BasedMap.id _) (r.ambient m L) f ∧
      ∀ q x, pullback F₂ _ f (blockPullback r β q n m N (L + 1) x) =
        blockPullback r β q n m N L x := by
  obtain ⟨f, hf, h⟩ := blockAmbientRight_homotopic β hβ n m N L
  have hf' : r.ambient m L = ambientInclusion m L := BasedMap.ext (r.ambient_eq m L)
  refine ⟨f, hf' ▸ hf, ?_⟩
  intro q x
  rw [blockPullback_via_universal, blockPullback_via_universal]
  have hpb := pullback_homotopic h ((n + m + q : ℕ) : ℤ)
  rw [pullback_comp f] at hpb
  exact (congrArg (fun f => f (degreeCast (thomStage (n + m)) (by push_cast; rfl)
    (W.b (n + m) q (evaluate W.E (EM.Specs.spectrum W.D) (n + m) q x)))) hpb).symm

private def blockPullbackLinear {W : StableModel} (r : Restrictions W)
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (q n m N L : ℕ) : Grade W q →ₗ[F₂] Reduced (StagePair n m N L) ((n + m + q : ℕ) : ℤ) :=
  (pullback F₂ _ (β n m N L)).hom ∘ₗ
    degreeCast (T (n + m) (N + L)) (by push_cast; rfl) ∘ₗ r.r (n + m) (N + L) q

/-- Inverting one stable-range comparison gives the only possible coproduct
in that degree. This statement concerns normalization at the specified stage. -/
theorem coproduct_at_stage {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (q n m N L : ℕ) (h : Function.Bijective (comparison r e q n m N L)) :
    ∃! Δ : Grade W q →ₗ[F₂] TensorDegree W q,
      ∀ x, comparison r e q n m N L (Δ x) = blockPullback r β q n m N L x := by
  let E := LinearEquiv.ofBijective (comparison r e q n m N L) h
  let Δ := E.symm.toLinearMap.comp (blockPullbackLinear r β q n m N L)
  have hΔ (x : Grade W q) : comparison r e q n m N L (Δ x) = blockPullback r β q n m N L x :=
    E.apply_symm_apply (blockPullbackLinear r β q n m N L x)
  refine ⟨Δ, hΔ, ?_⟩
  intro d hd
  apply LinearMap.ext
  intro x
  exact h.injective ((hd x).trans (hΔ x).symm)


open Specs.ConeProduct (smashProjection smashAxes smashProjection_quotient
  smashProjection_eq smashHausdorff smash_eq_point_of_axis)
open private sumBallModel ballInClosedBall from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private collapse_complement_embedding from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW

private theorem smashAxes_closed (X Y : BasedSpace.{0}) [T2Space X] [T2Space Y] :
    IsClosed (smashAxes X Y) :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

private theorem smashProjection_point {X Y : BasedSpace.{0}} (p : X × Y) :
    smashProjection X Y p = (smash X Y).point ↔ p ∈ smashAxes X Y := by
  constructor
  · intro h
    rcases smashProjection_eq p (X.point, Y.point) h with rfl | h
    · exact Or.inl rfl
    · exact h.1
  · intro h
    exact Quot.sound ⟨h, Or.inl rfl⟩

private def relativeCellDisk {X : Type} [TopologicalSpace X] {B : Set X}
    [RelCWComplex (univ : Set X) B] (d : ℕ) (i : RelCWComplex.cell (univ : Set X) d) :
    Grassmann.CharacteristicDisk d (RelCWComplex.openCell d i) := by
  let f := RelCWComplex.map d i
  have hs : f.source = ball 0 1 := RelCWComplex.source_eq d i
  have ht : f.target = RelCWComplex.openCell d i := by
    rw [RelCWComplex.openCell, ← hs, f.image_source_eq_target]
  let e : f.source ≃ₜ f.target :=
    { toEquiv := f.toEquiv
      continuous_toFun := ((RelCWComplex.continuousOn d i).mono
        (by rw [hs]; exact ball_subset_closedBall)).domRestrict.codRestrict _
      continuous_invFun := (RelCWComplex.continuousOn_symm d i).domRestrict.codRestrict _ }
  exact ⟨⟨_, (RelCWComplex.continuousOn d i).domRestrict⟩,
    (Homeomorph.setCongr hs.symm).trans (e.trans (Homeomorph.setCongr ht)), fun _ => rfl⟩

private def smashCellDisk {X Y : BasedSpace.{0}}
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {d l : ℕ} {U : Set X} {V : Set Y}
    (DX : Grassmann.CharacteristicDisk d U) (DY : Grassmann.CharacteristicDisk l V)
    (hx : X.point ∉ U) (hy : Y.point ∉ V) :
    Grassmann.CharacteristicDisk (d + l) (smashProjection X Y '' (U ×ˢ V)) := by
  let q := smashProjection X Y
  let B := smashAxes X Y
  have hUV : U ×ˢ V ⊆ Bᶜ := fun p hp h =>
    h.elim (fun e => hx (e ▸ hp.1)) (fun e => hy (e ▸ hp.2))
  have hq := smashProjection_quotient X Y
  have hemb := collapse_complement_embedding hq (smashProjection_eq (X := X) (Y := Y))
    (smashAxes_closed X Y)
  let j : ↥(U ×ˢ V) → ↥(Bᶜ) := fun p => ⟨p, hUV p.property⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (f := j) (g := Subtype.val) (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
  let e : ↥(U ×ˢ V) ≃ₜ (q '' (U ×ˢ V)) :=
    (hemb.comp hj).toHomeomorph.trans (Homeomorph.setCongr (by
      ext z
      simp only [mem_range, mem_image]
      exact ⟨fun ⟨p, hp⟩ => ⟨p, p.property, hp⟩, fun ⟨p, hp, hz⟩ => ⟨⟨p, hp⟩, hz⟩⟩))
  let M := sumBallModel d l
  let E : {p : closedBall (0 : Fin d → ℝ) 1 × closedBall (0 : Fin l → ℝ) 1 |
        p.1.val ∈ ball 0 1 ∧ p.2.val ∈ ball 0 1} ≃ₜ
      ball (0 : Fin d → ℝ) 1 × ball (0 : Fin l → ℝ) 1 :=
    (Homeomorph.Set.prod _ _).trans
      ((ballInClosedBall d).symm.prodCongr (ballInClosedBall l).symm)
  refine ⟨⟨fun p => q (DX.map (M.equiv p).1, DY.map (M.equiv p).2),
    hq.continuous.comp ((DX.map.continuous.comp continuous_fst).prodMk
      (DY.map.continuous.comp continuous_snd) |>.comp M.equiv.continuous)⟩,
    M.interior.trans (E.trans ((DX.interior.prodCongr DY.interior).trans
      ((Homeomorph.Set.prod U V).symm.trans e))), ?_⟩
  intro p
  change q (DX.map _, DY.map _) = q ((DX.interior _).val, (DY.interior _).val)
  rw [← DX.interior_agrees, ← DY.interior_agrees]
  rfl

private theorem relativeCellAt {X : BasedSpace.{0}}
    [RelCWComplex (univ : Set X) {X.point}] (x : X) (hx : x ≠ X.point) :
    ∃ i : Σ d, RelCWComplex.cell (univ : Set X) d, x ∈ RelCWComplex.openCell i.1 i.2 := by
  have h : x ∈ ({X.point} ∪ ⋃ d, ⋃ i : RelCWComplex.cell (univ : Set X) d,
      RelCWComplex.openCell d i) := by rw [RelCWComplex.union_iUnion_openCell_eq_complex]; trivial
  rcases h with h | h
  · exact (hx h).elim
  · obtain ⟨d, hd⟩ := mem_iUnion.1 h
    obtain ⟨i, hi⟩ := mem_iUnion.1 hd
    exact ⟨⟨d, i⟩, hi⟩

private theorem relativeCellDiskAt {X : BasedSpace.{0}}
    [RelCWComplex (univ : Set X) {X.point}]
    (i : Σ d, RelCWComplex.cell (univ : Set X) d)
    (z : closedBall (0 : Fin i.1 → ℝ) 1)
    (h : (relativeCellDisk i.1 i.2).map z ≠ X.point) :
    ∃ j : Σ d, RelCWComplex.cell (univ : Set X) d,
      j.1 ≤ i.1 ∧ (z.val ∉ ball 0 1 → j.1 < i.1) ∧
      (relativeCellDisk i.1 i.2).map z ∈ RelCWComplex.openCell j.1 j.2 := by
  by_cases hz : z.val ∈ ball 0 1
  · exact ⟨i, le_rfl, fun H => (H hz).elim, ⟨z.val, hz, rfl⟩⟩
  have hs : z.val ∈ sphere 0 1 :=
    mem_sphere.2 (le_antisymm (mem_closedBall.1 z.property) (le_of_not_gt (mt mem_ball.2 hz)))
  obtain ⟨J, hJ⟩ := RelCWComplex.cellFrontier_subset_finite_openCell i.1 i.2
  have hmem := hJ (show (relativeCellDisk i.1 i.2).map z ∈
    RelCWComplex.cellFrontier i.1 i.2 from ⟨z.val, hs, rfl⟩)
  rcases hmem with hmem | hmem
  · exact (h hmem).elim
  · simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨l, hl, j, _, hj⟩ := hmem
    exact ⟨⟨l, j⟩, hl.le, fun _ => hl, hj⟩

private theorem smashRelativeCW (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [RelCWComplex (univ : Set X) {X.point}] [RelCWComplex (univ : Set Y) {Y.point}]
    [Finite (Σ d, RelCWComplex.cell (univ : Set X) d)]
    [Finite (Σ d, RelCWComplex.cell (univ : Set Y) d)] :
    ∃ C : BasedCW.{0}, C.toBasedSpace = smash X Y := by
  let Z := smash X Y
  letI : T2Space Z := smashHausdorff X Y
  let q := smashProjection X Y
  let A := (Σ d, RelCWComplex.cell (univ : Set X) d) ×
           (Σ d, RelCWComplex.cell (univ : Set Y) d)
  let dim (i : A) := i.1.1 + i.2.1
  let U (i : A) := q '' (RelCWComplex.openCell i.1.1 i.1.2 ×ˢ
    RelCWComplex.openCell i.2.1 i.2.2)
  have hx (i : A) : X.point ∉ RelCWComplex.openCell i.1.1 i.1.2 :=
    fun h => disjoint_left.1 (RelCWComplex.disjointBase i.1.1 i.1.2) h rfl
  have hy (i : A) : Y.point ∉ RelCWComplex.openCell i.2.1 i.2.2 :=
    fun h => disjoint_left.1 (RelCWComplex.disjointBase i.2.1 i.2.2) h rfl
  let D (i : A) : Grassmann.CharacteristicDisk (dim i) (U i) :=
    smashCellDisk (relativeCellDisk i.1.1 i.1.2) (relativeCellDisk i.2.1 i.2.2) (hx i) (hy i)
  have hnotAxes (i : A) (p : X × Y)
      (hp : p ∈ RelCWComplex.openCell i.1.1 i.1.2 ×ˢ RelCWComplex.openCell i.2.1 i.2.2) :
      p ∉ smashAxes X Y := fun h => by
        rcases h with h | h
        · apply hx i
          exact (congrArg (fun z : X => z ∈ RelCWComplex.openCell i.1.1 i.1.2) h).mp hp.1
        · apply hy i
          exact (congrArg (fun z : Y => z ∈ RelCWComplex.openCell i.2.1 i.2.2) h).mp hp.2
  have hdisj : Pairwise (Disjoint on U) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have hab : b = a := (smashProjection_eq b a he).resolve_right (fun h => hnotAxes j b hb h.1)
    subst b
    apply hij
    exact Prod.ext
      (by by_contra h; exact disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne h) ha.1 hb.1)
      (by by_contra h; exact disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne h) ha.2 hb.2)
  have hbase (i : A) : Disjoint (U i) {Z.point} := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ h
    exact hnotAxes i p hp ((smashProjection_point p).1 h)
  have hcover : {Z.point} ∪ ⋃ i, U i = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨p, rfl⟩ := (smashProjection_quotient X Y).surjective z
    by_cases hp : p ∈ smashAxes X Y
    · exact Or.inl ((smashProjection_point p).2 hp)
    · obtain ⟨a, ha⟩ := relativeCellAt p.1 (fun h => hp (Or.inl h))
      obtain ⟨b, hb⟩ := relativeCellAt p.2 (fun h => hp (Or.inr h))
      exact Or.inr (mem_iUnion.2 ⟨(a, b), ⟨p, ⟨ha, hb⟩, rfl⟩⟩)
  have hboundary (i : A) (z : closedBall (0 : Fin (dim i) → ℝ) 1)
      (hz : z.val ∈ sphere 0 1) :
      (D i).map z ∈ {Z.point} ∪ ⋃ (j : A) (_ : dim j < dim i), U j := by
    let M := sumBallModel i.1.1 i.2.1
    let p := M.equiv z
    let a := (relativeCellDisk i.1.1 i.1.2).map p.1
    let b := (relativeCellDisk i.2.1 i.2.2).map p.2
    change q (a, b) ∈ _
    by_cases hab : (a, b) ∈ smashAxes X Y
    · exact Or.inl ((smashProjection_point (a, b)).2 hab)
    · obtain ⟨j, hj, hj', hja⟩ := relativeCellDiskAt i.1 p.1 (fun h => hab (Or.inl h))
      obtain ⟨k, hk, hk', hkb⟩ := relativeCellDiskAt i.2 p.2 (fun h => hab (Or.inr h))
      have hn := mt (M.interior_iff z).2 (mem_sphere.1 hz).not_lt
      change ¬ (p.1.val ∈ ball 0 1 ∧ p.2.val ∈ ball 0 1) at hn
      have hlt : dim (j, k) < dim i := by
        change j.1 + k.1 < i.1.1 + i.2.1
        by_cases hp : p.1.val ∈ ball 0 1
        · exact Nat.add_lt_add_of_le_of_lt hj (hk' (fun h => hn ⟨hp, h⟩))
        · exact Nat.add_lt_add_of_lt_of_le (hj' hp) hk
      exact Or.inr (mem_iUnion.2 ⟨(j, k), mem_iUnion.2 ⟨hlt, ⟨(a,b), ⟨hja, hkb⟩, rfl⟩⟩⟩)
  letI := Grassmann.finiteRelativeCWOfDisks dim U D isClosed_singleton hdisj hbase hcover hboundary
  let C : BasedCW.{0} :=
    { toBasedSpace := Z
      hausdorff := inferInstance
      cells := absoluteCW Z.point
      pointCell := ⟨Sum.inl ⟨rfl⟩, ⟨0, zeroFunctionBall 0, rfl⟩⟩ }
  exact ⟨C, rfl⟩

private theorem finiteThom_cellLabels (n N : ℕ) :
    ∃ (c : RelCWComplex (univ : Set (T n N)) {(T n N).point}),
      letI := c
      Finite (Σ d, RelCWComplex.cell (univ : Set (T n N)) d) := by
  obtain ⟨_, c, _, hc, _⟩ := Grassmann.compatibleSchubertThomCW
  refine ⟨c n N, ?_⟩
  letI : RelCWComplex (univ : Set (T n N)) {(T n N).point} := c n N
  let e (d : ℕ) := (hc n N d).choose
  apply Finite.of_injective (fun p : Σ d, RelCWComplex.cell (univ : Set (T n N)) d =>
    (e p.1 p.2).val)
  rintro ⟨d, i⟩ ⟨d', i'⟩ h
  have hd : d = d' := (e d i).property.symm.trans
    ((congrArg (fun a => Grassmann.cellDimension a + n) h).trans (e d' i').property)
  subst d'
  exact congrArg (Sigma.mk d) ((e d).injective (Subtype.ext h))

/-- The open cells of the smash are products of the nonbasepoint Schubert cells. -/
theorem smashBasedCW_conditional : Specs.Expected.smashBasedCW := by
  intro n m N L
  obtain ⟨c, hc⟩ := finiteThom_cellLabels n N
  obtain ⟨d, hd⟩ := finiteThom_cellLabels m L
  letI := c
  letI := d
  letI := hc
  letI := hd
  letI : CompactSpace (T n N) := finiteThom_compact n N
  letI : CompactSpace (T m L) := finiteThom_compact m L
  letI : T2Space (T n N) := finiteThom_t2 n N
  letI : T2Space (T m L) := finiteThom_t2 m L
  exact smashRelativeCW (T n N) (T m L)


/-- Equalities that descend through the four stage transitions can be compared
at a common stage above the stable-range bounds. -/
private theorem descendFromCommonStage (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (hN : ∀ n m N L, P n m (N + 1) L → P n m N L)
    (hL : ∀ n m N L, P n m N (L + 1) → P n m N L)
    (hn : ∀ n m N L, P (n + 1) m (1 + N) L → P n m N L)
    (hm : ∀ n m N L, P n (m + 1) N (1 + L) → P n m N L)
    {n m N L a b A B : ℕ} (ha : n ≤ a) (hb : m ≤ b)
    (hA : N + (a - n) ≤ A) (hB : L + (b - m) ≤ B)
    (h : P a b A B) : P n m N L := by
  have leftRank (s n m N L : ℕ) : P (n + s) m (N + s) L → P n m N L := by
    induction s generalizing n N with
    | zero => exact id
    | succ s ih =>
      intro h
      apply hn
      apply ih
      convert h using 1 <;> omega
  have rightRank (s n m N L : ℕ) : P n (m + s) N (L + s) → P n m N L := by
    induction s generalizing m L with
    | zero => exact id
    | succ s ih =>
      intro h
      apply hm
      apply ih
      convert h using 1 <;> omega
  have leftAmbient (n m N L A : ℕ) (hle : N ≤ A) : P n m A L → P n m N L := by
    induction hle with
    | refl => exact id
    | step _ ih => exact fun h => ih (hN _ _ _ _ h)
  have rightAmbient (n m N L B : ℕ) (hle : L ≤ B) : P n m N B → P n m N L := by
    induction hle with
    | refl => exact id
    | step _ ih => exact fun h => ih (hL _ _ _ _ h)
  apply leftRank (a - n)
  apply rightRank (b - m)
  have h' := rightAmbient a b (N + (a - n)) (L + (b - m)) B hB
    (leftAmbient a b (N + (a - n)) B A hA h)
  simpa only [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb] using h'

/-- Once equality descends along the transitions, inversion at a single
stable stage gives the normalization at every finite stage. -/
private theorem normalizeOfDescent {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (β : BlockStages W r) (hrange : InStableRange r e)
    (hdesc : ∀ q (x : Grade W q) (y : TensorDegree W q),
      let P n m N L := comparison r e q n m N L y = blockPullback r β.β q n m N L x
      (∀ n m N L, P n m (N + 1) L → P n m N L) ∧
      (∀ n m N L, P n m N (L + 1) → P n m N L) ∧
      (∀ n m N L, P (n + 1) m (1 + N) L → P n m N L) ∧
      (∀ n m N L, P n (m + 1) N (1 + L) → P n m N L)) :
    ∃ Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q, NormalizedDiagonal r e β Δ := by
  have hq (q : ℕ) : ∃ Δ : Grade W q →ₗ[F₂] TensorDegree W q,
      ∀ x n m N L, comparison r e q n m N L (Δ x) = blockPullback r β.β q n m N L x := by
    obtain ⟨k, hk⟩ := hrange q
    obtain ⟨U, V, hUV⟩ := hk k k le_rfl le_rfl
    have hstart := hUV U V le_rfl le_rfl
    obtain ⟨Δ, hΔ, _⟩ := coproduct_at_stage r e β.β q k k U V hstart
    refine ⟨Δ, ?_⟩
    intro x n m N L
    let a := max n k
    let b := max m k
    obtain ⟨A₀, B₀, hlarge⟩ := hk a b (le_max_right ..) (le_max_right ..)
    let A := max A₀ (max (U + (a - k)) (N + (a - n)))
    let B := max B₀ (max (V + (b - k)) (L + (b - m)))
    let P (y : TensorDegree W q) (n m N L : ℕ) :=
      comparison r e q n m N L y = blockPullback r β.β q n m N L x
    obtain ⟨y, hy⟩ := (hlarge A B (le_max_left ..) (le_max_left ..)).surjective
      (blockPullback r β.β q a b A B x)
    obtain ⟨hN, hL, hn, hm⟩ := hdesc q x y
    have descend {n m N L : ℕ} :=
      @descendFromCommonStage (P y) hN hL hn hm n m N L a b A B
    have hs : P y k k U V :=
      descend (le_max_right ..) (le_max_right ..)
        ((le_max_left ..).trans (le_max_right ..))
        ((le_max_left ..).trans (le_max_right ..)) hy
    have he : y = Δ x := hstart.injective (hs.trans (hΔ x).symm)
    rw [← he]
    exact descend (le_max_left ..) (le_max_left ..)
      ((le_max_right ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..)) hy
  choose Δ hΔ using hq
  exact ⟨Δ, hΔ⟩

private theorem cylinderSmash_quotient (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    IsQuotientMap (Prod.map (id : I → I) (smashProjection X Y)) := by
  letI : T2Space (smash X Y) := smashHausdorff X Y
  have h := smashProjection_quotient X Y
  exact (continuous_id.prodMap h.continuous).isClosedMap.isQuotientMap
    (continuous_id.prodMap h.continuous) (Function.surjective_id.prodMap h.surjective)

/-- Descend a continuous function on suspended pairs that collapses the two
endpoint faces and both basepoint axes. -/
private def suspendedSmashMap {X Y Z : BasedSpace.{0}}
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (f : C(I × (X × Y), Z))
    (hf : ∀ t x y, t = 0 ∨ t = 1 ∨ x = X.point ∨ y = Y.point → f (t, x, y) = Z.point) :
    BasedMap (suspension (smash X Y)) Z := by
  let g (t : I) : smash X Y → Z :=
    Quot.lift (fun p : X × Y => f (t, p)) (fun a b h =>
      (hf t a.1 a.2 (Or.inr (Or.inr h.1))).trans (hf t b.1 b.2 (Or.inr (Or.inr h.2))).symm)
  let F : C(I × smash X Y, Z) :=
    ⟨fun p => g p.1 p.2, (cylinderSmash_quotient X Y).continuous_iff.2 f.continuous⟩
  refine suspDesc F ?_
  rintro ⟨t, z⟩ hz
  rcases hz with ht | ht | rfl
  · exact Quot.inductionOn z (fun p => hf t p.1 p.2 (Or.inl ht))
  · exact Quot.inductionOn z (fun p => hf t p.1 p.2 (Or.inr (Or.inl ht)))
  · exact hf t X.point Y.point (Or.inr (Or.inr (Or.inl rfl)))

private theorem suspendedSmashMap_apply {X Y Z : BasedSpace.{0}}
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (f : C(I × (X × Y), Z)) (hf) (t : I) (x : X) (y : Y) :
    suspendedSmashMap f hf (suspMk _ t (smashClass x y)) = f (t, x, y) := rfl

private def suspensionLeftMap {X Y X' : BasedSpace.{0}}
    [CompactSpace X] [CompactSpace Y] [CompactSpace X']
    [T2Space X] [T2Space Y] [T2Space X']
    (f : BasedMap (suspension X) X') : BasedMap (suspension (smash X Y)) (smash X' Y) :=
  suspendedSmashMap ⟨fun p => smashClass (f (suspMk X p.1 p.2.1)) p.2.2,
    (smashProjection_quotient X' Y).continuous.comp
      ((f.hom.continuous.comp ((continuous_suspMk X).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))⟩ (by
    intro t x y h
    change smashClass (f (suspMk X t x)) y = _
    rcases h with ht | ht | hx | hy
    · rw [suspMk_eq_point (Or.inl ht), f.point_eq]; exact smash_eq_point_of_axis (Or.inl rfl)
    · rw [suspMk_eq_point (Or.inr (Or.inl ht)), f.point_eq]; exact smash_eq_point_of_axis (Or.inl rfl)
    · rw [suspMk_eq_point (Or.inr (Or.inr hx)), f.point_eq]; exact smash_eq_point_of_axis (Or.inl rfl)
    · exact smash_eq_point_of_axis (Or.inr hy))

private def suspensionRightMap {X Y Y' : BasedSpace.{0}}
    [CompactSpace X] [CompactSpace Y] [CompactSpace Y']
    [T2Space X] [T2Space Y] [T2Space Y']
    (f : BasedMap (suspension Y) Y') : BasedMap (suspension (smash X Y)) (smash X Y') :=
  suspendedSmashMap ⟨fun p => smashClass p.2.1 (f (suspMk Y p.1 p.2.2)),
    (smashProjection_quotient X Y').continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (f.hom.continuous.comp ((continuous_suspMk Y).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))⟩ (by
    intro t x y h
    change smashClass x (f (suspMk Y t y)) = _
    rcases h with ht | ht | hx | hy
    · rw [suspMk_eq_point (Or.inl ht), f.point_eq]; exact smash_eq_point_of_axis (Or.inr rfl)
    · rw [suspMk_eq_point (Or.inr (Or.inl ht)), f.point_eq]; exact smash_eq_point_of_axis (Or.inr rfl)
    · exact smash_eq_point_of_axis (Or.inl hx)
    · rw [suspMk_eq_point (Or.inr (Or.inr hy)), f.point_eq]; exact smash_eq_point_of_axis (Or.inr rfl))


open private lineParameter_bijective lineParameter_boundary continuous_lineParameter
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private collapsedSet from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private diskClass_eq_point_of_boundary from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

private def lineIntervalHomeo : I ≃ₜ LineDisk :=
  continuous_lineParameter.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ lineParameter_bijective)

private def diskSuspensionSpace {D : Type} [TopologicalSpace D] (S : D → Prop) : BasedSpace.{0} :=
  based (BasedCollapse S) (basepoint S)

private def diskSuspensionFaces {D : Type} (S : D → Prop) (p : LineDisk × D) : Prop :=
  p.1.val ^ 2 = 1 ∨ S p.2

private def diskSuspensionForward {D : Type} [TopologicalSpace D] (S : D → Prop) :
    BasedMap (suspension (diskSuspensionSpace S)) (diskSuspensionSpace (diskSuspensionFaces S)) := by
  let X := diskSuspensionSpace S
  let faces := diskSuspensionFaces S
  let Y := diskSuspensionSpace faces
  let F : I × (Unit ⊕ D) → Y :=
    fun p => Sum.elim (fun _ => basepoint faces) (fun d => diskClass faces (lineParameter p.1, d)) p.2
  have hF : Continuous F := by
    let G (x : Unit ⊕ D) : C(I, Y) :=
      match x with
      | .inl _ => ContinuousMap.const _ (basepoint faces)
      | .inr x => ⟨fun t => diskClass faces (lineParameter t, x),
          (continuous_quot_mk.comp continuous_inr).comp
            (continuous_lineParameter.prodMk continuous_const)⟩
    have hG : Continuous G := by
      apply continuous_sum_dom.2
      refine ⟨continuous_of_discreteTopology, ContinuousMap.continuous_of_continuous_uncurry _ ?_⟩
      exact (continuous_quot_mk.comp continuous_inr).comp
        ((continuous_lineParameter.comp continuous_snd).prodMk continuous_fst)
    convert (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap using 1
    funext p
    obtain ⟨t, x⟩ := p
    cases x <;> rfl
  have hb (t : I) (x : Unit ⊕ D) (h : x ∈ collapsedSet S ∨ t = 0 ∨ t = 1) :
      F (t, x) = Y.point := by
    cases x with
    | inl => rfl
    | inr x =>
      apply diskClass_eq_point_of_boundary
      exact h.elim Or.inr (fun h => Or.inl ((lineParameter_boundary t).2 h))
  let H : C(I × X, Y) := liftInterval ⟨F, hF⟩ fun t x y (h : basedCollapseRel S x y) =>
    (hb t x (Or.inl h.1)).trans (hb t y (Or.inl h.2)).symm
  exact suspDesc H (by
    rintro ⟨t, x⟩ (ht | ht | rfl)
    · exact Quot.inductionOn x (fun p => hb t p (Or.inr (Or.inl ht)))
    · exact Quot.inductionOn x (fun p => hb t p (Or.inr (Or.inr ht)))
    · rfl)

private theorem diskSuspensionForward_apply {D : Type} [TopologicalSpace D] (S : D → Prop)
    (t : I) (d : D) :
    diskSuspensionForward S (suspMk _ t (diskClass S d)) =
      diskClass (diskSuspensionFaces S) (lineParameter t, d) := rfl

private def diskSuspensionInverse {D : Type} [TopologicalSpace D] (S : D → Prop) :
    BasedMap (diskSuspensionSpace (diskSuspensionFaces S)) (suspension (diskSuspensionSpace S)) := by
  let X := diskSuspensionSpace S
  let Y := suspension X
  let faces := diskSuspensionFaces S
  let F : Unit ⊕ (LineDisk × D) → Y :=
    Sum.elim (fun _ => Y.point) fun p => suspMk X (lineIntervalHomeo.symm p.1) (diskClass S p.2)
  have hF : Continuous F := continuous_sum_dom.2 ⟨continuous_const,
    (continuous_suspMk X).comp
      ((lineIntervalHomeo.symm.continuous.comp continuous_fst).prodMk
        ((continuous_quot_mk.comp continuous_inr).comp continuous_snd))⟩
  have hp (p : Unit ⊕ (LineDisk × D)) (h : p ∈ collapsedSet faces) : F p = Y.point := by
    rcases p with _ | ⟨t, d⟩
    · rfl
    · change t.val ^ 2 = 1 ∨ S d at h
      apply suspMk_eq_point
      rcases h with ht | hd
      · apply Or.imp_right (fun h => Or.inl h)
        apply (lineParameter_boundary _).1
        have he : lineParameter (lineIntervalHomeo.symm t) = t := lineIntervalHomeo.apply_symm_apply t
        rw [he]
        exact ht
      · exact Or.inr (Or.inr (diskClass_eq_point_of_boundary hd))
  exact ⟨⟨Quot.lift F (fun a b h => (hp a h.1).trans (hp b h.2).symm),
    continuous_quot_lift _ hF⟩, rfl⟩

private def diskSuspensionHomeo {D : Type} [TopologicalSpace D] (S : D → Prop) :
    diskSuspensionSpace (diskSuspensionFaces S) ≃ₜ suspension (diskSuspensionSpace S) where
  toFun := diskSuspensionInverse S
  invFun := diskSuspensionForward S
  left_inv z := by
    refine Quot.inductionOn z ?_
    rintro (⟨⟩ | ⟨t, d⟩)
    · exact (diskSuspensionForward S).point_eq
    · change diskSuspensionForward S (suspMk _ (lineIntervalHomeo.symm t) (diskClass S d)) = _
      rw [diskSuspensionForward_apply]
      exact congrArg (fun a => diskClass (diskSuspensionFaces S) (a, d))
        (lineIntervalHomeo.apply_symm_apply t)
  right_inv z := by
    refine Quot.inductionOn z ?_
    rintro ⟨t, p⟩
    refine Quot.inductionOn p ?_
    rintro (⟨⟩ | d)
    · exact (suspMk_eq_point (Or.inr (Or.inr rfl))).symm
    · change diskSuspensionInverse S (diskSuspensionForward S (suspMk _ t (diskClass S d))) = _
      rw [diskSuspensionForward_apply]
      exact congrArg (fun a => suspMk (diskSuspensionSpace S) a (diskClass S d))
        (lineIntervalHomeo.symm_apply_apply t)
  continuous_toFun := (diskSuspensionInverse S).hom.continuous
  continuous_invFun := (diskSuspensionForward S).hom.continuous

private def suspensionHomeomorph {X Y : BasedSpace.{0}} (e : X ≃ₜ Y)
    (h : e X.point = Y.point) : suspension X ≃ₜ suspension Y := by
  let f : BasedMap X Y := ⟨⟨e, e.continuous⟩, h⟩
  let g : BasedMap Y X := ⟨⟨e.symm, e.symm.continuous⟩, by exact (congrArg e.symm h).symm.trans (e.symm_apply_apply _)⟩
  exact {
    toFun := suspMap f
    invFun := suspMap g
    left_inv := fun p => Quot.inductionOn p fun a => congrArg (suspMk X a.1) (e.symm_apply_apply a.2)
    right_inv := fun p => Quot.inductionOn p fun a => congrArg (suspMk Y a.1) (e.apply_symm_apply a.2)
    continuous_toFun := (suspMap f).hom.continuous
    continuous_invFun := (suspMap g).hom.continuous }

private theorem suspendedBlockCollapse (n m N L : ℕ) :
    let faces (p : Disk n (Fin N) × Disk m (Fin L)) := onSphere p.1 ∨ onSphere p.2
    ∃ e : BasedCollapse (diskSuspensionFaces faces) ≃ₜ suspension (StagePair n m N L),
      e (basepoint _) = (suspension (StagePair n m N L)).point ∧
      ∀ t p q, e (diskClass _ (lineParameter t, p, q)) =
        suspMk _ t (smashClass (diskClass onSphere p) (diskClass onSphere q)) := by
  obtain ⟨e, hp, hd⟩ := MO.finiteProductSmash n m N L
  let S (p : Disk n (Fin N) × Disk m (Fin L)) := onSphere p.1 ∨ onSphere p.2
  refine ⟨(diskSuspensionHomeo S).trans (suspensionHomeomorph e hp), ?_, ?_⟩
  · exact suspMk_eq_point (Or.inl rfl)
  · intro t p q
    change suspMk _ (lineIntervalHomeo.symm (lineParameter t)) (e (diskClass S (p, q))) = _
    rw [show lineIntervalHomeo.symm (lineParameter t) = t from lineIntervalHomeo.symm_apply_apply t, hd]
    rfl


private def thomRankCast {s r : ℕ} (h : s = r) : BasedMap (thomStage s) (thomStage r) :=
  h ▸ BasedMap.id (thomStage s)

private theorem thomRankCast_disk {s r K : ℕ} (h : s = r) (p : Disk s (Fin K)) :
    thomRankCast h (finiteToUniversalThom s K (diskClass onSphere p)) =
      finiteToUniversalThom r K (diskClass onSphere (orderedDisk h (Equiv.refl _) p)) := by
  subst r
  rfl

private theorem blockSuspensionLeft_homotopic {W : StableModel} (r : Restrictions W)
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (hβ : ∀ n m N L, IsBlockMap n m N L (β n m N L))
    (n m N L : ℕ) :
    ∃ f : BasedMap (suspension (StagePair n m N L)) (StagePair (n + 1) m (1 + N) L),
      (∀ t x y, f (suspMk _ t (smashClass x y)) =
        smashClass (r.structureMap n N (suspMk _ t x)) y) ∧
      ((W.maps (n + m)).comp (suspMap ((finiteInclusion (n + m) (N + L)).comp
        (β n m N L)))).hom.Homotopic
        ((thomRankCast (show (n + 1) + m = n + m + 1 by omega)).comp
          ((finiteInclusion ((n + 1) + m) ((1 + N) + L)).comp
            ((β (n + 1) m (1 + N) L).comp f))).hom := by
  letI : CompactSpace (T n N) := finiteThom_compact n N
  letI : CompactSpace (T m L) := finiteThom_compact m L
  letI : CompactSpace (T (n + 1) (1 + N)) := finiteThom_compact (n + 1) (1 + N)
  letI : T2Space (T n N) := finiteThom_t2 n N
  letI : T2Space (T m L) := finiteThom_t2 m L
  letI : T2Space (T (n + 1) (1 + N)) := finiteThom_t2 (n + 1) (1 + N)
  let f := suspensionLeftMap (Y := T m L) (r.structureMap n N)
  have hf t x y : f (suspMk _ t (smashClass x y)) =
      smashClass (r.structureMap n N (suspMk _ t x)) y := rfl
  obtain ⟨e, hp, hd⟩ := suspendedBlockCollapse n m N L
  refine ⟨f, hf, homotopicThomBlock e hp _ _ ?_ ?_ (MO.blockSuspensionCompatibility n m N L).1⟩
  · rintro ⟨t, p, q⟩
    obtain ⟨a, rfl⟩ := lineParameter_bijective.2 t
    rw [hd]
    change W.maps (n + m) (suspMk _ a
      (finiteToUniversalThom (n + m) (N + L)
        (β n m N L (smashClass (diskClass onSphere p) (diskClass onSphere q))))) = _
    rw [blockMap_diskClasses (hβ n m N L), W.geometricStructure]
    rfl
  · rintro ⟨t, p, q⟩
    obtain ⟨a, rfl⟩ := lineParameter_bijective.2 t
    rw [hd]
    let x : T n N := diskClass onSphere p
    let y : T m L := diskClass onSphere q
    let k : (n + 1) + m = n + m + 1 := by omega
    let F (z : StagePair (n + 1) m (1 + N) L) :=
      thomRankCast k (finiteToUniversalThom _ _ (β (n + 1) m (1 + N) L z))
    change F (f (suspMk _ a (smashClass x y))) = _
    refine (congrArg F (hf a x y)).trans ?_
    refine (congrArg (fun z => F (smashClass z y)) (r.structure_eq n N a p)).trans ?_
    refine (congrArg (fun z => thomRankCast k (finiteToUniversalThom _ _ z))
      (blockMap_diskClasses (hβ (n + 1) m (1 + N) L)
        (stabilizeDisk n N (lineParameter a) p) q)).trans ?_
    exact thomRankCast_disk k _

private theorem blockSuspensionRight_homotopic {W : StableModel} (r : Restrictions W)
    (β : ∀ n m N L, BasedMap (StagePair n m N L) (T (n + m) (N + L)))
    (hβ : ∀ n m N L, IsBlockMap n m N L (β n m N L))
    (n m N L : ℕ) :
    ∃ f : BasedMap (suspension (StagePair n m N L)) (StagePair n (m + 1) N (1 + L)),
      (∀ t x y, f (suspMk _ t (smashClass x y)) =
        smashClass x (r.structureMap m L (suspMk _ t y))) ∧
      ((W.maps (n + m)).comp (suspMap ((finiteInclusion (n + m) (N + L)).comp
        (β n m N L)))).hom.Homotopic
        ((thomRankCast (show n + (m + 1) = n + m + 1 by omega)).comp
          ((finiteInclusion (n + (m + 1)) (N + (1 + L))).comp
            ((β n (m + 1) N (1 + L)).comp f))).hom := by
  letI : CompactSpace (T n N) := finiteThom_compact n N
  letI : CompactSpace (T m L) := finiteThom_compact m L
  letI : CompactSpace (T (m + 1) (1 + L)) := finiteThom_compact (m + 1) (1 + L)
  letI : T2Space (T n N) := finiteThom_t2 n N
  letI : T2Space (T m L) := finiteThom_t2 m L
  letI : T2Space (T (m + 1) (1 + L)) := finiteThom_t2 (m + 1) (1 + L)
  let f := suspensionRightMap (X := T n N) (r.structureMap m L)
  have hf t x y : f (suspMk _ t (smashClass x y)) =
      smashClass x (r.structureMap m L (suspMk _ t y)) := rfl
  obtain ⟨e, hp, hd⟩ := suspendedBlockCollapse n m N L
  refine ⟨f, hf, homotopicThomBlock e hp _ _ ?_ ?_ (MO.blockSuspensionCompatibility n m N L).2⟩
  · rintro ⟨t, p, q⟩
    obtain ⟨a, rfl⟩ := lineParameter_bijective.2 t
    rw [hd]
    change W.maps (n + m) (suspMk _ a
      (finiteToUniversalThom (n + m) (N + L)
        (β n m N L (smashClass (diskClass onSphere p) (diskClass onSphere q))))) = _
    rw [blockMap_diskClasses (hβ n m N L), W.geometricStructure]
    rfl
  · rintro ⟨t, p, q⟩
    obtain ⟨a, rfl⟩ := lineParameter_bijective.2 t
    rw [hd]
    let x : T n N := diskClass onSphere p
    let y : T m L := diskClass onSphere q
    let k : n + (m + 1) = n + m + 1 := by omega
    let F (z : StagePair n (m + 1) N (1 + L)) :=
      thomRankCast k (finiteToUniversalThom _ _ (β n (m + 1) N (1 + L) z))
    change F (f (suspMk _ a (smashClass x y))) = _
    refine (congrArg F (hf a x y)).trans ?_
    refine (congrArg (fun z => F (smashClass x z)) (r.structure_eq m L a q)).trans ?_
    refine (congrArg (fun z => thomRankCast k (finiteToUniversalThom _ _ z))
      (blockMap_diskClasses (hβ n (m + 1) N (1 + L))
        p (stabilizeDisk m L (lineParameter a) q))).trans ?_
    exact thomRankCast_disk k _


private theorem suspMap_comp {X Y Z : BasedSpace.{0}} (g : BasedMap Y Z) (f : BasedMap X Y) :
    suspMap (g.comp f) = (suspMap g).comp (suspMap f) :=
  BasedMap.ext fun x => Quot.inductionOn x fun _ => rfl

private theorem pullback_comp_apply {X Y Z : BasedSpace.{0}} (f : BasedMap X Y) (g : BasedMap Y Z)
    (k : ℤ) (u : Reduced Z k) :
    pullback F₂ k (g.comp f) u = pullback F₂ k f (pullback F₂ k g u) :=
  congrArg (fun (g : Reduced Z k ⟶ Reduced X k) => g u) (pullback_comp f g k)

private theorem degreeCast_trans_apply {X : BasedSpace.{0}} {a b c : ℤ}
    (h : a = b) (j : b = c) (u : Reduced X a) :
    degreeCast X j (degreeCast X h u) = degreeCast X (h.trans j) u := by
  cases h
  cases j
  rfl

private theorem finiteStructure_eq {W : StableModel} (r : Restrictions W)
    (h : FiniteStages.Expected.finiteStructure_spec) (n N : ℕ) :
    r.structureMap n N = FiniteStages.finiteStructure n N := by
  have hr := r.structure_eq n N
  have hs := h n N
  obtain ⟨e, he, hd⟩ := MO.finiteSuspensionModel n N
  apply BasedMap.ext
  intro z
  rw [← e.symm_apply_apply z]
  refine Quot.inductionOn (e z) ?_
  rintro (u | ⟨t, p⟩)
  · cases u
    change r.structureMap n N (e.symm (basepoint _)) =
      FiniteStages.finiteStructure n N (e.symm (basepoint _))
    rw [show e.symm (basepoint _) = (suspension (T n N)).point from
      (congrArg e.symm he).symm.trans (e.symm_apply_apply _)]
    exact (r.structureMap n N).point_eq.trans (FiniteStages.finiteStructure n N).point_eq.symm
  obtain ⟨a, rfl⟩ := lineParameter_bijective.2 t
  have hh := (congrArg e.symm (hd a p)).symm.trans (e.symm_apply_apply _)
  exact (congrArg (r.structureMap n N) hh).trans
    ((hr a p).trans ((hs a p).symm.trans (congrArg (FiniteStages.finiteStructure n N) hh.symm)))

private theorem finiteSuspensionSquare {W : StableModel} (r : Restrictions W)
    (h₁ : FiniteStages.Expected.finiteStructure_spec)
    (h₂ : FiniteStages.Expected.finiteStructure_natural)
    (n N : ℕ) :
    (finiteInclusion (n + 1) (1 + N)).comp (r.structureMap n N) =
      (W.maps n).comp (suspMap (finiteInclusion n N)) := by
  rw [finiteStructure_eq r h₁]
  exact h₂ W n N

private theorem restriction_via_universal {W : StableModel} (r : Restrictions W) (n N : ℕ)
    (q : ℤ) (x : W.M q) :
    r.r n N q x = pullback F₂ _ (finiteInclusion n N)
      (W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x)) := by
  have hf : r.finite n N = finiteInclusion n N := BasedMap.ext (r.finite_eq n N)
  rw [r.evaluation, hf]
  rfl

set_option maxHeartbeats 1000000 in
private theorem suspendBlockPullback {W : StableModel} (r : Restrictions W)
    (h₁ : FiniteStages.Expected.finiteStructure_spec)
    (h₂ : FiniteStages.Expected.finiteStructure_natural)
    {Z Z' : BasedSpace.{0}} (cZ : ∃ C : BasedCW.{0}, C.toBasedSpace = Z)
    {s s' K K' : ℕ} (hs : s' = s + 1) (q : ℤ)
    (β : BasedMap Z (T s K)) (β' : BasedMap Z' (T s' K'))
    (f : BasedMap (suspension Z) Z')
    (h : ((W.maps s).comp (suspMap ((finiteInclusion s K).comp β))).hom.Homotopic
      ((thomRankCast hs).comp ((finiteInclusion s' K').comp (β'.comp f))).hom) :
    ∃ a, IsSuspension W Z ((s : ℤ) + q) a ∧
      ∀ x, a (pullback F₂ _ β (r.r s K q x)) =
        pullback F₂ _ f (degreeCast Z' (show (s' : ℤ) + q = (s : ℤ) + q + 1 by omega)
          (pullback F₂ _ β' (r.r s' K' q x))) := by
  subst s'
  obtain ⟨C, hC⟩ := cZ
  obtain ⟨a, ha⟩ := normalizedSuspension_of_basedCW W C hC ((s : ℤ) + q)
  obtain ⟨b, hb, hR⟩ := r.suspensionNatural s K q
  refine ⟨a, ha, fun x => ?_⟩
  let k : ℤ := (s : ℤ) + q + 1
  let j : ((s + 1 : ℕ) : ℤ) + q = k := by dsimp [k]; omega
  let v := degreeCast (thomStage (s + 1)) j
    (W.b (s + 1) q (evaluate W.E (EM.Specs.spectrum W.D) (s + 1) q x))
  rw [normalizedSuspension_natural W _ β ha hb, hR x, ← degreeCast_to_cast _ j]
  rw [restriction_via_universal r (s + 1) (1 + K), restriction_via_universal r (s + 1) K']
  rw [degreeCast_pullback (finiteInclusion (s + 1) (1 + K)), degreeCast_pullback β',
    degreeCast_pullback (finiteInclusion (s + 1) K')]
  change pullback F₂ k (suspMap β)
      (pullback F₂ k (r.structureMap s K) (pullback F₂ k (finiteInclusion (s + 1) (1 + K)) v)) =
    pullback F₂ k f (pullback F₂ k β' (pullback F₂ k (finiteInclusion (s + 1) K') v))
  rw [← pullback_comp_apply (r.structureMap s K), finiteSuspensionSquare r h₁ h₂,
    ← pullback_comp_apply (suspMap β), ← pullback_comp_apply f,
    ← pullback_comp_apply (β'.comp f)]
  have hmap : ((W.maps s).comp (suspMap (finiteInclusion s K))).comp (suspMap β) =
      (W.maps s).comp (suspMap ((finiteInclusion s K).comp β)) :=
    BasedMap.ext fun z => Quot.inductionOn z fun _ => rfl
  rw [hmap]
  exact congrArg (fun (g : Reduced (thomStage (s + 1)) k ⟶ Reduced (suspension Z) k) => g v)
    (pullback_homotopic (show _ from h) k)


private def degreeCastEquiv (X : BasedSpace.{0}) {a b : ℤ} (h : a = b) :
    Reduced X a ≃ₗ[F₂] Reduced X b :=
  (eqToIso (congrArg (Reduced X) h)).toLinearEquiv

private theorem suspensionTransport {W : StableModel} {X : BasedSpace.{0}} {a b : ℤ}
    (h : a = b) (s : Reduced X a ≃ₗ[F₂] Reduced (suspension X) (a + 1))
    (hs : IsSuspension W X a s) :
    IsSuspension W X b
      (((degreeCastEquiv X h.symm).trans s).trans
        (degreeCastEquiv (suspension X) (congrArg (· + 1) h))) := by
  cases h
  exact hs

set_option maxHeartbeats 1000000 in
private theorem suspendBlockPullback_cast {W : StableModel} (r : Restrictions W)
    (h₁ : FiniteStages.Expected.finiteStructure_spec)
    (h₂ : FiniteStages.Expected.finiteStructure_natural)
    {Z Z' : BasedSpace.{0}} (cZ : ∃ C : BasedCW.{0}, C.toBasedSpace = Z)
    {s s' K K' : ℕ} (hs : s' = s + 1) (q : ℤ) {k k' : ℤ}
    (hk : (s : ℤ) + q = k) (hk' : (s' : ℤ) + q = k')
    (hdeg : k' = k + 1)
    (β : BasedMap Z (T s K)) (β' : BasedMap Z' (T s' K'))
    (f : BasedMap (suspension Z) Z')
    (h : ((W.maps s).comp (suspMap ((finiteInclusion s K).comp β))).hom.Homotopic
      ((thomRankCast hs).comp ((finiteInclusion s' K').comp (β'.comp f))).hom) :
    ∃ a, IsSuspension W Z k a ∧
      ∀ x, a (pullback F₂ _ β (degreeCast (T s K) hk (r.r s K q x))) =
        pullback F₂ _ f (degreeCast Z' hdeg
          (pullback F₂ _ β' (degreeCast (T s' K') hk' (r.r s' K' q x)))) := by
  subst k
  subst k'
  obtain ⟨a, ha, hA⟩ := suspendBlockPullback r h₁ h₂ cZ hs q β β' f h
  exact ⟨a, ha, hA⟩

private theorem existsBlockStages {W : StableModel} (r : Restrictions W)
    (h₁ : FiniteStages.Expected.finiteStructure_spec)
    (h₂ : FiniteStages.Expected.finiteStructure_natural) :
    Nonempty (BlockStages W r) := by
  choose β hβ using existsBlockMap
  refine ⟨{
    β := β
    geometric := hβ
    ambientLeft := blockAmbientLeft_pullback r β hβ
    ambientRight := blockAmbientRight_pullback r β hβ
    suspensionLeft := ?_
    suspensionRight := ?_ }⟩
  · intro n m N L
    obtain ⟨f, hf, h⟩ := blockSuspensionLeft_homotopic r β hβ n m N L
    refine ⟨f, hf, fun q => ?_⟩
    exact suspendBlockPullback_cast r h₁ h₂ (smashBasedCW_conditional n m N L)
      (by omega) q (by push_cast; rfl) (by push_cast; rfl) (by omega)
      (β n m N L) (β (n + 1) m (1 + N) L) f h
  · intro n m N L
    obtain ⟨f, hf, h⟩ := blockSuspensionRight_homotopic r β hβ n m N L
    refine ⟨f, hf, fun q => ?_⟩
    exact suspendBlockPullback_cast r h₁ h₂ (smashBasedCW_conditional n m N L)
      (by omega) q (by push_cast; rfl) (by push_cast; rfl) (by omega)
      (β n m N L) (β n (m + 1) N (1 + L)) f h


open P202Specs.AlexanderWhitney (Diagonal)

private theorem comparison_tmul {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (q n m N L : ℕ) (i : Diagonal q) (x : Grade W i.val.1) (y : Grade W i.val.2) :
    comparison r e q n m N L (DirectSum.lof F₂ _ _ i (x ⊗ₜ[F₂] y)) =
      degreeCast (StagePair n m N L)
        (show ((n + i.val.1 + (m + i.val.2) : ℕ) : ℤ) = (n + m + q : ℕ) by
          have := i.property
          omega)
        (e.cross n m N L (n + i.val.1) (m + i.val.2)
          (degreeCast (T n N) (Nat.cast_add n i.val.1).symm (r.r n N i.val.1 x))
          (degreeCast (T m L) (Nat.cast_add m i.val.2).symm (r.r m L i.val.2 y))) := by
  unfold comparison
  rw [DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]

/-- Compare two linear maps out of the diagonal tensor sum on pure tensors. -/
private theorem tensorDegree_ext {W : StableModel} {q : ℕ} {A : Type}
    [AddCommGroup A] [Module F₂ A] {f g : TensorDegree W q →ₗ[F₂] A}
    (h : ∀ (i : Diagonal q) (x : Grade W i.val.1) (y : Grade W i.val.2),
      f (DirectSum.lof F₂ _ _ i (x ⊗ₜ[F₂] y)) =
        g (DirectSum.lof F₂ _ _ i (x ⊗ₜ[F₂] y))) : f = g := by
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  exact h i

private theorem comparison_ambientLeft_of_cross {W : StableModel}
    (r : Restrictions W) (e : ExteriorProducts) (n m N L : ℕ)
    (f : BasedMap (StagePair n m N L) (StagePair n m (N + 1) L))
    (h : ∀ (p q : ℕ) (x : Reduced (T n (N + 1)) p) (y : Reduced (T m L) q),
      pullback F₂ _ f (e.cross n m (N + 1) L p q x y) =
        e.cross n m N L p q (pullback F₂ _ (r.ambient n N) x) y)
    (q : ℕ) (z : TensorDegree W q) :
    pullback F₂ _ f (comparison r e q n m (N + 1) L z) = comparison r e q n m N L z := by
  have he : (pullback F₂ _ f).hom ∘ₗ comparison r e q n m (N + 1) L = comparison r e q n m N L := by
    apply tensorDegree_ext
    intro i x y
    change pullback F₂ _ f (comparison r e q n m (N + 1) L _) = comparison r e q n m N L _
    rw [comparison_tmul, comparison_tmul, ← degreeCast_pullback f, h,
      ← degreeCast_pullback (r.ambient n N), r.ambientNatural]
  exact LinearMap.congr_fun he z

private theorem comparison_ambientRight_of_cross {W : StableModel}
    (r : Restrictions W) (e : ExteriorProducts) (n m N L : ℕ)
    (f : BasedMap (StagePair n m N L) (StagePair n m N (L + 1)))
    (h : ∀ (p q : ℕ) (x : Reduced (T n N) p) (y : Reduced (T m (L + 1)) q),
      pullback F₂ _ f (e.cross n m N (L + 1) p q x y) =
        e.cross n m N L p q x (pullback F₂ _ (r.ambient m L) y))
    (q : ℕ) (z : TensorDegree W q) :
    pullback F₂ _ f (comparison r e q n m N (L + 1) z) = comparison r e q n m N L z := by
  have he : (pullback F₂ _ f).hom ∘ₗ comparison r e q n m N (L + 1) = comparison r e q n m N L := by
    apply tensorDegree_ext
    intro i x y
    change pullback F₂ _ f (comparison r e q n m N (L + 1) _) = comparison r e q n m N L _
    rw [comparison_tmul, comparison_tmul, ← degreeCast_pullback f, h,
      ← degreeCast_pullback (r.ambient m L), r.ambientNatural]
  exact LinearMap.congr_fun he z


private def suspensionDegreeCast {X : BasedSpace.{0}} {a b : ℤ} (h : a = b)
    (s : Reduced X a ≃ₗ[F₂] Reduced (suspension X) (a + 1)) :
    Reduced X b ≃ₗ[F₂] Reduced (suspension X) (b + 1) :=
  ((degreeCastEquiv X h.symm).trans s).trans
    (degreeCastEquiv (suspension X) (congrArg (· + 1) h))

private theorem suspensionDegreeCast_apply {X : BasedSpace.{0}} {a b : ℤ} (h : a = b)
    (s : Reduced X a ≃ₗ[F₂] Reduced (suspension X) (a + 1)) (x : Reduced X a) :
    suspensionDegreeCast h s (degreeCast X h x) =
      degreeCast (suspension X) (congrArg (· + 1) h) (s x) := by
  cases h
  rfl

private theorem natRestriction_suspension {W : StableModel} (r : Restrictions W)
    (n N t : ℕ) :
    ∃ s, IsSuspension W (T n N) (↑(n + t) : ℤ) s ∧
      ∀ x : Grade W t,
        s (degreeCast (T n N) (Nat.cast_add n t).symm (r.r n N t x)) =
          pullback F₂ _ (r.structureMap n N)
            (degreeCast (T (n + 1) (1 + N)) (by omega)
              (degreeCast (T (n + 1) (1 + N)) (Nat.cast_add (n + 1) t).symm
                (r.r (n + 1) (1 + N) t x))) := by
  obtain ⟨s, hs, hr⟩ := r.suspensionNatural n N (t : ℤ)
  let h : (n : ℤ) + t = ((n + t : ℕ) : ℤ) := (Nat.cast_add n t).symm
  refine ⟨suspensionDegreeCast h s, suspensionTransport h s hs, fun x => ?_⟩
  rw [suspensionDegreeCast_apply, hr x, ← degreeCast_to_cast _ (by omega :
    ((n + 1 : ℕ) : ℤ) + (t : ℤ) = (n : ℤ) + t + 1)]
  rw [degreeCast_pullback, degreeCast_trans_apply, degreeCast_trans_apply]

set_option maxHeartbeats 1200000 in
private theorem suspendComparisonLeft_of_cross {W : StableModel}
    (r : Restrictions W) (e : ExteriorProducts) (n m N L : ℕ)
    (f : BasedMap (suspension (StagePair n m N L)) (StagePair (n + 1) m (1 + N) L))
    (h : ∀ (p q : ℕ)
        (s : Reduced (T n N) p ≃ₗ[F₂] Reduced (suspension (T n N)) ((p : ℤ) + 1))
        (t : Reduced (StagePair n m N L) (↑(p + q) : ℤ) ≃ₗ[F₂]
          Reduced (suspension (StagePair n m N L)) ((↑(p + q) : ℤ) + 1)),
      IsSuspension W (T n N) p s → IsSuspension W (StagePair n m N L) (↑(p + q) : ℤ) t →
      ∀ a : Reduced (T n N) p, ∀ b : Reduced (T m L) q,
      ∀ a' : Reduced (T (n + 1) (1 + N)) (↑(p + 1) : ℤ),
        s a = pullback F₂ _ (r.structureMap n N)
          (degreeCast (T (n + 1) (1 + N)) (Nat.cast_add p 1) a') →
        t (e.cross n m N L p q a b) =
          pullback F₂ _ f (degreeCast (StagePair (n + 1) m (1 + N) L) (by omega)
            (e.cross (n + 1) m (1 + N) L (p + 1) q a' b)))
    (q : ℕ)
    (s : Reduced (StagePair n m N L) ((n + m + q : ℕ) : ℤ) ≃ₗ[F₂]
      Reduced (suspension (StagePair n m N L)) (((n + m + q : ℕ) : ℤ) + 1))
    (hs : IsSuspension W (StagePair n m N L) ((n + m + q : ℕ) : ℤ) s)
    (z : TensorDegree W q) :
    s (comparison r e q n m N L z) = pullback F₂ _ f
      (degreeCast (StagePair (n + 1) m (1 + N) L) (by omega)
        (comparison r e q (n + 1) m (1 + N) L z)) := by
  have he : s.toLinearMap ∘ₗ comparison r e q n m N L =
      (pullback F₂ _ f).hom ∘ₗ degreeCast (StagePair (n + 1) m (1 + N) L) (by omega) ∘ₗ
        comparison r e q (n + 1) m (1 + N) L := by
    apply tensorDegree_ext
    intro i x y
    change s (comparison r e q n m N L _) = pullback F₂ _ f (degreeCast _ _ (comparison r e q (n + 1) m (1 + N) L _))
    rw [comparison_tmul, comparison_tmul, degreeCast_trans_apply]
    let p := n + i.val.1
    let d := m + i.val.2
    let j : ((n + m + q : ℕ) : ℤ) = (↑(p + d) : ℤ) := by have := i.property; dsimp [p, d]; omega
    let t := suspensionDegreeCast j s
    have ht : IsSuspension W (StagePair n m N L) (↑(p + d) : ℤ) t := suspensionTransport j s hs
    obtain ⟨u, hu, hx⟩ := natRestriction_suspension r n N i.val.1
    let a := degreeCast (T n N) (Nat.cast_add n i.val.1).symm (r.r n N i.val.1 x)
    let b := degreeCast (T m L) (Nat.cast_add m i.val.2).symm (r.r m L i.val.2 y)
    let a' : Reduced (T (n + 1) (1 + N)) ((p + 1 : ℕ) : ℤ) :=
      degreeCast (T (n + 1) (1 + N)) (by dsimp [p]; omega) (r.r (n + 1) (1 + N) i.val.1 x)
    have haa : u a = pullback F₂ _ (r.structureMap n N)
        (degreeCast (T (n + 1) (1 + N)) (Nat.cast_add p 1) a') := by
      dsimp only [a, a']
      rw [hx, degreeCast_trans_apply, degreeCast_trans_apply]
      rfl
    have HH := h p d u t hu ht a b a' haa
    have HT (v : Reduced (StagePair n m N L) ((p + d : ℕ) : ℤ)) :
        t v = degreeCast (suspension (StagePair n m N L)) (congrArg (· + 1) j)
          (s (degreeCast (StagePair n m N L) j.symm v)) := rfl
    rw [HT] at HH
    apply (degreeCastEquiv (suspension (StagePair n m N L)) (congrArg (· + 1) j)).injective
    change degreeCast (suspension (StagePair n m N L)) (congrArg (· + 1) j) _ =
      degreeCast (suspension (StagePair n m N L)) (congrArg (· + 1) j) _
    rw [degreeCast_pullback, degreeCast_trans_apply]
    refine HH.trans ?_
    apply congrArg (fun v => pullback F₂ _ f v)
    have move {p' : ℕ} (hp : p' = p + 1) (u' : Reduced (T (n + 1) (1 + N)) p') :
        degreeCast (StagePair (n + 1) m (1 + N) L) (by omega :
          ((p + 1 + d : ℕ) : ℤ) = (↑(p + d) : ℤ) + 1)
          (e.cross (n + 1) m (1 + N) L (p + 1) d
            (degreeCast (T (n + 1) (1 + N)) (congrArg Nat.cast hp) u') b) =
        degreeCast (StagePair (n + 1) m (1 + N) L) (by omega :
          ((p' + d : ℕ) : ℤ) = (↑(p + d) : ℤ) + 1)
          (e.cross (n + 1) m (1 + N) L p' d u' b) := by
      subst p'
      rfl
    dsimp only [a']
    rw [← degreeCast_trans_apply (Nat.cast_add (n + 1) i.val.1).symm
      (congrArg Nat.cast (show n + 1 + i.val.1 = p + 1 by dsimp [p]; omega))]
    exact move (by dsimp [p]; omega) _
  exact LinearMap.congr_fun he z


set_option maxHeartbeats 1200000 in
private theorem suspendComparisonRight_of_cross {W : StableModel}
    (r : Restrictions W) (e : ExteriorProducts) (n m N L : ℕ)
    (f : BasedMap (suspension (StagePair n m N L)) (StagePair n (m + 1) N (1 + L)))
    (h : ∀ (p q : ℕ)
        (s : Reduced (T m L) q ≃ₗ[F₂] Reduced (suspension (T m L)) ((q : ℤ) + 1))
        (t : Reduced (StagePair n m N L) (↑(p + q) : ℤ) ≃ₗ[F₂]
          Reduced (suspension (StagePair n m N L)) ((↑(p + q) : ℤ) + 1)),
      IsSuspension W (T m L) q s → IsSuspension W (StagePair n m N L) (↑(p + q) : ℤ) t →
      ∀ a : Reduced (T n N) p, ∀ b : Reduced (T m L) q,
      ∀ b' : Reduced (T (m + 1) (1 + L)) (↑(q + 1) : ℤ),
        s b = pullback F₂ _ (r.structureMap m L)
          (degreeCast (T (m + 1) (1 + L)) (Nat.cast_add q 1) b') →
        t (e.cross n m N L p q a b) =
          pullback F₂ _ f (degreeCast (StagePair n (m + 1) N (1 + L)) (by omega)
            (e.cross n (m + 1) N (1 + L) p (q + 1) a b')))
    (q : ℕ)
    (s : Reduced (StagePair n m N L) ((n + m + q : ℕ) : ℤ) ≃ₗ[F₂]
      Reduced (suspension (StagePair n m N L)) (((n + m + q : ℕ) : ℤ) + 1))
    (hs : IsSuspension W (StagePair n m N L) ((n + m + q : ℕ) : ℤ) s)
    (z : TensorDegree W q) :
    s (comparison r e q n m N L z) = pullback F₂ _ f
      (degreeCast (StagePair n (m + 1) N (1 + L)) (by omega)
        (comparison r e q n (m + 1) N (1 + L) z)) := by
  have he : s.toLinearMap ∘ₗ comparison r e q n m N L =
      (pullback F₂ _ f).hom ∘ₗ degreeCast (StagePair n (m + 1) N (1 + L)) (by omega) ∘ₗ
        comparison r e q n (m + 1) N (1 + L) := by
    apply tensorDegree_ext
    intro i x y
    change s (comparison r e q n m N L _) = pullback F₂ _ f (degreeCast _ _ (comparison r e q n (m + 1) N (1 + L) _))
    rw [comparison_tmul, comparison_tmul, degreeCast_trans_apply]
    let p := n + i.val.1
    let d := m + i.val.2
    let j : ((n + m + q : ℕ) : ℤ) = (↑(p + d) : ℤ) := by have := i.property; dsimp [p, d]; omega
    let t := suspensionDegreeCast j s
    have ht : IsSuspension W (StagePair n m N L) (↑(p + d) : ℤ) t := suspensionTransport j s hs
    obtain ⟨u, hu, hy⟩ := natRestriction_suspension r m L i.val.2
    let a := degreeCast (T n N) (Nat.cast_add n i.val.1).symm (r.r n N i.val.1 x)
    let b := degreeCast (T m L) (Nat.cast_add m i.val.2).symm (r.r m L i.val.2 y)
    let b' : Reduced (T (m + 1) (1 + L)) ((d + 1 : ℕ) : ℤ) :=
      degreeCast (T (m + 1) (1 + L)) (by dsimp [d]; omega) (r.r (m + 1) (1 + L) i.val.2 y)
    have hbb : u b = pullback F₂ _ (r.structureMap m L)
        (degreeCast (T (m + 1) (1 + L)) (Nat.cast_add d 1) b') := by
      dsimp only [b, b']
      rw [hy, degreeCast_trans_apply, degreeCast_trans_apply]
      rfl
    have HH := h p d u t hu ht a b b' hbb
    have HT (v : Reduced (StagePair n m N L) ((p + d : ℕ) : ℤ)) :
        t v = degreeCast (suspension (StagePair n m N L)) (congrArg (· + 1) j)
          (s (degreeCast (StagePair n m N L) j.symm v)) := rfl
    rw [HT] at HH
    apply (degreeCastEquiv (suspension (StagePair n m N L)) (congrArg (· + 1) j)).injective
    change degreeCast (suspension (StagePair n m N L)) (congrArg (· + 1) j) _ =
      degreeCast (suspension (StagePair n m N L)) (congrArg (· + 1) j) _
    rw [degreeCast_pullback, degreeCast_trans_apply]
    refine HH.trans ?_
    apply congrArg (fun v => pullback F₂ _ f v)
    have move {d' : ℕ} (hd : d' = d + 1) (v' : Reduced (T (m + 1) (1 + L)) d') :
        degreeCast (StagePair n (m + 1) N (1 + L)) (by omega :
          ((p + (d + 1) : ℕ) : ℤ) = (↑(p + d) : ℤ) + 1)
          (e.cross n (m + 1) N (1 + L) p (d + 1) a
            (degreeCast (T (m + 1) (1 + L)) (congrArg Nat.cast hd) v')) =
        degreeCast (StagePair n (m + 1) N (1 + L)) (by omega :
          ((p + d' : ℕ) : ℤ) = (↑(p + d) : ℤ) + 1)
          (e.cross n (m + 1) N (1 + L) p d' a v') := by
      subst d'
      rfl
    dsimp only [b']
    rw [← degreeCast_trans_apply (Nat.cast_add (m + 1) i.val.2).symm
      (congrArg Nat.cast (show m + 1 + i.val.2 = d + 1 by dsimp [d]; omega))]
    exact move (by dsimp [d]; omega) _
  exact LinearMap.congr_fun he z


open HomologicalComplex
open Homology.Specs (Pair HC HCR reducedHC relativeCohomologyFunctor reducedCohomologyFunctor
  cohomologyFunctor cohomologyCross)
open MOClasses.Specs (pointPair pointPairToReduced)
open P202Specs.RelativeSingularChains (projection)
open P202Specs.SingularChains (reducedFunctor)
open P202Specs.CohomologyPairs (dualComplexFunctor)
open P202Specs.GoodPairQuotient (quotientPair quotientPairMap quotientProjection)
open P202Specs.AlexanderWhitney (productSpace firstProjection secondProjection)
open P202Specs.CupProduct (hPullback)
open P202.CupProduct (hCup)
open FieldProducts.Specs (forget)
open Specs.ConeProduct (smashQuotientPair)

attribute [local instance] Specs.ConeProduct.finiteCompact Specs.ConeProduct.finiteHausdorff

private def basedTopMap {X Y : BasedSpace.{0}} (f : BasedMap X Y) : X.space ⟶ Y.space :=
  TopCat.ofHom f.hom

private def productTopMap {X Y X' Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    productSpace X Y ⟶ productSpace X' Y' :=
  TopCat.ofHom ⟨Prod.map f g, f.hom.continuous.prodMap g.hom.continuous⟩

private theorem absoluteCross_natural {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (p q : ℕ) (a : HC F₂ X' p) (b : HC F₂ Y' q) :
    (cohomologyFunctor F₂ (↑(p + q) : ℤ)).map (productTopMap f g).op
      (cohomologyCross F₂ X' Y' p q a b) =
    cohomologyCross F₂ X Y p q ((cohomologyFunctor F₂ p).map f.op a)
      ((cohomologyFunctor F₂ q).map g.op b) := by
  let F := cohomologyFunctor F₂ (p : ℤ)
  let G := cohomologyFunctor F₂ (q : ℤ)
  have hp : productTopMap f g ≫ firstProjection X' Y' = firstProjection X Y ≫ f := rfl
  have hq : productTopMap f g ≫ secondProjection X' Y' = secondProjection X Y ≫ g := rfl
  have hm₁ : F.map (firstProjection X' Y').op ≫ F.map (productTopMap f g).op =
      F.map f.op ≫ F.map (firstProjection X Y).op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, hp]
  have hm₂ : G.map (secondProjection X' Y').op ≫ G.map (productTopMap f g).op =
      G.map g.op ≫ G.map (secondProjection X Y).op := by
    rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, hq]
  have h₁ := congrArg (fun (u : HC F₂ X' p ⟶ HC F₂ (productSpace X Y) p) => u a) hm₁
  have h₂ := congrArg (fun (u : HC F₂ Y' q ⟶ HC F₂ (productSpace X Y) q) => u b) hm₂
  exact (P202.CupProduct.represented_product_natural F₂ (hCup F₂)
    (P202.CupProduct.hCup_represents F₂) (productTopMap f g) p q _ _).trans
    (congrArg₂ (fun x y => hCup F₂ (productSpace X Y) p q x y) h₁ h₂)

private theorem forget_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℕ) (a : HCR F₂ Q k) :
    forget F₂ P k ((relativeCohomologyFunctor F₂ k).map f.op a) =
      (cohomologyFunctor F₂ k).map f.map.op (forget F₂ Q k a) :=
  congrArg (fun (u : HCR F₂ Q k ⟶ HC F₂ P.space k) => u a)
    (P202.AlexanderDuality.relativeToAbsolute_naturality F₂ P Q f k)

private def pointPairMap {X Y : BasedSpace.{0}} (f : BasedMap X Y) : pointPair X ⟶ pointPair Y :=
  ⟨basedTopMap f, fun _ hp => (congrArg f hp).trans f.point_eq⟩

private def wedgePairMap {X Y X' Y' : BasedSpace.{0}} (f : BasedMap X X') (g : BasedMap Y Y') :
    wedgePair X Y ⟶ wedgePair X' Y' :=
  ⟨productTopMap (basedTopMap f) (basedTopMap g), fun _ hp => hp.elim
    (fun hx => Or.inl ((congrArg f hx).trans f.point_eq))
    (fun hy => Or.inr ((congrArg g hy).trans g.point_eq))⟩

private abbrev reduceRelative (P : Pair.{0}) (k : ℤ) : HCR F₂ P k ⟶ reducedHC F₂ P.space k :=
  homologyMap ((dualComplexFunctor F₂ F₂ (.down ℤ)).map
    (projection (reducedFunctor F₂ F₂) P ≫ (P202.GoodPairQuotient.relativeComparison F₂ P).hom).op) k

private theorem singletonReduction_bijective
    (hbij : Specs.ConeProduct.Expected.pointReduction_bijective)
    (P : Pair.{0}) (x : P.space) (hx : P.subspace = {x}) (k : ℤ) :
    Function.Bijective (reduceRelative P k) := by
  rcases P with ⟨X, A⟩
  change X at x
  change A = {x} at hx
  subst A
  exact hbij ⟨X, x⟩ k

private theorem singletonReduction_natural
    (hnat : Specs.ConeProduct.Expected.pointReduction_natural)
    (P : Pair.{0}) (x : P.space) (hx : P.subspace = {x}) {Z : BasedSpace.{0}}
    (f : P ⟶ pointPair Z) (k : ℤ) (a : HCR F₂ (pointPair Z) k) :
    (reducedCohomologyFunctor F₂ k).map f.map.op (pointPairToReduced Z k a) =
      reduceRelative P k ((relativeCohomologyFunctor F₂ k).map f.op a) := by
  rcases P with ⟨X, A⟩
  change X at x
  change A = {x} at hx
  subst A
  exact hnat (X := ⟨X, x⟩) f k a

/-- The quotient comparison in the exterior product structure identifies the
ordinary pullback of its point-relative lift with the Cartesian cross product. -/
private theorem cross_pointForget (e : ExteriorProducts)
    (hbij : Specs.ConeProduct.Expected.pointReduction_bijective)
    (hnat : Specs.ConeProduct.Expected.pointReduction_natural)
    (n m N L p q : ℕ)
    (a : HCR F₂ (pointPair (T n N)) p) (b : HCR F₂ (pointPair (T m L)) q)
    (z : HCR F₂ (pointPair (StagePair n m N L)) (↑(p + q) : ℤ))
    (hz : pointPairToReduced _ _ z =
      e.cross n m N L p q (pointPairToReduced _ _ a) (pointPairToReduced _ _ b)) :
    forget F₂ (wedgePair (T n N) (T m L)) (p + q)
      ((relativeCohomologyFunctor F₂ (↑(p + q) : ℤ)).map
        (smashQuotientPair (T n N) (T m L)).op z) =
      cohomologyCross F₂ (T n N).space (T m L).space p q
        (forget F₂ (pointPair (T n N)) p a) (forget F₂ (pointPair (T m L)) q b) := by
  let X := T n N
  let Y := T m L
  let Z := StagePair n m N L
  let P := wedgePair X Y
  let Q := quotientPair P
  let k : ℤ := ↑(p + q)
  let G := relativeCohomologyFunctor F₂ k
  let u := @TopCat.isoOfHomeo Q.space Z.space (e.smashComparison n m N L)
  let f : Q ⟶ pointPair Z := ⟨u.hom, by
    rintro _ ⟨v, hv, rfl⟩
    exact (e.onPairs n m N L v).trans (smash_eq_point_of_axis hv)⟩
  have hf : quotientPairMap P ≫ f = smashQuotientPair X Y :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _
      (TopCat.hom_ext (ContinuousMap.ext (e.onPairs n m N L)))
  let x := quotientProjection P (X.point, Y.point)
  have hx : Q.subspace = {x} :=
    P202.GoodPairQuotient.quotient_subspace_singleton P ⟨(X.point, Y.point), Or.inl rfl⟩
  obtain ⟨y, hy, hforget⟩ := e.normalized n m N L p q a b
  change (reducedCohomologyFunctor F₂ k).map f.map.op _ = reduceRelative Q k y at hy
  have he : G.map f.op z = y := by
    apply (singletonReduction_bijective hbij Q x hx k).injective
    rw [← singletonReduction_natural hnat Q x hx f, hz]
    exact hy
  change forget F₂ P (p + q) (G.map (smashQuotientPair X Y).op z) = _
  rw [← hf, op_comp, G.map_comp, ConcreteCategory.comp_apply, he]
  exact hforget

private theorem cross_natural {n m N L n' m' N' L' : ℕ} (e : ExteriorProducts)
    (hbij : Specs.ConeProduct.Expected.pointReduction_bijective)
    (hnat : Specs.ConeProduct.Expected.pointReduction_natural)
    (hdetect : Specs.ConeProduct.Expected.smashPoint_detects)
    (f : BasedMap (T n N) (T n' N')) (g : BasedMap (T m L) (T m' L'))
    (h : BasedMap (StagePair n m N L) (StagePair n' m' N' L')) (hh : InducedSmash f g h)
    (p q : ℕ) (a : Reduced (T n' N') p) (b : Reduced (T m' L') q) :
    pullback F₂ _ h (e.cross n' m' N' L' p q a b) =
      e.cross n m N L p q (pullback F₂ _ f a) (pullback F₂ _ g b) := by
  let X := T n N
  let Y := T m L
  let X' := T n' N'
  let Y' := T m' L'
  let Z := StagePair n m N L
  let Z' := StagePair n' m' N' L'
  let P := wedgePair X Y
  let P' := wedgePair X' Y'
  let k : ℤ := ↑(p + q)
  let G := relativeCohomologyFunctor F₂ k
  let π := smashQuotientPair X Y
  let π' := smashQuotientPair X' Y'
  let j := pointPairMap h
  let w := wedgePairMap f g
  have hj : π ≫ j = w ≫ π' :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _
      (TopCat.hom_ext (ContinuousMap.ext fun v => hh v.1 v.2))
  obtain ⟨a', rfl⟩ := (hbij X' p).surjective a
  obtain ⟨b', rfl⟩ := (hbij Y' q).surjective b
  let a₀ := (relativeCohomologyFunctor F₂ p).map (pointPairMap f).op a'
  let b₀ := (relativeCohomologyFunctor F₂ q).map (pointPairMap g).op b'
  have ha : pullback F₂ _ f (pointPairToReduced _ _ a') = pointPairToReduced _ _ a₀ :=
    hnat (pointPairMap f) p a'
  have hb : pullback F₂ _ g (pointPairToReduced _ _ b') = pointPairToReduced _ _ b₀ :=
    hnat (pointPairMap g) q b'
  obtain ⟨z, hz⟩ := (hbij Z k).surjective
    (e.cross n m N L p q (pointPairToReduced _ _ a₀) (pointPairToReduced _ _ b₀))
  obtain ⟨z', hz'⟩ := (hbij Z' k).surjective
    (e.cross n' m' N' L' p q (pointPairToReduced _ _ a') (pointPairToReduced _ _ b'))
  have he : G.map j.op z' = z := by
    apply hdetect n m N L (p + q)
    change forget F₂ P (p + q) (G.map π.op (G.map j.op z')) =
      forget F₂ P (p + q) (G.map π.op z)
    have hm : G.map j.op ≫ G.map π.op = G.map π'.op ≫ G.map w.op := by
      rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, hj]
    have hpull := congrArg
      (fun (u : G.obj (op (pointPair Z')) ⟶ G.obj (op P)) => forget F₂ P (p + q) (u z')) hm
    have hs := cross_pointForget e hbij hnat n m N L p q a₀ b₀ z hz
    have ht := cross_pointForget e hbij hnat n' m' N' L' p q a' b' z' hz'
    refine hpull.trans ((forget_natural w (p + q) (G.map π'.op z')).trans ?_)
    refine (congrArg (fun v => (cohomologyFunctor F₂ k).map w.map.op v) ht).trans ?_
    refine (absoluteCross_natural (basedTopMap f) (basedTopMap g) p q _ _).trans ?_
    exact (congrArg₂ (cohomologyCross F₂ X.space Y.space p q)
      (forget_natural (pointPairMap f) p a').symm
      (forget_natural (pointPairMap g) q b').symm).trans hs.symm
  rw [ha, hb, ← hz', ← hz]
  exact (hnat j k z').trans (congrArg (pointPairToReduced Z k) he)

private theorem pullback_id_apply (X : BasedSpace.{0}) (q : ℤ) (x : Reduced X q) :
    pullback F₂ q (BasedMap.id X) x = x := by
  let F := reducedCohomologyFunctor F₂ q
  exact congrArg (fun (f : Reduced X q ⟶ Reduced X q) => f x) (F.map_id (op X.space))

private theorem comparison_ambientLeft {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (hbij : Specs.ConeProduct.Expected.pointReduction_bijective)
    (hnat : Specs.ConeProduct.Expected.pointReduction_natural)
    (hdetect : Specs.ConeProduct.Expected.smashPoint_detects)
    (n m N L : ℕ) (f : BasedMap (StagePair n m N L) (StagePair n m (N + 1) L))
    (hf : InducedSmash (r.ambient n N) (BasedMap.id _) f) (q : ℕ) (z : TensorDegree W q) :
    pullback F₂ _ f (comparison r e q n m (N + 1) L z) = comparison r e q n m N L z := by
  apply comparison_ambientLeft_of_cross r e n m N L f _ q z
  intro p k x y
  simpa only [pullback_id_apply] using
    cross_natural e hbij hnat hdetect (r.ambient n N) (BasedMap.id _) f hf p k x y

private theorem comparison_ambientRight {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (hbij : Specs.ConeProduct.Expected.pointReduction_bijective)
    (hnat : Specs.ConeProduct.Expected.pointReduction_natural)
    (hdetect : Specs.ConeProduct.Expected.smashPoint_detects)
    (n m N L : ℕ) (f : BasedMap (StagePair n m N L) (StagePair n m N (L + 1)))
    (hf : InducedSmash (BasedMap.id _) (r.ambient m L) f) (q : ℕ) (z : TensorDegree W q) :
    pullback F₂ _ f (comparison r e q n m N (L + 1) z) = comparison r e q n m N L z := by
  apply comparison_ambientRight_of_cross r e n m N L f _ q z
  intro p k x y
  simpa only [pullback_id_apply] using
    cross_natural e hbij hnat hdetect (BasedMap.id _) (r.ambient m L) f hf p k x y

/-- The same block pairing and linear diagonal satisfy the pullback identity
at all ranks and ambient dimensions. -/
theorem normalizedBlockDiagonal_conditional
    (hbij : Specs.ConeProduct.Expected.pointReduction_bijective)
    (hnat : Specs.ConeProduct.Expected.pointReduction_natural)
    (hdetect : Specs.ConeProduct.Expected.smashPoint_detects)
    (hLeft : Specs.FiniteCrossSuspension.finiteCrossSuspensionLeft)
    (hRight : Specs.FiniteCrossSuspension.finiteCrossSuspensionRight) :
    Specs.Expected.normalizedBlockDiagonal := by
  intro W r e hrange
  obtain ⟨β⟩ := existsBlockStages r finiteStructure_spec finiteStructure_natural
  refine ⟨β, ?_⟩
  apply normalizeOfDescent r e β hrange
  intro q x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m N L h
    obtain ⟨f, hf, hβ⟩ := β.ambientLeft n m N L
    exact (comparison_ambientLeft r e hbij hnat hdetect n m N L f hf q y).symm.trans
      ((congrArg (fun z => pullback F₂ _ f z) h).trans (hβ q x))
  · intro n m N L h
    obtain ⟨f, hf, hβ⟩ := β.ambientRight n m N L
    exact (comparison_ambientRight r e hbij hnat hdetect n m N L f hf q y).symm.trans
      ((congrArg (fun z => pullback F₂ _ f z) h).trans (hβ q x))
  · intro n m N L h
    obtain ⟨f, hf, hβ⟩ := β.suspensionLeft n m N L
    obtain ⟨s, hs, hβ⟩ := hβ q
    apply s.injective
    rw [suspendComparisonLeft_of_cross r e n m N L f (hLeft r e n m N L f hf) q s hs y, h, hβ x]
  · intro n m N L h
    obtain ⟨f, hf, hβ⟩ := β.suspensionRight n m N L
    obtain ⟨s, hs, hβ⟩ := hβ q
    apply s.injective
    rw [suspendComparisonRight_of_cross r e n m N L f (hRight r e n m N L f hf) q s hs y, h, hβ x]

end JointGeometry.MOCoalgebra

theorem _root_.«JointGeometry».«MOCoalgebra».«normalizedBlockDiagonal» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«Expected».«normalizedBlockDiagonal» :=
  @_root_.«JointGeometry».«MOCoalgebra».«normalizedBlockDiagonal_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«pointReduction_bijective») (@_root_.«JointGeometry».«MOCoalgebra».«pointReduction_natural») (@_root_.«JointGeometry».«MOCoalgebra».«smashPoint_detects») (@_root_.«JointGeometry».«MOCoalgebra».«finiteCrossSuspensionLeft») (@_root_.«JointGeometry».«MOCoalgebra».«finiteCrossSuspensionRight»)
theorem _root_.«JointGeometry».«MOCoalgebra».«smashBasedCW» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«Expected».«smashBasedCW» :=
  @_root_.«JointGeometry».«MOCoalgebra».«smashBasedCW_conditional»
