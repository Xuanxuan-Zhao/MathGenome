import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCClassification
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmoothDeterminant
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Bockstein
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmoothLines
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCTwist
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

noncomputable section

namespace Geo0702.Spin.SpinCClassification

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds (differential_product)
open _root_.SmoothManifolds.LieBrackets (constant_smooth)
open _root_.P202.MetricData _root_.P202.ConnectionData
open _root_.Geo0702.Bockstein.Spec (rho₂ beta)
open _root_.Geo0702.CircleBundles.Spec (LineClasses IsClassification ofLine)
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.FrameTransport Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.SpinCLift Specs.Geo0702.Spin.SpinCTwist Specs.Geo0702.Spin.Twisting
open Specs.Geo0702.Spin.SmoothDeterminant (JointCoverAtlas)
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.LineBundles
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.TopologicalCriteria (H2)
open Specs.Geo0702.Spin.SpinCClassification
open Set
open scoped ContDiff

open private smooth_comp smooth_pair from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private smooth_of_local_inverse from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverLift
open private centralKernel square_reflects_smoothness from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCTwist
open private ofLine_unitary ofLine_reindex ofLine_rep circleTensorIso circleChernEquiv
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TopologicalCriteria

universe u v

theorem determinantCharacter_onRepresentatives : DeterminantCharacter.{u} := by
  intro n s z
  rfl

theorem determinantTwist : DeterminantTwist.{u,v} :=
  Geo0702.Spin.SpinCTwist.smoothDeterminantTwist

theorem geometricData : GeometricData.{u} := by
  intro m M _ S g o hn
  letI := (tangentRealization S).space.topology
  let O := Geo0702.OrthogonalGroup.orthogonalAtlas (m + 1)
  let K := Geo0702.OrthogonalGroup.specialOrthogonalAtlas (m + 1)
  obtain ⟨_, _, _, _, _, _, hF⟩ := Geo0702.Core.Frames.smoothFrameBundles g O K
  obtain ⟨LH, HH, F, hd, hu, _, _⟩ := hF o
  obtain ⟨C, _, _⟩ := Geo0702.Spin.smoothCoverExists.{u} (m + 1) hn
  obtain ⟨LG, ⟨GG, A⟩⟩ :=
    Geo0702.Spin.SmoothDeterminant.canonicalAtlas C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C) K LH hd hu
  exact ⟨Geo0702.Spin.Projectivization.underlyingMetricBundle (tangentBundle S) g,
    C, LH, HH, F, LG, GG, ⟨A⟩⟩

private theorem smoothSquare
    {LU : SmoothManifold 1 .euclidean UnitGroup.{u}} (UU : LieGroupStructure LU) :
    IsSmoothMap LU LU (fun z : UnitGroup.{u} => z ^ 2) := by
  let W : PrincipalProduct (c := .euclidean) LU LU :=
    ⟨UU.productCoordinates, UU.productManifold, UU.productAtlas⟩
  have hi := _root_.SmoothManifolds.manifoldContDiff_id _ _ LU.smoothStructure.property.1
  simpa only [pow_two, id_eq] using
    (smooth_comp (smooth_pair W id id hi hi) UU.multiplication_smooth)

private theorem jointKernelSmooth {n : ℕ} {hn : 2 ≤ n} {e : FrameIdentification n}
    {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim n) .euclidean (FrameGroup.{u} n)}
    {LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)}
    (K : JointCoverAtlas hn e LH LG) :
    SmoothCentralKernel (centralCircle n) (frameProjection hn e) K.unitManifold LG ∧
      SmoothLocallySplit (frameProjection hn e) LG LH ∧
      IsSmoothMap LG K.unitManifold (determinantCharacter n) := by
  have hπ := differential_product LH K.unitManifold K.product.coordinates
    K.product.manifold K.product.atlas_eq
  have hdet : IsSmoothMap LG K.unitManifold (determinantCharacter n) :=
    smooth_comp (g := Prod.snd) K.smooth hπ.2.1
  have hk := centralKernel.{u} hn e
  have hsq := smoothSquare K.unitGroup
  refine ⟨⟨hk, ?_, ?_⟩, ?_, hdet⟩
  · have h := smooth_pair K.product (fun _ => 1) (fun z => z ^ 2)
        (constant_smooth _ 1) hsq
    refine smooth_of_local_inverse K.localInverse hk.embedded.continuous h ?_
    intro z
    exact Prod.ext (kernel_maps_one _ hk z) (Geo0702.Spin.SpinCTwist.determinantOnCircle n z)
  · intro X _ j a S f hf
    have hcont : Continuous f := hk.embedded.isInducing.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun x => (hf x).1)
    apply square_reflects_smoothness K.unitManifold K.unitAtlas hcont
    have hs := smooth_comp hf hdet
    exact fun x => _root_.SmoothManifolds.manifoldContDiffAt_congr (hs x)
      (Filter.Eventually.of_forall fun y => Geo0702.Spin.SpinCTwist.determinantOnCircle n (f y))
  · intro h
    obtain ⟨s, hs⟩ := Geo0702.Spin.q_surjective n hn (e.val.symm h.down)
    let g : SpinCGroup.{u} n := ⟨SpinCSpec.classOf n (s, 1)⟩
    have hg : jointProjection hn e g = (h, 1) := by
      change jointProjection hn e ⟨SpinCSpec.classOf n (s, 1)⟩ = (h, 1)
      rw [Geo0702.Spin.SpinCLift.jointProjection_onRepresentatives]
      apply Prod.ext
      · apply ULift.ext
        change e.val (SpinActionSpec.q n hn s) = h.down
        rw [hs, e.val.apply_symm_apply]
      · apply ULift.ext
        exact one_pow 2
    obtain ⟨b, hb, hbEq, _⟩ := K.localInverse g
    let U := (fun y : FrameGroup.{u} n => (y, (1 : UnitGroup.{u}))) ⁻¹' b.target
    have hU : IsOpen U := b.open_target.preimage (continuous_id.prodMk continuous_const)
    have hh : h ∈ U := by change (h, 1) ∈ b.target; rw [← hg, ← hbEq hb]; exact b.map_source hb
    let t (x : U) : SpinCGroup.{u} n := b.symm (x.val, 1)
    have hq (x : U) : jointProjection hn e (t x) = (x.val, 1) :=
      (hbEq (b.map_target x.property)).symm.trans (b.right_inv x.property)
    have hsub := (_root_.SmoothManifolds.exists_openSubset_smoothManifold LH U hU).choose_spec.2.2
    have hpair := smooth_pair K.product (fun x : U => x.val) (fun _ : U => 1)
      hsub (constant_smooth _ 1)
    refine ⟨U, hU, hh, t, ?_, fun x => congrArg Prod.fst (hq x)⟩
    apply smooth_of_local_inverse K.localInverse _ hpair hq
    exact b.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun x => x.property)

private def quotientCircleEquiv {M : Type u} [TopologicalSpace M] {n : ℕ}
    {S : SmoothManifold n .euclidean M} {LU : SmoothManifold 1 .euclidean UnitGroup.{u}}
    {UU : LieGroupStructure LU} :
    SmoothPrincipalClasses (S := S) UU ≃ SmoothBundleClass S LU UU where
  toFun := Quot.map (fun D => ⟨D.total, D.topology, D.bundle⟩) fun _ _ h => h
  invFun := Quot.map (fun D => ⟨D.Total, D.topology, D.bundle⟩) fun _ _ h => h
  left_inv := by rintro ⟨D⟩; rfl
  right_inv := by rintro ⟨D⟩; rfl

private theorem smoothCircleChern {M : Type u} [TopologicalSpace M] {n : ℕ}
    {S : SmoothManifold n .euclidean M} {LU : SmoothManifold 1 .euclidean UnitGroup.{u}}
    (UU : LieGroupStructure LU) (hU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas)
    (f : Geo0702.SmoothLines.Spec.SmoothClasses S → LineClasses M) (hf : Function.Bijective f)
    (c : LineClasses M → H2 M) (hc : IsClassification.{u,u} (X := TopCat.of M) c)
    (hrep : ∀ T : Geo0702.SmoothLines.Spec.SmoothRepresentative S,
      f (Quot.mk _ T) = Quot.mk _ ⟨T.val, T.val.continuousOn_g⟩) :
    ∃ E : SmoothBundleClass S LU UU ≃ Multiplicative (H2 M),
      ∀ {J : Type u} (L : SmoothHermitianLine S J) (D : SmoothUnitFrameBundle L LU UU),
        E (smoothBundleClass D.val) = Multiplicative.ofAdd (c (ofLine L.toUnitTransitions)) := by
  obtain ⟨e, he⟩ := Geo0702.Spin.LineBundles.smoothEquivalence (K := ℂ) S LU UU
    (Geo0702.Spin.Lines.circleOverlapSmooth S LU hU)
  let d : Geo0702.SmoothLines.Spec.SmoothClasses S ≃ SmoothBundleClass S LU UU :=
    e.trans quotientCircleEquiv
  let ec : LineClasses M ≃ Multiplicative (H2 M) := Equiv.ofBijective c hc.bijective
  refine ⟨d.symm.trans ((Equiv.ofBijective f hf).trans ec), ?_⟩
  intro J L D
  letI := (frameCore (liftTransitions L.toUnitTransitions)).toTopologicalSpace
  let T : Geo0702.SmoothLines.Spec.SmoothRepresentative S :=
    ⟨reindex L.toUnitTransitions, fun i j => L.smooth_g _ _⟩
  let A : SmoothPrincipalObject S LU UU := ⟨_, inferInstance, D.val⟩
  have hd : d (Quot.mk _ T) = smoothBundleClass D.val :=
    congrArg quotientCircleEquiv (he T A
      (Geo0702.Spin.LineBundles.unitFrameComparison L.toUnitTransitions D.val.toPrincipalBundle D.property))
  change Multiplicative.ofAdd (c (f (d.symm (smoothBundleClass D.val)))) = _
  rw [← hd, d.symm_apply_apply, hrep, ← ofLine_rep ⟨T.val, T.val.continuousOn_g⟩]
  exact congrArg (fun x => Multiplicative.ofAdd (c x)) (ofLine_reindex L.toUnitTransitions)

private theorem realizeSmoothClass {M : Type u} [TopologicalSpace M] {n : ℕ}
    {S : SmoothManifold n .euclidean M}
    (f : Geo0702.SmoothLines.Spec.SmoothClasses S → LineClasses M) (hf : Function.Bijective f)
    (c : LineClasses M → H2 M) (hc : IsClassification.{u,u} (X := TopCat.of M) c)
    (hrep : ∀ T : Geo0702.SmoothLines.Spec.SmoothRepresentative S,
      f (Quot.mk _ T) = Quot.mk _ ⟨T.val, T.val.continuousOn_g⟩) (d : H2 M) :
    ∃ L : SmoothHermitianLine S M, c (ofLine L.toUnitTransitions) = d := by
  obtain ⟨x, hx⟩ := hc.bijective.surjective d
  obtain ⟨T, hT⟩ := hf.surjective x
  obtain ⟨R, rfl⟩ := Quot.exists_rep T
  let L : SmoothHermitianLine S M := ⟨R.val, R.property⟩
  exact ⟨L, (congrArg c ((ofLine_rep ⟨R.val, R.val.continuousOn_g⟩).trans
    ((hrep R).symm.trans hT))).trans hx⟩

theorem classification : Classification.{u} := by
  intro m M _ S g
  letI := (tangentRealization S).space.topology
  intro o B C LH HH F LG GG K
  letI := F.topology
  dsimp only
  obtain ⟨f, c, hf, hrep, hc, _⟩ := Geo0702.SmoothLines.classification S g
  have hr := realizeSmoothClass f hf c hc hrep
  obtain ⟨hk, hsplit, hdet⟩ := jointKernelSmooth K
  have hcrit := @Geo0702.Spin.SmoothDeterminant.criterion m M _ S g o B LH HH F C LG GG K
  have hex : ∀ d : H2 M, rho₂ (TopCat.of M) d = w B.val 2 (by decide) C.rank →
      ∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
        ∃ (A : SmoothStructure C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C) F.bundle LG GG Q)
          (T : SmoothHermitianLine S (↥A.bundle.charts)),
          DeterminantPresentation A.bundle.toPrincipalBundle T.toUnitTransitions ∧
            c (ofLine T.toUnitTransitions) = d := by
    intro d hd
    obtain ⟨L, hL⟩ := hr d
    have hLred : rho₂ (TopCat.of M) (c (ofLine L.toUnitTransitions)) =
        w B.val 2 (by decide) C.rank := hL.symm ▸ hd
    obtain ⟨Q, t, ⟨A⟩⟩ := (hcrit L c hc).mpr hLred
    exact ⟨Q, t, A.lift, A.determinant, A.determinant_formula,
      (congrArg c (ofLine_unitary A.identify.toUnitaryIso)).trans hL⟩
  have hdetline {Q : Type u} [TopologicalSpace Q]
      (A : SmoothStructure C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C) F.bundle LG GG Q) :
      ∃ T : SmoothHermitianLine S (↥A.bundle.charts),
        DeterminantPresentation A.bundle.toPrincipalBundle T.toUnitTransitions ∧
          rho₂ (TopCat.of M) (c (ofLine T.toUnitTransitions)) = w B.val 2 (by decide) C.rank := by
    let T := Geo0702.Spin.SpinCLift.smoothDeterminantLine A.bundle K.unitManifold K.unitAtlas hdet
    exact ⟨T.val, T.property,
      Geo0702.Spin.SmoothDeterminant.existingDeterminant S g o B F C c hc A T.val T.property⟩
  refine ⟨?_, c, hc, @hdetline, ?_, ?_⟩
  · constructor
    · rintro ⟨Q, t, ⟨A⟩⟩
      letI := t
      obtain ⟨T, _, hT⟩ := hdetline A
      exact (Geo0702.Bockstein.exactness _ _).mpr ⟨c (ofLine T.toUnitTransitions), hT⟩
    · intro h
      obtain ⟨d, hd⟩ := (Geo0702.Bockstein.exactness _ _).mp h
      obtain ⟨Q, t, A, _, _, _⟩ := hex d hd
      exact ⟨Q, t, ⟨A⟩⟩
  · intro d
    exact ⟨by
      rintro ⟨Q, t, A, T, hT, rfl⟩
      exact Geo0702.Spin.SmoothDeterminant.existingDeterminant S g o B F C c hc A T hT, hex d⟩
  obtain ⟨G, a, hmul, ha, _, hu⟩ := Geo0702.Spin.Twisting.smoothTwistingTorsor
    (Pₛ := F.bundle) (GG := GG) (KK := K.unitGroup) (centralCircle (m + 1)) hk hsplit
  letI := G
  obtain ⟨E, hE⟩ := smoothCircleChern K.unitGroup K.unitAtlas f hf c hc hrep
  obtain ⟨Etop, hEtop⟩ := circleChernEquiv c hc.bijective
  have hfr {J : Type u} (L : HermitianLine M J) (D : UnitFrameBundle L) :
      Etop (bundleClass D.val) = Multiplicative.ofAdd (c (ofLine L)) := by
    rw [hEtop (reindex L) D.val (Geo0702.Spin.LineBundles.unitFrameComparison L D.val D.property),
      ofLine_reindex]
  let forgetBundle : SmoothBundleClass S K.unitManifold K.unitGroup → BundleClass UnitGroup.{u} M :=
    Quot.map
      (fun D => letI := D.topology; ⟨D.Total, D.topology, D.bundle.toPrincipalBundle⟩)
      (fun D E h => by
        letI := D.topology
        letI := E.topology
        exact h.elim fun i => ⟨i.toPrincipalIso⟩)
  have hforget (x : SmoothBundleClass S K.unitManifold K.unitGroup) :
      Etop (forgetBundle x) = E x := by
    obtain ⟨L, hL⟩ := hr (Multiplicative.toAdd (E x))
    let U := Geo0702.Spin.SpinCLift.smoothUnitFrameBundle L K.unitManifold K.unitGroup K.unitAtlas
    have hx : smoothBundleClass U.val = x := E.injective
      ((hE L U).trans (congrArg Multiplicative.ofAdd hL))
    rw [← hx]
    exact (hfr L.toUnitTransitions ⟨U.val.toPrincipalBundle, U.property⟩).trans (hE L U).symm
  have hemul (x y : SmoothBundleClass S K.unitManifold K.unitGroup) :
      E (x * y) = E x * E y := by
    obtain ⟨L, hL⟩ := hr (Multiplicative.toAdd (E x))
    obtain ⟨N, hN⟩ := hr (Multiplicative.toAdd (E y))
    let U := Geo0702.Spin.SpinCLift.smoothUnitFrameBundle L K.unitManifold K.unitGroup K.unitAtlas
    let V := Geo0702.Spin.SpinCLift.smoothUnitFrameBundle N K.unitManifold K.unitGroup K.unitAtlas
    let T := Geo0702.Spin.Lines.smoothTensor (S := S) (K := ℂ) L N
    let W := Geo0702.Spin.SpinCLift.smoothUnitFrameBundle T.val K.unitManifold K.unitGroup K.unitAtlas
    have hx : smoothBundleClass U.val = x := E.injective
      ((hE L U).trans (congrArg Multiplicative.ofAdd hL))
    have hy : smoothBundleClass V.val = y := E.injective
      ((hE N V).trans (congrArg Multiplicative.ofAdd hN))
    obtain ⟨D, hD⟩ := Geo0702.Spin.Twisting.smoothContractBundle (MonoidHom.id UnitGroup.{u})
      (fun _ _ => mul_comm _ _) (by
        exact _root_.SmoothManifolds.manifoldContDiff_id _ _ K.unitManifold.smoothStructure.property.1)
      U.val V.val
    let Ut : UnitFrameBundle L.toUnitTransitions := ⟨U.val.toPrincipalBundle, U.property⟩
    let Vt : UnitFrameBundle N.toUnitTransitions := ⟨V.val.toPrincipalBundle, V.property⟩
    let Wt : UnitFrameBundle T.val.toUnitTransitions := ⟨W.val.toPrincipalBundle, W.property⟩
    have htensor (T₀ : HermitianLine M (M × M)) (W₀ : UnitFrameBundle T₀)
        (h : T₀ = tensor L.toUnitTransitions N.toUnitTransitions) :
        bundleClass D.toPrincipalBundle = bundleClass W₀.val := by
      subst T₀
      exact (Geo0702.Spin.Twisting.bundleClass_eq_iff _ _).mpr
        (circleTensorIso L.toUnitTransitions N.toUnitTransitions Ut Vt W₀ D.toPrincipalBundle hD.1)
    have hDW : E (smoothBundleClass D) = E (smoothBundleClass W.val) := by
      rw [← hforget, ← hforget]
      exact congrArg Etop (htensor _ Wt T.property)
    rw [← hx, ← hy]
    change E (G.mul (smoothBundleClass U.val) (smoothBundleClass V.val)) = _
    rw [← hmul U.val V.val D hD, hDW, hE T.val W, hE L U, hE N V]
    exact congrArg Multiplicative.ofAdd
      ((congrArg (fun R : HermitianLine M (M × M) => c (ofLine R)) T.property).trans
        (hc.tensor L.toUnitTransitions N.toUnitTransitions))
  let EM : SmoothBundleClass S K.unitManifold K.unitGroup ≃* Multiplicative (H2 M) :=
    { E with map_mul' := hemul }
  let action := @MulAction.compHom _ _ _ G.toMonoid a _ EM.symm.toMonoidHom
  refine ⟨action, ?_, ?_⟩
  · intro x y
    obtain ⟨k, h, huniq⟩ := hu x y
    exact ⟨EM k, by change a.smul (EM.symm (EM k)) x = y; rwa [EM.symm_apply_apply],
      fun d hd => EM.symm.injective (by rw [EM.symm_apply_apply]; exact huniq _ hd)⟩
  · intro Q t A J L U
    obtain ⟨D, hD⟩ := Geo0702.Spin.Twisting.smoothTwistBundle (centralCircle (m + 1)) hk A U.val
    refine ⟨D, hD, ?_⟩
    change smoothLiftClass D =
      a.smul (EM.symm (Multiplicative.ofAdd (c (ofLine L.toUnitTransitions)))) (smoothLiftClass A)
    rw [← hE L U, show E (smoothBundleClass U.val) = EM (smoothBundleClass U.val) from rfl,
      EM.symm_apply_apply]
    exact ha A U.val D hD

end Geo0702.Spin.SpinCClassification
