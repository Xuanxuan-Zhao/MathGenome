import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.FrameTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AssociatedBundle
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.HomotopyTransport

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Spin.FrameTransport

open Set Bundle
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.FrameTransport
open Specs.Geo0702.Spin.Lifts
open SmoothManifolds.AtlasData

universe u

theorem pullbackOrientedFrames : pullbackOrientedFramesType.{u} := by
  intro n M X _ _ S g o L J F h
  exact Geo0702.Core.Frames.pullbackFrames g F h h.continuous

section Pullback
variable {G M X Y P Q : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q]
  {A : PrincipalBundle G M P} {B : PrincipalBundle G M Q}

private def isoSymm (e : PrincipalIso A B) : PrincipalIso B A where
  toHomeomorph := e.toHomeomorph.symm
  over_base p := by
    simpa using (e.over_base (e.toHomeomorph.symm p)).symm
  equivariant p k := by
    apply e.toHomeomorph.injective
    simp [e.equivariant]

private def isoTrans {R : Type u} [TopologicalSpace R] {C : PrincipalBundle G M R}
    (e : PrincipalIso A B) (j : PrincipalIso B C) : PrincipalIso A C where
  toHomeomorph := e.toHomeomorph.trans j.toHomeomorph
  over_base p := (j.over_base _).trans (e.over_base p)
  equivariant p k := by
    change j.toHomeomorph (e.toHomeomorph (A.action.act p k)) = _
    rw [e.equivariant, j.equivariant]
    rfl

private def flattenPullback (A : PrincipalBundle G M P) (f : C(Y,X)) (h : C(X,M)) :
    PrincipalIso (pullback (pullback A h h.continuous) f f.continuous)
      (pullback A (h.comp f) (h.comp f).continuous) where
  toHomeomorph :=
    { toFun := fun p => ⟨(p.val.1, p.val.2.val.2),
        (congrArg h p.property).trans p.val.2.property⟩
      invFun := fun p => ⟨(p.val.1, ⟨(f p.val.1, p.val.2), p.property⟩), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext p.property rfl)))
      right_inv := fun _ => rfl
      continuous_toFun := by
        have h₁ := continuous_fst.comp (continuous_subtype_val :
          Continuous (Subtype.val : PullbackTotal (pullback A h h.continuous) f → _))
        have h₂ := continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_subtype_val :
            Continuous (Subtype.val : PullbackTotal (pullback A h h.continuous) f → _))))
        exact (h₁.prodMk h₂).subtype_mk _
      continuous_invFun := by
        have h₁ := continuous_fst.comp (continuous_subtype_val :
          Continuous (Subtype.val : PullbackTotal A (h.comp f) → _))
        have h₂ := continuous_snd.comp (continuous_subtype_val :
          Continuous (Subtype.val : PullbackTotal A (h.comp f) → _))
        exact (h₁.prodMk (((f.continuous.comp h₁).prodMk h₂).subtype_mk _)).subtype_mk _ }
  over_base _ := rfl
  equivariant _ _ := rfl

private def identityPullback (A : PrincipalBundle G M P) :
    PrincipalIso (pullback A (ContinuousMap.id M) (ContinuousMap.id M).continuous) A where
  toHomeomorph :=
    { toFun := fun p => p.val.2
      invFun := fun p => ⟨(A.proj p, p), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.property.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (A.continuous_proj.prodMk continuous_id).subtype_mk _ }
  over_base p := p.property.symm
  equivariant _ _ := rfl

private theorem compositeTransport {n : ℕ} (S : SmoothManifold n .euclidean M)
    (A : PrincipalBundle G M P) (f : C(M,X)) (h : C(X,M))
    (hh : (h.comp f).Homotopic (ContinuousMap.id M)) :
    Nonempty (PrincipalIso (pullback A (h.comp f) (h.comp f).continuous) A) := by
  letI := S.topologicalManifold.hausdorff
  letI := SmoothManifolds.TopologicalManifold.paracompactSpace S.topologicalManifold
  obtain ⟨e⟩ := Geo0702.Spin.HomotopyTransport.endpointIso A (h.comp f) (ContinuousMap.id M) hh
  exact ⟨isoTrans e (identityPullback A)⟩

end Pullback

section Lift
variable {G H M X P : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace X]
  [TopologicalSpace P]

private def pullObject {A : PrincipalBundle H M P} {κ : G →* H} (L : LiftObject κ A)
    (h : C(X,M)) : LiftObject κ (pullback A h h.continuous) :=
  letI := L.topology
  ⟨PullbackTotal L.lift.bundle h, inferInstance, pullbackLift L.lift h h.continuous⟩

private def changeObject {Q : Type u} [TopologicalSpace Q] {A : PrincipalBundle H M P}
    {B : PrincipalBundle H M Q} {κ : G →* H} (L : LiftObject κ A)
    (e : PrincipalIso A B) : LiftObject κ B :=
  letI := L.topology
  ⟨L.Total, L.topology, changeMarking L.lift e⟩

private theorem liftTransfer (A : PrincipalBundle H M P) (κ : G →* H)
    (f : C(M,X)) (h : C(X,M))
    (e : PrincipalIso (pullback A (h.comp f) (h.comp f).continuous) A) :
    Nonempty (LiftObject κ A) ↔ Nonempty (LiftObject κ (pullback A h h.continuous)) :=
  ⟨fun ⟨L⟩ => ⟨pullObject L h⟩, fun ⟨L⟩ =>
    ⟨changeObject (pullObject L f) (isoTrans (flattenPullback A f h) e)⟩⟩

theorem markedLiftTransfer : markedLiftTransferType.{u} := by
  intro G H M X P _ _ _ _ _ _ _ n S A κ f h hh
  obtain ⟨e⟩ := compositeTransport S A f h hh
  exact liftTransfer A κ f h e

end Lift

section Pair
variable {H K M X P Q : Type u} [Group H] [Group K]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace X]
  [TopologicalSpace P] [TopologicalSpace Q]
variable (A : PrincipalBundle H M P) (B : PrincipalBundle K M Q)

private def pairAction : RightAction (H × K) (PairedTotal A B) where
  act p g := ⟨(A.action.act p.val.1 g.1, B.action.act p.val.2 g.2),
    (A.proj_act _ _).trans (p.property.trans (B.proj_act _ _).symm)⟩
  act_one _ := Subtype.ext (Prod.ext (A.action.act_one _) (B.action.act_one _))
  act_mul _ _ _ := Subtype.ext (Prod.ext (A.action.act_mul _ _ _) (B.action.act_mul _ _ _))

private def pairChart (c : PrincipalChart A.proj A.action)
    (d : PrincipalChart B.proj B.action) :
    PrincipalChart (fun p : PairedTotal A B => A.proj p.val.1) (pairAction A B) := by
  let U := c.baseSet ∩ d.baseSet
  let W := (fun p : PairedTotal A B => A.proj p.val.1) ⁻¹' U
  let src₁ (p : W) : A.proj ⁻¹' c.baseSet := ⟨p.val.val.1, p.property.1⟩
  let src₂ (p : W) : B.proj ⁻¹' d.baseSet := ⟨p.val.val.2, by change B.proj p.val.val.2 ∈ d.baseSet; rw [← p.val.property]; exact p.property.2⟩
  let dst₁ (x : U × (H × K)) := c.trivialization.symm (⟨x.1.val, x.1.property.1⟩, x.2.1)
  let dst₂ (x : U × (H × K)) := d.trivialization.symm (⟨x.1.val, x.1.property.2⟩, x.2.2)
  have hd₁ (x) : A.proj (dst₁ x).val = x.1.val := by
    rw [← c.over_base (dst₁ x)]
    exact congrArg (fun z : c.baseSet × H => z.1.val)
      (c.trivialization.apply_symm_apply _)
  have hd₂ (x) : B.proj (dst₂ x).val = x.1.val := by
    rw [← d.over_base (dst₂ x)]
    exact congrArg (fun z : d.baseSet × K => z.1.val)
      (d.trivialization.apply_symm_apply _)
  refine ⟨U, c.isOpen_baseSet.inter d.isOpen_baseSet, ?_, ?_, ?_⟩
  · refine
      { toFun := fun p => (⟨A.proj p.val.val.1, p.property⟩,
          (c.trivialization (src₁ p) |>.2, d.trivialization (src₂ p) |>.2))
        invFun := fun x => ⟨⟨((dst₁ x).val, (dst₂ x).val), (hd₁ x).trans (hd₂ x).symm⟩,
          show A.proj (dst₁ x).val ∈ U from (hd₁ x).symm ▸ x.1.property⟩
        left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }
    · intro p
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change (c.trivialization.symm (⟨A.proj p.val.val.1, p.property.1⟩,
          (c.trivialization (src₁ p)).2)).val = (src₁ p).val
        have he : (⟨A.proj p.val.val.1, p.property.1⟩ : c.baseSet) =
            (c.trivialization (src₁ p)).1 := Subtype.ext (c.over_base (src₁ p)).symm
        simp only [he, Prod.eta, Homeomorph.symm_apply_apply]
      · change (d.trivialization.symm (⟨A.proj p.val.val.1, p.property.2⟩,
          (d.trivialization (src₂ p)).2)).val = (src₂ p).val
        have he : (⟨A.proj p.val.val.1, p.property.2⟩ : d.baseSet) =
            (d.trivialization (src₂ p)).1 :=
          Subtype.ext ((d.over_base (src₂ p)).trans p.val.property.symm).symm
        simp only [he, Prod.eta, Homeomorph.symm_apply_apply]
    · intro x
      apply Prod.ext (Subtype.ext (hd₁ x))
      apply Prod.ext
      · change (c.trivialization (dst₁ x)).2 = x.2.1
        exact congrArg (Prod.snd : c.baseSet × H → H)
          (c.trivialization.apply_symm_apply _)
      · change (d.trivialization (dst₂ x)).2 = x.2.2
        exact congrArg (Prod.snd : d.baseSet × K → K)
          (d.trivialization.apply_symm_apply _)
    · have hW := (continuous_subtype_val : Continuous (Subtype.val : W → PairedTotal A B))
      have hPair := (continuous_subtype_val : Continuous (Subtype.val : PairedTotal A B → P × Q)).comp hW
      have h₁ : Continuous src₁ := (continuous_fst.comp hPair).subtype_mk _
      have h₂ : Continuous src₂ := (continuous_snd.comp hPair).subtype_mk _
      exact ((A.continuous_proj.comp (continuous_fst.comp hPair)).subtype_mk _).prodMk
        ((continuous_snd.comp (c.trivialization.continuous.comp h₁)).prodMk
          (continuous_snd.comp (d.trivialization.continuous.comp h₂)))
    · have hU := (continuous_subtype_val : Continuous (Subtype.val : U → M)).comp
          (continuous_fst : Continuous (Prod.fst : U × (H × K) → U))
      have h₁ : Continuous dst₁ := c.trivialization.symm.continuous.comp
        ((hU.subtype_mk _).prodMk (continuous_fst.comp continuous_snd))
      have h₂ : Continuous dst₂ := d.trivialization.symm.continuous.comp
        ((hU.subtype_mk _).prodMk (continuous_snd.comp continuous_snd))
      exact (((continuous_subtype_val.comp h₁).prodMk
        (continuous_subtype_val.comp h₂)).subtype_mk _).subtype_mk _
  · intro p
    rfl
  · intro p g hg
    have hm : B.proj (B.action.act p.val.val.2 g.2) ∈ d.baseSet := by
      rw [B.proj_act, ← p.val.property]
      exact p.property.2
    exact Prod.ext (c.equivariant (src₁ p) g.1 hg.1) (d.equivariant (src₂ p) g.2 hm)

private def pairBundle : PairedBundle A B where
  bundle :=
    { group_topology := by
        letI := A.group_topology
        letI := B.group_topology
        infer_instance
      proj := fun z => A.proj z.val.1
      continuous_proj := A.continuous_proj.comp (continuous_fst.comp continuous_subtype_val)
      action := pairAction A B
      continuous_action := by
        have hp := (continuous_subtype_val : Continuous (Subtype.val : PairedTotal A B → P × Q)).comp
          (continuous_fst : Continuous (Prod.fst : PairedTotal A B × (H × K) → _))
        exact ((A.continuous_action.comp ((continuous_fst.comp hp).prodMk
          (continuous_fst.comp continuous_snd))).prodMk
          (B.continuous_action.comp ((continuous_snd.comp hp).prodMk
          (continuous_snd.comp continuous_snd)))).subtype_mk _
      proj_act := fun _ _ => A.proj_act _ _
      charts := {c | ∃ a ∈ A.charts, ∃ b ∈ B.charts, c = pairChart A B a b}
      covers := by
        intro x
        obtain ⟨a, ha, hx⟩ := A.covers x
        obtain ⟨b, hb, hy⟩ := B.covers x
        exact ⟨pairChart A B a b, ⟨a, ha, b, hb, rfl⟩, (show x ∈ a.baseSet ∩ b.baseSet from ⟨hx, hy⟩)⟩ }
  proj _ := rfl
  act _ _ := rfl

theorem pairedBundleExists : pairedBundleExistsType.{u} := by
  intro H K M P Q _ _ _ _ _ _ _ A B
  exact ⟨pairBundle A B⟩

private def pullPair (D : PairedBundle A B) (h : C(X,M)) :
    PrincipalIso (pullback D.bundle h h.continuous)
      (pairBundle (pullback A h h.continuous) (pullback B h h.continuous)).bundle := by
  let U := PullbackTotal D.bundle h
  let V := PairedTotal (pullback A h h.continuous) (pullback B h h.continuous)
  let p (z : U) : PullbackTotal A h :=
    ⟨(z.val.1, z.val.2.val.1), z.property.trans (D.proj _)⟩
  let q (z : U) : PullbackTotal B h :=
    ⟨(z.val.1, z.val.2.val.2), (p z).property.trans z.val.2.property⟩
  let r (z : V) : PairedTotal A B :=
    ⟨(z.val.1.val.2, z.val.2.val.2),
      z.val.1.property.symm.trans ((congrArg h z.property).trans z.val.2.property)⟩
  refine ⟨
    { toFun := fun z => ⟨(p z, q z), rfl⟩
      invFun := fun z => ⟨(z.val.1.val.1, r z), z.val.1.property.trans (D.proj (r z)).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property rfl)))
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun _ => rfl, ?_⟩
  · have hx := continuous_fst.comp (continuous_subtype_val : Continuous (Subtype.val : U → _))
    have hz := (continuous_subtype_val : Continuous (Subtype.val : PairedTotal A B → _)).comp
      (continuous_snd.comp (continuous_subtype_val : Continuous (Subtype.val : U → _)))
    exact (((hx.prodMk (continuous_fst.comp hz)).subtype_mk _).prodMk
      ((hx.prodMk (continuous_snd.comp hz)).subtype_mk _)).subtype_mk _
  · have hz := (continuous_subtype_val : Continuous (Subtype.val : V → _))
    have hp := (continuous_subtype_val : Continuous (Subtype.val : PullbackTotal A h → _)).comp
      (continuous_fst.comp hz)
    have hq := (continuous_subtype_val : Continuous (Subtype.val : PullbackTotal B h → _)).comp
      (continuous_snd.comp hz)
    exact ((continuous_fst.comp hp).prodMk (((continuous_snd.comp hp).prodMk
      (continuous_snd.comp hq)).subtype_mk _)).subtype_mk _
  · intro z k
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact Prod.ext rfl (congrArg (Prod.fst : P × Q → P) (D.act z.val.2 k))
    · exact Prod.ext rfl (congrArg (Prod.snd : P × Q → Q) (D.act z.val.2 k))

private def pairEndpoint (D : PairedBundle A B) (h : C(M,M))
    (e₁ : PrincipalIso (pullback A h h.continuous) A)
    (e₂ : PrincipalIso (pullback B h h.continuous) B) :
    PrincipalIso (pairBundle (pullback A h h.continuous) (pullback B h h.continuous)).bundle
      D.bundle where
  toHomeomorph := (e₁.toHomeomorph.prodCongr e₂.toHomeomorph).subtype (fun z => by
    change z.1.val.1 = z.2.val.1 ↔ A.proj (e₁.toHomeomorph z.1) = B.proj (e₂.toHomeomorph z.2)
    rw [e₁.over_base, e₂.over_base]
    rfl)
  over_base z := (D.proj _).trans (e₁.over_base z.val.1)
  equivariant z k := Subtype.ext <| (Prod.ext
    (e₁.equivariant z.val.1 k.1) (e₂.equivariant z.val.2 k.2)).trans (D.act _ _).symm

theorem pairedLiftTransfer : pairedLiftTransferType.{u} := by
  intro G H K M X P Q _ _ _ _ _ _ _ _ _ _ n S A B D κ χ f h hh
  obtain ⟨e₁⟩ := compositeTransport S A f h hh
  obtain ⟨e₂⟩ := compositeTransport S B f h hh
  let D' := pairBundle (pullback A h h.continuous) (pullback B h h.continuous)
  let j := pullPair A B D h
  let e := isoTrans (pullPair A B D (h.comp f)) (pairEndpoint A B D (h.comp f) e₁ e₂)
  refine ⟨D', j, e₁, e₂, e, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro p a b ha hb
    apply Prod.ext
    · exact congrArg e₁.toHomeomorph (Subtype.ext ha.symm)
    · exact congrArg e₂.toHomeomorph (Subtype.ext hb.symm)
  · exact (liftTransfer D.bundle (κ.prod χ) f h e).trans
      ⟨fun ⟨L⟩ => ⟨changeObject L j⟩, fun ⟨L⟩ => ⟨changeObject L (isoSymm j)⟩⟩

end Pair

open Geo0702.FrameData
open Specs.Geo0702.Core.Frames (AssociatedEvaluation)
open Specs.Geo0702.Core.OrthogonalGroup (SO Mat dim)
open Specs.Geo0702.Core.AssociatedBundle (Representation PullbackQuotient)
open SmoothManifolds.ModelData SmoothManifolds.TangentData SmoothManifolds.LieBracketData
open P202.MetricData (RiemannianMetric tangentRealization pairing)
open scoped Matrix

open private associatedFrameEvaluation matrixRepresentation
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

section Associated
variable {G M P Q V : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace M]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace V]
  {A : PrincipalBundle G M P} {B : PrincipalBundle G M Q}

private def associatedMap (e : PrincipalIso A B) (ρ : G →* Equiv.Perm V) :
    AssociatedTotal A ρ → AssociatedTotal B ρ :=
  Quotient.map' (fun z => (e.toHomeomorph z.1, z.2)) (by
    rintro p q ⟨k, hp, hv⟩
    exact ⟨k, (congrArg e.toHomeomorph hp).trans (e.equivariant _ _), hv⟩)

private theorem continuous_associatedMap (e : PrincipalIso A B) (ρ : G →* Equiv.Perm V) :
    Continuous (associatedMap e ρ) :=
  (e.toHomeomorph.continuous.prodMap continuous_id).quotient_map' _

private def associatedIso (e : PrincipalIso A B) (ρ : G →* Equiv.Perm V) :
    AssociatedTotal A ρ ≃ₜ AssociatedTotal B ρ where
  toFun := associatedMap e ρ
  invFun := associatedMap (isoSymm e) ρ
  left_inv := by
    rintro ⟨p, v⟩
    change associatedMk A ρ (e.toHomeomorph.symm (e.toHomeomorph p)) v = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  right_inv := by
    rintro ⟨p, v⟩
    change associatedMk B ρ (e.toHomeomorph (e.toHomeomorph.symm p)) v = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  continuous_toFun := continuous_associatedMap e ρ
  continuous_invFun := continuous_associatedMap (isoSymm e) ρ

end Associated

private theorem basisOrientationTransport {r : ℕ} {V W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (s : Euclidean r ≃ₗ[ℝ] V) (t : Euclidean r ≃ₗ[ℝ] W) (T : V ≃ₗ[ℝ] W)
    (h : ∀ z, T (s z) = t z) :
    Orientation.map (Fin r) T (frameBasis s).orientation = (frameBasis t).orientation := by
  let a := frameBasis s
  let b := frameBasis t
  have he : a.map T = b := by
    apply DFunLike.ext
    intro i
    exact h ((Pi.basisFun ℝ (Fin r)) i)
  exact (a.orientation_map T).symm.trans (congrArg Module.Basis.orientation he)

section Tangent
variable {n : ℕ} {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
variable {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {o : TangentOrientation S}
  {L : SmoothManifold (dim n) .euclidean (ULift.{u} (SO n))} {J : LieGroupStructure L}

set_option quotPrecheck false in
local notation "Frames" => {p : FrameTotal (B := (tangentRealization S).space.bundle)
  g // IsPositiveFrame o p}
local notation "TM" => TotalSpace (Euclidean n) (TangentSpace S)

private def frameAt (p : Frames) (x : M) (hx : p.val.1 = x) :
    Euclidean n ≃ₗ[ℝ] TangentSpace S x :=
  hx ▸ p.val.2.val

private theorem frameAt_heq (p : Frames) (x : M) (hx : p.val.1 = x) (z : Euclidean n) :
    HEq (frameAt p x hx z) (p.val.2.val z) := by
  cases hx
  rfl

private theorem frameAt_metric (p : Frames) (x : M) (hx : p.val.1 = x) (v w : Euclidean n) :
    pairing g x (frameAt p x hx v) (frameAt p x hx w) = dotProduct v w := by
  cases hx
  exact p.val.2.property v w

private theorem frameAt_orientation (p : Frames) (x : M) (hx : p.val.1 = x) :
    (frameBasis (frameAt p x hx)).orientation = o.fiber x := by
  cases hx
  exact p.property

private theorem frameAt_cast (p : Frames) (x : M) (hx : p.val.1 = x) (z : Euclidean n) :
    frameAt p x hx z = cast (congrArg (TangentSpace S) hx) (p.val.2.val z) :=
  eq_of_heq ((frameAt_heq p x hx z).trans (cast_heq _ _).symm)

private def soMatrix (n : ℕ) : ULift.{u} (SO n) →* Mat n where
  toFun := fun h => h.down.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl

private theorem continuous_soMatrix (n : ℕ) : Continuous (soMatrix.{u} n) :=
  continuous_subtype_val.comp continuous_uliftDown

private def standardRep (n : ℕ) : Representation ℝ (ULift.{u} (SO n)) (ULift.{u} (Euclidean n)) := by
  let R := matrixRepresentation (soMatrix.{u} n) (continuous_soMatrix n)
  let e (k : ULift.{u} (SO n)) : ULift.{u} (Euclidean n) ≃ₗ[ℝ] ULift.{u} (Euclidean n) :=
    { toEquiv := R.rep k
      map_add' := fun v w => ULift.ext <|
        (Matrix.mulVecLin (soMatrix n k)).map_add v.down w.down
      map_smul' := fun a v => ULift.ext <|
        (Matrix.mulVecLin (soMatrix n k)).map_smul a v.down }
  exact
    { linear :=
        { toFun := e
          map_one' := by ext v : 1; exact congrArg (fun q : Equiv.Perm _ => q v) R.rep.map_one
          map_mul' := fun a b => by
            ext v : 1
            exact congrArg (fun q : Equiv.Perm _ => q v) (R.rep.map_mul a b) }
      continuous_apply := R.continuous_apply }

private theorem evalFrames (F : OrientedFrameBundle g o L J) :
    letI := F.topology
    let C := F.bundle.toPrincipalBundle
    ∃ E : AssociatedTotal C (standardRep.{u} n).action.rep ≃ₜ TM,
      ∀ p z, E (associatedMk C (standardRep.{u} n).action.rep p z) =
        ⟨p.val.1, p.val.2.val z.down⟩ := by
  letI := F.topology
  let E := associatedFrameEvaluation (soMatrix.{u} n) (continuous_soMatrix n) F
  have hR : (standardRep.{u} n).action.rep = E.representation.rep := by
    ext k z : 2
    change ULift.up (soMatrix n k *ᵥ z.down) = E.representation.rep k z
    exact ULift.ext (E.representation_apply k z).symm
  rw [hR]
  refine ⟨E.evaluation, ?_⟩
  intro p z
  rw [E.evaluation_mk]
  exact Bundle.TotalSpace.ext (F.projection p)
    (eqRec_heq (F.projection p).symm (p.val.2.val z.down))

private theorem totalSpace_snd_heq {q q' : TM} (h : q = q') : HEq q.snd q'.snd := by
  cases h
  rfl

private def sourceFrame (F : OrientedFrameBundle g o L J) (k : C(M,M)) :
    letI := F.topology
    (p : PullbackTotal F.bundle.toPrincipalBundle k) →
      Euclidean n ≃ₗ[ℝ] TangentSpace S (k p.val.1) := by
  letI := F.topology
  intro p
  exact frameAt p.val.2 (k p.val.1) (p.property.trans (F.projection p.val.2)).symm

private def targetFrame (F : OrientedFrameBundle g o L J) (k : C(M,M)) :
    letI := F.topology
    let C := F.bundle.toPrincipalBundle
    PrincipalIso (pullback C k k.continuous) C → (p : PullbackTotal C k) →
      Euclidean n ≃ₗ[ℝ] TangentSpace S p.val.1 := by
  letI := F.topology
  intro C e p
  exact frameAt (e.toHomeomorph p) p.val.1 ((F.projection _).symm.trans (e.over_base p))

-- Standard frame evaluation commutes with the endpoint principal isomorphism.
set_option maxHeartbeats 3000000 in
private theorem evalTransport (F : OrientedFrameBundle g o L J) (k : C(M,M)) :
    letI := F.topology
    let C := F.bundle.toPrincipalBundle
    ∀ (e : PrincipalIso (pullback C k k.continuous) C),
      ∃ total : PulledTangent S k ≃ₜ TM,
        ∀ (p : PullbackTotal C k) (z : Euclidean n),
          total ⟨(p.val.1, ⟨k p.val.1, sourceFrame F k p z⟩), rfl⟩ =
            ⟨p.val.1, targetFrame F k e p z⟩ := by
  letI := F.topology
  intro C e
  let R := standardRep.{u} n
  let D := pullback C k k.continuous
  obtain ⟨E, hE⟩ := evalFrames F
  obtain ⟨b, hb⟩ := Geo0702.AssociatedBundle.pullback C R k k.continuous
  have hproj (q : AssociatedTotal C R.action.rep) :
      (E q).proj = associatedProj C R.action.rep q := by
    refine Quotient.inductionOn q ?_
    rintro ⟨p, z⟩
    change (E (associatedMk C R.action.rep p z)).proj = C.proj p
    rw [hE]
    exact (F.projection p).symm
  let U : PullbackQuotient C R k ≃ₜ PulledTangent S k :=
    ((Homeomorph.refl M).prodCongr E).subtype (fun z => by
      change k z.1 = associatedProj C R.action.rep z.2 ↔ k z.1 = (E z.2).proj
      rw [hproj])
  let total : PulledTangent S k ≃ₜ TotalSpace (Euclidean n) (TangentSpace S) :=
    U.symm.trans (b.symm.trans ((associatedIso e R.action.rep).trans E))
  let src := sourceFrame F k
  let dst := targetFrame F k e
  have hs (p : PullbackTotal C k) (z : Euclidean n) :
      U (b (associatedMk D R.action.rep p ⟨z⟩)) =
        ⟨(p.val.1, ⟨k p.val.1, src p z⟩), rfl⟩ := by
    apply Subtype.ext
    change (Prod.map id E (b (associatedMk D R.action.rep p ⟨z⟩)).val) = _
    rw [hb]
    refine Prod.ext rfl ?_
    change E (associatedMk C R.action.rep p.val.2 ⟨z⟩) = _
    rw [hE]
    exact Bundle.TotalSpace.ext (p.property.trans (F.projection p.val.2)).symm
      (frameAt_heq _ _ _ _).symm
  have ht (p : PullbackTotal C k) (z : Euclidean n) :
      total ⟨(p.val.1, ⟨k p.val.1, src p z⟩), rfl⟩ = ⟨p.val.1, dst p z⟩ := by
    let a := associatedMk D R.action.rep p ⟨z⟩
    have hu : U.symm ⟨(p.val.1, ⟨k p.val.1, src p z⟩), rfl⟩ = b a :=
      U.symm_apply_eq.mpr (hs p z).symm
    have ha := (congrArg b.symm hu).trans (b.symm_apply_apply a)
    have hv : E (associatedMk C R.action.rep (e.toHomeomorph p) ⟨z⟩) = ⟨p.val.1, dst p z⟩ :=
      (hE (e.toHomeomorph p) ⟨z⟩).trans
        (Bundle.TotalSpace.ext ((F.projection _).symm.trans (e.over_base p))
          (frameAt_heq _ _ _ _).symm)
    exact (congrArg (fun q => E (associatedIso e R.action.rep q)) ha).trans hv
  exact ⟨total, ht⟩

set_option maxHeartbeats 3000000 in
theorem frameAndTangentTransport : frameAndTangentTransportType.{u} := by
  intro n M X _ _ S g o L J F f h hh
  letI := F.topology
  let C := F.bundle.toPrincipalBundle
  let k := h.comp f
  obtain ⟨e⟩ := compositeTransport S C f h hh
  obtain ⟨total, ht⟩ := evalTransport F k e
  let src := sourceFrame F k
  let dst := targetFrame F k e
  have hpoint (x : M) : ∃ p, k x = C.proj p := by
    obtain ⟨c, _, hx⟩ := C.covers (k x)
    exact ⟨c.section ⟨k x, hx⟩, (c.section_proj ⟨k x, hx⟩).symm⟩
  let p (x : M) : PullbackTotal C k := ⟨(x, (hpoint x).choose), (hpoint x).choose_spec⟩
  let T (x : M) : TangentSpace S (k x) ≃ₗ[ℝ] TangentSpace S x :=
    (src (p x)).symm.trans (dst (p x))
  have hT (x : M) (z : Euclidean n) : T x (src (p x) z) = dst (p x) z := by
    exact congrArg (fun w : Euclidean n => dst (p x) w) ((src (p x)).symm_apply_apply z)
  have htotal (x : M) (v : TangentSpace S (k x)) :
      total ⟨(x, ⟨k x, v⟩), rfl⟩ = ⟨x, T x v⟩ := by
    obtain ⟨z, rfl⟩ := (src (p x)).surjective v
    exact (ht (p x) z).trans (congrArg (TotalSpace.mk x) (hT x z).symm)
  refine ⟨e, ⟨T, ?_, ?_, total, htotal⟩, ?_⟩
  · intro x v w
    let a := src (p x)
    let v' := a.symm v
    let w' := a.symm w
    have ev : v = a v' := (a.apply_symm_apply v).symm
    have ew : w = a w' := (a.apply_symm_apply w).symm
    have dv : T x v = dst (p x) v' := (congrArg (T x) ev).trans (hT x v')
    have dw : T x w = dst (p x) w' := (congrArg (T x) ew).trans (hT x w')
    calc
      pairing g x (T x v) (T x w) = pairing g x (dst (p x) v') (dst (p x) w') :=
        congrArg₂ (fun a b => pairing g x a b) dv dw
      _ = dotProduct v' w' := frameAt_metric (e.toHomeomorph (p x)) x _ v' w'
      _ = pairing g (k x) (a v') (a w') := (frameAt_metric (p x).val.2 (k x) _ v' w').symm
      _ = pairing g (k x) v w := congrArg₂ (fun a b => pairing g (k x) a b) ev.symm ew.symm
  · intro x
    have hs : (frameBasis (r := n) (V := TangentSpace S (k x)) (src (p x))).orientation =
        o.fiber (k x) := frameAt_orientation (p x).val.2 (k x) _
    have hd : (frameBasis (r := n) (V := TangentSpace S x) (dst (p x))).orientation =
        o.fiber x := frameAt_orientation (e.toHomeomorph (p x)) x _
    have ho := @basisOrientationTransport n (TangentSpace S (k x)) (TangentSpace S x)
      _ _ _ _ (src (p x)) (dst (p x)) (T x) (hT x)
    exact (congrArg (Orientation.map (Fin n) (T x)) hs.symm).trans (ho.trans hd)
  · intro a z
    have hval := (htotal a.val.1 (src a z)).symm.trans (ht a z)
    have hv : HEq (T a.val.1 (src a z)) (dst a z) := totalSpace_snd_heq hval
    have hc := frameAt_cast a.val.2 (k a.val.1)
      (a.property.trans (F.projection a.val.2)).symm z
    exact (heq_of_eq (congrArg (T a.val.1) hc.symm)).trans
      (hv.trans (frameAt_heq (e.toHomeomorph a) a.val.1 _ z))

end Tangent
end Geo0702.Spin.FrameTransport
