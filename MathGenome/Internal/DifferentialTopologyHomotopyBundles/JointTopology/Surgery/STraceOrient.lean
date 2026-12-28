import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceClockSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceHandleSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.DoubleCover
import Mathlib.Topology.Homotopy.Lifting

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceClockSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceHandleSign
/-! Orientation on a prepared surgery trace (TOP02-6.1).
Lift the contractions of the two pieces to the intrinsic orientation cover.
The derivatives will only be compared in signed coordinates at the wall. -/

noncomputable section
namespace JointTopology.Surgery.TraceCharts
open SmoothManifolds HandleData SurgeryData TraceData Set ModelData OrientationData
  OrientationProducts OrientationProductData C3_1
universe u
variable {d k q : ℕ}
set_option maxHeartbeats 350000

private theorem cancelRay {U V : Type u} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (n : ℕ) (E : U ≃ₗ[ℝ] V)
    (r : Module.Ray ℝ (⋀[ℝ]^n V)) :
    Module.Ray.map (determinantMap n E) (Module.Ray.map (determinantMap n E.symm) r) = r := by
  rw [determinantMap_symm, ← Module.Ray.map_symm]
  exact Equiv.apply_symm_apply _ _

private theorem signPull {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {b c : ModelKind} {S : Manifold d b X} {T : Manifold d c Y}
    (f : X → Y) (hf : IsSmooth S T f) (v : Orientation T)
    (E : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace T (f x))
    (hE : ∀ x, DifferentialData.IsDifferential S T f x (E x).toLinearMap) :
    ∃ o : Orientation S, signed o v f false := by
  let R : RayField S := fun x => Module.Ray.map (determinantMap d (E x).symm) (v.val (f x))
  have eq : ∀ x, Module.Ray.map (determinantMap d (E x)) (R x) = v.val (f x) := by
    intro x
    have h := cancelRay (U := TangentSpace S x) (V := TangentSpace T (f x))
      d (E x) (v.val (f x))
    exact h
  have hc : IsContinuousRayField (S := S) R := pullbackRayField_continuous S T f hf v E hE
  exact ⟨⟨R,hc⟩, fun x => ⟨E x,hE x,eq x⟩⟩

theorem outgoingOrientation {W : Body.{u} (d+1)} {M : Closed.{u} d}
    (F : Face W M) (w : Orientation W.smooth) :
    ∃ b : Orientation M.smooth, ∃ v : Orientation F.natural,
      DetData.IsBoundaryOrientation w v ∧ signed b v F.incl false := by
  obtain ⟨v,hv⟩ := getInduced F w
  choose E hE using DGlue.embeddingEquiv _ _ _ F.embedding
  obtain ⟨b,hb⟩ := signPull F.incl F.embedding.1 v E hE
  exact ⟨b,v,hv,hb⟩

open TangentBundleData Filter Topology
universe v w

open OrientationResults hiding opposite
open OrientationCoverData OrientationCover
  BoundaryOrientationData BoundaryOrientations DifferentialData

section Lifting
variable {X : Type u} [TopologicalSpace X] {n : ℕ} {b : ModelKind}
    {S : Manifold n b X} {Y : Type v} [TopologicalSpace Y]

private def RaysContinuous (S : Manifold n b X) (j : Y → X)
    (r : ∀ y, DeterminantRay S (j y)) : Prop :=
  Continuous (fun y => (⟨j y,r y⟩ : Space S))

private theorem along_of_lift {j : Y → X} {r : ∀ y, DeterminantRay S (j y)}
    (h : RaysContinuous S j r) : Along S j r := by
  intro K c hc y hy
  obtain ⟨s,hs⟩ := (coordinateRayEquiv K c hc ⟨j y,hy⟩).surjective (r y)
  let Q := signedLocal (coordinateLocal K c hc) s
  have mem : (⟨j y,r y⟩ : Space S) ∈ range Q.lift :=
    ⟨⟨j y,hy⟩,congrArg (Sigma.mk (j y)) hs⟩
  unfold RaysContinuous at h
  filter_upwards [(h.tendsto y).eventually ((isOpen_range_lift Q).eventually_mem mem)] with z hz
  obtain ⟨x,hx⟩ := hz
  have eq : x.val = j z := congrArg Sigma.fst hx
  have hz : j z ∈ c.source := eq ▸ x.property
  have he : x = ⟨j z,hz⟩ := Subtype.ext eq
  subst x
  have hEq : coordinateRayEquiv K c hc ⟨j z,hz⟩ s = r z := eq_of_heq (Sigma.mk.inj hx).2
  have aux (p : c.source) (a : DeterminantRay S p.val)
      (e : coordinateRayEquiv K c hc p s = a) :
      Module.Ray.map (determinantCoordinates K c hc p) a = standardRayEquiv n s :=
    (congrArg (Module.Ray.map (determinantCoordinates K c hc p)) e.symm).trans
      (map_coordinateRayEquiv K c hc p s)
  exact ⟨hz,(aux ⟨j z,hz⟩ _ hEq).trans (aux ⟨j y,hy⟩ _ hs).symm⟩

/-- Lift a deformation and read off the endpoint. The starting rays are
preserved on the stationary part, with no differentiability of the deformation. -/
private theorem liftRays (j : Y → X) (H : unitInterval × Y → X) (hc : Continuous H)
    (s : Y → Space S) (hs : Continuous s)
    (h0 : ∀ y, H (0,y) = projection S (s y)) (h1 : ∀ y, H (1,y) = j y) :
    ∃ r : ∀ y, DeterminantRay S (j y), RaysContinuous S j r ∧
      ∀ y, (∀ t, H (t,y) = j y) → (⟨j y,r y⟩ : Space S) = s y := by
  let cov := isCovering_projection (S := S)
  let F := cov.liftHomotopy ⟨H,hc⟩ ⟨s,hs⟩ h0
  have proj (t y) : projection S (F (t,y)) = H (t,y) :=
    congrFun (cov.liftHomotopy_lifts ⟨H,hc⟩ ⟨s,hs⟩ h0) (t,y)
  have get (y : Y) : ∃ r : DeterminantRay S (j y), (⟨j y,r⟩ : Space S) = F (1,y) := by
    have e := (proj 1 y).trans (h1 y)
    generalize F (1,y) = z at e ⊢
    obtain ⟨p,r⟩ := z
    change p = j y at e
    subst p
    exact ⟨r,rfl⟩
  choose r hr using get
  refine ⟨r,?_,?_⟩
  · unfold RaysContinuous
    rw [funext hr]
    exact F.continuous.comp (continuous_const.prodMk continuous_id)
  · intro y fixed
    rw [hr]
    exact (cov.const_of_comp (F.continuous.comp (continuous_id.prodMk (continuous_const (y := y))))
      (fun t t' => ((proj t y).trans (fixed t)).trans ((proj t' y).trans (fixed t')).symm)
      1 0).trans (cov.liftHomotopy_zero ⟨H,hc⟩ ⟨s,hs⟩ h0 y)

end Lifting

section Paste
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {S : Manifold (d+1) .halfSpace P.Z}

lemma wallAgree {l : ∀ x, DeterminantRay S (P.old x)}
    {r : ∀ y, DeterminantRay S (P.block y)}
    (hl : RaysContinuous S P.old l) (hr : RaysContinuous S P.block r)
    (h : ∀ x : HandleData.Sphere k, HEq (l (topFoot a (x,(origin k q).2)))
      (r (wall (x,(origin k q).2)))) (p : Wall k q) :
    HEq (l (topFoot a p)) (r (wall p)) := by
  have : PreconnectedSpace (Disk q) := by
    apply isPreconnected_iff_preconnectedSpace.mp
    change IsPreconnected {y : V q | ‖y‖ ≤ 1}
    simpa only [Metric.closedBall,dist_zero_right] using
      (convex_closedBall (0 : V q) 1).isPreconnected
  have c : Continuous (fun v : Disk q => topFoot a (p.1,v)) :=
    (a.emb.continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
  have e : Continuous (fun v : Disk q => wall (p.1,v)) :=
    by unfold wall; fun_prop

  have meet (v : Disk q) := (P.meet _ _).mpr ⟨(p.1,v),rfl,rfl⟩
  unfold RaysContinuous at hl hr
  have eq := (isCovering_projection (S := S)).eq_of_comp_eq (hl.comp c) (hr.comp e)
    (funext meet) (origin k q).2 (Sigma.ext (meet _) (h p.1))
  exact (Sigma.mk.inj (congrFun eq p.2)).2

lemma pasteFields {B : P.Z → Type u}
    (l : ∀ x, B (P.old x)) (r : ∀ y, B (P.block y))
    (h : ∀ p, HEq (l (topFoot a p)) (r (wall p))) :
    ∃ g : ∀ z, B z, (∀ x, g (P.old x) = l x) ∧ (∀ y, g (P.block y) = r y) := by
  have cross (x y) (e : P.old x = P.block y) : HEq (l x) (r y) := by
    obtain ⟨p,rfl,rfl⟩ := (P.meet x y).mp e
    exact h p
  have point (z : P.Z) : ∃ t : B z,
      (∀ x, P.old x = z → HEq t (l x)) ∧ (∀ y, P.block y = z → HEq t (r y)) := by
    obtain ⟨x,rfl⟩ := P.quotient.surjective z
    cases x with
    | inl x =>
      change ∃ t : B (P.old x), _
      exact ⟨l x,fun y e => by rw [P.left.injective e]; rfl,fun y e => cross _ _ e.symm⟩
    | inr y =>
      change ∃ t : B (P.block y), _
      exact ⟨r y,fun x e => (cross _ _ e).symm,fun x e => by rw [P.right.injective e]; rfl⟩
  choose g hg using point
  exact ⟨g,fun x => eq_of_heq ((hg _).1 x rfl),fun y => eq_of_heq ((hg _).2 y rfl)⟩

theorem pasteRays {l : ∀ x, DeterminantRay S (P.old x)}
    {r : ∀ y, DeterminantRay S (P.block y)}
    (hl : RaysContinuous S P.old l) (hr : RaysContinuous S P.block r)
    (h : ∀ x : HandleData.Sphere k, HEq (l (topFoot a (x,(origin k q).2)))
      (r (wall (x,(origin k q).2)))) :
    ∃ w : Orientation S, (∀ x, w.val (P.old x) = l x) ∧ (∀ y, w.val (P.block y) = r y) := by
  obtain ⟨g,gl,gr⟩ := pasteFields (P := P) (B := DeterminantRay S) l r (wallAgree hl hr h)

  refine ⟨⟨g,rayField_continuous_of_section g ?_⟩,gl,gr⟩
  apply P.quotient.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · change RaysContinuous S P.old (fun x => g (P.old x))
    rw [funext gl]
    exact hl
  · change RaysContinuous S P.block (fun y => g (P.block y))
    rw [funext gr]
    exact hr
end Paste

section Axes
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    (D : Prepared P)

lemma noWallCenter : origin k q ∉ range wall := by
  rintro ⟨p,h⟩
  have e := congrArg (fun z : Handle k q => z.1.val) h
  change p.1.val = 0 at e
  have n := p.1.property
  rw [e,norm_zero] at n
  exact zero_ne_one n

lemma centerOutside : P.block (origin k q) ∉ D.zone := by
  exact disjoint_left.mp D.away.2.1 ⟨origin k q,rfl,rfl⟩
end Axes

theorem orientEnds {L M : Closed.{u} d} {C : Cobordism L M}
    (o : Orientation L.smooth) (w : Orientation C.W.smooth)
    (hi : PositiveFace (A := L) (W := C.W) (opposite o) w C.incoming.map) :
    ∃ b : Orientation M.smooth, compatible (A := ⟨L,o⟩) (B := ⟨M,b⟩) C w := by
  obtain ⟨b,v,hv,hb⟩ := outgoingOrientation C.outgoing w
  obtain ⟨i,hi,hs⟩ := readFace C.incoming _ w hi
  exact ⟨b,⟨i,hi,incomingSign hs⟩,v,hv,hb⟩

section Reduction
variable {L M : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} (A : Prepared.Atlas D)
open BoundaryOrientationData

theorem fromSideRays (F : Face A.body L) (G : Face A.body M)
    (sep : Disjoint (range F.incl) (range G.incl))
    (cov : range F.incl ∪ range G.incl = univ)
    (T : Trace a (Cobordism.mk A.body P.compact F G sep cov))
    (hf : F.map = P.bottom) (hb : T.step.glue.block = P.block)
    (hz : T.step.glue.rounding.zone = D.zone)
    (o : Orientation L.smooth) (h : HandleRay d k q)
    {l : ∀ x, DeterminantRay A.S (P.old x)}
    {r : ∀ y, DeterminantRay A.S (P.block y)}
    (hl : RaysContinuous A.S P.old l) (hr : RaysContinuous A.S P.block r)
    (low : BottomRays A o l) (mid : AtCenter A h r)
    (seam : ∀ x : HandleData.Sphere k, HEq (l (topFoot a (x,(origin k q).2)))
      (r (wall (x,(origin k q).2)))) :
    let C := Cobordism.mk A.body P.compact F G sep cov
    ∃ (w : Orientation C.W.smooth) (b : Orientation M.smooth),
      compatible (A := ⟨L,o⟩) (B := ⟨M,b⟩) C w ∧ CenterSign T w h := by
  let C := Cobordism.mk A.body P.compact F G sep cov
  obtain ⟨w,gl,gr⟩ := pasteRays hl hr seam
  have hi : PositiveFace (A := L) (W := A.body) (opposite o) w F.map := by
    rw [hf]
    rw [← funext gl] at low
    exact low
  obtain ⟨b,compat⟩ := orientEnds (C := C) o w hi
  refine ⟨w,b,compat,?_⟩
  unfold CenterSign
  rw [hb,hz]
  rw [← funext gr] at mid
  exact ⟨centerOutside D,mid⟩
end Reduction
open BoundaryOrientationData BoundaryOrientations

/-- In the signed band the positive time vector corresponds to minus the
outward radial vector. The framing condition supplies the second minus. -/
theorem radialSign {U : Type u} {H : Type v} {W : Type w}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup W] [Module ℝ W]
    (J : U →ₗ[ℝ] H) (E : H ≃ₗ[ℝ] W) (n : H)
    (a : Module.Ray ℝ (⋀[ℝ]^d U)) (h : Module.Ray ℝ (⋀[ℝ]^(d+1) H))
    (l : Module.Ray ℝ (⋀[ℝ]^(d+1) W))
    (rev : ∀ η, IsPositive a η → IsPositive (-h) (normalWedge J n η))
    (time : ∀ η, IsPositive a η →
      IsPositive l (normalWedge (E.toLinearMap.comp J) (-(E n)) η)) :
    l = Module.Ray.map (determinantMap (d+1) E) h := by
  obtain ⟨η,hη⟩ := posExists a
  have hp := (posOpposite h _).mp (rev η hη)
  have eq : -(normalWedge J n η) = normalWedge J (-n) η := by
    apply Subtype.ext
    simp only [coe_normalWedge,Submodule.coe_neg,map_neg,neg_mul]
  rw [eq] at hp
  have he := (positive_map_iff (determinantMap (d+1) E) h _).mpr hp
  rw [normalWedge_map,map_neg] at he
  exact (time η hη).choose_spec.symm.trans he.choose_spec

open scoped ContDiff

/-- Radial continuation expressed in the time-first cylinder coordinates. -/
def radialContinue (b : ModelData.Euclidean d → V k × V q)
    (z : ℝ × ModelData.Euclidean d) : V k × V q :=
  ((2-z.1) • (b z.2).1,(b z.2).2)

lemma radialContinue_derivative {b : ModelData.Euclidean d → V k × V q}
    {x : ModelData.Euclidean d} (hb : DifferentiableAt ℝ b x)
    (t : ℝ) (v : ModelData.Euclidean d) :
    fderiv ℝ (radialContinue b) (1,x) (t,v) =
      (-t) • ((b x).1,(0 : V q)) + fderiv ℝ b x v := by
  have h := hb.hasFDerivAt.comp ((1 : ℝ),x) (hasFDerivAt_snd (𝕜 := ℝ))
  have ht := (hasFDerivAt_const (𝕜 := ℝ) (2 : ℝ) ((1 : ℝ),x)).sub (hasFDerivAt_fst (𝕜 := ℝ))
  have he := (ht.smul h.fst).prodMk h.snd
  unfold radialContinue
  rw [show fderiv ℝ (fun z : ℝ × ModelData.Euclidean d =>
      ((2-z.1) • (b z.2).1,(b z.2).2)) (1,x) = _ from he.fderiv]
  apply Prod.ext <;> simp [show (2 : ℝ) - 1 = 1 by norm_num,add_comm]

section Outward
variable {X : Type u} [TopologicalSpace X] {S : Manifold (d+1) .halfSpace X}
    {B : Manifold d .euclidean (boundary S)}

/-- Outward-first prescription of a bulk ray at a boundary point. -/
private def ExtendsAt (S : Manifold (d+1) .halfSpace X)
    (B : Manifold d .euclidean (boundary S)) (p : boundary S)
    (s : DeterminantRay B p) (r : DeterminantRay S p.val) : Prop :=
  ∀ L, IsDifferential B S Subtype.val p L → ∀ v, IsOutward S p v →
    ∀ η, IsPositive s η → IsPositive r (normalWedge L v η)

private lemma extendsAt_unique (hB : IsNaturalBoundary S B) {p : boundary S}
    {s : DeterminantRay B p} {r t : DeterminantRay S p.val}
    (hr : ExtendsAt S B p s r) (ht : ExtendsAt S B p s t) : r = t := by
  obtain ⟨L,hL,_⟩ := differential_exists B S Subtype.val hB.1 p
  obtain ⟨v,hv,_⟩ := outwardWitness S p
  obtain ⟨η,hη⟩ := posExists s
  exact (hr L hL v hv η hη).choose_spec.symm.trans (ht L hL v hv η hη).choose_spec

private lemma normalSign (d : ℕ) (s : Bool) :
    ∃ t : Bool, signValue s * (-1 : ℝ)^(d+1) = signValue t := by
  rcases (d+1).even_or_odd with h | h
  · exact ⟨s,by rw [h.neg_one_pow,mul_one]⟩
  · exact ⟨!s,by cases s <;> simp [h.neg_one_pow,signValue]⟩

private lemma outward_basis {V : Type u} [AddCommGroup V] [Module ℝ V]
    (E : V ≃ₗ[ℝ] ModelData.Euclidean (d+1)) :
    E (-E.symm ((Pi.basisFun ℝ (Fin (d+1))) (Fin.last d))) (Fin.last d) < 0 := by
  simp [Pi.basisFun_apply]

private lemma extendsAt_chart (hB : IsNaturalBoundary S B)
    (K : FiberCoordinates S) (H : FiberCoordinates B)
    {c : ModelData.ModelChart (d+1) .halfSpace X} (hc : c ∈ S.smoothStructure.val)
    {b : ModelData.ModelChart d .euclidean (boundary S)} (hb : b ∈ B.smoothStructure.val)
    (hf : BoundaryData.IsFaceRestriction S c b)
    (p : boundary S) (hp : p ∈ b.source) (hq : p.val ∈ c.source)
    {s t : Bool} (st : signValue s * (-1 : ℝ)^(d+1) = signValue t) :
    ExtendsAt S B p (coordinateRayEquiv H b hb ⟨p,hp⟩ s)
      (coordinateRayEquiv K c hc ⟨p.val,hq⟩ t) := by
  intro L hL w hw η hη
  let E := K.equiv c hc p.val hq
  let v := -E.symm ((Pi.basisFun ℝ (Fin (d+1))) (Fin.last d))
  have hv : IsOutward S p v := by
    apply (outward_iff_coordinate S p c hc hq E (K.isCoordinates c hc p.val hq) v).mpr
    exact outward_basis (V := TangentData.TangentSpace S p.val) (d := d) E
  obtain ⟨a,ha,_,e⟩ := outward_independent S B hB p L hL v w hv hw
  rw [e η,positive_smul_iff _ _ ha]
  rw [coordinateRayEquiv_apply,positive_iff_pos_smul] at hη
  obtain ⟨m,hm,rfl⟩ := hη
  rw [normalWedge_smul_right,positive_smul_iff _ _ hm,normalWedge_smul_right,
    normalWedge_coordinateVector S B K H c hc b hb hf p hp hq L hL,smul_smul,st,
    coordinateRayEquiv_apply]
  exact ⟨_,rfl⟩

private lemma extendsAt_exists (hB : IsNaturalBoundary S B) (p : boundary S)
    (s : DeterminantRay B p) : ∃ r, ExtendsAt S B p s r := by
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists S
  obtain ⟨H⟩ := TangentBundle.fiberCoordinates_exists B
  obtain ⟨c,hc,hq⟩ := S.smoothStructure.property.1.1 p.val
  obtain ⟨b,hb,hf⟩ := hB.2 c hc ⟨⟨p,hq⟩⟩
  have hp : p ∈ b.source := by rw [hf.1]; exact hq
  obtain ⟨a,rfl⟩ := (coordinateRayEquiv H b hb ⟨p,hp⟩).surjective s
  obtain ⟨t,h⟩ := normalSign d a
  exact ⟨_,extendsAt_chart hB K H hc hb hf p hp hq h⟩

/-- In a boundary chart the sign changes by a fixed factor. This gives a
continuous lift along the specified face, even when the rest of the boundary
has no orientation yet. -/
private lemma continuous_outward {Y : Type u} [TopologicalSpace Y]
    (hB : IsNaturalBoundary S B) {j : Y → boundary S} (hj : Continuous j)
    {s : ∀ y, DeterminantRay B (j y)} (hs : DGlue.Coherent B j s)
    {r : ∀ y, DeterminantRay S (j y).val} (hr : ∀ y, ExtendsAt S B (j y) (s y) (r y)) :
    RaysContinuous S (Subtype.val ∘ j) r := by
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists S
  obtain ⟨H⟩ := TangentBundle.fiberCoordinates_exists B
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨c,hc,hq⟩ := S.smoothStructure.property.1.1 (j y).val
  obtain ⟨b,hb,hf⟩ := hB.2 c hc ⟨⟨j y,hq⟩⟩
  have hp : j y ∈ b.source := by rw [hf.1]; exact hq
  obtain ⟨a,ha⟩ := (coordinateRayEquiv H b hb ⟨j y,hp⟩).surjective (s y)
  obtain ⟨t,ht⟩ := normalSign d a
  let U := j ⁻¹' b.source
  have hu : IsOpen U := b.open_source.preimage hj
  let f : U → c.source := fun z => ⟨(j z.val).val,by
    change j z.val ∈ Subtype.val ⁻¹' c.source
    rw [← hf.1]
    exact z.property⟩
  have cf : Continuous f :=
    (continuous_subtype_val.comp (hj.comp continuous_subtype_val)).subtype_mk _
  let Q := signedLocal (coordinateLocal K c hc) t
  apply (hu.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y,hp⟩)).mp
  apply ((continuous_lift Q).comp cf).continuousAt.congr
  filter_upwards [(hs H b hb).eventually_eq (⟨y,hp⟩ : U)] with z hz
  have ez : s z.val = coordinateRayEquiv H b hb ⟨j z.val,z.property⟩ a := by
    apply (Module.Ray.map (determinantCoordinates H b hb ⟨j z.val,z.property⟩)).injective
    refine hz.trans ?_
    change Module.Ray.map (determinantCoordinates H b hb ⟨j y,hp⟩) (s y) = _
    exact (congrArg (Module.Ray.map (determinantCoordinates H b hb ⟨j y,hp⟩)) ha.symm).trans
      ((map_coordinateRayEquiv H b hb ⟨j y,hp⟩ a).trans
        (map_coordinateRayEquiv H b hb ⟨j z.val,z.property⟩ a).symm)
  have he := extendsAt_chart hB K H hc hb hf (j z.val) z.property (f z).property ht
  rw [← ez] at he
  exact congrArg (Sigma.mk (j z.val).val) (extendsAt_unique hB he (hr z.val))

end Outward

private lemma outward_push {U V W : Type u} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (E : U ≃ₗ[ℝ] V) (i : V →ₗ[ℝ] W) (v : W) (s : Module.Ray ℝ (⋀[ℝ]^d U))
    (r : Module.Ray ℝ (⋀[ℝ]^(d+1) W))
    (hr : ∀ η, IsPositive (Module.Ray.map (determinantMap d E) s) η →
      IsPositive r (normalWedge i v η)) :
    ∀ η, IsPositive s η → IsPositive r (normalWedge (i.comp E.toLinearMap) v η) := by
  intro η hη
  have h := hr _ ((positive_map_iff (determinantMap d E) s η).mpr hη)
  exact (congrArg (IsPositive r) (normalWedge_source_equiv i E.symm v η)).mp h

private lemma positive_frame {U : Type} {W : Type u} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (R : U ≃ₗ[ℝ] W) (i : U →ₗ[ℝ] W)
    (h : Module.Ray ℝ (⋀[ℝ]^(d+1) U)) (r : Module.Ray ℝ (⋀[ℝ]^(d+1) W))
    (e : r = Module.Ray.map (determinantMap (d+1) R) h) (eq : i = R.toLinearMap) :
    ∀ η, IsPositive h η → IsPositive r (exteriorPower.map (d+1) i η) := by
  subst r i
  exact fun η => (positive_map_iff (determinantMap (d+1) R) h η).mpr

section Start
variable {L : Closed.{u} d} {X : Type u} [TopologicalSpace X]

private def FirstSign (S : Manifold (d+1) .halfSpace X) (o : Orientation L.smooth)
    (j : L.X → X) (r : ∀ x, DeterminantRay S (j x)) : Prop :=
  ∀ x, ∃ i : TangentSpace L.smooth x →ₗ[ℝ] TangentSpace S (j x),
    IsDifferential L.smooth S j x i ∧
    ∀ v, NoForward S (j x) v → ∀ η, IsPositive ((opposite o).val x) η →
      IsPositive (r x) (normalWedge i v η)

private theorem firstLift (S : Manifold (d+1) .halfSpace X)
    (F : Face ⟨X,.halfSpace,S⟩ L) (o : Orientation L.smooth) :
    ∃ r, RaysContinuous S F.map r ∧ FirstSign S o F.map r := by
  choose E hE using DGlue.embeddingEquiv _ _ _ F.embedding
  let s := DGlue.pushed (T := F.natural) (f := F.incl) (opposite o) E
  have hs : DGlue.Coherent F.natural F.incl s :=
    DGlue.pushedCoherent (opposite o) F.embedding.1 E hE
  choose r hr using fun x => extendsAt_exists (S := S) F.induced (F.incl x) (s x)
  have hj : Continuous F.incl := continuous_iff_continuousAt.mpr fun x => (F.embedding.1 x).1
  refine ⟨r,continuous_outward (S := S) F.induced hj hs hr,fun x => ?_⟩
  obtain ⟨i,hi,_⟩ := differential_exists F.natural S Subtype.val F.induced.1 (F.incl x)
  refine ⟨i.comp (E x).toLinearMap,differential_comp L.smooth F.natural S
    F.incl Subtype.val F.embedding.1 F.induced.1 x _ _ (hE x) hi,?_⟩
  intro v hv η hη
  have hv' : IsOutward S (F.incl x) v := by
    by_contra bad
    exact hv (DGlue.forwardOfNotOut S (F.incl x) v bad)
  have good := outward_push (d := d) (U := TangentData.TangentSpace L.smooth x)
    (V := TangentData.TangentSpace F.natural (F.incl x)) (W := TangentData.TangentSpace S (F.incl x).val)
    (E x) i v ((opposite o).val x) (r x)
  have ok := good (hr x i hi v hv')
  exact ok η hη

variable {a : Framing L k q} {P : Joined (topFoot a)} {D : Prepared P} (A : Prepared.Atlas D)

private theorem cylinderLift (F : Face A.body L) (hf : F.map = P.bottom)
    (o : Orientation L.smooth) :
    ∃ l, RaysContinuous A.S P.old l ∧ BottomRays A o l := by
  have start : ∃ r, RaysContinuous A.S F.map r ∧ FirstSign A.S o F.map r := firstLift A.S F o
  rw [hf] at start
  obtain ⟨r,cr,hr⟩ := start
  let H : unitInterval × (L.X × unitInterval) → P.Z :=
    fun z => P.old (z.2.1,z.1 * z.2.2)
  have ch : Continuous H := P.left.continuous.comp (by fun_prop)
  let s : L.X × unitInterval → Space A.S := fun y => ⟨P.bottom y.1,r y.1⟩
  have cs : Continuous s := Continuous.comp cr continuous_fst
  obtain ⟨l,cl,hl⟩ := liftRays P.old H ch s cs
    (fun y => by simp [H,s,OrientationCoverData.projection,Joined.bottom]) (fun y => by simp [H])
  refine ⟨l,cl,?_⟩
  have e : (fun x => l (x,0)) = r := funext fun x =>
    eq_of_heq (Sigma.mk.inj (hl (x,0) (by intro t; simp [H]))).2
  rw [← e] at hr
  exact hr
end Start

section HandleStart
attribute [local instance] Radial.sphereCompact Radial.ballCompact

/-- Use the local plot tests on a compact neighborhood to get a single
ambient chart map on the vector space of the handle. -/
private lemma handlePlotGerm {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {i : Y → V k × V q} (ci : Continuous i) (inj : Function.Injective i)
    (f : Y → ModelData.Euclidean (d+1)) (y : Y)
    (h : ∀ᶠ z in 𝓝 y, ∀ n (s : Set (ModelData.Euclidean n)) (g : s → Y) x,
      g x = z → ambient i s g x → ambient f s g x) :
    ∃ b : V k × V q → ModelData.Euclidean (d+1), DifferentiableAt ℝ b (i y) ∧
      ∀ᶠ p in 𝓝 y, b (i p) = f p := by
  obtain ⟨C,hC,sub,compact⟩ := local_compact_nhds h
  let := isCompact_iff_compactSpace.mp compact
  obtain ⟨b,hb,he⟩ := Radial.extendPlot (i ∘ (Subtype.val : C → Y))
    (ci.comp continuous_subtype_val) (inj.comp Subtype.val_injective) (f ∘ Subtype.val)
    (fun n s g x => sub (g x).property n s (Subtype.val ∘ g) x rfl)
  exact ⟨b,hb.differentiable (by simp) _,(eventually_mem_set.mpr hC).mono
    (fun z hz => he ⟨z,hz⟩)⟩

variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} (A : Prepared.Atlas D)

private lemma innerHandlePlot (z : Handle k q) (hz : ‖z.1.val‖ < 1-D.r) :
    matchesAt (handlePlots k q) (charts A.S) P.block z := by
  have hn : z ∉ range wall := by
    rintro ⟨p,rfl⟩
    change ‖p.1.val‖ < 1-D.r at hz
    linarith [p.1.property,D.pos]
  apply A.added z _ hn
  intro h
  obtain ⟨w,hw⟩ := D.zone_sub h
  rcases splitAngle w with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · obtain ⟨p,_,hp⟩ := (P.meet _ _).mp ((D.old x).symm.trans hw)
    exact hn ⟨p,hp⟩
  · rw [← P.right.injective ((D.block y).symm.trans hw),(rightNorm D.small y).1] at hz
    linarith [(abs_lt.mp y.2.property.1.1).1]

private lemma centerChartExtension (hi : handleEmbType)
    (c : ModelData.ModelChart (d+1) .halfSpace P.Z) (hc : c ∈ A.S.smoothStructure.val)
    (hx : P.block (origin k q) ∈ c.source) :
    ∃ b : V k × V q → ModelData.Euclidean (d+1), DifferentiableAt ℝ b 0 ∧
      ∀ᶠ p in 𝓝 (origin k q), b (handleVal p) = (c (P.block p)).val := by
  have emb : IsEmbedding (@handleVal k q) := hi
  refine handlePlotGerm (i := handleVal) emb.continuous emb.injective
    (fun p => (c (P.block p)).val) (origin k q) ?_
  have ho : IsOpen {z : Handle k q | ‖z.1.val‖ < 1-D.r} :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const
  have h0 : ‖(origin k q).1.val‖ < 1-D.r := by
    rw [show (origin k q).1.val = 0 from rfl,norm_zero]
    exact sub_pos.mpr D.small
  filter_upwards [ho.eventually_mem h0,
    (P.right.continuous.tendsto _).eventually (c.open_source.eventually_mem hx)] with z hz he
  rintro n s g x rfl hg
  exact ((innerHandlePlot A _ hz n s g x rfl).mp hg).2 c hc he

private lemma handleLift (s : DeterminantRay A.S (P.block (origin k q))) :
    ∃ r, RaysContinuous A.S P.block r ∧ r (origin k q) = s := by
  let H := P.block ∘ (@shrinkHandle k q)
  have ch : Continuous H := P.right.continuous.comp (by unfold shrinkHandle shrinkDisk; fun_prop)
  have h0 (y : Handle k q) : shrinkHandle (0,y) = origin k q := by
    simp [shrinkHandle,shrinkDisk,origin]
  have h1 (y : Handle k q) : shrinkHandle (1,y) = y := by
    simp [shrinkHandle,shrinkDisk]
  have fix (t : unitInterval) : shrinkHandle (t,origin k q) = origin k q := by
    simp [shrinkHandle,shrinkDisk,origin]
  obtain ⟨r,cr,hr⟩ := liftRays (S := A.S) P.block H ch
    (fun _ => ⟨P.block (origin k q),s⟩) continuous_const
    (fun y => congrArg P.block (h0 y)) (fun y => congrArg P.block (h1 y))
  exact ⟨r,cr,eq_of_heq (Sigma.mk.inj
    (hr (origin k q) (fun t => congrArg P.block (fix t)))).2⟩

/-- A constant path gives the intrinsic frame at the center. For this first
application the initial lift can start with either of the two rays. -/
private lemma centerFrame (tr : transferReadType.{u,0}) (hi : handleEmbType)
    (hu : handleUniqueType) :
    ∃ R, IsParamFrame A.S handleVal P.block (origin k q) R := by
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists A.S
  obtain ⟨c,hc,hx⟩ := A.S.smoothStructure.property.1.1 (P.block (origin k q))
  obtain ⟨r,hr,_⟩ := handleLift A (coordinateRayEquiv K c hc ⟨_,hx⟩ true)
  have dim : Module.finrank ℝ (V k × V q) = d+1 := by simp [Module.finrank_prod,a.dim]
  obtain ⟨R,hR,_⟩ := tr (S := A.S) (i := @handleVal k q) (j := P.block)
    hi P.right hu dim (along_of_lift hr) (fun _ => origin k q) continuous_const rfl rfl
    (fun _ => A.added _ (centerOutside D) noWallCenter)
    (fun _ => True) (fun _ _ _ _ => trivial)
  exact ⟨R,hR⟩

private theorem orientedHandle (tr : transferReadType.{u,0}) (hi : handleEmbType)
    (hu : handleUniqueType) (h : HandleRay d k q) :
    ∃ r, RaysContinuous A.S P.block r ∧ AtCenter A h r := by
  obtain ⟨R,hR⟩ := centerFrame A tr hi hu
  obtain ⟨r,hr,e⟩ := handleLift A (Module.Ray.map (determinantMap (d+1) R) h)
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists A.S
  obtain ⟨c,hc,hx⟩ := A.S.smoothStructure.property.1.1 (P.block (origin k q))
  obtain ⟨b,hb,he⟩ := centerChartExtension A hi c hc hx
  let E := K.equiv c hc _ hx
  have hE := K.isCoordinates c hc _ hx
  have eq : E.symm.toLinearMap.comp (fderiv ℝ b 0).toLinearMap = R.toLinearMap := by
    apply LinearMap.ext
    intro z
    change E.symm (fderiv ℝ b (handleVal (origin k q)) z) = R z
    rw [← hR c hc hx E hE b hb he z,LinearEquiv.symm_apply_apply]
  have good := positive_frame (d := d) (U := V k × V q)
    (W := TangentData.TangentSpace A.S (P.block (origin k q))) R
    (E.symm.toLinearMap.comp (fderiv ℝ b 0).toLinearMap) h (r (origin k q))
  have win := good e eq
  exact ⟨r,hr,c,hc,hx,E,hE,b,hb,he,win⟩

end HandleStart

namespace SignedBand
attribute [local instance] Radial.sphereCompact Radial.ballCompact
variable {r : ℝ} {U : Set (Wall k q)}

/-- The radius is extended *past* one on the cylinder side. -/
private def vector (p : Band U r) : V k × V q :=
  ((1 + p.2.val) • p.1.val.1.val,p.1.val.2.val)

private lemma radius_pos (hr : r < 1) (p : Band U r) : 0 < 1 + p.2.val := by
  linarith [p.2.property.1]

private lemma radius (hr : r < 1) (p : Band U r) :
    ‖(vector p).1‖ = 1 + p.2.val := by
  simp [vector,norm_smul,p.1.val.1.property,abs_of_pos (radius_pos hr p)]

private lemma vector_inj (hr : r < 1) : Function.Injective (vector (U := U) (r := r)) := by
  intro p z h
  have er := congrArg (fun a : V k × V q => ‖a.1‖) h
  change ‖(vector p).1‖ = ‖(vector z).1‖ at er
  rw [radius hr,radius hr] at er
  have et : p.2.val = z.2.val := add_left_cancel er
  refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext
    (congrArg Prod.snd h)))) (Subtype.ext et)
  have e : (1 + p.2.val) • p.1.val.1.val = (1 + z.2.val) • z.1.val.1.val :=
    congrArg Prod.fst h
  rw [← et] at e
  exact smul_right_injective _ (radius_pos hr p).ne' e

private lemma bandTest (hr : r < 1) {n} {s : Set (ModelData.Euclidean n)}
    {g : s → Band U r} {x : s} (h : ambient vector s g x) : bandPlots U r s g x := by
  have hv : Good x (fun y => ((vector (g y)).1,(vector (g y)).2)) := h
  obtain ⟨h₁,h₂⟩ := goodPair.mp hv
  have hn : (vector (g x)).1 ≠ 0 := norm_pos_iff.mp ((radius hr _).symm ▸ radius_pos hr _)
  have unit (z : Band U r) : Radial.normalizeV (vector z).1 = z.1.val.1.val := by
    rw [Radial.normalizeV,radius hr]
    exact inv_smul_smul₀ (radius_pos hr z).ne' _
  change Good x (fun y => ((g y).1.val.1.val,(g y).1.val.2.val,(g y).2.val))
  rw [goodPair,goodPair]
  refine ⟨by simpa only [unit] using h₁.normalized hn,h₂,?_⟩
  simpa only [radius hr,sub_add_eq_sub_sub,sub_self,zero_sub,neg_neg] using (h₁.norm hn).oneSub.neg

variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} (A : Prepared.Atlas D)

private lemma bandGerm
    (p : Band (inside k q (D.s/2)) D.r)
    (e : ModelData.ModelChart (d+1) .halfSpace P.Z) (he : e ∈ A.S.smoothStructure.val)
    (hp : D.band p ∈ e.source) :
    ∃ F : V k × V q → ModelData.Euclidean (d+1), DifferentiableAt ℝ F (vector p) ∧
      ∀ᶠ z in 𝓝 p, F (vector z) = (e (D.band z)).val := by
  let := (insideOpen (k := k) (q := q) (D.s/2)).locallyCompactSpace
  let := (isOpen_Ioo (a := -D.r) (b := D.r)).locallyCompactSpace
  refine handlePlotGerm (i := vector) (by unfold vector; fun_prop) (vector_inj D.small)
    (fun z => (e (D.band z)).val) p ?_
  filter_upwards [(D.bandOpen.continuous.tendsto _).eventually
    (e.open_source.eventually_mem hp)] with z hz
  rintro n s g x rfl hg
  exact ((A.bandPlot _ n s g x rfl).mp (bandTest D.small hg)).2 e he hz

private lemma fromDisk {U : Set (Wall k q)} {r : ℝ} (hr : r < 1)
    (p : U × Half r) :
    vector (p.1,minus p.2) = handleVal (diskBand hr p) := by
  apply Prod.ext _ rfl
  change (1 + -p.2.val) • p.1.val.1.val = (1-p.2.val) • p.1.val.1.val
  rw [sub_eq_add_neg]

private lemma fromCylinder {U : Set (Wall k q)} {r : ℝ} (hr : r < 1)
    (c : ModelData.ModelChart d L.kind L.X) (b : ModelData.Euclidean d → V k × V q)
    (p : U × Half r) (hp : b (c (a.a p.1.val)).val = (p.1.val.1.val,p.1.val.2.val)) :
    radialContinue b ((cylinderBand a hr p).2.val,(c (cylinderBand a hr p).1).val) =
      vector (p.1,plus p.2) := by
  change ((2 - (1 - p.2.val)) • (b (c (a.a p.1.val)).val).1,
    (b (c (a.a p.1.val)).val).2) = ((1 + p.2.val) • p.1.val.1.val,p.1.val.2.val)
  rw [hp,show (2 : ℝ) - (1 - p.2.val) = 1 + p.2.val by ring]

/-- One differentiable extension in the signed radial chart, tested by both
parametrizations. All points with zero transverse coordinate lie in this band. -/
private lemma bandExtension (p : Wall k q) (hp : p.2.val = 0)
    (c : ModelData.ModelChart d L.kind L.X) (b : ModelData.Euclidean d → V k × V q)
    (inv : ∀ᶠ z in 𝓝 p, b (c (a.a z)).val = (z.1.val,z.2.val))
    (e : ModelData.ModelChart (d+1) .halfSpace P.Z) (he : e ∈ A.S.smoothStructure.val)
    (hy : P.block (wall p) ∈ e.source) :
    ∃ F : V k × V q → ModelData.Euclidean (d+1),
      DifferentiableAt ℝ F (handleVal (wall p)) ∧
      (∀ᶠ y in 𝓝 (wall p), F (handleVal y) = (e (P.block y)).val) ∧
      ∀ᶠ z in 𝓝 (topFoot a p),
        F (radialContinue b (z.2.val,(c z.1).val)) = (e (P.old z)).val := by
  let U := inside k q (D.s/2)
  have ho : IsOpen U := insideOpen _
  have hu : U ⊆ {z | ‖z.2.val‖ < 1} := insideSub (half_pos D.spos)
  have hpu : p ∈ U := by
    change ‖p.2.val‖ < 1 - D.s/2
    rw [hp,norm_zero]
    linarith [D.smaller,D.small]
  let q₀ : U × Half D.r := (⟨p,hpu⟩,⟨0,le_rfl,D.pos⟩)
  let z₀ : Band U D.r := (q₀.1,minus q₀.2)
  have base := bandBase a D.small q₀ rfl
  have top : cylinderBand a D.small q₀ = topFoot a p := base.1
  have disk : diskBand D.small q₀ = wall p := base.2
  have mid : D.band z₀ = P.block (wall p) := (D.minusEq q₀).trans (congrArg _ disk)
  have mid' : vector z₀ = handleVal (wall p) :=
    (fromDisk D.small q₀).trans (congrArg _ disk)
  obtain ⟨F,hF,eq⟩ := bandGerm A z₀ e he (mid.symm ▸ hy)
  rw [mid'] at hF
  refine ⟨F,hF,?_,?_⟩
  · rw [← disk,← (diskBandOpen D.small ho).map_nhds_eq q₀,eventually_map]
    have ct : Continuous (fun y : U × Half D.r => (y.1,minus y.2)) :=
      continuous_fst.prodMk (minusClosed.continuous.comp continuous_snd)
    filter_upwards [(ct.tendsto q₀).eventually eq] with y h
    exact (congrArg F (fromDisk D.small y).symm).trans
      (h.trans (congrArg (fun z => (e z).val) (D.minusEq y)))
  · rw [← top,← (cylinderBandOpen a D.small ho hu).map_nhds_eq q₀,eventually_map]
    have ct : Continuous (fun y : U × Half D.r => (y.1,plus y.2)) :=
      continuous_fst.prodMk (plusClosed.continuous.comp continuous_snd)
    have same : z₀ = (q₀.1,plus q₀.2) := Prod.ext rfl (Subtype.ext (neg_zero : -(0:ℝ) = 0))
    rw [same] at eq
    have cp : Continuous (fun y : U × Half D.r => y.1.val) :=
      continuous_subtype_val.comp continuous_fst
    filter_upwards [(ct.tendsto q₀).eventually eq,(cp.tendsto q₀).eventually inv] with y h hv
    exact (congrArg F (fromCylinder (a := a) D.small c b y hv)).trans
      (h.trans (congrArg (fun z => (e z).val) (D.plusEq y)))

end SignedBand

section Comparison

private lemma radialDiff {b : ModelData.Euclidean d → V k × V q}
    {x : ModelData.Euclidean d} (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (radialContinue b) (1,x) := by
  have h := hb.hasFDerivAt.comp ((1 : ℝ),x) (hasFDerivAt_snd (𝕜 := ℝ))
  have ht := (hasFDerivAt_const (𝕜 := ℝ) (2 : ℝ) ((1 : ℝ),x)).sub (hasFDerivAt_fst (𝕜 := ℝ))
  exact ((ht.smul h.fst).prodMk h.snd).differentiableAt

/-- The two chart expressions agree on vectors tangent to the attaching
face. The time vector goes to the negative of the outward radius. -/
private lemma seamLinear {U : Type u} [AddCommGroup U] [Module ℝ U]
    (E : U ≃ₗ[ℝ] ModelData.Euclidean d) (b : ModelData.Euclidean d → V k × V q)
    (x : ModelData.Euclidean d) (p : Wall k q) (hb : DifferentiableAt ℝ b x)
    (hp : b x = handleVal (wall p))
    (F : V k × V q → ModelData.Euclidean (d+1))
    (hF : DifferentiableAt ℝ F (handleVal (wall p)))
    (B : Clock d ≃ₗ[ℝ] ModelData.Euclidean (d+1))
    (C : (V k × V q) ≃ₗ[ℝ] ModelData.Euclidean (d+1))
    (left : ∀ z, B z = fderiv ℝ (F ∘ radialContinue b) (1,x) z)
    (right : ∀ z, C z = fderiv ℝ F (handleVal (wall p)) z) :
    B.toLinearMap.comp (lateral E) =
      C.toLinearMap.comp ((fderiv ℝ b x).toLinearMap.comp E.toLinearMap) ∧
    B (1,0) = -C (p.1.val,0) := by
  have base : radialContinue b (1,x) = handleVal (wall p) := by
    simp [radialContinue,hp,show (2:ℝ)-1=1 by norm_num]
  have hf : DifferentiableAt ℝ F (radialContinue b (1,x)) := base.symm ▸ hF
  have h (t : ℝ) (v : ModelData.Euclidean d) :
      B (t,v) = C ((-t) • (p.1.val,(0 : V q)) + fderiv ℝ b x v) := by
    rw [left,right,fderiv_comp _ hf (radialDiff hb),ContinuousLinearMap.comp_apply,
      radialContinue_derivative hb,base,hp]
    rfl
  constructor
  · apply LinearMap.ext
    intro v
    change B (0,E v) = C (fderiv ℝ b x (E v))
    simpa only [neg_zero,zero_smul,zero_add] using h 0 (E v)
  · simpa only [map_zero,add_zero,neg_one_smul,map_neg] using h 1 0

private lemma seamRay {U : Type u} [AddCommGroup U] [Module ℝ U]
    (J : U →ₗ[ℝ] V k × V q) (n : V k × V q)
    (E : U ≃ₗ[ℝ] ModelData.Euclidean d)
    (B : Clock d ≃ₗ[ℝ] ModelData.Euclidean (d+1))
    (C : (V k × V q) ≃ₗ[ℝ] ModelData.Euclidean (d+1))
    (t : Module.Ray ℝ (⋀[ℝ]^(d+1) (Clock d))) (s : Module.Ray ℝ (⋀[ℝ]^d U))
    (h : HandleRay d k q)
    (rev : ∀ η, IsPositive s η → IsPositive (-h) (normalWedge J n η))
    (time : ∀ η, IsPositive s η → IsPositive t (normalWedge (lateral E) (1,0) η))
    (hor : B.toLinearMap.comp (lateral E) = C.toLinearMap.comp J)
    (ver : B (1,0) = -C n) :
    Module.Ray.map (determinantMap (d+1) B) t =
      Module.Ray.map (determinantMap (d+1) C) h := by
  apply radialSign J C n s h _ rev
  intro η hη
  have ht := (positive_map_iff (determinantMap (d+1) B) t _).mpr (time η hη)
  rw [normalWedge_map,hor,ver] at ht
  exact ht

private theorem compareTransport {U V W Z : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z] (n : ℕ) (B : U ≃ₗ[ℝ] W) (C : V ≃ₗ[ℝ] W)
    (K : W ≃ₗ[ℝ] Z) (t : Module.Ray ℝ (⋀[ℝ]^n U)) (h : Module.Ray ℝ (⋀[ℝ]^n V))
    (he : Module.Ray.map (determinantMap n (B.trans K)) t =
          Module.Ray.map (determinantMap n (C.trans K)) h) :
    Module.Ray.map (determinantMap n B) t = Module.Ray.map (determinantMap n C) h := by
  rw [determinantMap_trans,determinantMap_trans,rayMap_trans,rayMap_trans] at he
  exact (Module.Ray.map (determinantMap n K)).injective he

private lemma rayCompareAt {X : Type u} [TopologicalSpace X]
    {S : Manifold (d+1) .halfSpace X} {x y : X} (ex : x = y)
    (K : FiberCoordinates S) (c : ModelData.ModelChart (d+1) .halfSpace X)
    (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source) (hy : y ∈ c.source)
    (B : Clock d ≃ₗ[ℝ] TangentSpace S x)
    (C : (V k × V q) ≃ₗ[ℝ] TangentSpace S y)
    (t : Module.Ray ℝ (⋀[ℝ]^(d+1) (Clock d))) (h : HandleRay d k q)
    (he : Module.Ray.map (determinantMap (d+1) (B.trans (K.equiv c hc x hx))) t =
      Module.Ray.map (determinantMap (d+1) (C.trans (K.equiv c hc y hy))) h) :
    HEq (readFrame S x B t)
      (Module.Ray.map (determinantMap (V := V k × V q)
        (W := TangentData.TangentSpace S y) (d+1) C) h) := by
  subst y
  have comp := compareTransport (U := Clock d) (V := V k × V q)
    (W := TangentData.TangentSpace S x) (Z := ModelData.Euclidean (d+1))
    (d+1) B C (K.equiv c hc x hx) t h
  have eq := comp he
  exact heq_of_eq eq

end Comparison

section Axis
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} (A : Prepared.Atlas D)

/-- Evaluate the cylinder frame in the same chart as the handle frame. -/
private lemma clockMatrix (p : Wall k q)
    (c : ModelData.ModelChart d L.kind L.X) (hx : a.a p ∈ c.source)
    (b : ModelData.Euclidean d → V k × V q)
    (hb : DifferentiableAt ℝ b (c (a.a p)).val)
    (hp : b (c (a.a p)).val = handleVal (wall p))
    (B : Clock d ≃ₗ[ℝ] TangentSpace A.S (P.old (topFoot a p)))
    (hB : IsParamFrame A.S (clockVal c) (oldChart P c) (1,⟨a.a p,hx⟩) B)
    (K : FiberCoordinates A.S)
    (e : ModelData.ModelChart (d+1) .halfSpace P.Z) (he : e ∈ A.S.smoothStructure.val)
    (hx' : P.old (topFoot a p) ∈ e.source)
    (F : V k × V q → ModelData.Euclidean (d+1))
    (hF : DifferentiableAt ℝ F (handleVal (wall p)))
    (eq : ∀ᶠ z in 𝓝 (topFoot a p),
        F (radialContinue b (z.2.val,(c z.1).val)) = (e (P.old z)).val) :
    ∀ z, (B.trans (K.equiv e he _ hx')) z =
      fderiv ℝ (F ∘ radialContinue b) (1,(c (a.a p)).val) z := by
  have base : radialContinue b (1,(c (a.a p)).val) = handleVal (wall p) := by
    simp [radialContinue,hp,show (2:ℝ)-1=1 by norm_num]
  have df : DifferentiableAt ℝ F (radialContinue b (1,(c (a.a p)).val)) := base.symm ▸ hF
  have ct : Continuous (fun z : unitInterval × c.source => (z.2.val,z.1)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have ev := (ct.tendsto (1,⟨a.a p,hx⟩)).eventually eq
  exact hB e he hx' (K.equiv e he _ hx') (K.isCoordinates e he _ hx') (F ∘ radialContinue b)
    (df.comp _ (radialDiff hb)) ev

private theorem axisComparison (clock : clockEndFrameType.{u}) (disk : handleEndFrameType.{u})
    (hs : IsSmooth L.smooth A.S P.bottom) (o : Orientation L.smooth) (h : HandleRay d k q)
    (rev : Reversing a o h) {l : ∀ x, DeterminantRay A.S (P.old x)}
    {r : ∀ y, DeterminantRay A.S (P.block y)}
    (hl : Along A.S P.old l) (hr : Along A.S P.block r)
    (low : BottomRays A o l) (mid : AtCenter A h r)
    (p : Wall k q) (hp : p.2.val = 0) :
    HEq (l (topFoot a p)) (r (wall p)) := by
  obtain ⟨c,hc,hx,E,hE,b,hb,inv,sign⟩ := rev p
  obtain ⟨B,hB,t,ht,time⟩ := clock (A := A) hl low hs p hp c hc hx E hE
  obtain ⟨C,hC,hCr⟩ := disk (A := A) hr mid (wall p) hp
  have meet : P.old (topFoot a p) = P.block (wall p) := (P.meet _ _).mpr ⟨p,rfl,rfl⟩
  obtain ⟨e,he,hy⟩ := A.S.smoothStructure.property.1.1 (P.block (wall p))
  have hx' : P.old (topFoot a p) ∈ e.source := meet.symm ▸ hy
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists A.S
  obtain ⟨F,hF,right,left⟩ := SignedBand.bandExtension A p hp c b inv e he hy
  have bp : b (c (a.a p)).val = handleVal (wall p) := inv.self_of_nhds
  let B' := B.trans (K.equiv e he _ hx')
  let C' := C.trans (K.equiv e he _ hy)
  have mb := clockMatrix A p c hx b hb bp B hB K e he hx' F hF left
  have mc := hC e he hy (K.equiv e he _ hy) (K.isCoordinates e he _ hy) F hF right
  have deriv := seamLinear (U := TangentData.TangentSpace L.smooth (a.a p)) E b
    (c (a.a p)).val p hb bp F hF B' C'
  obtain ⟨hor,ver⟩ := deriv mb mc
  have cmp := seamRay (U := TangentData.TangentSpace L.smooth (a.a p))
    ((fderiv ℝ b (c (a.a p)).val).toLinearMap.comp E.toLinearMap) (p.1.val,0) E B' C' t
    (o.val (a.a p)) h
  have eq := cmp sign time hor ver
  have compare := rayCompareAt (S := A.S) (d := d) (k := k) (q := q) meet K e he hx' hy B C t h
  have endEq := compare eq
  exact (heq_of_eq ht).trans (endEq.trans (heq_of_eq hCr.symm))

end Axis

/-- Conditional assembly for TOP02-6.1. The general transport statement
is used for a constant path in the handle, whose parameter space is small. -/
theorem orientTrace_conditional :
    clockEndFrameType.{u} → handleEndFrameType.{u} → transferReadType.{u,0} →
    handleEmbType → handleUniqueType → orientTraceType.{u} := by
  intro clock disk tr hi hu d k q L a P D A M F G sep cov C T hf hb hz o h rev
  obtain ⟨l,hl,low⟩ := cylinderLift A F hf o
  obtain ⟨r,hr,mid⟩ := orientedHandle A tr hi hu h
  have hs : IsSmooth L.smooth A.S P.bottom := by
    rw [← hf]
    exact DGlue.faceSmooth F
  refine fromSideRays A F G sep cov T hf hb hz o h hl hr low mid ?_
  intro x
  exact axisComparison A clock disk hs o h rev (along_of_lift hl) (along_of_lift hr)
    low mid (x,(origin k q).2) rfl

end JointTopology.Surgery.TraceCharts

universe v8_closure_092c96a38e13ad79_u0
theorem _root_.«JointTopology».«Surgery».«TraceCharts».«orientTrace» : _root_.«JointTopology».«Surgery».«TraceCharts».«orientTraceType».{v8_closure_092c96a38e13ad79_u0} :=
  @_root_.«JointTopology».«Surgery».«TraceCharts».«orientTrace_conditional».{v8_closure_092c96a38e13ad79_u0} (@_root_.«JointTopology».«Surgery».«TraceCharts».«clockEndFrame».{v8_closure_092c96a38e13ad79_u0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«handleEndFrame».{v8_closure_092c96a38e13ad79_u0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«transferRead».{v8_closure_092c96a38e13ad79_u0, 0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«handleEmb») (@_root_.«JointTopology».«Surgery».«TraceCharts».«handleUnique»)
