import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryProductModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryTopCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryTraceEmbedding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryTraceTangents
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Mathlib.Topology.LocalAtTarget

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.TOP05.BordismSpec Set Filter
namespace IndexGeometry.TOP08.SurgeryProductModel
open Surgery Surgery.Normal NormalSpec NormalMapSpec PDSpec

abbrev ProductModel : Model.ProductModelType := @Model.ProductModel

variable {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
  (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r) (E : Extension R A)

def label : C(Surgery.Trace A,X) where
  toFun := Quot.lift (Sum.elim (fun y => R.rep.f y.1) E.g)
    (by rintro _ _ ⟨u,rfl,rfl⟩; exact (E.agrees u).symm)
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨R.rep.f.continuous.comp continuous_fst,E.g.continuous⟩)

theorem glued {W : Type} [TopologicalSpace W] (e : Surgery.Trace A ≃ₜ W) :
    Glued R A E (((label R A E).comp ⟨e.symm,e.symm.continuous⟩).comp ⟨e,e.continuous⟩) := by
  constructor
  · intro x t
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
    rfl
  · intro h
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
    rfl

theorem ProductModel.bottomNormal {G : Germs A} {P : Presentation A G}
    (S : Model.ProductModel R A E P) (x : R.rep.M)
    (b : R.ξ.bundle.Fiber (R.rep.f x)) (a : Coord R.rep.b.extra) (c : Coord S.m) :
    let w := S.e (incoming A x)
    ∃ b' : R.ξ.bundle.Fiber (S.g w), HEq b' b ∧
      S.F w (0,b',Fin.append a c) = (0,Fin.append
        ((R.rep.b.iso x).symm (NormalMapSpec.block R.ξ _ _ (b,a))).val c) := by
  obtain ⟨L,h⟩ := S.cylinderFrame x 0
  obtain ⟨b',hb',he⟩ := h 0 0 b a c
  refine ⟨b',hb',?_⟩
  rw [show ((0:ℝ),(0:GEO12.Tangent R.rep.M x)) = 0 from rfl,map_zero,map_zero,zero_add] at he
  exact he


open SurgeryTopCollar (oldSide)

namespace Frames
set_option maxHeartbeats 1200000
variable {a m k : ℕ}

def append (a m : ℕ) : (Coord a × Coord m) ≃ₗ[ℝ] Coord (a+m) :=
  LinearEquiv.ofBijective NormalBundles.join ⟨NormalBundles.join_inj,by
    intro x
    refine ⟨(x ∘ Fin.castAdd m, x ∘ Fin.natAdd a),?_⟩
    change Fin.append _ _ = x
    funext i
    cases i using Fin.addCases <;> simp⟩

theorem append_apply (x : Coord a) (y : Coord m) :
    append a m (x,y) = Fin.append x y := rfl

@[simp] theorem split_append (x : Coord a) (y : Coord m) :
    (append a m).symm (Fin.append x y) = (x,y) :=
  (append a m).symm_apply_apply (x,y)

theorem split_exists (u : Coord (a+m)) : ∃ x : Coord a, ∃ y : Coord m, Fin.append x y = u := by
  obtain ⟨⟨x,y⟩,h⟩ := (append a m).surjective u
  exact ⟨x,y,h⟩

def pack (a m : ℕ) : (Ambient a × Coord m) ≃ₗ[ℝ] Ambient (a+m) :=
  (LinearEquiv.prodAssoc ℝ _ _ _).trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr (append a m))

theorem pack_apply (u : Ambient a) (v : Coord m) :
    pack a m (u,v) = (u.1, Fin.append u.2 v) := rfl

variable {T : Type} [AddCommGroup T] [Module ℝ T]

def fiberCast (B : NormalSpec.Oriented X) {x y : X} (h : x = y) :
    B.bundle.Fiber x ≃ₗ[ℝ] B.bundle.Fiber y := by
  subst y
  exact LinearEquiv.refl ℝ _

theorem cast_heq (B : NormalSpec.Oriented X) {x y : X} (h : x = y)
    (v : B.bundle.Fiber x) : HEq (fiberCast B h v) v := by
  subst y
  exact HEq.rfl

abbrev Stage (m : ℕ) (x : X) (T : Type) [AddCommGroup T] [Module ℝ T] :=
  (T × R.ξ.bundle.Fiber x × Coord (R.rep.b.extra+m)) ≃ₗ[ℝ] Ambient (R.rep.b.ambient+m)

/-- Separate the original normal stage from the added trivial factor. -/
def unpack (m : ℕ) (x : X) :
    (T × R.ξ.bundle.Fiber x × Coord (R.rep.b.extra+m)) ≃ₗ[ℝ]
      (T × (stabilized R.ξ R.rep.b.extra).Fiber x) × Coord m :=
  let N := LinearEquiv.refl ℝ (R.ξ.bundle.Fiber x)
  let C := (N.prodCongr (append R.rep.b.extra m).symm).trans
    ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
      ((NormalMapSpec.block R.ξ _ x).prodCongr (LinearEquiv.refl ℝ (Coord m))))
  ((LinearEquiv.refl ℝ T).prodCongr C).trans (LinearEquiv.prodAssoc ℝ _ _ _).symm

theorem unpack_apply (x : X) (v : T) (b : R.ξ.bundle.Fiber x)
    (a : Coord R.rep.b.extra) (c : Coord m) :
    unpack R m x (v,b,Fin.append a c) = ((v,NormalMapSpec.block R.ξ _ x (b,a)),c) := by
  change ((v,NormalMapSpec.block R.ξ _ x (b,((append _ _).symm (Fin.append a c)).1)),
    ((append _ _).symm (Fin.append a c)).2) = _
  rw [split_append]

def retarget {x y : X} (h : x = y) (f : Stage R m y T) : Stage R m x T :=
  ((LinearEquiv.refl ℝ T).prodCongr
    ((fiberCast R.ξ h).prodCongr (LinearEquiv.refl ℝ _))).trans f

theorem retarget_apply {x y : X} (h : x = y) (f : Stage R m y T) (v : T)
    (b : R.ξ.bundle.Fiber y) (a : Coord (R.rep.b.extra+m)) :
    retarget R h f (v,fiberCast R.ξ h.symm b,a) = f (v,b,a) := by
  subst y
  rfl

abbrev TimeTangent (x : R.rep.M) := ℝ × GEO12.Tangent R.rep.M x

theorem old_stage (m : ℕ) (x : R.rep.M) (L : TimeTangent R x ≃ₗ[ℝ] T) :
    ∃ f : Stage R m (R.rep.f x) T,
      ∀ t v b (a : Coord R.rep.b.extra) (c : Coord m),
        f (L (t,v),b,Fin.append a c) =
          (t,Fin.append (derivative R.rep.M R.rep.b.emb x v +
            ((R.rep.b.iso x).symm (NormalMapSpec.block R.ξ _ _ (b,a))).val) c) := by
  haveI : CompactSpace R.rep.M := R.rep.compact
  obtain ⟨D,hD⟩ := ((NormalBundles.ambient R.rep.M).2 _ _ R.rep.b.regular).2 x
  let C := ((LinearEquiv.refl ℝ (GEO12.Tangent R.rep.M x)).prodCongr
    (R.rep.b.iso x).symm).trans D
  let B := (L.symm.prodCongr (LinearEquiv.refl ℝ _)).trans
    ((LinearEquiv.prodAssoc ℝ _ _ _).trans ((LinearEquiv.refl ℝ ℝ).prodCongr C))
  refine ⟨(unpack R m (R.rep.f x)).trans
    ((B.prodCongr (LinearEquiv.refl ℝ _)).trans (pack _ _)),?_⟩
  intro t v b a c
  simp only [LinearEquiv.trans_apply, unpack_apply, LinearEquiv.prodCongr_apply,
    B, LinearEquiv.symm_apply_apply,LinearEquiv.refl_apply,LinearEquiv.prodAssoc_apply,
    C,hD,pack_apply]
  rfl

theorem new_stage (k : ℕ) (h : Handle p r) (L : Directions p r ≃ₗ[ℝ] T) :
    ∃ f : Stage R (E.pad+k) (E.g h) T,
      ∀ v b (a : Coord R.rep.b.extra) (c : Coord E.pad) (d : Coord k),
        let y := E.frame h (v,NormalMapSpec.block R.ξ _ _ (b,a),c)
        f (L v,b,Fin.append a (Fin.append c d)) =
          (y.1.1,Fin.append y.1.2 (Fin.append y.2 d)) := by
  let B := (stabilized R.ξ R.rep.b.extra).Fiber (E.g h)
  let U := (L.symm.prodCongr (LinearEquiv.refl ℝ B)).prodCongr (append E.pad k).symm
  let V := (LinearEquiv.prodAssoc ℝ (Directions p r × B) (Coord E.pad) (Coord k)).symm
  let H := (LinearEquiv.prodAssoc ℝ (Directions p r) B (Coord E.pad)).trans (E.frame h)
  let O := (LinearEquiv.prodAssoc ℝ (Ambient R.rep.b.ambient) (Coord E.pad) (Coord k)).trans
    ((LinearEquiv.refl ℝ _).prodCongr (append E.pad k))
  refine ⟨(unpack R (E.pad+k) (E.g h)).trans (U.trans (V.trans
    ((H.prodCongr (LinearEquiv.refl ℝ _)).trans (O.trans (pack _ _))))),?_⟩
  intro v b a c d
  simp only [LinearEquiv.trans_apply, unpack_apply, U, LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.refl_apply,split_append]
  rfl

variable {W : Type} [TopologicalSpace W] (e : Surgery.Trace A ≃ₜ W)

theorem glue_sections (C : W → Type)
    (f : ∀ z : R.rep.M × unitInterval, C (e (cylinder A z)))
    (g : ∀ h : Handle p r, C (e (Surgery.block A h)))
    (agree : ∀ u : Foot p r, HEq (f (A.a u,1)) (g (wall u))) :
    ∃ s : ∀ w, C w, (∀ z, s (e (cylinder A z)) = f z) ∧
      ∀ h, s (e (Surgery.block A h)) = g h := by
  let l : ∀ z : (R.rep.M × unitInterval) ⊕ Handle p r,
      C (e (Quot.mk _ z)) := fun z => by
    cases z with
    | inl x => exact f x
    | inr y => exact g y
  let t : ∀ x : Surgery.Trace A, C (e x) := fun x =>
    Quot.hrecOn (motive := fun z => C (e z)) x l
      (by rintro _ _ ⟨u,rfl,rfl⟩; exact agree u)
  have lift (w : W) : ∃ v : C w, ∀ z, e z = w → HEq v (t z) := by
    obtain ⟨x,rfl⟩ := e.surjective w
    refine ⟨t x,fun z hz => ?_⟩
    rw [e.injective hz]
  choose s hs using lift
  exact ⟨s,fun z => eq_of_heq (hs _ (cylinder A z) rfl),
    fun h => eq_of_heq (hs _ (Surgery.block A h) rfl)⟩

variable (D : W → Submodule ℝ (Ambient (R.rep.b.ambient + (E.pad+k)))) (g : W → X)

abbrev Family (w : W) := Stage R (E.pad+k) (g w) (D w)

theorem ext_heq {w w' : W} (h : w = w') (f : Family R A E D g w)
    (f' : Family R A E D g w')
    (test : ∀ (t : D w) (t' : D w'), t.val = t'.val →
      ∀ (b : R.ξ.bundle.Fiber (g w)) (b' : R.ξ.bundle.Fiber (g w')), HEq b b' →
        ∀ a, f (t,b,a) = f' (t',b',a)) : HEq f f' := by
  subst w'
  apply heq_of_eq
  apply LinearEquiv.ext
  rintro ⟨t,b,a⟩
  exact test t t rfl b b HEq.rfl a

def OnCylinder (x : R.rep.M) {w : W} (L : TimeTangent R x ≃ₗ[ℝ] D w)
    (f : Family R A E D g w) : Prop :=
  ∀ t v (b : R.ξ.bundle.Fiber (R.rep.f x)) (b' : R.ξ.bundle.Fiber (g w)), HEq b' b →
    ∀ (a : Coord R.rep.b.extra) (c : Coord (E.pad+k)),
    f (L (t,v),b',Fin.append a c) =
      (t,Fin.append (derivative R.rep.M R.rep.b.emb x v +
        ((R.rep.b.iso x).symm (NormalMapSpec.block R.ξ _ _ (b,a))).val) c)

def OnHandle (h : Handle p r) {w : W} (L : Directions p r ≃ₗ[ℝ] D w)
    (f : Family R A E D g w) : Prop :=
  ∀ v (b : R.ξ.bundle.Fiber (E.g h)) (b' : R.ξ.bundle.Fiber (g w)), HEq b' b →
    ∀ (a : Coord R.rep.b.extra) (c : Coord E.pad) (d : Coord k),
    let y := E.frame h (v,NormalMapSpec.block R.ξ _ _ (b,a),c)
    f (L v,b',Fin.append a (Fin.append c d)) =
      (y.1.1,Fin.append y.1.2 (Fin.append y.2 d))

theorem cylinder_lift (x : R.rep.M) {w : W} (eq : g w = R.rep.f x)
    (L : TimeTangent R x ≃ₗ[ℝ] D w) :
    ∃ f : Family R A E D g w, OnCylinder R A E D g x L f := by
  obtain ⟨f,hf⟩ := old_stage R (E.pad+k) x L
  refine ⟨retarget R eq f,?_⟩
  intro t v b b' hb a c
  rw [eq_of_heq (hb.trans (cast_heq R.ξ eq.symm b).symm),retarget_apply,hf]

theorem handle_lift (h : Handle p r) {w : W} (eq : g w = E.g h)
    (L : Directions p r ≃ₗ[ℝ] D w) :
    ∃ f : Family R A E D g w, OnHandle R A E D g h L f := by
  obtain ⟨f,hf⟩ := new_stage R A E k h L
  refine ⟨retarget R eq f,?_⟩
  intro v b b' hb a c d
  rw [eq_of_heq (hb.trans (cast_heq R.ξ eq.symm b).symm),retarget_apply,hf]

theorem block_heq {x y : X} (eq : x = y) {b : R.ξ.bundle.Fiber x}
    {b' : R.ξ.bundle.Fiber y} (hb : HEq b b') (a : Coord R.rep.b.extra) :
    HEq (NormalMapSpec.block R.ξ _ x (b,a)) (NormalMapSpec.block R.ξ _ y (b',a)) := by
  subst y
  rw [eq_of_heq hb]

theorem wall_agreement (u : Foot p r) {w w' : W} (hw : w = w') (eq : g w = R.rep.f (A.a u))
    {L : TimeTangent R (A.a u) ≃ₗ[ℝ] D w} {J : Directions p r ≃ₗ[ℝ] D w'}
    (compat : ∀ t v, (L (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v)).val =
      (J (wallVector u t v)).val)
    {f : Family R A E D g w} {f' : Family R A E D g w'}
    (hf : OnCylinder R A E D g (A.a u) L f)
    (hf' : OnHandle R A E D g (wall u) J f') : HEq f f' := by
  apply ext_heq R A E D g hw
  intro t t' et b b' hb a
  obtain ⟨⟨s,v⟩,rfl⟩ := L.surjective t
  obtain ⟨z,rfl⟩ := (A.rank (u.1,u.2.val) u.2.property).2 v
  have hJ : J (wallVector u s z) = t' := Subtype.ext ((compat s z).symm.trans et)
  obtain ⟨a,c,rfl⟩ := split_exists a
  obtain ⟨c,d,rfl⟩ := split_exists c
  let b₀ := fiberCast R.ξ eq b
  let b₁ := fiberCast R.ξ (E.agrees u).symm b₀
  have e₀ : HEq b₀ b := cast_heq R.ξ eq b
  have e₁ : HEq b₁ b₀ := cast_heq R.ξ (E.agrees u).symm b₀
  obtain ⟨v,hv,he⟩ := E.restricts u s z (NormalMapSpec.block R.ξ _ _ (b₀,a)) c
  have ev := eq_of_heq (hv.trans (block_heq R (E.agrees u) e₁ a).symm)
  subst v
  rw [← hJ,hf s (differential (M := R.rep.M) A.a (u.1,u.2.val) z) b₀ b e₀.symm,hf' _ b₁ b' (e₁.trans (e₀.trans hb)).symm]
  simp only [he]

/-- The stable comparison obtained from the two tangent identifications.
The only compatibility required of them is the raw wall differential. -/
theorem glue_frames
    (hc : ∀ x s, g (e (cylinder A (x,s))) = R.rep.f x)
    (hh : ∀ h, g (e (Surgery.block A h)) = E.g h)
    (L : ∀ z : R.rep.M × unitInterval, TimeTangent R z.1 ≃ₗ[ℝ] D (e (cylinder A z)))
    (J : ∀ h, Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h)))
    (compat : ∀ u : Foot p r, ∀ t v,
      (L (A.a u,1) (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v)).val =
        (J (wall u) (wallVector u t v)).val) :
    ∃ F : ∀ w, Family R A E D g w,
      (∀ z, OnCylinder R A E D g z.1 (L z) (F (e (cylinder A z)))) ∧
      ∀ h, OnHandle R A E D g h (J h) (F (e (Surgery.block A h))) := by
  choose f hf using fun z : R.rep.M × unitInterval =>
    cylinder_lift R A E D g z.1 (hc z.1 z.2) (L z)
  choose f' hf' using fun h => handle_lift R A E D g h (hh h) (J h)
  obtain ⟨F,hc',hh'⟩ := glue_sections R A e (Family R A E D g) f f'
    (fun u => wall_agreement R A E D g u (congrArg e (Quot.sound ⟨u,rfl,rfl⟩))
      (hc _ _) (compat u) (hf (A.a u,1)) (hf' (wall u)))
  exact ⟨F,fun z => (hc' z).symm ▸ hf z,fun h => (hh' h).symm ▸ hf' h⟩


theorem normal_formula {w : W} {x : R.rep.M}
    {L : TimeTangent R x ≃ₗ[ℝ] D w} {f : Family R A E D g w}
    (hf : OnCylinder R A E D g x L f)
    (b : R.ξ.bundle.Fiber (R.rep.f x)) (b' : R.ξ.bundle.Fiber (g w)) (hb : HEq b' b)
    (a : Coord R.rep.b.extra) (c : Coord (E.pad+k)) :
    f (0,b',Fin.append a c) = (0,Fin.append
      ((R.rep.b.iso x).symm (NormalMapSpec.block R.ξ _ _ (b,a))).val c) := by
  have h := hf 0 0 b b' hb a c
  rw [show ((0:ℝ),(0:GEO12.Tangent R.rep.M x)) = 0 from rfl,map_zero,map_zero,zero_add] at h
  exact h

def Standard {w : W} (x : R.rep.M) (L : TimeTangent R x ≃ₗ[ℝ] D w) : Prop :=
  ∀ t v, (L (t,v)).val = (t,Fin.append (derivative R.rep.M R.rep.b.emb x v)
    (0 : Coord (E.pad+k)))

theorem cylinder_aligned {w : W} {x : R.rep.M} (eq : g w = R.rep.f x)
    {L : TimeTangent R x ≃ₗ[ℝ] D w} {f : Family R A E D g w}
    (hf : OnCylinder R A E D g x L f) (hl : Standard R A E D x L) :
    Model.Aligned (D w) f := by
  constructor
  · intro t
    obtain ⟨⟨s,v⟩,rfl⟩ := L.surjective t
    have hz := cast_heq R.ξ eq (0 : R.ξ.bundle.Fiber (g w))
    rw [map_zero] at hz
    have h := hf s v 0 0 hz.symm 0 0
    have z0 : Fin.append (0 : Coord R.rep.b.extra) (0 : Coord (E.pad+k)) = 0 :=
      (append R.rep.b.extra (E.pad+k)).map_zero
    rw [z0,show ((0:R.ξ.bundle.Fiber (R.rep.f x)), (0:Coord R.rep.b.extra)) = 0 from rfl,
      map_zero,map_zero,Submodule.coe_zero,add_zero] at h
    exact h.trans (hl s v).symm
  · intro b a t ht
    obtain ⟨⟨s,v⟩,hv⟩ := L.surjective ⟨t,ht⟩
    have et : t = (s,Fin.append (derivative R.rep.M R.rep.b.emb x v)
        (0 : Coord (E.pad+k))) := (congrArg Subtype.val hv).symm.trans (hl s v)
    obtain ⟨a,c,rfl⟩ := split_exists a
    rw [normal_formula R A E D g hf _ b (cast_heq R.ξ eq b).symm,et,dot,
      NormalBundles.pairing_append]
    have hn := ((R.rep.b.iso x).symm
      (NormalMapSpec.block R.ξ _ _ (fiberCast R.ξ eq b,a))).property
    rw [hn _ ⟨v,rfl⟩]
    simp [JointTopology.Bundles.Frames.pairing]


/-- A vertical tube avoiding the entire attaching patch is saturated for
the quotient relation, including at time one. -/
def tube (U : Set R.rep.M) (hu : ∀ u, A.a u ∉ U) : Set (Surgery.Trace A) :=
  Quot.lift (Sum.elim (fun z => z.1 ∈ U) (fun _ => False))
    (by rintro _ _ ⟨u,rfl,rfl⟩; exact propext (iff_false_intro (hu u)))

theorem open_tube (U : Set R.rep.M) (hu : ∀ u, A.a u ∉ U) (ho : IsOpen U) :
    IsOpen (tube R A U hu) := by
  apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  exact ⟨ho.preimage continuous_fst,isOpen_empty⟩

theorem tube_eq (U : Set R.rep.M) (hu : ∀ u, A.a u ∉ U) :
    tube R A U hu = cylinder A '' {z | z.1 ∈ U} := by
  ext z
  constructor
  · induction z using Quot.inductionOn with
    | h a =>
      cases a with
      | inl x => exact fun hx => ⟨x,hx,rfl⟩
      | inr h => exact False.elim
  · rintro ⟨x,hx,rfl⟩
    exact hx

theorem side_iff (x : R.rep.M) (s : unitInterval) :
    cylinder A (x,s) ∈ oldSide A ↔ x ∈ bd R.rep.M := by
  have hu : ∀ u, A.a u ∉ bd R.rep.M := by
    intro u
    have h := A.inside (mem_range_self u)
    rw [← R.rep.M.model.compl_boundary] at h
    exact h
  rw [oldSide,← tube_eq R A (bd R.rep.M) hu]
  rfl

theorem stationary {S : Set (Ambient (R.rep.b.ambient+(E.pad+k)))}
    (i : Surgery.Trace A ≃ₜ S)
    (T : S → Submodule ℝ (Ambient (R.rep.b.ambient+(E.pad+k))))
    (l : S → X)
    (F : ∀ w, Family R A E T l w)
    (L : ∀ z : R.rep.M × unitInterval, TimeTangent R z.1 ≃ₗ[ℝ] T (i (cylinder A z)))
    (hc : ∀ x s, l (i (cylinder A (x,s))) = R.rep.f x)
    (hf : ∀ z, OnCylinder R A E T l z.1 (L z) (F (i (cylinder A z))))
    (U : Set R.rep.M) (ho : IsOpen U) (hs : bd R.rep.M ⊆ U) (hu : ∀ u, A.a u ∉ U)
    (prod : ∀ x ∈ U, ∀ s : unitInterval,
      (i (cylinder A (x,s))).val = (s.val,Fin.append (R.rep.b.emb x) (0 : Coord (E.pad+k))) ∧
      Standard R A E T x (L (x,s))) :
    ∃ V : Set S, IsOpen V ∧ i '' oldSide A ⊆ V ∧
    ∀ w ∈ V, Model.Aligned (T w) (F w) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ V,
        q.val = (t,w.val.2) ∧ (w ∈ i '' oldSide A ↔ q ∈ i '' oldSide A) ∧ l q = l w ∧
        ∀ (v : R.ξ.bundle.Fiber (l w)) (a : Coord (R.rep.b.extra+(E.pad+k))),
          ∃ b : R.ξ.bundle.Fiber (l q), HEq b v ∧
            F q (0,b,a) = F w (0,v,a) ∧ (F w (0,v,a)).1 = 0 := by
  refine ⟨i '' tube R A U hu,i.isOpenMap _ (open_tube R A U hu ho),?_,?_⟩
  · rw [tube_eq]
    exact image_mono (image_mono (fun _ hx => hs hx))
  · rw [tube_eq]
    rintro _ ⟨_,⟨⟨x,s⟩,hx,rfl⟩,rfl⟩
    refine ⟨cylinder_aligned R A E T l (hc x s) (hf (x,s)) (prod x hx s).2,?_⟩
    intro t ht
    let y : unitInterval := ⟨t,ht⟩
    have eq := (hc x y).trans (hc x s).symm
    refine ⟨i (cylinder A (x,y)),⟨_,⟨(x,y),hx,rfl⟩,rfl⟩,?_,?_,eq,?_⟩
    · rw [(prod x hx y).1,(prod x hx s).1]
    · rw [i.injective.mem_set_image,i.injective.mem_set_image,side_iff R A,side_iff R A]
    · intro v a
      obtain ⟨a,c,rfl⟩ := split_exists a
      have hv := cast_heq R.ξ (hc x s) v
      have hy := cast_heq R.ξ eq.symm v
      refine ⟨_,hy,?_⟩
      rw [normal_formula R A E T l (hf (x,y)) _ _ (hy.trans hv.symm),
        normal_formula R A E T l (hf (x,s)) _ _ hv.symm]
      exact ⟨rfl,rfl⟩

section Continuity
open TOP05 Bundle

theorem zero_cont {Z : Type} [TopologicalSpace Z] (B : PlaneBundle ℝ Z) :
    Continuous (fun z => B.point z 0) := by
  apply Transport.local_rank B.rank
  intro n
  apply (Transport.level_cont B n id (fun _ => 0)).mpr
  simp only [map_zero]
  exact Bundle.Trivialization.continuous_zeroSection ℝ

theorem handle_tangent_cont :
    Continuous (fun y : Handle p r × Directions p r =>
      E.frame y.1 (y.2,0,0)) := by
  let B := (stabilized R.ξ R.rep.b.extra).pullback E.g
  have h := E.varies.comp (continuous_snd.prodMk
    (((zero_cont B).comp continuous_fst).prodMk (continuous_const (y := (0 : Coord E.pad)))))
  exact h

variable {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]

/-- Closed pasting on a subspace of a product. In particular this applies
to the total space of the actual tangent planes. -/
theorem continuous_legs [T2Space W] (S : Set (W × V)) (f : S → Z)
    (hc : Continuous (f ∘ S.restrictPreimage (Prod.map (e ∘ cylinder A) id)))
    (hh : Continuous (f ∘ S.restrictPreimage (Prod.map (e ∘ Surgery.block A) id))) :
    Continuous f := by
  have hd (q : ℕ) : CompactSpace (Surgery.D q) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using!
      isCompact_closedBall (0 : DiskSpace (q+1)) 1
  haveI : CompactSpace R.rep.M := R.rep.compact
  haveI : CompactSpace (Surgery.D p) := hd p
  haveI : CompactSpace (Surgery.D r) := hd r
  let l := Prod.map (e ∘ cylinder A) (id : V → V)
  let j := Prod.map (e ∘ Surgery.block A) (id : V → V)
  have cl : Continuous (e ∘ cylinder A) :=
    e.continuous.comp (continuous_quot_mk.comp continuous_inl)
  have cj : Continuous (e ∘ Surgery.block A) :=
    e.continuous.comp (continuous_quot_mk.comp continuous_inr)
  have hl : IsClosedMap (S.restrictPreimage l) :=
    (cl.isProperMap.prodMap isProperMap_id).isClosedMap.restrictPreimage S
  have hj : IsClosedMap (S.restrictPreimage j) :=
    (cj.isProperMap.prodMap isProperMap_id).isClosedMap.restrictPreimage S
  apply continuous_iff_isClosed.mpr
  intro K hK
  have cover (y : S) : y ∈ range (S.restrictPreimage l) ∪ range (S.restrictPreimage j) := by
    obtain ⟨⟨w,v⟩,hy⟩ := y
    obtain ⟨x,rfl⟩ := e.surjective w
    induction x using Quot.inductionOn with
    | h a =>
      cases a with
      | inl x => exact Or.inl ⟨⟨(x,v),hy⟩,rfl⟩
      | inr x => exact Or.inr ⟨⟨(x,v),hy⟩,rfl⟩
  have h := (hl _ (hK.preimage hc)).union (hj _ (hK.preimage hh))
  convert h using 1
  ext y
  constructor
  · intro hy
    rcases cover y with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact Or.inl ⟨a,hy,rfl⟩
    · exact Or.inr ⟨a,hy,rfl⟩
  · rintro (⟨a,h,rfl⟩|⟨a,h,rfl⟩) <;> exact h


theorem cylinder_tangent {w : W} {x : R.rep.M} (eq : g w = R.rep.f x)
    {L : TimeTangent R x ≃ₗ[ℝ] D w} {f : Family R A E D g w}
    (hf : OnCylinder R A E D g x L f) (u : D w) :
    f (u,0) = pack _ (E.pad+k) (((L.symm u).1,
      derivative R.rep.M R.rep.b.emb x (L.symm u).2),0) := by
  obtain ⟨⟨s,v⟩,rfl⟩ := L.surjective u
  rw [LinearEquiv.symm_apply_apply]
  have hz := cast_heq R.ξ eq (0 : R.ξ.bundle.Fiber (g w))
  rw [map_zero] at hz
  have h := hf s v 0 0 hz.symm 0 0
  have z0 : Fin.append (0 : Coord R.rep.b.extra) (0 : Coord (E.pad+k)) = 0 :=
    (append R.rep.b.extra (E.pad+k)).map_zero
  rw [z0,show ((0:R.ξ.bundle.Fiber (R.rep.f x)), (0:Coord R.rep.b.extra)) = 0 from rfl,
    map_zero,map_zero,Submodule.coe_zero,add_zero] at h
  exact h

theorem handle_tangent {w : W} {h : Handle p r} (eq : g w = E.g h)
    {J : Directions p r ≃ₗ[ℝ] D w} {f : Family R A E D g w}
    (hf : OnHandle R A E D g h J f) (u : D w) :
    let z := E.frame h (J.symm u,0,0)
    f (u,0) = pack _ (E.pad+k) (z.1,append E.pad k (z.2,0)) := by
  have hz := cast_heq R.ξ eq (0 : R.ξ.bundle.Fiber (g w))
  rw [map_zero] at hz
  have he := hf (J.symm u) 0 0 hz.symm 0 0 0
  have z0 (d j : ℕ) : Fin.append (0 : Coord d) (0 : Coord j) = 0 :=
    (append d j).map_zero
  rw [LinearEquiv.apply_symm_apply,z0,z0,show ((0:R.ξ.bundle.Fiber (E.g h)),
    (0:Coord R.rep.b.extra)) = 0 from rfl,map_zero] at he
  exact he

abbrev Tangents {d : ℕ} (T : W → Submodule ℝ (Ambient d)) :=
  {q : W × Ambient d | q.2 ∈ T q.1}

theorem forward [T2Space W]
    (F : ∀ w, Family R A E D g w)
    (L : ∀ z : R.rep.M × unitInterval, TimeTangent R z.1 ≃ₗ[ℝ] D (e (cylinder A z)))
    (J : ∀ h, Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h)))
    (hc : ∀ x s, g (e (cylinder A (x,s))) = R.rep.f x)
    (hh : ∀ h, g (e (Surgery.block A h)) = E.g h)
    (hf : ∀ z, OnCylinder R A E D g z.1 (L z) (F (e (cylinder A z))))
    (hj : ∀ h, OnHandle R A E D g h (J h) (F (e (Surgery.block A h))))
    (cl : Continuous fun a : (Prod.map (e ∘ cylinder A) id ⁻¹' Tangents D) =>
      let v := (L a.val.1).symm ⟨a.val.2,a.property⟩
      (v.1,(⟨a.val.1.1,v.2⟩ : TangentBundle R.rep.M.model R.rep.M)))
    (cj : Continuous fun a : (Prod.map (e ∘ Surgery.block A) id ⁻¹' Tangents D) =>
      (J a.val.1).symm ⟨a.val.2,a.property⟩) :
    Continuous fun a : Tangents D => F a.val.1 (⟨a.val.2,a.property⟩,0) := by
  have cp := (pack R.rep.b.ambient (E.pad+k)).toLinearMap.continuous_of_finiteDimensional
  apply continuous_legs R A e (Tangents D)
  · have hd := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Coord R.rep.b.ambient)).continuous.snd.comp
      (R.rep.b.regular.1.continuous_tangentMap (by simp))
    apply (cp.comp ((cl.fst.prodMk (hd.comp cl.snd)).prodMk (continuous_const (y := 0)))).congr
    intro a
    exact (cylinder_tangent R A E D g (hc _ _) (hf a.val.1) ⟨a.val.2,a.property⟩).symm
  · have ht := (handle_tangent_cont R A E).comp
      ((continuous_fst.comp continuous_subtype_val).prodMk cj)
    have ca := (append E.pad k).toLinearMap.continuous_of_finiteDimensional
    apply (cp.comp (ht.fst.prodMk (ca.comp (ht.snd.prodMk (continuous_const (y := 0)))))).congr
    intro a
    exact (handle_tangent R A E D g (hh _) (hj a.val.1) ⟨a.val.2,a.property⟩).symm


open Module Matrix
/-- Read a varying linear operator from its values on a continuous moving
basis. There is no preferred global trivialization of the coefficients. -/
theorem continuous_in_basis {I K H : Type} [Fintype I]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : W → Basis I ℝ K) (P : W → K →ₗ[ℝ] H)
    (hb : ∀ i, Continuous fun w => B w i)
    (hp : ∀ i, Continuous fun w => P w (B w i)) :
    Continuous (fun y : W × K => P y.1 y.2) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro y
  let b := B y.1
  have hc (i : I) : Continuous (fun v => b.repr v i) :=
    (b.coord i).continuous_of_finiteDimensional
  have hm : Continuous fun w => b.toMatrix (B w) :=
    continuous_matrix fun i j => (hc i).comp (hb j)
  have hi : Continuous (fun w => (B w).toMatrix b) := by
    have eq (w : W) : (B w).toMatrix b = (b.toMatrix (B w))⁻¹ :=
      (Matrix.inv_eq_left_inv ((B w).toMatrix_mul_toMatrix_flip b)).symm
    simp_rw [eq]
    apply continuous_iff_continuousAt.mpr
    intro w
    have h : IsUnit (b.toMatrix (B w)).det := by
      have ht := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip (B w))
      rw [Matrix.det_mul, Matrix.det_one] at ht
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (ht.trans_ne one_ne_zero))
    exact (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt h.unit)).comp
      (f := fun x => b.toMatrix (B x)) (hm.continuousAt (x := w))
  have cv : Continuous fun z : W × K =>
      ((B z.1).toMatrix b) *ᵥ (fun i => b.repr z.2 i) :=
    (hi.comp continuous_fst).matrix_mulVec (continuous_pi fun i => (hc i).comp continuous_snd)
  have c := continuous_finsetSum Finset.univ (fun (i : I) _ =>
    ((continuous_apply i).comp cv).smul ((hp i).comp continuous_fst))
  apply Continuous.continuousAt (c.congr ?_)
  intro z
  change ∑ i, ((B z.1).toMatrix b *ᵥ b.repr z.2) i • P z.1 (B z.1 i) = _
  rw [Basis.toMatrix_mulVec_repr]
  simpa only [map_sum,map_smul] using congrArg (P z.1) ((B z.1).sum_repr z.2)

theorem local_basis (B : PlaneBundle ℝ W) (w : W) :
    ∃ (U : Set W) (_ : IsOpen U) (_ : w ∈ U) (d : ℕ)
      (b : ∀ y : U, Basis (Fin d) ℝ (B.Fiber y.val)),
      ∀ i, Continuous fun y : U => B.point y.val (b y i) := by
  let n := B.rank w
  let D := B.part n
  let x : Level B.rank n := ⟨w,rfl⟩
  let e := trivializationAt D.F D.E x
  let U : Set W := Subtype.val '' e.baseSet
  have hu : IsOpen U := by
    have ho : IsOpen {a : W | B.rank a = n} :=
      (isOpen_discrete ({n} : Set ℕ)).preimage B.rank.continuous
    exact ho.isOpenMap_subtype_val _ e.open_baseSet
  have hx : w ∈ U := ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _,rfl⟩
  have rank (y : U) : B.rank y.val = n := by
    obtain ⟨a,_,ha⟩ := y.property
    exact ha ▸ a.property
  let a : U → Level B.rank n := fun y => ⟨y.val,rank y⟩
  have ca : Continuous a := continuous_subtype_val.subtype_mk _
  have mem (y : U) : a y ∈ e.baseSet := by
    obtain ⟨z,hz,h⟩ := y.property
    exact (show z = a y from Subtype.ext h) ▸ hz
  let b := Module.finBasis ℝ D.F
  let l := fun y : U => (e.continuousLinearEquivAt ℝ (a y) (mem y)).symm.toLinearEquiv
  refine ⟨U,hu,hx,_,fun y => b.map ((l y).trans (Transport.atLevel B n (a y)).symm),?_⟩
  intro i
  apply (Transport.level_cont B n a (fun y =>
    (b.map ((l y).trans (Transport.atLevel B n (a y)).symm)) i)).mpr
  simp only [Basis.map_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  apply (e.continuousOn_symm_prodMk_left (v := b i) |>.comp_continuous ca mem).congr
  intro y
  exact e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ (mem y) _


variable {K H : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def LocallyFramed (T : W → Submodule ℝ H) : Prop :=
  ∀ x : W, ∃ (U : Set W) (_ : IsOpen U) (_ : x ∈ U) (d : ℕ)
    (b : ∀ y : U, Basis (Fin d) ℝ (T y.val)), ∀ i, Continuous fun y : U => (b y i).val

theorem continuous_splitting (T : W → Submodule ℝ H) (B : PlaneBundle ℝ W)
    (F : ∀ w, (T w × B.Fiber w) ≃ₗ[ℝ] K)
    (ht : LocallyFramed T)
    (hf : Continuous fun p : {q : W × H // q.2 ∈ T q.1} =>
      F p.val.1 (⟨p.val.2,p.property⟩,0))
    (hc : Continuous fun p : B.Total => F (B.proj p) (0,B.vector p)) :
    Continuous fun p : W × K => (((F p.1).symm p.2).1).val := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨U,hu,hpu,n,t,ct⟩ := ht p.1
  obtain ⟨V,hv,hpv,r,b,cb⟩ := local_basis B p.1
  let S := U ∩ V
  let u : S → U := fun y => ⟨y.val,y.property.1⟩
  let v : S → V := fun y => ⟨y.val,y.property.2⟩
  have cu : Continuous u := continuous_subtype_val.subtype_mk _
  have cv : Continuous v := continuous_subtype_val.subtype_mk _
  let P (y : S) : K →ₗ[ℝ] H := (T y.val).subtype.comp
    ((LinearMap.fst ℝ _ _).comp (F y.val).symm.toLinearMap)
  let a (y : S) := ((t (u y)).prod (b (v y))).map (F y.val)
  have ca (i) : Continuous (fun y : S => a y i) := by
    cases i with
    | inl j =>
      simp only [a,Basis.map_apply,Basis.prod_apply,Sum.elim_inl,Function.comp_apply,
        LinearMap.inl_apply]
      let z := fun y : S => (⟨(y.val,(t (u y) j).val),(t (u y) j).property⟩ :
        {q : W × H // q.2 ∈ T q.1})
      have cz : Continuous z :=
        (continuous_subtype_val.prodMk ((ct j).comp cu)).subtype_mk _
      exact hf.comp cz
    | inr j =>
      simp only [a,Basis.map_apply,Basis.prod_apply,Sum.elim_inr,Function.comp_apply,
        LinearMap.inr_apply]
      exact hc.comp ((cb j).comp cv)
  have cp (i) : Continuous (fun y : S => P y (a y i)) := by
    simp only [P,a,Basis.map_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,LinearMap.fst_apply,Submodule.subtype_apply]
    cases i with
    | inl j =>
      simp only [Basis.prod_apply_inl_fst]
      exact (ct j).comp cu
    | inr j =>
      simp only [Basis.prod_apply_inr_fst,Submodule.coe_zero]
      exact continuous_const
  have h := continuous_in_basis a P ca cp
  have ho : IsOpen (Prod.fst ⁻¹' S : Set (W × K)) := (hu.inter hv).preimage continuous_fst
  apply ContinuousOn.continuousAt _ (ho.mem_nhds (show p ∈ _ from ⟨hpu,hpv⟩))
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
    (fun y => y.property)).prodMk (continuous_snd.comp continuous_subtype_val))


theorem split_apply (a m : ℕ) (v : Coord (a+m)) :
    (append a m).symm v = (v ∘ Fin.castAdd m,v ∘ Fin.natAdd a) := by
  apply (append a m).injective
  rw [LinearEquiv.apply_symm_apply,append_apply]
  funext i
  cases i using Fin.addCases <;> simp

variable {d j l : ℕ} (B : NormalSpec.Oriented X)
  (T : W → Submodule ℝ (Ambient d)) (f : C(W,X))
  (F : ∀ w, (T w × B.bundle.Fiber (f w) × Coord j) ≃ₗ[ℝ] Ambient d)

def enlarge (l : ℕ) (w : W) :
    (T w × ((stabilized B (j+l)).pullback f).Fiber w) ≃ₗ[ℝ] (Ambient d × Coord l) :=
  let q := (NormalMapSpec.block B (j+l) (f w)).symm.trans
    (((LinearEquiv.refl ℝ _).prodCongr (append j l).symm).trans
      (LinearEquiv.prodAssoc ℝ _ _ _).symm)
  ((LinearEquiv.refl ℝ (T w)).prodCongr q).trans
    ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans ((F w).prodCongr (LinearEquiv.refl ℝ _)))

theorem enlarge_apply (l : ℕ) (w : W) (t : T w)
    (v : ((stabilized B (j+l)).pullback f).Fiber w) :
    let z := (NormalMapSpec.block B (j+l) (f w)).symm v
    enlarge B T f F l w (t,v) = (F w (t,z.1,z.2 ∘ Fin.castAdd l),z.2 ∘ Fin.natAdd j) := by
  let z := (NormalMapSpec.block B (j+l) (f w)).symm v
  change (F w (t,z.1,((append j l).symm z.2).1),((append j l).symm z.2).2) = _
  rw [split_apply]

theorem inverse_tangent (l : ℕ) (ht : LocallyFramed T)
    (hf : Continuous fun a : Tangents T => F a.val.1 (⟨a.val.2,a.property⟩,0))
    (hc : Continuous fun y : ((stabilized B (j+l)).pullback f).Total =>
      let V := (stabilized B (j+l)).pullback f
      let w := V.proj y
      let z := (NormalMapSpec.block B (j+l) (f w)).symm (V.vector y)
      (F w (0,z.1,z.2 ∘ Fin.castAdd l),z.2 ∘ Fin.natAdd j)) :
    Continuous fun a : W × Ambient d => (((F a.1).symm a.2).1).val := by
  let V := (stabilized B (j+l)).pullback f
  have hh : Continuous fun a : Tangents T =>
      enlarge B T f F l a.val.1 (⟨a.val.2,a.property⟩,0) := by
    apply (hf.prodMk (continuous_const (y := (0 : Coord l)))).congr
    intro a
    rw [enlarge_apply]
    erw [map_zero]
    rfl
  have hn : Continuous fun y : V.Total => enlarge B T f F l (V.proj y) (0,V.vector y) := by
    apply hc.congr
    intro y
    exact (enlarge_apply B T f F l _ 0 _).symm
  have hi := continuous_splitting T V (enlarge B T f F l) ht hh hn
  exact hi.comp (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := 0))))

end Continuity

namespace Coordinates
open TOP05 TOP05.PlaneBundle TOP05.Transport JointTopology Bundle Assembly
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
variable {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (r : C(Y,I)) (B : ∀ i, VBundle ℝ (Level r i)) (i : I)

def base (x : Level r i) : Base r B (B i).rank :=
  ⟨x.val,congrArg (fun k => (B k).rank) x.property⟩

def encode (p : (B i).Total) : (Assembly.core r B (B i).rank).TotalSpace :=
  ⟨base r B i p.1,coordinates (B i) _ rfl
    (VectorBundle.continuousLinearEquivAt ℝ (B i).F (B i).E p.1 p.2)⟩

theorem encode_chart (x : Level r i) (p : (B i).Total)
    (h : p.1 ∈ (chart (B i) x).baseSet) :
    (Assembly.core r B (B i).rank).localTriv ⟨i,⟨x,rfl⟩⟩ (encode r B i p) =
      (base r B i p.1,coordinates (B i) _ rfl ((chart (B i) x) p).2) := by
  let c := coordinates (B i) _ rfl
  let g := VectorBundle.continuousLinearEquivAt ℝ (B i).F (B i).E p.1
  have idx (a : Level r i) :
      (Assembly.core r B (B i).rank).indexAt (base r B i a) = ⟨i,⟨a,rfl⟩⟩ := by
    obtain ⟨a,ha⟩ := a
    subst i
    rfl
  rw [VectorBundleCore.localTriv_apply]
  refine Prod.ext rfl ?_
  change (Assembly.core r B (B i).rank).coordChange
    ((Assembly.core r B (B i).rank).indexAt (base r B i p.1))
    ⟨i,⟨x,rfl⟩⟩ (base r B i p.1) (c (g p.2)) = _
  rw [idx]
  change transition r B _ _ _ _ _ = _
  rw [same r B _ ⟨p.1,rfl⟩ ⟨x,rfl⟩ _ p.1.property]
  change c (((chart (B i) p.1).coordChangeL ℝ (chart (B i) x) p.1)
    (c.symm (c (g p.2)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
      ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,h⟩]
  change c ((chart (B i) x).continuousLinearEquivAt ℝ p.1 h (g.symm (g p.2))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Assembly preserves and detects continuity over each rank level. -/
theorem encode_iff (p : Z → (B i).Total) (hp : Continuous (fun z => (p z).1)) :
    Continuous (encode r B i ∘ p) ↔ Continuous p := by
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro z
  let x := (p z).1
  let a := chart (B i) x
  let b := (Assembly.core r B (B i).rank).localTriv ⟨i,⟨x,rfl⟩⟩
  let c := coordinates (B i) _ rfl
  have h : ∀ᶠ y in 𝓝 z, (p y).1 ∈ a.baseSet :=
    hp.continuousAt.eventually (a.open_baseSet.eventually_mem
      (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  have ha : p ⁻¹' a.source ∈ 𝓝 z := h.mono fun _ hy => a.mem_source.mpr hy
  have hb : (encode r B i ∘ p) ⁻¹' b.source ∈ 𝓝 z :=
    h.mono fun y hy => b.mem_source.mpr ⟨(p y).1.property,hy⟩
  rw [a.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ha,
    b.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hb]
  constructor
  · intro hc
    apply (hp.continuousAt.prodMk (c.symm.continuous.continuousAt.comp hc.snd)).congr
    filter_upwards [h] with y hy
    change ((p y).1,c.symm (b (encode r B i (p y))).2) = a (p y)
    rw [show b (encode r B i (p y)) = _ from encode_chart r B i x (p y) hy]
    exact Prod.ext (a.coe_fst (a.mem_source.mpr hy)).symm (c.symm_apply_apply _)
  · intro hc
    have cb : Continuous (fun y => base r B i (p y).1) :=
      (continuous_subtype_val.comp hp).subtype_mk _
    apply (cb.continuousAt.prodMk (c.continuous.continuousAt.comp hc.snd)).congr
    filter_upwards [h] with y hy
    exact (encode_chart r B i x (p y) hy).symm


variable (A : NormalSpec.Oriented X) (j : ℕ)

def index := A.bundle.rank.prodMk (PlaneBundle.trivial ℝ X j).rank
def pieces (i : ℕ × ℕ) :=
  let C := PlaneBundle.trivial ℝ X j
  (A.bundle.jointLeft C i).sum (A.bundle.jointRight C i)

def pairBase {n : ℕ} (x : Level A.bundle.rank n) : Level (index A j) (n,j) :=
  ⟨x.val,Prod.ext x.property rfl⟩

def pairPoint {n : ℕ} (x : Level A.bundle.rank n) (v : A.bundle.Fiber x.val) (w : Coord j) :
    (pieces A j (n,j)).Total := ⟨pairBase A j x,(atLevel A.bundle n x v,w)⟩

theorem pair_iff {n : ℕ} (x : Z → Level A.bundle.rank n) (hx : Continuous x)
    (v : ∀ z, A.bundle.Fiber (x z).val) (w : Z → Coord j) :
    Continuous (fun z => pairPoint A j (x z) (v z) (w z)) ↔
      Continuous (fun z => A.bundle.point (x z).val (v z)) ∧ Continuous w := by
  let C := PlaneBundle.trivial ℝ X j
  let U := Level (index A j) (n,j)
  let l : U → Level A.bundle.rank n := fun y => ⟨y.val,congrArg Prod.fst y.property⟩
  let r : U → Level C.rank j := fun y => ⟨y.val,rfl⟩
  let L := A.bundle.jointLeft C (n,j)
  let R := A.bundle.jointRight C (n,j)
  have hp : Continuous (fun z => pairBase A j (x z)) :=
    (continuous_subtype_val.comp hx).subtype_mk _
  have il := inducing_pullbackTotalSpaceEmbedding (A.bundle.part n).F (A.bundle.part n).E l
  have ir := inducing_pullbackTotalSpaceEmbedding (C.part j).F (C.part j).E r
  let E := Trivial.homeomorphProd (Level C.rank j) (Coord j)
  rw [(FiberBundle.Prod.isInducing_diag L.F L.E R.F R.E).continuous_iff,level_cont]
  constructor
  · intro h
    exact ⟨(il.continuous.comp h.fst).snd,(E.continuous.comp
      (ir.continuous.comp h.snd).snd).snd⟩
  · rintro ⟨hv,hw⟩
    apply Continuous.prodMk
    · exact il.continuous_iff.mpr (hp.prodMk hv)
    · apply ir.continuous_iff.mpr
      exact hp.prodMk (E.symm.continuous.comp
        (((continuous_subtype_val.comp hx).subtype_mk (fun _ => rfl)).prodMk hw))

theorem block_level {n : ℕ} (x : Z → Level A.bundle.rank n) (hx : Continuous x)
    (v : ∀ z, A.bundle.Fiber (x z).val) (w : Z → Coord j) :
    Continuous (fun z => (stabilized A j).point (x z).val
      (NormalMapSpec.block A j (x z).val (v z,w z))) ↔
      Continuous (fun z => A.bundle.point (x z).val (v z)) ∧ Continuous w := by
  have eq (y : Level A.bundle.rank n) (b : A.bundle.Fiber y.val) (a : Coord j) :
      (stabilized A j).point y.val (NormalMapSpec.block A j y.val (b,a)) =
        ⟨(pieces A j (n,j)).rank,
          encode (index A j) (pieces A j) (n,j) (pairPoint A j y b a)⟩ := by
    obtain ⟨y,h⟩ := y
    subst n
    rfl
  simp_rw [eq]
  let p := fun z => pairPoint A j (x z) (v z) (w z)
  have hp : Continuous fun z => (p z).1 := (continuous_subtype_val.comp hx).subtype_mk _
  have h := (Topology.IsEmbedding.sigmaMk
    («σ» := fun i => ((stabilized A j).part i).Total)
    (i := (pieces A j (n,j)).rank)).isInducing
  exact h.continuous_iff.symm.trans ((encode_iff (index A j) (pieces A j) (n,j) p hp).trans
    (pair_iff A j x hx v w))

theorem block_iff (x : Z → X) (hx : Continuous x)
    (v : ∀ z, A.bundle.Fiber (x z)) (w : Z → Coord j) :
    Continuous (fun z => (stabilized A j).point (x z)
      (NormalMapSpec.block A j (x z) (v z,w z))) ↔
      Continuous (fun z => A.bundle.point (x z) (v z)) ∧ Continuous w := by
  let r := A.bundle.rank.comp ⟨x,hx⟩
  have h (n : ℕ) := block_level A j (fun z : Level r n => ⟨x z.val,z.property⟩)
    ((hx.comp continuous_subtype_val).subtype_mk _) (fun z => v z.val) (w ∘ Subtype.val)
  constructor
  · intro c
    exact ⟨local_rank r _ fun n => ((h n).mp (c.comp continuous_subtype_val)).1,
      local_rank r _ fun n => ((h n).mp (c.comp continuous_subtype_val)).2⟩
  · rintro ⟨cv,cw⟩
    exact local_rank r _ fun n => (h n).mpr
      ⟨cv.comp continuous_subtype_val,cw.comp continuous_subtype_val⟩


theorem point_cast {x y : X} (h : x = y) (b : A.bundle.Fiber x) :
    A.bundle.point y (fiberCast A h b) = A.bundle.point x b := by
  subst y
  rfl

theorem decode (f : C(W,X)) (p : Z → ((stabilized A j).pullback f).Total) (cp : Continuous p) :
    let B := (stabilized A j).pullback f
    let x := fun z => f (B.proj (p z))
    let v := fun z => (NormalMapSpec.block A j (x z)).symm (B.vector (p z))
    Continuous (fun z => A.bundle.point (x z) (v z).1) ∧ Continuous (fun z => (v z).2) := by
  let B := (stabilized A j).pullback f
  have h := (proj_cont B).comp cp
  apply (block_iff A j _ (f.continuous.comp h) _ _).mp
  apply ((pull_cont (stabilized A j) f _ h (fun z => B.vector (p z))).mp ?_).congr
  · intro z
    exact congrArg ((stabilized A j).point _)
      ((NormalMapSpec.block A j _).apply_symm_apply _).symm
  · exact cp.congr fun z => (point_vector B (p z)).symm

end Coordinates

section Descent
open TOP05 TOP05.Transport Coordinates
variable {Z V : Type} [TopologicalSpace Z] [TopologicalSpace V]

theorem paste_over [T2Space W] (π : Z → W) (cp : Continuous π) (f : Z → V)
    (hc : ∀ (Y : Type) [TopologicalSpace Y] (x : Y → R.rep.M × unitInterval)
      (y : Y → Z), Continuous x → Continuous y →
      (∀ a, e (cylinder A (x a)) = π (y a)) → Continuous (f ∘ y))
    (hh : ∀ (Y : Type) [TopologicalSpace Y] (x : Y → Handle p r)
      (y : Y → Z), Continuous x → Continuous y →
      (∀ a, e (Surgery.block A (x a)) = π (y a)) → Continuous (f ∘ y)) :
    Continuous f := by
  let S : Set (W × Z) := {q | q.1 = π q.2}
  let l := fun z => (⟨(π z,z),rfl⟩ : S)
  have cl : Continuous l := (cp.prodMk continuous_id).subtype_mk _
  have h : Continuous fun q : S => f q.val.2 := by
    apply continuous_legs R A e S
    · exact hc ↥(Prod.map (e ∘ cylinder A) id ⁻¹' S) (fun a => a.val.1) (fun a => a.val.2)
        (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
        (fun a => a.property)
    · exact hh ↥(Prod.map (e ∘ Surgery.block A) id ⁻¹' S) (fun a => a.val.1) (fun a => a.val.2)
        (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
        (fun a => a.property)
  exact h.comp cl

theorem eval_normal (F : ∀ w, Family R A E D g w) {w w' : W}
    (h : w = w') (b : R.ξ.bundle.Fiber (g w')) (c : Coord (R.rep.b.extra+(E.pad+k))) :
    F w (0,fiberCast R.ξ (congrArg g h.symm) b,c) = F w' (0,b,c) := by
  subst w'
  rfl

theorem continuous_block (B : NormalSpec.Oriented X) (m : ℕ) (l : C(V,X))
    (x : Z → V) (cx : Continuous x) (y : Z → X) (eq : ∀ z, y z = l (x z))
    (b : ∀ z, B.bundle.Fiber (y z)) (cb : Continuous (fun z => B.bundle.point (y z) (b z)))
    (a : Z → Coord m) (ca : Continuous a) :
    Continuous fun z => ((stabilized B m).pullback l).point (x z)
      (NormalMapSpec.block B m _ (fiberCast B (eq z) (b z),a z)) := by
  apply (pull_cont _ _ _ cx _).mpr
  apply (block_iff B m _ (l.continuous.comp cx) _ _).mpr
  exact ⟨cb.congr (fun z => (point_cast B (eq z) (b z)).symm),ca⟩


set_option maxHeartbeats 2200000 in
theorem normal_cont [T2Space W]
    (F : ∀ w, Family R A E D g w)
    (hc : ∀ x s, g (e (cylinder A (x,s))) = R.rep.f x)
    (hh : ∀ h, g (e (Surgery.block A h)) = E.g h)
    (hf : ∀ z : R.rep.M × unitInterval,
      ∃ L : TimeTangent R z.1 ≃ₗ[ℝ] D (e (cylinder A z)),
        OnCylinder R A E D g z.1 L (F (e (cylinder A z))))
    (hj : ∀ h, ∃ J : Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h)),
      OnHandle R A E D g h J (F (e (Surgery.block A h))))
    (π : Z → W) (cp : Continuous π)
    (b : ∀ z, R.ξ.bundle.Fiber (g (π z)))
    (cb : Continuous fun z => R.ξ.bundle.point (g (π z)) (b z))
    (v : Z → Coord (R.rep.b.extra+(E.pad+k))) (cv : Continuous v) :
    Continuous fun z => F (π z) (0,b z,v z) := by
  let a := fun z => ((append R.rep.b.extra (E.pad+k)).symm (v z)).1
  let c := fun z => ((append R.rep.b.extra (E.pad+k)).symm (v z)).2
  have ev (z) : Fin.append (a z) (c z) = v z :=
    (append R.rep.b.extra (E.pad+k)).apply_symm_apply _
  have cs := ((append R.rep.b.extra (E.pad+k)).symm.toLinearMap.continuous_of_finiteDimensional).comp cv
  have ca : Continuous a := cs.fst
  have cc : Continuous c := cs.snd
  have packCont := (pack R.rep.b.ambient (E.pad+k)).toLinearMap.continuous_of_finiteDimensional
  apply paste_over R A e π cp
  · intro Y _ x y cx cy h
    have eq (z) : g (π (y z)) = R.rep.f (x z).1 :=
      (congrArg g (h z).symm).trans (hc _ _)
    have C := continuous_block R.ξ R.rep.b.extra R.rep.f (fun z => (x z).1)
      cx.fst _ eq (fun z => b (y z)) (cb.comp cy) _ (ca.comp cy)
    have N := R.rep.b.inverse.comp C
    apply (packCont.comp (((continuous_const (y := (0:ℝ))).prodMk N).prodMk (cc.comp cy))).congr
    intro z
    obtain ⟨L,hl⟩ := hf (x z)
    have he := (cast_heq R.ξ (congrArg g (h z).symm) (b (y z))).trans
      (cast_heq R.ξ (eq z) (b (y z))).symm
    change _ = F (π (y z)) (0,b (y z),v (y z))
    rw [← eval_normal R A E D g F (h z),← ev (y z),
      normal_formula R A E D g hl _ _ he]
    rfl
  · intro Y _ x y cx cy h
    have eq (z) : g (π (y z)) = E.g (x z) :=
      (congrArg g (h z).symm).trans (hh _)
    have C := continuous_block R.ξ R.rep.b.extra E.g x cx _ eq
      (fun z => b (y z)) (cb.comp cy) _ (ca.comp cy)
    let p₁ := fun z => ((append E.pad k).symm (c (y z))).1
    let p₂ := fun z => ((append E.pad k).symm (c (y z))).2
    have split (z) : Fin.append (p₁ z) (p₂ z) = c (y z) :=
      (append E.pad k).apply_symm_apply _
    have dc := (append E.pad k).symm.toLinearMap.continuous_of_finiteDimensional.comp (cc.comp cy)
    have N := E.varies.comp ((continuous_const (y := (0:Directions p r))).prodMk
      (C.prodMk dc.fst))
    have ac := (append E.pad k).toLinearMap.continuous_of_finiteDimensional
    apply (packCont.comp (N.fst.prodMk (ac.comp (N.snd.prodMk dc.snd)))).congr
    intro z
    obtain ⟨J,hJ⟩ := hj (x z)
    have he := (cast_heq R.ξ (congrArg g (h z).symm) (b (y z))).trans
      (cast_heq R.ξ (eq z) (b (y z))).symm
    have hh' := hJ 0 _ _ he (a (y z)) (p₁ z) (p₂ z)
    rw [map_zero,split,ev,eval_normal R A E D g F (h z)] at hh'
    exact hh'.symm

theorem columns [T2Space W] (l : ℕ) (g : C(W,X))
    (F : ∀ w, Family R A E D g w)
    (hc : ∀ x s, g (e (cylinder A (x,s))) = R.rep.f x)
    (hh : ∀ h, g (e (Surgery.block A h)) = E.g h)
    (hf : ∀ z : R.rep.M × unitInterval,
      ∃ L : TimeTangent R z.1 ≃ₗ[ℝ] D (e (cylinder A z)),
        OnCylinder R A E D g z.1 L (F (e (cylinder A z))))
    (hj : ∀ h, ∃ J : Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h)),
      OnHandle R A E D g h J (F (e (Surgery.block A h)))) :
    Continuous fun y : ((stabilized R.ξ ((R.rep.b.extra+(E.pad+k))+l)).pullback g).Total =>
      let j := R.rep.b.extra+(E.pad+k)
      let B := (stabilized R.ξ (j+l)).pullback g
      let w := B.proj y
      let v := (NormalMapSpec.block R.ξ (j+l) (g w)).symm (B.vector y)
      (F w (0,v.1,v.2 ∘ Fin.castAdd l),v.2 ∘ Fin.natAdd j) := by
  let j := R.rep.b.extra+(E.pad+k)
  let B := (stabilized R.ξ (j+l)).pullback g
  let v := fun y => (NormalMapSpec.block R.ξ (j+l) (g (B.proj y))).symm (B.vector y)
  have h := decode R.ξ (j+l) g id continuous_id
  have hv : Continuous (fun y => (v y).2) := h.2
  apply Continuous.prodMk
  · apply normal_cont R A E e D g F hc hh hf hj B.proj (proj_cont B)
      (fun y => (v y).1) h.1
    exact continuous_pi fun i => (continuous_apply _).comp hv
  · exact continuous_pi fun i => (continuous_apply _).comp hv

end Descent
end Frames

open Frames
open scoped Classical
set_option maxHeartbeats 2000000

namespace PatchFrames
open Module
variable {m d : ℕ}

theorem fixed {S : Set (Ambient d)} {x : Ambient d} {k : ℕ} {T : Submodule ℝ (Ambient d)}
    (hp : Patch S x m k T) (f : Ambient d → Ambient d) (hf : DifferentiableAt ℝ f x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → f y = y) :
    ∀ v ∈ T, fderiv ℝ f x v = v := by
  obtain ⟨_,g,U,O,hu,h0,_,_,rfl,hg,_,_,rfl,hs⟩ := hp
  have hd := ((hg.contDiffAt (hu.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hq : UniqueDiffWithinAt ℝ (Ici (0 : Coord m)) 0 := by
    apply uniqueDiffOn_convex (convex_Ici _) _ _ self_mem_Ici
    refine ⟨fun _ => 1,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hh : ∀ᶠ y : Coord m in 𝓝 (fun _ => 1), ∀ i, 0 < y i :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
        (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
    exact hh.mono fun y hy i => (hy i).le
  have eq : g =ᶠ[𝓝[Ici 0] 0] f ∘ g := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds h0),
      mem_nhdsWithin_of_mem_nhds (hd.continuousAt.eventually he)] with y hy hyu hyf
    apply Eq.symm
    apply hyf
    have h : g y ∈ S ∩ O := hs.symm ▸ (show g y ∈ g '' {v ∈ U | ∀ i : Fin m,
      i.val < k → 0 ≤ v i} from ⟨y,⟨hyu,fun i _ => hy i⟩,rfl⟩)
    exact h.1
  have e := hq.eq ((hf.hasFDerivAt.comp 0 hd).hasFDerivWithinAt.congr_of_eventuallyEq
    eq (eq.eq_of_nhdsWithin self_mem_Ici)) hd.hasFDerivWithinAt
  rintro _ ⟨v,rfl⟩
  exact DFunLike.congr_fun e v

theorem range_eq {S : Set (Ambient d)} {x : Ambient d} {k : ℕ} {T : Submodule ℝ (Ambient d)}
    (hp : Patch S x m k T) (g : Coord m → Ambient d) (h : Ambient d → Coord m)
    (hg : DifferentiableAt ℝ g (h x)) (hh : DifferentiableAt ℝ h x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → g (h y) = y) :
    T = LinearMap.range (fderiv ℝ g (h x)).toLinearMap ∧
    Function.Injective (fderiv ℝ g (h x)) := by
  have sub : T ≤ LinearMap.range (fderiv ℝ g (h x)).toLinearMap := by
    intro v hv
    have heq := fixed hp (g ∘ h) (hg.comp x hh) he v hv
    rw [fderiv_comp x hg hh] at heq
    exact ⟨fderiv ℝ h x v,heq⟩
  obtain ⟨_,a,_,_,_,_,_,_,_,_,_,hi,rfl,_⟩ := hp
  have rank := LinearMap.finrank_range_of_inj (f := (fderiv ℝ a 0).toLinearMap) hi
  let L := (fderiv ℝ g (h x)).toLinearMap
  have eq := Submodule.eq_of_le_of_finrank_le sub
    ((LinearMap.finrank_range_le L).trans rank.ge)
  refine ⟨eq,LinearMap.ker_eq_bot.mp ?_⟩
  apply Submodule.finrank_eq_zero.mp
  rw [eq] at rank
  have add := L.finrank_range_add_finrank_ker
  change finrank ℝ (LinearMap.range L) = _ at rank
  rw [rank] at add
  exact Nat.add_left_cancel (add.trans (Nat.add_zero _).symm)

theorem framed {S : Set (Ambient d)} {T : S → Submodule ℝ (Ambient d)} {k : S → ℕ}
    (hp : ∀ x, Patch S x.val m (k x) (T x)) : LocallyFramed T := by
  intro x
  obtain ⟨_,g,U,O,hu,h0,ho,hx,hg0,hg,hemb,hi,_,hs⟩ := hp x
  obtain ⟨h,hc,he⟩ := SurgeryTraceEmbedding.PatchFrames.inverse g (hg.contDiffAt (hu.mem_nhds h0)) hi
  obtain ⟨B,hb,hbo,hb0⟩ := mem_nhds_iff.mp he
  obtain ⟨V,hv,eq⟩ := hemb.isInducing.isOpen_iff.mp
    (hbo.preimage (continuous_subtype_val (p := fun z => z ∈ U)))
  have hv0 : g 0 ∈ V := show (⟨0,h0⟩ : U) ∈ U.domRestrict g ⁻¹' V by
    rw [eq]
    exact hb0
  have hc' := hc.eventually (by simp)
  obtain ⟨W,hw,hwo,hw0⟩ := mem_nhds_iff.mp hc'
  let A := O ∩ V ∩ W
  have ha : IsOpen A := (ho.inter hv).inter hwo
  have xa : x.val ∈ A := ⟨⟨hx,hg0 ▸ hv0⟩,hg0 ▸ hw0⟩
  have fix : ∀ y ∈ A, y ∈ S → h y ∈ U ∧ g (h y) = y := by
    intro y hy ys
    obtain ⟨z,⟨hz,_⟩,rfl⟩ := hs ▸ (show y ∈ S ∩ O from ⟨ys,hy.1.1⟩)
    have mem : (⟨z,hz⟩ : U) ∈ U.domRestrict g ⁻¹' V := hy.1.2
    rw [eq] at mem
    rw [show h (g z) = z from hb mem]
    exact ⟨hz,rfl⟩
  let D := (Subtype.val : S → Ambient d) ⁻¹' A
  have mem : ∀ y : D, h y.val.val ∈ U := fun y => (fix _ y.property y.val.property).1
  let L (y : D) := (fderiv ℝ g (h y.val.val)).toLinearMap
  have hr : ∀ y : D, T y.val = LinearMap.range (L y) ∧ Function.Injective (L y) := by
    intro y
    apply range_eq (hp y.val) g h
      ((hg.contDiffAt (hu.mem_nhds (mem y))).differentiableAt (by simp))
      ((show ContDiffAt ℝ 1 h y.val.val from hw y.property.2).differentiableAt one_ne_zero)
    filter_upwards [ha.mem_nhds y.property] with z hz hzs
    exact (fix z hz hzs).2
  let e (y : D) := (LinearEquiv.ofInjective (L y) (hr y).2).trans
    (LinearEquiv.ofEq _ _ (hr y).1.symm)
  refine ⟨D,ha.preimage continuous_subtype_val,xa,m,fun y =>
    (Pi.basisFun ℝ (Fin m)).map (e y),?_⟩
  intro i
  simp only [Basis.map_apply]
  have ch : Continuous (fun y : D => h y.val.val) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (show ContDiffAt ℝ 1 h y.val.val from hw y.property.2).continuousAt.comp (f := fun z : D => z.val.val)
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  exact ((hg.continuousOn_fderiv_of_isOpen hu (by simp)).comp_continuous ch mem).clm_apply
    (continuous_const (y := Pi.basisFun ℝ (Fin m) i))

variable {S : Set (Ambient d)} {k : S → ℕ}
  {T : S → Submodule ℝ (Ambient d)}

theorem translated (hp : ∀ x, Patch S x.val m (k x) (T x)) (x y : S)
    (b : Ambient d) (eq : x.val + b = y.val)
    (hm : ∀ᶠ z in 𝓝 x.val, z ∈ S → z + b ∈ S) : T x = T y := by
  obtain ⟨_,g,U,O,hu,h0,ho,hy,hg0,hg,hemb,hi,hr,hs⟩ := hp y
  obtain ⟨h,hc,he⟩ := SurgeryTraceEmbedding.PatchFrames.inverse g (hg.contDiffAt (hu.mem_nhds h0)) hi
  obtain ⟨B,hb,hbo,hb0⟩ := mem_nhds_iff.mp he
  obtain ⟨V,hv,hv'⟩ := hemb.isInducing.isOpen_iff.mp
    (hbo.preimage (continuous_subtype_val (p := fun z => z ∈ U)))
  have hv0 : g 0 ∈ V := show (⟨0,h0⟩ : U) ∈ U.domRestrict g ⁻¹' V by
    rw [hv']
    exact hb0
  let a (z : Ambient d) := z + b
  have ha : Continuous a := continuous_id.add continuous_const
  have ha0 : a x.val = g 0 := eq.trans hg0.symm
  have hh : h (a x.val) = 0 := ha0.symm ▸ he.self_of_nhds
  have dg := (hg.contDiffAt (hu.mem_nhds h0)).differentiableAt (by simp)
  have dg' : HasFDerivAt (fun v => g v - b) (fderiv ℝ g 0) 0 :=
    dg.hasFDerivAt.sub_const b
  have dh : DifferentiableAt ℝ (h ∘ a) x.val := by
    apply DifferentiableAt.comp
    · rw [ha0]
      exact hc.differentiableAt one_ne_zero
    · exact differentiableAt_id.add_const _
  have same : ∀ᶠ z in 𝓝 x.val, z ∈ S → g ((h ∘ a) z) - b = z := by
    have near : ∀ᶠ z in 𝓝 x.val, a z ∈ O ∩ V :=
      ha.continuousAt.preimage_mem_nhds ((ho.inter hv).mem_nhds
        ⟨show x.val + b ∈ O from eq.symm ▸ hy,ha0.symm ▸ hv0⟩)
    filter_upwards [hm,near] with z hz hzn hzs
    obtain ⟨v,⟨hvU,_⟩,hvz⟩ := hs ▸ (show a z ∈ S ∩ O from ⟨hz hzs,hzn.1⟩)
    have mem : (⟨v,hvU⟩ : U) ∈ U.domRestrict g ⁻¹' V :=
      show g v ∈ V from hvz.symm ▸ hzn.2
    rw [hv'] at mem
    rw [Function.comp_apply,← hvz,show h (g v) = v from hb mem,hvz]
    exact add_sub_cancel_right _ _
  have de : DifferentiableAt ℝ (fun v => g v - b) ((h ∘ a) x.val) := by
    rw [Function.comp_apply,hh]
    exact dg'.differentiableAt
  rw [(range_eq (hp x) _ _ de dh same).1,Function.comp_apply,hh,dg'.fderiv,hr]

end PatchFrames

namespace EndStrips
variable {d : ℕ} {S : Set (Ambient d)}
  (side : Set S)

def moves (w : S) (t : ℝ) : Prop :=
  ∃ q : S, q.val = (t,w.val.2) ∧ (w ∈ side ↔ q ∈ side)

def localProduct : Prop :=
  ∀ w : S, ∀ t : unitInterval, w.val.1 = t.val → t.val = 0 ∨ t.val = 1 →
    ∀ᶠ y : S × unitInterval in 𝓝 (w,t), moves side y.1 y.2.val

theorem uniform [CompactSpace S] (slab : ∀ w : S, w.val.1 ∈ Icc (0:ℝ) 1)
    (h : localProduct side) :
    ∃ a : ℝ, (0 < a ∧ a < 1/2) ∧ ∀ w : S, ∀ t ∈ Icc (0:ℝ) 1,
      (w.val.1 ≤ a ∧ t ≤ a) ∨ (1-a ≤ w.val.1 ∧ 1-a ≤ t) → moves side w t := by
  let G := {y : S × unitInterval | moves side y.1 y.2.val}
  let K := (interior G)ᶜ
  let f (y : S × unitInterval) :=
    min (y.1.val.1 + y.2.val) (2 - y.1.val.1 - y.2.val)
  have cf : Continuous f := by unfold f; fun_prop
  have pos : ∀ y ∈ K, 0 < f y := by
    rintro ⟨w,t⟩ hy
    obtain ⟨hw,hw'⟩ := slab w
    obtain ⟨ht,ht'⟩ := t.property
    change 0 < min (w.val.1 + t.val) (2 - w.val.1 - t.val)
    apply lt_min
    · by_contra! hn
      exact hy (mem_interior_iff_mem_nhds.mpr (h w t (by linarith) (.inl (by linarith))))
    · by_contra! hn
      exact hy (mem_interior_iff_mem_nhds.mpr (h w t (by linarith) (.inr (by linarith))))
  have bound : ∃ b : ℝ, 0 < b ∧ ∀ y ∈ K, b ≤ f y := by
    by_cases hn : K.Nonempty
    · have ck : IsCompact K := isOpen_interior.isClosed_compl.isCompact
      obtain ⟨x,hx,hmin⟩ := ck.exists_isMinOn hn cf.continuousOn
      exact ⟨f x,pos x hx,fun _ hy => hmin hy⟩
    · exact ⟨1,one_pos,fun y hy => (hn ⟨y,hy⟩).elim⟩
  obtain ⟨b,hb,hK⟩ := bound
  let a := min (b/3) (1/3)
  have ha : a ≤ b/3 := min_le_left _ _
  refine ⟨a,⟨lt_min (by positivity) (by norm_num),lt_of_le_of_lt (min_le_right _ _)
    (by norm_num)⟩,?_⟩
  intro w t ht hwt
  let y : S × unitInterval := (w,⟨t,ht⟩)
  suffices y ∈ interior G from (show y ∈ G from interior_subset this)
  by_contra hn
  have hmin : b ≤ min (w.val.1 + t) (2 - w.val.1 - t) := hK y hn
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hmin
  rcases hwt with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;> linarith

variable {m : ℕ} {k : S → ℕ} {D : S → Submodule ℝ (Ambient d)}

theorem band (hp : ∀ x, Patch S x.val m (k x) (D x)) {l r : ℝ} (hl : l < r)
    (hm : ∀ w : S, w.val.1 ∈ Icc l r → ∀ t ∈ Icc l r, moves side w t)
    (w : S) (hw : w.val.1 ∈ Icc l r) (t : ℝ) (ht : t ∈ Icc l r)
    (near : ∀ x : S, x.val.1 = w.val.1 ∨ x.val.1 = t →
      ∀ᶠ z in 𝓝 x.val, z ∈ S → z.1 ∈ Icc l r) :
    ∃ q : S, q.val = (t,w.val.2) ∧ D w = D q ∧ (w ∈ side ↔ q ∈ side) := by
  let c := (l+r)/2
  have hc : c ∈ Ioo l r := ⟨by unfold c; linarith,by unfold c; linarith⟩
  obtain ⟨u,hu,_⟩ := hm w hw c (Ioo_subset_Icc_self hc)
  have plane : ∀ x : S, x.val.1 = w.val.1 ∨ x.val.1 = t → x.val.2 = w.val.2 → D x = D u := by
    intro x hx ex
    let b : Ambient d := (c-x.val.1,0)
    have eq : x.val + b = u.val := by
      rw [hu]
      exact Prod.ext (by change x.val.1 + (c-x.val.1) = c; ring)
        (by change x.val.2 + 0 = _; rw [add_zero,ex])
    apply PatchFrames.translated hp x u b eq
    have he : ∀ᶠ z in 𝓝 x.val, (z+b).1 ∈ Ioo l r :=
      ((continuous_id.add continuous_const).fst.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (show (x.val+b).1 ∈ Ioo l r by rw [eq,hu]; exact hc)))
    filter_upwards [he,near x hx] with z hz h hzs
    obtain ⟨q,hq,_⟩ := hm ⟨z,hzs⟩ (h hzs) _ (Ioo_subset_Icc_self hz)
    have eq' : z+b = q.val := by rw [hq]; exact Prod.ext rfl (add_zero _)
    rw [eq']
    exact q.property
  obtain ⟨q,hq,hside⟩ := hm w hw t ht
  exact ⟨q,hq,(plane w (.inl rfl) rfl).trans (plane q (.inr (by rw [hq]))
    (by rw [hq])).symm,hside⟩

theorem strips [CompactSpace S] (slab : ∀ w : S, w.val.1 ∈ Icc (0:ℝ) 1)
    (hp : ∀ x, Patch S x.val m (k x) (D x)) (h : localProduct side) :
    ∃ a : ℝ, (0 < a ∧ a < 1/2) ∧ ∀ w : S, ∀ t ∈ Icc (0:ℝ) 1,
      (w.val.1 ≤ a ∧ t ≤ a) ∨ (1-a ≤ w.val.1 ∧ 1-a ≤ t) →
      ∃ q : S, q.val = (t,w.val.2) ∧ D w = D q ∧ (w ∈ side ↔ q ∈ side) := by
  obtain ⟨a,⟨ha,ha'⟩,move⟩ := uniform side slab h
  refine ⟨a/2,⟨by linarith,by linarith⟩,?_⟩
  intro w t ht hs
  rcases hs with ⟨hw,ht'⟩ | ⟨hw,ht'⟩
  · apply band side hp ha _ w ⟨(slab w).1,by linarith⟩ t ⟨ht.1,by linarith⟩
    · intro x hx
      have lt : x.val.1 < a := by rcases hx with hx | hx <;> linarith
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds lt)] with z hz hzs
      exact ⟨(slab ⟨z,hzs⟩).1,le_of_lt hz⟩
    · intro x hx s hs
      exact move x s ⟨hs.1,by linarith [hs.2]⟩ (.inl ⟨hx.2,hs.2⟩)
  · apply band side hp (show 1-a < 1 by linarith) _ w ⟨by linarith,(slab w).2⟩ t
      ⟨by linarith,ht.2⟩
    · intro x hx
      have lt : 1-a < x.val.1 := by rcases hx with hx | hx <;> linarith
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds lt)] with z hz hzs
      exact ⟨le_of_lt hz,(slab ⟨z,hzs⟩).2⟩
    · intro x hx s hs
      exact move x s ⟨by linarith [hs.1],hs.2⟩ (.inr ⟨hx.1,hs.1⟩)

end EndStrips


namespace PatchFrames
variable {m d : ℕ} {S : Set (Ambient d)} {k : S → ℕ}
  {T : S → Submodule ℝ (Ambient d)}

theorem retraction (hp : ∀ x, Patch S x.val m (k x) (T x)) (y : S) :
    ∃ f : Ambient d → Ambient d, DifferentiableAt ℝ f y.val ∧
      (∀ᶠ z in 𝓝 y.val, z ∈ S → f z = z) ∧
      ∀ v, fderiv ℝ f y.val v ∈ T y := by
  obtain ⟨_,g,U,O,hu,h0,ho,hy,hg0,hg,hemb,hi,hr,hs⟩ := hp y
  obtain ⟨h,hc,he⟩ := SurgeryTraceEmbedding.PatchFrames.inverse g (hg.contDiffAt (hu.mem_nhds h0)) hi
  obtain ⟨B,hb,hbo,hb0⟩ := mem_nhds_iff.mp he
  obtain ⟨V,hv,hv'⟩ := hemb.isInducing.isOpen_iff.mp
    (hbo.preimage (continuous_subtype_val (p := fun z => z ∈ U)))
  have hv0 : g 0 ∈ V := show (⟨0,h0⟩ : U) ∈ U.domRestrict g ⁻¹' V by
    rw [hv']
    exact hb0
  have hh : h y.val = 0 := hg0 ▸ he.self_of_nhds
  have dg : DifferentiableAt ℝ g (h y.val) := by
    rw [hh]
    exact (hg.contDiffAt (hu.mem_nhds h0)).differentiableAt (by simp)
  have dh : DifferentiableAt ℝ h y.val := hg0 ▸ hc.differentiableAt one_ne_zero
  refine ⟨g ∘ h,dg.comp _ dh,?_,?_⟩
  · filter_upwards [ho.mem_nhds hy,hv.mem_nhds (hg0 ▸ hv0)] with z hz hzv hzs
    obtain ⟨v,⟨hvU,_⟩,rfl⟩ := hs ▸ (show z ∈ S ∩ O from ⟨hzs,hz⟩)
    have mem : (⟨v,hvU⟩ : U) ∈ U.domRestrict g ⁻¹' V := hzv
    rw [hv'] at mem
    rw [Function.comp_apply,show h (g v) = v from hb mem]
  · intro v
    rw [fderiv_comp _ dg dh,hh,hr]
    exact ⟨fderiv ℝ h y.val v,rfl⟩

open Module

theorem top_plane {N : GEO12.Manifold} (u : N → Coord d) (hu : Embedded N u)
    (hp : ∀ x, Patch S x.val (N.dim+1) (k x) (T x))
    (top : ∀ x, ((1,u x) : Ambient d) ∈ S)
    (x : N) (y : S) (hy : y.val = (1,u x))
    (strip : ∀ᶠ t in 𝓝[Iic (1:ℝ)] 1, (t,u x) ∈ S) :
    T y = Submodule.prod ⊤ (LinearMap.range (derivative N u x)) := by
  obtain ⟨f,df,hf,hr⟩ := retraction hp y
  rw [hy] at df hf hr
  have vertical (t : ℝ) : (t,(0 : Coord d)) ∈ T y := by
    have dv := (hasFDerivAt_id (𝕜 := ℝ) (1:ℝ)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (u x) (1:ℝ))
    have eq : (fun t : ℝ => (t,u x)) =ᶠ[𝓝[Iic (1:ℝ)] 1] f ∘ (fun t => (t,u x)) := by
      filter_upwards [strip,mem_nhdsWithin_of_mem_nhds
        (dv.continuousAt.eventually hf)] with t hs ht
      exact (ht hs).symm
    have e := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq
      ((df.hasFDerivAt.comp 1 dv).hasFDerivWithinAt.congr_of_eventuallyEq eq
        (eq.eq_of_nhdsWithin self_mem_Iic)) dv.hasFDerivWithinAt
    have he : fderiv ℝ f (1,u x) (t,0) = (t,0) := DFunLike.congr_fun e t
    exact he ▸ hr (t,0)
  have horizontal (v : GEO12.Tangent N x) : ((0:ℝ),derivative N u x v) ∈ T y := by
    have da := (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) (u x)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (u x))
    have du := da.hasMFDerivAt.comp x (hu.1.mdifferentiable (by simp) x).hasMFDerivAt
    have eq : (fun t => ((1:ℝ),u t)) =ᶠ[𝓝 x] f ∘ (fun t => (1,u t)) := by
      filter_upwards [du.continuousAt.eventually hf] with t ht
      exact (ht (top t)).symm
    have e := (df.hasFDerivAt.hasMFDerivAt.comp x du).congr_of_eventuallyEq eq
    have h := e.mfderiv.symm.trans du.mfderiv
    have he : fderiv ℝ f (1,u x) (0,derivative N u x v) = (0,derivative N u x v) :=
      DFunLike.congr_fun h v
    exact he ▸ hr (0,derivative N u x v)
  let L := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (derivative N u x)
  have inj : Function.Injective L := by
    intro a b hab
    have e₁ := congrArg Prod.fst hab
    have e₂ := congrArg Prod.snd hab
    exact Prod.ext e₁ (hu.2.2 x e₂)
  have sub : LinearMap.range L ≤ T y := by
    rintro _ ⟨⟨t,v⟩,rfl⟩
    change (t,derivative N u x v) ∈ T y
    simpa using (T y).add_mem (vertical t) (horizontal v)
  have eq : LinearMap.range L = T y := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    obtain ⟨_,g,_,_,_,_,_,_,_,_,_,hi,ht,_⟩ := hp y
    rw [ht,LinearMap.finrank_range_of_inj inj,
      LinearMap.finrank_range_of_inj (f := (fderiv ℝ g 0).toLinearMap) hi]
    change finrank ℝ (ℝ × Coord N.dim) = finrank ℝ (Coord (N.dim+1))
    simp [Coord,V,finrank_prod,Nat.add_comm]
  rw [← eq,LinearMap.range_prodMap,LinearMap.range_id]

end PatchFrames

/-- The relative embedding problem, independent of the extension and
of the bundle over X. The two tangent parametrizations use the original
disk and cylinder tangent spaces even at the rounded rim. -/
structure TraceCharts {G : Germs A} (P : Presentation A G) (m : ℕ) where
  W : Set (Ambient (R.rep.b.ambient+m))
  slab : ∀ w : W, w.val.1 ∈ Icc (0:ℝ) 1
  e : Surgery.Trace A ≃ₜ W
  D : W → Submodule ℝ (Ambient (R.rep.b.ambient+m))
  smooth : ∀ w : W, Patch W w.val (n+1)
    ((if w.val.1 = 0 ∨ w.val.1 = 1 then 1 else 0) +
      (if w ∈ e '' oldSide A then 1 else 0)) (D w)
  bottom : ∀ x, (e (incoming A x)).val = (0,Fin.append (R.rep.b.emb x) (0 : Coord m))
  bottomFull : ∀ w : W, w.val.1 = 0 → ∃ x, e (incoming A x) = w
  u : P.N → Coord (R.rep.b.ambient+m)
  embedded : Embedded P.N u
  top : ∀ x, (e (outgoingMap A x)).val = (1,u (P.level x))
  topFull : ∀ w : W, w.val.1 = 1 → ∃ x, e (outgoingMap A x) = w
  ends : EndStrips.localProduct (e '' oldSide A)
  L : ∀ z : R.rep.M × unitInterval, TimeTangent R z.1 ≃ₗ[ℝ] D (e (cylinder A z))
  J : ∀ h, Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h))
  compat : ∀ u : Foot p r, ∀ t v,
    (L (A.a u,1) (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v)).val =
      (J (wall u) (wallVector u t v)).val
  leftCont : Continuous fun a : (Prod.map (e ∘ cylinder A) id ⁻¹' Tangents D) =>
    let v := (L a.val.1).symm ⟨a.val.2,a.property⟩
    (v.1,(⟨a.val.1.1,v.2⟩ : TangentBundle R.rep.M.model R.rep.M))
  rightCont : Continuous fun a : (Prod.map (e ∘ Surgery.block A) id ⁻¹' Tangents D) =>
    (J a.val.1).symm ⟨a.val.2,a.property⟩
  initial : ∀ x t v, (L (x,0) (t,v)).val =
    (t,Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m))
  U : Set R.rep.M
  openU : IsOpen U
  covers : bd R.rep.M ⊆ U
  avoids : ∀ u, A.a u ∉ U
  vertical : ∀ x ∈ U, ∀ s : unitInterval,
    (e (cylinder A (x,s))).val = (s.val,Fin.append (R.rep.b.emb x) (0 : Coord m)) ∧
      ∀ t v, (L (x,s) (t,v)).val =
        (t,Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m))

theorem model_of_charts {G : Germs A} (P : Presentation A G) (H : Rounding.Ends G P)
    (k : ℕ) (hk : Even (E.pad+k)) (C : TraceCharts R A P (E.pad+k)) :
    Nonempty (Model.ProductModel R A E P) := by
  let g : C(C.W,X) := (label R A E).comp ⟨C.e.symm,C.e.symm.continuous⟩
  have h : Glued R A E (g.comp ⟨C.e,C.e.continuous⟩) := glued R A E C.e
  have hc : ∀ x s, g (C.e (cylinder A (x,s))) = R.rep.f x := h.1
  have hh : ∀ t, g (C.e (Surgery.block A t)) = E.g t := h.2
  obtain ⟨F,hf,hj⟩ := glue_frames R A E C.e C.D g hc hh C.L C.J C.compat
  have ft := forward R A E C.e C.D g F C.L C.J hc hh hf hj C.leftCont C.rightCont
  let l := Model.extra (R.rep.b.ambient+(E.pad+k))
  have col := columns R A E C.e C.D l g F hc hh
    (fun z => ⟨C.L z,hf z⟩) (fun t => ⟨C.J t,hj t⟩)
  haveI : CompactSpace R.rep.M := R.rep.compact
  haveI : CompactSpace P.W := (H.compact R.rep.compact).2
  haveI : CompactSpace C.W := (P.body.symm.trans C.e).compactSpace
  obtain ⟨width,small,prod⟩ := EndStrips.strips _ C.slab C.smooth C.ends
  refine ⟨{
    k := k
    m := E.pad+k
    stage := rfl
    even := hk
    W := C.W
    compact := isCompact_iff_compactSpace.mpr inferInstance
    slab := C.slab
    side := C.e '' oldSide A
    closedSide := C.e.isClosedMap _ (SurgeryTopCollar.oldSide_closed A)
    tangent := C.D
    smooth := C.smooth
    e := C.e
    g := g
    glued := h
    sideEq := C.e.injective.preimage_image _
    bottom := C.bottom
    bottomFull := C.bottomFull
    old := fun x hx t => (C.vertical x (C.covers hx) t).1
    u := C.u
    embedded := C.embedded
    top := C.top
    topFull := C.topFull
    topSide := by
      intro x
      apply C.e.injective.mem_set_image.trans
      simpa only [SurgeryTopCollar.face,Homeomorph.symm_apply_apply] using
        SurgeryTopCollar.face_side H (P.level x)
    topPlane := by
      intro x
      have dim : P.N.dim = n := P.levelDim.trans R.rep.dim
      have top : ∀ a, ((1,C.u a) : Ambient (R.rep.b.ambient+(E.pad+k))) ∈ C.W := by
        intro a
        obtain ⟨b,rfl⟩ := P.level.surjective a
        rw [← C.top b]
        exact Subtype.property _
      apply PatchFrames.top_plane C.u C.embedded (k := fun w : C.W =>
        (if w.val.1 = 0 ∨ w.val.1 = 1 then 1 else 0) +
        (if w ∈ C.e '' oldSide A then 1 else 0)) (by rw [dim]; exact C.smooth)
        top _ _ (C.top x)
      have hlt : 1-width < 1 := sub_lt_self _ small.1
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds hlt)] with t ht htw
      have ht' : 1-width ≤ t := le_of_lt htw
      obtain ⟨q,hq,_⟩ := prod (C.e (outgoingMap A x)) t
        ⟨by linarith [small.2],ht⟩ (.inr ⟨by rw [C.top]; exact hlt.le,ht'⟩)
      rw [C.top] at hq
      exact hq ▸ q.property
    width := width
    small := small
    product := prod
    F := F
    inverseTangent := inverse_tangent R.ξ C.D g F l (PatchFrames.framed C.smooth) ft col
    forwardTangent := ft
    columns := col
    bottomAligned := ?_
    cylinderFrame := ?_
    handleFrame := ?_
    stationary := stationary R A E C.e C.D g F C.L hc hf C.U C.openU C.covers C.avoids C.vertical
  }⟩
  · intro w hw
    obtain ⟨x,rfl⟩ := C.bottomFull w hw
    exact cylinder_aligned R A E C.D g (hc x 0) (hf (x,0)) (C.initial x)
  · intro x s
    refine ⟨C.L (x,s),?_⟩
    intro t v b a c
    have hb := cast_heq R.ξ (hc x s).symm b
    exact ⟨_,hb,hf (x,s) t v b _ hb a c⟩
  · intro t
    refine ⟨C.J t,?_⟩
    intro v b a c d
    have hb := cast_heq R.ξ (hh t).symm b
    exact ⟨_,hb,hj t v b _ hb a c d⟩

/-- Compare the two product tangent models on the very same embedded trace.
The comparison theorem uses the rounded atlas only off the old corners. -/
theorem charts_of_embedding (bound : p+1 ≤ n-1) {G : Germs A} (P : Presentation A G)
    (H : Rounding.Ends G P) {m : ℕ} (B : SurgeryTraceEmbedding.Data R A P m) :
    Nonempty (TraceCharts R A P m) := by
  obtain ⟨L,J,wall,left,right,initial,vertical⟩ :=
    SurgeryTraceTangents.exists_comparisons R A bound G P H m B.W B.e B.D
      (fun y hy => B.regular y (by
        intro x hx s hs eq
        apply hy
        exact ⟨x,s,hx,hs.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h),eq.symm⟩))
      B.U B.δ B.openU B.covers B.avoids B.pos B.product
  exact ⟨{
    W := B.W
    slab := B.slab
    e := B.e
    D := B.D
    smooth := B.smooth
    bottom := B.bottom
    bottomFull := B.bottomFull
    u := B.u
    embedded := B.embedded
    top := B.top
    topFull := B.topFull
    ends := B.ends
    L := L
    J := J
    compat := wall
    leftCont := left
    rightCont := right
    initial := initial
    U := B.U
    openU := B.openU
    covers := B.covers
    avoids := B.avoids
    vertical := fun x hx s => ⟨(B.product x s (.inl hx)).1,vertical x hx s⟩
  }⟩

/-- Choose an even ambient stage large enough for the given extension,
then glue its stabilized frame to the cylinder frame. -/
theorem exists_productModel : Model.existence := by
  intro X n p r Y z R A bound E
  obtain ⟨G,P,H,m,hm,even,⟨B⟩⟩ := SurgeryTraceEmbedding.exists_embedding R A bound E.pad
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨C⟩ := charts_of_embedding R A bound P H B
  exact ⟨G,P,⟨H⟩,model_of_charts R A E P H k even C⟩

end IndexGeometry.TOP08.SurgeryProductModel
