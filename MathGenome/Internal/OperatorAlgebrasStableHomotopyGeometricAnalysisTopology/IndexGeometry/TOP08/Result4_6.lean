import Mathlib.Algebra.Order.Star.Real
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryProductModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryFundamental
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryBoundary

/-!
# Framed normal surgery

We use the embedding and the glued tangent isomorphism from
`SurgeryProductModel.exists_productModel`. The proof proceeds in three stages.

* `Stabilization.Formal.trace` exchanges the formal tangent summand with
  the actual tangent plane, preserving the given comparison wherever the
  two splittings agree. `Formal.Strip` makes both end collars into products.
* `Restriction.Slice` takes the spatial normal at the top and constructs
  the tangent-first orientation. The local simplex tests for this orientation
  determine the outgoing fundamental class.
* `realizes_top` identifies the marked trace, including its stationary side.
  The signed boundary identity gives degree one by passage to relative chains.
  `both_indices` reads the same handle from the two ends.
-/

noncomputable section
open CategoryTheory P202Specs.SingularChains
namespace IndexGeometry.TOP08.Surgery.Normal
open NormalSpec NormalMapSpec PDSpec LocalSpec.Singular
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Given a formal trivialization T ⊕ B ≃ H and an actual tangent injection
j : T → H with left inverse k, the new normal is ker k. An extra copy of H
lets us exchange the two complements without changing a product collar. -/
namespace Exchange

variable {T B U : Type} [AddCommGroup T] [Module ℝ T] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup U] [Module ℝ U] (F : (T × B) ≃ₗ[ℝ] U) (j : T →ₗ[ℝ] U) (k : U →ₗ[ℝ] T)

def change (x : B × U) : U × U :=
  let y := F ((F.symm x.2).1,x.1)
  (y - j (k y), F (k y,(F.symm x.2).2))

def lift : (B × U) →ₗ[ℝ] U × U where
  toFun := change F j k
  map_add' := by
    rintro ⟨b,v⟩ ⟨c,w⟩
    simp only [change, Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk]
    simp only [Prod.mk_add_mk, add_sub_add_comm]
  map_smul' := by
    rintro a ⟨b,v⟩
    simp only [change, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
      ← Prod.smul_mk]
    simp only [smul_sub, Prod.smul_mk]

def recover (x : U × U) : B × U :=
  let y := F.symm (x.1 + j (F.symm x.2).1)
  (y.2,F (y.1,(F.symm x.2).2))

theorem recover_lift (x : B × U) : recover F j (lift F j k x) = x := by
  change recover F j (change F j k x) = x
  simp [recover,change]

theorem injective : Function.Injective (lift F j k) :=
  (show Function.LeftInverse (recover F j) (lift F j k) from recover_lift F j k).injective

theorem range (hk : Function.LeftInverse k j) (x : U × U) :
    x ∈ LinearMap.range (lift F j k) ↔ k x.1 = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    change k (change F j k v).1 = 0
    simp only [change,map_sub,hk _,sub_self]
  · intro h
    refine ⟨recover F j x,?_⟩
    change change F j k (recover F j x) = x
    simp only [recover,change,LinearEquiv.symm_apply_apply,Prod.mk.eta,LinearEquiv.apply_symm_apply]
    simp only [map_add k,hk _,h,zero_add,add_sub_cancel_right,Prod.mk.eta,LinearEquiv.apply_symm_apply]

theorem relative (hj : ∀ t, j t = F (t,0)) (hk : ∀ u, k u = (F.symm u).1)
    (v : B) (u : U) : lift F j k (v,u) = (F (0,v),u) := by
  change change F j k (v,u) = _
  simp only [change,hk,hj,LinearEquiv.symm_apply_apply,Prod.mk.eta,
    LinearEquiv.apply_symm_apply,← map_sub,Prod.mk_sub_mk,sub_self,sub_zero]

theorem formula (b : B) (v : U) :
    lift F j k (b,v) =
      let a := F ((F.symm v).1,0)
      let y := a + F (0,b)
      (y - j (k y), F (k y,0) + (v-a)) := by
  change change F j k (b,v) = _
  have eq : v - F ((F.symm v).1,0) = F (0,(F.symm v).2) := by
    apply sub_eq_iff_eq_add.mpr
    rw [← map_add]
    simp
  simp only [change,eq,← map_add,Prod.mk_add_mk,add_zero,zero_add]

/-- Only ambient operators and the original normal columns need
continuity tests, even when the tangent and normal fibers vary. -/
theorem continuous {Z : Type} [TopologicalSpace Z] [TopologicalSpace U]
    [IsTopologicalAddGroup U]
    {T B : Z → Type} [∀ z, AddCommGroup (T z)] [∀ z, Module ℝ (T z)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℝ (B z)]
    (F : ∀ z, (T z × B z) ≃ₗ[ℝ] U) (j : ∀ z, T z →ₗ[ℝ] U) (k : ∀ z, U →ₗ[ℝ] T z)
    (b : ∀ z, B z) (v : Z → U)
    (hb : Continuous fun z => F z (0,b z)) (hv : Continuous v)
    (hp : Continuous fun z => F z (((F z).symm (v z)).1,0))
    (hq : ∀ y : Z → U, Continuous y → Continuous fun z => j z (k z (y z)))
    (hr : ∀ y : Z → U, Continuous y → Continuous fun z => F z (k z (y z),0)) :
    Continuous fun z => lift (F z) (j z) (k z) (b z,v z) := by
  simp_rw [formula]
  exact ((hp.add hb).sub (hq _ (hp.add hb))).prodMk
    ((hr _ (hp.add hb)).add (hv.sub hp))

end Exchange

namespace Padding
open scoped ContDiff
open TOP05.BordismSpec
variable {d e m i : ℕ}

abbrev append := SurgeryProductModel.Frames.append
abbrev extend := SurgeryProductModel.Frames.pack

def pad (d e : ℕ) : Ambient d →L[ℝ] Ambient (d+e) :=
  (extend d e).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)

theorem pad_apply (x : Ambient d) : pad d e x = (x.1, Fin.append x.2 (0 : Coord e)) := rfl

theorem dot_extend (x y : Ambient d) (v : Coord e) :
    dot (pad d e x) (extend d e (y,v)) = dot x y := by
  change x.1 * y.1 + JointTopology.Bundles.Frames.pairing
    (Fin.append x.2 (0 : Coord e)) (Fin.append y.2 v) = _
  rw [NormalBundles.pairing_append]
  simp [dot,JointTopology.Bundles.Frames.pairing]

theorem embedding (d e : ℕ) : Topology.IsEmbedding (pad d e) :=
  (extend d e).toContinuousLinearEquiv.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkLeft (0 : Coord e))

theorem patch {W : Set (Ambient d)} {x : Ambient d} {D : Submodule ℝ (Ambient d)}
    (h : Patch W x m i D) (e : ℕ) :
    Patch (pad d e '' W) (pad d e x) m i (D.map (pad d e).toLinearMap) := by
  obtain ⟨hi,g,U,O,hu,h0,ho,hx,hg,hd,he,hj,rfl,hs⟩ := h
  obtain ⟨V,hV,hpre⟩ := (embedding d e).isInducing.isOpen_iff.mp ho
  refine ⟨hi,pad d e ∘ g,U,V,hu,h0,hV,show x ∈ (pad d e) ⁻¹' V by rwa [hpre],
    by simp [hg],(pad d e).contDiff.comp_contDiffOn hd,(embedding d e).comp he,?_ ,?_,?_⟩
  · have hf := (hd.differentiableOn (by simp)).differentiableAt (hu.mem_nhds h0)
    rw [((pad d e).hasFDerivAt.comp 0 hf.hasFDerivAt).fderiv]
    exact (embedding d e).injective.comp hj
  · have hf := (hd.differentiableOn (by simp)).differentiableAt (hu.mem_nhds h0)
    rw [((pad d e).hasFDerivAt.comp 0 hf.hasFDerivAt).fderiv]
    exact (LinearMap.range_comp _ _).symm
  · rw [← Set.image_inter_preimage,hpre,hs,Set.image_image]
    rfl

end Padding

namespace TangentProjection
open TOP05 JointTopology JointTopology.Bundles
variable {Z : Type} [TopologicalSpace Z] {d n : ℕ}

theorem rank_of_patch {W : Set (Ambient d)} {w : Ambient d} {i : ℕ}
    {T : Submodule ℝ (Ambient d)} (h : Patch W w n i T) :
    Module.finrank ℝ T = n := by
  obtain ⟨_,g,U,O,_,_,_,_,_,_,_,hi,rfl,_⟩ := h
  rw [LinearMap.finrank_range_of_inj (show Function.Injective
    (fderiv ℝ g 0).toLinearMap from hi)]
  simp [TOP05.BordismSpec.V]

abbrev flat := Surgery.CollarDeterminant.flatten

theorem pairing (v w : Ambient d) :
    Frames.pairing (flat d v) (flat d w) = dot v w := by
  change Frames.pairing (Fin.cons (α := fun _ => ℝ) v.1 v.2)
    (Fin.cons (α := fun _ => ℝ) w.1 w.2) = _
  unfold Frames.pairing
  rw [Fin.sum_univ_succ]
  simp [dot,Frames.pairing]

/-- A continuous family of spanning operators of constant rank gives
continuous local frames. No continuity of a chosen basis is assumed. -/
theorem subbundle (D : Z → Submodule ℝ (Coord d))
    (r : ∀ z, Module.finrank ℝ (D z) = n)
    (f : Z → Coord d → Coord d) (hf : ∀ u, Continuous fun z => f z u)
    (hr : ∀ z, Set.range (f z) = D z) :
    Projection.Subbundle (VBundle.trivial ℝ Z d) D := by
  intro x
  let b := Module.finBasisOfFinrankEq ℝ (D x) (r x)
  have hb (i) : (b i).val ∈ Set.range (f x) := by rw [hr]; exact (b i).property
  choose v hv using hb
  let s := fun z i => f z (v i)
  have cs : Continuous s := continuous_pi fun i => hf (v i)
  let U := {z | LinearIndependent ℝ (s z)}
  have ho : IsOpen U := isOpen_setOfPred_linearIndependent.preimage cs
  have hx : x ∈ U := by
    have eq : s x = (D x).subtype ∘ b := funext hv
    change LinearIndependent ℝ (s x)
    rw [eq]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (D x).subtype_injective)
  refine ⟨U,n,fun i z => s z i,ho,hx,?_,?_⟩
  · intro i
    apply Continuous.continuousOn
    exact (Bundle.Trivial.homeomorphProd Z (Coord d)).symm.continuous.comp
      (continuous_id.prodMk (hf (v i)))
  · intro y hy
    have hi : LinearIndependent ℝ (s y) := hy
    refine ⟨hi,Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (show s y i ∈ (D y : Set _) by rw [← hr]; exact ⟨v i,rfl⟩)
    · exact (finrank_span_eq_card hi).trans ((Fintype.card_fin n).trans (r y).symm)

theorem projection_matrix (D : Z → Submodule ℝ (Coord d))
    (h : Projection.Subbundle (VBundle.trivial ℝ Z d) D) :
    ∃ P : C(Z,Complement.Mat ℝ d), ∀ z, Complement.OrthogonalOnto (P z) (D z) := by
  have existsAt (x : Z) : ∃ B, Complement.OrthogonalOnto B (D x) := by
    obtain ⟨U,_,hx,B,hB⟩ := Complement.localProjection D h x
    exact ⟨_,hB ⟨x,hx⟩⟩
  choose P hp using existsAt
  refine ⟨⟨P,continuous_iff_continuousAt.mpr ?_⟩,hp⟩
  intro x
  obtain ⟨U,ho,hx,B,hB⟩ := Complement.localProjection D h x
  apply ContinuousOn.continuousAt _ (ho.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  exact B.continuous.congr fun y => Complement.unique (hB y) (hp y.val)

theorem exists_projection (D : Z → Submodule ℝ (Ambient d))
    (r : ∀ z, Module.finrank ℝ (D z) = n)
    (f : ∀ z, Ambient d → D z) (hf : ∀ v, Continuous fun z => (f z v).val)
    (hs : ∀ z, Function.Surjective (f z)) :
    ∃ k : ∀ z, Ambient d →ₗ[ℝ] D z,
      (∀ z, Function.LeftInverse (k z) (D z).subtype) ∧
      (∀ z v, k z v = 0 ↔ ∀ w ∈ D z, dot w v = 0) ∧
      Continuous fun p : Z × Ambient d => (k p.1 p.2).val := by
  let e := flat d
  let D' := fun z => (D z).map e.toLinearMap
  have r' (z) : Module.finrank ℝ (D' z) = n :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective (D z)).finrank_eq.symm.trans (r z)
  let g := fun z v => e (f z (e.symm v)).val
  have hg (v) : Continuous fun z => g z v :=
    e.toContinuousLinearEquiv.continuous.comp (hf _)
  have hr (z) : Set.range (g z) = D' z := by
    ext a
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,(f z (e.symm v)).property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨v,hv⟩ := hs z ⟨x,hx⟩
      exact ⟨e v,by simp [g,hv]⟩
  obtain ⟨P,hP⟩ := projection_matrix D' (subbundle D' r' g hg hr)
  let l := fun z => e.symm.toLinearMap.comp ((P z).mulVecLin.comp e.toLinearMap)
  have hl (z : Z) (x : Ambient d) : l z x ∈ D z := by
    have h : (P z).mulVecLin (e x) ∈ D' z := (hP z).2.1 ▸
      (LinearMap.mem_range_self _ (e x))
    obtain ⟨y,hy,eq⟩ := h
    change e.symm ((P z).mulVecLin (e x)) ∈ D z
    rw [← eq]
    simpa using hy
  let k := fun z => (l z).codRestrict (D z) (hl z)
  refine ⟨k,?_,?_,?_⟩
  · intro z a
    have hm : e a.val ∈ LinearMap.range (P z).mulVecLin := by
      rw [(hP z).2.1]
      exact ⟨_,a.property,rfl⟩
    obtain ⟨x,hx⟩ := hm
    apply Subtype.ext
    change e.symm ((P z).mulVecLin (e a.val)) = a.val
    rw [← hx,(hP z).1,hx,e.symm_apply_apply]
  · intro z v
    have he : k z v = 0 ↔ e v ∈ LinearMap.ker (P z).mulVecLin := by
      rw [← Subtype.val_inj, LinearMap.mem_ker]
      change e.symm ((P z).mulVecLin (e v)) = 0 ↔ _
      exact map_eq_zero_iff e.symm e.symm.injective
    rw [he,(hP z).2.2]
    constructor
    · exact fun h w hw => (pairing w v).symm.trans (h _ ⟨w,hw,rfl⟩)
    · rintro h _ ⟨w,hw,rfl⟩
      exact (pairing w v).trans (h w hw)
  · exact e.symm.toContinuousLinearEquiv.continuous.comp
      ((P.continuous.comp continuous_fst).matrix_mulVec
        (e.toContinuousLinearEquiv.continuous.comp continuous_snd))

end TangentProjection

namespace Stabilization
open Padding
variable {d j n : ℕ} {X : TopCat.{0}} {A : Oriented X}

/-- Two copies make the extra stabilization even. Only the first is
used in the change of complement. -/
abbrev extra := Model.extra
def copies (d : ℕ) : (Ambient d × Ambient d) ≃ₗ[ℝ] Coord (extra d) :=
  let c := TangentProjection.flat d
  (c.prodCongr c).trans (append _ _)

def encode (d j : ℕ) (A : Oriented X) (x : X) :
    ((A.bundle.Fiber x × Coord j) × Ambient d × Ambient d) ≃ₗ[ℝ]
      (stabilized A (j+extra d)).Fiber x :=
  (LinearEquiv.prodAssoc ℝ _ _ _).trans
    (((LinearEquiv.refl ℝ _).prodCongr
      (((LinearEquiv.refl ℝ _).prodCongr (copies d)).trans (append _ _))).trans
        (NormalMapSpec.block A _ x))

def combine (d : ℕ) : ((Ambient d × Ambient d) × Ambient d) ≃ₗ[ℝ] Ambient (d+extra d) :=
  (LinearEquiv.prodAssoc ℝ _ _ _).trans
    (((LinearEquiv.refl ℝ _).prodCongr (copies d)).trans (Padding.extend _ _))

/-- Embedded manifold with corners, before changing the formal tangent
columns into the derivative of the embedding. The projection is onto the
actual tangent. Its kernel is the actual orthogonal normal. -/
structure Formal (n d j : ℕ) {X : TopCat.{0}} (A : Oriented X) where
  size : ∀ x : X, d = n + (A.bundle.rank x + j)
  evenRank : ∀ x : X, Even (A.bundle.rank x + j)
  emptyStage : IsEmpty X → d = n + j ∧ Even j
  W : Set (Ambient d)
  compact : IsCompact W
  slab : ∀ w : W, w.val.1 ∈ Set.Icc (0 : ℝ) 1
  side : Set W
  closedSide : IsClosed side
  tangent : W → Submodule ℝ (Ambient d)
  smooth : ∀ w : W, Patch W w.val (n+1)
    ((if w.val.1 = 0 ∨ w.val.1 = 1 then 1 else 0) +
      (by classical exact if w ∈ side then 1 else 0)) (tangent w)
  label : C(W,X)
  F : ∀ w, (tangent w × (A.bundle.Fiber (label w) × Coord j)) ≃ₗ[ℝ] Ambient d
  inverseTangent : Continuous fun p : W × Ambient d => (((F p.1).symm p.2).1).val
  forwardTangent : Continuous fun p : {q : W × Ambient d // q.2 ∈ tangent q.1} =>
    F p.val.1 (⟨p.val.2,p.property⟩,0)
  columns : Continuous fun p : ((stabilized A (j+extra d)).pullback label).Total =>
    let B := (stabilized A (j+extra d)).pullback label
    let w := B.proj p
    let a := (encode d j A (label w)).symm (B.vector p)
    (F w (0,a.1),a.2)

namespace Formal
variable (S : Formal n d j A)

theorem orthogonal :
    ∃ k : ∀ w, Ambient d →ₗ[ℝ] S.tangent w,
      (∀ w, Function.LeftInverse (k w) (S.tangent w).subtype) ∧
      (∀ w v, k w v = 0 ↔ ∀ a ∈ S.tangent w, dot a v = 0) ∧
      Continuous fun p : S.W × Ambient d => (k p.1 p.2).val := by
  apply TangentProjection.exists_projection S.tangent
    (fun w => TangentProjection.rank_of_patch (S.smooth w))
    (fun w v => ((S.F w).symm v).1)
  · exact fun v => S.inverseTangent.comp (continuous_id.prodMk continuous_const)
  · exact fun w t => ⟨S.F w (t,0),by simp⟩

def k := S.orthogonal.choose

theorem left (w : S.W) : Function.LeftInverse (S.k w) (S.tangent w).subtype :=
  S.orthogonal.choose_spec.1 w

theorem ker (w : S.W) (v : Ambient d) :
    S.k w v = 0 ↔ ∀ a ∈ S.tangent w, dot a v = 0 :=
  S.orthogonal.choose_spec.2.1 w v

theorem proj : Continuous fun p : S.W × Ambient d => (S.k p.1 p.2).val :=
  S.orthogonal.choose_spec.2.2

theorem tangent_cont (v : ∀ p : S.W × Ambient d, S.tangent p.1)
    (h : Continuous fun p => (v p).val) :
    Continuous fun p => S.F p.1 (v p,0) :=
  S.forwardTangent.comp
    ((continuous_fst.prodMk h).subtype_mk (fun p => (v p).property))

theorem tangentPart : Continuous fun p : S.W × Ambient d => S.F p.1 (S.k p.1 p.2,0) :=
  S.tangent_cont _ S.proj

theorem projection :
    Continuous fun p : S.W × Ambient d => S.F p.1 (((S.F p.1).symm p.2).1,0) :=
  S.tangent_cont _ S.inverseTangent

def comparison (w : S.W) :
    (stabilized A (j+extra d)).Fiber (S.label w) →ₗ[ℝ] Ambient (d+extra d) :=
  (combine d).toLinearMap.comp
    (((Exchange.lift (S.F w) (S.tangent w).subtype (S.k w)).prodMap
      (LinearMap.id (R := ℝ) (M := Ambient d))).comp
      (((encode d j A (S.label w)).symm.trans
        (LinearEquiv.prodAssoc ℝ _ _ _).symm).toLinearMap))

theorem comparison_apply (w : S.W) (b v u) :
    S.comparison w (encode d j A (S.label w) (b,v,u)) =
    combine d (Exchange.lift (S.F w) (S.tangent w).subtype (S.k w) (b,v),u) := by
  simp [comparison]
  exact ⟨rfl,rfl⟩

theorem injective (w : S.W) : Function.Injective (S.comparison w) := by
  intro x y h
  obtain ⟨⟨b,v,u⟩,rfl⟩ := (encode d j A (S.label w)).surjective x
  obtain ⟨⟨c,t,s⟩,rfl⟩ := (encode d j A (S.label w)).surjective y
  rw [comparison_apply,comparison_apply] at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((combine d).injective h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Exchange.injective _ _ _ h₁)
  rw [h₂]

theorem normal (w : S.W) (z : Ambient (d+extra d)) :
    z ∈ LinearMap.range (S.comparison w) ↔
    ∀ a ∈ (S.tangent w).map (pad d (extra d)).toLinearMap, dot a z = 0 := by
  obtain ⟨⟨⟨x,y⟩,u⟩,rfl⟩ := (combine d).surjective z
  have eq (a : Ambient d) : dot (pad d (extra d) a) (combine d ((x,y),u)) = dot a x :=
    dot_extend a x (copies d (y,u))
  rw [show (∀ a ∈ (S.tangent w).map (pad d (extra d)).toLinearMap,
      dot a (combine d ((x,y),u)) = 0) ↔ S.k w x = 0 by
    rw [S.ker]
    constructor
    · intro h a ha
      exact (eq a).symm.trans (h _ ⟨a,ha,rfl⟩)
    · rintro h _ ⟨a,ha,rfl⟩
      exact (eq a).trans (h a ha)]
  have h := Exchange.range (S.F w) (S.tangent w).subtype (S.k w) (S.left w) (x,y)
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨⟨b,t,s⟩,rfl⟩ := (encode d j A (S.label w)).surjective v
    rw [comparison_apply] at hv
    exact h.mp ⟨(b,t),(Prod.mk.inj ((combine d).injective hv)).1⟩
  · intro hx
    obtain ⟨⟨b,t⟩,hb⟩ := h.mpr hx
    exact ⟨encode d j A (S.label w) (b,t,u),by rw [comparison_apply,hb]⟩

/-- Exact agreement, including the ordered stabilization coordinates,
whenever the formal tangent and projection already agree with the actual ones. -/
def Aligned (w : S.W) : Prop :=
  (∀ t : S.tangent w, t.val = S.F w (t,0)) ∧
    ∀ u, S.k w u = ((S.F w).symm u).1

/-- When the given splitting is the derivative plus orthogonal
normal columns, the orthogonal projector recovers the given split. -/
theorem aligned_of_normal (w : S.W)
    (ht : ∀ t : S.tangent w, t.val = S.F w (t,0))
    (hn : ∀ b, ∀ a ∈ S.tangent w, dot a (S.F w (0,b)) = 0) :
    S.Aligned w := by
  refine ⟨ht,?_⟩
  intro v
  obtain ⟨⟨t,b⟩,rfl⟩ := (S.F w).surjective v
  rw [LinearEquiv.symm_apply_apply]
  have he : S.F w (t,b) = t.val + S.F w (0,b) := by
    rw [ht,← map_add]
    simp
  rw [he,map_add,(S.ker _ _).mpr (hn b),add_zero]
  exact S.left w t

theorem aligned_comparison (w : S.W) (h : S.Aligned w)
    (b : A.bundle.Fiber (S.label w)) (a : Coord j) (c : Coord (extra d)) :
    S.comparison w (NormalMapSpec.block A _ (S.label w) (b,Fin.append a c)) =
      Padding.extend d _ (S.F w (0,b,a),c) := by
  obtain ⟨⟨v,u⟩,rfl⟩ := (copies d).surjective c
  change S.comparison w (encode d j A _ ((b,a),v,u)) = _
  rw [comparison_apply,Exchange.relative _ _ _ h.1 h.2]
  rfl

abbrev base := (stabilized A (j+extra d)).pullback S.label

theorem comparison_continuous :
    Continuous fun p : S.base.Total => S.comparison (S.base.proj p) (S.base.vector p) := by
  let w := S.base.proj
  let a := fun p : S.base.Total =>
    (encode d j A (S.label (w p))).symm (S.base.vector p)
  have hw : Continuous w := TOP05.Transport.proj_cont _
  have hc : Continuous (fun p => (S.F (w p) (0,(a p).1),(a p).2)) := S.columns
  have hv := hc.snd.fst
  have h := Exchange.continuous (fun p => S.F (w p))
    (fun p => (S.tangent (w p)).subtype) (fun p => S.k (w p))
    (fun p => (a p).1) (fun p => (a p).2.1) hc.fst hv
    (S.projection.comp (hw.prodMk hv))
    (fun _ h => S.proj.comp (hw.prodMk h))
    (fun _ h => S.tangentPart.comp (hw.prodMk h))
  exact (combine d).toContinuousLinearEquiv.continuous.comp (h.prodMk hc.snd.snd)

def homeo : S.W ≃ₜ (pad d (extra d) '' S.W) :=
  (embedding d (extra d)).homeomorphImage S.W

theorem homeo_val (x : S.W) : (S.homeo x).val = pad d (extra d) x.val := rfl

theorem inverse_val (x : ↥(pad d (extra d) '' S.W)) :
    pad d (extra d) (S.homeo.symm x).val = x.val :=
  congrArg Subtype.val (S.homeo.apply_symm_apply x)

theorem height (x : ↥(pad d (extra d) '' S.W)) :
    (S.homeo.symm x).val.1 = x.val.1 := congrArg Prod.fst (S.inverse_val x)

theorem pull_rebase {Z W U : Type} [TopologicalSpace Z] [TopologicalSpace W]
    [TopologicalSpace U] (V : TOP05.PlaneBundle ℝ X) (g : C(W,X)) (f : C(Z,W))
    (l : ∀ w, V.Fiber (g w) → U)
    (hl : Continuous (fun p : (V.pullback g).Total =>
      l ((V.pullback g).proj p) ((V.pullback g).vector p))) :
    Continuous (fun p : (V.pullback (g.comp f)).Total =>
      let B := V.pullback (g.comp f)
      l (f (B.proj p)) (B.vector p)) := by
  let B := V.pullback (g.comp f)
  have hc := TOP05.Transport.proj_cont B
  have hv := (TOP05.Transport.pull_cont V (g.comp f) B.proj hc B.vector).mp
    (TOP05.Transport.taut B)
  have ht := (TOP05.Transport.pull_cont V g (f ∘ B.proj)
    (f.continuous.comp hc) B.vector).mpr hv
  apply (hl.comp ht).congr
  intro p
  rfl

open scoped Classical in
def trace : NormalMapSpec.Trace n A where
  d := d+extra d
  j := j+extra d
  size x := by rw [S.size x]; simp only [Nat.add_assoc]
  evenRank x := by
    rw [← Nat.add_assoc]
    exact (S.evenRank x).add ⟨d+1,rfl⟩
  emptyStage h := by
    obtain ⟨he,hj⟩ := S.emptyStage h
    exact ⟨by omega,hj.add ⟨d+1,rfl⟩⟩
  W := pad d (extra d) '' S.W
  compact := S.compact.image (pad _ _).continuous
  slab x := (S.height x) ▸ S.slab (S.homeo.symm x)
  side := S.homeo.symm ⁻¹' S.side
  closedSide := S.closedSide.preimage S.homeo.symm.continuous
  tangent x := (S.tangent (S.homeo.symm x)).map (pad d (extra d)).toLinearMap
  smooth x := by
    have h := patch (S.smooth (S.homeo.symm x)) (extra d)
    rw [S.inverse_val,S.height] at h
    exact h
  label := S.label.comp ⟨S.homeo.symm,S.homeo.symm.continuous⟩
  lift x := S.comparison (S.homeo.symm x)
  injective x := S.injective _
  normal x := S.normal _
  continuous := pull_rebase (stabilized A _) S.label ⟨S.homeo.symm,S.homeo.symm.continuous⟩
    (fun w => S.comparison w) S.comparison_continuous

end Formal

open JointTopology TOP05 TOP05.BordismSpec

def sameIso (V : PlaneBundle ℝ X) : V.Iso V where
  hom := ⟨fun _ => LinearMap.id,TOP05.Transport.taut V⟩
  inv := ⟨fun _ => LinearMap.id,TOP05.Transport.taut V⟩
  left _ _ := rfl
  right _ _ := rfl

def unchanged (A : Oriented X) (s : ℕ) : StableIso A A where
  left := s
  right := s
  iso := sameIso _
  oriented x := by
    refine ⟨rfl,?_⟩
    let b := blockFrame A s x
    have he : (b.map (TOP05.Transport.fiberIso (sameIso (stabilized A s)) x)).reindex
        ((finSumFinEquiv.trans (finCongr rfl)).trans finSumFinEquiv.symm) = b := by
      ext i
      rw [Module.Basis.reindex_apply,Module.Basis.map_apply]
      change b _ = b i
      congr 1
      simp
    change chartSign A x = polarity (b.toMatrix _).det * chartSign A x
    rw [he]
    change chartSign A x = polarity (b.toMatrix b).det * chartSign A x
    rw [Module.Basis.toMatrix_self,Matrix.det_one]
    simp [polarity]

theorem append_resize {a b c e : ℕ} (h : a+b=c) (v : Coord a) (u : Coord b) (w : Coord e) :
    resize (show a+(b+e)=c+e by omega) (Fin.append v (Fin.append u w)) =
      Fin.append (resize h (Fin.append v u)) w := by
  subst c
  exact (Fin.append_assoc v u w).symm

theorem append_zero {a b : ℕ} : Fin.append (0 : Coord a) (0 : Coord b) = 0 := by
  funext i
  cases i using Fin.addCases <;> simp

namespace Formal
variable (S : Formal n d j A) (R : Representative n A) (t : ℝ)

/-- On a product end only the original spatial formula is needed.
The extra pair of ambient spaces will be inserted automatically. -/
structure End where
  padSize : ℕ
  even : Even padSize
  stage : R.b.extra + padSize = j
  spatial : R.b.ambient + padSize = d
  width : ℝ
  small : 0 < width ∧ width < 1/2
  full : ∀ w : S.W, |w.val.1 - t| < width →
    ∃ x, w.val.2 = resize spatial (Fin.append (R.b.emb x) (0 : Coord padSize))
  product : ∀ h ∈ Set.Icc (0 : ℝ) 1, |h - t| < width → ∀ x : R.M,
    ∃ w : S.W, w.val = (h,resize spatial (Fin.append (R.b.emb x) (0 : Coord padSize))) ∧
      S.label w = R.f x ∧ (w ∈ S.side ↔ x ∈ bd R.M) ∧ S.Aligned w ∧
      ∀ (v : A.bundle.Fiber (R.f x)) (a : Coord R.b.extra) (c : Coord padSize),
        ∃ u : A.bundle.Fiber (S.label w), HEq u v ∧
          S.F w (0,u,resize stage (Fin.append a c)) = (0,resize spatial (Fin.append
            ((R.b.iso x).symm (NormalMapSpec.block A R.b.extra (R.f x) (v,a))).val c))

variable {S R t}

lemma block_heq {x y : X} (h : x = y) {u : A.bundle.Fiber x} {v : A.bundle.Fiber y}
    (hv : HEq u v) {l : ℕ} (a : Coord l) :
    HEq (NormalMapSpec.block A l x (u,a)) (NormalMapSpec.block A l y (v,a)) := by
  subst y
  cases eq_of_heq hv
  rfl

namespace End
variable (C : S.End R t)

theorem spaceEq : R.b.ambient + (C.padSize + extra d) = d + extra d :=
  (Nat.add_assoc ..).symm.trans (congrArg (· + extra d) C.spatial)

theorem stageEq : R.b.extra + (C.padSize + extra d) = j + extra d :=
  (Nat.add_assoc ..).symm.trans (congrArg (· + extra d) C.stage)

theorem padded_full (C : S.End R t) (w : S.trace.W) (h : |w.val.1 - t| < C.width) :
    ∃ x, w.val.2 = resize C.spaceEq
      (Fin.append (R.b.emb x) (0 : Coord (C.padSize+extra d))) := by
  obtain ⟨x,hx⟩ := C.full (S.homeo.symm w) (by rw [S.height]; exact h)
  refine ⟨x,?_⟩
  have he := congrArg Prod.snd (S.inverse_val w)
  rw [pad_apply] at he
  change Fin.append (S.homeo.symm w).val.2 (0 : Coord (extra d)) = w.val.2 at he
  rw [← he,hx,← append_zero (a := C.padSize) (b := extra d),append_resize C.spatial]

theorem padded_product (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) (hc : |h-t| < C.width)
    (x : R.M) :
    ∃ w : S.trace.W, w.val = (h,resize C.spaceEq
      (Fin.append (R.b.emb x) (0 : Coord (C.padSize + extra d)))) ∧
      S.trace.label w = R.f x ∧ (w ∈ S.trace.side ↔ x ∈ bd R.M) ∧
      ∀ (v : A.bundle.Fiber (R.f x)) (a : Coord R.b.extra) (c : Coord (C.padSize+extra d)),
        ∃ u : (stabilized A (j+extra d)).Fiber (S.trace.label w),
          HEq u (NormalMapSpec.block A (j+extra d) (R.f x)
            (v,resize C.stageEq (Fin.append a c))) ∧
          S.trace.lift w u = (0,resize C.spaceEq (Fin.append
            ((R.b.iso x).symm (NormalMapSpec.block A R.b.extra (R.f x) (v,a))).val c)) := by
  obtain ⟨w,hw,hl,hs,ha,hf⟩ := C.product h hh hc x
  refine ⟨S.homeo w,?_,?_,?_,?_⟩
  · change (S.homeo w).val = _
    rw [homeo_val,pad_apply,hw,← append_zero (a := C.padSize) (b := extra d),
      append_resize C.spatial]
  · change S.label (S.homeo.symm (S.homeo w)) = _
    rwa [S.homeo.symm_apply_apply]
  · change S.homeo.symm (S.homeo w) ∈ S.side ↔ _
    rwa [S.homeo.symm_apply_apply]
  · intro v a c
    obtain ⟨⟨b,e⟩,rfl⟩ := (append C.padSize (extra d)).surjective c
    change ∃ u : (stabilized A (j+extra d)).Fiber (S.label (S.homeo.symm (S.homeo w))),
      HEq u (NormalMapSpec.block A _ (R.f x)
        (v,resize C.stageEq (Fin.append a (Fin.append b e)))) ∧
      S.comparison (S.homeo.symm (S.homeo w)) u = (0,resize C.spaceEq (Fin.append
        ((R.b.iso x).symm (NormalMapSpec.block A R.b.extra (R.f x) (v,a))).val
        (Fin.append b e)))
    rw [S.homeo.symm_apply_apply,append_resize C.stage,append_resize C.spatial]
    obtain ⟨u,hu,he⟩ := hf v a b
    refine ⟨_,block_heq (A := A) hl hu _,?_⟩
    rw [S.aligned_comparison w ha,he]
    rfl

def collar : NormalMapSpec.Collar S.trace R t where
  transport := unchanged A (j+extra d)
  pad := C.padSize + extra d
  evenPad := C.even.add ⟨d+1,rfl⟩
  sourceStage := rfl
  endStage := C.stageEq
  spatial := C.spaceEq
  width := C.width
  small := C.small
  full := C.padded_full
  product := C.padded_product

end End

def bordism {L : Representative n A} (c : S.End R 0) (b : S.End L 1) :
    FixedBordism R L where
  T := S.trace
  bottom := c.collar
  top := b.collar
  initial := ⟨rfl,fun _ _ => HEq.rfl⟩
  terminal := ⟨rfl,fun _ _ => HEq.rfl⟩

/-- The comparison along the old side uses the actual product
trivialization on a neighborhood, including both corners. -/
def Stationary (S : Formal n d j A) : Prop :=
  ∃ U : Set S.W, IsOpen U ∧ S.side ⊆ U ∧
    ∀ p ∈ U, S.Aligned p ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ U,
        q.val = (t,p.val.2) ∧ (p ∈ S.side ↔ q ∈ S.side) ∧ S.label q = S.label p ∧
        ∀ (v : A.bundle.Fiber (S.label p)) (a : Coord j),
          ∃ u : A.bundle.Fiber (S.label q), HEq u v ∧
            S.F q (0,u,a) = S.F p (0,v,a) ∧ (S.F p (0,v,a)).1 = 0

theorem stationary_with_top {L : Representative n A} (c : S.End R 0)
    (b : NormalMapSpec.Collar S.trace L 1) (hb : IdentityTransport b.transport)
    (h : S.Stationary) : StationarySide (R := R) (S := L)
      ⟨⟨S.trace,c.collar,b⟩,⟨rfl,fun _ _ => HEq.rfl⟩,hb⟩ := by
  obtain ⟨U,ho,hs,h⟩ := h
  refine ⟨S.homeo.symm ⁻¹' U,ho.preimage S.homeo.symm.continuous,
    fun _ h => hs h,?_⟩
  intro p hp t ht
  let r := S.homeo.symm p
  obtain ⟨hr,hts⟩ := h r hp
  obtain ⟨q,hq,eq,side,lab,normal⟩ := hts t ht
  have ha := (h q hq).1
  refine ⟨S.homeo q,?_,?_,?_,?_,?_⟩
  · change S.homeo.symm (S.homeo q) ∈ U
    rwa [S.homeo.symm_apply_apply]
  · change (S.homeo q).val = (t,p.val.2)
    have he : Fin.append r.val.2 (0 : Coord (extra d)) = p.val.2 :=
      congrArg Prod.snd (S.inverse_val p)
    rw [homeo_val,pad_apply,eq,← he]
  · change r ∈ S.side ↔ S.homeo.symm (S.homeo q) ∈ S.side
    rwa [S.homeo.symm_apply_apply]
  · change S.label (S.homeo.symm (S.homeo q)) = S.label r
    rwa [S.homeo.symm_apply_apply]
  · change ∀ v : (stabilized A (j+extra d)).Fiber (S.label r),
      ∃ u : (stabilized A (j+extra d)).Fiber (S.label (S.homeo.symm (S.homeo q))),
        HEq u v ∧ S.comparison (S.homeo.symm (S.homeo q)) u = S.comparison r v ∧
          (S.comparison r v).1 = 0
    rw [S.homeo.symm_apply_apply]
    intro v
    obtain ⟨⟨v,a⟩,rfl⟩ := (NormalMapSpec.block A _ _).surjective v
    obtain ⟨⟨a,z⟩,rfl⟩ := (append j (extra d)).surjective a
    obtain ⟨u,hu,he,h0⟩ := normal v a
    refine ⟨_,block_heq (A := A) lab hu _,?_⟩
    change S.comparison q (NormalMapSpec.block A _ _ (u,Fin.append a z)) =
      S.comparison r (NormalMapSpec.block A _ _ (v,Fin.append a z)) ∧
      (S.comparison r (NormalMapSpec.block A _ _ (v,Fin.append a z))).1 = _
    rw [S.aligned_comparison q ha,S.aligned_comparison r hr,he]
    exact ⟨rfl,h0⟩

theorem stationary {L : Representative n A} (c : S.End R 0) (b : S.End L 1)
    (h : S.Stationary) : StationarySide (bordism c b) :=
  stationary_with_top c b.collar ⟨rfl,fun _ _ => HEq.rfl⟩ h

end Formal
end Stabilization

variable {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
  (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r) (E : Extension R A)

abbrev traceLabel := SurgeryProductModel.label R A E

theorem traceLabel_glued : Glued R A E (traceLabel R A E) :=
  ⟨fun _ _ => rfl,fun _ => rfl⟩

theorem label_unique {f : C(Surgery.Trace A,X)} (h : Glued R A E f) :
    f = traceLabel R A E := by
  apply ContinuousMap.ext
  intro x
  induction x using Quot.ind with
  | _ u =>
    cases u with
    | inl a => exact h.1 a.1 a.2
    | inr b => exact h.2 b

theorem label_side (x : R.rep.M) (hx : x ∈ bd R.rep.M) (t : unitInterval) :
    traceLabel R A E (Surgery.cylinder A (x,t)) ∈ Y :=
  R.degree.1 hx

section Transfer
open P202Specs.RelativeSingularChains
variable {W U : TopCat.{0}} {S : Set W}

abbrev imageChain (f : U ⟶ X) (c : Chains ℤ U n) : Chains ℤ X n :=
  ((chainMap ℤ ℤ f).f n).hom c

lemma imageChain_comp (i : U ⟶ W) (f : W ⟶ X) (c : Chains ℤ U n) :
    imageChain (i ≫ f) c = imageChain f (imageChain i c) := by
  unfold imageChain chainMap
  rw [Functor.map_comp]
  rfl

/-- A trace chain is needed only modulo its vertical face. Its image
gives a relation in the target relative chain complex. -/
theorem trace_relation (F : W ⟶ X) (h : Set.MapsTo F S Y)
    (a b : Chains ℤ W n) (u : Rel W S (n+1))
    (hu : diff W S n u = π W S n (b-a)) :
    diff X Y n (push F h (n+1) u) =
      π X Y n (imageChain F b - imageChain F a) := by
  let k : (⟨W,S⟩ : Pair) ⟶ (⟨X,Y⟩ : Pair) := ⟨F,h⟩
  have hc : diff X Y n (push F h (n+1) u) = push F h n (diff W S n u) :=
    congrArg (fun g => g u) ((relativeMap (chainFunctor ℤ ℤ) k).comm (n+1) n)
  rw [hc,hu]
  have hsub : imageChain F (b-a) = imageChain F b - imageChain F a :=
    map_sub ((chainMap ℤ ℤ F).f n).hom b a
  rw [← hsub]
  exact congrArg (fun g => g.f n (b-a)) (projection_map (chainFunctor ℤ ℤ) k)

/-- A chain on X differing from a relative cycle by a relative boundary
is a cycle representing the same class, including in degree zero. -/
theorem homologous_cycle (a : cycles Y n) (b : Chains ℤ X n) (u : Rel X Y (n+1))
    (hu : diff X Y n u = π X Y n (b-a.val)) :
    ∃ c : cycles Y n, cls c = cls a ∧ c.val = b := by
  have hb : b ∈ cycles Y n := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      have hπ (v : Chains ℤ X (n+1)) :
          diff X Y n (π X Y (n+1) v) = π X Y n (boundary ℤ ℤ X n v) :=
        congrArg (fun g => g v) ((projection (chainFunctor ℤ ℤ) ⟨X,Y⟩).comm (n+1) n)
      have hd : diff X Y n (diff X Y (n+1) u) = 0 :=
        congrArg (fun g => g u) ((nonnegative ℤ ℤ ⟨X,Y⟩).d_comp_d (n+2) (n+1) n)
      have ha : π X Y n (boundary ℤ ℤ X n a.val) = 0 := a.property
      rw [hu,hπ,map_sub,map_sub,ha,sub_zero] at hd
      exact hd
  refine ⟨⟨b,hb⟩,?_,rfl⟩
  apply (Submodule.Quotient.eq (nullCycles Y _)).mpr
  exact ⟨u,hu⟩

/-- Quotienting the oriented boundary formula kills an arbitrary chain on
the vertical boundary. No assumptions on the boundary of that chain are
needed at its corners. -/
theorem project_boundary (c : Chains ℤ W (n+1)) (a b : Chains ℤ W n)
    (s : Chains ℤ (TopCat.of S) n)
    (hc : boundary ℤ ℤ W n c = b-a + imageChain (X := W) (Pair.inclusion ⟨W,S⟩) s) :
    diff W S n (π W S (n+1) c) = π W S n (b-a) := by
  have hd : diff W S n (π W S (n+1) c) = π W S n (boundary ℤ ℤ W n c) :=
    congrArg (fun g => g c) ((projection (chainFunctor ℤ ℤ) ⟨W,S⟩).comm (n+1) n)
  have hz : π W S n (imageChain (X := W) (Pair.inclusion ⟨W,S⟩) s) = 0 :=
    congrArg (fun g => g.f n s)
      (CategoryTheory.Limits.cokernel.condition
        (P202Specs.RelativeSingularChains.inclusion (chainFunctor ℤ ℤ) ⟨W,S⟩))
  rw [hd,hc,map_add,hz,add_zero]

end Transfer

variable {R A} {L : Representative n R.ξ} {w : FixedBordism R.rep L}
  {G : Germs A} {P : Presentation A G} {f : C(Surgery.Trace A,X)}

theorem side_label (E : Extension R A) (hf : Glued R A E f)
    (hw : Realizes R A P f L w) : Set.MapsTo w.T.label w.T.side Y := by
  obtain ⟨_,j,e,_,_,_,_,hs,⟨H⟩⟩ := hw
  intro a ha
  obtain ⟨b,rfl⟩ := e.surjective a
  have hb : b ∈ e ⁻¹' w.T.side := ha
  have h := (H.eq_fst 1 (Set.mem_union_right _ hb))
  rw [hs] at hb
  obtain ⟨⟨x,t⟩,hx,rfl⟩ := hb
  rw [H.apply_one] at h
  change w.T.label (e _) = f _ at h
  rw [h,hf.1]
  exact R.degree.1 hx

section EndMaps

variable {B : NormalSpec.Oriented X} {T : NormalMapSpec.Trace n B}
  {U : Representative n B} {t : ℝ} (c : NormalMapSpec.Collar T U t)

theorem end_mem (ht : t ∈ Set.Icc (0:ℝ) 1) (x : U.M) :
    atEnd c x ∈ T.W := by
  obtain ⟨a,ha,_⟩ := c.product t ht (by simpa using c.small.1) x
  exact Set.mem_of_eq_of_mem ha.symm a.property

def inclusion (ht : t ∈ Set.Icc (0:ℝ) 1) : space U.M ⟶ TopCat.of T.W :=
  TopCat.ofHom ⟨fun x => ⟨atEnd c x, end_mem c ht x⟩, by
    have he : Continuous U.b.emb := U.b.regular.1.continuous
    apply Continuous.subtype_mk
    apply continuous_const.prodMk
    apply continuous_pi
    intro i
    unfold TOP05.BordismSpec.resize
    simp only [Function.comp_apply]
    generalize Fin.cast c.spatial.symm i = k
    refine Fin.addCases ?_ ?_ k
    · intro j
      simp only [Fin.append_left]
      exact (continuous_apply j).comp he
    · intro j
      simp only [Fin.append_right]
      exact continuous_const⟩

theorem inclusion_spec (ht : t ∈ Set.Icc (0:ℝ) 1) :
    inclusion c ht ≫ TopCat.ofHom T.label = TopCat.ofHom U.f ∧
    Set.MapsTo (inclusion c ht) (bd U.M) T.side := by
  have aux (x : U.M) : T.label (inclusion c ht x) = U.f x ∧
      (inclusion c ht x ∈ T.side ↔ x ∈ bd U.M) := by
    obtain ⟨a,ha,hf,hs,_⟩ := c.product t ht (by simpa using c.small.1) x
    rw [show inclusion c ht x = a from Subtype.ext ha.symm]
    exact ⟨hf,hs⟩
  exact ⟨TopCat.ext fun x => (aux x).1,fun x hx => (aux x).2.mpr hx⟩

end EndMaps

/-- The outgoing fundamental chain minus the incoming chain is a
boundary modulo the old side. The incoming representative is arbitrary. -/
def EndRelation (w : FixedBordism R.rep L) : Prop :=
  ∀ a : cycles (X := space R.rep.M) (bd R.rep.M) n, cls a = R.rep.z →
    ∃ b : cycles (X := space L.M) (bd L.M) n, cls b = L.z ∧
    ∃ u : Rel (TopCat.of w.T.W) w.T.side (n+1),
      diff (TopCat.of w.T.W) w.T.side n u =
        π (TopCat.of w.T.W) w.T.side n
          (imageChain (inclusion w.top (by simp)) b.val -
           imageChain (inclusion w.bottom (by simp)) a.val)

/-- One pair of representative cycles suffices. Correct a change of the
incoming cycle by subtracting the image of its bounding chain. -/
theorem endRelation_of_cycles
    (a : cycles (X := space R.rep.M) (bd R.rep.M) n) (ha : cls a = R.rep.z)
    (b : cycles (X := space L.M) (bd L.M) n) (hb : cls b = L.z)
    (u : Rel (TopCat.of w.T.W) w.T.side (n+1))
    (hu : diff (TopCat.of w.T.W) w.T.side n u =
        π (TopCat.of w.T.W) w.T.side n
          (imageChain (inclusion w.top (by simp)) b.val -
           imageChain (inclusion w.bottom (by simp)) a.val)) :
    EndRelation (R := R) w := by
  intro c hc
  have h : c - a ∈ nullCycles (X := space R.rep.M) (bd R.rep.M) n :=
    (Submodule.Quotient.eq _).mp (hc.trans ha.symm)
  obtain ⟨v,hv⟩ := h
  have hi := (inclusion_spec w.bottom (by simp)).2
  have hd := trace_relation (inclusion w.bottom (by simp)) hi a.val c.val v hv
  refine ⟨b,hb,u - push _ hi (n+1) v,?_⟩
  rw [map_sub,hu,hd,← map_sub]
  congr 1
  abel

theorem degree_of_relation (E : Extension R A) (hf : Glued R A E f)
    (hw : Realizes R A P f L w) (hr : EndRelation (R := R) w) :
    pairDegreeOne (X := space L.M) (Y := X) (A := bd L.M) (B := Y)
      (TopCat.ofHom L.f) L.z z := by
  have hs := side_label E hf hw
  obtain ⟨e,ht⟩ := inclusion_spec w.top (by simp)
  obtain ⟨i,_⟩ := inclusion_spec w.bottom (by simp)
  refine ⟨?_,?_⟩
  · rw [← e]
    exact hs.comp ht
  obtain ⟨a,d,ha,hd,had⟩ := R.degree.2
  obtain ⟨b,hb,u,hu⟩ := hr a ha
  have h := trace_relation (TopCat.ofHom w.T.label) hs _ _ u hu
  rw [← imageChain_comp,← imageChain_comp,e,i] at h
  change imageChain (TopCat.ofHom R.rep.f) a.val = d.val at had
  rw [had] at h
  obtain ⟨c,hc,he⟩ := homologous_cycle d _ _ h
  exact ⟨b,c,hb,hc.trans hd,he.symm⟩

/-- Package the resulting end and the same trace in the pair bordism
interface, retaining the fixed target bundle. -/
theorem pair_bordism_of_relation (E : Extension R A) (hf : Glued R A E f)
    (hw : Realizes R A P f L w) (hr : EndRelation (R := R) w) :
    ∃ (S : NormalMapSpec.PairMap Y n z) (v : PairBordism R S),
      S.ξ = R.ξ ∧ HEq S.rep L ∧ v.T = w.T := by
  let S : NormalMapSpec.PairMap Y n z := ⟨R.ξ,L,degree_of_relation E hf hw hr⟩
  exact ⟨S,⟨w.toBordism,fun _ h => side_label E hf hw h⟩,rfl,HEq.rfl,rfl⟩

section Indices

theorem both_indices {M : Geometry.Space} (a : Datum M p r)
    {g : Germs a} (P : Presentation a g) : Indices a P := by
  obtain ⟨b,H,Q,e,_,_,hc,he,_⟩ := dualHandle a g P
  let t := Q.body.trans (e.toHomeomorph.trans P.body.symm)
  refine ⟨relativeCell a,b,t,hc,?_,relativeCell b⟩
  intro x
  apply P.body.injective
  exact (P.body.apply_symm_apply _).trans (he x)

theorem rounded_indices {M : Geometry.Space} (a : Datum M p r) :
    ∃ (g : Germs a) (P : Presentation a g),
      Nonempty (Rounding.Ends g P) ∧ Indices a P := by
  obtain ⟨g,P,h⟩ := (IndexGeometry.TOP08.Rounding.realization a).1
  exact ⟨g,P,h,both_indices a P⟩

end Indices

section Markings
open Stabilization TOP05.BordismSpec
variable {d j : ℕ}

def Stabilization.Formal.End.position {A : Oriented X} {S : Formal n d j A}
    {R : Representative n A} {t : ℝ} (c : S.End R t) (x : R.M) : Ambient d :=
  (t,resize c.spatial (Fin.append (R.b.emb x) (0 : Coord c.padSize)))

theorem pad_position {A : Oriented X} {S : Formal n d j A}
    {R : Representative n A} {t : ℝ} (c : S.End R t) (x : R.M) :
    Padding.pad d (extra d) (c.position x) = atEnd c.collar x := by
  change (t, Fin.append (resize c.spatial (Fin.append (R.b.emb x) (0 : Coord c.padSize)))
    (0 : Coord (extra d))) =
    (t,resize c.spaceEq (Fin.append (R.b.emb x) (0 : Coord (c.padSize+extra d))))
  rw [← append_zero (a := c.padSize) (b := extra d),append_resize c.spatial]

abbrev oldSide {M : Geometry.Space} (a : Datum M p r) := SurgeryTopCollar.oldSide a

end Markings

end IndexGeometry.TOP08.Surgery.Normal

namespace IndexGeometry.TOP08.Surgery.Normal
open NormalSpec NormalMapSpec PDSpec
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Stabilization.Formal
variable {d j n : ℕ} {X : TopCat.{0}} {A : Oriented X} (S : Formal n d j A)

/-- A self-map along product lines leaves the actual tangent subspaces
unchanged. The bundle and label are both pulled back by the very same map. -/
def shift (r : C(S.W,S.W)) (h : ∀ p, S.tangent p = S.tangent (r p)) :
    Formal n d j A where
  size := S.size
  evenRank := S.evenRank
  emptyStage := S.emptyStage
  W := S.W
  compact := S.compact
  slab := S.slab
  side := S.side
  closedSide := S.closedSide
  tangent := S.tangent
  smooth := S.smooth
  label := S.label.comp r
  F w := ((LinearEquiv.ofEq _ _ (h w)).prodCongr
    (LinearEquiv.refl ℝ _)).trans (S.F (r w))
  inverseTangent := S.inverseTangent.comp
    ((r.continuous.comp continuous_fst).prodMk continuous_snd)
  forwardTangent := by
    let g := fun p : {q : S.W × Ambient d // q.2 ∈ S.tangent q.1} =>
      (⟨(r p.val.1,p.val.2),by
        change p.val.2 ∈ S.tangent (r p.val.1)
        rw [← h]
        exact p.property⟩ : {q : S.W × Ambient d // q.2 ∈ S.tangent q.1})
    have hg : Continuous g := ((r.continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _
    exact S.forwardTangent.comp hg
  columns := pull_rebase (stabilized A (j+extra d)) S.label r
    (fun w v =>
      let a := (encode d j A (S.label w)).symm v
      (S.F w (0,a.1),a.2)) S.columns

/-- The interval near either end is straight in the embedding, with
constant tangent plane. The side includes the corners on both levels. -/
structure Strip where
  width : ℝ
  pos : 0 < width
  small : width < 1/2
  product : ∀ p : S.W, ∀ t ∈ Set.Icc (0:ℝ) 1,
    (p.val.1 ≤ width ∧ t ≤ width) ∨ (1-width ≤ p.val.1 ∧ 1-width ≤ t) →
    ∃ q : S.W, q.val = (t,p.val.2) ∧ S.tangent p = S.tangent q ∧
      (p ∈ S.side ↔ q ∈ S.side)

namespace Strip
variable {S} (C : S.Strip)

/-- Collapse a half-width and use slope two on the remaining half. -/
def time (u : unitInterval) (t : ℝ) :=
  t + u.val * (min t (max 0 (2*t-C.width)) - t +
    min (1-t) (max 0 (t-1+C.width)))

theorem bottom (t : ℝ) (ht : 0 ≤ t) (h : t ≤ C.width / 2) :
    C.time 1 t = 0 := by
  have := C.small
  rw [time,max_eq_left (by linarith : 2*t-C.width ≤ 0),min_eq_right ht,
    max_eq_left (by linarith : t-1+C.width ≤ 0),min_eq_right (by linarith : 0 ≤ 1-t)]
  simp

theorem top (t : ℝ) (_ht : t ≤ 1) (h : 1-C.width / 2 ≤ t) :
    C.time 1 t = 1 := by
  have := C.small
  rw [time,min_eq_left (le_max_of_le_right (by linarith : t ≤ 2*t-C.width)),
    min_eq_left (le_max_of_le_right (by linarith : 1-t ≤ t-1+C.width))]
  simp

theorem cases_time (u : unitInterval) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    C.time u t = t ∨
    (C.time u t ∈ Set.Icc (0:ℝ) 1 ∧
      ((t ≤ C.width ∧ C.time u t ≤ C.width) ∨
       (1-C.width ≤ t ∧ 1-C.width ≤ C.time u t))) := by
  have hu := u.property.1
  have hv := u.property.2
  have hs := C.small
  obtain ⟨ha,hb⟩ := ht
  unfold time
  by_cases h : t ≤ C.width
  · rw [max_eq_left (by linarith : t-1+C.width ≤ 0),
      min_eq_right (by linarith : 0 ≤ 1-t),add_zero]
    let a := min t (max 0 (2*t-C.width))
    have h0 : 0 ≤ a := le_min ha (le_max_left ..)
    have h1 : a ≤ t := min_le_left ..
    have h2 : 0 ≤ t + u.val * (a-t) := by nlinarith
    have h3 : t + u.val * (a-t) ≤ t := by nlinarith
    exact .inr ⟨⟨h2,h3.trans hb⟩,.inl ⟨h,h3.trans h⟩⟩
  rw [min_eq_left (le_max_of_le_right (by linarith : t ≤ 2*t-C.width)),sub_self,zero_add]
  by_cases k : 1-C.width ≤ t
  · let a := min (1-t) (max 0 (t-1+C.width))
    have h0 : 0 ≤ a := le_min (by linarith) (le_max_left ..)
    have h1 : a ≤ 1-t := min_le_left ..
    have h2 : t ≤ t + u.val * a := by nlinarith
    have h3 : t + u.val * a ≤ 1 := by nlinarith
    exact .inr ⟨⟨ha.trans h2,h3⟩,.inr ⟨k,k.trans h2⟩⟩
  rw [max_eq_left (by linarith : t-1+C.width ≤ 0),
    min_eq_right (by linarith : 0 ≤ 1-t)]
  simp

theorem move (u : unitInterval) (p : S.W) :
    ∃ q : S.W, q.val = (C.time u p.val.1,p.val.2) ∧ S.tangent p = S.tangent q ∧
      (p ∈ S.side ↔ q ∈ S.side) := by
  rcases C.cases_time u _ (S.slab p) with h|⟨h,k⟩
  · exact ⟨p,by rw [h],rfl,Iff.rfl⟩
  · exact C.product p _ h k

def motion : C(unitInterval × S.W,S.W) where
  toFun x := (C.move x.1 x.2).choose
  continuous_toFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    have h : Continuous fun x : unitInterval × S.W =>
        (C.time x.1 x.2.val.1,x.2.val.2) := by
      unfold time
      fun_prop
    exact h.congr fun x => (C.move x.1 x.2).choose_spec.1.symm

theorem motion_val (u : unitInterval) (p : S.W) :
    (C.motion (u,p)).val = (C.time u p.val.1,p.val.2) :=
  (C.move u p).choose_spec.1

theorem motion_side (u : unitInterval) (p : S.W) :
    p ∈ S.side ↔ C.motion (u,p) ∈ S.side :=
  (C.move u p).choose_spec.2.2

theorem start_motion (p : S.W) : C.motion (0,p) = p := by
  apply Subtype.ext
  rw [motion_val]
  simp [time]

theorem fixed (u : unitInterval) (p : S.W) (h : p.val.1 = 0 ∨ p.val.1 = 1) :
    C.motion (u,p) = p := by
  apply Subtype.ext
  rw [motion_val]
  have hs := C.small
  have hp := C.pos
  refine Prod.ext ?_ rfl
  change C.time u p.val.1 = p.val.1
  rcases h with h|h
  · rw [h,time,max_eq_left (by linarith : 2*(0:ℝ)-C.width ≤ 0),
      max_eq_left (by linarith : (0:ℝ)-1+C.width ≤ 0)]
    norm_num
  · rw [h,time,min_eq_left (le_max_of_le_right (by linarith : (1:ℝ) ≤ 2*1-C.width)),
      min_eq_left (le_max_of_le_right (by linarith : (1:ℝ)-1 ≤ 1-1+C.width))]
    norm_num

def retract : C(S.W,S.W) :=
  ⟨fun p => C.motion (1,p),C.motion.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem tangent (p : S.W) : S.tangent p = S.tangent (C.retract p) :=
  (C.move 1 p).choose_spec.2.1

def flattened : Formal n d j A := S.shift C.retract C.tangent

theorem bottom_val (p : S.W) (h : p.val.1 ≤ C.width / 2) :
    (C.retract p).val = (0,p.val.2) := by
  exact (C.motion_val 1 p).trans (by rw [C.bottom _ (S.slab p).1 h])

theorem top_val (p : S.W) (h : 1-C.width / 2 ≤ p.val.1) :
    (C.retract p).val = (1,p.val.2) := by
  exact (C.motion_val 1 p).trans (by rw [C.top _ (S.slab p).2 h])

theorem normal_columns (w : S.W) (b : A.bundle.Fiber (S.label (C.retract w))) (a : Coord j) :
    C.flattened.F w (0,b,a) = S.F (C.retract w) (0,b,a) := by
  rfl

theorem stationary_label (h : S.Stationary) (u : unitInterval) (p : S.W) (hp : p ∈ S.side) :
    S.label (C.motion (u,p)) = S.label p := by
  obtain ⟨U,_,hs,hu⟩ := h
  obtain ⟨q,_,hq,_,hl,_⟩ := (hu p (hs hp)).2 _ (S.slab (C.motion (u,p)))
  have he : q = C.motion (u,p) := by
    apply Subtype.ext
    rw [hq,C.motion_val]
  exact he ▸ hl

def relative {Z : Type} [TopologicalSpace Z] (e : Z ≃ₜ S.W)
    (h : S.Stationary) (B : Set Z)
    (hb : ∀ x ∈ B, ((e x).val.1 = 0 ∨ (e x).val.1 = 1) ∨ e x ∈ S.side) :
    (S.label.comp ⟨e,e.continuous⟩).HomotopyRel
      (C.flattened.label.comp ⟨e,e.continuous⟩) B where
  toFun p := S.label (C.motion (p.1,e p.2))
  continuous_toFun := S.label.continuous.comp (C.motion.continuous.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  map_zero_left x := by rw [C.start_motion]; rfl
  map_one_left _ := rfl
  prop' t x hx := by
    change S.label (C.motion (t,e x)) = S.label (e x)
    rcases hb x hx with h0|hs
    · rw [C.fixed _ _ h0]
    · exact C.stationary_label h t _ hs

theorem aligned (w : S.W) (ha : S.Aligned (C.retract w)) : C.flattened.Aligned w := by
  apply aligned_of_normal
  · intro v
    exact ha.1 (LinearEquiv.ofEq _ _ (C.tangent w) v)
  · rintro ⟨b,a⟩ z hz
    change z ∈ S.tangent w at hz
    rw [C.tangent w] at hz
    rw [C.normal_columns]
    apply (S.ker _ _).mp _ z hz
    rw [ha.2,LinearEquiv.symm_apply_apply]

theorem stationary (h : S.Stationary) : C.flattened.Stationary := by
  obtain ⟨U,ho,hs,hu⟩ := h
  have stays (p : S.W) (hp : p ∈ U) : C.retract p ∈ U := by
    obtain ⟨q,hq,eq,_⟩ := (hu p hp).2 _ (S.slab (C.retract p))
    have hq' : q = C.retract p := by
      apply Subtype.ext
      exact eq.trans (Prod.ext rfl (congrArg Prod.snd (C.motion_val 1 p)).symm)
    exact hq' ▸ hq
  refine ⟨U,ho,hs,?_⟩
  intro p hp
  refine ⟨C.aligned p (hu _ (stays p hp)).1,?_⟩
  intro t ht
  obtain ⟨q,hq,eq,side,_⟩ := (hu p hp).2 t ht
  obtain ⟨r,_,er,_,lab,hf⟩ := (hu _ (stays p hp)).2 _ (S.slab (C.retract q))
  have he : r = C.retract q := by
    apply Subtype.ext
    refine er.trans (Prod.ext rfl ?_)
    change (C.motion (1,p)).val.2 = (C.motion (1,q)).val.2
    rw [motion_val,motion_val,eq]
  subst r
  refine ⟨q,hq,eq,side,lab,?_⟩
  intro v a
  obtain ⟨u,heq,hf',h0⟩ := hf v a
  refine ⟨u,heq,?_⟩
  rw [C.normal_columns,C.normal_columns]
  exact ⟨hf',h0⟩

open TOP05.BordismSpec
variable {R : Representative n A} {t : ℝ}

/-- Check the prescribed comparison just at the level, before making
the full collar constant. -/
structure Level (S : Formal n d j A) (R : Representative n A) (t : ℝ) where
  endTime : t = 0 ∨ t = 1
  padSize : ℕ
  even : Even padSize
  stage : R.b.extra + padSize = j
  spatial : R.b.ambient + padSize = d
  full : ∀ w : S.W, w.val.1 = t →
    ∃ x, w.val.2 = resize spatial (Fin.append (R.b.emb x) (0 : Coord padSize))
  atPoint : ∀ x : R.M, ∃ w : S.W,
    w.val = (t,resize spatial (Fin.append (R.b.emb x) (0 : Coord padSize))) ∧
    S.label w = R.f x ∧ (w ∈ S.side ↔ x ∈ bd R.M) ∧ S.Aligned w ∧
    ∀ (v : A.bundle.Fiber (R.f x)) (a : Coord R.b.extra) (c : Coord padSize),
      ∃ u : A.bundle.Fiber (S.label w), HEq u v ∧
        S.F w (0,u,resize stage (Fin.append a c)) = (0,resize spatial (Fin.append
          ((R.b.iso x).symm (NormalMapSpec.block A R.b.extra (R.f x) (v,a))).val c))

theorem retract_at (ht : t = 0 ∨ t = 1) (w : S.W) (h : |w.val.1-t| < C.width/2) :
    (C.retract w).val = (t,w.val.2) := by
  rw [abs_lt] at h
  rcases ht with rfl|rfl
  · exact C.bottom_val _ (by linarith)
  · exact C.top_val _ (by linarith)

def collar (a : Level S R t) : C.flattened.End R t where
  padSize := a.padSize
  even := a.even
  stage := a.stage
  spatial := a.spatial
  width := C.width/2
  small := ⟨half_pos C.pos,by linarith [C.small]⟩
  full w h := by
    have e := C.retract_at a.endTime w h
    obtain ⟨x,hx⟩ := a.full (C.retract w) (congrArg Prod.fst e)
    rw [e] at hx
    exact ⟨x,hx⟩
  product h hh ht x := by
    obtain ⟨w,hw,hl,hs,ha,hf⟩ := a.atPoint x
    have hnear : (w.val.1 ≤ C.width ∧ h ≤ C.width) ∨
        (1-C.width ≤ w.val.1 ∧ 1-C.width ≤ h) := by
      rw [hw]
      rw [abs_lt] at ht
      have := C.pos
      rcases a.endTime with h0|h1
      · exact .inl ⟨by change t ≤ _; linarith,by linarith⟩
      · exact .inr ⟨by change _ ≤ t; linarith,by linarith⟩
    obtain ⟨q,hq,_,hqside⟩ := C.product w h hh hnear
    have he : C.retract q = w := by
      apply Subtype.ext
      rw [C.retract_at a.endTime q (by rw [hq]; exact ht),hq,hw]
    have heq : q.val = (h,resize a.spatial (Fin.append (R.b.emb x) (0 : Coord a.padSize))) :=
      hq.trans (by rw [hw])
    subst w
    refine ⟨q,heq,hl,hqside.symm.trans hs,C.aligned q ha,?_⟩
    intro v b c
    obtain ⟨u,hu,hf'⟩ := hf v b c
    exact ⟨u,hu,(C.normal_columns q u _).trans hf'⟩

end Strip
end Stabilization.Formal

end IndexGeometry.TOP08.Surgery.Normal

namespace IndexGeometry.TOP08.Surgery.Normal.Restriction
open TOP05 TOP05.PlaneBundle TOP05.Transport JointTopology JointTopology.Bundles
open NormalSpec NormalMapSpec Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {Z : Type} [TopologicalSpace Z] {d n : ℕ}

/-- Recover the coefficients of a continuous vector in a moving independent
family. This works also for the empty family. -/
theorem coefficients (L : Z → Coord n →ₗ[ℝ] Coord d)
    (inj : ∀ z, Function.Injective (L z)) (hc : ∀ v, Continuous fun z => L z v)
    (v : Z → Coord n) (hv : Continuous fun z => L z (v z)) : Continuous v := by
  let M := fun z => LinearMap.toMatrix' (L z)
  have cm : Continuous M := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (hc (Pi.single j 1))
  have act (z) (u) : M z *ᵥ u = L z u := LinearMap.toMatrix'_mulVec _ _
  have gram (z) : IsUnit ((M z)ᴴ * M z).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective ((M z)ᴴ * M z).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_conjTranspose_mul_self]
    apply LinearMap.ker_eq_bot.mpr
    intro a b h
    apply inj z
    rwa [← act, ← act]
  have ci : Continuous (fun z => ((M z)ᴴ * M z)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    refine (continuousAt_matrix_inv ((M z)ᴴ * M z) ?_).comp
      (f := fun y => (M y)ᴴ * M y) (cm.matrix_conjTranspose.matrix_mul cm).continuousAt
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (gram z).ne_zero
  apply (ci.matrix_mulVec (cm.matrix_conjTranspose.matrix_mulVec hv)).congr
  intro z
  rw [← act, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (gram z), one_mulVec]

variable {Y : Type} [TopologicalSpace Y]

theorem recover (B : PlaneBundle ℝ Y) (L : ∀ y, B.Fiber y →ₗ[ℝ] Coord d)
    (inj : ∀ y, Function.Injective (L y))
    (hc : Continuous fun p : B.Total => L (B.proj p) (B.vector p))
    (x : Z → Y) (hx : Continuous x) (v : ∀ z, B.Fiber (x z))
    (hv : Continuous fun z => L (x z) (v z)) :
    Continuous fun z => B.point (x z) (v z) := by
  let r := B.rank.comp ⟨x,hx⟩
  apply local_rank r
  intro k
  let y : Level r k → Level B.rank k := fun z => ⟨x z.val,z.property⟩
  have cy : Continuous y := (hx.comp continuous_subtype_val).subtype_mk _
  apply continuous_iff_continuousAt.mpr
  intro a
  let D := B.part k
  let e := chart D (y a)
  let U := y ⁻¹' e.baseSet
  have ho : IsOpen U := e.open_baseSet.preimage cy
  have ha : a ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousOn.continuousAt _ (ho.mem_nhds ha)
  rw [continuousOn_iff_continuous_domRestrict]
  let b : U → Level B.rank k := fun z => y z.val
  have cb : Continuous b := cy.comp continuous_subtype_val
  let c := coordinates D k (B.dimension k)
  let E := fun z : U => ((c.symm.trans
    (e.continuousLinearEquivAt ℝ (b z) z.property).symm).toLinearEquiv.trans
      (atLevel B k (b z)).symm)
  have ce (u : U → Coord k) (cu : Continuous u) :
      Continuous fun z => B.point (b z).val (E z (u z)) := by
    rw [level_cont B k b]
    apply (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (cb.prodMk (c.symm.continuous.comp cu))
      (fun z => e.mem_target.mpr z.property)).congr
    intro z
    change e.toOpenPartialHomeomorph.symm (b z,c.symm (u z)) = _
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ z.property]
    simp only [E,LinearEquiv.trans_apply]
    rw [(atLevel B k (b z)).apply_symm_apply]
    rfl
  let F := fun z : U => (L (b z).val).comp (E z).toLinearMap
  have cf (u : Coord k) : Continuous fun z => F z u :=
    hc.comp (ce (fun _ => u) continuous_const)
  let w := fun z : U => (E z).symm (v z.val.val)
  have cw : Continuous w := by
    apply coefficients F (fun z => (inj _).comp (E z).injective) cf
    simp only [F,LinearMap.comp_apply,LinearEquiv.coe_coe,w,LinearEquiv.apply_symm_apply]
    exact hv.comp (continuous_subtype_val.comp continuous_subtype_val)
  apply (ce w cw).congr
  intro z
  rw [show E z (w z) = v z.val.val from (E z).apply_symm_apply _]
  rfl

end IndexGeometry.TOP08.Surgery.Normal.Restriction

namespace IndexGeometry.TOP08.Surgery.Normal.Restriction
open TOP05 TOP05.BordismSpec NormalSpec NormalMapSpec GEO12
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {X : TopCat.{0}} {n : ℕ} {A : Oriented X} (T : NormalMapSpec.Trace n A)
  (M : Manifold)

/-- A parametrized spatial slice, with the full product tangent plane. -/
structure Slice where
  u : M → Coord T.d
  regular : Embedded M u
  dim : M.dim = n
  i : C(M,T.W)
  plane : ∀ x v, v ∈ T.tangent (i x) ↔ v.2 ∈ LinearMap.range (derivative M u x)

namespace Slice
variable {T M} (S : Slice T M)

def f : C(M,X) := T.label.comp S.i

theorem image (x : M) (v : Ambient T.d) :
    v ∈ LinearMap.range (T.lift (S.i x)) ↔ v.1 = 0 ∧ v.2 ∈ normal M S.u x := by
  rw [T.normal]
  constructor
  · intro h
    have h0 := h (1,0) ((S.plane x _).mpr (Submodule.zero_mem _))
    refine ⟨by simpa [dot,JointTopology.Bundles.Frames.pairing] using h0,?_⟩
    intro w hw
    simpa [dot] using h (0,w) ((S.plane x _).mpr hw)
  · rintro ⟨h,hv⟩ w hw
    rw [dot,h,mul_zero,zero_add]
    exact hv w.2 ((S.plane x w).mp hw)

theorem member (x : M) (v : (stabilized A T.j).Fiber (S.f x)) :
    (T.lift (S.i x) v).1 = 0 ∧ (T.lift (S.i x) v).2 ∈ normal M S.u x :=
  (S.image x _).mp ⟨v,rfl⟩

def spatial (x : M) : (stabilized A T.j).Fiber (S.f x) →ₗ[ℝ] Coord T.d :=
  (LinearMap.snd ℝ ℝ (Coord T.d)).comp (T.lift (S.i x))

theorem inj (x : M) : Function.Injective (S.spatial x) := by
  intro a b h
  exact T.injective _ (Prod.ext ((S.member x a).1.trans (S.member x b).1.symm) h)

def equiv (x : M) : (stabilized A T.j).Fiber (S.f x) ≃ₗ[ℝ] normal M S.u x :=
  LinearEquiv.ofBijective ((S.spatial x).codRestrict _ (fun v => (S.member x v).2)) (by
    constructor
    · intro a b h
      exact S.inj x (congrArg Subtype.val h)
    · intro w
      obtain ⟨v,hv⟩ := (S.image x (0,w.val)).mpr ⟨rfl,w.property⟩
      exact ⟨v,Subtype.ext (congrArg Prod.snd hv)⟩)

theorem inverse :
    Continuous (fun p : ((stabilized A T.j).pullback S.f).Total =>
      let B := (stabilized A T.j).pullback S.f
      S.spatial (B.proj p) (B.vector p)) :=
  (Stabilization.Formal.pull_rebase (stabilized A T.j) T.label S.i
    (fun w => T.lift w) T.continuous).snd

theorem forward :
    Continuous (fun p : {z : M × Coord T.d // z.2 ∈ normal M S.u z.1} =>
      (stabilized A T.j).point (S.f p.val.1)
        ((S.equiv p.val.1).symm ⟨p.val.2,p.property⟩)) := by
  let Z := {z : M × Coord T.d // z.2 ∈ normal M S.u z.1}
  let a := fun p : Z => p.val.1
  have ha : Continuous a := continuous_subtype_val.fst
  let v := fun p : Z => (S.equiv (a p)).symm ⟨p.val.2,p.property⟩
  apply (TOP05.Transport.pull_cont (stabilized A T.j) S.f a ha v).mp
  apply recover ((stabilized A T.j).pullback S.f) S.spatial S.inj S.inverse a ha v
  apply (continuous_subtype_val.snd : Continuous fun p : Z => p.val.2).congr
  intro p
  exact congrArg Subtype.val ((S.equiv (a p)).apply_symm_apply
    ⟨p.val.2,p.property⟩).symm

theorem size (x : M) :
    T.d = M.dim + ((A.bundle.part (A.bundle.rank (S.f x))).rank + T.j) := by
  rw [S.dim,A.bundle.dimension,T.size (S.f x)]

def Positive (o : GEO12.Orientation M) : Prop :=
  ∀ x (b : Frame M x), o.sign x b * chartSign A (S.f x) =
    polarity (ordered (S.size x) (derivative M S.u x) b
      (((blockFrame A T.j (S.f x)).map (S.equiv x)).reindex finSumFinEquiv)).det

def identification (o : GEO12.Orientation M) (h : S.Positive o) :
    Identification M o A S.f where
  ambient := T.d
  emb := S.u
  regular := S.regular
  extra := T.j
  size := S.size
  iso x := (S.equiv x).symm
  forward := S.forward
  inverse := S.inverse
  tangentFirst := h

structure OrientedClass where
  compact : CompactSpace M
  o : GEO12.Orientation M
  positive : S.Positive o
  z : PDSpec.H (X := space M) (bd M) n
  fundamental : Fundamental M o S.u S.dim z

def representative (a : S.OrientedClass) : Representative n A where
  M := M
  dim := S.dim
  compact := a.compact
  o := a.o
  f := S.f
  b := S.identification a.o a.positive
  size := T.size
  evenRank := T.evenRank
  emptyStage := T.emptyStage
  z := a.z
  fundamental := a.fundamental

theorem append_nil {k : ℕ} (a : Coord k) (b : Coord 0) :
    resize (Nat.add_zero k) (Fin.append a b) = a := by
  funext i
  exact Fin.append_left a b i

structure Product (t : ℝ) where
  width : ℝ
  small : 0 < width ∧ width < 1/2
  full : ∀ w : T.W, |w.val.1 - t| < width → ∃ x, w.val.2 = S.u x
  line : ∀ h ∈ Set.Icc (0 : ℝ) 1, |h - t| < width → ∀ x : M,
    ∃ w : T.W, w.val = (h,S.u x) ∧ T.label w = S.f x ∧ (w ∈ T.side ↔ x ∈ bd M) ∧
      ∀ v, ∃ u, HEq u v ∧ T.lift w u = T.lift (S.i x) v

def collar {t : ℝ} (a : S.OrientedClass) (C : S.Product t) :
    NormalMapSpec.Collar T (S.representative a) t where
  transport := Stabilization.unchanged A T.j
  pad := 0
  evenPad := ⟨0,rfl⟩
  sourceStage := rfl
  endStage := rfl
  spatial := rfl
  width := C.width
  small := C.small
  full w hw := by
    obtain ⟨x,hx⟩ := C.full w hw
    exact ⟨x,hx.trans (append_nil (S.u x) 0).symm⟩
  product h hh ht x := by
    obtain ⟨w,hw,hl,hs,hv⟩ := C.line h hh ht x
    refine ⟨w,hw.trans (congrArg (Prod.mk h) (append_nil (S.u x) 0).symm),hl,hs,?_⟩
    intro v b c
    let y := NormalMapSpec.block A T.j (S.f x) (v,b)
    obtain ⟨u,hu,he⟩ := hv y
    refine ⟨u,?_,?_⟩
    · change HEq u (NormalMapSpec.block A T.j (S.f x)
        (v,resize (Nat.add_zero T.j) (Fin.append b c)))
      rwa [append_nil]
    · change T.lift w u = (0,resize (Nat.add_zero T.d) (Fin.append (S.equiv x y).val c))
      rw [append_nil,he]
      exact Prod.ext (S.member x y).1 rfl

end Slice
end IndexGeometry.TOP08.Surgery.Normal.Restriction

namespace IndexGeometry.TOP08.Surgery.Normal.Stabilization.Formal.Strip
open NormalSpec NormalMapSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {X : TopCat.{0}} {n d j : ℕ} {A : Oriented X} {S : Formal n d j A}

private theorem transport_lift {B : Type} [AddCommGroup B] [Module ℝ B]
    {D E : Submodule ℝ (Ambient d)} (h : D = E)
    (F : (E × B) ≃ₗ[ℝ] Ambient d)
    (k : Ambient d →ₗ[ℝ] D) (l : Ambient d →ₗ[ℝ] E)
    (hk : Function.LeftInverse k D.subtype)
    (hl : Function.LeftInverse l E.subtype)
    (he : ∀ v, k v = 0 ↔ ∀ a ∈ D, dot a v = 0)
    (hf : ∀ v, l v = 0 ↔ ∀ a ∈ E, dot a v = 0) :
    Exchange.lift (((LinearEquiv.ofEq _ _ h).prodCongr (LinearEquiv.refl ℝ _)).trans F)
      D.subtype k = Exchange.lift F E.subtype l := by
  subst E
  have eq : k = l := by
    apply LinearMap.ext
    intro v
    have hz : k (v - D.subtype (l v)) = 0 := by
      rw [he,← hf,map_sub,hl _,sub_self]
    rwa [map_sub,hk _,sub_eq_zero] at hz
  subst l
  rfl

theorem comparison_retract (C : S.Strip) (p : S.W) :
    C.flattened.comparison p = S.comparison (C.retract p) := by
  apply LinearMap.ext
  intro v
  obtain ⟨⟨b,u,w⟩,rfl⟩ := (encode d j A (S.label (C.retract p))).surjective v
  refine (C.flattened.comparison_apply p b u w).trans (Eq.trans ?_ (S.comparison_apply (C.retract p) b u w).symm)
  have he := transport_lift (C.tangent p) (S.F (C.retract p))
    (C.flattened.k p) (S.k (C.retract p))
    (C.flattened.left p) (S.left _) (C.flattened.ker p) (S.ker _)
  exact congrArg (fun y => combine d (y,w)) (DFunLike.congr_fun he (b,u))

end IndexGeometry.TOP08.Surgery.Normal.Stabilization.Formal.Strip

namespace IndexGeometry.TOP08.Surgery.Normal.Stabilization.Formal.Strip
open NormalSpec NormalMapSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {X : TopCat.{0}} {n d j : ℕ} {A : Oriented X} {S : Formal n d j A}
  (C : S.Strip)

def foot (w : C.flattened.trace.W) : S.W := C.retract (C.flattened.homeo.symm w)

theorem same_fiber (w q : C.flattened.trace.W) (h : C.foot w = C.foot q) :
    C.flattened.trace.label w = C.flattened.trace.label q ∧
    ∀ v, ∃ u, HEq u v ∧ C.flattened.trace.lift w u = C.flattened.trace.lift q v := by
  refine ⟨congrArg S.label h,?_⟩
  change ∀ v : (stabilized A (j+extra d)).Fiber (S.label (C.foot q)),
    ∃ u : (stabilized A (j+extra d)).Fiber (S.label (C.foot w)), HEq u v ∧
      C.flattened.comparison (C.flattened.homeo.symm w) u =
        C.flattened.comparison (C.flattened.homeo.symm q) v
  rw [C.comparison_retract,C.comparison_retract]
  have aux (a b : S.W) (eq : a = b) :
      ∀ v, ∃ u, HEq u v ∧ S.comparison a u = S.comparison b v := by
    subst b
    exact fun v => ⟨v,HEq.rfl,rfl⟩
  exact aux _ _ h

theorem foot_val (w : C.flattened.trace.W) (h : |w.val.1 - 1| < C.width/2) :
    (C.flattened.homeo (C.foot w)).val = (1,w.val.2) := by
  let p := C.flattened.homeo.symm w
  have hv : Padding.pad d (extra d) p.val = w.val := C.flattened.inverse_val w
  have hp : |p.val.1 - 1| < C.width/2 := by
    rw [show p.val.1 = w.val.1 from congrArg Prod.fst hv]
    exact h
  change Padding.pad d (extra d) (C.retract p).val = _
  rw [C.retract_at (.inr rfl) p hp]
  have he := congrArg Prod.snd hv
  exact Prod.ext rfl he

/-- A single parametrized top level determines a whole product collar
after retraction and exchange of complements. -/
def topProduct {M : GEO12.Manifold} (a : Restriction.Slice C.flattened.trace M)
    (atTop : ∀ x, (a.i x).val = (1,a.u x))
    (onSide : ∀ x, a.i x ∈ C.flattened.trace.side ↔ x ∈ bd M)
    (full : ∀ w : C.flattened.trace.W, w.val.1 = 1 → ∃ x, w = a.i x) :
    a.Product 1 where
  width := C.width/2
  small := ⟨half_pos C.pos,by linarith [C.small]⟩
  full w hw := by
    have he := C.foot_val w hw
    obtain ⟨x,hx⟩ := full _ (congrArg Prod.fst he)
    rw [hx,atTop] at he
    exact ⟨x,congrArg Prod.snd he.symm⟩
  line h hh ht x := by
    let p := C.flattened.homeo.symm (a.i x)
    have hp : Padding.pad d (extra d) p.val = (1,a.u x) :=
      (C.flattened.inverse_val (a.i x)).trans (atTop x)
    have h1 : p.val.1 = 1 := congrArg Prod.fst hp
    have hn := (abs_lt.mp ht).1
    obtain ⟨q,hq,_,hs⟩ := C.product p h hh
      (.inr ⟨by linarith [C.pos], by linarith [C.pos]⟩)
    let w := C.flattened.homeo q
    have hw : w.val = (h,a.u x) := by
      change Padding.pad d (extra d) q.val = _
      rw [hq]
      have he := congrArg Prod.snd hp
      exact Prod.ext rfl he
    have eq : C.foot w = C.foot (a.i x) := by
      apply C.flattened.homeo.injective
      apply Subtype.ext
      rw [C.foot_val w (by rw [hw]; exact ht),
        C.foot_val (a.i x) (by rw [atTop]; simpa using half_pos C.pos), hw, atTop]
    obtain ⟨hl,hv⟩ := C.same_fiber w (a.i x) eq
    refine ⟨w,hw,hl,?_,hv⟩
    change C.flattened.homeo.symm (C.flattened.homeo q) ∈ S.side ↔ _
    rw [C.flattened.homeo.symm_apply_apply]
    exact hs.symm.trans (onSide x)

end IndexGeometry.TOP08.Surgery.Normal.Stabilization.Formal.Strip

namespace IndexGeometry.TOP08.Surgery.Normal.Stabilization.Formal.Strip
open NormalSpec NormalMapSpec
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{0}} {n d j : ℕ} {A : Oriented X} {S : Formal n d j A}
  (C : S.Strip) {R : Representative n A} {M : GEO12.Manifold}

/-- The outgoing comparison is induced on the stabilized top slice.
No alignment of the original formal framing is required there. -/
theorem relative_bordism (lo : Level S R 0) (hs : S.Stationary)
    (a : Restriction.Slice C.flattened.trace M)
    (atTop : ∀ x, (a.i x).val = (1,a.u x))
    (onSide : ∀ x, a.i x ∈ C.flattened.trace.side ↔ x ∈ bd M)
    (full : ∀ w : C.flattened.trace.W, w.val.1 = 1 → ∃ x, w = a.i x)
    (o : a.OrientedClass) :
    ∃ w : FixedBordism R (a.representative o), StationarySide w ∧
      w.T = C.flattened.trace ∧ HEq w.bottom (C.collar lo).collar ∧
      HEq w.top (a.collar o (C.topProduct a atTop onSide full)) := by
  let b := a.collar o (C.topProduct a atTop onSide full)
  have hb : IdentityTransport b.transport := ⟨rfl,fun _ _ => HEq.rfl⟩
  exact ⟨_,stationary_with_top (C.collar lo) b hb (C.stationary hs),rfl,HEq.rfl,HEq.rfl⟩

end IndexGeometry.TOP08.Surgery.Normal.Stabilization.Formal.Strip

namespace IndexGeometry.TOP08.Surgery.Normal.Restriction.Slice
open TOP05 TOP05.PlaneBundle GEO12 NormalMapSpec NormalSpec Module
open Support.SurgeryBoundary.BundleCharts Support.SurgeryBoundary.Faces.Coordinates
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

variable {X : TopCat.{0}} {n k : ℕ} {A : Oriented X}
    {T : NormalMapSpec.Trace n A} {M : Manifold} (S : Slice T M)

/-- Ordered normal columns in spatial coordinates, in an arbitrary frame
of the target bundle. The trivial coordinates follow the bundle frame. -/
def normals (x : M) (b : Basis (Fin k) ℝ (A.bundle.Fiber (S.f x))) :=
  (extendBasis A T.j (S.f x) b).map (S.equiv x)

def reference (x : M) := S.normals x (NormalSpec.frame A (S.f x))

def sign (x : M) (b : Frame M x) : ℝ :=
  polarity (ordered (S.size x) (derivative M S.u x) b (S.reference x)).det *
    chartSign A (S.f x)

theorem sign_unit (x : M) (b : Frame M x) : |S.sign x b| = 1 := by
  simp only [sign,polarity,chartSign]
  split <;> split <;> norm_num

theorem sign_change_frame [CompactSpace M] (x : M) (b c : Frame M x) :
    S.sign x c = polarity (b.toMatrix c).det * S.sign x b := by
  obtain ⟨E,he⟩ := ((NormalBundles.ambient M).2 T.d S.u S.regular).2 x
  unfold sign
  rw [NormalBundles.ord_change _ _ E he b c (S.reference x) (S.reference x),
    Basis.toMatrix_self,Matrix.det_one,mul_one,
    NormalBundles.pol_mul (NormalBundles.ord_nz _ _ _ he _ _) (NormalBundles.nz _ _)]
  ac_rfl

lemma change_normals (x : M) (a b : Basis (Fin k) ℝ (A.bundle.Fiber (S.f x))) :
    ((S.normals x a).toMatrix (S.normals x b)).det = (a.toMatrix b).det := by
  refine Eq.trans ?_ (extendBasis_det A T.j (S.f x) a b)
  congr 1
  ext i j
  simp only [normals,Basis.toMatrix_apply,Basis.map_apply,Basis.map_repr,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem normal_det [CompactSpace M] (x : M) (b : Frame M x)
    (d : T.d = M.dim + (k + T.j)) (a c : Basis (Fin k) ℝ (A.bundle.Fiber (S.f x))) :
    (ordered d (derivative M S.u x) b (S.normals x c)).det =
      (ordered d (derivative M S.u x) b (S.normals x a)).det * (a.toMatrix c).det := by
  obtain ⟨E,he⟩ := ((NormalBundles.ambient M).2 T.d S.u S.regular).2 x
  rw [NormalBundles.ord_change d _ E he b b (S.normals x a) (S.normals x c),
    Basis.toMatrix_self,Matrix.det_one,one_mul,S.change_normals]

lemma nonzero [CompactSpace M] (x : M) (b : Frame M x)
    (d : T.d = M.dim + (k + T.j)) (a : Basis (Fin k) ℝ (A.bundle.Fiber (S.f x))) :
    (ordered d (derivative M S.u x) b (S.normals x a)).det ≠ 0 := by
  obtain ⟨E,he⟩ := ((NormalBundles.ambient M).2 T.d S.u S.regular).2 x
  exact NormalBundles.ord_nz d _ E he _ _

/-- On a chart, the change of sign of the oriented target frame cancels
the sign of the change of normal columns. -/
theorem sign_chart [CompactSpace M] (x : M) (b : Frame M x) (a : Level A.bundle.rank k)
    (hx : A.bundle.rank (S.f x) = k)
    (h : (⟨S.f x,hx⟩ : Level A.bundle.rank k) ∈ (chart (A.bundle.part k) a).baseSet)
    (d : T.d = M.dim + ((A.bundle.part k).rank + T.j)) :
    S.sign x b =
      polarity (ordered d (derivative M S.u x) b
        (S.normals x (localBasis A a ⟨_,hx⟩ h))).det *
        localSign A a ⟨S.f x,hx⟩ h := by
  subst k
  let y : Level A.bundle.rank (A.bundle.rank (S.f x)) := ⟨_,rfl⟩
  let hy := FiberBundle.mem_baseSet_trivializationAt
    (A.bundle.part (A.bundle.rank (S.f x))).F (A.bundle.part (A.bundle.rank (S.f x))).E y
  rw [S.normal_det x b d (localBasis A y y hy)]
  rw [NormalBundles.pol_mul,mul_assoc]
  rotate_left
  · exact S.nonzero _ _ _ _
  · exact NormalBundles.nz _ _
  apply congrArg (fun t => polarity (ordered (S.size x) (derivative M S.u x) b
    (S.reference x)).det * t)
  have he := (A.orientation _).compatible a y y h hy
  change localSign A y y hy = polarity
    ((localBasis A y y hy).toMatrix (localBasis A a y h)).det * localSign A a y h
  erw [basis_change A a y h]
  unfold polarity localSign
  split_ifs <;> simp_all only [← he] <;> grind

theorem normal_cont {Z : Type} [TopologicalSpace Z] (p : Z → M) (cp : Continuous p)
    (a : Level A.bundle.rank k) (hx : ∀ z, A.bundle.rank (S.f (p z)) = k)
    (h : ∀ z, (⟨S.f (p z),hx z⟩ : Level A.bundle.rank k) ∈ (chart (A.bundle.part k) a).baseSet)
    (i : Fin ((A.bundle.part k).rank + T.j)) :
    Continuous fun z => (S.normals (p z) (localBasis A a ⟨_,hx z⟩ (h z)) i).val := by
  simp only [normals,Basis.map_apply]
  exact (lift_cont (T := T) (S.i ∘ p) (S.i.continuous.comp cp) hx a h i).snd

end IndexGeometry.TOP08.Surgery.Normal.Restriction.Slice

namespace IndexGeometry.TOP08.Surgery.Normal.Restriction.Slice
open TOP05 TOP05.PlaneBundle GEO12 NormalMapSpec NormalSpec Module
open Support.SurgeryBoundary.BundleCharts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
variable {X : TopCat.{0}} {n : ℕ} {A : Oriented X}
    {T : NormalMapSpec.Trace n A} {M : Manifold} (S : Slice T M)

theorem sign_cont [CompactSpace M] (U : Set M) (b : ∀ x, Frame M x)
    (hb : FrameOn M U b) : ContinuousOn (fun x => S.sign x (b x)) U := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro z
  let k := A.bundle.rank (S.f z.val)
  have hk (y : U) : A.bundle.rank (S.f y.val) = k := by
    have hy := T.size (S.f y.val)
    have hz := T.size (S.f z.val)
    unfold k
    omega
  let x : U → Level A.bundle.rank k := fun y => ⟨S.f y.val,hk y⟩
  have cx : Continuous x := (S.f.continuous.comp continuous_subtype_val).subtype_mk _
  let a := x z
  let W := x ⁻¹' (chart (A.bundle.part k) a).baseSet
  have ho : IsOpen W := (chart (A.bundle.part k) a).open_baseSet.preimage cx
  have hz : z ∈ W :=
    FiberBundle.mem_baseSet_trivializationAt (A.bundle.part k).F (A.bundle.part k).E a
  apply ContinuousOn.continuousAt _ (ho.mem_nhds hz)
  rw [continuousOn_iff_continuous_domRestrict]
  let q : W → M := fun w => w.val.val
  have cq : Continuous q := continuous_subtype_val.comp continuous_subtype_val
  have hx (w : W) : A.bundle.rank (S.f (q w)) = k := hk w.val
  have h (w : W) : (⟨S.f (q w),hx w⟩ : Level A.bundle.rank k) ∈
      (chart (A.bundle.part k) a).baseSet := w.property
  have d : T.d = M.dim + ((A.bundle.part k).rank + T.j) := S.size z.val
  let B := fun w : W => ordered d (derivative M S.u (q w)) (b (q w))
    (S.normals (q w) (localBasis A a (x w.val) w.property))
  have cb : Continuous B := by
    apply continuous_matrix
    intro i l
    unfold B ordered
    generalize Fin.cast d l = m
    cases m using Fin.addCases with
    | left m =>
      simp only [Fin.append_left]
      have hc := NormalBundles.derivCont S.regular id U (fun y => b y m) (hb m).continuousOn
      exact (continuous_apply i).comp (hc.comp_continuous cq (fun w => w.val.property))
    | right m =>
      simp only [Fin.append_right]
      exact (continuous_apply i).comp (S.normal_cont q cq a hx h m)
  have cd : Continuous fun w => polarity (B w).det := by
    apply continuous_iff_continuousAt.mpr
    intro w
    have hn : (B w).det ≠ 0 :=
      S.nonzero (q w) (b (q w)) d (localBasis A a (x w.val) w.property)
    exact (NormalBundles.pol_cont hn).comp (f := fun v => (B v).det) cb.matrix_det.continuousAt
  have cs : Continuous fun w : W => localSign A a (x w.val) w.property := by
    let g : Bool → ℝ := fun s => if s then 1 else -1
    exact (continuous_of_discreteTopology (f := g)).comp (((A.orientation k).sign a).continuous.comp
      ((cx.comp continuous_subtype_val).subtype_mk _))
  exact (cd.mul cs).congr fun w => (S.sign_chart (q w) (b (q w)) a (hx w) (h w) d).symm

def orientation [CompactSpace M] : GEO12.Orientation M where
  sign := S.sign
  unit := S.sign_unit
  change := S.sign_change_frame
  continuous U _ b hb := S.sign_cont U b hb

theorem positive [CompactSpace M] : S.Positive S.orientation := by
  intro x b
  let c := ((blockFrame A T.j (S.f x)).map (S.equiv x)).reindex finSumFinEquiv
  have he : S.reference x = c := by
    ext i
    rfl
  change S.sign x b * chartSign A (S.f x) = _
  rw [sign,he,mul_assoc]
  have hs : chartSign A (S.f x) * chartSign A (S.f x) = 1 := by
    simp only [chartSign]
    split <;> simp
  rw [hs,mul_one]

/-- The induced orientation specifies the local signs of the outgoing class. -/
theorem orientedClass (hc : CompactSpace M) (hn : 2 ≤ n) : Nonempty S.OrientedClass := by
  obtain ⟨z,hz⟩ := Surgery.Fundamental.exists_fundamental M hc S.orientation S.u S.regular hn S.dim
  exact ⟨⟨hc,S.orientation,S.positive,z,hz⟩⟩

end IndexGeometry.TOP08.Surgery.Normal.Restriction.Slice

namespace IndexGeometry.TOP08.Surgery.Normal.Stabilization.Formal
open NormalMapSpec NormalSpec TOP05.BordismSpec Padding
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {X : TopCat.{0}} {n d j : ℕ} {A : Oriented X}
    (S : Formal n d j A) (M : GEO12.Manifold)

structure TopLevel where
  dim : M.dim = n
  compact : CompactSpace M
  u : M → Coord d
  regular : Embedded M u
  i : C(M,S.W)
  position : ∀ x, (i x).val = (1,u x)
  side : ∀ x, i x ∈ S.side ↔ x ∈ bd M
  full : ∀ p : S.W, p.val.1 = 1 → ∃ x, p = i x
  plane : ∀ x v, v ∈ S.tangent (i x) ↔ v.2 ∈ LinearMap.range (derivative M u x)

namespace TopLevel
variable {S M} (a : S.TopLevel M) (C : S.Strip)

def slice : Restriction.Slice C.flattened.trace M where
  u x := Fin.append (a.u x) (0 : Coord (extra d))
  regular := by
    let _ := a.compact
    exact (NormalBundles.padding M d a.u a.regular (extra d)).1
  dim := a.dim
  i := ⟨fun x => C.flattened.homeo (a.i x),C.flattened.homeo.continuous.comp a.i.continuous⟩
  plane x v := by
    let _ := a.compact
    change v ∈ (S.tangent (C.flattened.homeo.symm (C.flattened.homeo (a.i x)))).map
      (pad d (extra d)).toLinearMap ↔ _
    rw [C.flattened.homeo.symm_apply_apply]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht⟩ := (a.plane x z).mp hz
      refine ⟨t,?_⟩
      exact (NormalBundles.orientedPadding.2 M d a.u a.regular (extra d) x t).trans
        (congrArg (fun y => Fin.append y (0 : Coord (extra d))) ht)
    · rintro ⟨t,ht⟩
      have he := (NormalBundles.orientedPadding.2 M d a.u a.regular (extra d) x t).symm.trans ht
      refine ⟨(v.1,derivative M a.u x t),(a.plane x _).mpr ⟨t,rfl⟩,Prod.ext rfl he⟩

theorem at_top (x : M) : ((a.slice C).i x).val = (1,(a.slice C).u x) := by
  change pad d (extra d) (a.i x).val = _
  rw [a.position]
  rfl

theorem on_side (x : M) : (a.slice C).i x ∈ C.flattened.trace.side ↔ x ∈ bd M := by
  change C.flattened.homeo.symm (C.flattened.homeo (a.i x)) ∈ S.side ↔ _
  rw [C.flattened.homeo.symm_apply_apply,a.side]

theorem top_full (w : C.flattened.trace.W) (hw : w.val.1 = 1) :
    ∃ x, w = (a.slice C).i x := by
  obtain ⟨x,hx⟩ := a.full (C.flattened.homeo.symm w) ((C.flattened.height w).trans hw)
  exact ⟨x,C.flattened.homeo.symm_apply_eq.mp hx⟩

def product := C.topProduct (a.slice C) (a.at_top C) (a.on_side C) (a.top_full C)

theorem label (x : M) : (a.slice C).f x = S.label (a.i x) := by
  change S.label (C.retract (C.flattened.homeo.symm (C.flattened.homeo (a.i x)))) = _
  rw [C.flattened.homeo.symm_apply_apply]
  exact congrArg S.label (C.fixed 1 (a.i x) (.inr (congrArg Prod.fst (a.position x))))

end TopLevel
end IndexGeometry.TOP08.Surgery.Normal.Stabilization.Formal

namespace IndexGeometry.TOP08.Surgery.Normal.Stabilization
open NormalSpec NormalMapSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

/-- Split the last block of the stabilized bundle into two copies of
the ambient space in the order used for exchanging complements. -/
theorem decode_tail {X : TopCat.{0}} (d j : ℕ) (A : Oriented X) (x : X)
    (v : (stabilized A (j+extra d)).Fiber x) :
    let z := (NormalMapSpec.block A (j+extra d) x).symm v
    (encode d j A x).symm v =
      ((z.1,z.2 ∘ Fin.castAdd (extra d)),(copies d).symm (z.2 ∘ Fin.natAdd j)) := by
  intro z
  change ((z.1,((Padding.append j (extra d)).symm z.2).1),
    (copies d).symm ((Padding.append j (extra d)).symm z.2).2) = _
  rw [SurgeryProductModel.Frames.split_apply]

end IndexGeometry.TOP08.Surgery.Normal.Stabilization

namespace IndexGeometry.TOP08.Surgery.Model.ProductModel
open NormalSpec NormalMapSpec PDSpec
open Surgery.Normal Surgery.Normal.Stabilization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

variable {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
    {R : NormalMapSpec.PairMap Y n z} {A : Datum R.rep.M p r} {E : Normal.Extension R A}
    {G : Germs A} {P : Presentation A G} (B : Model.ProductModel R A E P)

/-- Use the glued frame on the embedded cylinder and handle as the formal
splitting for the change of complements. -/
def formal : Formal n (R.rep.b.ambient + B.m) (R.rep.b.extra + B.m) R.ξ where
  size x := by rw [R.rep.size x]; simp only [Nat.add_assoc]
  evenRank x := by rw [← Nat.add_assoc]; exact (R.rep.evenRank x).add B.even
  emptyStage h := by
    obtain ⟨he,hj⟩ := R.rep.emptyStage h
    exact ⟨by omega,hj.add B.even⟩
  W := B.W
  compact := B.compact
  slab := B.slab
  side := B.side
  closedSide := B.closedSide
  tangent := B.tangent
  smooth := B.smooth
  label := B.g
  F := B.F
  inverseTangent := B.inverseTangent
  forwardTangent := B.forwardTangent
  columns := by
    have h := B.columns
    refine (h.fst.prodMk ((copies (R.rep.b.ambient+B.m)).symm.toContinuousLinearEquiv.continuous.comp
      h.snd)).congr ?_
    intro y
    dsimp only [Function.comp_apply]
    rw [decode_tail]
    rfl

theorem aligned (w : B.W) (h : Model.Aligned (B.tangent w) (B.F w)) :
    B.formal.Aligned w :=
  B.formal.aligned_of_normal w (fun t => (h.1 t).symm) (fun b => h.2 b.1 b.2)

theorem stationary_formal : B.formal.Stationary := by
  obtain ⟨U,ho,hs,h⟩ := B.stationary
  exact ⟨U,ho,hs,fun w hw => ⟨B.aligned w (h w hw).1,(h w hw).2⟩⟩

def strip : B.formal.Strip := ⟨B.width,B.small.1,B.small.2,B.product⟩

def bottomLevel : Formal.Strip.Level B.formal R.rep 0 where
  endTime := .inl rfl
  padSize := B.m
  even := B.even
  stage := rfl
  spatial := rfl
  full w hw := by
    obtain ⟨x,rfl⟩ := B.bottomFull w hw
    exact ⟨x,congrArg Prod.snd (B.bottom x)⟩
  atPoint x := by
    refine ⟨B.e (incoming A x),B.bottom x,B.glued.1 x 0,?_,
      B.aligned _ (B.bottomAligned _ (congrArg Prod.fst (B.bottom x))),?_⟩
    · change incoming A x ∈ B.e ⁻¹' B.side ↔ _
      rw [B.sideEq]
      exact SurgeryProductModel.Frames.side_iff R A x 0
    · exact SurgeryProductModel.ProductModel.bottomNormal R A E B x

def topLevel (ends : Rounding.Ends G P) : B.formal.TopLevel P.N where
  dim := P.levelDim.trans R.rep.dim
  compact := (ends.compact R.rep.compact).1
  u := B.u
  regular := B.embedded
  i := ⟨fun x => B.e (outgoingMap A (P.level.symm x)),B.e.continuous.comp
    ((IndexGeometry.TOP08.Rounding.outgoing_closed A).continuous.comp P.level.symm.continuous)⟩
  position x := by
    have h := B.top (P.level.symm x)
    rw [P.level.apply_symm_apply] at h
    exact h
  side x := by
    have h := B.topSide (P.level.symm x)
    rw [P.level.apply_symm_apply] at h
    exact h
  full w hw := by
    obtain ⟨x,rfl⟩ := B.topFull w hw
    exact ⟨P.level x,congrArg (fun y => B.e (outgoingMap A y)) (P.level.symm_apply_apply x).symm⟩
  plane x v := by
    have h := B.topPlane (P.level.symm x)
    rw [P.level.apply_symm_apply] at h
    change v ∈ B.tangent (B.e (outgoingMap A (P.level.symm x))) ↔ _
    rw [h]
    exact ⟨fun hv => hv.2, fun hv => ⟨Submodule.mem_top,hv⟩⟩

theorem top_mark (ends : Rounding.Ends G P) (x : Outgoing A) :
    (B.topLevel ends).i (P.level x) = B.e (outgoingMap A x) :=
  congrArg (fun y => B.e (outgoingMap A y)) (P.level.symm_apply_apply x)

end IndexGeometry.TOP08.Surgery.Model.ProductModel

namespace IndexGeometry.TOP08.Surgery.Normal
open NormalSpec NormalMapSpec PDSpec Stabilization
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

variable {X : TopCat.{0}} {n p r d j : ℕ} {Y : Set X} {z : H Y n}
    {R : NormalMapSpec.PairMap Y n z} {A : Datum R.rep.M p r} {G : Germs A} {P : Presentation A G}
    {S : Formal n d j R.ξ}

/-- The new end uses the normal map already constructed on the stabilized
trace. Its collar therefore needs no further spatial coordinates. -/
theorem atEnd_slice {B : Oriented X} {T : NormalMapSpec.Trace n B}
    {M : GEO12.Manifold} (a : Restriction.Slice T M) (o : a.OrientedClass)
    (C : a.Product 1) (x : M) :
    atEnd (a.collar o C) x = (1,a.u x) :=
  congrArg (Prod.mk (1:ℝ)) (Restriction.Slice.append_nil (a.u x) 0)

/-- Use the original marking of the surgered manifold itself. The
homotopy to the product label fixes both ends and the entire old side. -/
theorem realizes_top (hn : 2 ≤ n) (C : S.Strip) (hs : S.Stationary)
    (lo : Formal.Strip.Level S R.rep 0) (a : S.TopLevel P.N)
    (e : Surgery.Trace A ≃ₜ S.W)
    (hb : ∀ x, (e (incoming A x)).val = (C.collar lo).position x)
    (ht : ∀ x, a.i (P.level x) = e (outgoingMap A x))
    (hv : ∀ x ∈ bd R.rep.M, ∀ t : unitInterval,
      (e (Surgery.cylinder A (x,t))).val = (t.val,((C.collar lo).position x).2))
    (he : e ⁻¹' S.side = oldSide A) :
    ∃ (L : Representative n R.ξ) (w : FixedBordism R.rep L),
      Realizes R A P (S.label.comp ⟨e,e.continuous⟩) L w := by
  obtain ⟨o⟩ := (a.slice C).orientedClass a.compact hn
  let c := C.collar lo
  let b := (a.slice C).collar o (a.product C)
  have htId : IdentityTransport b.transport := ⟨rfl,fun _ _ => HEq.rfl⟩
  let w : FixedBordism R.rep ((a.slice C).representative o) :=
    ⟨⟨C.flattened.trace,c.collar,b⟩,⟨rfl,fun _ _ => HEq.rfl⟩,htId⟩
  have hstat : StationarySide w :=
    Formal.stationary_with_top c b htId (C.stationary hs)
  let φ : Surgery.Trace A ≃ₜ C.flattened.trace.W := e.trans C.flattened.homeo
  have side : φ ⁻¹' C.flattened.trace.side = oldSide A := by
    rw [← he]
    ext x
    change C.flattened.homeo.symm (C.flattened.homeo (e x)) ∈ S.side ↔ e x ∈ S.side
    rw [C.flattened.homeo.symm_apply_apply]
  refine ⟨_,w,hstat,Diffeomorph.refl P.N.model P.N ∞,φ,?_,?_,?_,?_,side,?_⟩
  · intro x
    change Padding.pad d _ (e (incoming A x)).val = atEnd c.collar x
    exact (congrArg (Padding.pad d _) (hb x)).trans (pad_position c x)
  · intro x
    change (C.flattened.homeo (e (outgoingMap A x))).val =
      atEnd ((a.slice C).collar o (a.product C)) (P.level x)
    rw [← ht,atEnd_slice]
    exact a.at_top C (P.level x)
  · intro x
    exact (a.label C (P.level x)).trans (congrArg S.label (ht x))
  · intro x hx t
    change Padding.pad d _ (e (Surgery.cylinder A (x,t))).val =
      (t.val,(atEnd c.collar x).2)
    rw [hv x hx t,← pad_position]
    rfl
  · have hl : C.flattened.trace.label.comp ⟨φ,φ.continuous⟩ =
        C.flattened.label.comp ⟨e,e.continuous⟩ := by
      apply ContinuousMap.ext
      intro x
      change C.flattened.label (C.flattened.homeo.symm (C.flattened.homeo (e x))) = _
      rw [C.flattened.homeo.symm_apply_apply]
      rfl
    change Nonempty ((S.label.comp ⟨e,e.continuous⟩).HomotopyRel
      (C.flattened.trace.label.comp ⟨φ,φ.continuous⟩)
      (Set.range (incoming A) ∪ Set.range (outgoingMap A) ∪ φ ⁻¹' C.flattened.trace.side))
    rw [hl,side]
    refine ⟨C.relative e hs _ ?_⟩
    rintro x ((⟨y,rfl⟩|⟨y,rfl⟩)|hx)
    · exact .inl (.inl (congrArg Prod.fst (hb y)))
    · rw [← ht]
      exact .inl (.inr (congrArg Prod.fst (a.position _)))
    · exact .inr (show x ∈ e ⁻¹' S.side by rwa [he])

end IndexGeometry.TOP08.Surgery.Normal

namespace IndexGeometry.TOP08.Surgery.Normal
open NormalMapSpec PDSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

/-- Apply the relative boundary identity to the two actual collar inclusions
and allow any representative of the incoming fundamental class. -/
theorem endRelation_of_stationary {X : TopCat.{0}} {n : ℕ} {Y : Set X} {z : H Y n}
    {R : NormalMapSpec.PairMap Y n z} {L : Representative n R.ξ}
    (hn : 2 ≤ n) (w : FixedBordism R.rep L) (hs : StationarySide w) :
    EndRelation (R := R) w := by
  obtain ⟨a,ha,b,hb,u,hu⟩ := Support.SurgeryBoundary.signed_boundary hn w hs
    (inclusion w.bottom (by simp)) (inclusion w.top (by simp)) (fun _ => rfl) (fun _ => rfl)
  exact endRelation_of_cycles a ha b hb u hu

/-- Framed normal surgery relative to the old boundary. The two cell
indices are the dimensions of the core and cocore disks, respectively. -/
theorem framedNormalSurgery : surgeryType := by
  intro X n p r Y z R A bound E
  have hn : 2 ≤ n := by omega
  obtain ⟨G,P,⟨ends⟩,⟨B⟩⟩ := SurgeryProductModel.exists_productModel R A bound E
  obtain ⟨L,w,hw⟩ := realizes_top (R := R) (A := A) (P := P) hn B.strip B.stationary_formal
    B.bottomLevel (B.topLevel ends) B.e B.bottom (B.top_mark ends) B.old B.sideEq
  have hr := endRelation_of_stationary (R := R) hn w hw.1
  exact ⟨G,P,⟨ends⟩,both_indices A P,_,B.glued,L,w,hw,degree_of_relation E B.glued hw hr⟩

end IndexGeometry.TOP08.Surgery.Normal
