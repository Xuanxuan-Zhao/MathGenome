import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MarkedLocalDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MarkedCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.VectorPaths
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_5
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Metrizable.Urysohn

noncomputable section
namespace IndexGeometry.TOP08
open Marking ContinuousMap unitInterval TopologicalSpace
namespace FiberProof
variable {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]

private theorem lift (e : A ≃ₕ B) {x y : A} {b : B}
    (q : Path (e x) b) (r : Path (e y) b) :
    ∃ p : Path x y, q.Homotopic ((p.map e.toFun.continuous).trans r) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  obtain ⟨l, hl⟩ := E.fullyFaithfulFunctor.map_surjective (X := FundamentalGroupoid.mk x)
    (Y := FundamentalGroupoid.mk y) (Path.Homotopic.Quotient.mk (q.trans r.symm))
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  change Path.Homotopic.Quotient.mk (p.map e.toFun.continuous) = Path.Homotopic.Quotient.mk (q.trans r.symm) at hl
  refine ⟨p, ?_⟩
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans, hl,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

private theorem ev [CompactlyGeneratedSpace Z] {u : Z → C(A,B)} {v : Z → A}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun z => u z (v z) := by
  apply continuous_from_compactlyGeneratedSpace
  intro K _ _ _ g hg
  let k : C(K,A) := ⟨_,hv.comp hg⟩
  exact ((continuous_precomp k).comp (hu.comp hg)).eval continuous_id

private theorem postHom [MetrizableSpace Z] {f : C(A,A)} (h : Homotopic f (.id A)) :
    Homotopic (⟨_,continuous_postcomp f⟩ : C(C(Z,A),C(Z,A))) (.id _) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun p => (H.curry p.1).comp p.2, ?_⟩, ?_, ?_⟩⟩
  · apply continuous_compactOpen.mpr
    intro K hK U hU
    have := isCompact_iff_compactSpace.mp hK
    let k : C(K,Z) := ⟨Subtype.val,continuous_subtype_val⟩
    have hc : Continuous (fun p : I × C(Z,A) => H.curry p.1 |>.comp (p.2.comp k)) := by
      apply continuous_of_continuous_uncurry
      exact H.continuous.comp ((continuous_fst.fst).prodMk
        (((continuous_precomp k).comp continuous_fst.snd).eval continuous_snd))
    convert (isOpen_setOfPred_mapsTo isCompact_univ hU).preimage hc using 1
    ext p
    simp [Set.MapsTo, k]
  · intro g
    ext z
    exact H.apply_zero (g z)
  · intro g
    ext z
    exact H.apply_one (g z)

private def post (Z : Type) [TopologicalSpace Z] [MetrizableSpace Z] (e : A ≃ₕ B) :
    C(Z,A) ≃ₕ C(Z,B) where
  toFun := ⟨_,continuous_postcomp e.toFun⟩
  invFun := ⟨_,continuous_postcomp e.invFun⟩
  left_inv := postHom e.left_inv
  right_inv := postHom e.right_inv

private def half (t : I) : I := ⟨t.val / 2, by constructor <;> linarith [t.2.1,t.2.2]⟩

private theorem first {x y z : B} (p : Path x y) (q : Path y z) (t : I) :
    p.trans q (half t) = p t := by
  rw [Path.trans_apply, dite_eq_left (show (half t).val ≤ 1/2 by
    change t.val / 2 ≤ 1/2
    linarith [t.2.2])]
  congr 1
  ext
  change 2 * (t.val / 2) = t.val
  ring

abbrev Fib (e : A ≃ₕ B) (b : B) :=
  {p : A × C(I,B) // p.2 0 = e p.1 ∧ p.2 1 = b}

variable [MetrizableSpace A] [MetrizableSpace B]
set_option maxHeartbeats 800000
theorem contract (e : A ≃ₕ B) (b : B) : ContractibleSpace (Fib e b) := by
  let F := Fib e b
  have : MetrizableSpace F := Topology.IsEmbedding.subtypeVal.metrizableSpace
  let u : C(F,A) := ⟨fun x => x.val.1, continuous_subtype_val.fst⟩
  let v : C(F,A) := .const _ (e.invFun b)
  let w : C(F,B) := .const _ b
  let E := post F e
  let q : Path (E u) w := {
    toFun := fun t => ⟨fun x => x.val.2 t, continuous_subtype_val.snd.eval continuous_const⟩
    continuous_toFun := continuous_of_continuous_uncurry _ (by
      exact (continuous_subtype_val.comp continuous_snd).snd.eval continuous_fst)
    source' := ContinuousMap.ext fun x => x.property.1
    target' := ContinuousMap.ext fun x => x.property.2 }
  let l := e.right_inv.some.evalAt b
  let r : Path (E v) w := {
    toFun := fun t => .const _ (l t)
    continuous_toFun := continuous_of_continuous_uncurry _ (l.continuous.comp continuous_fst)
    source' := ContinuousMap.ext fun _ => l.source
    target' := ContinuousMap.ext fun _ => l.target }
  obtain ⟨p,⟨H⟩⟩ := lift E q r
  let d := (p.map E.toFun.continuous).trans r
  let G : C(I × F,F) := ⟨fun a => ⟨(p a.1 a.2,
      ⟨fun s => d (max (half a.1) s) a.2, by
        exact (continuous_eval_const _).comp (d.continuous.comp (continuous_const.max continuous_id))⟩),
      by
        constructor
        · change d (max (half a.1) 0) a.2 = _
          rw [max_eq_left (show (0 : I) ≤ half a.1 from (half a.1).2.1)]
          exact congrArg (fun g : C(F,B) => g a.2) (first (p.map E.toFun.continuous) r a.1)
        · change d (max (half a.1) 1) a.2 = b
          rw [max_eq_right (show half a.1 ≤ (1 : I) from (half a.1).2.2), d.target]
          rfl⟩, by
    apply Continuous.subtype_mk
    refine (ev (p.continuous.comp continuous_fst) continuous_snd).prodMk ?_
    apply continuous_of_continuous_uncurry
    have hh : Continuous half := by unfold half; fun_prop
    exact ev (Z := (I × F) × I) (v := fun a => a.1.2) (d.continuous.comp ((hh.comp continuous_fst.fst).max continuous_snd))
      continuous_fst.snd⟩
  let x₀ : F := ⟨(e.invFun b,l.toContinuousMap),l.source,l.target⟩
  let J : C(I × F,F) := ⟨fun a => ⟨(u a.2,
    ⟨fun s => H (a.1,s) a.2, (continuous_eval_const _).comp
      (H.continuous.comp (continuous_const.prodMk continuous_id))⟩),
    congrArg (fun g : C(F,B) => g a.2) (Path.Homotopy.source H a.1),
    congrArg (fun g : C(F,B) => g a.2) (Path.Homotopy.target H a.1)⟩, by
    apply Continuous.subtype_mk
    refine (u.continuous.comp continuous_snd).prodMk ?_
    apply continuous_of_continuous_uncurry
    exact ev (Z := (I × F) × I) (v := fun a => a.1.2) (H.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
      continuous_fst.snd⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨G (1,x₀), Homotopic.trans (g := ⟨fun x => G (0,x), by fun_prop⟩)
    ⟨⟨J,?_,?_⟩⟩ ⟨⟨G,fun _ => rfl,?_⟩⟩⟩
  · intro x
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    exact congrArg (fun g : C(F,B) => g x) (H.apply_zero s)
  · intro x
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
    · exact congrArg (fun g : C(F,A) => g x) p.source.symm
    change H (1,s) x = d (max (half 0) s) x
    rw [max_eq_right (show half 0 ≤ s by
      have h : half 0 = 0 := Subtype.ext (by change (0:ℝ)/2 = 0; norm_num)
      rw [h]; exact s.2.1)]
    exact congrArg (fun g : C(F,B) => g x) (H.apply_one s)
  · intro x
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
    · change p 1 x = p 1 x₀
      rw [p.target]; rfl
    change d (max (half 1) s) x = d (max (half 1) s) x₀
    by_cases hs : s ≤ half 1
    · rw [max_eq_left hs]
      unfold d
      rw [first, Path.map_coe, Function.comp_apply, p.target]
      rfl
    · rw [max_eq_right (le_of_not_ge hs)]
      unfold d
      rw [Path.trans_apply, dite_eq_right (show ¬s.val ≤ 1/2 from hs)]
      rfl

omit [MetrizableSpace A] [MetrizableSpace B] in
private theorem preHom [CompactSpace A] [T2Space A] {f : C(A,A)}
    (h : Homotopic f (.id A)) :
    Homotopic (compRightContinuousMap B f) (.id _) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun a => a.2.comp (H.curry a.1),
    continuous_snd.compCM (H.curry.continuous.comp continuous_fst)⟩, ?_, ?_⟩⟩
  · intro g
    ext x
    exact congrArg g (H.apply_zero x)
  · intro g
    ext x
    exact congrArg g (H.apply_one x)

def pre (Z : Type) [TopologicalSpace Z] [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B] (e : A ≃ₕ B) :
    C(B,Z) ≃ₕ C(A,Z) where
  toFun := compRightContinuousMap Z e.toFun
  invFun := compRightContinuousMap Z e.invFun
  left_inv := preHom e.right_inv
  right_inv := preHom e.left_inv

end FiberProof

theorem choicesContractible : contraction := by
  intro M X h k e
  have := h.1
  have := k.1
  exact FiberProof.contract (FiberProof.pre M e) (.id M)

namespace Marking
open JointTopology VectorSpec
variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
  [T2Space M] [T2Space X] [CompactSpace M] [CompactSpace X]

/-- A path of classifying maps on the source with prescribed pulled back ends
descends up to a homotopy relative to both ends. -/
theorem descendPath (e : M ≃ₕ X) {g : C(M,X)} (m : Path e.toFun g) {Y : Type} [TopologicalSpace Y] (a b : C(X,Y))
    (q : C(I × M,Y)) (h : ∀ x, q (0,x) = a (e x)) (k : ∀ x, q (1,x) = b (g x)) :
    ∃ (p : C(I × X,Y)) (H : C((I × I) × M,Y)),
      (∀ x, p (0,x) = a x) ∧ (∀ x, p (1,x) = b x) ∧
      (∀ t x, H ((0,t),x) = q (t,x)) ∧ (∀ t x, H ((1,t),x) = p (t,m t x)) ∧
      (∀ s x, H ((s,0),x) = q (0,x)) ∧ (∀ s x, H ((s,1),x) = q (1,x)) := by
  let E := FiberProof.pre Y e
  let Q : Path (E a) (b.comp g) := ⟨q.curry,ContinuousMap.ext h,ContinuousMap.ext k⟩
  let R : Path (E b) (b.comp g) := m.map (continuous_postcomp b)
  obtain ⟨p,hp⟩ := FiberProof.lift E Q R
  let c : C(C(X,Y) × C(M,X),C(M,Y)) :=
    ⟨fun z => z.1.comp z.2, continuous_fst.compCM continuous_snd⟩
  have hs : ((p.map E.toFun.continuous).trans R).Homotopic
      ((p.prod m).map c.continuous) := by
    have hsq : ((p.trans (Path.refl b)).prod ((Path.refl e.toFun).trans m)).Homotopic
        (p.prod m) := ⟨Path.Homotopic.prodHomotopy (.transRefl p) (.reflTrans m)⟩
    rw [← Path.trans_prod_eq_prod_trans] at hsq
    have hmap := hsq.map c
    rw [Path.map_trans] at hmap
    exact hmap
  obtain ⟨H⟩ := hp.trans hs
  refine ⟨p.toContinuousMap.uncurry,H.toContinuousMap.uncurry,
    fun x => DFunLike.congr_fun p.source x,fun x => DFunLike.congr_fun p.target x,
    fun t x => DFunLike.congr_fun (H.apply_zero t) x,
    fun t x => DFunLike.congr_fun (H.apply_one t) x,?_,?_⟩
  · intro s x
    exact (DFunLike.congr_fun (Path.Homotopy.source H s) x).trans (h x).symm
  · intro s x
    exact (DFunLike.congr_fun (Path.Homotopy.target H s) x).trans (k x).symm

omit [T2Space X] [CompactSpace X] in
/-- A finite vector bundle on the source is identified with the pullback of
a Grassmannian family on the target. -/
theorem descendBundle (e : M ≃ₕ X) (W : VBundle ℝ M) :
    ∃ (a : C(X,G W)) (c : Family W I), ∀ x,
      LinearMap.range (c.j 1 x) = (a (e x)).space := by
  obtain ⟨j,f,hf,_⟩ := VectorPaths.extension W (∅ : Set (Unit × M)) isClosed_empty
    (fun _ _ => 0) (by
      refine ⟨by simp,by simp,0,by simp⟩)
  let u : C(M,G W) := ⟨fun x => f ((),x),by fun_prop⟩
  let H := e.left_inv.some.symm
  obtain ⟨c,hc,_⟩ := VectorPaths.lifting W (u.comp H.toContinuousMap) j (by
    intro x
    change _ = (u (H (0,x))).space
    rw [H.apply_zero]
    exact hf () x)
  refine ⟨u.comp e.invFun,c,fun x => (hc 1 x).trans ?_⟩
  change (u (H (1,x))).space = _
  rw [H.apply_one]
  rfl

/-- When the target bundle can vary, the two prescribed identifications
are joined with their exact end values, at the same finite rank. -/
theorem descendComparisons (e : M ≃ₕ X) {g : C(M,X)} (m : Path e.toFun g) (W : VBundle ℝ M)
    (a b : C(X,G W)) (j k : Family W Unit)
    (hj : ∀ x, LinearMap.range (j.j () x) = (a (e x)).space)
    (hk : ∀ x, LinearMap.range (k.j () x) = (b (g x)).space) :
    ∃ (p : C(I × X,G W)) (c : Family W I),
      (∀ x, p (0,x) = a x) ∧ (∀ x, p (1,x) = b x) ∧
      (∀ x, c.j 0 x = j.j () x) ∧ (∀ x, c.j 1 x = k.j () x) ∧
      ∀ t x, LinearMap.range (c.j t x) = (p (t,m t x)).space := by
  obtain ⟨d,q,hq,h₀,h₁,_⟩ := VectorPaths.realization W ∅ isClosed_empty j k (by simp)
  obtain ⟨p,H,l,r,s,t,u,v⟩ := descendPath e m a b q
    (fun x => VectorPaths.planeEq (by rw [← hq,h₀,hj]))
    (fun x => VectorPaths.planeEq (by rw [← hq,h₁,hk]))
  let F : C((I × M) × I,G W) := ⟨fun z => H ((z.2,z.1.1),z.1.2),by fun_prop⟩
  obtain ⟨c,hc,fix⟩ := VectorPaths.liftFamily F id continuous_id (fun _ => 0)
    (fun _ => 1) continuous_const continuous_const d (fun i x =>
      (hq i x).trans (congrArg JointTopology.Bundles.Grass.Plane.space (s i x).symm))
  refine ⟨p,c,l,r,fun x => ?_,fun x => ?_,fun i x => ?_⟩
  · exact (fix 0 x (.inr fun m n => (u m x).trans (u n x).symm)).trans (h₀ x)
  · exact (fix 1 x (.inr fun m n => (v m x).trans (v n x).symm)).trans (h₁ x)
  · exact (hc i x).trans (congrArg JointTopology.Bundles.Grass.Plane.space (t i x))

/-- Allow the normal bundle itself to vary over the source cylinder, as
when comparing different embeddings. Values of j away from the ends
are immaterial. -/
theorem descendCylinder (e : M ≃ₕ X) {g : C(M,X)} (m : Path e.toFun g)
    (W : VBundle ℝ (I × M)) (a b : C(X,G W)) (j : Maps W Unit)
    (valid : ValidOn W {z | z.2.1 = 0 ∨ z.2.1 = 1} j)
    (hj : ∀ x, LinearMap.range (j () (0,x)) = (a (e x)).space)
    (hk : ∀ x, LinearMap.range (j () (1,x)) = (b (g x)).space) :
    ∃ (p : C(I × X,G W)) (c : Family W Unit),
      (∀ x, p (0,x) = a x) ∧ (∀ x, p (1,x) = b x) ∧
      (∀ x, c.j () (0,x) = j () (0,x)) ∧ (∀ x, c.j () (1,x) = j () (1,x)) ∧
      ∀ t x, LinearMap.range (c.j () (t,x)) = (p (t,m t x)).space := by
  obtain ⟨d,q,hq,fix⟩ := VectorPaths.extension W {z : Unit × I × M | z.2.1 = 0 ∨ z.2.1 = 1} ((isClosed_eq continuous_snd.fst
    continuous_const).union (isClosed_eq continuous_snd.fst continuous_const)) j valid
  have h₀ (x : M) := fix () (0,x) (.inl rfl)
  have h₁ (x : M) := fix () (1,x) (.inr rfl)
  let Q : C(I × M,G W) := ⟨fun z => q ((),z),by fun_prop⟩
  obtain ⟨p,H,l,r,s,t,u,v⟩ := descendPath e m a b Q
    (fun x => VectorPaths.planeEq (by change (q ((),0,x)).space = _; rw [← hq,h₀,hj]))
    (fun x => VectorPaths.planeEq (by change (q ((),1,x)).space = _; rw [← hq,h₁,hk]))
  let F : C((I × M) × I,G W) := ⟨fun z => H ((z.2,z.1.1),z.1.2),by fun_prop⟩
  obtain ⟨c,hc,hfix⟩ := VectorPaths.liftFamily F Prod.snd continuous_snd (fun _ => 0)
    (fun _ => 1) continuous_const continuous_const d (fun i x => by
      cases i
      exact (hq () x).trans (congrArg JointTopology.Bundles.Grass.Plane.space
        (s x.1 x.2).symm))
  refine ⟨p,c,l,r,fun x => ?_,fun x => ?_,fun i x => ?_⟩
  · exact (hfix () (0,x) (.inr fun m n => (u m x).trans (u n x).symm)).trans (h₀ x)
  · exact (hfix () (1,x) (.inr fun m n => (v m x).trans (v n x).symm)).trans (h₁ x)
  · exact (hc () (i,x)).trans (congrArg JointTopology.Bundles.Grass.Plane.space (t i x))

end Marking
end IndexGeometry.TOP08

noncomputable section
namespace IndexGeometry.TOP08.Marking
open JointTopology JointTopology.Bundles TOP05 TOP05.BordismSpec GEO12 NormalSpec
open Bundle Matrix Set
open scoped Matrix
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] {r d : ℕ}

namespace SubspaceAtlas

abbrev Mat (d r : ℕ) := Matrix (Fin d) (Fin r) ℝ

structure Atlas (D : X → Submodule ℝ (V d)) (r : ℕ) where
  U : X → Set X
  opened : ∀ a, IsOpen (U a)
  covers : ∀ a, a ∈ U a
  A : X → X → Mat d r
  cont : ∀ a, ContinuousOn (A a) (U a)
  inj : ∀ a x, x ∈ U a → Function.Injective (A a x).mulVec
  image : ∀ a x, x ∈ U a → LinearMap.range (A a x).mulVecLin = D x

variable {D : X → Submodule ℝ (V d)}

theorem existsAtlas (h : Projection.Subbundle (VBundle.trivial ℝ X d) D)
    (hr : ∀ x, Module.finrank ℝ (D x) = r) : Nonempty (Atlas D r) := by
  have aux (x : X) : ∃ (U : Set X) (A : X → Mat d r),
      IsOpen U ∧ x ∈ U ∧ ContinuousOn A U ∧
      ∀ y ∈ U, Function.Injective (A y).mulVec ∧ LinearMap.range (A y).mulVecLin = D y := by
    obtain ⟨U,n,s,ho,hx,c,hs⟩ := h x
    have hn : n = r := by
      rw [← hr x, ← (hs x hx).2]
      exact (Fintype.card_fin n).symm.trans (finrank_span_eq_card (hs x hx).1).symm
    subst n
    refine ⟨U,fun y => Matrix.of fun i j => s j y i,ho,hx,?_,?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      apply continuous_matrix
      intro i j
      let e := Trivial.homeomorphProd X (V d)
      exact (continuous_apply i).comp (e.continuous.comp
        (continuousOn_iff_continuous_domRestrict.mp (c j))).snd
    · intro y hy
      refine ⟨Matrix.mulVec_injective_iff.mpr (hs y hy).1,?_⟩
      rw [Matrix.range_mulVecLin]
      exact (hs y hy).2
  choose U A ho hx c hs using aux
  exact ⟨⟨U,ho,hx,A,c,fun a x h => (hs a x h).1,fun a x h => (hs a x h).2⟩⟩

open private gram from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection

def dual (A : Mat d r) : Mat r d := (Aᴴ * A)⁻¹ * Aᴴ

namespace Atlas
variable (T : Atlas D r)

lemma left (a x : X) (h : x ∈ T.U a) (v : V r) :
    dual (T.A a x) *ᵥ (T.A a x *ᵥ v) = v := by
  rw [mulVec_mulVec,dual,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (gram (T.inj a x h)),
    one_mulVec]

lemma right (a x : X) (h : x ∈ T.U a) (v : V d) (hv : v ∈ D x) :
    T.A a x *ᵥ (dual (T.A a x) *ᵥ v) = v := by
  rw [← T.image a x h] at hv
  obtain ⟨u,rfl⟩ := hv
  rw [mulVecLin_apply,T.left a x h]

lemma dual_cont (a : X) : ContinuousOn (fun x => dual (T.A a x)) (T.U a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let A : T.U a → Mat d r := fun x => T.A a x.val
  have c : Continuous A := continuousOn_iff_continuous_domRestrict.mp (T.cont a)
  have ci : Continuous (fun x => ((A x)ᴴ * A x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine (continuousAt_matrix_inv ((A x)ᴴ * A x) ?_).comp (f := fun z => (A z)ᴴ * A z)
      (c.matrix_conjTranspose.matrix_mul c).continuousAt
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (gram (T.inj a x.val x.property)).ne_zero
  exact ci.matrix_mul c.matrix_conjTranspose

def core : VectorBundleCore ℝ X (V r) X where
  baseSet := T.U
  isOpen_baseSet := T.opened
  indexAt := id
  mem_baseSet_at := T.covers
  coordChange a b x := (dual (T.A b x) * T.A a x).mulVecLin.toContinuousLinearMap
  coordChange_self a x h v := by
    change _ *ᵥ v = v
    rw [← mulVec_mulVec,T.left a x h]
  coordChange_comp a b c x h v := by
    change (dual (T.A c x) * T.A b x) *ᵥ ((dual (T.A b x) * T.A a x) *ᵥ v) = (dual (T.A c x) * T.A a x) *ᵥ v
    simp only [← mulVec_mulVec]
    rw [T.right b x h.1.2 _ (by rw [← T.image a x h.1.1]; exact ⟨v,rfl⟩)]
  continuousOn_coordChange a b := by
    apply continuousOn_clm_apply.mpr
    intro v
    rw [continuousOn_iff_continuous_domRestrict]
    have ca := continuousOn_iff_continuous_domRestrict.mp
      ((T.cont a).mono (inter_subset_left (t := T.U b)))
    have cb := continuousOn_iff_continuous_domRestrict.mp
      ((T.dual_cont b).mono (inter_subset_right (s := T.U a)))
    exact (cb.matrix_mul ca).matrix_mulVec continuous_const

def bundle : JointTopology.VBundle ℝ X where
  F := V r
  E := T.core.Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (V r))
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ (V r))

def incl (x : X) : T.bundle.E x →ₗ[ℝ] V d := (T.A x x).mulVecLin

lemma incl_range (x : X) : LinearMap.range (T.incl x) = D x := T.image x x (T.covers x)

lemma incl_cont : Continuous (fun p : T.bundle.Total => T.incl p.1 p.2) := by
  have hp : Continuous (fun p : T.bundle.Total => p.1) :=
    FiberBundle.continuous_proj T.bundle.F T.bundle.E
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := T.core.localTriv p.1
  have he : ContinuousAt e p := e.continuousAt (T.covers p.1)
  have ha : ContinuousAt (fun q : T.bundle.Total => T.A p.1 q.1) p :=
    ((T.cont p.1).continuousAt ((T.opened p.1).mem_nhds (T.covers p.1))).comp hp.continuousAt
  have hm : Continuous (fun z : Mat d r × V r => z.1 *ᵥ z.2) := continuous_fst.matrix_mulVec continuous_snd
  apply (hm.continuousAt.comp (ha.prodMk_nhds he.snd)).congr
  filter_upwards [hp.continuousAt.preimage_mem_nhds ((T.opened p.1).mem_nhds (T.covers p.1))] with q hq
  change T.A p.1 q.1 *ᵥ ((dual (T.A p.1 q.1) * T.A q.1 q.1) *ᵥ q.2) = T.A q.1 q.1 *ᵥ q.2
  rw [← mulVec_mulVec]
  exact T.right p.1 q.1 hq _ (by rw [← T.incl_range q.1]; exact ⟨q.2,rfl⟩)

def injection : GrassSpec.Injection T.bundle d :=
  ⟨T.incl,fun x => T.inj x x (T.covers x),T.incl_cont⟩

def equiv (x : X) : T.bundle.E x ≃ₗ[ℝ] D x :=
  (LinearEquiv.ofInjective (T.incl x) (T.injection.inj x)).trans
    (LinearEquiv.ofEq _ _ (T.incl_range x))

lemma equiv_val (x : X) (v : T.bundle.E x) :
    (T.equiv x v).val = T.incl x v := rfl

lemma reflects {Z : Type} [TopologicalSpace Z] (p : Z → X) (v : ∀ z, D (p z))
    (hp : Continuous p) (hv : Continuous fun z => (v z).val) :
    Continuous fun z => (⟨p z,(T.equiv (p z)).symm (v z)⟩ : T.bundle.Total) := by
  apply Grassmann.reflects T.injection _ hp
  refine hv.congr fun z => ?_
  exact congrArg Subtype.val ((T.equiv (p z)).apply_symm_apply (v z)).symm

end Atlas
end SubspaceAtlas

open JointTopology.Grid ContinuousMap unitInterval

/-- A sign on frames with the induced topology on the subspace bundle. -/
structure Signs (D : X → Submodule ℝ (V d)) (r : ℕ) where
  sign : ∀ x, Module.Basis (Fin r) ℝ (D x) → ℝ
  unit : ∀ x b, |sign x b| = 1
  change : ∀ x a b, sign x b = polarity (a.toMatrix b).det * sign x a
  cont : ∀ {Z : Type} [TopologicalSpace Z] (q : Z → X), Continuous q →
    ∀ c : ∀ z, Module.Basis (Fin r) ℝ (D (q z)), (∀ i, Continuous fun z => (c z i).val) →
      Continuous fun z => sign (q z) (c z)

variable {Y : Type} [TopologicalSpace Y] {D : X → Submodule ℝ (V d)}

structure Along (o : Signs D r) (f g : C(Y,X)) where
  move : ∀ y, D (f y) ≃ₗ[ℝ] D (g y)
  forward : ∀ {Z : Type} [TopologicalSpace Z] (p : Z → Y) (v : ∀ z, D (f (p z))),
    Continuous p → Continuous (fun z => (v z).val) →
    Continuous (fun z => (move (p z) (v z)).val)
  backward : ∀ {Z : Type} [TopologicalSpace Z] (p : Z → Y) (v : ∀ z, D (g (p z))),
    Continuous p → Continuous (fun z => (v z).val) →
    Continuous (fun z => ((move (p z)).symm (v z)).val)
  oriented : ∀ y b, o.sign (g y) (b.map (move y)) = o.sign (f y) b

theorem signConstant (f : I → ℝ) (c : Continuous f) (u : ∀ t, |f t| = 1) :
    f 1 = f 0 := by
  have avoid (x y : I) (hx : f x = -1) (hy : f y = 1) : False := by
    obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
      (mem_univ x) (mem_univ y) c.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f x) (f y) by rw [hx,hy]; constructor <;> norm_num)
    simpa [ht] using u t
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (u 1) with h|h <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (u 0) with k|k
  · exact h.trans k.symm
  · exact (avoid _ _ k h).elim
  · exact (avoid _ _ h k).elim
  · exact h.trans k.symm

theorem existsTransport [CompactSpace X] [T2Space X]
    (T : SubspaceAtlas.Atlas D r) (o : Signs D r) {f g : C(Y,X)} (h : f.Homotopic g) :
    Nonempty (Along o f g) := by
  obtain ⟨H⟩ := h
  let W := T.bundle
  let c := trivializationAt W.F W.E
  have num : NumerableBy (fun U => ∃ e : Trivialization W.F W.proj,
      e.IsLinear ℝ ∧ U ⊆ e.baseSet) :=
    ⟨_,fun x => (c x).baseSet,paracompactNumerable _
      (fun x => (c x).open_baseSet) (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
      fun x => ⟨c x,inferInstance,Subset.rfl⟩⟩
  let K := H.toContinuousMap.comp (.prodSwap)
  let i (t : I) : C(Y,X) := ⟨fun y => K (y,t),by fun_prop⟩
  rw [show f = i 0 from ContinuousMap.ext fun y => (H.apply_zero y).symm,
    show g = i 1 from ContinuousMap.ext fun y => (H.apply_one y).symm]
  obtain ⟨L⟩ := ((JointTopology.Covering.vector.{0,0} W num).1.1 K).1
  let E (y : Y) (s t : I) : W.E (i s y) ≃ₗ[ℝ] W.E (i t y) :=
    { toEquiv := (L.move y s t).toEquiv
      map_add' := fun v w => L.respects y s t none v w
      map_smul' := fun r v => L.respects y s t (some ⟨r⟩) v v }
  let A (y : Y) (s t : I) : D (i s y) ≃ₗ[ℝ] D (i t y) :=
    ((T.equiv _).symm.trans (E y s t)).trans (T.equiv _)
  have joint {Z : Type} [TopologicalSpace Z] (p : Z → Y) (s t : Z → I)
      (v : ∀ z, D (i (s z) (p z))) (cp : Continuous p) (cs : Continuous s) (ct : Continuous t)
      (cv : Continuous fun z => (v z).val) :
      Continuous fun z => (A (p z) (s z) (t z) (v z)).val :=
    T.incl_cont.comp (L.joint p s t (fun z => (T.equiv _).symm (v z)) cp cs ct
      (T.reflects _ v (K.continuous.comp (cp.prodMk cs)) cv))
  refine ⟨⟨fun y => A y 0 1,fun p v cp cv =>
    joint p (fun _ => 0) (fun _ => 1) v cp continuous_const continuous_const cv,?_,?_⟩⟩
  · intro Z _ p v cp cv
    refine (joint p (fun _ => 1) (fun _ => 0) v cp continuous_const continuous_const cv).congr ?_
    intro z
    change (T.equiv _ (L.move (p z) 1 0 _)).val = (T.equiv _ ((L.move (p z) 0 1).symm _)).val
    rw [L.reverse]
    rfl
  · intro y b
    let B (t : I) := b.map (A y 0 t)
    have cB (j) : Continuous fun t => (B t j).val :=
      joint (fun _ => y) (fun _ => 0) id (fun _ => b j)
        continuous_const continuous_const continuous_id continuous_const
    have hb : B 0 = b := by
      ext j : 1
      change T.equiv _ (L.move y 0 0 ((T.equiv _).symm (b j))) = b j
      rw [L.same,LinearEquiv.apply_symm_apply]
    have he := signConstant _ (o.cont (fun t => K (y,t)) (by fun_prop) B cB)
      (fun t => o.unit _ _)
    rw [hb] at he
    exact he

variable {M : Manifold}

/-- The normal space has the actual codimension, including rank zero. -/
theorem normalRank [CompactSpace M] (u : M → V d) (hu : Embedded M u) (x : M) :
    d = M.dim + Module.finrank ℝ (normal M u x) := by
  obtain ⟨e,_⟩ := ((NormalBundles.ambient M).2 d u hu).2 x
  have ht : Module.finrank ℝ (Tangent M x) = M.dim := by
    change Module.finrank ℝ (V M.dim) = M.dim
    simp [V]
  have he := e.finrank_eq
  rw [Module.finrank_prod,ht,Module.finrank_pi,Fintype.card_fin] at he
  exact he.symm

theorem normalAtlas [CompactSpace M] (u : M → V d) (hu : Embedded M u)
    (hd : d = M.dim + r) : Nonempty (SubspaceAtlas.Atlas (normal M u) r) := by
  apply SubspaceAtlas.existsAtlas (((NormalBundles.ambient M).2 d u hu).1.2.1)
  intro x
  exact Nat.add_left_cancel ((normalRank u hu x).symm.trans hd)

theorem orientedNormal [CompactSpace M] (u : M → V d) (hu : Embedded M u)
    (hd : d = M.dim + r) (o : GEO12.Orientation M) :
    ∃ s : Signs (normal M u) r, ∀ x b c,
      o.sign x b * s.sign x c = polarity (ordered hd (derivative M u x) b c).det := by
  obtain ⟨s,h,tf,ch,co⟩ := (NormalBundles.induced M o d u hu).1 r hd
  exact ⟨⟨s,h,ch,fun {_} _ => co _⟩,tf⟩

theorem inverseNormal [CompactSpace M] (u : M → V d) (hu : Embedded M u)
    (hd : d = M.dim + r) (o : GEO12.Orientation M) (e : M ≃ₕ X) :
    ∃ (s : Signs (normal M u) r) (t : Along s (.id M) (e.invFun.comp e.toFun)),
      ∀ x b c, o.sign x b * s.sign (e.invFun (e x)) (c.map (t.move x)) =
        polarity (ordered hd (derivative M u x) b c).det := by
  obtain ⟨s,hs⟩ := orientedNormal u hu hd o
  obtain ⟨t⟩ := existsTransport (normalAtlas u hu hd).some s e.left_inv.symm
  refine ⟨s,t,fun x b c => ?_⟩
  exact (congrArg (o.sign x b * ·) (t.oriented x c)).trans (hs x b c)

namespace ChartSigns
open PlaneBundle

variable (W : JointTopology.VBundle ℝ Y) (p : C(Y,X)) (o : Signs D r)
  (h : W.rank = r) (L : ∀ y, W.E y ≃ₗ[ℝ] D (p y))

def model (h : W.rank = r) : Module.Basis (Fin r) ℝ W.F :=
  (Module.finBasis ℝ W.F).reindex (finCongr h)

def basisAt (h : W.rank = r) (L : ∀ y, W.E y ≃ₗ[ℝ] D (p y))
    (a y : Y) (hy : y ∈ (chart W a).baseSet) :=
  (model W h).map (((chart W a).continuousLinearEquivAt ℝ y hy).symm.toLinearEquiv.trans (L y))

lemma transition (h : W.rank = r) (L : ∀ y, W.E y ≃ₗ[ℝ] D (p y))
    (a b y : Y) (ha : y ∈ (chart W a).baseSet) (hb : y ∈ (chart W b).baseSet) :
    ((basisAt W p h L b y hb).toMatrix (basisAt W p h L a y ha)).det =
      LinearMap.det ((chart W a).coordChangeL ℝ (chart W b) y).toLinearEquiv.toLinearMap := by
  rw [← LinearMap.det_toMatrix (model W h),
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨ha,hb⟩]
  congr 1
  ext i j
  simp [basisAt,Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]

lemma bool_sign (s : Y → ℝ) (hc : Continuous s) (hu : ∀ x, |s x| = 1) :
    Continuous (fun x => decide (0 < s x)) := by
  rw [continuous_bool_rng true]
  have he : (fun x => decide (0 < s x)) ⁻¹' {true} = {x | 0 < s x} := by
    ext; simp
  rw [he]
  refine ⟨?_,isOpen_lt continuous_const hc⟩
  have he' : {x | 0 < s x} = {x | s x = 1} := by
    ext x
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hu x) with h|h <;> norm_num [h]
  rw [he']
  exact isClosed_eq hc continuous_const

def orientation (h : W.rank = r) (L : ∀ y, W.E y ≃ₗ[ℝ] D (p y))
    (cL : Continuous (fun z : W.Total => (L z.1 z.2).val)) : FrameOrientation W where
  sign a := ⟨fun y => decide (0 < o.sign (p y.val) (basisAt W p h L a y.val y.property)),by
    apply bool_sign _ _ (fun _ => o.unit _ _)
    refine o.cont (fun y : (chart W a).baseSet => p y.val)
      (p.continuous.comp continuous_subtype_val) (fun y => basisAt W p h L a y.val y.property) ?_
    intro i
    have hv := (chart W a).continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk (continuous_const (y := model W h i)))
      (fun y : (chart W a).baseSet => ⟨y.property,mem_univ _⟩)
    apply (cL.comp hv).congr
    intro y
    simp [basisAt,Trivialization.continuousLinearEquivAt_symm_apply]⟩
  compatible a b y ha hb := by
    change decide (0 < o.sign (p y) (basisAt W p h L a y ha)) =
      decide (0 < o.sign (p y) (basisAt W p h L b y hb)) ↔ _
    rw [o.change _ (basisAt W p h L b y hb) (basisAt W p h L a y ha),
      transition W p h L a b y ha hb]
    unfold polarity
    split <;> rename_i ht
    · simp [ht]
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
        (o.unit (p y) (basisAt W p h L b y hb)) with hs|hs <;> norm_num [ht,hs]

end ChartSigns
open PlaneBundle

namespace SubspaceAtlas.Atlas

def pull (T : SubspaceAtlas.Atlas D r) (p : C(Y,X)) : SubspaceAtlas.Atlas (D ∘ p) r where
  U a := p ⁻¹' T.U (p a)
  opened _a := (T.opened _).preimage p.continuous
  covers _a := T.covers _
  A a y := T.A (p a) (p y)
  cont _a := (T.cont _).comp p.continuous.continuousOn (fun _ h => h)
  inj _a _y := T.inj _ _
  image _a _y := T.image _ _

end SubspaceAtlas.Atlas

/-- A constant-rank plane bundle with the given oriented subspace fibres.
The chosen frame is indexed in the actual order used in NormalSpec.frame. -/
structure Presentation (p : C(Y,X)) (s : Signs D r) where
  A : NormalSpec.Oriented Y
  rank : ∀ y, A.bundle.rank y = r
  L : ∀ y, A.bundle.Fiber y ≃ₗ[ℝ] D (p y)
  plots : ∀ {Z : Type} [TopologicalSpace Z] (q : Z → Y) (v : ∀ z, A.bundle.Fiber (q z)),
    Continuous q →
    (Continuous (fun z => A.bundle.point (q z) (v z)) ↔
      Continuous (fun z => (L (q z) (v z)).val))
  signed : ∀ y, chartSign A y =
    s.sign (p y) (((frame A y).map (L y)).reindex
      (finCongr ((A.bundle.dimension _).trans (rank y))))

namespace Presentation

theorem part (p : C(Y,X)) (s : Signs D r) (T : SubspaceAtlas.Atlas D r)
    (n : ℕ) (hn : ∀ _ : Y, n = r) :
    ∃ W : JointTopology.VBundle ℝ Y, W.rank = n ∧
      ∃ (o : FrameOrientation W) (L : ∀ y, W.E y ≃ₗ[ℝ] D (p y)),
      (∀ {Z : Type} [TopologicalSpace Z] (q : Z → Y) (v : ∀ z, W.E (q z)), Continuous q →
        (Continuous (fun z => (⟨q z,v z⟩ : W.Total)) ↔
         Continuous (fun z => (L (q z) (v z)).val))) ∧
      ∀ y (h : W.rank = r),
        (if o.sign y ⟨y,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩ then (1:ℝ) else -1) =
          s.sign (p y) (ChartSigns.basisAt W p h L y y
            (FiberBundle.mem_baseSet_trivializationAt _ _ _)) := by
  cases isEmpty_or_nonempty Y with
  | inl empty =>
    let W := JointTopology.VBundle.trivial ℝ Y n
    refine ⟨W,by change Module.finrank ℝ (V n) = n; simp [V],
      ⟨fun a => isEmptyElim a,fun a => isEmptyElim a⟩,fun y => isEmptyElim y,?_,
      fun y => isEmptyElim y⟩
    intro Z _ q v _
    have : IsEmpty Z := ⟨fun z => isEmptyElim (q z)⟩
    exact ⟨fun _ => continuous_of_const fun a => isEmptyElim a,
      fun _ => continuous_of_const fun a => isEmptyElim a⟩
  | inr ne =>
    let S := T.pull p
    have h : S.bundle.rank = r := by
      change Module.finrank ℝ (V r) = r
      simp [V]
    let o := ChartSigns.orientation S.bundle p s h S.equiv S.incl_cont
    refine ⟨S.bundle,h.trans (hn ne.some).symm,o,S.equiv,?_,?_⟩
    · intro Z _ q v cq
      refine ⟨fun cv => S.incl_cont.comp cv,fun cv => ?_⟩
      have hc := S.reflects q (fun z => S.equiv (q z) (v z)) cq cv
      simpa only [LinearEquiv.symm_apply_apply] using hc
    · intro y h'
      let b := ChartSigns.basisAt S.bundle p h S.equiv y y
        (FiberBundle.mem_baseSet_trivializationAt _ _ _)
      change (if decide (0 < s.sign (p y) b) then (1:ℝ) else -1) = s.sign (p y) b
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (s.unit (p y) b) with hs|hs <;> norm_num [hs]

theorem exists_presentation (p : C(Y,X)) (s : Signs D r) (T : SubspaceAtlas.Atlas D r) :
    Nonempty (Presentation p s) := by
  let f : C(Y,ℕ) := .const _ r
  let q (n : ℕ) : C(Level f n,X) :=
    ⟨fun y => p y.val,p.continuous.comp continuous_subtype_val⟩
  choose W hw o L plot sign using fun n => part (q n) s T n (fun y => y.property.symm)
  let A : NormalSpec.Oriented Y := ⟨⟨f,W,hw⟩,o⟩
  refine ⟨⟨A,fun _ => rfl,fun y => L r ⟨y,rfl⟩,?_,?_⟩⟩
  · intro Z _ a v ca
    let b : Z → Level f r := fun z => ⟨a z,rfl⟩
    exact (Transport.level_cont A.bundle r b v).trans (plot r b v (ca.subtype_mk _))
  · intro y
    refine (sign r ⟨y,rfl⟩ (hw r)).trans ?_
    apply congrArg (s.sign (p y))
    ext i : 1
    rfl

end Presentation

namespace AssemblyPlots
open PlaneBundle.Assembly
variable {J : Type} [TopologicalSpace J] [DiscreteTopology J]
    (f : C(X,J)) (B : ∀ j, JointTopology.VBundle ℝ (Level f j)) (j : J)

def base (x : Level f j) : PlaneBundle.Assembly.Base f B (B j).rank :=
  ⟨x.val,by change (B (f x.val)).rank = _; rw [x.property]⟩

def encode (x : Level f j) :=
  (VectorBundle.continuousLinearEquivAt ℝ (B j).F (B j).E x).trans
    (coordinates (B j) _ rfl)

lemma coord (a x : Level f j) (h : x ∈ (chart (B j) a).baseSet) (v : (B j).E x) :
    let C := core f B (B j).rank
    ((C.localTrivAt (base f B j a))
      ⟨base f B j x,encode f B j x v⟩).2 =
    coordinates (B j) _ rfl ((chart (B j) a) ⟨x,v⟩).2 := by
  let idx (z : Level f j) : Index f B (B j).rank := ⟨j,z,rfl⟩
  have eq (z : Level f j) : (core f B (B j).rank).indexAt (base f B j z) = idx z := by
    obtain ⟨z,hz⟩ := z
    subst j
    rfl
  dsimp only [VectorBundleCore.localTrivAt,VectorBundleCore.localTriv_apply]
  rw [eq,eq]
  change transition f B (B j).rank ⟨j,⟨x,rfl⟩⟩ ⟨j,⟨a,rfl⟩⟩ (base f B j x) _ = _
  rw [same f B (B j).rank _ _ _ x.property]
  change ((coordinates (B j) _ rfl).arrowCongr (coordinates (B j) _ rfl)
    ((chart (B j) x).coordChangeL ℝ (chart (B j) a) x).toContinuousLinearMap)
    (encode f B j x v) = _
  rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
    ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,h⟩]
  simp only [encode, ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  change coordinates (B j) _ rfl (((chart (B j) a).continuousLinearEquivAt ℝ x h)
    (((chart (B j) x).continuousLinearEquivAt ℝ x _).symm
      (((chart (B j) x).continuousLinearEquivAt ℝ x _) v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma plot (q : Y → Level f j) (hq : Continuous q) (v : ∀ y, (B j).E (q y)) :
    Continuous (fun y => (⟨base f B j (q y),encode f B j (q y) (v y)⟩ :
      (core f B (B j).rank).TotalSpace)) ↔
    Continuous (fun y => (⟨q y,v y⟩ : (B j).Total)) := by
  have hb : Continuous fun y => base f B j (q y) :=
    (continuous_subtype_val.comp hq).subtype_mk _
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro y
  rw [FiberBundle.continuousAt_totalSpace,FiberBundle.continuousAt_totalSpace,
    and_iff_right hb.continuousAt, and_iff_right hq.continuousAt]
  let e := coordinates (B j) _ rfl
  have he := (e.toHomeomorph.isInducing.continuousAt_iff
    (f := fun z => ((chart (B j) (q y)) ⟨q z,v z⟩).2) (x := y))
  refine Iff.trans ?_ he.symm
  apply Iff.intro <;> intro hc <;> apply hc.congr
  all_goals
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((chart (B j) (q y)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with z hz
    first | exact coord f B j (q y) (q z) hz (v z) | exact (coord f B j (q y) (q z) hz (v z)).symm

end AssemblyPlots

open NormalMapSpec
namespace AssemblyPlots
open PlaneBundle.Assembly
variable {A : NormalSpec.Oriented X}

def zeroBlock (A : NormalSpec.Oriented X) (x : X) :
    A.bundle.Fiber x ≃ₗ[ℝ] (stabilized A 0).Fiber x :=
  let e : A.bundle.Fiber x ≃ₗ[ℝ] A.bundle.Fiber x × V 0 :=
    { toFun := fun v => (v,0)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun v => Prod.ext rfl (Subsingleton.elim _ _)
      map_add' := by simp
      map_smul' := by simp }
  e.trans (block (X := TopCat.of X) A 0 x)

lemma zero_apply (x : X) (v : A.bundle.Fiber x) :
    zeroBlock A x v = block (X := TopCat.of X) A 0 x (v,0) := rfl

lemma sigmaBlock (n : ℕ) (x : Level A.bundle.rank n) (v : A.bundle.Fiber x.val) :
    let B := PlaneBundle.trivial ℝ X 0
    let f := A.bundle.rank.prodMk B.rank
    let W := fun i => (A.bundle.jointLeft B i).sum (A.bundle.jointRight B i)
    let y : Level f (n,0) := ⟨x.val,Prod.ext x.property rfl⟩
    (stabilized A 0).point x.val (zeroBlock A x.val v) =
      (⟨(W (n,0)).rank,⟨base f W (n,0) y,encode f W (n,0) y
        (Transport.atLevel A.bundle n x v,0)⟩⟩ : (stabilized A 0).Total) := by
  obtain ⟨x,h⟩ := x
  subst n
  rfl

lemma zero_plot (n : ℕ) (q : Y → Level A.bundle.rank n) (hq : Continuous q)
    (v : ∀ y, A.bundle.Fiber (q y).val) :
    Continuous (fun y => (stabilized A 0).point (q y).val (zeroBlock A (q y).val (v y))) ↔
      Continuous (fun y => A.bundle.point (q y).val (v y)) := by
  let B := PlaneBundle.trivial ℝ X 0
  let f := A.bundle.rank.prodMk B.rank
  let W := fun i => (A.bundle.jointLeft B i).sum (A.bundle.jointRight B i)
  let i := (n,0)
  let b : Y → Level f i := fun y => ⟨(q y).val,Prod.ext (q y).property rfl⟩
  have cb : Continuous b := (continuous_subtype_val.comp hq).subtype_mk _
  let u (y : Y) := Transport.atLevel A.bundle n (q y) (v y)
  let w : ∀ y, (W i).E (b y) := fun y => (u y,0)
  simp_rw [sigmaBlock n (q _) _]
  refine ((Topology.IsEmbedding.sigmaMk («σ» := fun j => ((stabilized A 0).part j).Total)
    (i := (W i).rank)).isInducing.continuous_iff.symm.trans ?_)
  refine (plot f W i b cb w).trans (Iff.trans ?_ (Transport.level_cont A.bundle n q v).symm)
  let L := A.bundle.jointLeft B i
  let R := A.bundle.jointRight B i
  let l : Level f i → Level A.bundle.rank n := fun x => ⟨x.val,congrArg Prod.fst x.property⟩
  let H := FiberBundle.Prod.isInducing_diag L.F L.E R.F R.E
  let U := A.bundle.part n
  constructor
  · intro c
    exact (Pullback.continuous_lift U.F U.E l).comp (H.continuous.comp c).fst
  · intro c
    apply H.continuous_iff.mpr
    have cl : Continuous (fun y => (⟨b y,u y⟩ : L.Total)) :=
      (inducing_pullbackTotalSpaceEmbedding U.F U.E l).continuous_iff.mpr (cb.prodMk c)
    exact cl.prodMk ((Trivialization.continuous_zeroSection (R := ℝ) (F := R.F) (E := R.E)).comp cb)

lemma zero_cont (rank : ∀ x, A.bundle.rank x = r) (q : Y → X) (hq : Continuous q)
    (v : ∀ y, A.bundle.Fiber (q y)) :
    Continuous (fun y => (stabilized A 0).point (q y) (zeroBlock A (q y) (v y))) ↔
      Continuous (fun y => A.bundle.point (q y) (v y)) :=
  zero_plot r (fun y => ⟨q y,rank _⟩) (hq.subtype_mk _) v

end AssemblyPlots

open AssemblyPlots

theorem zeroFrame (A : NormalSpec.Oriented X) (x : X) :
    ((blockFrame A 0 x).map (zeroBlock A x).symm).reindex finSumFinEquiv = frame A x := by
  ext i : 1
  rw [Module.Basis.reindex_apply,Module.Basis.map_apply]
  apply (zeroBlock A x).injective
  refine ((zeroBlock A x).apply_symm_apply _).trans ?_
  rw [AssemblyPlots.zero_apply]
  let j : Fin (A.bundle.part (A.bundle.rank x)).rank ⊕ Fin 0 := Sum.inl i
  have hj : finSumFinEquiv.symm i = j := ((Equiv.symm_apply_eq finSumFinEquiv).mpr (by rfl))
  rw [hj]
  unfold blockFrame
  rw [Module.Basis.map_apply]
  exact congrArg (block (X := TopCat.of X) A 0 x)
    (Prod.ext (Module.Basis.prod_apply_inl_fst _ _ i) (Module.Basis.prod_apply_inl_snd _ _ i))

lemma ordered_congr {x : M} (L : Tangent M x →ₗ[ℝ] V d) (b : Frame M x)
    {k : ℕ} (h : k = r) (hd : d = M.dim + r)
    (c : Module.Basis (Fin k) ℝ (perp (LinearMap.range L))) :
    ordered hd L b (c.reindex (finCongr h)) =
      ordered (hd.trans (congrArg (M.dim + ·) h.symm)) L b c := by
  subst k
  have h' : c.reindex (finCongr (rfl : r = r)) = c := by ext i : 1; rw [Module.Basis.reindex_apply]; rfl
  rw [h']

namespace Build

lemma map_reindex {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    {i j : Type} (b : Module.Basis i ℝ E) (L : E ≃ₗ[ℝ] F) (e : i ≃ j) :
    (b.reindex e).map L = (b.map L).reindex e := by
  ext k : 1
  simp only [Module.Basis.map_apply,Module.Basis.reindex_apply]

variable {u : M → V d} {s : Signs (normal M u) r} {g : C(X,M)}
    {f : C(M,X)} (P : Presentation g s) (t : Along s (.id M) (g.comp f))

def iso (x : M) : normal M u x ≃ₗ[ℝ] (stabilized P.A 0).Fiber (f x) :=
  ((t.move x).trans (P.L (f x)).symm).trans (zeroBlock P.A (f x))

theorem forward : Continuous (fun p : {z : M × V d // z.2 ∈ normal M u z.1} =>
    (stabilized P.A 0).point (f p.val.1) (iso P t p.val.1 ⟨p.val.2,p.property⟩)) := by
  let Z := {z : M × V d // z.2 ∈ normal M u z.1}
  let a : Z → M := fun z => z.val.1
  let v : ∀ z : Z, normal M u (a z) := fun z => ⟨z.val.2,z.property⟩
  let w (z : Z) := (P.L (f (a z))).symm (t.move (a z) (v z))
  have c : Continuous a := continuous_subtype_val.fst
  have h := f.continuous.comp c
  apply (zero_cont P.rank _ h w).mpr
  apply (P.plots _ w h).mpr
  simp only [w, LinearEquiv.apply_symm_apply]
  exact t.forward a v c continuous_subtype_val.snd

theorem inverse : Continuous (fun p : ((stabilized P.A 0).pullback f).Total =>
    let B := (stabilized P.A 0).pullback f
    ((iso P t (B.proj p)).symm (B.vector p)).val) := by
  let A := stabilized P.A 0
  let B := A.pullback f
  let a := B.proj
  have ca := Transport.proj_cont B
  have cf := f.continuous.comp ca
  let v (z : B.Total) := (zeroBlock P.A (f (a z))).symm (B.vector z)
  have hv : Continuous fun z => (P.L (f (a z)) (v z)).val := by
    apply (P.plots _ v cf).mp
    apply (zero_cont P.rank _ cf v).mp
    have hc := (Transport.pull_cont A f a ca B.vector).mp
      (continuous_id.congr fun z => (Transport.point_vector B z).symm)
    exact hc.congr fun z => congrArg (A.point (f (a z)))
      ((zeroBlock P.A (f (a z))).apply_symm_apply (B.vector z)).symm
  exact t.backward a (fun z => P.L _ (v z)) ca hv

lemma frame_eq (x : M) :
    let c := ((blockFrame P.A 0 (f x)).map (iso P t x).symm).reindex finSumFinEquiv
    c.map (t.move x) = (frame P.A (f x)).map (P.L (f x)) := by
  ext i : 1
  simp only [Module.Basis.map_apply,Module.Basis.reindex_apply,iso,
    LinearEquiv.symm_trans_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]
  have he := DFunLike.congr_fun (zeroFrame P.A (f x)) i
  rw [Module.Basis.reindex_apply,Module.Basis.map_apply] at he
  exact congrArg (P.L (f x)) he

def identification (o : GEO12.Orientation M) (hu : Embedded M u)
    (hd : d = M.dim + r)
    (hs : ∀ x b c, o.sign x b * s.sign (g (f x)) (c.map (t.move x)) =
      polarity (ordered hd (derivative M u x) b c).det) : Identification M o P.A f where
  ambient := d
  emb := u
  regular := hu
  extra := 0
  size x := hd.trans (congrArg (M.dim + ·) ((P.A.bundle.dimension _).trans (P.rank (f x))).symm)
  iso := iso P t
  forward := forward P t
  inverse := inverse P t
  tangentFirst x b := by
    let h := (P.A.bundle.dimension _).trans (P.rank (f x))
    let c := ((blockFrame P.A 0 (f x)).map (iso P t x).symm).reindex finSumFinEquiv
    have hc : (c.reindex (finCongr h)).map (t.move x) =
        ((frame P.A (f x)).map (P.L (f x))).reindex (finCongr h) := by
      rw [show (frame P.A (f x)).map (P.L (f x)) = c.map (t.move x) from (frame_eq P t x).symm]
      exact map_reindex c (t.move x) (finCongr h)
    have he := hs x b (c.reindex (finCongr h))
    rw [hc,ordered_congr (derivative M u x) b h hd c] at he
    rw [P.signed]
    exact he

end Build

/-- The inverse construction with the exact original embedding, no change
of its normal rank, and both continuity conditions of the normal map model. -/
theorem normalIdentification [CompactSpace M] (o : GEO12.Orientation M)
    (u : M → V d) (hu : Embedded M u) (hd : d = M.dim + r)
    (e : M ≃ₕ X) :
    ∃ (A : NormalSpec.Oriented X) (b : Identification M o A e.toFun),
      (∀ y, A.bundle.rank y = r) ∧ b.extra = 0 ∧ b.ambient = d ∧ HEq b.emb u := by
  obtain ⟨s,t,hs⟩ := inverseNormal u hu hd o e
  obtain ⟨P⟩ := Presentation.exists_presentation e.invFun s (normalAtlas u hu hd).some
  exact ⟨P.A,Build.identification P t o hu hd hs,P.rank,rfl,rfl,HEq.rfl⟩

open PDSpec
variable {n : ℕ}

/-- Padding in the spatial coordinates does not change any of the local
fundamental class tests, since the projection ignores the new coordinates. -/
theorem padFundamental {u : M → V d} (hu : Embedded M u) {o : GEO12.Orientation M}
    {hn : M.dim = n} {z : H (X := space M) (NormalMapSpec.bd M) n}
    (hz : Fundamental M o u hn z) (j : ℕ) :
    Fundamental M o (fun x => Fin.append (u x) (0 : V j)) hn z := by
  intro x hx
  obtain ⟨b,P,r,s,c,k,hr,hk,hP,hs,ht,hc,he⟩ := hz x hx
  let R : V (d+j) →ₗ[ℝ] V d := LinearMap.pi fun i => LinearMap.proj (Fin.castAdd j i)
  let L : V d →L[ℝ] V (d+j) :=
    (NormalBundles.join.comp (LinearMap.inl ℝ (V d) (V j))).toContinuousLinearMap
  have hl (v : V d) : R (L v) = v := by
    ext i
    change Fin.append v (0 : V j) (Fin.castAdd j i) = v i
    simp
  refine ⟨b,P.comp R,r,s,c,k,hr,hk,?_,hs,?_,hc,he⟩
  · intro i
    have h : derivative M (L ∘ u) x (b i) = L (derivative M u x (b i)) :=
      NormalBundles.post hu.1 L x (b i)
    change P (R (derivative M (L ∘ u) x (b i))) = _
    rw [h,hl,hP]
  · intro t i
    let y := P202Specs.SingularChains.simplexEquiv (space M) n s t
    change P (R (L (u y) - L (u x))) i = _
    rw [map_sub,hl,hl]
    exact ht t i

variable {B : Marking.Base n}

/-- Geometric local degree test for the chosen top homology class. -/
def LocalOrientation (S : Marking.Base n) : Prop :=
  ∃ (o : GEO12.Orientation S.m) (d : ℕ) (u : S.m → V d)
    (z : H (X := space S.m) (NormalMapSpec.bd S.m) n),
    Embedded S.m u ∧ HEq z S.z ∧ Fundamental S.m o u S.dim z

theorem degree_closed (a : Mark B)
    {z : H (X := space a.src.m) (NormalMapSpec.bd a.src.m) n} (hz : HEq z a.src.z) :
    pairDegreeOne (X := space a.src.m) (Y := space B.m)
      (A := NormalMapSpec.bd a.src.m) (B := ∅) (TopCat.ofHom a.f) z B.z := by
  have h : NormalMapSpec.bd a.src.m = ∅ := a.src.closed.2
  generalize NormalMapSpec.bd a.src.m = D at h z
  subst D
  rw [eq_of_heq hz]
  exact a.degree

theorem data_of_local (a : Mark B) (ho : LocalOrientation a.src) :
    ∃ R, represents a R := by
  have : CompactSpace a.src.m := a.src.closed.1
  have : ConnectedSpace a.src.m := a.src.connected
  have : ConnectedSpace B.m := B.connected
  obtain ⟨o,d,u,z,hu,hz,hf⟩ := ho
  let x := Classical.arbitrary a.src.m
  let r := Module.finrank ℝ (normal a.src.m u x)
  have hd : d = a.src.m.dim + r := normalRank u hu x
  let v := fun x => Fin.append (u x) (0 : V r)
  have hv : Embedded a.src.m v := ((NormalBundles.padding a.src.m d u hu) r).1
  have hd' : d+r = a.src.m.dim + (r+r) := by omega
  obtain ⟨e,he⟩ := a.equiv
  have hb : ∃ (A : NormalSpec.Oriented (space B.m))
      (b : Identification a.src.m o A a.f), (∀ y, A.bundle.rank y = r+r) ∧
      b.extra = 0 ∧ b.ambient = d+r ∧ HEq b.emb v := by
    rw [← he]
    exact normalIdentification o v hv hd' e
  obtain ⟨A,b,rank,extra,size,eq⟩ := hb
  have fund : Fundamental a.src.m o b.emb a.src.dim z := by
    have hvf : Fundamental a.src.m o v a.src.dim z := padFundamental hu hf r
    exact (show ∀ (k : ℕ) (w : a.src.m → V k), k = d+r → HEq w v →
      Fundamental a.src.m o w a.src.dim z from by
        rintro _ w rfl h
        rw [eq_of_heq h]
        exact hvf) _ b.emb size eq
  let R : Representative n A := {
    M := a.src.m
    dim := a.src.dim
    compact := a.src.closed.1
    o := o
    f := a.f
    b := b
    size := fun y => by rw [rank,extra,size,hd',a.src.dim,Nat.add_zero]
    evenRank := fun y => by rw [rank,extra,Nat.add_zero]; exact ⟨r,rfl⟩
    emptyStage := fun h => (h.false (Classical.arbitrary B.m)).elim
    z := z
    fundamental := fund }
  exact ⟨⟨A,R,degree_closed a hz⟩,rfl,HEq.rfl,a.src.closed.2,hz⟩

/-- Existence of normal data is equivalent to the local orientation bridge.
The target bundle and its comparison require no further assumptions. -/
theorem data_iff_local (a : Mark B) :
    (∃ R, represents a R) ↔ LocalOrientation a.src := by
  refine ⟨?_,data_of_local a⟩
  rintro ⟨⟨A,⟨N,dim,_,o,f,b,_,_,_,z,h⟩,deg⟩,hm,_,_,hz⟩
  change N = a.src.m at hm
  subst N
  exact ⟨o,b.ambient,b.emb,z,b.regular,hz,h⟩

open CategoryTheory

lemma selfDegree (S : Marking.Base n) :
    degreeOne (X := space S.m) (Y := space S.m)
      (TopCat.ofHom (.id S.m)) S.z S.z := by
  obtain ⟨c,hc,_⟩ := S.generator
  refine ⟨by simp, c,c,hc,hc,?_⟩
  change ((P202Specs.SingularChains.chainMap ℤ ℤ (𝟙 (space S.m))).f n).hom c.val = c.val
  rw [P202.SingularChains.chainMap_id]
  rfl

def selfMark (S : Marking.Base n) : Mark S :=
  ⟨S,.id S.m,⟨ContinuousMap.HomotopyEquiv.refl S.m,rfl⟩,selfDegree S⟩

lemma related_self (a : Mark B) : related a a :=
  ⟨Homeomorph.refl a.src.m,contMDiff_id,contMDiff_id,selfDegree a.src,Homotopic.refl _⟩

abbrev Pieces (B : Marking.Base n) := @PairBordism n (space B.m) ∅ B.z

/-- The remaining geometric comparison, phrased before taking the quotient. -/
def Comparison : Prop :=
  ∀ {n : ℕ} {B : Marking.Base n} (a b : Mark B) (R S : Data B),
    represents a R → represents b S → related a b → Nonempty (Gluing (Pieces B) R S)

theorem invariant_iff :
    normalInvariant ↔ (∀ {n : ℕ} (S : Marking.Base n), LocalOrientation S) ∧ Comparison := by
  constructor
  · intro H
    constructor
    · intro n S
      obtain ⟨_,h,_⟩ := H n S
      exact (data_iff_local (selfMark S)).mp (h _)
    · intro n B a b R S ha hb hab
      obtain ⟨N,_,h,k⟩ := H n B
      exact Quotient.exact ((h a R ha).trans ((k a b hab).trans (h b S hb).symm))
  · rintro ⟨h,k⟩ n B
    choose R hR using fun a : Mark B => data_of_local a (h a.src)
    refine ⟨fun a => Quotient.mk (bordismSetoid (Pieces B)) (R a),
      fun a => ⟨R a,hR a⟩,?_,?_⟩
    · intro a S hs
      exact Quotient.sound (k a a S (R a) hs (hR a) (related_self a))
    · intro a b hab
      exact Quotient.sound (k a b (R a) (R b) (hR a) (hR b) hab)

end IndexGeometry.TOP08.Marking

namespace IndexGeometry.TOP08.Marking
open GEO12 NormalMapSpec PDSpec ContinuousMap

variable {n : ℕ} {B : Marking.Base n}

/-- The normal bundle in the cylinder may move, with both end
comparisons prescribed. -/
private theorem cylinderDescent : MarkedCylinder.Descent := by
  intro M X _ _ _ _ _ _ e g m W a b j h h₀ h₁
  exact descendCylinder e m W a b j h h₀ h₁

/-- Express the specified absolute fundamental class in the relative
complex used by a closed representative. -/
private theorem representativeGenerator (T : Marking.Base n) {N : Manifold}
    (hm : N = T.m) {z : H (X := space N) (bd N) n} (hz : HEq z T.z) :
    ∃ c : cycles (X := space N) (bd N) n, cls c = z ∧ DualCells.fundamental (bd N) c.val := by
  subst N
  have h : bd T.m = ∅ := T.closed.2
  generalize bd T.m = A at h z
  subst A
  rw [eq_of_heq hz]
  exact T.generator

/-- Transfer the comparison of the markings to their actual source
manifolds, maps and relative classes. -/
private theorem representativeRelation (a b : Mark B) (hab : related a b)
    {M N : Manifold} (hm : M = a.src.m) (hn : N = b.src.m)
    {f : C(M,space B.m)} {g : C(N,space B.m)} (hf : HEq f a.f) (hg : HEq g b.f)
    {z : H (X := space M) (bd M) n} {w : H (X := space N) (bd N) n}
    (hz : HEq z a.src.z) (hw : HEq w b.src.z) :
    (∃ e : N ≃ₕ space B.m, e.toFun = g) ∧
    ∃ D : N ≃ₜ M, Smooth N M D ∧ Smooth M N D.symm ∧
      pairDegreeOne (X := space N) (Y := space M) (A := bd N) (B := bd M)
        (TopCat.ofHom (⟨D,D.continuous⟩ : C(N,M))) w z ∧
      Homotopic (f.comp (⟨D,D.continuous⟩ : C(N,M))) g := by
  subst M
  subst N
  rw [eq_of_heq hf,eq_of_heq hg]
  obtain ⟨D,hd,hi,hdeg,hh⟩ := hab
  refine ⟨b.equiv,D,hd,hi,?_,hh⟩
  have hM : bd a.src.m = ∅ := a.src.closed.2
  have hN : bd b.src.m = ∅ := b.src.closed.2
  generalize bd a.src.m = A at hM z
  generalize bd b.src.m = C at hN w
  subst A
  subst C
  rw [eq_of_heq hw,eq_of_heq hz]
  exact hdeg

/-- Naturality of the local orientation supplies the derivative sign
needed to compare the two prescribed end identifications. -/
theorem compareRepresentatives : Comparison := by
  intro n B a b R S ha hb hab
  obtain ⟨hr,hf,hR,hz⟩ := ha
  obtain ⟨hs,hg,hS,hw⟩ := hb
  have : CompactSpace (space B.m) := B.closed.1
  have : ConnectedSpace (space B.m) := B.connected
  have : T2Space (space B.m) := inferInstanceAs (T2Space B.m)
  have cr : ConnectedSpace R.rep.M := by rw [hr]; exact a.src.connected
  have cs : ConnectedSpace S.rep.M := by rw [hs]; exact b.src.connected
  obtain ⟨he,D,hd,hi,hdeg,hh⟩ := representativeRelation a b hab hr hs hf hg hz hw
  refine MarkedCylinder.compare cylinderDescent R S hR hS he D hd hi hh ?_
  exact MarkedLocalDegree.naturality R.rep S.rep ⟨R.rep.compact,hR⟩ cr
    ⟨S.rep.compact,hS⟩ cs D hd hi hdeg
    (representativeGenerator a.src hr hz) (representativeGenerator b.src hs hw)

end IndexGeometry.TOP08.Marking

namespace IndexGeometry.TOP08

/-- An orientation-preserving marked homotopy equivalence determines
a normal bordism class, independent of the normal data and invariant
under homotopy and oriented change of source. -/
theorem markedNormalInvariant : Marking.normalInvariant :=
  Marking.invariant_iff.mpr ⟨fun S => MarkedLocalDegree.orient S,
    Marking.compareRepresentatives⟩

end IndexGeometry.TOP08
