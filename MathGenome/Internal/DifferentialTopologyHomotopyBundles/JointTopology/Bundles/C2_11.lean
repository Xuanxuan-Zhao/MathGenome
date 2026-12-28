import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_10
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFlagTower
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Module Bundle Set Matrix Filter Topology CategoryTheory P202Specs.CupProduct
open scoped Bundle
namespace JointTopology.FlagSplitting
open Bundles Bundles.Frames Bundles.FlagTower
open private patch from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFlagTower
open private gram from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection
universe u w
variable {K : Type} [RCLike K] {X Y Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {V : VBundle K X} {p : Y → X} {n l : ℕ}

/-- A full-column-rank family has a continuous left inverse given by the Gram matrix. -/
private lemma solve {A : Z → Matrix (Fin l) (Fin n) K} (c : Continuous A)
    (h : ∀ x, Function.Injective (A x).mulVec) (v : Z → Std K n)
    (hv : Continuous fun z => A z *ᵥ v z) : Continuous v := by
  have ci : Continuous (fun x => ((A x)ᴴ * A x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine (continuousAt_matrix_inv ((A x)ᴴ * A x) ?_).comp (f := fun z => (A z)ᴴ * A z)
      (c.matrix_conjTranspose.matrix_mul c).continuousAt
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (gram (h x)).ne_zero
  refine (ci.matrix_mulVec (c.matrix_conjTranspose.matrix_mulVec hv)).congr ?_
  intro x
  rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (gram (h x)),one_mulVec]

variable (D : ∀ y, Submodule K (V.E (p y)))

/-- Only the values of the frame on U matter. Arbitrary extensions simplify transition functions. -/
private structure LocalBasis (n : ℕ) (y : Y) where
  U : Set Y
  op : IsOpen U
  mem : y ∈ U
  b : ∀ z, Std K n ≃ₗ[K] D z
  cont : ∀ {T : Type w} [TopologicalSpace T] (q : T → Y), Continuous q →
    (∀ t, q t ∈ U) → ∀ v : T → Std K n,
    Continuous v ↔ Continuous (fun t => (⟨p (q t),(b (q t) (v t)).val⟩ : V.Total))

private lemma localBasis (hp : Continuous p) (hc : Regular (V := V) p D)
    (hd : ∀ y, finrank K (D y) = n) (y : Y) : Nonempty (LocalBasis D n y) := by
  classical
  let e := trivializationAt V.F V.E (p y)
  let C (z : Patch p e) := coordinates V e (p z.val) z.property
  have hy : p y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  obtain ⟨U,op,mem,r,A,ca,hi,hr⟩ := patch _ (hc e) ⟨y,hy⟩
  let a : U := ⟨⟨y,hy⟩,mem⟩
  have eq : r = n := by
    have h := LinearMap.finrank_range_of_inj (show Function.Injective (A a).mulVecLin from hi a)
    rw [hr,← ((C a.val).submoduleMap (D y)).finrank_eq,hd] at h
    simpa [Std] using h.symm
  subst r
  let L (z : U) := (C z.val).symm.toLinearMap.comp (A z).mulVecLin
  have hl (z : U) : Function.Injective (L z) := (C z.val).symm.injective.comp (hi z)
  have ran (z : U) : LinearMap.range (L z) = D z.val.val := by
    unfold L
    rw [LinearMap.range_comp,hr]
    change ((D z.val.val).map (C z.val).toLinearMap).map (C z.val).symm.toLinearMap = _
    ext v; rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv]; simp
  let B (z : U) := (LinearEquiv.ofInjective (L z) (hl z)).trans (LinearEquiv.ofEq _ _ (ran z))
  let S := Subtype.val '' U
  have key (x : Y) (h : x ∈ S) : ∃ t : p x ∈ e.baseSet, (⟨x,t⟩ : Patch p e) ∈ U := by
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨z.property,hz⟩
  let b (x : Y) : Std K n ≃ₗ[K] D x :=
    if h : x ∈ S then B ⟨⟨x,(key x h).choose⟩,(key x h).choose_spec⟩
    else LinearEquiv.ofFinrankEq _ _ (by simp [Std,hd])
  refine ⟨⟨S,(e.open_baseSet.preimage hp).isOpenMap_subtype_val _ op,⟨_,mem,rfl⟩,b,?_⟩⟩
  intro T _ q cq mq v
  let z (t : T) : U := ⟨⟨q t,(key _ (mq t)).choose⟩,(key _ (mq t)).choose_spec⟩
  have cz : Continuous z := (cq.subtype_mk _).subtype_mk _
  have h (t : T) : (b (q t) (v t)).val = (C (z t).val).symm (A (z t) *ᵥ v t) := by
    simp only [b,dite_eq_left (mq t)]
    rfl
  simp_rw [h]
  constructor
  · exact fun cv => from_std V e (hp.comp cq) (fun t => (z t).val.property)
      ((ca.comp cz).matrix_mulVec cv)
  · intro cv
    apply solve (ca.comp cz) (fun t => hi (z t))
    have aux := to_std V e (fun t => (z t).val.property) cv
    simpa only [C,LinearEquiv.apply_symm_apply,Function.comp_apply] using aux

variable {D} (b : ∀ y, LocalBasis D n y)
/-- Glue the local frames of the remaining subspaces into a vector bundle. -/
private def core : VectorBundleCore K Y (Std K n) Y where
  baseSet i := (b i).U
  isOpen_baseSet i := (b i).op
  indexAt := id
  mem_baseSet_at i := (b i).mem
  coordChange i j x := (((b i).b x).trans ((b j).b x).symm).toContinuousLinearEquiv.toContinuousLinearMap
  coordChange_self i x _ v := ((b i).b x).symm_apply_apply v
  coordChange_comp i j k x _ v := by
    change ((b k).b x).symm ((b j).b x (((b j).b x).symm ((b i).b x v))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  continuousOn_coordChange i j := by
    rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
    intro v
    let U := (b i).U ∩ (b j).U
    apply ((b j).cont (fun z : U => z.val) continuous_subtype_val (fun z => z.property.2)
      (fun z => ((b j).b z.val).symm ((b i).b z.val v))).mpr
    simp only [LinearEquiv.apply_symm_apply]
    exact ((b i).cont _ continuous_subtype_val (fun z : U => z.property.1)
      (fun _ => v)).mp continuous_const

private def residual : VBundle K Y where
  F := Std K n
  E := (core b).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Std K n))
  smulE := fun _ => inferInstanceAs (ContinuousSMul K (Std K n))

private def emb (y : Y) : (residual b).E y →ₗ[K] V.E (p y) :=
  (D y).subtype.comp ((b y).b y).toLinearMap

private lemma emb_inj (y : Y) : Function.Injective (emb b y) :=
  Subtype.val_injective.comp ((b y).b y).injective

private lemma emb_cont (i : Y) (q : Z → Y) (cq : Continuous q) (hq : ∀ z, q z ∈ (b i).U)
    (v : ∀ z, (residual b).E (q z))
    (cv : Continuous fun z => (⟨q z,v z⟩ : (residual b).Total)) :
    Continuous fun z => (⟨p (q z),emb b (q z) (v z)⟩ : V.Total) := by
  let e := (core b).localTriv i
  have h := (e.continuousOn.comp_continuous cv (fun z => e.mem_source.mpr (hq z))).snd
  have a := ((b i).cont q cq hq
    (fun z => ((b i).b (q z)).symm ((b (q z)).b (q z) (v z)))).mp h
  simp only [LinearEquiv.apply_symm_apply] at a
  exact a

/-- An injective family of matrices carries continuous subspaces to continuous subspaces. -/
private lemma mapSpace (S : Z → Submodule K (Std K n)) (cs : Continuous S)
    (A : Z → Std K n →ₗ[K] Std K l) (hi : ∀ z, Function.Injective (A z))
    (ca : ∀ v : Z → Std K n, Continuous v → Continuous fun z => A z (v z)) :
    Continuous fun z => (S z).map (A z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨U,op,hz,r,B,cb,hb,hr⟩ := patch _ cs z
  let F (x : U) := (A x.val).comp (Matrix.toLin' (B x))
  let M (x : U) := LinearMap.toMatrix' (F x)
  have hm (x : U) : (M x).mulVecLin = F x := Matrix.toLin'_toMatrix' _
  have cM : Continuous M := by
    have aux (v : Std K n) : Continuous fun x : U => A x.val v :=
      (ca (fun _ => v) continuous_const).comp continuous_subtype_val
    have cA : Continuous (fun x : U => LinearMap.toMatrix' (A x.val)) :=
      continuous_matrix fun i j => (continuous_apply i).comp (aux (Pi.single j 1))
    simpa only [M,F,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin'] using
      cA.matrix_mul cb
  have inj (x : U) : Function.Injective (M x).mulVec := by
    change Function.Injective (M x).mulVecLin
    rw [hm]
    exact (hi x.val).comp (hb x)
  obtain ⟨cp,_,hp⟩ := Projection.orthogonal M cM inj
  let P (x : U) := (Projection.ortho (M x)).mulVecLin
  have ran (x : U) : LinearMap.range (P x) = (S x.val).map (A x.val) := by
    rw [show LinearMap.range (P x) = _ from (hp x).2.1,hm]
    unfold F
    rw [LinearMap.range_comp]; change (LinearMap.range (B _).mulVecLin).map _ = _; rw [hr]
  apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,hz⟩)
    (g := fun z => (S z).map (A z))).mp
  suffices Continuous (fun x : U => (S x.val).map (A x.val)) from this.continuousAt
  apply range_cont _ P
  · intro x v; rw [← ran]; exact ⟨v,rfl⟩
  · intro x v h; rw [← ran] at h
    obtain ⟨w,rfl⟩ := h
    exact (hp x).1 w
  · exact fun v => cp.matrix_mulVec continuous_const
  · intro x y
    have h (t : U) : Function.Injective (F t) := (hi t.val).comp (hb t)
    have e (t : U) : LinearMap.range (F t) = (S t.val).map (A t.val) := by
      unfold F
      rw [LinearMap.range_comp]; change (LinearMap.range (B _).mulVecLin).map _ = _; rw [hr]
    rw [← e,← e,LinearMap.finrank_range_of_inj (h x),LinearMap.finrank_range_of_inj (h y)]

private def push (a : Projective (residual b)) : Line K (V.E (p a.base)) :=
  ⟨a.line.val.map (emb b a.base),
    by
      have h := LinearMap.finrank_range_of_inj (show Function.Injective ((emb b a.base).comp a.line.val.subtype) from (emb_inj b _).comp Subtype.val_injective)
      rw [LinearMap.range_comp,Submodule.range_subtype] at h
      exact h.trans a.line.property⟩

/-- Include the projective bundle of the remaining subspaces in the original projective bundle. -/
private lemma push_cont (hp : Continuous p)
    (cq : Continuous (fun a : Projective (residual b) => a.base)) :
    Continuous fun a : Projective (residual b) => (⟨p a.base,push b a⟩ : Projective V) := by
  let W := residual b
  apply chart_in V Projective.base (lineCoordinates V) (fun a : Projective W => ⟨p a.base,push b a⟩) (hp.comp cq)
  intro e he
  let T := {a : Projective W // p a.base ∈ e.baseSet}
  let q (z : T) := z.val.base
  have hq : Continuous q := cq.comp continuous_subtype_val
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := q z
  let d := trivializationAt W.F W.E i
  let U := {x : T | q x ∈ d.baseSet}
  have op : IsOpen U := d.open_baseSet.preimage hq
  have hz : z ∈ U := FiberBundle.mem_baseSet_trivializationAt W.F W.E i
  let t (x : U) := q x.val
  have ct : Continuous t := hq.comp continuous_subtype_val
  let f (x : U) := coordinates W d (t x) x.property
  let g (x : U) := coordinates V e (p (t x)) x.val.property
  let S (x : U) := x.val.val.line.val.map (f x).toLinearMap
  have cs : Continuous S := by
    let r (x : U) : {a : Projective W // a.base ∈ d.baseSet} := ⟨x.val.val,x.property⟩
    have cr : Continuous r := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact continuous_subtype_val.comp ((chart_out W Projective.base (lineCoordinates W) d).comp cr).snd
  let A (x : U) := (g x).toLinearMap.comp ((emb b (t x)).comp (f x).symm.toLinearMap)
  have hi (x : U) : Function.Injective (A x) :=
    (g x).injective.comp ((emb_inj b _).comp (f x).symm.injective)
  have ca (v : U → Std K W.rank) (cv : Continuous v) : Continuous fun x => A x (v x) :=
    to_std V e (fun x : U => x.val.property)
      (emb_cont b i t ct (fun x => x.property) _
        (from_std W d ct (fun x => x.property) cv))
  let G (x : T) := lineCoordinates V e ⟨p (q x),push b x.val⟩ x.property
  apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,hz⟩) (g := G)).mp
  suffices Continuous fun x : U => G x.val from this.continuousAt
  apply Continuous.subtype_mk
  refine (mapSpace S cs A hi ca).congr ?_
  intro x
  change (S x).map (A x) = (x.val.val.line.val.map (emb b (t x))).map (g x).toLinearMap
  ext w
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,by simp [A]; exact congrArg (emb b (t x)) ((f x).symm_apply_apply v).symm⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,by simp [A]; exact congrArg (emb b (t x)) ((f x).symm_apply_apply v)⟩

variable {R : Type u} [CommRing R]
private def StepLaw (K : Type) [RCLike K] (R : Type u) [CommRing R] : Prop :=
  ∀ (B : Type w) [TopologicalSpace B] (W : VBundle K B), 0 < W.rank →
    ∃ q : C(Projective W,B), (∀ a, q a = a.base) ∧ Injects R q

private lemma compEq (f : C(Y,X)) (g : C(Z,Y)) (k : ℕ)
    (a : H R (TopCat.of X) k) :
    hPullback R (TopCat.ofHom (f.comp g)) k a =
      hPullback R (TopCat.ofHom g) k (hPullback R (TopCat.ofHom f) k a) := by
  change hPullback R (TopCat.ofHom g ≫ TopCat.ofHom f) k a = _
  simp only [hPullback,op_comp,Functor.map_comp]
  rfl

private lemma compose {f : C(Y,X)} {g : C(Z,Y)} (hf : Injects R f) (hg : Injects R g) :
    Injects R (f.comp g) := by
  intro k a b h
  rw [compEq,compEq] at h
  exact hf k (hg k h)

private lemma factor {f : C(Y,X)} (g : C(Z,Y)) (h : Injects R (f.comp g)) :
    Injects R f := by
  intro k a b e
  apply h k
  rw [compEq,compEq,e]

private lemma ident : Injects R (ContinuousMap.id X) := by
  intro k
  change Function.Injective (hPullback R (𝟙 (TopCat.of X)) k)
  rw [hPullback,op_id]
  erw [(P202Specs.CohomologyPairs.ordinaryCohomologyFunctor R R (k : ℤ)).map_id]
  exact Function.injective_id

variable (m : V.Metric) (f : C(Y,X))

private def cm (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

private def stageMap (k : ℕ) : C(Stage m f k,Y) := ⟨Stage.base,(stageCoords m).fst⟩

/-- At the successor step the positive-rank projective projection factors through truncation.
Its injective pullback therefore detects equality already on the next flag stage. -/
private lemma stages (law : StepLaw.{u,w} K R) (k : ℕ) (hk : k ≤ V.rank) :
    Injects R (stageMap m f k) := by
  induction k with
  | zero =>
    refine factor (f := stageMap m f 0) (cm (empty m f).symm) ?_
    exact ident (R := R) (X := Y)
  | succ k ih =>
    let T := Stage m f k
    let p (a : T) := f a.base
    let D (a : T) := perp m (p a) (initial a.lines k)
    have hp : Continuous p := f.continuous.comp (stageCoords m).fst
    obtain ⟨_,_,dim⟩ := remaining m f k
    have hd (a : T) : finrank K (D a) = V.rank - k := Nat.eq_sub_of_add_eq (dim a)
    have good : Good m p D := by
      have h := goodDiff m (sumGood (f := f) m k (le_refl k)) (goodTop m _) (fun _ => le_top)
      simp only [top_inf_eq] at h
      exact h
    have reg := toRegular m hp good (fun a b => (hd a).trans (hd b).symm)
    let b := fun a => Classical.choice (localBasis D hp reg hd a)
    let W := residual b
    have hr : W.rank = V.rank - k := by
      change finrank K (Fin (V.rank-k) → K) = _
      simp
    obtain ⟨q,eq,hq⟩ := law T W (by omega)
    have cq : Continuous (fun a : Projective W => a.base) := q.continuous.congr eq
    let r : Projective W → Next m f k := fun a =>
      ⟨a.base,push b a,by
        rintro _ ⟨v,_,rfl⟩
        exact ((b a.base).b a.base v).property⟩
    have cr : Continuous r := continuous_induced_rng.mpr (cq.prodMk (push_cont b hp cq))
    let g : C(Projective W,Stage m f (k+1)) :=
      (cm (successor m f k).symm).comp ⟨r,cr⟩
    refine factor (f := stageMap m f (k+1)) g ?_
    have e : (stageMap m f (k+1)).comp g = (stageMap m f k).comp q := by
      apply ContinuousMap.ext; intro a
      exact congrArg Stage.base (eq a).symm
    rw [e]
    exact compose (ih (by omega)) hq

private def flagMap (V : VBundle K X) (f : C(Y,X)) : C(Flags (V := V) f,Y) :=
  ⟨Flags.base,flagCoords.fst⟩

include m in
private lemma flagInj (law : StepLaw.{u,w} K R) :
    Injects R (flagMap V f) := by
  apply factor (⟨backward m,backward_cont m⟩ : C(Stage m f V.rank,Flags (V := V) f))
  exact stages m f law _ le_rfl

/-- The orthogonal lines remain subbundles after any further change of base. -/
private lemma splitAlong (r : C(Z,Flags (V := V) f)) :
    Split m (f.comp ((flagMap V f).comp r)) := by
  let q := f.comp ((flagMap V f).comp r)
  refine ⟨fun z => sequence m (r z),?_,fun z => (forward m (r z)).allowed,?_⟩
  · intro i
    apply subbundle m q.continuous
    · intro e he v
      let t : Patch q e → Patch (fun a : Flags (V := V) f => f a.base) e :=
        fun z => ⟨r z.val,z.property⟩
      have ct : Continuous t := (r.continuous.comp continuous_subtype_val).subtype_mk _
      exact (sequenceGood m (f := f) i e v).comp ct
    · intro a b
      exact (sequence m (r a) i).property.trans (sequence m (r b) i).property.symm
  · intro z
    apply Submodule.eq_top_of_finrank_eq
    exact (dims m (forward m (r z)) V.rank le_rfl).trans
      (VectorBundle.continuousLinearEquivAt K V.F V.E (q z)).toLinearEquiv.finrank_eq.symm

private lemma oneBundle (law : StepLaw.{u,w} K R) : Single.{u,w} K R := by
  intro B _ W g
  let q : C(Flag W,B) := ⟨Flag.base,base_cont W⟩
  refine ⟨q,fun _ => rfl,?_,splitAlong g (ContinuousMap.id B) (cm (identityFlags W))⟩
  apply factor (cm (identityFlags W).symm)
  exact flagInj g (ContinuousMap.id B) law

private lemma twoBundles {J : Type} [RCLike J]
    (h : StepLaw.{u,w} K R) (l : StepLaw.{u,w} J R) : Pair.{u,w} K J R := by
  intro B _ W A g a
  let q := flagMap W (ContinuousMap.id B)
  let r := flagMap A q
  exact ⟨Flags (V := A) q,inferInstance,q.comp r,
    compose (flagInj g _ h) (flagInj a q l),
    splitAlong g (ContinuousMap.id B) r,splitAlong a q (ContinuousMap.id _)⟩

/-- Read the coefficient of the unit basis vector. Positive rank is essential here. -/
private lemma coeffInjective {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (x : B) (r : ℕ) (hr : 0 < r)
    (h : Function.Injective (fun a : Fin r → A => ∑ i, φ (a i) * x ^ i.val)) :
    Function.Injective φ := by
  let j : Fin r := ⟨0,hr⟩
  have ev (a : A) : (∑ i : Fin r, φ ((Pi.single j a : Fin r → A) i) * x ^ i.val) = φ a := by
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  intro a b e
  have eq := @h (Pi.single j a) (Pi.single j b) (by
    change (∑ i : Fin r, φ ((Pi.single j a : Fin r → A) i) * x ^ i.val) = _
    exact (ev a).trans (e.trans (ev b).symm))
  simpa using congrFun eq j

private lemma fromBasis {A B : TopCat.{w}} (π₀ : B ⟶ A)
    (μ : NaturalCohomologyRing.{u,w} R) (d : ℕ) (v : H R B d) (r : ℕ) (hr : 0 < r)
    (h :
      letI := (μ.ring A).gradedRing
      letI := (μ.ring A).algebra
      letI := (μ.ring B).gradedRing
      letI := (μ.ring B).algebra
      Function.Injective (fun a : Fin r → HStar R A =>
        ∑ i, (μ.pullback π₀).toRingHom (a i) * (DirectSum.of _ d v) ^ i.val)) :
    ∀ k, Function.Injective (hPullback R π₀ k) := by
  let := (μ.ring A).gradedRing
  let := (μ.ring A).algebra
  let := (μ.ring B).gradedRing
  let := (μ.ring B).algebra
  intro k a b e
  apply DirectSum.of_injective (β := H R A) k
  apply coeffInjective (μ.pullback π₀).toRingHom (DirectSum.of _ d v) r hr h
  change μ.pullback π₀ _ = μ.pullback π₀ _
  rw [μ.pullback_homogeneous,μ.pullback_homogeneous,e]

private lemma realLaw (h : ProjectiveFormula.realType.{w}) : StepLaw.{0,w} ℝ (ZMod 2) := by
  intro B _ W hr
  obtain ⟨π₀,hπ₀,_,v,_,hv⟩ := h B W
  obtain ⟨μ⟩ := P202.CupProduct.cohomologyRing.{0,w} (ZMod 2)
  exact ⟨π₀.hom,hπ₀,fromBasis π₀ μ 1 v W.rank hr (hv μ).1.1⟩

private lemma complexLaw (h : ProjectiveFormula.changeType.{u,w})
    (R : Type u) [CommRing R] : StepLaw.{u,w} ℂ R := by
  intro B _ W hr
  obtain ⟨π₀,hπ₀,_,v,_,_,hv⟩ := h B W R
  obtain ⟨μ⟩ := P202.CupProduct.cohomologyRing.{u,w} R
  exact ⟨π₀.hom,hπ₀,fromBasis π₀ μ 2 v W.rank hr (hv μ).1⟩

theorem real_conditional.{v} (h : ProjectiveFormula.realType.{v}) : realType.{v} :=
  ⟨oneBundle (realLaw h),twoBundles (realLaw h) (realLaw h)⟩

theorem complex_conditional.{a,v} (h : ProjectiveFormula.changeType.{a,v}) : complexType.{a,v} :=
  fun R _ => ⟨oneBundle (complexLaw h R),twoBundles (complexLaw h R) (complexLaw h R)⟩

theorem mixed_conditional.{v} (h : ProjectiveFormula.realType.{v})
    (g : ProjectiveFormula.changeType.{0,v}) : mixedType.{v} :=
  twoBundles (realLaw h) (complexLaw g (ZMod 2))

end JointTopology.FlagSplitting

universe v8_closure_a66df30fd2b704e3_u0 v8_closure_a66df30fd2b704e3_u1
theorem _root_.«JointTopology».«FlagSplitting».«complex» : _root_.«JointTopology».«FlagSplitting».«complexType».{v8_closure_a66df30fd2b704e3_u0, v8_closure_a66df30fd2b704e3_u1} :=
  @_root_.«JointTopology».«FlagSplitting».«complex_conditional».{v8_closure_a66df30fd2b704e3_u0, v8_closure_a66df30fd2b704e3_u1} (@_root_.«JointTopology».«ProjectiveFormula».«change».{v8_closure_a66df30fd2b704e3_u0, v8_closure_a66df30fd2b704e3_u1})
theorem _root_.«JointTopology».«FlagSplitting».«mixed» : _root_.«JointTopology».«FlagSplitting».«mixedType».{v8_closure_a66df30fd2b704e3_u0} :=
  @_root_.«JointTopology».«FlagSplitting».«mixed_conditional».{v8_closure_a66df30fd2b704e3_u0} (@_root_.«JointTopology».«ProjectiveFormula».«real».{v8_closure_a66df30fd2b704e3_u0}) (@_root_.«JointTopology».«ProjectiveFormula».«change».{0, v8_closure_a66df30fd2b704e3_u0})
theorem _root_.«JointTopology».«FlagSplitting».«real» : _root_.«JointTopology».«FlagSplitting».«realType».{v8_closure_a66df30fd2b704e3_u0} :=
  @_root_.«JointTopology».«FlagSplitting».«real_conditional».{v8_closure_a66df30fd2b704e3_u0} (@_root_.«JointTopology».«ProjectiveFormula».«real».{v8_closure_a66df30fd2b704e3_u0})
