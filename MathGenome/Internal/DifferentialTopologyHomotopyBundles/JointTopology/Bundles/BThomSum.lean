import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CupCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.TransverseThomProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open scoped TensorProduct Topology
namespace JointTopology.ThomSum
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems CupCapSpec ThomSumSpec
universe u
variable {X : Type u} [TopologicalSpace X] (V W : VBundle ℝ X)
  (O : Orientation V) (D : Orientation W) (S : Orientation (V.sum W))

lemma openPunctured : IsOpen (punctured V).subspace := by
  change IsOpen {p : V.Total | p.2 ≠ 0}
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let e := trivializationAt V.F V.E p.1
  have he : p ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt _ _ _)
  have h : (e p).2 ≠ 0 :=
    by
      let l := e.continuousLinearEquivAt ℝ p.1 (e.mem_source.mp he)
      exact fun hz => hp (l.injective (hz.trans l.map_zero.symm))
  have hc := (e.continuousAt he).snd
  filter_upwards [e.open_source.mem_nhds he, hc (isOpen_ne.mem_nhds h)] with q hq hn
  exact fun hz => hn (show e.continuousLinearEquivAt ℝ q.1 (e.mem_source.mp hq) q.2 = 0 by
    rw [hz, map_zero])

theorem cover : coverType.{u} := by
  intro X _ V W
  refine ⟨(openPunctured V).preimage (left V W).hom.continuous,
    (openPunctured W).preimage (right V W).hom.continuous, ?_⟩
  ext z
  change (z.2.1 ≠ 0 ∨ z.2.2 ≠ 0) ↔ (z.2 : V.E z.1 × W.E z.1) ≠ 0
  constructor
  · rintro (h|h) e
    · exact h (congrArg Prod.fst e)
    · exact h (congrArg Prod.snd e)
  · intro h
    by_contra! he
    exact h (Prod.ext he.1 he.2)

attribute [-instance] AddCommGroup.toIntModule
lemma pull_closed {Y : TopCat.{u}} (f : Y ⟶ (punctured V).space) (a : Z V O) :
    coboundary (pullback f (coeff V O)) V.rank
      (pull f (K := coeff V O) (𝟙 _) V.rank a.val.val) = 0 := by
  have h : coboundary (coeff V O) V.rank a.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
  rw [((Compare.maps (L := pullback f (coeff V O)) (K := coeff V O) f V.rank).2
    (𝟙 _)).1.2, h, map_zero]

lemma cup_closed {Y : TopCat.{u}} {A C : System.{0,0} ℤ Y} {p q n : ℕ}
    (h : p+q=n) (a : Cochain A p) (b : Cochain C q)
    (ha : coboundary A p a = 0) (hb : coboundary C q b = 0) :
    coboundary (tensor A C) n (cup h a b) = 0 := by
  subst n
  rw [(CupCap.boundary A C p q a b).1, ha, hb]
  funext s
  simp [cup, readFace]
  all_goals exact zsmul_zero _

-- pullback of the support condition
lemma pull_vanish {Y : TopCat.{u}} (f : Y ⟶ (punctured V).space) (a : Z V O) :
    pull f (K := coeff V O) (𝟙 _) V.rank a.val.val ∈
      vanishing ⟨Y, f ⁻¹' (punctured V).subspace⟩ (pullback f (coeff V O)) V.rank := by
  intro s hs
  exact a.val.property (Top03Specs.LocalSingular.postcompose f s) (fun x => hs x)

lemma cup_vanish {Y : TopCat.{u}} {A C : System.{0,0} ℤ Y} {p q n : ℕ}
    (h : p+q=n) (a : Cochain A p) (b : Cochain C q) (U B : Set Y)
    (ha : a ∈ vanishing ⟨Y,U⟩ A p) (hb : b ∈ vanishing ⟨Y,B⟩ C q) :
    cup h a b ∈ vanishing ⟨Y,U⟩ (tensor A C) n ⊓ vanishing ⟨Y,B⟩ (tensor A C) n := by
  subst n
  exact ⟨(CupCap.support ⟨Y,U⟩ A C (ModuleCat.of ℤ ℤ) p q a b).1 (.inl ha),
    (CupCap.support ⟨Y,B⟩ A C (ModuleCat.of ℤ ℤ) p q a b).1 (.inr hb)⟩

theorem relativeProduct (a : Z V O) (b : Z W D) :
    ∃ y : cycles ℤ (punctured (V.sum W)) (L V W O D) (V.sum W).rank,
      exactIn (L V W O D) (U V W) (B V W) (V.sum W).rank
        (product V W O D a b - y.val.val) := by
  obtain ⟨hu,hb,eq⟩ := cover V W
  obtain ⟨y,hy,hc,he⟩ := (CupCap.union (L V W O D) _ _ hu hb _ (product V W O D a b)
    (cup_closed _ _ _ (pull_closed V O _ a) (pull_closed W D _ b))).1
    (cup_vanish _ _ _ _ _ (pull_vanish V O _ a) (pull_vanish W D _ b))
  rw [eq] at hy
  exact ⟨⟨⟨y,hy⟩, LinearMap.mem_ker.mpr (Subtype.ext hc)⟩,he⟩

def inverseOnTotal (j : line (V.sum W) S ℤ ≅ Lines V W O D) :
    pullback (𝟙 (T V W)) (L V W O D) ⟶ coeff (V.sum W) S where
  app x := j.inv.app ⟨x.as.1⟩
  naturality := by
    rintro x y ⟨p⟩
    exact j.inv.naturality (FundamentalGroupoid.fromPath
      (.mk (p.map (projection (V.sum W)).hom.continuous)))

lemma pull_cycle {P : Pair.{u}} {A C : System.{0,0} ℤ P.space}
    (η : pullback (𝟙 P.space) A ⟶ C) {n : ℕ} (a : cycles ℤ P A n) :
    relativePull (𝟙 P) (L := C) (K := A) η n a.val ∈ cycles ℤ P C n := by
  have h : coboundary A n a.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change coboundary C n (pull (𝟙 P.space) (K := A) η n a.val.val) = 0
  rw [((Compare.maps (L := C) (K := A) (𝟙 P.space) n).2 η).1.2, h, map_zero]

lemma convert_surjective (j : line (V.sum W) S ℤ ≅ Lines V W O D)
    (y : cycles ℤ (punctured (V.sum W)) (L V W O D) (V.sum W).rank) :
    ∃ c : Z (V.sum W) S, convertSum V W O D S j c = y.val.val := by
  refine ⟨⟨_,pull_cycle (inverseOnTotal V W O D S j) y⟩,?_⟩
  funext s
  let x : FundamentalGroupoid X := ⟨(Top03Specs.LocalSingular.vertex s 0).1⟩
  change j.hom.app x (j.inv.app x (y.val.val s)) = _
  rw [← ModuleCat.comp_apply, j.inv_hom_id_app]
  rfl

theorem productRepresentative (j : line (V.sum W) S ℤ ≅ Lines V W O D)
    (a : Z V O) (b : Z W D) :
    ∃ c : Z (V.sum W) S, exactIn (L V W O D) (U V W) (B V W) (V.sum W).rank
      (product V W O D a b - convertSum V W O D S j c) := by
  obtain ⟨y,hy⟩ := relativeProduct V W O D a b
  obtain ⟨c,hc⟩ := convert_surjective V W O D S j y
  exact ⟨c, by rw [hc]; exact hy⟩



section Cross
open P202Specs.SingularChains (Chains)
open DiskSpec DiskProduct LinearSignSpec
open private isoQuasi represents_unique rep_zsmul from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

variable {A C : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
  [TopologicalSpace C] [AddCommGroup C] [Module ℝ C]

def merge (A C : Type) [TopologicalSpace A] [AddCommGroup A]
    [TopologicalSpace C] [AddCommGroup C] :
    prodPair (localPair A 0) (localPair C 0) ≅ localPair (A × C) 0 where
  hom := ⟨𝟙 _, by
    rintro z (h|h) e
    · exact h (congrArg Prod.fst e)
    · exact h (congrArg Prod.snd e)⟩
  inv := ⟨𝟙 _, by
    intro z h
    change z.1 ≠ 0 ∨ z.2 ≠ 0
    by_contra! he
    exact h (Prod.ext he.1 he.2)⟩
  hom_inv_id := by apply PairMap.ext; rfl
  inv_hom_id := by apply PairMap.ext; rfl

def stdChain (n : ℕ) : Chains ℤ (TopCat.of (E n)) n :=
  DiskSpec.push ℤ (DLinearSign.localCube (radial n).choose) (boxChain ℤ n)

lemma stdFundamental (p q : ℕ) :
    Fundamental ℤ (prodPair (DiskSpec.punctured p) (DiskSpec.punctured q))
      (cross ℤ (stdChain p) (stdChain q)) :=
  (((ordered ℤ p q).2.2 _ _ _ (radial p).choose_spec
    (radial q).choose_spec (radial (p+q)).choose_spec).2.1).1

def chainIn {n : ℕ} (b : E n ≃L[ℝ] A) :=
  DiskSpec.push ℤ (induced b) (stdChain n)

lemma frameRep (x : X) (b : Frame V x) :
    Represents ℤ (localPair (V.E x) 0) (chainIn b) (BOrientation.gen V b) := by
  have h := BOrientation.oriented V b _ (radial V.rank).choose_spec
  unfold orientedChain at h
  rw [Units.val_one,one_smul,← Category.assoc,push_comp] at h
  exact h

lemma frameFundamental {p q : ℕ} (b : E p ≃L[ℝ] A) (c : E q ≃L[ℝ] C) :
    Fundamental ℤ (prodPair (localPair A 0) (localPair C 0))
      (cross ℤ (chainIn b) (chainIn c)) := by
  have h := fundamental_push ℤ (prodMap (induced b) (induced c))
    (isoQuasi ℤ _) (stdFundamental p q)
  rw [push_cross] at h
  exact h

def reindex (P : Pair.{0}) {n m : ℕ} (h : n = m) :
    relativeHomology ℤ ℤ P n ≃ₗ[ℤ] relativeHomology ℤ ℤ P m := by
  subst m
  exact LinearEquiv.refl _ _

def grade (x : X) : H (V.sum W) x ≃ₗ[ℤ]
    relativeHomology ℤ ℤ (localPair (V.E x × W.E x) 0) (V.rank + W.rank : ℕ) :=
  reindex _ (rankEq V W).symm

lemma grade_eq (x : X) (z : H (V.sum W) x) :
    grade V W x z = crossValue V W x z := by
  suffices hh : ∀ (P : Pair.{0}) (n m : ℕ) (h : n = m) (a : relativeHomology ℤ ℤ P n),
      reindex P h a = cast (congrArg (fun k : ℕ => ↥(relativeHomology ℤ ℤ P k)) h) a from
    hh _ _ _ _ _
  rintro P n _ rfl a
  rfl

abbrev pairH (x : X) := relativeHomology ℤ ℤ
  (prodPair (localPair (V.E x) 0) (localPair (W.E x) 0)) (V.rank + W.rank : ℕ)

def assemble (x : X) : pairH V W x ≃ₗ[ℤ] H (V.sum W) x :=
  ((relativeHomologyFunctor ℤ ℤ (V.rank + W.rank : ℕ)).mapIso
    (merge (V.E x) (W.E x))).toLinearEquiv.trans (grade V W x).symm

lemma assemble_rep (x : X) {z : pairH V W x}
    {s : Chains ℤ (TopCat.of (V.E x × W.E x)) (V.rank + W.rank)}
    (h : Represents ℤ (prodPair (localPair (V.E x) 0) (localPair (W.E x) 0)) s z) :
    Represents ℤ (localPair ((V.sum W).E x) 0) s
      (crossValue V W x (assemble V W x z)) := by
  erw [← grade_eq, assemble, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have e := represents_push ℤ (merge (V.E x) (W.E x)).hom h
  have hi : DiskSpec.push ℤ (merge (V.E x) (W.E x)).hom s = s := by
    change ((P202Specs.SingularChains.chainFunctor ℤ ℤ).map (𝟙 (TopCat.of (V.E x × W.E x)))).f _ s = s
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hi] at e
  exact e

end Cross
section Fiber
open P202Specs.SingularChains (Chains)
open DiskSpec DiskProduct LinearSignSpec BundleOrientation
open private represents_unique rep_zsmul from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

variable (x : X)
def pointMap (b : Frame V x) (c : Frame W x) :
    S.system.obj ⟨x⟩ ≃ₗ[ℤ] (Raw V W O D).obj ⟨x⟩ :=
  let h := (frameFundamental b c).choose_spec.2
  let e := (basisOf (send_gen (assemble V W x) h)).trans (S.fiber x)
  let f := (BOrientation.basis V b).trans (O.fiber x)
  let g := (BOrientation.basis W c).trans (D.fiber x)
  e.symm.trans ((TensorProduct.lid ℤ ℤ).symm.trans (TensorProduct.congr f g))

lemma point_gen (b : Frame V x) (c : Frame W x) :
    pointMap V W O D S x b c (S.fiber x (assemble V W x (frameFundamental b c).choose)) =
      O.fiber x (BOrientation.gen V b) ⊗ₜ[ℤ] D.fiber x (BOrientation.gen W c) := by
  let h := send_gen (assemble V W x) (frameFundamental b c).choose_spec.2
  have he : (basisOf h).symm (assemble V W x (frameFundamental b c).choose) = 1 :=
    (basisOf h).symm_apply_eq.mpr (basis_one h).symm
  simp only [pointMap, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_apply_apply, he, TensorProduct.lid_symm_apply]
  change O.fiber x (BOrientation.basis V b 1) ⊗ₜ[ℤ] D.fiber x (BOrientation.basis W c 1) = _
  simp only [
    BOrientation.basis_apply, one_smul]

lemma pointRep (b : Frame V x) (c : Frame W x)
    (a : H V x) (d : H W x) (s : Chains ℤ (TopCat.of (V.E x)) V.rank)
    (t : Chains ℤ (TopCat.of (W.E x)) W.rank)
    (hs : Represents ℤ (localPair (V.E x) 0) s a)
    (ht : Represents ℤ (localPair (W.E x) 0) t d) :
    ∃ z : H (V.sum W) x,
      Represents ℤ (localPair ((V.sum W).E x) 0) (cross ℤ s t) (crossValue V W x z) ∧
      pointMap V W O D S x b c (S.fiber x z) = O.fiber x a ⊗ₜ[ℤ] D.fiber x d := by
  obtain ⟨m,rfl⟩ := (BOrientation.basis V b).surjective a
  obtain ⟨n,rfl⟩ := (BOrientation.basis W c).surjective d
  simp only [BOrientation.basis_apply] at hs ht ⊢
  have hf := frameFundamental b c
  obtain ⟨z,hz,he⟩ := (ordered_of_fundamental ℤ hf).2 m n s t
    ⟨_,hs,rep_zsmul ℤ m (frameRep V x b)⟩ ⟨_,ht,rep_zsmul ℤ n (frameRep W x c)⟩
  have eq := represents_unique ℤ he (rep_zsmul ℤ (m*n) hf.choose_spec.1) rfl
  refine ⟨assemble V W x z,assemble_rep V W x hz,?_⟩
  erw [eq,map_zsmul,map_zsmul,map_zsmul,point_gen,map_zsmul,map_zsmul]
  let A := O.system.obj ⟨x⟩
  let B := D.system.obj ⟨x⟩
  let l := TensorProduct.mk ℤ A B
  let u := O.fiber x (BOrientation.gen V b)
  let v := D.fiber x (BOrientation.gen W c)
  change (m*n) • l u v = l (m • u) (n • v)
  rw [mul_zsmul]
  refine (congrArg (fun z => m • z) (map_zsmul (l u) n v).symm).trans ?_
  exact congrArg (fun f : B →ₗ[ℤ] A ⊗[ℤ] B => f (n • v)) (map_zsmul l m u).symm

lemma point_on (b : Frame V x) (c : Frame W x) (a : H V x) (d : H W x)
    (s : Chains ℤ (TopCat.of (V.E x)) V.rank) (t : Chains ℤ (TopCat.of (W.E x)) W.rank)
    (hs : Represents ℤ (localPair (V.E x) 0) s a)
    (ht : Represents ℤ (localPair (W.E x) 0) t d)
    (z : H (V.sum W) x)
    (hz : Represents ℤ (localPair ((V.sum W).E x) 0) (cross ℤ s t) (crossValue V W x z)) :
    pointMap V W O D S x b c (S.fiber x z) = O.fiber x a ⊗ₜ[ℤ] D.fiber x d := by
  obtain ⟨w,hw,h⟩ := pointRep V W O D S x b c a d s t hs ht
  have eq := represents_unique ℤ hz hw rfl
  rw [← grade_eq,← grade_eq] at eq
  rw [(grade V W x).injective eq,h]
end Fiber
section Move
open LinearSignSpec DiskSpec DiskProduct BundleOrientation
open private represents_unique from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

def chartSum (i : Chart V) (j : Chart W) : Chart (V.sum W) :=
  let := i.property
  let := j.property
  ⟨i.val.prod j.val, Bundle.Trivialization.prod.isLinear ℝ i.val j.val⟩

def block : (E V.rank × E W.rank) ≃L[ℝ] E (V.sum W).rank :=
  ((model V).prodCongr (model W)).trans (model (V.sum W)).symm

lemma blockFrame (i : Chart V) (j : Chart W) (x : X)
    (h : x ∈ i.val.baseSet ∩ j.val.baseSet) :
    (block V W).trans (frame (V.sum W) (chartSum V W i j) x h) =
      (frame V i x h.1).prodCongr (frame W j x h.2) := by
  let := i.property
  let := j.property
  change (block V W).trans ((model (V.sum W)).trans
    ((i.val.prod j.val).continuousLinearEquivAt ℝ x h).symm) = _
  rw [Bundle.Trivialization.continuousLinearEquivAt_prod]
  apply ContinuousLinearEquiv.ext
  funext z
  simp only [block, ContinuousLinearEquiv.trans_apply]
  erw [(model (V.sum W)).apply_symm_apply]
  rfl

lemma chart_action (i : Chart V) {x y : X} (p : Path x y)
    (hx : x ∈ i.val.baseSet) (hy : y ∈ i.val.baseSet) (hp : ∀ t, p t ∈ i.val.baseSet)
    (a : relativeHomology ℤ ℤ (DiskSpec.punctured V.rank) V.rank) :
    O.system.map (FundamentalGroupoid.fromPath (.mk p))
      (O.fiber x ((relativeHomologyFunctor ℤ ℤ V.rank).map (induced (frame V i x hx)) a)) =
      O.fiber y ((relativeHomologyFunctor ℤ ℤ V.rank).map (induced (frame V i y hy)) a) := by
  have gen (z : X) (hz : z ∈ i.val.baseSet) :
      BOrientation.gen V (frame V i z hz) =
        (relativeHomologyFunctor ℤ ℤ V.rank).map (induced (frame V i z hz))
          (DLinearSign.model ℤ V.rank) := by
    have e := DLinearSign.oriented_eq ℤ _ _ (BOrientation.oriented V (frame V i z hz))
    rw [Units.val_one,one_smul] at e
    exact e
  have h := O.chart i p hx hy hp _ _ (BOrientation.oriented V (frame V i x hx))
    (BOrientation.oriented V (frame V i y hy))
  rw [gen,gen] at h
  let f := ((relativeHomologyFunctor ℤ ℤ V.rank).mapIso
    (asIso (induced (frame V i x hx)))).toLinearEquiv
  obtain ⟨k,hk⟩ := (BOrientation.basis V (frame V i x hx)).surjective (f a)
  rw [BOrientation.basis_apply,gen] at hk
  have he : a = k • DLinearSign.model ℤ V.rank := f.injective (by rw [map_zsmul]; exact hk.symm)
  rw [he,map_zsmul,map_zsmul,map_zsmul,h,map_zsmul,map_zsmul]

abbrev sourcePair := prodPair (DiskSpec.punctured V.rank) (DiskSpec.punctured W.rank)
def throughBlock : sourcePair V W ⟶ DiskSpec.punctured (V.sum W).rank :=
  (merge _ _).hom ≫ induced (block V W)

lemma reindex_map {P Q : Pair.{0}} {n m : ℕ} (h : n = m) (f : P ⟶ Q)
    (a : relativeHomology ℤ ℤ P n) :
    reindex Q h ((relativeHomologyFunctor ℤ ℤ n).map f a) =
      (relativeHomologyFunctor ℤ ℤ m).map f (reindex P h a) := by
  subst m
  rfl

def modelClass :=
  reindex _ (rankEq V W) ((relativeHomologyFunctor ℤ ℤ (V.rank + W.rank : ℕ)).map
    (throughBlock V W) (stdFundamental V.rank W.rank).choose)

lemma modelClass_eq (i : Chart V) (j : Chart W) (x : X)
    (h : x ∈ i.val.baseSet ∩ j.val.baseSet) :
    (relativeHomologyFunctor ℤ ℤ (V.sum W).rank).map
      (induced (frame (V.sum W) (chartSum V W i j) x h)) (modelClass V W) =
    assemble V W x (frameFundamental (frame V i x h.1) (frame W j x h.2)).choose := by
  let b := frame V i x h.1
  let c := frame W j x h.2
  have e : throughBlock V W ≫ induced (frame (V.sum W) (chartSum V W i j) x h) =
      prodMap (induced b) (induced c) ≫ (merge _ _).hom := by
    apply PairMap.ext
    ext z
    exact DFunLike.congr_fun (blockFrame V W i j x h) z
  have he := represents_push ℤ (prodMap (induced b) (induced c))
    (stdFundamental V.rank W.rank).choose_spec.1
  rw [push_cross] at he
  have eq := represents_unique ℤ he (frameFundamental b c).choose_spec.1 rfl
  unfold modelClass
  erw [← reindex_map,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,e,CategoryTheory.Functor.map_comp,
    ModuleCat.comp_apply,eq]
  have hh (P : Pair.{0}) (n m : ℕ) (heq : n = m) :
      reindex P heq = (reindex P heq.symm).symm := by subst m; rfl
  rw [hh]
  rfl

end Move

section Naturality
open LinearSignSpec DiskSpec DiskProduct BundleOrientation

def preferred (x : X) := frame V (BOrientation.center V x) x (BOrientation.mem V x)
def atPoint (x : X) := pointMap V W O D S x (preferred V x) (preferred W x)

lemma atPoint_gen (x : X) (b : Frame V x) (c : Frame W x) :
    atPoint V W O D S x (S.fiber x (assemble V W x (frameFundamental b c).choose)) =
      O.fiber x (BOrientation.gen V b) ⊗ₜ[ℤ] D.fiber x (BOrientation.gen W c) :=
  point_on V W O D S x _ _ _ _ _ _ (frameRep V x b) (frameRep W x c) _
    (assemble_rep V W x (frameFundamental b c).choose_spec.1)

def rawIso : S.system ≅ Raw V W O D := by
  refine NatIso.ofComponents (fun x => (atPoint V W O D S x.as).toModuleIso) ?_
  apply on_paths
  · intro x
    simp
  · intro x y z p q hp hq
    rw [S.system.map_comp,(Raw V W O D).map_comp,Category.assoc,hq,← Category.assoc,hp,Category.assoc]
  intro t
  let i := BOrientation.center V t
  let j := BOrientation.center W t
  refine ⟨i.val.baseSet ∩ j.val.baseSet,i.val.open_baseSet.inter j.val.open_baseSet,
    ⟨BOrientation.mem V t,BOrientation.mem W t⟩,?_⟩
  intro x y p hp
  have hx : x ∈ i.val.baseSet ∩ j.val.baseSet := by simpa using hp 0
  have hy : y ∈ i.val.baseSet ∩ j.val.baseSet := by simpa using hp 1
  let b := frame V i x hx.1
  let c := frame W j x hx.2
  have hs := chart_action _ S (chartSum V W i j) p hx hy hp (modelClass V W)
  rw [modelClass_eq,modelClass_eq] at hs
  have h1 := O.chart i p hx.1 hy.1 (fun t => (hp t).1) _ _
    (BOrientation.oriented V b) (BOrientation.oriented V (frame V i y hy.1))
  have h2 := D.chart j p hx.2 hy.2 (fun t => (hp t).2) _ _
    (BOrientation.oriented W c) (BOrientation.oriented W (frame W j y hy.2))
  apply ModuleCat.hom_ext
  apply ext_gen (send_gen (S.fiber x) (send_gen (assemble V W x)
    (frameFundamental b c).choose_spec.2))
  let f := FundamentalGroupoid.fromPath (.mk p)
  change atPoint V W O D S y (S.system.map f (S.fiber x
    (assemble V W x (frameFundamental b c).choose))) =
      TensorProduct.map (O.system.map f).hom (D.system.map f).hom
        (atPoint V W O D S x (S.fiber x (assemble V W x (frameFundamental b c).choose)))
  rw [hs,atPoint_gen,atPoint_gen,TensorProduct.map_tmul]
  exact congrArg₂ (fun a d => a ⊗ₜ[ℤ] d) h1.symm h2.symm

end Naturality

section Lines
open BundleOrientation

def baseUnit (x : FundamentalGroupoid X) :
    O.system.obj x ≃ₗ[ℤ] (line V O ℤ).obj x :=
  (basisOf (g_gen V O x)).symm.trans (basisOf (genR V O ℤ x))

lemma baseUnit_apply (x : FundamentalGroupoid X) (a : O.system.obj x) :
    baseUnit V O x a = includeFiber ℤ _ a := by
  obtain ⟨m,hm⟩ := (g_gen V O x).2 a
  have ha : m • g V O x = a := (int_smul_eq_zsmul (inferInstance : Module ℤ (O.system.obj x)) m (g V O x)).symm.trans hm
  rw [← ha]
  have h : baseUnit V O x (g V O x) = gR V O ℤ x := by
    unfold baseUnit
    rw [LinearEquiv.trans_apply, (basisOf (g_gen V O x)).symm_apply_eq.mpr
      (basis_one (g_gen V O x)).symm, basis_one]
  rw [map_zsmul,map_zsmul,h]
  rfl

def baseIso : O.system ≅ line V O ℤ := by
  refine NatIso.ofComponents (fun x => (baseUnit V O x).toModuleIso) ?_
  intro x y p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change baseUnit V O y (O.system.map p a) = (line V O ℤ).map p (baseUnit V O x a)
  rw [baseUnit_apply,baseUnit_apply]
  rfl

def tensorIso : Raw V W O D ≅ Lines V W O D := by
  refine NatIso.ofComponents (fun x => (TensorProduct.congr
    (baseUnit V O x) (baseUnit W D x)).toModuleIso) ?_
  intro x y p
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change TensorProduct.congr (baseUnit V O y) (baseUnit W D y)
    (TensorProduct.map (O.system.map p).hom (D.system.map p).hom (a ⊗ₜ[ℤ] b)) =
    TensorProduct.map ((line V O ℤ).map p).hom ((line W D ℤ).map p).hom
      (TensorProduct.congr (baseUnit V O x) (baseUnit W D x) (a ⊗ₜ[ℤ] b))
  simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, baseUnit_apply]
  rfl

def lineIso : line (V.sum W) S ℤ ≅ Lines V W O D :=
  (baseIso _ S).symm ≪≫ rawIso V W O D S ≪≫ tensorIso V W O D

theorem orderedIso : Ordered V W O D S (rawIso V W O D S) (lineIso V W O D S) := by
  intro x a b s t hs ht
  obtain ⟨c,hc,h⟩ := pointRep V W O D S x (preferred V x) (preferred W x) a b s t hs ht
  refine ⟨c,hc,h,?_⟩
  have e : (baseUnit _ S ⟨x⟩).symm (image _ S ℤ x c) = S.fiber x c :=
    (baseUnit _ S ⟨x⟩).symm_apply_eq.mpr (baseUnit_apply _ S _ _).symm
  change TensorProduct.congr (baseUnit V O ⟨x⟩) (baseUnit W D ⟨x⟩)
    (pointMap V W O D S x (preferred V x) (preferred W x)
      ((baseUnit _ S ⟨x⟩).symm (image _ S ℤ x c))) = _
  rw [e,h,TensorProduct.congr_tmul,baseUnit_apply,baseUnit_apply]
  rfl

end Lines

section Read
open ThomClass BundleOrientation DiskSpec
open private rep_ι from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
open P202Specs.SingularChains (Simplex Chains)
open Top03Specs.LocalSingular (postcompose)
variable (x : X)

abbrev spaceAt := TopCat.of (V.E x)
def lower (n : ℕ) (a : Cochain (coeff V O) n) :
    Cochain (constant (spaceAt V x) (Mx V O x)) n :=
  fun s => a (postcompose (fiberIn V x).map (raiseSimplex V x n s))

def evalAt (n : ℕ) (a : Cochain (coeff V O) n) :=
  Compare.evaluate (spaceAt V x) (Mx V O x) n (lower V O x n a)

lemma evalAt_single (n : ℕ) (a : Cochain (coeff V O) n) (s : Simplex (spaceAt V x) n) :
    evalAt V O x n a (Finsupp.single s 1) = lower V O x n a s :=
  Compare.evaluate_single _ _ _ _ _

lemma liftRep {P : Pair.{0}} {n : ℕ} {a : Chains ℤ P.space n}
    {z : relativeHomology ℤ ℤ P n} (h : Represents ℤ P a z) :
    ∃ w : kerAt P n, w.val = project P a ∧ cycleValue (ordinary ℤ ℤ P) n w = z := by
  let K := ordinary ℤ ℤ P
  have hc := h.choose
  have he : (ComplexShape.down ℤ).next (n : ℤ) = (n : ℤ)-1 :=
    (ComplexShape.down ℤ).next_eq' (by simp)
  have hw : project P a ∈ kerAt P n := by
    change K.d n ((ComplexShape.down ℤ).next (n : ℤ)) (project P a) = 0
    rw [he]
    exact hc
  let w : kerAt P n := ⟨_,hw⟩
  refine ⟨w,rfl,?_⟩
  apply (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← abstract_class,← ModuleCat.comp_apply,K.homology_π_ι,ModuleCat.comp_apply,abstract_val]
  exact (rep_ι ℤ h).symm

lemma liftedEval (e : H V x ≃ₗ[ℤ] orientationFiber V x) (he : LiftCompatible V x e)
    (a : Z V O) {s : Chains ℤ (spaceAt V x) V.rank} {z : H V x}
    (hs : Represents ℤ (localPair (V.E x) 0) s z) :
    ∃ w : kerAt (fiberPair V x) V.rank,
      cycleValue (ordinary ℤ ℤ (fiberPair V x)) V.rank w = e z ∧
      functional (fiberPair V x) (Mx V O x) V.rank (readFiber V O x V.rank a.val) w.val =
        evalAt V O x V.rank a.val.val s := by
  obtain ⟨v,hv,hz⟩ := liftRep hs
  obtain ⟨w,hw,eq⟩ := he v s (by rw [hv,coords_project])
  refine ⟨w,eq.symm.trans (congrArg e hz),?_⟩
  let f : spaceAt V x ≃ₜ (fiberPair V x).space := Homeomorph.ulift.symm
  have h : w.val = project (fiberPair V x) (raiseC f V.rank s) :=
    (coords _ _).injective (hw.trans (coords_project _ _ _).symm)
  rw [h,functional_project]
  let b := readFiber V O x V.rank a.val
  apply LinearMap.congr_fun (f := (Compare.evaluate _ (Mx V O x) V.rank b.val).comp
    (raiseC f V.rank).toLinearMap)
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Finsupp.lsingle_apply,
    single,Compare.evaluate_single,evalAt_single]
  rfl

lemma eval_thom (a : Z V O) (ha : Thom V O a) {s : Chains ℤ (spaceAt V x) V.rank}
    {z : H V x} (hs : Represents ℤ (localPair (V.E x) 0) s z) :
    evalAt V O x V.rank a.val.val s = image V O ℤ x z := by
  choose e he using fun x => (BundleOrientation.bridge V x).1
  obtain ⟨w,hw,hv⟩ := liftedEval V O x (e x) (he x) a hs
  have h := (fiberTest_iff V O e x a.val).mp ((normalized_iff V O e a).mp (ha e he) x) w
  rw [hv,hw,LinearEquiv.symm_apply_apply] at h
  exact h

end Read
section Gen
open ThomClass BundleOrientation DiskSpec
open P202Specs.SingularChains (Chains)

lemma same_eval (P : Pair.{u}) (M : ModuleCat.{0} ℤ) (n : ℕ) (a : constC P M n)
    (ha : relativeCoboundary P (constant _ M) n a = 0)
    (z w : kerAt P n) (he : cycleValue (ordinary ℤ ℤ P) n z = cycleValue (ordinary ℤ ℤ P) n w) :
    functional P M n a z.val = functional P M n a w.val := by
  let K := ordinary ℤ ℤ P
  have h := (K.sc n).moduleCatHomologyIso.toLinearEquiv.symm.injective he
  obtain ⟨v,hv⟩ := (Submodule.Quotient.eq _).mp h
  have hv' : ∃ v : K.X ((ComplexShape.down ℤ).prev (n : ℤ)),
      K.d _ n v = z.val - w.val := ⟨v,congrArg Subtype.val hv⟩
  rw [(ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel
    ((n+1 : ℕ) : ℤ) (n : ℤ) by simp)] at hv'
  obtain ⟨c,hc⟩ := hv'
  rw [← sub_eq_zero,← map_sub,← hc,← functional_d,ha]
  unfold functional
  rw [map_zero]
  rfl

lemma test_gen (x : X) (e : Lift V) (he : LiftCompatible V x (e x))
    (a : Z V O) {s : Chains ℤ (spaceAt V x) V.rank} {z : H V x}
    (hs : Represents ℤ (localPair (V.E x) 0) s z) (hg : IsGenerator ℤ z)
    (hv : evalAt V O x V.rank a.val.val s = image V O ℤ x z) :
    fiberTest V O e x a.val := by
  obtain ⟨w,hw,hv'⟩ := liftedEval V O x (e x) he a hs
  have ha : relativeCoboundary _ _ _ (readFiber V O x V.rank a.val) = 0 := by
    rw [← readFiber_d, LinearMap.mem_ker.mp a.property,map_zero]
  rw [fiberTest_iff]
  intro v
  obtain ⟨m,hm⟩ := hg.2 ((e x).symm (cycleValue _ _ v))
  have eq : m • z = (e x).symm (cycleValue _ _ v) :=
    (int_smul_eq_zsmul (inferInstance : Module ℤ (H V x)) m z).symm.trans hm
  have hc : cycleValue _ _ v = cycleValue (ordinary ℤ ℤ (fiberPair V x)) V.rank (m • w) := by
    have hh : cycleValue (ordinary ℤ ℤ (fiberPair V x)) V.rank (m • w) =
        m • cycleValue (ordinary ℤ ℤ (fiberPair V x)) V.rank w := by
      unfold cycleValue
      erw [← map_zsmul]
      rfl
    rw [hh,hw,← map_zsmul,eq,LinearEquiv.apply_symm_apply]
  rw [same_eval _ _ _ _ ha v (m • w) hc,← eq]
  change functional _ _ _ _ (m • w.val) = _
  rw [map_zsmul,hv',hv]
  change m • includeFiber ℤ _ (O.fiber x z) = includeFiber ℤ _ (O.fiber x (m • z))
  rw [map_zsmul,map_zsmul]
end Gen
section ScalarEvaluation
open ThomClass BundleOrientation DiskSpec
open P202Specs.SingularChains (Simplex Chains face chainMap)
open Top03Specs.LocalSingular (postcompose precompose simplexArrow)
open scoped Simplicial
open P202Specs.TransverseThomProduct
variable (x : X) (K : System.{0,0} ℤ (TopCat.of X))

abbrev inc {n : ℕ} (s : Simplex (spaceAt V x) n) :=
  postcompose (fiberIn V x).map (raiseSimplex V x n s)

def probe (l : K.obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (pullback (projection V) K) n) :
    P202Specs.CupProduct.Cochain ℤ (spaceAt V x) n :=
  Compare.evaluate _ (ModuleCat.of ℤ ℤ) n (fun s => l (a (inc V x s)))

lemma probe_single (l : K.obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (pullback (projection V) K) n)
    (s : Simplex (spaceAt V x) n) :
    probe V x K l n a (Finsupp.single s 1) = l (a (inc V x s)) :=
  Compare.evaluate_single _ _ _ _ _

lemma along_trivial {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex (spaceAt V x) n)
    (a : Fiber (pullback (projection V) K) (precompose f.op (inc V x s))) :
    (along (pullback (projection V) K) f (inc V x s)).symm a = (show K.obj ⟨x⟩ from a) := by
  apply (along (pullback (projection V) K) f (inc V x s)).symm_apply_eq.mpr
  let p := simplexArrow f.op (raiseSimplex V x n s)
  have h (w z : (fiberPair V x).space) (q : FundamentalGroupoid.mk w ⟶ FundamentalGroupoid.mk z) :
      (pullback (fiberIn V x).map (pullback (projection V) K)).map q = 𝟙 (K.obj ⟨x⟩) := by
    obtain ⟨t⟩ := q
    have ht : (t.map (fiberIn V x).map.hom.continuous).map
        (projection V).hom.continuous = Path.refl x := by ext; rfl
    change K.map (FundamentalGroupoid.fromPath
      (.mk ((t.map (fiberIn V x).map.hom.continuous).map (projection V).hom.continuous))) = 𝟙 _
    rw [ht]
    exact K.map_id _
  exact (ConcreteCategory.congr_hom (h _ _ p) a).symm

lemma probe_delta (l : K.obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (pullback (projection V) K) n) :
    P202Specs.CupProduct.delta ℤ _ n (probe V x K l n a) =
      probe V x K l (n+1) (coboundary _ n a) := by
  let M := ModuleCat.of ℤ ℤ
  let b : Cochain (constant (spaceAt V x) M) n := fun s => l (a (inc V x s))
  have e : coboundary (constant (spaceAt V x) M) n b =
      (fun s => l (coboundary _ n a (inc V x s))) := by
    funext s
    rw [Compare.coboundary_eval,Compare.coboundary_eval,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    exact congrArg (fun z => (-1 : ℤ)^i.val • l z)
      (along_trivial V x K (SimplexCategory.δ i) s (a (face i (inc V x s)))).symm
  apply LinearMap.ext
  intro c
  exact (((Compare.constants M n).1 (spaceAt V x)).2.2.2 b c).symm.trans
    (congrArg (fun y => Compare.evaluate _ M _ y c) e)

lemma probe_vanish (l : K.obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (pullback (projection V) K) n)
    (A : Set (punctured V).space) (ha : a ∈ vanishing ⟨_,A⟩ _ n)
    (B : Set (spaceAt V x)) (h : ∀ v ∈ B, (⟨x,v⟩ : V.Total) ∈ A) :
    VanishesOn ℤ B (probe V x K l n a) := by
  let f := P202Specs.EilenbergZilber.subspaceInclusion (spaceAt V x) B
  suffices e : (probe V x K l n a).comp ((chainMap ℤ ℤ f).f n).hom = 0 by
    intro c
    exact LinearMap.congr_fun e c
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply]
  erw [P202.SingularChains.chainMap_single ℤ ℤ f n s 1,probe_single]
  rw [ha (inc V x (postcompose f s)) (fun t => h _ ((Top03Specs.LocalSingular.realize s t).property)),map_zero]
  rfl

lemma probe_eval (l : Mx V O x →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (coeff V O) n)
    (s : Chains ℤ (spaceAt V x) n) :
    probe V x (line V O ℤ) l n a s = l (evalAt V O x n a s) := by
  apply LinearMap.congr_fun (g := l.comp (evalAt V O x n a))
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,probe_single,evalAt_single]
  rfl

lemma probe_closed (l : Mx V O x →ₗ[ℤ] ℤ) (a : Z V O) :
    P202Specs.CupProduct.delta ℤ _ V.rank (probe V x (line V O ℤ) l V.rank a.val.val) = 0 := by
  have h : coboundary (coeff V O) V.rank a.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
  rw [probe_delta,h]
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,probe_single,Pi.zero_apply,map_zero]
  rfl

lemma isCycle {P : Pair.{0}} {n : ℕ} {s : Chains ℤ P.space n}
    {z : relativeHomology ℤ ℤ P n} (hs : Represents ℤ P s z) :
    IsRelativeCycle ℤ P.space P.subspace n s := by
  cases n with
  | zero => trivial
  | succ n =>
    apply (P202.TransverseThomProduct.relativeChainProjection_eq_zero_iff ℤ P n _).mp
    rw [← P202.TransverseThomProduct.relativeChainProjection_boundary]
    have h := hs.choose
    rw [show (((n+1 : ℕ) : ℤ)-1) = (n : ℤ) by omega] at h
    exact h
end ScalarEvaluation
section ProductEvaluation
open ThomClass BundleOrientation DiskSpec
open P202Specs.SingularChains (Simplex Chains chainMap)
open P202Specs.AlexanderWhitney
open P202Specs.TransverseThomProduct
open Top03Specs.LocalSingular (postcompose)
variable (x : X)
def degreeChain {Y : TopCat.{0}} {n m : ℕ} (h : n = m) (s : Chains ℤ Y n) :
    Chains ℤ Y m := by subst m; exact s

def mult (l : Mx V O x ≃ₗ[ℤ] ℤ) (k : Mx W D x ≃ₗ[ℤ] ℤ) :
    (Lines V W O D).obj ⟨x⟩ ≃ₗ[ℤ] ℤ :=
  (TensorProduct.congr l k).trans (TensorProduct.lid ℤ ℤ)

lemma mult_tmul (l : Mx V O x ≃ₗ[ℤ] ℤ) (k : Mx W D x ≃ₗ[ℤ] ℤ)
    (a : Mx V O x) (b : Mx W D x) :
    mult V W O D x l k (a ⊗ₜ[ℤ] b) = l a * k b := rfl

lemma proj_eval {Y Z : TopCat.{0}} (f : Y ⟶ Z) (n : ℕ)
    (a : P202Specs.CupProduct.Cochain ℤ Z n) (s : Simplex Y n) :
    P202Specs.CupProduct.pullback ℤ f n a (Finsupp.single s 1) =
      a (Finsupp.single (postcompose f s) 1) :=
  congrArg a (P202.SingularChains.chainMap_single ℤ ℤ f n s 1)

lemma read_left (p n : ℕ) (a : Cochain (coeff V O) p)
    (s : Simplex (spaceAt (V.sum W) x) n) (f : SimplexCategory.mk p ⟶ SimplexCategory.mk n) :
    readFace (pull (left V W) (K := coeff V O) (𝟙 _) p a) f (inc (V.sum W) x s) =
    a (inc V x (postcompose (firstProjection (spaceAt V x) (spaceAt W x))
      (Top03Specs.LocalSingular.precompose f.op s))) := by
  let u := firstProjection (spaceAt V x) (spaceAt W x)
  exact along_trivial V x (line V O ℤ) f (postcompose u s)
    (a (inc V x (postcompose u (Top03Specs.LocalSingular.precompose f.op s))))

lemma read_right (p n : ℕ) (b : Cochain (coeff W D) p)
    (s : Simplex (spaceAt (V.sum W) x) n) (f : SimplexCategory.mk p ⟶ SimplexCategory.mk n) :
    readFace (pull (right V W) (K := coeff W D) (𝟙 _) p b) f (inc (V.sum W) x s) =
    b (inc W x (postcompose (secondProjection (spaceAt V x) (spaceAt W x))
      (Top03Specs.LocalSingular.precompose f.op s))) := by
  let u := secondProjection (spaceAt V x) (spaceAt W x)
  exact along_trivial W x (line W D ℤ) f (postcompose u s)
    (b (inc W x (postcompose u (Top03Specs.LocalSingular.precompose f.op s))))
def joint (l : (Lines V W O D).obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (L V W O D) n) :
    P202Specs.CupProduct.Cochain ℤ (productSpace (spaceAt V x) (spaceAt W x)) n :=
  Compare.evaluate _ (ModuleCat.of ℤ ℤ) n (fun s => l (a (inc (V.sum W) x s)))

lemma joint_single (l : (Lines V W O D).obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (L V W O D) n)
    (s : Simplex (spaceAt (V.sum W) x) n) :
    joint V W O D x l n a (Finsupp.single s 1) = l (a (inc (V.sum W) x s)) :=
  Compare.evaluate_single _ _ _ _ _
lemma ext_single {A B : TopCat.{0}} {p q : ℕ}
    (a : P202Specs.CupProduct.Cochain ℤ A p) (b : P202Specs.CupProduct.Cochain ℤ B q)
    (s : Simplex (productSpace A B) (p+q)) :
    externalCochain ℤ A B p q a b (Finsupp.single s 1) =
      a (Finsupp.single (postcompose (firstProjection A B) (interval s 0 p (by omega))) 1) *
      b (Finsupp.single (postcompose (secondProjection A B) (interval s p q (by omega))) 1) := by
  unfold externalCochain
  rw [P202.CupProduct.cup_single,one_mul,proj_eval,proj_eval]

lemma product_eq (l : Mx V O x ≃ₗ[ℤ] ℤ) (k : Mx W D x ≃ₗ[ℤ] ℤ)
    {p q : ℕ} (a : Cochain (coeff V O) p) (b : Cochain (coeff W D) q) :
    joint V W O D x (mult V W O D x l k).toLinearMap (p+q)
      (cup rfl (pull (left V W) (K := coeff V O) (𝟙 _) p a)
        (pull (right V W) (K := coeff W D) (𝟙 _) q b)) =
    externalCochain ℤ (spaceAt V x) (spaceAt W x) p q
      (probe V x (line V O ℤ) l.toLinearMap p a)
      (probe W x (line W D ℤ) k.toLinearMap q b) := by
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply]
  let i := intervalInclusion 0 p (p+q) (by omega)
  let j := intervalInclusion p q (p+q) (by omega)
  let y := readFace (pull (left V W) (K := coeff V O) (𝟙 _) p a) i (inc (V.sum W) x t)
  let z := readFace (pull (right V W) (K := coeff W D) (𝟙 _) q b) j (inc (V.sum W) x t)
  refine (joint_single V W O D x (mult V W O D x l k).toLinearMap (p+q) (cup rfl (pull (left V W) (K := coeff V O) (𝟙 _) p a) (pull (right V W) (K := coeff W D) (𝟙 _) q b)) t).trans ?_
  refine (mult_tmul V W O D x l k y z).trans ?_
  refine Eq.trans ?_ (ext_single (probe V x (line V O ℤ) l.toLinearMap p a) (probe W x (line W D ℤ) k.toLinearMap q b) t).symm
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (congrArg l (read_left V W O x p _ a t i)).trans
      (probe_single V x (line V O ℤ) l.toLinearMap p a _).symm
  · exact (congrArg k (read_right V W D x q _ b t j)).trans
      (probe_single W x (line W D ℤ) k.toLinearMap q b _).symm
lemma product_eval (l : Mx V O x ≃ₗ[ℤ] ℤ) (k : Mx W D x ≃ₗ[ℤ] ℤ)
    {p q n : ℕ} (h : p+q=n) (a : Cochain (coeff V O) p) (b : Cochain (coeff W D) q)
    (s : Chains ℤ (spaceAt (V.sum W) x) (p+q)) :
    joint V W O D x (mult V W O D x l k).toLinearMap n
      (cup h (pull (left V W) (K := coeff V O) (𝟙 _) p a)
        (pull (right V W) (K := coeff W D) (𝟙 _) q b)) (degreeChain h s) =
    externalCochain ℤ (spaceAt V x) (spaceAt W x) p q
      (probe V x (line V O ℤ) l.toLinearMap p a)
      (probe W x (line W D ℤ) k.toLinearMap q b) s := by
  subst n
  exact LinearMap.congr_fun (product_eq V W O D x l k a b) s
open scoped Simplicial
open Top03Specs.LocalSingular (precompose simplexArrow)
open P202Specs.SingularChains (face)
lemma joint_along {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex (spaceAt (V.sum W) x) n)
    (a : Fiber (L V W O D) (precompose f.op (inc (V.sum W) x s))) :
    (along (L V W O D) f (inc (V.sum W) x s)).symm a =
      (show (Lines V W O D).obj ⟨x⟩ from a) := by
  apply (along (L V W O D) f (inc (V.sum W) x s)).symm_apply_eq.mpr
  let p := simplexArrow f.op (raiseSimplex (V.sum W) x n s)
  have h (w z : (fiberPair (V.sum W) x).space)
      (q : FundamentalGroupoid.mk w ⟶ FundamentalGroupoid.mk z) :
      (pullback (fiberIn (V.sum W) x).map (L V W O D)).map q = 𝟙 ((Lines V W O D).obj ⟨x⟩) := by
    obtain ⟨t⟩ := q
    have ht : (t.map (fiberIn (V.sum W) x).map.hom.continuous).map
        (projection (V.sum W)).hom.continuous = Path.refl x := by ext; rfl
    change (Lines V W O D).map (FundamentalGroupoid.fromPath
      (.mk ((t.map (fiberIn (V.sum W) x).map.hom.continuous).map (projection (V.sum W)).hom.continuous))) = 𝟙 _
    rw [ht]
    exact (Lines V W O D).map_id _
  exact (ConcreteCategory.congr_hom (h _ _ p) a).symm
lemma joint_delta (l : (Lines V W O D).obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (L V W O D) n) :
    P202Specs.CupProduct.delta ℤ _ n (joint V W O D x l n a) =
      joint V W O D x l (n+1) (coboundary _ n a) := by
  let M := ModuleCat.of ℤ ℤ
  let b : Cochain (constant (spaceAt (V.sum W) x) M) n := fun s => l (a (inc (V.sum W) x s))
  have e : coboundary (constant (spaceAt (V.sum W) x) M) n b =
      (fun s => l (coboundary _ n a (inc (V.sum W) x s))) := by
    funext s
    rw [Compare.coboundary_eval,Compare.coboundary_eval,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    exact congrArg (fun z => (-1 : ℤ)^i.val • l z)
      (joint_along V W O D x (SimplexCategory.δ i) s (a (face i (inc (V.sum W) x s)))).symm
  apply LinearMap.ext
  intro c
  exact (((Compare.constants M n).1 (spaceAt (V.sum W) x)).2.2.2 b c).symm.trans
    (congrArg (fun y => Compare.evaluate _ M _ y c) e)

lemma joint_vanish (l : (Lines V W O D).obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a : Cochain (L V W O D) n)
    (A : Set (ThomSpec.punctured (V.sum W)).space) (ha : a ∈ vanishing ⟨_,A⟩ _ n)
    (B : Set (spaceAt (V.sum W) x)) (h : ∀ v ∈ B, (⟨x,v⟩ : (V.sum W).Total) ∈ A) :
    VanishesOn ℤ B (joint V W O D x l n a) := by
  let f := P202Specs.EilenbergZilber.subspaceInclusion (spaceAt (V.sum W) x) B
  suffices e : (joint V W O D x l n a).comp ((chainMap ℤ ℤ f).f n).hom = 0 by
    intro c
    exact LinearMap.congr_fun e c
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply]
  erw [P202.SingularChains.chainMap_single ℤ ℤ f n s 1,joint_single]
  rw [ha (inc (V.sum W) x (postcompose f s)) (fun t => h _ ((Top03Specs.LocalSingular.realize s t).property)),map_zero]
  rfl

lemma joint_exact (l : (Lines V W O D).obj ⟨x⟩ →ₗ[ℤ] ℤ) (n : ℕ) (a b : Cochain (L V W O D) n)
    (U B : Set (ThomSpec.punctured (V.sum W)).space) (h : exactIn _ U B n (a-b))
    (I J : Set (spaceAt (V.sum W) x)) (hi : ∀ v ∈ I, (⟨x,v⟩ : (V.sum W).Total) ∈ U)
    (hj : ∀ v ∈ J, (⟨x,v⟩ : (V.sum W).Total) ∈ B)
    (s : Chains ℤ (spaceAt (V.sum W) x) n)
    (hs : IsSumRelativeCycle ℤ ⟨spaceAt (V.sum W) x,I,J⟩ n s) :
    joint V W O D x l n a s = joint V W O D x l n b s := by
  cases n with
  | zero =>
    change a-b = 0 at h
    rw [sub_eq_zero.mp h]
  | succ n =>
    obtain ⟨d,hd,he⟩ := h
    have e : joint V W O D x l (n+1) a - joint V W O D x l (n+1) b =
        P202Specs.CupProduct.delta ℤ _ n (joint V W O D x l n d) := by
      rw [joint_delta,he]
      apply Finsupp.lhom_ext'
      intro t
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.sub_apply,
        joint_single,Pi.sub_apply,map_sub]
    rw [← sub_eq_zero,← LinearMap.sub_apply,e]
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,eq⟩ := Submodule.mem_sup.mp hs
    change joint V W O D x l n d (P202Specs.SingularChains.boundary ℤ ℤ _ n s) = 0
    erw [← eq,map_add]
    exact (congrArg₂ (· + ·) (joint_vanish V W O D x l n d U hd.1 I hi u)
      (joint_vanish V W O D x l n d B hd.2 J hj v)).trans (zero_add _)

lemma probe_convert (j : line (V.sum W) S ℤ ≅ Lines V W O D)
    (l : (Lines V W O D).obj ⟨x⟩ ≃ₗ[ℤ] ℤ) (c : Z (V.sum W) S)
    (s : Chains ℤ (spaceAt (V.sum W) x) (V.sum W).rank) :
    probe (V.sum W) x (Lines V W O D) l.toLinearMap _ (convertSum V W O D S j c) s =
    l (j.hom.app ⟨x⟩ (evalAt (V.sum W) S x _ c.val.val s)) :=
  probe_eval (V.sum W) S x (l.toLinearMap.comp (j.hom.app ⟨x⟩).hom) (V.sum W).rank c.val.val s

lemma degree_sum {Y : TopCat.{0}} (A B : Set Y) {n m : ℕ} (h : n = m)
    (s : Chains ℤ Y n) (hs : IsSumRelativeCycle ℤ ⟨Y,A,B⟩ n s) :
    IsSumRelativeCycle ℤ ⟨Y,A,B⟩ m (degreeChain h s) := by subst m; exact hs

lemma degree_rep (P : Pair.{0}) {n m : ℕ} (h : n = m) (s : Chains ℤ P.space n)
    (z : relativeHomology ℤ ℤ P m) (hs : Represents ℤ P s (reindex P h.symm z)) :
    Represents ℤ P (degreeChain h s) z := by subst m; exact hs
end ProductEvaluation
section Normalization
open ThomClass BundleOrientation DiskSpec
open P202Specs.SingularChains (Chains)
open P202Specs.TransverseThomProduct
variable (x : X)

def axis (x : X) : Mx V O x ≃ₗ[ℤ] ℤ := (basisOf (genR V O ℤ ⟨x⟩)).symm

lemma product_value (a : Z V O) (b : Z W D) (ha : Thom V O a) (hb : Thom W D b)
    (c : Z (V.sum W) S)
    (hc : exactIn (L V W O D) (U V W) (B V W) (V.sum W).rank
      (product V W O D a b - convertSum V W O D S (lineIso V W O D S) c))
    (r : H V x) (t : H W x) (s : Chains ℤ (spaceAt V x) V.rank)
    (d : Chains ℤ (spaceAt W x) W.rank)
    (hs : Represents ℤ (localPair (V.E x) 0) s r)
    (hd : Represents ℤ (localPair (W.E x) 0) d t) :
    (lineIso V W O D S).hom.app ⟨x⟩
      (evalAt (V.sum W) S x _ c.val.val (degreeChain (rankEq V W) (cross ℤ s d))) =
      image V O ℤ x r ⊗ₜ[ℤ] image W D ℤ x t := by
  let l := axis V O x
  let k := axis W D x
  let m := mult V W O D x l k
  let A := (localPair (V.E x) 0).subspace
  let C := (localPair (W.E x) 0).subspace
  have ha' := probe_vanish V x (line V O ℤ) l.toLinearMap V.rank a.val.val
    _ a.val.property A (fun _ h => h)
  have hb' := probe_vanish W x (line W D ℤ) k.toLinearMap W.rank b.val.val
    _ b.val.property C (fun _ h => h)
  have ev := P202.TransverseThomProduct.evaluation_pureTensor ℤ A C _ _ _ _ s d
    (probe_closed V O x l.toLinearMap a) (probe_closed W D x k.toLinearMap b)
    ha' hb' (isCycle hs) (isCycle hd)
  let I : Set (spaceAt (V.sum W) x) := {v | v.1 ∈ A}
  let J : Set (spaceAt (V.sum W) x) := {v | v.2 ∈ C}
  have hsd : IsSumRelativeCycle ℤ ⟨spaceAt (V.sum W) x,I,J⟩ (V.rank + W.rank)
      (cross ℤ s d) := P202.TransverseThomProduct.shuffleComponent_sumRelativeCycle
        ℤ A C _ _ s d (isCycle hs) (isCycle hd)
  have e := joint_exact V W O D x m.toLinearMap (V.sum W).rank
    (product V W O D a b) (convertSum V W O D S (lineIso V W O D S) c)
    (U V W) (B V W) hc
    I J (fun _ h => h) (fun _ h => h) _ (degree_sum I J (rankEq V W) _ hsd)
  apply m.injective
  refine (probe_convert V W O D S x (lineIso V W O D S) m c _).symm.trans ?_
  refine e.symm.trans ?_
  refine (product_eval V W O D x l k (rankEq V W) a.val.val b.val.val (cross ℤ s d)).trans ?_
  refine ev.trans ?_
  exact (congrArg₂ (· * ·)
    ((probe_eval V O x l.toLinearMap _ a.val.val s).trans
      (congrArg l (eval_thom V O x a ha hs)))
    ((probe_eval W D x k.toLinearMap _ b.val.val d).trans
      (congrArg k (eval_thom W D x b hb hd)))).trans (mult_tmul V W O D x l k _ _).symm

open private represents_unique from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem sum : sumType.{u} := by
  intro X _ V W O D S
  refine ⟨rawIso V W O D S,lineIso V W O D S,orderedIso V W O D S,?_⟩
  intro a b ha hb
  obtain ⟨c,hc⟩ := productRepresentative V W O D S (lineIso V W O D S) a b
  refine ⟨c,?_,hc⟩
  intro e he
  rw [normalized_iff]
  intro x
  let i := preferred V x
  let j := preferred W x
  let h := frameFundamental i j
  let z := assemble V W x h.choose
  have hz := assemble_rep V W x h.choose_spec.1
  have hg := send_gen (assemble V W x) h.choose_spec.2
  have hs := degree_rep (localPair ((V.sum W).E x) 0) (rankEq V W) (cross ℤ (chainIn i) (chainIn j)) z
    (by rw [show reindex _ (rankEq V W).symm z = crossValue V W x z from grade_eq V W x z]; exact hz)
  apply test_gen _ S x e (he x) c hs hg
  apply ((lineIso V W O D S).app ⟨x⟩).toLinearEquiv.injective
  have hv := product_value V W O D S x a b ha hb c hc _ _ _ _ (frameRep V x i) (frameRep W x j)
  obtain ⟨w,hw,_,hw'⟩ := orderedIso V W O D S x _ _ _ _ (frameRep V x i) (frameRep W x j)
  have eq := represents_unique ℤ hw hz rfl
  rw [← grade_eq,← grade_eq] at eq
  have eq' : w = z := (grade V W x).injective eq
  rw [eq'] at hw'
  exact hv.trans hw'.symm
end Normalization
end JointTopology.ThomSum
