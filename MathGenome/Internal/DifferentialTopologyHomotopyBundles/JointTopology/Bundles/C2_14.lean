import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDetCoordinates

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDetCoordinates
/-! Whitney formulas, TOP06 2.14.

The common splitting space is built after CW approximation. This keeps the
base arbitrary. Evaluation at one in the projective relation gives the
total class, and the next-to-leading coefficient gives the first class.

The determinant and the orientation line use the same atlas. On a splitting
space, the determinant has the product transition functions of the lines.
The last theorem takes the continuous coordinate comparison as its one
explicit premise.
-/

noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory Bundle P202Specs.CupProduct
namespace JointTopology.Characteristic
open ProjectiveFormula
universe w
variable {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
  (V W : VBundle K X)

/-- A continuous fiberwise decomposition into a finite family of line bundles. -/
def HasLines (U : VBundle K X) : Prop := ∃ L : Fin U.rank → VBundle K X, Nonempty (LineSplitting U L)

section Coordinates
open Bundles Bundles.Frames Bundles.FlagTower Module Set Topology
variable {V} (m : V.Metric) (p : C(Y,X)) (D : ∀ y, Line K (V.E (p y)))

private structure LocalVector (i : Y) where
  U : Set Y
  op : IsOpen U
  mem : i ∈ U
  v : ∀ y, V.E (p y)
  inside : ∀ y ∈ U, v y ∈ (D y).val
  nz : ∀ y ∈ U, v y ≠ 0
  cont : ContinuousOn (fun y => (⟨p y,v y⟩ : V.Total)) U

private lemma localVector_exists (h : Projection.Subbundle (V.pullback p) (fun y => (D y).val))
    (i : Y) : Nonempty (LocalVector p D i) := by
  obtain ⟨U,n,s,op,hi,c,a⟩ := h i
  have hn : n = 1 := by
    have e := finrank_span_eq_card (a i hi).1
    erw [(a i hi).2,(D i).property,Fintype.card_fin] at e
    exact e.symm
  subst n
  refine ⟨U,op,hi,s 0,?_,fun y hy => (a y hy).1.ne_zero 0,?_⟩
  · intro y hy
    have e : Submodule.span K (range (fun j => (s j y : V.E (p y)))) = (D y).val := (a y hy).2
    rw [← e]
    exact Submodule.subset_span ⟨0,rfl⟩
  · exact (Pullback.continuous_lift V.F V.E (p : Y → X)).comp_continuousOn (c 0)

variable (b : ∀ i, LocalVector p D i)
/-- Pair with a local generator. The changes of these functionals are scalar
ratios, even for Hermitian metrics, since the vector argument is second. -/
private def readLine (i y : Y) : V.E (p y) →ₗ[K] K where
  toFun := m.inner (p y) ((b i).v y)
  map_add' := m.add _ _
  map_smul' := m.smul _ _

private lemma read_ne (i y : Y) (hy : y ∈ (b i).U) :
    readLine m p D b i y ((b i).v y) ≠ 0 := by
  intro h
  have e := m.pos _ _ ((b i).nz y hy)
  change m.inner _ _ _ = 0 at h
  rw [h,map_zero] at e
  exact lt_irrefl _ e

private def ratio (i j y : Y) : K :=
  readLine m p D b j y ((b i).v y) / readLine m p D b i y ((b i).v y)

private lemma scale_read (i j y : Y) (hi : y ∈ (b i).U) (hj : y ∈ (b j).U)
    (v : V.E (p y)) :
    ratio m p D b i j y * readLine m p D b i y v = readLine m p D b j y v := by
  let u : (D y).val := ⟨(b i).v y,(b i).inside y hi⟩
  have hu : u ≠ 0 := fun e => (b i).nz y hi (congrArg Subtype.val e)
  let e := LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.toSpanSingleton K _ u)
    (smul_left_injective K hu) (by rw [Module.finrank_self,(D y).property])
  obtain ⟨c,hc⟩ := e.surjective ⟨_,(b j).inside y hj⟩
  have he : (b j).v y = c • (b i).v y := (congrArg Subtype.val hc).symm
  have H (w : V.E (p y)) :
      readLine m p D b j y w = star c * readLine m p D b i y w := by
    change m.inner _ _ _ = _ * m.inner _ _ _
    rw [he,← m.symm _ w,m.smul,star_mul, m.symm,mul_comm]
  rw [ratio,H,H, mul_div_cancel_right₀ _ (read_ne m p D b i y hi)]

private def coordinateCore : VectorBundleCore K Y K Y where
  baseSet i := (b i).U
  isOpen_baseSet i := (b i).op
  indexAt := id
  mem_baseSet_at i := (b i).mem
  coordChange i j y := ContinuousLinearMap.mul K K (ratio m p D b i j y)
  coordChange_self i y hi v := by
    change ratio m p D b i i y * v = v
    rw [ratio,div_self (read_ne m p D b i y hi),one_mul]
  coordChange_comp i j k y h v := by
    change ratio m p D b j k y * (ratio m p D b i j y * v) = ratio m p D b i k y * v
    rw [← mul_assoc]
    congr 1
    apply mul_right_cancel₀ (read_ne m p D b i y h.1.1)
    rw [mul_assoc,scale_read m p D b i j y h.1.1 h.1.2,scale_read m p D b j k y h.1.2 h.2,
      scale_read m p D b i k y h.1.1 h.2]
  continuousOn_coordChange i j := by
    have e : ContinuousOn (ratio m p D b i j) ((b i).U ∩ (b j).U) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have ci := ((b i).cont.mono (inter_subset_left (t := (b j).U))).domRestrict
      have cj := ((b j).cont.mono (inter_subset_right (s := (b i).U))).domRestrict
      exact (inner_cont V m (x := fun y : ↥((b i).U ∩ (b j).U) => p y.val)
        (v := fun y => (b j).v y.val) (w := fun y => (b i).v y.val) cj ci).div
        (inner_cont V m (x := fun y : ↥((b i).U ∩ (b j).U) => p y.val)
          (v := fun y => (b i).v y.val) (w := fun y => (b i).v y.val) ci ci)
        (fun y => read_ne m p D b i y.val y.property.1)
    exact (ContinuousLinearMap.mul K K).continuous.comp_continuousOn e

private def coordinateLine : VBundle K Y where
  F := K
  E := (coordinateCore m p D b).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup K)
  smulE := fun _ => inferInstanceAs (ContinuousSMul K K)

private lemma coordinate_cont :
    Continuous fun z : (V.pullback p).Total =>
      (⟨z.1,readLine m p D b z.1 z.1 z.2⟩ : (coordinateLine m p D b).Total) := by
  let f := fun z : (V.pullback p).Total =>
    (⟨z.1,readLine m p D b z.1 z.1 z.2⟩ : (coordinateLine m p D b).Total)
  let q := fun z : (V.pullback p).Total => z.1
  have cq : Continuous q := Pullback.continuous_proj V.F V.E (p : Y → X)
  apply continuous_iff_continuousAt.mpr
  intro a
  let i := a.1
  let U := q ⁻¹' (b i).U
  have op : IsOpen U := (b i).op.preimage cq
  have ha : a ∈ U := (b i).mem
  let e := (coordinateCore m p D b).localTriv i
  have he : f ⁻¹' e.source ∈ 𝓝 a := op.mem_nhds ha
  apply (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left he).mpr
  apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨a,ha⟩)
    (g := e ∘ f)).mp
  have h := inner_cont V m (x := fun z : U => p (q z.val))
    (v := fun z => (b i).v (q z.val)) (w := fun z => z.val.2)
    ((b i).cont.comp_continuous (cq.comp continuous_subtype_val) fun z => z.property)
    ((Pullback.continuous_lift V.F V.E (p : Y → X)).comp continuous_subtype_val)
  refine ((cq.comp continuous_subtype_val).prodMk h).congr ?_ |>.continuousAt
  intro z
  exact Prod.ext rfl (scale_read m p D b _ i _ (b _).mem z.property z.val.2).symm

/-- The local functionals separate vectors because the lines span each fiber. -/
lemma hasLines_of_split (h : FlagSplitting.Split m p) : HasLines (V.pullback p) := by
  obtain ⟨L,sub,_,full⟩ := h
  let D := fun (i : Fin V.rank) (y : Y) => L y i
  let a := fun (i : Fin V.rank) (y : Y) =>
    Classical.choice (localVector_exists p (D i) (sub i) y)
  let M := fun i => coordinateLine m p (D i) (a i)
  let c (y : Y) : V.E (p y) →ₗ[K] (Fin V.rank → K) :=
    LinearMap.pi (fun i => readLine m p (D i) (a i) y y)
  have inj (y : Y) : Function.Injective (c y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have le : initial (L y) V.rank ≤ perp m (p y) (Submodule.span K {v}) := by
      apply iSup_le
      intro i
      apply iSup_le
      intro _
      let u : (L y i).val := ⟨(a i y).v y,(a i y).inside y (a i y).mem⟩
      have hu : u ≠ 0 := fun e => (a i y).nz y (a i y).mem (congrArg Subtype.val e)
      let e := LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.toSpanSingleton K _ u)
        (smul_left_injective K hu) (by rw [Module.finrank_self,(L y i).property])
      intro w hw
      obtain ⟨r,hr⟩ := e.surjective ⟨w,hw⟩
      have he : w = r • (a i y).v y := (congrArg Subtype.val hr).symm
      rw [he]
      apply Submodule.smul_mem
      intro t ht
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp ht
      apply swap m
      rw [m.smul,show m.inner (p y) ((a i y).v y) v = 0 from congrFun hv i,mul_zero]
    rw [full] at le
    have z := le (show v ∈ (⊤ : Submodule K (V.E (p y))) from trivial) v
      (Submodule.subset_span (mem_singleton v))
    by_contra hn
    have pos := m.pos _ _ hn
    rw [z,map_zero] at pos
    exact lt_irrefl _ pos
  have dim (y : Y) : finrank K (V.E (p y)) = finrank K (Fin V.rank → K) := by
    rw [finrank_pi,Fintype.card_fin]
    exact (VectorBundle.continuousLinearEquivAt K V.F V.E (p y)).toLinearEquiv.finrank_eq
  exact ⟨M,⟨⟨fun _ => finrank_self K,fun y =>
    LinearEquiv.ofInjectiveOfFinrankEq (c y) (inj y) (dim y),
    fun i => coordinate_cont m p (D i) (a i)⟩⟩⟩
end Coordinates

variable {Z : Type w} [TopologicalSpace Z]
lemma hasLines_comp (p : C(Y,X)) (q : C(Z,Y))
    (h : HasLines ((V.pullback p).pullback q)) : HasLines (V.pullback (p.comp q)) := by
  obtain ⟨L,⟨l⟩⟩ := h
  let U := V.pullback (p.comp q)
  have cp : Continuous (fun z : U.Total => z.1) :=
    Pullback.continuous_proj V.F V.E (p.comp q : Z → X)
  have cl : Continuous (fun z : U.Total => (⟨q z.1,z.2⟩ : (V.pullback p).Total)) :=
    (inducing_pullbackTotalSpaceEmbedding V.F V.E (p : Y → X)).continuous_iff.mpr
      ((q.continuous.comp cp).prodMk (Pullback.continuous_lift V.F V.E (p.comp q : Z → X)))
  have ct : Continuous (fun z : U.Total => (⟨z.1,z.2⟩ : ((V.pullback p).pullback q).Total)) :=
    (inducing_pullbackTotalSpaceEmbedding (V.pullback p).F (V.pullback p).E
      (q : Z → Y)).continuous_iff.mpr (cp.prodMk cl)
  exact ⟨L,⟨⟨l.rank,l.coord,fun i => (l.continuous i).comp ct⟩⟩⟩

/-- Simultaneously split both bundles and compose the two injections on cohomology. -/
lemma commonLines (pair : FlagSplitting.Pair.{0,w} K K R)
    (p : C(Y,X)) (hp : FlagSplitting.Injects R p)
    (a : (V.pullback p).Metric) (b : (W.pullback p).Metric) :
    ∃ (T : Type w) (_ : TopologicalSpace T) (q : C(T,X)), FlagSplitting.Injects R q ∧
      HasLines (V.pullback q) ∧ HasLines (W.pullback q) := by
  obtain ⟨T,t,q,hq,hv,hw⟩ := pair Y _ _ a b
  refine ⟨T,t,p.comp q,?_,hasLines_comp V p q (hasLines_of_split a q hv),
    hasLines_comp W p q (hasLines_of_split b q hw)⟩
  intro k x y e
  apply hp k
  apply hq k
  change hPullback R (TopCat.ofHom q ≫ TopCat.ofHom p) k x =
    hPullback R (TopCat.ofHom q ≫ TopCat.ofHom p) k y at e
  simp only [hPullback,op_comp,Functor.map_comp] at e
  exact e

/-- Evaluation at the central element 1 works in the full graded ring. -/
private def atOne (A : Type*) [Ring A] : Polynomial A →+* A :=
  Polynomial.eval₂RingHom' (RingHom.id A) 1 (fun _ => Commute.one_right _)

private lemma atOne_X (A : Type*) [Ring A] : atOne A Polynomial.X = 1 :=
  Polynomial.eval₂_X (RingHom.id A) 1

private lemma atOne_C {A : Type*} [Ring A] (a : A) : atOne A (Polynomial.C a) = a :=
  Polynomial.eval₂_C (RingHom.id A) 1

/-- Sending the polynomial variable to one turns the projective relation
polynomial into the total class, including the unit in rank zero. -/
lemma total_split (L : Fin V.rank → VBundle K X) (h : SplitFormula V L μ std) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    total μ std V = ((List.finRange V.rank).map fun j =>
      1 + DirectSum.of (H R (TopCat.of X)) (d*1) (classes μ std (L j) 1)).prod := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  have e := congrArg (atOne (HStar R (TopCat.of X))) h
  simpa only [relation, map_add, map_sum, map_mul, map_pow, atOne_X, atOne_C,
    one_pow, mul_one, map_list_prod, List.map_map, Function.comp_def, total] using e

/-- Read the naturality law at the index corresponding to exponent j. -/
lemma coeff_pull (p : C(Y,X)) (h : Laws μ std V) (k : Laws μ std (V.pullback p)) :
    coeff μ std (V.pullback p) = fun j =>
      hPullback R (TopCat.ofHom p) _ (coeff μ std V j) := by
  funext j
  obtain ⟨_,_,atV,_,_,nat⟩ := h
  obtain ⟨_,_,atPull,_⟩ := k
  exact (atPull j).symm.trans ((nat p _).trans
    (congrArg (hPullback R (TopCat.ofHom p) _) (atV j)))

lemma total_pull (p : C(Y,X)) (h : Laws μ std V) (k : Laws μ std (V.pullback p)) :
    μ.pullback (TopCat.ofHom p) (total μ std V) = total μ std (V.pullback p) := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (TopCat.of Y)).gradedRing
  letI := (μ.ring (TopCat.of Y)).algebra
  unfold total
  rw [map_add,map_one,map_sum,coeff_pull μ std V p h k]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => μ.pullback_homogeneous _ _ _)

lemma pull_injective (p : C(Y,X)) (h : FlagSplitting.Injects R p) :
    Function.Injective (μ.pullback (TopCat.ofHom p)) := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (TopCat.of Y)).gradedRing
  letI := (μ.ring (TopCat.of Y)).algebra
  let f := fun i => (hPullback R (TopCat.ofHom p) i).toAddMonoidHom
  have e (a : HStar R (TopCat.of X)) :
      μ.pullback (TopCat.ofHom p) a = DirectSum.map f a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | of i x => rw [μ.pullback_homogeneous, DirectSum.map_of]; rfl
  intro a b eq
  rw [e,e] at eq
  exact (DirectSum.map_injective f).mpr h eq

private def factorClass (L : VBundle K X) : HStar R (TopCat.of X) :=
  letI := (μ.ring (TopCat.of X)).gradedRing
  1 + DirectSum.of (H R (TopCat.of X)) (d*1) (classes μ std L 1)

private lemma concat_prod {n m : ℕ} (L : Fin n ⊕ Fin m → VBundle K X) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    ((List.finRange (n+m)).map fun i => factorClass μ std (L (finSumFinEquiv.symm i))).prod =
    ((List.finRange n).map fun i => factorClass μ std (L (.inl i))).prod *
    ((List.finRange m).map fun i => factorClass μ std (L (.inr i))).prod := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  simp only [List.finRange, List.map_ofFn, Function.comp_def]
  rw [List.ofFn_add,List.prod_append]
  congr 3
  · funext i
    change factorClass μ std (L (finSumFinEquiv.symm (Fin.castAdd m i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
  · funext i
    rw [finSumFinEquiv_symm_apply_natAdd]

private lemma byCoordinates
    (split : ∀ (U : VBundle K X) (L : Fin U.rank → VBundle K X),
      LineSplitting U L → SplitFormula U L μ std)
    {n m : ℕ} (hr : V.rank = n + m) (L : Fin n ⊕ Fin m → VBundle K X)
    (r : ∀ i, (L i).rank = 1)
    (c : ∀ x, V.E x ≃ₗ[K] (∀ i, (L i).E x))
    (hc : ∀ i, Continuous fun z : V.Total => (⟨z.1,c z.1 z.2 i⟩ : (L i).Total)) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    total μ std V =
    ((List.finRange n).map fun i => factorClass μ std (L (.inl i))).prod *
    ((List.finRange m).map fun i => factorClass μ std (L (.inr i))).prod := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  rw [← concat_prod]
  let M := fun i : Fin (n+m) => L (finSumFinEquiv.symm i)
  have aux (k : ℕ) (e : V.rank = k) (N : Fin k → VBundle K X)
      (rn : ∀ i, (N i).rank = 1)
      (a : ∀ x, V.E x ≃ₗ[K] (∀ i, (N i).E x))
      (ca : ∀ i, Continuous fun z : V.Total => (⟨z.1,a z.1 z.2 i⟩ : (N i).Total)) :
      total μ std V = ((List.finRange k).map fun i => factorClass μ std (N i)).prod := by
    subst k
    exact total_split μ std V N (split V N ⟨rn,a,ca⟩)
  exact aux _ hr M (fun _ => r _) (fun x => (c x).trans
    (LinearEquiv.piCongrLeft' K (fun i => (L i).E x) finSumFinEquiv)) (fun _ => hc _)

lemma split_sum_pull (p : C(Y,X))
    (split : ∀ (U : VBundle K Y) (L : Fin U.rank → VBundle K Y),
      LineSplitting U L → SplitFormula U L μ std)
    (hv : HasLines (V.pullback p)) (hw : HasLines (W.pullback p)) :
    letI := (μ.ring (TopCat.of Y)).gradedRing
    total μ std ((V.sum W).pullback p) =
      total μ std (V.pullback p) * total μ std (W.pullback p) := by
  letI := (μ.ring (TopCat.of Y)).gradedRing
  obtain ⟨A,⟨a⟩⟩ := hv
  obtain ⟨B,⟨b⟩⟩ := hw
  let L : Fin V.rank ⊕ Fin W.rank → VBundle K Y := Sum.elim A B
  let U := (V.sum W).pullback p
  let c (x : Y) : U.E x ≃ₗ[K] (∀ i, (L i).E x) :=
    ((a.coord x).prodCongr (b.coord x)).trans
      (LinearEquiv.sumPiEquivProdPi K _ _ (fun i => (L i).E x)).symm
  rw [total_split μ std _ A (split _ A a),total_split μ std _ B (split _ B b)]
  refine byCoordinates μ std U split (n := V.rank) (m := W.rank)
    (Module.finrank_prod) L (Sum.rec a.rank b.rank) c ?_
  have cp := Pullback.continuous_proj (V.sum W).F (V.sum W).E (p : Y → X)
  have cl := (FiberBundle.Prod.isInducing_diag V.F V.E W.F W.E).continuous.comp
    (Pullback.continuous_lift (V.sum W).F (V.sum W).E (p : Y → X))
  rintro (i|i)
  · have h : Continuous (fun z : U.Total => (⟨z.1,z.2.1⟩ : (V.pullback p).Total)) :=
      (inducing_pullbackTotalSpaceEmbedding V.F V.E (p : Y → X)).continuous_iff.mpr
        (cp.prodMk cl.fst)
    exact (a.continuous i).comp h
  · have h : Continuous (fun z : U.Total => (⟨z.1,z.2.2⟩ : (W.pullback p).Total)) :=
      (inducing_pullbackTotalSpaceEmbedding W.F W.E (p : Y → X)).continuous_iff.mpr
        (cp.prodMk cl.snd)
    exact (b.continuous i).comp h

lemma whitney_descent
    (cl : ∀ {B : Type w} [TopologicalSpace B] (D : VBundle K B), Laws μ std D)
    (split : ∀ (U : VBundle K Y) (L : Fin U.rank → VBundle K Y),
      LineSplitting U L → SplitFormula U L μ std)
    (p : C(Y,X)) (hp : FlagSplitting.Injects R p)
    (hv : HasLines (V.pullback p)) (hw : HasLines (W.pullback p)) : Whitney μ std V W := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (TopCat.of Y)).gradedRing
  letI := (μ.ring (TopCat.of Y)).algebra
  apply pull_injective μ p hp
  have nat (U : VBundle K X) := total_pull μ std U p (cl U) (cl _)
  rw [map_mul,nat,nat,nat]
  exact split_sum_pull μ std V W p split hv hw

section Determinant
open BOrientationSpec BOrientation LinearSignSpec
variable (D : VBundle ℝ X)
private def detChange (i j : Chart D) (x : X) : ℝ :=
  (LinearEquiv.det (matrix D i j x).toLinearEquiv).val

private lemma detChange_comp (i j k : Chart D) (x : X)
    (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) (hk : x ∈ k.val.baseSet) :
    detChange D j k x * detChange D i j x = detChange D i k x := by
  have e : (matrix D i j x).trans (matrix D j k x) = matrix D i k x := by
    rw [matrix_eq D i j ⟨hi,hj⟩,matrix_eq D j k ⟨hj,hk⟩,matrix_eq D i k ⟨hi,hk⟩]
    ext v
    simp
  unfold detChange
  rw [← e,ContinuousLinearEquiv.trans_toLinearEquiv, LinearEquiv.det_trans]
  simp [mul_comm]

private lemma detChange_self (i : Chart D) (x : X) (hi : x ∈ i.val.baseSet) :
    detChange D i i x = 1 := by
  have h := detChange_comp D i i i x hi hi hi
  exact mul_right_cancel₀ (show detChange D i i x ≠ 0 from Units.ne_zero _)
    (h.trans (one_mul _).symm)

private def detCore : LineCore D where
  baseSet i := i.val.baseSet
  isOpen_baseSet i := i.val.open_baseSet
  indexAt := center D
  mem_baseSet_at := mem D
  coordChange i j x := ContinuousLinearMap.mul ℝ ℝ (detChange D i j x)
  coordChange_self i x h v := by
    change detChange D i i x * v = v
    rw [detChange_self D i x h,one_mul]
  coordChange_comp i j k x h v := by
    change detChange D j k x * (detChange D i j x * v) = detChange D i k x * v
    rw [← mul_assoc,detChange_comp D i j k x h.1.1 h.1.2 h.2]
  continuousOn_coordChange i j := by
    have h : ContinuousOn (detChange D i j) (i.val.baseSet ∩ j.val.baseSet) := by
      unfold detChange
      simp only [LinearEquiv.coe_det]
      exact ContinuousLinearMap.continuous_det.comp_continuousOn (matrix_cont D i j)
    exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp_continuousOn h

private def signChange (i j : Chart D) (x : X) : ℝ := sign (matrix D i j x)

private lemma signChange_comp (i j k : Chart D) (x : X)
    (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) (hk : x ∈ k.val.baseSet) :
    signChange D j k x * signChange D i j x = signChange D i k x := by
  have e : change D j k x (change D i j x 1) = change D i k x 1 :=
    (BOrientation.core D).coordChange_comp i j k x ⟨⟨hi,hj⟩,hk⟩ 1
  rw [change_eq D j k ⟨hj,hk⟩,change_eq D i j ⟨hi,hj⟩,change_eq D i k ⟨hi,hk⟩,
    one_mul,one_mul] at e
  unfold signChange
  rw [mul_comm,matrix_eq D i j ⟨hi,hj⟩,matrix_eq D j k ⟨hj,hk⟩,matrix_eq D i k ⟨hi,hk⟩,
    ← Int.cast_mul,e]

/-- Extend the action on the two integral orientation generators to a
real line. The equality with the transition sign follows from the change
of local homology bases in `BOrientation.change_eq`. -/
private def orientationCore : LineCore D where
  baseSet i := i.val.baseSet
  isOpen_baseSet i := i.val.open_baseSet
  indexAt := center D
  mem_baseSet_at := mem D
  coordChange i j x := ContinuousLinearMap.mul ℝ ℝ (signChange D i j x)
  coordChange_self i x h v := by
    change signChange D i i x * v = v
    have e : 0 < detChange D i i x := by rw [detChange_self D i x h]; exact one_pos
    unfold detChange at e
    simp only [signChange,sign,ite_eq_left e,Int.cast_one,one_mul]
  coordChange_comp i j k x h v := by
    change signChange D j k x * (signChange D i j x * v) = signChange D i k x * v
    rw [← mul_assoc,signChange_comp D i j k x h.1.1 h.1.2 h.2]
  continuousOn_coordChange i j := by
    have h : ContinuousOn (signChange D i j) (i.val.baseSet ∩ j.val.baseSet) :=
      (continuous_of_discreteTopology (f := fun z : ℤ => (z : ℝ))).comp_continuousOn
        (sign_cont _ (matrix_cont D i j))
    exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp_continuousOn h

lemma detAndOrientation_exists : ∃ A S, DetAndOrientation D A S ∧ A.indexAt = S.indexAt := by
  refine ⟨detCore D,orientationCore D,⟨fun _ => ⟨rfl,rfl⟩,?_⟩,rfl⟩
  intro i j x h
  change (∀ t, detChange D i j x * t = _) ∧ (∀ t, signChange D i j x * t = _) ∧
    (D.rank = 0 → ∀ t, signChange D i j x * t = t)
  unfold detChange signChange
  rw [matrix_eq D i j h]
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro hr t
  have hs : ∀ n, n = 0 → ∀ g : DiskSpec.E n ≃L[ℝ] DiskSpec.E n, sign g = 1 := by
    rintro _ rfl g
    have e : g.toLinearEquiv = LinearEquiv.refl ℝ _ := by
      ext v i
      exact Fin.elim0 i
    simp [sign,e]
  rw [hs _ hr,Int.cast_one,one_mul]
end Determinant

section Assembly
open JointTopology.Homotopy P202.Cellular Bundles

private lemma metricCW [CWStructure X] : Nonempty V.Metric := by
  letI : T2Space X := CWStructure.hausdorff
  letI := CWParacompact.base X
  let chart (x : X) := trivializationAt V.F V.E x
  exact exists_bundleMetric V ⟨X, fun x => (chart x).baseSet,
    paracompactNumerable _ (fun x => (chart x).open_baseSet)
      (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
    fun x => ⟨chart x,inferInstance,rfl⟩⟩

/-- Pass through compact generation before applying CW approximation.
A weak equivalence is detected here on each homogeneous summand. -/
private lemma detectingCW (R : Type) [CommRing R] (X : Type w) [TopologicalSpace X] :
    ∃ (B : Type w) (_ : TopologicalSpace B) (_ : CWStructure B)
      (p : C(B,X)), FlagSplitting.Injects R p := by
  obtain ⟨hc,hw⟩ := HCGMaps.weak X
  obtain ⟨_,_,_,_,_,_,B,t,s,_,p,_,_,_,hp⟩ := C2_2.absolute (HCG.K X) 1 (.inl rfl)
  let f : C(HCG.K X,X) := ⟨_,hc⟩
  obtain ⟨A,hA⟩ := Comparison.cohomology (f.comp p) ((HWeakLaws.twoOfThree p f).1 hp hw) R
  refine ⟨B,t,s,f.comp p,?_⟩
  intro n a b eq
  apply DirectSum.of_injective (β := H R (TopCat.of X)) n
  apply hA.1
  rw [A.pullback_homogeneous,A.pullback_homogeneous,eq]

private lemma assembly
    (cl : ∀ {B : Type w} [TopologicalSpace B] (D : VBundle K B), Laws μ std D)
    (split : ∀ {B : Type w} [TopologicalSpace B] (U : VBundle K B) (L : Fin U.rank → VBundle K B),
      LineSplitting U L → SplitFormula U L μ std)
    (pair : FlagSplitting.Pair.{0,w} K K R) : Whitney μ std V W := by
  obtain ⟨B,t,s,p,hp⟩ := detectingCW R X
  obtain ⟨a⟩ := metricCW (V.pullback p)
  obtain ⟨b⟩ := metricCW (W.pullback p)
  obtain ⟨T,u,q,hq,hv,hw⟩ := commonLines V W pair p hp a b
  exact whitney_descent μ std V W cl split q hq hv hw

/-- The mod-two total Stiefel–Whitney class is multiplicative under direct sum. -/
theorem whitneyReal_conditional : whitneyRealType.{w} := by
  intro ν B _ U T
  exact assembly ν (d := 1) (fun z => z 0) U T (Characteristic.real ν)
    (splitReal ν) FlagSplitting.real.2

/-- The integral total Chern class is multiplicative under direct sum. -/
theorem whitneyComplex_conditional : whitneyComplexType.{w} := by
  intro ν B _ U T
  exact assembly ν (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) U T
    (Characteristic.complex ν) (splitComplex ν) (FlagSplitting.complex ℤ).2

end Assembly

section First
open Polynomial
private lemma first_factor {A : Type*} [Ring A] {I : Type*} (f : I → A) (s : List I) :
    let p := (s.map fun i => Polynomial.X + Polynomial.C (f i)).prod
    p.Monic ∧ p.nextCoeff = (s.map f).sum ∧ (Nontrivial A → p.natDegree = s.length) := by
  induction s with
  | nil => simp [nextCoeff]
  | cons i s ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons]
    refine ⟨(monic_X_add_C _).mul ih.1,?_,?_⟩
    · rw [(monic_X_add_C _).nextCoeff_mul ih.1,nextCoeff_X_add_C,ih.2.1]
    · intro h
      rw [(monic_X_add_C _).natDegree_mul ih.1,natDegree_X_add_C,ih.2.2 h,add_comm]

private lemma relation_coefficient {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A)
    (i : Fin n) : (relation n a).coeff i.val = a i := by
  rw [relation,coeff_add,coeff_X_pow,ite_eq_right i.isLt.ne,zero_add,finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [coeff_C_mul_X_pow,ite_eq_right (fun e => h (Fin.ext e.symm))]
  · simp

/-- The next-to-leading coefficient of the product is the sum of the
first classes. The cases of the zero ring and of an empty list are separate. -/
lemma first_split (L : Fin V.rank → VBundle K X) (h : SplitFormula V L μ std) :
    classes μ std V 1 = ∑ j, classes μ std (L j) 1 := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  apply DirectSum.of_injective (β := H R (TopCat.of X)) (d*1)
  rcases subsingleton_or_nontrivial (HStar R (TopCat.of X)) with hs | hn
  · exact Subsingleton.elim _ _
  by_cases hr : 1 ≤ V.rank
  · let i : Fin V.rank := ⟨V.rank-1,by omega⟩
    let f := fun j => DirectSum.of (H R (TopCat.of X)) (d*1) (classes μ std (L j) 1)
    have a := first_factor f (List.finRange V.rank)
    have deg : (relation V.rank (liftCoeff V (Characteristic.coeff μ std V))).natDegree = V.rank := by
      rw [h]
      exact (a.2.2 hn).trans List.length_finRange
    have eq := a.2.1
    unfold SplitFormula at h
    change _ = ((List.finRange V.rank).map fun j => Polynomial.X + C (f j)).prod at h
    rw [← h,nextCoeff,deg,ite_eq_right (by omega),relation_coefficient _ i] at eq
    simp only [List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_def] at eq
    rw [map_sum,← show liftCoeff V (Characteristic.coeff μ std V) i = ∑ j, f j from eq]
    simp only [classes,one_ne_zero,↓reduceDIte,hr,liftCoeff,i]
    have trans (n k : ℕ) (e : n = k) (x : H R (TopCat.of X) n) :
        DirectSum.of (H R (TopCat.of X)) k (e ▸ x) = DirectSum.of _ n x := by cases e; rfl
    exact trans _ _ _ _
  · have hz : V.rank = 0 := by omega
    haveI : IsEmpty (Fin V.rank) := hz.symm ▸ (inferInstance : IsEmpty (Fin 0))
    simp [classes,hr]
end First

section Norm
open BOrientationSpec BOrientation LinearSignSpec Topology Filter Set
variable (D : VBundle ℝ X) (A S : LineCore D) (p : C(Y,X))
  (m : ((lineOfCore D A).pullback p).Metric)

private def len (y : Y) (v : ℝ) : ℝ := Real.sqrt (m.inner y v v)
private lemma len_pos (y : Y) : 0 < len D A p m y 1 :=
  Real.sqrt_pos.mpr (m.pos y (1 : ℝ) (show (1 : ℝ) ≠ 0 from one_ne_zero))

private lemma len_mul (y : Y) (v : ℝ) : len D A p m y v = |v| * len D A p m y 1 := by
  have h : m.inner y v v = v ^ 2 * m.inner y (1 : ℝ) (1 : ℝ) := by
    have hs : (v • (1 : ℝ)) = v := mul_one _
    have he : m.inner y (v • (1 : ℝ)) (v • (1 : ℝ)) =
        v * (v * m.inner y (1 : ℝ) (1 : ℝ)) := by
      rw [m.smul,← m.symm,m.smul,star_trivial]
    rw [hs] at he
    rw [he,sq,mul_assoc]
  rw [len,h,Real.sqrt_mul (sq_nonneg v),Real.sqrt_sq_eq_abs]
  rfl

private def normalize (y : Y) : ℝ ≃ₗ[ℝ] ℝ :=
  Units.mulLeftLinearEquiv ℝ ℝ (Units.mk0 _ (len_pos D A p m y).ne')

/-- In each determinant frame multiply the coordinate by the frame length.
On overlaps the magnitude cancels, leaving the sign representation. -/
private lemma normChart (h : DetAndOrientation D A S) (e : A.indexAt = S.indexAt)
    (j : Chart D) (y : Y) (hy : p y ∈ j.val.baseSet) (v : ℝ) :
    S.coordChange (S.indexAt (p y)) j (p y) (normalize D A p m y v) =
      len D A p m y (A.coordChange j (A.indexAt (p y)) (p y) 1) *
      A.coordChange (A.indexAt (p y)) j (p y) v := by
  let i := A.indexAt (p y)
  have hi : p y ∈ i.val.baseSet := (h.1 i).1 ▸ A.mem_baseSet_at (p y)
  have a := h.2 i j (p y) ⟨hi,hy⟩
  let g := (frame D i (p y) hi).trans (frame D j (p y) hy).symm
  let r := (LinearEquiv.det g.toLinearEquiv).val
  let t := A.coordChange j i (p y) 1
  have id : r * t = 1 := by
    rw [show r * t = A.coordChange i j (p y) t from (a.1 _).symm]
    exact (A.coordChange_comp j i j _ ⟨⟨(h.1 j).1.symm ▸ hy,A.mem_baseSet_at _⟩,
      (h.1 j).1.symm ▸ hy⟩ 1).trans (A.coordChange_self _ _ ((h.1 j).1.symm ▸ hy) _)
  have nz : r ≠ 0 := Units.ne_zero _
  have ht : |t| * r = (sign g : ℝ) := by
    unfold sign
    change |t| * r = Int.cast (R := ℝ) (if 0 < r then (1 : ℤ) else -1)
    rcases lt_or_gt_of_ne nz with hr|hr
    · have hn : t < 0 := neg_of_mul_pos_right (id.symm ▸ one_pos) hr.le
      rw [ite_eq_right (not_lt_of_ge hr.le),abs_of_neg hn,neg_mul,mul_comm,id]
      simp
    · have hp : 0 < t := pos_of_mul_pos_right (id.symm ▸ one_pos) hr.le
      rw [ite_eq_left hr,abs_of_pos hp,mul_comm,id,Int.cast_one]
  rw [← e,a.2.1,a.1,len_mul]
  change (sign g : ℝ) * (len D A p m y 1 * v) = (|t| * _) * (r * v)
  rw [← ht]
  ac_rfl

private lemma normCont (h : DetAndOrientation D A S) (e : A.indexAt = S.indexAt) :
    Continuous fun z : ((lineOfCore D A).pullback p).Total =>
      (⟨z.1, normalize D A p m z.1 z.2⟩ : ((lineOfCore D S).pullback p).Total) := by
  let U := (lineOfCore D A).pullback p
  let q := fun z : U.Total => z.1
  have cq : Continuous q := Pullback.continuous_proj ℝ A.Fiber (p : Y → X)
  have cp := p.continuous.comp cq
  apply (inducing_pullbackTotalSpaceEmbedding ℝ S.Fiber (p : Y → X)).continuous_iff.mpr
  refine cq.prodMk ?_
  let f := fun z : U.Total => (⟨p z.1,normalize D A p m z.1 z.2⟩ : (lineOfCore D S).Total)
  change Continuous f
  apply continuous_iff_continuousAt.mpr
  intro z
  let j := A.indexAt (p z.1)
  let a := A.localTriv j
  let s := S.localTriv j
  have ha : p z.1 ∈ A.baseSet j := A.mem_baseSet_at _
  have hs : p z.1 ∈ S.baseSet j := by rw [(h.1 j).2,← (h.1 j).1]; exact ha
  have hs' : f ⁻¹' s.source ∈ 𝓝 z := cp.continuousAt ((S.isOpen_baseSet j).mem_nhds hs)
  apply (s.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hs').mpr
  let v := fun u : U.Total => A.coordChange j (A.indexAt (p u.1)) (p u.1) 1
  have cv : ContinuousAt (fun u : U.Total => (⟨u.1,v u⟩ : U.Total)) z := by
    apply (inducing_pullbackTotalSpaceEmbedding ℝ A.Fiber (p : Y → X)).continuousAt_iff.mpr
    refine cq.continuousAt.prodMk_nhds ?_
    exact (a.toOpenPartialHomeomorph.continuousAt_symm
      (show (p z.1,(1 : ℝ)) ∈ a.target from (A.mem_localTriv_target j _).mpr ha)).comp
      (f := fun u : U.Total => (p u.1,(1 : ℝ))) (cp.continuousAt.prodMk_nhds continuousAt_const)
  have lenCont : ContinuousAt (fun u : U.Total => len D A p m u.1 (v u)) z := by
    have diag : ContinuousAt (fun u : U.Total => (⟨u.1,v u,v u⟩ : (U.sum U).Total)) z :=
      (FiberBundle.Prod.isInducing_diag U.F U.E U.F U.E).continuousAt_iff.mpr (cv.prodMk_nhds cv)
    exact (m.continuous.continuousAt.comp diag).sqrt
  let l : U.Total → (lineOfCore D A).Total := fun u => ⟨p u.1,u.2⟩
  have cl : Continuous l := Pullback.continuous_lift ℝ A.Fiber (p : Y → X)
  have ca : ContinuousAt (a ∘ l) z :=
    (a.continuousOn.continuousAt (a.open_source.mem_nhds (show l z ∈ a.source from ha))).comp
      cl.continuousAt
  apply (cp.continuousAt.prodMk (lenCont.mul ca.snd)).congr
  filter_upwards [cp.continuousAt ((A.isOpen_baseSet j).mem_nhds ha)] with u hu
  exact Prod.ext rfl (normChart D A S p m h e j u.1 (by rw [← (h.1 j).1]; exact hu) u.2).symm

private lemma rankLine (D : VBundle ℝ X) (A : LineCore D) :
    (lineOfCore D A).rank = 1 := Module.finrank_self ℝ

end Norm

open Bundles

lemma sw_pull_one (D : VBundle ℝ X) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    (p : C(Y,X)) :
    sw ν (D.pullback p) 1 = hPullback (ZMod 2) (TopCat.ofHom p) (1*1) (sw ν D 1) :=
  (Characteristic.real ν D).2.2.2.2.2 p 1

/-- A continuous fiberwise linear equivalence between lines is a one-term splitting. -/
lemma line_eq_one (D : VBundle ℝ X) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    (A : VBundle ℝ X) (hd : D.rank = 1) (ha : A.rank = 1)
    (c : ∀ x, D.E x ≃ₗ[ℝ] A.E x)
    (hc : Continuous fun z : D.Total => (⟨z.1,c z.1 z.2⟩ : A.Total)) :
    sw ν D 1 = sw ν A 1 := by
  letI : Unique (Fin D.rank) := hd.symm ▸ (inferInstance : Unique (Fin 1))
  have h : LineSplitting D (fun _ => A) :=
    ⟨fun _ => ha,fun y => (c y).trans
      (LinearEquiv.piUnique ℝ (fun _ : Fin D.rank => A.E y)).symm,fun _ => hc⟩
  have eq := first_split ν (d := 1) (fun z => z 0) _ _ (splitReal ν _ _ h)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hd,one_smul] using eq

/-- Normalize lengths on a CW approximation, where a metric exists even
if the original determinant line has no specified metric. -/
lemma det_orientation_first (D : VBundle ℝ X)
    (A S : LineCore D) (h : DetAndOrientation D A S) (e : A.indexAt = S.indexAt)
    (ν : NaturalCohomologyRing.{0,w} (ZMod 2)) :
    sw ν (lineOfCore D A) 1 = sw ν (lineOfCore D S) 1 := by
  obtain ⟨B,t,s,p,hp⟩ := detectingCW (ZMod 2) X
  obtain ⟨m⟩ := metricCW ((lineOfCore D A).pullback p)
  apply hp (1*1)
  rw [← sw_pull_one,← sw_pull_one]
  exact line_eq_one ((lineOfCore D A).pullback p) ν ((lineOfCore D S).pullback p)
    (rankLine D A) (rankLine D S)
    (normalize D A p m) (normCont D A S p m h e)

section ComparisonWithDeterminant
variable (D : VBundle ℝ X) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))

open Topology
lemma rank_zero_det (hz : D.rank = 0) (A S : LineCore D)
    (h : DetAndOrientation D A S) (e : A.indexAt = S.indexAt) :
    sw ν D 1 = sw ν (lineOfCore D A) 1 ∧ sw ν D 1 = sw ν (lineOfCore D S) 1 := by
  let M := VBundle.scalar ℝ PUnit.{w+1}
  let p : C(X,PUnit.{w+1}) := ContinuousMap.const _ PUnit.unit
  have z : sw ν (M.pullback p) 1 = 0 := by
    rw [sw_pull_one]
    exact BLerayLocal.const_positive (U := TopCat.of PUnit.{w+1}) PUnit.unit
      (TopCat.of X) 0 (sw ν M 1)
  have ct : Continuous fun v : (M.pullback p).Total =>
      (⟨v.1,v.2⟩ : (lineOfCore D S).Total) := by
    let f := fun v : (M.pullback p).Total => (⟨v.1,v.2⟩ : (lineOfCore D S).Total)
    have cp := Pullback.continuous_proj M.F M.E (p : X → PUnit.{w+1})
    have cv : Continuous fun v : (M.pullback p).Total => (v.2 : ℝ) :=
      ((Bundle.Trivial.isInducing_toProd PUnit.{w+1} ℝ).continuous.comp
        (Pullback.continuous_lift M.F M.E (p : X → PUnit.{w+1}))).snd
    apply continuous_iff_continuousAt.mpr
    intro v
    let j := S.indexAt v.1
    let t := S.localTriv j
    have ht : f ⁻¹' t.source ∈ 𝓝 v :=
      cp.continuousAt ((S.isOpen_baseSet j).mem_nhds (S.mem_baseSet_at _))
    apply (t.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ht).mpr
    apply (cp.prodMk cv).continuousAt.congr
    filter_upwards [ht] with u hu
    have hi : u.1 ∈ (S.indexAt u.1).val.baseSet :=
      (h.1 _).2 ▸ S.mem_baseSet_at u.1
    have hj : u.1 ∈ j.val.baseSet := (h.1 j).2 ▸ (show u.1 ∈ S.baseSet j from hu)
    exact Prod.ext rfl ((h.2 _ j u.1 ⟨hi,hj⟩).2.2 hz u.2).symm
  have r := line_eq_one (M.pullback p) ν (lineOfCore D S)
    (Module.finrank_self ℝ) (Module.finrank_self ℝ) (fun _ => LinearEquiv.refl ℝ ℝ) ct
  have dz : sw ν D 1 = 0 := by simp [sw,classes,hz]
  rw [det_orientation_first D A S h e ν,← r,z,dz]
  exact ⟨rfl,rfl⟩

open BOrientationSpec

private lemma det_one {n : ℕ} (hn : n = 1) (b : DiskSpec.E n ≃L[ℝ] ℝ)
    (g : DiskSpec.E n ≃L[ℝ] DiskSpec.E n) (x : DiskSpec.E n) :
    (LinearEquiv.det g.toLinearEquiv).val * b x = b (g x) := by
  let c := b (g (b.symm 1))
  have e : g.toLinearEquiv.toLinearMap = c • (1 : Module.End ℝ (DiskSpec.E n)) := by
    apply LinearMap.ext
    intro v
    change g v = c • v
    have h : v = b v • b.symm 1 := by apply b.injective; simp
    apply b.injective
    rw [h,map_smul,map_smul,map_smul,map_smul,b.apply_symm_apply]
    simp [smul_eq_mul,c,mul_comm]
  rw [LinearEquiv.coe_det,e,LinearMap.det_smul,map_one,mul_one]
  have dim : Module.finrank ℝ (DiskSpec.E n) = 1 := by simp [DiskSpec.E,hn]
  rw [dim,pow_one]
  have f := LinearMap.congr_fun e x
  change g x = c • x at f
  rw [f,map_smul,smul_eq_mul]

lemma rank_one_det (hz : D.rank = 1) (A S : LineCore D)
    (h : DetAndOrientation D A S) (e : A.indexAt = S.indexAt) :
    sw ν D 1 = sw ν (lineOfCore D A) 1 ∧ sw ν D 1 = sw ν (lineOfCore D S) 1 := by
  have iso (n : ℕ) (h : n = 1) : Nonempty (DiskSpec.E n ≃L[ℝ] ℝ) := by
    subst n
    exact ⟨(LinearEquiv.ofFinrankEq (R := ℝ) (DiskSpec.E 1) ℝ (by simp [DiskSpec.E])).toContinuousLinearEquiv⟩
  obtain ⟨b⟩ := iso D.rank hz
  have hi (x : X) : x ∈ (A.indexAt x).val.baseSet := (h.1 _).1 ▸ A.mem_baseSet_at x
  let c (x : X) := ((frame D (A.indexAt x) x (hi x)).symm.trans b).toLinearEquiv
  rw [← det_orientation_first D A S h e ν]
  apply and_self_iff.mpr
  apply line_eq_one D ν (lineOfCore D A) hz (Module.finrank_self ℝ) c
  let f := fun z : D.Total => (⟨z.1,c z.1 z.2⟩ : (lineOfCore D A).Total)
  apply continuous_iff_continuousAt.mpr
  intro z
  let j := A.indexAt z.1
  let a := A.localTriv j
  have cp : Continuous (fun z : D.Total => z.1) := FiberBundle.continuous_proj D.F D.E
  have he : f ⁻¹' a.source ∈ 𝓝 z := cp.continuousAt
    ((A.isOpen_baseSet j).mem_nhds (A.mem_baseSet_at _))
  apply (a.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left he).mpr
  have cj := j.val.continuousOn.continuousAt
    (j.val.open_source.mem_nhds (j.val.mem_source.mpr (hi z.1)))
  apply (cp.continuousAt.prodMk
    (b.continuous.continuousAt.comp ((model D).symm.continuous.continuousAt.comp cj.snd))).congr
  filter_upwards [he] with u hu
  have hj : u.1 ∈ j.val.baseSet := (h.1 j).1 ▸ (show u.1 ∈ A.baseSet j from hu)
  refine Prod.ext rfl ?_
  change b ((frame D j u.1 hj).symm u.2) = A.coordChange (A.indexAt u.1) j u.1
    (b ((frame D (A.indexAt u.1) u.1 (hi u.1)).symm u.2))
  rw [(h.2 _ _ u.1 ⟨hi u.1,hj⟩).1,det_one hz b,ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply]

lemma detecting_lines :
    ∃ (B : Type w) (_ : TopologicalSpace B) (p : C(B,X)), FlagSplitting.Injects (ZMod 2) p ∧
      HasLines (D.pullback p) := by
  obtain ⟨B,t,s,p,hp⟩ := detectingCW (ZMod 2) X
  obtain ⟨m⟩ := metricCW (D.pullback p)
  obtain ⟨T,u,q,hq,hv,_⟩ := commonLines D D FlagSplitting.real.2 p hp m m
  exact ⟨T,u,q,hq,hv⟩

/-- On a detecting split base the remaining comparison is the additivity
of the first line class for the determinant of a direct sum of lines. -/
lemma determinant_on_lines (A S : LineCore D) (h : DetAndOrientation D A S)
    (e : A.indexAt = S.indexAt) {B : Type w} [TopologicalSpace B] (p : C(B,X))
    (hp : FlagSplitting.Injects (ZMod 2) p)
    (L : Fin (D.pullback p).rank → VBundle ℝ B) (l : LineSplitting (D.pullback p) L) :
    (sw ν D 1 = sw ν (lineOfCore D A) 1 ∧ sw ν D 1 = sw ν (lineOfCore D S) 1) ↔
      sw ν ((lineOfCore D A).pullback p) 1 = ∑ j, sw ν (L j) 1 := by
  rw [← det_orientation_first D A S h e ν,and_self_iff]
  have eq : sw ν (D.pullback p) 1 = ∑ j, sw ν (L j) 1 :=
    first_split ν (d := 1) (fun z => z 0) _ _ (splitReal ν _ _ l)
  rw [← eq,sw_pull_one,sw_pull_one,(hp (1*1)).eq_iff,eq_comm]

lemma determinant_low_rank (hr : D.rank ≤ 1) :
    ∃ A S, DetAndOrientation D A S ∧
      ∀ μ : NaturalCohomologyRing.{0,w} (ZMod 2),
        sw μ D 1 = sw μ (lineOfCore D A) 1 ∧ sw μ D 1 = sw μ (lineOfCore D S) 1 := by
  obtain ⟨A,S,h,e⟩ := detAndOrientation_exists D
  refine ⟨A,S,h,fun μ => ?_⟩
  rcases Nat.eq_zero_or_pos D.rank with hz|hp
  · exact rank_zero_det D μ hz A S h e
  · exact rank_one_det D μ (by omega) A S h e
end ComparisonWithDeterminant
end JointTopology.Characteristic

namespace JointTopology.Characteristic
open ProjectiveFormula
universe w
namespace Axis
open P202Specs.SingularChains P202Specs.CohomologyPairs P202.CupProduct
open Opposite
open scoped Simplicial
variable {X Y : TopCat.{w}} {n : ℕ} {R : Type} [CommRing R]
abbrev XY (X Y : TopCat.{w}) := TopCat.of (X × Y)
def pair (a : Simplex X n) (b : Simplex Y n) : Simplex (XY X Y) n :=
  (simplexEquiv _ n).symm ((simplexEquiv X n a).prodMk (simplexEquiv Y n b))
lemma face_pair (i : Fin (n+2)) (a : Simplex X (n+1)) (b : Simplex Y (n+1)) :
    face i (pair a b) = pair (face i a) (face i b) := by
  apply (simplexEquiv _ _).injective
  simp only [P202.SingularChains.simplexEquiv_face,pair,Equiv.apply_symm_apply]
  rfl

abbrev dg (i : Fin (n+1)) (a : Simplex X n) : Simplex X (n+1) := (TopCat.toSSet.obj X).σ i a

lemma sides (a : Simplex X 1) :
    face 0 (dg 0 a) = a ∧ face 1 (dg 0 a) = a ∧ face 2 (dg 0 a) = dg 0 (face 1 a) ∧
    face 0 (dg 1 a) = dg 0 (face 0 a) ∧ face 1 (dg 1 a) = a ∧ face 2 (dg 1 a) = a := by
  let T := TopCat.toSSet.obj X
  exact ⟨ConcreteCategory.congr_hom (T.δ_comp_σ_self (i := (0 : Fin 2))) a,
    ConcreteCategory.congr_hom (T.δ_comp_σ_succ (i := (0 : Fin 2))) a,
    ConcreteCategory.congr_hom (T.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide)) a,
    ConcreteCategory.congr_hom (T.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := 0) (by decide)) a,
    ConcreteCategory.congr_hom (T.δ_comp_σ_self (i := (1 : Fin 2))) a,
    ConcreteCategory.congr_hom (T.δ_comp_σ_succ (i := (1 : Fin 2))) a⟩

lemma primitive {a : H R X 1} {f} (h : Rep a f) :
    a = 0 ↔ ∃ u : Simplex X 0 → R, ∀ s, f s = u (face 0 s) - u (face 1 s) := by
  obtain ⟨c,rfl,hc⟩ := h
  rw [homologyπ_eq_zero_iff_positive R X 0]
  have eq (b : Cochain R X 0) (s : Simplex X 1) :
      delta R X 0 b (Finsupp.single s 1) =
        b (Finsupp.single (face 0 s) 1) - b (Finsupp.single (face 1 s) 1) := by
    change b (P202Specs.SingularChains.boundary R R X 0 _) = _
    rw [P202.SingularChains.boundary_single]
    simp [Fin.sum_univ_succ,sub_eq_add_neg]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨fun t => b (Finsupp.single t 1),fun s => by rw [← hc,← hb,eq]⟩
  · rintro ⟨u,hu⟩
    refine ⟨Finsupp.llift R R R _ u,?_⟩
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X 1)).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,eq,hc,hu]
    simp [Finsupp.llift_apply,Finsupp.lift_apply]

lemma triangle {a : H R X 1} {f} (h : Rep a f) (t : Simplex X 2) :
    f (face 0 t) - f (face 1 t) + f (face 2 t) = 0 := by
  obtain ⟨c,_,hc⟩ := h
  have e := LinearMap.congr_fun (cocycleValue_delta R X 1 c) (Finsupp.single t 1)
  change cocycleValue R X 1 c (P202Specs.SingularChains.boundary R R X 1 _) = 0 at e
  rw [P202.SingularChains.boundary_single,map_sum] at e
  simpa [Fin.sum_univ_succ,hc,sub_eq_add_neg,add_assoc] using e
def vertex (a : Simplex X 0) := simplexEquiv X 0 a (Convexity.StdSimplex.single 0)

lemma degenerate (a : Simplex X 0) (t) : simplexEquiv X 1 (dg 0 a) t = vertex a := by
  change simplexEquiv X 0 a _ = simplexEquiv X 0 a _
  congr 1
  exact Subsingleton.elim _ _

def left (X : TopCat.{w}) (y : Y) : X ⟶ XY X Y :=
  TopCat.ofHom ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩
def right (x : X) (Y : TopCat.{w}) : Y ⟶ XY X Y :=
  TopCat.ofHom ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

lemma left_pair (s : Simplex X 1) (b : Simplex Y 0) :
    (TopCat.toSSet.map (left X (vertex b))).app (op ⦋1⦌) s = pair s (dg 0 b) := by
  apply (simplexEquiv _ _).injective
  rw [pair,Equiv.apply_symm_apply]
  apply ContinuousMap.ext; intro t
  exact Prod.ext rfl (degenerate b t).symm

lemma right_pair (a : Simplex X 0) (t : Simplex Y 1) :
    (TopCat.toSSet.map (right (vertex a) Y)).app (op ⦋1⦌) t = pair (dg 0 a) t := by
  apply (simplexEquiv _ _).injective
  rw [pair,Equiv.apply_symm_apply]
  apply ContinuousMap.ext; intro u
  exact Prod.ext (degenerate a u).symm rfl

/-- The two triangles of a rectangle measure the same diagonal. Normalize
the row primitives by choosing a representative with the same vertical differences. -/
private lemma combine {a : H R (XY X Y) 1} {f} (hf : Rep a f)
    (u : Simplex Y 0 → Simplex X 0 → R) (v : Simplex X 0 → Simplex Y 0 → R)
    (hu : ∀ b s, f (pair s (dg 0 b)) = u b (face 0 s) - u b (face 1 s))
    (hv : ∀ b s, f (pair (dg 0 b) s) = v b (face 0 s) - v b (face 1 s)) :
    a = 0 := by
  have eq (s : Simplex X 1) (t : Simplex Y 1) :
      f (pair s t) = v (face 0 s) (face 0 t) - v (face 0 s) (face 1 t) +
        (u (face 1 t) (face 0 s) - u (face 1 t) (face 1 s)) ∧
      f (pair s t) = u (face 0 t) (face 0 s) - u (face 0 t) (face 1 s) +
        (v (face 1 s) (face 0 t) - v (face 1 s) (face 1 t)) := by
    obtain ⟨s0,s1,s2,s3,s4,s5⟩ := sides s
    obtain ⟨t0,t1,t2,t3,t4,t5⟩ := sides t
    have h := triangle hf (pair (dg 1 s) (dg 0 t))
    have k := triangle hf (pair (dg 0 s) (dg 1 t))
    rw [face_pair,face_pair,face_pair,s3,s4,s5,t0,t1,t2,hv,hu] at h
    rw [face_pair,face_pair,face_pair,s0,s1,s2,t3,t4,t5,hu,hv] at k
    constructor
    · exact sub_eq_zero.mp (by rw [← neg_eq_zero,← h]; abel)
    · exact sub_eq_zero.mp (by rw [← neg_eq_zero,← k]; abel)
  let d := fun x y => u y x - v x y
  let F := fun x (t : Simplex Y 1) => d x (face 0 t) - d x (face 1 t)
  have same (s : Simplex X 1) : F (face 0 s) = F (face 1 s) := by
    funext t
    have e := (eq s t).1.symm.trans (eq s t).2
    dsimp [F,d]
    exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr e.symm]; abel)
  by_cases empty : IsEmpty (Simplex X 0)
  · apply (primitive hf).mpr
    exact ⟨fun _ => 0,fun z => (empty.false ((simplexEquiv _ _).symm
      (ContinuousMap.fst.comp (simplexEquiv _ _ (face 0 z))))).elim⟩
  letI := not_isEmpty_iff.mp empty
  let pick := Function.invFun F
  let w := fun x y => u y x - d (pick (F x)) y
  have key (s : Simplex X 1) (t : Simplex Y 1) :
      f (pair s t) = w (face 0 s) (face 0 t) - w (face 1 s) (face 1 t) := by
    have e := congrFun (Function.invFun_eq (f := F)
      (show F (face 0 s) ∈ Set.range F from ⟨_,rfl⟩)) t
    change d (pick (F (face 0 s))) (face 0 t) - d (pick (F (face 0 s))) (face 1 t) =
      d (face 0 s) (face 0 t) - d (face 0 s) (face 1 t) at e
    rw [(eq s t).1]
    unfold w
    rw [← same s,show ∀ a b c d : R, a - b - (c - d) = a - c - (b - d) from by intros; abel, e]
    unfold d
    abel
  apply (primitive hf).mpr
  let fst (z : Simplex (XY X Y) 0) : Simplex X 0 :=
    (simplexEquiv _ _).symm (ContinuousMap.fst.comp (simplexEquiv _ _ z))
  let snd (z : Simplex (XY X Y) 0) : Simplex Y 0 :=
    (simplexEquiv _ _).symm (ContinuousMap.snd.comp (simplexEquiv _ _ z))
  refine ⟨fun z => w (fst z) (snd z), fun z => ?_⟩
  have sur : ∃ s : Simplex X 1, ∃ t : Simplex Y 1, z = pair s t := by
    refine ⟨(simplexEquiv _ _).symm (ContinuousMap.fst.comp (simplexEquiv _ _ z)),
      (simplexEquiv _ _).symm (ContinuousMap.snd.comp (simplexEquiv _ _ z)),?_⟩
    apply (simplexEquiv _ _).injective
    simp only [pair,Equiv.apply_symm_apply]; rfl
  obtain ⟨s,t,rfl⟩ := sur
  rw [face_pair,face_pair,key]
  have hf₁ (s : Simplex X 0) (t : Simplex Y 0) : fst (pair s t) = s := by
    simp only [fst,pair,Equiv.apply_symm_apply]; exact (simplexEquiv _ _).symm_apply_apply s
  have hf₂ (s : Simplex X 0) (t : Simplex Y 0) : snd (pair s t) = t := by
    simp only [snd,pair,Equiv.apply_symm_apply]; exact (simplexEquiv _ _).symm_apply_apply t
  simp only [hf₁,hf₂]

/-- Equality of degree-one classes can be tested on all horizontal and
vertical slices, without path connectedness of either space. -/
lemma detect (a b : H R (XY X Y) 1)
    (l : ∀ y : Y, hPullback R (left X y) 1 a = hPullback R (left X y) 1 b)
    (r : ∀ x : X, hPullback R (right x Y) 1 a = hPullback R (right x Y) 1 b) :
    a = b := by
  apply sub_eq_zero.mp
  obtain ⟨f,hf⟩ := rep_exists (a-b)
  have hl (z : Simplex Y 0) := (primitive (rep_pullback (left X (vertex z)) hf)).mp
    (by rw [map_sub,l,sub_self])
  have hr (z : Simplex X 0) := (primitive (rep_pullback (right (vertex z) Y) hf)).mp
    (by rw [map_sub,r,sub_self])
  choose u hu using hl
  choose v hv using hr
  exact combine hf u v (fun b s => by rw [← left_pair]; exact hu b s)
    (fun a t => by rw [← right_pair]; exact hv a t)
end Axis

/- Real line bundles in scalar transition coordinates. The external product
is detected on all axes in degree one, then pulled back along the diagonal. -/
namespace Transition
open Set Topology Filter
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

structure Cover (X : Type w) [TopologicalSpace X] where
  U : X → Set X
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i

structure Cocycle (U : Cover X) where
  g : X → X → X → ℝ
  one : ∀ i x, x ∈ U.U i → g i i x = 1
  comp : ∀ i j k x, x ∈ U.U i → x ∈ U.U j → x ∈ U.U k → g j k x * g i j x = g i k x
  cont : ∀ i j, ContinuousOn (g i j) (U.U i ∩ U.U j)

variable {U : Cover X} {T : Cover Y} (A B : Cocycle U)

def core : VectorBundleCore ℝ X ℝ X where
  baseSet := U.U
  isOpen_baseSet := U.op
  indexAt := id
  mem_baseSet_at := U.mem
  coordChange i j x := ContinuousLinearMap.mul ℝ ℝ (A.g i j x)
  coordChange_self i x h v := show A.g i i x * v = v by rw [A.one i x h,one_mul]
  coordChange_comp i j k x h v := by
    change A.g j k x * (A.g i j x * v) = A.g i k x * v
    rw [← mul_assoc,A.comp i j k x h.1.1 h.1.2 h.2]
  continuousOn_coordChange i j := (ContinuousLinearMap.mul ℝ ℝ).continuous.comp_continuousOn (A.cont i j)

def bundle : VBundle ℝ X where
  F := ℝ
  E := (core A).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup ℝ)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ ℝ)

def mul : Cocycle U where
  g i j x := A.g i j x * B.g i j x
  one i x h := by rw [A.one i x h,B.one i x h,mul_one]
  comp i j k x hi hj hk := by
    rw [mul_mul_mul_comm,A.comp i j k x hi hj hk,B.comp i j k x hi hj hk]
  cont i j := (A.cont i j).mul (B.cont i j)

def prodCover (U : Cover X) (T : Cover Y) : Cover (X × Y) where
  U i := U.U i.1 ×ˢ T.U i.2
  mem _ := ⟨U.mem _,T.mem _⟩
  op _ := (U.op _).prod (T.op _)

def external (C : Cocycle T) : Cocycle (prodCover U T) where
  g i j x := A.g i.1 j.1 x.1 * C.g i.2 j.2 x.2
  one i x h := by rw [A.one _ _ h.1,C.one _ _ h.2,mul_one]
  comp i j k x hi hj hk := by
    rw [mul_mul_mul_comm,A.comp _ _ _ _ hi.1 hj.1 hk.1,C.comp _ _ _ _ hi.2 hj.2 hk.2]
  cont i j := ((A.cont _ _).comp continuous_fst.continuousOn
    fun _ h => ⟨h.1.1,h.2.1⟩).mul
    ((C.cont _ _).comp continuous_snd.continuousOn fun _ h => ⟨h.1.2,h.2.2⟩)

variable (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
lemma restrict (C : Cocycle T) (p : C(X,Y))
    (_hp : ∀ i x, x ∈ U.U i → p x ∈ T.U (p i))
    (eq : ∀ i x, x ∈ U.U i → A.g x i x = C.g (p x) (p i) (p x)) :
    hPullback (ZMod 2) (TopCat.ofHom p) 1 (sw ν (bundle C) 1) = sw ν (bundle A) 1 := by
  rw [← show sw ν ((bundle C).pullback p) 1 = _ from sw_pull_one (bundle C) ν p]
  symm
  apply line_eq_one (bundle A) ν _ (Module.finrank_self ℝ)
    (show ((bundle C).pullback p).rank = 1 from Module.finrank_self ℝ)
    (fun _ => LinearEquiv.refl ℝ ℝ)
  let f := fun z : (bundle A).Total => (⟨p z.1,z.2⟩ : (bundle C).Total)
  have cp := FiberBundle.continuous_proj ℝ (core A).Fiber
  apply (inducing_pullbackTotalSpaceEmbedding ℝ (core C).Fiber (p : X → Y)).continuous_iff.mpr
  refine cp.prodMk ?_
  change Continuous f
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := (core A).localTriv z.1
  let c := (core C).localTriv (p z.1)
  have h : f ⁻¹' c.source ∈ 𝓝 z :=
    (p.continuous.comp cp).continuousAt ((T.op _).mem_nhds (T.mem _))
  apply (c.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left h).mpr
  have ha := a.open_source.mem_nhds (show z ∈ a.source from U.mem _)
  apply ((p.continuous.comp cp).continuousAt.prodMk (a.continuousOn.continuousAt ha).snd).congr
  filter_upwards [ha] with u hu
  let r : ℝ := u.2
  exact Prod.ext rfl (congrArg (fun t : ℝ => t * r) (eq _ _ hu))

private lemma comp_one {Z : Type w} [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z))
    (a : H (ZMod 2) (TopCat.of Z) 1) :
    hPullback (ZMod 2) (TopCat.ofHom f) 1 (hPullback (ZMod 2) (TopCat.ofHom g) 1 a) =
      hPullback (ZMod 2) (TopCat.ofHom (g.comp f)) 1 a := by
  change _ = hPullback (ZMod 2) (TopCat.ofHom f ≫ TopCat.ofHom g) 1 a
  simp only [hPullback,op_comp,Functor.map_comp]; rfl

private lemma id_one (a : H (ZMod 2) (TopCat.of X) 1) :
    hPullback (ZMod 2) (TopCat.ofHom (ContinuousMap.id X)) 1 a = a := by
  change hPullback (ZMod 2) (𝟙 (TopCat.of X)) 1 a = a
  rw [hPullback,op_id]
  erw [(P202Specs.CohomologyPairs.ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) (1 : ℤ)).map_id]; rfl

lemma add : sw ν (bundle (mul A B)) 1 = sw ν (bundle A) 1 + sw ν (bundle B) 1 := by
  let P := external A B
  let a := sw ν (bundle A) 1
  let b := sw ν (bundle B) 1
  let π₁ : C(X × X,X) := ContinuousMap.fst
  let π₂ : C(X × X,X) := ContinuousMap.snd
  let F := fun {Z T : Type w} [TopologicalSpace Z] [TopologicalSpace T]
    (p : C(Z,T)) => hPullback (ZMod 2) (TopCat.ofHom p) 1
  have h : sw ν (bundle P) 1 = F π₁ a + F π₂ b := by
    apply Axis.detect (X := TopCat.of X) (Y := TopCat.of X)
    · intro y
      let l : C(X,X × X) := ⟨fun x => (x,y), continuous_id.prodMk continuous_const⟩
      change F l _ = F l _
      have ha : F l (F π₁ a) = a := (comp_one l π₁ a).trans (id_one a)
      have hb : F l (F π₂ b) = 0 := (comp_one l π₂ b).trans
        (BLerayLocal.const_positive (U := TopCat.of X) y (TopCat.of X) 0 b)
      rw [map_add,ha,hb,add_zero]
      apply restrict A ν P l (fun _ _ h => ⟨h,U.mem y⟩)
      intro i x _
      change _ = A.g x i x * B.g y y y
      rw [B.one y y (U.mem y),mul_one]
    · intro x
      let r : C(X,X × X) := ⟨fun y => (x,y), continuous_const.prodMk continuous_id⟩
      change F r _ = F r _
      have hb : F r (F π₂ b) = b := (comp_one r π₂ b).trans (id_one b)
      have ha : F r (F π₁ a) = 0 := (comp_one r π₁ a).trans
        (BLerayLocal.const_positive (U := TopCat.of X) x (TopCat.of X) 0 a)
      rw [map_add,ha,hb,zero_add]
      apply restrict B ν P r (fun _ _ h => ⟨U.mem x,h⟩)
      intro i y _
      change _ = A.g x x x * B.g y i y
      rw [A.one x x (U.mem x),one_mul]
  let d : C(X,X × X) := ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩
  have ha : F d (F π₁ a) = a := (comp_one d π₁ a).trans (id_one a)
  have hb : F d (F π₂ b) = b := (comp_one d π₂ b).trans (id_one b)
  have hd : F d (sw ν (bundle P) 1) = sw ν (bundle (mul A B)) 1 :=
    restrict _ ν P d (fun _ _ h => ⟨h,h⟩) (fun _ _ _ => rfl)
  rw [← hd,h,map_add,ha,hb]

variable {I : Type} (L : I → Cocycle U)
def many (s : Finset I) : Cocycle U where
  g i j x := ∏ l ∈ s, (L l).g i j x
  one i x h := Finset.prod_eq_one fun _ _ => (L _).one i x h
  comp i j k x hi hj hk := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => (L _).comp i j k x hi hj hk
  cont i j := continuousOn_finsetProd _ fun _ _ => (L _).cont i j

private lemma coext (eq : A.g = B.g) : A = B := by cases A; cases B; cases eq; rfl

lemma sum (s : Finset I) :
    sw ν (bundle (many L s)) 1 = ∑ i ∈ s, sw ν (bundle (L i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let E := many L ∅
    have e : mul E E = E := by apply coext; funext i j x; simp [E,mul,many]
    have g := add E E ν
    rw [e] at g
    rw [Finset.sum_empty]
    exact (add_left_cancel ((add_zero _).trans g)).symm
  | @insert i s hi ih =>
    have e : many L (insert i s) = mul (L i) (many L s) := by
      apply coext
      funext j k x
      exact Finset.prod_insert hi
    rw [e,add _ _ ν,ih,Finset.sum_insert hi]

abbrev chart (L : VBundle ℝ X) (x : X) := trivializationAt L.F L.E x
variable (M : VBundle ℝ X) (b : M.F ≃L[ℝ] ℝ)
  (h : ∀ i, U.U i ⊆ (chart M i).baseSet)

include h in
private def coord (i x : X) (hx : x ∈ U.U i) : M.E x ≃L[ℝ] ℝ :=
  ((chart M i).continuousLinearEquivAt ℝ x (h i hx)).trans b

private def scalar (i j x : X) :=
  b ((chart M i).coordChangeL ℝ (chart M j) x (b.symm 1))

private lemma scalar_spec (i j x : X) (hi : x ∈ U.U i) (hj : x ∈ U.U j) (v : M.E x) :
    scalar M b i j x * coord M b h i x hi v = coord M b h j x hj v := by
  let a := coord M b h i x hi
  let d := coord M b h j x hj
  have e : scalar M b i j x = d (a.symm 1) := by
    unfold scalar
    rw [Trivialization.coordChangeL_apply (chart M i) (chart M j) ⟨h i hi,h j hj⟩]
    rfl
  have f : a v • a.symm 1 = v := by apply a.injective; simp
  rw [e,mul_comm,← smul_eq_mul,← map_smul,f]

include h in
def line : Cocycle U where
  g := scalar M b
  one i x hi := by
    have e := scalar_spec M b h i i x hi hi ((coord M b h i x hi).symm 1)
    rwa [ContinuousLinearEquiv.apply_symm_apply,mul_one] at e
  comp i j k x hi hj hk := by
    let v := (coord M b h i x hi).symm 1
    have hi' : coord M b h i x hi v = 1 := ContinuousLinearEquiv.apply_symm_apply _ _
    rw [← mul_one (scalar M b j k x * _),← hi',mul_assoc,scalar_spec M b h i j x hi hj,
      scalar_spec M b h j k x hj hk,← scalar_spec M b h i k x hi hk,hi',mul_one]
  cont i j := by
    have hc := (continuousOn_coordChange ℝ (chart M i) (chart M j)).mono
      (inter_subset_inter (h i) (h j))
    exact b.continuous.comp_continuousOn (hc.clm_apply continuousOn_const)
lemma compare (r : M.rank = 1)
    (c : ∀ (i x : X), x ∈ U.U i → M.E x ≃ₗ[ℝ] ℝ)
    (change : ∀ (i j x : X) (hi : x ∈ U.U i) (hj : x ∈ U.U j) (v : M.E x),
      A.g i j x * c i x hi v = c j x hj v)
    (ct : ∀ (i : X), Continuous (fun z : {z : M.Total // z.1 ∈ U.U i} =>
      c i z.val.1 z.property z.val.2)) :
    sw ν M 1 = sw ν (bundle A) 1 := by
  apply line_eq_one M ν (bundle A) r (Module.finrank_self ℝ) (fun x => c x x (U.mem x))
  let f := fun z : M.Total => (⟨z.1,c z.1 z.1 (U.mem _) z.2⟩ : (bundle A).Total)
  have cp := FiberBundle.continuous_proj M.F M.E
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := z.1
  let a := (core A).localTriv i
  have op : IsOpen {z : M.Total | z.1 ∈ U.U i} := (U.op i).preimage cp
  have ha : z.1 ∈ U.U i := U.mem _
  have he : f ⁻¹' a.source ∈ 𝓝 z := op.mem_nhds ha
  apply (a.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left he).mpr
  apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,ha⟩) (g := a ∘ f)).mp
  refine ((cp.comp continuous_subtype_val).prodMk (ct i)).congr ?_ |>.continuousAt
  intro u
  exact Prod.ext rfl (change _ i _ (U.mem _) u.property u.val.2).symm

lemma lineClass (r : M.rank = 1) :
    sw ν M 1 = sw ν (bundle (line M b h)) 1 := by
  refine compare _ ν M r (fun i x hx => (coord M b h i x hx).toLinearEquiv)
    (scalar_spec M b h) ?_
  intro i
  exact b.continuous.comp (((chart M i).continuousOn.comp_continuous continuous_subtype_val
    (fun z => (chart M i).mem_source.mpr (h i z.property))).snd)
end Transition

/-- Work over a common refinement of the determinant and all line charts.
The empty family gives the unit transition cocycle and first class zero. -/
private lemma determinant_split (coordinates : DetCoordinates.coordinatesType.{w})
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (D : VBundle ℝ X) (A S : LineCore D) (h : DetAndOrientation D A S) (p : C(Y,X))
    (L : Fin (D.pullback p).rank → VBundle ℝ Y) (l : LineSplitting (D.pullback p) L)
    (ν : NaturalCohomologyRing.{0,w} (ZMod 2)) :
    sw ν ((lineOfCore D A).pullback p) 1 = ∑ j, sw ν (L j) 1 := by
  let b : ∀ j, (L j).F ≃L[ℝ] ℝ := fun j =>
    ContinuousLinearEquiv.ofFinrankEq ((l.rank j).trans (Module.finrank_self ℝ).symm)
  let U : Transition.Cover Y := {
    U := fun i => (p ⁻¹' (A.indexAt (p i)).val.baseSet) ∩
      ⋂ j, (Transition.chart (L j) i).baseSet
    op := fun i => ((A.indexAt (p i)).val.open_baseSet.preimage p.continuous).inter
      (isOpen_iInter_of_finite fun j => (Transition.chart (L j) i).open_baseSet)
    mem := fun i => ⟨(h.1 _).1 ▸ A.mem_baseSet_at (p i),
      Set.mem_iInter.mpr fun j => FiberBundle.mem_baseSet_trivializationAt (L j).F (L j).E i⟩ }
  have inside (j : Fin (D.pullback p).rank) (i : Y) :
      U.U i ⊆ (Transition.chart (L j) i).baseSet :=
    fun _ hx => Set.mem_iInter.mp hx.2 j
  let C : Fin (D.pullback p).rank → Transition.Cocycle U :=
    fun j => Transition.line (L j) (b j) (inside j)
  obtain ⟨c,change,ct⟩ := coordinates D A S h p L l b U.U U.op U.mem
    (fun _ _ hx => hx.1) (fun j i _ hx => inside j i hx)
  calc
    _ = sw ν (Transition.bundle (Transition.many C Finset.univ)) 1 :=
      Transition.compare _ ν _ (rankLine D A) c change ct
    _ = ∑ j, sw ν (Transition.bundle (C j)) 1 := Transition.sum ν C _
    _ = ∑ j, sw ν (L j) 1 := Finset.sum_congr rfl fun j _ =>
      (Transition.lineClass ν (L j) (b j) (inside j) (l.rank j)).symm

/-- Descend the first class comparison from the split pullback. The two
line cores are chosen once for the bundle and work for every cup ring. -/
theorem whitneyDet_conditional (coordinates : DetCoordinates.coordinatesType.{w}) :
    whitneyDetType.{w} := by
  intro X _ D
  obtain ⟨A,S,h,e⟩ := detAndOrientation_exists D
  obtain ⟨Y,t,p,hp,L,⟨l⟩⟩ := detecting_lines D
  refine ⟨A,S,h,fun ν => ?_⟩
  apply (determinant_on_lines D ν A S h e p hp L l).mpr
  exact determinant_split coordinates D A S h p L l ν

end JointTopology.Characteristic

universe v8_closure_7b8d96073f2dfcb0_u0
theorem _root_.«JointTopology».«Characteristic».«whitneyComplex» : _root_.«JointTopology».«Characteristic».«whitneyComplexType».{v8_closure_7b8d96073f2dfcb0_u0} :=
  @_root_.«JointTopology».«Characteristic».«whitneyComplex_conditional».{v8_closure_7b8d96073f2dfcb0_u0}
theorem _root_.«JointTopology».«Characteristic».«whitneyDet» : _root_.«JointTopology».«Characteristic».«whitneyDetType».{v8_closure_7b8d96073f2dfcb0_u0} :=
  @_root_.«JointTopology».«Characteristic».«whitneyDet_conditional».{v8_closure_7b8d96073f2dfcb0_u0} (@_root_.«JointTopology».«Characteristic».«DetCoordinates».«coordinates».{v8_closure_7b8d96073f2dfcb0_u0})
theorem _root_.«JointTopology».«Characteristic».«whitneyReal» : _root_.«JointTopology».«Characteristic».«whitneyRealType».{v8_closure_7b8d96073f2dfcb0_u0} :=
  @_root_.«JointTopology».«Characteristic».«whitneyReal_conditional».{v8_closure_7b8d96073f2dfcb0_u0}
