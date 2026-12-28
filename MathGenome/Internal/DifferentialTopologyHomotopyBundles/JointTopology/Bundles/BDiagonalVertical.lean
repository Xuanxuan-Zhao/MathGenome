import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.ThomLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiagonal
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiagonalVertical

noncomputable section
open CategoryTheory Filter Topology HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs P202Specs.SingularChains
  SmoothManifolds AtlasData BundleOperationsData
  AbstractTubularData OrientationData
namespace JointTopology.BDiagonalVertical
open EmbeddingSpec ThomSpec BundleOrientationSpec BOrientationSpec NormalOrderSpec
  LocalSystems OrientationSpec BDiagonalSpec ThomClassSpec
  DiskSpec DiskProduct LinearSignSpec ChartSignSpec
open P202Specs.LocalOrientation (localPair chartLocalPair chartInclusion)
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open P202.UniversalCoefficientsCohomology
section Evaluation
variable {R : Type} [CommRing R] {A : Pair.{0}} {n : ℕ}

private abbrev coord (R : Type) [CommRing R] (A : Pair.{0}) (n : ℕ) :=
  (ordinaryDegreeIso R R A n).toLinearEquiv.trans (chainQuotientEquiv R R A n)

private lemma repCycle {a : Chains R A.space n} {x : relativeHomology R R A n}
    (h : Represents R A a x) :
    ∃ z : ((ordinary R R A).sc (n : ℤ)).g.hom.ker,
      coord R A n z.val = Submodule.Quotient.mk a ∧ cycleValue (ordinary R R A) n z = x := by
  obtain ⟨ha,rfl⟩ := h
  let K := ordinary R R A
  let w := K.cyclesMk (rel R A a) ((n : ℤ)-1) ((ComplexShape.down ℤ).next_eq' (by simp)) ha
  let z := (K.sc (n : ℤ)).moduleCatCyclesIso.hom w
  have hz : z.val = rel R A a := K.i_cyclesMk _ _ _ _
  refine ⟨z,?_,?_⟩
  · rw [hz]
    have hh := congrArg (fun m : (ordinaryComplex R R A.space).X (n : ℤ) ⟶ _ =>
      m ((ordinaryNonnegativeIso R R A.space n).inv a))
      (P202.RelativeSingularChains.ordinary_degree R R A n)
    simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply] at hh
    exact (congrArg (chainQuotientEquiv R R A n) hh).trans
      (P202.CohomologyPairs.chainQuotientEquiv_projection R A n a)
  · refine (cycleClass_eq R K n z).trans ?_
    exact congrArg (fun u => K.homologyπ n u) ((K.sc (n : ℤ)).moduleCatCyclesIso.hom_inv_id_apply w)

private lemma onCycle [Module R ℚ] (b : ((relativeCochains R ℚ A).sc (n : ℤ)).g.hom.ker)
    (z : ((ordinary R R A).sc (n : ℤ)).g.hom.ker)
    (a : Chains R A.space n) (hz : coord R A n z.val = Submodule.Quotient.mk a) :
    JointTopology.Chains.relativePairing_value R ℚ A n
      ((cohomologyQuotientEquiv R (relativeCochains R ℚ A) n).symm (Submodule.Quotient.mk b))
      (cycleValue (ordinary R R A) n z) =
      quotientCochainsEquiv R ℚ A n b.val (Submodule.Quotient.mk a) := by
  rw [← hz]
  refine (evaluation_formula R ℚ (ordinary R R A) n b z).trans ?_
  change _ = (show (ordinary R R A).X (n : ℤ) →ₗ[R] ℚ from b.val)
    ((coord R A n).symm (coord R A n z.val))
  rw [LinearEquiv.symm_apply_apply]

private lemma evForm (f : Simplex A.space n → ℚ)
    (b : ((relativeCochains ℚ ℚ A).sc (n : ℤ)).g.hom.ker)
    (hb : ∀ s, quotientCochainsEquiv ℚ ℚ A n b.val (Submodule.Quotient.mk (Finsupp.single s 1)) = f s)
    (a : Chains ℚ A.space n) :
    ev (R := ℚ) f a = quotientCochainsEquiv ℚ ℚ A n b.val (Submodule.Quotient.mk a) := by
  classical
  unfold ev
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.sum_add_index (by simp) (by intros; simp [add_mul]),
      Submodule.Quotient.mk_add,map_add,ha,hb]
  | single s r =>
    rw [Finsupp.sum_single_index (by simp),show Finsupp.single s r = r • Finsupp.single s (1:ℚ) by simp,
      Submodule.Quotient.mk_smul,map_smul,hb,smul_eq_mul]

lemma evaluate {f : Simplex A.space n → ℚ} {c : relativeCohomology ℚ ℚ A n}
    {a : Chains ℚ A.space n} {x : relativeHomology ℚ ℚ A n}
    (hf : represents ℚ A n f c) (ha : Represents ℚ A a x) :
    ev (R := ℚ) f a = JointTopology.Chains.relativePairing_value ℚ ℚ A n c x := by
  obtain ⟨b,hb,hf⟩ := hf
  obtain ⟨z,hz,rfl⟩ := repCycle ha
  rw [← (LinearEquiv.symm_apply_eq _).mpr hb, onCycle b z a hz]
  exact evForm f b hf a
end Evaluation

section Lift
variable {M : Type} [TopologicalSpace M] (V : VBundle ℝ M) (x : M)

def upPair : localPair (V.E x) 0 ⟶ ThomSpec.fiberPair V x where
  map := TopCat.ofHom ⟨ULift.up, continuous_uliftUp⟩
  mapsTo := fun _ h => h

private lemma liftedEval (n : ℕ) (f : Simplex (ThomSpec.fiberPair V x).space n → ℚ)
    (b : ((relativeCochains ℤ ℚ (ThomSpec.fiberPair V x)).sc (n : ℤ)).g.hom.ker)
    (hb : ∀ s, quotientCochainsEquiv ℤ ℚ _ n b.val (Submodule.Quotient.mk (Finsupp.single s 1)) = f s)
    (a : Chains ℤ (localPair (V.E x) 0).space n) :
    ev (R := ℚ) f (push ℚ (upPair V x) (DiskSpec.change ℤ (Int.castRingHom ℚ) a)) =
      quotientCochainsEquiv ℤ ℚ _ n b.val
        (Submodule.Quotient.mk (Finsupp.mapDomain (raiseSimplex V x n) a)) := by
  classical
  let φ := (Int.castRingHom ℚ).toAddMonoidHom
  let L := Finsupp.mapRange.addMonoidHom (ι := Simplex (localPair (V.E x) 0).space n) φ
  change (Finsupp.sum (((chainMap ℚ ℚ (upPair V x).map).f n).hom (L a)) fun s r => r * f s) = _
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,map_add,Finsupp.sum_add_index (by simp) (by intros; simp [add_mul]),
      Finsupp.mapDomain_add,Submodule.Quotient.mk_add,map_add,ha,hb]
  | single s r =>
    have hs : L (Finsupp.single s r) = Finsupp.single s (r : ℚ) := Finsupp.mapRange_single (hf := φ.map_zero)
    have he : Top03Specs.LocalSingular.postcompose (upPair V x).map s = raiseSimplex V x n s := by
      apply (simplexEquiv _ _).injective
      ext t
      rfl
    rw [hs,P202.SingularChains.chainMap_single,Finsupp.sum_single_index (by simp),
      Finsupp.mapDomain_single]
    change (r : ℚ) * f (Top03Specs.LocalSingular.postcompose (upPair V x).map s) = _
    rw [he,
      show Finsupp.single (raiseSimplex V x n s) r =
        r • Finsupp.single (raiseSimplex V x n s) (1:ℤ) by simp,
      Submodule.Quotient.mk_smul,map_zsmul,hb,zsmul_eq_mul]
end Lift

abbrev pairQ (A : Pair.{0}) (n : ℕ) := JointTopology.Chains.relativePairing_value ℚ ℚ A n
abbrev homQ (n : ℕ) := relativeHomologyFunctor.{0,0,0} ℚ ℚ n
abbrev cohQ (n : ℕ) := relativeCohomologyFunctor.{0,0,0} ℚ ℚ n

lemma natural {A B : Pair.{0}} {n : ℕ} (j : A ⟶ B)
    (c : relativeCohomology ℚ ℚ B n) (z : relativeHomology ℚ ℚ A n) :
    pairQ A n ((cohQ n).map j.op c) z = pairQ B n c ((homQ n).map j z) := by
  have h := evaluation_natural ℚ ℚ ℚ (relativeMap (ordinaryFunctor ℚ ℚ) j)
    LinearMap.id n c z
  rw [dualMap_id] at h
  exact h

def verticalMap {M : Type} [TopologicalSpace M] (x : M) :
    localPair M x ⟶ supportPair (diag M) where
  map := TopCat.ofHom ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩
  mapsTo := by
    rintro y hy ⟨z,hz⟩
    exact hy ((congrArg Prod.snd hz).symm.trans (congrArg Prod.fst hz))

lemma evPush {A B : Pair.{0}} {n : ℕ} (j : A ⟶ B)
    (f : Simplex B.space n → ℚ) (a : Chains ℚ A.space n) :
    ev (R := ℚ) (fun s => f (Top03Specs.LocalSingular.postcompose j.map s)) a =
      ev (R := ℚ) f (DiskSpec.push ℚ j a) := by
  classical
  unfold ev DiskSpec.push
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,Finsupp.sum_add_index (by simp) (by intros; simp [add_mul]),
      Finsupp.sum_add_index (by simp) (by intros; simp [add_mul]),ha,hb]
  | single s r =>
    erw [P202.SingularChains.chainMap_single,Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]

section Normalize
variable {M : Type} [TopologicalSpace M] (V : VBundle ℝ M) (x : M)
  {B : Pair.{0}} (j : ThomSpec.fiberPair V x ⟶ B)
  (g : H V x) (e : H V x ≃ₗ[ℤ] orientationFiber V x)
  (T : relativeCohomology ℚ ℚ B V.rank)

/-- Compare the lifted integral test with the signed rational generator
by changing coefficients on a radial representative. -/
private lemma normalValue (he : LiftCompatible V x e)
    (ht : ∃ f, represents ℚ _ V.rank f ((cohQ V.rank).map j.op T) ∧
      ∃ b : ((relativeCochains ℤ ℚ (ThomSpec.fiberPair V x)).sc (V.rank : ℤ)).g.hom.ker,
        (∀ s, quotientCochainsEquiv ℤ ℚ _ V.rank b.val (Submodule.Quotient.mk (Finsupp.single s 1)) = f s) ∧
        JointTopology.Chains.relativePairing_value ℤ ℚ _ V.rank
          ((cohomologyQuotientEquiv ℤ _ V.rank).symm (Submodule.Quotient.mk b)) (e g) = 1)
    {d : ℕ} (hr : V.rank = d) (b : E d ≃L[ℝ] V.E x) (s : ℤˣ)
    (a : relativeHomology ℤ ℤ (localPair (V.E x) 0) d) (ha : Oriented ℤ b s a)
    (hg : HEq a g) (z : relativeHomology ℚ ℚ (localPair (Euclidean d) 0) d)
    (hz : Oriented ℚ (OrientationSpec.frame d) s z)
    (T' : relativeCohomology ℚ ℚ B d) (hT : HEq T' T) :
    pairQ B d T' ((homQ d).map
      (induced ((OrientationSpec.frame d).symm.trans b) ≫ upPair V x ≫ j) z) = 1 := by
  subst d
  rw [eq_of_heq hT]
  rw [eq_of_heq hg] at ha
  obtain ⟨f,hf,w,hw,hw'⟩ := ht
  obtain ⟨u,hu⟩ := radial V.rank
  obtain ⟨l,hl,el⟩ := repCycle (ha u hu)
  obtain ⟨m,hm,em⟩ := he l _ hl
  rw [el] at em
  rw [em, onCycle w m _ hm, ← liftedEval V x _ f w hw,
    DLinearSign.extension ℤ ℚ (Int.castRingHom ℚ) _ _ _ _ _] at hw'
  let A := (OrientationSpec.frame V.rank).symm.trans b
  have ho : Oriented ℚ b s ((homQ V.rank).map (induced A) z) := by
    rw [DLinearSign.oriented_eq ℚ _ _ hz]
    change Oriented ℚ b s (((homQ V.rank).map (induced A)).hom _)
    rw [map_zsmul]
    have eq : induced (OrientationSpec.frame V.rank) ≫ induced A = induced b := by
      apply PairMap.ext
      ext v
      exact congrArg b ((OrientationSpec.frame V.rank).symm_apply_apply v)
    unfold DLinearSign.framed
    rw [← ModuleCat.comp_apply,← Functor.map_comp,eq]
    exact DLinearSign.oriented _ _ _
  have h := evaluate hf (represents_push ℚ (upPair V x) (ho u hu))
  rw [h,natural j] at hw'
  rw [Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply]
  exact hw'
end Normalize

private lemma mapped {A B C : Pair.{0}} {d : ℕ} (f : A ⟶ B) (g : B ⟶ C)
    (z : relativeHomology ℚ ℚ A d) :
    (homQ d).map (f ≫ g) z = (homQ d).map g ((homQ d).map f z) := by
  rw [Functor.map_comp,ModuleCat.comp_apply]

/-- Move the evaluation through the two maps from the tubular slice.
The explicit equalities of degrees keep the representative itself fixed. -/
private lemma compareValue {A B C U W : Pair.{0}} {d r : ℕ}
    (hr : r = d) (i : A ⟶ C) (j : U ⟶ W) (k : U ⟶ B) (l : W ⟶ C)
    (m : W ⟶ B) (z : relativeHomology ℚ ℚ A d) (w : relativeHomology ℚ ℚ U d)
    (he : (homQ d).map i z = (homQ d).map (j ≫ l) w)
    (hm : j ≫ m = k)
    (T : relativeCohomology ℚ ℚ B r) (Y : relativeCohomology ℚ ℚ C r)
    (hy : (cohQ r).map l.op Y = (cohQ r).map m.op T)
    (ht : ∀ T' : relativeCohomology ℚ ℚ B d, HEq T' T →
      pairQ B d T' ((homQ d).map k w) = 1)
    (f : Simplex C.space r → ℚ) (hf : represents ℚ C r f Y)
    (b : Simplex C.space d → ℚ) (hb : HEq b f)
    (a : Chains ℚ A.space d) (ha : Represents ℚ A a z) :
    ev (R := ℚ) b (DiskSpec.push ℚ i a) = 1 := by
  subst r
  rw [eq_of_heq hb,evaluate hf (represents_push ℚ i ha)]
  change pairQ C d Y ((homQ d).map i z) = 1
  rw [he,mapped,← natural,hy,natural,← mapped,hm]
  exact ht T HEq.rfl
section Geometry
open DifferentialData P202Specs.ThomClass
variable {d : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold d .euclidean M}
  {P : Manifold (d+d) .euclidean (M × M)}
  (N : NormalBundle S P (diag M))

private lemma projectDerivative (x : M)
    (c : ModelChart d .euclidean M) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (u : ModelChart (d+d) .euclidean (M × M)) (hu : u ∈ P.smoothStructure.val)
    (hp : (x,x) ∈ u.source)
    (F : Euclidean d → M × M) (hF : ContinuousAt F 0) (h0 : F 0 = (x,x))
    (L : Euclidean d →L[ℝ] Euclidean (d+d))
    (hl : HasFDerivAt (fun z => (u (F z)).val) L 0)
    (f : M × M → M) (hf : IsSmooth P S f)
    (A : TangentSpace P (x,x) →ₗ[ℝ] TangentSpace S (f (x,x)))
    (ha : IsDifferential P S f (x,x) A) (he : f (x,x) = x) :
    ∃ B : Euclidean d →L[ℝ] Euclidean d,
      HasFDerivAt (fun z => (c (f (F z))).val) B 0 ∧
      ∀ v, B v = N.sourceTangent.fiberCoordinates.equiv c hc (f (x,x)) (he.symm ▸ hx)
        (A ((N.ambientTangent.fiberCoordinates.equiv u hu (x,x) hp).symm (L v))) := by
  have hfc : f (x,x) ∈ c.source := he.symm ▸ hx
  obtain ⟨U,hU,hm,G,hG,hg⟩ := (hf (x,x)).2 u hu c hc hp hfc
  have hd := ((hG.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨(fderiv ℝ G (u (x,x)).val).comp L,?_,?_⟩
  · have hd' : HasFDerivAt G (fderiv ℝ G (u (x,x)).val) (u (F 0)).val := h0.symm ▸ hd
    apply (hd'.comp 0 hl).congr_of_eventuallyEq
    exact (hg.comp_tendsto (show Tendsto F (𝓝 0) (𝓝 (x,x)) by rw [← h0]; exact hF)).symm
  intro v
  have h := differential_jacobian P S f hf (x,x) A ha u c hu hc hp hfc _ _
    (N.ambientTangent.fiberCoordinates.isCoordinates u hu (x,x) hp)
    (N.sourceTangent.fiberCoordinates.isCoordinates c hc (f (x,x)) hfc) U G hU hm hG hg
    ((N.ambientTangent.fiberCoordinates.equiv u hu (x,x) hp).symm (L v))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The normal quotient identity computes the derivative of the difference
from the two projection Jacobians in a common chart. -/
private lemma tubeGerm (hP : Diagonal.Product S S P) (K : TubularNeighborhood N)
    (hK : NormalCompatible N K) (c : ModelChart d .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (x : c.source)
    (J : localPair (Euclidean d) 0 ⟶ P202Specs.ThomClass.fiberPair N x.val)
    (R : Euclidean d ≃ₗ[ℝ] NormalFiber N x.val)
    (hj : ∀ v, (J.map v).val = ⟨x.val,R v⟩)
    (E : TangentSpace P (x.val,x.val) ≃ₗ[ℝ] TangentSpace S x.val × TangentSpace S x.val)
    (he : OrientationProductData.IsProductDifferential S S P (x.val,x.val) E)
    (hr : ∀ u, R (N.sourceTangent.fiberCoordinates.equiv c hc x.val x.property
      ((E u).2 - (E u).1)) = BDiagonalSpec.quot N x.val u) :
    ∃ F : Euclidean d → M × M, F 0 = (x.val,x.val) ∧
      (∀ᶠ z in 𝓝 (0 : Euclidean d), ContinuousAt F z ∧
        ∃ h : (J.map z).val ∈ K.domain, F z = (K.homeomorph ⟨(J.map z).val,h⟩).val) ∧
      HasFDerivAt (fun z => (c (F z).2).val - (c (F z).1).val)
        (ContinuousLinearMap.id ℝ (Euclidean d)) 0 := by
  classical
  obtain ⟨a,ha,u,hu,hp,L,hl,hq⟩ := hK x.val
  let B := (R.trans (fiberLinearCoordinates N a x.val ha)).toContinuousLinearEquiv
  let F := fiberImage N K a x.val ha ∘ B
  let j := fun v : Euclidean d => (J.map v).val
  have cj : Continuous j := continuous_subtype_val.comp J.map.hom.continuous
  have j0 : j 0 = normalZero N x.val := by
    rw [show j 0 = _ from hj (0 : Euclidean d), map_zero]
    rfl
  let U := j ⁻¹' K.domain
  have ho : IsOpen U := K.isOpen_domain.preimage cj
  have hm : (0 : Euclidean d) ∈ U := show j 0 ∈ K.domain by rw [j0]; exact K.zero_mem _
  have eq (v : Euclidean d) (hv : v ∈ U) :
      F v = (K.homeomorph ⟨j v,hv⟩).val := by
    have h : (fiberLinearCoordinates N a x.val ha).symm (B v) = R v :=
      LinearEquiv.symm_apply_apply _ _
    simp only [F, Function.comp_apply, fiberImage, h]
    have e : (⟨x.val,R v⟩ : NormalTotal N) = j v := (hj v).symm
    rw [dite_eq_left (show (⟨x.val,R v⟩ : NormalTotal N) ∈ K.domain from e.symm ▸ hv)]
    exact congrArg (fun z : K.domain => (K.homeomorph z).val) (Subtype.ext e)
  have cf : ContinuousOn F U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let g : U → K.domain := fun z => ⟨j z.val,z.property⟩
    have cg : Continuous g := (cj.comp continuous_subtype_val).subtype_mk _
    exact (continuous_subtype_val.comp (K.homeomorph.continuous.comp cg)).congr
      (fun z => (eq z.val z.property).symm)
  have h0 : F 0 = (x.val,x.val) := (eq 0 hm).trans
    ((congrArg (fun z : K.domain => (K.homeomorph z).val) (Subtype.ext j0)).trans (K.zero_eq x.val))
  refine ⟨F,h0,?_,?_⟩
  · filter_upwards [ho.mem_nhds hm] with z hz
    exact ⟨cf.continuousAt (ho.mem_nhds hz),hz,eq z hz⟩
  have hd : HasFDerivAt (fun z => (u (F z)).val) (L.comp B.toContinuousLinearMap) 0 :=
    (show HasFDerivAt (fun v => (u (fiberImage N K a x.val ha v)).val) L (B 0) by
      rw [map_zero]; exact hl).comp 0 B.hasFDerivAt
  have cp := projectDerivative N x.val c hc x.property u hu hp F
    (cf.continuousAt (ho.mem_nhds hm)) h0 _ hd
  obtain ⟨b,hb,eb⟩ := cp Prod.fst (DDiagonal.projections hP).1 _ he.1 rfl
  obtain ⟨l,hl',el⟩ := cp Prod.snd (DDiagonal.projections hP).2 _ he.2 rfl
  have h : l - b = ContinuousLinearMap.id ℝ (Euclidean d) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sub_apply,el,eb,ContinuousLinearMap.id_apply]
    apply R.injective
    rw [← map_sub]
    exact (hr _).trans ((hq (B v)).trans (LinearEquiv.symm_apply_apply _ _))
  rw [← h]
  exact hl'.sub hb
end Geometry

section Deform
open P202Specs.PrismHomotopy P202Specs.ThomClass
variable {d : ℕ} {M : Type} [TopologicalSpace M]

private def line (t : unitInterval) (a b : Euclidean d) :=
  (1-t.val) • a + t.val • b

private lemma separate (a b m z : Euclidean d)
    (h : ‖b - a - z‖ < ‖z‖) (t : unitInterval) :
    line t m a ≠ line t (z + m) b := by
  intro he
  have e : t.val • (b - a - z) = -z := by
    have e : line t (z + m) b - line t m a = z + t.val • (b - a - z) := by
      unfold line
      simp only [sub_smul, one_smul, smul_add, smul_sub]
      abel
    rw [he,sub_self] at e
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e.symm)
  have hh := congrArg norm e
  rw [norm_smul,Real.norm_of_nonneg t.property.1,norm_neg] at hh
  exact (not_lt_of_ge hh.ge) (lt_of_le_of_lt
    (mul_le_of_le_one_left (norm_nonneg _) t.property.2) h)

private def full (v : Euclidean d) : P202Specs.LocalOrientation.Coordinate d :=
  ⟨v,Set.mem_univ _⟩

/-- Interpolate the two coordinates simultaneously. The difference stays
within a strict error of the input vector off the origin. -/
private lemma deform {S : Manifold d .euclidean M}
    {P : Manifold (d+d) .euclidean (M × M)}
    (N : NormalBundle S P (diag M)) (K : TubularNeighborhood N)
    (c : ModelChart d .euclidean M) (x : c.source)
    (J : localPair (Euclidean d) 0 ⟶ P202Specs.ThomClass.fiberPair N x.val)
    (F : Euclidean d → M × M) (h0 : F 0 = (x.val,x.val))
    (hf : ∀ᶠ z in 𝓝 (0 : Euclidean d), ContinuousAt F z ∧
        ∃ h : (J.map z).val ∈ K.domain, F z = (K.homeomorph ⟨(J.map z).val,h⟩).val)
    (hd : HasFDerivAt (fun z => (c (F z).2).val - (c (F z).1).val)
        (ContinuousLinearMap.id ℝ (Euclidean d)) 0) :
    ∃ (U : Patch (Euclidean d)) (v : U.cut.excised ⟶ chartLocalPair c x)
      (k : U.cut.excised ⟶ slicePair N K x.val),
      v ≫ centered c x = U.cut.inclusion ∧
      k ≫ sliceToFiber N K x.val = U.cut.inclusion ≫ J ∧
      Nonempty (PairHomotopy (v ≫ chartInclusion c x ≫ verticalMap x.val)
        (k ≫ sliceToAmbient N K x.val)) := by
  let m := (c x.val).val
  let a := fun z => (c (F z).1).val
  let b := fun z => (c (F z).2).val
  have hc : ContinuousAt F 0 := hf.self_of_nhds.1
  have h1 : (F 0).1 ∈ c.source := by rw [h0]; exact x.property
  have h2 : (F 0).2 ∈ c.source := by rw [h0]; exact x.property
  have ca : Tendsto a (𝓝 0) (𝓝 m) := by
    have h := (c.continuousAt h1).comp (f := fun z => (F z).1) hc.fst
    have e : a 0 = m := by simp [a,h0,m]
    rw [← e]
    exact continuous_subtype_val.continuousAt.comp h
  have cb : Tendsto b (𝓝 0) (𝓝 m) := by
    have h := (c.continuousAt h2).comp (f := fun z => (F z).2) hc.snd
    have e : b 0 = m := by simp [b,h0,m]
    rw [← e]
    exact continuous_subtype_val.continuousAt.comp h
  have cm : Tendsto (fun z => z+m) (𝓝 0) (𝓝 m) := by
    simpa [Pi.add_def] using (continuous_id.add (continuous_const (y := m))).tendsto 0
  have ct : Continuous (full (d := d)) := continuous_id.subtype_mk _
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((c.open_target.preimage ct).mem_nhds (show m ∈ full ⁻¹' c.target from c.map_source x.property))
  have err : ∀ᶠ z in 𝓝 (0 : Euclidean d), z ≠ 0 → ‖b z - a z - z‖ < ‖z‖ := by
    filter_upwards [(hasFDerivAt_iff_tendsto.mp hd).eventually (gt_mem_nhds zero_lt_one)] with z hz
    intro hne
    simp only [h0,sub_self,sub_zero,ContinuousLinearMap.id_apply] at hz
    exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hne)).mp hz |>.trans_le (mul_one _).le
  have hall := hf.and ((hc.fst.eventually (c.open_source.mem_nhds h1)).and
    ((hc.snd.eventually (c.open_source.mem_nhds h2)).and
    ((ca.eventually (Metric.ball_mem_nhds _ hr)).and
    ((cb.eventually (Metric.ball_mem_nhds _ hr)).and
    ((cm.eventually (Metric.ball_mem_nhds _ hr)).and err)))))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hall
  let U := ballPatch (Euclidean d) δ hδ
  let X := U.cut.excised.space
  let z : X → Euclidean d := fun w => w.val
  have cz : Continuous z := continuous_subtype_val
  have h (w : X) := hsub (show z w ∈ Metric.ball 0 δ from not_not.mp w.property)
  let p : X → M := fun w => c.symm (full (z w + m))
  have hp (w : X) : full (z w + m) ∈ c.target := hs (h w).2.2.2.2.2.1
  have cp : Continuous p := c.continuousOn_symm.comp_continuous
    (ct.comp (cz.add continuous_const)) hp
  have ep (w : X) : c (p w) = full (z w + m) := c.right_inv (hp w)
  let v : U.cut.excised ⟶ chartLocalPair c x := {
    map := TopCat.ofHom ⟨fun w => ⟨p w,c.map_target (hp w)⟩, cp.subtype_mk _⟩
    mapsTo := by
      intro w hw e
      have he := ep w
      rw [show p w = x.val from e] at he
      exact hw (add_right_cancel (show z w + m = 0 + m by
        rw [zero_add]; exact congrArg Subtype.val he.symm)) }
  let k : U.cut.excised ⟶ slicePair N K x.val := {
    map := TopCat.ofHom ⟨fun w => ⟨(J.map (z w)).val,(J.map (z w)).property,(h w).1.2.choose⟩,
      (continuous_subtype_val.comp (J.map.hom.continuous.comp cz)).subtype_mk _⟩
    mapsTo := fun _ hw e => J.mapsTo hw (Subtype.ext e) }
  refine ⟨U,v,k,?_,PairMap.ext _ _ rfl,?_⟩
  · apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro w
    change (c (p w)).val - m = z w
    rw [ep]
    exact add_sub_cancel_right _ _
  let A := fun y : unitInterval × X => full (line y.1 m (a (z y.2)))
  let B := fun y : unitInterval × X => full (line y.1 (z y.2 + m) (b (z y.2)))
  have hA (y : unitInterval × X) : A y ∈ c.target :=
    hs ((convex_ball m r) (Metric.mem_ball_self hr) (h y.2).2.2.2.1
      (sub_nonneg.mpr y.1.property.2) y.1.property.1 (sub_add_cancel _ _))
  have hB (y : unitInterval × X) : B y ∈ c.target :=
    hs ((convex_ball m r) (h y.2).2.2.2.2.2.1 (h y.2).2.2.2.2.1
      (sub_nonneg.mpr y.1.property.2) y.1.property.1 (sub_add_cancel _ _))
  have cf : Continuous (F ∘ z) := continuous_iff_continuousAt.mpr
    (fun w => (h w).1.1.comp cz.continuousAt)
  have c1 : Continuous (a ∘ z) := continuous_subtype_val.comp
    (c.continuousOn.comp_continuous cf.fst fun w => (h w).2.1)
  have c2 : Continuous (b ∘ z) := continuous_subtype_val.comp
    (c.continuousOn.comp_continuous cf.snd fun w => (h w).2.2.1)
  have cA : Continuous A := ct.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul (c1.comp continuous_snd)))
  have cB : Continuous B := ct.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((cz.comp continuous_snd).add continuous_const)).add
      ((continuous_subtype_val.comp continuous_fst).smul (c2.comp continuous_snd)))
  refine ⟨{
    homotopy := {
      toFun := fun y => (c.symm (A y),c.symm (B y))
      continuous_toFun := (c.continuousOn_symm.comp_continuous cA hA).prodMk
        (c.continuousOn_symm.comp_continuous cB hB)
      map_zero_left := ?_
      map_one_left := ?_ }
    preserves := ?_ }⟩
  · intro w
    change (c.symm (A (0,w)),c.symm (B (0,w))) = (x.val,p w)
    simp only [A,B,line,show (0 : unitInterval).val = 0 from rfl,sub_zero,one_smul,zero_smul,add_zero]
    exact Prod.ext (c.left_inv x.property) rfl
  · intro w
    change (c.symm (A (1,w)),c.symm (B (1,w))) = _
    refine Eq.trans ?_ (h w).1.2.choose_spec
    simp only [A,B,line,show (1 : unitInterval).val = 1 from rfl,sub_self,zero_smul,one_smul,zero_add]
    exact Prod.ext (c.left_inv (h w).2.1) (c.left_inv (h w).2.2.1)
  · rintro t w ⟨y,hy⟩
    have e : c.symm (A (t,w.val)) = c.symm (B (t,w.val)) :=
      (congrArg Prod.fst hy).symm.trans (congrArg Prod.snd hy)
    have ee := congrArg c e
    rw [c.right_inv (hA _),c.right_inv (hB _)] at ee
    exact separate _ _ _ _ ((h w.val).2.2.2.2.2.2 w.property) t (congrArg Subtype.val ee)
end Deform

private lemma patchLift {d : ℕ} {M : Type} [TopologicalSpace M]
    (c : ModelChart d .euclidean M) (x : c.source)
    (U : Patch (Euclidean d)) (v : U.cut.excised ⟶ chartLocalPair c x)
    (hv : v ≫ centered c x = U.cut.inclusion)
    (a : relativeHomology ℚ ℚ (chartLocalPair c x) d) :
    ∃ w : relativeHomology ℚ ℚ U.cut.excised d,
      (homQ d).map v w = a ∧
      (homQ d).map U.cut.inclusion w = (homQ d).map (centered c x) a := by
  have : IsIso ((homQ d).map U.cut.inclusion) := DChartSign.patchIso ℚ U d
  obtain ⟨w,hw⟩ := (ConcreteCategory.bijective_of_isIso ((homQ d).map U.cut.inclusion)).2
    ((homQ d).map (centered c x) a)
  refine ⟨w,?_,hw⟩
  have : IsIso ((homQ d).map (centered c x)) := Orientation.centered_iso c x ℚ
  apply (ConcreteCategory.bijective_of_isIso ((homQ d).map (centered c x))).1
  rw [← mapped,hv]
  exact hw

set_option maxHeartbeats 4000000 in
theorem vertical : BDiagonalVerticalSpec.verticalType := by
  intro d M _ _ _ S o _ _ s q _ hq P hP hi _ N D g hr hiD _ e t he ht C y hC hy b hb x p hp a ha
  obtain ⟨K,hK⟩ := (ThomLocal.normalized ℚ hi N (fun _ => by omega) t).1
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  let X : c.source := ⟨x,hx⟩
  obtain ⟨u,hu,ou⟩ := hq c hc X
  obtain ⟨L,_,hE,hL⟩ := hiD
  obtain ⟨E,hE,_,hd⟩ := hE x
  obtain ⟨β,hβ,α,hα,eg⟩ := hL c hc X
  obtain ⟨j,hj,hdual⟩ := ht x
  let A := (OrientationSpec.frame d).symm.trans β
  let J := induced A ≫ upPair D.V x ≫ j
  let R := A.toLinearEquiv.trans (D.e x).symm
  have hJ (v : Euclidean d) : (J.map v).val = ⟨x,R v⟩ := hj (ULift.up (A v))
  have hR (v : TangentSpace P (x,x)) :
      R (N.sourceTangent.fiberCoordinates.equiv c hc x hx ((E v).2 - (E v).1)) =
        BDiagonalSpec.quot N x v := by
    apply (D.e x).injective
    rw [hd]
    let B := N.sourceTangent.fiberCoordinates.equiv c hc x hx
    change D.e x ((D.e x).symm (β ((OrientationSpec.frame d).symm
      (B ((E v).2 - (E v).1))))) = _
    rw [LinearEquiv.apply_symm_apply,hβ,ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (L x) (B.symm_apply_apply _)
  obtain ⟨F,h0,hf,hder⟩ := tubeGerm N hP K hK c hc X J R hJ E hE hR
  obtain ⟨U,v,k,hv,hk,⟨H⟩⟩ := deform N K c X J F h0 hf hder
  obtain ⟨w,hw,hw'⟩ := patchLift c X U v hv u
  have eq : (homQ d).map (verticalMap x) (q.val x) =
      (homQ d).map (k ≫ P202Specs.ThomClass.sliceToAmbient N K x) w := by
    have hh := (P202.PrismHomotopy.relativeHomology ℚ ℚ H d).1
    refine Eq.trans ?_ (congrArg (fun f => f w) hh)
    change _ = (homQ d).map (v ≫ chartInclusion c X ≫ verticalMap x) w
    rw [mapped,hw,mapped,hu]
  have val : ∀ T' : relativeCohomology ℚ ℚ (P202Specs.ThomClass.fiberPair N x) d,
      HEq T' (t.generator x) →
      pairQ _ d T' ((homQ d).map (U.cut.inclusion ≫ J) w) = 1 := by
    intro T' hT
    rw [mapped,hw']
    exact normalValue D.V x j (g x) (e x) (t.generator x) (he x) hdual hr β
      (unitSign (s.sign c hc X)) α hα eg _ ou T' hT
  have h := (ThomLocal.disk ℚ N t C).mpr hC K hK x
  have hfun : (fun σ => (p.val.val σ : ℚ)) =
      (fun σ => (b.val.val (Top03Specs.LocalSingular.postcompose (verticalMap x).map σ) : ℚ)) :=
    funext hp
  change ev (R := ℚ) (fun σ => (p.val.val σ : ℚ)) a = 1
  rw [hfun,evPush]
  exact compareValue hr (verticalMap x) k (U.cut.inclusion ≫ J)
    (P202Specs.ThomClass.sliceToAmbient N K x) (P202Specs.ThomClass.sliceToFiber N K x)
    (q.val x) w eq hk (t.generator x) C h val y.val.val hy b.val.val hb a ha

end JointTopology.BDiagonalVertical
