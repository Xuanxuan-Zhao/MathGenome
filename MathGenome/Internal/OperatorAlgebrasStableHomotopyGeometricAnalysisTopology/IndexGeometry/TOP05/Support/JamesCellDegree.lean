import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesCellDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Connectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesCellDisks

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesCellDegree
open JamesCellDisksSpec JamesSplittingSpec TriangleSpec IndexGeometry.TOP05.Sequential
open JointGeometry.StableExact.Biproducts
open private shiftedTargetIso from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable [Preadditive CatSp]

lemma emptySheets {d : ℕ} [NeZero d] {f : BasedMap (Rim (d+1)) (BallSphere d)}
    (hf : Sheets 0 f) (h : IsCGWH (Rim (d+1))) (k : IsCGWH (BallSphere d)) :
    L.map (freeMap (X := ⟨Rim (d+1), h⟩) (Y := ⟨BallSphere d, k⟩) f) = 0 := by
  obtain ⟨U,_,_,e,_⟩ := hf
  rw [← localizationMap_constant]
  apply congrArg L.map
  apply ObjectProperty.hom_ext
  apply Triangles.free_ext
  intro x
  change f x = (BallSphere d).point
  by_contra hx
  have hm : x ∈ ⋃ i, U i := by rw [e]; exact hx
  obtain ⟨i,_⟩ := Set.mem_iUnion.mp hm
  exact Fin.elim0 i

local instance : HasFiniteBiproducts CatSp := stableHasFiniteBiproducts _
local instance : HasBinaryBiproducts CatSp := hasBinaryBiproducts_of_finite_biproducts _

open Triangles
abbrev D (d : ℕ) := Connectivity.D.{0} d

lemma endZero : Nonempty ((D 0 ⟶ D 0) ≃+ ℤ) := by
  obtain ⟨x,hx⟩ := repZero.{0}
  let e : (D 0 ⟶ D 0) ≃+ (P 0).obj (D 0) :=
    { toEquiv := Equiv.ofBijective _ (hx (D 0))
      map_add' := addEval (P 0) _ x hx (D 0) }
  obtain ⟨a,_⟩ := sphereDegree.{0}.2
  exact ⟨(e.trans ((πfac 0).app sphereSeq).addCommGroupIsoToAddEquiv).trans a⟩

open Preadditive

lemma endInt (d : ℕ) : Nonempty ((D d ⟶ D d) ≃+ ℤ) := by
  induction d with
  | zero => exact endZero
  | succ d ih =>
    obtain ⟨e⟩ := ih
    let E := Connectivity.E.{0}
    have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
    let s : E.functor.obj (D d) ≅ D (d+1) := shiftedTargetIso Connectivity.S d
    let t : (D d ⟶ D d) ≃+ (D (d+1) ⟶ D (d+1)) :=
      { toEquiv := E.fullyFaithfulFunctor.homEquiv.trans (s.homCongr s)
        map_add' := by
          intro f g
          change s.inv ≫ E.functor.map (f+g) ≫ s.hom = _ + _
          rw [Functor.map_add,add_comp,comp_add]
          rfl }
    exact ⟨t.symm.trans e⟩

/-- Composition with an additive generator shows that the identity also generates. -/
lemma scalar {A : CatSp} (e : (A ⟶ A) ≃+ ℤ) :
    Function.Bijective (fun z : ℤ => z • 𝟙 A) := by
  let a := e.symm 1
  have ha (f : A ⟶ A) : e f • a = f := by
    apply e.injective
    rw [map_zsmul,show e a = 1 from e.apply_symm_apply _,smul_eq_mul,mul_one]
  constructor
  · intro i j h
    have h' := congrArg (fun f => e (a ≫ f)) h
    simpa only [comp_zsmul,Category.comp_id,map_zsmul,
      show e a = 1 from e.apply_symm_apply _,smul_eq_mul,mul_one] using h'
  · intro f
    refine ⟨e (a ≫ f),?_⟩
    change e (a ≫ f) • 𝟙 A = f
    calc
      _ = e (a ≫ f) • (e (𝟙 A) • a) := by rw [ha]
      _ = e (𝟙 A) • (a ≫ f) := by rw [smul_comm,ha]
      _ = f := by rw [← zsmul_comp,ha,Category.id_comp]

lemma transport {A B : CatSp} {d : ℕ} (α : A ≅ D d) (β : B ≅ D d)
    (f : A ⟶ B) (m : ℤ) (g : A ≅ B) (h : f = (m : ℤ) • g.hom) :
    ∃ z : ℤ, z.natAbs = m.natAbs ∧ α.inv ≫ f ≫ β.hom = z • 𝟙 (D d) := by
  obtain ⟨e⟩ := endInt d
  let t := α.symm ≪≫ g ≪≫ β
  obtain ⟨u,hu⟩ := (scalar e).2 t.hom
  obtain ⟨v,hv⟩ := (scalar e).2 t.inv
  change u • 𝟙 (D d) = t.hom at hu
  change v • 𝟙 (D d) = t.inv at hv
  have uv : u*v = 1 := by
    apply (scalar e).1
    change (u*v) • 𝟙 (D d) = (1 : ℤ) • 𝟙 (D d)
    simpa only [← hu,← hv,zsmul_comp,comp_zsmul,Category.id_comp,← mul_smul,one_smul]
      using t.inv_hom_id
  have un : u.natAbs = 1 := Nat.eq_one_of_dvd_one
    ⟨v.natAbs, by rw [← Int.natAbs_mul,uv]; rfl⟩
  refine ⟨m*u, by rw [Int.natAbs_mul,un,mul_one],?_⟩
  rw [h,zsmul_comp,comp_zsmul,mul_smul,hu]
  rfl


open SphereDegreeSpec
open private sphereStage_step_bijective from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

abbrev T (i : ℕ) := SphereDegreeSpec.X.{0} i
abbrev F (i : ℕ) := suspensionSpectrum (T i)
abbrev diag (i : ℕ) := stablePiDiagram (F i) (i+2)

/- The free spectrum on stage i+2 has the same suspension steps as the corresponding tail of the sphere. -/
def stepBij (X : BasedSpace.{0}) (l : ℕ) : Prop :=
  Function.Bijective (((piMap (BasedMap.id (suspension X)) (l+1)).comp
    (suspendPi X l)).toAdditive)

omit [Preadditive CatSp] in
lemma steps (i n : ℕ) :
    Function.Bijective ((diag i).map (homOfLE (Nat.le_succ n))) := by
  unfold diag stablePiDiagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  change stepBij ((F i).stage (tailStart (i+2) + n)) (excessDegree (i+2) + n)
  have he : (F i).stage n = T (i+n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg suspension ih
  rw [show tailStart (i+2) = 0 by unfold tailStart; omega, zero_add, he,
    show excessDegree (i+2) = i by unfold excessDegree; omega]
  have h := sphereStage_step_bijective.{0} (i+n)
  unfold stablePiDiagram at h
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  change stepBij (T (i+n)) (excessDegree 0 + (i+n)) at h
  simpa only [show excessDegree 0 = 0 by rfl, zero_add] using h

open private unitAt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree
open JointTopology.Homotopy.HDiskClass.Spec

omit [Preadditive CatSp] in
lemma stageDegree (i : ℕ) :
    ∃ e : (H (k i + 2)).obj (T i).space ≃+ ℤ,
      ∀ g : BasedMap (T i) (T i), ∀ x : SphereDegreeSpec.D.{0}.obj i,
      (piMap g (k i)).toAdditive x =
        e ((H (k i + 2)).map (TopCat.ofHom g.hom) (e.symm 1)) • x := by
  obtain ⟨a,ha,h⟩ := sphereDegree.{0}.2
  obtain ⟨hb,_,e,he⟩ := h i
  refine ⟨e,fun g x => ?_⟩
  let b := (AddEquiv.ofBijective (colimit.ι SphereDegreeSpec.D.{0} i).hom hb).trans a
  let y : SphereDegreeSpec.D.{0}.obj i := Quotient.mk' (q i)
  have by1 : b y = 1 := (congrArg a (unitAt i)).trans ha
  have eq : b x • y = x := by
    apply b.injective
    rw [map_zsmul,by1,smul_eq_mul,mul_one]
  let z := e ((H (k i + 2)).map (TopCat.ofHom g.hom) (e.symm 1))
  have gy : (piMap g (k i)).toAdditive y = z • y := by
    apply b.injective
    rw [map_zsmul,by1,smul_eq_mul,mul_one]
    exact he g
  conv_lhs => rw [← eq]
  rw [map_zsmul,gy,smul_comm,eq]

def acts {X : BasedSpace.{0}} (g : BasedMap X X) (n : ℕ) (z : ℤ) :=
  ∀ x, (piMap g n).toAdditive x = z • x

omit [Preadditive CatSp] in
lemma atStart (i : ℕ) (g : BasedMap (T i) (T i)) (z : ℤ) (h : acts g (k i) z) :
    ∀ x : (diag i).obj 0,
      (stablePiNatTrans (suspensionSpectrumExtension (E := F i) g) (i+2)).app 0 x = z • x := by
  let f := suspensionSpectrumExtension (E := F i) g
  change acts (f.level (tailStart (i+2) + 0)) (excessDegree (i+2) + 0) z
  rw [show tailStart (i+2) = 0 by unfold tailStart; omega,
    show excessDegree (i+2) = k i by unfold k excessDegree; omega]
  exact h


omit [Preadditive CatSp] in
lemma onColimit (i : ℕ) (g : BasedMap (T i) (T i)) (z : ℤ) (h : acts g (k i) z) :
    ∀ x, stablePiMap (suspensionSpectrumExtension (E := F i) g) (i+2) x = z • x := by
  let f := stablePiNatTrans (suspensionSpectrumExtension (E := F i) g) (i+2)
  have aux (n : ℕ) : ∀ x : (diag i).obj n, f.app n x = z • x := by
    induction n with
    | zero => exact atStart i g z h
    | succ n ih =>
      intro x
      obtain ⟨y,rfl⟩ := (steps i n).2 x
      rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply, ih]
      exact map_zsmul _ _ _
  intro x
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{0}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{0, 0} _
  obtain ⟨n,a,y,hy⟩ := Concrete.exists_hom_ι_eq_of_isColimit (diag i) (colimit.isColimit _) x 0
  change colim.map f x = z • x
  rw [← hy]
  exact (ConcreteCategory.congr_hom (colimit.ι_map f n) y).trans
    ((congrArg (colimit.ι (diag i) n) (aux n y)).trans (map_zsmul _ _ _))

/-- Representability detects a scalar by evaluation on the universal element. -/
lemma detect (d : ℕ) (A : Spc) (α : D d ≅ L.obj A)
    (f : A ⟶ A) (z : ℤ) (h : ∀ x, stablePiMap f.hom d x = z • x) :
    L.map f = z • 𝟙 (L.obj A) := by
  obtain ⟨x,hx⟩ := repAll.{0} d
  let b := πfac.{0} d
  let e : (D d ⟶ L.obj A) ≃+ (P d).obj (L.obj A) :=
    { toEquiv := Equiv.ofBijective _ (hx (L.obj A))
      map_add' := addEval (P d) _ x hx (L.obj A) }
  apply (cancel_epi α.hom).mp
  rw [comp_zsmul,Category.comp_id]
  apply e.injective
  rw [map_zsmul]
  apply ((b.app A).addCommGroupIsoToAddEquiv).injective
  rw [map_zsmul]
  change b.hom.app A ((P d).map (α.hom ≫ L.map f) x) =
    z • b.hom.app A ((P d).map α.hom x)
  rw [Functor.map_comp,ConcreteCategory.comp_apply]
  exact (ConcreteCategory.congr_hom (b.hom.naturality f) _).trans (h _)


abbrev free (X : Spaces.Objects.{0}) := L.obj (suspensionSpectrumOf X)
abbrev fm {X Y : Spaces.Objects.{0}} (g : BasedMap X.val Y.val) :
    free X ⟶ free Y := L.map (freeMap (X := X) (Y := Y) g)

omit [Preadditive CatSp] in
lemma fm_comp {X Y Z : Spaces.Objects.{0}} (g : BasedMap X.val Y.val)
    (h : BasedMap Y.val Z.val) :
    fm (X := X) (Y := Y) g ≫ fm (X := Y) (Y := Z) h =
      fm (X := X) (Y := Z) (h.comp g) := by
  unfold fm
  rw [← L.map_comp]
  exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl))

lemma stableStage (i : ℕ) (c : IsCGWH (T i))
    (α : D (i+2) ≅ free ⟨T i,c⟩) :
    ∃ e : (H (k i + 2)).obj (T i).space ≃+ ℤ,
      ∀ g : BasedMap (T i) (T i),
      fm (X := ⟨T i,c⟩) (Y := ⟨T i,c⟩) g =
        e ((H (k i + 2)).map (TopCat.ofHom g.hom) (e.symm 1)) • 𝟙 _ := by
  obtain ⟨e,he⟩ := stageDegree i
  refine ⟨e,fun g => detect (i+2) _ α _ _ ?_⟩
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact onColimit i g _ (he g)


open Topology
open scoped OnePoint
section geometry
omit [Preadditive CatSp]
abbrev V (d : ℕ) := Fin d → ℝ
def Model (d : ℕ) (X : BasedSpace.{0}) : Prop :=
  ∃ e : OnePoint (V d) ≃ₜ X, e ∞ = X.point

lemma quotientModel {d : ℕ} {A : Type} [TopologicalSpace A] [CompactSpace A]
    {X : BasedSpace.{0}} [T2Space X] (p : C(A,X)) (hp : Function.Surjective p)
    (u : V d → A) (hu : IsOpenEmbedding u)
    (hr : ∀ x, x ∈ Set.range u ↔ p x ≠ X.point)
    (hf : ∀ x y, p x ≠ X.point → p x = p y → x = y) : Model d X := by
  have : CompactSpace X := hp.compactSpace p.continuous
  have hq := p.continuous.isClosedMap.isQuotientMap p.continuous hp
  have hn (x) := (hr _).mp (Set.mem_range_self (f := u) x)
  have ho : IsOpenMap (p ∘ u) := by
    intro s hs
    rw [← hq.isOpen_preimage]
    have eq : p ⁻¹' ((p ∘ u) '' s) = u '' s := by
      ext y
      constructor
      · rintro ⟨x,hx,he⟩
        exact ⟨x,hx,hf _ _ (hn x) he⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,rfl⟩
    rw [eq]
    exact hu.isOpenMap s hs
  have hi := IsOpenEmbedding.of_continuous_injective_isOpenMap (p.continuous.comp hu.continuous)
    (fun x _ e => hu.injective (hf _ _ (hn x) e)) ho
  refine ⟨OnePoint.equivOfIsEmbeddingOfRangeEq X.point _ hi.toIsEmbedding ?_,rfl⟩
  ext y
  obtain ⟨x,rfl⟩ := hp y
  constructor
  · rintro ⟨a,h⟩
    exact h ▸ hn a
  · intro h
    obtain ⟨a,rfl⟩ := (hr x).mpr h
    exact ⟨a,rfl⟩

open private inside inside_open inside_range from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
open private sphereIdentityLoop_fibers sphereIdentityLoop_eq_point from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open private cubeOnto sphereT2 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree

lemma stageModel (d : ℕ) (hd : 0 < d) : Model d (sphereSpectrum.{0}.stage d) := by
  have := sphereT2.{0} d
  let b := sphereIdentityLoop.{0} d
  apply quotientModel b.val (cubeOnto d d rfl hd) (inside d) (inside_open d)
  · intro t
    rw [inside_range]
    exact not_congr ⟨GenLoop.boundary b t,sphereIdentityLoop_eq_point d t⟩
  · intro x y h e
    exact (sphereIdentityLoop_fibers d x y e).resolve_right fun a => h (GenLoop.boundary b x a.1)


open JamesCellDisks
lemma ballModel (d : ℕ) [NeZero d] : Model d (BallSphere d) := by
  have := diskCompact d
  have : T2Space (BallSphere d) := JamesCellDisks.sphereT2 d
  let B := Metric.ball (0 : V d) 1
  let j : B → Disk d := Set.inclusion Metric.ball_subset_closedBall
  have hj : IsOpenEmbedding j := by
    exact IsOpenEmbedding.inclusion _ (Metric.isOpen_ball.preimage continuous_subtype_val)
  apply quotientModel (diskMap d) Quotient.mk_surjective (j ∘ Homeomorph.unitBall)
    (hj.comp Homeomorph.unitBall.isOpenEmbedding)
  · intro x
    rw [Set.range_comp,Homeomorph.surjective _ |>.range_eq,Set.image_univ,
      show Set.range j = _ from Set.range_inclusion _,ne_eq,Incidence.disk_base]
    change x.val ∈ B ↔ ¬ ‖x.val‖ = 1
    have hx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
    simpa [B,Metric.mem_ball] using (lt_iff_le_and_ne.trans (and_iff_right hx))
  · intro x y h e
    exact ((Incidence.disk_lift _ h).unique rfl e.symm)

abbrev Round (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1
open SmoothManifolds.SphereCohomology
def puncture {X : Type} [TopologicalSpace X] {d : ℕ} (e : X ≃ₜ Round d) (p : X) :
    {x : X // x ≠ p} ≃ₜ V d :=
  let g := e.trans (metricSphereHomeomorph d).symm
  (g.subtype (fun x => (show x ≠ p ↔ g x ≠ g p from g.injective.ne_iff.symm))).trans
    ((PoleTopology.puncturedHomeomorph d (g p)).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph)

lemma rimRound (d : ℕ) : Nonempty (Rim (d+1) ≃ₜ Round d) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).symm
  let e := L.toHomeomorph
  let A := Metric.closedBall (0 : V (d+1)) 1
  have hc : Convex ℝ (e '' A) := (convex_closedBall _ _).linear_image L.toLinearMap
  have hi : (interior (e '' A)).Nonempty := by
    rw [← e.image_interior,interior_closedBall _ one_ne_zero]
    exact ⟨_,0,Metric.mem_ball_self zero_lt_one,rfl⟩
  obtain ⟨g,_,_,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi
    (((isCompact_closedBall _ _).image e.continuous).isBounded)
  rw [← e.image_frontier,Set.image_image,frontier_closedBall _ one_ne_zero] at hf
  let a : Rim (d+1) ≃ₜ Metric.sphere (0 : V (d+1)) 1 :=
    { toFun := fun x => ⟨x.val.val,by simpa [Metric.mem_sphere] using (show ‖x.val.val‖ = 1 from x.property)⟩
      invFun := fun x => ⟨⟨x.val,Metric.sphere_subset_closedBall x.property⟩,
        by simp [edge]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨a.trans ((e.trans g).subtype fun x => ?_)⟩
  change x ∈ Metric.sphere (0 : V (d+1)) 1 ↔ (e.trans g) x ∈ Round d
  change (e.trans g) '' Metric.sphere (0 : V (d+1)) 1 = Round d at hf
  rw [← hf, (e.trans g).injective.mem_set_image]


lemma rimModel (d : ℕ) : Model d (Rim (d+1)) := by
  obtain ⟨e⟩ := rimRound d
  let X := Rim (d+1)
  have : CompactSpace X := e.symm.surjective.compactSpace e.symm.continuous
  have : T2Space X := inferInstanceAs (T2Space (edge (d+1)))
  let a := (puncture e X.point).symm
  refine ⟨OnePoint.equivOfIsEmbeddingOfRangeEq X.point (Subtype.val ∘ a)
    (IsEmbedding.subtypeVal.comp a.isEmbedding) ?_,rfl⟩
  rw [Set.range_comp,a.surjective.range_eq,Set.image_univ,Subtype.range_val]
  rfl

lemma contract {X : BasedSpace.{0}} {d : ℕ} (h : Model d X) (x : X) :
    ContractibleSpace {y : X // y ≠ x} := by
  obtain ⟨e,_⟩ := h
  let a : OnePoint (V d) ≃ₜ Round d := onePointEquivSphereOfFinrankEq (by simp [V])
  exact (puncture (e.symm.trans a) x).contractibleSpace

end geometry


section localHomology
omit [Preadditive CatSp]
open P202Specs.LocalOrientation P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202.LocalOrientation P202.CompactOrientation HomologicalComplex

abbrev RH (d : ℕ) := relativeHomologyFunctor.{0,0,0} ℤ ℤ (d : ℤ)
abbrev projH (d : ℕ) (Q : Pair.{0}) : (H d).obj Q.space ⟶ (RH d).obj Q :=
  homologyMap (projection (ordinaryFunctor ℤ ℤ) Q) (d : ℤ)

lemma proj_nat {A B : Pair.{0}} (f : A ⟶ B) (d : ℕ) :
    projH d A ≫ (RH d).map f = (H d).map f.map ≫ projH d B := by
  change homologyMap _ _ ≫ homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) _ =
    homologyMap ((ordinaryFunctor ℤ ℤ).map f.map) _ ≫ homologyMap _ _
  rw [← homologyMap_comp,← homologyMap_comp]
  exact congrArg (fun g => homologyMap g (d : ℤ)) (cokernel.π_desc _ _ _)

lemma projIso {d : ℕ} (hd : 2 ≤ d) {X : BasedSpace.{0}} (h : Model d X) (x : X) :
    IsIso (projH d (localPair X x)) := by
  let Q := localPair X x
  have : ContractibleSpace Q.sub := contract h x
  have : Nonempty Q.sub := by obtain ⟨y,_⟩ := (contractible_iff_id_nullhomotopic Q.sub).mp this; exact ⟨y⟩
  let hs := shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ Q)
  have hz := P202.ComplexProjectiveRing.contractible_ordinaryHomology_isZero Q.sub (d : ℤ) (by omega)
  have hw := P202.ComplexProjectiveRing.contractible_ordinaryHomology_isZero Q.sub ((d : ℤ)-1) (by omega)
  have : Mono (projH d Q) := (hs.homology_exact₂ _).mono_g (hz.eq_of_src _ _)
  have : Epi (projH d Q) := (hs.homology_exact₃ (d : ℤ) ((d : ℤ)-1) (by simp)).epi_f (hw.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (projH d Q)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction to the individual points detects a class with finite support. -/
lemma finiteDetect [T2Space X] (d : ℕ) {K : Set X} (hk : K.Finite)
    (a b : SupportedGroup ℤ X K d)
    (h : ∀ x : X, ∀ hx : x ∈ K, restrictPoint ℤ hx d a = restrictPoint ℤ hx d b) :
    a = b := by
  induction K, hk using Set.Finite.induction_on with
  | empty => exact (ModuleCat.isZero_iff_subsingleton.mp (emptySupport_isZero ℤ d)).elim a b
  | @insert x s hx hs ih =>
    apply (supportGluing ℤ {x} s isCompact_singleton hs.isCompact).1 d _ a b
    · exact h x (Or.inl rfl)
    · apply ih
      intro y hy
      rw [restrictPoint_supportLinear,restrictPoint_supportLinear]
      exact h y (Or.inr hy)
    · rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hx)]
      exact emptySupport_isZero ℤ _

lemma openIso [T2Space X] (U : Set X) (ho : IsOpen U) (x : U) (d : ℕ) :
    IsIso ((RH d).map (P202Specs.LocalOrientation.openLocalInclusion U x)) := by
  have e : P202Specs.LocalOrientation.openLocalInclusion U x =
      (openLocalExcisionIso U ho x).hom ≫ (openLocalExcisionData U ho x).inclusion :=
    PairMap.ext _ _ rfl
  rw [e,Functor.map_comp]
  have := excision_integer ℤ (openLocalExcisionData U ho x) d
  infer_instance



lemma miss {Q : Pair.{0}} {x : X} (f : Q ⟶ localPair X x)
    (hf : ∀ y, f.map y ≠ x) (d : ℕ) : (RH d).map f = 0 := by
  let a : Q ⟶ supportedPair Q.space ∅ := ⟨𝟙 _,fun _ _ => by simp [supportedPair]⟩
  let b : supportedPair Q.space ∅ ⟶ localPair X x := ⟨f.map,fun y _ => hf y⟩
  have e : f = a ≫ b := PairMap.ext _ _ rfl
  rw [e,Functor.map_comp,(emptySupport_isZero (M := Q.space) ℤ d).eq_zero_of_src ((RH d).map b),comp_zero]

lemma localProj {K : Set X} {x : X} (hx : x ∈ K) (d : ℕ) :
    projH d (supportedPair X K) ≫ (RH d).map (pointMap hx) = projH d (localPair X x) := by
  rw [proj_nat]
  change (H d).map (𝟙 (TopCat.of X)) ≫ _ = _
  erw [(H d).map_id,Category.id_comp]

/-- Each lifted local class has just one nonzero restriction. -/
lemma liftSum [T2Space X] {m : ℕ} (d : ℕ) (U : Fin m → Set X)
    (x : ∀ i, U i) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {K : Set X} (hk : K = Set.range (fun i => (x i).val))
    (a : ∀ i, localPair (U i) (x i) ⟶ supportedPair X K)
    (ha : ∀ i y, (a i).map y = y.val)
    (t : (H d).obj (TopCat.of X)) (w : ∀ i, LocalGroup ℤ (U i) (x i) d)
    (hw : ∀ i, (RH d).map (P202Specs.LocalOrientation.openLocalInclusion _ (x i)) (w i) =
      projH d (localPair X (x i).val) t) :
    projH d (supportedPair X K) t = ∑ i, (RH d).map (a i) (w i) := by
  apply finiteDetect d (hk.symm ▸ Set.finite_range _)
  intro y hy
  obtain ⟨i,rfl⟩ := show y ∈ Set.range (fun i => (x i).val) from hk ▸ hy
  rw [map_sum,Finset.sum_eq_single i]
  · change (RH d).map (pointMap hy) _ = (RH d).map (pointMap hy) _
    erw [← ConcreteCategory.comp_apply,localProj,← hw,
      ← ConcreteCategory.comp_apply,← Functor.map_comp]
    have he : P202Specs.LocalOrientation.openLocalInclusion _ (x i) = a i ≫ pointMap hy := by
      apply PairMap.ext
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      exact fun z => (ha i z).symm
    rw [he]
  · intro j _ hji
    change (RH d).map (pointMap hy) _ = _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,miss]
    · rfl
    · intro z e
      have hz : z.val = (x i).val := (ha j z).symm.trans e
      exact Set.disjoint_left.mp (hd hji) z.property (hz.symm ▸ (x i).property)
  · simp


local notation "incL" => P202Specs.LocalOrientation.openLocalInclusion

lemma sheetIso [T2Space Y] {U : Set X} {V : Set Y} (ho : IsOpen V)
    (e : U ≃ₜ V) (x : U) (y : Y) (he : (e x).val = y)
    (g : localPair U x ⟶ localPair Y y) (hg : ∀ t : U, g.map t = (e t).val) (d : ℕ) :
    IsIso ((RH d).map g) := by
  subst y
  have eq : g = (localPairIsoOfHomeomorph e x).hom ≫ incL _ (e x) :=
    PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext hg))
  rw [eq,Functor.map_comp]
  have := openIso V ho (e x) d
  infer_instance

/-- The sheet symmetry need only be homotopic to the identity on the ambient space. -/
lemma move [T2Space X] (d : ℕ) (f : C(X,Y)) {y : Y} {U V : Set X} (hv : IsOpen V)
    (x : U) (z : V) (gx : localPair U x ⟶ localPair Y y) (gz : localPair V z ⟶ localPair Y y)
    (hx : ∀ t : U, gx.map t = f t.val) (hz : ∀ t : V, gz.map t = f t.val)
    (e : X ≃ₜ X) (he : ContinuousMap.Homotopic (ContinuousMap.id _) ⟨e,e.continuous⟩)
    (huv : e '' U = V) (hef : ∀ t ∈ U, f (e t) = f t) (hex : e x.val = z.val)
    (t : (H d).obj (TopCat.of X)) (a : LocalGroup ℤ U x d) (b : LocalGroup ℤ V z d)
    (ha : (RH d).map (incL _ x) a = projH d (localPair X x.val) t)
    (hb : (RH d).map (incL _ z) b = projH d (localPair X z.val) t) :
    (RH d).map gx a = (RH d).map gz b := by
  let E : localPair X x.val ⟶ localPair X z.val :=
    ⟨TopCat.ofHom ⟨e,e.continuous⟩,fun s h k => h (e.injective (k.trans hex.symm))⟩
  let l : C(U,V) := ⟨fun s => ⟨e s.val,huv ▸ Set.mem_image_of_mem e s.property⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let r : localPair U x ⟶ localPair V z :=
    ⟨TopCat.ofHom l,fun s h k => h (Subtype.ext (e.injective
      ((congrArg Subtype.val (show l s = z from k)).trans hex.symm)))⟩
  have eq : gx = r ≫ gz := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro s
    exact (hx s).trans ((hef s.val s.property).symm.trans (hz (l s)).symm)
  have sq : r ≫ incL _ z = incL _ x ≫ E := PairMap.ext _ _ rfl
  have idE : (H d).map E.map = 𝟙 ((H d).obj (TopCat.of X)) :=
    ((P202.PrismHomotopy.homology ℤ ℤ (f := 𝟙 (TopCat.of X)) (g := E.map) he.some d).1.symm).trans
      ((H d).map_id _)
  rw [eq,Functor.map_comp,ConcreteCategory.comp_apply]
  apply congrArg ((RH d).map gz)
  have := openIso V hv z d
  apply ((ConcreteCategory.isIso_iff_bijective _).mp this).1
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp,sq,Functor.map_comp,
    ConcreteCategory.comp_apply,ha,← ConcreteCategory.comp_apply,proj_nat,idE,Category.id_comp,hb]
  rfl

/-- For a nonempty family of sheets, top homology acts by the sheet count times an isomorphism. -/
lemma sumAction {M N : BasedSpace.{0}} [T2Space M] [T2Space N]
    {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (hmM : Model d M) (hmN : Model d N)
    (f : BasedMap M N) (U : Fin m → Set M)
    (ho : ∀ i, IsOpen (U i)) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (cov : (⋃ i, U i) = {x | f x ≠ N.point})
    (charts : ∀ i, ∃ e : U i ≃ₜ {y : N // y ≠ N.point}, ∀ x, (e x).val = f x.val)
    (symm : ∀ i j, ∃ e : M ≃ₜ M,
      ContinuousMap.Homotopic (ContinuousMap.id _) ⟨e,e.continuous⟩ ∧
      e '' U i = U j ∧ ∀ x ∈ U i, f (e x) = f x) :
    ∃ b : (H d).obj M.space ≅ (H d).obj N.space,
      ∀ t, (H d).map (TopCat.ofHom f.hom) t = (m : ℤ) • b.hom t := by
  classical
  obtain ⟨p,hp⟩ := id hmN
  let V : Set N := {y | y ≠ N.point}
  let y : V := ⟨p (↑(0 : JamesCellDegree.V d) : OnePoint _), fun h =>
    OnePoint.coe_ne_infty _ (p.injective (h.trans hp.symm))⟩
  choose e he using charts
  let x (i) := (e i).symm y
  have ex (i) : e i (x i) = y := (e i).apply_symm_apply _
  have hit (i) (s : U i) : f s.val = y.val ↔ s = x i := by
    rw [← he,← Subtype.ext_iff,← ex i,(e i).injective.eq_iff]
  let K : Set M := {s | f s = y.val}
  have hk : K = Set.range (fun i => (x i).val) := by
    ext s
    constructor
    · intro h
      have u : s ∈ ⋃ i, U i := by rw [cov]; exact (show f s = y.val from h).trans_ne y.property
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp u
      exact ⟨i,congrArg Subtype.val ((hit i ⟨s,hi⟩).mp h).symm⟩
    · rintro ⟨i,rfl⟩
      exact (hit i _).mpr rfl
  let a (i) : localPair (U i) (x i) ⟶ supportedPair M K :=
    ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun s h k => h ((hit i s).mp k)⟩
  let q : supportedPair M K ⟶ localPair N y.val := ⟨TopCat.ofHom f.hom,fun _ h => h⟩
  let g (i) := a i ≫ q
  have ig (i) : IsIso ((RH d).map (g i)) :=
    sheetIso (V := V) isOpen_compl_singleton (e i) (x i) y.val
      (congrArg Subtype.val (ex i)) _ (fun t => (he i t).symm) d
  have ia (i) := openIso _ (ho i) (x i) d
  have ip (i) := projIso hd hmM (x i).val
  have iq := projIso hd hmN y.val
  let b (i) := asIso (projH d (localPair M (x i).val)) ≪≫
    (asIso ((RH d).map (incL _ (x i)))).symm
  let j : Fin m := ⟨0,hm⟩
  refine ⟨b j ≪≫ asIso ((RH d).map (g j)) ≪≫ (asIso (projH d (localPair N y.val))).symm,fun t => ?_⟩
  let w (i) := (b i).hom t
  have hw (i) : (RH d).map (incL _ (x i)) (w i) = projH d (localPair M (x i).val) t := by
    unfold w b
    simp only [Iso.trans_hom,asIso_hom,Iso.symm_hom,asIso_inv,← ConcreteCategory.comp_apply,
      Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  have same (i) : (RH d).map (g i) (w i) = (RH d).map (g j) (w j) := by
    obtain ⟨r,hr,hrU,hrf⟩ := symm i j
    apply move d f.hom (ho j) (x i) (x j) (g i) (g j) (fun _ => rfl) (fun _ => rfl)
      r hr hrU hrf _ t _ _ (hw i) (hw j)
    let s : U j := ⟨r (x i).val,hrU ▸ Set.mem_image_of_mem r (x i).property⟩
    exact congrArg Subtype.val ((hit j s).mp
      ((hrf _ (x i).property).trans ((hit i _).mpr rfl)))
  have hs := liftSum d U x dis hk a (fun _ _ => rfl) t w hw
  have eq : projH d (localPair N y.val) ((H d).map (TopCat.ofHom f.hom) t) =
      (m : ℤ) • (RH d).map (g j) (w j) := by
    have hn := ConcreteCategory.congr_hom (proj_nat q d) t
    refine hn.symm.trans ?_
    change (RH d).map q (projH d (supportedPair M K) t) = _
    rw [hs,map_sum]
    calc
      _ = ∑ _i : Fin m, (RH d).map (g j) (w j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
        exact same i
      _ = _ := by simp
  apply ((ConcreteCategory.isIso_iff_bijective _).mp iq).1
  rw [eq,map_zsmul]
  simp only [Iso.trans_hom,asIso_hom,Iso.symm_hom,asIso_inv,ConcreteCategory.comp_apply]
  erw [← ConcreteCategory.comp_apply (inv _) (projH _ _),IsIso.inv_hom_id]
  rfl

end localHomology

def pointed {X Y : BasedSpace.{0}} (e : X ≃ₜ Y) (h : e X.point = Y.point) : BasedMap X Y :=
  ⟨⟨e,e.continuous⟩,h⟩

def freeIso {X Y : Spaces.Objects.{0}} (e : X.val ≃ₜ Y.val) (h : e X.val.point = Y.val.point) :
    free X ≅ free Y where
  hom := fm (X := X) (Y := Y) (pointed e h)
  inv := fm (X := Y) (Y := X) (pointed e.symm (e.symm_apply_eq.mpr h.symm))
  hom_inv_id := by
    rw [fm_comp]
    unfold fm
    rw [← L.map_id]
    exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun x => e.symm_apply_apply x))
  inv_hom_id := by
    rw [fm_comp]
    unfold fm
    rw [← L.map_id]
    exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun x => e.apply_symm_apply x))

omit [Preadditive CatSp] in
lemma absAction {A : ModuleCat.{0} ℤ} (e : A ≃+ ℤ) (a : A ≅ A) :
    (e (a.hom (e.symm 1))).natAbs = 1 := by
  let y := e.symm 1
  let v := e (a.inv y)
  have eq : v • y = a.inv y := by
    apply e.injective
    rw [map_zsmul,show e y = 1 from e.apply_symm_apply _,smul_eq_mul,mul_one]
  have he : v * e (a.hom y) = 1 := by
    rw [← smul_eq_mul,← map_zsmul,← map_zsmul,eq,← ConcreteCategory.comp_apply,a.inv_hom_id]
    exact e.apply_symm_apply _
  exact Nat.eq_one_of_dvd_one ⟨v.natAbs,by rw [mul_comm,← Int.natAbs_mul,he]; rfl⟩

omit [Preadditive CatSp] in
lemma conjugate {X Y Z : BasedSpace.{0}} {d m : ℕ}
    (g : BasedMap Z X) (f : BasedMap X Y) (l : BasedMap Y Z)
    (u : Z.space ≅ X.space) (v : Y.space ≅ Z.space)
    (hu : u.hom = TopCat.ofHom g.hom) (hv : v.hom = TopCat.ofHom l.hom)
    (b : (H d).obj X.space ≅ (H d).obj Y.space)
    (hb : ∀ t, (H d).map (TopCat.ofHom f.hom) t = (m : ℤ) • b.hom t)
    (e : (H d).obj Z.space ≃+ ℤ) :
    (e ((H d).map (TopCat.ofHom ((l.comp f).comp g).hom) (e.symm 1))).natAbs = m := by
  let a := (H d).mapIso u ≪≫ b ≪≫ (H d).mapIso v
  have he : TopCat.ofHom ((l.comp f).comp g).hom = u.hom ≫ TopCat.ofHom f.hom ≫ v.hom := by
    rw [hu,hv]
    rfl
  erw [he,Functor.map_comp,Functor.map_comp,ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply,hb,map_zsmul,map_zsmul,smul_eq_mul,Int.natAbs_mul]
  change _ * (e (a.hom (e.symm 1))).natAbs = m
  rw [absAction,mul_one,Int.natAbs_natCast]

/-- Compare both models with a sphere spectrum stage and allow independent stable coordinates. -/
lemma fromStage (i : ℕ) (X Y : Spaces.Objects.{0}) (α : free X ≅ D (i+2)) (β : free Y ≅ D (i+2))
    (hX : Model (i+2) X.val) (hY : Model (i+2) Y.val)
    (m : ℕ) (f : BasedMap X.val Y.val)
    (b : (H (i+2)).obj X.val.space ≅ (H (i+2)).obj Y.val.space)
    (hb : ∀ t, (H (i+2)).map (TopCat.ofHom f.hom) t = (m : ℤ) • b.hom t) :
    ∃ z : ℤ, z.natAbs = m ∧ α.inv ≫ fm (X := X) (Y := Y) f ≫ β.hom = z • 𝟙 (D (i+2)) := by
  have mt : Model (i+2) (T i) := by
    unfold T SphereDegreeSpec.X
    rw [show tailStart 0 + i = i+2 by simp [tailStart,Nat.add_comm]]
    exact stageModel _ (by omega)
  obtain ⟨r,hr⟩ := mt
  obtain ⟨a,ha⟩ := hX
  obtain ⟨c,hc⟩ := hY
  let Z : Spaces.Objects.{0} := ⟨T i, sphereSeq.property _⟩
  let u := r.symm.trans a
  let v := c.symm.trans r
  have hu : u (T i).point = X.val.point := by
    change a (r.symm _) = _
    rw [← hr,r.symm_apply_apply,ha]
  have hv : v Y.val.point = (T i).point := by
    change r (c.symm _) = _
    rw [← hc,c.symm_apply_apply,hr]
  let A := freeIso (X := Z) (Y := X) u hu
  let B := freeIso (X := Y) (Y := Z) v hv
  let g : BasedMap (T i) X.val := pointed u hu
  let l : BasedMap Y.val (T i) := pointed v hv
  have stage := stableStage i Z.property (α.symm ≪≫ A.symm)
  rw [show k i = i by simp [k,excessDegree]] at stage
  obtain ⟨e,he⟩ := stage
  let z := e ((H (i+2)).map (TopCat.ofHom ((l.comp f).comp g).hom) (e.symm 1))
  have hz : z.natAbs = m := conjugate g f l (TopCat.isoOfHomeo u) (TopCat.isoOfHomeo v)
    rfl rfl b hb e
  let q := fm (X := X) (Y := Y) f
  have eq : A.hom ≫ q ≫ B.hom = z • 𝟙 (free Z) := by
    change fm (X := Z) (Y := X) g ≫ fm (X := X) (Y := Y) f ≫ fm (X := Y) (Y := Z) l = _
    rw [fm_comp,fm_comp]
    exact he _
  have eq' : q = z • (A.symm ≪≫ B.symm).hom := by
    apply (cancel_epi A.hom).mp
    apply (cancel_mono B.hom).mp
    rw [Category.assoc,eq,comp_zsmul,zsmul_comp]
    simp
  obtain ⟨w,hw,hw'⟩ := transport α β q z _ eq'
  exact ⟨w,hw.trans hz,hw'⟩

omit [Preadditive CatSp] in
theorem result : JamesCellDegreeSpec.result := by
  intro p d _ hd m f hf h k S hs α β
  have hS : S = Connectivity.S := by cases S; cases hs; rfl
  subst S
  by_cases hm : m = 0
  · subst m
    refine ⟨0,rfl,?_⟩
    rw [emptySheets hf,zero_comp,comp_zero,zero_smul]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hd
  have : T2Space (Rim (i+2+1)) := inferInstanceAs (T2Space (edge _))
  have : T2Space (BallSphere (i+2)) := JamesCellDisks.sphereT2 _
  obtain ⟨U,ho,dis,cov,charts,symm⟩ := hf
  obtain ⟨b,hb⟩ := sumAction hd (Nat.pos_of_ne_zero hm) (rimModel _) (ballModel _) f U ho dis cov charts symm
  exact fromStage i ⟨_,h⟩ ⟨_,k⟩ α β (rimModel _) (ballModel _) m f b hb

end IndexGeometry.TOP05.JamesCellDegree
