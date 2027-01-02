import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_A6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.EvenFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringClassification

noncomputable section
namespace IndexGeometry.TOP08.FramedKernel
open scoped Manifold unitInterval ContDiff Classical Topology
open GEO12 MiddleSpec NormalMapSpec PDSpec IntersectionSpec FramedKernelSpec
open P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open Quadratic (Lambda Q project bar epsilon bar_mul bar_bar)
open MiddleImmersion
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem representatives : FramedKernelSpec.representatives := by
  intro k hk he Z _ A R hc Y _ _ p hp U g n a ha
  obtain ⟨S,c,deg,pos,_⟩ := representWithData R p (by omega) hc hp a ha
  let d : Fin n → Core S.P R.M Z R.f := fun i =>
    ⟨(first R.f p).comp (c i).u, p.comp (c i).disk,
      fun x y => congrArg p ((c i).centre x y), (projectCore R p (c i)).rim⟩
  obtain ⟨w,pw,hw⟩ := EvenFrame.framed hk he R S n d pos
  choose v H hv using fun i => liftMove R.f p hp (c i).u (w i).u (hw i).1.choose
  refine ⟨S,w,v,pw,fun i => ⟨fun x => ?_,?_,(hw i).2⟩⟩
  · exact (congrArg (first R.f p) ((H i).apply_one x).symm).trans
      ((hv i 1 x).trans ((hw i).1.choose.apply_one x))
  · cases k with
    | zero => omega
    | succ j => exact homotopicPush _ _ (H i) (deg i)

open P202.Topology in
theorem identification : FramedKernelSpec.identification := by
  intro k hk Z _ A R hc Y _ _ p hp b
  let := basePathConnected p hp
  let := sourcePathConnected R.f (k:=k) (by omega) hc
  let := R.compact
  let U := CoveringSpec.Pull R.f p
  let := (liftProperties R.f p (by omega : 3 ≤ k) hc hp).2.1
  let := (Covering.manifold R.M.model R.M).1
  have can := (Covering.manifold R.M.model R.M).2.2.2 b
  let := can.1
  have hq := Covering.pullCovering R.f
    ((coveringBridge _ _ p).mpr ⟨hp,surj R.f p hc hp⟩)
  have hd : Covering (down (b:=b)) := can.2.1.1
  obtain ⟨u,hu⟩ := hq.1 b
  obtain ⟨v,hv⟩ := hd.1 b
  let q : PointedMap U R.M u b := ⟨first R.f p,hu⟩
  let d : PointedMap (Total b) R.M v b := ⟨⟨down,(covering_to_library hd).continuous⟩,hv⟩
  suffices q.induced.range = d.induced.range by
    obtain ⟨e,_,he⟩ := (CoveringClassification.pointedIsomorphismCriterion
      U (Total b) R.M u v b q d hq hd).mp this
    exact ⟨e,he⟩
  have trivial {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {x : X}
      (t : PointedMap X R.M x b) : t.induced.range = ⊥ := by
    apply bot_unique
    rintro _ ⟨g,rfl⟩
    rw [Subsingleton.elim g 1,map_one]
    exact one_mem _
  exact (trivial q).trans (trivial d).symm

variable {k : ℕ} {M P : Manifold} {b : M}

lemma value_iff {L : Pairing b k} (he : Even k)
    {s : Q (Pi1 M b) k →+ RingAt b}
    (hs : ∀ a, s (project k a) = a + epsilon (Pi1 M b) k * bar a)
    (x : Chain b k) (q : Q (Pi1 M b) k) :
    Value L x q ↔ L x x = s q := by
  have e : epsilon (Pi1 M b) k = 1 := he.neg_one_pow
  constructor
  · rintro ⟨a,rfl,h⟩
    rw [hs,e,one_mul,h]
  · intro h
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (Quadratic.relations _ _) q
    exact ⟨a,rfl,h.trans ((hs a).trans (by rw [e,one_mul]))⟩

open Intersections in
theorem quadratic : FramedKernelSpec.quadratic := by
  intro M _ b k he h o
  refine ⟨comparison M b o k k h,?_⟩
  rintro D L ⟨hd,laws,_,dual⟩
  have eq : D = deck := funext fun g => ContinuousMap.ext (hd g)
  subst D
  have herm (x y) (hx : cycle x) (hy : cycle y) : L y x = bar (L x y) := by
    obtain ⟨φ,hφ⟩ := (dual x hx).1
    obtain ⟨ψ,hψ⟩ := (dual y hy).1
    apply MonoidAlgebra.coeff_injective
    ext g
    have hb : (bar (L x y)).coeff g = (L x y).coeff g⁻¹ :=
      Finsupp.mapDomain_equiv_apply (f:=Equiv.inv _) (L x y).coeff g
    rw [hb,(dual x hx).2 _ hφ _ hy,(dual y hy).2 _ hψ _ hx,inv_inv]
    have r := translatedReciprocity (IntersectionReciprocity.swap M b o k k h)
      y x hy hx φ ψ hφ hψ g
    rw [pow_mul,he.neg_one_pow,one_pow,one_mul] at r
    exact r
  obtain ⟨s,hs,inj⟩ := Quadratic.symmetrizeProof (Pi1 M b) k
  have e : epsilon (Pi1 M b) k = 1 := he.neg_one_pow
  have iv := inj e
  have val := value_iff (L:=L) he hs
  intro x hx q hq
  have eq := (val x q).mp hq
  refine ⟨?_,?_,?_⟩
  · intro y hy hxy t
    rw [val,← (laws x x hx hx).1 y y hy hy hxy hxy,eq,iv.eq_iff,eq_comm]
  · intro y hy t ht
    have c := cycle_add hx hy
    refine ⟨c,(val _ _).mpr ?_⟩
    rw [(laws x (x+y) hx c).2.1 y hy,(laws x x hx hx).2.2.1 y hy,
      (laws y x hy hx).2.2.1 y hy,herm x y hx hy,eq,(val _ _).mp ht,
      map_add,map_add,hs,e,one_mul]
    abel
  · intro a
    refine ⟨cycle_right hx a,?_⟩
    rintro v rfl
    apply (val _ _).mpr
    rw [(laws x x hx hx).2.2.2,eq,hs,hs,e,one_mul,one_mul,bar_mul,bar_mul,bar_bar,
      mul_add,add_mul,mul_assoc]
    simp only [mul_assoc]

section SphereOrientation
open TOP05.BordismSpec Module NormalSpec NormalBundles
open Set
variable (S : Sphere k) (hk : 3 ≤ k)

def orientedColumns (x : S.P) (a : Frame S.P x) :=
  let e := LinearEquiv.ofBijective _ (thickening_bijective S hk x)
  let w := finSumFinEquiv.trans (finCongr (show S.P.dim+k=2*k by rw [S.dim,two_mul]))
  ((a.prod (Pi.basisFun ℝ (Fin k))).map e).reindex w

def sphereOrientation : GEO12.Orientation S.P where
  sign x a := polarity ((Pi.basisFun ℝ _).toMatrix (orientedColumns S hk x a)).det
  unit x a := by unfold polarity; split <;> simp
  change x a b := by
    let A := orientedColumns S hk x a
    let B := orientedColumns S hk x b
    let w := finSumFinEquiv.trans (finCongr (show S.P.dim+k=2*k by rw [S.dim,two_mul]))
    have eq : (A.toMatrix B).submatrix w w =
        Matrix.fromBlocks (a.toMatrix b) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext i j
      cases i <;> cases j <;>
        simp [A,B,orientedColumns,w,Matrix.submatrix_apply,Basis.toMatrix_apply,
          Matrix.one_apply,Pi.single_apply]
    have de : (A.toMatrix B).det = (a.toMatrix b).det := by
      rw [← Matrix.det_submatrix_equiv_self w,eq,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
    rw [← Basis.toMatrix_mul_toMatrix (Pi.basisFun ℝ _) A B,Matrix.det_mul,
      pol_mul (nz _ _) (nz _ _),de,mul_comm]
    rfl
  continuous U _ b hb := by
    rw [continuousOn_iff_continuous_domRestrict]
    let D := fun x : U => (Pi.basisFun ℝ _).toMatrix (orientedColumns S hk x.val (b x.val))
    have c : Continuous D := by
      apply continuous_matrix
      intro i j
      let w := finSumFinEquiv.trans (finCongr (show S.P.dim+k=2*k by rw [S.dim,two_mul]))
      obtain ⟨l,rfl⟩ := w.surjective j
      cases l with
      | inl l =>
        have ct := (hb l).continuousOn.comp_continuous continuous_subtype_val
          (fun x : U => x.property)
        have h := (continuous_apply i).comp ((continuous_radial S hk).comp
          (ct.prodMk (continuous_const (y:=(0 : V k)))))
        simpa [D,orientedColumns,w,Basis.toMatrix_apply,← thickening_apply,Function.comp_def] using h
      | inr l =>
        have ct : Continuous (fun x : U => (⟨x.val,0⟩ : TangentBundle S.P.model S.P)) :=
          (Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_subtype_val
        have h := (continuous_apply i).comp ((continuous_radial S hk).comp
          (ct.prodMk (continuous_const (y:=(Pi.basisFun ℝ (Fin k)) l))))
        simpa [D,orientedColumns,w,Basis.toMatrix_apply,← thickening_apply,Function.comp_def] using h
    exact continuous_iff_continuousAt.mpr fun x =>
      (pol_cont (show (D x).det ≠ 0 from nz _ _)).comp (f:=fun z => (D z).det)
        c.matrix_det.continuousAt
end SphereOrientation

section Generator
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation JointTopology.DiskSpec
open private JointTopology.DiskProduct.represents_iff from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

lemma generator_sign {X : Type} [TopologicalSpace X] {j : ℕ}
    (z : Absolute (TopCat.of X) (j+1))
    (gen : ∀ a, ∃! m : ℤ, m • z = a)
    (c : cycles (X:=TopCat.of X) ∅ (j+1)) (x : X)
    (u : LocalGroup ℤ X x (j+1)) (hu : IsGenerator ℤ u)
    (rep : Represents ℤ (localPair X x) c.val u) : cls c = z ∨ cls c = -z := by
  obtain ⟨m,hm,_⟩ := gen (cls c)
  obtain ⟨d,hd⟩ := (nullCycles (X:=TopCat.of X) ∅ (j+1)).mkQ_surjective z
  change cls d = z at hd
  have null : c - m • d ∈ nullCycles (X:=TopCat.of X) ∅ (j+1) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change cls (c - m • d) = 0
    change cls c - m • cls d = 0
    rw [hd,hm,sub_self]
  obtain ⟨v,hv⟩ := null
  obtain ⟨w,rfl⟩ := (emptyProjection (TopCat.of X) (j+2)).2 v
  have eq : boundary ℤ ℤ (TopCat.of X) (j+1) w = c.val - m • d.val := by
    apply (emptyProjection (TopCat.of X) (j+1)).1
    exact (congrArg (fun l => l.hom w)
      ((projection (chainFunctor ℤ ℤ) ⟨TopCat.of X,∅⟩).comm (j+2) (j+1))).symm.trans hv
  let T := localPair X x
  let K := ordinary ℤ ℤ T
  have hd0 : K.d (↑(j+1 : ℕ)) ((↑(j+1 : ℕ) : ℤ)-1) (rel ℤ T d.val) = 0 := by
    rw [show (↑(j+1 : ℕ) : ℤ)-1 = j by omega]
    have r := JointTopology.DiskProduct.rel_boundary ℤ T j d.val
    erw [absoluteCycle d] at r
    simpa [rel] using r
  let y := P202Specs.SpheresDisks.classOf ℤ K _ _ hd0
  have ry : Represents ℤ T d.val y := ⟨hd0,rfl⟩
  have um : u = m • y := by
    apply (ModuleCat.mono_iff_injective (K.homologyι (↑(j+1 : ℕ)))).mp inferInstance
    rw [map_zsmul,(JointTopology.DiskProduct.represents_iff ℤ).mp rep,(JointTopology.DiskProduct.represents_iff ℤ).mp ry]
    apply sub_eq_zero.mp
    have r := JointTopology.DiskProduct.rel_boundary ℤ T (j+1) w
    erw [eq] at r
    have e := congrArg (fun v => K.pOpcycles (↑(j+1 : ℕ)) v) r
    erw [← ModuleCat.comp_apply,HomologicalComplex.d_pOpcycles] at e
    let l := (K.pOpcycles (↑(j+1 : ℕ))).hom.comp
      (((projection (ordinaryFunctor ℤ ℤ) T).f (↑(j+1 : ℕ))).hom.comp
        (ordinaryNonnegativeIso ℤ ℤ T.space (j+1)).inv.hom)
    have el : l (c.val - m • d.val) = 0 := e.symm
    rw [map_sub,map_zsmul] at el
    exact el
  have hu : Function.Bijective (fun n : ℤ => n • u) := by
    simp only [← Int.cast_smul_eq_zsmul ℤ,Int.cast_id]
    exact hu
  obtain ⟨n,hn⟩ := hu.2 y
  change n • u = y at hn
  have mn : m*n = 1 := hu.1 (by change (m*n) • u = (1:ℤ) • u; rw [mul_smul,hn,one_smul,← um])
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one n mn) with e|e <;>
    simp [← hm,e]
end Generator

section Smooth
open Intersections
open IntersectionFundamental (triv coord)
open Set Filter
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma approximateSplitting [CompactSpace P]
    (D : P → W →L[ℝ] E k) (c : Continuous D) (sur : ∀ x, Function.Surjective (D x)) :
    ∃ F : P → E k →L[ℝ] W, ContMDiff P.model 𝓘(ℝ,E k →L[ℝ] W) ∞ F ∧
      ∀ x, Function.Injective ((D x).comp (F x)) := by
  let ident := ContinuousLinearMap.id ℝ (E k)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (ContinuousLinearMap.isOpen_injective.mem_nhds
      (show Function.Injective ident from fun _ _ h => h))
  let B := Metric.ball ident r
  let t := fun x => {L : E k →L[ℝ] W | (D x).comp L ∈ B}
  have cv (x) : Convex ℝ (t x) := by
    exact (convex_ball ident r).linear_preimage
      (show (E k →L[ℝ] W) →ₗ[ℝ] E k →L[ℝ] E k from
        { toFun := (D x).comp
          map_add' := by intros; ext; simp
          map_smul' := by intros; ext; simp })
  suffices ∃ g : C^∞⟮P.model, P; 𝓘(ℝ,E k →L[ℝ] W), E k →L[ℝ] W⟯, ∀ x, g x ∈ t x by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,g.contMDiff,fun x => sub (hg x)⟩
  apply exists_contMDiffMap_forall_mem_convex_of_local_const P.model cv
  intro x
  obtain ⟨a,ha⟩ := (D x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (sur x))
  let l := a.toContinuousLinearMap
  have h : (D x).comp l = ident := ContinuousLinearMap.ext fun v => DFunLike.congr_fun ha v
  have ct : Continuous (fun y => (D y).comp l) := c.clm_comp continuous_const
  exact ⟨l,ct.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [h]; exact Metric.mem_ball_self hr))⟩

lemma verticalField (A : MultiJet.Motion M) (f : P → M) (hf : Smooth P M f)
    (g : P → A.V) (hg : ContMDiff P.model 𝓘(ℝ,A.V) ∞ g) :
    ContMDiff P.model (M.model.prod 𝓘(ℝ,E M.dim)) ∞
      (fun x => (⟨f x,vert A (f x) (g x)⟩ : TangentBundle M.model M)) := by
  intro x
  let e := triv (f x)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply (e.contMDiffAt_iff (e.mem_source.mpr hx)).mpr
  refine ⟨hf x,?_⟩
  apply ((vert_smooth A f hf x (f x) hx).clm_apply (hg x)).congr_of_eventuallyEq
  filter_upwards [(hf x).continuousAt (e.open_baseSet.mem_nhds hx)] with y hy
  exact (e.continuousLinearMapAt_apply_of_mem (R:=ℝ) hy _).symm

lemma smoothFrame [CompactSpace P] (f : C(P,Total b))
    (hf : Immersion P M (baseMap f)) (hi : range (baseMap f) ⊆ M.model.interior M)
    (h : P.dim+P.dim=M.dim)
    (D : P → E M.dim →ₗ[ℝ] E P.dim)
    (cd : ∀ g : P → E M.dim,
      Continuous (fun x => (⟨baseMap f x,g x⟩ : TangentBundle M.model M)) →
      Continuous (fun x => D x (g x)))
    (onto : ∀ x, Function.Surjective (D x))
    (zero : ∀ x v, D x (derivative f x v) = 0) : ∃ V, Framing f V := by
  obtain ⟨A,ha⟩ := MultiJet.Motion.of_compact (isCompact_range hf.1.continuous) hi
  let B x := ((D x).toContinuousLinearMap).comp (vert A (baseMap f x))
  have cb : Continuous B := continuous_clm_apply.mpr fun v =>
    cd _ (verticalField A _ hf.1 (fun _ => v) contMDiff_const).continuous
  have hb (x) : Function.Surjective (B x) := (onto x).comp
    (MultiJet.Motion.vertical (A.regular_near (hi (mem_range_self x))
      (ha _ (mem_range_self x))).self_of_nhds)
  obtain ⟨F,cF,hF⟩ := approximateSplitting B cb hb
  let N x := (vert A (baseMap f x)).comp (F x)
  refine ⟨fun i x => N x (Pi.single i 1),fun i =>
    verticalField A _ hf.1 _ (cF.clm_apply contMDiff_const),fun x => ?_⟩
  let L := (derivative f x).toLinearMap.coprod (N x).toLinearMap
  have inj : Function.Injective L := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ eq
    change derivative f x v + N x w = derivative f x v' + N x w' at eq
    have e := congrArg (D x) eq
    rw [map_add,map_add,zero,zero,zero_add,zero_add] at e
    have ew : w = w' := hF x e
    subst w'
    exact Prod.ext (hf.2 x (add_right_cancel eq)) rfl
  have bij : Function.Bijective L :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [E,Module.finrank_prod,h]) (f:=L)).mp inj⟩
  have exp (w : E P.dim) : ∑ i, w i • N x (Pi.single i 1) = N x w := by
    simp_rw [← map_smul,← map_sum]
    congr 1
    ext i
    simp [Pi.single_apply]
  simp_rw [exp]
  exact bij

lemma transverseDet (h : P.dim+P.dim=M.dim)
    (A B : E P.dim →L[ℝ] E M.dim)
    (sur : ∀ z, ∃ v w, A v - B w = z) : (block h A B).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro z
  obtain ⟨v,w,rfl⟩ := sur z
  let e := finSumFinEquiv.trans (finCongr h)
  refine ⟨Sum.elim v (-w) ∘ e.symm,?_⟩
  rw [block_cols,Matrix.submatrix_mulVec_equiv]
  simp [e,Function.comp_def,IntersectionFundamental.mat,
    LinearMap.toMatrix'_mulVec,sub_eq_add_neg]
  exact map_neg B w
end Smooth

section Counting
open Intersections
open SheetCharts (innerChart)
open private Intersections.interior_of_closed from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
open P202Specs.SingularChains
lemma fundamental_sign {X : Type} [TopologicalSpace X] (hk : 0 < k)
    (z : Absolute (TopCat.of X) k) (gen : ∀ a, ∃! m : ℤ, m • z = a)
    (c : Cn X k) (hc : cycle c) (x : X)
    (u : P202Specs.LocalOrientation.LocalGroup ℤ X x k)
    (hu : P202Specs.LocalOrientation.IsGenerator ℤ u)
    (rep : JointTopology.DiskSpec.Represents ℤ (P202Specs.LocalOrientation.localPair X x) c u) :
    ∃ d : cycles (X:=TopCat.of X) ∅ k, cls d = z ∧ (d.val = c ∨ d.val = -c) := by
  cases k with
  | zero => omega
  | succ j =>
    have h : boundary ℤ ℤ (TopCat.of X) j c = 0 := hc j
    let d : cycles (X:=TopCat.of X) ∅ (j+1) := ⟨c,by
      change LocalSpec.Singular.π (TopCat.of X) ∅ j (boundary ℤ ℤ (TopCat.of X) j c) = 0
      rw [h,map_zero]⟩
    rcases generator_sign z gen d x u hu rep with e|e
    · exact ⟨d,e,Or.inl rfl⟩
    · exact ⟨-d,show -cls d = z by rw [e,neg_neg],Or.inr rfl⟩

lemma sphereCycle (hp : GEO12.Closed P) (hk : 0 < P.dim) (x : P) (o : GEO12.Orientation P)
    (z : Absolute (space P) P.dim) (gen : ∀ a, ∃! m : ℤ, m • z = a) :
    ∃ c : Cn P P.dim, cycle c ∧ (∀ y, Weight c y (innerChart y) (chartSign o y)) ∧
      ∃ d : cycles (X:=space P) ∅ P.dim, cls d = z ∧ (d.val = c ∨ d.val = -c) := by
  obtain ⟨c,hc,w⟩ := fundamentalCycle hp o
  have hx (y : P) : y ∈ (innerChart y).source :=
    ⟨mem_extChartAt_source _,ModelWithCorners.isInteriorPoint_iff.mp (Intersections.interior_of_closed hp y)⟩
  let a := fun y : P => IntersectionFundamental.asChart (innerChart y)
  let A : P202Specs.LocalOrientation.Manifold P.dim P :=
    ⟨inferInstance,inferInstance,Set.univ,fun y => ⟨a y,Set.mem_univ _,hx y⟩⟩
  let t : ℤˣ := if 0 < o.sign x (Pi.basisFun ℝ (Fin P.dim)) then 1 else -1
  have e : chartSign o x = t.val := by unfold chartSign t; split <;> rfl
  have g := IntersectionFundamental.value_gen A (a x) ⟨x,hx x⟩
  refine ⟨c,hc,w,fundamental_sign hk z gen c hc x _ ?_
    ((IntersectionFundamental.weight_iff _ (hx x) _ c).mp (w x))⟩
  rw [← Int.cast_smul_eq_zsmul ℤ,Int.cast_id,e]
  exact (P202.LocalOrientation.generator_smul_unit ℤ t _).mpr g

lemma negCycle {X : Type} [TopologicalSpace X] {c : Cn X k} (hc : cycle c) :
    cycle (-c) := by
  intro j
  rw [map_neg,hc j,neg_zero]

lemma negDiag {D : Pi1 M b → C(Total b,Total b)} {L : Pairing b k}
    (hl : Laws D L) {x} (hx : cycle x) : L (-x) (-x) = L x x := by
  have hn := negCycle hx
  have hz := cycle_add hx hn
  rw [add_neg_cancel] at hz
  have e := (hl x (-x) hx hn).2.1 (-x) hn
  have e' := (hl x x hx hx).2.2.1 (-x) hn
  have u := (hl 0 (-x) hz hn).2.1 0 hz
  have v := (hl x 0 hx hz).2.2.1 0 hz
  rw [zero_add,eq_comm,add_eq_left] at u v
  rw [add_neg_cancel,u] at e
  rw [add_neg_cancel,v,add_comm] at e'
  exact add_left_cancel (e.symm.trans e')

lemma countGenerator [ConnectedSpace M] (hp : GEO12.Closed P) (hk : 0 < P.dim) (x : P)
    (h : P.dim+P.dim=M.dim) (he : Even P.dim) (o : GEO12.Orientation M) (u : GEO12.Orientation P)
    (z : Absolute (space P) P.dim) (gen : ∀ a, ∃! m : ℤ, m • z = a)
    (f : C(P,Total b)) (hi : Set.range f ⊆ interiorLift b)
    (hf : Immersion P M (baseMap f)) (fr : ∃ V, Framing f V)
    (ht : ∀ x y, x ≠ y → baseMap f x = baseMap f y →
      (block h (derivative f x) (derivative f y)).det ≠ 0)
    (hn : ∀ x y z, baseMap f x = baseMap f y → baseMap f x = baseMap f z →
      x = y ∨ x = z ∨ y = z) :
    ∃ d : cycles (X:=space P) ∅ P.dim,
      cls d = z ∧ cycle d.val ∧ Counted h o f u (imageChain f d.val) := by
  obtain ⟨c,hc,w,d,hd,ed⟩ := sphereCycle hp hk x u z gen
  obtain ⟨V,hV⟩ := fr
  obtain ⟨r,hr,ord,a,ha⟩ := doublePointOrders h f hp hf ht
  refine ⟨d,hd,?_,⟨r,a,hr,ord,ha⟩,?_⟩
  · rcases ed with e|e <;> rw [e]
    exact hc
    exact negCycle hc
  rintro D L ⟨_,laws,cnt,_⟩ s l ⟨hs,os,hl⟩
  refine ⟨_,rfl,?_⟩
  have eq := selfIntersection h o u f V ⟨0,hk⟩ hp hi hf hV ht hn hc w laws cnt s hs os l hl
  dsimp only at eq
  rw [show epsilon (Pi1 M b) P.dim = 1 from he.neg_one_pow,one_mul] at eq
  rcases ed with e|e
  · rw [e]; exact eq
  · rw [e]
    have ne : imageChain f (-c) = -imageChain f c := map_neg _ _
    rw [ne,negDiag laws (cycle_image f hc)]
    exact eq
end Counting

section Position
lemma positionSingle {n : ℕ} (a : Fin n → P → M) (hp : Position P M a) (i : Fin n)
    (f : C(P,Total b)) (hf : baseMap f = a i) (h : P.dim+P.dim=M.dim) :
    Immersion P M (baseMap f) ∧ Set.range f ⊆ interiorLift b ∧
    (∀ x y, x ≠ y → baseMap f x = baseMap f y →
      (block h (derivative f x) (derivative f y)).det ≠ 0) ∧
    (∀ x y z, baseMap f x = baseMap f y → baseMap f x = baseMap f z →
      x = y ∨ x = z ∨ y = z) := by
  refine ⟨hf.symm ▸ (hp.1 i).1,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    change baseMap f x ∈ M.model.interior M
    rw [hf]
    exact (hp.1 i).2 x
  · intro x y ne eq
    apply transverseDet
    let z : Fin 2 → Fin n × P := ![(i,x),(i,y)]
    have inj : Function.Injective z := by
      intro j l
      fin_cases j <;> fin_cases l <;> simp [z,ne,Ne.symm ne]
    rw [hf] at eq
    have same (j l) : a (z j).1 (z j).2 = a (z l).1 (z l).2 := by
      fin_cases j <;> fin_cases l <;> simp [z,eq]
    unfold derivative
    rw [hf]
    exact hp.2.1 z inj same
  · intro x y z xy xz
    by_contra! hn
    let w : Fin 3 → Fin n × P := ![(i,x),(i,y),(i,z)]
    have inj : Function.Injective w := by
      intro j l
      fin_cases j <;> fin_cases l <;>
        simp [w,hn.1,hn.2.1,hn.2.2,Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2]
    rw [hf] at xy xz
    apply hp.2.2 w inj
    intro j l
    fin_cases j <;> fin_cases l <;> simp [w,← xy,← xz]

lemma countWithIndex [ConnectedSpace M] (hp : GEO12.Closed P) (hk : 0 < k)
    (dim : P.dim = k) (x : P) (h : P.dim+P.dim=M.dim) (he : Even k)
    (o : GEO12.Orientation M) (u : GEO12.Orientation P)
    (z : Absolute (space P) k) (gen : ∀ a, ∃! m : ℤ, m • z = a)
    (f : C(P,Total b)) (hi : Set.range f ⊆ interiorLift b)
    (hf : Immersion P M (baseMap f)) (fr : ∃ V, Framing f V)
    (ht : ∀ x y, x ≠ y → baseMap f x = baseMap f y →
      (block h (derivative f x) (derivative f y)).det ≠ 0)
    (hn : ∀ x y z, baseMap f x = baseMap f y → baseMap f x = baseMap f z →
      x = y ∨ x = z ∨ y = z) :
    ∃ d : cycles (X:=space P) ∅ k, cls d = z ∧ cycle d.val ∧
      Counted h o f u (imageChain f (dim.symm ▸ d.val : Cn P P.dim)) := by
  subst k
  exact countGenerator hp hk x h he o u z gen f hi hf fr ht hn
end Position

open private MiddleTangentAdjustment.coordinates from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleTangentAdjustment
open private EvenNormalTransition.splittingExists from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.EvenNormalTransition

/-- Project first onto the actual columns, then onto the normal factor
of the radial splitting. These continuous coordinates suffice for finding
a smooth transverse frame for the push-off. -/
lemma pushFrame {m : ℕ} (hk : 4 ≤ m+1)
    {Z : TopCat.{0}} {A : NormalSpec.Oriented Z} (R : Representative (2*(m+1)) A)
    (S : Sphere (m+1)) (c : Core S.P R.M Z R.f)
    (ext : Extends hk R S c) {b : R.M} (f : C(S.P,Total b))
    (ef : baseMap f = c.u) (hf : Immersion S.P R.M (baseMap f))
    (hi : Set.range f ⊆ interiorLift b) : ∃ V, Framing f V := by
  let := S.closed.1
  obtain ⟨⟨r,⟨T⟩⟩,hT⟩ := ext
  obtain ⟨L,_,act,_,tangent⟩ := hT r T
  obtain ⟨C,cc,inv,_⟩ := MiddleTangentAdjustment.coordinates L
    (continuous_clm_apply.mpr fun v => act.1.comp (continuous_id.prodMk continuous_const))
    (fun x => (act.2 x).1)
  have imm : Immersion S.P R.M c.u := ef ▸ hf
  obtain ⟨s⟩ := EvenNormalTransition.splittingExists (R:=R) (S:=S) (c:=c) imm (by omega)
  let flat := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)
  let re : E (m+1) ≃ₗ[ℝ] E S.P.dim :=
    LinearEquiv.ofFinrankEq _ _ (by simp [E,S.dim])
  let J x := NormalSpec.derivative R.M R.b.emb (c.u x)
  let D x := re.toLinearMap.comp (flat.toLinearMap.comp
    ((s.B x).comp ((C x).comp (J x))))
  have eq (x v w) : re (flat (s.B x (C x (L x (radial S (by omega) x v w))))) = re w := by
    rw [inv,s.normal]
    rfl
  apply smoothFrame f hf _ (by rw [S.dim,R.dim,two_mul]) D
  · intro g cg
    rw [ef] at cg
    have cj : Continuous (fun x => J x (g x)) :=
      continuousOn_univ.mp (NormalBundles.derivCont R.b.regular c.u Set.univ g cg.continuousOn)
    exact re.toContinuousLinearEquiv.continuous.comp (flat.continuous.comp
      (s.contB.comp (continuous_id.prodMk (cc.comp (continuous_id.prodMk cj)))))
  · intro x y
    obtain ⟨w,rfl⟩ := re.surjective y
    have mem : L x (radial S (by omega) x 0 w) ∈ Set.range (J x) := by
      rw [show Set.range (J x) = Set.range (L x) from (act.2 x).2.symm]
      exact Set.mem_range_self _
    obtain ⟨v,hv⟩ := mem
    refine ⟨v,?_⟩
    change re (flat (s.B x (C x (J x v)))) = re w
    rw [hv,eq]
  · intro x v
    unfold derivative
    rw [ef]
    have h := eq x v 0
    rw [tangent,map_zero] at h
    exact h
  · rintro _ ⟨x,rfl⟩
    exact hi (Set.mem_range_self x)

theorem diagonal : FramedKernelSpec.diagonal := by
  intro k hk he Z A R _ S n c pos i ext b f ef
  have h : S.P.dim+S.P.dim=R.M.dim := by rw [S.dim,R.dim,two_mul]
  obtain ⟨hf,hi,ht,hn⟩ := positionSingle (fun j => (c j).u) pos i f (funext ef) h
  have fr : ∃ V, Framing f V := by
    cases k with
    | zero => omega
    | succ m => exact pushFrame hk R S (c i) ext f (funext ef) hf hi
  have ne : Pi.single (0 : Fin (k+1)) (1:ℝ) ∈ Set.range S.e := by
    rw [S.image]
    simp [Pi.single_apply]
  obtain ⟨x,_⟩ := ne
  exact ⟨sphereOrientation S (by omega),countWithIndex S.closed (by omega : 0 < k)
    S.dim x h he R.o _ S.z S.generator f hi hf fr ht hn⟩

end IndexGeometry.TOP08.FramedKernel

namespace IndexGeometry.TOP08.FramedKernel
open GEO12 MiddleSpec NormalMapSpec PDSpec IntersectionSpec FramedKernelSpec
open MiddleImmersion Intersections
open P202Specs.SingularChains P202Specs.RelativeSingularChains CategoryTheory
open P202.Topology.MappingCylinder JointTopology.Homotopy.HRel.Spec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma imageComparison {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] {k : ℕ} (hk : 0 < k)
    (v : C(X,Y)) (e : C(Y,W)) (d : cycles (X:=TopCat.of X) ∅ k)
    (a : cycles (X:=TopCat.of Y) ∅ k) (hd : cycle d.val)
    (hv : degreeOne (TopCat.ofHom v) (cls d) (cls a)) :
    homologous (imageChain (e.comp v) d.val) (imageChain e a.val) := by
  cases k with
  | zero => omega
  | succ j =>
    let y : cycles (X:=TopCat.of Y) ∅ (j+1) := ⟨imageChain v d.val,by
      change LocalSpec.Singular.π _ _ j (boundary ℤ ℤ (TopCat.of Y) j _) = 0
      have hz : boundary ℤ ℤ (TopCat.of Y) j (imageChain v d.val) = 0 := cycle_image v hd j
      rw [hz,map_zero]⟩
    have eq : cls y = cls a := (compareAbsolute (TopCat.of Y) j).injective
      ((compareNatural (TopCat.ofHom v) d y rfl).symm.trans ((degreeIff _ _ _).mp hv))
    have null : y - a ∈ nullCycles (X:=TopCat.of Y) ∅ (j+1) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact sub_eq_zero.mpr eq
    obtain ⟨u,hu⟩ := null
    obtain ⟨w,rfl⟩ := (emptyProjection (TopCat.of Y) (j+2)).2 u
    have hw : boundary ℤ ℤ (TopCat.of Y) (j+1) w = imageChain v d.val - a.val := by
      apply (emptyProjection (TopCat.of Y) (j+1)).1
      exact (congrArg (fun l => l.hom w)
        ((projection (chainFunctor ℤ ℤ) ⟨TopCat.of Y,∅⟩).comm (j+2) (j+1))).symm.trans hu
    refine ⟨imageChain e w,?_⟩
    have co : imageChain (e.comp v) d.val = imageChain e (imageChain v d.val) := by
      unfold imageChain chainMap
      change (((chainFunctor ℤ ℤ).map (TopCat.ofHom v ≫ TopCat.ofHom e)).f (j+1)).hom _ = _
      rw [Functor.map_comp]
      rfl
    have comm := congrArg (fun l => l.hom w) ((chainMap ℤ ℤ (TopCat.ofHom e)).comm (j+2) (j+1))
    rw [co]
    refine comm.trans ?_
    change ((chainMap ℤ ℤ (TopCat.ofHom e)).f (j+1)).hom
      (boundary ℤ ℤ (TopCat.of Y) (j+1) w) = _
    rw [hw,map_sub]

/-- Transport a counted representative to an arbitrary cycle in the same
kernel class. Every choice of orderings yields its unique refinement. -/
lemma transportCount {M P : Manifold} [ConnectedSpace M] {b : M}
    {Y : Type} [TopologicalSpace Y] {k : ℕ} (hk : 0 < k) (he : Even k)
    (dim : P.dim = k) (h : k+k=M.dim) (o : GEO12.Orientation M)
    (v : C(P,Y)) (e : C(Y,JointTopology.Homotopy.HCover.Spec.Total b))
    (d : cycles (X:=space P) ∅ k) (a : cycles (X:=TopCat.of Y) ∅ k)
    (hd : cycle d.val) (ha : cycle a.val)
    (hv : degreeOne (TopCat.ofHom v) (cls d) (cls a))
    (u : GEO12.Orientation P)
    (count : Counted (by rw [dim]; exact h) o (e.comp v) u
      (imageChain (e.comp v) (dim.symm ▸ d.val : Cn P P.dim)))
    {D L} (data : PairData (b:=b) h o D L) :
    ∃! q, Value L (imageChain e a.val) q := by
  subst k
  obtain ⟨r,l,orders⟩ := count.1
  have value := count.2 D L data r l orders
  have uniq := ((quadratic M b _ he h o).2 D L data _ (cycle_image _ hd) _ value).1
    _ (cycle_image _ ha) (imageComparison hk v e d a hd hv)
  exact ⟨_,(uniq _).mpr rfl,fun t ht => (uniq t).mp ht⟩

theorem kernelValue {k : ℕ} (hk : 4 ≤ k) (he : Even k)
    {Z : TopCat.{0}} [ConnectedSpace Z] {A : NormalSpec.Oriented Z}
    (R : Representative (2*k) A) [ConnectedSpace R.M]
    (hc : relativeConnected k (Set.range (bottom R.f)))
    {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (p : C(Y,Z))
    (hp : IsCoveringMap p) (b : R.M)
    (e : CoveringSpec.Pull R.f p ≃ₜ JointTopology.Homotopy.HCover.Spec.Total b)
    (heq : ∀ x, down (e x) = x.val.1)
    (a : cycles (X:=TopCat.of (CoveringSpec.Pull R.f p)) ∅ k)
    (ker : degreeOne (TopCat.ofHom (second R.f p)) (cls a) 0)
    {D L} (data : PairData (b:=b) (show k+k=R.M.dim by rw [R.dim,two_mul]) R.o D L) :
    ∃! q, Value L (imageChain (⟨e,e.continuous⟩ : C(_, _)) a.val) q := by
  have ha : cycle a.val := by
    intro j
    by_cases h : (ComplexShape.down ℕ).Rel k j
    · change j+1 = k at h
      subst k
      exact absoluteCycle a
    · rw [(complex ℤ ℤ _).shape _ _ h]
      rfl
  obtain ⟨S,c,v,pos,rep⟩ := representatives hk he R hc Y p hp 1 (fun _ => cls a) (fun _ => ker)
  obtain ⟨rim,deg,ext⟩ := rep 0
  let E := (⟨e,e.continuous⟩ : C(CoveringSpec.Pull R.f p,JointTopology.Homotopy.HCover.Spec.Total b))
  obtain ⟨u,d,hd,cy,count⟩ := diagonal hk he R S 1 c pos 0 ext b (E.comp (v 0))
    (fun x => (heq _).trans (rim x))
  rw [← hd] at deg
  exact transportCount (by omega) he S.dim _ R.o (v 0) E d a cy ha deg u count data

end IndexGeometry.TOP08.FramedKernel
