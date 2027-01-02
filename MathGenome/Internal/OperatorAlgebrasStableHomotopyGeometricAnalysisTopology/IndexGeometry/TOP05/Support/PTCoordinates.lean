import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTCoordinates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StructuredZero
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result4_2

noncomputable section
open Set Filter Topology
open scoped OnePoint unitInterval
-- Normal vector properness and labeled collapses
namespace IndexGeometry.TOP05.Result44
open BordismSpec Result41Spec StructuredZeroSpec Result44Spec
open FramedCollapseSpec (S SmoothNear)

variable {G : StructureGroup} {n m r q d l : ℕ} {X Y : TopCat.{0}} {K L : Labels}
namespace NormalMap

variable {B : Type} [TopologicalSpace B] {A : B → Datum G r d q}

abbrev Total (A : B → Datum G r d q) := {p : B × V d // p.2 ∈ (A p.1).normal}

def vector (A : B → Datum G r d q) (p : Total A) : V q :=
  ((A p.val.1).iso ⟨p.val.2,p.property⟩).val

def graph (A : B → Datum G r d q) (p : Total A) := (p.val.1, vector A p)

def basisOp {S : Submodule ℝ (V d)} (b : Module.Basis (Fin r) ℝ S) : V r →L[ℝ] V d :=
  (S.subtype.comp b.equivFun.symm.toLinearMap).toContinuousLinearMap

lemma basisOp_cont {S : B → Submodule ℝ (V d)}
    (b : ∀ x, Module.Basis (Fin r) ℝ (S x))
    (hb : ∀ i, Continuous (fun x => (b x i).val)) :
    Continuous (fun x => basisOp (b x)) := by
  rw [continuous_clm_apply]
  intro v
  have e (x : B) : basisOp (b x) v = ∑ i, v i • (b x i).val := by
    change (S x).subtype ((b x).equivFun.symm v) = _
    rw [Module.Basis.equivFun_symm_apply,map_sum]
    simp
  simp_rw [e]
  exact continuous_finsetSum _ fun i _ => (continuous_const (y := v i)).smul (hb i)

lemma basisOp_inj {S : Submodule ℝ (V d)} (b : Module.Basis (Fin r) ℝ S) :
    Function.Injective (basisOp b) :=
  Subtype.val_injective.comp b.equivFun.symm.injective

lemma basisOp_map {S : Submodule ℝ (V d)} {T : Submodule ℝ (V q)}
    (b : Module.Basis (Fin r) ℝ S) (i : S ≃ₗ[ℝ] T) (v : S) :
    basisOp (b.map i) (b.equivFun v) = (i v).val := by
  change (((b.map i).equivFun.symm (b.equivFun v)) : T).val = _
  have eq : (b.map i).equivFun.symm (b.equivFun v) = i (b.equivFun.symm (b.equivFun v)) := by
    rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply,map_sum]
    simp [Module.Basis.map_apply]
  rw [eq,LinearEquiv.symm_apply_apply]

section
variable (left : ∀ {i j : ℕ}, (V i →L[ℝ] V j) → V j →L[ℝ] V i)
    (inv : ∀ {i j : ℕ} {F : V i →L[ℝ] V j}, Function.Injective F → ∀ w, left F (F w) = w)
    (cont : ∀ {D : Type} [TopologicalSpace D] {i j : ℕ} {F : D → V i →L[ℝ] V j},
      Continuous F → (∀ x, Function.Injective (F x)) → Continuous (fun x => left (F x)))
include inv cont

lemma vector_cont (hA : Family A) : Continuous (vector A) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨U,o,m,b,c,t,_⟩ := hA p.val.1
  let W := {w : Total A | w.val.1 ∈ U}
  have op : IsOpen W := o.preimage (continuous_fst.comp continuous_subtype_val)
  let j : W → U := fun w => ⟨w.val.val.1,w.property⟩
  have cj : Continuous j :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let e := fun x : U => (b x).map (A x.val).iso
  have ce := basisOp_cont e t
  have cl := cont (basisOp_cont b c) (fun x => basisOp_inj (b x))
  let f (w : W) := basisOp (e (j w)) (left (basisOp (b (j w))) w.val.val.2)
  have cf : Continuous f := (ce.comp cj).clm_apply ((cl.comp cj).clm_apply
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have ef : vector A ∘ (Subtype.val : W → Total A) = f := by
    funext w
    let v : (A (j w).val).normal := ⟨w.val.val.2,w.val.property⟩
    have eq : basisOp (b (j w)) ((b (j w)).equivFun v) = w.val.val.2 :=
      congrArg Subtype.val ((b (j w)).equivFun.symm_apply_apply v)
    unfold f
    rw [← eq,inv (basisOp_inj _)]
    exact (basisOp_map (b (j w)) _ v).symm
  apply (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p,m⟩)).mp
  rw [ef]
  exact cf.continuousAt

lemma graph_closed [T2Space B] (hA : Family A) : IsClosedMap (graph A) := by
  have cg : Continuous (graph A) :=
    (continuous_fst.comp continuous_subtype_val).prodMk (vector_cont left inv cont hA)
  intro Z hZ
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,w⟩ hx
  obtain ⟨U,o,m,b,c,t,_⟩ := hA x
  let e := fun y : U => (b y).map (A y.val).iso
  have cl := cont (basisOp_cont e t) (fun y => basisOp_inj (e y))
  let j : U × V q → B × V q := fun y => (y.1.val,y.2)
  have oj : IsOpenEmbedding j := o.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let L (y : U × V q) := left (basisOp (e y.1)) y.2
  have cL : Continuous L := (cl.comp continuous_fst).clm_apply continuous_snd
  let R : U × V q → Total A := fun y =>
    ⟨(y.1.val,basisOp (b y.1) (L y)),((b y.1).equivFun.symm (L y)).property⟩
  have cR : Continuous R := ((continuous_subtype_val.comp continuous_fst).prodMk
    (((basisOp_cont b c).comp continuous_fst).clm_apply cL)).subtype_mk _
  have eq : j ⁻¹' (graph A '' Z) = R ⁻¹' Z ∩ {y | graph A (R y) = j y} := by
    ext y
    constructor
    · rintro ⟨⟨⟨a,u⟩,hu⟩,hz,hg⟩
      obtain ⟨⟨d,hd⟩,v⟩ := y
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hg
      let z : U := ⟨a,hd⟩
      let l : (A a).normal := ⟨u,hu⟩
      have eq : L (z,vector A ⟨(a,u),hu⟩) = (b z).equivFun l := by
        change left (basisOp (e z)) ((A a).iso l).val = _
        rw [← basisOp_map (b z) (A a).iso l]
        exact inv (basisOp_inj _) _
      have er : R (z,vector A ⟨(a,u),hu⟩) = ⟨(a,u),hu⟩ := by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change basisOp (b z) (L _) = u
        rw [eq]
        exact congrArg Subtype.val ((b z).equivFun.symm_apply_apply l)
      exact ⟨(congrArg (fun p => p ∈ Z) er).mpr hz,congrArg (graph A) er⟩
    · rintro ⟨h,k⟩
      exact ⟨_,h,k⟩
  have closed : IsClosed (j ⁻¹' (graph A '' Z)) := by
    rw [eq]
    exact (hZ.preimage cR).inter (isClosed_eq (cg.comp cR) oj.continuous)
  let y : U × V q := (⟨x,m⟩,w)
  have hm : y ∈ (j ⁻¹' (graph A '' Z))ᶜ := hx
  have hn := closed.isOpen_compl.mem_nhds hm
  exact mem_of_superset (oj.isOpenMap.image_mem_nhds hn) (image_preimage_subset j (graph A '' Z)ᶜ)

lemma vector_proper [CompactSpace B] [T2Space B] (hA : Family A) : IsProperMap (vector A) := by
  have cg : Continuous (graph A) :=
    (continuous_fst.comp continuous_subtype_val).prodMk (vector_cont left inv cont hA)
  have hi : Function.Injective (graph A) := by
    rintro ⟨⟨x,u⟩,hu⟩ ⟨⟨y,v⟩,hv⟩ e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    have eq : (⟨u,hu⟩ : (A x).normal) = ⟨v,hv⟩ := (A x).iso.injective (Subtype.ext h)
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val eq))
  have emb := IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨cg,hi,graph_closed left inv cont hA⟩
  exact isProperMap_snd_of_compactSpace.comp emb.isProperMap
end

lemma extend_at_pole {N T Z : Type} [TopologicalSpace N] [TopologicalSpace T]
    [TopologicalSpace Z] [T2Space T] [T2Space N] (e : Z ≃ₜ OnePoint T)
    (u : T → V q) (cu : Continuous u) (b : Z) (eb : e b = ∞)
    (F : N → Z) (cf : Continuous F) (v : N → V q) (hv : IsProperMap v)
    (read : ∀ x, ∃ t : T, e (F x) = ↑t ∧ u t = v x) :
    ∃ g : C(OnePoint N,Z), g ∞ = b ∧ ∀ x : N, g ↑x = F x := by
  choose f hf he using read
  have c : Continuous f := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    ((e.continuous.comp cf).congr hf)
  have p : IsProperMap f := isProperMap_of_comp_of_t2 c cu (by
    rw [show u ∘ f = v from funext he]; exact hv)
  have cm := OnePoint.continuous_map c (by
    rw [coclosedCompact_eq_cocompact,coclosedCompact_eq_cocompact]
    simp only [hasBasis_cocompact.tendsto_right_iff, ← mem_preimage, eventually_mem_set, preimage_compl]
    exact fun K hk => (p.isCompact_preimage hk).compl_mem_cocompact)
  exact ⟨⟨e.symm ∘ OnePoint.map f,e.symm.continuous.comp cm⟩,
    e.symm_apply_eq.mpr eb.symm,fun x => e.symm_apply_eq.mpr (hf x).symm⟩

open CollapseSpec (collapse)
lemma from_normal {A : Cycle G n X} (c : ℝ) (hc : 0 < c) (ho : IsOpenEmbedding (tube A c))
    (cc : Continuous (collapse (tube A c)))
    (hi : ∀ p, CollapseSpec.inverse (tube A c) (tube A c p) = ↑p)
    (he : ∀ x, x ∉ range (tube A c) → CollapseSpec.inverse (tube A c) x = ∞)
    (g : C(OnePoint (Normal A), Target G A.r A.q X))
    (gb : g ∞ = (Target G A.r A.q X).point)
    (gr : ∀ p : Normal A, Reads (g ↑p) (A.data p.val.1).plane
      (vector A.data p) (A.label p.val.1)) :
    ∃ f : Map G A.r A.q A.d X, Collapse A f := by
  refine ⟨⟨⟨g ∘ collapse (tube A c), g.continuous.comp cc⟩,gb⟩,rfl,rfl,rfl,c,hc,ho,?_,?_⟩
  · intro p
    refine ⟨_,HEq.rfl,?_⟩
    change Reads (g (CollapseSpec.inverse (tube A c) (tube A c p))) _ _ _
    rw [hi]
    exact gr p
  · intro x hx
    exact (congrArg g (he x hx)).trans gb

open JointGeometry.UniversalBundle
open scoped Matrix
open private compactProjectors from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

lemma projector_cont {S : B → Submodule ℝ (V q)} (P : B → Projectors r (Fin q))
    (hp : ∀ x, plane (P x) = S x)
    (b : ∀ x, Module.Basis (Fin r) ℝ (S x))
    (hb : ∀ i, Continuous fun x => (b x i).val) : Continuous P := by
  let := compactProjectors (ι := Fin q) r
  apply continuous_of_isClosed_graph
  have e : Function.graph P =
      ⋂ v : V r, {p : B × Projectors r (Fin q) |
        p.2.val *ᵥ (basisOp (b p.1) v) = basisOp (b p.1) v} := by
    ext ⟨x,Q⟩
    change P x = Q ↔ _
    rw [mem_iInter]
    constructor
    · rintro rfl v
      apply (memPlane _ _).mp
      rw [hp]
      exact ((b x).equivFun.symm v).property
    · intro h
      apply projector_ext_of_plane
      apply Submodule.eq_of_le_of_finrank_eq _ ((planeRank _).trans (planeRank _).symm)
      rw [hp]
      intro u hu
      obtain ⟨v,hv⟩ := (b x).equivFun.symm.surjective ⟨u,hu⟩
      rw [← show basisOp (b x) v = u from congrArg Subtype.val hv]
      exact (memPlane _ _).mpr (h v)
  rw [e]
  apply isClosed_iInter
  intro v
  have c : Continuous (fun p : B × Projectors r (Fin q) => basisOp (b p.1) v) :=
    ((basisOp_cont b hb).comp continuous_fst).clm_apply continuous_const
  exact isClosed_eq ((continuous_subtype_val.comp continuous_snd).matrix_mulVec c) c

lemma projectors (hA : Family A) :
    ∃ P : C(B,Projectors r (Fin q)), ∀ x, plane (P x) = (A x).plane.space := by
  choose P hp using fun x => plane_exists (A x).plane.space (A x).plane.rank
  refine ⟨⟨P,continuous_iff_continuousAt.mpr ?_⟩,hp⟩
  intro x
  obtain ⟨U,o,m,b,_,hc,_⟩ := hA x
  apply (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x,m⟩)).mp
  exact (projector_cont (fun y : U => P y.val) (fun y => hp y.val)
    (fun y => (b y).map (A y.val).iso) hc).continuousAt

open JointGeometry.Spectra.Specs SpaceBridge
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

lemma centers_of_chart [CompactSpace X] [T2Space X] (D : B → Datum G r d q) (label : C(B,X))
    [CompactSpace (stage G r q)] [T2Space (stage G r q)]
    (f : C(B,stage G r q)) (hf : ∀ x, Chart (D x).plane 0 (f x)) :
    ∃ z : C(B,Target G r q X), ∀ x, Reads (z x) (D x).plane 0 (label x) := by
  let Z := Spaces.plus X
  let : T2Space Z := inferInstanceAs (T2Space (X ⊕ PUnit))
  let : CompactSpace Z := inferInstanceAs (CompactSpace (X ⊕ PUnit))
  have c : Continuous (fun x : B => (Sum.inl (label x) : Z)) :=
    continuous_inl.comp label.continuous
  exact ⟨⟨_, (smashFacts _ Z).1.comp (f.continuous.prodMk c)⟩,
    fun x => ⟨Submodule.zero_mem _,f x,hf x,rfl⟩⟩

lemma chart_O {D : B → Datum .O r d q} (hd : Family D) :
    ∃ f : C(B,stage .O r q), ∀ x, Chart (D x).plane 0 (f x) := by
  obtain ⟨P,hp⟩ := projectors hd
  let p (x : B) : Disk r (Fin q) :=
    ⟨zeroVector (P x),by simp [zeroVector,squaredLength]⟩
  have c : Continuous p := ((P.continuous.prodMk (continuous_const (y := (0 : V q)))).subtype_mk
    (fun x => (zeroVector (P x)).property)).subtype_mk (fun x => (p x).property)
  have cf : Continuous (fun x => diskClass onSphere (p x)) :=
    continuous_quot_mk.comp (continuous_inr.comp c)
  exact ⟨⟨_,cf⟩,fun x => ⟨p x,by simp [onSphere,p,zeroVector,squaredLength],
    rfl,(hp x).symm,by simp [p,zeroVector]⟩⟩

lemma centers_of_collapse (A : Cycle G n X) {f : Map G A.r A.q A.d X} (hc : Collapse A f) :
    ∃ z : C(A.M,Target G A.r A.q X), ∀ x, Reads (z x) (A.data x).plane 0 (A.label x) := by
  obtain ⟨_,_,_,c,_,_,inside,_⟩ := hc
  refine ⟨⟨_,f.f.continuous.comp (OnePoint.continuous_coe.comp A.embedded.2.1.continuous)⟩,?_⟩
  intro x
  have read (w : (A.data x).normal) :
      Reads (f.f ↑(A.emb x + (Real.sqrt (1+c*squaredLength w.val))⁻¹ • w.val))
        (A.data x).plane ((A.data x).iso w).val (A.label x) := by
    obtain ⟨P,hP,r⟩ := inside ⟨(x,w.val),w.property⟩
    obtain rfl := eq_of_heq hP
    exact r
  simpa using read 0

open StructuredZeroCore

/-- A continuous choice of the labeled centers suffices for collapse,
even when the actual normal isomorphisms vary only continuously. -/
theorem collapse_of_centers [CompactSpace X] [T2Space X] (A : Cycle G n X)
    (hg : G ≠ .framed) (z : C(A.M,Target G A.r A.q X))
    (hz : ∀ x, Reads (z x) (A.data x).plane 0 (A.label x)) :
    ∃ f : Map G A.r A.q A.d X, Collapse A f := by
  let : CompactSpace A.M := A.closed.1
  have proper : IsProperMap (vector A.data) :=
    vector_proper (fun {_ _} F => FramedCollapse.leftOp F)
      (fun {_ _ _} hi => FramedCollapse.leftOp_left hi)
      (by intro D inst i j F cf hi; exact FramedCollapse.leftOp_cont cf hi) A.regular
  obtain ⟨D⟩ := fiber_target (G := G) (r := A.r) (q := A.q)
    ⟨hg,A.fits,A.unitaryStage⟩ X
  let : T2Space D.T := D.haus
  let b (p : Normal A) := z p.val.1
  let w (p : Normal A) : OnePoint (V A.q) := ↑(vector A.data p)
  let F (p : Normal A) := D.move (b p) (w p) 1
  have cb : Continuous b := z.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have cw : Continuous w := OnePoint.continuous_coe.comp proper.continuous
  have mem (p : Normal A) : vector A.data p ∈ (A.data p.val.1).plane.space :=
    ((A.data p.val.1).iso ⟨p.val.2,p.property⟩).property
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact D.move_cont cb.continuousAt cw.continuousAt (continuousAt_const (y := (1 : ℝ)))
      (Eventually.of_forall fun u => D.move_ok (hz u.val.1) (mem u) (fun e => (one_ne_zero e).elim))
  have read (p : Normal A) :
      Reads (F p) (A.data p.val.1).plane (vector A.data p) (A.label p.val.1) := by
    have R := D.move_read (hz p.val.1) (mem p) (one_ne_zero : (1:ℝ) ≠ 0)
    rw [inv_one,one_smul] at R
    exact R
  obtain ⟨g,gb,gr⟩ := extend_at_pole D.e D.v D.proper.continuous _ D.point F cf
    (vector A.data) proper (by
      intro p
      obtain ⟨t,ht,et,_⟩ := D.read (read p)
      exact ⟨t,ht,et⟩)
  obtain ⟨c,hc,ho,_⟩ := (tube_open A (P := fun _ => True)
    (fun _ => Eventually.of_forall fun _ => trivial)).exists
  exact from_normal c hc ho (Collapse.continuous_collapse ho)
    (Collapse.inside ho.injective) (fun _ h => Collapse.outside h) g gb
    (fun p => by rw [gr]; exact read p)


open StructuredPerturbation StructuredZeroCore ThomLevels JointTopology.Bundles
open JointTopology.Bundles.Grass
open FramedCollapse (leftOp leftOp_left leftOp_cont)

lemma change_basis {P : Grass .SO r q} (b : Module.Basis (Fin r) ℝ P.space)
    (M : Operator r r) (u : IsUnit M) :
    ∃ e : Module.Basis (Fin r) ℝ P.space, basisOp e = (basisOp b).comp M ∧
      P.sign e = (if 0 < M.det then 1 else -1) * P.sign b := by
  let j := LinearEquiv.ofBijective M.toLinearMap (ContinuousLinearMap.isUnit_iff_bijective.mp u)
  let e := (Pi.basisFun ℝ (Fin r)).map (j.trans b.equivFun.symm)
  have eb (i : Fin r) : e i = b.equivFun.symm (M (Pi.single i 1)) := by
    rw [show e i = _ from Module.Basis.map_apply _ _ _, Pi.basisFun_apply]
    rfl
  have mat : b.toMatrix e = LinearMap.toMatrix' M.toLinearMap := by
    ext i k
    rw [Module.Basis.toMatrix_apply,eb,LinearMap.toMatrix'_apply]
    exact congrFun (b.equivFun.apply_symm_apply _) i
  refine ⟨e,?_,by rw [(P.oriented rfl b e).2,mat,LinearMap.det_toMatrix']⟩
  have eq : e.equivFun.symm = j.trans b.equivFun.symm := by
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro i
    change e.equivFun.symm _ = _
    simp [Module.Basis.equivFun_symm_apply,Pi.basisFun_apply,e]
  ext v i
  change (e.equivFun.symm v).val i = _
  rw [eq]
  rfl

lemma positive_local {P : B → Grass .SO r q} (hr : 0 < r)
    (b : ∀ x, Module.Basis (Fin r) ℝ (P x).space)
    (c : Continuous fun x => basisOp (b x)) (x : B)
    (h : ∀ y, (P y).sign (b y) = (P x).sign (b x)) :
    ∃ e : ∀ x, Module.Basis (Fin r) ℝ (P x).space,
      Continuous (fun x => basisOp (e x)) ∧ ∀ y, (P y).sign (e y) = 1 := by
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (((P x).oriented rfl (b x) (b x)).1) with s|s
  · exact ⟨b,c,fun y => (h y).trans s⟩
  let g := Charts.reflectLast hr true
  let M := g.val.toLinearMap.toContinuousLinearMap
  have u : IsUnit M := ContinuousLinearMap.isUnit_iff_bijective.mpr g.val.bijective
  have d : M.det = -1 := (rot_det g).trans (Charts.D_reflect hr true)
  choose e he se using fun y => change_basis (P := P y) (b y) M u
  refine ⟨e,(c.clm_comp (continuous_const (y := M))).congr fun y => (he y).symm,?_⟩
  intro y
  rw [se,h,s,d]
  norm_num

def OrFrame (P : Grass .SO r q) (a : Frame ℝ r q) : Prop :=
  ∃ e : Module.Basis (Fin r) ℝ P.space, P.sign e = 1 ∧ basisOp e = truncOp a

lemma orFrame_iff {P : Grass .SO r q} (b : Module.Basis (Fin r) ℝ P.space)
    (s : P.sign b = 1) (a : Frame ℝ r q) :
    OrFrame P a ↔ ∃ M : Operator r r, Positive .SO M ∧ truncOp a = (basisOp b).comp M := by
  constructor
  · rintro ⟨e,he,ee⟩
    let j := e.equivFun.symm.trans b.equivFun
    let M := j.toLinearMap.toContinuousLinearMap
    have u : IsUnit M := ContinuousLinearMap.isUnit_iff_bijective.mpr j.bijective
    have mat : b.toMatrix e = LinearMap.toMatrix' M.toLinearMap := by
      ext i k
      rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix'_apply]
      change _ = b.equivFun (e.equivFun.symm (Pi.single k 1)) i
      simp [Module.Basis.equivFun_symm_apply,Pi.single_apply,ite_smul]
    have h := (P.oriented rfl b e).2
    rw [he,s,mat,LinearMap.det_toMatrix',mul_one] at h
    refine ⟨M,⟨u,fun _ => ?_⟩,?_⟩
    · split at h
      · assumption
      · norm_num at h
    · rw [← ee]
      exact ContinuousLinearMap.ext fun v =>
        congrArg Subtype.val (b.equivFun.symm_apply_apply (e.equivFun.symm v)).symm
  · rintro ⟨M,u,h⟩
    obtain ⟨e,ee,he⟩ := change_basis (P := P) b M u.1
    exact ⟨e,by rw [he,ite_eq_left (u.2 rfl),s,mul_one],ee.trans h.symm⟩

def oval (a : Frame ℝ r q) : stage .SO r q :=
  OnePoint.some ((soPresentation r q).ev (a,0))

lemma oval_unique {P : Grass .SO r q} {a c : Frame ℝ r q}
    (ha : OrFrame P a) (hc : OrFrame P c) : oval a = oval c := by
  obtain ⟨b,s,e⟩ := ha
  obtain ⟨M,h,k⟩ := (orFrame_iff b s c).mp hc
  rw [e] at k
  exact congrArg OnePoint.some ((soPresentation r q).identify a c 0 0 (by simp) M h k)

lemma oval_chart {P : Grass .SO r q} {a : Frame ℝ r q} (ha : OrFrame P a) :
    Chart P 0 (oval a) := by
  obtain ⟨b,s,e⟩ := ha
  refine ⟨a,0,b,rfl,?_,s,by simp⟩
  intro j i
  have h := DFunLike.congr_fun e (Pi.single j 1)
  change (b.equivFun.symm (Pi.single j 1)).val = _ at h
  simp only [Module.Basis.equivFun_symm_apply,Pi.single_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact congrFun h i

lemma orFrame_closed {P : B → Grass .SO r q}
    (b : ∀ x, Module.Basis (Fin r) ℝ (P x).space)
    (c : Continuous fun x => basisOp (b x)) (s : ∀ x, (P x).sign (b x) = 1) :
    IsClosed {p : B × Frame ℝ r q | OrFrame (P p.1) p.2} := by
  let R := B × Frame ℝ r q
  let L (p : R) := basisOp (b p.1)
  let T (p : R) := truncOp p.2
  let M (p : R) := (leftOp (L p)).comp (T p)
  have cL : Continuous L := c.comp continuous_fst
  have cT : Continuous T := trunc_cont.comp continuous_snd
  have cM : Continuous M :=
    (leftOp_cont cL (fun _ => basisOp_inj _)).clm_comp cT
  have e : {p : R | OrFrame (P p.1) p.2} =
      {p | T p = (L p).comp (M p)} ∩ {p | 0 ≤ (M p).det} := by
    ext p
    change OrFrame _ _ ↔ T p = (L p).comp (M p) ∧ 0 ≤ (M p).det
    rw [orFrame_iff _ (s p.1)]
    constructor
    · rintro ⟨N,h,k⟩
      have eq : M p = N := by
        apply ContinuousLinearMap.ext
        intro v
        change leftOp (basisOp (b p.1)) (truncOp p.2 v) = _
        rw [k,ContinuousLinearMap.comp_apply,leftOp_left (basisOp_inj _)]
      rw [eq]
      exact ⟨k,(h.2 rfl).le⟩
    · rintro ⟨k,h⟩
      have inj : Function.Injective (M p).toLinearMap := by
        intro v w he
        apply trunc_inj p.2
        change T p v = T p w
        rw [k]
        exact congrArg (L p) he
      have u : IsUnit (M p) := ContinuousLinearMap.isUnit_iff_bijective.mpr
        ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
      exact ⟨_,⟨u,fun _ => lt_of_le_of_ne h ((det_unit _).mp u).symm⟩,k⟩
  rw [e]
  exact (isClosed_eq cT (cL.clm_comp cM)).inter
    (isClosed_le continuous_const (ContinuousLinearMap.continuous_det.comp cM))

lemma compact_choice {F Z : Type} [TopologicalSpace F] [CompactSpace F] [TopologicalSpace Z]
    (R : B → F → Prop) (closed : IsClosed {p : B × F | R p.1 p.2})
    (v : F → Z) (cv : Continuous v) (unique : ∀ x a b, R x a → R x b → v a = v b)
    (a : B → F) (ha : ∀ x, R x (a x)) : Continuous (v ∘ a) := by
  rw [continuous_iff_isClosed]
  intro S hS
  have e : (v ∘ a) ⁻¹' S = Prod.fst '' ({p : B × F | R p.1 p.2} ∩ (v ∘ Prod.snd) ⁻¹' S) := by
    ext x
    constructor
    · exact fun h => ⟨(x,a x),⟨ha x,h⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨h,k⟩,rfl⟩
      change v (a x) ∈ S
      rw [unique x _ y (ha x) h]
      exact k
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (closed.inter (hS.preimage (cv.comp continuous_snd)))

lemma orFrame_local {A : B → Datum .SO r d q} (ha : Family A) (hr : 0 < r) (x : B) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
    ∃ b : ∀ y : U, Module.Basis (Fin r) ℝ (A y.val).plane.space,
      Continuous (fun y => basisOp (b y)) ∧ ∀ y, (A y.val).plane.sign (b y) = 1 := by
  obtain ⟨U,o,m,b,_,c,s⟩ := ha x
  exact ⟨U,o,m,positive_local (P := fun y : U => (A y.val).plane) hr
    (fun y => (b y).map (A y.val).iso) (basisOp_cont _ c) ⟨x,m⟩ s⟩

lemma chart_SO {D : B → Datum .SO r d q} (hd : Family D) (hr : 0 < r) :
    ∃ f : C(B,stage .SO r q), ∀ x, Chart (D x).plane 0 (f x) := by
  let := frameCompact (K := ℝ) (r := r) (N := q)
  have ex (x : B) : ∃ a, OrFrame (D x).plane a := by
    obtain ⟨U,_,m,b,_,s⟩ := orFrame_local hd hr x
    obtain ⟨a,h⟩ := real_factor (G := .SO) (basisOp (b ⟨x,m⟩)) (basisOp_inj _)
    exact ⟨a,(orFrame_iff _ (s ⟨x,m⟩) a).mpr h⟩
  choose a h using ex
  refine ⟨⟨oval ∘ a,continuous_iff_continuousAt.mpr ?_⟩,fun x => oval_chart (h x)⟩
  intro x
  obtain ⟨U,o,m,b,c,s⟩ := orFrame_local hd hr x
  apply (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x,m⟩)).mp
  have cv : Continuous (oval (r := r) (q := q)) := OnePoint.continuous_coe.comp
    ((soPresentation r q).cev.comp (continuous_id.prodMk continuous_const))
  exact (compact_choice (fun y : U => OrFrame (D y.val).plane)
    (orFrame_closed _ c s) oval cv (fun _ _ _ => oval_unique)
    (fun y => a y.val) (fun y => h y.val)).continuousAt
lemma mulI_mem (P : Grass .U r q) (hq : Even q) (v : Frames.Std ℂ (q/2))
    (h : (packLinear hq).symm v ∈ P.space) :
    (packLinear hq).symm (Complex.I • v) ∈ P.space := by
  apply (P.unitary rfl).2.2 _ h
  intro i j hi hj
  have hn : ¬Even j.val := by simp [hj,hi]
  let k : Fin (q/2) := ⟨i.val/2,by omega⟩
  have e : (⟨j.val/2,by have := Nat.even_iff.mp hq; omega⟩ : Fin (q/2)) = k := by
    apply Fin.ext
    dsimp [k]
    rw [Nat.even_iff] at hi
    omega
  change (packComplex hq).symm (Complex.I • v) i = -(packComplex hq).symm v j ∧
    (packComplex hq).symm (Complex.I • v) j = (packComplex hq).symm v i
  simp [packComplex,hi,hn,e]
  exact ⟨rfl,rfl⟩

def cplane (P : Grass .U r q) (hq : Even q) : Submodule ℂ (Frames.Std ℂ (q/2)) where
  carrier := {v | (packLinear hq).symm v ∈ P.space}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (packLinear hq).symm (x+y) ∈ P.space
    rw [map_add]
    exact P.space.add_mem hx hy
  smul_mem' := by
    intro c v h
    have e : c • v = c.re • v + c.im • (Complex.I • v) := by
      funext i; apply Complex.ext
      all_goals simp [Complex.mul_re,Complex.mul_im] <;> ring
    change (packLinear hq).symm (c • v) ∈ P.space
    rw [e,map_add,map_smul,map_smul]
    exact P.space.add_mem (P.space.smul_mem _ h) (P.space.smul_mem _ (mulI_mem P hq v h))

lemma cdim (P : Grass .U r q) (hq : Even q) : Module.finrank ℂ (cplane P hq) = r/2 := by
  let e : cplane P hq ≃ₗ[ℝ] P.space :=
    { toFun := fun v => ⟨(packLinear hq).symm v.val,v.property⟩
      invFun := fun w => ⟨packLinear hq w.val,by
        change (packLinear hq).symm (packLinear hq w.val) ∈ P.space
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact w.property⟩
      left_inv := fun v => Subtype.ext ((packLinear hq).apply_symm_apply v.val)
      right_inv := fun w => Subtype.ext ((packLinear hq).symm_apply_apply w.val)
      map_add' := fun v w => Subtype.ext (map_add (packLinear hq).symm v.val w.val)
      map_smul' := fun c v => Subtype.ext (map_smul (packLinear hq).symm c v.val) }
  have h := e.finrank_eq.trans P.rank
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex] at h
  omega


def UFrame (hq : Even q) (P : Grass .U r q) (a : Frame ℂ (r/2) (q/2)) : Prop :=
  LinearMap.range (truncOp a).toLinearMap = cplane P hq

lemma uframe_exists (hq : Even q) (P : Grass .U r q) : ∃ a, UFrame hq P a := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (Frames.Std ℂ (r/2)) (cplane P hq)
    (by rw [cdim,Module.finrank_pi,Fintype.card_fin])
  let f := (cplane P hq).subtype.comp e.toLinearMap
  obtain ⟨a,M,h⟩ := frame_factor f (Subtype.val_injective.comp e.injective)
  refine ⟨a,?_⟩
  unfold UFrame
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    change truncOp a w ∈ _
    rw [h]
    exact (e (M w)).property
  · intro hv
    obtain ⟨w,hw⟩ := (e.surjective.comp M.surjective) ⟨v,hv⟩
    exact ⟨w,(h w).trans (congrArg Subtype.val hw)⟩

def uval (a : Frame ℂ (r/2) (q/2)) : stage .U r q :=
  OnePoint.some (evaluate (a,0))

lemma uval_unique {hq : Even q} {P : Grass .U r q} {a b : Frame ℂ (r/2) (q/2)}
    (ha : UFrame hq P a) (hb : UFrame hq P b) :
    uval (r := r) (q := q) a = uval (r := r) (q := q) b := by
  apply congrArg OnePoint.some
  apply (Models.standard ℂ (r/2) (q/2)).ext
  · exact trunc_span a b (Eq.trans ha (Eq.symm hb))
  · change a.eval 0 = b.eval 0
    rw [map_zero,map_zero]

lemma uval_chart {hq : Even q} {P : Grass .U r q} {a : Frame ℂ (r/2) (q/2)}
    (ha : UFrame hq P a) : Chart P 0 (uval a) := by
  refine ⟨evaluate (a,0),rfl,?_,?_⟩
  · have e (w) : (packLinear hq).symm (truncOp a w) = realify q (a.eval w) :=
      (packLinear hq).symm_apply_eq.mpr (pack_real hq _).symm
    ext x
    constructor
    · intro hx
      have m : packLinear hq x ∈ cplane P hq := by
        change (packLinear hq).symm (packLinear hq x) ∈ P.space
        rwa [ContinuousLinearEquiv.symm_apply_apply]
      rw [← show LinearMap.range (truncOp a).toLinearMap = cplane P hq from ha] at m
      obtain ⟨w,hw⟩ := m
      exact ⟨_,⟨w,rfl⟩,(e w).symm.trans ((packLinear hq).symm_apply_eq.mpr hw)⟩
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      rw [← e]
      change truncOp a w ∈ cplane P hq
      rw [← show LinearMap.range (truncOp a).toLinearMap = cplane P hq from ha]
      exact ⟨w,rfl⟩
  · change 0 = realify q (a.eval 0)
    rw [map_zero]
    exact (map_zero (realMap q)).symm

lemma chart_U (hq : Even q) {D : B → Datum .U r d q} (hd : Family D) :
    ∃ f : C(B,stage .U r q), ∀ x, Chart (D x).plane 0 (f x) := by

  let F := Frame ℂ (r/2) (q/2)
  let : CompactSpace F := frameCompact
  obtain ⟨P,hp⟩ := projectors hd
  let R (x : B) := UFrame hq (D x).plane
  let Vc (w : Frames.Std ℂ (r/2)) (a : F) := (packLinear hq).symm (truncOp a w)
  have cl : IsClosed {p : B × F | R p.1 p.2} := by
    have e : {p : B × F | R p.1 p.2} =
        ⋂ w, {p : B × F | (P p.1).val *ᵥ (Vc w p.2) = Vc w p.2} := by
      ext ⟨x,a⟩
      change LinearMap.range (truncOp a).toLinearMap = cplane (D x).plane hq ↔ _
      rw [mem_iInter]
      constructor
      · intro h w
        apply (memPlane _ _).mp
        rw [hp]
        change truncOp a w ∈ cplane (D x).plane hq
        rw [← h]
        exact ⟨w,rfl⟩
      · intro h
        apply Submodule.eq_of_le_of_finrank_eq
        · rintro _ ⟨w,rfl⟩
          change Vc w a ∈ (D x).plane.space
          rw [← hp x]
          exact (memPlane _ _).mpr (h w)
        · rw [cdim,LinearMap.finrank_range_of_inj
            (show Function.Injective (truncOp a).toLinearMap from trunc_inj a),
            Module.finrank_pi,Fintype.card_fin]
    rw [e]
    apply isClosed_iInter
    intro w
    have c : Continuous (fun p : B × F => Vc w p.2) := (packLinear hq).symm.continuous.comp
      ((trunc_cont.comp continuous_snd).clm_apply continuous_const)
    exact isClosed_eq ((continuous_subtype_val.comp (P.continuous.comp continuous_fst)).matrix_mulVec c) c
  choose a h using fun x => uframe_exists hq (D x).plane
  have cv : Continuous (uval (r := r) (q := q)) := OnePoint.continuous_coe.comp
    ((Models.standard ℂ (r/2) (q/2)).ce.comp (continuous_id.prodMk continuous_const))
  exact ⟨⟨_,compact_choice R cl _ cv (fun _ _ _ => uval_unique) a h⟩,
    fun x => uval_chart (h x)⟩


theorem family_centers [CompactSpace X] [T2Space X] {D : B → Datum G r d q}
    (hd : Family D) (ha : Admissible G r q) (hr : 0 < r) (label : C(B,X)) :
    ∃ z : C(B,Target G r q X), ∀ x, Reads (z x) (D x).plane 0 (label x) := by
  let := stage_haus G r q
  let := stage_compact G r q
  suffices ∃ f : C(B,stage G r q), ∀ x, Chart (D x).plane 0 (f x) by
    obtain ⟨f,hf⟩ := this
    exact centers_of_chart D label f hf
  cases G with
  | O => exact chart_O hd
  | SO => exact chart_SO hd hr
  | U => exact chart_U (ha.2.2 rfl).2 hd
  | framed => exact (ha.1 rfl).elim

theorem family_reads [CompactSpace X] [T2Space X] {B : Type} [TopologicalSpace B]
    {D : B → Datum G r d q} (hd : Family D) (ha : Admissible G r q)
    (hr : 0 < r) (label : C(B,X)) (w : C(B,V q)) (hw : ∀ x, w x ∈ (D x).plane.space) :
    ∃ f : C(B,Target G r q X), ∀ x, Reads (f x) (D x).plane (w x) (label x) := by
  obtain ⟨z,hz⟩ := family_centers hd ha hr label
  obtain ⟨T⟩ := fiber_target ha X
  refine ⟨⟨fun x => T.move (z x) ↑(w x) 1,continuous_iff_continuousAt.mpr ?_⟩,?_⟩
  · intro x
    exact T.move_cont z.continuous.continuousAt
      (OnePoint.continuous_coe.comp w.continuous).continuousAt (continuousAt_const (y := (1:ℝ)))
      (Eventually.of_forall fun y => T.move_ok (hz y) (hw y) (fun e => (one_ne_zero e).elim))
  · intro x
    have h := T.move_read (hz x) (hw x) (one_ne_zero : (1:ℝ) ≠ 0)
    rw [inv_one,one_smul] at h
    exact h

theorem collapse_exists [CompactSpace X] [T2Space X] (A : Cycle G n X)
    (hg : G ≠ .framed) (hr : 0 < A.r) :
    ∃ f : Map G A.r A.q A.d X, Collapse A f := by

  obtain ⟨z,hz⟩ := family_centers A.regular ⟨hg,A.fits,A.unitaryStage⟩ hr A.label
  exact collapse_of_centers A hg z hz

end NormalMap

open NormalMap StructuredZeroCore StructuredPerturbation ThomLevels
open JointGeometry.UniversalBundle JointTopology.Bundles JointTopology.Bundles.Grass

lemma unitary_range (hq : Even q) (a : Frame ℂ (r/2) (q/2)) :
    (LinearMap.range (truncOp a).toLinearMap : Set (Frames.Std ℂ (q/2))) =
      packLinear hq '' (realify q '' (LinearMap.range a.eval : Set (ℕ → ℂ))) := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨_,⟨w,rfl⟩,rfl⟩,pack_real hq _⟩
  · rintro ⟨_,⟨_,⟨w,rfl⟩,rfl⟩,rfl⟩
    exact ⟨w,(pack_real hq _).symm⟩

lemma same_chart {P : Grass G r q} {v : V q} {a b : stage G r q}
    (ha : Chart P v a) (hb : Chart P v b) : a = b := by
  cases G with
  | framed => exact False.elim ha
  | O =>
    obtain ⟨p,_,rfl,hp,ep⟩ := ha
    obtain ⟨s,_,rfl,hs,es⟩ := hb
    have e : p = s := Subtype.ext (Subtype.ext (Prod.ext
      (projector_ext_of_plane (hp.symm.trans hs)) (ep.trans es.symm)))
    rw [e]
  | SO =>
    obtain ⟨a,u,b,rfl,hbasis,sb,hu⟩ := ha
    obtain ⟨c,w,e,rfl,he,se,hw⟩ := hb
    have ea : basisOp b = truncOp a :=
      ContinuousLinearMap.ext fun y => funext (basis_eval b a hbasis y)
    have ec : basisOp e = truncOp c :=
      ContinuousLinearMap.ext fun y => funext (basis_eval e c he y)
    obtain ⟨M,h,k⟩ := (orFrame_iff b sb c).mp ⟨e,se,ec⟩
    rw [ea] at k
    exact congrArg OnePoint.some ((soPresentation r q).identify a c u w
      (funext fun i => (hu i).symm.trans (hw i)) M h k)
  | U =>
    obtain ⟨p,rfl,hp,ep⟩ := ha
    obtain ⟨s,rfl,hs,es⟩ := hb
    have hq := (P.unitary rfl).2.1
    obtain ⟨⟨a,u⟩,rfl⟩ := evaluationSurj (Models.standard ℂ (r/2) (q/2)) Charts.span_surjective p
    obtain ⟨⟨b,w⟩,rfl⟩ := evaluationSurj (Models.standard ℂ (r/2) (q/2)) Charts.span_surjective s
    apply congrArg OnePoint.some
    apply (Models.standard ℂ (r/2) (q/2)).ext
    · apply trunc_span a b
      apply SetLike.coe_injective
      rw [unitary_range (r := r) hq,unitary_range (r := r) hq b]
      exact congrArg (Set.image (packLinear hq)) (hp.symm.trans hs)
    · have e : truncOp a u = truncOp b w :=
        (pack_real hq (a.eval u)).symm.trans
          ((congrArg (packLinear hq) (ep.symm.trans es)).trans (pack_real hq (b.eval w)))
      change a.eval u = b.eval w
      rw [← trunc_pad,← trunc_pad b,e]

lemma same_reads {P : Grass G r q} {v : V q} {a b : Target G r q X} {x : X}
    (h : Reads a P v x) (k : Reads b P v x) : a = b := by
  obtain ⟨_,_,ha,rfl⟩ := h
  obtain ⟨_,_,hb,rfl⟩ := k
  rw [same_chart ha hb]

namespace TubePath
variable {A : Cycle G n X} {c t : ℝ}

lemma pos (ht : 0 ≤ t) (p : Normal A) : 0 < denom t p :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (squaredLength_nonneg _))

lemma tube_comp (hc : 0 < c) (ht : 0 ≤ t) (p : Normal A) :
    tube A c (shrink t p) = tube A (c+t) p := by
  have h := pos ht p
  have k := denom_pos hc (shrink t p)
  have eq : denom c (shrink t p) * denom t p = denom (c+t) p := by
    change (1+c*squaredLength ((Real.sqrt (denom t p))⁻¹ • p.val.2)) * _ = _
    rw [squaredLength_smul,inv_pow,Real.sq_sqrt h.le]
    field_simp
    unfold denom
    ring
  change A.emb p.val.1 + (Real.sqrt (denom c (shrink t p)))⁻¹ •
    ((Real.sqrt (denom t p))⁻¹ • p.val.2) =
    A.emb p.val.1 + (Real.sqrt (denom (c+t) p))⁻¹ • p.val.2
  rw [smul_smul,← mul_inv,← Real.sqrt_mul k.le,eq]

open private continuousSquaredLength from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

lemma shrink_family (A : Cycle G n X) (u : C(I,ℝ)) (hu : ∀ i, 0 ≤ u i) :
    IsOpenEmbedding (fun z : I × Normal A => (z.1,shrink (u z.1) z.2)) := by
  have dc (v : C(I,ℝ)) : Continuous (fun z : I × Normal A => denom (v z.1) z.2) :=
    continuous_const.add ((v.continuous.comp continuous_fst).mul
      (continuousSquaredLength.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd))))
  have sc (v : C(I,ℝ)) (z : I × Normal A) (h : 0 < denom (v z.1) z.2) :
      ContinuousAt (fun y : I × Normal A => (y.1,shrink (v y.1) y.2)) z := by
    apply continuous_fst.continuousAt.prodMk_nhds
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have cp := continuous_subtype_val.comp (continuous_snd (X := I) (Y := Normal A))
    exact cp.fst.continuousAt.prodMk_nhds
      (((dc v).sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr h).ne').smul cp.snd.continuousAt)
  let e : OpenPartialHomeomorph (I × Normal A) (I × Normal A) :=
    { toFun := fun z => (z.1,shrink (u z.1) z.2)
      invFun := fun z => (z.1,shrink (-u z.1) z.2)
      source := univ
      target := {z | 0 < denom (-u z.1) z.2}
      map_source' := by
        intro z _
        change 0 < denom (-u z.1) (shrink (u z.1) z.2)
        rw [denom_cancel (pos (hu _) _)]
        exact inv_pos.mpr (pos (hu _) _)
      map_target' := fun _ _ => trivial
      left_inv' := fun z _ => Prod.ext rfl (shrink_cancel (pos (hu _) _))
      right_inv' := fun z h => Prod.ext rfl (by
        simpa only [neg_neg] using shrink_cancel (show 0 < denom (-u z.1) z.2 from h))
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (dc (-u))
      continuousOn_toFun := fun z _ => (sc u z (pos (hu _) _)).continuousWithinAt
      continuousOn_invFun := fun z h => (sc (-u) z h).continuousWithinAt }
  exact e.isOpenEmbedding rfl

lemma tube_family (hc : 0 < c) (ho : IsOpenEmbedding (tube A c))
    (u : C(I,ℝ)) (hu : ∀ i, 0 ≤ u i) :
    IsOpenEmbedding (fun z : I × Normal A => (z.1,tube A (c+u z.1) z.2)) := by
  have e : (fun z : I × Normal A => (z.1,tube A (c+u z.1) z.2)) =
      Prod.map id (tube A c) ∘ (fun z => (z.1,shrink (u z.1) z.2)) :=
    funext fun z => Prod.ext rfl (tube_comp hc (hu _) _).symm
  rw [e]
  exact (IsOpenEmbedding.id.prodMap ho).comp (shrink_family A u hu)

open CollapseSpec (collapse family)
lemma path {Z : Type} [TopologicalSpace Z] (F : C(OnePoint (Normal A),Z))
    (hc : 0 < c) (ho : IsOpenEmbedding (tube A c)) {b : ℝ} (hb : c ≤ b)
    {f g : C(S A.d,Z)}
    (ef : ∀ y, F (collapse (tube A c) y) = f y)
    (eg : ∀ y, F (collapse (tube A b) y) = g y)
    (cc : CollapseSpec.familyContinuous) : f.HomotopicRel g {∞} := by
  let u : C(I,ℝ) := ⟨fun t => t.val * (b-c),continuous_subtype_val.mul continuous_const⟩
  have hu (i : I) : 0 ≤ u i := mul_nonneg i.property.1 (sub_nonneg.mpr hb)
  let a (i : I) := tube A (c+u i)
  have h₀ : a 0 = tube A c := by simp [a,u]
  have h₁ : a 1 = tube A b := by simp [a,u]
  refine ⟨{ toFun := F ∘ family a
            continuous_toFun := F.continuous.comp (cc a (tube_family hc ho u hu))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro y
    change F (collapse (a 0) y) = f y
    rw [h₀,ef]
  · intro y
    change F (collapse (a 1) y) = g y
    rw [h₁,eg]
  · rintro i _ rfl
    exact ef ∞

variable {f g : Map G A.r A.q A.d X}

def Formula (A : Cycle G n X) (f : Map G A.r A.q A.d X) (c : ℝ) : Prop :=
  0 < c ∧ IsOpenEmbedding (tube A c) ∧
  (∀ p : Normal A, Reads (f.f ↑(tube A c p)) (A.data p.val.1).plane
    (vector A.data p) (A.label p.val.1)) ∧
  ∀ x, x ∉ range (tube A c) → f.f ↑x = (Target G A.r A.q X).point

lemma formula (hf : Collapse A f) : ∃ c, Formula A f c := by
  obtain ⟨_,_,_,c,hc,ho,hi,he⟩ := hf
  refine ⟨c,hc,ho,?_,he⟩
  intro p
  obtain ⟨P,hP,h⟩ := hi p
  obtain rfl := eq_of_heq hP
  exact h

def Coordinates (A : Cycle G n X) (F : C(OnePoint (Normal A),Target G A.r A.q X)) : Prop :=
  F ∞ = (Target G A.r A.q X).point ∧
    ∀ p : Normal A, Reads (F ↑p) (A.data p.val.1).plane (vector A.data p) (A.label p.val.1)

lemma coordinates [CompactSpace X] [T2Space X] (hg : G ≠ .framed)
    (hf : Formula A f c) : ∃ F, Coordinates A F := by
  let : CompactSpace A.M := A.closed.1
  have proper : IsProperMap (vector A.data) :=
    vector_proper (fun {_ _} F => FramedCollapse.leftOp F)
      (fun {_ _ _} hi => FramedCollapse.leftOp_left hi)
      (by intro D inst i j F cf hi; exact FramedCollapse.leftOp_cont cf hi) A.regular
  obtain ⟨D⟩ := fiber_target (G := G) (r := A.r) (q := A.q)
    ⟨hg,A.fits,A.unitaryStage⟩ X
  let : T2Space D.T := D.haus
  let H (p : Normal A) := f.f ↑(tube A c p)
  have ch : Continuous H := f.f.continuous.comp
    (OnePoint.continuous_coe.comp hf.2.1.continuous)
  obtain ⟨F,hb,h⟩ := extend_at_pole D.e D.v D.proper.continuous _ D.point H ch
    (vector A.data) proper (by
      intro p
      obtain ⟨t,ht,et,_⟩ := D.read (hf.2.2.1 p)
      exact ⟨t,ht,et⟩)
  exact ⟨F,hb,fun p => by rw [h]; exact hf.2.2.1 p⟩

lemma evaluate_collapse {F} (h : Coordinates A F) (hf : Formula A f c)
    (y : S A.d) : F (collapse (tube A c) y) = f.f y := by
  induction y using OnePoint.rec with
  | infty => exact h.1.trans f.based.symm
  | coe x =>
    change F (CollapseSpec.inverse (tube A c) x) = _
    by_cases hx : x ∈ range (tube A c)
    · obtain ⟨p,rfl⟩ := hx
      rw [Collapse.inside hf.2.1.injective]
      exact same_reads (h.2 p) (hf.2.2.1 p)
    · rw [Collapse.outside hx,h.1,hf.2.2.2 x hx]

theorem independent [CompactSpace X] [T2Space X] (hg : G ≠ .framed)
    (hf : Collapse A f) (hk : Collapse A g) : f.f.HomotopicRel g.f {∞} := by
  obtain ⟨c,h⟩ := formula hf
  obtain ⟨b,k⟩ := formula hk
  obtain ⟨F,H⟩ := coordinates hg h
  rcases le_total c b with e|e
  · exact path F h.1 h.2.1 e (evaluate_collapse H h) (evaluate_collapse H k)
      Collapse.familyContinuous
  · exact (path F k.1 k.2.1 e (evaluate_collapse H k) (evaluate_collapse H h)
      Collapse.familyContinuous).symm

end TubePath

end IndexGeometry.TOP05.Result44
