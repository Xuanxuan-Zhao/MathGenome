import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FramedCollapse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IsotopyLift
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredZeroCore

noncomputable section
open Set Filter Topology JointGeometry.Spectra.Specs
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec ThomLevels SpaceBridge StructuredZeroSpec
open JointGeometry.UniversalBundle JointTopology.Bundles.Grass

variable {G : StructureGroup} {n d r q l : ℕ} {X : TopCat.{0}}

lemma outside_eq {D : Type} (s : D → Prop) {x y : D} (hx : ¬s x)
    (h : Quot.mk (collapseRel s) x = Quot.mk (collapseRel s) y) : x = y := by
  classical
  let f : Quot (collapseRel s) → Prop := Quot.lift (fun z => x = z) (by
    intro a b hab
    apply propext
    exact ⟨fun e => (hx (e.symm ▸ hab.1)).elim,fun e => (hx (e.symm ▸ hab.2)).elim⟩)
  exact show f (Quot.mk _ y) from h ▸ (show f (Quot.mk _ x) from rfl)

lemma radial_inj : Function.Injective (fun v : V q =>
    (Real.sqrt (1 + squaredLength v))⁻¹ • v) := by
  intro v w h
  have pos (v : V q) : 0 < 1 + squaredLength v := by
    unfold squaredLength
    positivity
  have norm (v : V q) : squaredLength ((Real.sqrt (1+squaredLength v))⁻¹ • v) =
      (1+squaredLength v)⁻¹ * squaredLength v := by
    have hv := Real.sq_sqrt (pos v).le
    unfold squaredLength at hv
    simp only [squaredLength,Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,
      hv,Finset.mul_sum]
  have e := congrArg squaredLength h
  rw [norm,norm] at e
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (pos v).ne' (pos w).ne'] at e
  have eq : squaredLength v = squaredLength w := by linarith
  dsimp only at h
  rw [eq] at h
  exact smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.mpr (pos w)).ne') h

lemma unsigned_eq {P Q : Grass G r q} (hg : G ≠ .SO) (e : P.space = Q.space) :
    P = Q := by
  cases P with
  | mk p _ _ _ s _ hs =>
    cases Q with
    | mk t _ _ _ u _ hu =>
      change p = t at e
      subst t
      have : s = u := funext fun b => (hs hg b).trans (hu hg b).symm
      subst u
      rfl

lemma basis_eval {P : Submodule ℝ (V q)} (b : Module.Basis (Fin r) ℝ P)
    (a : Frame ℝ r q) (hb : ∀ j i, (b j).val i = columns a j i.val)
    (v : V r) (i : Fin q) : (b.equivFun.symm v).val i = a.eval v i.val := by
  let L : V r →ₗ[ℝ] ℝ := (LinearMap.proj i).comp
    (P.subtype.comp b.equivFun.symm.toLinearMap)
  let R : V r →ₗ[ℝ] ℝ := (LinearMap.proj i.val).comp a.eval
  have h : L = R := by
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro j
    change (b.equivFun.symm (Pi.basisFun ℝ (Fin r) j)).val i = _
    rw [Pi.basisFun_apply,Module.Basis.equivFun_symm_apply]
    simp [Pi.single_apply,ite_smul]
    exact hb j i
  exact DFunLike.congr_fun h v

lemma orient_eq {P Q : Grass .SO r q} (a c : Frame ℝ r q)
    (b : Module.Basis (Fin r) ℝ P.space) (e : Module.Basis (Fin r) ℝ Q.space)
    (hb : ∀ j i, (b j).val i = columns a j i.val)
    (he : ∀ j i, (e j).val i = columns c j i.val)
    (pb : P.sign b = 1) (qe : Q.sign e = 1)
    (h : orientedSpan a = orientedSpan c) : P = Q := by
  obtain ⟨g,rfl⟩ := Quotient.exact h
  have eq (v : V r) : (e.equivFun.symm v).val = (b.equivFun.symm (g.val.val v)).val := by
    ext i
    rw [basis_eval e _ he, basis_eval b _ hb]
    rfl
  have same : P.space = Q.space := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw⟩ := (b.equivFun.symm.surjective.comp g.val.val.surjective) ⟨v,hv⟩
      have E : (e.equivFun.symm w).val = v := (eq w).trans (congrArg Subtype.val hw)
      exact E ▸ (e.equivFun.symm w).property
    · intro hv
      obtain ⟨w,hw⟩ := e.equivFun.symm.surjective ⟨v,hv⟩
      have E : (b.equivFun.symm (g.val.val w)).val = v := (eq w).symm.trans (congrArg Subtype.val hw)
      exact E ▸ (b.equivFun.symm (g.val.val w)).property
  rcases P with ⟨p,_,_,_,s,os,_⟩
  rcases Q with ⟨t,_,_,_,u,ou,_⟩
  change p = t at same
  subst t
  change s b = 1 at pb
  change u e = 1 at qe
  have mat : b.toMatrix e = LinearMap.toMatrix' g.val.val.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix'_apply]
    have hv : e j = b.equivFun.symm (g.val.val (Pi.single j 1)) := by
      apply Subtype.ext
      rw [← eq]
      simp [Module.Basis.equivFun_symm_apply,Pi.single_apply,ite_smul]
    rw [hv]
    exact congrFun (b.equivFun.apply_symm_apply _) i
  have det : (b.toMatrix e).det = 1 := by
    rw [mat,LinearMap.det_toMatrix']
    simpa only [LinearEquiv.coe_det,Units.val_one] using congrArg Units.val (show LinearEquiv.det g.val.val = 1 from g.property)
  have pe := (os rfl b e).2
  rw [pb,det,ite_eq_left zero_lt_one,mul_one] at pe
  have su : s = u := by
    funext x
    rw [(os rfl e x).2,(ou rfl e x).2,pe,qe]
  subst u
  rfl

lemma chart_unique {P Q : Grass G r q} {v w : V q} {a : stage G r q}
    (h : Chart P v a) (k : Chart Q w a) : P = Q ∧ v = w := by
  cases G <;> simp only [Chart] at h k
  · obtain ⟨p,hp,rfl,he,hv⟩ := h
    obtain ⟨t,_,et,ht,hw⟩ := k
    have eq : Sum.inr p = (Sum.inr t : Unit ⊕ Disk r (Fin q)) :=
      outside_eq (Sum.elim (fun _ => True) onSphere) hp et
    obtain rfl := Sum.inr.inj eq
    exact ⟨unsigned_eq (by intro h; cases h) (he.trans ht.symm),radial_inj (hv.symm.trans hw)⟩
  · obtain ⟨a,u,b,rfl,hb,pb,hv⟩ := h
    obtain ⟨c,z,e,hc,he,qe,hw⟩ := k
    have E := OnePoint.coe_injective hc
    refine ⟨orient_eq a c b e hb he pb qe (congrArg OrientedTautological.base E),?_⟩
    funext i
    rw [hv,hw]
    exact congrArg (fun p : SOtotal r q => p.vector.val i.val) E
  · obtain ⟨p,rfl,hp,rfl⟩ := h
    obtain ⟨t,et,ht,rfl⟩ := k
    obtain rfl := OnePoint.coe_injective et
    exact ⟨unsigned_eq (by intro h; cases h) (SetLike.coe_injective (hp.trans ht.symm)),rfl⟩

lemma chart_ne {P : Grass G r q} {v : V q} {a : stage G r q}
    (h : Chart P v a) : a ≠ (stage G r q).point := by
  cases G <;> simp only [Chart] at h
  · obtain ⟨p,hp,rfl,_⟩ := h
    intro e
    have : Sum.inr p = (Sum.inl () : Unit ⊕ Disk r (Fin q)) :=
      outside_eq (Sum.elim (fun _ => True) onSphere) hp e
    contradiction
  · obtain ⟨_,_,_,rfl,_⟩ := h
    exact OnePoint.coe_ne_infty _
  · obtain ⟨_,rfl,_⟩ := h
    exact OnePoint.coe_ne_infty _

lemma read_eq {P : Grass G r q} {v : V q} {a b : stage G r q}
    {x : X} {y : Spaces.plus X} (h : Chart P v a)
    (e : smashPoint _ (Spaces.plus X) a (Sum.inl x) = smashPoint _ _ b y) :
    (a,Sum.inl x) = (b,y) :=
  outside_eq (fun p : stage G r q × Spaces.plus X =>
    p.1 = (stage G r q).point ∨ p.2 = (Spaces.plus X).point)
    (x := (a,Sum.inl x)) (fun hh => hh.elim (chart_ne h) (fun h' => by cases h')) e

lemma reads_unique {P Q : Grass G r q} {v w : V q} {z : Target G r q X} {x y : X}
    (h : Reads z P v x) (k : Reads z Q w y) : P = Q ∧ v = w ∧ x = y := by
  obtain ⟨_,a,ha,rfl⟩ := h
  obtain ⟨_,b,hb,e⟩ := k
  obtain ⟨rfl,ey⟩ := Prod.mk.inj (read_eq ha e)
  exact ⟨(chart_unique ha hb).1,(chart_unique ha hb).2,Sum.inl.inj ey⟩

lemma not_hit : ¬Hit (Target G r q X).point := by
  rintro ⟨P,x,_,a,ha,e⟩
  exact chart_ne ha (congrArg Prod.fst (read_eq (X := X) ha
    (b := (stage G r q).point) (y := (Spaces.plus X).point) (x := x) e.symm))

lemma compact_zeros {f : Map G r q d X}
    (hc : IsClosed {z : Target G r q X | Hit z}) : IsCompact (zeros f) := by
  have eq : (OnePoint.some : V d → OnePoint (V d)) '' zeros f = f.f ⁻¹' {z | Hit z} := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hp
      have hn : p ≠ ∞ := by
        rintro rfl
        exact not_hit (f.based ▸ (show Hit (f.f ∞) from hp))
      obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hn
      exact ⟨x,hp,rfl⟩
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff,eq]
  exact (hc.preimage f.f.continuous).isCompact

open FramedCollapseSpec (SmoothNear)
open scoped ContDiff

variable {f : Map G r q d X}

def planeAt (_hf : Regular f) (x : zeros f) : Grass G r q := x.property.choose
def labelAt (f : Map G r q d X) (x : zeros f) : X := x.property.choose_spec.choose

lemma at_zero (hf : Regular f) (x : zeros f) :
    Reads (f.f ↑x.val) (planeAt hf x) 0 (labelAt f x) :=
  x.property.choose_spec.choose_spec

lemma label_cont (hf : Regular f) : Continuous (labelAt f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨u,b,a,s,_,_,_,ca,h⟩ := hf x x.property
  apply (ca.comp (continuous_subtype_val.continuousAt (x := x))).congr
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
  obtain ⟨_,P,e,_,_,hr⟩ := hy
  exact (reads_unique hr (at_zero hf y)).2.2

def vectorAt (f : Map G r q d X) (x : V d) : V q := by
  classical
  exact if h : ∃ v P a, Reads (f.f ↑x) P v a then h.choose else 0

lemma vector_eq {x : V d} {P : Grass G r q} {v : V q} {a : X}
    (h : Reads (f.f ↑x) P v a) : vectorAt f x = v := by
  classical
  have h' : ∃ v P a, Reads (f.f ↑x) P v a := ⟨_,_,_,h⟩
  rw [vectorAt,dite_eq_left h']
  obtain ⟨_,_,hr⟩ := h'.choose_spec
  exact (reads_unique hr h).2.1

lemma smooth_at {u : V d → V r} {x : V d} (h : SmoothNear u x) :
    ContDiffAt ℝ (WithTop.some ⊤) u x := by
  obtain ⟨U,o,hx,hu⟩ := h
  exact hu.contDiffAt (o.mem_nhds hx)

lemma frame_deriv {u : V d → V r} {b : Fin r → V d → V q} {x : V d}
    (hu : SmoothNear u x) (hb : ∀ i, SmoothNear (b i) x) (hz : u x = 0)
    (w : V d) :
    fderiv ℝ (fun y => ∑ i, u y i • b i y) x w =
      ∑ i, fderiv ℝ u x w i • b i x := by
  have du := ((smooth_at hu).differentiableAt (by simp)).hasFDerivAt
  have db (i : Fin r) := ((smooth_at (hb i)).differentiableAt (by simp)).hasFDerivAt
  let p (i : Fin r) := (ContinuousLinearMap.proj i : V r →L[ℝ] ℝ)
  have hi (i : Fin r) : HasFDerivAt (fun y => u y i • b i y)
      (((p i).comp (fderiv ℝ u x)).smulRight (b i x)) x := by
    have h := ((p i).hasFDerivAt.comp x du).smul (db i)
    simp only [Function.comp_apply,hz,map_zero,zero_smul,zero_add] at h
    exact h
  have e := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun i y => u y i • b i y) (fun i _ => hi i)
  rw [e.fderiv,sum_apply]
  rfl

lemma frame_smooth {u : V d → V r} {b : Fin r → V d → V q} {x : V d}
    (hu : SmoothNear u x) (hb : ∀ i, SmoothNear (b i) x) :
    SmoothNear (fun y => ∑ i, u y i • b i y) x := by
  obtain ⟨U,o,hx,cu⟩ := hu
  unfold SmoothNear at hb
  choose B ob hxB cb using hb
  refine ⟨U ∩ ⋂ i, B i, o.inter (isOpen_iInter_of_finite ob),
    ⟨hx,mem_iInter.mpr hxB⟩, ContDiffOn.sum (f := fun i y => u y i • b i y) ?_⟩
  intro i _
  have hci : ContDiffOn ℝ (WithTop.some ⊤) (fun y => u y i) U :=
    (ContinuousLinearMap.proj i : V r →L[ℝ] ℝ).contDiff.comp_contDiffOn cu
  exact (hci.mono inter_subset_left).smul ((cb i).mono (inter_subset_right.trans (iInter_subset B i)))

lemma vector_germ (hf : Regular f) (x : zeros f) :
    SmoothNear (vectorAt f) x.val ∧
    (∀ᶠ y : V d in 𝓝 x.val, ∃ P a, Reads (f.f ↑y) P (vectorAt f y) a) := by
  obtain ⟨u,b,a,s,hu,_,hb,_,h⟩ := hf x x.property
  have he : vectorAt f =ᶠ[𝓝 x.val] fun y => ∑ i, u y i • b i y := by
    filter_upwards [h] with y hy
    obtain ⟨_,_,_,_,_,hr⟩ := hy
    exact vector_eq hr
  constructor
  · obtain ⟨U,o,m,c⟩ := frame_smooth hu hb
    obtain ⟨B,hB,bo,bm⟩ := mem_nhds_iff.mp he
    exact ⟨U ∩ B,o.inter bo,⟨m,bm⟩,(c.mono inter_subset_left).congr (fun _ hy => hB hy.2)⟩
  · filter_upwards [h,he] with y hy ey
    obtain ⟨_,P,_,_,_,hr⟩ := hy
    rw [ey]
    exact ⟨P,a y,hr⟩

/-- The fiber derivative in ambient coordinates factors through the
derivative of the local fiber coefficients. -/
def Factors (hf : Regular f) (x : zeros f) (u : V d → V r)
    (e : Module.Basis (Fin r) ℝ (planeAt hf x).space) : Prop :=
  ∀ w, fderiv ℝ (vectorAt f) x.val w = (e.equivFun.symm (fderiv ℝ u x.val w)).val

lemma smooth_eventually {u : V d → V r} {x : V d} (h : SmoothNear u x) :
    ∀ᶠ y in 𝓝 x, SmoothNear u y := by
  obtain ⟨U,o,hx,c⟩ := h
  exact (o.eventually_mem hx).mono fun y hy => ⟨U,o,hy,c⟩

lemma local_frame (hf : Regular f) (x : zeros f) :
    ∃ u : V d → V r, ∃ b : Fin r → V d → V q, ∃ s : ℝ,
      Function.Surjective (fderiv ℝ u x.val) ∧
      (∀ᶠ z in 𝓝 x.val, z ∈ zeros f ↔ u z = 0) ∧
      ∀ᶠ y in 𝓝 x, SmoothNear u y.val ∧ (∀ i, SmoothNear (b i) y.val) ∧
        ∃ e : Module.Basis (Fin r) ℝ (planeAt hf y).space,
          (∀ i, (e i).val = b i y.val) ∧ (planeAt hf y).sign e = s ∧ Factors hf y u e := by
  obtain ⟨u,b,a,s,hu,hs,hb,_,h⟩ := hf x x.property
  refine ⟨u,b,s,hs,h.mono (fun _ hy => hy.1),?_⟩
  have cb : ∀ᶠ y in 𝓝 x.val, ∀ i, SmoothNear (b i) y :=
    eventually_all.mpr fun i => smooth_eventually (hb i)
  have ev := (smooth_eventually hu).and (cb.and h.eventually_nhds)
  filter_upwards [continuous_subtype_val.continuousAt.eventually ev] with y hy
  obtain ⟨su,sb,h'⟩ := hy
  obtain ⟨hz,P,e,he,sg,hr⟩ := h'.self_of_nhds
  have eq := (reads_unique hr (at_zero hf y)).1
  subst P
  refine ⟨su,sb,e,he,sg,?_⟩
  intro w
  have heq : vectorAt f =ᶠ[𝓝 y.val] fun t => ∑ i, u t i • b i t := by
    filter_upwards [h'] with z hz'
    obtain ⟨_,_,_,_,_,hr'⟩ := hz'
    exact vector_eq hr'
  rw [heq.fderiv_eq,frame_deriv su sb (hz.mp y.property),Module.Basis.equivFun_symm_apply]
  simp [he]

open private continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def zeroStage (G : StructureGroup) (r q : ℕ) : Set (stage G r q) :=
  {z | ∃ P : Grass G r q, Chart P 0 z}

lemma closed_hit (hc : IsClosed (zeroStage G r q)) :
    IsClosed {z : Target G r q X | Hit z} := by
  let W := stage G r q
  let Z := Spaces.plus X
  let j : Spaces.product W Z → W × Z := fun p => (p.1,p.2)
  have cj : Continuous j := @continuous_from_kification_id.{0} (W × Z) instTopologicalSpaceProd
  let k : Spaces.product W Z → Target G r q X := fun p => smashPoint W Z p.1 p.2
  have eq : k ⁻¹' {z | Hit z} =
      j ⁻¹' (zeroStage G r q ×ˢ (range (Sum.inl : X → X ⊕ PUnit))) := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨P,x,_,c,hc',e⟩
      have h := read_eq (X := X) hc' (x := x) (b := a) (y := b) e.symm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨⟨P,hc'⟩,x,rfl⟩
    · rintro ⟨⟨P,h⟩,x,rfl⟩
      exact ⟨P,x,P.space.zero_mem,a,h,rfl⟩
  have he : IsClosed (k ⁻¹' {z | Hit z}) := by
    rw [eq]
    exact (hc.prod isClosed_range_inl).preimage cj
  exact isClosed_coinduced.mpr he

lemma real_closed : IsClosed (zeroStage .O r q) := by
  let k : Unit ⊕ Disk r (Fin q) → stage .O r q := Quot.mk _
  have eq : k ⁻¹' zeroStage .O r q =
      Sum.inr '' {p : Disk r (Fin q) | p.val.val.2 = 0} := by
    ext p
    constructor
    · rintro ⟨P,h⟩
      obtain ⟨t,ht,e,_,hv⟩ := h
      exact ⟨t,by simpa using hv,outside_eq (Sum.elim (fun _ => True) onSphere) ht e.symm⟩
    · rintro ⟨t,ht,rfl⟩
      change t.val.val.2 = 0 at ht
      let P : Grass .O r q :=
        ⟨plane t.val.val.1,planeRank _,by simp,by simp,fun _ => 1,by simp,by simp⟩
      exact ⟨P,t,by simp [onSphere,ht,squaredLength],rfl,rfl,by simp [ht]⟩
  have h : IsClosed (k ⁻¹' zeroStage .O r q) := by
    rw [eq]
    exact IsClosedEmbedding.inr.isClosedMap _ (isClosed_eq
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const)
  exact isClosed_coinduced.mpr h


open JointTopology.Bundles

lemma frames_compact (K : Type) [RCLike K] (r q : ℕ) : CompactSpace (Frame K r q) := by
  obtain ⟨e,_⟩ := Stages.prove_comparison K q r
  have h : IsCompact {a : Fin r → Stages.Ambient K q | Orthonormal K a} := by
    apply (isCompact_univ_pi (fun _ : Fin r =>
      isCompact_sphere (0 : Stages.Ambient K q) 1)).of_isClosed_subset
    · simp only [orthonormal_iff_ite,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
    · intro a ha i _
      rw [Metric.mem_sphere,dist_zero_right]
      exact (show Orthonormal K a from ha).norm_eq_one i
  let : CompactSpace (Stages.V K q r) := isCompact_iff_compactSpace.mp h
  exact e.symm.surjective.compactSpace e.symm.continuous

lemma closed_eval_zero {K : Type} [RCLike K] {Z : Type}
    (ev : Frame K r q × Frames.Std K r → Z)
    (h : ∀ a b v, ev (a,v) = ev (b,0) → v = 0) :
    letI : TopologicalSpace Z := TopologicalSpace.coinduced ev inferInstance
    IsClosed (OnePoint.some '' range (fun a => ev (a,0))) := by
  let : TopologicalSpace Z := TopologicalSpace.coinduced ev inferInstance
  rw [OnePoint.isClosed_image_coe]
  constructor
  · apply isClosed_coinduced.mpr
    have eq : ev ⁻¹' range (fun a => ev (a,0)) = Prod.snd ⁻¹' {0} := by
      ext ⟨a,v⟩
      constructor
      · rintro ⟨b,hb⟩
        exact h a b v hb.symm
      · intro hv
        exact ⟨a,by rw [show v = 0 from hv]⟩
    rw [eq]
    exact isClosed_singleton.preimage continuous_snd
  · let := frames_compact K r q
    exact isCompact_range (continuous_coinduced_rng.comp (continuous_id.prodMk continuous_const))

lemma eval_zero {K : Type} [RCLike K] {a : Frame K r q} {v : Frames.Std K r}
    (hv : ∀ i : Fin q, a.eval v i.val = 0) : v = 0 := by
  apply a.inj
  rw [map_zero]
  ext i
  by_cases h : i < q
  · exact hv ⟨i,h⟩
  · exact (Stages.padded a).1 _ i (le_of_not_gt h)

def frameMap (a : Frame ℝ r q) : V r →ₗ[ℝ] V q where
  toFun v i := a.eval v i.val
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

lemma oriented_base (a : Frame ℝ r q) :
    ∃ (P : Grass .SO r q) (b : Module.Basis (Fin r) ℝ P.space),
      (∀ j i, (b j).val i = columns a j i.val) ∧ P.sign b = 1 := by
  have inj : Function.Injective (frameMap a) :=
    LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (fun v hv => eval_zero (a := a)
      (fun i => congrFun (show frameMap a v = 0 from hv) i)))
  let b := (Pi.basisFun ℝ (Fin r)).map (LinearEquiv.ofInjective (frameMap a) inj)
  let P := IsotopyLift.grass .SO _ b 1 (by simp) (by simp) (by simp)
  refine ⟨P,b,?_,?_⟩
  · intro j i
    simp only [b,Module.Basis.map_apply,Pi.basisFun_apply]
    rfl
  · simp [P,IsotopyLift.sgn]

lemma oriented_closed : IsClosed (zeroStage .SO r q) := by
  have eq : zeroStage .SO r q =
      OnePoint.some '' range (fun a : Frame ℝ r q => evaluateOriented (a,0)) := by
    ext z
    constructor
    · rintro ⟨P,a,v,b,rfl,_,_,hv⟩
      have : v = 0 := eval_zero (a := a) fun i => (hv i).symm
      subst v
      exact ⟨_,⟨a,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      obtain ⟨P,b,hb,sg⟩ := oriented_base a
      exact ⟨P,a,0,b,rfl,hb,sg,by simp⟩
  rw [eq]
  apply closed_eval_zero (K := ℝ) (r := r) (q := q) evaluateOriented
  intro a b v h
  apply a.inj
  rw [map_zero]
  have e := congrArg (fun p : SOtotal r q => p.vector.val) h
  exact e.trans (map_zero b.eval)

def realMap (q : ℕ) : (ℕ → ℂ) →ₗ[ℝ] V q where
  toFun := realify q
  map_add' := by intro v w; ext i; simp [realify]; split <;> simp
  map_smul' := by intro c v; ext i; simp [realify]

lemma real_zero (a : Frame ℂ r (q/2)) (v : Frames.Std ℂ r)
    (h : realify q (a.eval v) = 0) : v = 0 := by
  apply eval_zero (a := a)
  intro i
  have m := i.isLt
  have h₀ := congrFun h ⟨2*i.val,by omega⟩
  have h₁ := congrFun h ⟨2*i.val+1,by omega⟩
  apply Complex.ext
  · simpa [realify] using h₀
  · simpa [realify,show (2*i.val+1)/2 = i.val by omega] using h₁

lemma real_rotation (hq : Even q) (v : ℕ → ℂ) (w : V q)
    (h : ∀ i j : Fin q, Even i.val → j.val = i.val + 1 →
      w i = -realify q v j ∧ w j = realify q v i) :
    w = realify q (Complex.I • v) := by
  rw [Nat.even_iff] at hq
  funext i
  by_cases hi : Even i.val
  · let j : Fin q := ⟨i.val+1,by rw [Nat.even_iff] at hi; omega⟩
    have hj : ¬Even j.val := by simp [j,hi]
    have e : j.val/2 = i.val/2 := by dsimp [j]; rw [Nat.even_iff] at hi; omega
    rw [(h i j hi rfl).1]
    simp [realify,hj,hi,e]
  · let j : Fin q := ⟨i.val-1,by omega⟩
    have hj : Even j.val := by dsimp [j]; rw [Nat.even_iff] at *; omega
    have e : j.val/2 = i.val/2 := by dsimp [j]; rw [Nat.even_iff] at hi; omega
    rw [(h j i hj (by dsimp [j]; rw [Nat.even_iff] at hi; omega)).2]
    simp [realify,hj,hi,e]

lemma complex_base (hr : Even r) (hq : Even q) (a : Frame ℂ (r/2) (q/2)) :
    ∃ P : Grass .U r q, (P.space : Set (V q)) =
      realify q '' ((spanMap a).space : Set (ℕ → ℂ)) := by
  let L := (realMap q).comp (a.eval.restrictScalars ℝ)
  have hi : Function.Injective L :=
    LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v h => real_zero a v h)
  have dim : Module.finrank ℝ L.range = r := by
    rw [LinearMap.finrank_range_of_inj hi, ← Module.finrank_mul_finrank ℝ ℂ,
      Complex.finrank_real_complex,Module.finrank_pi,Fintype.card_fin]
    rw [Nat.even_iff] at hr
    omega
  have hu : complexPlane L.range := by
    refine ⟨hq,?_⟩
    rintro _ ⟨v,rfl⟩ w hw
    refine ⟨Complex.I • v,?_⟩
    change realify q (a.eval (Complex.I • v)) = w
    rw [map_smul]
    exact (real_rotation hq (a.eval v) w hw).symm
  refine ⟨⟨L.range,dim,fun _ => ⟨hr,hu⟩,by simp,fun _ => 1,by simp,by simp⟩,?_⟩
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨a.eval x,⟨x,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩

lemma complex_closed (hr : Even r) (hq : Even q) : IsClosed (zeroStage .U r q) := by
  have eq : zeroStage .U r q =
      OnePoint.some '' range (fun a : Frame ℂ (r/2) (q/2) => evaluate (a,0)) := by
    ext z
    constructor
    · rintro ⟨P,⟨p,v⟩,rfl,_,hv⟩
      obtain ⟨a,ha⟩ := p.represented
      have ep : p = spanMap a := by cases p; simp only [spanMap]; congr 1; exact ha.symm
      subst p
      obtain ⟨w,rfl⟩ := (fiberEquiv a).surjective v
      have : w = 0 := real_zero a w hv.symm
      subst w
      exact ⟨_,⟨a,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      obtain ⟨P,hP⟩ := complex_base hr hq a
      refine ⟨P,evaluate (a,0),rfl,hP,?_⟩
      change 0 = realify q (a.eval 0)
      rw [map_zero]
      exact (map_zero (realMap q)).symm
  rw [eq]
  apply closed_eval_zero (K := ℂ) (r := r/2) (q := q/2) evaluate
  intro a b v h
  apply a.inj
  rw [map_zero]
  have e := congrArg (fun p : Utotal (r/2) (q/2) => p.vector.val) h
  exact e.trans (map_zero b.eval)

lemma zero_compact (h : Admissible G r q) (f : Map G r q d X) : IsCompact (zeros f) := by
  apply compact_zeros
  apply closed_hit
  cases G with
  | O => exact real_closed
  | SO => exact oriented_closed
  | U => exact complex_closed (h.2.2 rfl).1 (h.2.2 rfl).2
  | framed => exact (h.1 rfl).elim

open FramedCollapse (normalEquiv row row_iff frame frame_cont byDerivative derivative_family
  normal_derivative regular_graph sheet_exists sheets locus locus_embedding)
open SmoothManifolds.AtlasData

structure Formula (hf : Regular f) (x : zeros f) where
  u : V d → V r
  e : Module.Basis (Fin r) ℝ (planeAt hf x).space
  smooth : SmoothNear u x.val
  onto : Function.Surjective (fderiv ℝ u x.val)
  zero : ∀ᶠ z in 𝓝 x.val, z ∈ zeros f ↔ u z = 0
  factor : Factors hf x u e

def formula (hf : Regular f) (x : zeros f) : Formula hf x := Classical.choice (by
  obtain ⟨u,_,_,hs,hz,h⟩ := local_frame hf x
  obtain ⟨sm,_,e,_,_,he⟩ := h.self_of_nhds
  exact ⟨⟨u,e,sm,hs,hz,he⟩⟩)

lemma zero_atlas (hd : d = n+r) (hf : Regular f) :
    IsAtlas (sheets (zeros f) n .euclidean) := by
  intro x
  let c := formula hf x
  obtain ⟨P,g,cg,hg,ht⟩ := regular_graph hd x c.u c.smooth c.onto c.zero
  obtain ⟨e,a,b,_⟩ := sheet_exists (a := .euclidean) x P g P.contDiff cg
    (hg.mono fun _ hy => ⟨trivial,hy⟩) (ht.mono fun _ hy _ => hy)
  exact ⟨e,a,b⟩

abbrev datum (hf : Regular f) (x : zeros f) : Datum G r d q :=
  let c := formula hf x
  ⟨(row (fderiv ℝ c.u x.val)).range,planeAt hf x,
    (normalEquiv _ c.onto).trans c.e.equivFun.symm⟩

lemma iso_val (hf : Regular f) (x : zeros f) (w : (datum hf x).normal) :
    ((datum hf x).iso w).val = fderiv ℝ (vectorAt f) x.val w.val :=
  ((formula hf x).factor w.val).symm

variable {hf : Regular f} {x : zeros f} {u : V d → V r}
  {e : Module.Basis (Fin r) ℝ (planeAt hf x).space}

lemma factor_kernel (h : Factors hf x u e) (z : V d) :
    fderiv ℝ (vectorAt f) x.val z = 0 ↔ fderiv ℝ u x.val z = 0 := by
  rw [h]
  exact ⟨fun he => e.equivFun.symm.injective
    ((Subtype.ext he : e.equivFun.symm _ = 0).trans (map_zero _).symm),
    fun he => by rw [he,map_zero]; rfl⟩

lemma factor_iso (h : Factors hf x u e) (w : (datum hf x).normal) :
    fderiv ℝ u x.val w.val = e.equivFun ((datum hf x).iso w) := by
  apply e.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext ((h _).symm.trans (iso_val hf x w).symm)

lemma factor_surj (h : Factors hf x u e) : Function.Surjective (fderiv ℝ u x.val) := by
  intro v
  obtain ⟨w,hw⟩ := (e.equivFun.surjective.comp (datum hf x).iso.surjective) v
  exact ⟨w.val,(factor_iso h w).trans hw⟩

lemma frame_value (h : Factors hf x u e) (i : Fin r) :
    ((datum hf x).iso.symm (e i)).val =
      frame (byDerivative _ (factor_surj h)) rfl (Pi.single i 1) := by
  let w := (datum hf x).iso.symm (e i)
  let c := formula hf x
  have hw : w.val ∈ (row (fderiv ℝ u x.val)).range := by
    rw [row_iff _ (factor_surj h)]
    intro z hz
    exact (row_iff _ c.onto w.val).mp w.property z
      ((factor_kernel c.factor z).mp ((factor_kernel h z).mpr hz))
  let v : (byDerivative _ (factor_surj h)).normal := ⟨w.val,hw⟩
  have eq : FramedCollapse.coordIso (byDerivative _ (factor_surj h)) rfl v =
      Pi.single i 1 := by
    change fderiv ℝ u x.val w.val = _
    rw [factor_iso h]
    simp [w,Module.Basis.equivFun_apply]
    ext j; simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  rw [← eq]
  exact (congrArg Subtype.val
    ((FramedCollapse.coordIso _ rfl).symm_apply_apply v)).symm

lemma datum_family (hf : Regular f) : Family (datum hf) := by
  intro x
  obtain ⟨u,b,s,_,_,he⟩ := local_frame hf x
  obtain ⟨U,hU,o,hx⟩ := mem_nhds_iff.mp he
  choose a ha using fun y : U => (hU y.property).2.2
  let L := fun y : U => fderiv ℝ u y.val.val
  have cl : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((smooth_at (hU y.property).1).continuousAt_fderiv (by simp)).comp (f := fun z : U => z.val.val)
      (show ContinuousAt (fun z : U => z.val.val) y from (continuous_subtype_val.comp continuous_subtype_val).continuousAt)
  have hs : ∀ y, Function.Surjective (L y) := fun y => factor_surj (ha y).2.2
  have cf := frame_cont rfl (derivative_family cl hs)
  let c (y : U) := (a y).map (datum hf y.val).iso.symm
  have ca (y : U) : (c y).map (datum hf y.val).iso = a y := by
    ext i
    simp [c]
  refine ⟨U,o,hx,c,?_,?_,?_⟩
  · intro i
    apply (cf.clm_apply (continuous_const (y := (Pi.single i (1 : ℝ) : V r)))).congr
    intro y
    exact (frame_value (ha y).2.2 i).symm
  · intro i
    have cb : Continuous (fun y : U => b i y.val.val) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (smooth_at ((hU y.property).2.1 i)).continuousAt.comp (f := fun z : U => z.val.val)
        (show ContinuousAt (fun z : U => z.val.val) y from (continuous_subtype_val.comp continuous_subtype_val).continuousAt)
    apply cb.congr
    intro y
    rw [← (ha y).1 i,← ca y]
    rfl
  · intro y
    rw [ca,ca]
    exact (ha y).2.1.trans (ha ⟨x,hx⟩).2.1.symm

open scoped Manifold
open GEO12 (Closed)

theorem extraction : StructuredZeroSpec.extraction := by
  intro G r q hg X _ _ n d hd f hf
  let M := locus (Result41.flatModel n) (fun _ => rfl) (zero_atlas hd hf)
  let j : M → V d := fun y : zeros f => y.val
  have hj : Embedded M j := locus_embedding _ _ _
  have hc : Closed M := by
    have : M.model.Boundaryless :=
      ⟨Set.eq_univ_of_forall fun v => ⟨⟨v,trivial⟩,rfl⟩⟩
    exact ⟨isCompact_iff_compactSpace.mp (zero_compact hg f),
      ModelWithCorners.Boundaryless.boundary_eq_empty⟩
  have hn (x : M) : NormalAt M j x (datum hf x) := by
    let a := formula hf x
    exact normal_derivative hj hd x a.u a.smooth a.onto
      ((hj.2.1.continuous.continuousAt.eventually a.zero).mono fun y he => he.mp y.property)
  let A : Cycle G n X := {
    M := M
    dim := rfl
    closed := hc
    label := ⟨labelAt f,label_cont hf⟩
    r := r
    d := d
    q := q
    size := hd
    fits := hg.2.1
    unitaryStage := hg.2.2
    framedStage := fun h => (hg.1 h).elim
    emb := j
    embedded := hj
    data := datum hf
    normal := hn
    regular := datum_family hf }
  refine ⟨A,rfl,rfl,rfl,(Subtype.range_val (s := zeros f)).symm,?_⟩
  intro x
  exact ⟨planeAt hf x,vectorAt f,HEq.rfl,at_zero hf x,(vector_germ hf x).1,
    (vector_germ hf x).2,fun w => (iso_val hf x w).symm⟩

end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec
open FramedCollapse (join extend_smooth extend_deriv)
open NormalTransport.Stages (CanAdd grow growCycle grows grow_order coords_std sumIso_val)
open FramedCollapseSpec (SmoothNear)
variable {G : StructureGroup} {n d r q l : ℕ} {X : TopCat.{0}}
  {f : Map G r q d X} {g : Map G (r+l) (q+l) (d+l) X}
  {A : Cycle G n X}

abbrev selfDatum (P : Grass G r q) : Datum G r q q :=
  ⟨P.space,P,LinearEquiv.refl _ _⟩

lemma susp_read (hl : CanAdd G l) (h : Susp f g) (x : V d) (y : V l)
    {P : Grass G r q} {v : V q} {a : X} (hr : Reads (f.f ↑x) P v a) :
    Reads (g.f ↑(join d l (x,y))) (grow (selfDatum P) hl).plane (join q l (v,y)) a :=
  (h x y).2.2 _ _ _ _ (coords_std hl) (grow_order (selfDatum P) hl) v a hr

lemma first_near (x : V d) (y : V l) :
    Tendsto (fun z => ((join d l).symm z).1) (𝓝 (join d l (x,y))) (𝓝 x) := by
  simpa [ContinuousAt,Function.comp_def] using
    (continuous_fst.comp (join d l).symm.continuous).continuousAt (x := join d l (x,y))

lemma susp_germ (hl : CanAdd G l) (h : Susp f g) {x : V d} {v : V d → V q}
    (hv : ∀ᶠ y : V d in 𝓝 x, ∃ Q a, Reads (f.f ↑y) Q (v y) a) :
    ∀ᶠ z : V (d+l) in 𝓝 (join d l (x,0)), ∃ Q a,
      Reads (g.f ↑z) Q (FramedCollapse.extend v l z) a := by
  filter_upwards [(first_near x (0 : V l)).eventually hv] with z hz
  obtain ⟨⟨b,c⟩,rfl⟩ := (join d l).surjective z
  simp only [FramedCollapse.extend,ContinuousLinearEquiv.symm_apply_apply] at hz ⊢
  obtain ⟨P,a,hr⟩ := hz
  exact ⟨_,a,susp_read hl h b c hr⟩

lemma susp_extract (hl : CanAdd G l) (h : Susp f g) (ha : Extracts f A) :
    Extracts g (growCycle A hl) := by
  obtain ⟨hd,hr,hq,hz,he⟩ := ha
  subst d r q
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · ext z
    constructor
    · obtain ⟨⟨x,y⟩,rfl⟩ := (join A.d l).surjective z
      intro hzero
      obtain ⟨hx,rfl⟩ := (h x y).2.1.mp hzero
      obtain ⟨w,rfl⟩ := (show x ∈ range (resize rfl ∘ A.emb) from hz ▸
        (show x ∈ zeros f from hx))
      exact ⟨w,rfl⟩
    · rintro ⟨w,rfl⟩
      apply (h (A.emb w) 0).2.1.mpr
      exact ⟨show A.emb w ∈ zeros f by rw [hz]; exact ⟨w,rfl⟩,rfl⟩
  · intro x
    obtain ⟨P,v,ep,hr,sm,hv,dv⟩ := he x
    obtain rfl := eq_of_heq ep
    refine ⟨(grow (A.data x) hl).plane,FramedCollapse.extend v l,HEq.rfl,?_,
      extend_smooth (0 : V l) sm,susp_germ hl h hv,?_⟩
    · have heq := (h (A.emb x) 0).2.2 _ _ _ _ (coords_std hl) (grow_order (A.data x) hl)
        0 (A.label x) hr
      have ez : Fin.append (0 : V A.q) (0 : V l) = 0 := (join A.q l).map_zero
      rw [ez] at heq
      exact heq
    · intro z
      obtain ⟨⟨w,y⟩,rfl⟩ := (IsotopyLift.join (A.data x).normal l).surjective z
      change fderiv ℝ (FramedCollapse.extend v l) (join A.d l (A.emb x,0))
        (join A.d l (w.val,y)) = (NormalTransport.Stages.sumIso (A.data x) l
          (IsotopyLift.join (A.data x).normal l (w,y))).val
      change SmoothNear v (A.emb x) at sm
      rw [sumIso_val,extend_deriv _ sm]
      exact congrArg (fun t => join A.q l (t,y)) (dv w)

open IsotopyLift (joined joined_left joined_right std topL)
open NormalTransport.Stages (grow_sign coords sum_frame)
def more (b : Fin r → V q) (l : ℕ) : Fin (r+l) → V (q+l) :=
  Fin.append (fun i => join q l (b i,0)) (fun j => join q l (0,std l j))

lemma more_sum (b : Fin r → V q) (v : V r) (w : V l) :
    (∑ i, join r l (v,w) i • more b l i) =
      join q l (∑ i, v i • b i,w) := by
  change (∑ i, Fin.append v w i • more b l i) = _
  rw [Fin.sum_univ_add]
  simp only [more,Fin.append_left,Fin.append_right,← map_smul,← map_sum,← map_add]
  congr 1
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,Pi.single_apply]

lemma more_basis (hl : CanAdd G l) (P : Grass G r q)
    (e : Module.Basis (Fin r) ℝ P.space) :
    ∃ E : Module.Basis (Fin (r+l)) ℝ (grow (selfDatum P) hl).plane.space,
      (∀ i, (E i).val = more (fun j => (e j).val) l i) ∧
      (grow (selfDatum P) hl).plane.sign E = P.sign e *
        orient (coords hl) ((std l).map (topL l).symm) := by
  let a := selfDatum P
  let c := (std l).map (topL l).symm
  have hc : c.map (topL l) = std l := by ext; simp [c]
  have he : e.map a.iso = e := by ext; rfl
  have h := grow_sign a hl e c
  unfold orient at h
  rw [hc,he] at h
  refine ⟨(joined e (std l)).map (grow a hl).iso,?_,h⟩
  change ∀ i, (((joined e (std l)).map (NormalTransport.Stages.sumIso a l)) i).val = _
  rw [sum_frame a e (std l),he]
  intro i
  cases i using Fin.addCases with
  | left i => rw [joined_left,more,Fin.append_left]; rfl
  | right i => rw [joined_right,more,Fin.append_right]; rfl

lemma more_smooth {b : Fin r → V d → V q} {x : V d}
    (hb : ∀ i, SmoothNear (b i) x) (l : ℕ) (i : Fin (r+l)) :
    SmoothNear (fun z => more (fun j => b j ((join d l).symm z).1) l i)
      (join d l (x,0)) := by
  cases i using Fin.addCases with
  | left i =>
    simp only [more,Fin.append_left]
    obtain ⟨U,o,m,c⟩ := hb i
    refine ⟨(fun z => ((join d l).symm z).1) ⁻¹' U,
      o.preimage (continuous_fst.comp (join d l).symm.continuous),by simp [m],?_⟩
    exact (join q l).contDiff.comp_contDiffOn ((c.comp
      (contDiff_fst.comp (join d l).symm.contDiff).contDiffOn (mapsTo_preimage _ _)).prodMk
        contDiffOn_const)
  | right j =>
    simp only [more,Fin.append_right]
    exact ⟨univ,isOpen_univ,mem_univ _,contDiffOn_const⟩

lemma susp_regular (hl : CanAdd G l) (h : Susp f g) (hf : Regular f) : Regular g := by
  intro z hz
  obtain ⟨⟨x,y⟩,rfl⟩ := (join d l).surjective z
  obtain ⟨hx,rfl⟩ := (h x y).2.1.mp hz
  obtain ⟨u,b,a,s,hu,hs,hb,ha,he⟩ := hf x hx
  let c := (std l).map (topL l).symm
  refine ⟨FramedCollapse.extend u l,fun i z => more (fun j => b j ((join d l).symm z).1) l i,
    fun z => a ((join d l).symm z).1,s * orient (coords hl) c,
    FramedCollapse.extend_smooth _ hu,?_,more_smooth hb l,?_,?_⟩
  · intro z
    obtain ⟨⟨v,w⟩,rfl⟩ := (join r l).surjective z
    obtain ⟨t,rfl⟩ := hs v
    exact ⟨join d l (t,w),extend_deriv _ hu t w⟩
  · unfold ContinuousAt
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact ha.tendsto.comp (first_near _ _)
  · filter_upwards [(first_near x (0 : V l)).eventually he] with z hz
    obtain ⟨⟨p,y⟩,rfl⟩ := (join d l).surjective z
    simp only [FramedCollapse.extend,ContinuousLinearEquiv.symm_apply_apply] at hz ⊢
    obtain ⟨hz,P,e,ee,sg,hr⟩ := hz
    obtain ⟨E,hE,hsg⟩ := more_basis hl P e
    refine ⟨?_,_,E,?_,by rw [hsg,sg],?_⟩
    · rw [(join r l).map_eq_zero_iff,Prod.mk_eq_zero]
      exact (h p y).2.1.trans (and_congr_left' hz)
    · simpa only [ee] using hE
    · rw [more_sum]
      exact susp_read hl h p y hr
end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec ThomLevels SpaceBridge
open JointGeometry.UniversalBundle JointTopology.Bundles.Grass
variable {G : StructureGroup} {d r q l : ℕ} {X : TopCat.{0}}

lemma radial_surj (p : Disk r (Fin q)) (h : ¬onSphere p) :
    ∃ v ∈ plane p.val.val.1, p.val.val.2 = (Real.sqrt (1 + squaredLength v))⁻¹ • v := by
  let a := p.val.val.2
  have ha : a ∈ plane p.val.val.1 := (memPlane _ _).mpr p.val.property
  have ht : 0 < 1 - squaredLength a := sub_pos.mpr (lt_of_le_of_ne p.property h)
  let t := Real.sqrt (1 - squaredLength a)
  have tp : 0 < t := Real.sqrt_pos.mpr ht
  have ht2 : t^2 = 1 - squaredLength a := Real.sq_sqrt ht.le
  refine ⟨t⁻¹ • a,Submodule.smul_mem _ _ ha,?_⟩
  have eq : squaredLength (t⁻¹ • a) = (t^2)⁻¹ * squaredLength a := by
    simp [squaredLength,mul_pow,Finset.mul_sum]
  have e : 1 + squaredLength (t⁻¹ • a) = (t⁻¹)^2 := by
    rw [eq,inv_pow]
    field_simp
    linarith
  rw [e,Real.sqrt_sq (inv_pos.mpr tp).le,inv_inv,smul_inv_smul₀ tp.ne']

lemma real_read (z : stage .O r q) (h : z ≠ (stage .O r q).point) :
    ∃ (P : Grass .O r q) (v : V q), v ∈ P.space ∧ Chart P v z := by
  obtain ⟨p,rfl⟩ := Quot.exists_rep (r := basedCollapseRel (@onSphere r (Fin q) _)) z
  rcases p with ⟨⟩ | p
  · exact (h rfl).elim
  have hn : ¬onSphere p := fun hp => h (Quot.sound ⟨hp,trivial⟩)
  obtain ⟨v,hv,e⟩ := radial_surj p hn
  let P : Grass .O r q :=
    ⟨plane p.val.val.1,planeRank _,by simp,by simp,fun _ => 1,by simp,by simp⟩
  exact ⟨P,v,hv,p,hn,rfl,rfl,e⟩

lemma oriented_read (z : stage .SO r q) (h : z ≠ (stage .SO r q).point) :
    ∃ (P : Grass .SO r q) (v : V q), v ∈ P.space ∧ Chart P v z := by
  obtain ⟨⟨p,v⟩,rfl⟩ := OnePoint.ne_infty_iff_exists.mp
    (show (z : OnePoint (SOtotal r q)) ≠ ∞ from h)
  obtain ⟨a,rfl⟩ := Quotient.exists_rep (s := rotationRel r ↑q) p
  obtain ⟨w,rfl⟩ := (fiberEquiv a).surjective v
  obtain ⟨P,b,hb,hs⟩ := oriented_base a
  exact ⟨P,_,(b.equivFun.symm w).property,a,w,b,rfl,hb,hs,basis_eval b a hb w⟩

lemma complex_read (hr : Even r) (hq : Even q)
    (z : stage .U r q) (h : z ≠ (stage .U r q).point) :
    ∃ (P : Grass .U r q) (v : V q), v ∈ P.space ∧ Chart P v z := by
  obtain ⟨⟨p,v⟩,rfl⟩ := OnePoint.ne_infty_iff_exists.mp
    (show (z : OnePoint (Utotal (r/2) (q/2))) ≠ ∞ from h)
  obtain ⟨a,ha⟩ := p.represented
  have ep : p = spanMap a := by cases p; simp only [spanMap]; congr 1; exact ha.symm
  subst p
  obtain ⟨P,hP⟩ := complex_base hr hq a
  refine ⟨P,realify q v.val,?_,⟨_,v⟩,rfl,hP,rfl⟩
  change realify q v.val ∈ (P.space : Set (V q))
  rw [hP]
  exact mem_image_of_mem _ v.property

lemma reads_exists (hg : Admissible G r q) (z : Target G r q X)
    (hz : z ≠ (Target G r q X).point) : ∃ P v a, Reads z P v a := by
  let W := stage G r q
  let Z := Spaces.plus X
  obtain ⟨⟨p,b⟩,rfl⟩ := Quot.exists_rep
    (r := collapseRel (fun p : W × Z => p.1 = W.point ∨ p.2 = Z.point)) z
  have hn : p ≠ W.point := fun h => hz (Quot.sound ⟨Or.inl h,Or.inl rfl⟩)
  have hb : b ≠ Z.point := fun h => hz (Quot.sound ⟨Or.inr h,Or.inl rfl⟩)
  obtain ⟨a,rfl⟩ : ∃ a : X, b = Sum.inl a := by
    change X ⊕ PUnit at b
    rcases b with a|u
    · exact ⟨a,rfl⟩
    · exact (hb rfl).elim
  suffices ∃ (P : Grass G r q) (v : V q), v ∈ P.space ∧ Chart P v p by
    obtain ⟨P,v,hv,hc⟩ := this
    exact ⟨P,v,a,hv,p,hc,rfl⟩
  clear hz
  cases G with
  | O => exact real_read p hn
  | SO => exact oriented_read p hn
  | U => exact complex_read (hg.2.2 rfl).1 (hg.2.2 rfl).2 p hn
  | framed => exact (hg.1 rfl).elim

lemma keeps_refl (hg : Admissible G r q) (z : Target G r q X) : Keeps z z := by
  by_cases h : z = (Target G r q X).point
  · exact Or.inl ⟨h,rfl⟩
  obtain ⟨P,v,a,h⟩ := reads_exists hg z h
  exact Or.inr ⟨P,P,v,v,a,h,h⟩
end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec
open FramedCollapseSpec (S)
open FramedCollapse (pair split pair_quotient)
open NormalTransport.Stages (CanAdd growCycle grows)
variable {G : StructureGroup} {d n r q l : ℕ} {X : TopCat.{0}}

/-- The point-set task for the structure map is independent of d, including
the basepoint line of the compactified normal parameter. -/
structure Addition (G : StructureGroup) (r q l : ℕ) (X : TopCat.{0}) where
  map : C(Target G r q X × S l,Target G (r+l) (q+l) X)
  base : ∀ y, map ((Target G r q X).point,y) = (Target G (r+l) (q+l) X).point
  pole : ∀ z, map (z,∞) = (Target G (r+l) (q+l) X).point
  hits : ∀ z (y : V l), Hit (map (z,↑y)) ↔ Hit z ∧ y = 0
  action : ∀ z (y : V l) (m : ℕ) (a : Datum G r m q) (b : Datum G l l l)
    (c : Datum G (r+l) (m+l) (q+l)), Standard b → OrderedSum a b c rfl rfl →
    ∀ v t, Reads z a.plane v t → Reads (map (z,↑y)) c.plane (Fin.append v y) t

lemma suspend (D : Addition G r q l X) (f : Map G r q d X) :
    ∃ g : Map G (r+l) (q+l) (d+l) X, Susp f g := by
  let F : S d × S l → Target G (r+l) (q+l) X := fun p => D.map (f.f p.1,p.2)
  let g : S (d+l) → Target G (r+l) (q+l) X := fun p =>
    p.elim (Target G (r+l) (q+l) X).point (F ∘ split (d := d) (l := l))
  have hp (p : S d × S l) : g (pair p) = F p := by
    rcases p with ⟨x,y⟩
    cases x with
    | none =>
      change _ = D.map (f.f ∞,y)
      rw [f.based,D.base]
      rfl
    | some x =>
      cases y with
      | none => exact (D.pole _).symm
      | some y =>
        exact congrArg F (congrArg (fun p : V d × V l =>
          ((↑p.1 : S d),(↑p.2 : S l))) ((Fin.appendHomeomorph d l).symm_apply_apply (x,y)))
  have cg : Continuous g := by
    apply (pair_quotient (d := d) (l := l)).continuous_iff.mpr
    rw [show g ∘ pair = F from funext hp]
    exact D.map.continuous.comp ((f.f.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨⟨⟨g,cg⟩,rfl⟩,?_⟩
  intro x y
  change (f.f ↑x = _ → g (pair (↑x,↑y)) = _) ∧ _
  have hv : g ↑(Fin.append x y) = D.map (f.f ↑x,↑y) := hp (↑x,↑y)
  refine ⟨fun h => hv.trans (by rw [h,D.base]),?_,?_⟩
  · exact (congrArg Hit hv).to_iff.trans (D.hits _ _)
  · intro m a b c hb hc v t ht
    change Reads (g ↑(Fin.append x y)) _ _ _
    rw [hv]
    exact D.action _ _ _ _ _ _ hb hc _ _ ht

theorem stabilization_of_additions
    (h : ∀ G r q, Admissible G r q → ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X]
      l, CanAdd G l → Nonempty (Addition G r q l X)) :
    StructuredZeroSpec.stabilization := by
  intro G r q hg X _ _ d f l hl
  obtain ⟨D⟩ := h G r q hg X l hl
  obtain ⟨g,hs⟩ := suspend D f
  exact ⟨g,hs,fun hf => ⟨susp_regular hl hs hf,fun _ A ha =>
    ⟨growCycle A hl,grows A hl,susp_extract hl hs ha⟩⟩⟩

end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec
open FramedCollapseSpec (S)
open FramedCollapse (stop stop_left stop_right timePath)
variable {G : StructureGroup} {d n r q : ℕ} {X : TopCat.{0}}
  {f g : Map G r q d X} {H : C(I × S d,Target G r q X)}

def slabZeros (H : C(I × S d,Target G r q X)) :=
  {p : I × V d | Hit (H (p.1,↑p.2))}

lemma slab_compact (hg : Admissible G r q) (hh : Hom f g H) : IsCompact (slabZeros H) := by
  have hc : IsClosed {z : Target G r q X | Hit z} := by
    apply closed_hit
    cases G with
    | O => exact real_closed
    | SO => exact oriented_closed
    | U => exact complex_closed (hg.2.2 rfl).1 (hg.2.2 rfl).2
    | framed => exact (hg.1 rfl).elim
  let j : I × V d → I × S d := Prod.map id OnePoint.some
  have hj : IsEmbedding j := IsEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe.isEmbedding
  have e : j '' slabZeros H = H ⁻¹' {z | Hit z} := by
    ext ⟨t,z⟩
    constructor
    · rintro ⟨p,hp,h⟩
      exact h ▸ (show j p ∈ H ⁻¹' {z | Hit z} from hp)
    · intro h
      have hz : z ≠ ∞ := by
        rintro rfl
        exact not_hit ((hh.1 t) ▸ (show Hit (H (t,∞)) from h))
      obtain ⟨y,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hz
      exact ⟨(t,y),h,rfl⟩
  rw [hj.isCompact_iff,e]
  exact (hc.preimage H.continuous).isCompact

def reparam (H : C(I × S d,Target G r q X)) : C(I × S d,Target G r q X) :=
  H.comp ⟨fun p => (stop p.1,p.2),by unfold stop; fun_prop⟩

lemma reparam_hom (hh : Hom f g H) :
    Hom f g (reparam H) ∧ H.HomotopicRel (reparam H)
      {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞} ∧
    ∀ t : I, ∀ x, (t.val < 1/4 → reparam H (t,x) = f.f x) ∧
      (1-1/4 < t.val → reparam H (t,x) = g.f x) := by
  have h₀ : stop 0 = 0 := stop_left _ (by norm_num)
  have h₁ : stop 1 = 1 := stop_right _ (by norm_num)
  have eq (t : I) (x : S d) : reparam H (t,x) = H (stop t,x) := rfl
  refine ⟨⟨fun t => hh.1 _,fun x => by rw [eq,h₀,hh.2.1],
    fun x => by rw [eq,h₁,hh.2.2]⟩,?_,?_⟩
  · let T : I × I × S d → I × S d := fun p => (timePath p.1 p.2.1,p.2.2)
    have ct : Continuous T := by unfold T timePath stop; fun_prop
    refine ⟨{ toFun := H ∘ T
              continuous_toFun := H.continuous.comp ct
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · rintro ⟨t,z⟩
      exact congrArg (fun s => H (s,z)) (show timePath 0 t = t by ext; simp [timePath])
    · rintro ⟨t,z⟩
      exact congrArg (fun s => H (s,z)) (show timePath 1 t = stop t by ext; simp [timePath])
    · rintro s ⟨t,z⟩ hp
      change H (timePath s t,z) = H (t,z)
      change t = 0 ∨ t = 1 ∨ z = ∞ at hp
      rcases hp with rfl|rfl|rfl
      · simp [show timePath s 0 = 0 by ext; simp [timePath,h₀]]
      · simp [show timePath s 1 = 1 by ext; simp [timePath,h₁]]
      · exact (hh.1 _).trans (hh.1 _).symm
  · intro t z
    rw [eq]
    exact ⟨fun h => by rw [stop_left t h,hh.2.1],fun h => by rw [stop_right t h,hh.2.2]⟩

lemma bordant_of_trace {K : C(I × S d,Target G r q X)} {A B : Cycle G n X}
    (ht : ∃ T, Traces K T ∧ Collar T A 0 ∧ Collar T B 1) : Bordant A B := by
  obtain ⟨T,_,ha,hb⟩ := ht
  exact ⟨⟨T,A,B,.refl A,.refl B,ha,hb⟩⟩

end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec SpaceBridge ThomLevels
open FramedCollapseSpec (S)
open NormalTransport.Stages (CanAdd grow coords coords_std grow_order)
open JointGeometry.UniversalBundle JointTopology.Bundles.Grass
open private smashFacts compactifyOpen from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
open private collapseRel_eq_iff finiteThom_t2 finiteThom_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private compactProjectors from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
variable {G : StructureGroup} {r q l m : ℕ} {X : TopCat.{0}}

lemma stage_haus (G : StructureGroup) (r q : ℕ) : T2Space (stage G r q) := by
  cases G with
  | O => exact finiteThom_t2 _ _
  | SO => exact orientedTotalHaus _ _
  | U => exact complexTotalHaus _ _
  | framed => exact inferInstanceAs (T2Space (OnePoint (V r)))

lemma stage_compact (G : StructureGroup) (r q : ℕ) : CompactSpace (stage G r q) := by
  cases G with
  | O => exact finiteThom_compact _ _
  | SO => exact inferInstanceAs (CompactSpace (OnePoint (SOtotal r q)))
  | U => exact inferInstanceAs (CompactSpace (OnePoint (Utotal (r/2) (q/2))))
  | framed => exact inferInstanceAs (CompactSpace (OnePoint (V r)))

structure StageSum (G : StructureGroup) (r q l : ℕ) where
  map : C(stage G r q × S l, stage G (r+l) (q+l))
  base : ∀ y, map ((stage G r q).point,y) = (stage G (r+l) (q+l)).point
  pole : ∀ z, map (z,∞) = (stage G (r+l) (q+l)).point
  action : ∀ z (y : V l) (m : ℕ) (a : Datum G r m q) (b : Datum G l l l)
    (c : Datum G (r+l) (m+l) (q+l)), Standard b → OrderedSum a b c rfl rfl →
    ∀ v ∈ a.plane.space, Chart a.plane v z → Chart c.plane (Fin.append v y) (map (z,↑y))

lemma sum_mem {a : Datum G r m q} {b : Datum G l l l} {c : Datum G (r+l) (m+l) (q+l)}
    (hb : Standard b) (hc : OrderedSum a b c rfl rfl)
    {v : V q} (hv : v ∈ a.plane.space) (y : V l) : Fin.append v y ∈ c.plane.space := by
  let t : b.normal := ⟨y,by rw [hb.1]; trivial⟩
  obtain ⟨z,_,hz⟩ := hc.2.1 (a.iso.symm ⟨v,hv⟩) t
  rw [a.iso.apply_symm_apply,hb.2.1] at hz
  exact (show (c.iso z).val = Fin.append v y from hz) ▸ (c.iso z).property

lemma smash_base {W Z : BasedSpace.{0}} (a : W) (x : Z)
    (h : a = W.point ∨ x = Z.point) : smashPoint W Z a x = (smash W Z).point :=
  Quot.sound ⟨h,Or.inl rfl⟩

lemma smash_extend (W Z B : BasedSpace.{0}) [CompactSpace W] [CompactSpace Z]
    [CompactSpace B] [T2Space W] [T2Space Z] [T2Space B]
    (f : C(W × S l,B)) (h : ∀ y, f (W.point,y) = B.point) :
    ∃ g : C(smash W Z × S l,smash B Z), ∀ w z y,
      g (smashPoint W Z w z,y) = smashPoint B Z (f (w,y)) z := by
  let j : W × Z → smash W Z := fun p => smashPoint W Z p.1 p.2
  have cj : Continuous j := (smashFacts W Z).1
  have sj : Function.Surjective j := fun z => Quot.exists_rep z
  let k := Prod.map j (@id (S l))
  have ck : Continuous k := cj.prodMap continuous_id
  have sk : Function.Surjective k := sj.prodMap Function.surjective_id
  let : T2Space (smash W Z) := (smashFacts W Z).2
  let : T2Space (smash B Z) := (smashFacts B Z).2
  let F : (W × Z) × S l → smash B Z := fun p =>
    smashPoint B Z (f (p.1.1,p.2)) p.1.2
  have cf : Continuous F := (smashFacts B Z).1.comp
    ((f.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
  have eq (a : W) (x : Z) (y : S l) (ha : a = W.point ∨ x = Z.point) :
      F ((a,x),y) = (smash B Z).point :=
    smash_base _ _ (ha.imp_left fun e => by rw [e,h])
  obtain ⟨g,cg,hg⟩ := descendProper k ck.isProperMap sk F cf.isProperMap (by
    rintro ⟨⟨a,x⟩,s⟩ ⟨⟨b,y⟩,t⟩ e
    obtain ⟨e₁,rfl⟩ := Prod.mk.inj (show (j (a,x),s) = (j (b,y),t) from e)
    rcases (collapseRel_eq_iff (S := fun p : W × Z =>
      p.1 = W.point ∨ p.2 = Z.point) (a,x) (b,y)).mp e₁ with he|⟨ha,hb⟩
    · exact congrArg (fun p => F (p,s)) he
    · exact (eq a x s ha).trans (eq b y s hb).symm)
  exact ⟨⟨g,cg.continuous⟩,fun w z y => hg ((w,z),y)⟩

lemma labeled_addition (hg : Admissible G r q) (hl : CanAdd G l)
    (D : StageSum G r q l) (X : TopCat.{0}) [CompactSpace X] [T2Space X] :
    Nonempty (Addition G r q l X) := by
  let W := stage G r q
  let Z := Spaces.plus X
  let B := stage G (r+l) (q+l)
  let : T2Space W := stage_haus _ _ _
  let : T2Space B := stage_haus _ _ _
  let : T2Space Z := inferInstanceAs (T2Space (X ⊕ PUnit))
  let : CompactSpace W := stage_compact _ _ _
  let : CompactSpace B := stage_compact _ _ _
  let : CompactSpace Z := inferInstanceAs (CompactSpace (X ⊕ PUnit))
  obtain ⟨g,hg'⟩ := smash_extend W Z B D.map D.base
  have base (y) : g ((smash W Z).point,y) = (smash B Z).point :=
    (hg' W.point Z.point y).trans (smash_base _ _ (Or.inr rfl))
  have action (z : Target G r q X) (y : V l) (m : ℕ) (a : Datum G r m q)
      (b : Datum G l l l) (c : Datum G (r+l) (m+l) (q+l))
      (hb : Standard b) (hc : OrderedSum a b c rfl rfl)
      (v : V q) (t : X) (hv : Reads z a.plane v t) :
      Reads (g (z,↑y)) c.plane (Fin.append v y) t := by
    obtain ⟨hm,p,hp,rfl⟩ := hv
    exact ⟨sum_mem hb hc hm y,_,D.action p y m a b c hb hc v hm hp,hg' _ _ _⟩
  refine ⟨⟨g,base,?_,?_,action⟩⟩
  · intro z
    obtain ⟨⟨p,x⟩,rfl⟩ := Quot.exists_rep (r := collapseRel
      (fun p : W × Z => p.1 = W.point ∨ p.2 = Z.point)) z
    exact (hg' p x ∞).trans (smash_base _ _ (Or.inl (D.pole p)))
  · intro z y
    by_cases hz : z = (Target G r q X).point
    · subst z
      rw [base]
      exact iff_of_false not_hit (fun h => not_hit h.1)
    obtain ⟨P,v,t,hv⟩ := reads_exists hg z hz
    have ha := action z y _ _ _ _ (coords_std hl) (grow_order (selfDatum P) hl) v t hv
    constructor
    · rintro ⟨Q,b,hb⟩
      have e := (reads_unique ha hb).2.1
      have h := (FramedCollapse.join q l).injective
        (show FramedCollapse.join q l (v,y) = FramedCollapse.join q l (0,0)
          from e.trans (FramedCollapse.join q l).map_zero.symm)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨⟨P,t,hv⟩,rfl⟩
    · rintro ⟨⟨Q,b,hb⟩,rfl⟩
      have ev := (reads_unique hv hb).2.1
      subst v
      rw [show Fin.append (0 : V q) (0 : V l) = 0 from (FramedCollapse.join q l).map_zero] at ha
      exact ⟨_,_,ha⟩

open scoped Matrix
open private continuousSquaredLength from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private compactDisk from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

abbrev RealTotal (r q : ℕ) := JointGeometry.UniversalBundle.Tautological r (Fin q)

lemma real_proj_proper : IsProperMap (fun p : RealTotal r q => p.val.2) := by
  let := compactProjectors (ι := Fin q) r
  have h : IsClosed {p : Grassmannian r q × V q | p.1.val *ᵥ p.2 = p.2} :=
    isClosed_eq ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd)
      continuous_snd
  exact isProperMap_snd_of_compactSpace.comp h.isProperMap_subtypeVal

lemma real_lc : LocallyCompactSpace (RealTotal r q) := by
  let := compactProjectors (ι := Fin q) r
  have h : IsClosed {p : Grassmannian r q × V q | p.1.val *ᵥ p.2 = p.2} :=
    isClosed_eq ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd)
      continuous_snd
  exact h.locallyCompactSpace

def shrinkReal (p : RealTotal r q) : Disk r (Fin q) :=
  ⟨scaleTotal (Real.sqrt (1 + squaredLength p.val.2))⁻¹ p,by
    have h := squaredLength_nonneg p.val.2
    change squaredLength (_ • p.val.2) ≤ 1
    rw [squaredLength_smul,inv_pow,Real.sq_sqrt (by linarith),inv_mul_le_iff₀ (by linarith)]
    linarith⟩

lemma round_len (p : RealTotal r q) :
    1 - squaredLength (shrinkReal p).val.val.2 = (1 + squaredLength p.val.2)⁻¹ := by
  have h := squaredLength_nonneg p.val.2
  change 1 - squaredLength ((Real.sqrt (1 + squaredLength p.val.2))⁻¹ • p.val.2) = _
  rw [squaredLength_smul,inv_pow,Real.sq_sqrt (by linarith)]
  field_simp
  ring

lemma round_open : IsOpenEmbedding (@shrinkReal r q) := by
  let inv := fun p : Disk r (Fin q) =>
    scaleTotal (Real.sqrt (1 - squaredLength p.val.val.2))⁻¹ p.val
  have hl : Function.LeftInverse inv (@shrinkReal r q) := by
    intro p
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (Real.sqrt (1 - squaredLength (shrinkReal p).val.val.2))⁻¹ •
      ((Real.sqrt (1 + squaredLength p.val.2))⁻¹ • p.val.2) = _
    rw [round_len,Real.sqrt_inv,inv_inv,smul_inv_smul₀]
    exact (Real.sqrt_pos.mpr (by linarith [squaredLength_nonneg p.val.2])).ne'
  have hro (p : RealTotal r q) : squaredLength (shrinkReal p).val.val.2 < 1 := by
    rw [← sub_pos,round_len]
    exact inv_pos.mpr (by linarith [squaredLength_nonneg p.val.2])
  have hr (p : Disk r (Fin q)) (hp : squaredLength p.val.val.2 < 1) :
      shrinkReal (inv p) = p := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (Real.sqrt (1+squaredLength ((Real.sqrt (1-squaredLength p.val.val.2))⁻¹ •
      p.val.val.2)))⁻¹ • ((Real.sqrt (1-squaredLength p.val.val.2))⁻¹ • p.val.val.2) = _
    rw [squaredLength_smul,inv_pow,Real.sq_sqrt (by linarith)]
    have e : 1 + (1-squaredLength p.val.val.2)⁻¹ * squaredLength p.val.val.2 =
        (1-squaredLength p.val.val.2)⁻¹ := by
      field_simp
      ring
    rw [e,Real.sqrt_inv,inv_inv,smul_inv_smul₀ (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne']
  have co : Continuous (@shrinkReal r q) := by
    have cv : Continuous (fun p : RealTotal r q => p.val.2) :=
      continuous_snd.comp continuous_subtype_val
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_const.add (continuousSquaredLength.comp cv)).sqrt.inv₀
        (fun p => (Real.sqrt_pos.mpr (by
          change 0 < 1 + squaredLength p.val.2
          linarith [squaredLength_nonneg p.val.2])).ne')).smul cv)
  let U := {p : Disk r (Fin q) | squaredLength p.val.val.2 < 1}
  have cv : Continuous (fun p : Disk r (Fin q) => p.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have ho : IsOpen U := isOpen_lt (continuousSquaredLength.comp cv) continuous_const
  have ci : ContinuousOn inv U := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt.prodMk
      (((continuous_const.sub (continuousSquaredLength.comp cv)).sqrt.continuousAt.inv₀
        (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne').smul cv.continuousAt)
  let e : OpenPartialHomeomorph (RealTotal r q) (Disk r (Fin q)) :=
    { toFun := shrinkReal
      invFun := inv
      source := univ
      target := U
      map_source' := fun p _ => hro p
      map_target' := fun _ _ => trivial
      left_inv' := fun p _ => hl p
      right_inv' := hr
      open_source := isOpen_univ
      open_target := ho
      continuousOn_toFun := co.continuousOn
      continuousOn_invFun := ci }
  exact e.isOpenEmbedding rfl

lemma real_homeo (r q : ℕ) :
    ∃ e : FiniteThom r (Fin q) ≃ₜ OnePoint (RealTotal r q),
      e (basepoint _) = ∞ ∧
      ∀ p, e (diskClass _ (shrinkReal p)) = OnePoint.some p := by
  let := real_lc (r := r) (q := q)
  let := compactDisk (ι := Fin q) r
  let i : RealTotal r q → Unit ⊕ Disk r (Fin q) := Sum.inr ∘ shrinkReal
  have hi : IsOpenEmbedding i := IsOpenEmbedding.inr.comp round_open
  let s := Sum.elim (fun _ : Unit => True) (@onSphere r (Fin q) _)
  have hs (p) : s p ↔ p ∉ range i := by
    constructor
    · rintro h ⟨a,rfl⟩
      change squaredLength (shrinkReal a).val.val.2 = 1 at h
      have eq := round_len a
      rw [h,sub_self] at eq
      exact (inv_pos.mpr (show 0 < 1 + squaredLength a.val.2 by
        linarith [squaredLength_nonneg a.val.2])).ne eq
    · intro h
      rcases p with _|p
      · trivial
      by_contra hn
      have ht : 0 < 1 - squaredLength p.val.val.2 := sub_pos.mpr (lt_of_le_of_ne p.property hn)
      let t := Real.sqrt (1 - squaredLength p.val.val.2)
      have ht2 : t^2 = 1 - squaredLength p.val.val.2 := Real.sq_sqrt ht.le
      apply h
      refine ⟨scaleTotal t⁻¹ p.val, congrArg Sum.inr ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change (Real.sqrt (1+squaredLength (t⁻¹ • p.val.val.2)))⁻¹ • (t⁻¹ • p.val.val.2) = _
      have tp : 0 < t := Real.sqrt_pos.mpr ht
      have e : 1 + squaredLength (t⁻¹ • p.val.val.2) = (t⁻¹)^2 := by
        rw [squaredLength_smul,inv_pow]
        field_simp
        linarith
      rw [e,Real.sqrt_sq (inv_pos.mpr tp).le,inv_inv,smul_inv_smul₀ tp.ne']
  exact compactifyOpen i hi s hs (Sum.inl ()) trivial

def fullBlock (y : V l) : RealTotal l l :=
  ⟨(⟨1, by simp [ProjectorCondition]⟩,y),by simp⟩

def appendReal (p : RealTotal r q × V l) : RealTotal (r+l) (q+l) :=
  reindexTotal finSumFinEquiv (blockTotal p.1 (fullBlock p.2))

lemma appendReal_vec (p : RealTotal r q) (y : V l) :
    (appendReal (p,y)).val.2 = Fin.append p.val.2 y := by
  funext i
  cases i using Fin.addCases <;> simp [appendReal,reindexTotal,blockTotal,fullBlock]

lemma appendReal_proper : IsProperMap (@appendReal r q l) := by
  have hv : (fun p : RealTotal (r+l) (q+l) => p.val.2) ∘ appendReal =
      (Fin.appendHomeomorph q l) ∘ Prod.map (fun p : RealTotal r q => p.val.2) id :=
    funext fun p => appendReal_vec _ _
  have hp : IsProperMap ((fun p : RealTotal (r+l) (q+l) => p.val.2) ∘
      (@appendReal r q l)) := by
    rw [hv]
    exact (Fin.appendHomeomorph q l).isProperMap.comp (real_proj_proper.prodMap isProperMap_id)
  apply isProperMap_of_comp_of_t2 _ (continuous_snd.comp continuous_subtype_val) hp
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_prodMk.mpr
  refine ⟨?_,hp.continuous⟩
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [blockTotal,JointGeometry.UniversalBundle.reindex,
      Matrix.reindex_apply,blockSum] <;> fun_prop

lemma pairCompact {A B D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] [T2Space (OnePoint A)] [T2Space (OnePoint B)] [T2Space D] [LocallyCompactSpace D]
    (f : A × B → D) (hf : IsProperMap f) :
    ∃ g : C(OnePoint A × OnePoint B,OnePoint D),
      (∀ y, g (∞,y) = ∞) ∧ (∀ z, g (z,∞) = ∞) ∧
      ∀ (a : A) (b : B), g (↑a,↑b) = OnePoint.some (f (a,b)) := by
  let : T2Space A := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : T2Space B := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace A := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : LocallyCompactSpace B := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  obtain ⟨e,hb,hd⟩ := exteriorOfHausdorff A B
  have h : Continuous (OnePoint.map f) := OnePoint.continuous_map hf.continuous (by
    rw [coclosedCompact_eq_cocompact,coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp hf).2)
  let X := compactify A
  let Y := compactify B
  let : CompactSpace X := inferInstanceAs (CompactSpace (OnePoint A))
  let : CompactSpace Y := inferInstanceAs (CompactSpace (OnePoint B))
  let : T2Space X := inferInstanceAs (T2Space (OnePoint A))
  let : T2Space Y := inferInstanceAs (T2Space (OnePoint B))
  have c : Continuous (fun p : OnePoint A × OnePoint B =>
    smashPoint X Y p.1 p.2) := (smashFacts X Y).1
  refine ⟨⟨_,h.comp (e.continuous.comp c)⟩,?_,?_,?_⟩
  · intro y
    change OnePoint.map f (e (smashPoint X Y ∞ y)) = ∞
    exact congrArg (OnePoint.map f) ((congrArg e (smash_base (W := X) (Z := Y) X.point y (Or.inl rfl))).trans hb)
  · intro z
    change OnePoint.map f (e (smashPoint X Y z ∞)) = ∞
    exact congrArg (OnePoint.map f) ((congrArg e (smash_base (W := X) (Z := Y) z Y.point (Or.inr rfl))).trans hb)
  · intro a b
    change OnePoint.map f (e (pairClass (X := X) (Y := Y) (OnePoint.some a) (OnePoint.some b))) = _
    rw [hd,OnePoint.map_some]

lemma sum_space {a : Datum G r m q} {b : Datum G l l l} {c : Datum G (r+l) (m+l) (q+l)}
    (hb : Standard b) (hc : OrderedSum a b c rfl rfl)
    (P : Submodule ℝ (V (q+l))) (hp : Module.finrank ℝ P = r+l)
    (h : ∀ v ∈ a.plane.space, ∀ y : V l, Fin.append v y ∈ P) : c.plane.space = P := by
  let E := IsotopyLift.join a.plane.space l
  have eq : Module.finrank ℝ (IsotopyLift.block a.plane.space l) = r+l := by
    rw [← E.finrank_eq,Module.finrank_prod,a.plane.rank]
    simp [V]
  have aux (Q : Submodule ℝ (V (q+l))) (hq : Module.finrank ℝ Q = r+l)
      (hh : ∀ v ∈ a.plane.space, ∀ y : V l, Fin.append v y ∈ Q) :
      IsotopyLift.block a.plane.space l = Q := by
    apply Submodule.eq_of_le_of_finrank_eq _ (eq.trans hq.symm)
    intro v hv
    obtain ⟨⟨u,y⟩,he⟩ := E.surjective ⟨v,hv⟩
    rw [← show Fin.append u.val y = v from congrArg Subtype.val he]
    exact hh _ u.property _
  exact (aux _ c.plane.rank (fun _ hv => sum_mem hb hc hv)).symm.trans (aux _ hp h)

lemma stage_real (r q l : ℕ) : Nonempty (StageSum .O r q l) := by
  let := real_lc (r := r) (q := q)
  let := real_lc (r := r+l) (q := q+l)
  obtain ⟨e,eb,ep⟩ := real_homeo r q
  obtain ⟨d,db,dp⟩ := real_homeo (r+l) (q+l)
  obtain ⟨g,hb,hp,hg⟩ := pairCompact _ (@appendReal_proper r q l)
  let f : C(stage .O r q × S l,stage .O (r+l) (q+l)) :=
    ⟨_,d.symm.continuous.comp (g.continuous.comp (e.continuous.prodMap continuous_id))⟩
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro y
    change d.symm (g (e (basepoint _),y)) = basepoint _
    rw [eb,hb,←db,d.symm_apply_apply]
  · intro z
    change d.symm (g (e z,∞)) = basepoint _
    rw [hp,←db,d.symm_apply_apply]
  intro z y m a b c hstd hc v hv hz
  obtain ⟨p,_,rfl,he,hv'⟩ := hz
  rw [he] at hv
  let t : RealTotal r q := ⟨(p.val.val.1,v),(memPlane _ _).mp hv⟩
  have ht : p = shrinkReal t := Subtype.ext (Subtype.ext (Prod.ext rfl hv'))
  let u := appendReal (t,y)
  refine ⟨shrinkReal u,?_,?_,?_,?_⟩
  · have h := round_len u
    intro h'
    change squaredLength (shrinkReal u).val.val.2 = 1 at h'
    rw [h',sub_self] at h
    exact (inv_pos.mpr (show 0 < 1 + squaredLength u.val.2 by
      linarith [squaredLength_nonneg u.val.2])).ne h
  · change d.symm (g (e (diskClass onSphere p),↑y)) = diskClass onSphere (shrinkReal u)
    rw [ht,ep,hg,←dp,d.symm_apply_apply]
  · apply sum_space hstd hc _ (planeRank _)
    intro w hw x
    rw [he] at hw
    let t' : RealTotal r q := ⟨(p.val.val.1,w),(memPlane _ _).mp hw⟩
    rw [← show (appendReal (t',x)).val.2 = Fin.append w x from appendReal_vec _ _]
    exact (memPlane _ _).mpr (appendReal (t',x)).property
  · change (Real.sqrt (1+squaredLength u.val.2))⁻¹ • u.val.2 = _
    rw [show u.val.2 = Fin.append v y from appendReal_vec _ _]

section
open JointTopology.Bundles JointTopology.Bundles.Frames Charts Models
variable {K : Type} [RCLike K] {s : ℕ}

def lastFrame (K : Type) [RCLike K] (s : ℕ) : Frame K s s :=
  frameOfLinear LinearMap.id (by intros; rfl)

def moreFrame (a : Frame K r q) (s : ℕ) : Frame K (r+s) (q+s) :=
  blockFrame (Function.Embedding.refl _) a (lastFrame K s)

lemma more_eval (a : Frame K r q) (v : Std K r) (w : Std K s) (i : Fin (q+s)) :
    (moreFrame a s).eval (Fin.append v w) i.val =
    Fin.append (fun k : Fin q => a.eval v k.val) w i := by
  let e := Function.Embedding.refl (Fin (q+s))
  refine (blockFrame_spec e a (lastFrame K s) v w (e i)).trans ?_
  rw [e.injective.extend_apply]
  have h : (fun k : Fin s => (lastFrame K s).eval w k.val) = w := by
    funext k
    exact zeroPad_fin w k
  rw [h]

lemma prepend_proper {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] (a : A) : IsProperMap (fun b : B => (a,b)) :=
  isProperMap_of_comp_of_t2 (continuous_const.prodMk continuous_id) continuous_snd isProperMap_id

lemma stage_block {T : ℕ → ℕ → Type} [∀ n m, TopologicalSpace (T n m)]
    {evl : ∀ r q, Raw K r q → T r q}
    (ht : ∀ n m, T2Space (OnePoint (T n m)))
    (hp : ∀ n m, IsProperMap (evl n m)) (hs : ∀ n m, Function.Surjective (evl n m))
    (he : RespectsBlocks T evl) (p : V l ≃ₜ Std K s) (r q : ℕ) :
    ∃ g : C(OnePoint (T r q) × S l,OnePoint (T (r+s) (q+s))),
      (∀ y, g (∞,y) = ∞) ∧ (∀ z, g (z,∞) = ∞) ∧
      ∀ a v (y : V l), g (↑(evl r q (a,v)),↑y) =
        OnePoint.some (evl _ _ (moreFrame a s,Fin.append v (p y))) := by
  let := ht
  let : ∀ n m, T2Space (T n m) := fun _ _ =>
    OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (T (r+s) (q+s)) :=
    OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : T2Space (Frame K s s) := frameHausdorff
  let : T2Space (Frame K (q+s) (q+s)) := frameHausdorff
  obtain ⟨g,hg,h⟩ := finiteBlockMap hp hs he r s q s (q+s)
  let c : Frame K (q+s) (q+s) := coordinateFrame (Function.Embedding.refl _)
  have pp := (hp s s).comp ((prepend_proper (lastFrame K s)).comp p.isProperMap)
  have pf := hg.comp ((prepend_proper c).comp ((isProperMap_id (X := T r q)).prodMap pp))
  obtain ⟨f,hb,hd,hf⟩ := pairCompact _ pf
  refine ⟨f,hb,hd,fun a v y => (hf _ _).trans ?_⟩
  exact congrArg OnePoint.some (h c a (lastFrame K s) v (p y))
end

open JointTopology.Bundles Charts Models

lemma stage_oriented (r q l : ℕ) : Nonempty (StageSum .SO r q l) := by
  obtain ⟨f,hb,hp,he⟩ := stage_block orientedTotalHaus
    (fun n m => properEvaluation (Models.oriented n m) (orientedTotalHaus n m))
    (fun n m => evaluationSurj (Models.oriented n m) oriented_surjective)
    oriented_respectsBlocks (Homeomorph.refl (V l)) r q
  refine ⟨⟨f,hb,hp,?_⟩⟩
  intro z y m a b c hstd hc v _ hz
  obtain ⟨A,w,e,rfl,hcol,hsg,hw⟩ := hz
  let u := e.map a.iso.symm
  let L : b.normal ≃ₗ[ℝ] V l :=
    (LinearEquiv.ofEq b.normal ⊤ hstd.1).trans Submodule.topEquiv
  let t := (Pi.basisFun ℝ (Fin l)).map L.symm
  have ht (i : Fin l) : (t i).val = Pi.single i 1 := by
    change L (t i) = _
    simp [t,Pi.basisFun_apply]
  obtain ⟨E,hs,_,hE⟩ := hc.2.2 u t
  refine ⟨moreFrame A l,Fin.append w y,E.map c.iso,he A w y,?_,?_,?_⟩
  · intro j i
    rw [Module.Basis.map_apply]
    have h (x : a.normal) (d : b.normal)
        (hj : (E j).val = Fin.append x.val d.val) :
        (c.iso (E j)).val = Fin.append (a.iso x).val d.val := by
      obtain ⟨z,hz,he'⟩ := hc.2.1 x d
      rw [show E j = z from Subtype.ext (hj.trans hz.symm)]
      rw [hstd.2.1 d] at he'
      exact he'
    change _ = (moreFrame A l).eval (Pi.single j 1) i.val
    cases j using Fin.addCases with
    | left k =>
      have hj := hE (Fin.castAdd l k)
      simp only [Fin.cast_refl,id_eq,Fin.append_left] at hj
      have hk : (Pi.single (Fin.castAdd l k) 1 : V (r+l)) =
          Fin.append (Pi.single k 1) (0 : V l) := by
        funext j
        cases j using Fin.addCases <;> simp [Pi.single_apply,Fin.ext_iff]; omega
      rw [h (u k) 0 hj,hk,more_eval]
      simp only [u,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,Submodule.coe_zero]
      rw [show (e k).val = _ from funext (hcol k)]
      rfl
    | right k =>
      have hj := hE (Fin.natAdd r k)
      simp only [Fin.cast_refl,id_eq,Fin.append_right] at hj
      have hk : (Pi.single (Fin.natAdd r k) 1 : V (r+l)) =
          Fin.append (0 : V r) (Pi.single k 1) := by
        funext j
        cases j using Fin.addCases <;> simp [Pi.single_apply,Fin.ext_iff]; omega
      rw [h 0 (t k) hj,hk,more_eval,ht,map_zero,map_zero]
      rfl
  · have hu : u.map a.iso = e := by ext; simp [u]
    have hdet : (fun i j : Fin l => (t j).val i) = (1 : Matrix (Fin l) (Fin l) ℝ) := by
      ext i j
      simp [ht,Matrix.one_apply,Pi.single_apply]
    change orient c E = _
    rw [hs,hstd.2.2 rfl,hdet,Matrix.det_one,orient,hu,hsg]
    simp
  · intro i
    rw [more_eval,show v = _ from funext hw]

def packComplex (hl : Even l) : V l ≃ₜ Frames.Std ℂ (l/2) where
  toFun y i := ⟨y ⟨2*i.val,by omega⟩,y ⟨2*i.val+1,by omega⟩⟩
  invFun z j :=
    let i : Fin (l/2) := ⟨j.val/2,by rw [Nat.even_iff] at hl; omega⟩
    if Even j.val then (z i).re else (z i).im
  left_inv y := by
    funext j
    dsimp
    split <;> rename_i h <;> rw [Nat.even_iff] at h <;> apply congrArg y <;> apply Fin.ext <;> dsimp <;> omega
  right_inv z := by
    funext i
    apply Complex.ext <;> simp [show (2*i.val+1)/2 = i.val by omega]
  continuous_toFun := by
    apply continuous_pi
    intro i
    have h : Continuous (fun y : V l => (y ⟨2*i.val,by omega⟩,y ⟨2*i.val+1,by omega⟩)) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h
  continuous_invFun := by
    apply continuous_pi
    intro i
    dsimp
    split <;> fun_prop

lemma more_complex (hq : Even q) (hl : Even l) (a : Frame ℂ r (q/2))
    (v : Frames.Std ℂ r) (y : V l) :
    realify (q+l) ((moreFrame a (l/2)).eval (Fin.append v (packComplex hl y))) =
      Fin.append (realify q (a.eval v)) y := by
  rw [Nat.even_iff] at hq
  have el := Nat.even_iff.mp hl
  funext i
  cases i using Fin.addCases with
  | left i =>
    let j : Fin (q/2) := ⟨i.val/2,by omega⟩
    have h := more_eval a v (packComplex hl y) (Fin.castAdd (l/2) j)
    rw [Fin.append_left] at h
    simp only [Fin.append_left,realify,Fin.val_castAdd]
    dsimp [j] at h
    rw [h]
  | right i =>
    let j : Fin (l/2) := ⟨i.val/2,by omega⟩
    have h := more_eval a v (packComplex hl y) (Fin.natAdd (q/2) j)
    rw [Fin.append_right] at h
    simp only [Fin.append_right,realify,Fin.val_natAdd]
    rw [show (q+i.val)/2 = (Fin.natAdd (q/2) j).val by simp [j]; omega,h]
    split <;> rename_i hi <;> rw [Nat.even_iff] at hi <;>
      dsimp [packComplex,j] <;> apply congrArg y <;> apply Fin.ext <;> dsimp <;> omega

lemma stage_complex (hr : Even r) (hq : Even q) (hl : Even l) :
    Nonempty (StageSum .U r q l) := by
  have er : (r+l)/2 = r/2+l/2 := by
    have := Nat.even_iff.mp hr
    omega
  have eq : (q+l)/2 = q/2+l/2 := by
    have := Nat.even_iff.mp hq
    omega
  have hP := @complex_base (r+l) (q+l) (hr.add hl) (hq.add hl)
  rw [er,eq] at hP
  suffices ∃ g : C(OnePoint (Utotal (r/2) (q/2)) × S l,OnePoint (Utotal ((r+l)/2) ((q+l)/2))),
      (∀ y, g (∞,y) = ∞) ∧ (∀ z, g (z,∞) = ∞) ∧
      ∀ (t : Utotal (r/2) (q/2)) (y : V l),
      ∃ u : Utotal ((r+l)/2) ((q+l)/2), g (↑t,↑y) = OnePoint.some u ∧
        (∃ P : Grass .U (r+l) (q+l), (P.space : Set (V (q+l))) =
          realify (q+l) '' (u.base.space : Set (ℕ → ℂ))) ∧
        (∀ v ∈ t.base.space, ∀ w : V l, Fin.append (realify q v) w ∈
          realify (q+l) '' (u.base.space : Set (ℕ → ℂ))) ∧
        Fin.append (realify q t.vector.val) y = realify (q+l) u.vector.val by
    obtain ⟨g,hb,hp,hg⟩ := this
    refine ⟨⟨g,hb,hp,?_⟩⟩
    intro z y m a b c hs hc v _ hz
    obtain ⟨t,rfl,ht,rfl⟩ := hz
    obtain ⟨u,hu,⟨P,hP'⟩,hm,he⟩ := hg t y
    refine ⟨u,hu,?_,he⟩
    suffices c.plane.space = P.space by rw [this,hP']
    apply sum_space hs hc _ P.rank
    intro x hx w
    change x ∈ (a.plane.space : Set _) at hx
    rw [ht] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    change _ ∈ (P.space : Set (V (q+l)))
    rw [hP']
    exact hm v hv w
  rw [er,eq]
  obtain ⟨f,hb,hp,he⟩ := stage_block complexTotalHaus
    (fun n m => properEvaluation (Models.standard ℂ n m) (complexTotalHaus n m))
    (fun n m => evaluationSurj (Models.standard ℂ n m) span_surjective)
    complex_respectsBlocks (packComplex hl) (r/2) (q/2)
  refine ⟨f,hb,hp,?_⟩
  intro t y
  obtain ⟨⟨a,x⟩,rfl⟩ := evaluationSurj (Models.standard ℂ (r/2) (q/2)) span_surjective t
  refine ⟨_,he a x y,hP (moreFrame a (l/2)),?_,(more_complex hq hl a x y).symm⟩
  rintro _ ⟨z,rfl⟩ w
  exact ⟨_,⟨Fin.append z (packComplex hl w),rfl⟩,more_complex hq hl a z w⟩

theorem stabilization : StructuredZeroSpec.stabilization := by
  apply stabilization_of_additions
  intro G r q hg X _ _ l hl
  suffices Nonempty (StageSum G r q l) by
    obtain ⟨D⟩ := this
    exact labeled_addition hg hl D X
  cases G with
  | O => exact stage_real r q l
  | SO => exact stage_oriented r q l
  | U => exact stage_complex (hg.2.2 rfl).1 (hg.2.2 rfl).2 (hl rfl)
  | framed => exact (hg.1 rfl).elim

end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec
open FramedCollapse (Local nearHomeo normal_chart local_smooth_add uniform_small)
open SmoothManifolds.EuclideanTubular.NormalFrames
open SmoothManifolds.EuclideanTubularData (dotOrthogonal)
open JointGeometry.UniversalBundle
open scoped Manifold
variable {G : StructureGroup} {n : ℕ} {X : TopCat.{0}}

def center (A : Cycle G n X) (x : A.M) : Normal A := ⟨(x,0),Submodule.zero_mem _⟩

def offset (A : Cycle G n X) (z : Normal A) := A.emb z.val.1 + z.val.2

lemma offset_local (A : Cycle G n X) (x : A.M) : Local (offset A) (center A x) := by
  classical
  have hx : A.M.model.IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ A.M.model.boundary A.M
    simp [A.closed.2]
  let e := extChartAt A.M.model x
  let f := A.emb ∘ e.symm
  let D := fderiv ℝ f
  have ht : e x ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.mp hx
  obtain ⟨hf,hi,hr⟩ := normal_chart A.embedded x hx
  obtain ⟨U,ho,hu,hxU,B,K,hB,hK,hBK⟩ := exists_local_normal_frames isOpen_interior D
    (hf.fderiv_of_isOpen isOpen_interior (by simp)) _ ht hi
  have ce : ContinuousAt e x := (contMDiffAt_extChartAt (n := 1)).continuousAt
  have ev : ∀ᶠ y in 𝓝 x, e y ∈ U ∧ y ∈ e.source ∧
      LinearMap.range (B (e y)).toLinearMap = (A.data y).normal := by
    filter_upwards [hr,ce.eventually (ho.eventually_mem hxU),
      show e.source ∈ 𝓝 x from extChartAt_source_mem_nhds x] with y hy my sy
    refine ⟨my,sy,?_⟩
    rw [(hBK _ my).1,show LinearMap.range (D (e y)).toLinearMap = _ from hy]
    apply SetLike.ext
    intro v
    rw [A.normal y]
    exact ⟨fun h u => h _ ⟨u,rfl⟩,fun h _ ⟨u,he⟩ => he ▸ h u⟩
  let F := fun z : Normal A => (e z.val.1,K (e z.val.1) z.val.2)
  let J := fun z : V A.M.dim × V (A.d - A.M.dim) => (e.symm z.1,B z.1 z.2)
  let R := fun z => if h : (J z).2 ∈ (A.data (J z).1).normal then
    (⟨J z,h⟩ : Normal A) else center A x
  have h₁ : ∀ᶠ z in 𝓝 (center A x), ContinuousAt F z ∧ R (F z) = z := by
    filter_upwards [(continuous_fst.comp continuous_subtype_val).continuousAt.eventually ev]
      with z hz
    have c := (continuousOn_extChartAt x).continuousAt
      ((isOpen_extChartAt_source _).mem_nhds hz.2.1)
    have u := c.comp (continuous_fst.comp continuous_subtype_val).continuousAt
    have he : J (F z) = z.val := by
      apply Prod.ext
      · exact e.left_inv hz.2.1
      · apply (hBK _ hz.1).2.2
        rw [← (hBK _ hz.1).1,hz.2.2]
        exact z.property
    refine ⟨u.prodMk_nhds (((hK.continuousOn.continuousAt
      (ho.mem_nhds hz.1)).comp (f := fun p : Normal A => e p.val.1) u).clm_apply (continuous_snd.comp continuous_subtype_val).continuousAt),?_⟩
    simp [R,he,z.property]
  have cs : ContinuousAt e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x (n := 1)).continuousWithinAt.continuousAt
      (mem_interior_iff_mem_nhds.mp ht)
  have ts : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt,e.left_inv (mem_extChartAt_source x)] using cs
  have h₂ : ∀ᶠ z in 𝓝 (F (center A x)), ContinuousAt R z ∧ F (R z) = z := by
    have hv : ∀ᶠ p in 𝓝 (e x), p ∈ interior e.target ∧ p ∈ U ∧
        LinearMap.range (B p).toLinearMap = (A.data (e.symm p)).normal := by
      filter_upwards [ts.eventually ev,isOpen_interior.eventually_mem ht] with p hp hpt
      rw [e.right_inv (interior_subset hpt)] at hp
      exact ⟨hpt,hp.1,hp.2.2⟩
    have eq : Subtype.val ∘ R =ᶠ[𝓝 (F (center A x))] J := by
      filter_upwards [continuous_fst.continuousAt.eventually hv] with z hz
      have hm : (J z).2 ∈ (A.data (J z).1).normal := hz.2.2 ▸
        (show B z.1 z.2 ∈ LinearMap.range (B z.1).toLinearMap from ⟨_,rfl⟩)
      simp [R,hm]
    filter_upwards [eq.eventuallyEq_nhds,continuous_fst.continuousAt.eventually hv] with z he hz
    refine ⟨IsInducing.subtypeVal.continuousAt_iff.mpr (ContinuousAt.congr ?_ he.symm),?_⟩
    · exact (((continuousOn_extChartAt_symm x).continuousAt
        (mem_interior_iff_mem_nhds.mp hz.1)).comp continuous_fst.continuousAt).prodMk_nhds
        (((hB.continuousOn.continuousAt (ho.mem_nhds hz.2.1)).comp
          continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt)
    · simp only [F,show (R z).val = J z from he.self_of_nhds,J,
        e.right_inv (interior_subset hz.1),(hBK _ hz.2.1).2.1]
  obtain ⟨a,ha,ea,_⟩ := nearHomeo h₁ h₂
  have h := local_smooth_add (g := f) (B := B)
    (hf.contDiffAt (isOpen_interior.mem_nhds ht)) (hB.contDiffAt (ho.mem_nhds hxU))
    hi (Function.LeftInverse.injective (hBK _ hxU).2.1) (hBK _ hxU).1
  have hl : Local F (center A x) := ⟨a,ha,EventuallyEq.of_eq ea.symm⟩
  apply Local.congr (Local.comp (by simpa only [F,center,map_zero] using h) hl)
  filter_upwards [h₁,(continuous_fst.comp continuous_subtype_val).continuousAt.eventually ev]
    with z _ hz
  dsimp only [Function.comp_apply] at hz
  change _ = A.emb (e.symm (e z.val.1)) + B (e z.val.1) (K (e z.val.1) z.val.2)
  rw [e.left_inv hz.2.1,(hBK _ hz.1).2.2]
  · rfl
  rw [← (hBK _ hz.1).1,hz.2.2]
  exact z.property

def denom {A : Cycle G n X} (c : ℝ) (p : Normal A) :=
  1 + c * squaredLength p.val.2

def shrink {A : Cycle G n X} (c : ℝ) (p : Normal A) : Normal A :=
  ⟨(p.val.1,(Real.sqrt (denom c p))⁻¹ • p.val.2),Submodule.smul_mem _ _ p.property⟩

variable {A : Cycle G n X} {p : Normal A} {c : ℝ}

lemma denom_cancel (h : 0 < denom c p) :
    denom (-c) (shrink c p) = (denom c p)⁻¹ := by
  change 1 + -c * squaredLength ((Real.sqrt (denom c p))⁻¹ • p.val.2) = _
  rw [squaredLength_smul,inv_pow,Real.sq_sqrt h.le]
  field_simp
  unfold denom
  ring

lemma shrink_cancel (h : 0 < denom c p) : shrink (-c) (shrink c p) = p := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (Real.sqrt (denom (-c) (shrink c p)))⁻¹ •
    ((Real.sqrt (denom c p))⁻¹ • p.val.2) = _
  rw [denom_cancel h,Real.sqrt_inv,inv_inv,smul_inv_smul₀ (Real.sqrt_pos.mpr h).ne']

open private continuousSquaredLength from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

lemma denom_cont (A : Cycle G n X) (c : ℝ) : Continuous (fun p : Normal A => denom c p) :=
  continuous_const.add (continuous_const.mul
    (continuousSquaredLength.comp (continuous_snd.comp continuous_subtype_val)))

lemma shrink_cont (h : 0 < denom c p) : ContinuousAt (@shrink G n X A c) p := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  exact (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk_nhds
    (((denom_cont A c).sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr h).ne').smul
      (continuous_snd.comp continuous_subtype_val).continuousAt)

lemma denom_pos (hc : 0 < c) (p : Normal A) : 0 < denom c p :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (squaredLength_nonneg _))

lemma shrink_open (A : Cycle G n X) (hc : 0 < c) :
    IsOpenEmbedding (fun p : Normal A => shrink c p) := by
  let e : OpenPartialHomeomorph (Normal A) (Normal A) :=
    { toFun := shrink c
      invFun := shrink (-c)
      source := univ
      target := {p | 0 < denom (-c) p}
      map_source' := fun p _ => by
        change 0 < denom (-c) (shrink c p)
        rw [denom_cancel (denom_pos hc p)]
        exact inv_pos.mpr (denom_pos hc p)
      map_target' := fun _ _ => trivial
      left_inv' := fun p _ => shrink_cancel (denom_pos hc p)
      right_inv' := fun p h => by simpa only [neg_neg] using
        (shrink_cancel (show 0 < denom (-c) p from h))
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (denom_cont A (-c))
      continuousOn_toFun := fun p _ => (shrink_cont (denom_pos hc p)).continuousWithinAt
      continuousOn_invFun := fun _ h => (shrink_cont h).continuousWithinAt }
  exact e.isOpenEmbedding rfl

lemma shrink_bound (hc : 0 < c) (p : Normal A) :
    ‖(shrink c p).val.2‖ < Real.sqrt c⁻¹ := by
  have h := inv_pos.mpr (denom_pos hc p)
  rw [← denom_cancel (denom_pos hc p),denom,neg_mul] at h
  have h' : squaredLength (shrink c p).val.2 < c⁻¹ := by
    rw [← one_div,lt_div_iff₀ hc,mul_comm]
    linarith
  apply (pi_norm_lt_iff (Real.sqrt_pos.mpr (inv_pos.mpr hc))).mpr
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j => ((shrink c p).val.2 j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h')

lemma normal_uniform {P : Normal A → Prop} (h : ∀ x, ∀ᶠ z in 𝓝 (center A x), P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Normal A, ‖z.val.2‖ < r → P z := by
  let : CompactSpace A.M := A.closed.1
  have small : ∀ x : A.M, ∀ᶠ z in 𝓝 (x,(0 : V A.d)),
      ∀ hz : z.2 ∈ (A.data z.1).normal, P ⟨z,hz⟩ := by
    intro x
    have hx := h x
    rw [nhds_subtype_eq_comap] at hx
    obtain ⟨s,hs,he⟩ := hx
    exact mem_of_superset hs (fun z hz hm => he (show (⟨z,hm⟩ : Normal A) ∈ Subtype.val ⁻¹' s from hz))
  obtain ⟨r,hr,k⟩ := uniform_small small
  exact ⟨r,hr,fun z hz => k z.val.1 z.val.2 hz z.property⟩

theorem tube_open (A : Cycle G n X) {P : Normal A → Prop}
    (h : ∀ x, ∀ᶠ z in 𝓝 (center A x), P z) :
    ∀ᶠ c : ℝ in atTop, 0 < c ∧ IsOpenEmbedding (tube A c) ∧
      ∀ p : Normal A, P (shrink c p) := by
  let : CompactSpace A.M := A.closed.1
  have cc : Continuous (center A) :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  have cf : Continuous (offset A) := (A.embedded.2.1.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).add (continuous_snd.comp continuous_subtype_val)
  let K := range (center A)
  let R := {p : Normal A × Normal A | offset A p.1 ≠ offset A p.2 ∨ p.1 = p.2}
  have sub : K ×ˢ K ⊆ interior R := by
    rintro ⟨_,_⟩ ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : x = y
    · subst y
      obtain ⟨U,o,m,i,_⟩ := (offset_local A x).near
      exact mem_of_superset ((o.prod o).mem_nhds ⟨m,m⟩)
        (fun _ hz => or_iff_not_imp_left.mpr fun hh => i hz.1 hz.2 (not_not.mp hh))
    · have ne : offset A (center A x) ≠ offset A (center A y) := by
        simpa [offset,center] using A.embedded.2.1.injective.ne he
      exact mem_of_superset ((isOpen_ne_fun (cf.comp continuous_fst)
        (cf.comp continuous_snd)).mem_nhds ne) fun _ hn => Or.inl hn
  have ck : IsCompact K := isCompact_range cc
  obtain ⟨U,W,ou,ow,su,sw,j⟩ := generalized_tube_lemma ck ck isOpen_interior sub
  obtain ⟨r,hr,k⟩ := normal_uniform (A := A) (P := fun z => z ∈ U ∧ z ∈ W ∧ P z ∧
      map (offset A) (𝓝 z) = 𝓝 (offset A z)) (by
    intro x
    have m : center A x ∈ K := mem_range_self x
    obtain ⟨V,o,v,_,op⟩ := (offset_local A x).near
    filter_upwards [ou.eventually_mem (su m),ow.eventually_mem (sw m),h x,o.eventually_mem v]
      with z a b d e using ⟨a,b,d,op _ e⟩)
  filter_upwards [eventually_gt_atTop ((r^2)⁻¹)] with c hc
  have cp := (inv_pos.mpr (pow_pos hr 2)).trans hc
  have bd : Real.sqrt c⁻¹ < r := by
    rw [Real.sqrt_lt' hr]
    simpa using (one_div_lt_one_div_of_lt (inv_pos.mpr (pow_pos hr 2)) hc)
  have u (p : Normal A) := k _ ((shrink_bound cp p).trans bd)
  have e := shrink_open A cp
  refine ⟨cp,?_,fun p => (u p).2.2.1⟩
  change IsOpenEmbedding (offset A ∘ shrink c)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (cf.comp e.continuous) ?_
    (IsOpenMap.of_nhds_le ?_)
  · intro a b he
    have m : (shrink c a,shrink c b) ∈ R := interior_subset (j ⟨(u a).1,(u b).2.1⟩)
    exact e.injective (m.resolve_left (not_not.mpr he))
  · intro p
    rw [← map_map,e.map_nhds_eq]
    exact (u p).2.2.2.ge

end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec
variable {G : StructureGroup} {n r q d : ℕ} {X : TopCat.{0}}

/-- The difference quotient extends jointly across the zero parameter.
Both the foot of the normal and the direction may vary. -/
def secantField (v : V d → V q) (p : V d × V d × ℝ) : V q :=
  if p.2.2 = 0 then fderiv ℝ v p.1 p.2.1 else
    p.2.2⁻¹ • (v (p.1 + p.2.2 • p.2.1) - v p.1)

lemma secant_cont {v : V d → V q} {x : V d} (hv : ContDiffAt ℝ 1 v x) (u : V d) :
    ContinuousAt (secantField v) (x,u,0) := by
  let L := fderiv ℝ v x
  let y := fun p : V d × V d × ℝ => (p.1 + p.2.2 • p.2.1,p.1)
  have cy : Continuous y := by unfold y; fun_prop
  have ty : Tendsto y (𝓝 (x,u,0)) (𝓝 (x,x)) :=
    cy.continuousAt.tendsto.trans_eq (by simp [y])
  have cl : ContinuousAt (fun p : V d × V d × ℝ => L p.2.1) (x,u,0) := by fun_prop
  have cd : ContinuousAt (fun p : V d × V d × ℝ => fderiv ℝ v p.1 p.2.1) (x,u,0) :=
    ((hv.continuousAt_fderiv one_ne_zero).comp continuous_fst.continuousAt).clm_apply
      continuous_snd.fst.continuousAt
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let b := ‖u‖ + 1
  have hb : 0 < b := by unfold b; positivity
  have he := half_pos hε
  have h := (hv.hasStrictFDerivAt one_ne_zero).isLittleO.bound (div_pos he hb)
  have hn : ∀ᶠ p : V d × V d × ℝ in 𝓝 (x,u,0), ‖p.2.1‖ < b :=
    continuous_snd.fst.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [ty.eventually h,hn,Metric.tendsto_nhds.mp cl.tendsto _ he,
    Metric.tendsto_nhds.mp cd.tendsto _ hε] with p hp hu hL hD
  simp only [secantField,ite_true]
  split
  · exact hD
  rename_i ht
  apply lt_of_le_of_lt (dist_triangle _ (L p.2.1) _)
  refine lt_of_le_of_lt (add_le_add_left (c := ε/2) ?_ _) ?_
  swap
  · exact (add_lt_add_of_le_of_lt (le_refl (ε/2)) hL).trans_eq (add_halves ε)
  rw [dist_eq_norm,← inv_smul_smul₀ ht (L p.2.1),← smul_sub,norm_smul]
  simp only [y,add_sub_cancel_left,map_smul,norm_smul] at hp
  rw [norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht)]
  apply hp.trans
  calc
    _ ≤ ε / 2 / b * (‖p.2.2‖ * b) := by gcongr
    _ = _ := by field_simp

def alongNormal (A : Cycle G n X) (z : Normal A × ℝ) : V A.d × V A.d × ℝ :=
  (A.emb z.1.val.1,z.1.val.2,z.2)

lemma divided_normal {A : Cycle G n X} {f : Map G A.r A.q A.d X}
    (h : Extracts f A) (p : Normal A) :
    let D := secantField (vectorAt f) ∘ alongNormal A
    ContinuousAt D (p,0) ∧
    D (p,0) = ((A.data p.val.1).iso ⟨p.val.2,p.property⟩).val ∧
    ∀ t : ℝ, vectorAt f (A.emb p.val.1 + t • p.val.2) = t • D (p,t) := by
  intro D
  obtain ⟨_,_,_,_,ha⟩ := h
  obtain ⟨P,v,_,hp,hv,he,hd⟩ := ha p.val.1
  have h0 : vectorAt f (A.emb p.val.1) = 0 := vector_eq hp
  have hg : vectorAt f =ᶠ[𝓝 (A.emb p.val.1)] v := by
    filter_upwards [he] with y hy
    obtain ⟨Q,a,hQ⟩ := hy
    exact vector_eq hQ
  have hv' : ContDiffAt ℝ 1 (vectorAt f) (A.emb p.val.1) :=
    ((smooth_at hv).of_le (by simp)).congr_of_eventuallyEq hg
  have cr : Continuous (alongNormal A) :=
    (A.embedded.2.1.continuous.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨(secant_cont hv' p.val.2).comp_of_eq cr.continuousAt rfl,?_,?_⟩
  · simp only [D,Function.comp_apply,secantField,alongNormal,ite_true,hg.fderiv_eq]
    exact hd ⟨p.val.2,p.property⟩
  · intro t
    by_cases ht : t = 0
    · simp [ht,h0]
    · simp [D,secantField,alongNormal,ht,h0,smul_inv_smul₀ ht]

end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec SpaceBridge ThomLevels
open JointGeometry.UniversalBundle JointTopology.Bundles JointTopology.Bundles.Grass
open FramedCollapseSpec (S)
variable {G : StructureGroup} {n d r q : ℕ} {X : TopCat.{0}}

section
variable {T B Y : Type} [TopologicalSpace T] [TopologicalSpace B] [TopologicalSpace Y]
  {q : ℕ} {b : T → B} {v : T → V q}

def Division (b : T → B) (v : T → V q) (z : OnePoint T) (u : OnePoint (V q))
    (a : ℝ) (w : OnePoint T) :=
  ((u = ∞ ∨ a = 0) ∧ u ≠ OnePoint.some 0 ∧ w = ∞) ∨
    ∃ i j : T, z = OnePoint.some i ∧ w = OnePoint.some j ∧
      a ≠ 0 ∧ b j = b i ∧ u = OnePoint.some (a • v j)

omit [TopologicalSpace T] [TopologicalSpace B] in
lemma Division.unique (hj : Function.Injective (fun t => (b t,v t)))
    {z w w' : OnePoint T} {u : OnePoint (V q)} {a : ℝ}
    (h : Division b v z u a w) (h' : Division b v z u a w') : w = w' := by
  rcases h with ⟨h,_,rfl⟩ | ⟨i,j,rfl,rfl,ha,hb,rfl⟩ <;>
    rcases h' with ⟨h',_,rfl⟩ | ⟨i',j',e,rfl,ha',hb',hu⟩
  · rfl
  · exact (h.elim (fun h => OnePoint.coe_ne_infty _ (hu.symm.trans h)) ha').elim
  · exact (h'.elim (OnePoint.coe_ne_infty _) ha).elim
  · obtain rfl := OnePoint.coe_injective e
    exact congrArg OnePoint.some (hj (Prod.ext (hb.trans hb'.symm)
      (smul_right_injective _ ha (OnePoint.coe_injective hu))))

lemma finite_germ {f : Y → OnePoint T} {x : Y} {t : T}
    (h : ContinuousAt f x) (e : f x = OnePoint.some t) :
    ∃ g : Y → T, ContinuousAt g x ∧ ∀ᶠ y in 𝓝 x, f y = OnePoint.some (g y) := by
  let g := fun y => OnePoint.elim (f y) t id
  have he : ∀ᶠ y in 𝓝 x, f y = OnePoint.some (g y) := by
    filter_upwards [h.eventually (OnePoint.isOpenEmbedding_coe.isOpen_range.eventually_mem
      (show f x ∈ range (@OnePoint.some T) from ⟨t,e.symm⟩))] with y hy
    obtain ⟨u,hu⟩ := hy
    unfold g
    rw [← hu]
    rfl
  exact ⟨g,OnePoint.isOpenEmbedding_coe.isInducing.continuousAt_iff.mpr (h.congr he),he⟩

lemma division_cont (hj : IsEmbedding (fun t => (b t,v t)))
    {z w : Y → OnePoint T} {u : Y → OnePoint (V q)} {a : Y → ℝ} {x : Y}
    (hz : ContinuousAt z x) (hu : ContinuousAt u x) (ha : ContinuousAt a x)
    (hd : ∀ᶠ y in 𝓝 x, Division b v (z y) (u y) (a y) (w y)) : ContinuousAt w x := by
  have cb : Continuous b := hj.continuous.fst
  have cv : Continuous v := hj.continuous.snd
  rcases hd.self_of_nhds with ⟨hp,h0,hw⟩ | ⟨i,j,hi,hj',hn,hb,he⟩
  · rw [ContinuousAt,hw,Tendsto,OnePoint.le_nhds_infty]
    intro K _ hK
    let R := {p : (OnePoint (V q) × ℝ) × T | p.1.1 ≠ OnePoint.some (p.1.2 • v p.2)}
    have op : IsOpen R := isOpen_ne_fun continuous_fst.fst
      (OnePoint.continuous_coe.comp (continuous_fst.snd.smul (cv.comp continuous_snd)))
    have sub : {(u x,a x)} ×ˢ K ⊆ R := by
      rintro ⟨p,t⟩ ⟨rfl,_⟩
      change u x ≠ OnePoint.some (a x • v t)
      rcases hp with h|h
      · exact fun e => OnePoint.coe_ne_infty _ (e.symm.trans h)
      · simpa [h] using h0
    obtain ⟨U,W,o,_,m,k,s⟩ := generalized_tube_lemma isCompact_singleton hK op sub
    change ∀ᶠ y in 𝓝 x, w y ∈ _
    filter_upwards [hd,(hu.prodMk_nhds ha).eventually (o.eventually_mem (m (mem_singleton _)))]
      with y hy hU
    rcases hy with ⟨_,_,h⟩|⟨_,t,_,ht,_,_,e⟩
    · exact Or.inr h
    · exact Or.inl ⟨t,fun h => (show ((u y,a y),t) ∈ R from s ⟨hU,k h⟩) e,ht.symm⟩
  obtain ⟨f,cf,ef⟩ := finite_germ hz hi
  obtain ⟨g,cg,eg⟩ := finite_germ hu he
  have ev : ∀ᶠ y in 𝓝 x, ∃ t, w y = OnePoint.some t ∧
      (b t,v t) = (b (f y),(a y)⁻¹ • g y) := by
    filter_upwards [hd,ef,eg,ha.eventually_ne hn] with y hy hf hg hne
    rcases hy with ⟨h,_⟩|⟨s,t,hs,ht,_,hs',ht'⟩
    · exact (h.elim (fun h => OnePoint.coe_ne_infty _ (hg.symm.trans h)) hne).elim
    have e := OnePoint.coe_injective (hg.symm.trans ht')
    refine ⟨t,ht,Prod.ext (hs'.trans (congrArg b (OnePoint.coe_injective (hs.symm.trans hf)))) ?_⟩
    simp only [e,inv_smul_smul₀ hne]
  let k := fun y => OnePoint.elim (w y) j id
  have ek : ∀ᶠ y in 𝓝 x, w y = OnePoint.some (k y) ∧
      (b (k y),v (k y)) = (b (f y),(a y)⁻¹ • g y) := by
    filter_upwards [ev] with y hy
    obtain ⟨t,ht,et⟩ := hy
    unfold k
    rw [ht]
    exact ⟨rfl,et⟩
  have cp : ContinuousAt (fun y => (b (f y),(a y)⁻¹ • g y)) x :=
    (cb.continuousAt.comp cf).prodMk_nhds ((ha.inv₀ hn).smul cg)
  have ck : ContinuousAt k x := hj.isInducing.continuousAt_iff.mpr
    (cp.congr (ek.mono fun _ h => h.2.symm))
  exact (OnePoint.continuous_coe.continuousAt.comp ck).congr (ek.mono fun _ h => h.1.symm)
end

section
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Charts Models
variable {K : Type} [RCLike K] {r N q : ℕ} {B T : Type} [TopologicalSpace B] [TopologicalSpace T]

lemma paired_embedding [T2Space B] [T2Space T]
    (b : T → B) (v : T → V q) (cb : Continuous b) (pv : IsProperMap v)
    (h : ∀ x y, b x = b y → v x = v y → x = y) :
    IsEmbedding (fun t => (b t,v t)) := by
  have c := cb.prodMk pv.continuous
  have p : IsProperMap (fun t => (b t,v t)) :=
    isProperMap_of_comp_of_t2 c continuous_snd pv
  exact (IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨c,fun x y e => h x y (congrArg Prod.fst e) (congrArg Prod.snd e),p.isClosedMap⟩).isEmbedding

lemma paired_eval (E : Evaluation K r N B T)
    (ht : T2Space (OnePoint T)) (hs : Function.Surjective E.q)
    (b : T → T) (hb : ∀ t, E.base (b t) = E.base t)
    (hz : ∀ a x, b (E.ev (a,x)) = E.ev (a,0))
    (v : T → V q) (cv : Continuous v) (pad : V q → ℕ → K) (cp : Continuous pad)
    (hv : ∀ a x, pad (v (E.ev (a,x))) = a.eval x) :
    IsProperMap v ∧ IsEmbedding (fun t => (b t,v t)) := by
  let : T2Space T := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  have se := evaluationSurj E hs
  have hq := (properEvaluation E ht).isClosedMap.isQuotientMap E.ce se
  have cb : Continuous b := hq.continuous_iff.mpr
    ((E.ce.comp (continuous_fst.prodMk continuous_const)).congr fun p => (hz p.1 p.2).symm)
  have pv : IsProperMap v := isProperMap_of_comp_of_surj E.ce cv
    (evalProper _ (cv.comp E.ce) pad cp hv) se
  have eq (t : T) : E.vec t = pad (v t) := by
    obtain ⟨⟨a,x⟩,rfl⟩ := se t
    rw [E.value,hv]
  refine ⟨pv,paired_embedding b v cb pv fun x y h e => E.ext _ _ ?_ ?_⟩
  · rw [← hb x,← hb y,h]
  · rw [eq,eq,e]

lemma pad_eval (a : Frame K r N) (w : Std K r) :
    zeroPad (fun i : Fin N => a.eval w i.val) = a.eval w := by
  funext i
  by_cases h : i < N
  · exact zeroPad_fin (fun j : Fin N => a.eval w j.val) ⟨i,h⟩
  simp [zeroPad,h,(Stages.padded a).1 w i (le_of_not_gt h)]
end
open JointTopology.Bundles.Frames Models Charts

/-- Finite coordinates on the punctured stage. The base is represented by
the corresponding zero vector in the total space. -/
structure FiberStage (G : StructureGroup) (r q : ℕ) where
  T : TopCat.{0}
  e : stage G r q ≃ₜ OnePoint T
  point : e (stage G r q).point = ∞
  b : T → T
  v : T → V q
  proper : IsProperMap v
  emb : IsEmbedding (fun t => (b t,v t))
  fiber : ∀ t, ∃ P : Grass G r q, v t ∈ P.space ∧ Chart P (v t) (e.symm ↑t) ∧
    ∀ w ∈ P.space, ∃ u, b u = b t ∧ v u = w ∧ Chart P w (e.symm ↑u)

lemma fiberReal (r q : ℕ) : Nonempty (FiberStage .O r q) := by
  obtain ⟨e,hb,he⟩ := real_homeo r q
  let b : RealTotal r q → RealTotal r q := fun t => scaleTotal 0 t
  have cb : Continuous b := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_const (y := (0:ℝ))).smul (continuous_snd.comp continuous_subtype_val))
  refine ⟨⟨TopCat.of (RealTotal r q),e,hb,b,fun t => t.val.2,real_proj_proper,
    paired_embedding b _ cb real_proj_proper (fun t u h k =>
      Subtype.ext (Prod.ext (show (b t).val.1 = (b u).val.1 from congrArg (fun z : RealTotal r q => z.val.1) h) k)),?_⟩⟩
  intro t
  let P : Grass .O r q := ⟨plane t.val.1,planeRank _,by simp,by simp,fun _ => 1,by simp,by simp⟩
  have chart (u : RealTotal r q) (h : u.val.1 = t.val.1) :
      Chart P u.val.2 (e.symm ↑u) := by
    refine ⟨shrinkReal u,?_,e.symm_apply_eq.mpr (he u).symm,congrArg plane h.symm,rfl⟩
    intro hs
    have k := round_len u
    change squaredLength (shrinkReal u).val.val.2 = 1 at hs
    rw [hs,sub_self] at k
    exact (inv_pos.mpr (show 0 < 1 + squaredLength u.val.2 by
      linarith [squaredLength_nonneg u.val.2])).ne k
  refine ⟨P,(memPlane _ _).mpr t.property,chart t rfl,?_⟩
  intro w hw
  let u : RealTotal r q := ⟨(t.val.1,w),(memPlane _ _).mp hw⟩
  refine ⟨u,Subtype.ext (Prod.ext rfl ?_),rfl,chart u rfl⟩
  change (0 : ℝ) • w = (0 : ℝ) • t.val.2
  simp

lemma fiberSO (r q : ℕ) : Nonempty (FiberStage .SO r q) := by
  let E := Models.oriented r q
  let b : SOtotal r q → SOtotal r q := fun t => ⟨t.base,0⟩
  let v : SOtotal r q → V q := fun t i => E.vec t i.val
  obtain ⟨p,j⟩ := paired_eval E (orientedTotalHaus r q) Charts.oriented_surjective
    b (fun _ => rfl) (by
      intro a x
      refine E.ext (b (E.ev (a,x))) (E.ev (a,0)) rfl ?_
      rw [E.value,map_zero]
      rfl)
    v (continuous_pi fun i => (continuous_apply i.val).comp E.cv)
    (zeroPad (N := q)) (LinearMap.continuous_of_finiteDimensional _)
    (fun a x => pad_eval a x)
  refine ⟨⟨TopCat.of (SOtotal r q),Homeomorph.refl _,rfl,b,v,p,j,?_⟩⟩
  intro t
  obtain ⟨⟨a,x⟩,rfl⟩ := evaluationSurj E Charts.oriented_surjective t
  obtain ⟨P,c,hc,hp⟩ := oriented_base a
  have eval (y) : v (E.ev (a,y)) = (c.equivFun.symm y).val :=
    funext fun i => (basis_eval c a hc y i).symm
  refine ⟨P,(eval x).symm ▸ (c.equivFun.symm x).property,
    ⟨a,x,c,rfl,hc,hp,fun _ => rfl⟩,?_⟩
  intro w hw
  obtain ⟨y,hy⟩ := c.equivFun.symm.surjective ⟨w,hw⟩
  have h := (eval y).trans (congrArg Subtype.val hy)
  exact ⟨E.ev (a,y),rfl,h,a,y,c,rfl,hc,hp,fun i => congrFun h.symm i⟩

lemma fiberU (hr : Even r) (hq : Even q) : Nonempty (FiberStage .U r q) := by
  let E := Models.standard ℂ (r/2) (q/2)
  let b : Utotal (r/2) (q/2) → Utotal (r/2) (q/2) := fun t => ⟨t.base,0⟩
  let v := fun t => realify q (E.vec t)
  have cv : Continuous v := by
    apply continuous_pi
    intro i
    unfold v realify
    split
    · exact Complex.continuous_re.comp ((continuous_apply _).comp E.cv)
    · exact Complex.continuous_im.comp ((continuous_apply _).comp E.cv)
  obtain ⟨p,j⟩ := paired_eval E (complexTotalHaus _ _) Charts.span_surjective
    b (fun _ => rfl) (by
      intro a x
      refine E.ext (b (E.ev (a,x))) (E.ev (a,0)) rfl ?_
      rw [E.value,map_zero]
      rfl)
    v cv (zeroPad ∘ packComplex hq)
    ((LinearMap.continuous_of_finiteDimensional _).comp (packComplex hq).continuous) (by
      intro a x
      have e : packComplex hq (v (E.ev (a,x))) = fun i : Fin (q/2) => a.eval x i.val := by
        funext i
        apply Complex.ext <;> simp [v,E,Models.standard,evaluate,packComplex,realify,
          show (2*i.val+1)/2 = i.val by omega] <;> rfl
      rw [Function.comp_apply,e,pad_eval])
  refine ⟨⟨TopCat.of (Utotal (r/2) (q/2)),Homeomorph.refl _,rfl,b,v,p,j,?_⟩⟩
  intro t
  obtain ⟨⟨a,x⟩,rfl⟩ := evaluationSurj E Charts.span_surjective t
  obtain ⟨P,hP⟩ := complex_base hr hq a
  refine ⟨P,?_,⟨_,rfl,hP,rfl⟩,?_⟩
  · change realify q (a.eval x) ∈ (P.space : Set (V q))
    rw [hP]
    exact ⟨_,⟨x,rfl⟩,rfl⟩
  intro w hw
  change w ∈ (P.space : Set (V q)) at hw
  rw [hP] at hw
  obtain ⟨_,⟨y,rfl⟩,rfl⟩ := hw
  exact ⟨E.ev (a,y),rfl,rfl,_,rfl,hP,rfl⟩
end IndexGeometry.TOP05.StructuredZeroCore

namespace IndexGeometry.TOP05.StructuredZeroCore
open BordismSpec StructuredZeroSpec SpaceBridge ThomLevels
open JointGeometry.UniversalBundle JointTopology.Bundles JointTopology.Bundles.Grass
open FramedCollapseSpec (S)
variable {G : StructureGroup} {n d r q : ℕ} {X : TopCat.{0}}

structure FiberTarget (G : StructureGroup) (r q : ℕ) (X : TopCat.{0}) where
  T : TopCat.{0}
  haus : T2Space T
  e : Target G r q X ≃ₜ OnePoint T
  point : e (Target G r q X).point = ∞
  b : T → T
  v : T → V q
  proper : IsProperMap v
  emb : IsEmbedding (fun t => (b t,v t))
  fiber : ∀ t : T, ∃ P : Grass G r q, ∃ x : X, Reads (e.symm ↑t) P (v t) x ∧
    ∀ w ∈ P.space, ∃ u, b u = b t ∧ v u = w ∧ Reads (e.symm ↑u) P w x

open private compactifyOpen from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

lemma label_homeo (D : FiberStage G r q) (X : TopCat.{0}) [CompactSpace X] [T2Space X] :
    ∃ e : Target G r q X ≃ₜ OnePoint (D.T × X),
      e (Target G r q X).point = ∞ ∧
      ∀ (t : D.T) (x : X), e (smashPoint _ (Spaces.plus X) (D.e.symm ↑t) (Sum.inl x)) =
        OnePoint.some (t,x) := by
  let W := stage G r q
  let Z := Spaces.plus X
  let : T2Space W := stage_haus _ _ _
  let : CompactSpace W := stage_compact _ _ _
  let : T2Space Z := inferInstanceAs (T2Space (X ⊕ PUnit))
  let : CompactSpace Z := inferInstanceAs (CompactSpace (X ⊕ PUnit))
  let : T2Space (OnePoint D.T) := D.e.symm.isEmbedding.t2Space
  let : T2Space D.T := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace D.T := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let s := fun p : W × Z => p.1 = W.point ∨ p.2 = Z.point
  let i : D.T × X → W × Z := fun p => (D.e.symm ↑p.1,Sum.inl p.2)
  have hi : IsOpenEmbedding i :=
    (D.e.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).prodMap IsOpenEmbedding.inl
  have hs (p) : s p ↔ p ∉ range i := by
    constructor
    · rintro h ⟨⟨t,x⟩,rfl⟩
      rcases h with h|h
      · exact OnePoint.coe_ne_infty t ((D.e.symm_apply_eq.mp h).trans D.point)
      · cases h
    · rintro hn
      by_contra h
      have hne : D.e p.1 ≠ ∞ := fun e =>
        h (Or.inl (D.e.injective (e.trans D.point.symm)))
      obtain ⟨t,et⟩ := OnePoint.ne_infty_iff_exists.mp hne
      have h₂ : ∃ x : X, p.2 = Sum.inl x := by
        have h' : p.2 ≠ Z.point := fun e => h (Or.inr e)
        revert h'
        generalize p.2 = z
        change X ⊕ PUnit at z
        rcases z with x|u
        · exact fun _ => ⟨x,rfl⟩
        · exact fun h => (h rfl).elim
      obtain ⟨x,ex⟩ := h₂
      exact hn ⟨(t,x),Prod.ext (D.e.symm_apply_eq.mpr et) ex.symm⟩
  have aux := compactifyOpen i hi s hs (W.point,Z.point) (Or.inl rfl)
  change ∃ e : @Homeomorph (Quot (collapseRel s)) (OnePoint (D.T × X))
      (@instTopologicalSpaceQuot _ _ (TopologicalSpace.compactlyGenerated.{0} (W × Z))) _,
    e (Quot.mk _ (W.point,Z.point)) = ∞ ∧ ∀ (t : D.T) (x : X),
      e (Quot.mk _ (i (t,x))) = OnePoint.some (t,x)
  have ht : TopologicalSpace.compactlyGenerated.{0} (W × Z) =
      (inferInstance : TopologicalSpace (W × Z)) := eq_compactlyGenerated.symm
  rw [ht]
  obtain ⟨e,hb,h⟩ := aux
  exact ⟨e,hb,fun t x => h (t,x)⟩

lemma fiber_target (hg : Admissible G r q) (X : TopCat.{0}) [CompactSpace X] [T2Space X] :
    Nonempty (FiberTarget G r q X) := by
  have h : Nonempty (FiberStage G r q) := by
    cases G with
    | O => exact fiberReal _ _
    | SO => exact fiberSO _ _
    | U => exact fiberU (hg.2.2 rfl).1 (hg.2.2 rfl).2
    | framed => exact (hg.1 rfl).elim
  obtain ⟨D⟩ := h
  obtain ⟨e,hb,he⟩ := label_homeo D X
  let := stage_haus G r q
  let : T2Space (OnePoint D.T) := D.e.symm.isEmbedding.t2Space
  let : T2Space D.T := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let b := Prod.map D.b (@id X)
  let v := D.v ∘ (@Prod.fst D.T X)
  have p : IsProperMap v := D.proper.comp isProperMap_fst_of_compactSpace
  have j : IsEmbedding (fun t => (b t,v t)) := by
    apply paired_embedding _ _ (D.emb.continuous.fst.prodMap continuous_id) p
    intro t u h k
    have h₁ : D.b t.1 = D.b u.1 := congrArg Prod.fst h
    have h₂ := (Prod.mk.inj (show (D.b t.1,t.2) = (D.b u.1,u.2) from h)).2
    exact Prod.ext (D.emb.injective (Prod.ext h₁ k)) h₂
  refine ⟨⟨TopCat.of (D.T × X),inferInstanceAs (T2Space (D.T × X)),e,hb,b,v,p,j,?_⟩⟩
  rintro ⟨t,x⟩
  obtain ⟨P,hm,hc,h⟩ := D.fiber t
  refine ⟨P,x,⟨hm,_,hc,e.symm_apply_eq.mpr (he t x).symm⟩,?_⟩
  intro w hw
  obtain ⟨u,hu,eu,cu⟩ := h w hw
  exact ⟨(u,x),Prod.ext hu rfl,eu,hw,_,cu,e.symm_apply_eq.mpr (he u x).symm⟩

namespace FiberTarget
variable (D : FiberTarget G r q X)

def coord (z : Target G r q X) := OnePoint.map D.v (D.e z)

lemma coord_cont : Continuous D.coord := by
  let := D.haus
  have h : Continuous (OnePoint.map D.v) := OnePoint.continuous_map D.proper.continuous (by
    rw [coclosedCompact_eq_cocompact,coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp D.proper).2)
  exact h.comp D.e.continuous

lemma infinity : D.e.symm ∞ = (Target G r q X).point :=
  D.e.symm_apply_eq.mpr D.point.symm

variable {z : Target G r q X} {P : Grass G r q} {u : V q} {x : X} {a : ℝ}

lemma read (h : Reads z P u x) :
    ∃ i : D.T, D.e z = ↑i ∧ D.v i = u ∧
      ∀ w ∈ P.space, ∃ j : D.T, D.b j = D.b i ∧ D.v j = w ∧ Reads (D.e.symm ↑j) P w x := by
  have hn : D.e z ≠ ∞ := by
    intro he
    have e := D.e.injective (he.trans D.point.symm)
    subst z
    obtain ⟨_,t,ht,et⟩ := h
    exact chart_ne ht (congrArg Prod.fst (read_eq (X := X) ht
      (b := (stage G r q).point) (y := (Spaces.plus X).point) (x := x) et.symm))
  obtain ⟨i,hi⟩ := OnePoint.ne_infty_iff_exists.mp hn
  obtain ⟨Q,y,hy,hf⟩ := D.fiber i
  rw [hi,D.e.symm_apply_apply] at hy
  obtain ⟨rfl,rfl,rfl⟩ := reads_unique h hy
  exact ⟨i,hi.symm,rfl,hf⟩

lemma coord_read (h : Reads z P u x) : D.coord z = ↑u := by
  obtain ⟨i,hi,rfl,_⟩ := D.read h
  rw [coord,hi,OnePoint.map_some]

def move (z : Target G r q X) (u : OnePoint (V q)) (a : ℝ) : Target G r q X := by
  classical
  exact if h : ∃ w, Division D.b D.v (D.e z) u a w then D.e.symm h.choose
    else (Target G r q X).point

lemma move_eq {s : OnePoint (V q)} {w : OnePoint D.T}
    (h : Division D.b D.v (D.e z) s a w) : D.move z s a = D.e.symm w := by
  classical
  have hex : ∃ w, Division D.b D.v (D.e z) s a w := ⟨w,h⟩
  rw [move,dite_eq_left hex,hex.choose_spec.unique D.emb.injective h]

lemma move_zero (z : Target G r q X) (s : OnePoint (V q)) (h : s ≠ ↑(0 : V q)) :
    D.move z s 0 = (Target G r q X).point :=
  (D.move_eq (Or.inl ⟨Or.inr rfl,h,rfl⟩)).trans D.infinity

lemma move_pole (z : Target G r q X) (a : ℝ) : D.move z ∞ a = (Target G r q X).point :=
  (D.move_eq (Or.inl ⟨Or.inl rfl,(OnePoint.coe_ne_infty _).symm,rfl⟩)).trans D.infinity

lemma move_read (h : Reads z P u x) {s : V q} (hs : s ∈ P.space) (ha : a ≠ 0) :
    Reads (D.move z ↑s a) P (a⁻¹ • s) x := by
  obtain ⟨i,hi,_,hf⟩ := D.read h
  obtain ⟨j,hb,hv,hj⟩ := hf _ (P.space.smul_mem a⁻¹ hs)
  rw [D.move_eq (w := ↑j) (Or.inr ⟨i,j,hi,rfl,ha,hb,by rw [hv,smul_inv_smul₀ ha]⟩)]
  exact hj

lemma move_ok (h : Reads z P u x) {s : V q} (hs : s ∈ P.space) (ha : a = 0 → s ≠ 0) :
    Division D.b D.v (D.e z) ↑s a (D.e (D.move z ↑s a)) := by
  by_cases hn : a = 0
  · subst a
    have he := OnePoint.coe_injective.ne (ha rfl)
    exact Or.inl ⟨Or.inr rfl,he,by rw [D.move_zero _ _ he,D.point]⟩
  obtain ⟨i,hi,_,hf⟩ := D.read h
  obtain ⟨j,hb,hv,_⟩ := hf _ (P.space.smul_mem a⁻¹ hs)
  have hd : Division D.b D.v (D.e z) ↑s a ↑j :=
    Or.inr ⟨i,j,hi,rfl,hn,hb,by rw [hv,smul_inv_smul₀ hn]⟩
  rw [D.move_eq hd,D.e.apply_symm_apply]
  exact hd

lemma move_cont {Y : Type} [TopologicalSpace Y] {y : Y} {f : Y → Target G r q X}
    {s : Y → OnePoint (V q)} {a : Y → ℝ} (cf : ContinuousAt f y) (cs : ContinuousAt s y)
    (ca : ContinuousAt a y)
    (h : ∀ᶠ z in 𝓝 y, Division D.b D.v (D.e (f z)) (s z) (a z)
      (D.e (D.move (f z) (s z) (a z)))) :
    ContinuousAt (fun z => D.move (f z) (s z) (a z)) y :=
  D.e.isInducing.continuousAt_iff.mpr
    (division_cont D.emb (D.e.continuous.continuousAt.comp cf) cs ca h)

lemma move_one (z : Target G r q X) : D.move z (D.coord z) 1 = z := by
  suffices Division D.b D.v (D.e z) (D.coord z) 1 (D.e z) from
    (D.move_eq this).trans (D.e.symm_apply_apply _)
  unfold coord
  induction D.e z using OnePoint.rec with
  | infty => exact Or.inl ⟨Or.inl rfl,(OnePoint.coe_ne_infty _).symm,rfl⟩
  | coe t => exact Or.inr ⟨t,t,rfl,rfl,one_ne_zero,rfl,by rw [one_smul,OnePoint.map_some]⟩

end FiberTarget
end IndexGeometry.TOP05.StructuredZeroCore
