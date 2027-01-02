import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameBoundary
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
noncomputable section
namespace IndexGeometry.TOP08.MiddleFrames
open GEO12 IndexGeometry.TOP08.Geometry IntersectionSpec Whitney JointTopology.Homotopy.HCover.Spec Set Filter
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {M P : Space} {b : M} {p : ℕ}

private abbrev J := Icc (-1:ℝ) 1
private abbrev Endo (n : ℕ) := E n →L[ℝ] E n
private abbrev d {n : ℕ} (A : Endo n) := LinearMap.det A.toLinearMap

private theorem bij {n : ℕ} {A : Endo n} (h : d A ≠ 0) : Function.Bijective A := by
  have hi : Function.Injective A.toLinearMap := LinearMap.ker_eq_bot.mp
    (Classical.byContradiction fun hn => h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

private theorem nz {n : ℕ} {A : Endo n} (h : Function.Injective A) : d A ≠ 0 :=
  fun he => LinearMap.det_eq_zero_iff_ker_ne_bot.mp he (LinearMap.ker_eq_bot.mpr h)

private def Good (γ : ℝ → M) (s : Set ℝ) (L : ℝ → Endo M.dim) : Prop :=
  (∀ t ∈ s, d (L t) ≠ 0) ∧
  ∀ v : ℝ → E M.dim, Continuous v →
    ContinuousOn (fun t => (⟨γ t,L t (v t)⟩ : TangentBundle M.model M)) s

/-- Glue local trivializations on a finite subdivision, matching at each joint. -/
private theorem along (γ : ℝ → M) (hc : ContinuousOn γ J) :
    ∃ L, Good γ J L := by
  let e := fun a : M => trivializationAt (E M.dim) (Tangent M) a
  let U := fun a : M => (J.domRestrict γ) ⁻¹' (e a).baseSet
  obtain ⟨t,h0,hm,⟨m,hen⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (show (-1:ℝ) ≤ 1 by norm_num) (c:=U)
    (fun a => (e a).open_baseSet.preimage (continuousOn_iff_continuous_domRestrict.mp hc))
    (fun x _ => mem_iUnion.mpr ⟨γ x,FiberBundle.mem_baseSet_trivializationAt (E M.dim) (Tangent M) (γ x)⟩)
  suffices ∀ n, ∃ L, Good γ (Icc (-1) (t n).val) L by
    simpa only [hen m le_rfl] using this m
  intro n
  induction n with
  | zero =>
    rw [h0,Icc_self]
    exact ⟨fun _ => ContinuousLinearMap.id ℝ _, fun _ _ => nz Function.injective_id,
      fun _ _ => continuousOn_singleton _ _⟩
  | succ n ih =>
    obtain ⟨L,hl,cl⟩ := ih
    obtain ⟨a,ha⟩ := hs n
    let r := (t n).val
    let s := (t (n+1)).val
    have hr : -1 ≤ r := (t n).property.1
    have hrs : r ≤ s := hm (Nat.le_succ n)
    have sub : Icc r s ⊆ J := Icc_subset_Icc hr (t (n+1)).property.2
    have mem (x) (hx : x ∈ Icc r s) : γ x ∈ (e a).baseSet :=
      ha (show (⟨x,sub hx⟩ : J) ∈ Icc (t n) (t (n+1)) from hx)
    have mr := mem r (left_mem_Icc.mpr hrs)
    let C : Endo M.dim := ((e a).continuousLinearMapAt ℝ (γ r)).comp (L r)
    let K : ℝ → Endo M.dim := fun x => ((e a).symmL ℝ (γ x)).comp C
    have kr : K r = L r := by
      ext1 v
      exact (e a).symmL_continuousLinearMapAt (R:=ℝ) mr _
    let F := fun x => if x ≤ r then L x else K x
    have fl : EqOn F L (Icc (-1) r) := fun x hx => ite_eq_left hx.2
    have fk : EqOn F K (Icc r s) := by
      intro x hx
      rcases hx.1.eq_or_lt with h|h
      · subst x
        exact (ite_eq_left le_rfl).trans kr.symm
      exact ite_eq_right h.not_ge
    refine ⟨F,?_⟩
    change Good γ (Icc (-1) s) F
    rw [← Icc_union_Icc_eq_Icc hr hrs]
    constructor
    · rintro x (hx|hx)
      · rw [fl hx]; exact hl x hx
      rw [fk hx]
      apply nz
      have ci : Function.Injective C := by
        intro v w h
        apply (bij (hl r (right_mem_Icc.mpr hr))).1
        have eq := congrArg ((e a).symmL ℝ (γ r)) h
        exact ((e a).symmL_continuousLinearMapAt (R:=ℝ) mr (L r v)).symm.trans
          (eq.trans ((e a).symmL_continuousLinearMapAt (R:=ℝ) mr (L r w)))
      intro v w h
      apply ci
      have eq := congrArg ((e a).continuousLinearMapAt ℝ (γ x)) h
      exact ((e a).continuousLinearMapAt_symmL (R:=ℝ) (mem x hx) (C v)).symm.trans
        (eq.trans ((e a).continuousLinearMapAt_symmL (R:=ℝ) (mem x hx) (C w)))
    intro v hv
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact (cl v hv).congr fun x hx => by rw [fl hx]
    have c := (e a).continuousOn_symm.comp
      ((hc.mono sub).prodMk (C.continuous.comp hv).continuousOn)
      (fun x hx => ⟨mem x hx,mem_univ _⟩)
    exact c.congr fun x hx => by
      rw [fk hx]
      exact congrArg (fun z => (⟨γ x,z⟩ : TangentBundle M.model M))
        ((e a).symmL_apply (R:=ℝ) (mem x hx) (C (v x)))

open IntersectionFundamental (triv coord mat mat_comp coord_unit sign_mul frameSign
  chartSign_eq frameSign_stable)

/-- The chart sign compensates for the coordinate determinant of a continuous frame. -/
private theorem orient (o : GEO12.Orientation M) (γ : ℝ → M) (hc : ContinuousOn γ J)
    (L : ℝ → Endo M.dim) (hl : ∀ t ∈ J, d (L t) ≠ 0)
    (cl : ∀ v, ContinuousOn (fun t => (⟨γ t,L t v⟩ : TangentBundle M.model M)) J) :
    chartSign o (γ 1) * sign (d (L 1)) =
    chartSign o (γ (-1)) * sign (d (L (-1))) := by
  refine isPreconnected_Icc.constant (f:=fun t => chartSign o (γ t) * sign (d (L t)))
    ?_ (by norm_num : (1:ℝ) ∈ J) (by norm_num : (-1:ℝ) ∈ J)
  intro x hx
  let a := γ x
  let D := fun t => mat ((coord a (γ t)).comp (L t))
  have he := (hc x hx).eventually (frameSign_stable o a)
  have ct : ContinuousWithinAt D J x := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let v : E M.dim := Pi.single j 1
    have cv := ((FiberBundle.continuousWithinAt_totalSpace (E M.dim) _).mp (cl v x hx)).2
    have eq (t) (ht : γ t ∈ (triv a).baseSet) :
        D t i j = ((triv a) ⟨γ t,L t v⟩).2 i := by
      unfold D mat
      rw [LinearMap.toMatrix'_apply]
      exact congrFun ((triv a).continuousLinearMapAt_apply_of_mem (R:=ℝ) ht (L t v)) i
    rw [eq x (FiberBundle.mem_baseSet_trivializationAt _ _ _)]
    exact ((continuous_apply i).continuousAt.tendsto.comp cv).congr'
      (he.mono fun t ht => (eq t ht.1).symm)
  have df (t) : (D t).det = (mat (coord a (γ t))).det * d (L t) := by
    rw [show D t = mat ((coord a (γ t)).comp (L t)) from rfl,mat_comp,Matrix.det_mul,
      mat,mat,LinearMap.det_toMatrix',LinearMap.det_toMatrix']
  have hax : γ x ∈ (triv a).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have n : (D x).det ≠ 0 := by rw [df]; exact mul_ne_zero (coord_unit hax) (hl x hx)
  have cd : ContinuousWithinAt (fun t => (D t).det) J x :=
    continuous_id.matrix_det.continuousAt.comp_continuousWithinAt ct
  have es := cd.eventually (IntersectionFundamental.sign_stable continuousAt_id n)
  have calcSign (t) (ht : t ∈ J) (ht' : γ t ∈ (triv a).baseSet) :
      chartSign o (γ t) * sign (d (L t)) = frameSign o a (γ t) * sign (D t).det := by
    rw [chartSign_eq o ht',df,sign_mul (coord_unit ht') (hl t ht)]
    ring
  apply tendsto_const_nhds.congr'
  filter_upwards [he,es,self_mem_nhdsWithin] with t ht hs hj
  rw [calcSign t hj ht.1,calcSign x hx hax,ht.2,show sign (D t).det = sign (D x).det from hs.2]

private theorem dc {n : ℕ} (A B : Endo n) : d (A.comp B) = d A * d B :=
  LinearMap.det_comp _ _

private theorem divide {n : ℕ} {A B : Endo n} (a : d A ≠ 0) (b : d B ≠ 0) :
    ∃ R : Endo n, A.comp R = B ∧ d R ≠ 0 := by
  let e := (LinearEquiv.ofBijective A.toLinearMap (bij a)).toContinuousLinearEquiv
  let R := e.symm.toContinuousLinearMap.comp B
  refine ⟨R,?_,nz (e.symm.injective.comp (bij b).1)⟩
  ext1 v
  exact e.apply_symm_apply (B v)

private theorem path {n : ℕ} [Nontrivial (Fin n)] (A : Endo n) (ha : 0 < d A) :
    ∃ R : ℝ → Endo n, (∀ t, d (R t) ≠ 0) ∧ (∀ v, Continuous fun t => R t v) ∧
      R (-1) = ContinuousLinearMap.id ℝ _ ∧ R 1 = A := by
  obtain ⟨Q,cq,hq,q0,q1⟩ := JointTopology.DFrameBoundary.positive_path (mat A)
    (by rw [mat,LinearMap.det_toMatrix']; exact ha)
  let s := fun t : ℝ => (t+1)/2
  let R : ℝ → Endo n := fun t => (Matrix.toLin' (Q (s t))).toContinuousLinearMap
  refine ⟨R,?_,?_,?_,?_⟩
  · intro t
    change LinearMap.det (Matrix.toLin' (Q (s t))) ≠ 0
    rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
    exact (hq _).ne'
  · intro v
    change Continuous (fun t => Matrix.toLin' (Q (s t)) v)
    simp only [Matrix.toLin'_apply]
    apply continuous_pi
    intro i
    change Continuous fun a => ∑ j, Q (s a) i j * v j
    apply continuous_finsetSum
    intro j _
    exact
      ((cq i j).continuous.comp (show Continuous s by unfold s; fun_prop)).mul continuous_const
  · ext1 v
    change Matrix.toLin' (Q (s (-1))) v = v
    rw [show s (-1) = 0 by norm_num [s],q0.self_of_nhds,Matrix.toLin'_apply,Matrix.one_mulVec]
  · ext1 v
    change Matrix.toLin' (Q (s 1)) v = A v
    rw [show s 1 = 1 by norm_num [s],q1.self_of_nhds,mat,Matrix.toLin'_toMatrix']
    rfl

/-- Normalize the transported frame at the left end. The remaining change of
basis at the right end has positive determinant. -/
private theorem join [Nontrivial (Fin M.dim)] (o : GEO12.Orientation M)
    (γ : ℝ → M) (hc : ContinuousOn γ J) (X Y : Endo M.dim)
    (hx : d X ≠ 0) (hy : d Y ≠ 0)
    (eq : chartSign o (γ 1) * sign (d Y) = chartSign o (γ (-1)) * sign (d X)) :
    ∃ F : ℝ → Endo M.dim, (∀ t ∈ J, Function.Bijective (F t)) ∧
      (∀ v, ContinuousOn (fun t => (⟨γ t,F t v⟩ : TangentBundle M.model M)) J) ∧
      F (-1) = X ∧ F 1 = Y := by
  obtain ⟨L,hl,cl⟩ := along γ hc
  obtain ⟨S,hs,ns⟩ := divide (hl (-1) (by norm_num)) hx
  let K := fun t => (L t).comp S
  have nk (t) (ht : t ∈ J) : d (K t) ≠ 0 := by
    rw [show K t = (L t).comp S from rfl,dc]
    exact mul_ne_zero (hl t ht) ns
  have ok := orient o γ hc K nk (fun v => cl (fun _ => S v) continuous_const)
  change K (-1) = X at hs
  rw [hs,← eq] at ok
  obtain ⟨A,ha,na⟩ := divide (nk 1 (by norm_num)) hy
  have pa : 0 < d A := by
    rw [← ha,dc (K 1) A,sign_mul (nk 1 (by norm_num)) na] at ok
    by_contra hn
    unfold chartSign sign at ok
    rw [ite_eq_right hn] at ok
    split_ifs at ok <;> norm_num at ok
  obtain ⟨R,hr,cr,r0,r1⟩ := path A pa
  refine ⟨fun t => (K t).comp (R t),fun t ht => ?_,fun v => ?_,?_,?_⟩
  · exact (bij (nk t ht)).comp (bij (hr t))
  · exact cl (fun t => S (R t v)) (S.continuous.comp (cr v))
  · dsimp only; rw [r0,hs]; rfl
  · dsimp only; rw [r1,ha]

private abbrev PatchCoord (P : Space) (p : ℕ) := E P.dim ≃L[ℝ] Strip p

private def changeMap (e : PatchCoord P p) (φ : Strip p → P) (t : ℝ) : Endo P.dim :=
  (mfderiv 𝓘(ℝ,Strip p) P.model φ (t,0)).comp e.toContinuousLinearMap

private theorem source (u : GEO12.Orientation P) (e : PatchCoord P p)
    (A : Sheet M p) (φ : Strip p → P) (hp : Patch P φ A.U) :
    (∀ t ∈ J, d (changeMap e φ t) ≠ 0) ∧
    chartSign u (φ (1,0)) * sign (d (changeMap e φ 1)) =
    chartSign u (φ (-1,0)) * sign (d (changeMap e φ (-1))) := by
  have n (t) (ht : t ∈ J) : d (changeMap e φ t) ≠ 0 := by
    have hi := hp.2.2 _ (A.contains t ht)
    rw [mfderivWithin_of_mem_nhds (A.opened.mem_nhds (A.contains t ht))] at hi
    exact nz (hi.comp e.injective)
  have c : ContinuousOn (fun t : ℝ => φ (t,0)) J :=
    hp.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => A.contains t ht)
  refine ⟨n,orient u _ c _ n ?_⟩
  intro v t ht
  let j := tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Strip p)
  let X := fun t : ℝ => j.symm ((t,0),e v)
  have cx : Continuous X :=
    j.symm.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have a := (hp.1.contMDiffAt (A.opened.mem_nhds (A.contains t ht))).continuousAt_tangentMap
    (x₀:=X t) (by simp)
  exact (a.comp cx.continuousAt).continuousWithinAt

private theorem chain (f : C(P,Total b)) (hf : Immersion P M (baseMap f))
    (A : Sheet M p) (φ : Strip p → P) (hp : Patch P φ A.U)
    (he : EqOn A.f (baseMap f ∘ φ) A.U) (t : ℝ) (ht : t ∈ J) (v : Strip p) :
    (mfderiv 𝓘(ℝ,Strip p) M.model A.f (t,0) v : E M.dim) =
    derivative f (φ (t,0)) (mfderiv 𝓘(ℝ,Strip p) P.model φ (t,0) v) := by
  have hn := A.opened.mem_nhds (A.contains t ht)
  have eq : A.f =ᶠ[𝓝 (t,0)] baseMap f ∘ φ := he.eventuallyEq_of_mem hn
  rw [eq.mfderiv_eq, mfderiv_comp _ ((hf.1 _).mdifferentiableAt (by simp))
    ((hp.1.contMDiffAt hn).mdifferentiableAt (by simp))]
  rfl

private def twist (t : ℝ) : Strip p →ₗ[ℝ] Strip p :=
  LinearMap.prodMap ((-t) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) LinearMap.id

private def flipCoord (e : PatchCoord P p) (t : ℝ) : Endo P.dim :=
  (e.symm.toLinearEquiv.toLinearMap ∘ₗ twist t ∘ₗ e.toLinearEquiv.toLinearMap).toContinuousLinearMap

private theorem flip_det (e : PatchCoord P p) (t : ℝ) : d (flipCoord e t) = -t := by
  change LinearMap.det (e.symm.toLinearEquiv.toLinearMap ∘ₗ twist t ∘ₗ
    e.symm.toLinearEquiv.symm.toLinearMap) = _
  rw [LinearMap.det_conj,twist,LinearMap.det_prodMap,LinearMap.det_smul]
  simp

open IntersectionSheets (normal normal_det first second order)

private def splitMap (h : P.dim + P.dim = M.dim) : E M.dim ≃ₗ[ℝ] E P.dim × E P.dim :=
  let T := (first h).toLinearMap.prod (second h).toLinearMap
  LinearEquiv.ofBijective T (by
    have i : Function.Injective T := by
      intro v w hw
      ext j
      obtain ⟨j,rfl⟩ := (order h).surjective j
      cases j with
      | inl k => exact congrFun (congrArg Prod.fst hw) k
      | inr k => exact congrFun (congrArg Prod.snd hw) k
    exact ⟨i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [E,Module.finrank_prod,h]) (f:=T)).mp i⟩)

/-- The second input is negated because IntersectionSheets.normal subtracts
the two derivatives. Its determinant factor is the same at both corners. -/
private def pack (h : P.dim + P.dim = M.dim) (e : PatchCoord P p) :
    (Strip p × Strip p) ≃ₗ[ℝ] E M.dim :=
  (e.symm.toLinearEquiv.prodCongr (e.symm.toLinearEquiv.trans
    (LinearEquiv.neg ℝ))).trans (splitMap h).symm

private def corner (h : P.dim + P.dim = M.dim) (f g : C(P,Total b))
    (e : PatchCoord P p) (φ ψ : Strip p → P) (t : ℝ) : Endo M.dim :=
  normal h ((derivative f (φ (t,0))).comp ((changeMap e φ t).comp (flipCoord e t)))
    ((derivative g (ψ (t,0))).comp (changeMap e ψ t))

private theorem evaluate (h : P.dim + P.dim = M.dim) (f g : C(P,Total b))
    (e : PatchCoord P p) (φ ψ : Strip p → P) (t : ℝ) (v w : Strip p) :
    corner h f g e φ ψ t (pack h e (v,w)) =
      derivative f (φ (t,0)) (mfderiv 𝓘(ℝ,Strip p) P.model φ (t,0) (-t*v.1,v.2)) +
      derivative g (ψ (t,0)) (mfderiv 𝓘(ℝ,Strip p) P.model ψ (t,0) w) := by
  have eq : splitMap h (pack h e (v,w)) = (e.symm v,-e.symm w) :=
    (splitMap h).apply_symm_apply _
  have a : first h (pack h e (v,w)) = e.symm v := congrArg Prod.fst eq
  have c : second h (pack h e (v,w)) = -e.symm w := congrArg Prod.snd eq
  have l : changeMap e φ t (flipCoord e t (e.symm v)) =
      mfderiv 𝓘(ℝ,Strip p) P.model φ (t,0) (-t*v.1,v.2) := by
    change mfderiv 𝓘(ℝ,Strip p) P.model φ (t,0) (e (e.symm (twist t (e (e.symm v))))) = _
    rw [e.apply_symm_apply,e.apply_symm_apply]
    rfl
  have r : changeMap e ψ t (e.symm w) = mfderiv 𝓘(ℝ,Strip p) P.model ψ (t,0) w := by
    change mfderiv 𝓘(ℝ,Strip p) P.model ψ (t,0) (e (e.symm w)) = _
    rw [e.apply_symm_apply]
  simp only [corner,normal,sub_apply,ContinuousLinearMap.comp_apply,
    a,c,map_neg,sub_neg_eq_add,l,r]

private theorem block_pre (h : P.dim + P.dim = M.dim)
    (A B : E P.dim →L[ℝ] E M.dim) (R S : Endo P.dim) :
    (block h (A.comp R) (B.comp S)).det = (block h A B).det * (d R * d S) := by
  have eq := Intersections.block_change h (A.comp R) A (B.comp S) B R S
    (ContinuousLinearMap.id ℝ _) rfl rfl
  have one : (mat (ContinuousLinearMap.id ℝ (E M.dim))).det = 1 := by
    rw [mat,LinearMap.det_toMatrix']
    exact LinearMap.det_id
  rw [one,one_mul,mat,mat,LinearMap.det_toMatrix',LinearMap.det_toMatrix'] at eq
  exact eq

/-- Separate the intrinsic crossing sign, the two patch orientations, the
longitudinal factor and the constant sign from the second block. -/
private theorem corner_sign (h : P.dim + P.dim = M.dim)
    (o : GEO12.Orientation M) (u : GEO12.Orientation P) (f g : C(P,Total b))
    (e : PatchCoord P p) (φ ψ : Strip p → P) (t : ℝ) (nt : -t ≠ 0)
    (nd : (block h (derivative f (φ (t,0))) (derivative g (ψ (t,0)))).det ≠ 0)
    (nx : d (changeMap e φ t) ≠ 0) (ny : d (changeMap e ψ t) ≠ 0) :
    d (corner h f g e φ ψ t) ≠ 0 ∧
    chartSign o (baseMap f (φ (t,0))) * sign (d (corner h f g e φ ψ t)) =
      orientedSign h o u f g (φ (t,0)) (ψ (t,0)) *
      (chartSign u (φ (t,0)) * sign (d (changeMap e φ t))) *
      (chartSign u (ψ (t,0)) * sign (d (changeMap e ψ t))) *
      sign (-t) * sign ((-1:ℝ)^P.dim) := by
  have nf : (-1:ℝ)^P.dim ≠ 0 := by simp
  have nc := mul_ne_zero (mul_ne_zero nx nt) ny
  unfold corner d
  rw [normal_det,block_pre,dc,flip_det]
  refine ⟨mul_ne_zero (mul_ne_zero nd nc) nf,?_⟩
  rw [sign_mul (mul_ne_zero nd nc) nf,sign_mul nd nc,sign_mul (mul_ne_zero nx nt) ny,
    sign_mul nx nt,orientedSign]
  have sq (x : P) : chartSign u x ^ 2 = 1 := by unfold chartSign; split <;> norm_num
  simp only [← show ∀ A : Endo P.dim, d A = LinearMap.det A.toLinearMap from fun _ => rfl]
  ring_nf
  simp only [sq,mul_one]

/-- Parametrized sheets with opposite intersection signs give the comparison
path of ordered crossing bases required by Whitney cancellation. -/
theorem opposite :
  ∀ (M P : Space) [ConnectedSpace M] [ConnectedSpace P] (b : M)
    (h : P.dim + P.dim = M.dim) (o : GEO12.Orientation M) (u : GEO12.Orientation P),
    3 ≤ P.dim → ClosedSpace P → ∀ (f g : C(P,Total b)),
    range f ⊆ interiorLift b → Immersion P M (baseMap f) →
    range g ⊆ interiorLift b → Immersion P M (baseMap g) →
    ∀ (A B : Sheet M (P.dim - 1)) (φ ψ : Strip (P.dim - 1) → P),
    Patch P φ A.U → Patch P ψ B.U →
    EqOn A.f (baseMap f ∘ φ) A.U → EqOn B.f (baseMap g ∘ ψ) B.U →
    (∀ t ∈ ({-1,1} : Set ℝ), baseMap f (φ (t,0)) = baseMap g (ψ (t,0))) →
    (∀ t ∈ ({-1,1} : Set ℝ),
      (block h (derivative f (φ (t,0))) (derivative g (ψ (t,0)))).det ≠ 0) →
    orientedSign h o u f g (φ (1,0)) (ψ (1,0)) =
      -orientedSign h o u f g (φ (-1,0)) (ψ (-1,0)) → Opposite A B := by
  intro M P _ _ b h o u hk _ f g _ hf _ hg A B φ ψ hp hq ha hb _ nd hs
  let _ : Nontrivial (Fin M.dim) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let _ : Module.Free ℝ (Strip (P.dim-1)) := Module.Free.of_divisionRing ℝ _
  obtain ⟨l⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R:=ℝ)
    (M:=E P.dim) (M':=Strip (P.dim-1)) (by
      simp [E,Strip,Block,Module.finrank_prod]
      omega)
  let e : PatchCoord P (P.dim-1) := l.toContinuousLinearEquiv
  obtain ⟨nx,sx⟩ := source u e A φ hp
  obtain ⟨ny,sy⟩ := source u e B ψ hq
  let γ : ℝ → M := fun t => A.f (t,0)
  have c : ContinuousOn γ J :=
    A.embedded.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => A.contains t ht)
  have a (t) (ht : t ∈ J) : γ t = baseMap f (φ (t,0)) := ha (A.contains t ht)
  let C := corner h f g e φ ψ
  have ends (t : ℝ) (ht : t ∈ ({-1,1} : Set ℝ)) :=
    corner_sign h o u f g e φ ψ t (by simp at ht; rcases ht with rfl|rfl <;> norm_num)
      (nd t ht) (nx t (by simp at ht; rcases ht with rfl|rfl <;> norm_num))
      (ny t (by simp at ht; rcases ht with rfl|rfl <;> norm_num))
  obtain ⟨n0,s0⟩ := ends (-1) (by simp)
  obtain ⟨n1,s1⟩ := ends 1 (by simp)
  have eq : chartSign o (γ 1) * sign (d (C 1)) =
      chartSign o (γ (-1)) * sign (d (C (-1))) := by
    unfold C
    rw [a 1 (by norm_num),a (-1) (by norm_num),s1,s0,sx,sy,hs,
      show sign (-(1:ℝ)) = -1 by norm_num [sign],
      show sign (-(-1:ℝ)) = 1 by norm_num [sign]]
    ring
  obtain ⟨F,hF,cF,f0,f1⟩ := join o γ c _ _ n0 n1 eq
  have fc (t : ℝ) (ht : t ∈ ({-1,1} : Set ℝ)) : F t = C t := by
    simp at ht
    rcases ht with rfl|rfl
    · exact f0
    · exact f1
  refine ⟨fun t => (F t).toLinearMap.comp (pack h e).toLinearMap,
    fun t ht => (hF t ht).comp (pack h e).bijective,fun v => cF (pack h e v),?_⟩
  intro t ht
  have hj : t ∈ J := by simp at ht; rcases ht with rfl|rfl <;> norm_num
  constructor
  · intro v
    change F t (pack h e (v,0)) = _
    rw [fc t ht,show C = corner h f g e φ ψ from rfl,evaluate,chain f hf A φ hp ha t hj]
    simp
  · intro w
    apply heq_of_eq
    change F t (pack h e (0,w)) = _
    rw [fc t ht,show C = corner h f g e φ ψ from rfl,evaluate,chain g hg B ψ hq hb t hj]
    simp
    exact (congrArg (derivative f (φ (t,0)))
      (map_zero (mfderiv 𝓘(ℝ,Strip (P.dim-1)) P.model φ (t,0)))).trans (map_zero _)

end IndexGeometry.TOP08.MiddleFrames
