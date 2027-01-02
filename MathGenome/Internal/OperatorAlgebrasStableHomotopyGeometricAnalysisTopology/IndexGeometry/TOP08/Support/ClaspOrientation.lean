import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ClaspOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ClaspThickening
noncomputable section
open scoped Manifold ContDiff Topology
open Filter IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec Set
namespace IndexGeometry.TOP08.ClaspOrientation
open ClaspSpec ClaspThickeningSpec ClaspOrientationSpec ClaspThickening
set_option maxHeartbeats 1600000
variable {L : Level}

def normal (L : Level) : Block L × ℝ →ₗ[ℝ] N L where
  toFun x := Fin.snoc (fun i => x.1 i + x.2) x.2
  map_add' x y := by
    funext i
    cases i using Fin.lastCases <;> simp; ring
  map_smul' a x := by
    funext i
    cases i using Fin.lastCases <;> simp [mul_add]

theorem normal_bij (L : Level) : Function.Bijective (normal L) := by
  constructor
  · intro x y h
    have e := congrFun h (Fin.last _)
    simp [normal] at e
    refine Prod.ext (funext fun i => ?_) e
    simpa [normal,e] using congrFun h i.castSucc
  · intro y
    refine ⟨(fun i => y i.castSucc - y (Fin.last _), y (Fin.last _)),?_⟩
    funext i
    cases i using Fin.lastCases <;> simp [normal]

theorem source_nhds (L : Level) (p : L.S) :
    range L.S.model ∈ 𝓝 (extChartAt L.S.model p p) := by
  apply mem_interior_iff_mem_nhds.mp
  change p ∈ L.S.model.interior L.S
  rw [ModelWithCorners.interior,mem_ofPred_eq,L.S.model.isInteriorPoint_iff_not_isBoundaryPoint]
  change p ∉ L.S.model.boundary L.S
  rw [L.closed.2]; simp

def centered (L : Level) (p : L.S) (x : L.S) : Block L :=
  extChartAt L.S.model p x - extChartAt L.S.model p p

theorem centered_coord (L : Level) (p : L.S) : Coord L p (centered L p) := by
  let c := extChartAt L.S.model p
  let f := fun v : Block L => v - c p
  have s : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have cm := contMDiffOn_extChartAt (I := L.S.model) (x := p) (n := ∞)
  rw [← extChartAt_source (I := L.S.model)] at cm
  refine ⟨sub_self _,?_,⟨c.source,extChartAt_source_mem_nhds _,?_⟩,?_⟩
  · filter_upwards [extChartAt_source_mem_nhds (I := L.S.model) p] with x hx
    exact (s.contMDiff _).comp x ((cm x hx).contMDiffAt (extChartAt_source_mem_nhds' hx))
  · intro x hx y hy e
    exact c.injOn hx hy (sub_left_inj.mp e)
  · change Function.Bijective (mfderiv L.S.model 𝓘(ℝ,Block L) (f ∘ c) p)
    rw [mfderiv_comp _ (s.contMDiff.mdifferentiable (by simp) _)
      (mdifferentiableAt_extChartAt (mem_chart_source _ _)),mfderiv_eq_fderiv,
      (show HasFDerivAt f (ContinuousLinearMap.id ℝ _) (c p) from
        (hasFDerivAt_id _).sub_const _).fderiv]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)).bijective

theorem sheet_smooth (A : Config L) (p : Point L) :
    ∀ᶠ x in 𝓝 (extChartAt L.S.model p.2 p.2), ContDiffAt ℝ ∞
      (writtenInExtChartAt L.S.model L.M.model p.2 (fun q => A.f (p.1,q))) x := by
  let c := extChartAt L.S.model p.2
  let d := chart L (A.f p)
  let f := fun q => A.f (p.1,q)
  have h := source_nhds L p.2
  have t := extChartAt_target_mem_nhdsWithin (I := L.S.model) p.2
  rw [nhdsWithin_eq_nhds.mpr h] at t
  have m : ContinuousAt (f ∘ c.symm) (c p.2) :=
    (A.smooth p.1).1.continuous.continuousAt.comp
      ((contMDiffWithinAt_extChartAt_symm_range (n := ∞) p.2
        (mem_extChartAt_target p.2)).contMDiffAt h).continuousAt
  have a : (f ∘ c.symm) (c p.2) ∈ d.source := by
    rw [Function.comp_apply,c.left_inv (mem_extChartAt_source _)]
    exact mem_extChartAt_source _
  have cm := contMDiffOn_extChartAt (I := L.M.model) (x := A.f p) (n := ∞)
  rw [← extChartAt_source (I := L.M.model)] at cm
  filter_upwards [eventually_eventually_nhds.mpr h,t,m.eventually
    (extChartAt_source_mem_nhds' a)] with x hx tx ax
  exact contMDiffAt_iff_contDiffAt.mp (((cm _ ax).contMDiffAt
    (extChartAt_source_mem_nhds' ax)).comp x (((A.smooth p.1).1 _).comp x
      ((contMDiffWithinAt_extChartAt_symm_range p.2 tx).contMDiffAt hx)))

theorem end_box {γ : ℝ → L.M} (A : Config L) (p : Point L) (φ : ℝ → ℝ) (j : ℝ)
    (sm : ContDiff ℝ ∞ φ) (neg : deriv φ j < 0) (endg : EndGerm A γ φ p j) :
    ∃ b : Box L → L.M, Germ (L := L) γ b j ∧
      ∀ᶠ q in 𝓝 p.2, A.f (p.1,q) = b (centered L p.2 q,0,j) := by
  let c := extChartAt L.S.model p.2
  let d := chart L (A.f p)
  let f := fun q => A.f (p.1,q)
  let w := writtenInExtChartAt L.S.model L.M.model p.2 f
  let X := ContinuousLinearMap.fst ℝ (Block L) (Block L × ℝ)
  let Y := (ContinuousLinearMap.fst ℝ (Block L) ℝ).comp (ContinuousLinearMap.snd ℝ (Block L) (Block L × ℝ))
  let Z := (ContinuousLinearMap.snd ℝ (Block L) ℝ).comp (ContinuousLinearMap.snd ℝ (Block L) (Block L × ℝ))
  let B := ((A.frame p).comp (normal L)).toContinuousLinearMap
  let t := fun x => X x + c p.2
  let n := fun x => (Y x, φ (Z x) - φ j)
  let F := fun x => w (t x) + B (n x)
  let a := axis L j
  have ta : ∀ z, t (axis L z) = c p.2 := fun _ => zero_add _
  have wa : w (c p.2) = d (A.f p) := by
    change d (f (c.symm (c p.2))) = _
    rw [c.left_inv (mem_extChartAt_source _)]
  have line_eq (z) : F (axis L z) = d (A.f p) + A.frame p (fun _ => φ z - φ j) := by
    unfold F
    rw [ta,wa]
    congr 1
    change A.frame p (normal L (0, φ z - φ j)) = _
    congr 1
    funext i
    cases i using Fin.lastCases <;> simp [normal]
  have fa : F a = d (A.f p) := by simp [a,line_eq]; exact map_zero (A.frame p)
  have st : ContDiff ℝ ∞ t := X.contDiff.add contDiff_const
  have sn : ContDiff ℝ ∞ n := Y.contDiff.prodMk ((sm.comp Z.contDiff).sub contDiff_const)
  have hw : ∀ᶠ x in 𝓝 (t a), ContDiffAt ℝ ∞ w x := by rw [show t a = _ from ta j]; exact sheet_smooth A p
  have sf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ F x := by
    filter_upwards [(st.continuous.tendsto a).eventually hw] with x hx
    exact (hx.comp x st.contDiffAt).add (B.contDiff.comp sn).contDiffAt
  have db : Function.Bijective (fderiv ℝ F a) := by
    have dz := (((sm.differentiable (by simp) j).hasDerivAt.hasFDerivAt.comp
      (f := Z) a Z.hasFDerivAt).sub_const (φ j))
    have df := ((hw.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp a
      (X.hasFDerivAt.add_const (c p.2))).add (B.hasFDerivAt.comp a (Y.hasFDerivAt.prodMk dz))
    rw [show fderiv ℝ F a = _ from df.fderiv]
    let J := fun x : Box L => (x.1,normal L (x.2.1,x.2.2 * deriv φ j))
    have bj : Function.Bijective J := by
      have m : Function.Bijective (fun z : ℝ => z * deriv φ j) :=
        ⟨fun _ _ h => mul_right_cancel₀ neg.ne h,fun z => ⟨z / deriv φ j,div_mul_cancel₀ _ neg.ne⟩⟩
      exact Function.bijective_id.prodMap ((normal_bij L).comp (Function.bijective_id.prodMap m))
    convert (A.full p).comp bj using 1
    · rfl
    apply heq_of_eq
    funext x
    change fderiv ℝ w (t a) x.1 + A.frame p (J x).2 =
      @id (V L) (mfderiv L.S.model L.M.model f p.2 x.1) + A.frame p (J x).2
    have md : MDifferentiableAt L.S.model L.M.model f p.2 := (A.smooth p.1).1.mdifferentiable (by simp) _
    rw [show t a = _ from ta j]
    simp only [mfderiv,ite_eq_left md]
    rw [fderivWithin_of_mem_nhds (source_nhds L p.2)]
    rfl
  refine ⟨d.symm ∘ F,⟨decode (L := L) (y := A.f p) (F := F)
    (by rw [fa]; exact (chart_nhds (A.inside p)).1)
    (by rw [fa]; exact (chart_nhds (A.inside p)).2) sf db,?_⟩,?_⟩
  · filter_upwards [endg] with z hz
    simp only [Function.comp_apply,line_eq]
    exact hz.symm
  · filter_upwards [extChartAt_source_mem_nhds (I := L.S.model) p.2,
      (A.smooth p.1).1.continuous.continuousAt.eventually
        (extChartAt_source_mem_nhds (I := L.M.model) (A.f p))] with q hq hq'
    have et : t (centered L p.2 q,0,j) = c q := sub_add_cancel _ _
    have en : n (centered L p.2 q,0,j) = 0 := Prod.ext rfl (sub_self _)
    simp only [Function.comp_apply,F,et,en,map_zero,add_zero]
    change f q = d.symm (d (f (c.symm (c q))))
    rw [c.left_inv hq,d.left_inv hq']

def swap (L : Level) : Auto L where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_change {p : L.S} {u : L.S → Block L} (h : Coord L p u) (D : Change L) :
    Coord L p (D ∘ u) := by
  have sm : ContMDiff 𝓘(ℝ,Block L) 𝓘(ℝ,Block L) ∞ D := D.toContinuousLinearEquiv.contDiff.contMDiff
  obtain ⟨U,hU,i⟩ := h.inj
  refine ⟨by simp [h.origin],h.smooth.mono (fun x hx => (sm _).comp x hx),
    ⟨U,hU,fun _ hx _ hy e => i hx hy (D.injective e)⟩,?_⟩
  rw [mfderiv_comp _ (sm.mdifferentiable (by simp) _) (h.smooth.self_of_nhds.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,show fderiv ℝ D (u p) = _ from D.toContinuousLinearEquiv.hasFDerivAt.fderiv]
  exact D.bijective.comp h.regular

theorem positive_frame (M : GEO12.Manifold) (o : Orientation M) (x : M) (m : 2 ≤ M.dim) :
    ∃ b : Frame M x, o.sign x b = 1 := by
  let b : Frame M x := Pi.basisFun ℝ _
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (o.unit x b) with h|h
  · exact ⟨b,h⟩
  let i : Fin M.dim := ⟨0,by omega⟩
  let j : Fin M.dim := ⟨1,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  let σ := Equiv.swap i j
  refine ⟨b.reindex σ,?_⟩
  have e : b.toMatrix (b.reindex σ) = (b.toMatrix b).submatrix id σ.symm := by
    ext k l; simp only [Matrix.submatrix_apply,id_eq,Module.Basis.toMatrix_apply,Module.Basis.reindex_apply]
  rw [o.change x b,h,e,Matrix.det_permute']
  norm_num [σ,Equiv.Perm.sign_swap ij]

abbrev Track (L : Level) := Box L × ℝ
abbrev Size (L : Level) := Fin (L.M.dim + 1)
abbrev Width (L : Level) := Fin (L.S.dim + 1)
abbrev Dim (L : Level) := L.S.dim+1+(L.S.dim+1) = L.M.dim+1

def tracks (L : Level) (h : Dim L) (a c : Fin L.S.dim → Block L) (i : Size L) : Track L :=
  Fin.append (Fin.snoc (fun j => ((a j,0,0),0)) ((0,0,0),1))
    (Fin.snoc (fun j => ((0,c j,0),0)) ((0,0,-4),1)) (Fin.cast h.symm i)

theorem tracks_span (h : Dim L) (a c : Module.Basis (Fin L.S.dim) ℝ (Block L)) :
    Submodule.span ℝ (range (tracks L h a c)) = ⊤ := by
  let S := Submodule.span ℝ (range (tracks L h a c))
  have left (i : Width L) :
      Fin.snoc (α := fun _ => Track L) (fun j => ((a j,0,0),0)) ((0,0,0),1) i ∈ S := by
    apply Submodule.subset_span
    exact ⟨Fin.cast h (i.castAdd _),by simp [tracks]⟩
  have right (i : Width L) :
      Fin.snoc (α := fun _ => Track L) (fun j => ((0,c j,0),0)) ((0,0,-4),1) i ∈ S := by
    apply Submodule.subset_span
    exact ⟨Fin.cast h (Fin.natAdd (L.S.dim+1) i),by simp only [tracks,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]⟩
  let l : Block L →ₗ[ℝ] Track L := (LinearMap.inl ℝ _ _).comp (LinearMap.inl ℝ _ _)
  let r : Block L →ₗ[ℝ] Track L := (LinearMap.inl ℝ _ _).comp
    ((LinearMap.inr ℝ _ _).comp (LinearMap.inl ℝ _ _))
  have u : Submodule.span ℝ (range a) ≤ S.comap l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ((a i,0,0),0) ∈ S
    simpa using left i.castSucc
  have v : Submodule.span ℝ (range c) ≤ S.comap r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ((0,c i,0),0) ∈ S
    simpa using right i.castSucc
  have t : ((0,0,0),1) ∈ S := by simpa using left (Fin.last _)
  have z : ((0,0,-4),1) ∈ S := by simpa using right (Fin.last _)
  apply top_unique
  rintro ⟨⟨x,y,w⟩,s⟩ _
  have hx : ((x,0,0),0) ∈ S := u (a.mem_span x)
  have hy : ((0,y,0),0) ∈ S := v (c.mem_span y)
  have k := S.add_mem (S.add_mem hx hy)
    (S.add_mem (S.smul_mem (w / (-4)) (S.sub_mem z t)) (S.smul_mem s t))
  convert k using 1
  ext <;> simp <;> ring

def snocIso (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun x := Fin.snoc x.1 x.2
  invFun y := (fun i => y i.castSucc,y (Fin.last _))
  left_inv x := by ext <;> simp
  right_inv y := by funext i; cases i using Fin.lastCases <;> simp
  map_add' x y := by funext i; cases i using Fin.lastCases <;> simp
  map_smul' t x := by funext i; cases i using Fin.lastCases <;> simp

def varying (E : Change L) : Track L →ₗ[ℝ] Track L :=
  (LinearMap.id.prodMap (E.toLinearMap.prodMap LinearMap.id)).prodMap LinearMap.id

theorem varying_det (E : Change L) : (varying (L := L) E).det = E.toLinearMap.det := by
  simp [varying,LinearMap.det_prodMap]

def volume (L : Level) (Q : Track L ≃ₗ[ℝ] (Size L → ℝ)) (v : Size L → Track L) :=
  (Pi.basisFun ℝ (Size L)).det (Q ∘ v)

theorem volume_change (Q : Track L ≃ₗ[ℝ] (Size L → ℝ)) (v : Size L → Track L)
    (E : Change L) :
    volume L Q (varying (L := L) E ∘ v) = E.toLinearMap.det * volume L Q v := by
  let T := varying (L := L) E
  have eq : Q ∘ (T ∘ v) = (Q.toLinearMap.comp (T.comp Q.symm.toLinearMap)) ∘ (Q ∘ v) := by
    funext i; simp
  unfold volume
  rw [eq,Module.Basis.det_comp,LinearMap.det_conj,varying_det (L := L)]

theorem volume_ne (Q : Track L ≃ₗ[ℝ] (Size L → ℝ)) (h : Dim L)
    (a c : Module.Basis (Fin L.S.dim) ℝ (Block L)) :
    volume L Q (tracks L h a c) ≠ 0 := by
  have sp : Submodule.span ℝ (range (Q ∘ tracks L h a c)) = ⊤ := by
    rw [range_comp]
    change Submodule.span ℝ (Q.toLinearMap '' range (tracks L h a c)) = ⊤
    rw [← Submodule.map_span, tracks_span, Submodule.map_top,
      LinearMap.range_eq_top.mpr Q.surjective]
  exact ((Module.Basis.is_basis_iff_det (Pi.basisFun ℝ (Size L))).mp
    ⟨linearIndependent_of_top_le_span_of_card_eq_finrank sp.ge (by simp),sp⟩).ne_zero

def output (L : Level) (y : L.M) (b : Frame L.M y) (H : Box L ≃ₗ[ℝ] V L) :
    Track L ≃ₗ[ℝ] (Size L → ℝ) :=
  ((H.trans b.equivFun).prodCongr (LinearEquiv.refl ℝ ℝ)).trans (snocIso _)

def corrected (L : Level) (H : Box L ≃ₗ[ℝ] V L) (D E : Change L) (x : Box L) :=
  H (D x.1,E x.2.1,x.2.2)

theorem sign_of_change (A : Config L) (r : Request L)
    (H : Box L ≃ₗ[ℝ] V L) (U W : Change L)
    (a : Frame L.S r.first.2) (c : Frame L.S r.second.2) (b : Frame L.M (A.f r.first))
    (ha : L.oriented.sign _ a = 1) (hc : L.oriented.sign _ c = 1) (hb : L.ambient.sign _ b = 1)
    (h : Dim L) (hs : ∀ x, spatial A r.first x = H (U x,0,0))
    (v : L.S → Block L) (hv : ∀ x, mfderiv L.S.model 𝓘(ℝ,Block L) v r.second.2 x = W x)
    (e : Box L → L.M) (D E : Change L) (he : ∀ x, de L e x = corrected L H D E x)
    (sg :
      let k := E.toLinearMap.det * volume L (output L _ b H) (tracks L h (a.map U) (c.map W))
      if r.positive then 0 < k else k < 0) :
    orientationTest r (A.f r.first) (spatial A r.first) 0 (plane L e v r.second.2)
      (de L e (0,0,-4)) := by
  refine ⟨a,c,b,ha,hc,hb,h,?_⟩
  let t := tracks L h (a.map U) (c.map W)
  let Q := output L _ b H
  have eq : (fun i : Size L => Fin.append (rows L r.first (spatial A r.first) 0 a _ b)
      (rows L r.second (plane L e v r.second.2) (de L e (0,0,-4)) c _ b)
      (Fin.cast h.symm i)) = Q ∘ (varying (L := L) E ∘ t) := by
    funext i
    unfold t tracks
    simp only [Function.comp_apply]
    generalize Fin.cast h.symm i = j
    have out (x : Track L) : Q (varying (L := L) E x) =
        Fin.snoc (fun k => b.repr (H (x.1.1,E x.1.2.1,x.1.2.2)) k) x.2 := rfl
    have pl (x) : plane L e v r.second.2 x = H (0,E (W x),0) := by
      change de L e (0,mfderiv L.S.model 𝓘(ℝ,Block L) v r.second.2 x,0) = _
      rw [he,hv]; simp [corrected]
    rw [out]
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left,Fin.append_left]
      cases j using Fin.lastCases <;> simp [rows,hs,show H (0,0,0) = 0 from map_zero H]
      rfl
    | right j =>
      rw [Fin.append_right,Fin.append_right]
      cases j using Fin.lastCases <;> simp [rows,pl,he,corrected]
      rfl
  change (if r.positive then 0 < E.toLinearMap.det * volume L Q t else
    E.toLinearMap.det * volume L Q t < 0) at sg
  rw [← volume_change,volume,Pi.basisFun_det_apply,← eq] at sg
  exact sg

theorem regular_near {e : Box L → L.M} (sm : ContMDiff 𝓘(ℝ,Box L) L.M.model ∞ e)
    {x : Box L} (inside : e x ∈ L.M.model.interior L.M)
    (d : Function.Bijective (mfderiv 𝓘(ℝ,Box L) L.M.model e x)) :
    ∀ᶠ w in 𝓝 x, Reg L e w := by
  let c := chart L (e x)
  have a : e x ∈ c.source := mem_extChartAt_source _
  have u := (sm x).continuousAt.eventually (extChartAt_source_mem_nhds' a)
  have g := contMDiffOn_extChartAt (I := L.M.model) (n := ∞) (x := e x)
  rw [← extChartAt_source (I := L.M.model)] at g
  have s : ∀ᶠ w in 𝓝 x, ContDiffAt ℝ ∞ (c ∘ e) w := by
    filter_upwards [u] with w hw
    exact contMDiffAt_iff_contDiffAt.mp
      (((g _ hw).contMDiffAt (extChartAt_source_mem_nhds' hw)).comp w (sm w))
  have b : Function.Bijective (fderiv ℝ (c ∘ e) x) := by
    suffices Function.Bijective (mfderiv 𝓘(ℝ,Box L) 𝓘(ℝ,V L) (c ∘ e) x) by
      rw [mfderiv_eq_fderiv] at this
      exact this
    rw [mfderiv_comp _
      (((g _ a).contMDiffAt (extChartAt_source_mem_nhds' a)).mdifferentiableAt (by simp))
      ((sm x).mdifferentiableAt (by simp))]
    exact (isInvertible_mfderiv_extChartAt a).bijective.comp d
  have eq : e =ᶠ[𝓝 x] c.symm ∘ (c ∘ e) := u.mono fun _ hw => (c.left_inv hw).symm
  filter_upwards [eq.eventuallyEq_nhds,decode (L := L) (y := e x) (chart_nhds inside).1
    (chart_nhds inside).2 s b] with w ew hw
  exact ⟨sm w,by rw [ew.mfderiv_eq]; exact hw.2⟩

def coordDeriv (L : Level) (p : L.S) : Change L :=
  LinearEquiv.ofBijective (mfderiv L.S.model 𝓘(ℝ,Block L) (centered L p) p).toLinearMap
    (centered_coord L p).regular

theorem sheet_deriv (A : Config L) (p : Point L) (b : Box L → L.M)
    (sm : ContMDiffAt 𝓘(ℝ,Box L) L.M.model ∞ b 0)
    (eq : ∀ᶠ q in 𝓝 p.2, A.f (p.1,q) = b (centered L p.2 q,0,0)) (x : Block L) :
    spatial A p x = de L b (coordDeriv L p.2 x,0,0) := by
  let i := ContinuousLinearMap.inl ℝ (Block L) (Block L × ℝ)
  let u := centered L p.2
  have h := centered_coord L p.2
  have m : MDifferentiableAt L.S.model 𝓘(ℝ,Block L) u p.2 :=
    h.smooth.self_of_nhds.mdifferentiableAt (by simp)
  have n := i.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) (u p.2)
  have z : (i ∘ u) p.2 = 0 := by simp [u,h.origin]
  have eq' : (fun q => A.f (p.1,q)) =ᶠ[𝓝 p.2] b ∘ (i ∘ u) := eq
  change mfderiv L.S.model L.M.model (fun q => A.f (p.1,q)) p.2 x = _
  rw [eq'.mfderiv_eq,mfderiv_comp _ (by rw [z]; exact sm.mdifferentiableAt (by simp))
    (n.comp _ m),z,mfderiv_comp _ n m,mfderiv_eq_fderiv,i.hasFDerivAt.fderiv]
  rfl

theorem box_deriv (b e : Box L → L.M) (D E : Change L)
    (sm : ContMDiffAt 𝓘(ℝ,Box L) L.M.model ∞ b 0)
    (eq : e =ᶠ[𝓝 (axis L 0)] fun x => b (D x.1,E x.2.1,x.2.2)) (x : Box L) :
    de L e x = de L b (D x.1,E x.2.1,x.2.2) := by
  let T : Auto L := D.prodCongr (E.prodCongr (LinearEquiv.refl ℝ ℝ))
  have eq' : e =ᶠ[𝓝 0] b ∘ T := eq
  have m : MDifferentiableAt 𝓘(ℝ,Box L) 𝓘(ℝ,Box L) T 0 :=
    T.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _
  change mfderiv 𝓘(ℝ,Box L) L.M.model e 0 x = _
  rw [eq'.mfderiv_eq,mfderiv_comp _ (by rw [map_zero]; exact sm.mdifferentiableAt (by simp))
    m,map_zero,mfderiv_eq_fderiv,show fderiv ℝ T 0 = _ from T.toContinuousLinearEquiv.hasFDerivAt.fderiv]
  rfl

theorem assemble (A : Config L) (r : Request L) (g : C(ℝ,Total L.base)) (m : Marked A r g)
    (b₀ b₁ e : Box L → L.M) (D E : Change L)
    (f : ∀ᶠ q in 𝓝 r.first.2, A.f (r.first.1,q) = b₀ (centered L r.first.2 q,0,0))
    (s : ∀ᶠ q in 𝓝 r.second.2, A.f (r.second.1,q) = b₁ (centered L r.second.2 q,0,1))
    (ex : Extension (L := L) (proj L g) b₀ (b₁ ∘ swap L) e D E)
    (sg : orientationTest r (A.f r.first) (spatial A r.first) 0
      (plane L e (centered L r.second.2) r.second.2) (de L e (0,0,-4))) :
    ∃ T : LocalData A r, T.g = g := by
  let u := D.symm ∘ centered L r.first.2
  let v := centered L r.second.2
  have hu : Coord L r.first.2 u := coord_change (centered_coord L _) D.symm
  have hv : Coord L r.second.2 v := centered_coord L _
  refine ⟨⟨g,m,e,ex.1,fun z hz => (ex.2.1 z hz).1,?_,u,v,hu,hv,?_,?_,sg⟩,rfl⟩
  · refine ⟨interior {x | Reg L e x},isOpen_interior,?_,fun _ hx => (interior_subset hx).2⟩
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    exact regular_near ex.1 (by rw [(ex.2.1 z hz).1]; exact m.inside _) (ex.2.1 z hz).2
  · have t : Tendsto (fun q => (u q,(0 : Block L),(0 : ℝ))) (𝓝 r.first.2) (𝓝 (axis L 0)) := by
      have k := hu.smooth.self_of_nhds.continuousAt.tendsto
      rw [hu.origin] at k
      exact k.prodMk_nhds tendsto_const_nhds
    filter_upwards [f,t.eventually ex.2.2.2] with q fq eq
    rw [fq,eq]
    simp [u]
  · have t : Tendsto (fun q => ((0 : Block L),v q,(1 : ℝ))) (𝓝 r.second.2) (𝓝 (axis L 1)) := by
      have k := hv.smooth.self_of_nhds.continuousAt.tendsto
      rw [hv.origin] at k
      exact tendsto_const_nhds.prodMk_nhds (k.prodMk_nhds tendsto_const_nhds)
    filter_upwards [s,t.eventually ex.2.2.1] with q sq eq
    exact sq.trans eq.symm

theorem choose_sign (p : Bool) (a b v : ℝ) (h : a*b < 0) (n : v ≠ 0) :
    (if p then 0 < a*v else a*v < 0) ∨ (if p then 0 < b*v else b*v < 0) := by
  have k : a*v * (b*v) < 0 := by
    rw [show a*v * (b*v) = a*b * v^2 by ring]
    exact mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero n)
  rcases mul_neg_iff.mp k with k|k <;> cases p <;> simp [k.1,k.2]

theorem orient : ClaspOrientationSpec.orient := by
  intro L A r g φ m sm _ _ neg s f
  obtain ⟨b₀,h₀,f₀⟩ := end_box A r.first φ 0 sm (neg 0 (by norm_num)) f
  obtain ⟨b₁,h₁,f₁⟩ := end_box A r.second φ 1 sm (neg 1 (by norm_num)) s
  obtain ⟨e,e',D,E,D',E',ex,ex',opp⟩ := ClaspThickening.thicken L (proj L g) b₀
    (b₁ ∘ swap L) m.smooth m.inside m.regular h₀ (reparam h₁ (swap L) (fun _ => rfl))
  obtain ⟨a,ha⟩ := positive_frame L.S L.oriented r.first.2 L.large
  obtain ⟨c,hc⟩ := positive_frame L.S L.oriented r.second.2 L.large
  obtain ⟨b,hb⟩ := positive_frame L.M L.ambient (A.f r.first) (by rw [L.dim]; have := L.large; omega)
  have h : Dim L := by unfold Dim; rw [L.dim]; omega
  have reg : Reg L b₀ 0 := h₀.1.self_of_nhds
  let H : Box L ≃ₗ[ℝ] V L := LinearEquiv.ofBijective (de L b₀) reg.2
  let U := coordDeriv L r.first.2
  let W := coordDeriv L r.second.2
  let Q := output L _ b H
  let t := tracks L h (a.map U) (c.map W)
  have nz : volume L Q t ≠ 0 := volume_ne Q h (a.map U) (c.map W)
  have finish_one (e : Box L → L.M) (D E : Change L)
      (he : Extension (L := L) (proj L g) b₀ (b₁ ∘ swap L) e D E)
      (ok : if r.positive then 0 < E.toLinearMap.det * volume L Q t else
          E.toLinearMap.det * volume L Q t < 0) : ∃ T : LocalData A r, T.g = g :=
    assemble A r g m b₀ b₁ e D E f₀ f₁ he
      (sign_of_change A r H U W a c b ha hc hb h (sheet_deriv A r.first b₀ reg.1 f₀)
        (centered L r.second.2) (fun _ => rfl) e D E (box_deriv b₀ e D E reg.1 he.2.2.2) ok)
  rcases choose_sign r.positive _ _ _ opp nz with k|k
  · exact finish_one e D E ex k
  · exact finish_one e' D' E' ex' k

end IndexGeometry.TOP08.ClaspOrientation
