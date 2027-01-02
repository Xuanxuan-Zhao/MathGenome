import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTraceCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace IndexGeometry.TOP08.DoubleTrace
open DoubleTraceSpec IntersectionSpec GEO12 Geometry Set Filter Module
open scoped Topology ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem transverse {B M : Space} (j : BoundaryMarking B M)
    {sx : GEO12.Orientation M} {sb : GEO12.Orientation B}
    (o : BoundaryOrientation j sx sb) (p : B) (v : Tangent M (j.incl p))
    (hv : Outward M (j.incl p) v) (w : Tangent B p) :
    mfderiv B.model M.model j.incl p w ≠ v := by
  let b : Frame B p := Pi.basisFun ℝ (Fin B.dim)
  obtain ⟨a,h0,hs,_⟩ := o p b v hv
  let i := Fin.cast j.dim.symm 0
  have h : (a.coord i).comp (mfderiv B.model M.model j.incl p).toLinearMap = 0 := by
    apply b.ext
    intro k
    change a.coord i (mfderiv B.model M.model j.incl p (b k)) = 0
    rw [← hs, Basis.coord_apply, Basis.repr_self]
    simp [i]
  intro he
  have hh := LinearMap.congr_fun h w
  change a.coord i (mfderiv B.model M.model j.incl p w) = 0 at hh
  rw [he, ← h0] at hh
  simp [i, Basis.coord_apply] at hh

theorem drop_interior (d : Data) (hd : Generic d) (x : d.X) (hx : x ∈ drops d) :
    x ∈ d.X.model.interior d.X := by
  rcases d.X.model.isInteriorPoint_or_isBoundaryPoint x with h|h
  · exact h
  obtain ⟨p,rfl⟩ := (show x ∈ range d.j.incl by rw [d.full]; exact h)
  let J : E d.P.dim →L[ℝ] E d.X.dim := mfderiv d.P.model d.X.model d.j.incl p
  let L : E d.B.dim →L[ℝ] E d.M.dim := mfderiv d.B.model d.M.model d.l.incl (d.g p)
  let T := D d (d.j.incl p)
  have chain : T.comp J = L.comp (DG d p) := by
    have eq : d.f ∘ d.j.incl = d.l.incl ∘ d.g := funext d.edge
    have hh := congrArg (fun f : d.P → d.M =>
      @id (E d.P.dim →L[ℝ] E d.M.dim) (mfderiv d.P.model d.M.model f p)) eq
    rw [mfderiv_comp p ((d.smooth _).mdifferentiableAt (by simp))
        ((d.j.embedding.1.1 _).mdifferentiableAt (by simp)),
      mfderiv_comp p ((d.l.embedding.1.1 _).mdifferentiableAt (by simp))
        ((d.immersion.1 _).mdifferentiableAt (by simp))] at hh
    exact hh
  have inj : Function.Injective (T.comp J).toLinearMap := by
    rw [chain]
    exact (d.l.embedding.1.2 _).comp (d.immersion.2 _)
  have eq : LinearMap.range (T.comp J).toLinearMap = LinearMap.range T.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨z,rfl⟩
      exact ⟨J z,rfl⟩
    rw [LinearMap.finrank_range_of_inj inj]
    have ht := T.toLinearMap.finrank_range_add_finrank_ker
    have hk : finrank ℝ (LinearMap.ker T.toLinearMap) = 1 := (hd.2.2 _ hx).1
    rw [hk] at ht
    simp only [E,finrank_pi, Fintype.card_fin] at ht ⊢
    have := d.j.dim
    omega
  let v : E d.X.dim := fun _ => -1
  have hv : Outward d.X (d.j.incl p) v :=
    ⟨h,⟨d.P.dim, by have := d.j.dim; omega⟩,d.j.dim.symm,neg_one_lt_zero⟩
  obtain ⟨w,hw⟩ := (show T v ∈ LinearMap.range (T.comp J).toLinearMap by
    rw [eq]; exact ⟨v,rfl⟩)
  have ho : Outward d.M (d.f (d.j.incl p)) (T v) := d.neat _ _ hv
  rw [d.edge] at ho
  exfalso
  apply transverse d.l d.targetOri (d.g p) (T v) ho (DG d p w)
  change T.comp J w = T v at hw
  rw [chain] at hw
  exact hw

variable {n m : ℕ}

private theorem splitting (T : E n →L[ℝ] E m)
    (hk : finrank ℝ (LinearMap.ker T.toLinearMap) = 1) :
    ∃ (v : E n) (l : E n →L[ℝ] ℝ) (B : E m →L[ℝ] E n),
      T v = 0 ∧ l v = 1 ∧ ∀ z, B (T z) + l z • v = z := by
  obtain ⟨v,hv,gen⟩ := finrank_eq_one_iff'.mp hk
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one ℝ
    (show v.val ≠ 0 from fun h => hv (Subtype.ext h))
  let P := T.toLinearMap.prod l
  have hp : LinearMap.ker P = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have ht : T z = 0 := congrArg Prod.fst hz
    have he : l z = 0 := congrArg Prod.snd hz
    obtain ⟨c,hc⟩ := gen ⟨z,ht⟩
    have hh : c • v.val = z := congrArg Subtype.val hc
    rw [← hh,map_smul,hl,smul_eq_mul,mul_one] at he
    rw [← hh,he,zero_smul]
  obtain ⟨R,hr⟩ := P.exists_leftInverse_of_injective hp
  have r (z) : R (T z,l z) = z := LinearMap.congr_fun hr z
  have rv := r v.val
  have tv : T v.val = 0 := v.property
  rw [tv,hl] at rv
  refine ⟨v.val,l.toContinuousLinearMap,(R.comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap,
    tv,hl,fun z => ?_⟩
  change R (T z,0) + l z • v.val = z
  rw [← rv,← map_smul,← map_add]
  simpa using r z

private theorem lastColumn (F : E n → E m) (G : E n → E n) (Q : E m →L[ℝ] E n)
    (a v : E n) (hf : ∀ᶠ z in 𝓝 (G a), ContDiffAt ℝ ∞ F z)
    (hg : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ G z)
    (dg : fderiv ℝ G a = ContinuousLinearMap.id ℝ _)
    (zero : ∀ z, Q (fderiv ℝ F (G a) z) = 0) :
    let A := Q ∘ F ∘ G
    fderiv ℝ A a v = 0 ∧ ∀ u, fderiv ℝ (fun y => fderiv ℝ A y v) a u =
      Q (fderiv ℝ (fderiv ℝ F) (G a) u v) := by
  let A := Q ∘ F ∘ G
  have g := hg.self_of_nhds
  have eg : (fun y => fderiv ℝ A y v) =ᶠ[𝓝 a]
      fun y => Q (fderiv ℝ F (G y) (fderiv ℝ G y v)) := by
    filter_upwards [hg,g.continuousAt.eventually hf] with y hy hF
    have df := (hF.differentiableAt (by simp)).hasFDerivAt
    have dy := (hy.differentiableAt (by simp)).hasFDerivAt
    unfold A
    rw [((Q.hasFDerivAt).comp y (df.comp y dy)).fderiv]
    rfl
  refine ⟨eg.eq_of_nhds.trans (zero _),fun u => ?_⟩
  have h1 := ((hf.self_of_nhds.fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero).hasFDerivAt.comp a (g.differentiableAt (by simp)).hasFDerivAt
  have h2 := ((g.fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v a (𝕜 := ℝ))
  have h3 := Q.hasFDerivAt.comp a (h1.clm_apply h2)
  change fderiv ℝ (fun y => fderiv ℝ A y v) a u = _
  rw [eg.fderiv_eq]
  rw [show (fun y => Q (fderiv ℝ F (G y) (fderiv ℝ G y v))) =
    Q ∘ (fun y => ((fderiv ℝ F ∘ G) y) (fderiv ℝ G y v)) from rfl,h3.fderiv]
  simp [dg,zero]

private theorem inverseSmooth (H : E n → E n) (c : E n)
    (hh : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ H z)
    (dh : HasFDerivAt H (ContinuousLinearMap.id ℝ _) c) :
    ∃ e : OpenPartialHomeomorph (E n) (E n), (e : E n → E n) = H ∧ c ∈ e.source ∧
      fderiv ℝ e.symm (e c) = ContinuousLinearMap.id ℝ _ ∧
      ∀ᶠ z in 𝓝 (e c), ContDiffAt ℝ ∞ e.symm z := by
  let I := ContinuousLinearEquiv.refl ℝ (E n)
  have d : HasFDerivAt H I.toContinuousLinearMap c := dh
  have h := hh.self_of_nhds
  let e := h.toOpenPartialHomeomorph H d (by simp)
  have hc : c ∈ e.source := h.mem_toOpenPartialHomeomorph_source d (by simp)
  have he := e.map_source hc
  refine ⟨e,rfl,hc,?_,?_⟩
  · exact (e.hasFDerivAt_symm (f' := I) he (by rw [e.left_inv hc]; exact d)).fderiv
  have near : ∀ᶠ z in 𝓝 c, (fderiv ℝ H z).IsInvertible :=
    (h.fderiv_right (m := 1) (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem ⟨I,d.fderiv.symm⟩)
  have t := e.symm.continuousAt he
  unfold ContinuousAt at t
  rw [e.left_inv hc] at t
  filter_upwards [e.open_target.mem_nhds he,t.eventually hh,t.eventually near] with y hy hs hi
  obtain ⟨A,hA⟩ := hi
  exact e.contDiffAt_symm (f₀' := A) hy (by rw [hA]; exact
    (hs.differentiableAt (by simp)).hasFDerivAt) hs

private theorem euclidean (F : E n → E m) (c : E n) (T : E n →L[ℝ] E m)
    (dim : m + 1 = n + n)
    (hf : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ F z) (dt : fderiv ℝ F c = T)
    (hk : finrank ℝ (LinearMap.ker T.toLinearMap) = 1)
    (onto : ∀ (v : E n) (l : E n →L[ℝ] ℝ), T v = 0 → l v = 1 →
      Function.Surjective (fun u => (LinearMap.range T.toLinearMap).mkQ
        (fderiv ℝ (fderiv ℝ F) c u v))) :
    ∃ (e : OpenPartialHomeomorph (E n) (E n)) (_ : c ∈ e.source)
      (v : E n) (l : E n →L[ℝ] ℝ) (_ : l v = 1)
      (A : E n → E n) (U : Set (E n)),
      IsOpen U ∧ e c ∈ U ∧ ContDiffOn ℝ ∞ A U ∧
      fderiv ℝ A (e c) v = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => fderiv ℝ A y v) (e c)) ∧
      ∀ y ∈ e.source, ∀ z ∈ e.source,
        F y = F z ↔ (∃ t : ℝ, e y - e z = t • v) ∧ A (e y) = A (e z) := by
  obtain ⟨v,l,B,tv,lv,bt⟩ := splitting T hk
  let R := LinearMap.range T.toLinearMap
  have dr : finrank ℝ (E m ⧸ R) = finrank ℝ (E n) := by
    have h := T.toLinearMap.finrank_range_add_finrank_ker
    rw [hk] at h
    have r := R.finrank_quotient_add_finrank
    change finrank ℝ R + 1 = finrank ℝ (E n) at h
    simp only [E,finrank_pi,Fintype.card_fin] at h r ⊢
    omega
  let q := LinearEquiv.ofFinrankEq _ _ dr
  let Q := (q.toLinearMap.comp R.mkQ).toContinuousLinearMap
  have q0 (w) : Q w = 0 ↔ w ∈ R := by
    change q (R.mkQ w) = 0 ↔ _
    rw [map_eq_zero_iff q q.injective]
    exact Submodule.Quotient.mk_eq_zero R
  let H := fun z => B (F z) + l z • v
  have hh : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ H z := by
    filter_upwards [hf] with z hz
    exact (B.contDiff.contDiffAt.comp z hz).add (l.contDiff.contDiffAt.smul contDiffAt_const)
  have dh : HasFDerivAt H (ContinuousLinearMap.id ℝ _) c := by
    have df := (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [dt] at df
    have dd := (B.hasFDerivAt.comp c df).add (l.hasFDerivAt.smul_const v)
    have eq : B.comp T + l.smulRight v = ContinuousLinearMap.id ℝ _ :=
      ContinuousLinearMap.ext bt
    rw [eq] at dd
    exact dd
  obtain ⟨e,eh,hc,de,ge⟩ := inverseSmooth H c hh dh
  let A := Q ∘ F ∘ e.symm
  have hf' : ∀ᶠ z in 𝓝 (e.symm (e c)), ContDiffAt ℝ ∞ F z := by
    rw [e.left_inv hc]; exact hf
  have ha : ∀ᶠ z in 𝓝 (e c), ContDiffAt ℝ ∞ A z := by
    filter_upwards [ge,ge.self_of_nhds.continuousAt.eventually hf'] with z gz fz
    exact Q.contDiff.contDiffAt.comp z (fz.comp z gz)
  obtain ⟨U,hu,op,mem⟩ := mem_nhds_iff.mp ha
  obtain ⟨zero,der⟩ := lastColumn F e.symm Q (e c) v hf' ge de (by
    rw [e.left_inv hc,dt]; exact fun z => (q0 _).mpr ⟨z,rfl⟩)
  refine ⟨e,hc,v,l,lv,A,U,op,mem,fun z hz =>
    (show ContDiffAt ℝ ∞ A z from hu hz).contDiffWithinAt,zero,?_,?_⟩
  · let J := fderiv ℝ (fun y => fderiv ℝ A y v) (e c)
    have sur : Function.Surjective J := by
      intro w
      obtain ⟨u,hu'⟩ := onto v l tv lv (q.symm w)
      refine ⟨u,?_⟩
      change fderiv ℝ (fun y => fderiv ℝ A y v) (e c) u = w
      unfold A
      rw [der,e.left_inv hc]
      exact (congrArg q hu').trans (q.apply_symm_apply w)
    exact ⟨(LinearMap.injective_iff_surjective (f := J.toLinearMap)).mpr sur,sur⟩
  intro y hy z hz
  change F y = F z ↔ _ ∧ Q (F (e.symm (e y))) = Q (F (e.symm (e z)))
  rw [e.left_inv hy,e.left_inv hz,eh]
  unfold H
  constructor
  · intro h
    exact ⟨⟨l y - l z,by rw [h,add_sub_add_left_eq_sub,sub_smul]⟩,by rw [h]⟩
  rintro ⟨⟨t,ht⟩,hq⟩
  obtain ⟨u,hu'⟩ := (q0 (F y - F z)).mp (by rw [map_sub,hq,sub_self])
  change T u = F y - F z at hu'
  have tb : T (B (T u)) = T u := by
    simpa [map_add,map_smul,tv] using congrArg T (bt u)
  simp only [hu',map_sub] at tb
  have tt := congrArg T ht
  simp only [map_sub,map_add,map_smul,tv,smul_zero,add_zero] at tt
  exact sub_eq_zero.mp (tb.symm.trans tt)

private theorem chart (X : Space) (x : X) (hx : x ∈ X.model.interior X) :
    ∃ e : OpenPartialHomeomorph X (E X.dim), x ∈ e.source ∧
      (e : X → E X.dim) = extChartAt X.model x := by
  let g := extChartAt X.model x
  let W := g.source ∩ g ⁻¹' interior g.target
  have op : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem ((isOpen_extChartAt_source x).mem_nhds hy.1)
      ((continuousAt_extChartAt' hy.1) (isOpen_interior.mem_nhds hy.2))
  let e : OpenPartialHomeomorph X (E X.dim) :=
    { toFun := g
      invFun := g.symm
      source := W
      target := interior g.target
      map_source' := fun _ h => h.2
      map_target' := fun y h => ⟨g.map_target (interior_subset h),by
        change g (g.symm y) ∈ interior g.target
        rwa [g.right_inv (interior_subset h)]⟩
      left_inv' := fun _ h => g.left_inv h.1
      right_inv' := fun _ h => g.right_inv (interior_subset h)
      open_source := op
      open_target := isOpen_interior
      continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
      continuousOn_invFun := (continuousOn_extChartAt_symm x).mono interior_subset }
  exact ⟨e,⟨mem_extChartAt_source _, X.model.isInteriorPoint_iff.mp hx⟩,rfl⟩

private theorem secondWithin (F : E n → E m) (c : E n) (s : Set (E n))
    (hs : s ∈ 𝓝 c) (hf : ContDiffAt ℝ ∞ F c) (u : JetSpec.Time false × E n) :
    fderivWithin ℝ (fun p : JetSpec.Time false × E n => fderivWithin ℝ F s p.2)
      (JetSpec.cube false ×ˢ s) (0,c) u = fderiv ℝ (fderiv ℝ F) c u.2 := by
  have cu : JetSpec.cube false = univ := by
    exact eq_univ_of_forall fun t => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have nh : JetSpec.cube false ×ˢ s ∈ 𝓝 ((0 : JetSpec.Time false),c) :=
    prod_mem_nhds (by rw [cu]; exact univ_mem) hs
  have eg : (fun p : JetSpec.Time false × E n => fderivWithin ℝ F s p.2) =ᶠ[𝓝 (0,c)]
      fderiv ℝ F ∘ Prod.snd := by
    filter_upwards [continuousAt_snd.eventually (eventually_eventually_nhds.mpr hs)] with y hy
    exact fderivWithin_of_mem_nhds hy
  rw [fderivWithin_of_mem_nhds nh,eg.fderiv_eq,
    fderiv_comp _ ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
      differentiableAt_snd]
  have ds : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (JetSpec.Time false) (E n)) (0,c) :=
    hasFDerivAt_snd
  rw [ds.fderiv]
  rfl

theorem coordinates : DoubleTraceSpec.coordinates := by
  intro d hd x hx
  have hi := drop_interior d hd x hx
  let g := extChartAt d.X.model x
  let h := extChartAt d.M.model (d.f x)
  let c := g x
  let F : E d.X.dim → E d.M.dim := h ∘ d.f ∘ g.symm
  have hc : range d.X.model ∈ 𝓝 c := mem_interior_iff_mem_nhds.mp hi
  have ht : c ∈ interior g.target := d.X.model.isInteriorPoint_iff.mp hi
  have gx : g.symm c = x := g.left_inv (mem_extChartAt_source _)
  have gi : ∀ᶠ y in 𝓝 c, ContMDiffAt 𝓘(ℝ,E d.X.dim) d.X.model ∞ g.symm y := by
    filter_upwards [isOpen_interior.mem_nhds ht] with y hy
    exact (contMDiffOn_extChartAt_symm (I := d.X.model) (n := ∞) x y
      (interior_subset hy)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy)
  have fcont : ContinuousAt (d.f ∘ g.symm) c :=
    (d.smooth _).continuousAt.comp gi.self_of_nhds.continuousAt
  have hs : h.source ∈ 𝓝 ((d.f ∘ g.symm) c) := by
    rw [Function.comp_apply,gx]
    exact (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
  have hf : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ F y := by
    filter_upwards [gi,fcont hs] with y hy hy'
    have hh : ContMDiffAt d.M.model 𝓘(ℝ,E d.M.dim) ∞ h (d.f (g.symm y)) :=
      contMDiffAt_extChartAt' (by
        change d.f (g.symm y) ∈ (extChartAt d.M.model (d.f x)).source at hy'
        rwa [extChartAt_source] at hy')
    exact contMDiffAt_iff_contDiffAt.mp (hh.comp y ((d.smooth _).comp y hy))
  have dt : fderiv ℝ F c = D d x := by
    rw [← fderivWithin_of_mem_nhds hc]
    exact ((d.smooth x).mdifferentiableAt (by simp)).mfderiv_abuse.symm
  have dim : d.M.dim + 1 = d.X.dim + d.X.dim := by
    have := d.j.dim
    have := d.l.dim
    have := d.dim
    omega
  have onto (v : E d.X.dim) (l : E d.X.dim →L[ℝ] ℝ) (hv : D d x v = 0) (hl : l v = 1) :
      Function.Surjective (fun u => (LinearMap.range (D d x).toLinearMap).mkQ
        (fderiv ℝ (fderiv ℝ F) c u v)) := by
    intro w
    let K := LinearMap.ker (D d x).toLinearMap
    let N := (l.toLinearMap.comp K.subtype).smulRight w
    obtain ⟨u,hu⟩ := (hd.2.2 x hx).2 N
    have eq := LinearMap.congr_fun hu (⟨v,hv⟩ : K)
    change (LinearMap.range (D d x).toLinearMap).mkQ
      (fderivWithin ℝ (fun p : JetSpec.Time false × E d.X.dim =>
        fderivWithin ℝ F (range d.X.model) p.2)
        (JetSpec.cube false ×ˢ range d.X.model) (0,c) u v) = l v • w at eq
    rw [secondWithin F c _ hc hf.self_of_nhds,hl,one_smul] at eq
    exact ⟨u.2,eq⟩
  obtain ⟨e,he,v,l,hl,A,U,op,mem,sm,hz,hb,eq⟩ :=
    euclidean F c (D d x) dim hf dt (hd.2.2 x hx).1 onto
  obtain ⟨r,hr,rg⟩ := chart d.X x hi
  change (r : d.X → E d.X.dim) = g at rg
  have er : r x ∈ e.source := by rw [rg]; exact he
  refine ⟨d.X.dim,r.trans e,⟨hr,er⟩,v,l,hl,A,U,op,?_,sm,?_,?_,?_⟩
  · change e (r x) ∈ U
    rw [rg]; exact mem
  · change fderiv ℝ A (e (r x)) v = 0
    rw [rg]; exact hz
  · change Function.Bijective (fderiv ℝ (fun y => fderiv ℝ A y v) (e (r x)))
    rw [rg]; exact hb
  have near : ∀ᶠ y in 𝓝 x, r y ∈ e.source ∧ g y ∈ e.source ∧
      y ∈ g.source ∧ d.f y ∈ h.source := by
    rw [rg]
    have eg := continuousAt_extChartAt (I := d.X.model) x (e.open_source.mem_nhds he)
    exact Eventually.and eg (Eventually.and eg (Eventually.and
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source _))
      ((d.smooth x).continuousAt ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)))))
  filter_upwards [continuousAt_fst.eventually near,continuousAt_snd.eventually near] with p hp hq
  change d.f p.1 = d.f p.2 ↔ (∃ t : ℝ, e (r p.1) - e (r p.2) = t • v) ∧
    A (e (r p.1)) = A (e (r p.2))
  rw [rg,← eq _ hp.2.1 _ hq.2.1]
  change _ ↔ h (d.f (g.symm (g p.1))) = h (d.f (g.symm (g p.2)))
  rw [g.left_inv hp.2.2.1,g.left_inv hq.2.2.1]
  exact ⟨congrArg h,h.injOn hp.2.2.2 hq.2.2.2⟩

end IndexGeometry.TOP08.DoubleTrace
