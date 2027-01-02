import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftBundleGeometry

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace IndexGeometry.GEO12.LiftBundleGeometry.Results
open Psi LiftApproximation
abbrev BundleData := LiftBundleGeometry.BundleData
abbrev ProductFrames := LiftBundleGeometry.ProductFrames
abbrev ProductAction := LiftBundleGeometry.ProductAction
abbrev SliceLift := LiftBundleGeometry.SliceLift
abbrev LiftedSymbol := LiftBundleGeometry.LiftedSymbol
abbrev CosphereBound := @LiftBundleGeometry.CosphereBound
abbrev Approximation := @LiftBundleGeometry.Approximation
abbrev GlobalLiftApproximation := LiftBundleGeometry.GlobalLiftApproximation

theorem refinement : LiftBundleGeometry.Spec.refinement := by
  classical
  intro M hM ι U ho hc
  have := hM.1
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let e := S.equivFin.symm
  let a := fun j => (e j).val
  have cover : univ ⊆ ⋃ j, U (a j) := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨h,hy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨e.symm ⟨y,h⟩, by simpa [a] using hy⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun j => U (a j)) (fun j => ho _) cover
  have aux (j : Fin S.card) : ∃ f : M → ℝ, ScalarOn M univ f ∧
      tsupport f ⊆ U (a j) ∧ ∀ᶠ x in 𝓝ˢ (tsupport (ρ j)), f x = 1 := by
    obtain ⟨W,hW,hsub,hcl⟩ := normal_exists_closure_subset (isClosed_tsupport (ρ j)) (ho _) (hρ j)
    obtain ⟨f,hf,hz,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior M.model
      (n := ⊤) (isClosed_tsupport (ρ j)) (t := W) (by rwa [hW.interior_eq])
    exact ⟨f,f.contMDiff.contMDiffOn,(closure_mono (show Function.support f ⊆ W from
      fun x hx => Classical.byContradiction fun hn => hx (hz x hn))).trans hcl,hf⟩
  choose f hf using aux
  exact ⟨⟨S.card,a,fun j => ρ j,f,fun j => (ρ j).contMDiff.contMDiffOn,
    fun j => (hf j).1,ρ.nonneg,fun x => by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x),
    hρ,fun j => (hf j).2.1,fun j => (hf j).2.2⟩⟩

variable {K : CompactGroup} {F X M : Manifold} {P : Principal K X} {r : BaseAction K F}
    (Z : Associated P r M)

theorem covers (P : Principal K X) (x : X) : ∃ i, x ∈ tsupport (P.φ i) := by
  by_contra! h
  have H := P.squares x
  rw [Finset.sum_eq_zero (fun i _ => by rw [image_eq_zero_of_notMem_tsupport (h i)]; simp)] at H
  exact zero_ne_one H

theorem enter_base (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y : F) :
    Z.base (Z.enter i (x,y)) = x := (Z.proj _ _).trans (P.proj i x hx)

theorem enter_leave (i : Fin P.n) (m : M) (hm : m ∈ Z.region i) :
    Z.enter i (Z.leave i m) = m := by
  have h : Z.base m = P.π (Z.rep m).1 := (congrArg Z.base (Z.onto m)).symm.trans (Z.proj _ _)
  change Z.base m ∈ P.U i at hm
  rw [h] at hm
  change Z.pair (P.sec i (Z.base m)) (r.act _ _) = m
  rw [h, ← Z.orbit, P.trivial i _ hm, Z.onto]

theorem read_pair (i : Fin P.n) (q : P.Q) (hq : P.π q ∈ P.U i) (y : F) :
    Z.read i (Z.pair q y) = r.act (P.gauge i q) y := by
  have hh : Z.pair q y ∈ Z.region i := by
    change Z.base _ ∈ P.U i
    rwa [Z.proj]
  have h := enter_leave Z i _ hh
  change Z.pair (P.sec i (Z.base (Z.pair q y))) (Z.read i _) = _ at h
  rw [Z.proj] at h
  apply Z.inj (P.sec i (P.π q))
  rw [h, ← Z.orbit, P.trivial i q hq]

theorem region_open (i : Fin P.n) : IsOpen (Z.region i) :=
  (P.opened i).preimage (ContMDiff.continuous Z.baseSmooth)

theorem enter_smooth (i : Fin P.n) :
    ContMDiffOn (X.model.prod F.model) M.model ∞ (Z.enter i) (P.U i ×ˢ univ) :=
  Z.smooth.comp_contMDiffOn (((P.secSmooth i).comp contMDiffOn_fst
    (fun _ h => h.1)).prodMk contMDiffOn_snd)

theorem leave_smooth (i : Fin P.n) :
    ContMDiffOn M.model (X.model.prod F.model) ∞ (Z.leave i) (Z.region i) := by
  refine (ContMDiff.contMDiffOn Z.baseSmooth).prodMk (Z.descend _ (region_open Z i) _ ?_)
  have hp : MapsTo Prod.fst (Function.uncurry Z.pair ⁻¹' Z.region i) (P.π ⁻¹' P.U i) := by
    intro p h
    change Z.base (Z.pair p.1 p.2) ∈ P.U i at h
    rwa [Z.proj] at h
  exact (r.smooth.comp_contMDiffOn (((P.gaugeSmooth i).comp contMDiffOn_fst hp).prodMk
    contMDiffOn_snd)).congr (fun p h => read_pair Z i p.1 (hp h) p.2)

theorem charts (i : Fin P.n) : ChartLaw Z i := by
  refine ⟨{ toFun := Z.enter i, invFun := Z.leave i
            source := P.U i ×ˢ univ, target := Z.region i
            map_source' := ?_, map_target' := ?_, left_inv' := ?_
            right_inv' := enter_leave Z i
            open_source := (P.opened i).prod isOpen_univ
            open_target := region_open Z i
            contMDiffOn_toFun := enter_smooth Z i
            contMDiffOn_invFun := leave_smooth Z i },rfl,rfl,rfl,rfl⟩
  · rintro ⟨x,y⟩ hx
    change Z.base (Z.enter i (x,y)) ∈ P.U i
    rw [enter_base Z i x hx.1]
    exact hx.1
  · exact fun _ h => ⟨h,trivial⟩
  · rintro ⟨x,y⟩ hx
    have hx' : x ∈ P.U i := hx.1
    have hq : P.π (P.sec i x) ∈ P.U i := by rwa [P.proj i x hx']
    have hg := P.unique i x hx' 1
    rw [P.one] at hg
    exact Prod.ext (enter_base Z i x hx' y)
      ((read_pair Z i _ hq y).trans (by rw [hg, r.one]))

theorem changes (i j : Fin P.n) : ChangeLaw Z i j := by
  have hq (x : X) (hx : x ∈ P.U i ∩ P.U j) : P.π (P.sec j x) ∈ P.U i := by
    rw [P.proj j x hx.2]
    exact hx.1
  exact ⟨(P.gaugeSmooth i).comp ((P.secSmooth j).mono inter_subset_right) (fun x => hq x),
    fun x hx y => Prod.ext (enter_base Z j x hx.2 y) (read_pair Z i _ (hq x hx) y)⟩

theorem localDiffeo (i : Fin P.n) (p : X × F) (hp : p ∈ P.U i ×ˢ univ) :
    IsLocalDiffeomorphAt (X.model.prod F.model) M.model ∞ (Z.enter i) p := by
  obtain ⟨e,hs,-,he,-⟩ := charts Z i
  exact ⟨e,hs.symm ▸ hp,fun x _ => congrFun he.symm x⟩

include Z in
theorem closed (hX : Closed X) (hF : Closed F) : Closed M := by
  have := hX.1
  have := hF.1
  let A := fun i => tsupport (P.φ i) ×ˢ (univ : Set F)
  have cov (m : M) : ∃ i, Z.leave i m ∈ A i ∧ Z.enter i (Z.leave i m) = m := by
    obtain ⟨i,hi⟩ := covers P (Z.base m)
    exact ⟨i,⟨hi,trivial⟩,enter_leave Z i m (P.supp i hi)⟩
  have sub (i : Fin P.n) : A i ⊆ P.U i ×ˢ univ := prod_mono (P.supp i) Subset.rfl
  constructor
  · have hc : IsCompact (⋃ i, Z.enter i '' A i) :=
      isCompact_iUnion fun i => ((isClosed_tsupport (P.φ i)).isCompact.prod
        isCompact_univ).image_of_continuousOn ((enter_smooth Z i).continuousOn.mono (sub i))
    have h : (⋃ i, Z.enter i '' A i) = univ := eq_univ_of_forall fun m => by
      obtain ⟨i,hi,he⟩ := cov m
      exact mem_iUnion.mpr ⟨i,_,hi,he⟩
    exact ⟨h ▸ hc⟩
  · have := ModelWithCorners.Boundaryless.of_boundary_eq_empty hX.2
    have := ModelWithCorners.Boundaryless.of_boundary_eq_empty hF.2
    apply ModelWithCorners.Boundaryless.iff_boundary_eq_empty.mpr
    constructor
    intro m
    obtain ⟨i,hi,he⟩ := cov m
    exact he ▸ ((localDiffeo Z i _ (sub i hi)).isInteriorPoint_iff
      (by simp)).mp BoundarylessManifold.isInteriorPoint

theorem preferred (i : Fin P.n) (c : M) : Preferred Z i c := by
  constructor
  · exact (contMDiffOn_extChartAt (I := M.model) (n := ∞) (x := c)).comp
      ((enter_smooth Z i).mono inter_subset_left) (fun _ h => by rw [← extChartAt_source (I := M.model)]; exact h.2)
  · exact (leave_smooth Z i).comp ((contMDiffOn_extChartAt_symm c).mono inter_subset_left)
      (fun _ h => h.2)

theorem compatible {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}
    (C : Coeff Z E L) : C.Compatible := by
  intro i a b c U
  let f := fun p : X × F => (P.sec i p.1,p.2)
  have hf : ContMDiffOn (X.model.prod F.model) (P.Q.model.prod F.model) ∞ f U :=
    ((P.secSmooth i).comp contMDiffOn_fst (fun _ h => h.1)).prodMk contMDiffOn_snd
  have maps : MapsTo f U {p | P.π p.1 ∈ E.patch a ∧ p.2 ∈ V.patch b ∧
      Z.pair p.1 p.2 ∈ C.total.patch c} := by
    intro p hp
    exact ⟨(P.proj i _ hp.1).symm ▸ hp.2.1,hp.2.2⟩
  exact ⟨fun u k l => (C.forward a b c u k l).comp hf maps,
    fun v j => (C.backward a b c v j).comp hf maps⟩

theorem geometry : LiftBundleGeometry.Spec.geometry := by
  intro h d
  have hc := closed d.Z d.hX d.hF
  obtain ⟨J⟩ := refinement hc d.Z.region (region_open d.Z) (by
    intro m _
    obtain ⟨i,hi⟩ := covers d.P (d.Z.base m)
    exact mem_iUnion.mpr ⟨i,d.P.supp i hi⟩)
  have ha : Nonempty (ProductChart d.M.dim d.X.dim d.F.dim) := by
    rw [d.Z.dim]; exact h _ _
  have hb : Nonempty (ProductChart d.M.dim d.F.dim d.X.dim) := by
    rw [d.Z.dim,Nat.add_comm]; exact h _ _
  exact ⟨⟨hc,charts d.Z,changes d.Z,preferred d.Z,
    fun i p hp => ((localDiffeo d.Z i p hp).mfderivToContinuousLinearEquiv (by simp)).bijective,
    compatible d.Z d.D, compatible d.Z d.H, compatible d.Z d.W,
    ha.some,hb.some,J⟩⟩

private theorem translate_smooth {V : SmoothBundle F ℂ} (L : LinearAction r V)
    (g : K.G) (s : V.sections) (t : ∀ y, V.fiber y)
    (h : ∀ y, t (r.act g y) = L.map g y (s.val y)) : V.SectionOn univ t := by
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
      (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩
  let f := r.act g⁻¹
  have hf : ContMDiff F.model F.model ∞ f :=
    r.smooth.comp ((contMDiff_const (c := g⁻¹)).prodMk contMDiff_id)
  have inv (y : F) : r.act g (f y) = y := by
    dsimp [f]; rw [← r.mul, mul_inv_cancel, r.one]
  intro b l
  apply contMDiffOn_of_locally_contMDiffOn
  intro x _
  let a := f x
  refine ⟨f ⁻¹' V.patch a,(V.opened a).preimage hf.continuous,V.covers a,?_⟩
  let U := (univ ∩ V.patch b) ∩ f ⁻¹' V.patch a
  let A := fun y u => V.coord b _ (L.map g (f y) ((V.coord a (f y)).symm u)) l
  have ha (u) : ScalarOn F U (fun y => A y u) :=
    (L.smooth a b u l).comp ((contMDiff_const (c := g)).prodMk hf).contMDiffOn
      (fun y hy => ⟨hy.2,by change r.act g (f y) ∈ V.patch b; rw [inv]; exact hy.1.2⟩)
  have he (y : F) : V.coord b y (t y) l =
      ∑ j, V.coord a (f y) (s.val (f y)) j * A y (Pi.single j 1) := by
    have h₁ : V.coord b y (t y) l = A y (V.coord a (f y) (s.val (f y))) := by
      dsimp [A]
      rw [LinearEquiv.symm_apply_apply, ← h]
      exact congrArg (fun z => V.coord b z (t z) l) (inv y).symm
    rw [h₁]
    conv_lhs => arg 2; rw [pi_eq_sum_univ' (V.coord a (f y) (s.val (f y)))]
    simp only [A, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ContMDiffOn.congr (f := fun y => ∑ j, V.coord a (f y) (s.val (f y)) j *
    A y (Pi.single j 1)) ?_ (fun y _ => he y)
  exact contMDiffOn_finsetSum fun j _ =>
    ((s.property a j).comp hf.contMDiffOn (fun _ hy => ⟨trivial,hy.2⟩)).mul (ha _)

theorem vertical_descend (d : BundleData) s t q g
    (h : VerticalFormula d d.B s t (d.P.right q g)) : VerticalFormula d d.B s t q := by
  intro a k
  obtain ⟨v,hv,hb⟩ := h a k
  let u := fun y => d.D.rows a q y (s.val _) k
  have ht (y) : u (d.r.act g y) = d.L.map g y (v.val y) := by
    rw [hv]; exact d.D.covariance a q g y s.val k
  let w : d.V.sections := ⟨u,translate_smooth d.L g v u ht⟩
  refine ⟨w,fun _ => rfl,?_⟩
  have he : Translates d.R g (d.B v) (d.B w) := d.equiv g v w ht
  have atAct (y) : (d.B w).val (d.r.act g y) =
      d.W.rows a q (d.r.act g y) (t.val _) k := by
    rw [he y,hb,d.W.covariance a q g y t.val k]
  intro y
  have hh := atAct (d.r.act g⁻¹ y)
  rw [← d.r.mul, mul_inv_cancel, d.r.one] at hh
  exact hh

theorem independence : LiftBundleGeometry.Spec.independence := by
  intro d s t q g
  refine ⟨fun h => vertical_descend d s t _ g⁻¹ ?_,vertical_descend d s t q g⟩
  rwa [← d.P.mul, mul_inv_cancel, d.P.one]

variable {D T : SmoothBundle M ℂ}

theorem size_nonneg (u : BundleNorm D) (x : M) (w : D.fiber x) : 0 ≤ u.size x w := by
  by_cases h : w = 0
  · rw [h,u.zero]
  exact (u.pos x w h).le

theorem norm_patch (u : BundleNorm D) (a : M) (S : Set M) (hS : IsCompact S)
    (hsub : S ⊆ D.patch a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ w,
      u.size x w ≤ C * ‖D.coord a x w‖ ∧ ‖D.coord a x w‖ ≤ C * u.size x w := by
  let V := Fin D.rank → ℂ
  let K := S ×ˢ Metric.sphere (0 : V) 1
  let f := fun p : M × V => u.size p.1 ((D.coord a p.1).symm p.2)
  have hk : IsCompact K := hS.prod (isCompact_sphere _ _)
  have hf : ContinuousOn f K := (u.cont a).mono (prod_mono hsub (subset_univ _))
  have hp (p : M × V) (h : p ∈ K) : 0 < f p := by
    apply u.pos
    rw [map_ne_zero_iff _ (D.coord a p.1).symm.injective]
    have he : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp h.2
    exact norm_pos_iff.mp (by rw [he]; norm_num)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (hf.add (hf.inv₀ (fun p h => (hp p h).ne')))
  let C := max 1 B
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hc,?_⟩
  intro x hx w
  by_cases hw : w = 0
  · simp [hw,u.zero]
  let z := D.coord a x w
  have hz : z ≠ 0 := (map_ne_zero_iff _ (D.coord a x).injective).mpr hw
  have hn := norm_pos_iff.mpr hz
  let p : M × V := (x,(‖z‖⁻¹ : ℂ) • z)
  have hpk : p ∈ K := ⟨hx,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)⟩
  have hh : max (f p) (f p)⁻¹ ≤ C :=
    (max_le (le_add_of_nonneg_right (inv_nonneg.mpr (hp p hpk).le)) (le_add_of_nonneg_left (hp p hpk).le)).trans (by
      have h := hB p hpk
      change ‖f p + (f p)⁻¹‖ ≤ B at h
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_right _ _)))
  have h1 := le_trans (le_max_left _ _) hh
  have h2 := (inv_le_iff_one_le_mul₀ (hp p hpk)).mp (le_trans (le_max_right _ _) hh)
  have eq : f p = ‖z‖⁻¹ * u.size x w := by
    simp [f,p,u.scale,z]
  rw [eq] at h1 h2
  change u.size x w ≤ C * ‖z‖ ∧ ‖z‖ ≤ C * u.size x w
  constructor
  · rw [mul_comm C]; exact (inv_mul_le_iff₀ hn).mp h1
  · field_simp at h2
    nlinarith

theorem norm_finite (hM : Closed M) {n : ℕ} (a : Fin n → M) (S : Fin n → Set M)
    (hc : ∀ i, IsClosed (S i)) (u : BundleNorm D) (hs : ∀ i, S i ⊆ D.patch (a i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, x ∈ S i → ∀ w,
      u.size x w ≤ C * ‖D.coord (a i) x w‖ ∧ ‖D.coord (a i) x w‖ ≤ C * u.size x w := by
  have := hM.1
  choose B hB using fun i => norm_patch u (a i) (S i) (hc i).isCompact (hs i)
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro i x hx w
  have h : B i ≤ max 1 C := (hC (mem_range_self i)).trans (le_max_right _ _)
  exact ⟨((hB i).2 x hx w).1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    ((hB i).2 x hx w).2.trans (mul_le_mul_of_nonneg_right h (size_nonneg u x w))⟩

theorem comparison : LiftBundleGeometry.Spec.comparison := by
  intro M hM D T J g u v
  obtain ⟨A,hA,ha⟩ := norm_finite hM J.idx (fun i => tsupport (J.cut i))
    (fun _ => isClosed_tsupport _) u (fun i _ hx => (J.sub i hx).1.2)
  obtain ⟨C,hC,hc⟩ := norm_finite hM J.idx (fun i => tsupport (J.cut i))
    (fun _ => isClosed_tsupport _) v (fun i _ hx => (J.sub i hx).2)
  refine ⟨C*A,mul_pos hC hA,?_⟩
  intro σ B hB
  constructor
  · intro h x ξ hξ w
    have hi : ∃ i, x ∈ tsupport (J.cut i) := by
      by_contra! hn
      have he := J.unity x
      rw [Finset.sum_eq_zero (fun i _ => image_eq_zero_of_notMem_tsupport (hn i))] at he
      exact zero_ne_one he
    obtain ⟨i,hi⟩ := hi
    calc
      _ ≤ _ := (hc i x hi _).1
      _ ≤ C * (B * (A * u.size x w)) := mul_le_mul_of_nonneg_left
        ((h i x hi ξ hξ w).trans (mul_le_mul_of_nonneg_left (ha i x hi w).2 hB)) hC.le
      _ = _ := by ring
  · intro h i x hi ξ hξ w
    calc
      _ ≤ _ := (hc i x hi _).2
      _ ≤ C * (B * (A * ‖D.coord (J.idx i) x w‖)) := mul_le_mul_of_nonneg_left
        ((h x ξ hξ w).trans (mul_le_mul_of_nonneg_left (ha i x hi w).1 hB)) hC.le
      _ = _ := by ring


/-- The projections defining the two symbols really are the components of
the pullback by the associated chart. -/
theorem pullback_split (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y : F)
    (ξ : Cotangent M (Z.enter i (x,y))) (v : Tangent X x) (w : Tangent F y) :
    ξ (mfderiv (X.model.prod F.model) M.model (Z.enter i) (x,y) (v,w)) =
      HorizontalCov Z i x y ξ v + VerticalCov Z (P.sec i x) y ξ w := by
  have h := (localDiffeo Z i (x,y) ⟨hx,trivial⟩).mdifferentiableAt (by simp)
  exact (congrArg ξ (mfderiv_prod_eq_add_apply (v := ((show Model X from v), (show Model F from w))) h)).trans (map_add ξ _ _)

end IndexGeometry.GEO12.LiftBundleGeometry.Results
