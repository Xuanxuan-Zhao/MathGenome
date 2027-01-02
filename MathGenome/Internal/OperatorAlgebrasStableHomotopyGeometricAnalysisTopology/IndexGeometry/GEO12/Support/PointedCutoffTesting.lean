import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedCutoffTesting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletKernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PointedDistanceBarrier

noncomputable section
open Set Filter Topology MeasureTheory
namespace IndexGeometry.GEO12.PointedKernel
open IndexGeometry.GEO12.Geometry RicciFlow DirichletKernels DirichletKernels.AdjointLimit

local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {D : Set M} {q : M}
  {a b c L s : ℝ} {H : ℝ → M → ℝ}
set_option maxHeartbeats 1000000

private lemma spatial (d : Domain D q) (hab : a < b) (hg : IsFlow g (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) {x : M} (hx : x ∈ D)
    {f k : M → ℝ} {U : Set M} (hu : U ∈ 𝓝 x)
    (hf : ScalarOn M U f) (hk : ScalarOn M D k)
    (hm : IsLocalMax (fun y => f y - k y) x) :
    laplacian (g t) f x ≤ laplacian (g t) k x := by
  let W := interior U ∩ D
  have ho : IsOpen W := isOpen_interior.inter d.opened
  have h : x ∈ W := ⟨mem_interior_iff_mem_nhds.mpr hu,hx⟩
  have hi : M.model.IsInteriorPoint x := by
    have e := M.model.interior_union_boundary_eq_univ (M := M.carrier)
    rw [d.ambient,union_empty] at e
    change x ∈ M.model.interior M
    rw [e]
    trivial
  have hf' : ScalarOn M W f := hf.mono fun _ hy => interior_subset hy.1
  have hk' : ScalarOn M W k := hk.mono inter_subset_right
  have hs : ScalarOn M W (fun y => f y - k y) := hf'.sub hk'
  have hn := InteriorMaximum.local_max_lap (g t) ho h hi hs hm
  obtain ⟨e,B,v,_,_,R⟩ := fixed_elliptic d hab hg t ht x (subset_closure hx)
  obtain ⟨df,ef⟩ := R f (local_of_on ho h hf')
  obtain ⟨dk,ek⟩ := R k (local_of_on ho h hk')
  have he := (R _ (local_of_on ho h hs)).2
  have E := op_diff B v df dk 0
  simp only [add_zero] at E
  rw [ef,ek] at E
  exact sub_nonpos.mp (E.symm.trans_le (he.trans_le hn))

/-- Weight the error by b-t so a positive maximum occurs strictly before b. -/
private lemma compare_cutoff (d : Domain D q) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hs : s ∈ Ico a b) (hc : 0 < c) (hL : 1 ≤ L) (B : DistanceBarrier g a b q c L H)
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ D, H t x = 0)
    {φ : M → ℝ} {h : ℝ → M → ℝ} (ha : Adjoint g D s b φ h)
    (ini : ∀ x ∈ D, H s x ≤ φ x) :
    1 - c * (b-s) / L ≤ h b q := by
  let F := fun z : ℝ × M => H z.1 z.2 - h z.1 z.2 - c/L*(z.1-s)
  let G := fun z : ℝ × M => (b-z.1)*F z
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have cf : ContinuousOn F (Icc s b ×ˢ closure D) :=
    ((B.continuous.mono (prod_mono sub (subset_univ _))).sub ha.1.1).sub
      (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))
  have cg : ContinuousOn G (Icc s b ×ˢ closure D) :=
    (continuousOn_const.sub continuousOn_fst).mul cf
  have hq : q ∈ closure D := subset_closure d.pole
  have hb : F (b,q) ≤ 0 := by
    have cf' : ContinuousOn (fun r => F (r,q)) (Icc s b) :=
      cf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨hr,hq⟩)
    refine ContinuousWithinAt.closure_le (f := fun r => F (r,q)) (g := fun _ => 0)
      (show b ∈ closure (Ico s b) by rw [closure_Ico hs.2.ne]; exact right_mem_Icc.mpr hs.2.le)
      ((cf' b (right_mem_Icc.mpr hs.2.le)).mono Ico_subset_Icc_self) continuousWithinAt_const ?_
    intro r hr
    by_contra! hp
    have hrq : (r,q) ∈ Icc s b ×ˢ closure D := ⟨Ico_subset_Icc_self hr,hq⟩
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,hm⟩ := (isCompact_Icc.prod d.compact).exists_isMaxOn ⟨_,hrq⟩ cg
    have pos : 0 < (b-t)*F (t,x) := (mul_pos (sub_pos.mpr hr.2) hp).trans_le (hm hrq)
    have ht' : t < b := ht.2.lt_of_ne (by intro e; change t = b at e; simp [e] at pos)
    have pf := pos_of_mul_pos_right pos (sub_nonneg.mpr ht.2)
    change 0 < H t x - h t x - c/L*(t-s) at pf
    have hd : x ∈ D := by
      by_contra hn
      rw [hz t (sub ht) x hn,ha.1.2 t ht x ⟨hx,fun h' => hn (interior_subset h')⟩] at pf
      linarith [mul_nonneg (div_nonneg hc.le (show 0 ≤ L by linarith)) (sub_nonneg.mpr ht.1)]
    have st : s < t := ht.1.lt_of_ne (by
      intro e
      change s = t at e
      subst t
      rw [ha.2.1 hd] at pf
      linarith [ini x hd])
    obtain ⟨f,u,v,⟨U,hu,hf⟩,ef,lf,du,eu,lu,rate⟩ :=
      B.support t ⟨hs.1.trans_lt st,ht'⟩ x
    have ti : t ∈ Ioc s b := ⟨st,ht.2⟩
    have hk : ScalarOn M D (h t) :=
      ha.2.2.1.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨ti,hy⟩)
    have lap := spatial d hab hg (sub ht) hd hu hf hk (by
      filter_upwards [lf,d.opened.mem_nhds hd] with y hy hy'
      have hh : (b-t)*F (t,y) ≤ (b-t)*F (t,x) :=
        hm (show (t,y) ∈ _ from ⟨ht,subset_closure hy'⟩)
      have he := le_of_mul_le_mul_left hh (sub_pos.mpr ht')
      change f y - h t y ≤ f x - h t x
      unfold F at he
      dsimp only at he
      linarith)
    have dh := (ha.2.2.2 t ti x hd).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds st ht') Ioo_subset_Ioc_self)
    have dp : HasDerivAt (fun y => c/L*(y-s)) (c/L) t := by
      simpa using ((hasDerivAt_id' t).sub_const s).const_mul (c/L)
    have dm : IsLocalMax (fun y => (b-y)*(u y - h y x - c/L*(y-s))) t := by
      filter_upwards [lu,Ioo_mem_nhds st ht'] with y hy hy'
      change (b-y)*(u y - h y x - c/L*(y-s)) ≤ (b-t)*(u t - h t x - c/L*(t-s))
      rw [eu]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub hy (le_refl (h y x))) (le_refl (c/L*(y-s)))) (sub_nonneg.mpr hy'.2.le)).trans
        (hm (show (y,x) ∈ _ from ⟨Ioo_subset_Icc_self hy',hx⟩))
    have eq := dm.hasDerivAt_eq_zero (((hasDerivAt_id' t).const_sub b).mul ((du.sub dh).sub dp))
    rw [eu] at eq
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2)
      (show v - laplacian (g t) (h t) x - c/L ≤ 0 by linarith)]
  change H b q - h b q - c/L*(b-s) ≤ 0 at hb
  rw [B.terminal] at hb
  rw [mul_div_right_comm]
  linarith

theorem massBound : cutoffTestingResult := by
  intro M q a b hab hb g hg hcomplete hcurv V D u hd hu
  obtain ⟨c,hc,hbar⟩ := exists_distanceBarrier q a b hab hb g hg hcomplete hcurv
  refine ⟨c,hc,fun L hL => ?_⟩
  obtain ⟨H,B⟩ := hbar L hL
  obtain ⟨K,hK,hzero⟩ := B.compact
  filter_upwards [hd.covers K hK] with j hj
  intro s hs
  have d := hd.domain j
  have hdist := LengthBridge.continuous (g s) q
  let W := D j ∩ {x | distance (g s) q x < ENNReal.ofReal (2*L)}
  let A := K ∩ {x | distance (g s) q x ≤ ENNReal.ofReal (3*L/2)}
  have hw : IsOpen W := d.opened.inter (isOpen_lt hdist continuous_const)
  have ha : IsCompact A := hK.inter_right (isClosed_le hdist continuous_const)
  have haw : A ⊆ W := fun x hx => ⟨hj hx.1,lt_of_le_of_lt hx.2
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2*L)).mpr (by linarith))⟩
  obtain ⟨φ,hφ,hbφ,h1,h0⟩ := spatial_cutoff hw ha haw
  have supp : tsupport φ ⊆ W := by
    intro x hx
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (h0 x hn)) hx
  have sd : tsupport φ ⊆ D j := supp.trans inter_subset_left
  have compact : IsCompact (tsupport φ) :=
    d.compact.of_isClosed_subset (isClosed_tsupport _) (sd.trans subset_closure)
  have test : Test (D j) φ := ⟨hφ,compact,sd⟩
  have ini : ∀ x ∈ D j, H s x ≤ φ x := by
    intro x _
    have hs' := Ico_subset_Icc_self hs
    by_cases hx : x ∈ A
    · rw [(h1 x hx).self_of_nhds]
      exact (B.bounds s hs' x).2
    have hz : H s x = 0 := by
      by_cases hk : x ∈ K
      · exact B.vanishes s hs' x (le_of_not_ge fun he => hx ⟨hk,he⟩)
      exact hzero s hs' x hk
    rw [hz]
    exact (hbφ x).1
  obtain ⟨h,hh⟩ := (hu j).adjoint s hs φ test
  refine ⟨tsupport φ,compact,sd,fun x hx => (show distance (g s) q x <
    ENNReal.ofReal (2*L) from (supp hx).2).le,?_⟩
  refine (compare_cutoff d hab hg hs hc hL B
    (fun t ht x hx => hzero t ht x (fun hk => hx (hj hk))) hh ini).trans ?_
  rw [← (hu j).pairing s hs φ test h hh]
  have hi := (hu j).integrable s hs
  have hwgt := bounded_test_integrable (V s) hi test hbφ
  have hz (x) (hx : x ∉ tsupport φ) : φ x * u j s x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (mt (@sd x) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_mono_on (IntegrableOn.mono_set hwgt sd) (IntegrableOn.mono_set hi sd)
    compact.measurableSet (fun x hx => mul_le_of_le_one_left
      ((hu j).fundamental.2.2.1 s hs x (sd hx)) (hbφ x).2)

end IndexGeometry.GEO12.PointedKernel
