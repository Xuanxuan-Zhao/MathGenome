import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.TietzeExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Partition
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Flow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusFlow
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace JointTopology.Bands.Annulus.Planar.CylinderFlow
open Set Topology Filter HandleData
universe u

abbrev Base := Sphere 2 × ℝ
abbrev Motion := _root_.Flow ℝ Base

def proj (z : ℂ) : Base := (circlePoint z.re, z.im)

def circleModel : Circle ≃ₜ Sphere 2 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z.val, by
    rw [LinearIsometryEquiv.norm_map]; exact z.norm_coe⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z.val, by
    change dist (Complex.orthonormalBasisOneI.repr.symm z.val) 0 = 1
    rw [dist_zero_right]
    rw [LinearIsometryEquiv.norm_map]; exact z.property⟩
  left_inv z := Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
  right_inv z := Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem cover : IsCoveringMap circlePoint :=
  (Circle.isCoveringMap_exp.comp_homeomorph
    (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity))).homeomorph_comp circleModel

set_option maxHeartbeats 800000 in
theorem localProj : IsLocalHomeomorph proj := by
  have h : IsLocalHomeomorph (Prod.map circlePoint (id : ℝ → ℝ)) := by
    intro x
    obtain ⟨e,hx,he⟩ := cover.isLocalHomeomorph x.1
    rw [he]
    exact ⟨e.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph, ⟨hx,trivial⟩, rfl⟩
  change IsLocalHomeomorph (Prod.map circlePoint (id : ℝ → ℝ) ∘ Complex.equivRealProdCLM.toHomeomorph)
  exact h.comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

theorem proj_add (z : ℂ) (n : ℤ) : proj (z + n) = proj z := by
  simp only [proj, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    add_zero, Prod.mk.injEq, and_true]
  change circleModel (Circle.exp _) = circleModel (Circle.exp _)
  congr 1
  rw [mul_add, mul_comm (2 * Real.pi) (n : ℝ), ← zsmul_eq_mul]
  exact Circle.periodic_exp.zsmul n _

theorem unique {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {g h : A → ℂ} (cg : Continuous g) (ch : Continuous h)
    (eq : ∀ x, proj (g x) = proj (h x)) (a : A) (ha : g a = h a) : g = h := by
  have e := cover.eq_of_comp_eq (Complex.continuous_re.comp cg) (Complex.continuous_re.comp ch)
    (funext fun x => congrArg Prod.fst (eq x)) a (congrArg Complex.re ha)
  exact funext fun x => Complex.ext (congrFun e x) (congrArg Prod.snd (eq x))

theorem liftMotion (G : Motion) :
    ∃ F : Action, Deck F ∧ ∀ t z, proj (F t z) = G t (proj z) := by
  let g : C(ℝ × ℂ, Base) :=
    ⟨fun x => G x.1 (proj x.2), G.continuous continuous_fst
      (localProj.continuous.comp continuous_snd)⟩
  let b : C(ℝ × ℂ, Sphere 2) := ⟨fun x => (g x).1, g.continuous.fst⟩
  obtain ⟨L,⟨h0,hL⟩,_⟩ := cover.existsUnique_continuousMap_lifts b (0,0) 0
    (by simp [b,g,proj])
  let H (t : ℝ) (z : ℂ) := Complex.equivRealProdCLM.symm (L (t,z), (g (t,z)).2)
  have c : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have ct (z : ℂ) : Continuous (fun t => H t z) :=
    c.comp (continuous_id.prodMk continuous_const)
  have p (t z) : proj (H t z) = G t (proj z) := by
    change (circlePoint (L (t,z)), (g (t,z)).2) = g (t,z)
    exact Prod.ext (congrFun hL (t,z)) rfl
  have zero : H 0 = id := by
    apply unique (c.comp (continuous_const.prodMk continuous_id)) continuous_id
      (fun x => by simp [p]) 0
    apply Complex.ext
    · exact h0
    · change (g (0,0)).2 = (0 : ℂ).im
      simp [g,proj]
  have add (t s z) : H (t+s) z = H t (H s z) := by
    exact congrFun (unique ((ct z).comp (continuous_id.add continuous_const))
      (ct (H s z)) (fun x => by simp [p,Flow.map_add]) 0 (by simp [zero])) t
  refine ⟨⟨H,c,add,fun z => congrFun zero z⟩, ?_, p⟩
  intro n t z
  exact congrFun (unique (ct (z+n)) ((ct z).add continuous_const)
    (fun x => by simp [p,proj_add]) 0 (by simp [zero])) t

def Vertical (G : Motion) : Prop :=
  ∀ (p : Base) (t : ℝ), (p.2 ≤ 1/16 ∧ p.2+t ≤ 1/16) ∨
    (15/16 ≤ p.2 ∧ 15/16 ≤ p.2+t) → G t p = (p.1,p.2+t)

variable {F : Action} {G : Motion}

theorem liftEnds (p : ∀ t z, proj (F t z) = G t (proj z))
    (hv : Vertical G) : Ends F := by
  intro z t ht
  let v (s : ℝ) := z + (s : ℂ) * Complex.I
  have eq (s : ℝ) (hs : s ∈ uIcc 0 t) : proj (F s z) = proj (v s) := by
    rw [p, hv]
    · simp [proj,v]
    · simp only [proj]
      rcases mem_uIcc.mp hs with h | h <;> rcases ht with h' | h' <;>
        first | left; constructor <;> linarith | right; constructor <;> linarith
  have e := cover.constOn_of_comp (s := uIcc 0 t) isPreconnected_uIcc
    (g := fun s => (F s z).re) (by fun_prop) (by
      intro s hs r hr
      have a := congrArg Prod.fst (eq s hs)
      have b := congrArg Prod.fst (eq r hr)
      simp [proj,v] at a b
      exact a.trans b.symm) right_mem_uIcc left_mem_uIcc
  exact Complex.ext (by simpa [v] using e) (congrArg Prod.snd (eq t right_mem_uIcc))

def Sections (G : Motion) : Prop :=
  ∀ x, ∃ σ : ℝ → Base, Continuous σ ∧ σ 0 = x ∧
    IsLocalHomeomorphOn (fun y : ℝ × ℝ => G y.2 (σ y.1)) {0}

theorem liftSections (p : ∀ t z, proj (F t z) = G t (proj z))
    (hs : Sections G) : Boxes F := by
  intro z
  obtain ⟨σ,cσ,s0,h⟩ := hs (proj z)
  let b : C(ℝ, Sphere 2) := ⟨fun t => (σ t).1,cσ.fst⟩
  obtain ⟨L,⟨l0,hl⟩,_⟩ := cover.existsUnique_continuousMap_lifts b 0 z.re
    (congrArg Prod.fst s0.symm)
  let τ (u : ℝ) := Complex.equivRealProdCLM.symm (L u,(σ u).2)
  have cτ : Continuous τ := by unfold τ; fun_prop
  have τ0 : τ 0 = z := Complex.ext l0 (congrArg Prod.snd s0)
  have πτ (u) : proj (τ u) = σ u := Prod.ext (congrFun hl u) rfl
  let H (y : ℝ × ℝ) := F y.2 (τ y.1)
  have cH : Continuous H := F.continuous continuous_snd (cτ.comp continuous_fst)
  have hlH : IsLocalHomeomorphOn (proj ∘ H) {0} := by
    simp only [Function.comp_def,H,p,πτ]
    exact h
  have hH := hlH.of_comp_left (fun x _ => localProj x) (fun _ _ => cH.continuousAt)
  obtain ⟨e,he,eq⟩ := hH 0 (mem_singleton _)
  obtain ⟨a,ha,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds he)
  let J := Icc (-a) a
  have hj : J ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr ha) ha
  have mem (u t : ℝ) (hu : u ∈ J) (ht : t ∈ J) : (u,t) ∈ e.source := by
    apply sub
    simp only [Metric.mem_closedBall,Prod.dist_eq, Prod.fst_zero,Prod.snd_zero,
      Real.dist_eq,sub_zero,max_le_iff,abs_le]
    exact ⟨hu,ht⟩
  refine ⟨τ '' J,a,ha,isCompact_Icc.image cτ,
    ((convex_Icc _ _).isPathConnected ⟨0,mem_of_mem_nhds hj⟩).image cτ,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩ t ht ⟨v,hv,ev⟩
    have inj : InjOn H e.source := eq.symm ▸ e.injOn
    have E : (u,t) = (v,(0 : ℝ)) :=
      inj (mem u t hu ⟨by linarith [ht.1],ht.2.le⟩)
        (mem v 0 hv (mem_of_mem_nhds hj)) (by simp [H,ev])
    exact ht.1.ne' (congrArg Prod.snd E)
  · have hn : H '' (J ×ˢ J) ∈ 𝓝 (H 0) := by
      rw [eq]
      exact e.image_mem_nhds he (prod_mem_nhds hj hj)
    rw [show H 0 = z by simp [H,τ0]] at hn
    apply mem_of_superset hn
    rintro _ ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
    refine ⟨-t,by rw [abs_neg]; exact abs_le.mpr ht,u,hu,?_⟩
    simp [H,← Flow.map_add]

open Cap.Polar SmoothManifolds.ModelData
open scoped ContDiff

theorem anglePlots {d : ℕ} {s : Set (Euclidean d)} (g : s → ℝ) (x : s)
    (c : ContinuousAt g x) :
    ambient id s g x ↔ ambient Subtype.val s (circlePoint ∘ g) x := by
  let K := 2 * Real.pi
  have k : K ≠ 0 := by unfold K; positivity
  let B := Complex.orthonormalBasisOneI.repr
  constructor
  · rintro ⟨U,u,m,A,D,e⟩
    refine ⟨U,u,m,fun v => B (ray (K * A v)), B.contDiff.comp_contDiffOn
      (ray_smooth.comp_contDiffOn (contDiffOn_const.mul D)),?_⟩
    filter_upwards [e] with y hy
    exact congrArg (fun t => B (ray (K * t))) hy
  rintro ⟨U,u,m,A,D,e⟩
  let a := K * g x
  let Z := B.symm ∘ A
  have E : Z ∘ Subtype.val =ᶠ[𝓝 x] fun y => ray (K * g y) := by
    filter_upwards [e] with y hy
    exact (congrArg B.symm hy).trans (B.symm_apply_apply _)
  have dz : ContDiffOn ℝ ∞ Z U := B.symm.contDiff.comp_contDiffOn D
  let W := U ∩ (fun y => Z y / ray a) ⁻¹' Complex.slitPlane
  have w : IsOpen W := (dz.div_const (ray a)).continuousOn.isOpen_inter_preimage
    u Complex.isOpen_slitPlane
  have n : x.val ∈ W := by
    refine ⟨m,?_⟩
    change Z x.val / ray a ∈ Complex.slitPlane
    rw [show Z x.val = ray a from E.eq_of_nhds,div_self (ray_ne a)]
    exact Complex.one_mem_slitPlane
  have da : ContDiffOn ℝ ∞ (Cap.Polar.angle a ∘ Z) W := by
    intro y hy
    exact (angle_smooth hy.2).comp_contDiffWithinAt y (dz y hy.1 |>.mono inter_subset_left)
  refine ⟨W,w,n,fun v => Cap.Polar.angle a (Z v) / K,da.div_const K,?_⟩
  have h := (angle_ray a).comp_tendsto
    (show Tendsto (fun y => K * g y) (𝓝 x) (𝓝 a) from continuousAt_const.mul c)
  filter_upwards [h,E] with y hy ey
  change Cap.Polar.angle a (Z y.val) / K = g y
  rw [show Z y.val = ray (K * g y) from ey,
    show Cap.Polar.angle a (ray (K * g y)) = K * g y from hy,mul_div_cancel_left₀ _ k]

abbrev Band := Sphere 2 × unitInterval
def includeBand (q : Band) : Base := (q.1,q.2.val)

variable {T : Body.{u} 2} {f : Band ≃ₜ T.X}

/-- Smoothness of each fixed time on plots that stay in the band at
both observation times. No restriction on the intermediate orbit. -/
def Transport (T : Body.{u} 2) (f : Band ≃ₜ T.X) (G : Motion) : Prop :=
  ∀ (t : ℝ) (d : ℕ) (s : Set (Euclidean d)) (b c : s → Band) (x : s),
    (∀ᶠ y in 𝓝 x, G t (includeBand (b y)) = includeBand (c y)) →
    charts T.smooth s (f ∘ b) x → charts T.smooth s (f ∘ c) x

theorem transport_iff (tr : Transport T f G)
    {d : ℕ} {s : Set (Euclidean d)} {b c : s → Band} {x : s} {t : ℝ}
    (eq : ∀ᶠ y in 𝓝 x, G t (includeBand (b y)) = includeBand (c y)) :
    charts T.smooth s (f ∘ b) x ↔ charts T.smooth s (f ∘ c) x := by
  refine ⟨tr t d s b c x eq, tr (-t) d s c b x ?_⟩
  filter_upwards [eq] with y hy
  rw [← hy,← Flow.map_add,neg_add_cancel,Flow.map_zero,id_eq]

theorem shiftedPlots {d : ℕ} {s : Set (Euclidean d)} {g : s → ℝ × ℝ} {x : s}
    (cg : ContinuousAt g x) (t : ℝ) (b : s → unitInterval)
    (h : ∀ᶠ y in 𝓝 x, (b y).val = (g y).2 - t) :
    ambient id s g x ↔ pair (ambient Subtype.val) (ambient Subtype.val) s
      (fun y => (circlePoint (g y).1,b y)) x := by
  have angleTest := anglePlots (fun y => (g y).1) x cg.fst
  constructor
  · rintro ⟨U,u,m,A,D,e⟩
    refine ⟨angleTest.mp ⟨U,u,m,Prod.fst ∘ A,D.fst,?_⟩,
      U,u,m,fun v => (A v).2 - t,D.snd.sub contDiffOn_const,?_⟩
    · filter_upwards [e] with y hy
      exact congrArg Prod.fst hy
    · filter_upwards [e,h] with y hy ey
      exact (congrArg (fun p : ℝ × ℝ => p.2 - t) hy).trans ey.symm
  · rintro ⟨ha,W,w,n,B,C,r⟩
    obtain ⟨U,u,m,A,D,e⟩ := angleTest.mpr ha
    refine ⟨U ∩ W,u.inter w,⟨m,n⟩,fun v => (A v,B v + t),
      (D.mono inter_subset_left).prodMk ((C.mono inter_subset_right).add contDiffOn_const),?_⟩
    filter_upwards [e,r,h] with y hy ry ey
    exact Prod.ext hy ((congrArg (· + t) (ry.trans ey)).trans (sub_add_cancel _ _))

theorem liftTube (p : ∀ t z, proj (F t z) = G t (proj z))
    (hv : Vertical G) (hf : Collared (T := T) f) (tr : Transport T f G) :
    Tube (T := T) f F := by
  intro d s g x q h cg
  let t := (g x).2 - 1/32
  let b (y : s) : unitInterval :=
    ⟨max 0 (min 1 ((g y).2 - t)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have near : ∀ᶠ y in 𝓝 x, (g y).2 - t ∈ Ioo (0 : ℝ) (1/16) :=
    (cg.snd.sub (continuousAt_const (y := t))).eventually
      (Ioo_mem_nhds (by simp only [Pi.sub_apply,t]; linarith) (by simp only [Pi.sub_apply,t]; linarith))
  have eb : ∀ᶠ y in 𝓝 x, (b y).val = (g y).2 - t := by
    filter_upwards [near] with y hy
    exact (max_eq_right (le_min zero_le_one hy.1.le)).trans (min_eq_right (by linarith [hy.2]))
  let B (y : s) : Band := (circlePoint (g y).1,b y)
  let C (y : s) : Band := (circlePoint (q y).re,⟨(q y).im,h y⟩)
  have small : (B x).2.val < 1/8 := by
    change (b x).val < 1/8
    rw [eb.self_of_nhds]
    unfold t
    linarith
  have eq : ∀ᶠ y in 𝓝 x, G t (includeBand (B y)) = includeBand (C y) := by
    filter_upwards [near,eb] with y hy ey
    change G t (circlePoint (g y).1,(b y).val) = proj (F (g y).2 ((g y).1 : ℂ))
    have e : G ((g y).2 - t) (proj ((g y).1 : ℂ)) = (circlePoint (g y).1,(b y).val) := by
      rw [hv]
      · simp [proj,ey]
      · left
        simp only [proj,Complex.ofReal_im,zero_add]
        exact ⟨by norm_num,hy.2.le⟩
    rw [← e,← Flow.map_add,p,add_sub_cancel]
  exact (shiftedPlots cg t b eb).trans
    ((hf (B x) (.inl small) d s B x rfl).trans (transport_iff tr eq))

theorem liftBridge (p : ∀ t z, proj (F t z) = G t (proj z))
    {a : unitInterval → Band} (ha : Spanning (T := T) f a)
    {P : ℝ} (hp : 0 < P) (e : G P (includeBand (a 0)) = includeBand (a 1)) :
    Bridge F := by
  obtain ⟨z,w,hz,hw⟩ := ha.2.2.1
  rw [hz 0 (by norm_num),hw 1 (by norm_num)] at e
  obtain ⟨u,hu⟩ := Circle.exp_surjective (circleModel.symm z)
  let x := u / (2 * Real.pi)
  have hx : circlePoint x = z := by
    change circleModel (Circle.exp (2 * Real.pi * (u / (2 * Real.pi)))) = z
    rw [mul_div_cancel₀ _ (by positivity),hu,circleModel.apply_symm_apply]
  have h : proj (x : ℂ) = includeBand (z,0) := by simp [proj,includeBand,hx]
  refine ⟨x,P,hp,?_⟩
  exact congrArg Prod.snd ((p P x).trans ((congrArg (G P) h).trans e))

theorem ofCylinderMotion {a : unitInterval → Band}
    (hf : Collared (T := T) f) (ha : Spanning (T := T) f a)
    (G : Motion) (hv : Vertical G) (hs : Sections G) (tr : Transport T f G)
    (cross : ∃ P : ℝ, 0 < P ∧ G P (includeBand (a 0)) = includeBand (a 1)) :
    ∃ F : Action, Boxes F ∧ Deck F ∧ Ends F ∧ Bridge F ∧ Tube (T := T) f F := by
  obtain ⟨F,hd,p⟩ := liftMotion G
  obtain ⟨P,hP,e⟩ := cross
  exact ⟨F,liftSections p hs,hd,liftEnds p hv,liftBridge p ha hP e,liftTube p hv hf tr⟩

end JointTopology.Bands.Annulus.Planar.CylinderFlow

namespace JointTopology.Bands.Annulus.Planar.CylinderFlow
open SmoothManifolds ModelData AtlasData IntegralCurveData MaximalFlowData
  TangentBundleData VectorFieldData Set Topology Filter HandleData
variable {S : Manifold 2 .euclidean Base} {B : TangentBundleStructure S}
  {X : SmoothField B} {L : CurveFamily Base}

def EndCurves (X : SmoothField B) : Prop :=
  ∀ (q : Base) (t : ℝ), (q.2 ≤ 1/16 ∧ q.2+t ≤ 1/16) ∨
    (15/16 ≤ q.2 ∧ 15/16 ≤ q.2+t) →
      ∃ J : D13Unified.OpenTimeInterval, 0 ∈ J.carrier ∧ t ∈ J.carrier ∧
        IsIntegralCurveOn X J.carrier (fun s => (q.1,q.2+s))

theorem onEnds (h : IsMaximalFamily X L) (v : EndCurves X)
    (q : Base) (t : ℝ) (ht : (q.2 ≤ 1/16 ∧ q.2+t ≤ 1/16) ∨
    (15/16 ≤ q.2 ∧ 15/16 ≤ q.2+t)) :
    t ∈ (L.interval q).carrier ∧ L.curve q t = (q.1,q.2+t) := by
  obtain ⟨J,h0,hm,he⟩ := v q t ht
  obtain ⟨sub,eq⟩ := (h q).2.2.2 J _ h0 (by simp) he
  exact ⟨sub hm,eq hm⟩

theorem complete (h : IsMaximalFamily X L) (v : EndCurves X) (q : Base) :
    (L.interval q).carrier = univ := by
  let K := (univ : Set (HandleData.Sphere 2)) ×ˢ Icc (-1 : ℝ) 2
  have ck : IsCompact K :=
    (show IsCompact (univ : Set (HandleData.Sphere 2)) from by
      rw [← circleModel.surjective.range_eq]
      exact isCompact_range circleModel.continuous).prod isCompact_Icc
  obtain ⟨δ,d,hδ⟩ := (JointTopology.Flow.continuation X L h K ck).1
  let a := min δ 1
  have ha : 0 < a := lt_min d zero_lt_one
  have step (s : ℝ) (hs : s ∈ (L.interval q).carrier) :
      s+a ∈ (L.interval q).carrier ∧ s-a ∈ (L.interval q).carrier := by
    by_cases m : L.curve q s ∈ K
    · obtain ⟨hp,hm⟩ := hδ q s hs m
      have le : a ≤ δ := min_le_left _ _
      have sub := (L.interval q).ordConnected.out hm hp
      exact ⟨sub ⟨by linarith,by linarith⟩,sub ⟨by linarith,by linarith⟩⟩
    · have out : (L.curve q s).2 < -1 ∨ 2 < (L.curve q s).2 := by
        by_contra! z
        exact m ⟨mem_univ _,z⟩
      have le : a ≤ 1 := min_le_right _ _
      have go (t : ℝ) (lo : -a ≤ t) (hi : t ≤ a) : s+t ∈ (L.interval q).carrier := by
        have e := (JointTopology.Flow.flow.2.2.1 S B X L h q s hs).1
        change t ∈ {r | s+r ∈ (L.interval q).carrier}
        rw [← e]
        apply (onEnds h v _ t ?_).1
        rcases out with hz | hz
        · left; constructor <;> linarith
        · right; constructor <;> linarith
      rw [sub_eq_add_neg]
      exact ⟨go a (by linarith) le_rfl,go (-a) le_rfl (by linarith)⟩
  apply (L.interval q).ordConnected.isPreconnected.eq_univ_of_unbounded
  · intro hb
    obtain ⟨s,hs,lt⟩ := exists_lt_of_csInf_lt (L.interval q).nonempty
      (lt_add_of_pos_right (sInf (L.interval q).carrier) ha)
    linarith [csInf_le hb (step s hs).2]
  · intro hb
    obtain ⟨s,hs,lt⟩ := exists_lt_of_lt_csSup (L.interval q).nonempty
      (sub_lt_self (sSup (L.interval q).carrier) ha)
    linarith [le_csSup hb (step s hs).1]

theorem integrate (h : IsMaximalFamily X L) (v : EndCurves X) :
    ∃ G : Motion, (∀ t q, G t q = L.curve q t) ∧ Vertical G ∧
      ∀ z, FlowSmoothAt S L z := by
  have all (q : Base) (t : ℝ) : t ∈ (L.interval q).carrier := by rw [complete h v]; trivial
  have sm (z : ℝ × Base) : FlowSmoothAt S L z :=
    (JointTopology.Flow.flow.2.1 S B X L h).2 z (all _ _)
  have add (t s : ℝ) (q : Base) : L.curve q (t+s) = L.curve (L.curve q s) t := by
    rw [add_comm]
    exact ((JointTopology.Flow.flow.2.2.1 S B X L h q s (all q s)).2 t (all _ _)).symm
  exact ⟨⟨fun t q => L.curve q t,continuous_iff_continuousAt.mpr
    (fun z => (sm z).1),add,fun q => (h q).2.1⟩, fun _ _ => rfl,
    fun q t ht => (onEnds h v q t ht).2,sm⟩

theorem flowCharts (sm : ∀ z, FlowSmoothAt S L z) (t : ℝ)
    {d : ℕ} {s : Set (ModelData.Euclidean d)} {b : s → Base} {x : s} (hb : charts S s b x) :
    charts S s (fun y => L.curve (b y) t) x := by
  have c : ContinuousAt (fun y => (t,b y)) x := continuousAt_const.prodMk_nhds hb.1
  refine ⟨(show ContinuousAt (flow L ∘ fun y => (t,b y)) x from (sm (t,b x)).1.tendsto.comp c.tendsto),?_⟩
  intro j hj mj
  obtain ⟨e,he,me⟩ := S.smoothStructure.property.1.1 (b x)
  obtain ⟨V,v,n,A,D,eq⟩ := hb.2 e he me
  obtain ⟨U,u,m,H,C,r⟩ := (sm (t,b x)).2 e he j hj me mj
  let P := fun z => (t,A z)
  have dp : ContDiffOn ℝ (⊤ : ℕ∞) P V := contDiffOn_const.prodMk D
  have pm : P x.val ∈ U := by
    change (t,A x.val) ∈ U
    rw [show A x.val = (e (b x)).val from eq.eq_of_nhds]
    exact m
  refine ⟨V ∩ P ⁻¹' U,dp.continuousOn.isOpen_inter_preimage v u,⟨n,pm⟩,H ∘ P,
    C.comp (dp.mono inter_subset_left) (fun _ hz => hz.2),?_⟩
  filter_upwards [eq,r.comp_tendsto c] with y ey ry
  exact (congrArg (fun w => H (t,w)) ey).trans ry

universe u
variable {T : Body.{u} 2} {f : Band ≃ₜ T.X}

def Compatible (T : Body.{u} 2) (f : Band ≃ₜ T.X) (S : Manifold 2 .euclidean Base) : Prop :=
  ∀ (d : ℕ) (s : Set (ModelData.Euclidean d)) (b : s → Band) (x : s),
    charts T.smooth s (f ∘ b) x ↔ charts S s (includeBand ∘ b) x

theorem transportOfSmooth (hc : Compatible T f S)
    (sm : ∀ z, FlowSmoothAt S L z) {G : Motion} (ge : ∀ t q, G t q = L.curve q t) :
    Transport T f G := by
  intro t d s b c x eq hb
  apply (hc d s c x).mpr
  have e : (fun y => L.curve (includeBand (b y)) t) =ᶠ[𝓝 x] includeBand ∘ c := by
    filter_upwards [eq] with y hy
    exact (ge t _).symm.trans hy
  exact (DGlue.chartsCongr S e).mp (flowCharts sm t ((hc d s b x).mp hb))

open scoped ContDiff
abbrev Coord := ModelData.Euclidean 2

theorem inverseAtZero {H : ℝ × ℝ → Coord} {v w : Coord}
    (D : ContDiffAt ℝ ∞ H 0) (nv : v ≠ 0)
    (nw : ∀ r : ℝ, r ≠ 0 → r • w ∉ Submodule.span ℝ {v})
    (du : HasDerivAt (fun s : ℝ => H (s,0)) w 0)
    (dt : HasDerivAt (fun s : ℝ => H (0,s)) v 0) :
    IsLocalHomeomorphOn H {0} := by
  let A := fderiv ℝ H 0
  have d : HasFDerivAt H A 0 := (D.differentiableAt (by simp)).hasFDerivAt
  have hu : A (1,0) = w := (d.comp_hasDerivAt (f := fun s : ℝ => (s,0)) 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).unique du
  have ht : A (0,1) = v := (d.comp_hasDerivAt (f := fun s : ℝ => (0,s)) 0
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).unique dt
  have inj : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ e
    change A (a,b) = 0 at e
    rw [show (a,b) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) by simp,
      map_add,map_smul,map_smul,hu,ht] at e
    have ea : a = 0 := by
      by_contra ha
      apply nw a ha
      rw [eq_neg_of_add_eq_zero_left e]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)))
    subst a
    simp only [zero_smul,zero_add] at e
    rw [(smul_eq_zero.mp e).resolve_right nv]
    rfl
  have dim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ Coord := by
    simp [Module.finrank_prod,Coord,ModelData.Euclidean]
  let E := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj))
  have de : HasFDerivAt H (E : (ℝ × ℝ) →L[ℝ] Coord) 0 := d
  rintro x (rfl : x = 0)
  exact ⟨D.toOpenPartialHomeomorph H de (by simp),
    D.mem_toOpenPartialHomeomorph_source de (by simp),rfl⟩

theorem lineSection (e : OpenPartialHomeomorph Base Coord) (q : Base)
    (mq : q ∈ e.source) (w : Coord) :
    ∃ σ : ℝ → Base, Continuous σ ∧ σ 0 = q ∧
      (fun t => e (σ t)) =ᶠ[𝓝 0] fun t : ℝ => e q + t • w := by
  let l (t : ℝ) := e q + t • w
  have cl : Continuous l := by unfold l; fun_prop
  have h0 : l 0 ∈ e.target := by simpa [l] using e.map_source mq
  obtain ⟨a,ha,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (cl.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h0))
  let k (t : ℝ) := max (-a) (min a t)
  have ck : Continuous k := by unfold k; fun_prop
  have mk (t) : l (k t) ∈ e.target := by
    apply sub
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have k0 : k 0 = 0 := by simp [k,ha.le,neg_nonpos.mpr ha.le]
  refine ⟨fun t => e.symm (l (k t)),e.continuousOn_invFun.comp_continuous
    (cl.comp ck) mk,by simp [k0,l,e.left_inv mq],?_⟩
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) ha] with t ht
  rw [e.right_inv (mk t),show k t = t by simp [k,min_eq_right ht.2.le,max_eq_right ht.1.le]]

open InteriorInverse

theorem sectionsOfField (h : IsMaximalFamily X L) (nz : ∀ q, X.val q ≠ 0)
    (sm : ∀ z, FlowSmoothAt S L z) {G : Motion} (ge : ∀ t q, G t q = L.curve q t) :
    Sections G := by
  intro q
  obtain ⟨e,he,me⟩ := S.smoothStructure.property.1.1 q
  let c := ambientChart e
  have mq : q ∈ c.source :=
    ⟨me,by change (e q).val ∈ interior (univ : Set Coord); simp⟩
  have mz : L.curve q 0 ∈ e.source := by rw [(h q).2.1]; exact me
  let v := B.fiberCoordinates.equiv e he (L.curve q 0) mz (X.val (L.curve q 0))
  have nv : v ≠ 0 := (map_ne_zero_iff _ (LinearEquiv.injective _)).mpr (nz _)
  obtain ⟨w,hw⟩ := (Submodule.span ℝ {v}).exists_of_finrank_lt
    (by rw [finrank_span_singleton nv]; simp [ModelData.Euclidean])
  obtain ⟨σ,cσ,σ0,line⟩ := lineSection c q mq w
  refine ⟨σ,cσ,σ0,?_⟩
  let A (z : ℝ × ℝ) := G z.2 (σ z.1)
  have ca : Continuous A := G.continuous continuous_snd (cσ.comp continuous_fst)
  have a0 : A 0 = q := by simp [A,σ0]
  have d : ContDiffAt ℝ ∞ (c ∘ A) 0 := by
    obtain ⟨U,u,m,H,D,r⟩ := (sm (0,q)).2 e he e he me mz
    let P (z : ℝ × ℝ) := (z.2,c q + z.1 • w)
    have dp : ContDiff ℝ ∞ P := contDiff_snd.prodMk
      (contDiff_const.add (contDiff_fst.smul contDiff_const))
    have mp : P 0 ∈ U := by simpa [P,c] using m
    apply ((D.contDiffAt (u.mem_nhds mp)).comp 0 dp.contDiffAt).congr_of_eventuallyEq
    have tend : Tendsto (fun z : ℝ × ℝ => (z.2,σ z.1)) (𝓝 0) (𝓝 (0,q)) := by
      simpa [σ0] using (continuous_snd.prodMk
        (cσ.comp (continuous_fst (Y := ℝ)))).continuousAt (x := (0 : ℝ × ℝ)) |>.tendsto
    filter_upwards [r.comp_tendsto tend,line.comp_tendsto
      (show Tendsto Prod.fst (𝓝 (0 : ℝ × ℝ)) (𝓝 0) from continuous_fst.tendsto _)] with z hz ez
    change c (G z.2 (σ z.1)) = H (z.2,c q + z.1 • w)
    rw [ge,← show c (σ z.1) = c q + z.1 • w from ez]
    exact hz.symm
  have du : HasDerivAt (fun s : ℝ => (c ∘ A) (s,0)) w 0 := by
    have dl := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (c q)
    rw [one_smul] at dl
    apply dl.congr_of_eventuallyEq
    simpa [A] using line
  have dt : HasDerivAt (fun s : ℝ => (c ∘ A) (0,s)) v 0 := by
    simp only [Function.comp_def,A,σ0,ge]
    exact ((h q).2.2.1.2 0 (h q).1 e he mz).2
  apply (inverseAtZero d nv hw du dt).of_comp_left
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_singleton_iff] at hx
    exact ⟨c,by rw [hx,a0]; exact mq,rfl⟩
  · exact fun _ _ => ca.continuousAt

theorem ofField {a : unitInterval → Band} (hf : Collared (T := T) f)
    (ha : Spanning (T := T) f a) (hc : Compatible T f S)
    (X : SmoothField B) (nz : ∀ q, X.val q ≠ 0) (v : EndCurves X)
    (J : D13Unified.OpenTimeInterval) (γ : ℝ → Base)
    (hj : 0 ∈ J.carrier) (hj' : 1 ∈ J.carrier)
    (hγ : IsIntegralCurveOn X J.carrier γ)
    (h0 : γ 0 = includeBand (a 0)) (h1 : γ 1 = includeBand (a 1)) :
    ∃ F : Action, Boxes F ∧ Deck F ∧ Ends F ∧ Bridge F ∧ Tube (T := T) f F := by
  obtain ⟨L,h⟩ := JointTopology.Flow.flow.1 S B X
  obtain ⟨G,ge,hv,sm⟩ := integrate h v
  refine ofCylinderMotion hf ha G hv (sectionsOfField h nz sm ge)
    (transportOfSmooth hc sm ge) ⟨1,one_pos,?_⟩
  rw [ge]
  exact (((h _).2.2.2 J γ hj h0 hγ).2 hj').trans h1

end JointTopology.Bands.Annulus.Planar.CylinderFlow

namespace JointTopology.Bands.Annulus.Planar.CylinderFlow
open Set Topology Filter HandleData SmoothManifolds.ModelData DGlue
open scoped ContDiff
universe u

abbrev Chart := ModelChart 2 .euclidean Base

def two : Coord ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

def flat (t : ℝ) : OpenPartialHomeomorph Base Coord :=
  ((cover.isLocalHomeomorph.localInverseAt t).prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).trans
    two.symm.toHomeomorph.toOpenPartialHomeomorph

theorem flat_cover (q : Base) : ∃ t, q ∈ (flat t).source := by
  obtain ⟨u,hu⟩ := Circle.exp_surjective (circleModel.symm q.1)
  let t := u / (2 * Real.pi)
  have ht : circlePoint t = q.1 := by
    change circleModel (Circle.exp (2 * Real.pi * (u / (2 * Real.pi)))) = _
    rw [mul_div_cancel₀ _ (by positivity),hu,circleModel.apply_symm_apply]
  refine ⟨t,⟨?_,trivial⟩,trivial⟩
  rw [← ht]
  exact cover.isLocalHomeomorph.apply_self_mem_localInverseAt_source

def asChart (e : OpenPartialHomeomorph Base Coord) : Chart :=
  e.trans (Homeomorph.Set.univ Coord).symm.toOpenPartialHomeomorph

theorem localChart (p : Base) (U : Set Base) (u : IsOpen U) (m : p ∈ U)
    (g : Base → Coord) (cg : ContinuousOn g U) (ig : InjOn g U) :
    ∃ c : Chart, p ∈ c.source ∧ c.source ⊆ U ∧ ∀ y, (c y).val = g y := by
  obtain ⟨t,ht⟩ := flat_cover p
  let b : V 2 ≃ₜ Coord := PiLp.homeomorph 2 _
  let e := ((flat t).restrOpen U u).trans b.symm.toOpenPartialHomeomorph
  have me : p ∈ e.source := ⟨⟨ht,m⟩,trivial⟩
  have sub : e.source ⊆ U := fun _ h => h.1.2
  let j := e.toHomeomorphSourceTarget
  let f := e.source.domRestrict g
  have cf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (cg.mono sub)
  have inj : Function.Injective f := fun x y eq =>
    Subtype.ext (ig (sub x.property) (sub y.property) eq)
  let k := b.symm ∘ f ∘ j.symm
  have ck : Continuous k := b.symm.continuous.comp (cf.comp j.symm.continuous)
  have ik : Function.Injective k := b.symm.injective.comp (inj.comp j.symm.injective)
  have op := (P202.InvarianceDomain.invarianceDomain 2 (by decide)
    e.target e.open_target k ck ik).1
  have of' : IsOpenMap f := by
    have eq : f = b ∘ k ∘ j := by funext x; simp [k]
    rw [eq]
    exact b.isOpenMap.comp (op.comp j.isOpenMap)
  let : Nonempty Base := ⟨p⟩
  let d := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((ig.mono sub).toPartialEquiv g e.source) (cg.mono sub) of' e.open_source
  exact ⟨asChart d,⟨me,trivial⟩,fun _ h => sub h.1,fun _ => rfl⟩

def strip : Base → Band := fun q => (q.1,projIcc (0 : ℝ) 1 zero_le_one q.2)

theorem strip_cont : Continuous strip :=
  continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)

theorem strip_include (p : Band) : strip (includeBand p) = p := by
  simp [strip,includeBand]

theorem include_strip {p : Base} (m : p.2 ∈ Ioo (0 : ℝ) 1) :
    includeBand (strip p) = p := by
  simp [strip,includeBand,projIcc_of_mem _ (Ioo_subset_Icc_self m)]

def EndSet : Set Base := {p | p.2 < 1/8 ∨ 7/8 < p.2}
def Middle : Set Base := {p | p.2 ∈ Ioo (0 : ℝ) 1}

theorem openEnds : IsOpen EndSet :=
  (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
theorem openMiddle : IsOpen Middle := isOpen_Ioo.preimage continuous_snd

def Standard : Plots Base := pair (ambient Subtype.val) (ambient id)

variable {T : Body.{u} 2} {f : Band ≃ₜ T.X}

def Extended (T : Body.{u} 2) (f : Band ≃ₜ T.X) : Plots Base :=
  fun s g x => ContinuousAt g x ∧
    (g x ∈ EndSet → Standard s g x) ∧
    (g x ∈ Middle → charts T.smooth s (f ∘ strip ∘ g) x)

theorem ambient_congr {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Y → E} {d : ℕ} {s : Set (Euclidean d)} {a b : s → Y} {x : s}
    (h : a =ᶠ[𝓝 x] b) : ambient i s a x ↔ ambient i s b x := by
  unfold ambient
  simp only [show ∀ g : Euclidean d → E, ((fun y : s => g y.val) =ᶠ[𝓝 x] i ∘ a) ↔
    ((fun y : s => g y.val) =ᶠ[𝓝 x] i ∘ b) from fun g =>
      ⟨fun e => e.trans (h.fun_comp i),fun e => e.trans (h.symm.fun_comp i)⟩]

theorem overlap (hf : Collared (T := T) f)
    {d : ℕ} {s : Set (Euclidean d)} {g : s → Base} {x : s}
    (cg : ContinuousAt g x) (he : g x ∈ EndSet) (hm : g x ∈ Middle) :
    Standard s g x ↔ charts T.smooth s (f ∘ strip ∘ g) x := by
  have e : includeBand ∘ strip ∘ g =ᶠ[𝓝 x] g := by
    filter_upwards [cg.eventually (openMiddle.eventually_mem hm)] with y hy
    exact include_strip hy
  have h : includeBand (strip (g x)) ∈ EndSet := by rw [include_strip hm]; exact he
  exact (ambient_congr (i := fun p : Base => p.1.val) e.symm |>.and
    (ambient_congr (i := Prod.snd) e.symm)).trans
      (hf (strip (g x)) h d s (strip ∘ g) x rfl)

theorem atEnds (hf : Collared (T := T) f)
    {d : ℕ} {s : Set (Euclidean d)} {g : s → Base} {x : s} (he : g x ∈ EndSet) :
    Extended T f s g x ↔ ContinuousAt g x ∧ Standard s g x :=
  ⟨fun h => ⟨h.1,h.2.1 he⟩,fun h => ⟨h.1,fun _ => h.2,
    fun hm => (overlap hf h.1 he hm).mp h.2⟩⟩

theorem atMiddle (hf : Collared (T := T) f)
    {d : ℕ} {s : Set (Euclidean d)} {g : s → Base} {x : s} (hm : g x ∈ Middle) :
    Extended T f s g x ↔ ContinuousAt g x ∧ charts T.smooth s (f ∘ strip ∘ g) x :=
  ⟨fun h => ⟨h.1,h.2.2 hm⟩,fun h => ⟨h.1,fun he => (overlap hf h.1 he hm).mpr h.2,
    fun _ => h.2⟩⟩

theorem flatTest (t : ℝ) {d : ℕ} {s : Set (Euclidean d)} {g : s → Base} {x : s}
    (cg : ContinuousAt g x) (m : g x ∈ (flat t).source) :
    Standard s g x ↔ ambient (flat t) s g x := by
  let a := cover.isLocalHomeomorph.localInverseAt t
  let r (y : s) := a (g y).1
  have ma : (g x).1 ∈ a.source := m.1.1
  have cr : ContinuousAt r x := (a.continuousAt ma).tendsto.comp cg.fst.tendsto
  have e : circlePoint ∘ r =ᶠ[𝓝 x] Prod.fst ∘ g := by
    filter_upwards [cg.fst.eventually (a.open_source.eventually_mem ma)] with y hy
    exact cover.isLocalHomeomorph.apply_localInverseAt_of_mem hy
  have h := (anglePlots r x cr).trans (ambient_congr (i := Subtype.val) e)
  constructor
  · rintro ⟨b,W,w,n,G,C,fG⟩
    obtain ⟨U,u,l,F,D,fF⟩ := h.mpr b
    refine ⟨U ∩ W,u.inter w,⟨l,n⟩,fun z => two.symm (F z,G z),
      two.symm.contDiff.comp_contDiffOn
        ((D.mono inter_subset_left).prodMk (C.mono inter_subset_right)),?_⟩
    filter_upwards [fF,fG] with y ey gy
    exact congrArg two.symm (Prod.ext ey gy)
  · rintro ⟨U,u,l,F,D,eF⟩
    have dF := two.contDiff.comp_contDiffOn D
    have ee : (fun y : s => two (F y.val)) =ᶠ[𝓝 x] fun y => (r y,(g y).2) := by
      filter_upwards [eF] with y ey
      exact (congrArg two ey).trans (two.apply_symm_apply _)
    exact ⟨h.mp ⟨U,u,l,Prod.fst ∘ two ∘ F,dF.fst,ee.fun_comp Prod.fst⟩,
      U,u,l,Prod.snd ∘ two ∘ F,dF.snd,ee.fun_comp Prod.snd⟩

theorem endChart (hf : Collared (T := T) f) (p : Base) (hp : p ∈ EndSet) :
    ∃ c : Chart, Tests (Extended T f) c ∧ p ∈ c.source ∧
      ∃ t : ℝ, ∀ y, (c y).val = (flat t) y := by
  obtain ⟨t,ht⟩ := flat_cover p
  let c := asChart ((flat t).restrOpen EndSet openEnds)
  refine ⟨c,?_,⟨⟨ht,hp⟩,trivial⟩,t,fun _ => rfl⟩
  intro d s g x m
  apply (atEnds hf m.1.2).trans
  exact and_congr_right fun cg => flatTest t cg m.1.1

theorem middleChart (hf : Collared (T := T) f) (p : Base) (hp : p ∈ Middle)
    {e : ModelChart 2 T.kind T.X} (he : e ∈ T.smooth.smoothStructure.val)
    (me : f (strip p) ∈ e.source) :
    ∃ c : Chart, Tests (Extended T f) c ∧ p ∈ c.source ∧
      ∀ y, (c y).val = (e (f (strip y))).val := by
  let U := Middle ∩ (f ∘ strip) ⁻¹' e.source
  have cf := f.continuous.comp strip_cont
  have u : IsOpen U := openMiddle.inter (e.open_source.preimage cf)
  let j (y : Base) := (e (f (strip y))).val
  have cj : ContinuousOn j U := continuous_subtype_val.comp_continuousOn
    (e.continuousOn.comp cf.continuousOn fun _ h => h.2)
  have ij : InjOn j U := by
    intro x hx y hy h
    have a : strip x = strip y := f.injective (e.injOn hx.2 hy.2 (Subtype.ext h))
    exact (include_strip hx.1).symm.trans ((congrArg includeBand a).trans (include_strip hy.1))
  obtain ⟨c,mc,sub,eq⟩ := localChart p U u ⟨hp,me⟩ j cj ij
  refine ⟨c,?_,mc,eq⟩
  intro d s g x m
  apply (atMiddle hf (sub m).1).trans
  apply and_congr_right
  intro cg
  apply (testChart T.smooth he s (f ∘ strip ∘ g) x (sub m).2).trans
  simp only [eq,j]
  exact and_iff_right
    (show ContinuousAt (f ∘ strip ∘ g) x from cf.continuousAt.tendsto.comp cg.tendsto)

theorem extended_include (hf : Collared (T := T) f)
    {d : ℕ} (s : Set (Euclidean d)) (b : s → Band) (x : s) :
    Extended T f s (includeBand ∘ b) x ↔ charts T.smooth s (f ∘ b) x := by
  have eq : f ∘ strip ∘ includeBand ∘ b = f ∘ b := by
    funext y
    simp [strip_include]
  constructor
  · intro h
    by_cases e : includeBand (b x) ∈ EndSet
    · exact (hf _ e d s b x rfl).mp (h.2.1 e)
    have m : includeBand (b x) ∈ Middle := by
      change ¬ ((b x).2.val < 1/8 ∨ 7/8 < (b x).2.val) at e
      push Not at e
      exact ⟨by change 0 < (b x).2.val; linarith [e.1],
        by change (b x).2.val < 1; linarith [e.2]⟩
    exact eq ▸ h.2.2 m
  · intro h
    have cb : ContinuousAt b x := f.isEmbedding.isInducing.continuousAt_iff.mpr h.1
    have ci : Continuous includeBand := continuous_fst.prodMk continuous_snd.subtype_val
    exact ⟨ci.continuousAt.comp cb,fun e => (hf _ e d s b x rfl).mpr h,fun _ => eq.symm ▸ h⟩

def HasCharts (T : Body.{u} 2) (f : Band ≃ₜ T.X) (S : Manifold 2 .euclidean Base) : Prop :=
  ∀ c : Chart, Tests (Extended T f) c → c ∈ S.smoothStructure.val

/-- Apply the plot criterion to the union of the interior and end charts.
The interior coordinate image is open by invariance of domain in localChart. -/
theorem extendAtlas (hf : Collared (T := T) f) :
    ∃ S : Manifold 2 .euclidean Base, Compatible T f S ∧ HasCharts T f S := by
  let A : Set Chart := {c | Tests (Extended T f) c}
  have cov : SmoothManifolds.AtlasData.IsAtlas A := by
    intro p
    by_cases h : p ∈ EndSet
    · obtain ⟨c,hc,m,_⟩ := endChart hf p h
      exact ⟨c,hc,m⟩
    have m : p ∈ Middle := by
      change ¬ (p.2 < 1/8 ∨ 7/8 < p.2) at h
      push Not at h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    obtain ⟨e,he,me⟩ := T.smooth.smoothStructure.property.1.1 (f (strip p))
    obtain ⟨c,hc,mc,_⟩ := middleChart hf p m he me
    exact ⟨c,hc,mc⟩
  obtain ⟨S,sub,_,hS⟩ := DGlue.assemble (Extended T f) ∅ cov (fun _ h => h)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ h => False.elim h)
  refine ⟨S,?_,fun _ h => sub h⟩
  intro d s b x
  exact (extended_include hf s b x).symm.trans (hS _ _ _).symm

variable {a : unitInterval → Band}

def clamp : ℝ → unitInterval := projIcc 0 1 zero_le_one

def extendedArc (a : unitInterval → Band) (s : ℝ) : Base :=
  ((a (clamp s)).1,(a (clamp s)).2.val + (s - (clamp s).val))

theorem arc_cont (ha : Continuous a) : Continuous (extendedArc a) := by
  have c : Continuous clamp := continuous_projIcc
  exact (ha.comp c).fst.prodMk ((ha.comp c).snd.subtype_val.add
    (continuous_id.sub c.subtype_val))

@[simp] theorem arc_val (a : unitInterval → Band) (s : unitInterval) :
    extendedArc a s.val = includeBand (a s) := by
  simp [extendedArc,clamp,includeBand]

theorem arc_left {z : Sphere 2} (hz : ∀ t : unitInterval, t.val ≤ 1/12 → a t = (z,t))
    {s : ℝ} (hs : s ≤ 1/12) : extendedArc a s = (z,s) := by
  have h : (clamp s).val ≤ 1/12 := max_le (by norm_num) ((min_le_right _ _).trans hs)
  simp [extendedArc,hz _ h]

theorem arc_right {z : Sphere 2} (hz : ∀ t : unitInterval, 11/12 ≤ t.val → a t = (z,t))
    {s : ℝ} (hs : 11/12 ≤ s) : extendedArc a s = (z,s) := by
  have h : 11/12 ≤ (clamp s).val := le_max_of_le_right (le_min (by norm_num) hs)
  simp [extendedArc,hz _ h]

theorem arc_height (ha : Spanning (T := T) f a) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    extendedArc a s ∈ Middle := by
  obtain ⟨z,w,hz,hw⟩ := ha.2.2.1
  by_cases l : s ≤ 1/12
  · rw [arc_left hz l]; exact hs
  by_cases r : 11/12 ≤ s
  · rw [arc_right hw r]; exact hs
  let t : unitInterval := ⟨s, Ioo_subset_Icc_self hs⟩
  have h := ha.2.2.2.1 t (le_of_not_ge l) (le_of_not_ge r)
  rw [show s = t.val from rfl,arc_val]
  exact ⟨lt_trans (by norm_num) h.1,lt_trans h.2 (by norm_num)⟩

theorem arc_injective (ha : Spanning (T := T) f a) : Function.Injective (extendedArc a) := by
  obtain ⟨z,w,hz,hw⟩ := ha.2.2.1
  have eq (s : ℝ) : strip (extendedArc a s) = a (clamp s) := by
    rcases le_total s 0 with h|h
    · rw [arc_left hz (by linarith)]
      have e : clamp s = 0 := projIcc_of_le_left _ h
      rw [e,hz _ (by norm_num)]
      exact Prod.ext rfl e
    rcases le_total 1 s with k|k
    · rw [arc_right hw (by linarith)]
      have e : clamp s = 1 := projIcc_of_right_le _ k
      rw [e,hw _ (by norm_num)]
      exact Prod.ext rfl e
    let t : unitInterval := ⟨s,h,k⟩
    rw [show s = t.val from rfl,arc_val,strip_include]
    simp [clamp]
  intro s t h
  have k := ha.2.1 ((eq s).symm.trans ((congrArg strip h).trans (eq t)))
  have e := congrArg Prod.snd h
  simp only [extendedArc,k] at e
  linarith

def deep (r : ℝ) : Set Base := {p | p.2 ≤ r ∨ 1-r ≤ p.2}

/-- Extend the parameter of the embedded arc by Tietze. The cutoff changes it
to height on both ends and preserves the parameter on the entire arc,
since the two already agree outside the compact middle part. -/
theorem parameter (ha : Spanning (T := T) f a) :
    ∃ (r : ℝ) (b : Base → ℝ), 1/16 < r ∧ r < 1/12 ∧ Continuous b ∧
      (∀ s, b (extendedArc a s) = s) ∧ ∀ p ∈ deep r, b p = p.2 := by
  let j := includeBand ∘ a
  have cj : Continuous j := (continuous_fst.prodMk continuous_snd.subtype_val).comp ha.1
  have ij : Function.Injective j := by
    intro x y h
    apply ha.2.1
    simpa only [j,Function.comp_apply,strip_include] using congrArg strip h
  obtain ⟨b,hb⟩ := ContinuousMap.exists_extension' (cj.isClosedEmbedding ij)
    (⟨Subtype.val,continuous_subtype_val⟩ : C(unitInterval,ℝ))
  let K := {s : unitInterval | s.val ∈ Icc (1/12 : ℝ) (11/12)}
  have ck : IsCompact K := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  let d (p : Base) := min p.2 (1-p.2)
  have cd : Continuous d := by unfold d; fun_prop
  have ne : K.Nonempty := ⟨⟨1/2,by constructor <;> norm_num⟩,by constructor <;> norm_num⟩
  obtain ⟨x,mx,least⟩ := ck.exists_isMinOn ne (cd.comp cj).continuousOn
  have gt : 1/16 < d (j x) := by
    have h := ha.2.2.2.1 x mx.1 mx.2
    exact lt_min h.1 (by change 1/16 < 1 - (a x).2.val; linarith [h.2])
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min gt (show (1:ℝ)/16 < 1/12 by norm_num))
  have low := (lt_min_iff.mp hr').1
  have high := (lt_min_iff.mp hr').2
  have closed : IsClosed (deep r) :=
    (isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const continuous_snd)
  have dis : Disjoint (deep r) (j '' K) := by
    rw [disjoint_left]
    rintro _ h ⟨t,ht,rfl⟩
    have h' := lt_min_iff.mp (lt_of_lt_of_le low (show d (j x) ≤ d (j t) from least ht))
    rcases h with h|h <;> linarith [h'.1,h'.2]
  obtain ⟨χ,hχ,hχ',_⟩ := exists_continuous_zero_one_of_isClosed closed (ck.image cj).isClosed dis
  let g (p : Base) := p.2 + χ p * (b p - p.2)
  have gd (p) (m : p ∈ deep r) : g p = p.2 := by simp [g,show χ p = 0 from hχ m]
  refine ⟨r,g,hr,high,by unfold g; fun_prop,?_,gd⟩
  intro s
  obtain ⟨z,w,hz,hw⟩ := ha.2.2.1
  rcases le_total s 0 with h|h
  · rw [arc_left hz (by linarith)]; exact gd _ (.inl (by dsimp; linarith))
  rcases le_total 1 s with k|k
  · rw [arc_right hw (by linarith)]; exact gd _ (.inr (by dsimp; linarith))
  let t : unitInterval := ⟨s,h,k⟩
  have be : b (extendedArc a s) = s := by rw [show s = t.val from rfl,arc_val]; exact congrFun hb t
  unfold g
  rw [be]
  by_cases hK : t ∈ K
  · have e : χ (extendedArc a s) = 1 := hχ' ⟨t,hK,(arc_val a t).symm⟩
    rw [e]; ring
  have h' : ¬ (1/12 ≤ s ∧ s ≤ 11/12) := hK
  rcases not_and_or.mp h' with l|l
  · rw [arc_left hz (by linarith)]; simp
  · rw [arc_right hw (by linarith)]; simp

def slide (p x y : Base) : Base :=
  (circleModel (circleModel.symm p.1 / circleModel.symm x.1 * circleModel.symm y.1),
    p.2 - x.2 + y.2)

theorem slide_ne {p x y : Base} (h : y ≠ x) : slide p x y ≠ p := by
  intro e
  have e1 := congrArg (fun q : Base => circleModel.symm q.1) e
  have e2 := congrArg Prod.snd e
  simp only [slide, Homeomorph.symm_apply_apply] at e1 e2
  apply h
  refine Prod.ext (circleModel.symm.injective ?_) (by linarith)
  apply mul_left_cancel (a := circleModel.symm p.1 / circleModel.symm x.1)
  rw [e1,div_mul_cancel]

/-- Translate a point by a short displacement of the arc, starting at its
extended parameter. Cancellation in the circle group and injectivity of
the arc prevent fixed points, with no smoothness required of the shift. -/
def shift (a : unitInterval → Band) (b : Base → ℝ) (z : Base × ℝ) : Base :=
  slide z.1 (extendedArc a (b z.1)) (extendedArc a (b z.1 + z.2))

def shiftUp (p : Base) (t : ℝ) : Base := (p.1,p.2+t)

structure Displacement (a : unitInterval → Band) where
  r : ℝ
  lo : 1/16 < r
  hi : r < 1/12
  b : Base → ℝ
  cb : Continuous b
  D : Base × ℝ → Base
  cont : Continuous D
  zero : ∀ p, D (p,0) = p
  free : ∀ p t, 0 < t → D (p,t) ≠ p
  arc : ∀ s t, D (extendedArc a s,t) = extendedArc a (s+t)
  retract : ∀ s, b (extendedArc a s) = s
  ends : ∀ p ∈ deep r, ∀ t : ℝ, |t| < 1/12-r → D (p,t) = shiftUp p t

theorem displacement (ha : Spanning (T := T) f a) : Nonempty (Displacement a) := by
  obtain ⟨r,b,lo,hi,cb,e,eb⟩ := parameter ha
  have c := arc_cont ha.1
  refine ⟨⟨r,lo,hi,b,cb,shift a b,?_,?_,?_,?_,e,?_⟩⟩
  · unfold shift slide
    have c1 := circleModel.continuous
    have c2 := circleModel.symm.continuous
    have ca := ha.1
    have cl : Continuous clamp := continuous_projIcc
    fun_prop
  · intro p
    simp [shift,slide]
  · intro p t ht
    exact slide_ne (fun h => (ne_of_gt (lt_add_of_pos_right _ ht)) (arc_injective ha h))
  · intro s t
    simp [shift,slide,e]
  · intro p m t ht
    obtain ⟨z,w,hz,hw⟩ := ha.2.2.1
    rw [shift,eb p m]
    rcases m with h|h
    · rw [arc_left hz (by linarith),arc_left hz (by linarith [(abs_lt.mp ht).2])]
      simp [slide,shiftUp]
    · rw [arc_right hw (by linarith),arc_right hw (by linarith [(abs_lt.mp ht).1])]
      simp [slide,shiftUp]

variable {S : Manifold 2 .euclidean Base}

def Regular (S : Manifold 2 .euclidean Base) (γ : ℝ → Base) : Prop :=
  Continuous γ ∧ ∀ s : ℝ, ∃ c ∈ S.smoothStructure.val, γ s ∈ c.source ∧
    ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      ContDiffOn ℝ ∞ (fun t => (c (γ t)).val) U ∧ deriv (fun t => (c (γ t)).val) s ≠ 0

theorem end_line (hf : Collared (T := T) f) (hc : HasCharts T f S)
    (p : Base) (hp : p ∈ EndSet) :
    ∃ c ∈ S.smoothStructure.val, p ∈ c.source ∧
      ∀ q t, (c (shiftUp q t)).val = (c q).val + t • two.symm (0,1) := by
  obtain ⟨c,h,m,t,e⟩ := endChart hf p hp
  refine ⟨c,hc c h,m,?_⟩
  intro q s
  rw [e,e]
  let j := cover.isLocalHomeomorph.localInverseAt t
  change two.symm (j q.1,q.2+s) = two.symm (j q.1,q.2) + s • two.symm (0,1)
  rw [← map_smul,← map_add]
  simp

theorem regularArc (hf : Collared (T := T) f) (ha : Spanning (T := T) f a)
    (hc : HasCharts T f S) : Regular S (extendedArc a) := by
  refine ⟨arc_cont ha.1,?_⟩
  intro s
  by_cases hi : s ∈ Ioo (0 : ℝ) 1
  · let t : unitInterval := ⟨s, Ioo_subset_Icc_self hi⟩
    obtain ⟨e,he,me,G,U,u,m,D,r,nz⟩ := ha.2.2.2.2 t hi.1 hi.2
    have k : strip (extendedArc a s) = a t := by rw [show s = t.val from rfl,arc_val,strip_include]
    obtain ⟨c,h,m',eq⟩ := middleChart hf _ (arc_height ha hi) he (by rw [k]; exact me)
    have ct : Tendsto clamp (𝓝 s) (𝓝 t) := by
      have hl : clamp s = t := projIcc_of_mem _ t.property
      rw [← hl]
      exact continuous_projIcc.tendsto _
    have E : (fun w => (c (extendedArc a w)).val) =ᶠ[𝓝 s] G := by
      filter_upwards [ct.eventually r,isOpen_Ioo.eventually_mem hi] with w hw mw
      have e' : (clamp w).val = w := congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self mw))
      rw [eq,← e',arc_val,strip_include]
      exact hw.symm
    obtain ⟨V,v,l,sub⟩ := mem_nhds_iff.mp E
    exact ⟨c,hc c h,m',V ∩ U,l.inter u,⟨sub,m⟩,
      (D.mono inter_subset_right).congr (fun y hy => v hy.1),by rw [E.deriv_eq]; exact nz⟩
  have E : extendedArc a s ∈ EndSet ∧
      extendedArc a =ᶠ[𝓝 s] fun w => shiftUp (extendedArc a s) (w-s) := by
    obtain ⟨z,w,hz,hw⟩ := ha.2.2.1
    rcases not_and_or.mp (show ¬ (0 < s ∧ s < 1) from hi) with l|l
    · rw [arc_left hz (by linarith)]
      refine ⟨.inl (by dsimp; linarith),?_⟩
      filter_upwards [gt_mem_nhds (show s < 1/12 by linarith)] with y hy
      rw [arc_left hz (le_of_lt hy)]
      simp [shiftUp]
    · rw [arc_right hw (by linarith)]
      refine ⟨.inr (by dsimp; linarith),?_⟩
      filter_upwards [lt_mem_nhds (show 11/12 < s by linarith)] with y hy
      rw [arc_right hw (le_of_lt hy)]
      simp [shiftUp]
  obtain ⟨c,h,m,eq⟩ := end_line hf hc _ E.1
  let v := two.symm (0,1)
  have F : (fun y => (c (extendedArc a y)).val) =ᶠ[𝓝 s]
      fun y => (c (extendedArc a s)).val + (y-s) • v := by
    filter_upwards [E.2] with y hy
    rw [hy,eq]
  obtain ⟨V,sub,o,l⟩ := mem_nhds_iff.mp F
  refine ⟨c,h,m,V,o,l,(contDiffOn_const.add
    ((contDiffOn_id.sub contDiffOn_const).smul contDiffOn_const)).congr (fun y hy => sub hy),?_⟩
  rw [F.deriv_eq,(((hasDerivAt_id' s).sub_const s).smul_const v |>.const_add _).deriv,one_smul]
  exact (map_ne_zero_iff _ two.symm.injective).mpr (by simp)

open SmoothManifolds.TangentBundleData SmoothManifolds.TangentData
  SmoothManifolds.VectorFieldData SmoothManifolds.IntegralCurveData
  SmoothManifolds.MapData SmoothManifolds.TangentBundle
  SmoothManifolds.VectorFields

variable {B : TangentBundleStructure S}

/-- A secant in an immersion chart is relatively close to its linearization,
even when the base point moves. -/
theorem smallError {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Coord} {x : E} {U : Set E}
    (u : IsOpen U) (m : x ∈ U) (d : ContDiffOn ℝ ∞ F U)
    (i : Function.Injective (fderiv ℝ F x)) :
    ∀ᶠ z : E × E in 𝓝 (x,x), F z.1 ≠ F z.2 →
      ‖F z.1 - F z.2 - fderiv ℝ F z.2 (z.1-z.2)‖ < ‖F z.1 - F z.2‖ := by
  have h := (d.contDiffAt (u.mem_nhds m)).hasStrictFDerivAt (by simp)
  have hi : IsInducing (fderiv ℝ F x) :=
    (LinearMap.isClosedEmbedding_of_injective (f := (fderiv ℝ F x).toLinearMap)
      (LinearMap.ker_eq_bot.mpr i)).isInducing
  have b := (h.isTheta_sub hi).symm.isBigO
  have a := (hasStrictFDerivAt_iff_isLittleO.mp h).trans_isBigO b
  have c := (d.continuousOn_fderiv_of_isOpen u (by simp)).continuousAt (u.mem_nhds m)
  have c' : ContinuousAt (fun z : E × E => fderiv ℝ F x - fderiv ℝ F z.2) (x,x) :=
    continuousAt_const.sub (c.comp continuousAt_snd)
  have e : Asymptotics.IsLittleO (𝓝 (x,x))
      (fun z : E × E => (fderiv ℝ F x - fderiv ℝ F z.2) (z.1-z.2)) (fun z => z.1-z.2) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    filter_upwards [c'.norm.eventually (gt_mem_nhds (show ‖fderiv ℝ F x - fderiv ℝ F x‖ < ε
      by simpa))] with z hz
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (le_of_lt hz) (norm_nonneg _))
  filter_upwards [(a.add (e.trans_isBigO b)).def (show (0:ℝ) < 1/2 by norm_num)] with z hz hn
  simp only [sub_apply, sub_add_sub_cancel] at hz
  exact hz.trans_lt (by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hn)])

abbrev Frame (S : Manifold 2 .euclidean Base) := {c : Chart // c ∈ S.smoothStructure.val}
def coord (c : Frame S) (p : Base) : Coord := (c.val p).val
def fiber (B : TangentBundleStructure S) (c : Frame S) (p : Base) (h : p ∈ c.val.source) :=
  B.fiberCoordinates.equiv c.val c.property p h

theorem coordCont {c : Frame S} {p : Base} (m : p ∈ c.val.source) :
    ContinuousAt (coord c) p :=
  continuous_subtype_val.continuousAt.comp (c.val.continuousAt m)

theorem coordInj (c : Frame S) : InjOn (coord c) c.val.source :=
  fun _ hx _ hy h => c.val.injOn hx hy (Subtype.ext h)

theorem transition (B : TangentBundleStructure S) (c d : Frame S) (p : Base)
    (m : p ∈ c.val.source) (n : p ∈ d.val.source) :
    ∃ (U : Set Coord) (F : Coord → Coord), IsOpen U ∧ coord c p ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      (F ∘ coord c =ᶠ[𝓝 p] coord d) ∧
      (∀ᶠ q in 𝓝 p, ∀ (mc : q ∈ c.val.source) (md : q ∈ d.val.source) v,
        fderiv ℝ F (coord c q) (fiber B c q mc v) = fiber B d q md v) := by
  obtain ⟨U,u,l,F,D,e⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 c.val c.property d.val d.property) m n
  refine ⟨U,F,u,l,D,e,?_⟩
  filter_upwards [(coordCont (c := c) m).eventually (u.eventually_mem l),
    e.eventuallyEq_nhds] with q hq eq mc md v
  exact (transition_jacobian S B.fiberCoordinates c.val d.val c.property d.property q mc md
    U F u hq D eq v).symm

theorem change_injective {c d : Frame S} {p : Base} (mc : p ∈ c.val.source)
    (md : p ∈ d.val.source) {A : Coord →L[ℝ] Coord}
    (jac : ∀ v, A (fiber B c p mc v) = fiber B d p md v) : Function.Injective A := by
  intro x y h
  obtain ⟨u,rfl⟩ := (fiber B c p mc).surjective x
  obtain ⟨v,rfl⟩ := (fiber B c p mc).surjective y
  rw [jac,jac] at h
  rw [(fiber B d p md).injective h]

theorem regularIn (B : TangentBundleStructure S) {γ : ℝ → Base}
    (reg : Regular S γ) (d : Frame S) (s : ℝ) (m : γ s ∈ d.val.source) :
    ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ ContDiffOn ℝ ∞ (coord d ∘ γ) U ∧
      deriv (coord d ∘ γ) s ≠ 0 := by
  obtain ⟨c,hc,mc,W,w,l,C,nz⟩ := reg.2 s
  let e : Frame S := ⟨c,hc⟩
  let g := coord e ∘ γ
  have cg : ContDiffOn ℝ ∞ g W := C
  obtain ⟨U,F,u,k,D,E,j⟩ := transition B e d _ mc m
  have eq : F ∘ g =ᶠ[𝓝 s] coord d ∘ γ := E.comp_tendsto (reg.1.tendsto _)
  obtain ⟨V,sub,v,t⟩ := mem_nhds_iff.mp eq
  have dc := cg.contDiffAt (w.mem_nhds l)
  refine ⟨(W ∩ g ⁻¹' U) ∩ V,(cg.continuousOn.isOpen_inter_preimage w u).inter v,
    ⟨⟨l,k⟩,t⟩,((D.comp (cg.mono inter_subset_left)
      (show MapsTo g (W ∩ g ⁻¹' U) U from fun _ h => h.2)).mono inter_subset_left).congr
      (fun y hy => (sub hy.2).symm),?_⟩
  have hd := ((D.contDiffAt (u.mem_nhds k)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasDerivAt (F ∘ g) (fderiv ℝ F (g s) (deriv g s)) s :=
    hd.comp_hasDerivAt s (dc.differentiableAt (by simp)).hasDerivAt
  rw [← eq.deriv_eq,hd'.deriv]
  exact (map_ne_zero_iff _ (change_injective (B := B) (c := e) (d := d) mc m
    (j.self_of_nhds mc m))).mpr nz

def Tracks (B : TangentBundleStructure S) (p : Base) (v : TangentSpace S p)
    (γ : ℝ → Base) : Prop :=
  ∀ (d : Frame S) (h : p ∈ d.val.source),
    ContDiffAt ℝ ∞ (coord d ∘ γ) 0 ∧
    HasDerivAt (coord d ∘ γ) (fiber B d p h v) 0

theorem tracks_of_one {p : Base} {v : TangentSpace S p} {γ : ℝ → Base}
    (cγ : Continuous γ) (z : γ 0 = p) (e : Frame S) (m : p ∈ e.val.source)
    (D : ContDiffAt ℝ ∞ (coord e ∘ γ) 0)
    (h : HasDerivAt (coord e ∘ γ) (fiber B e p m v) 0) : Tracks B p v γ := by
  intro d n
  obtain ⟨U,F,u,k,dF,E,j⟩ := transition B e d p m n
  have ct : Tendsto γ (𝓝 0) (𝓝 p) := z ▸ cγ.tendsto 0
  have eq : F ∘ (coord e ∘ γ) =ᶠ[𝓝 0] coord d ∘ γ := E.comp_tendsto ct
  have df := dF.contDiffAt (u.mem_nhds (show (coord e ∘ γ) 0 ∈ U by simpa [z]))
  refine ⟨(df.comp 0 D).congr_of_eventuallyEq eq.symm,?_⟩
  have hd := ((df.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h)
  rw [show (coord e ∘ γ) 0 = coord e p by simp [z],j.self_of_nhds m n] at hd
  exact hd.congr_of_eventuallyEq eq.symm

theorem secants (B : TangentBundleStructure S) (e d : Frame S)
    {p : Base} (m : p ∈ e.val.source) (n : p ∈ d.val.source) :
    ∀ᶠ z : Base × Base in 𝓝 (p,p), ∀ (me : z.2 ∈ e.val.source) (md : z.2 ∈ d.val.source),
      z.1 ≠ z.2 → ∀ v, fiber B e z.2 me v = coord e z.1 - coord e z.2 →
      ‖coord d z.1 - coord d z.2 - fiber B d z.2 md v‖ < ‖coord d z.1 - coord d z.2‖ := by
  obtain ⟨U,F,u,k,D,E,j⟩ := transition B e d p m n
  have i := change_injective (B := B) (c := e) (d := d) m n (j.self_of_nhds m n)
  have tc := (coordCont (c := e) m).tendsto
  have t : Tendsto (fun z : Base × Base => (coord e z.1,coord e z.2)) (𝓝 (p,p))
      (𝓝 (coord e p,coord e p)) :=
    (tc.comp (continuous_fst.tendsto _)).prodMk_nhds (tc.comp (continuous_snd.tendsto _))
  filter_upwards [t.eventually (smallError u k D i),
    (continuous_fst.tendsto (p,p)).eventually E,
    (continuous_snd.tendsto (p,p)).eventually E,
    (continuous_fst.tendsto (p,p)).eventually (d.val.open_source.eventually_mem n),
    (continuous_snd.tendsto (p,p)).eventually j] with z h h1 h2 l jac me md ne v eq
  simp only [Function.comp_apply] at h1 h2
  rw [← jac me md,eq,← h1,← h2]
  exact h (by simp only [h1,h2]; exact fun he => ne (coordInj d l md he))

/-- Extend the velocity using one coordinate as local parameter. -/
theorem extendSpeed {g : ℝ → Coord} {U : Set ℝ} {s : ℝ} (u : IsOpen U)
    (m : s ∈ U) (d : ContDiffOn ℝ ∞ g U) (nz : deriv g s ≠ 0) :
    ∃ (W : Coord → Coord) (V : Set Coord), IsOpen V ∧ g s ∈ V ∧ ContDiffOn ℝ ∞ W V ∧
      ∀ᶠ t in 𝓝 s, W (g t) = deriv g t := by
  obtain ⟨i,hi⟩ : ∃ i, deriv g s i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  let l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
  let f := l ∘ g
  have df : ContDiffOn ℝ ∞ f U := l.contDiff.comp_contDiffOn d
  have h : HasDerivAt f (deriv g s i) s :=
    l.hasFDerivAt.comp_hasDerivAt s ((d.contDiffAt (u.mem_nhds m)).differentiableAt
      (by simp)).hasDerivAt
  have h0 := h.hasFDerivAt_equiv hi
  have c := df.contDiffAt (u.mem_nhds m)
  let e := c.toOpenPartialHomeomorph f h0 (by simp)
  have es : s ∈ e.source := c.mem_toOpenPartialHomeomorph_source h0 (by simp)
  let A := U ∩ deriv f ⁻¹' ({0}ᶜ : Set ℝ)
  have o : IsOpen A := (df.continuousOn_deriv_of_isOpen u (by simp)).isOpen_inter_preimage
    u isClosed_singleton.isOpen_compl
  have ma : s ∈ A := ⟨m,show deriv f s ≠ 0 by rw [h.deriv]; exact hi⟩
  let J := e.target ∩ e.symm ⁻¹' A
  have j : IsOpen J := e.continuousOn_invFun.isOpen_inter_preimage e.open_target o
  have dj : ContDiffOn ℝ ∞ e.symm J := by
    intro y hy
    have k : e.symm y ∈ A := hy.2
    have h' := df.contDiffAt (u.mem_nhds k.1)
    exact (e.contDiffAt_symm_deriv (show deriv f (e.symm y) ≠ 0 from k.2)
      hy.1 (h'.differentiableAt (by simp)).hasDerivAt h').contDiffWithinAt
  refine ⟨deriv g ∘ e.symm ∘ l,l ⁻¹' J,j.preimage l.continuous,
    ⟨e.map_source es,?_⟩,((d.deriv_of_isOpen u (by simp)).comp dj
      (fun y hy => (show e.symm y ∈ A from hy.2).1)).comp l.contDiff.contDiffOn
        (fun _ h => h),?_⟩
  · change e.symm (e s) ∈ A
    rwa [e.left_inv es]
  filter_upwards [e.open_source.eventually_mem es] with t ht
  exact congrArg (deriv g) (e.left_inv ht)

def FieldAt (B : TangentBundleStructure S) (Y : Section S) (p : Base) : Prop :=
  letI := B.topology
  ManifoldSmoothAt S.smoothStructure.val B.manifold.smoothStructure.val (fun q => ⟨q,Y q⟩) p

theorem localField (B : TangentBundleStructure S) (e : Frame S) (p : Base)
    (m : p ∈ e.val.source) {W : Coord → Coord} {U : Set Coord} (u : IsOpen U)
    (k : coord e p ∈ U) (D : ContDiffOn ℝ ∞ W U) :
    ∃ Y : Section S, ∀ᶠ q in 𝓝 p, FieldAt B Y q ∧
      ∀ h : q ∈ e.val.source, fiber B e q h (Y q) = W (coord e q) := by
  classical
  let Y : Section S := fun q => if h : q ∈ e.val.source then
    (fiber B e q h).symm (W (coord e q)) else 0
  have ye (q : Base) (h : q ∈ e.val.source) : fiber B e q h (Y q) = W (coord e q) := by
    simp [Y,h]
  refine ⟨Y,?_⟩
  filter_upwards [e.val.open_source.eventually_mem m,
    (coordCont (c := e) m).eventually (u.eventually_mem k)] with q hq l
  refine ⟨?_,ye q⟩
  exact section_smoothAt_of_coordinates S B Y q e.val e.property hq e.val.source
    e.val.open_source hq subset_rfl (W ∘ coord e)
    (euclidean_smoothAt_of_chart S _ q e.val e.property hq ⟨U,u,l,W,D,.rfl⟩)
    (fun y hy => (ye y hy).symm)

theorem localValue (B : TangentBundleStructure S) (p : Base) (v : TangentSpace S p) :
    ∃ Y : Section S, Y p = v ∧ ∀ᶠ q in 𝓝 p, FieldAt B Y q := by
  obtain ⟨c,h,m⟩ := S.smoothStructure.property.1.1 p
  let e : Frame S := ⟨c,h⟩
  obtain ⟨Y,l⟩ := localField B e p m (W := fun _ => fiber B e p m v)
    isOpen_univ (mem_univ _) contDiffOn_const
  exact ⟨Y,(fiber B e p m).injective (l.self_of_nhds.2 m),l.mono fun _ h => h.1⟩

namespace Displacement
variable (P : Displacement a)

def cut := (P.r + 1/16)/2

def fixed := deep P.cut ∪ range (extendedArc a)

theorem closedDeep : IsClosed (deep P.cut) :=
  (isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const continuous_snd)

theorem closedFixed (ca : Continuous a) : IsClosed P.fixed := by
  have eq : range (extendedArc a) = {p | extendedArc a (P.b p) = p} := by
    ext p
    constructor
    · rintro ⟨t,rfl⟩
      simp [P.retract]
    · exact fun h => ⟨_,h⟩
  unfold fixed
  rw [eq]
  exact P.closedDeep.union (isClosed_eq ((arc_cont ca).comp P.cb) continuous_id)

theorem nearDeep {p : Base} (m : p ∈ deep P.cut) :
    p ∈ EndSet ∧ ∀ᶠ q in 𝓝 p, q ∈ deep P.r := by
  have l : P.cut < P.r := by unfold cut; linarith [P.lo]
  rcases m with h|h
  · exact ⟨.inl (by linarith [P.hi]),(continuous_snd.continuousAt.eventually
      (gt_mem_nhds (h.trans_lt l))).mono fun _ e => .inl (le_of_lt e)⟩
  · exact ⟨.inr (by linarith [P.hi]),(continuous_snd.continuousAt.eventually
      (lt_mem_nhds (show 1-P.r < p.2 by linarith))).mono fun _ e => .inr (le_of_lt e)⟩

def path (p : Base) (t : ℝ) := P.D (p,t)

theorem pathCont (p : Base) : Continuous (P.path p) :=
  P.cont.comp (continuous_const.prodMk continuous_id)

theorem vertical {p : Base} (m : p ∈ deep P.r) :
    P.path p =ᶠ[𝓝 0] shiftUp p := by
  filter_upwards [Ioo_mem_nhds (show -(1/12-P.r) < 0 by linarith [P.hi])
    (show 0 < 1/12-P.r by linarith [P.hi])] with t ht
  exact P.ends p m t (abs_lt.mpr ht)

def Matches (B : TangentBundleStructure S) (p : Base) (v : TangentSpace S p) :=
  p ∈ P.fixed → Tracks B p v (P.path p)

theorem localMatch (B : TangentBundleStructure S)
    (hf : Collared (T := T) f) (ha : Spanning (T := T) f a) (hc : HasCharts T f S)
    (p : Base) (m : p ∈ P.fixed) :
    ∃ Y : Section S, ∀ᶠ q in 𝓝 p, FieldAt B Y q ∧ P.Matches B q (Y q) := by
  by_cases md : p ∈ deep P.cut
  · obtain ⟨l,n⟩ := P.nearDeep md
    obtain ⟨c,h,mc,eq⟩ := end_line hf hc p l
    let e : Frame S := ⟨c,h⟩
    let v := two.symm (0,1)
    obtain ⟨Y,hY⟩ := localField B e p mc (W := fun _ => v)
      isOpen_univ (mem_univ _) contDiffOn_const
    refine ⟨Y,?_⟩
    filter_upwards [hY,n,c.open_source.eventually_mem mc] with q hq nq mq
    refine ⟨hq.1,fun _ => tracks_of_one (P.pathCont q) (P.zero q) e mq ?_ ?_⟩
    · have E : (coord e ∘ P.path q) =ᶠ[𝓝 0] fun t => coord e q + t • v := by
        filter_upwards [P.vertical nq] with t ht
        rw [Function.comp_apply,ht]
        exact eq q t
      exact (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).congr_of_eventuallyEq E
    · rw [hq.2 mq]
      have d := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (coord e q)
      rw [one_smul] at d
      apply d.congr_of_eventuallyEq
      filter_upwards [P.vertical nq] with t ht
      rw [Function.comp_apply,ht]
      exact eq q t
  obtain ⟨s,rfl⟩ := m.resolve_left md
  let γ := extendedArc a
  obtain ⟨c,h,l⟩ := S.smoothStructure.property.1.1 (γ s)
  let e : Frame S := ⟨c,h⟩
  obtain ⟨U,u,mU,D,nz⟩ := regularIn B (regularArc hf ha hc) e s l
  obtain ⟨W,V,o,mV,dW,eq⟩ := extendSpeed u mU D nz
  obtain ⟨Y,hY⟩ := localField B e _ l o mV dW
  have tend : Tendsto P.b (𝓝 (γ s)) (𝓝 s) := by
    simpa [γ,P.retract] using P.cb.tendsto (γ s)
  refine ⟨Y,?_⟩
  filter_upwards [hY,c.open_source.eventually_mem l,
    P.closedDeep.isOpen_compl.eventually_mem md,
    tend.eventually (eq.and (u.eventually_mem mU))] with q hq mq out ht
  refine ⟨hq.1,?_⟩
  intro mq'
  obtain ⟨t,rfl⟩ := mq'.resolve_left out
  rw [P.retract] at ht
  let g := coord e ∘ γ
  have E : coord e ∘ P.path (γ t) = g ∘ (fun z => t+z) := by
    funext z
    exact congrArg (coord e) (P.arc t z)
  have d : ContDiffAt ℝ ∞ g t := D.contDiffAt (u.mem_nhds ht.2)
  apply tracks_of_one (P.pathCont _) (P.zero _) e mq
  · rw [E]
    exact (show ContDiffAt ℝ ∞ g (t+0) by simpa).comp 0 (contDiffAt_const.add contDiffAt_id)
  · rw [hq.2 mq,E,show W (coord e (γ t)) = deriv g t from ht.1]
    exact HasDerivAt.comp_const_add t 0 (by simpa using (d.differentiableAt (by simp)).hasDerivAt)

end Displacement

def core : Set Base := (univ : Set (Sphere 2)) ×ˢ Icc (0 : ℝ) 1

theorem core_compact : IsCompact core :=
  (show IsCompact (univ : Set (Sphere 2)) from by
    rw [← circleModel.surjective.range_eq]
    exact isCompact_range circleModel.continuous).prod isCompact_Icc

structure Patch (S : Manifold 2 .euclidean Base) where
  frame : Frame S
  K : Set Base
  closed : IsClosed K
  sub : K ⊆ frame.val.source
  band : K ⊆ core

theorem patches (S : Manifold 2 .euclidean Base) :
    ∃ I : Finset (Patch S), ∀ p ∈ core, ∃ i ∈ I, p ∈ i.K := by
  classical
  have aux (p : Base) : ∃ c : Frame S, p ∈ c.val.source := by
    obtain ⟨e,h,m⟩ := S.smoothStructure.property.1.1 p
    exact ⟨⟨e,h⟩,m⟩
  choose e he using aux
  choose r hr sub using fun p => Metric.nhds_basis_closedBall.mem_iff.mp
    ((e p).val.open_source.mem_nhds (he p))
  let j (p : Base) : Patch S :=
    ⟨e p,Metric.closedBall p (r p) ∩ core,Metric.isClosed_closedBall.inter core_compact.isClosed,
      inter_subset_left.trans (sub p),inter_subset_right⟩
  obtain ⟨I,hI⟩ := core_compact.elim_finite_subcover (fun p => Metric.ball p (r p))
    (fun _ => Metric.isOpen_ball) (fun p _ => mem_iUnion.mpr ⟨p,Metric.mem_ball_self (hr p)⟩)
  refine ⟨I.image j,fun p hp => ?_⟩
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hI hp)
  exact ⟨j x,Finset.mem_image_of_mem j hx,Metric.ball_subset_closedBall h,hp⟩

namespace Displacement
variable (P : Displacement a)

def delta (d : Frame S) (p : Base) (t : ℝ) := coord d (P.D (p,t)) - coord d p

/-- The admissible velocities form an open ball in chart coordinates after
scaling by the time step. Its radius excludes zero. Enforce this on a
closed subset of each chart to preserve the strict inequalities locally. -/
def Close (B : TangentBundleStructure S) (i : Patch S) (p : Base) (t : ℝ)
    (v : TangentSpace S p) :=
  ∀ h : p ∈ i.K, ‖P.delta i.frame p t - t • fiber B i.frame p (i.sub h) v‖ <
    ‖P.delta i.frame p t‖

theorem position {p : Base} :
    Tendsto (fun z : Base × ℝ => (P.D z,z.1)) (𝓝 (p,0)) (𝓝 (p,p)) := by
  simpa [P.zero] using (P.cont.prodMk continuous_fst).tendsto (p,0)

theorem freeClose (B : TangentBundleStructure S) (e : Frame S) (i : Patch S)
    {p : Base} (m : p ∈ e.val.source) :
    ∀ᶠ z : Base × ℝ in 𝓝 (p,0), 0 < z.2 → ∀ (me : z.1 ∈ e.val.source) v,
      z.2 • fiber B e z.1 me v = P.delta e z.1 z.2 →
      P.Close B i z.1 z.2 v := by
  by_cases n : p ∈ i.K
  · filter_upwards [P.position.eventually (secants B e i.frame m (i.sub n))]
      with z h pos me v eq hi
    have hv := h me (i.sub hi) (P.free z.1 z.2 pos) (z.2 • v)
      (by rw [map_smul]; exact eq)
    rw [map_smul] at hv
    exact hv
  · filter_upwards [(continuous_fst.tendsto (p,(0:ℝ))).eventually
      (i.closed.isOpen_compl.eventually_mem n)] with z hz _ _ _ _ hi
    exact False.elim (hz hi)

theorem fixedClose (B : TangentBundleStructure S)
    (hf : Collared (T := T) f) (ha : Spanning (T := T) f a) (hc : HasCharts T f S)
    (i : Patch S) (p : Base) :
    ∀ᶠ z : Base × ℝ in 𝓝 (p,0), 0 < z.2 → ∀ v, Tracks B z.1 v (P.path z.1) →
      z.1 ∈ P.fixed → P.Close B i z.1 z.2 v := by
  by_cases md : p ∈ deep P.cut
  · obtain ⟨l,n⟩ := P.nearDeep md
    obtain ⟨c,h,mc,eq⟩ := end_line hf hc p l
    let e : Frame S := ⟨c,h⟩
    have small : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1/12-P.r :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by rw [abs_zero]; linarith [P.hi]))
    filter_upwards [P.freeClose B e i mc,
      (continuous_snd.tendsto (p,(0:ℝ))).eventually small,
      (continuous_fst.tendsto (p,(0:ℝ))).eventually (n.and (c.open_source.eventually_mem mc))]
      with z hz ht hn pos v hv _
    apply hz pos hn.2 v
    have E : (coord e ∘ P.path z.1) =ᶠ[𝓝 0]
        fun t : ℝ => coord e z.1 + t • two.symm (0,1) := by
      filter_upwards [P.vertical hn.1] with t h
      rw [Function.comp_apply,h]
      exact eq _ _
    have d := ((hasDerivAt_id' (0 : ℝ)).smul_const (two.symm (0,1))).const_add (coord e z.1)
    have k := ((hv e hn.2).2.congr_of_eventuallyEq E.symm).unique d
    rw [one_smul] at k
    rw [k,delta,P.ends _ hn.1 _ ht]
    exact (add_sub_cancel_left (coord e z.1) _).symm.trans
      (congrArg (· - coord e z.1) (eq z.1 z.2).symm)
  by_cases m : p ∈ P.fixed
  case neg =>
    filter_upwards [(continuous_fst.tendsto (p,(0:ℝ))).eventually
      ((P.closedFixed ha.1).isOpen_compl.eventually_mem m)] with z hz _ _ _ h
    exact False.elim (hz h)
  by_cases n : p ∈ i.K
  case neg =>
    filter_upwards [(continuous_fst.tendsto (p,(0:ℝ))).eventually
      (i.closed.isOpen_compl.eventually_mem n)] with z hz _ _ _ _ h
    exact False.elim (hz h)
  obtain ⟨s,rfl⟩ := m.resolve_left md
  let γ := extendedArc a
  let g := coord i.frame ∘ γ
  obtain ⟨U,u,l,D,nz⟩ := regularIn B (regularArc hf ha hc) i.frame s (i.sub n)
  have inj : Function.Injective (fderiv ℝ g s) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    have e : r • deriv g s = 0 := by
      rw [deriv,← map_smul,smul_eq_mul,mul_one]
      exact hr
    exact (smul_eq_zero.mp e).resolve_right nz
  have cb : Tendsto (fun z : Base × ℝ => (P.b z.1 + z.2,P.b z.1))
      (𝓝 (γ s,0)) (𝓝 (s,s)) := by
    simpa [γ,P.retract] using (((P.cb.comp continuous_fst).add continuous_snd).prodMk
      (P.cb.comp continuous_fst)).tendsto (γ s,(0:ℝ))
  have cD : Tendsto P.D (𝓝 (γ s,0)) (𝓝 (γ s)) := by simpa [P.zero] using P.cont.tendsto (γ s,0)
  filter_upwards [cb.eventually (smallError u l D inj),
    (continuous_fst.tendsto (γ s,(0:ℝ))).eventually (P.closedDeep.isOpen_compl.eventually_mem md),
    cD.eventually (i.frame.val.open_source.eventually_mem (i.sub n))]
    with z hz out lz pos v hv hm hi
  rcases z with ⟨q,t⟩
  obtain ⟨r,rfl⟩ := hm.resolve_left out
  simp only [P.retract] at hz
  have hne : g (r+t) ≠ g r := by
    rw [P.arc] at lz
    exact fun h => P.free _ _ pos ((P.arc r t).trans (coordInj i.frame lz (i.sub hi) h))
  have a' := hz hne
  have E : coord i.frame ∘ P.path (γ r) = (fun w => g (r+w)) :=
    funext fun w => congrArg (coord i.frame) (P.arc r w)
  have k : fiber B i.frame (γ r) (i.sub hi) v = deriv g r := by
    have d := (hv i.frame (i.sub hi)).2.deriv
    rw [E,deriv_comp_const_add,add_zero] at d
    exact d.symm
  unfold delta
  rw [P.arc,k]
  simpa only [add_sub_cancel_left,deriv,← map_smul,smul_eq_mul,mul_one] using! a'

def Feasible (B : TangentBundleStructure S) (I : Finset (Patch S)) (z : Base × ℝ) : Prop :=
  (∀ i ∈ I, z.1 ∈ i.K → P.D z ∈ i.frame.val.source) ∧
  ∃ Y : Section S, (∀ᶠ y in 𝓝 z.1, FieldAt B Y y ∧ P.Matches B y (Y y)) ∧
    ∀ i ∈ I, P.Close B i z.1 z.2 (Y z.1)

/-- Off the prescribed set, use a secant in a single chart as a trial velocity.
On the prescribed set, use the actual velocity. The relative error estimates
work simultaneously in the finitely many charts meeting the point. -/
theorem nearFeasible (B : TangentBundleStructure S)
    (hf : Collared (T := T) f) (ha : Spanning (T := T) f a) (hc : HasCharts T f S)
    (I : Finset (Patch S)) (p : Base) :
    ∀ᶠ z : Base × ℝ in 𝓝 (p,0), 0 < z.2 → P.Feasible B I z := by
  obtain ⟨c,h,m⟩ := S.smoothStructure.property.1.1 p
  let e : Frame S := ⟨c,h⟩
  have src : ∀ᶠ z : Base × ℝ in 𝓝 (p,0), ∀ i ∈ I, z.1 ∈ i.K → P.D z ∈ i.frame.val.source := by
    apply (eventually_all_finset I).mpr
    intro i _
    by_cases k : p ∈ i.K
    · have t : Tendsto P.D (𝓝 (p,0)) (𝓝 p) := by simpa [P.zero] using P.cont.tendsto (p,0)
      exact (t.eventually (i.frame.val.open_source.eventually_mem (i.sub k))).mono fun _ hy _ => hy
    · exact ((continuous_fst.tendsto (p,(0:ℝ))).eventually
        (i.closed.isOpen_compl.eventually_mem k)).mono fun _ hy h' => False.elim (hy h')
  filter_upwards [src,(continuous_fst.tendsto (p,(0:ℝ))).eventually (c.open_source.eventually_mem m),
    (eventually_all_finset I).mpr (fun i _ => P.freeClose B e i m),
    (eventually_all_finset I).mpr (fun i _ => P.fixedClose B hf ha hc i p)]
      with z hz me free fixed' pos
  refine ⟨hz,?_⟩
  by_cases k : z.1 ∈ P.fixed
  · obtain ⟨Y,hY⟩ := P.localMatch B hf ha hc z.1 k
    exact ⟨Y,hY,fun i hi => fixed' i hi pos _ (hY.self_of_nhds.2 k) k⟩
  let v := (fiber B e z.1 me).symm (z.2⁻¹ • P.delta e z.1 z.2)
  obtain ⟨Y,eq,sm⟩ := localValue B z.1 v
  refine ⟨Y,?_,fun i hi => free i hi pos me _ ?_⟩
  · filter_upwards [sm,(P.closedFixed ha.1).isOpen_compl.eventually_mem k] with q hq out
    exact ⟨hq,fun m => False.elim (out m)⟩
  · rw [eq,show fiber B e z.1 me v = _ from (fiber B e z.1 me).apply_symm_apply _,
      smul_inv_smul₀ pos.ne']

theorem uniformTime (B : TangentBundleStructure S)
    (hf : Collared (T := T) f) (ha : Spanning (T := T) f a) (hc : HasCharts T f S)
    (I : Finset (Patch S)) : ∃ t : ℝ, 0 < t ∧ ∀ p, P.Feasible B I (p,t) := by
  let U := {z : Base × ℝ | 0 < z.2 → P.Feasible B I z}
  have sub : core ×ˢ {(0:ℝ)} ⊆ interior U := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (P.nearFeasible B hf ha hc I p)
  obtain ⟨V,W,_,w,v,l,h⟩ := generalized_tube_lemma core_compact isCompact_singleton
    isOpen_interior sub
  obtain ⟨t,ht,m⟩ := (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (w.mem_nhds (l (mem_singleton 0))) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ W)).exists
  refine ⟨t,ht,fun p => ?_⟩
  by_cases hp : p ∈ core
  · exact (show (p,t) ∈ U from interior_subset (h ⟨v hp,m⟩)) ht
  have k : p ∈ P.fixed := by
    left
    have a : 0 < P.cut := by unfold cut; linarith [P.lo]
    by_contra! out
    exact hp ⟨mem_univ _,le_trans a.le (le_of_not_ge (fun e => out (.inl e))),
      le_trans (le_of_not_ge (fun e => out (.inr e))) (by linarith)⟩
  obtain ⟨Y,hY⟩ := P.localMatch B hf ha hc p k
  exact ⟨fun i _ hi => False.elim (hp (i.band hi)),Y,hY,fun i _ hi => False.elim (hp (i.band hi))⟩


def Accept (B : TangentBundleStructure S) (I : Finset (Patch S)) (t : ℝ)
    (p : Base) (v : TangentSpace S p) :=
  P.Matches B p v ∧ ∀ i ∈ I, P.Close B i p t v

set_option maxHeartbeats 600000 in
theorem localAccept (B : TangentBundleStructure S) (I : Finset (Patch S)) (t : ℝ)
    (p : Base) (h : P.Feasible B I (p,t)) :
    ∃ Y : Section S, ∀ᶠ y in 𝓝 p, FieldAt B Y y ∧ P.Accept B I t y (Y y) := by
  obtain ⟨src,Y,hy,k⟩ := h
  refine ⟨Y,?_⟩
  have a : ∀ᶠ y in 𝓝 p, ∀ i ∈ I, P.Close B i y t (Y y) := by
    apply (eventually_all_finset I).mpr
    intro i hi
    by_cases m : p ∈ i.K
    case neg =>
      filter_upwards [i.closed.isOpen_compl.eventually_mem m] with y my h
      exact False.elim (my h)
    let := B.topology
    let d := i.frame
    let w (y : Base) := chartFiber B d.val d.property ⟨y,Y y⟩
    have cw : ContinuousAt w p := (chartFiber_smoothAt S B S
      (fun y => ⟨y,Y y⟩) p d.val d.property (i.sub m) hy.self_of_nhds.1).1
    have deltaCont : ContinuousAt (fun y => P.delta d y t) p :=
      ((coordCont (c := d) (src i hi m)).tendsto.comp
        (P.cont.comp (continuous_id.prodMk (continuous_const (y := t)))).continuousAt.tendsto).sub
        (coordCont (c := d) (i.sub m))
    have lt : ‖P.delta d p t - t • w p‖ < ‖P.delta d p t‖ := by
      unfold w
      rw [chartFiber_eq S B d.val d.property _ (i.sub m)]
      exact k i hi m
    filter_upwards [((deltaCont.sub ((continuousAt_const (y := t)).smul cw)).norm.eventually_lt
      deltaCont.norm lt)] with q hq l
    change ‖P.delta d q t - t • w q‖ < ‖P.delta d q t‖ at hq
    unfold w at hq
    rw [chartFiber_eq S B d.val d.property _ (i.sub l)] at hq
    exact hq
  filter_upwards [hy,a] with y e l
  exact ⟨e.1,e.2,l⟩

theorem acceptConvex (B : TangentBundleStructure S) (I : Finset (Patch S)) (t : ℝ)
    (p : Base) : Convex ℝ {v | P.Accept B I t p v} := by
  intro v hv w hw r s hr hs hrs
  constructor
  · intro m
    obtain ⟨e,h,l⟩ := S.smoothStructure.property.1.1 p
    have eq : v = w := (fiber B ⟨e,h⟩ p l).injective
      (((hv.1 m ⟨e,h⟩ l).2).unique (hw.1 m ⟨e,h⟩ l).2)
    rw [eq,← add_smul,hrs,one_smul]
    exact hw.1 m
  · intro i hi l
    let A := fiber B i.frame p (i.sub l)
    let u := P.delta i.frame p t
    change ‖u - t • A (r • v + s • w)‖ < ‖u‖
    have eq : u - t • A (r • v + s • w) =
        r • (u - t • A v) + s • (u - t • A w) := by
      rw [map_add,map_smul,map_smul,smul_add,smul_comm t r,smul_comm t s,
        smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hrs,one_smul]
    rw [eq]
    have a : u - t • A v ∈ Metric.ball (0:Coord) ‖u‖ := by
      rw [Metric.mem_ball,dist_zero_right]; exact hv.2 i hi l
    have b : u - t • A w ∈ Metric.ball (0:Coord) ‖u‖ := by
      rw [Metric.mem_ball,dist_zero_right]; exact hw.2 i hi l
    simpa only [Metric.mem_ball,dist_zero_right] using
      convex_ball (0 : Coord) ‖u‖ a b hr hs hrs

end Displacement

open SmoothManifolds.PartitionData

theorem sectionSum {ι : Type} (B : TangentBundleStructure S)
    (ρ : ι → Base → ℝ) (sm : ∀ i, ScalarSmooth S.smoothStructure.val (ρ i))
    (Y : ι → Section S) (p : Base) (J : Finset ι) (hy : ∀ i ∈ J, FieldAt B (Y i) p)
    (X : Section S) (eq : ∀ᶠ q in 𝓝 p, X q = ∑ i ∈ J, ρ i q • Y i q) :
    FieldAt B X p := by
  classical
  let := B.topology
  obtain ⟨e,h,m⟩ := S.smoothStructure.property.1.1 p
  let v (i : ι) (q : Base) := chartFiber B e h ⟨q,Y i q⟩
  let w (K : Finset ι) (q : Base) := ∑ i ∈ K, ρ i q • v i q
  have d (K : Finset ι) (sub : K ⊆ J) :
      ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) S.smoothStructure.val (w K) p := by
    induction K using Finset.induction_on with
    | empty =>
      apply euclidean_smoothAt_of_chart S _ p e h m
      exact ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,by simp [w]⟩
    | @insert i K ni ih =>
      have di := chartFiber_smoothAt S B S (fun y => ⟨y,Y i y⟩) p e h m
        (hy i (sub (Finset.mem_insert_self _ _)))
      have a := euclidean_smul_smoothAt S (v i) (ρ i) p di (sm i p)
      have b := ih ((Finset.subset_insert i K).trans sub)
      rw [show w (insert i K) = fun q => ρ i q • v i q + w K q by
        funext q; exact Finset.sum_insert ni]
      exact euclidean_add_smoothAt S _ _ p a b
  apply lift_smoothAt_of_coeff S B S (fun q => ⟨q,X q⟩) p e h m (w J)
    (SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1 p)
    (d J subset_rfl)
  filter_upwards [eq,e.open_source.eventually_mem m] with q hq mq
  refine ⟨mq,?_⟩
  change w J q = B.fiberCoordinates.equiv e h q mq (X q)
  rw [hq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (ρ i q • ·) (chartFiber_eq S B e h ⟨q,Y i q⟩ mq)

set_option maxHeartbeats 600000 in
/-- A locally finite partition preserves convex fiber constraints. Near each
point the sum reduces to the indices whose closed supports contain it. -/
theorem smoothSelection (B : TangentBundleStructure S)
    (C : ∀ p, Set (TangentSpace S p)) (cv : ∀ p, Convex ℝ (C p))
    (loc : ∀ p, ∃ Y : Section S, ∀ᶠ q in 𝓝 p, FieldAt B Y q ∧ Y q ∈ C q) :
    ∃ X : SmoothField B, ∀ p, X.val p ∈ C p := by
  classical
  choose Y hY using loc
  choose U sub op mem using fun p => mem_nhds_iff.mp (hY p)
  obtain ⟨ρ,sm,pos,lf,one,supp⟩ := JointTopology.Partition.smoothPartition S U op
    (fun p => ⟨p,mem p⟩)
  let X : Section S := fun q => ∑ᶠ i, ρ i q • Y i q
  have both (p : Base) : FieldAt B X p ∧ X p ∈ C p := by
    let J := (lf.point_finite p).toFinset
    have hJ (i) : i ∈ J ↔ p ∈ tsupport (ρ i) := Set.Finite.mem_toFinset _
    have ok (i) (hi : i ∈ J) : FieldAt B (Y i) p ∧ Y i p ∈ C p :=
      sub i (supp i ((hJ i).mp hi))
    have eq : ∀ᶠ q in 𝓝 p, X q = ∑ i ∈ J, ρ i q • Y i q := by
      filter_upwards [lf.eventually_subset (fun _ => isClosed_tsupport _) p] with q hq
      apply finsum_eq_finsetSum_of_support_subset
      intro i hi
      apply (hJ i).mpr
      apply hq
      apply subset_closure
      exact fun e => hi (by change ρ i q • Y i q = 0; rw [e,zero_smul])
    have sum : ∑ i ∈ J, ρ i p = 1 := by
      rw [← one p]
      symm
      exact finsum_eq_finsetSum_of_support_subset _ (fun i hi =>
        (hJ i).mpr (subset_closure (show p ∈ Function.support (ρ i) from hi)))
    refine ⟨sectionSum B ρ sm Y p J (fun i hi => (ok i hi).1) X eq,?_⟩
    rw [eq.self_of_nhds]
    exact (cv p).sum_mem (w := fun i => ρ i p) (z := fun i => Y i p) (fun i _ => (pos i p).1) sum (fun i hi => (ok i hi).2)
  exact ⟨⟨X,fun p => (both p).1⟩,fun p => (both p).2⟩

namespace Displacement
variable (P : Displacement a)

theorem makeField (B : TangentBundleStructure S)
    (hf : Collared (T := T) f) (ha : Spanning (T := T) f a) (hc : HasCharts T f S) :
    ∃ X : SmoothField B, (∀ p, X.val p ≠ 0) ∧ ∀ p, P.Matches B p (X.val p) := by
  obtain ⟨I,hI⟩ := patches S
  obtain ⟨t,_,h⟩ := P.uniformTime B hf ha hc I
  obtain ⟨X,hX⟩ := smoothSelection B (fun p => {v | P.Accept B I t p v})
    (P.acceptConvex B I t) (fun p => P.localAccept B I t p (h p))
  refine ⟨X,?_,fun p => (hX p).1⟩
  intro p hp
  by_cases m : p ∈ core
  · obtain ⟨i,hi,k⟩ := hI p m
    have bad := (hX p).2 i hi k
    rw [hp,map_zero,smul_zero,sub_zero] at bad
    exact (lt_irrefl _ bad)
  have k : p ∈ deep P.cut := by
    have l : 0 < P.cut := by unfold cut; linarith [P.lo]
    by_contra out
    exact m ⟨mem_univ _,le_trans l.le (le_of_not_ge (fun e => out (.inl e))),
      le_trans (le_of_not_ge (fun e => out (.inr e))) (by linarith)⟩
  obtain ⟨l,n⟩ := P.nearDeep k
  obtain ⟨c,hc',mc,eq⟩ := end_line hf hc p l
  let e : Frame S := ⟨c,hc'⟩
  have E : (coord e ∘ P.path p) =ᶠ[𝓝 0] fun t : ℝ => coord e p + t • two.symm (0,1) := by
    filter_upwards [P.vertical n.self_of_nhds] with t ht
    rw [Function.comp_apply,ht]
    exact eq _ _
  have d := ((hasDerivAt_id' (0 : ℝ)).smul_const (two.symm (0,1))).const_add (coord e p)
  have bad := (((hX p).1 (.inl k) e mc).2.congr_of_eventuallyEq E.symm).unique d
  rw [hp,map_zero,one_smul] at bad
  exact (map_ne_zero_iff _ two.symm.injective).mpr (show ((0,1) : ℝ × ℝ) ≠ 0 by simp) bad.symm

variable {X : SmoothField B}

theorem integral (h : ∀ p, P.Matches B p (X.val p))
    {J : Set ℝ} {γ : ℝ → Base} (c : Continuous γ) (m : MapsTo γ J P.fixed)
    (eq : ∀ t ∈ J, P.path (γ t) =ᶠ[𝓝 0] fun s => γ (t+s)) :
    IsIntegralCurveOn X J γ := by
  refine ⟨c.continuousOn,?_⟩
  intro t ht e he me
  let d : Frame S := ⟨e,he⟩
  let g := coord d ∘ P.path (γ t)
  have hg := h _ (m ht) d me
  have k : Tendsto (fun y => y-t) (𝓝 t) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := t))).tendsto t
  have E : (fun y => (e (γ y)).val) =ᶠ[𝓝 t] fun y => g (y-t) := by
    filter_upwards [k.eventually (eq t ht)] with y hy
    exact congrArg (coord d) (show γ y = P.path (γ t) (y-t) by
      rw [show P.path (γ t) (y-t) = γ (t+(y-t)) from hy,add_sub_cancel])
  have dc : ContDiffAt ℝ ∞ g (t-t) := by rw [sub_self]; exact hg.1
  have hd : HasDerivAt g (fiber B d (γ t) me (X.val (γ t))) (t-t) := by
    rw [sub_self]; exact hg.2
  exact ⟨(dc.comp (f := fun y => y - t) t (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq E,
    (HasDerivAt.comp_sub_const t t hd).congr_of_eventuallyEq E⟩

theorem endIntegral (h : ∀ p, P.Matches B p (X.val p)) : EndCurves X := by
  intro q t ht
  have l : 1/16 < P.cut := by unfold cut; linarith [P.lo]
  have aux (J : D13Unified.OpenTimeInterval) (m : ∀ s ∈ J.carrier, shiftUp q s ∈ deep P.cut) :
      IsIntegralCurveOn X J.carrier (shiftUp q) := by
    apply P.integral h (by unfold shiftUp; fun_prop) (fun s hs => .inl (m s hs))
    intro s hs
    filter_upwards [P.vertical (P.nearDeep (m s hs)).2.self_of_nhds] with w hw
    rw [hw]
    simp [shiftUp,add_assoc]
  rcases ht with ht | ht
  · let J := D13Unified.OpenTimeInterval.leftRay (P.cut-q.2)
    refine ⟨J,show 0 < P.cut-q.2 by linarith [ht.1],show t < P.cut-q.2 by linarith [ht.2],
      aux J ?_⟩
    intro s hs
    change s < P.cut-q.2 at hs
    exact .inl (show q.2+s ≤ P.cut by linarith)
  · let J := D13Unified.OpenTimeInterval.rightRay (1-P.cut-q.2)
    refine ⟨J,show 1-P.cut-q.2 < 0 by linarith [ht.1],
      show 1-P.cut-q.2 < t by linarith [ht.2],aux J ?_⟩
    intro s hs
    change 1-P.cut-q.2 < s at hs
    exact .inr (show 1-P.cut ≤ q.2+s by linarith)

end Displacement
end JointTopology.Bands.Annulus.Planar.CylinderFlow

namespace JointTopology.Bands.Annulus.Planar
open CylinderFlow
universe u

theorem spanningFlow_conditional : spanningFlowType.{u} := by
  intro T f a hf ha
  obtain ⟨S,comp,hc⟩ := extendAtlas hf
  obtain ⟨B⟩ := SmoothManifolds.TangentBundle.exists_bundle S
  obtain ⟨P⟩ := displacement ha
  obtain ⟨X,nz,h⟩ := P.makeField B hf ha hc
  refine ofField hf ha comp X nz (P.endIntegral h) D13Unified.OpenTimeInterval.whole
    (extendedArc a) trivial trivial ?_ (arc_val a 0) (arc_val a 1)
  exact P.integral h (arc_cont ha.1) (fun s _ => .inr ⟨s,rfl⟩)
    (fun s _ => Filter.Eventually.of_forall (P.arc s))

end JointTopology.Bands.Annulus.Planar

universe v8_closure_7464b783fc262107_u0
theorem _root_.«JointTopology».«Bands».«Annulus».«Planar».«spanningFlow» : _root_.«JointTopology».«Bands».«Annulus».«Planar».«spanningFlowType».{v8_closure_7464b783fc262107_u0} :=
  @_root_.«JointTopology».«Bands».«Annulus».«Planar».«spanningFlow_conditional».{v8_closure_7464b783fc262107_u0}
