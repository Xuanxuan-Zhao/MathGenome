import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusArc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

noncomputable section
namespace JointTopology.Bands.Annulus.Planar
open HandleData Set Topology Filter SmoothManifolds.ModelData
open scoped ContDiff
universe u

abbrev Cylinder2 := Sphere 2 × unitInterval
variable {T : Body.{u} 2}

def RegularAt (T : Body.{u} 2) (b : unitInterval → T.X) (t : unitInterval) : Prop :=
  ∃ c ∈ T.smooth.smoothStructure.val, b t ∈ c.source ∧
    ∃ (G : ℝ → Euclidean 2) (U : Set ℝ), IsOpen U ∧ t.val ∈ U ∧
      ContDiffOn ℝ ∞ G U ∧
      (∀ᶠ s in 𝓝 t, G s.val = (c (b s)).val) ∧ deriv G t.val ≠ 0

theorem RegularAt.congr {b d : unitInterval → T.X} {t : unitInterval}
    (hb : RegularAt T b t) (e : b =ᶠ[𝓝 t] d) : RegularAt T d t := by
  obtain ⟨c,hc,hx,G,U,ho,hm,hg,eq,hn⟩ := hb
  refine ⟨c,hc,e.eq_of_nhds ▸ hx,G,U,ho,hm,hg,?_,hn⟩
  filter_upwards [e,eq] with s hs he
  rwa [← hs]

/-- Recover the height coordinate as a smooth germ in the chosen surface chart. -/
theorem heightGerm (f : Cylinder2 ≃ₜ T.X) (p : Cylinder2)
    (h : matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (charts T.smooth) f p)
    {c : ModelChart 2 T.kind T.X} (hc : c ∈ T.smooth.smoothStructure.val)
    (hp : f p ∈ c.source) :
    ∃ (F : Euclidean 2 → ℝ) (U : Set (Euclidean 2)), IsOpen U ∧ (c (f p)).val ∈ U ∧
      ContDiffOn ℝ ∞ F U ∧ ∀ᶠ y in 𝓝 p, F (c (f y)).val = y.2.val := by
  let s := modelSet 2 T.kind
  let x : s := c (f p)
  let g : s → Cylinder2 := f.symm ∘ c.symm
  have gx : g x = p := by simp [g,x,c.left_inv hp]
  have xt : x ∈ c.target := c.map_source hp
  have cg : ContinuousAt g x := f.symm.continuous.continuousAt.comp (c.symm.continuousAt xt)
  have plot : charts T.smooth s (f ∘ g) x := by
    apply (DGlue.testChart T.smooth hc s _ x (by simpa [gx] using hp)).mpr
    refine ⟨f.continuous.continuousAt.comp cg,univ,isOpen_univ,mem_univ _,id,
      contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem xt] with y hy
    simp [g,c.right_inv hy]
  obtain ⟨U,ho,hm,F,hF,e⟩ := ((h 2 s g x gx).mpr plot).2
  refine ⟨F,U,ho,hm,hF,?_⟩
  have k : Tendsto (c ∘ f) (𝓝 p) (𝓝 x) := (c.continuousAt hp).comp f.continuous.continuousAt
  filter_upwards [k.eventually e,f.continuous.continuousAt.eventually
    (c.open_source.eventually_mem hp)] with y hy hs
  simpa [g,c.left_inv hs] using hy

abbrev Times : Set (Euclidean 1) := {v | v 0 ∈ Icc (0:ℝ) 1}
def timeVal (x : Times) : unitInterval := ⟨x.val 0,x.property⟩
def timePt (t : unitInterval) : Times := ⟨fun _ => t.val,t.property⟩

theorem plotRegular (f : Cylinder2 ≃ₜ T.X) (p : unitInterval → Cylinder2)
    (t : unitInterval) (ht : 0 < t.val) (hu : t.val < 1)
    (h : matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (charts T.smooth) f (p t)) (k : Continuous p)
    (a : charts T.smooth Times (f ∘ p ∘ timeVal) (timePt t))
    (J : ℝ → ℝ) (dj : DifferentiableAt ℝ J t.val) (pj : 0 < deriv J t.val)
    (ej : ∀ᶠ r in 𝓝 t, J r.val = (p r).2.val) :
    RegularAt T (f ∘ p) t := by
  obtain ⟨c,hc,hp⟩ := T.smooth.smoothStructure.property.1.1 (f (p t))
  obtain ⟨F,U,ou,mu,dF,ef⟩ := heightGerm (T := T) f (p t) h hc hp
  let l : ℝ → Euclidean 1 := fun r _ => r
  have dl : ContDiff ℝ ∞ l := contDiff_pi.mpr fun _ => contDiff_id
  have ci : Continuous timePt := (dl.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨V,ov,mv,H,dH,eH⟩ := a.2 c hc hp
  let G := H ∘ l
  have eq : ∀ᶠ r in 𝓝 t, G r.val = (c (f (p r))).val :=
    (ci.tendsto t).eventually eH
  have dG : ContDiffOn ℝ ∞ G (l ⁻¹' V) := dH.comp dl.contDiffOn (fun _ h => h)
  have op := ov.preimage dl.continuous
  refine ⟨c,hc,hp,G,l ⁻¹' V,op,mv,dG,eq,?_⟩
  have m : G t.val ∈ U := eq.self_of_nhds.symm ▸ mu
  have E : (F ∘ G) =ᶠ[𝓝 t.val] J := by
    have A : ∀ᶠ r in 𝓝 t, F (G r.val) = J r.val := by
      filter_upwards [eq,(k.tendsto t).eventually ef,ej] with r hr he hj
      rw [hr,hj,he]
    change ∀ᶠ r in map (Subtype.val : unitInterval → ℝ) (𝓝 t), F (G r) = J r at A
    rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht hu)] at A
    exact A
  have D := ((dF.contDiffAt (ou.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t.val ((dG.contDiffAt (op.mem_nhds mv)).differentiableAt (by simp)).hasDerivAt
  intro hz
  have one := (D.congr_of_eventuallyEq E.symm).unique dj.hasDerivAt
  rw [hz,map_zero] at one
  exact pj.ne one


theorem verticalRegular (f : Cylinder2 ≃ₜ T.X) (z : Sphere 2)
    (t : unitInterval) (ht : 0 < t.val) (hu : t.val < 1)
    (h : matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (charts T.smooth) f (z,t)) :
    RegularAt T (fun r => f (z,r)) t := by
  apply plotRegular (T := T) f (fun r => (z,r)) t ht hu h
    (continuous_const.prodMk continuous_id) _ id differentiableAt_id (by simp)
    (Eventually.of_forall fun _ => rfl)
  exact (h 1 Times (fun x => (z,timeVal x)) (timePt t) rfl).mp
    ⟨⟨univ,isOpen_univ,mem_univ _,fun _ => z.val,contDiff_const.contDiffOn,.refl _ _⟩,
     ⟨univ,isOpen_univ,mem_univ _,fun v => v 0,
       (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn,.refl _ _⟩⟩

private def penalty (r : ℝ) : ℝ := r / 10 + Real.smoothTransition (50 * r - 5)

private lemma penaltySmooth : ContDiff ℝ ∞ penalty := by
  unfold penalty
  fun_prop

private lemma penaltyStrict : StrictMono penalty := by
  intro a b h
  exact add_lt_add_of_lt_of_le (by linarith : a / 10 < b / 10)
    (Real.smoothTransition.monotone (by linarith : 50*a-5 ≤ 50*b-5))

private lemma penaltyPos (x : ℝ) : 0 < deriv penalty x := by
  let g := fun r : ℝ => Real.smoothTransition (50*r-5)
  have m : Monotone g := fun _ _ h => Real.smoothTransition.monotone (by linarith)
  have d : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have e := ((hasDerivAt_id' x).div_const 10).add
    ((d.differentiable (by simp) x).hasDerivAt)
  change 0 < deriv ((fun r : ℝ => r/10) + g) x
  rw [e.deriv]
  linarith [m.deriv_nonneg (x := x)]

/-- A tip pushed to height 9/10 admits a strictly ascending record point
in the top collar while the source parameter still lies in the bottom collar. -/
theorem ascendingRecord (h : unitInterval → ℝ) (ch : Continuous h)
    (lo : ∀ r : unitInterval, r.val ≤ 1/12 → h r = r.val)
    (hi : ∀ r, h r ≤ 1)
    (tip : h ⟨1/10,by norm_num,by norm_num⟩ = 9/10) :
    ∃ r : unitInterval, 1/12 < r.val ∧ r.val < 1/8 ∧ 7/8 < h r ∧
      (∀ s, s < r → h s < h r) ∧
      ∀ H : ℝ → ℝ, DifferentiableAt ℝ H r.val →
        (∀ᶠ s in 𝓝 r, H s.val = h s) → 0 < deriv H r.val := by
  let q := fun r : unitInterval => h r - penalty r.val
  have cq : Continuous q := ch.sub (penaltySmooth.continuous.comp continuous_subtype_val)
  obtain ⟨r,_,hr⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cq.continuousOn
  have mx (s) : h s - penalty s.val ≤ h r - penalty r.val := hr (mem_univ s)
  have bound := mx ⟨1/10,by norm_num,by norm_num⟩
  rw [tip] at bound
  norm_num [penalty] at bound
  have high : 7/8 < h r := by
    linarith [r.property.1,Real.smoothTransition.nonneg (50*r.val-5)]
  have left : 1/12 < r.val := by
    by_contra! a
    linarith [lo r a]
  have right : r.val < 1/8 := by
    by_contra! a
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 50*r.val-5)] at bound
    linarith [hi r]
  refine ⟨r,left,right,high,fun s hs => ?_,?_⟩
  · linarith [mx s,penaltyStrict (show s.val < r.val from hs)]
  intro H dH e
  have localMax : IsLocalMax (H - penalty) r.val := by
    have A : ∀ᶠ s in 𝓝 r, (H - penalty) s.val ≤ (H - penalty) r.val := by
      filter_upwards [e] with s hs
      simp only [Pi.sub_apply,hs,e.self_of_nhds]
      exact mx s
    change ∀ᶠ x in map (Subtype.val : unitInterval → ℝ) (𝓝 r),
      (H - penalty) x ≤ (H - penalty) r.val at A
    rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr
      (Icc_mem_nhds (by linarith : 0 < r.val) (by linarith : r.val < 1))] at A
    exact A
  have E := localMax.deriv_eq_zero
  rw [deriv_sub dH (penaltySmooth.differentiable (by simp) _)] at E
  linarith [penaltyPos r.val]

/-- A change of cylinder coordinates which preserves smooth plots on the lower strip. -/
def LowerChart (T : Body.{u} 2) (g : Cylinder2 ≃ₜ T.X) : Prop :=
  ∀ p : Cylinder2, p.2.val < 1/8 →
    matchesAt (pair (ambient Subtype.val) (ambient Subtype.val)) (charts T.smooth) g p

theorem upperRecord (f g : Cylinder2 ≃ₜ T.X) (hf : Collared (T := T) f)
    (hg : LowerChart T g) (z : Sphere 2)
    (a : unitInterval → Cylinder2) (ea : ∀ t, f (a t) = g (z,t))
    (bottom : ∀ t : unitInterval, t.val ≤ 1/12 → a t = (z,t))
    (tip : (a ⟨1/10,by norm_num,by norm_num⟩).2.val = 9/10) :
    ∃ r : unitInterval, 1/12 < r.val ∧ r.val < 1/8 ∧ 7/8 < (a r).2.val ∧
      (∀ s, s < r → (a s).2.val < (a r).2.val) ∧
      ∃ (H : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ r.val ∈ U ∧
        ContDiffOn ℝ ∞ H U ∧ (∀ᶠ s in 𝓝 r, H s.val = (a s).2.val) ∧
        0 < deriv H r.val := by
  have ca : Continuous a := f.isEmbedding.isInducing.continuous_iff.mpr (by
    rw [show f ∘ a = fun t => g (z,t) from funext ea]
    exact g.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨r,hl,hr,high,record,pos⟩ := ascendingRecord (fun t => (a t).2.val)
    (continuous_subtype_val.comp ca.snd) (fun t ht => by rw [bottom t ht])
    (fun t => (a t).2.property.2) tip
  have reg : RegularAt T (f ∘ a) r :=
    (verticalRegular (T := T) g z r (by linarith) (by linarith)
      (hg _ hr)).congr (Eventually.of_forall fun t => (ea t).symm)
  obtain ⟨c,hc,hp,G,V,ov,mv,dG,eG,_⟩ := reg
  obtain ⟨F,U,ou,mu,dF,eF⟩ :=
    heightGerm (T := T) f (a r) (hf _ (.inr high)) hc hp
  have m : G r.val ∈ U := eG.self_of_nhds.symm ▸ mu
  have op := dG.continuousOn.isOpen_inter_preimage ov ou
  have d : ContDiffOn ℝ ∞ (F ∘ G) (V ∩ G ⁻¹' U) :=
    dF.comp (dG.mono inter_subset_left) (fun _ h => h.2)
  have e : ∀ᶠ s in 𝓝 r, (F ∘ G) s.val = (a s).2.val := by
    filter_upwards [eG,(ca.tendsto r).eventually eF] with s hs he
    exact (congrArg F hs).trans he
  exact ⟨r,hl,hr,high,record,F ∘ G,_,op,⟨mv,m⟩,d,e,
    pos _ ((d.contDiffAt (op.mem_nhds ⟨mv,m⟩)).differentiableAt (by simp)) e⟩


def movingStrip : Set Cylinder2 :=
  {p | 1/12 < p.2.val ∧ p.2.val < 91/100}

/-- Smooth changes of position supported away from both prescribed ends. -/
def Motion (T : Body.{u} 2) (f : Cylinder2 ≃ₜ T.X) (e : T.X ≃ₜ T.X) : Prop :=
  (∀ p ∉ movingStrip, e (f p) = f p) ∧
    ∀ x, matchesAt (charts T.smooth) (charts T.smooth) e x

def CanMove (T : Body.{u} 2) (f : Cylinder2 ≃ₜ T.X) (x y : T.X) : Prop :=
  ∃ e : T.X ≃ₜ T.X, Motion T f e ∧ e x = y

variable {f : Cylinder2 ≃ₜ T.X} {x y w : T.X}

theorem CanMove.refl (x : T.X) : CanMove T f x x :=
  ⟨Homeomorph.refl _,⟨fun _ _ => rfl,fun _ _ _ _ _ _ => Iff.rfl⟩,rfl⟩

theorem CanMove.trans (a : CanMove T f x y) (b : CanMove T f y w) : CanMove T f x w := by
  obtain ⟨e,⟨he,pe⟩,rfl⟩ := a
  obtain ⟨d,⟨hd,pd⟩,rfl⟩ := b
  refine ⟨e.trans d,⟨fun p hp => ?_,fun v k s g t ht => ?_⟩,rfl⟩
  · exact (congrArg d (he p hp)).trans (hd p hp)
  · exact (pe v k s g t ht).trans (pd _ k s (e ∘ g) t rfl)

theorem CanMove.symm (a : CanMove T f x y) : CanMove T f y x := by
  obtain ⟨e,⟨he,pe⟩,rfl⟩ := a
  refine ⟨e.symm,⟨fun p hp => e.symm_apply_eq.mpr (he p hp).symm,?_⟩,e.symm_apply_apply _⟩
  intro v k s g t ht
  have h := pe _ k s (e.symm ∘ g) t rfl
  rw [show e ∘ e.symm ∘ g = g from funext fun _ => e.apply_symm_apply _] at h
  exact h.symm

theorem moveAlong {B : Type} [TopologicalSpace B] [PreconnectedSpace B]
    (p : B → T.X) (h : ∀ b, ∀ᶠ c in 𝓝 b, CanMove T f (p b) (p c))
    (u v : B) : CanMove T f (p u) (p v) := by
  let S := {b | CanMove T f (p u) (p b)}
  have cl : IsClopen S := by
    constructor
    swap
    · apply isOpen_iff_mem_nhds.mpr
      intro b hb
      exact (h b).mono fun c hc => CanMove.trans hb hc
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro b hb
      exact (h b).mono fun c hc h' => hb (CanMove.trans h' hc.symm)
  have eq := cl.eq_univ ⟨u,CanMove.refl _⟩
  change v ∈ S
  rw [eq]
  trivial

def LocalMotion (T : Body.{u} 2) (f : Cylinder2 ≃ₜ T.X) : Prop :=
  ∀ p ∈ movingStrip, ∀ᶠ y in 𝓝 (f p), CanMove T f (f p) y

theorem moveTip (h : LocalMotion T f) (z : Sphere 2) :
    CanMove T f (f (z,⟨1/10,by norm_num,by norm_num⟩))
      (f (z,⟨9/10,by norm_num,by norm_num⟩)) := by
  let I := Icc (1/10 : ℝ) (9/10)
  let p : I → Cylinder2 := fun t => (z,⟨t.val,by linarith [t.property.1],
    by linarith [t.property.2]⟩)
  have cp : Continuous p := continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
  have localMove (t : I) : ∀ᶠ y in 𝓝 t, CanMove T f (f (p t)) (f (p y)) :=
    ((f.continuous.comp cp).tendsto t).eventually (h (p t)
      ⟨by change 1/12 < t.val; linarith [t.property.1],
       by change t.val < 91/100; linarith [t.property.2]⟩)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact moveAlong (T := T) (f := f) (f ∘ p) localMove
    ⟨1/10,le_rfl,by norm_num⟩ ⟨9/10,by norm_num,le_rfl⟩

theorem Motion.lowerChart {e : T.X ≃ₜ T.X} (he : Motion T f e)
    (hf : Collared (T := T) f) : LowerChart T (f.trans e) := by
  intro p hp k s g t ht
  exact (hf p (.inl hp) k s g t ht).trans (he.2 _ k s (f ∘ g) t rfl)

theorem Motion.strip {e : T.X ≃ₜ T.X} (he : Motion T f e)
    {p : Cylinder2} (hp : p ∈ movingStrip) : f.symm (e (f p)) ∈ movingStrip := by
  by_contra h
  have k := he.1 _ h
  rw [f.apply_symm_apply] at k
  exact h (by rw [e.injective k,f.symm_apply_apply]; exact hp)

section Twist
open Complex Metric

private def twist (m : ℂ) (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  m + Complex.exp ((θ (‖z-m‖ ^ 2) : ℂ) * Complex.I) * (z-m)

private lemma twistSmooth (m : ℂ) {θ : ℝ → ℝ} (d : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (twist m θ) := by
  unfold twist
  have a : ContDiff ℝ ∞ (fun z : ℂ => θ (‖z-m‖ ^ 2)) :=
    d.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  exact contDiff_const.add (((Complex.ofRealCLM.contDiff.comp a).mul
    (contDiff_const (c := Complex.I))).cexp.mul (contDiff_id.sub contDiff_const))

private lemma twistCancel (m : ℂ) (θ : ℝ → ℝ) :
    Function.LeftInverse (twist m (-θ)) (twist m θ) := by
  intro z
  have e : ‖twist m θ z - m‖ = ‖z-m‖ := by
    simp [twist]
  unfold twist at *
  rw [e,Pi.neg_apply,ofReal_neg,neg_mul,add_sub_cancel_left,← mul_assoc,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul,add_sub_cancel]

/-- Interchange nearby points by a half-turn at their midpoint with a
radially varying angle. The inverse turns through the opposite angle. -/
theorem diskMotion (x y : ℂ) (r : ℝ) (hr : 0 < r) (h : dist y x < r) :
    ∃ e : ℂ ≃ₜ ℂ, e x = y ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ z, 2*r ≤ dist z x → e z = z := by
  let m := (x+y)/2
  let θ := fun s : ℝ => Real.pi * Real.smoothTransition ((2*r^2-s)/r^2)
  have d : ContDiff ℝ ∞ θ := by unfold θ; fun_prop
  have a := twistSmooth m d
  have b := twistSmooth m d.neg
  let e : ℂ ≃ₜ ℂ :=
    { toFun := twist m θ
      invFun := twist m (-θ)
      left_inv := twistCancel m θ
      right_inv := by simpa [Function.RightInverse] using twistCancel m (-θ)
      continuous_toFun := a.continuous
      continuous_invFun := b.continuous }
  have xm : dist x m < r := by
    rw [dist_eq_norm,show x-m = (x-y)/2 by unfold m; ring,norm_div,
      ← dist_eq_norm,dist_comm]
    norm_num
    linarith
  refine ⟨e,?_,a,b,?_⟩
  · rw [dist_eq_norm] at xm
    have eq : θ (‖x-m‖^2) = Real.pi := by
      unfold θ
      rw [Real.smoothTransition.one_of_one_le,mul_one]
      apply (le_div_iff₀ (by positivity : 0 < r^2)).mpr
      nlinarith [norm_nonneg (x-m)]
    change twist m θ x = y
    unfold twist
    rw [eq,Complex.exp_pi_mul_I]
    unfold m
    ring
  · intro z hz
    have k : r ≤ ‖z-m‖ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle z m x,dist_comm m x]
    have eq : θ (‖z-m‖^2) = 0 := by
      unfold θ
      rw [Real.smoothTransition.zero_of_nonpos,mul_zero]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have t : 3*r/2 ≤ ‖z-m‖ := by
        rw [← dist_eq_norm]
        have w : dist x m = dist y x / 2 := by
          rw [dist_eq_norm,show x-m = (x-y)/2 by unfold m; ring,norm_div,
            ← dist_eq_norm,dist_comm]
          norm_num
        linarith [dist_triangle z m x,dist_comm m x]
      nlinarith
    change twist m θ z = z
    simp [twist,eq]

end Twist

section Patch
set_option autoImplicit false
open Classical
variable (c : OpenPartialHomeomorph T.X ℂ) (e : ℂ ≃ₜ ℂ)
  {K : Set ℂ}

private def patchMap (x : T.X) := if x ∈ c.source then c.symm (e (c x)) else x

private lemma stays (hk : K ⊆ c.target) (he : ∀ z ∉ K, e z = z)
    {z : ℂ} (hz : z ∈ c.target) : e z ∈ c.target := by
  by_contra h
  have a := e.injective (he (e z) (mt (@hk _) h))
  exact h (a.symm ▸ hz)

private lemma patchCancel (hk : K ⊆ c.target) (he : ∀ z ∉ K, e z = z) :
    Function.LeftInverse (patchMap (T := T) c e.symm) (patchMap (T := T) c e) := by
  intro x
  by_cases h : x ∈ c.source
  · have a := stays (T := T) c e hk he (c.map_source h)
    simp [patchMap,h,c.map_target a,c.right_inv a,c.left_inv h]
  · simp [patchMap,h]

private lemma patchFixed (he : ∀ z ∉ K, e z = z)
    (hx : x ∉ c.symm '' K) : patchMap (T := T) c e x = x := by
  by_cases h : x ∈ c.source
  · have a : c x ∉ K := fun b => hx ⟨_,b,c.left_inv h⟩
    simp [patchMap,h,he _ a,c.left_inv h]
  · simp [patchMap,h]

private lemma patchNear (hk : K ⊆ c.target) (ck : IsCompact K)
    (he : ∀ z ∉ K, e z = z) (hx : x ∉ c.source) :
    patchMap (T := T) c e =ᶠ[𝓝 x] id := by
  have := T.smooth.topologicalManifold.hausdorff
  have h : x ∉ c.symm '' K := by
    rintro ⟨z,hz,rfl⟩
    exact hx (c.map_target (hk hz))
  filter_upwards [(ck.image_of_continuousOn (c.symm.continuousOn.mono hk)).isClosed.isOpen_compl.eventually_mem h]
    with y hy
  exact patchFixed (T := T) c e he hy

private lemma patchCont (hk : K ⊆ c.target) (ck : IsCompact K)
    (he : ∀ z ∉ K, e z = z) : Continuous (patchMap (T := T) c e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ c.source
  · have a := stays (T := T) c e hk he (c.map_source h)
    apply ((c.symm.continuousAt a).comp (f := e ∘ c)
      (e.continuous.continuousAt.comp (c.continuousAt h))).congr
    filter_upwards [c.open_source.eventually_mem h] with y hy
    simp [patchMap,hy]
  · exact continuousAt_id.congr (patchNear (T := T) c e hk ck he h).symm

def ComplexTests (T : Body.{u} 2) (c : OpenPartialHomeomorph T.X ℂ) : Prop :=
  ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → T.X) (t : s), g t ∈ c.source →
    (charts T.smooth s g t ↔ ContinuousAt g t ∧ ambient c s g t)

private lemma patchSmooth (hk : K ⊆ c.target) (ck : IsCompact K)
    (he : ∀ z ∉ K, e z = z) (de : ContDiff ℝ ∞ e) (test : ComplexTests T c)
    {d : ℕ} {s : Set (Euclidean d)} {g : s → T.X} {t : s}
    (hg : charts T.smooth s g t) : charts T.smooth s (patchMap (T := T) c e ∘ g) t := by
  by_cases h : g t ∈ c.source
  · have a := stays (T := T) c e hk he (c.map_source h)
    have m : patchMap (T := T) c e (g t) ∈ c.source := by
      simpa [patchMap,h] using c.map_target a
    obtain ⟨U,o,u,G,dG,eq⟩ := ((test s g t h).mp hg).2
    apply (test _ _ _ m).mpr
    refine ⟨(patchCont (T := T) c e hk ck he).continuousAt.comp hg.1,
      U,o,u,e ∘ G,de.comp_contDiffOn dG,?_⟩
    filter_upwards [eq,hg.1.eventually (c.open_source.eventually_mem h)] with y hy hs
    have b := stays (T := T) c e hk he (c.map_source hs)
    simp [patchMap,hs,c.right_inv b,show G y.val = c (g y) from hy]
  · apply (DGlue.chartsCongr T.smooth (f := g) _).mp hg
    exact (hg.1.eventually (patchNear (T := T) c e hk ck he h)).mono fun _ a => a.symm

theorem patchMotion (hk : K ⊆ c.target) (ck : IsCompact K)
    (he : ∀ z ∉ K, e z = z) (de : ContDiff ℝ ∞ e) (di : ContDiff ℝ ∞ e.symm)
    (test : ComplexTests T c) (support : c.symm '' K ⊆ f '' movingStrip)
    (hx : x ∈ c.source) (hy : y ∈ c.source) (eq : e (c x) = c y) :
    CanMove T f x y := by
  have hi : ∀ z ∉ K, e.symm z = z := fun z hz => e.symm_apply_eq.mpr (he z hz).symm
  let d : T.X ≃ₜ T.X :=
    { toFun := patchMap (T := T) c e
      invFun := patchMap (T := T) c e.symm
      left_inv := patchCancel (T := T) c e hk he
      right_inv := patchCancel (T := T) c e.symm hk hi
      continuous_toFun := patchCont (T := T) c e hk ck he
      continuous_invFun := patchCont (T := T) c e.symm hk ck hi }
  refine ⟨d,⟨fun p hp => patchFixed (T := T) c e he ?_,?_⟩,?_⟩
  · intro h
    exact hp ((f.injective.mem_set_image).mp (support h))
  · intro v k s g t ht
    refine ⟨fun a => patchSmooth c e hk ck he de test a,fun a => ?_⟩
    have b : charts T.smooth s (d.symm ∘ d ∘ g) t := patchSmooth c e.symm hk ck hi di test a
    rwa [show d.symm ∘ d ∘ g = g from funext fun _ => d.symm_apply_apply _] at b
  · change patchMap (T := T) c e x = _
    simp [patchMap,hx,eq,c.left_inv hy]

open Metric in
theorem nearMotion (test : ComplexTests T c) (hx : x ∈ c.source)
    (hm : x ∈ f '' movingStrip) : ∀ᶠ y in 𝓝 x, CanMove T f x y := by
  have op : IsOpen movingStrip := by
    have co : Continuous (fun p : Cylinder2 => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (isOpen_lt continuous_const co).inter (isOpen_lt co continuous_const)
  have nh : c.target ∩ c.symm ⁻¹' (f '' movingStrip) ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hx))
      ((c.symm.continuousAt (c.map_source hx)).preimage_mem_nhds
        ((f.isOpenMap _ op).mem_nhds (by rwa [c.left_inv hx])))
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nh
  have hr : 0 < R/2 := by positivity
  filter_upwards [c.open_source.eventually_mem hx,
    (c.continuousAt hx).eventually (ball_mem_nhds (c x) hr)] with y hy h
  obtain ⟨e,eq,de,di,fix⟩ := diskMotion (c x) (c y) (R/2) hr h
  apply patchMotion c e (K := closedBall (c x) R) (fun _ h => (sub h).1)
    (isCompact_closedBall _ _) _ de di test _ hx hy eq
  · intro z hz
    rw [mem_closedBall,not_le] at hz
    exact fix _ (by linarith)
  · rintro _ ⟨z,hz,rfl⟩
    exact (sub hz).2

end Patch

namespace Interior
open SmoothManifolds.InteriorInverse
-- Local version of the polar model from the parent draft.
abbrev Cylinder := Cylinder2
abbrev RingRegion := {v : V 2 // 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2}

def radial (x : Cylinder) : RingRegion :=
  ⟨(1 + x.2.val) • x.1.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (add_nonneg zero_le_one x.2.property.1),
      x.1.property,mul_one]
    constructor <;> linarith [x.2.property.1,x.2.property.2]⟩

theorem radius (x : Cylinder) : ‖(radial x).val‖ = 1 + x.2.val := by
  simp [radial,norm_smul,x.1.property,abs_of_nonneg (add_nonneg zero_le_one x.2.property.1)]

theorem positive (v : RingRegion) : ‖v.val‖ ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one v.property.1).ne'

def polar : Cylinder ≃ₜ RingRegion where
  toFun := radial
  invFun v := (⟨‖v.val‖⁻¹ • v.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (positive v)]⟩,
    ⟨‖v.val‖ - 1,sub_nonneg.mpr v.property.1,by linarith [v.property.2]⟩)
  left_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · change ‖(radial x).val‖⁻¹ • ((1 + x.2.val) • x.1.val) = x.1.val
      rw [radius,inv_smul_smul₀ (by linarith [x.2.property.1] : 1 + x.2.val ≠ 0)]
    · change ‖(radial x).val‖ - 1 = x.2.val
      rw [radius,add_sub_cancel_left]
  right_inv v := by
    apply Subtype.ext
    change (1 + (‖v.val‖ - 1)) • (‖v.val‖⁻¹ • v.val) = v.val
    rw [add_sub_cancel,smul_inv_smul₀ (positive v)]
  continuous_toFun := ((continuous_const.add continuous_snd.subtype_val).smul
    continuous_fst.subtype_val).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun v : RingRegion => v.val) := continuous_subtype_val
    exact (((c.norm.inv₀ positive).smul c).subtype_mk _).prodMk
      ((c.norm.sub continuous_const).subtype_mk _)

theorem interior_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : V 2 ≃ₜ X) (b : V 2 ≃ₜ Y) {s : Set X} {t : Set Y}
    (c : OpenPartialHomeomorph s t) {p : s} (hp : p ∈ c.source)
    (hi : p.val ∈ interior s) : (c p).val ∈ interior t := by
  obtain ⟨U,u,hu⟩ := isOpen_induced_iff.mp c.open_source
  let W := a ⁻¹' (interior s ∩ U)
  have o : IsOpen W := (isOpen_interior.inter u).preimage a.continuous
  let i : W → s := fun x => ⟨a x.val,interior_subset x.property.1⟩
  have ci : Continuous i := (a.continuous.comp continuous_subtype_val).subtype_mk _
  have m (x : W) : i x ∈ c.source := by rw [← hu]; exact x.property.2
  let f : W → V 2 := fun x => b.symm (c (i x)).val
  have cf : Continuous f := b.symm.continuous.comp (continuous_subtype_val.comp
    (c.continuousOn.comp_continuous ci m))
  have inj : Function.Injective f := by
    intro x y e
    have k := c.injOn (m x) (m y) (Subtype.ext (b.symm.injective e))
    exact Subtype.ext (a.injective (congrArg Subtype.val k))
  have op := (P202.InvarianceDomain.invarianceDomain 2 (by decide) W o f cf inj).2.1
  refine mem_interior.mpr ⟨b '' range f,?_,b.isOpenMap _ op,?_⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact (b.apply_symm_apply (c (i x)).val).symm ▸ (c (i x)).property
  · have h : p.val ∈ U := by rw [← hu] at hp; exact hp
    let x : W := ⟨a.symm p.val,by simp [W,hi,h]⟩
    have k : i x = p := Subtype.ext (a.apply_symm_apply _)
    exact ⟨f x,mem_range_self _,(b.apply_symm_apply _).trans (congrArg (fun v => (c v).val) k)⟩


theorem chartInterior (p : Cylinder2) (hp : p ∈ movingStrip)
    (c : ModelChart 2 T.kind T.X) (hx : f p ∈ c.source) :
    f p ∈ (ambientChart c).source := by
  let d := (polar.symm.trans f).toOpenPartialHomeomorph.trans c
  have hm : polar p ∈ d.source := by
    refine ⟨mem_univ _,?_⟩
    change f (polar.symm (polar p)) ∈ c.source
    rwa [polar.symm_apply_apply]
  have hi : (polar p).val ∈ interior {v : V 2 | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2} := by
    refine mem_interior.mpr ⟨{v | 1 < ‖v‖ ∧ ‖v‖ < 2},fun _ h => ⟨h.1.le,h.2.le⟩,
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const),?_⟩
    change 1 < ‖(radial p).val‖ ∧ ‖(radial p).val‖ < 2
    rw [radius]
    constructor <;> linarith [hp.1,hp.2]
  let b : V 2 ≃ₜ Euclidean 2 := PiLp.homeomorph 2 _
  have H := interior_map (.refl _) b d hm hi
  change (c (f (polar.symm (polar p)))).val ∈ interior _ at H
  rw [polar.symm_apply_apply] at H
  exact ⟨hx,H⟩

theorem localMotion (f : Cylinder2 ≃ₜ T.X) : LocalMotion T f := by
  intro p hp
  obtain ⟨c,hc,hx⟩ := T.smooth.smoothStructure.property.1.1 (f p)
  let L : Euclidean 2 ≃L[ℝ] ℂ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.trans
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let d := (ambientChart c).trans L.toHomeomorph.toOpenPartialHomeomorph
  apply nearMotion d _ ⟨chartInterior (T := T) (f := f) p hp c hx,mem_univ _⟩
    (mem_image_of_mem _ hp)
  intro k s g t ht
  refine (DGlue.testChart T.smooth hc s g t ht.1.1).trans ?_
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨U,o,m,G,dG,e⟩
    refine ⟨U,o,m,L ∘ G,L.contDiff.comp_contDiffOn dG,?_⟩
    exact e.mono fun _ h => congrArg L h
  · rintro ⟨U,o,m,G,dG,e⟩
    refine ⟨U,o,m,L.symm ∘ G,L.symm.contDiff.comp_contDiffOn dG,?_⟩
    exact e.mono fun y h => (congrArg L.symm h).trans (L.symm_apply_apply _)

end Interior
namespace Join

def weight (a b x : ℝ) := Real.smoothTransition ((x-a)/(b-a))

lemma smoothW (a b : ℝ) : ContDiff ℝ ∞ (weight a b) := by
  unfold weight
  fun_prop

lemma zeroW {a b x : ℝ} (h : a < b) (hx : x ≤ a) : weight a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le))

lemma oneW {a b x : ℝ} (h : a < b) (hx : b ≤ x) : weight a b x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (sub_pos.mpr h)]
    linarith)

def blend (a b : ℝ) (g h : ℝ → ℝ) (x : ℝ) :=
  g x + weight a b x * (h x - g x)

lemma leftB {a b x : ℝ} (h : a < b) (hx : x ≤ a) (g k : ℝ → ℝ) :
    blend a b g k x = g x := by simp [blend,zeroW h hx]

lemma rightB {a b x : ℝ} (h : a < b) (hx : b ≤ x) (g k : ℝ → ℝ) :
    blend a b g k x = k x := by simp [blend,oneW h hx]

lemma blendD {g k : ℝ → ℝ} (a b : ℝ) (dg : ContDiff ℝ ∞ g)
    (dk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (blend a b g k) :=
  dg.add ((smoothW a b).mul (dk.sub dg))

lemma between {a b x : ℝ} {g k : ℝ → ℝ} (hx : g x ≤ k x) :
    g x ≤ blend a b g k x ∧ blend a b g k x ≤ k x := by
  have h : 0 ≤ weight a b x := Real.smoothTransition.nonneg _
  have j : weight a b x ≤ 1 := Real.smoothTransition.le_one _
  unfold blend
  constructor <;> nlinarith

lemma posB {a b x : ℝ} {g k : ℝ → ℝ} (ab : a < b)
    (dg : DifferentiableAt ℝ g x) (dk : DifferentiableAt ℝ k x)
    (pg : 0 < deriv g x) (pk : 0 < deriv k x) (hx : g x ≤ k x) :
    0 < deriv (blend a b g k) x := by
  have mw : Monotone (weight a b) := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr ab.le))
  have h : 0 ≤ weight a b x := Real.smoothTransition.nonneg _
  have j : weight a b x ≤ 1 := Real.smoothTransition.le_one _
  have D := dg.hasDerivAt.add (((smoothW a b).differentiable (by simp) x).hasDerivAt.mul
    (dk.hasDerivAt.sub dg.hasDerivAt))
  change 0 < deriv (g + weight a b * (k - g)) x
  rw [D.deriv]
  simp only [Pi.sub_apply]
  have q := mul_nonneg (mw.deriv_nonneg (x := x)) (sub_nonneg.mpr hx)
  rcases lt_or_eq_of_le j with l|l
  · nlinarith [mul_pos (sub_pos.mpr l) pg, mul_nonneg h pk.le]
  · rw [l]; linarith

abbrev B : ℝ := 913/1000

theorem clock (r : ℝ) (hl : 1/12 < r) (hu : r < 1/8) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ x, 0 < deriv R x) ∧ StrictMono R ∧
      (∀ x, x ≤ 1/12 → R x = x) ∧ R B = r ∧ R 1 < 1/8 := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
  have l := hd'.trans_le (min_le_left _ _)
  have u := hd'.trans_le (min_le_right _ _)
  let k := fun x : ℝ => r + d*(x-B)
  have dk : ContDiff ℝ ∞ k := by unfold k; fun_prop
  have pk (x) : 0 < deriv k x := by
    have D : HasDerivAt k (0+d*(1-0)) x := (hasDerivAt_const x r).add
      (((hasDerivAt_id' x).sub (hasDerivAt_const x B)).const_mul d)
    rw [D.deriv]; linarith
  let b := r-d
  have ab : 1/12 < b := by unfold b; linarith
  have bb : b < B := by unfold b B; linarith
  let R := blend (1/12) b id k
  have p (x) : 0 < deriv R x := by
    by_cases h : x ≤ b
    · apply posB ab (differentiableAt_id) (dk.differentiable (by simp) x)
        (by simp) (pk x)
      change x ≤ r + d*(x-B)
      have e : 0 < 1-d := by linarith
      have v := mul_nonneg (sub_nonneg.mpr h) e.le
      unfold b B at *
      nlinarith
    · have eq : R =ᶠ[𝓝 x] k := (eventually_gt_nhds (not_le.mp h)).mono fun y hy =>
        rightB ab (le_of_lt hy) _ _
      rw [eq.deriv_eq]
      exact pk x
  refine ⟨R,blendD _ _ contDiff_id dk,p,strictMono_of_deriv_pos p,
    fun x hx => leftB ab hx _ _,?_,?_⟩
  · unfold R
    rw [rightB ab bb.le]
    simp [k]
  · unfold R
    rw [rightB ab (by unfold B at bb; linarith : b ≤ 1)]
    unfold k B
    linarith

def SmoothNear (J : ℝ → ℝ) (x : ℝ) :=
  ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ J U

lemma SmoothNear.diff {J x} (h : SmoothNear J x) : DifferentiableAt ℝ J x := by
  obtain ⟨U,o,m,d⟩ := h
  exact (d.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)

lemma SmoothNear.congr {J K x} (h : SmoothNear J x) (e : J =ᶠ[𝓝 x] K) :
    SmoothNear K x := by
  obtain ⟨U,o,m,d⟩ := h
  obtain ⟨V,hv,ov,v⟩ := mem_nhds_iff.mp e
  exact ⟨U ∩ V,o.inter ov,⟨m,v⟩,(d.mono inter_subset_left).congr
    (fun _ hy => (show J _ = K _ from hv hy.2).symm)⟩

lemma SmoothNear.ofGlobal {J : ℝ → ℝ} (d : ContDiff ℝ ∞ J) (x) : SmoothNear J x :=
  ⟨_,isOpen_univ,mem_univ _,d.contDiffOn⟩

lemma SmoothNear.plot {J : ℝ → ℝ} {t : unitInterval} (h : SmoothNear J t.val)
    (q : unitInterval → unitInterval) (e : ∀ s, (q s).val = J s.val) :
    ambient Subtype.val Times (q ∘ timeVal) (timePt t) := by
  obtain ⟨U,o,m,d⟩ := h
  let l : Euclidean 1 → ℝ := fun x => x 0
  have dl : ContDiff ℝ ∞ l := contDiff_apply ℝ _ _
  exact ⟨l ⁻¹' U,o.preimage dl.continuous,m,J ∘ l,d.comp dl.contDiffOn
    (fun _ h => h),Eventually.of_forall fun s => (e (timeVal s)).symm⟩

abbrev base : unitInterval := ⟨B,by norm_num [B],by norm_num [B]⟩

theorem finishHeight (h : unitInterval → ℝ) (ch : Continuous h)
    (low : 7/8 < h base) (high : h base < B)
    (H : ℝ → ℝ) (dh : SmoothNear H B) (ph : 0 < deriv H B)
    (eh : ∀ᶠ s in 𝓝 base, H s.val = h s) :
    ∃ (a b : ℝ) (J : ℝ → ℝ), B < a ∧ a < b ∧ b < 11/12 ∧
      Continuous J ∧ (∀ t : unitInterval, t.val ≤ a → J t.val = h t) ∧
      (∀ x, b ≤ x → J x = x) ∧
      (∀ x ∈ Icc B b, 7/8 < h (projIcc 0 1 zero_le_one x)) ∧
      StrictMonoOn J (Ici B) ∧
      (∀ x, B ≤ x → SmoothNear J x ∧ 0 < deriv J x) := by
  let g := h ∘ projIcc 0 1 zero_le_one
  have cg : Continuous g := ch.comp continuous_projIcc
  have ge (t : unitInterval) : g t.val = h t := by simp [g]
  have eq : H =ᶠ[𝓝 B] g := by
    have E : ∀ᶠ s in 𝓝 base, H s.val = g s.val := eh.mono fun s hs => hs.trans (ge s).symm
    change ∀ᶠ x in map (Subtype.val : unitInterval → ℝ) (𝓝 base), H x = g x at E
    rw [map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr (Icc_mem_nhds
      (by norm_num [base,B]) (by norm_num [base,B]))] at E
    exact E
  obtain ⟨U,o,m,d⟩ := dh.congr eq
  have dg := (d.continuousOn_deriv_of_isOpen o (by simp)).continuousAt (o.mem_nhds m)
  have gb : g B = h base := ge base
  have A : ∀ᶠ x in 𝓝 B, x ∈ U ∧ 0 < deriv g x ∧ 7/8 < g x ∧ g x < x ∧ x < 11/12 :=
    (o.eventually_mem m).and ((dg.eventually (eventually_gt_nhds (by rwa [← eq.deriv_eq] :
      0 < deriv g B))).and ((cg.continuousAt.eventually (eventually_gt_nhds
        (by rwa [gb] : 7/8 < g B))).and ((cg.continuousAt.eventually_lt continuousAt_id
          (by simpa [gb] using high)).and (eventually_lt_nhds (by norm_num [B])))))
  obtain ⟨ε,ep,hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp A
  let b := B + ε
  have bb : B < b := by unfold b; linarith
  have good (x : ℝ) (l : B ≤ x) (u : x ≤ b) :
      x ∈ U ∧ 0 < deriv g x ∧ 7/8 < g x ∧ g x < x ∧ x < 11/12 := by
    apply hε
    rw [Metric.mem_closedBall,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
    unfold b at u
    linarith
  obtain ⟨a,la,ab⟩ := exists_between bb
  let J := blend a b g id
  have cj : Continuous J := cg.add ((smoothW a b).continuous.mul (continuous_id.sub cg))
  have D (x) (hx : B ≤ x) : SmoothNear J x ∧ 0 < deriv J x := by
    rcases le_or_gt x b with h|h
    · obtain ⟨mx,px,_,lt,_⟩ := good x hx h
      exact ⟨⟨U,o,mx,d.add ((smoothW a b).contDiffOn.mul (contDiffOn_id.sub d))⟩,
        posB ab ((d.contDiffAt (o.mem_nhds mx)).differentiableAt (by simp))
          differentiableAt_id px (by simp) lt.le⟩
    · have E : id =ᶠ[𝓝 x] J := (eventually_gt_nhds h).mono fun y hy =>
        (rightB ab hy.le g id).symm
      exact ⟨(SmoothNear.ofGlobal contDiff_id x).congr E,by rw [← E.deriv_eq]; simp⟩
  exact ⟨a,b,J,la,ab,(good b bb.le le_rfl).2.2.2.2,cj,
    fun t ht => (leftB ab ht g id).trans (ge t),fun _ hx => rightB ab hx _ _,
    fun x hx => (good x hx.1 hx.2).2.2.1,
    strictMonoOn_of_deriv_pos (convex_Ici B) cj.continuousOn
      (fun x hx => (D x (interior_subset hx)).2),D⟩

theorem freeze {a b : ℝ} (la : B < a) (ab : a < b) (ub : b < 11/12) :
    ∃ (σ : unitInterval → unitInterval) (S : ℝ → ℝ),
      Continuous σ ∧ ContDiff ℝ ∞ S ∧ (∀ t, (σ t).val = S t.val) ∧
      (∀ t : unitInterval, t.val ≤ a → σ t = t) ∧
      (∀ t : unitInterval, b ≤ t.val → σ t = base) ∧
      ∀ t : unitInterval, B ≤ t.val → (σ t).val ∈ Icc B b := by
  let S := blend a b id (fun _ => B)
  have ds : ContDiff ℝ ∞ S := blendD _ _ contDiff_id contDiff_const
  have bound (x : ℝ) (hx : B ≤ x) : S x ∈ Icc B b := by
    rcases le_or_gt b x with h|h
    · unfold S
      rw [rightB ab h]
      exact ⟨le_rfl,(la.trans ab).le⟩
    have w : 0 ≤ weight a b x := Real.smoothTransition.nonneg _
    have v : weight a b x ≤ 1 := Real.smoothTransition.le_one _
    change B ≤ x + weight a b x * (B-x) ∧ x + weight a b x * (B-x) ≤ b
    constructor <;> nlinarith
  have m (t : unitInterval) : S t.val ∈ Icc (0:ℝ) 1 := by
    rcases le_total t.val a with h|h
    · unfold S
      rw [leftB ab h]
      exact t.property
    have k := bound t.val (la.le.trans h)
    exact ⟨le_trans (by norm_num [B]) k.1,k.2.trans (by linarith)⟩
  exact ⟨fun t => ⟨_,m t⟩,S,(ds.continuous.comp continuous_subtype_val).subtype_mk _,
    ds,fun _ => rfl,fun _ h => Subtype.ext (leftB ab h id (fun _ => B)),
    fun _ h => Subtype.ext (rightB ab h id (fun _ => B)),fun _ h => bound _ h⟩

theorem lowerPlot {g : Cylinder2 ≃ₜ T.X} (hg : LowerChart T g) (z : Sphere 2)
    (R : ℝ → ℝ) (dR : ContDiff ℝ ∞ R) (q : unitInterval → unitInterval)
    (eq : ∀ t, (q t).val = R t.val) (t : unitInterval) (ht : (q t).val < 1/8) :
    charts T.smooth Times (fun x => g (z,q (timeVal x))) (timePt t) :=
  (hg (z,q t) ht 1 Times (fun x => (z,q (timeVal x))) (timePt t) rfl).mp
    ⟨⟨univ,isOpen_univ,mem_univ _,fun _ => z.val,contDiff_const.contDiffOn,.refl _ _⟩,
      (SmoothNear.ofGlobal dR t.val).plot q eq⟩

theorem upperAngle {g : Cylinder2 ≃ₜ T.X} (hg : LowerChart T g)
    (hf : Collared (T := T) f) (z : Sphere 2)
    (R : ℝ → ℝ) (dR : ContDiff ℝ ∞ R) (q : unitInterval → unitInterval)
    (eq : ∀ t, (q t).val = R t.val) (t : unitInterval) (ht : (q t).val < 1/8)
    (hi : 7/8 < (f.symm (g (z,q t))).2.val) :
    ambient Subtype.val Times (fun x => (f.symm (g (z,q (timeVal x)))).1) (timePt t) := by
  have h := lowerPlot hg z R dR q eq t ht
  let p : Times → Cylinder2 := fun x => f.symm (g (z,q (timeVal x)))
  have a : charts T.smooth Times (f ∘ p) (timePt t) := by
    simpa [Function.comp_def,p] using h
  exact ((hf _ (.inr hi) 1 Times p (timePt t) rfl).mpr a).1

theorem assembleArc {g : Cylinder2 ≃ₜ T.X} (hg : LowerChart T g)
    (hf : Collared (T := T) f) (z : Sphere 2)
    (R : ℝ → ℝ) (dR : ContDiff ℝ ∞ R) (pR : ∀ t, 0 < deriv R t)
    (mR : StrictMono R) (q : unitInterval → unitInterval)
    (eq : ∀ t, (q t).val = R t.val) (small : ∀ t, (q t).val < 1/8)
    (old : unitInterval → Cylinder2) (eo : ∀ t, old t = f.symm (g (z,q t)))
    (bot : ∀ t : unitInterval, t.val ≤ 1/12 → old t = (z,t))
    (mid : ∀ t : unitInterval, 1/12 ≤ t.val → 1/16 < (old t).2.val)
    (record : ∀ t : unitInterval, t.val < B → (old t).2.val < (old base).2.val)
    (low : 7/8 < (old base).2.val) (high : (old base).2.val < B)
    (H : ℝ → ℝ) (dh : SmoothNear H B) (ph : 0 < deriv H B)
    (eh : ∀ᶠ s in 𝓝 base, H s.val = (old s).2.val) :
    ∃ p, Spanning (T := T) f p := by
  have cq : Continuous q := continuous_induced_rng.mpr (by
    rw [show Subtype.val ∘ q = R ∘ Subtype.val from funext eq]
    exact dR.continuous.comp continuous_subtype_val)
  have co : Continuous old := by
    rw [funext eo]
    exact f.symm.continuous.comp (g.continuous.comp (continuous_const.prodMk cq))
  have io : Function.Injective old := by
    intro t s h
    rw [eo,eo] at h
    have E := congrArg Prod.snd (g.injective (f.symm.injective h))
    exact Subtype.ext (mR.injective ((eq t).symm.trans ((congrArg Subtype.val E).trans (eq s))))
  obtain ⟨a,b, J,la,ab,ub,cj,left,right,top,mj,D⟩ := finishHeight
    (fun t => (old t).2.val) co.snd.subtype_val low high H dh ph eh
  obtain ⟨σ,S,cs,ds,es,ls,rs,bs⟩ := freeze la ab ub
  have jb : J B = (old base).2.val := left base la.le
  have j1 : J 1 = 1 := right _ (by linarith)
  have rangeJ (t : unitInterval) : J t.val ∈ Icc (0:ℝ) 1 := by
    rcases le_total t.val B with ht|ht
    · rw [left t (ht.trans la.le)]
      exact (old t).2.property
    · have h := mj.monotoneOn (show B ∈ Ici B by simp) (show t.val ∈ Ici B from ht) ht
      have k := mj.monotoneOn (show t.val ∈ Ici B from ht)
        (show (1:ℝ) ∈ Ici B by norm_num [B]) t.property.2
      exact ⟨by linarith,by linarith⟩
  let j : unitInterval → unitInterval := fun t => ⟨_,rangeJ t⟩
  let p : unitInterval → Cylinder2 := fun t => ((old (σ t)).1,j t)
  have cp : Continuous p := (co.comp cs).fst.prodMk
    ((cj.comp continuous_subtype_val).subtype_mk _)
  have lp (t : unitInterval) (ht : t.val ≤ a) : p t = old t :=
    Prod.ext (congrArg (fun u => (old u).1) (ls t ht)) (Subtype.ext (left t ht))
  have ip : Function.Injective p := by
    have ne (s t : unitInterval) (h : s < t) : p s ≠ p t := by
      intro e
      have E : J s.val = J t.val := congrArg (fun y : Cylinder2 => y.2.val) e
      change s.val < t.val at h
      rcases le_or_gt t.val B with l|l
      · rw [lp t (by linarith),lp s (by linarith)] at e
        exact h.ne (congrArg Subtype.val (io e))
      rcases lt_or_ge s.val B with u|u
      · have v := mj (show B ∈ Ici B by simp) (show t.val ∈ Ici B from l.le) l
        linarith [left s (u.le.trans la.le),record s u]
      · exact (mj (show s.val ∈ Ici B from u) (show t.val ∈ Ici B from l.le) h).ne E
    intro s t e
    exact le_antisymm (le_of_not_gt fun h => ne _ _ h e.symm)
      (le_of_not_gt fun h => ne _ _ h e)
  refine ⟨p,cp,ip,⟨z,(old base).1,?_,?_⟩,?_,?_⟩
  · intro t ht
    rw [lp t (by unfold B at la; linarith),bot t ht]
  · intro t ht
    exact Prod.ext (congrArg (fun u => (old u).1) (rs t (by linarith)))
      (Subtype.ext (right t.val (by linarith)))
  · intro t ht hu
    change 1/16 < J t.val ∧ J t.val < 15/16
    rcases lt_or_ge t.val B with l|l
    · rw [left t (l.le.trans la.le)]
      exact ⟨mid t ht,by unfold B at high l; linarith [record t l]⟩
    · have h := mj.monotoneOn (show B ∈ Ici B by simp) (show t.val ∈ Ici B from l) l
      have k := mj.monotoneOn (show t.val ∈ Ici B from l)
        (show (11/12:ℝ) ∈ Ici B by norm_num [B]) hu
      rw [right _ ub.le] at k
      exact ⟨by linarith,by linarith⟩
  intro t ht hu
  change RegularAt T (f ∘ p) t
  rcases lt_or_ge t.val a with l|l
  · have reg : RegularAt T (fun s => g (z,q s)) t :=
      plotRegular (T := T) g (fun s => (z,q s)) t ht hu (hg _ (small t))
        (continuous_const.prodMk cq) (lowerPlot hg z R dR q eq t (small t)) R
        (dR.differentiable (by simp) _) (pR _) (Eventually.of_forall fun s => (eq s).symm)
    apply reg.congr
    filter_upwards [continuousAt_subtype_val.eventually (eventually_lt_nhds l)] with s hs
    simp [lp s hs.le,eo]
  · have bt := la.le.trans l
    have u := mj.monotoneOn (show B ∈ Ici B by simp) (show t.val ∈ Ici B from bt) bt
    have hp : 7/8 < (p t).2.val := by change 7/8 < J t.val; linarith
    have test := hf (p t) (.inr hp)
    apply plotRegular (T := T) f p t ht hu test cp _ J (D _ bt).1.diff (D _ bt).2
      (Eventually.of_forall fun _ => rfl)
    apply (test 1 Times (p ∘ timeVal) (timePt t) rfl).mp
    refine ⟨?_,(D _ bt).1.plot j (fun _ => rfl)⟩
    have highσ : 7/8 < (f.symm (g (z,q (σ t)))).2.val := by
      have v := top _ (bs t bt)
      simpa [eo] using v
    have angle := upperAngle hg hf z (R ∘ S) (dR.comp ds) (q ∘ σ)
      (fun s => (eq _).trans (congrArg R (es s))) t (small _) highσ
    change ambient Subtype.val Times (fun x => (old (σ (timeVal x))).1) (timePt t)
    simp only [eo]
    exact angle

end Join
open Join in
theorem spanningArc : spanningArcType.{u} := by
  intro T f hf
  let z := circlePoint 0
  obtain ⟨e,he,tip⟩ := moveTip (Interior.localMotion (T := T) f) z
  let g := f.trans e
  let a := fun t : unitInterval => f.symm (g (z,t))
  have ea (t) : f (a t) = g (z,t) := f.apply_symm_apply _
  have bot (t : unitInterval) (ht : t.val ≤ 1/12) : a t = (z,t) := by
    apply f.injective
    rw [ea]
    exact he.1 _ (fun h => ht.not_gt h.1)
  have hit : (a ⟨1/10,by norm_num,by norm_num⟩).2.val = 9/10 := by
    change (f.symm (e (f _))).2.val = _
    rw [tip,f.symm_apply_apply]
  have hg : LowerChart T g := he.lowerChart hf
  obtain ⟨r,rl,ru,high,recH,H,U,o,m,dH,eH,pH⟩ :=
    upperRecord (T := T) f g hf hg z a ea bot hit
  obtain ⟨R,dR,pR,mR,left,atB,last⟩ := clock r.val rl ru
  have mQ (t : unitInterval) : R t.val ∈ Icc (0:ℝ) 1 := by
    have l := mR.monotone t.property.1
    rw [left 0 (by norm_num)] at l
    exact ⟨l,(mR.monotone t.property.2).trans (by linarith)⟩
  let q := fun t : unitInterval => (⟨_,mQ t⟩ : unitInterval)
  have eq (t) : (q t).val = R t.val := rfl
  have small (t) : (q t).val < 1/8 := (mR.monotone t.property.2).trans_lt last
  have cq : Continuous q := (dR.continuous.comp continuous_subtype_val).subtype_mk _
  have qb : q base = r := Subtype.ext atB
  have strip (t : unitInterval) (l : 1/12 < t.val) (u : t.val < 1/8) :
      a t ∈ movingStrip :=
    he.strip (p := (z,t)) ⟨l,show t.val < 91/100 by linarith⟩
  have mr : R B ∈ U := by rwa [atB]
  have D : HasDerivAt (H ∘ R) (deriv H (R B) * deriv R B) B :=
    ((dH.contDiffAt (o.mem_nhds mr)).differentiableAt (by simp)).hasDerivAt.comp B
      (dR.differentiable (by simp) B).hasDerivAt
  refine assembleArc hg hf z R dR pR mR q eq small (a ∘ q) (fun _ => rfl)
    ?_ ?_ ?_ ?_ ?_ (H ∘ R)
    ⟨R ⁻¹' U,o.preimage dR.continuous,mr,dH.comp dR.contDiffOn (fun _ h => h)⟩ ?_ ?_
  · intro t ht
    change a (q t) = _
    rw [show q t = t from Subtype.ext (left _ ht)]
    exact bot _ ht
  · intro t ht
    have l := mR.monotone ht
    rw [left _ le_rfl] at l
    change 1/16 < (a (q t)).2.val
    rcases eq_or_lt_of_le (show 1/12 ≤ (q t).val from l) with h|h
    · rw [bot _ h.ge]
      change 1/16 < (q t).val
      linarith
    · exact lt_trans (by norm_num) (strip _ h (small _)).1
  · intro t ht
    simp only [Function.comp_apply,qb]
    exact recH (q t) (show R t.val < r.val by rw [← atB]; exact mR ht)
  · simpa only [Function.comp_apply,qb] using (show 7/8 < (a (q base)).2.val by rwa [qb])
  · simp only [Function.comp_apply,qb]
    exact (strip _ rl ru).2.trans (by norm_num [B])
  · rw [D.deriv,atB]
    exact mul_pos pH (pR _)
  · have h : Tendsto q (𝓝 base) (𝓝 r) := qb ▸ cq.tendsto base
    exact h.eventually eH

end JointTopology.Bands.Annulus.Planar
