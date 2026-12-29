import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HorizontalFrames
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LinearContinuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_01

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology Metric Function
universe u
namespace JointExpansions.AN19.Horizontal
set_option maxHeartbeats 800000
variable {n r : ℕ} {A : Coeff n r} {U : Set (Cn n)} {a x : Cn n} {ρ : ℝ}
open JointExpansions.AN14

lemma coord_mem (hr : 0 < ρ) (hx : x ∈ ball a ρ) (i : Fin n) :
    x i ∈ ball (a i) ρ := (dist_pi_lt_iff hr).mp hx i

lemma upd_mem (hr : 0 < ρ) (hx : x ∈ ball a ρ) (i : Fin n)
    {z : ℂ} (hz : z ∈ ball (a i) ρ) : update x i z ∈ ball a ρ := by
  apply (dist_pi_lt_iff hr).mpr
  intro j
  by_cases h : j = i
  · subst j; simpa using (mem_ball.mp hz)
  · rw [update_of_ne h]
    exact coord_mem hr hx j

lemma upd_diff (i : Fin n) :
    Differentiable ℂ (fun p : Cn n × ℂ => update p.1 i p.2) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · subst j; simpa using (differentiable_snd : Differentiable ℂ (@Prod.snd (Cn n) ℂ))
  · simp only [update_of_ne h]
    fun_prop

lemma line {f : Cn n → Cn r} (i : Fin n) (z : ℂ)
    (hd : DifferentiableAt ℂ f (update x i z)) :
    HasDerivAt (fun t => f (update x i t))
      (fderiv ℂ f (update x i z) (Pi.single i 1)) z := by
  apply hd.hasFDerivAt.comp_hasDerivAt z (f := fun t => update x i t)
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j; simpa using hasDerivAt_id' z
  · simp only [update_of_ne h, Pi.single_eq_of_ne h]
    exact hasDerivAt_const _ _

def along (A : Coeff n r) (i : Fin n) (p : Cn n × ℂ) := -A i (update p.1 i p.2)

lemma along_diff (hr : 0 < ρ) (h : ball a ρ ⊆ U) (ha : Flat A U) (i : Fin n) :
    DifferentiableOn ℂ (along A i) (ball a ρ ×ˢ ball (a i) ρ) :=
  ((ha.1 i).comp (upd_diff i).differentiableOn
    (fun _ hp => h (upd_mem hr hp.1 i hp.2))).neg

lemma eq_line (hr : 0 < ρ) (h : ball a ρ ⊆ U) (ha : Flat A U)
    (hx : x ∈ ball a ρ) (i : Fin n) {f g : ℂ → Cn r}
    (hf : ∀ z ∈ ball (a i) ρ, HasDerivAt f (along A i (x,z) (f z)) z)
    (hg : ∀ z ∈ ball (a i) ρ, HasDerivAt g (along A i (x,z) (g z)) z)
    {z : ℂ} (hz : z ∈ ball (a i) ρ) (he : f z = g z) :
    Set.EqOn f g (ball (a i) ρ) :=
  Linear.unique (A := fun t => along A i (x,t)) isOpen_ball
    (convex_ball _ _).isPreconnected
    ((along_diff hr h ha i).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx,ht⟩)) hz hf hg he

lemma extend (hr : 0 < ρ) (h : ball a ρ ⊆ U) (ha : Flat A U)
    (i : Fin n) {b : Cn n → Cn r} (hb : DifferentiableOn ℂ b (ball a ρ)) :
    ∃ f : Cn n → Cn r, DifferentiableOn ℂ f (ball a ρ) ∧
      (∀ y ∈ ball a ρ, nabla A i f y = 0) ∧
      ∀ y ∈ ball a ρ, y i = a i → f y = b y := by
  let V := ball a ρ
  let D := ball (a i) ρ
  have hd : a i ∈ D := mem_ball_self hr
  have db : DifferentiableOn ℂ (fun y => b (update y i (a i))) V :=
    hb.comp ((upd_diff i).comp (differentiable_id.prodMk (differentiable_const (a i)))).differentiableOn
      (fun _ hy => upd_mem hr hy i hd)
  obtain ⟨Y,⟨dY,eY⟩,init⟩ := Linear.disk isOpen_ball hd (along_diff hr h ha i) db
  let f := fun y : Cn n => Y (y,y i)
  have df : DifferentiableOn ℂ f V :=
    dY.comp (differentiable_id.prodMk (differentiable_apply i)).differentiableOn
      (fun _ hy => ⟨hy,coord_mem hr hy i⟩)
  refine ⟨f,df,?_,?_⟩
  · intro y hy
    have same : (fun z => f (update y i z)) =ᶠ[𝓝 (y i)] (fun z => Y (y,z)) := by
      filter_upwards [isOpen_ball.mem_nhds (coord_mem hr hy i)] with z hz
      have m := upd_mem hr hy i hz
      unfold f
      rw [update_self]
      apply eq_line hr h ha hy i (f := fun t => Y (update y i z,t))
        (g := fun t => Y (y,t)) _ (eY y hy) hd _ hz
      · intro t ht
        simpa only [along,update_idem] using eY _ m t ht
      · rw [init _ m,init _ hy,update_idem]
    have d := (line (x := y) i (y i) (f := f) (by
      rw [update_eq_self]; exact df.differentiableAt (isOpen_ball.mem_nhds hy))).unique
        ((eY y hy _ (coord_mem hr hy i)).congr_of_eventuallyEq same)
    simp only [along,update_eq_self,ContinuousLinearMap.neg_apply] at d
    unfold nabla
    rw [d]
    exact neg_add_cancel _
  · intro y hy e
    unfold f
    rw [e,init y hy,← e,update_eq_self]

lemma ode {f : Cn n → Cn r} {i : Fin n} {t : ℂ}
    (hd : DifferentiableAt ℂ f (update x i t))
    (e : nabla A i f (update x i t) = 0) :
    HasDerivAt (fun z => f (update x i z))
      (along A i (x,t) (f (update x i t))) t := by
  simpa only [along, ContinuousLinearMap.neg_apply, eq_neg_of_add_eq_zero_left e] using
    line (x := x) i t hd

lemma tangent {f g : Cn n → Cn r} {i j : Fin n} (ne : i ≠ j)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ y in 𝓝 x, y i = x i → f y = g y) :
    nabla A j f x = nabla A j g x := by
  have d := line (x := x) j (x j) (f := f) (by rwa [update_eq_self])
  have e := line (x := x) j (x j) (f := g) (by rwa [update_eq_self])
  have c : Tendsto (fun t => update x j t) (𝓝 (x j)) (𝓝 x) := by
    simpa [ContinuousAt,Function.comp_def] using ((upd_diff j).continuous.comp
      (continuous_const (y := x) |>.prodMk continuous_id)).continuousAt (x := x j)
  have q := d.unique (e.congr_of_eventuallyEq (by
    filter_upwards [c.eventually he] with t ht
    exact ht (update_of_ne ne _ _)))
  rw [update_eq_self] at q
  unfold nabla
  rw [q,he.self_of_nhds rfl]

def Slice (a : Cn n) (s : Finset (Fin n)) (x : Cn n) := ∀ j ∉ s, x j = a j

lemma freeze {s : Finset (Fin n)} {i : Fin n} (hx : Slice a (insert i s) x) :
    Slice a s (update x i (a i)) := by
  intro j hj
  by_cases e : j = i
  · subst j; simp
  · rw [update_of_ne e]; exact hx j (by simp [hj,e])

lemma solve_partial (hr : 0 < ρ) (h : ball a ρ ⊆ U) (ha : Flat A U)
    (v : Cn r) (s : Finset (Fin n)) :
    ∃ f : Cn n → Cn r, DifferentiableOn ℂ f (ball a ρ) ∧ f a = v ∧
      ∀ x ∈ ball a ρ, Slice a s x → ∀ j ∈ s, nabla A j f x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => v,differentiableOn_const _,rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,db,b0,eb⟩ := ih
    obtain ⟨f,df,ef,boundary⟩ := extend hr h ha i db
    refine ⟨f,df,(boundary a (mem_ball_self hr) rfl).trans b0,?_⟩
    intro y hy sy j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ef _ hy
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    obtain ⟨dd,comm⟩ := ha.2 _ h isOpen_ball f df
    have vanish (w) (hw : w ∈ ball a ρ) : nabla A i (nabla A j f) w = 0 := by
      rw [comm w hw i j]
      have e : nabla A i f =ᶠ[𝓝 w] (fun _ => 0) := by
        filter_upwards [isOpen_ball.mem_nhds hw] with z hz using ef z hz
      unfold nabla at *
      rw [e.fderiv_eq,ef w hw]
      simp
    have hd : a i ∈ ball (a i) ρ := mem_ball_self hr
    have m := upd_mem hr hy i hd
    have init : nabla A j f (update y i (a i)) = 0 := by
      rw [tangent (A := A) ne (df.differentiableAt (isOpen_ball.mem_nhds m))
        (db.differentiableAt (isOpen_ball.mem_nhds m)) (by
          filter_upwards [isOpen_ball.mem_nhds m] with z hz
          rw [update_self]; exact boundary z hz)]
      exact eb _ m (freeze sy) j hj
    have q := eq_line hr h ha hy i (f := fun t => nabla A j f (update y i t))
      (g := fun _ => 0) (fun t ht => ode ((dd j).differentiableAt
        (isOpen_ball.mem_nhds (upd_mem hr hy i ht))) (vanish _ (upd_mem hr hy i ht)))
      (fun t _ => by rw [map_zero]; exact hasDerivAt_const _ _) hd init (coord_mem hr hy i)
    simpa using q

lemma compare (hr : 0 < ρ) (h : ball a ρ ⊆ U) (ha : Flat A U)
    {f g : Cn n → Cn r} (hf : Parallel A (ball a ρ) f) (hg : Parallel A (ball a ρ) g)
    (hx : x ∈ ball a ρ) : f x = g x ↔ f a = g a := by
  suffices ∀ s, Slice a s x → (f x = g x ↔ f a = g a) from
    this Finset.univ (by simp [Slice])
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro hs
    rw [show x = a from funext fun j => hs j (by simp)]
  | @insert i s _ ih =>
    intro hs
    have hd : a i ∈ ball (a i) ρ := mem_ball_self hr
    rw [← ih (upd_mem hr hx i hd) (freeze hs)]
    have step {u : Cn n → Cn r} (hu : Parallel A (ball a ρ) u) (t) (ht : t ∈ ball (a i) ρ) :=
      ode (x := x) (i := i) (t := t) (hu.1.differentiableAt
        (isOpen_ball.mem_nhds (upd_mem hr hx i ht))) (hu.2 _ (upd_mem hr hx i ht) i)
    have eq {z : ℂ} := eq_line hr h ha hx i (z := z) (f := fun t => f (update x i t))
      (g := fun t => g (update x i t)) (step hf) (step hg)
    constructor
    · intro e; exact eq (coord_mem hr hx i) (by simpa) hd
    · intro e; simpa using eq hd e (coord_mem hr hx i)

lemma par_add {f g : Cn n → Cn r} (ho : IsOpen U) (hf : Parallel A U f)
    (hg : Parallel A U g) : Parallel A U (f + g) := by
  refine ⟨hf.1.add hg.1,fun y hy j => ?_⟩
  unfold nabla
  rw [fderiv_add (hf.1.differentiableAt (ho.mem_nhds hy))
    (hg.1.differentiableAt (ho.mem_nhds hy)),ContinuousLinearMap.add_apply, Pi.add_apply,
    map_add,add_add_add_comm]
  exact (congrArg₂ (· + ·) (hf.2 y hy j) (hg.2 y hy j)).trans (add_zero _)

lemma par_smul {f : Cn n → Cn r} (ho : IsOpen U) (hf : Parallel A U f) (c : ℂ) :
    Parallel A U (fun y => c • f y) := by
  refine ⟨(differentiableOn_const c).smul hf.1,fun y hy j => ?_⟩
  unfold nabla
  rw [fderiv_fun_smul (differentiableAt_const c) (hf.1.differentiableAt (ho.mem_nhds hy))]
  simpa [nabla,smul_add] using congrArg (c • ·) (hf.2 y hy j)

theorem frames : framesType := by
  classical
  intro n r A U ho ha a ma
  obtain ⟨ρ,hr,h⟩ := Metric.isOpen_iff.mp ho a ma
  have sol (v : Cn r) : ∃ f, Parallel A (ball a ρ) f ∧ f a = v := by
    obtain ⟨f,df,init,ef⟩ := solve_partial hr h ha v Finset.univ
    exact ⟨f,⟨df,fun x hx i => ef x hx (by simp [Slice]) i (by simp)⟩,init⟩
  choose Y dY init using sol
  have build (x) (hx : x ∈ ball a ρ) : ∃ T : Cn r ≃ₗ[ℂ] Cn r, ∀ v, T v = Y v x := by
    let L : Cn r →ₗ[ℂ] Cn r := {
      toFun := fun v => Y v x
      map_add' := fun u v => (compare hr h ha (dY _) (par_add isOpen_ball (dY u) (dY v)) hx).mpr
        (by simp [init])
      map_smul' := fun c v => (compare hr h ha (dY _) (par_smul isOpen_ball (dY v) c) hx).mpr
        (by simp [init]) }
    have inj : Injective L := by
      intro u v e
      simpa only [init] using (compare hr h ha (dY u) (dY v) hx).mp e
    exact ⟨LinearEquiv.ofBijective L ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,fun _ => rfl⟩
  let F := fun x => if hx : x ∈ ball a ρ then (build x hx).choose else LinearEquiv.refl ℂ _
  have val (v) : Set.EqOn (fun x => F x v) (Y v) (ball a ρ) := by
    intro x hx
    simp only [F,dif_pos hx]
    exact (build x hx).choose_spec v
  refine ⟨ρ,hr,h,F,fun v => ⟨(dY v).1.congr (val v),?_⟩,?_⟩
  · intro x hx i
    have e := (val v).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
    unfold nabla
    rw [e.fderiv_eq,val v hx]
    exact (dY v).2 x hx i
  · exact LinearEquiv.ext fun v => (val v (mem_ball_self hr)).trans (init v)

theorem transitions : transitionsType := by
  intro n r A U ho ha F G hf hg a ma
  obtain ⟨ρ,hr,h⟩ := Metric.isOpen_iff.mp ho a ma
  have sub {f} (p : Parallel A U f) : Parallel A (ball a ρ) f :=
    ⟨p.1.mono h,fun y hy => p.2 y (h hy)⟩
  filter_upwards [ball_mem_nhds a hr] with x hx
  apply LinearEquiv.ext
  intro v
  apply (G x).symm_apply_eq.mpr
  exact (compare hr h ha (sub (hf v)) (sub (hg ((G a).symm (F a v)))) hx).mpr
    ((G a).apply_symm_apply _).symm

lemma expand (T : Cn r ≃ₗ[ℂ] Cn r) (v : Cn r) :
    T v = ∑ k, v k • T (Pi.single k 1) := by
  simp only [← map_smul,← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem coordinate : coordinateType := by
  intro n r A U ho F hf f df x hx i
  let b := fun k : Fin r => (Pi.single k 1 : Cn r)
  let g := fun k (y : Cn n) => f y k • F y (b k)
  have d := df.differentiableAt (ho.mem_nhds hx)
  have dc (k : Fin r) : DifferentiableAt ℂ (fun y => f y k) x :=
    (differentiableAt_pi.mp d) k
  have db (k) := (hf (b k)).1.differentiableAt (ho.mem_nhds hx)
  have dg (k) (_ : k ∈ Finset.univ) : DifferentiableAt ℂ (g k) x :=
    (dc k).smul (db k)
  have E : (fun y => F y (f y)) = fun y => ∑ k, g k y := funext fun y => expand _ _
  rw [E, nabla, fderiv_fun_sum dg, ContinuousLinearMap.sum_apply, map_sum,
    ← Finset.sum_add_distrib,expand (F x) (fderiv ℂ f x (Pi.single i 1))]
  apply Finset.sum_congr rfl
  intro k _
  unfold g
  rw [fderiv_fun_smul (dc k) (db k), fderiv_apply d, map_smul]
  have e := (hf (b k)).2 x hx i
  unfold nabla at e
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,add_right_comm,← smul_add,e,smul_zero,zero_add,b]

section Descent
variable {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
  (C : Cover X) (U : Opens X)

def sectionGroup : AddSubgroup (Data O C U) where
  carrier := {s | Sections O C U s}
  zero_mem' := by
    constructor
    · intro i x h k
      refine ⟨U,x.property,0,fun y _ hv => ?_⟩
      exact (map_zero (TopCat.Presheaf.germ O.ring.obj U y.val hv).hom).symm
    · intro i j x h g k
      simp
  add_mem' := by
    intro s t hs ht
    constructor
    · intro i x h k
      obtain ⟨V,hv,a,ea⟩ := hs.1 i x h k
      obtain ⟨W,hw,b,eb⟩ := ht.1 i x h k
      let R := O.ring.obj
      refine ⟨V ⊓ W,⟨hv,hw⟩,R.map (V.infLELeft W).op a + R.map (V.infLERight W).op b,?_⟩
      intro y hy m
      change s i y ⟨hy⟩ k + t i y ⟨hy⟩ k = _
      rw [ea y hy m.1,eb y hy m.2, map_add (TopCat.Presheaf.germ O.ring.obj (V ⊓ W) y.val m).hom,
        TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply]
    · intro i j x h g k
      simp only [Pi.add_apply, mul_add,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (hs.2 i j x h g k) (ht.2 i j x h g k)
  neg_mem' := by
    intro s hs
    constructor
    · intro i x h k
      obtain ⟨V,hv,a,ea⟩ := hs.1 i x h k
      refine ⟨V,hv,-a,fun y hy m => ?_⟩
      exact (congrArg Neg.neg (ea y hy m)).trans
        (map_neg (TopCat.Presheaf.germ O.ring.obj V y.val m).hom a).symm
    · intro i j x h g k
      simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
      exact congrArg Neg.neg (hs.2 i j x h g k)

lemma preserves (P : OperatorSpec.operators O U) (s : Data O C U) (hs : Sections O C U s) :
    Sections O C U (act O C U P s) := by
  have reg := operator_regular O P
  constructor
  · intro i x h k
    obtain ⟨V,hv,a,ea⟩ := hs.1 i x h k
    let R := O.ring.obj
    obtain ⟨t,et⟩ := reg.2 (U.infLELeft V) (R.map (U.infLERight V).op a)
    refine ⟨U ⊓ V,⟨x.property,hv⟩,t,?_⟩
    intro y hy m
    have e := et ⟨y.val,m⟩
    rw [TopCat.Presheaf.germ_res_apply] at e
    unfold act
    rw [ea y hy m.2]
    exact e
  · intro i j x h g k
    unfold act
    rw [hs.2 i j x h g k,map_sum]
    exact Finset.sum_congr rfl fun l _ => reg.1 x _ _

def representation : OperatorSpec.operators O U →+* AddMonoid.End (sectionGroup O C U) where
  toFun P := {
    toFun := fun s => ⟨act O C U P s.val,preserves O C U P s.val s.property⟩
    map_zero' := by
      apply Subtype.ext
      funext i x h k
      exact map_zero (P.val x)
    map_add' := by
      intro s t
      apply Subtype.ext
      funext i x h k
      exact map_add (P.val x) (s.val i x h k) (t.val i x h k) }
  map_one' := by rfl
  map_mul' := by intros; rfl
  map_zero' := by
    apply AddMonoidHom.ext
    intro s
    apply Subtype.ext
    rfl
  map_add' := by intros; rfl

theorem action : actionType.{u} := by
  intro X B O C U
  refine ⟨⟨sectionGroup O C U,fun _ => Iff.rfl,representation O C U,fun _ _ => rfl⟩,?_⟩
  intro V i s hs
  refine ⟨⟨?_,fun j k x => hs.2 j k (i x)⟩,fun P => rfl⟩
  intro j x h k
  obtain ⟨W,m,a,e⟩ := hs.1 j (i x) h k
  exact ⟨W,m,a,fun y => e (i y)⟩

end Descent

lemma parallel_mono {f : Cn n → Cn r} {V : Set (Cn n)}
    (hf : Parallel A U f) (h : V ⊆ U) : Parallel A V f :=
  ⟨hf.1.mono h, fun y hy => hf.2 y (h hy)⟩

variable {X : TopCat.{u}} {B : ComplexAtlas X} (D : LocalConnection B)

lemma localGauge (i : X) :
    ∃ (V : Opens X) (F : Cn (D.dim i) → Cn (D.rank i) ≃ₗ[ℂ] Cn (D.rank i)),
      i ∈ V ∧ V ≤ D.dom i ∧ Frame (D.coeff i) ((D.chart i).val '' (V : Set X)) F := by
  let e := (D.chart i).val
  have sub : (D.dom i : Set X) ⊆ e.source := D.inside i
  obtain ⟨ρ,hr,h,F,hF,_⟩ := frames (e.isOpen_image_of_subset_source (D.dom i).isOpen sub)
    (D.flat i) (e i) ⟨i,D.center i,rfl⟩
  let W : Opens X := ⟨_,e.isOpen_inter_preimage (isOpen_ball (x := e i) (ε := ρ))⟩
  refine ⟨D.dom i ⊓ W,F,⟨D.center i,sub (D.center i),mem_ball_self hr⟩,
    inf_le_left,fun v => parallel_mono (hF v) ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hy.2.2

theorem reduction : reductionType.{u} := by
  intro X B D
  choose V F h using localGauge D
  refine ⟨V,F,h,?_⟩
  intro i j x hi hj
  let W := V i ⊓ V j
  let e := (D.chart i).val
  have wi : W ≤ D.dom i := le_trans inf_le_left (h i).2.1
  have wj : W ≤ D.dom j := le_trans inf_le_right (h j).2.1
  have sub : (W : Set X) ⊆ e.source := wi.trans (D.inside i)
  have wx : x ∈ W := ⟨hi,hj⟩
  have ho := e.isOpen_image_of_subset_source W.isOpen sub
  obtain ⟨ρ,hr,hs⟩ := Metric.isOpen_iff.mp ho (e x) ⟨x,wx,rfl⟩
  have hh : ball (e x) ρ ⊆ e '' (D.dom i : Set X) :=
    hs.trans (Set.image_mono wi)
  have ct := e.continuousOn.continuousAt (e.open_source.mem_nhds (sub wx))
  filter_upwards [W.isOpen.mem_nhds wx,ct.preimage_mem_nhds (ball_mem_nhds (e x) hr)] with y wy hy
  funext k l
  let v := (Pi.single l 1 : Cn (D.rank j))
  let u := (F i (e x)).symm (D.tr i j x (F j ((D.chart j).val x) v))
  have p := D.compatible i j W wi wj _ (parallel_mono ((h j).2.2 v)
    (Set.image_mono (show (W : Set X) ⊆ V j from fun _ hw => hw.2)))
  have q := parallel_mono ((h i).2.2 u)
    (hs.trans (Set.image_mono (show (W : Set X) ⊆ V i from fun _ hw => hw.1)))
  have eq := (compare hr hh (D.flat i) (parallel_mono p hs) q (x := e y) hy).mpr (by
    rw [e.left_inv (sub wx)]
    exact ((F i (e x)).apply_symm_apply _).symm)
  rw [e.left_inv (sub wy)] at eq
  exact congrFun ((F i (e y)).symm_apply_eq.mpr eq) k

end JointExpansions.AN19.Horizontal
