import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripDescent

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing.Cancellation
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff
namespace Descent
open Transport JointTopology.CollarComparison

variable {V K : Set Plane} {G : Plane → ℝ} {a c t : ℝ} {P Q : ℝ → Plane}

structure LiftAt (G : Plane → ℝ) (V : Set Plane) (P : ℝ → Plane) (t : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ P t
  mem : P t ∈ V
  eq : ∀ᶠ s in 𝓝 t, G (P s) = s

lemma LiftAt.value (p : LiftAt G V P t) : G (P t) = t := p.eq.self_of_nhds

lemma LiftAt.congr (p : LiftAt G V P t) (e : Q =ᶠ[𝓝 t] P) : LiftAt G V Q t :=
  ⟨p.smooth.congr_of_eventuallyEq e, e.self_of_nhds.symm ▸ p.mem,
    (e.fun_comp G).trans p.eq⟩

lemma LiftAt.regular (p : LiftAt G V P t) (d : ContDiffAt ℝ ∞ G (P t)) :
    fderiv ℝ G (P t) ≠ 0 := by
  have h := ((d.differentiableAt (by simp)).hasFDerivAt.comp t
    (p.smooth.differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq p.eq)
  intro e
  rw [e] at h
  simpa using DFunLike.congr_fun h 1


lemma regular_chart {x : Plane} (d : Nice G x) (reg : fderiv ℝ G x ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, x ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y, (e y).2 = G y := by
  obtain ⟨L,hL⟩ : ∃ L : Plane →L[ℝ] ℝ, L (tangent G x) ≠ 0 := by
    by_cases h : (tangent G x).1 = 0
    · exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,fun k => tangent_ne reg (Prod.ext h k)⟩
    exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,h⟩
  obtain ⟨D,hD⟩ := BandMap.regular_pair d (Nice.of_global L.contDiff) reg
    (by rw [coeff,L.hasFDerivAt.fderiv]; exact hL)
  obtain ⟨W,o,m,s⟩ := d
  obtain ⟨e,eq,sub,de,di⟩ := Pair.compact_chart (F := fun y => (L y,G y))
    (K := {x}) isCompact_singleton (by
      rintro _ rfl
      filter_upwards [o.eventually_mem m] with y hy
      exact L.contDiff.contDiffAt.prodMk (s.contDiffAt (o.mem_nhds hy)))
    (by rintro _ rfl; rw [hD.fderiv]; exact D.injective) (injOn_singleton _ _)
  exact ⟨e,sub rfl,de,di,fun y => by rw [eq]⟩

/-- Interpolate in a regular chart just above the junction. Both curves have
second coordinate equal to the parameter, so convex interpolation preserves it. -/
lemma splice (o : IsOpen V) (d : ContDiffOn ℝ ∞ G V)
    (p : LiftAt G V P t) (q : ∀ᶠ s in 𝓝 t, LiftAt G V Q s)
    (eq : Q t = P t) (tc : t < c) :
    ∃ R : ℝ → Plane, (∀ᶠ s in 𝓝[<] c, R s = P s) ∧
      (∀ s ≤ t, R =ᶠ[𝓝 s] Q) ∧
      ∀ s ∈ Ioo t c, LiftAt G V P s → LiftAt G V R s := by
  obtain ⟨e,m,de,di,h⟩ := regular_chart ⟨V,o,p.mem,d⟩
    (p.regular (d.contDiffAt (o.mem_nhds p.mem)))
  have n : ∀ᶠ y in 𝓝 (e (P t)), y ∈ e.target ∧ e.symm y ∈ V :=
    (e.open_target.eventually_mem (e.map_source m)).and
      ((e.continuousAt_symm (e.map_source m)).eventually
        (o.eventually_mem (by rw [e.left_inv m]; exact p.mem)))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp n
  have near : ∀ᶠ y in 𝓝 (P t), y ∈ e.source ∧ e y ∈ Metric.ball (e (P t)) r :=
    (e.open_source.eventually_mem m).and
      ((e.continuousAt m).eventually (Metric.ball_mem_nhds _ hr))
  have u := (p.smooth.continuousAt.eventually near).and
    ((q.self_of_nhds.smooth.continuousAt.eventually (show ∀ᶠ y in 𝓝 (Q t),
      y ∈ e.source ∧ e y ∈ Metric.ball (e (P t)) r by rw [eq]; exact near)).and q)
  obtain ⟨b,hb,ub⟩ := Metric.mem_nhds_iff.mp u
  obtain ⟨j,tj,jb⟩ := exists_between (lt_min (show t < t + b by linarith) tc)
  obtain ⟨i,ti,ij⟩ := exists_between tj
  let w := fun s : ℝ => Real.smoothTransition ((s-i)/(j-i))
  have dw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (by fun_prop)
  let F := fun s => w s • e (P s) + (1-w s) • e (Q s)
  let R := fun s => if s ≤ t then Q s else if j < s then P s else e.symm (F s)
  have mid (s : ℝ) (l : t ≤ s) (r' : s ≤ j) :=
    ub (show s ∈ Metric.ball t b by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;>
      linarith [(lt_min_iff.mp jb).1])
  have low (s : ℝ) (hs : s < i) : R s = Q s := by
    dsimp [R]
    split
    · rfl
    next a =>
      have v := (mid s (le_of_not_ge a) (hs.trans ij).le).2.1.1
      have z : w s = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (sub_nonneg.mpr ij.le))
      simp [not_lt.mpr (hs.trans ij).le,F,z,e.left_inv v]
  have high (s : ℝ) (hs : j < s) : R s = P s := by simp [R,hs,not_le.mpr (tj.trans hs)]
  refine ⟨R,?_,fun s hs => (gt_mem_nhds (hs.trans_lt ti) : ∀ᶠ z in 𝓝 s, z < i).mono low,?_⟩
  · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (lt_min_iff.mp jb).2)] with z hz
    exact high z hz
  rintro s ⟨ts,sc⟩ ps
  by_cases js : j < s
  · exact ps.congr ((lt_mem_nhds js : ∀ᶠ z in 𝓝 s, j < z).mono high)
  obtain ⟨⟨mp,bp⟩,⟨mq,bq⟩,qs⟩ := mid s ts.le (le_of_not_gt js)
  have bF : F s ∈ Metric.ball (e (P t)) r :=
    convex_ball _ _ bp bq (Real.smoothTransition.nonneg _)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (by ring)
  obtain ⟨mf,vf⟩ := sub bF
  have df : ContDiffAt ℝ ∞ F s :=
    (dw.contDiffAt.smul ((de.contDiffAt (e.open_source.mem_nhds mp)).comp s ps.smooth)).add
      ((contDiffAt_const.sub dw.contDiffAt).smul
        ((de.contDiffAt (e.open_source.mem_nhds mq)).comp s qs.smooth))
  have same : R =ᶠ[𝓝 s] (fun z => e.symm (F z)) := by
    filter_upwards [lt_mem_nhds ts,ps.smooth.continuousAt.eventually
      (e.open_source.eventually_mem mp)] with z hz mz
    dsimp [R]
    rw [ite_eq_right (not_le.mpr hz)]
    split
    next k =>
      have one : w z = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (sub_pos.mpr ij)).mpr (by linarith))
      simp [F,one,e.left_inv mz]
    · rfl
  apply LiftAt.congr _ same
  refine ⟨(di.contDiffAt (e.open_target.mem_nhds mf)).comp s df,vf,?_⟩
  filter_upwards [df.continuousAt.eventually (e.open_target.eventually_mem mf),ps.eq,qs.eq]
    with z mz pz qz
  rw [← h,e.right_inv mz]
  simp [F,h,pz,qz]
  ring


/-- Reachable from a prescribed upper germ, with room to descend farther. -/
def reach (G : Plane → ℝ) (V : Set Plane) (c : ℝ) (P : ℝ → Plane) : Set Plane :=
  {x | ∃ (R : ℝ → Plane) (b : ℝ), b < G x ∧ G x < c ∧ R (G x) = x ∧
    R =ᶠ[𝓝[<] c] P ∧ ∀ s ∈ Ioo b c, LiftAt G V R s}

lemma reach_mem {x : Plane} (m : x ∈ reach G V c P) : x ∈ V := by
  obtain ⟨R,b,l,h,e,_,d⟩ := m
  exact e ▸ (d _ ⟨l,h⟩).mem

lemma lower {x : Plane} (m : x ∈ reach G V c P) :
    ∃ y ∈ reach G V c P, G y < G x := by
  obtain ⟨R,b,l,h,e,a',d⟩ := m
  obtain ⟨s,bs,sx⟩ := exists_between l
  have eq := (d s ⟨bs,sx.trans h⟩).value
  exact ⟨R s,⟨R,b,by rwa [eq],by rw [eq]; exact sx.trans h,by rw [eq],a',d⟩,
    by rwa [eq]⟩

lemma descend {x : Plane} (o : IsOpen V) (d : ContDiffOn ℝ ∞ G V)
    (m : x ∈ reach G V c P) (l : a < G x) (eq : Q (G x) = x)
    (q : ∀ s ∈ Ioc a (G x), LiftAt G V Q s)
    (n : ∀ᶠ s in 𝓝 (G x), LiftAt G V Q s) :
    ∃ R : ℝ → Plane, R =ᶠ[𝓝[<] c] P ∧
      (∀ s ∈ Ioo a c, LiftAt G V R s) ∧ R =ᶠ[𝓝[>] a] Q := by
  obtain ⟨T,b,bx,xc,tx,et,dt⟩ := m
  obtain ⟨R,er,low,high⟩ := splice o d (dt _ ⟨bx,xc⟩) n (eq.trans tx.symm) xc
  refine ⟨R,EventuallyEq.trans er et,?_,(low a l.le).filter_mono nhdsWithin_le_nhds⟩
  rintro s ⟨as',sc⟩
  rcases le_or_gt s (G x) with h|h
  · exact (q s ⟨as',h⟩).congr (low s h)
  exact high s ⟨h,sc⟩ (dt s ⟨bx.trans h,sc⟩)

/-- At the lowest point of the closure, a nearby reachable point cannot
admit a smooth continuation even just to that level. -/
lemma obstruction {x y : Plane} (o : IsOpen V) (d : ContDiffOn ℝ ∞ G V)
    (minx : IsMinOn G (closure (reach G V c P)) x)
    (m : y ∈ reach G V c P) (eq : Q (G y) = y)
    (q : ∀ s ∈ Icc (G x) (G y), ∀ᶠ r in 𝓝 s, LiftAt G V Q r) : False := by
  obtain ⟨z,mz,hz⟩ := lower m
  have xy := (minx (subset_closure mz)).trans_lt hz
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp (q _ ⟨le_rfl,xy.le⟩)
  have a' : G x - b < G x := sub_lt_self _ hb
  obtain ⟨R,e,u,_⟩ := descend o d m (a'.trans xy) eq (by
    rintro s ⟨l,h⟩
    rcases le_or_gt (G x) s with k|k
    · exact (q s ⟨k,h⟩).self_of_nhds
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith) (q _ ⟨xy.le,le_rfl⟩)
  have xc := xy.trans (show G y < c by obtain ⟨_,_,_,h,_⟩ := m; exact h)
  have v := (u _ ⟨a',xc⟩).value
  have w : R (G x) ∈ reach G V c P :=
    ⟨R,_,by rw [v]; exact a',by rw [v]; exact xc,by rw [v],e,u⟩
  obtain ⟨z',mz',hz'⟩ := lower w
  exact (minx (subset_closure mz')).not_gt (hz'.trans_eq v)

/-- Keep the first coordinate fixed along a short vertical segment. The set I
allows the same argument at a side, where only interior first coordinates are allowed. -/
lemma vertical {x : Plane} (o : IsOpen V) (d : ContDiffOn ℝ ∞ G V)
    (m : x ∈ closure (reach G V c P))
    (minx : IsMinOn G (closure (reach G V c P)) x)
    (e : OpenPartialHomeomorph Plane Plane) (mx : x ∈ e.source)
    (di : ContDiffOn ℝ ∞ e.symm e.target) (h : ∀ y, (e y).2 = G y)
    (I : Set ℝ) (inside : ∀ y ∈ V, (e y).1 ∈ I)
    (n : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧ (y.1 ∈ I → e.symm y ∈ V)) : False := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp n
  have near := (e.open_source.eventually_mem mx).and
    ((e.continuousAt mx).eventually (Metric.ball_mem_nhds _ hr))
  obtain ⟨y,⟨my,by'⟩,ry⟩ := mem_closure_iff_nhds.mp m _ near
  let F := fun s : ℝ => ((e y).1,s)
  apply obstruction (Q := e.symm ∘ F) o d minx ry
  · simp [F,← h y,e.left_inv my]
  rintro s ⟨l,u⟩
  have bs : F s ∈ Metric.ball (e x) r := by
    rw [Prod.dist_eq,max_lt_iff,h,h] at by'
    have ky := by'.2
    rw [Real.dist_eq,abs_lt] at ky
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,h]
    refine ⟨by'.1,?_⟩
    change dist s (G x) < r
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ky.2]
  have df : ContDiff ℝ ∞ F := by unfold F; fun_prop
  filter_upwards [df.continuous.continuousAt.eventually (Metric.isOpen_ball.eventually_mem bs)]
    with z bz
  obtain ⟨mz,vz⟩ := sub bz
  refine ⟨(di.contDiffAt (e.open_target.mem_nhds mz)).comp z df.contDiffAt,vz (inside y (reach_mem ry)),?_⟩
  filter_upwards [df.continuous.continuousAt.eventually (e.open_target.eventually_mem mz)] with w mw
  rw [Function.comp_apply,← h,e.right_inv mw]


lemma regular_obstruction {x : Plane} (o : IsOpen V) (d : ContDiffOn ℝ ∞ G V)
    (m : x ∈ closure (reach G V c P)) (v : x ∈ V)
    (minx : IsMinOn G (closure (reach G V c P)) x) : fderiv ℝ G x = 0 := by
  by_contra reg
  obtain ⟨e,mx,de,di,h⟩ := regular_chart ⟨V,o,v,d⟩ reg
  have n : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧ e.symm y ∈ V :=
    (e.open_target.eventually_mem (e.map_source mx)).and
      ((e.continuousAt_symm (e.map_source mx)).eventually
        (o.eventually_mem (by rw [e.left_inv mx]; exact v)))
  apply vertical o d m minx e mx di h univ (fun _ _ => trivial)
  exact n.mono fun _ hy => ⟨hy.1,fun _ => hy.2⟩

structure Chart (e : OpenPartialHomeomorph Plane Plane) : Prop where
  zero : 0 ∈ e.source
  sm : ContDiffOn ℝ ∞ e e.source
  inv : ContDiffOn ℝ ∞ e.symm e.target

variable {e : OpenPartialHomeomorph Plane Plane} {x : Plane}

lemma sample (he : Chart e) (ex : e 0 = x) (o : IsOpen V) (v : x ∈ V)
    (m : x ∈ closure (reach G V c P))
    (minx : IsMinOn G (closure (reach G V c P)) x)
    {F : Plane → ℝ} (h : ∀ᶠ z in 𝓝 (0 : Plane), G (e z) = F z) :
    ∃ (r : ℝ) (z : Plane), 0 < r ∧ z ∈ Metric.ball (0:Plane) r ∧
      e z ∈ reach G V c P ∧ G x < G (e z) ∧
      ∀ w ∈ Metric.ball (0:Plane) r, w ∈ e.source ∧ e w ∈ V ∧ G (e w) = F w := by
  have n := (e.open_source.eventually_mem he.zero).and
    (((e.continuousAt he.zero).eventually (o.eventually_mem (ex.symm ▸ v : e 0 ∈ V))).and h)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp n
  have mx : x ∈ e.target := ex ▸ e.map_source he.zero
  have ix : e.symm x = 0 := by rw [← ex,e.left_inv he.zero]
  have b : Metric.ball (0:Plane) r ∈ 𝓝 (e.symm x) := ix.symm ▸ Metric.ball_mem_nhds _ hr
  obtain ⟨y,⟨my,by'⟩,ry⟩ := mem_closure_iff_nhds.mp m _
    ((e.open_target.eventually_mem mx).and ((e.continuousAt_symm mx).eventually b))
  obtain ⟨z,mz,l⟩ := lower ry
  exact ⟨r,e.symm y,hr,by',by rwa [e.right_inv my],
    by rw [e.right_inv my]; exact (minx (subset_closure mz)).trans_lt l,fun _ hw => sub hw⟩

/-- In saddle coordinates interpolate between z and its coordinate swap.
Their midpoint lies on the zero cone. The difference of squares varies linearly
on this segment, giving a smooth lift even through the critical value. -/
lemma saddle_obstruction (he : Chart e) (ex : e 0 = x) (o : IsOpen V) (v : x ∈ V)
    (d : ContDiffOn ℝ ∞ G V) (m : x ∈ closure (reach G V c P))
    (minx : IsMinOn G (closure (reach G V c P)) x)
    (h : ∀ᶠ z in 𝓝 (0 : Plane), G (e z) = G x + z.1^2 - z.2^2) : False := by
  obtain ⟨r,z,hr,bz,rz,l,sub⟩ := sample he ex o v m minx h
  have hz := (sub z bz).2.2
  let u := fun s => (s - G x) / (G (e z) - G x)
  let w : Plane := (z.2,z.1)
  let F := fun s => ((1 + u s)/2) • z + ((1 - u s)/2) • w
  have df : ContDiff ℝ ∞ F := by unfold F u; fun_prop
  have form (s : ℝ) (bs : F s ∈ Metric.ball (0:Plane) r) : G (e (F s)) = s := by
    rw [(sub _ bs).2.2]
    simp only [F,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,w]
    have q : u s * (G (e z) - G x) = s - G x := div_mul_cancel₀ _ (sub_ne_zero.mpr l.ne')
    rw [hz] at q
    linarith only [q]
  apply obstruction (Q := e ∘ F) o d minx rz
  · simp [F,u,div_self (sub_ne_zero.mpr l.ne')]
  rintro s ⟨xs,sy⟩
  have us : u s ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr xs) (sub_nonneg.mpr l.le),
    (div_le_one (sub_pos.mpr l)).mpr (by linarith)⟩
  have bw : w ∈ Metric.ball (0:Plane) r := by
    rw [Metric.mem_ball,Prod.dist_eq] at bz ⊢
    exact (max_comm _ _).trans_lt bz
  have bs : F s ∈ Metric.ball (0:Plane) r :=
    convex_ball _ _ bz bw (by linarith [us.1]) (by linarith [us.2]) (by ring)
  have near (t : ℝ) (bt : F t ∈ Metric.ball (0:Plane) r) :=
    df.continuous.continuousAt.eventually (Metric.isOpen_ball.eventually_mem bt)
  filter_upwards [near s bs] with t bt
  exact ⟨(he.sm.contDiffAt (e.open_source.mem_nhds (sub _ bt).1)).comp t df.contDiffAt,
    (sub _ bt).2.1,(near t bt).mono form⟩


def pre {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E Plane) (L : Plane ≃L[ℝ] E) :=
  L.toHomeomorph.transOpenPartialHomeomorph e

lemma pre_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : OpenPartialHomeomorph E Plane} (L : Plane ≃L[ℝ] E)
    (m : 0 ∈ f.source) (d : ContDiffOn ℝ ∞ f f.source)
    (i : ContDiffOn ℝ ∞ f.symm f.target) : Chart (pre f L) :=
  ⟨show L 0 ∈ f.source by rwa [map_zero],
    d.comp L.contDiff.contDiffOn (fun _ h => h),L.symm.contDiff.comp_contDiffOn i⟩

lemma rotation (z : Plane) {b : ℝ} (hb : 0 < b) (h : z.1^2 + z.2^2 = b^2) :
    ∃ L : Plane ≃L[ℝ] Plane, (∀ t : ℝ, L (t,0) = (t/b) • z) ∧
      ∀ p, (L p).1^2 + (L p).2^2 = p.1^2 + p.2^2 := by
  let L : Plane ≃ₗ[ℝ] Plane := {
    toFun := fun p => ((p.1*z.1-p.2*z.2)/b,(p.1*z.2+p.2*z.1)/b)
    invFun := fun p => ((p.1*z.1+p.2*z.2)/b,(-p.1*z.2+p.2*z.1)/b)
    left_inv := by
      intro p
      ext <;> dsimp <;> field_simp <;> (first | linear_combination p.1 * h | linear_combination p.2 * h)
    right_inv := by
      intro p
      ext <;> dsimp <;> field_simp <;> (first | linear_combination p.1 * h | linear_combination p.2 * h)
    map_add' := by intros; ext <;> simp <;> ring
    map_smul' := by intros; ext <;> simp <;> ring }
  refine ⟨L.toContinuousLinearEquiv,?_,?_⟩
  · intro t
    change ((t*z.1-0*z.2)/b,(t*z.2+0*z.1)/b) = _
    ext <;> simp <;> ring
  intro p
  change ((p.1*z.1-p.2*z.2)/b)^2 + ((p.1*z.2+p.2*z.1)/b)^2 = _
  field_simp
  linear_combination (p.1^2+p.2^2) * h

def Ends (G : Plane → ℝ) (V : Set Plane) (c : ℝ) (P : ℝ → Plane) (x : Plane) : Prop :=
  ∃ (M : OpenPartialHomeomorph Plane Plane) (R : ℝ → Plane), Chart M ∧ M 0 = x ∧
    (∀ᶠ z in 𝓝 (0:Plane), G (M z) = G x + z.1^2 + z.2^2) ∧
    R =ᶠ[𝓝[<] c] P ∧ (∀ s ∈ Ioo (G x) c, LiftAt G V R s) ∧
    ∀ᶠ s in 𝓝[>] (G x), R s = M (Real.sqrt (s-G x),0)

/-- Rotate the minimum chart so its positive first axis passes through
the sampled point. Splicing the radial section preserves its germ at the minimum. -/
lemma minimum_end (he : Chart e) (ex : e 0 = x) (o : IsOpen V) (v : x ∈ V)
    (d : ContDiffOn ℝ ∞ G V) (m : x ∈ closure (reach G V c P))
    (minx : IsMinOn G (closure (reach G V c P)) x)
    (h : ∀ᶠ z in 𝓝 (0 : Plane), G (e z) = G x + z.1^2 + z.2^2) : Ends G V c P x := by
  obtain ⟨r,z,hr,bz,rz,l,sub⟩ := sample he ex o v m minx h
  let b := Real.sqrt (G (e z) - G x)
  have hb : 0 < b := Real.sqrt_pos.2 (sub_pos.mpr l)
  obtain ⟨L,axis,norm⟩ := rotation z hb (by
    unfold b
    rw [Real.sq_sqrt (sub_nonneg.mpr l.le)]
    linarith [(sub z bz).2.2])
  let F := fun s => L (Real.sqrt (s-G x),0)
  have top : F (G (e z)) = z := by
    change L (b,0) = z
    rw [axis,div_self hb.ne',one_smul]
  have df (s : ℝ) (hs : G x < s) : ContDiffAt ℝ ∞ F s :=
    L.contDiff.contDiffAt.comp s (((contDiffAt_id.sub contDiffAt_const).sqrt
      (sub_ne_zero.mpr hs.ne')).prodMk contDiffAt_const)
  have formula (s : ℝ) (hs : G x < s) (bs : F s ∈ Metric.ball (0:Plane) r) :
      G (e (F s)) = s := by
    rw [(sub _ bs).2.2,add_assoc,show (F s).1^2 + (F s).2^2 =
      Real.sqrt (s-G x)^2 + 0^2 from norm _,Real.sq_sqrt (sub_nonneg.mpr hs.le)]
    ring
  have near (s : ℝ) (hs : G x < s) (bs : F s ∈ Metric.ball (0:Plane) r) :=
    (lt_mem_nhds hs : ∀ᶠ t in 𝓝 s, G x < t).and
      ((df s hs).continuousAt.eventually (Metric.isOpen_ball.eventually_mem bs))
  have lift (s : ℝ) (hs : G x < s) (bs : F s ∈ Metric.ball (0:Plane) r) :
      LiftAt G V (e ∘ F) s :=
    ⟨(he.sm.contDiffAt (e.open_source.mem_nhds (sub _ bs).1)).comp s (df s hs),
      (sub _ bs).2.1,(near s hs bs).mono fun t ht => formula t ht.1 ht.2⟩
  obtain ⟨R,er,dr,eq⟩ := descend (Q := e ∘ F) o d rz l (by simp [top]) (by
    rintro s ⟨hs,sy⟩
    apply lift s hs
    rw [show F s = _ from axis (Real.sqrt (s-G x)),Metric.mem_ball,dist_zero_right,norm_smul]
    have u : Real.sqrt (s-G x) / b ≤ 1 :=
      (div_le_one hb).mpr (Real.sqrt_le_sqrt (sub_le_sub sy le_rfl))
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg z) u).trans_lt (by simpa using bz))
    ((near _ l (by rwa [top])).mono fun t ht => lift t ht.1 ht.2)
  refine ⟨pre e L,R,pre_chart L he.zero he.sm he.inv,
    show e (L 0) = x by rwa [map_zero],?_,er,dr,eq⟩
  have n : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  filter_upwards [n.eventually h] with p hp
  change G (e (L p)) = _
  rw [hp,add_assoc,norm,add_assoc]


variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
    {C : BandChart U d v} {A : BandMap f C u} {D : Cuts A} {i : ℤ}
    {base g : Plane → ℝ} {σ : ℝ}
open Cuts

lemma side_near (s : D.Stage i base g) (hU : IsOpen U) (hf : IsEmbedding f)
    (hd : Continuous d) {z : Core d u} (mz : z ∈ D.block i) (edge : d z.val = u)
    (lo : D.t i < g (point f z)) (hi : g (point f z) < D.t (i+1)) :
    ∀ᶠ y in 𝓝 (point f z), |A.horizontal y| < u → y ∈ D.edits i := by
  have ne : z ∉ D.freePart i := fun h => h.2.1.ne edge
  have eq : g (point f z) = H A z := (s.exterior _ (D.outside_edits i hf ne)).self_of_nhds
  have l : z ∈ interior (D.upper i) := by
    by_contra n
    exact lo.ne (eq.trans (D.boundary i ⟨mz.1,n⟩)).symm
  have r : z ∉ closure (D.upper (i+1)) := fun h =>
    hi.ne (eq.trans (D.boundary _ ⟨h,fun m => mz.2 (interior_subset m)⟩))
  let j := point (d := d) (u := u) f
  have hj : IsEmbedding j := (BandMap.range_open hU hf).isEmbedding.comp IsEmbedding.subtypeVal
  have nb : (interior (D.upper i) ∩ (closure (D.upper (i+1)))ᶜ) ∈ 𝓝 z :=
    inter_mem (isOpen_interior.mem_nhds l) (isClosed_closure.isOpen_compl.mem_nhds r)
  rw [hj.toIsInducing.nhds_eq_comap] at nb
  obtain ⟨W,nw,sw⟩ := mem_comap.mp nb
  have R := A.image_region hU hf hd
  filter_upwards [nw,R.side _ ⟨z.val,z.property,rfl⟩ ⟨z.val,edge,rfl⟩] with y wy hy ly
  obtain ⟨p,mp,rfl⟩ := hy.mpr ly.le
  let q : Core d u := ⟨p,mp⟩
  obtain ⟨a,b⟩ := sw (show q ∈ j ⁻¹' W from wy)
  have lt : d p < u := lt_of_le_of_ne mp (fun e =>
    ly.ne ((R.closed _ ⟨p,mp,rfl⟩).mp ⟨p,e,rfl⟩))
  exact ⟨q,⟨⟨subset_closure (interior_subset a),fun k => b (subset_closure k)⟩,lt,
    fun k => k.2 a,fun k => b k.1⟩,rfl⟩

def signed (σ : ℝ) (g : Plane → ℝ) (y : Plane) := σ * g y

lemma side_exclude (s : D.Stage i base g) (hU : IsOpen U) (hf : IsEmbedding f)
    (hd : Continuous d)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    {z : Core d u} (mz : z ∈ D.block i) (edge : d z.val = u)
    (lo : D.t i < g (point f z)) (hi : g (point f z) < D.t (i+1))
    (sg : σ = 1 ∨ σ = -1)
    (m : point f z ∈ closure (reach (signed σ g) (D.edits i) c P))
    (minx : IsMinOn (signed σ g) (closure (reach (signed σ g) (D.edits i) c P)) (point f z)) :
    False := by
  let F := fun y => (A.horizontal y,signed σ g y)
  obtain ⟨M,em,eh⟩ := s.realize hf
  let x := point f z
  have dx : x ∈ range (Subtype.val ∘ f) := mem_range_self z.val
  have o := (BandMap.range_open hU hf).isOpen_range
  have ds : ContDiffOn ℝ ∞ (signed σ g) (range (Subtype.val ∘ f)) :=
    contDiffOn_const.mul s.smooth
  have df : ContDiffOn ℝ ∞ F (range (Subtype.val ∘ f)) := A.smooth.fst.prodMk ds
  have rank : Function.Injective (fderiv ℝ F x) := by
    have de := M.edge_rank hU hf z.val (reg _ edge) (M.fixed _ edge)
    have eq : F = fun y => ((M.map y).1,σ * (M.map y).2) := by
      funext y
      change (A.horizontal y,σ * g y) = (M.horizontal y,σ * M.level y)
      rw [eh,em]
    rw [eq]
    have der := ((M.smooth.contDiffAt (o.mem_nhds dx)).differentiableAt (by simp)).hasFDerivAt
    rw [(der.fst.prodMk (der.snd.const_mul σ)).fderiv]
    intro a b h
    apply de
    apply Prod.ext
    · have t := congrArg Prod.fst h; exact t
    exact mul_left_cancel₀ (show σ ≠ 0 by rcases sg with rfl|rfl <;> norm_num)
      (show σ * (fderiv ℝ M.map x a).2 = σ * (fderiv ℝ M.map x b).2 from congrArg Prod.snd h)
  obtain ⟨E,eq,sub,_,di⟩ := Pair.compact_chart (F := F) (K := {x}) isCompact_singleton
    (by rintro _ rfl; filter_upwards [o.eventually_mem dx] with y my
        exact df.contDiffAt (o.mem_nhds my))
    (by rintro _ rfl; exact rank) (injOn_singleton _ _)
  have mx : x ∈ E.source := sub rfl
  apply vertical (D.edits_open i hU hf hd) (ds.mono (D.edits_subset i)) m minx E mx di
    (fun y => by rw [eq]) (Ioo (-u) u)
  · rintro _ ⟨p,hp,rfl⟩
    rw [eq]
    exact abs_lt.mp (A.inside _ hp.2.1)
  have n := side_near s hU hf hd mz edge lo hi
  have k : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by
    simpa [E.left_inv mx] using (E.continuousAt_symm (E.map_source mx)).tendsto
  filter_upwards [E.open_target.eventually_mem (E.map_source mx),k.eventually n] with y my hy
  refine ⟨my,fun ly => hy ?_⟩
  have a := E.right_inv my
  rw [eq] at a
  exact abs_lt.mpr (show (F (E.symm y)).1 ∈ Ioo (-u) u by rw [← eq] at a ⊢; rw [a]; exact ly)


open Quadratic Crossing Specs.D04.C05.Morse

lemma crit_signed (sg : σ = 1 ∨ σ = -1) (h : fderiv ℝ (signed σ g) x = 0) :
    fderiv ℝ g x = 0 := by
  unfold signed at h
  rcases sg with rfl|rfl <;> simpa [signed, fderiv_fun_neg] using h

lemma interior_end (s : D.Stage i base g) (seed : D.Seed i base)
    (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (sg : σ = 1 ∨ σ = -1)
    (v' : x ∈ D.edits i)
    (m : x ∈ closure (reach (signed σ g) (D.edits i) c P))
    (minx : IsMinOn (signed σ g) (closure (reach (signed σ g) (D.edits i) c P)) x) :
    fderiv ℝ g x = 0 ∧ Ends (signed σ g) (D.edits i) c P x := by
  let G := signed σ g
  have o := D.edits_open i hU hf hd
  have ds : ContDiffOn ℝ ∞ G (D.edits i) :=
    contDiffOn_const.mul (s.smooth.mono (D.edits_subset i))
  have crit := crit_signed sg (regular_obstruction o ds m v' minx)
  refine ⟨crit,?_⟩
  obtain ⟨M,em,_⟩ := s.realize hf
  obtain ⟨z,mz,rfl⟩ := v'
  have vz : point f z ∈ D.edits i := ⟨z,mz,rfl⟩
  obtain ⟨p,E,le,m0,ex,_,de,di,q⟩ := critical_chart M hU hf hd reg
    (em.symm ▸ s.morse seed.morse) z (by
      change fderiv ℝ M.level (point f z) = 0
      rwa [em])
  rw [em] at q
  let L := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have eq (J : Plane ≃L[ℝ] Coord) :
      ∀ᶠ w in 𝓝 (0:Plane), G (pre E J w) = G (point f z) + σ * standardQuadratic p (J w) := by
    have n : Tendsto J (𝓝 0) (𝓝 0) := by simpa using J.continuous.tendsto 0
    filter_upwards [n.eventually (E.open_source.eventually_mem m0)] with w mw
    change σ * g (E (J w)) = σ * g (f z.val).val + _
    rw [q _ mw,mul_add]
  have ez (J : Plane ≃L[ℝ] Coord) : pre E J 0 = point f z := by
    change E (J 0) = _
    rw [map_zero]; exact ex
  have cases' : ∃ J : Plane ≃L[ℝ] Coord,
      (∀ w, σ * standardQuadratic p (J w) = w.1^2 + w.2^2) ∨
      (∀ w, σ * standardQuadratic p (J w) = w.1^2 - w.2^2) ∨
      (∀ w, σ * standardQuadratic p (J w) ≤ 0) := by
    have a (w : Plane) : planar w 0 = w.1 := rfl
    have b (w : Plane) : planar w 1 = w.2 := rfl
    interval_cases p <;> rcases sg with rfl|rfl
    · exact ⟨planar,.inr (.inr (fun w => by
        simp [standardQuadratic,Fin.sum_univ_two,a,b]; nlinarith [sq_nonneg w.1,sq_nonneg w.2]))⟩
    · exact ⟨planar,.inl (fun w => by simp [standardQuadratic,Fin.sum_univ_two,a,b])⟩
    · exact ⟨planar,.inr (.inl (fun w => by simpa using form w.1 w.2))⟩
    · exact ⟨L.trans planar,.inr (.inl (fun w => by
        change -1 * standardQuadratic 1 (planar (w.2,w.1)) = _
        rw [form]; ring))⟩
    · exact ⟨planar,.inl (fun w => by simp [standardQuadratic,Fin.sum_univ_two,a,b])⟩
    · exact ⟨planar,.inr (.inr (fun w => by
        simp [standardQuadratic,Fin.sum_univ_two,a,b]; nlinarith [sq_nonneg w.1,sq_nonneg w.2]))⟩
  obtain ⟨J,hJ⟩ := cases'
  have he := pre_chart J m0 de di
  rcases hJ with pos|sad|neg
  · apply minimum_end he (ez J) o vz ds m minx
    filter_upwards [eq J] with w hw
    rw [hw,pos,add_assoc]
  · exfalso
    apply saddle_obstruction he (ez J) o vz ds m minx
    filter_upwards [eq J] with w hw
    rw [hw,sad,add_sub_assoc]
  obtain ⟨r,w,_,bw,_,l,sub⟩ := sample he (ez J) o vz m minx (eq J)
  exact False.elim (l.not_ge (((sub _ bw).2.2).trans_le (add_le_of_nonpos_right (neg w))))


variable {W : Set Plane}

lemma along {R : ℝ → Plane} (o : IsOpen W)
    (sub : ∀ y ∈ V, G y < c → y ∈ W)
    (l : ∀ s ∈ Ioo a c, LiftAt G V R s) (ht : t ∈ Ioo a c) :
    ∀ᶠ s in 𝓝[<] c, JoinedIn W (R t) (R s) := by
  have d : ContinuousOn R (Ioo a c) :=
    fun s hs => (l s hs).smooth.continuousAt.continuousWithinAt
  have w : R '' Ioo a c ⊆ W := by
    rintro _ ⟨s,hs,rfl⟩
    exact sub _ (l s hs).mem (by rw [(l s hs).value]; exact hs.2)
  filter_upwards [Ioo_mem_nhdsLT_of_mem (show c ∈ Ioc a c from ⟨ht.1.trans ht.2,le_rfl⟩)]
    with s hs
  exact join_piece o (isPreconnected_Ioo.image _ d) w ⟨t,ht,rfl⟩ ⟨s,hs,rfl⟩

lemma joined (o : IsOpen W) (sub : ∀ y ∈ V, G y < c → y ∈ W)
    (r : x ∈ reach G V c P) :
    ∀ᶠ s in 𝓝[<] c, JoinedIn W x (P s) := by
  obtain ⟨R,b,l,h,e,k,d⟩ := r
  filter_upwards [along o sub d ⟨l,h⟩,k] with s hs eq
  rwa [e,eq] at hs

lemma joined_limit (o : IsOpen W) (sub : ∀ y ∈ V, G y < c → y ∈ W)
    (r : x ∈ closure (reach G V c P)) (w : x ∈ W) :
    ∀ᶠ s in 𝓝[<] c, JoinedIn W x (P s) := by
  obtain ⟨y,hy,ry⟩ := mem_closure_iff.mp r _ (o.pathComponentIn x) (JoinedIn.refl w)
  filter_upwards [joined o sub ry] with s hs
  exact (show JoinedIn W x y from hy).trans hs

lemma nonempty_reach (start : ∀ᶠ s in 𝓝[<] c, LiftAt G V P s) :
    (reach G V c P).Nonempty := by
  obtain ⟨b,l,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp start
  obtain ⟨s,bs,sc⟩ := exists_between (show b < c from l)
  have eq := (show LiftAt G V P s from h ⟨bs,sc⟩).value
  exact ⟨P s,P,b,by rwa [eq],by rwa [eq],by rw [eq],EventuallyEq.rfl,fun _ k => h k⟩

structure Bottom (G : Plane → ℝ) (V : Set Plane) (c : ℝ) (P : ℝ → Plane) (x : Plane) : Prop where
  mem : x ∈ closure (reach G V c P)
  least : IsMinOn G (closure (reach G V c P)) x
  lt : G x < c

lemma exists_bottom (start : ∀ᶠ s in 𝓝[<] c, LiftAt G V P s)
    (k : IsCompact K) (v' : V ⊆ K) (d : ContinuousOn G K) :
    ∃ x ∈ K, Bottom G V c P x := by
  have sub : closure (reach G V c P) ⊆ K :=
    closure_minimal (fun _ h => v' (reach_mem h)) k.isClosed
  have ne := nonempty_reach start
  obtain ⟨x,m,h⟩ := (k.of_isClosed_subset isClosed_closure sub).exists_isMinOn
    ne.closure (d.mono sub)
  obtain ⟨y,ry⟩ := ne
  refine ⟨x,sub m,m,h,(h (subset_closure ry)).trans_lt ?_⟩
  obtain ⟨_,_,_,l,_⟩ := ry
  exact l

lemma Bottom.below (b : Bottom G V c P x) {t : ℝ} (lt : G x < t)
    (d : ContinuousAt G x) :
    ∃ (l : ℝ) (L : ℝ → Plane), l < t ∧ L =ᶠ[𝓝[<] c] P ∧
      ∀ s ∈ Ico l c, LiftAt G V L s := by
  obtain ⟨y,hy,ry⟩ := mem_closure_iff_nhds.mp b.mem _ (d (gt_mem_nhds lt))
  obtain ⟨R,a,l,h,e,k,dr⟩ := ry
  exact ⟨G y,R,hy,k,fun s hs => dr s ⟨l.trans_le hs.1,hs.2⟩⟩


def arm (S : OpenPartialHomeomorph Plane Plane) (c ε s : ℝ) :=
  S (ε * Real.sqrt (c-s),0)

structure Fork (G : Plane → ℝ) (c : ℝ) (S : OpenPartialHomeomorph Plane Plane) extends Chart S where
  form : ∀ᶠ z in 𝓝 (0:Plane), G (S z) = c - z.1^2 + z.2^2
  sep : ¬ ∀ᶠ s in 𝓝[<] c, JoinedIn {y | G y < c} (arm S c 1 s) (arm S c (-1) s)

lemma Fork.start (k : Fork G c e) (o : IsOpen V) (m : e 0 ∈ V)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ s in 𝓝[<] c, LiftAt G V (arm e c ε) s := by
  let F := fun s => (ε * Real.sqrt (c-s), (0:ℝ))
  have n : Tendsto F (𝓝 c) (𝓝 0) := by
    have d : Continuous F := by unfold F; fun_prop
    rw [← show F c = (0:Plane) by ext <;> simp [F]]; exact d.tendsto c
  have j := n.eventually ((e.open_source.eventually_mem k.zero).and
    ((e.continuousAt k.zero).eventually (o.eventually_mem m)))
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp k.form
  filter_upwards [self_mem_nhdsWithin, j.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (n (Metric.ball_mem_nhds _ hb))] with s hs ms bs
  have l : s < c := hs
  have df : ContDiffAt ℝ ∞ F s :=
    (contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).sqrt
      (sub_ne_zero.mpr l.ne'))).prodMk contDiffAt_const
  refine ⟨(k.sm.contDiffAt (e.open_source.mem_nhds ms.1)).comp s df,ms.2,?_⟩
  change F s ∈ Metric.ball (0:Plane) b at bs
  filter_upwards [df.continuousAt.eventually (Metric.isOpen_ball.eventually_mem bs),
    gt_mem_nhds l] with r br hr
  change G (e (F r)) = _
  rw [show G (e (F r)) = _ from sub br]
  have eq : ε^2 = 1 := by rcases hε with rfl|rfl <;> norm_num
  simp [F,mul_pow,eq,Real.sq_sqrt (sub_nonneg.mpr (show r < c from hr).le)]

lemma Fork.flip (k : Fork G c e) :
    ∃ S, Fork G c S ∧ S 0 = e 0 ∧ arm S c 1 = arm e c (-1) ∧
      arm S c (-1) = arm e c 1 := by
  let L : Plane ≃L[ℝ] Plane := (LinearIsometryEquiv.neg ℝ (E := Plane)).toContinuousLinearEquiv
  have p : arm (pre e L) c 1 = arm e c (-1) := by
    funext s
    change e (-(1 * Real.sqrt (c-s),(0:ℝ))) = _
    simp [arm]
  have q : arm (pre e L) c (-1) = arm e c 1 := by
    funext s
    change e (-(-1 * Real.sqrt (c-s),(0:ℝ))) = _
    simp [arm]
  refine ⟨pre e L,⟨pre_chart L k.zero k.sm k.inv,?_,?_⟩,
    show e (L 0) = _ by rw [map_zero],p,q⟩
  · have n : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [n.eventually k.form] with z hz
    change G (e (L z)) = _
    rw [hz]
    change c - (-z).1^2 + (-z).2^2 = _
    simp
  · rw [p,q]
    intro h
    apply k.sep
    filter_upwards [h] with s hs
    exact hs.symm

lemma choose_fork (sad : SaddleAt g x) :
    ∃ (σ : ℝ) (S : OpenPartialHomeomorph Plane Plane), (σ = 1 ∨ σ = -1) ∧
      S 0 = x ∧ Fork (signed σ g) (signed σ g x) S := by
  obtain ⟨E,m,rfl,de,di,q⟩ := sad
  have alt := frequently_or_distrib.mp (saddle E m de di q).frequently
  have n (c : ℝ) : Tendsto (fun r : ℝ => c - r^2) (𝓝[>] 0) (𝓝[<] c) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have d : Continuous (fun r : ℝ => c - r^2) := by fun_prop
      simpa using (d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_lt_self c (sq_pos_of_pos (show 0 < r from hr))
  rcases alt with asc|desc
  · refine ⟨-1,pre E planar,.inr rfl,show E (planar 0) = _ by rw [map_zero],
      pre_chart planar m de di,?_,?_⟩
    · have t : Tendsto planar (𝓝 0) (𝓝 0) := by simpa using planar.continuous.tendsto 0
      filter_upwards [t.eventually (E.open_source.eventually_mem m)] with z mz
      change -1 * g (E (planar z)) = -1 * g (E 0) - _ + _
      rw [q _ mz,show standardQuadratic 1 (planar z) = _ from form z.1 z.2]
      ring
    intro h
    have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,pr,j⟩ := (asc.and_eventually (pos.and ((n _).eventually h))).exists
    apply hr
    simp only [arm, sub_sub_cancel, Real.sqrt_sq (show 0 ≤ r from le_of_lt pr),
      one_mul,neg_one_mul] at j
    exact j.mono (fun y hy => by simpa [signed] using hy)
  let L := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans planar
  refine ⟨1,pre E L,.inl rfl,show E (L 0) = _ by rw [map_zero],
    pre_chart L m de di,?_,?_⟩
  · have t : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [t.eventually (E.open_source.eventually_mem m)] with z mz
    change 1 * g (E (L z)) = 1 * g (E 0) - _ + _
    rw [q _ mz,show standardQuadratic 1 (L z) = _ from form z.2 z.1]
    ring
  intro h
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,pr,j⟩ := (desc.and_eventually (pos.and ((n _).eventually h))).exists
  apply hr
  simp only [arm, sub_sub_cancel, Real.sqrt_sq (show 0 ≤ r from le_of_lt pr),
    one_mul,neg_one_mul] at j
  exact j.mono (fun y hy => by simpa [signed] using hy)


lemma sign_eq {a b : ℝ} (sg : σ = 1 ∨ σ = -1) (h : σ * a = b) :
    a = σ * b := by rw [← h]; rcases sg with rfl|rfl <;> ring

lemma cut_order (sg : σ = 1 ∨ σ = -1) {a : ℝ} (m : a ∈ Ioo (D.t i) (D.t (i+1))) :
    ∃ j, (j = i ∨ j = i+1) ∧ OrdConnected {r | σ * r < σ * a} ∧
      σ * D.t j < σ * a ∧
      (∀ k, k = i ∨ k = i+1 → σ * D.t k < σ * a → k = j) ∧
      ∀ b, σ * D.t j < σ * b → σ * b < σ * a → b ∈ Ioo (D.t i) (D.t (i+1)) := by
  rcases sg with rfl|rfl
  · refine ⟨i,.inl rfl,by simpa [Iio] using (ordConnected_Iio (a := a)),
      by simpa using m.1,?_,?_⟩
    · rintro k (rfl|rfl) h
      · rfl
      linarith [m.2]
    intro b l h
    constructor <;> linarith [m.2]
  refine ⟨i+1,.inr rfl,by simpa [Ioi] using (ordConnected_Ioi (a := a)),
    by simpa using m.2,?_,?_⟩
  · rintro k (rfl|rfl) h
    · linarith [m.1]
    rfl
  intro b l h
  constructor <;> linarith [m.1]

lemma inside_of_bounds (s : D.Stage i base g) (hU : IsOpen U) (hf : IsEmbedding f)
    (hd : Continuous d)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (sg : σ = 1 ∨ σ = -1)
    (mx : x ∈ point f '' D.block i)
    (b : Bottom (signed σ g) (D.edits i) c P x)
    (bounds : g x ∈ Ioo (D.t i) (D.t (i+1))) : x ∈ D.edits i := by
  obtain ⟨z,mz,rfl⟩ := mx
  by_contra n
  have ne : z ∉ D.freePart i := fun h => n ⟨z,h,rfl⟩
  have eq : g (point f z) = H A z := (s.exterior _ (D.outside_edits i hf ne)).self_of_nhds
  apply ne
  refine ⟨mz,lt_of_le_of_ne z.property (fun h =>
    side_exclude s hU hf hd reg mz h bounds.1 bounds.2 sg b.mem b.least),
    fun h => bounds.1.ne (eq.trans (D.boundary i h)).symm,
    fun h => bounds.2.ne (eq.trans (D.boundary _ h))⟩

lemma separated {S : OpenPartialHomeomorph Plane Plane}
    (k : Fork G c S) (o : IsOpen W) (sub : ∀ y ∈ V, G y < c → y ∈ W)
    (w : W ⊆ {y | G y < c}) {y : Plane}
    (rx : x ∈ closure (reach G V c (arm S c 1))) (wx : x ∈ W)
    (ry : y ∈ closure (reach G V c (arm S c (-1)))) (wy : y ∈ W) :
    ¬ JoinedIn W x y := by
  intro j
  apply k.sep
  filter_upwards [joined_limit o sub rx wx,joined_limit o sub ry wy] with s a b
  exact (a.symm.trans (j.trans b)).mono w


lemma disjoint_arms {S : OpenPartialHomeomorph Plane Plane}
    (k : Fork G c S) (o : IsOpen W) (sub : ∀ y ∈ V, G y < c → y ∈ W)
    (w : W ⊆ {y | G y < c}) {l m : ℝ} (lm : l < m)
    {L R : ℝ → Plane}
    (el : L =ᶠ[𝓝[<] c] arm S c (-1)) (er : R =ᶠ[𝓝[<] c] arm S c 1)
    (dl : ∀ s ∈ Ico l c, LiftAt G V L s) (dr : ∀ s ∈ Ioo m c, LiftAt G V R s) :
    Disjoint (L '' Ico l c) (R '' Ioo m c) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
  have ab : a = b := (dl a ha).value.symm.trans ((congrArg G eq.symm).trans (dr b hb).value)
  subst b
  have la := lm.trans hb.1
  have l' (s) (hs : s ∈ Ioo l c) := dl s ⟨hs.1.le,hs.2⟩
  apply k.sep
  filter_upwards [along o sub l' ⟨la,ha.2⟩,along o sub dr hb,el,er] with t u v p q
  rw [← p,← q]
  rw [eq] at v
  exact (v.symm.trans u).mono w

/-- If both limits were exterior, boundary_join would connect them below
the saddle. An exterior limit cannot lie above an interior one, by the side
argument and the cut bounds. Equal interior heights would force the two
limits to coincide, again contradicting separation. -/
lemma ordered (s : D.Stage i base g) (seed : D.Seed i base)
    (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (pos : 0 < u)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (sg : σ = 1 ∨ σ = -1) {z : Plane} (vz : z ∈ D.edits i)
    {S : OpenPartialHomeomorph Plane Plane} (sz : S 0 = z)
    (k : Fork (signed σ g) (signed σ g z) S)
    {y : Plane} (mx : x ∈ point f '' D.block i) (my : y ∈ point f '' D.block i)
    (bx : Bottom (signed σ g) (D.edits i) (signed σ g z) (arm S (signed σ g z) 1) x)
    (by' : Bottom (signed σ g) (D.edits i) (signed σ g z) (arm S (signed σ g z) (-1)) y)
    (le : signed σ g y ≤ signed σ g x) : Branches g (D.edits i) z := by
  let G := signed σ g
  let U' := range (Subtype.val ∘ f)
  let W := Pass.below U' G (G z)
  have ds : ContDiffOn ℝ ∞ G U' := contDiffOn_const.mul s.smooth
  have op : IsOpen U' := (BandMap.range_open hU hf).isOpen_range
  have ow : IsOpen W := Pass.op op ds.continuousOn _
  have sub (p) (hp : p ∈ D.edits i) (l : G p < G z) : p ∈ W :=
    ⟨D.edits_subset i hp,l⟩
  have incl : point f '' D.block i ⊆ U' := by
    rintro _ ⟨p,_,rfl⟩
    exact mem_range_self p.val
  have wx : x ∈ W := ⟨incl mx,bx.lt⟩
  have wy : y ∈ W := ⟨incl my,by'.lt⟩
  have sep := separated k ow sub inter_subset_right bx.mem wx by'.mem wy
  have bounds := s.range_bounds seed hU hf hd reg
  obtain ⟨j,hj,ord,low,unique,between⟩ := cut_order sg (bounds vz)
  have vx : x ∈ D.edits i := by
    by_contra nx
    have ny : y ∉ D.edits i := by
      intro vy
      have ly : σ * D.t j < G y := by
        have lo := (bounds vy).1
        have hi := (bounds vy).2
        have a := (bounds vz).1
        have b := (bounds vz).2
        unfold G signed
        rcases hj with rfl|rfl <;> rcases sg with rfl|rfl <;> linarith
      exact nx (inside_of_bounds s hU hf hd reg sg mx bx (between _ (ly.trans_le le) bx.lt))
    have ext (p) (n : p ∉ D.freePart i) :
        point f p ∈ W ↔ H A p ∈ {r | σ * r < σ * g z} := by
      have e' : g (point f p) = H A p := (s.exterior _ (D.outside_edits i hf n)).self_of_nhds
      change (_ ∧ σ * g (point f p) < σ * g z) ↔ _
      rw [and_iff_right (show point f p ∈ U' from mem_range_self p.val),e']
      rfl
    obtain ⟨a,ma,rfl⟩ := mx
    obtain ⟨b,mb,rfl⟩ := my
    exact sep (boundary_join hf pos ow hj ord low unique ext ma mb
      (fun m => nx ⟨a,m,rfl⟩) (fun m => ny ⟨b,m,rfl⟩) wx wy)
  obtain ⟨cx,M,R,hm,em,formM,er,dr,bot⟩ := interior_end s seed hU hf hd reg sg vx bx.mem bx.least
  have lt : G y < G x := by
    refine lt_of_le_of_ne le ?_
    intro eq
    have same : g y = g x := mul_left_cancel₀
      (show σ ≠ 0 by rcases sg with rfl|rfl <;> norm_num) eq
    have vy := inside_of_bounds s hU hf hd reg sg my by' (same.symm ▸ bounds vx)
    have cy := (interior_end s seed hU hf hd reg sg vy by'.mem by'.least).1
    have e' := s.distinct seed.distinct y my cy x mx cx same
    exact sep (e' ▸ JoinedIn.refl wy)
  obtain ⟨l,L,lm,el,dl⟩ := by'.below lt (ds.continuousOn.continuousAt (op.mem_nhds (incl my)))
  refine ⟨σ,l,G x,G z,S,M,L,R,sg,lm,bx.lt,k.zero,k.sm,k.inv,hm.zero,hm.sm,hm.inv,sz,
    sz.symm ▸ vz,em.symm ▸ vx,?_,?_,?_,?_,disjoint_arms k ow sub inter_subset_right lm el er dl dr,
    ?_,?_,bot⟩
  · filter_upwards [k.form] with p hp
    exact sign_eq sg hp
  · filter_upwards [formM] with p hp
    exact sign_eq sg hp
  · intro t ht
    exact ⟨(dl t ht).smooth,(dl t ht).mem,(dl t ht).eq.mono fun _ h => sign_eq sg h⟩
  · intro t ht
    exact ⟨(dr t ht).smooth,(dr t ht).mem,(dr t ht).eq.mono fun _ h => sign_eq sg h⟩
  · simpa [EventuallyEq,arm,G] using el
  · simpa [EventuallyEq,arm,G] using er


end Descent

open Descent

/-- Descend from the two separated half-axes, reversing the height if necessary.
The branch with the higher limiting height ends at an interior minimum. -/
theorem stage_descent :
  ∀ {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ} {C : BandChart U d v}
    (A : BandMap f C u), IsOpen U → IsEmbedding f → Continuous d → 0 < u →
    (∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
    Tilt.MorseOn A.level (range (Subtype.val ∘ f)) →
    Tilt.Distinct A.level (range (Subtype.val ∘ f)) →
    ∀ (D : Cuts A) (i : ℤ) (base : Plane → ℝ), D.Seed i base →
    ∀ g, D.Stage i base g → (D.remaining i g).Nonempty →
      ∀ x ∈ D.remaining i g, SaddleAt g (Cuts.point f x) →
        Branches g (D.edits i) (Cuts.point f x) := by
  intro U B f d u v C A hU hf hd pos reg _ _ D i base seed g s _ p mp sad
  let z := Cuts.point f p
  have vz : z ∈ D.edits i := ⟨p,(s.critical_bounds seed hU hf reg mp).1,rfl⟩
  obtain ⟨σ,S,sg,sz,k⟩ := choose_fork sad
  let G := signed σ g
  let K := Cuts.point f '' D.block i
  have compact : IsCompact K := (D.compact i).image
    ((BandMap.range_open hU hf).continuous.comp continuous_subtype_val)
  have sub : D.edits i ⊆ K := image_mono fun _ h => h.1
  have cont : ContinuousOn G K := continuousOn_const.mul
    (s.smooth.continuousOn.mono (by rintro _ ⟨a,_,rfl⟩; exact mem_range_self a.val))
  have start := k.start (D.edits_open i hU hf hd) (sz.symm ▸ vz)
  obtain ⟨x,mx,bx⟩ := exists_bottom (start 1 (.inl rfl)) compact sub cont
  obtain ⟨y,my,by'⟩ := exists_bottom (start (-1) (.inr rfl)) compact sub cont
  rcases le_total (G y) (G x) with le|le
  · exact ordered s seed hU hf hd pos reg sg vz sz k mx my bx by' le
  obtain ⟨T,kt,eq,l,r⟩ := k.flip
  exact ordered s seed hU hf hd pos reg sg vz (eq.trans sz) kt my mx
    (by rw [l]; exact by') (by rw [r]; exact bx) le

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing.Cancellation
