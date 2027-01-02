import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripSaddle

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing.Cancellation
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff
open Transport JointTopology.CollarComparison Metric

namespace Pass
variable {W : Set Plane} {g : Plane → ℝ} {x : Plane}

def Strict (g : Plane → ℝ) (x : Plane) := ∀ᶠ y in 𝓝 x, y ≠ x → g x < g y

lemma lower_min (m : Strict g x) : Lower W g x := by
  intro p h
  filter_upwards [m] with y hy l
  rwa [show y = x from by_contra fun n => (hy n).not_ge l]

lemma capture (o : IsOpen W) (c : ContinuousOn g W) {p : Plane}
    (a : x ∈ closure (pathComponentIn (below W g (g x)) p))
    {K : Set Plane} (k : IsPreconnected K) (s : K ⊆ below W g (g x))
    (n : ∀ᶠ y in 𝓝 x, g y < g x → y ∈ K) :
    K ⊆ pathComponentIn (below W g (g x)) p := by
  obtain ⟨z,hz,mz⟩ := (mem_closure_iff_frequently.mp a).and_eventually n |>.exists
  exact fun _ m => (show JoinedIn _ p z from hz).trans
    (join_piece (op o c _) k s (mz (pathComponentIn_subset hz).2) m)

lemma lower_max (o : IsOpen W) (c : ContinuousOn g W) (m : x ∈ W)
    (h : Strict (-g) x) : Lower W g x := by
  intro p a
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem m).and h)
  let e : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.univBall x r
  have es (y) : y ∈ e.source := by simp [e]
  have et : e.target = ball x r := OpenPartialHomeomorph.univBall_target x hr
  have ez : e 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r
  have rk : 1 < Module.rank ℝ Plane := by
    change 1 < Module.rank ℝ (ℝ × ℝ)
    simp; simpa only [one_add_one_eq_two] using Cardinal.one_lt_two
  have conn := (isConnected_compl_singleton_of_one_lt_rank rk 0).isPreconnected.image e
    (e.continuousOn.mono (fun y _ => es y))
  have inc (y) (my : y ∈ ball x r) (ne : y ≠ x) : y ∈ e '' {0}ᶜ := by
    rw [← et] at my
    refine ⟨e.symm y,fun eq => ne ?_,e.right_inv my⟩
    exact (e.right_inv my).symm.trans ((congrArg e (show e.symm y = 0 from eq)).trans ez)
  have sub : e '' {0}ᶜ ⊆ below W g (g x) := by
    rintro _ ⟨y,ny,rfl⟩
    have t := b (show e y ∈ ball x r by rw [← et]; exact e.map_source (es y))
    exact ⟨t.1,neg_lt_neg_iff.mp (t.2 fun eq => ny (e.injOn (es y) (es 0) (eq.trans ez.symm)))⟩
  have cap := capture o c a conn sub (by
    filter_upwards [ball_mem_nhds x hr] with y hy l
    exact inc y hy (fun eq => l.ne (congrArg g eq)))
  filter_upwards [ball_mem_nhds x hr] with y hy _
  by_cases eq : y = x
  · rwa [eq]
  exact subset_closure (cap (inc y hy eq))

lemma lower_regular (o : IsOpen W) (c : ContDiffOn ℝ ∞ g W) (m : x ∈ W)
    (n : fderiv ℝ g x ≠ 0) : Lower W g x := by
  obtain ⟨q,dq,hq⟩ : ∃ q : Plane → ℝ, ContDiff ℝ ∞ q ∧ coeff g q x ≠ 0 := by
    by_cases h : (tangent g x).1 = 0
    · refine ⟨Prod.snd,contDiff_snd,?_⟩
      rw [coeff,hasFDerivAt_snd.fderiv]
      exact fun e => tangent_ne n (Prod.ext h e)
    refine ⟨Prod.fst,contDiff_fst,?_⟩
    rw [coeff,hasFDerivAt_fst.fderiv]
    exact h
  obtain ⟨L,dL⟩ := BandMap.regular_pair ⟨W,o,m,c⟩ (Nice.of_global dq) n hq
  let F (y : Plane) := (q y,g y)
  have d : ContDiffAt ℝ ∞ F x := dq.contDiffAt.prodMk (c.contDiffAt (o.mem_nhds m))
  have nn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := d.toOpenPartialHomeomorph F dL nn
  have mx : x ∈ e.source := d.mem_toOpenPartialHomeomorph_source dL nn
  have mt := e.map_source mx
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp ((e.open_target.eventually_mem mt).and
    ((e.symm.continuousAt mt).eventually (o.eventually_mem (by rwa [e.left_inv mx]))))
  let K := ball (e x) r ∩ {z : Plane | z.2 < g x}
  have k : IsPreconnected K := ((convex_ball (e x) r).inter
    (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear _)).isPreconnected
  have s : e.symm '' K ⊆ below W g (g x) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨(b hz.1).2,?_⟩
    change (e (e.symm z)).2 < g x
    rw [e.right_inv (b hz.1).1]
    exact hz.2
  intro p a
  have ev := (e.open_source.eventually_mem mx).and
    ((e.continuousAt mx).eventually (ball_mem_nhds (e x) hr))
  have cap := capture o c.continuousOn a
    (k.image e.symm (e.symm.continuousOn.mono (fun _ h => (b h.1).1))) s (by
      filter_upwards [ev] with y hy l
      exact ⟨e y,⟨hy.2,l⟩,e.left_inv hy.1⟩)
  filter_upwards [ev] with y hy l
  let j (t : ℝ) : Plane := ((e y).1,t)
  have cy : ContinuousAt j (g y) := by unfold j; fun_prop
  have lim : Tendsto (e.symm ∘ j) (𝓝[<] (g y)) (𝓝 y) := by
    have t := (e.symm.continuousAt (e.map_source hy.1)).tendsto.comp cy.tendsto
    rw [e.left_inv hy.1] at t
    exact t.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_frequently_of_tendsto _ lim
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, (cy.eventually (isOpen_ball.eventually_mem
    (show j (g y) ∈ ball (e x) r from hy.2))).filter_mono nhdsWithin_le_nhds] with t ht bt
  exact cap ⟨j t,⟨bt,lt_of_lt_of_le ht l⟩,rfl⟩

end Pass

open Quadratic Specs.D04.C05.Morse Pass

private lemma definite {g : Plane → ℝ} {x : Plane} {p : ℕ}
    (e : OpenPartialHomeomorph Coord Plane) (mz : 0 ∈ e.source) (ez : e 0 = x)
    (form : ∀ y ∈ e.source, g (e y) = g x + standardQuadratic p y)
    (cases : p = 0 ∨ p = 2) : Strict g x ∨ Strict (-g) x := by
  have ev : ∀ᶠ y in 𝓝 x, y ≠ x →
      (p = 0 → g y < g x) ∧ (p = 2 → g x < g y) := by
    have mx : x ∈ e.target := ez ▸ e.map_source mz
    filter_upwards [e.open_target.eventually_mem mx] with y my ne
    have nz : e.symm y ≠ 0 := fun h =>
      ne ((e.right_inv my).symm.trans ((congrArg e h).trans ez))
    have pos : 0 < (e.symm y 0)^2 + (e.symm y 1)^2 := by
      by_cases h : e.symm y 0 = 0
      · have n : e.symm y 1 ≠ 0 := fun h' => nz (by
          ext i; fin_cases i <;> assumption)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero n)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    have a := form _ (e.map_target my)
    rw [e.right_inv my] at a
    constructor <;> intro hp <;> subst p <;>
      simp [standardQuadratic,Fin.sum_univ_two] at a <;> linarith
  rcases cases with h|h
  · exact Or.inr (ev.mono fun _ a n => neg_lt_neg ((a n).1 h))
  exact Or.inl (ev.mono fun _ a n => (a n).2 h)

private lemma lower_all {W : Set Plane} {g : Plane → ℝ} {x : Plane}
    (o : IsOpen W) (c : ContDiffOn ℝ ∞ g W) (m : x ∈ W)
    (h : fderiv ℝ g x = 0 → Strict g x ∨ Strict (-g) x) :
    Lower W g x ∧ Lower W (-g) x := by
  by_cases n : fderiv ℝ g x = 0
  · rcases h n with a|a
    · exact ⟨lower_min a, lower_max o c.neg.continuousOn m (by rwa [neg_neg])⟩
    exact ⟨lower_max o c.continuousOn m a, lower_min a⟩
  exact ⟨lower_regular o c m n, lower_regular o c.neg m (by rwa [fderiv_neg,neg_ne_zero])⟩

namespace Cuts
variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ} {C : BandChart U d v}
  {A : BandMap f C u} {D : Cuts A} {i : ℤ}

private lemma no_minimum (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (pos : 0 < u) {g : Plane → ℝ} (c : ContinuousOn g (range (Subtype.val ∘ f)))
    (φ : ℝ → ℝ) (fall : ∀ r, ∃ᶠ t in 𝓝 r, φ t < φ r)
    (ext : ∀ x ∉ D.freePart i, g (point f x) = φ (H A x))
    (loc : ∀ x ∈ D.block i, Lower (range (Subtype.val ∘ f)) g (point f x))
    {p : Plane} (mp : p ∈ D.edits i) (l : Strict g p) : False := by
  let j := point (d := d) (u := u) f
  have cj : Continuous j := continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val)
  have out {s : Icc (-u) u} (hs : |s.val| = u) (r : ℝ) : D.side s r ∉ D.freePart i := by
    have m : d (D.side s r).val = u := by
      rw [← C.width]
      exact (congrArg (fun y : Icc (-u) u × ℝ => |y.1.val|)
        ((strip C D.uv).symm_apply_apply (s,r))).trans hs
    exact fun h => m.not_lt h.2.1
  let s₀ : Icc (-u) u := ⟨u,neg_le_self pos.le,le_rfl⟩
  have hs₀ : |s₀.val| = u := abs_of_pos pos
  have exit : ¬ j '' D.block i ⊆ D.edits i := by
    have lt : D.t i ≤ D.t (i+1) := by
      have b := (D.bounds (i+1)).1
      push_cast at b
      linarith [(D.bounds i).2]
    exact fun h => D.outside_edits i hf (out hs₀ (D.t i))
      (h ⟨_,(D.side_block hs₀ i _).mpr ⟨le_rfl,lt⟩,rfl⟩)
  obtain ⟨t,P,_,sub,k,le,mem,locality,escape'⟩ := escape
    (BandMap.range_open hU hf).isOpen_range c (D.edits_open i hU hf hd)
    ((D.compact i).image cj) ((D.connected_pieces pos i).2.image j cj.continuousOn)
    (image_mono (fun _ h => h.1)) (by rintro _ ⟨x,_,rfl⟩; exact mem_range_self x.val)
    exit mp l (by rintro _ ⟨x,h,rfl⟩; exact loc x h)
  have side_disjoint {s : Icc (-u) u} (hs : |s.val| = u) (r : ℝ)
      (m : j (D.side s r) ∈ closure P) : False := by
    have eq (z) : g (j (D.side s z)) = φ z :=
      (ext _ (out hs z)).trans (congrArg φ (D.side_level hs z))
    obtain ⟨z,hz,h⟩ := ((fall r).and_eventually
      ((cj.comp (D.side_cont s)).continuousAt.eventually (locality _ m))).exists
    have lt : g (j (D.side s z)) < t := by
      rw [eq]; exact hz.trans_le ((eq r).symm.le.trans (le _ m))
    exact D.outside_edits i hf (out hs z) (sub (mem _ (h lt.le) lt))
  apply escape'
  intro y my
  obtain ⟨x,hx,rfl⟩ := k my
  have avoid (a : ℤ) (outside : ∀ z ∈ frontier (D.upper a), z ∉ D.freePart i)
      (mx : x ∈ frontier (D.upper a)) : False := by
    let F := frontier (D.upper a)
    have eq (z) (hz : z ∈ F) : g (j z) = φ (D.t a) :=
      (ext _ (outside z hz)).trans (congrArg φ (D.boundary a hz))
    have bound : φ (D.t a) ≤ t := (eq x mx).symm.le.trans (le _ my)
    let V := interior {z | g (j z) ≤ t → j z ∈ closure P}
    have near (z) (m : j z ∈ closure P) : z ∈ V :=
      mem_interior_iff_mem_nhds.mpr (cj.continuousAt.eventually (locality _ m))
    obtain ⟨z,hz,hv,hn⟩ := (D.connected_pieces pos a).1 V (j ⁻¹' closure P)ᶜ
      isOpen_interior (isClosed_closure.preimage cj).isOpen_compl
      (fun z _ => or_iff_not_imp_right.mpr fun h => near z (not_not.mp h))
      ⟨x,mx,near x my⟩ ⟨_,(D.side_cut hs₀ a _).mpr rfl,side_disjoint hs₀ _⟩
    exact hn ((show g (j z) ≤ t → j z ∈ closure P from interior_subset hv)
      ((eq z hz).le.trans bound))
  refine ⟨x,⟨hx,?_,avoid i (fun _ h q => q.2.2.1 h),avoid (i+1) (fun _ h q => q.2.2.2 h)⟩,rfl⟩
  apply lt_of_le_of_ne x.property
  intro eq
  let z := (strip C D.uv).symm x
  exact side_disjoint (s := z.1) ((C.width x.val).trans eq) z.2 (by
    change j (strip C D.uv ((strip C D.uv).symm x)) ∈ closure P
    rwa [Homeomorph.apply_symm_apply])

end Cuts

theorem stage_saddle : stage_saddleSpec := by
  intro U B f d u v C A hU hf hd pos reg _ _ D i base seed g stage nonempty
  by_contra no
  obtain ⟨M,eq,_⟩ := stage.realize hf
  have morse : Tilt.MorseOn M.level (range (Subtype.val ∘ f)) := by
    rw [eq]
    exact stage.morse seed.morse
  have extrema (x) (m : x ∈ D.remaining i g) :
      Strict g (Cuts.point f x) ∨ Strict (-g) (Cuts.point f x) := by
    have crit : x ∈ M.critical := by
      change fderiv ℝ M.level (Cuts.point f x) = 0
      rw [eq]; exact m.2
    obtain ⟨p,e,hp,mz,ez,_,de,ds,form⟩ :=
      critical_chart M hU hf hd reg morse x crit
    rw [eq] at form
    by_cases one : p = 1
    · subst p
      exact (no ⟨x,m,e,mz,ez,de,ds,form⟩).elim
    exact definite e mz ez form (by omega)
  have loc (x) (m : x ∈ D.block i) :
      Lower (range (Subtype.val ∘ f)) g (Cuts.point f x) ∧
      Lower (range (Subtype.val ∘ f)) (-g) (Cuts.point f x) :=
    lower_all (BandMap.range_open hU hf).isOpen_range stage.smooth
      (mem_range_self x.val) (fun z => extrema x ⟨m,z⟩)
  obtain ⟨x,m⟩ := nonempty
  have mp : Cuts.point f x ∈ D.edits i :=
    ⟨x,(stage.critical_bounds seed hU hf reg m).1,rfl⟩
  have ext (y) (n : y ∉ D.freePart i) : g (Cuts.point f y) = H A y :=
    (stage.exterior _ (D.outside_edits i hf n)).self_of_nhds
  rcases extrema x m with a|a
  · refine Cuts.no_minimum hU hf hd pos stage.smooth.continuousOn id ?_ ext
      (fun y h => (loc y h).1) mp a
    intro r
    exact mem_closure_iff_frequently.mp (show r ∈ closure (Iio r) by simp)
  refine Cuts.no_minimum hU hf hd pos stage.smooth.neg.continuousOn (fun r => -r) ?_
    (fun y h => congrArg Neg.neg (ext y h)) (fun y h => (loc y h).2) mp a
  intro r
  exact (mem_closure_iff_frequently.mp (show r ∈ closure (Ioi r) by simp)).mono
    (fun _ h => neg_lt_neg h)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing.Cancellation
