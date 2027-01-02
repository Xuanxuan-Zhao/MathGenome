import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripBlocks
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing.Cancellation
open JointTopology HandleData Set
open scoped ContDiff

open Real Filter Topology
namespace BranchArc

/-- The cubic has its maximum at zero and minimum at one on the middle interval.
The two factorizations give smooth signed square roots at the respective turns. -/
def height (m c q : ℝ) := m + (c-m)*(1-q)^2*(1+2*q)

variable {m c : ℝ}
lemma atTop (m c q : ℝ) : height m c q = c - q^2*((c-m)*(3-2*q)) := by
  unfold height
  ring

lemma dh (m c q : ℝ) : HasDerivAt (height m c) (6*(c-m)*q*(q-1)) q := by
  unfold height
  convert! (((((hasDerivAt_id' q).const_sub 1).pow 2).const_mul (c-m)).mul
    (((hasDerivAt_id' q).const_mul 2).const_add 1)).const_add m using 1
  simp only [Pi.pow_apply]
  ring

lemma leftMono (mc : m < c) : StrictMonoOn (height m c) (Iio 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio _) (by unfold height; fun_prop)
  intro q hq
  have h : q < 0 := (show q ∈ Iio (0:ℝ) from interior_subset hq)
  rw [(dh ..).deriv]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) h) (by linarith)

lemma midAnti (mc : m < c) : StrictAntiOn (height m c) (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (by unfold height; fun_prop)
  intro q hq
  obtain ⟨a,b⟩ : 0 < q ∧ q < 1 := (show q ∈ Ioo (0:ℝ) 1 from interior_subset hq)
  rw [(dh ..).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- Use a small positive slope everywhere and put the extra rise between 1 and 2. -/
lemma clock {a b : ℝ} (ha : a < -1/2) (hb : 1 < b) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ t, 0 < deriv q t) ∧
      a < q 0 ∧ q 1 < -1/2 ∧ 1 < q 2 ∧ q 3 < b := by
  obtain ⟨e,ep,es⟩ := exists_between (show 0 < min ((-1/2-a)/2) ((b-1)/2) by
    rw [lt_min_iff]; constructor <;> linarith)
  rw [lt_min_iff] at es
  let q := fun t : ℝ => -1/2 + 3/2 * smoothTransition (t-1) + e*(t-3/2)
  have d : ContDiff ℝ ∞ (fun t : ℝ => smoothTransition (t-1)) :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨q, (contDiff_const.add (contDiff_const.mul d)).add
    (contDiff_const.mul (contDiff_id.sub contDiff_const)), ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (t-1)).hasDerivAt
    have k := (((h.comp t ((hasDerivAt_id' t).sub_const 1)).const_mul (3/2)).const_add (-1/2)).add
      (((hasDerivAt_id' t).sub_const (3/2)).const_mul e)
    rw [show deriv q t = _ from k.deriv]
    linarith [smoothTransition.monotone.deriv_nonneg (x := t-1)]
  all_goals norm_num [q,smoothTransition.zero_of_nonpos,smoothTransition.one_of_one_le]
  all_goals linarith


lemma extendArc {A : ℝ → Plane}
    (d : ∀ t ∈ Icc (0:ℝ) 3, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ A s) :
    ∃ α : ℝ → Plane, ContDiff ℝ ∞ α ∧ ∀ t ∈ Icc (0:ℝ) 3, α =ᶠ[𝓝 t] A := by
  have k : IsCompact (Icc (0:ℝ) 3) := isCompact_Icc
  obtain ⟨U,o,a,b⟩ := k.exists_isOpen_closure_subset (mem_nhdsSet_iff_forall (s := {s | ContDiffAt ℝ ∞ A s}) |>.mpr d)
  obtain ⟨W,w,i,j⟩ := k.exists_isOpen_closure_subset (o.mem_nhdsSet.mpr a)
  obtain ⟨ρ,r,_,s,h⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) o isClosed_closure j
  refine ⟨fun t => ρ t • A t,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro t
    by_cases m : t ∈ closure U
    · exact r.contDiffAt.smul (b m)
    apply (contDiffAt_const (c := (0:Plane))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem m] with y hy
    have z : ρ y = 0 := by
      by_contra e
      exact hy (subset_closure (s ▸ (show y ∈ Function.support ρ from e) : y ∈ U))
    simp [z]
  · intro t ht
    filter_upwards [w.eventually_mem (i ht)] with y hy
    simp [(h y).mp (subset_closure hy)]

lemma det_ne (D : Plane →L[ℝ] Plane) (inj : Function.Injective D) :
    Pair.area (D (1,0)) (D (0,1)) ≠ 0 := by
  let v := D (1,0)
  let w := D (0,1)
  intro e
  change v.1*w.2 - v.2*w.1 = 0 at e
  have lin (a b : ℝ) : D (a,b) = a • v + b • w := by
    unfold v w
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  have z₁ : (w.1,-v.1) = (0 : Plane) := inj (by
    rw [lin,map_zero]
    ext <;> simp <;> first | ring1 | linear_combination -e)
  have z₂ : (w.2,-v.2) = (0 : Plane) := inj (by
    rw [lin,map_zero]
    ext <;> simp <;> first | ring1 | linear_combination e)
  have z : w = 0 := by exact Prod.ext (congrArg Prod.fst z₁ : w.1 = (0:ℝ)) (congrArg Prod.fst z₂ : w.2 = (0:ℝ))
  have k := inj (z.trans (map_zero D).symm)
  norm_num at k


variable {g : Plane → ℝ} {σ t : ℝ} {α : ℝ → Plane} {h : ℝ → ℝ}

def Chart (g : Plane → ℝ) (σ : ℝ) (α : ℝ → Plane) (h : ℝ → ℝ) (t : ℝ) :=
  ∃ E : Plane → Plane, (∀ᶠ s in 𝓝 t, Pair.Frame α E s) ∧
    ∀ᶠ p in 𝓝 ((t,0) : Plane), g (E p) = σ * Pair.model h p

/-- Reflect the transverse coordinate if necessary. Continuity gives one sign
that orients every nearby frame and leaves the quadratic term unchanged. -/
lemma orient {E : Plane → Plane}
    (d : ∀ᶠ p in 𝓝 ((t,0):Plane), ContDiffAt ℝ ∞ E p)
    (axis : ∀ᶠ s in 𝓝 t, E (s,0) = α s)
    (nz : Pair.area (fderiv ℝ E (t,0) (1,0)) (fderiv ℝ E (t,0) (0,1)) ≠ 0)
    (val : ∀ᶠ p in 𝓝 ((t,0):Plane), g (E p) = σ * Pair.model h p) :
    Chart g σ α h t := by
  let D := fun s : ℝ => fderiv ℝ E (s,0)
  let a := fun s => Pair.area (D s (1,0)) (D s (0,1))
  have cd : ContinuousAt D t :=
    (d.self_of_nhds.continuousAt_fderiv (by simp)).comp (f := fun s : ℝ => ((s,0):Plane))
      (continuousAt_id.prodMk continuousAt_const)
  have ca : ContinuousAt a t := by
    unfold a Pair.area
    have v := cd.clm_apply (continuousAt_const (y := ((1,0):Plane)))
    have w := cd.clm_apply (continuousAt_const (y := ((0,1):Plane)))
    exact (v.fst.mul w.snd).sub (v.snd.mul w.fst)
  obtain ⟨k,kp,ks⟩ : ∃ k : ℝ, 0 < k*a t ∧ k^2 = 1 := by
    change a t ≠ 0 at nz
    rcases nz.lt_or_gt with n|n
    · exact ⟨-1,by linarith,by norm_num⟩
    exact ⟨1,by linarith,by norm_num⟩
  let F := fun p : Plane => (p.1,k*p.2)
  have df : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have z (s : ℝ) : F (s,0) = (s,0) := by simp [F]
  have lim (s : ℝ) : Tendsto F (𝓝 (s,0)) (𝓝 (s,0)) :=
    by simpa only [z] using df.continuous.tendsto (s,0)
  refine ⟨E ∘ F,?_,?_⟩
  · have l : Tendsto (fun s : ℝ => ((s,0):Plane)) (𝓝 t) (𝓝 (t,0)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [axis.eventually_nhds,l.eventually d.eventually_nhds,
      (continuousAt_const.mul ca).eventually (lt_mem_nhds kp)] with s ax sm pos
    have de := (sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have dx : deriv α s = D s (1,0) :=
      ((de.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (0:ℝ)))).congr_of_eventuallyEq
        (EventuallyEq.symm (show (fun y => E (y,0)) =ᶠ[𝓝 s] α from ax))).deriv
    refine ⟨?_,?_,D s (0,k),?_,?_⟩
    · filter_upwards [ax] with y hy
      simp [z,hy]
    · filter_upwards [(lim s).eventually sm] with y hy
      exact hy.comp y df.contDiffAt
    · have b : HasDerivAt (fun r : ℝ => ((s,k*r):Plane)) (0,k) 0 :=
        (hasDerivAt_const (0:ℝ) s).prodMk (by simpa using (hasDerivAt_id' (0:ℝ)).const_mul k)
      exact (show HasFDerivAt E (D s) (s,k*0) by simpa using de).comp_hasDerivAt 0 b
    · rw [dx,show ((0,k):Plane) = k • ((0,1):Plane) by ext <;> simp,map_smul]
      convert! (show 0 < k*a s from pos) using 1
      simp [Pair.area,a]
      ring
  · filter_upwards [(lim t).eventually val] with p hp
    simp only [Function.comp_apply,hp,Pair.model,F,mul_pow,ks,one_mul]


lemma turn (e : OpenPartialHomeomorph Plane Plane)
    (m0 : 0 ∈ e.source) (de : ContDiffOn ℝ ∞ e e.source)
    (di : ContDiffOn ℝ ∞ e.symm e.target) (f u : ℝ → ℝ)
    (model : ∀ᶠ p in 𝓝 (0:Plane), g (e p) = σ * (f p.1 + p.2^2))
    (u0 : u t = 0) (du : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ u s)
    (un : deriv u t ≠ 0) (ax : ∀ᶠ s in 𝓝 t, e (u s,0) = α s)
    (ht : ∀ᶠ s in 𝓝 t, f (u s) = h s) : Chart g σ α h t := by
  let F := fun p : Plane => (u p.1,p.2)
  have z : F (t,0) = 0 := by simp [F,u0]
  have l : Tendsto Prod.fst (𝓝 ((t,0):Plane)) (𝓝 t) := continuous_fst.tendsto _
  have df : ∀ᶠ p in 𝓝 ((t,0):Plane), ContDiffAt ℝ ∞ F p := by
    filter_upwards [l.eventually du] with p hp
    exact (hp.comp p contDiffAt_fst).prodMk contDiffAt_snd
  have lim : Tendsto F (𝓝 (t,0)) (𝓝 0) := by
    simpa only [z] using df.self_of_nhds.continuousAt.tendsto
  refine orient (E := e ∘ F) ?_ ax ?_ ?_
  · filter_upwards [df,lim.eventually (e.open_source.eventually_mem m0)] with p dp mp
    exact (de.contDiffAt (e.open_source.mem_nhds mp)).comp p dp
  · have cd := (de.contDiffAt (e.open_source.mem_nhds m0)).differentiableAt (by simp)
    have ds := (di.contDiffAt (e.open_target.mem_nhds (e.map_source m0))).differentiableAt (by simp)
    have inv := ((ds.hasFDerivAt.comp 0 cd.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (e.eventually_left_inverse m0)))
    have inj : Function.Injective (fderiv ℝ e 0) := by
      intro x y eq
      have b := congrArg (fderiv ℝ e.symm (e 0)) eq
      change (fderiv ℝ e.symm (e 0)).comp (fderiv ℝ e 0) x =
        (fderiv ℝ e.symm (e 0)).comp (fderiv ℝ e 0) y at b
      rw [inv] at b
      exact b
    have a := (du.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have b := (hasFDerivAt_id (𝕜 := ℝ) ((t,0):Plane))
    have dF := (a.hasFDerivAt.comp ((t,0):Plane) b.fst).prodMk b.snd
    apply det_ne
    rw [fderiv_comp _ (show DifferentiableAt ℝ e (F (t,0)) by rwa [z]) dF.differentiableAt,z,
      show fderiv ℝ F (t,0) = _ from dF.fderiv]
    intro x y eq
    have key : (x.1 * deriv u t,x.2) = (y.1 * deriv u t,y.2) := inj eq
    exact Prod.ext (mul_right_cancel₀ un (Prod.mk.inj key).1) (Prod.mk.inj key).2
  · filter_upwards [lim.eventually model,l.eventually ht] with p hp hq
    simpa only [Function.comp_apply,F,Pair.model,hq] using hp

lemma Chart.data (C : Chart g σ α h t) :
    (∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ α s) ∧ deriv α t ≠ 0 ∧
    ∀ᶠ s in 𝓝 t, g (α s) = σ * h s := by
  obtain ⟨E,d,v⟩ := C
  have a := d.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · filter_upwards [d] with s hs
    exact (hs.smooth.self_of_nhds.comp (f := fun y : ℝ => ((y,0):Plane)) s
      (by fun_prop)).congr_of_eventuallyEq (EventuallyEq.symm hs.axis_eq)
  · obtain ⟨w,_,p⟩ := a.normal
    intro eq
    simp [Pair.area,eq] at p
  · have l : Tendsto (fun s : ℝ => ((s,0):Plane)) (𝓝 t) (𝓝 (t,0)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [a.axis_eq,l.eventually v] with s es vs
    simpa [Pair.model,es] using vs


structure Data (g : Plane → ℝ) (V : Set Plane) where
  σ : ℝ
  l : ℝ
  m : ℝ
  c : ℝ
  S : OpenPartialHomeomorph Plane Plane
  M : OpenPartialHomeomorph Plane Plane
  L : ℝ → Plane
  R : ℝ → Plane
  nz : σ ≠ 0
  lm : l < m
  mc : m < c
  s0 : 0 ∈ S.source
  ds : ContDiffOn ℝ ∞ S S.source
  si : ContDiffOn ℝ ∞ S.symm S.target
  m0 : 0 ∈ M.source
  dm : ContDiffOn ℝ ∞ M M.source
  mi : ContDiffOn ℝ ∞ M.symm M.target
  sv : S 0 ∈ V
  mv : M 0 ∈ V
  sg : ∀ᶠ p in 𝓝 (0:Plane), g (S p) = σ * (c - p.1^2 + p.2^2)
  mg : ∀ᶠ p in 𝓝 (0:Plane), g (M p) = σ * (m + p.1^2 + p.2^2)
  left : ∀ h ∈ Ico l c, ContDiffAt ℝ ∞ L h ∧ L h ∈ V ∧ ∀ᶠ y in 𝓝 h, g (L y) = σ*y
  right : ∀ h ∈ Ioo m c, ContDiffAt ℝ ∞ R h ∧ R h ∈ V ∧ ∀ᶠ y in 𝓝 h, g (R y) = σ*y
  dis : Disjoint (L '' Ico l c) (R '' Ioo m c)
  ls : ∀ᶠ y in 𝓝[<] c, L y = S (-√(c-y),0)
  rs : ∀ᶠ y in 𝓝[<] c, R y = S (√(c-y),0)
  rm : ∀ᶠ y in 𝓝[>] m, R y = M (√(y-m),0)

namespace Data
variable {V : Set Plane} (B : Data g V)
def H := height B.m B.c
def U (q : ℝ) := q * √((B.c-B.m)*(3-2*q))
def W (q : ℝ) := (1-q) * √((B.c-B.m)*(1+2*q))
def A (q : ℝ) := if q < 0 then B.L (B.H q) else if q = 0 then B.S 0
  else if q < 1 then B.R (B.H q) else B.M (B.W q,0)

lemma smoothH : ContDiff ℝ ∞ B.H := by unfold H height; fun_prop
@[simp] lemma H0 : B.H 0 = B.c := by simp [H,atTop]
@[simp] lemma H1 : B.H 1 = B.m := by simp [H,height]
@[simp] lemma U0 : B.U 0 = 0 := by simp [U]
@[simp] lemma W1 : B.W 1 = 0 := by simp [W]

lemma upper {q : ℝ} (a : q ≠ 0) (b : q < 3/2) : B.H q < B.c := by
  rw [H,atTop]
  exact sub_lt_self _ (mul_pos (sq_pos_of_ne_zero a)
    (mul_pos (sub_pos.mpr B.mc) (by linarith)))

lemma lower {q : ℝ} (a : -1/2 < q) (b : q ≠ 1) : B.m < B.H q := by
  unfold H height
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (sub_pos.mpr B.mc)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr b.symm))) (by linarith))

lemma mid {q : ℝ} (a : 0 < q) (b : q < 1) : B.H q ∈ Ioo B.m B.c :=
  ⟨B.lower (by linarith) b.ne,B.upper a.ne' (by linarith)⟩

lemma topSq {q : ℝ} (a : q < 3/2) : B.c - B.U q ^ 2 = B.H q := by
  rw [H,atTop,U,mul_pow,sq_sqrt (mul_nonneg (sub_nonneg.mpr B.mc.le) (by linarith))]

lemma botSq {q : ℝ} (a : -1/2 < q) : B.m + B.W q ^ 2 = B.H q := by
  rw [W,mul_pow,sq_sqrt (mul_nonneg (sub_nonneg.mpr B.mc.le) (by linarith))]
  unfold H height
  ring

lemma saddle : ∀ᶠ q in 𝓝 (0:ℝ), B.S (B.U q,0) = B.A q := by
  have l : Tendsto B.H (𝓝 0) (𝓝 B.c) := by simpa using B.smoothH.continuous.tendsto 0
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num),
    l.eventually (eventually_nhdsWithin_iff.mp B.ls),
    l.eventually (eventually_nhdsWithin_iff.mp B.rs)] with q hq hl hr
  have hu : √(B.c - B.H q) = |B.U q| := by
    rw [← B.topSq (by linarith : q < 3/2),sub_sub_cancel,sqrt_sq_eq_abs]
  rcases lt_trichotomy q 0 with n|rfl|p
  · rw [A,ite_eq_left n,hl (B.upper n.ne (by linarith)),hu,
      abs_of_nonpos (show B.U q ≤ 0 from mul_nonpos_of_nonpos_of_nonneg n.le (sqrt_nonneg _)),neg_neg]
  · simp [A]; rfl
  · rw [A,ite_eq_right p.le.not_gt,ite_eq_right p.ne',ite_eq_left hq,hr (B.upper p.ne' (by linarith)),hu,
      abs_of_nonneg (show 0 ≤ B.U q from mul_nonneg p.le (sqrt_nonneg _))]

lemma minimum : ∀ᶠ q in 𝓝 (1:ℝ), B.M (B.W q,0) = B.A q := by
  have l : Tendsto B.H (𝓝 1) (𝓝 B.m) := by simpa using B.smoothH.continuous.tendsto 1
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num),
    l.eventually (eventually_nhdsWithin_iff.mp B.rm)] with q p hr
  rw [A,ite_eq_right p.le.not_gt,ite_eq_right p.ne']
  split_ifs with n
  · rw [hr (B.mid p n).1,← B.botSq (by linarith : -1/2 < q),add_sub_cancel_left,
      sqrt_sq_eq_abs,abs_of_nonneg (show 0 ≤ B.W q from mul_nonneg
        (sub_nonneg.mpr n.le) (sqrt_nonneg _))]
  rfl

/-- The lower section passes through height m with smaller heights arbitrarily
nearby, so it cannot pass through the local minimum in the signed model. -/
lemma avoid : B.M 0 ≠ B.L B.m := by
  have cl := (B.left _ ⟨B.lm.le,B.mc⟩).1.continuousAt
  intro eq
  have l : Tendsto B.L (𝓝 B.m) (𝓝 (B.M 0)) := eq.symm ▸ cl
  have i : Tendsto (B.M.symm ∘ B.L) (𝓝 B.m) (𝓝 0) := by
    simpa [B.M.left_inv B.m0] using (B.M.symm.continuousAt (B.M.map_source B.m0)).tendsto.comp l
  obtain ⟨y,⟨v,w,h⟩,k⟩ := ((l.eventually (B.M.open_target.eventually_mem (B.M.map_source B.m0))).and
    ((i.eventually B.mg).and ((B.left _ ⟨B.lm.le,B.mc⟩).2.2))).filter_mono
      (nhdsWithin_le_nhds (s := Iio B.m)) |>.and self_mem_nhdsWithin |>.exists
  simp only [Function.comp_apply,B.M.right_inv v,h] at w
  have a := mul_left_cancel₀ B.nz w
  exact (show y < B.m from k).not_ge (by linarith [sq_nonneg (B.M.symm (B.L y)).1,sq_nonneg (B.M.symm (B.L y)).2])


lemma dW {q : ℝ} (p : -1/2 < q) : ContDiffAt ℝ ∞ B.W q := by
  have a : 0 < (B.c-B.m)*(1+2*q) := mul_pos (sub_pos.mpr B.mc) (by linarith)
  exact (contDiffAt_const.sub contDiffAt_id).mul
    ((show ContDiffAt ℝ ∞ (fun y : ℝ => (B.c-B.m)*(1+2*y)) q by fun_prop).sqrt a.ne')

lemma dU {q : ℝ} (p : q < 3/2) : ContDiffAt ℝ ∞ B.U q := by
  have a : 0 < (B.c-B.m)*(3-2*q) := mul_pos (sub_pos.mpr B.mc) (by linarith)
  exact contDiffAt_id.mul
    ((show ContDiffAt ℝ ∞ (fun y : ℝ => (B.c-B.m)*(3-2*y)) q by fun_prop).sqrt a.ne')


/-- Conditions for following the opposite half of the minimum diameter. -/
def Tail (q : ℝ) : Prop :=
  (B.W q,0) ∈ B.M.source ∧ (-B.W q,0) ∈ B.M.source ∧ B.M (B.W q,0) ∈ V ∧
  B.M (B.W q,0) ≠ B.L (B.H q) ∧
  (B.m < B.H q → B.R (B.H q) = B.M (√(B.H q-B.m),0)) ∧
  ∀ᶠ r in 𝓝 q, g (B.M (B.W r,0)) = B.σ * B.H r

lemma tail (o : IsOpen V) : ∀ᶠ q in 𝓝 (1:ℝ), B.Tail q := by
  have l : Tendsto B.H (𝓝 1) (𝓝 B.m) := by simpa using B.smoothH.continuous.tendsto 1
  have w : Tendsto B.W (𝓝 1) (𝓝 0) := by
    simpa using (B.dW (show (-1:ℝ)/2 < 1 by norm_num)).continuousAt.tendsto
  have a : Tendsto (fun q => ((B.W q,0):Plane)) (𝓝 1) (𝓝 0) :=
    w.prodMk_nhds tendsto_const_nhds
  have b : Tendsto (fun q => ((-B.W q,0):Plane)) (𝓝 1) (𝓝 0) :=
    (show Tendsto (fun q => -B.W q) (𝓝 1) (𝓝 0) by simpa using w.neg).prodMk_nhds tendsto_const_nhds
  have d := (B.M.continuousAt B.m0).tendsto.comp a
  have e := (B.left _ ⟨B.lm.le,B.mc⟩).1.continuousAt.tendsto.comp l
  have val : ∀ᶠ r in 𝓝 (1:ℝ), g (B.M (B.W r,0)) = B.σ * B.H r := by
    filter_upwards [a.eventually B.mg,lt_mem_nhds (show (-1:ℝ)/2 < 1 by norm_num)] with r hr pr
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero,B.botSq pr] at hr
    exact hr
  have s := B.M.open_source.eventually_mem B.m0
  filter_upwards [a.eventually s,b.eventually s,d.eventually (o.eventually_mem B.mv),
    (d.prodMk_nhds e).eventually (isClosed_diagonal.isOpen_compl.eventually_mem
      (show (B.M 0,B.L B.m) ∉ diagonal Plane from B.avoid)),
    l.eventually (eventually_nhdsWithin_iff.mp B.rm),val.eventually_nhds] with q u v f n r h
  exact ⟨u,v,f,n,r,h⟩

structure Span (a b : ℝ) : Prop where
  low : a < -1/2
  high : 1 < b
  small : b < 3/2
  start : B.l < B.H a
  tail : ∀ q ∈ Ico 1 b, B.Tail q

lemma span (o : IsOpen V) : ∃ a b, B.Span a b := by
  have h : B.l < B.H (-1/2) := by
    convert! B.lm using 1
    unfold H height
    ring
  obtain ⟨a,e,f,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (B.smoothH.continuous.continuousAt.eventually (lt_mem_nhds h))
  obtain ⟨u,v,i,j⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.tail o)
  obtain ⟨y,ay,ny⟩ := exists_between f.1
  obtain ⟨b,bp,bs⟩ := exists_between (show 1 < min v (3/2:ℝ) by
    rw [lt_min_iff]; exact ⟨i.2,by norm_num⟩)
  rw [lt_min_iff] at bs
  exact ⟨y,b,ny,bp,bs.2,k ⟨ay,ny.trans f.2⟩,fun q hq =>
    j ⟨i.1.trans_le hq.1,hq.2.trans bs.1⟩⟩


lemma late {q : ℝ} (h : 1 ≤ q) : B.A q = B.M (B.W q,0) := by
  simp [A,show ¬ q < 0 by linarith,show q ≠ 0 by linarith,h.not_gt]

lemma middle {q : ℝ} (h : 0 < q) (k : q < 1) : B.A q = B.R (B.H q) := by
  simp [A,h.le.not_gt,h.ne',k]

lemma early {q : ℝ} (n : q < 0) : B.A q = B.L (B.H q) := by simp [A,n]

variable {B} {a b : ℝ}
namespace Span
variable (P : B.Span a b)
include P

lemma before {q : ℝ} (l : a < q) (n : q < 0) : B.H q ∈ Ico B.l B.c :=
  ⟨(P.start.trans (leftMono B.mc (l.trans n) n l)).le,B.upper n.ne (by linarith)⟩

lemma good {q : ℝ} (h : q ∈ Ioo a b) :
    B.A q ∈ V ∧ g (B.A q) = B.σ * B.H q ∧ ContDiffAt ℝ ∞ B.A q := by
  rcases lt_trichotomy q 0 with n|rfl|p
  · obtain ⟨d,v,w⟩ := B.left _ (P.before h.1 n)
    rw [B.early n]
    exact ⟨v,w.self_of_nhds,(d.comp q B.smoothH.contDiffAt).congr_of_eventuallyEq
      ((gt_mem_nhds n : ∀ᶠ y in 𝓝 q, y < 0).mono fun _ hy => B.early hy)⟩
  · have d := (B.dU (show (0:ℝ) < 3/2 by norm_num)).prodMk
      (contDiffAt_const (c := (0:ℝ)))
    have e : (B.U 0,0) ∈ B.S.source := by rw [B.U0]; exact B.s0
    rw [show B.A 0 = B.S 0 by simp [A],B.H0]
    exact ⟨B.sv,by simpa using B.sg.self_of_nhds,
      ((B.ds.contDiffAt (B.S.open_source.mem_nhds e)).comp (f := fun x => (B.U x,0)) 0 d).congr_of_eventuallyEq
        (EventuallyEq.symm B.saddle)⟩
  rcases lt_or_ge q 1 with n|n
  · obtain ⟨d,v,w⟩ := B.right _ (B.mid p n)
    rw [B.middle p n]
    refine ⟨v,w.self_of_nhds,(d.comp q B.smoothH.contDiffAt).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds p,gt_mem_nhds n] with y py ny
    exact B.middle py ny
  obtain ⟨s,_,v,_,_,w⟩ := P.tail q ⟨n,h.2⟩
  rw [B.late n]
  refine ⟨v,w.self_of_nhds,((B.dm.contDiffAt (B.M.open_source.mem_nhds s)).comp (f := fun x => (B.W x,0)) q
    ((B.dW (by linarith : -1/2 < q)).prodMk contDiffAt_const)).congr_of_eventuallyEq ?_⟩
  rcases n.eq_or_lt with rfl|n
  · exact EventuallyEq.symm B.minimum
  filter_upwards [lt_mem_nhds n] with y hy
  exact B.late hy.le

lemma separate {q r : ℝ} (hq : q ∈ Ioo a b) (hr : r ∈ Ioo a b) (lt : q < r)
    (eq : B.A q = B.A r) : False := by
  have e : B.H q = B.H r := mul_left_cancel₀ B.nz
    (((P.good hq).2.1.symm.trans (congrArg g eq)).trans (P.good hr).2.1)
  have uq := hq.2.trans P.small
  have ur := hr.2.trans P.small
  have qn : q ≠ 0 := by
    rintro rfl
    exact (B.upper lt.ne' ur).ne (e.symm.trans B.H0)
  have rn : r ≠ 0 := by
    rintro rfl
    exact (B.upper lt.ne uq).ne (e.trans B.H0)
  rcases lt_or_ge r 1 with y|y
  · rcases rn.lt_or_gt with z|z
    · exact (leftMono B.mc (lt.trans z) z lt).ne e
    rcases qn.lt_or_gt with x|x
    · exact Set.disjoint_left.mp B.dis
        ⟨_,P.before hq.1 x,(B.early x).symm⟩ ⟨_,B.mid z y,(B.middle z y).symm.trans eq.symm⟩
    exact (midAnti B.mc ⟨x,lt.trans y⟩ ⟨z,y⟩ lt).ne e.symm
  obtain ⟨s,t',_,d,f,_⟩ := P.tail r ⟨y,hr.2⟩
  rw [B.late y] at eq
  rcases qn.lt_or_gt with x|x
  · rw [B.early x,e] at eq
    exact d eq.symm
  rcases lt_or_ge q 1 with w|w
  · have h := f ((B.mid x w).1.trans_eq e)
    have n : B.W r < 0 := by
      have a : 1 < r := y.lt_of_ne (by
        rintro rfl
        exact (B.mid x w).1.ne (e.trans B.H1).symm)
      exact mul_neg_of_neg_of_pos (by linarith) (sqrt_pos.mpr
        (mul_pos (sub_pos.mpr B.mc) (by linarith)))
    rw [← B.botSq (by linarith : -1/2 < r),add_sub_cancel_left,sqrt_sq_eq_abs,
      abs_of_neg n,B.botSq (by linarith : -1/2 < r)] at h
    rw [B.middle x w,e,h] at eq
    have k := (Prod.mk.inj (B.M.injOn t' s eq)).1
    linarith
  have mono : StrictMonoOn B.H (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) B.smoothH.continuous.continuousOn
    intro z hz
    rw [interior_Ici,mem_Ioi] at hz
    rw [H,(dh ..).deriv]
    have m := B.mc
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr m)) (by linarith)) (by linarith)
  exact (mono w y lt).ne e

lemma simple : InjOn B.A (Ioo a b) := by
  intro q hq r hr eq
  exact le_antisymm (le_of_not_gt fun h => P.separate hr hq h eq.symm)
    (le_of_not_gt fun h => P.separate hq hr h eq)

end Span


variable (B) {q : ℝ → ℝ}
lemma profile (dq : ContDiff ℝ ∞ q) (pos : ∀ t, 0 < deriv q t)
    (l : q 1 < -1/2) (r : 1 < q 2) :
    Pair.Profile (B.H ∘ q) ∧
    {t ∈ Icc (0:ℝ) 3 | deriv (B.H ∘ q) t = 0}.Finite ∧
    ∀ t, deriv (B.H ∘ q) t = 0 → q t = 0 ∨ q t = 1 := by
  have mono := strictMono_of_deriv_pos pos
  have d (t : ℝ) : deriv (B.H ∘ q) t = 6*(B.c-B.m)*q t*(q t-1)*deriv q t :=
    ((dh B.m B.c (q t)).comp t ((dq.differentiable (by simp)) t).hasDerivAt).deriv
  have k := mul_pos (show (0:ℝ) < 6 by norm_num) (sub_pos.mpr B.mc)
  have inc (t : ℝ) (h : q t < 0 ∨ 1 < q t) : 0 < deriv (B.H ∘ q) t := by
    rw [d]
    apply mul_pos _ (pos t)
    rcases h with h|h
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg k h) (by linarith)
    exact mul_pos (mul_pos k (by linarith)) (by linarith)
  have z (t : ℝ) (h : deriv (B.H ∘ q) t = 0) : q t = 0 ∨ q t = 1 := by
    rw [d] at h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pos t).ne') with e|e
    · exact .inl ((mul_eq_zero.mp e).resolve_left k.ne')
    exact .inr (sub_eq_zero.mp e)
  refine ⟨⟨B.smoothH.comp dq,?_,?_⟩,?_,z⟩
  · intro t _ e
    apply inc
    rcases e with e|e
    · exact .inl ((mono.monotone e).trans_lt (by linarith))
    exact .inr (r.trans_le (mono.monotone e))
  · refine ⟨B.H (q 1),B.m,?_,?_,?_⟩
    · unfold H height
      rw [add_lt_iff_neg_left]
      exact mul_neg_of_pos_of_neg
        (mul_pos (sub_pos.mpr B.mc) (sq_pos_of_ne_zero (by linarith))) (by linarith)
    · intro t ht
      have n : q 1 < 0 := by linarith
      have u := mono.monotone ht.2
      exact (leftMono B.mc).monotoneOn (u.trans_lt n) n u
    · intro t _ h
      have a : 0 ≤ q t := by
        rcases h with h|h
        · linarith [mono.monotone h]
        exact le_of_not_gt fun n => (inc t (.inl n)).not_ge h
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr B.mc.le)
        (sq_nonneg _)) (by linarith))
  · have f : ({0,1} : Set ℝ).Finite := by simp
    exact (f.preimage mono.injective.injOn).subset fun t ht => z t ht.2

lemma Ureg : deriv B.U 0 ≠ 0 := by
  have p : 0 < (B.c-B.m)*(3-2*0) := mul_pos (sub_pos.mpr B.mc) (by norm_num)
  have d := ((show ContDiffAt ℝ ∞ (fun y : ℝ => (B.c-B.m)*(3-2*y)) 0 by
    fun_prop).sqrt p.ne').differentiableAt (by simp)
  rw [show deriv B.U 0 = _ from ((hasDerivAt_id' (0:ℝ)).mul d.hasDerivAt).deriv,
    zero_mul,add_zero,one_mul]
  exact (sqrt_pos.mpr p).ne'

lemma Wreg : deriv B.W 1 ≠ 0 := by
  have p : 0 < (B.c-B.m)*(1+2*1) := mul_pos (sub_pos.mpr B.mc) (by norm_num)
  have d := ((show ContDiffAt ℝ ∞ (fun y : ℝ => (B.c-B.m)*(1+2*y)) 1 by
    fun_prop).sqrt p.ne').differentiableAt (by simp)
  rw [show deriv B.W 1 = _ from (((hasDerivAt_id' (1:ℝ)).const_sub 1).mul d.hasDerivAt).deriv,
    sub_self,zero_mul,add_zero]
  exact mul_ne_zero (by norm_num) (sqrt_pos.mpr p).ne'

lemma charts (dq : ContDiff ℝ ∞ q) (pos : ∀ t, 0 < deriv q t)
    (ax : α =ᶠ[𝓝 t] B.A ∘ q) (z : q t = 0 ∨ q t = 1) :
    Chart g B.σ α (B.H ∘ q) t := by
  have d := (dq.differentiable (by simp) t).hasDerivAt
  have l := dq.continuous.tendsto t
  rcases z with z|z <;> rw [z] at l
  · refine turn B.S B.s0 B.ds B.si (fun y => B.c-y^2) (B.U ∘ q) B.sg
      (by simp [z]) ?_ ?_ ?_ ?_
    · filter_upwards [l.eventually (gt_mem_nhds (show (0:ℝ) < 3/2 by norm_num))] with s hs
      exact (B.dU hs).comp s dq.contDiffAt
    · have du := (B.dU (show (0:ℝ) < 3/2 by norm_num)).differentiableAt (by simp)
      rw [(du.hasDerivAt.comp_of_eq t d z.symm).deriv]
      exact mul_ne_zero B.Ureg (pos t).ne'
    · filter_upwards [l.eventually B.saddle,ax] with s h e
      exact h.trans e.symm
    · filter_upwards [l.eventually (gt_mem_nhds (show (0:ℝ) < 3/2 by norm_num))] with s hs
      exact B.topSq hs
  · refine turn B.M B.m0 B.dm B.mi (fun y => B.m+y^2) (B.W ∘ q) B.mg
      (by simp [z]) ?_ ?_ ?_ ?_
    · filter_upwards [l.eventually (lt_mem_nhds (show (-1:ℝ)/2 < 1 by norm_num))] with s hs
      exact (B.dW hs).comp s dq.contDiffAt
    · have dw := (B.dW (show (-1:ℝ)/2 < 1 by norm_num)).differentiableAt (by simp)
      rw [(dw.hasDerivAt.comp_of_eq t d z.symm).deriv]
      exact mul_ne_zero B.Wreg (pos t).ne'
    · filter_upwards [l.eventually B.minimum,ax] with s h e
      exact h.trans e.symm
    · filter_upwards [l.eventually (lt_mem_nhds (show (-1:ℝ)/2 < 1 by norm_num))] with s hs
      exact B.botSq hs


lemma build (o : IsOpen V) (dg : ContDiffOn ℝ ∞ g V) :
    ∃ P : Pair.Curve g, P.α '' Icc 0 3 ⊆ V ∧ B.S 0 ∈ P.α '' Icc 0 3 := by
  obtain ⟨a,b,P⟩ := B.span o
  obtain ⟨q,dq,pos,qa,ql,qr,qb⟩ := clock P.low P.high
  have mono := strictMono_of_deriv_pos pos
  have sub (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) : q t ∈ Ioo a b :=
    ⟨qa.trans_le (mono.monotone ht.1),(mono.monotone ht.2).trans_lt qb⟩
  have near (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) : ∀ᶠ s in 𝓝 t, q s ∈ Ioo a b :=
    (dq.continuous.tendsto t).eventually (isOpen_Ioo.eventually_mem (sub t ht))
  obtain ⟨α,dα,ax⟩ := extendArc (A := B.A ∘ q) (by
    intro t ht
    filter_upwards [near t ht] with s hs
    exact (P.good hs).2.2.comp s dq.contDiffAt)
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) : α t ∈ V := by
    rw [(ax t ht).eq_of_nhds]
    exact (P.good (sub t ht)).1
  have simple : InjOn α (Icc 0 3) := by
    intro t ht s hs e
    rw [(ax t ht).eq_of_nhds,(ax s hs).eq_of_nhds] at e
    exact mono.injective (P.simple (sub t ht) (sub s hs) e)
  have val (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) :
      ∀ᶠ s in 𝓝 t, g (α s) = B.σ * (B.H ∘ q) s := by
    filter_upwards [ax t ht,near t ht] with s e h
    rw [e]
    exact (P.good h).2.1
  obtain ⟨profile,fin,z⟩ := B.profile dq pos ql qr
  have chart (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) (e : deriv (B.H ∘ q) t = 0) :=
    B.charts dq pos (ax t ht) (z t e)
  have reg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) : deriv α t ≠ 0 := by
    by_cases e : deriv (B.H ∘ q) t = 0
    · exact (chart t ht e).data.2.1
    have f := (dg.contDiffAt (o.mem_nhds (inside t ht))).differentiableAt (by simp)
    have u := f.hasFDerivAt.comp_hasDerivAt t ((dα.differentiable (by simp)) t).hasDerivAt
    have v := (((profile.smooth.differentiable (by simp)) t).hasDerivAt.const_mul B.σ)
    have eq := u.unique (v.congr_of_eventuallyEq (val t ht))
    intro n
    rw [n,map_zero] at eq
    exact mul_ne_zero B.nz e eq.symm
  refine ⟨⟨α,B.H ∘ q,B.σ,B.nz,profile,dα,reg,simple,val,fin,chart⟩,
    image_subset_iff.mpr (fun t ht => inside t ht),?_⟩
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    dq.continuous.continuousOn (show (0:ℝ) ∈ Icc (q 1) (q 2) from ⟨by linarith,by linarith⟩)
  have m : t ∈ Icc (0:ℝ) 3 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨t,m,?_⟩
  change α t = B.S 0
  rw [(ax t m).eq_of_nhds,Function.comp_apply,et]
  simp [A]

end Data
end BranchArc

theorem curve_of_branches {g : Plane → ℝ} {V : Set Plane} {x : Plane}
    (o : IsOpen V) (dg : ContDiffOn ℝ ∞ g V) (branches : Branches g V x) :
    ∃ P : Pair.Curve g, P.α '' Icc 0 3 ⊆ V ∧ x ∈ P.α '' Icc 0 3 := by
  obtain ⟨σ,l,m,c,S,M,L,R,sign,lm,mc,s0,ds,si,m0,dm,mi,rfl,sv,mv,
    sg,mg,left,right,dis,ls,rs,rm⟩ := branches
  have nz : σ ≠ 0 := by rcases sign with rfl|rfl <;> norm_num
  let B : BranchArc.Data g V := ⟨σ,l,m,c,S,M,L,R,nz,lm,mc,s0,ds,si,m0,dm,mi,sv,mv,
    sg,mg,left,right,dis,ls,rs,rm⟩
  exact B.build o dg

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing.Cancellation

