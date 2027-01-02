import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoRadialOpening
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set Topology P202.Cellular Filter NormedSpace
open scoped unitInterval RealInnerProductSpace
namespace IndexGeometry.TOP08.MonoCells
namespace Radial
variable {n : ℕ}
abbrev S (n : ℕ) := ↥(Sphere n)
lemma unit (p : S n) : ‖p.val‖ = 1 := by simp [Sphere]
def a (d : ℝ) := 1 - d^2/2
def c (d : ℝ) := Real.sqrt (1 - d^2/4)
def proj (p : S n) (v : Eucl n) := v - ⟪v,p.val⟫ • p.val
def make (p : S n) (d : ℝ) (v : Eucl n) := a d • p.val + c d • v

lemma cp {d : ℝ} (h : d ∈ Icc (0:ℝ) 1) : 0 < c d :=
  Real.sqrt_pos.mpr (by nlinarith [h.1,h.2])
lemma cs {d : ℝ} (h : d ∈ Icc (0:ℝ) 1) : c d ^ 2 = 1 - d^2/4 :=
  Real.sq_sqrt (by nlinarith [h.1,h.2])

lemma data (p : S n) {d : ℝ} {v : Eucl n} (h : d ∈ Icc (0:ℝ) 1)
    (hv : ‖v‖ = d) (ho : ⟪v,p.val⟫ = 0) :
    make p d v ∈ Sphere n ∧ dist (make p d v) p.val = d := by
  have hn : ‖make p d v‖ ^ 2 = 1 := by
    rw [make, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, ho, norm_smul, norm_smul, unit, hv, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, cs h, a]
    ring
  have hi : ⟪make p d v,p.val⟫ = a d := by
    simp [make, inner_add_left, real_inner_smul_left, ho]
  constructor
  · rw [Sphere, Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (make p d v)]
  · rw [dist_eq_norm]
    have : ‖make p d v - p.val‖ ^ 2 = d^2 := by
      rw [norm_sub_sq_real, hn, hi, unit, a]
      ring
    nlinarith [norm_nonneg (make p d v - p.val), h.1]

lemma orth (p : S n) (v : Eucl n) : ⟪proj p v,p.val⟫ = 0 := by
  simp [proj, inner_sub_left, real_inner_smul_left]

lemma decomp (p x : S n) (h : dist x p ≤ 1) :
    ‖proj p x.val‖ = c (dist x p) * dist x p ∧
    a (dist x p) • p.val + proj p x.val = x.val := by
  have hi : ⟪x.val,p.val⟫ = a (dist x p) := by
    rw [a, Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, unit, unit]
    ring
  refine ⟨?_, by rw [proj, hi]; abel⟩
  have he : ‖proj p x.val‖^2 = (c (dist x p) * dist x p)^2 := by
    rw [proj, norm_sub_sq_real, real_inner_smul_right, norm_smul, unit, unit,
      hi, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, cs ⟨dist_nonneg,h⟩, a]
    ring
  nlinarith [norm_nonneg (proj p x.val), mul_nonneg (cp ⟨dist_nonneg,h⟩).le
    (dist_nonneg (x := x) (y := p))]


def polar (p : S n) (d : ℝ) (u : Eucl n) := make p d (d • u)
def dir (p x : S n) := normalize (proj p x.val)
def Tang (p : S n) (u : Eucl n) := ‖u‖ = 1 ∧ ⟪u,p.val⟫ = 0

lemma back (p x : S n) (h : dist x p ≤ 1) :
    polar p (dist x p) (dir p x) = x.val := by
  rw [polar, make, smul_smul, ← (decomp p x h).1, dir, norm_smul_normalize]
  exact (decomp p x h).2

lemma pnz (p x : S n) (hx : x ≠ p) (h : dist x p ≤ 1) : proj p x.val ≠ 0 :=
  norm_pos_iff.mp (by rw [(decomp p x h).1]; exact mul_pos (cp ⟨dist_nonneg,h⟩) (dist_pos.mpr hx))

lemma tangent (p x : S n) (hx : x ≠ p) (h : dist x p ≤ 1) : Tang p (dir p x) :=
  ⟨norm_normalize (pnz p x hx h), by simp [dir, NormedSpace.normalize, real_inner_smul_left, orth]⟩

lemma polar_inj (p : S n) {d : ℝ} (h : d ∈ Ioc (0:ℝ) 1) :
    Function.Injective (polar p d) := by
  intro u v he
  exact smul_right_injective _ h.1.ne' (smul_right_injective _ (cp ⟨h.1.le,h.2⟩).ne'
    (add_left_cancel he))

def point (p : S n) (d : ℝ) (u : Eucl n) (hd : d ∈ Icc (0:ℝ) 1) (hu : Tang p u) :
    S n :=
  ⟨polar p d u, (data p hd (by rw [norm_smul, hu.1, Real.norm_eq_abs,
    abs_of_nonneg hd.1, mul_one]) (by rw [real_inner_smul_left, hu.2, mul_zero])).1⟩

lemma pd (p : S n) (d : ℝ) (u : Eucl n) (hd : d ∈ Icc (0:ℝ) 1) (hu : Tang p u) :
    dist (point p d u hd hu) p = d :=
  (data p hd (v := d • u) (by rw [norm_smul, hu.1, Real.norm_eq_abs,
    abs_of_nonneg hd.1, mul_one]) (by rw [real_inner_smul_left, hu.2, mul_zero])).2

structure Buffer (r R : ℝ) : Prop where
  pos : 0 < r
  lt : r < R
  small : R < 1

variable {r R : ℝ}
def stretch (r R d : ℝ) := max d (r + (R-r)/R*d)

namespace Buffer
variable (b : Buffer r R)
include b
lemma out {d : ℝ} (h : R ≤ d) : stretch r R d = d := by
  have hp := b.pos.trans b.lt
  apply max_eq_left
  field_simp
  nlinarith [b.pos]

lemma inside {d : ℝ} (h : d ≤ R) : stretch r R d = r + (R-r)/R*d := by
  have hp := b.pos.trans b.lt
  apply max_eq_right
  field_simp
  nlinarith [b.pos]

lemma mono : StrictMono (stretch r R) := by
  intro d e h
  exact max_lt (lt_of_lt_of_le h (le_max_left ..))
    (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_left h
      (div_pos (sub_pos.mpr b.lt) (b.pos.trans b.lt))) _) (le_max_right ..))

lemma zero : stretch r R 0 = r := by simp [stretch, max_eq_right b.pos.le]

lemma bound {d : ℝ} (h : d ∈ Icc (0:ℝ) R) : stretch r R d ∈ Icc (0:ℝ) 1 :=
  ⟨le_trans (by rw [b.zero]; exact b.pos.le) (b.mono.monotone h.1),
    (b.mono.monotone h.2).trans (by rw [b.out le_rfl]; exact b.small.le)⟩

def jump (b : Buffer r R) (p x : S n) : S n := by
  classical
  exact if h : x ≠ p ∧ dist x p ≤ R then
    point p (stretch r R (dist x p)) (dir p x) (b.bound ⟨dist_nonneg,h.2⟩)
      (tangent p x h.1 (h.2.trans b.small.le)) else x

lemma near (p x : S n) (hx : x ≠ p) (h : dist x p ≤ 1) :
    (b.jump p x).val = polar p (stretch r R (dist x p)) (dir p x) := by
  unfold jump
  split
  · rfl
  · rw [b.out (by grind), back p x h]

lemma far (p x : S n) (h : R ≤ dist x p) : b.jump p x = x := by
  rcases h.eq_or_lt with he|hl
  · apply Subtype.ext
    rw [b.near p x (dist_pos.mp ((b.pos.trans b.lt).trans_le h))
      (he ▸ b.small.le), b.out h, back p x (he ▸ b.small.le)]
  · unfold jump
    split
    · grind
    · rfl

lemma distance (p x : S n) (hx : x ≠ p) : dist (b.jump p x) p = stretch r R (dist x p) := by
  unfold jump
  split
  · exact pd .. 
  · rw [b.out (by grind)]

lemma bij (p : S n) : BijOn (b.jump p) {p}ᶜ {x | r < dist x p} := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · change r < _
    rw [b.distance p x hx]
    exact b.zero.symm.trans_lt (b.mono (dist_pos.mpr (show x ≠ p from hx)))
  · intro x hx y hy he
    have hd := b.mono.injective ((b.distance p x hx).symm.trans
      ((congrArg (dist · p) he).trans (b.distance p y hy)))
    by_cases h : R ≤ dist x p
    · rwa [b.far p x h, b.far p y (hd ▸ h)] at he
    have h1 := (le_of_not_ge h).trans b.small.le
    have h2 : dist y p ≤ 1 := hd ▸ h1
    have hv := congrArg Subtype.val he
    rw [b.near p x hx h1, b.near p y hy h2, ← hd] at hv
    have hd' := polar_inj p ⟨lt_of_lt_of_le b.pos (b.zero.symm.trans_le (
      b.mono.monotone (dist_nonneg (x := x) (y := p)))),
      (b.bound ⟨dist_nonneg,le_of_not_ge h⟩).2⟩ hv
    apply Subtype.ext
    rw [← back p x h1, ← back p y h2, hd, hd']
  · intro y hy
    change r < dist y p at hy
    have hp := b.pos.trans hy
    by_cases h : R ≤ dist y p
    · exact ⟨y,dist_pos.mp hp,b.far p y h⟩
    have hc : Continuous (stretch r R) := by unfold stretch; fun_prop
    obtain ⟨d,hd,he⟩ := intermediate_value_Icc (b.pos.trans b.lt).le hc.continuousOn
      (show dist y p ∈ Icc (stretch r R 0) (stretch r R R) by
        rw [b.zero,b.out le_rfl]; exact ⟨hy.le, le_of_not_ge h⟩)
    have hd0 : 0 < d := b.mono.lt_iff_lt.mp (by rw [b.zero,he]; exact hy)
    have h1 := (le_of_not_ge h).trans b.small.le
    have hd1 := hd.2.trans b.small.le
    let x := point p d (dir p y) ⟨hd.1,hd1⟩ (tangent p y (dist_pos.mp hp) h1)
    have ex : dist x p = d := pd ..
    have nx := dist_pos.mp (hd0.trans_eq ex.symm)
    have dx := back p x (ex.symm ▸ hd1)
    rw [ex] at dx
    have ed : dir p x = dir p y := polar_inj p ⟨hd0,hd1⟩ dx
    refine ⟨x,nx,Subtype.ext ?_⟩
    rw [b.near p x nx (ex.symm ▸ hd1), ex, he, ed, back p y h1]
end Buffer

lemma polar_cont {X : Type} [TopologicalSpace X] {z : X} (p : S n)
    {d : X → ℝ} {v : X → Eucl n} (hd : ContinuousAt d z) (hv : ContinuousAt v z)
    (hn : v z ≠ 0) :
    ContinuousAt (fun x => polar p (stretch r R (d x)) (NormedSpace.normalize (v x))) z := by
  have hs : ContinuousAt (fun x => stretch r R (d x)) z := by unfold stretch; fun_prop
  have hh : ContinuousAt (fun x => NormedSpace.normalize (v x)) z :=
    (hv.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul hv
  unfold polar make a c
  fun_prop

lemma Buffer.cont (b : Buffer r R) (p : S n) : ContinuousOn (b.jump p) {p}ᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hd : Continuous (fun y : S n => dist y p) := by fun_prop
  by_cases h : dist x p < 1
  · apply tendsto_subtype_rng.mpr
    have hv : Continuous (fun y : S n => proj p y.val) := by unfold proj; fun_prop
    apply (polar_cont (r := r) (R := R) p hd.continuousAt hv.continuousAt
      (pnz p x hx h.le)).congr
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h),
      isOpen_compl_singleton.mem_nhds hx] with y hy hn
    exact (b.near p y hn (le_of_lt hy)).symm
  · apply continuousAt_id.congr
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (b.small.trans_le
      (le_of_not_gt h)))] with y hy
    exact (b.far p y (le_of_lt hy)).symm

open scoped InnerProductSpace
abbrev Plane (p : S (n+1)) := (ℝ ∙ p.val)ᗮ

lemma dim (p : S (n+1)) : Module.finrank ℝ (Plane p) = n := by
  have : Fact (Module.finrank ℝ (Eucl (n+1)) = n+1) := ⟨by simp [Eucl]⟩
  exact Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (by rw [unit]; norm_num))

lemma cap_exists (p : S (n+1)) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ f : C(↥(Disk n), S (n+1)), IsEmbedding f ∧
      range f = {x | dist x p ≤ r} ∧ f '' {v | ‖v.val‖ < 1} = {x | dist x p < r} := by
  let e : Eucl n ≃ₗᵢ[ℝ] Plane p :=
    ((stdOrthonormalBasis ℝ (Plane p)).reindex (finCongr (dim p))).repr.symm
  let v (x : ↥(Disk n)) := r • (e x.val).val
  have nv (x : ↥(Disk n)) : ‖v x‖ = r * ‖x.val‖ := by
    rw [show v x = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      Submodule.norm_coe, e.norm_map]
  have bd (x : ↥(Disk n)) : ‖v x‖ ≤ r := by
    rw [nv]
    exact mul_le_of_le_one_right hr.le (by simpa only [Disk,Metric.mem_closedBall,dist_zero_right] using x.property)
  have prop (x : ↥(Disk n)) := data p ⟨norm_nonneg _,(bd x).trans hr1⟩ rfl
    (show ⟪v x,p.val⟫ = 0 by
      rw [show v x = r • _ from rfl, real_inner_smul_left,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e x.val).property,mul_zero])
  let f : C(↥(Disk n), S (n+1)) :=
    ⟨fun x => ⟨_,(prop x).1⟩, by
      apply Continuous.subtype_mk
      unfold make a c v
      fun_prop⟩
  have df (x) : dist (f x) p = ‖v x‖ := (prop x).2
  have sur (y : S (n+1)) (hy : dist y p ≤ r) : ∃ x, f x = y := by
    have hd := hy.trans hr1
    let w : Plane p := ⟨proj p y.val, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (orth p _)⟩
    let t := c (dist y p)
    have ht : 0 < t := cp ⟨dist_nonneg,hd⟩
    let z := e.symm (r⁻¹ • t⁻¹ • w)
    have hz : ‖z‖ = r⁻¹ * dist y p := by
      have hw : ‖w‖ = t * dist y p := (decomp p y hd).1
      simp [z, norm_smul, hw, abs_of_pos hr, abs_of_pos ht,
        ht.ne']
    let x : ↥(Disk n) := ⟨z, by
      rw [Disk, Metric.mem_closedBall,dist_zero_right,hz,inv_mul_le_iff₀ hr,mul_one]
      exact hy⟩
    have vx : t • v x = proj p y.val := by
      change t • r • (e (e.symm _)).val = _
      rw [e.apply_symm_apply, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        smul_inv_smul₀ hr.ne',smul_inv_smul₀ ht.ne']
    have nx : ‖v x‖ = dist y p := by
      rw [nv, show x.val = z from rfl,hz,mul_inv_cancel_left₀ hr.ne']
    refine ⟨x,Subtype.ext ?_⟩
    change make p ‖v x‖ (v x) = _
    rw [make,nx,vx]
    exact (decomp p y hd).2
  refine ⟨f,(f.continuous.isClosedEmbedding ?_).isEmbedding,?_,?_⟩
  · intro x y he
    have hn := (df x).symm.trans ((congrArg (dist · p) he).trans (df y))
    have hv : make p ‖v x‖ (v x) = make p ‖v y‖ (v y) := congrArg Subtype.val he
    rw [hn] at hv
    exact Subtype.ext (e.injective (Subtype.ext (smul_right_injective _ hr.ne'
      (smul_right_injective _ (cp ⟨norm_nonneg _,(bd y).trans hr1⟩).ne'
        (add_left_cancel hv)))))
  · exact Set.ext fun y => ⟨by rintro ⟨x,rfl⟩; exact (df x).trans_le (bd x),sur y⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change dist (f x) p < r
      rw [df,nv]
      exact mul_lt_of_lt_one_right hr hx
    · intro hy
      obtain ⟨x,rfl⟩ := sur y (le_of_lt hy)
      change dist (f x) p < r at hy
      rw [df,nv] at hy
      exact ⟨x,(mul_lt_mul_iff_right₀ hr).mp (by rwa [mul_one]),rfl⟩

structure Germ {n : ℕ} (f : C(↥(Disk n), S (n+1))) (p : S (n+1)) where
  emb : IsEmbedding f
  center : f ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p
  g : Eucl n → Eucl (n+1)
  L : Eucl n →L[ℝ] Eucl (n+1)
  deriv : HasFDerivAt g L 0
  inj : Function.Injective L
  agree : ∀ᶠ v in 𝓝 (0 : Eucl n), ∀ h : v ∈ Disk n, g v = (f ⟨v,h⟩).val

namespace Germ
variable {f : C(↥(Disk n), S (n+1))} {p : S (n+1)} (G : Germ f p)
include G
lemma g0 : G.g 0 = p.val := by
  rw [G.agree.self_of_nhds (Metric.mem_closedBall_self zero_le_one), G.center]

lemma perp (v : Eucl n) : ⟪G.L v,p.val⟫ = 0 := by
  have he : (fun x => ⟪G.g x,G.g x⟫) =ᶠ[𝓝 0] fun _ => (1:ℝ) := by
    filter_upwards [G.agree, Metric.closedBall_mem_nhds (0 : Eucl n) zero_lt_one] with x hx h
    rw [hx h, real_inner_self_eq_norm_sq,unit,one_pow]
  have hh := ((G.deriv.inner ℝ G.deriv).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_const (1:ℝ) (0 : Eucl n))
  have hv := DFunLike.congr_fun hh v
  simp [fderivInnerCLM_apply,G.g0, real_inner_comm p.val] at hv
  rw [real_inner_comm]; exact hv

lemma onto (u : Eucl (n+1)) (hu : ⟪u,p.val⟫ = 0) : ∃ v, G.L v = u := by
  have hr : G.L.toLinearMap.range = Plane p := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (G.perp v)
    · rw [LinearMap.finrank_range_of_inj (f := G.L.toLinearMap) G.inj,dim]
      simp [Eucl]
  have : u ∈ G.L.toLinearMap.range := hr.symm ▸
    (show u ∈ Plane p from Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu)
  exact this

def link (s : S n) := NormedSpace.normalize (G.L s.val)
lemma nz (s : S n) : G.L s.val ≠ 0 := by
  intro h
  have hs := G.inj (h.trans (map_zero G.L).symm)
  have := unit s
  rw [hs,norm_zero] at this
  exact zero_ne_one this

lemma link_tang (s : S n) : Tang p (G.link s) :=
  ⟨norm_normalize (G.nz s),by simp [link,NormedSpace.normalize,real_inner_smul_left,G.perp]⟩

lemma link_inj : Function.Injective G.link := by
  intro s t he
  have h : ‖G.L s.val‖⁻¹ • s.val = ‖G.L t.val‖⁻¹ • t.val := by
    apply G.inj
    rw [map_smul,map_smul]
    exact he
  have hh := congrArg NormedSpace.normalize h
  rw [normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (G.nz s))),
    normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (G.nz t))),
    normalize_eq_self_of_norm_eq_one (unit s),
    normalize_eq_self_of_norm_eq_one (unit t)] at hh
  exact Subtype.ext hh

lemma link_sur {u} (hu : Tang p u) : ∃ s, G.link s = u := by
  obtain ⟨v,rfl⟩ := G.onto u hu.2
  have hv : v ≠ 0 := by
    intro he
    have := hu.1
    simp [he] at this
  refine ⟨⟨NormedSpace.normalize v, by rw [Sphere,Metric.mem_sphere,dist_zero_right,
    norm_normalize hv]⟩,?_⟩
  change NormedSpace.normalize (G.L (‖v‖⁻¹ • v)) = _
  rw [map_smul, normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    normalize_eq_self_of_norm_eq_one hu.1]

abbrev D (n : ℕ) := I × S n
def ray (z : D n) := rayDisk z.1 z.2
omit G in
lemma ray_cont : Continuous (ray (n := n)) := by
  unfold ray rayDisk
  fun_prop

omit G in
lemma ray_norm (z : D n) : ‖(ray z).val‖ = z.1.val := by
  change ‖z.1.val • z.2.val‖ = _
  rw [norm_smul,unit,Real.norm_eq_abs,abs_of_nonneg z.1.property.1,mul_one]

lemma away (z : D n) (hz : z.1 ≠ 0) : f (ray z) ≠ p := by
  intro he
  have h := G.emb.injective (he.trans G.center.symm)
  apply hz
  apply Subtype.ext
  rw [← ray_norm z,h]
  exact norm_zero

def diff (z : D n) := G.L z.2.val + ‖(ray z).val‖⁻¹ •
  ((f (ray z)).val - p.val - G.L (ray z).val)

lemma start (z : D n) (hz : z.1 = 0) : f (ray z) = p := by
  exact (congrArg f (show ray z = ⟨0,Metric.mem_closedBall_self zero_le_one⟩ from
    Subtype.ext (by simp [ray,rayDisk,hz]))).trans G.center

lemma diff_zero (z : D n) (hz : z.1 = 0) : G.diff z = G.L z.2.val := by
  simp [diff,ray_norm,hz]

lemma diff_cont (z : D n) (hz : z.1 = 0) : ContinuousAt G.diff z := by
  have ht : Tendsto (fun w : D n => (ray w).val) (𝓝 z) (𝓝 0) := by
    simpa only [Function.comp_apply,show (ray z).val = 0 by simp [ray,rayDisk,hz]] using!
      (continuous_subtype_val.comp ray_cont).tendsto z
  have h := (hasFDerivAt_iff_tendsto.mp G.deriv).comp ht
  have herr : Tendsto (fun w : D n => ‖(ray w).val‖⁻¹ •
      ((f (ray w)).val - p.val - G.L (ray w).val)) (𝓝 z) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply h.congr'
    filter_upwards [ht.eventually G.agree] with w hw
    simp only [Function.comp_apply,sub_zero,G.g0,hw (ray w).property,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_norm]
  unfold ContinuousAt
  rw [G.diff_zero z hz]
  have hc : Continuous (fun w : D n => G.L w.2.val) := by fun_prop
  simpa only [add_zero] using! (hc.tendsto z).add herr

lemma proj_diff (z : D n) (hz : z.1 ≠ 0) :
    NormedSpace.normalize (proj p (G.diff z)) = dir p (f (ray z)) := by
  have hp : 0 < z.1.val := lt_of_le_of_ne z.1.property.1
    (fun e => hz (Subtype.ext e.symm))
  have he : G.diff z = z.1.val⁻¹ • ((f (ray z)).val - p.val) := by
    rw [diff,ray_norm,smul_sub,show G.L (ray z).val = z.1.val • G.L z.2.val from
      map_smul G.L _ _, inv_smul_smul₀ hp.ne']
    abel
  have hproj : proj p (G.diff z) = z.1.val⁻¹ • proj p (f (ray z)).val := by
    rw [he,proj,proj,real_inner_smul_left,inner_sub_left,
      real_inner_self_eq_norm_sq,unit,one_pow]
    module
  rw [hproj,normalize_smul_of_pos (inv_pos.mpr hp)]
  rfl

variable (b : Buffer r R)
def psi (z : D n) : S (n+1) :=
  if z.1 = 0 then point p r (G.link z.2) ⟨b.pos.le,(b.lt.trans b.small).le⟩
    (G.link_tang _) else b.jump p (f (ray z))

include b
lemma psi_zero (z : D n) (hz : z.1 = 0) :
    (G.psi b z).val = polar p r (G.link z.2) := by rw [psi,ite_eq_left hz]; rfl

lemma psi_dist (z : D n) (hz : z.1 = 0) : dist (G.psi b z) p = r := by
  rw [psi,ite_eq_left hz]; exact pd ..

lemma psi_pos (z : D n) (hz : z.1 ≠ 0) : G.psi b z = b.jump p (f (ray z)) := by
  rw [psi,ite_eq_right hz]

lemma psi_cont : Continuous (G.psi b) := by
  have hf := f.continuous.comp (ray_cont (n := n))
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.1 = 0
  · apply tendsto_subtype_rng.mpr
    have hd : Continuous (fun w : D n => dist (f (ray w)) p) := hf.dist continuous_const
    have hv : ContinuousAt (fun w => proj p (G.diff w)) z :=
      (G.diff_cont z hz).sub (((G.diff_cont z hz).inner
        (𝕜 := ℝ) (continuousAt_const (y := p.val))).smul continuousAt_const)
    have he (w : D n) (hw : w.1 = 0) : proj p (G.diff w) = G.L w.2.val := by
      simp [proj,G.diff_zero w hw,G.perp]
    apply (polar_cont (r := r) (R := R) p hd.continuousAt hv
      (by rw [he z hz]; exact G.nz _)).congr
    have hl : dist (f (ray z)) p < 1 := by rw [G.start z hz,dist_self]; exact zero_lt_one
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hl)] with w hw
    by_cases h : w.1 = 0
    · rw [he w h,G.start w h,dist_self,b.zero,G.psi_zero b w h]
      rfl
    · rw [G.proj_diff w h,G.psi_pos b w h,b.near p _ (G.away w h) (le_of_lt hw)]
  · have hj := (b.cont p).continuousAt (isOpen_compl_singleton.mem_nhds
      (show f (ray z) ∈ {p}ᶜ from G.away z hz))
    apply ((hj.comp f.continuous.continuousAt).comp (ray_cont.continuousAt (x := z))).congr
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_compl_singleton.mem_nhds
      (show z.1 ∈ ({0} : Set I)ᶜ from hz))] with w hw
    exact (G.psi_pos b w hw).symm

lemma psi_inj : Function.Injective (G.psi b) := by
  have hiff (z : D n) : dist (G.psi b z) p = r ↔ z.1 = 0 := by
    refine ⟨fun he => ?_,G.psi_dist b z⟩
    by_contra hn
    rw [G.psi_pos b z hn] at he
    exact (show r < dist (b.jump p (f (ray z))) p from
      (b.bij p).mapsTo (G.away z hn)).ne' he
  intro z w h
  have he : z.1 = 0 ↔ w.1 = 0 := by rw [← hiff,← hiff,h]
  by_cases hz : z.1 = 0
  · have hw := he.mp hz
    have hv := congrArg Subtype.val h
    rw [G.psi_zero b z hz,G.psi_zero b w hw] at hv
    exact Prod.ext (hz.trans hw.symm) (G.link_inj (polar_inj p
      ⟨b.pos,(b.lt.trans b.small).le⟩ hv))
  · have hw := mt he.mpr hz
    rw [G.psi_pos b z hz,G.psi_pos b w hw] at h
    have hr := G.emb.injective ((b.bij p).injOn (G.away z hz) (G.away w hw) h)
    have ht : z.1.val = w.1.val := by rw [← ray_norm z,← ray_norm w,hr]
    have hv : z.1.val • z.2.val = w.1.val • w.2.val := congrArg Subtype.val hr
    rw [← ht] at hv
    exact Prod.ext (Subtype.ext ht) (Subtype.ext
      (smul_right_injective _ (show z.1.val ≠ 0 from fun e => hz (Subtype.ext e)) hv))

lemma rim : range (fun s => G.psi b (0,s)) = {x | dist x p = r} := by
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    exact G.psi_dist b _ rfl
  · intro hy
    change dist y p = r at hy
    have h1 := hy.trans_le (b.lt.trans b.small).le
    obtain ⟨s,hs⟩ := G.link_sur (tangent p y (dist_pos.mp (b.pos.trans_eq hy.symm)) h1)
    refine ⟨s,Subtype.ext ?_⟩
    rw [G.psi_zero b _ rfl,hs,← hy,back p y h1]
end Germ
end Radial

open Radial
theorem openPoint : openingStatement := by
  intro k _ _ f p hf hp hg r R hr hR h1
  obtain ⟨g,hg,hi,ha⟩ := hg
  let G : Germ f p := ⟨hf,hp,g,_,(hg.differentiableAt (by simp)).hasFDerivAt,hi,ha⟩
  let b : Buffer r R := ⟨hr,hR,h1⟩
  obtain ⟨cap,emb,body,core⟩ := cap_exists p hr (hR.trans h1).le
  exact ⟨⟨b.jump p,b.cont p,b.bij p,b.far p,⟨G.psi b,G.psi_cont b⟩,
    ((G.psi_cont b).isClosedEmbedding (G.psi_inj b)).isEmbedding,
    fun t s ht => G.psi_pos b (t,s) ht.ne',G.rim b,cap,emb,body,core⟩⟩

end IndexGeometry.TOP08.MonoCells
