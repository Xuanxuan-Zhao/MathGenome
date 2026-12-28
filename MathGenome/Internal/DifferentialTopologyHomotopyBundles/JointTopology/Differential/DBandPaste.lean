import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandPaste
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

noncomputable section
namespace JointTopology.Bands.Planar.Paste
open HandleData Fitting Seams Set Filter Topology SmoothManifolds.ModelData
open scoped ContDiff
universe u
set_option maxHeartbeats 1000000

variable {e : ℝ} {φ : RoundCompare.Profile e} {b : Prop} [Decidable b]

def U (p : Plane) := 1-p.1^2-p.2^2
def Vt (p : Plane) := c^2-p.2^2
def uv (p : Plane) : Plane := (U p,Vt p)

lemma width_iff (p : Plane) :
    |p.2| ≤ width φ p.1 ↔ -φ.f (U p - Vt p) ≤ U p + Vt p := by
  unfold width U Vt c
  rw [show 1-p.1^2-p.2^2-((3/5:ℝ)^2-p.2^2) = 1-(3/5:ℝ)^2-p.1^2 by ring]
  have h := (neg_le_abs (1-(3/5:ℝ)^2-p.1^2)).trans (φ.bounds _).1
  rw [Real.le_sqrt (abs_nonneg _) (by linarith),sq_abs]
  constructor <;> intro <;> linarith

lemma old (p : Plane) (h : 0 ≤ U p ∨ 0 ≤ Vt p) : |p.2| ≤ width φ p.1 := by
  rw [width_iff]
  have t := (φ.bounds (U p - Vt p)).1
  rcases h with h|h
  · linarith [le_abs_self (U p - Vt p)]
  · linarith [neg_le_abs (U p - Vt p)]

/-- The coarse bound suffices because the fitted square has half-width ρ/2 and e < ρ/100. -/
lemma small {x y : ℝ} (h : -φ.f (x-y) ≤ x+y) (hx : x < 0) (hy : y < 0) :
    |x| < 2*e ∧ |y| < 2*e := by
  have lt : |x-y| < e := by
    by_contra! he
    rw [φ.tail _ he] at h
    cases le_total 0 (x-y) with
    | inl l => rw [abs_of_nonneg l] at h; linarith
    | inr l => rw [abs_of_nonpos l] at h; linarith
  rw [abs_of_neg hx, abs_of_neg hy]
  constructor <;> linarith [(φ.bounds (x-y)).2]

lemma sign_cases (ξ : Sphere 1) : ξ.val 0 = 1 ∨ ξ.val 0 = -1 := by
  exact sq_eq_one_iff.mp (sign_sq ξ)

lemma unit (x : ℝ) (hx : x^2 = 1) : ‖(!₂[x] : V 1)‖ = 1 := by
  have h : ‖(!₂[x] : V 1)‖^2 = 1 := by simpa [EuclideanSpace.real_norm_sq_eq] using hx
  nlinarith [norm_nonneg (!₂[x] : V 1)]

lemma chooseSign (x : ℝ) : ∃ ξ : Sphere 1, ξ.val 0 * x = |x| := by
  by_cases h : 0 ≤ x
  · exact ⟨⟨!₂[1],unit _ (by norm_num)⟩,show 1*x = |x| by rw [one_mul,abs_of_nonneg h]⟩
  · exact ⟨⟨!₂[-1],unit _ (by norm_num)⟩,show -1*x = |x| by rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]⟩

lemma uniq {ξ ζ : Sphere 1} {x : ℝ} (h : 0 < ξ.val 0*x) (k : 0 < ζ.val 0*x) : ξ = ζ := by
  apply Subtype.ext
  ext i
  fin_cases i
  change ξ.val 0 = ζ.val 0
  rcases sign_cases ξ with a|a <;> rcases sign_cases ζ with d|d <;> rw [a] at h ⊢ <;>
    rw [d] at k ⊢ <;> linarith

lemma norm1 (v : V 1) : ‖v‖ = |v 0| := by
  have h : ‖v‖^2 = |v 0|^2 := by simp [EuclideanSpace.real_norm_sq_eq]
  nlinarith [norm_nonneg v,abs_nonneg (v 0)]

lemma norm2 (v : V 2) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma disk_ok (p : Plane) : ‖(!₂[p.1,p.2] : V 2)‖ ≤ 1 ↔ 0 ≤ U p := by
  have h : ‖(!₂[p.1,p.2] : V 2)‖^2 = p.1^2+p.2^2 := norm2 _
  unfold U
  constructor <;> intro <;> nlinarith [norm_nonneg (!₂[p.1,p.2] : V 2)]


abbrev H := Handle 1 1
abbrev hv (x : H) := (x.1.val,x.2.val)
def dv (p : Plane) : V 2 := !₂[p.1,p.2]
def bv (b : Prop) [Decidable b] (ξ : Sphere 1) (p : Plane) : V 1 × V 1 :=
  (!₂[(2*ξ.val 0-p.1)/(2-L p.2)],!₂[σ b (ξ.val 0)*p.2/c])
def rev (b : Prop) [Decidable b] (ξ : Sphere 1) (x : V 1 × V 1) : Plane :=
  let t := σ b (ξ.val 0)*c*x.2 0
  (2*ξ.val 0-x.1 0*(2-L t),t)

lemma v1ext {x y : V 1} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

lemma hext {x y : H} (h : hv x = hv y) : x = y :=
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

lemma dext {p q : Plane} (h : dv p = dv q) : p = q :=
  Prod.ext (congrArg (fun x : V 2 => x 0) h) (congrArg (fun x : V 2 => x 1) h)

lemma v_ok {p : Plane} : 0 ≤ Vt p ↔ |p.2| ≤ c := by
  unfold Vt c
  constructor <;> intro <;> nlinarith [sq_abs p.2,abs_nonneg p.2]

lemma Lbounds {t : ℝ} (h : |t| ≤ c) : 0 < L t ∧ L t ≤ 1 ∧ L t ^ 2 = 1-t^2 := by
  unfold L
  unfold c at h
  have a : 0 < 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
  exact ⟨Real.sqrt_pos.mpr a,by nlinarith [Real.sq_sqrt a.le,sq_nonneg t],Real.sq_sqrt a.le⟩

lemma Lsign (b : Prop) [Decidable b] (ξ : Sphere 1) (t : ℝ) :
    L (σ b (ξ.val 0)*t) = L t := by simp [L,mul_pow,σ_sq]

lemma rev_bv (b : Prop) [Decidable b] (ξ : Sphere 1) (p : Plane) (v : 0 ≤ Vt p) :
    rev b ξ (bv b ξ p) = p := by
  have t : σ b (ξ.val 0)*c*(σ b (ξ.val 0)*p.2/c) = p.2 := by
    have := σ_sq b ξ
    unfold c
    linear_combination p.2 * this
  have a := (Lbounds (v_ok.mp v)).2.1
  change (2*ξ.val 0 - (2*ξ.val 0-p.1)/(2-L p.2)*(2-L (σ b (ξ.val 0)*c*(σ b (ξ.val 0)*p.2/c))),
    σ b (ξ.val 0)*c*(σ b (ξ.val 0)*p.2/c)) = p
  rw [t,div_mul_cancel₀ _ (by linarith : 2-L p.2 ≠ 0),sub_sub_cancel]

lemma bandLift (b : Prop) [Decidable b] (ξ : Sphere 1) (p : Tile φ)
    (pos : 0 < ξ.val 0*p.val.1) (u : U p.val ≤ 0) (v : 0 ≤ Vt p.val) :
    ∃ x : H, hv x = bv b ξ p.val := by
  obtain ⟨l,m,n⟩ := Lbounds (v_ok.mp v)
  have a : (ξ.val 0*p.val.1)^2 = p.val.1^2 := by rw [mul_pow,sign_sq,one_mul]
  have lo : L p.val.2 ≤ ξ.val 0*p.val.1 := by unfold U at u; nlinarith
  have hi : ξ.val 0*p.val.1 < 3 := by
    have h := abs_lt.mp p.property.1
    rcases sign_cases ξ with d|d <;> rw [d] <;> linarith
  refine ⟨(⟨(bv b ξ p.val).1,?_⟩,⟨(bv b ξ p.val).2,?_⟩),rfl⟩
  · rw [norm1]
    change |(2*ξ.val 0-p.val.1)/(2-L p.val.2)| ≤ 1
    rw [abs_div,abs_of_pos (by linarith : 0 < 2-L p.val.2),div_le_iff₀ (by linarith),abs_le]
    rcases sign_cases ξ with d|d <;> rw [d] at lo hi ⊢ <;> constructor <;> linarith
  · rw [norm1]
    change |σ b (ξ.val 0)*p.val.2/c| ≤ 1
    have t := v_ok.mp v
    rw [abs_div,abs_mul,show |σ b (ξ.val 0)| = 1 by
      nlinarith [sq_abs (σ b (ξ.val 0)),σ_sq b ξ,abs_nonneg (σ b (ξ.val 0))],
      one_mul,abs_of_pos (by unfold c; norm_num : 0 < c),div_le_iff₀ (by unfold c; norm_num),one_mul]
    exact t

lemma ofHandle (b : Prop) [Decidable b] (x : H) :
    ∃ p : Tile φ, ∃ ξ : Sphere 1, 0 < ξ.val 0*p.val.1 ∧ U p.val ≤ 0 ∧
      0 ≤ Vt p.val ∧ hv x = bv b ξ p.val := by
  obtain ⟨ξ,hξ⟩ := chooseSign (x.1.val 0)
  let p := rev b ξ (hv x)
  have ht : p.2 = σ b (ξ.val 0) * c * x.2.val 0 := rfl
  have hx := x.1.property
  have hy := x.2.property
  rw [norm1] at hx hy
  have v : 0 ≤ Vt p := by
    unfold Vt
    rw [ht,mul_pow,mul_pow,σ_sq]
    unfold c
    nlinarith [sq_abs (x.2.val 0),abs_nonneg (x.2.val 0)]
  obtain ⟨l,m,n⟩ := Lbounds (v_ok.mp v)
  have a : ξ.val 0*p.1 = 2-|x.1.val 0| *(2-L p.2) := by
    rw [← hξ, show p.1 = 2*ξ.val 0-x.1.val 0*(2-L p.2) from rfl]
    linear_combination 2 * sign_sq ξ
  have lo : L p.2 ≤ ξ.val 0*p.1 := by nlinarith
  have hi : ξ.val 0*p.1 ≤ 2 := by nlinarith [abs_nonneg (x.1.val 0)]
  have u : U p ≤ 0 := by
    have z : (ξ.val 0*p.1)^2 = p.1^2 := by rw [mul_pow,sign_sq,one_mul]
    unfold U; nlinarith
  have h : |p.1| < 3 := by
    rw [abs_lt]
    rcases sign_cases ξ with d|d <;> rw [d] at lo hi <;> constructor <;> linarith
  refine ⟨⟨p,h,old p (.inr v)⟩,ξ,l.trans_le lo,u,v,Prod.ext (v1ext ?_) (v1ext ?_)⟩
  · change x.1.val 0 = (2*ξ.val 0-p.1)/(2-L p.2)
    rw [eq_div_iff (by linarith), show p.1 = 2*ξ.val 0-x.1.val 0*(2-L p.2) from rfl]
    ring
  · change x.2.val 0 = σ b (ξ.val 0)*p.2/c
    rw [ht]; unfold c
    linear_combination -x.2.val 0 * σ_sq b ξ

def back (b : Prop) [Decidable b] (r : Rim 1 1) (q : Plane) : Plane :=
  (r.1.val 0*X q.1 q.2,σ b (r.1.val 0)*Z (r.2.val 0) q.2)

def Side (b : Prop) [Decidable b] (r : Rim 1 1) (p : Plane) :=
  0 < r.1.val 0*p.1 ∧ 0 < r.2.val 0*(σ b (r.1.val 0)*p.2)

lemma side_unique {r s : Rim 1 1} {p : Plane} (a : Side b r p) (d : Side b s p) : r = s := by
  have h := uniq a.1 d.1
  exact Prod.ext h (uniq a.2 (by rw [h]; exact d.2))

lemma root_sign {x t : ℝ} (a : x^2 = 1) (d : 0 < x*t) : x*Real.sqrt (t^2) = t := by
  rw [Real.sqrt_sq_eq_abs]
  rcases sq_eq_one_iff.mp a with h|h <;> subst x
  · rw [abs_of_pos (by linarith),one_mul]
  · rw [abs_of_neg (by linarith),neg_one_mul,neg_neg]

lemma back_uv {r : Rim 1 1} {p : Plane} (h : Side b r p) : back b r (uv p) = p := by
  have a : X (U p) (Vt p) = Real.sqrt (p.1^2) := by
    unfold X U Vt; congr 1; ring
  have d : Z (r.2.val 0) (Vt p) = r.2.val 0 * Real.sqrt (p.2^2) := by
    unfold Z Vt; rw [sub_sub_cancel]
  unfold back uv
  dsimp only
  rw [a,d,root_sign (sign_sq _) h.1,← mul_assoc,
    root_sign (by rw [mul_pow,σ_sq,sign_sq,one_mul]) (by linarith [h.2])]
  
lemma corner_ok {ρ : ℝ} (hr : ρ < 1/100) {q : Plane} (hq : q ∈ square (ρ/2)) :
    0 < 1-c^2+q.2-q.1 ∧ 0 < c^2-q.2 ∧ 1-c^2+q.2-q.1 < 9 := by
  have a := abs_lt.mp hq.1
  have d := abs_lt.mp hq.2
  unfold c; constructor <;> [skip;constructor] <;> linarith

lemma getSide (b : Prop) [Decidable b] {ρ : ℝ} (hr : ρ < 1/100) {p : Plane}
    (hq : uv p ∈ square (ρ/2)) : ∃ r, Side b r p := by
  obtain ⟨a,d,_⟩ := corner_ok hr hq
  simp only [uv,U,Vt] at a d
  obtain ⟨ξ,hξ⟩ := chooseSign p.1
  obtain ⟨η,hη⟩ := chooseSign (σ b (ξ.val 0)*p.2)
  refine ⟨(ξ,η), hξ.symm ▸ ?_, ?_⟩
  · exact abs_pos.mpr (by intro h; rw [h] at a; linarith)
  · change 0 < η.val 0*(σ b (ξ.val 0)*p.2)
    rw [hη]
    exact abs_pos.mpr (mul_ne_zero (by have := σ_sq b ξ; grind) (by intro h; rw [h] at d; linarith))

lemma fromCorner (b : Prop) [Decidable b] (r : Rim 1 1) {ρ : ℝ} (hr : ρ < 1/100)
    {q : Plane} (hq : q ∈ square (ρ/2)) :
    uv (back b r q) = q ∧ Side b r (back b r q) ∧ |(back b r q).1| < 3 := by
  obtain ⟨a,d,m⟩ := corner_ok hr hq
  have x : X q.1 q.2 ^ 2 = 1-c^2+q.2-q.1 := Real.sq_sqrt a.le
  have z : Z (r.2.val 0) q.2 ^ 2 = c^2-q.2 := by
    rw [Z,mul_pow,sign_sq,one_mul,Real.sq_sqrt d.le]
  simp only [uv,U,Vt,Side,back,mul_pow,σ_sq,sign_sq,one_mul,x,z]
  refine ⟨Prod.ext (by dsimp; ring) (by dsimp; ring),⟨?_,?_⟩,?_⟩
  · rw [← mul_assoc,← sq,sign_sq,one_mul]; exact Real.sqrt_pos.mpr a
  · rw [← mul_assoc (σ _ _),← sq,σ_sq,one_mul,Z,← mul_assoc,← sq,sign_sq,one_mul]
    exact Real.sqrt_pos.mpr d
  · have t := sq_abs (r.1.val 0*X q.1 q.2)
    rw [mul_pow,sign_sq,x] at t
    nlinarith

lemma edge {p : Plane} {ξ : Sphere 1} {x : H}
    (pos : 0 < ξ.val 0*p.1) (u : U p = 0) (v : 0 ≤ Vt p) (hx : hv x = bv b ξ p) :
    x = wall (ξ,x.2) ∧ dv p = (standard b (ξ,x.2)).val := by
  obtain ⟨l,m,n⟩ := Lbounds (v_ok.mp v)
  have a : ξ.val 0*p.1 = L p.2 := by
    have h : (ξ.val 0*p.1)^2 = p.1^2 := by rw [mul_pow,sign_sq,one_mul]
    unfold U at u; nlinarith
  have d : p.1 = ξ.val 0*L p.2 := by rw [← a,← mul_assoc,← sq,sign_sq,one_mul]
  have t : x.2.val 0 = σ b (ξ.val 0)*p.2/c := congrArg (fun w : V 1 × V 1 => w.2 0) hx
  constructor
  · refine Prod.ext (Subtype.ext (v1ext ?_)) rfl
    change x.1.val 0 = ξ.val 0
    have h : x.1.val 0 = (2*ξ.val 0-p.1)/(2-L p.2) := congrArg (fun w : V 1 × V 1 => w.1 0) hx
    rw [h,div_eq_iff (by linarith),d]; ring
  · change dv p = dv (ξ.val 0*Real.sqrt (1-c^2*(x.2.val 0)^2),σ b (ξ.val 0)*c*x.2.val 0)
    apply congrArg dv
    apply Prod.ext
    · dsimp
      rw [t, div_pow,mul_pow,σ_sq,one_mul,mul_div_cancel₀ _ (by unfold c; norm_num : c^2 ≠ 0)]
      exact d
    · dsimp; rw [t]; unfold c
      linear_combination -p.2 * σ_sq b ξ

structure Data (W Y : Body.{u} 2) (b : Prop) [Decidable b] {e : ℝ} (φ : RoundCompare.Profile e) where
  a : Wall 1 1 → W.X
  A : Attachment W Y a
  ρ : ℝ
  hr : ρ < A.rounding.radius
  tiny : ρ < 1/100
  he : 0 < e
  es : e < ρ/100
  graph : A.rounding.graph = -φ.f
  i : W.X → Y.X
  j : H → Y.X
  core : CoreMaps A i j
  d : Disk 2 ≃ₜ W.X
  k : H ≃ₜ H
  fit : Fitted A b (ρ/2) d k
  cross : Crossing (W := W) (Y := Y) i j d k b

variable {W Y : Body.{u} 2} (D : Data W Y b φ)
namespace Data
abbrev R := D.A.rounding
abbrev left (x : Disk 2) := D.i (D.d x)
abbrev right (x : H) := D.j (D.k x)

lemma seam (z : Wall 1 1) : D.left (standard b z) = D.right (wall z) := by
  have h : D.k (wall z) ∈ range wall := D.fit.walls ▸
    (show D.k (wall z) ∈ D.k '' range wall from ⟨_,⟨z,rfl⟩,rfl⟩)
  obtain ⟨w,hw⟩ := h
  exact (D.core.meet _ _).mpr ⟨w,((D.fit.meet z w).mpr hw.symm).symm,hw⟩

lemma domain (p : Tile φ) (h : uv p.val ∈ square (D.ρ/2)) : uv p.val ∈ D.R.domain := by
  rw [R,D.A.rounding.shape]
  refine ⟨⟨h.1.trans (by linarith [D.hr,D.es,D.he]),h.2.trans (by linarith [D.hr,D.es,D.he])⟩,?_⟩
  rw [D.graph]
  exact (width_iff _).mp p.property.2

lemma near (p : Tile φ) (u : U p.val < 0) (v : Vt p.val < 0) :
    uv p.val ∈ square (D.ρ/2) := by
  obtain ⟨s,t⟩ := small ((width_iff _).mp p.property.2) u v
  exact ⟨s.trans (by linarith [D.es,D.he]),t.trans (by linarith [D.es,D.he])⟩

/-- The disk and band prescriptions include their common wall. Only points outside both pieces require a third prescription. -/
def Rules (p : Tile φ) (y : Y.X) : Prop :=
  (∀ x : Disk 2, x.val = dv p.val → y = D.left x) ∧
  (∀ (ξ : Sphere 1) (x : H), 0 < ξ.val 0*p.val.1 → U p.val ≤ 0 → 0 ≤ Vt p.val →
    hv x = bv b ξ p.val → y = D.right x) ∧
  (∀ (r : Rim 1 1) (q : D.R.domain), Side b r p.val → U p.val < 0 → Vt p.val < 0 →
    q.val = uv p.val → y = D.R.chart (r,q))

lemma posSign {p : Plane} (u : U p ≤ 0) (v : 0 ≤ Vt p) : ∃ ξ : Sphere 1, 0 < ξ.val 0*p.1 := by
  obtain ⟨ξ,h⟩ := chooseSign p.1
  refine ⟨ξ,by rw [h]; apply abs_pos.mpr; intro t; unfold U at u; rw [t] at u; unfold Vt c at v; linarith⟩

lemma rules (p : Tile φ) : ∃ y, D.Rules p y := by
  rcases le_or_gt 0 (U p.val) with u|u
  · let x : Disk 2 := ⟨dv p.val,(disk_ok _).mpr u⟩
    refine ⟨D.left x,fun w hw => congrArg D.left (Subtype.ext hw.symm),?_,fun _ _ _ h => (h.not_ge u).elim⟩
    intro ξ w pos l v hw
    obtain ⟨a,t⟩ := edge pos (le_antisymm l u) v hw
    exact (congrArg D.left (Subtype.ext t)).trans ((D.seam (ξ,w.2)).trans (congrArg D.right a.symm))
  rcases le_or_gt 0 (Vt p.val) with v|v
  · obtain ⟨ξ,pos⟩ := posSign u.le v
    obtain ⟨x,hx⟩ := bandLift b ξ p pos u.le v
    refine ⟨D.right x,?_,?_,fun _ _ _ _ h => (h.not_ge v).elim⟩
    · intro w hw
      exact (u.not_ge ((disk_ok _).mp (show ‖dv p.val‖ ≤ 1 by rw [← hw]; exact w.property))).elim
    · intro ζ w s _ _ hw
      obtain rfl := uniq pos s
      exact congrArg D.right (hext (hx.trans hw.symm))
  have m := D.near p u v
  obtain ⟨r,hr⟩ := getSide b D.tiny m
  refine ⟨D.R.chart (r,⟨_,D.domain p m⟩),?_,fun _ _ _ _ t => (v.not_ge t).elim,?_⟩
  · intro w hw
    exact (u.not_ge ((disk_ok _).mp (show ‖dv p.val‖ ≤ 1 by rw [← hw]; exact w.property))).elim
  · intro s q hs _ _ hq
    exact congrArg D.R.chart (Prod.ext (side_unique hr hs) (Subtype.ext hq.symm))

def f (p : Tile φ) := (D.rules p).choose
lemma spec (p : Tile φ) : D.Rules p (D.f p) := (D.rules p).choose_spec

/-- In the fitted square all three prescriptions are restrictions of the same chart. -/
lemma corner (p : Tile φ) (r : Rim 1 1) (s : Side b r p.val)
    (m : uv p.val ∈ square (D.ρ/2)) :
    D.f p = D.R.chart (r,⟨_,D.domain p m⟩) := by
  have n : uv p.val ∈ square D.R.radius :=
    ⟨m.1.trans (by unfold R; linarith [D.hr,D.es,D.he]),m.2.trans (by unfold R; linarith [D.hr,D.es,D.he])⟩
  have t := back_uv s
  rcases le_or_gt 0 (U p.val) with u|u
  · let z : Rim 1 1 × leftHalf D.R.radius := (r,⟨uv p.val,n,u⟩)
    obtain ⟨q,hq,eq⟩ := D.core.diskCoord z
    have h : (D.d.symm (D.R.left z)).val = dv p.val :=
      (D.fit.left r z.2 m).trans (congrArg dv t)
    rw [(D.spec p).1 _ h,left,Homeomorph.apply_symm_apply,eq]
    exact congrArg D.R.chart (Prod.ext rfl (Subtype.ext hq))
  rcases le_or_gt 0 (Vt p.val) with v|v
  · let z : Rim 1 1 × quadrant D.R.radius := (r,⟨uv p.val,n,u.le,v⟩)
    obtain ⟨q,hq,eq⟩ := D.core.bandCoord z
    have h : hv (D.k.symm (D.R.right z)) = bv b r.1 p.val := by
      refine (D.fit.right r z.2 m).trans ?_
      generalize ht : uv p.val = w at t
      change bandVec r (uv p.val).1 (uv p.val).2 = _
      rw [ht,← t]
      unfold bandVec bv back
      dsimp only
      rw [Lsign,← mul_assoc (σ _ _),← sq,σ_sq,one_mul, L,
        show 2*r.1.val 0-r.1.val 0*X w.1 w.2 = r.1.val 0*(2-X w.1 w.2) by ring]
    rw [(D.spec p).2.1 _ _ s.1 u.le v h,right,Homeomorph.apply_symm_apply,eq]
    exact congrArg D.R.chart (Prod.ext rfl (Subtype.ext hq))
  exact (D.spec p).2.2 _ _ s u v rfl


lemma onto : Function.Surjective D.f := by
  intro y
  by_cases h : y ∈ range D.i ∪ range D.j
  · rcases h with ⟨z,rfl⟩|⟨z,rfl⟩
    · let x := D.d.symm z
      let p : Plane := (x.val 0,x.val 1)
      have t : x.val = dv p := by ext i; fin_cases i <;> rfl
      have u := (disk_ok p).mp (show ‖dv p‖ ≤ 1 by rw [← t]; exact x.property)
      have l : |p.1| < 3 := by unfold U at u; rw [abs_lt]; constructor <;> nlinarith [sq_nonneg p.2]
      refine ⟨⟨p,l,old p (.inl u)⟩,((D.spec _).1 x t).trans ?_⟩
      simp [left,x]
    · obtain ⟨p,ξ,s,u,v,t⟩ := ofHandle (φ := φ) b (D.k.symm z)
      exact ⟨p,((D.spec p).2.1 ξ _ s u v t).trans (congrArg D.j (D.k.apply_symm_apply z))⟩
  rw [D.core.cover,mem_compl_iff,not_not] at h
  obtain ⟨⟨r,q⟩,⟨u,v⟩,rfl⟩ := h
  have hq := (Set.ext_iff.mp D.A.rounding.shape q.val).mp q.property
  have g := hq.2
  rw [D.graph,Pi.neg_apply] at g
  obtain ⟨a,d⟩ := small g u v
  have m : q.val ∈ square (D.ρ/2) := ⟨a.trans (by linarith [D.es,D.he]),d.trans (by linarith [D.es,D.he])⟩
  obtain ⟨t,s,l⟩ := fromCorner b r D.tiny m
  have w : |(back b r q.val).2| ≤ width φ (back b r q.val).1 := by
    rw [width_iff]
    exact (show ∀ z : Plane, z = q.val → -φ.f (z.1-z.2) ≤ z.1+z.2 from fun _ h => h.symm ▸ g) _ t
  exact ⟨⟨_,l,w⟩,(D.spec _).2.2 r q s (by change (uv _).1 < 0; rw [t]; exact u)
    (by change (uv _).2 < 0; rw [t]; exact v) t.symm⟩

def BandAt (p : Tile φ) (x : H) : Prop :=
  ∃ ξ : Sphere 1, 0 < ξ.val 0*p.val.1 ∧ U p.val ≤ 0 ∧ 0 ≤ Vt p.val ∧ hv x = bv b ξ p.val

/-- Assign points on the attaching wall to the band so that the three images are disjoint. -/
lemma classify (p : Tile φ) :
    (∃ x : Disk 2, x.val = dv p.val ∧ D.f p = D.left x ∧ D.f p ∉ range D.j) ∨
    (∃ x : H, BandAt (b := b) p x ∧ D.f p = D.right x) ∨
    (∃ (r : Rim 1 1) (q : D.R.domain), back b r q.val = p.val ∧
      D.f p = D.R.chart (r,q) ∧ D.f p ∉ range D.i ∪ range D.j) := by
  by_cases h : U p.val ≤ 0 ∧ 0 ≤ Vt p.val
  · obtain ⟨ξ,s⟩ := posSign h.1 h.2
    obtain ⟨x,t⟩ := bandLift b ξ p s h.1 h.2
    exact .inr (.inl ⟨x,⟨ξ,s,h.1,h.2,t⟩,(D.spec p).2.1 ξ x s h.1 h.2 t⟩)
  rcases le_or_gt 0 (U p.val) with u|u
  · let x : Disk 2 := ⟨_,(disk_ok _).mpr u⟩
    have hx := (D.spec p).1 x rfl
    refine .inl ⟨x,rfl,hx,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨z,hz,_⟩ := (D.core.meet _ _).mp (hx.symm.trans hy.symm)
    obtain ⟨w,hw⟩ : D.k.symm (wall z) ∈ range wall := by
      have t : wall z ∈ D.k '' range wall := by rw [D.fit.walls]; exact ⟨z,rfl⟩
      obtain ⟨w,hw,eq⟩ := t
      rw [← eq,Homeomorph.symm_apply_apply]; exact hw
    have eq : standard b w = x := D.d.injective (((D.fit.meet w z).mpr
      (by rw [hw,Homeomorph.apply_symm_apply])).trans hz)
    have t : ‖dv p.val‖ = 1 := (congrArg (fun z : Disk 2 => ‖z.val‖) eq.symm).trans (point_norm b w)
    have n : ‖dv p.val‖^2 = p.val.1^2+p.val.2^2 := norm2 _
    have l : σ b (w.1.val 0)*c*w.2.val 0 = p.val.2 := congrArg (fun z : Disk 2 => z.val 1) eq
    have m := w.2.property
    rw [norm1] at m
    apply h
    constructor
    · unfold U; rw [t] at n; linarith
    · unfold Vt; rw [← l,mul_pow,mul_pow,σ_sq]; unfold c
      nlinarith [sq_abs (w.2.val 0),abs_nonneg (w.2.val 0)]
  have v : Vt p.val < 0 := lt_of_not_ge fun k => h ⟨u.le,k⟩
  have m := D.near p u v
  obtain ⟨r,s⟩ := getSide b D.tiny m
  refine .inr (.inr ⟨r,⟨_,D.domain p m⟩,back_uv s,D.corner p r s m,?_⟩)
  rw [D.core.cover,mem_compl_iff,not_not]
  exact ⟨(r,⟨_,D.domain p m⟩),⟨u,v⟩,(D.corner p r s m).symm⟩


def Rel (b : Prop) [Decidable b] (p q : Tile φ) : Prop :=
  p = q ∨ (q.val.1 = p.val.1+4 ∨ q.val.1 = p.val.1-4) ∧
    q.val.2 = if b then p.val.2 else -p.val.2

lemma bandRel {p q : Tile φ} {x : H} (h : BandAt (b := b) p x) (k : BandAt (b := b) q x) :
    Rel b p q := by
  obtain ⟨ξ,_,_,v,t⟩ := h
  obtain ⟨ζ,_,_,w,s⟩ := k
  have a : rev b ξ (hv x) = p.val := by rw [t,rev_bv _ _ _ v]
  have d : rev b ζ (hv x) = q.val := by rw [s,rev_bv _ _ _ w]
  by_cases eq : ζ.val 0 = ξ.val 0
  · have : ζ = ξ := Subtype.ext (v1ext eq)
    subst ζ
    exact .inl (Subtype.ext (a.symm.trans d))
  have op : ζ.val 0 = -ξ.val 0 := by
    rcases sign_cases ξ with i|i <;> rcases sign_cases ζ with j|j <;> grind
  right
  rw [← a,← d]
  simp only [rev,show ∀ η : Sphere 1, L (σ b (η.val 0)*c*x.2.val 0) = L (c*x.2.val 0) by
    intro η; rw [mul_assoc,Lsign]]
  constructor
  · rcases sign_cases ξ with i|i
    · right; rw [op,i]; ring
    · left; rw [op,i]; ring
  · unfold σ; split; · rfl
    rw [op] ; ring

lemma fiber {p q : Tile φ} (h : D.f p = D.f q) : Rel b p q := by
  rcases D.classify p with ⟨x,t,a,n⟩|⟨x,t,a⟩|⟨r,z,t,a,n⟩ <;>
    rcases D.classify q with ⟨y,s,d,m⟩|⟨y,s,d⟩|⟨l,w,s,d,m⟩
  · have eq := D.d.injective (D.core.left.injective (a.symm.trans (h.trans d)))
    subst y
    exact .inl (Subtype.ext (dext (t.symm.trans s)))
  · exact (n ⟨_,(h.trans d).symm⟩).elim
  · exact (m (.inl ⟨_,a.symm.trans h⟩)).elim
  · exact (m ⟨_,a.symm.trans h⟩).elim
  · have eq := D.k.injective (D.core.right.injective (a.symm.trans (h.trans d)))
    subst y
    exact bandRel t s
  · exact (m (.inr ⟨_,a.symm.trans h⟩)).elim
  · exact (n (.inl ⟨_,(h.trans d).symm⟩)).elim
  · exact (n (.inr ⟨_,(h.trans d).symm⟩)).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (D.R.product.1.injective (a.symm.trans (h.trans d)))
    exact .inl (Subtype.ext (t.symm.trans s))

include D in
lemma outer (p : Tile φ) (h : 1 < |p.val.1|) : U p.val < 0 ∧ 0 ≤ Vt p.val := by
  have l : 1 < p.val.1^2 := by nlinarith [sq_abs p.val.1]
  have u : U p.val < 0 := by unfold U; nlinarith [sq_nonneg p.val.2]
  refine ⟨u,?_⟩
  by_contra! v
  have t : |U p.val| < D.ρ/2 := (D.near p u v).1
  unfold U at t; unfold Vt c at v
  linarith [(abs_lt.mp t).1,D.tiny]

lemma shift {p q : Tile φ} (h : q.val.1 = p.val.1+4)
    (k : q.val.2 = if b then p.val.2 else -p.val.2) : D.f p = D.f q := by
  have l := abs_lt.mp p.property.1
  have m := abs_lt.mp q.property.1
  have a : p.val.1 < -1 := by linarith
  have d : 1 < q.val.1 := by linarith
  obtain ⟨u,v⟩ := D.outer p (by linarith [neg_le_abs p.val.1])
  obtain ⟨w,z⟩ := D.outer q (by linarith [le_abs_self q.val.1])
  let ξ : Sphere 1 := ⟨!₂[-1],unit _ (by norm_num)⟩
  let ζ : Sphere 1 := ⟨!₂[1],unit _ (by norm_num)⟩
  have i : 0 < ξ.val 0*p.val.1 := by change 0 < -1*p.val.1; linarith
  have j : 0 < ζ.val 0*q.val.1 := by change 0 < 1*q.val.1; linarith
  obtain ⟨x,t⟩ := bandLift b ξ p i u.le v
  have s : bv b ξ p.val = bv b ζ q.val := by
    have r : L q.val.2 = L p.val.2 := by unfold L; rw [k]; split <;> simp
    unfold bv
    rw [r,h,k,show ξ.val 0 = -1 from rfl,show ζ.val 0 = 1 from rfl,
      show (2:ℝ)*1-(p.val.1+4) = 2*(-1)-p.val.1 by ring]
    unfold σ; split <;> simp
  exact ((D.spec p).2.1 _ _ i u.le v t).trans ((D.spec q).2.1 _ _ j w.le z (t.trans s)).symm

lemma fibers (p q : Tile φ) : D.f p = D.f q ↔ Rel b p q := by
  refine ⟨D.fiber,?_⟩
  rintro (rfl|⟨h|h,k⟩)
  · rfl
  · exact D.shift h k
  · exact (D.shift (by linarith : p.val.1 = q.val.1+4) (by rw [k]; split <;> simp)).symm


end Data

section Smooth
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {M N : Type} {l : ℕ} {s : Set (Euclidean l)} {x : s}

lemma transport {i : M → E} {j : N → F} {g : s → M} {h : s → N} {T : E → F}
    (a : ambient i s g x) (t : ContDiffAt ℝ ω T (i (g x)))
    (eq : ∀ᶠ y in 𝓝 x, T (i (g y)) = j (h y)) : ambient j s h x := by
  obtain ⟨O,o,m,G,d,r⟩ := a
  obtain ⟨B,n,k⟩ := t.contDiffOn (m := ∞) le_top (fun _ => rfl)
  have a : G x.val = i (g x) := r.eq_of_nhds
  rw [← a] at n
  obtain ⟨P,sub,op,xp⟩ := mem_nhds_iff.mp
    (inter_mem (o.mem_nhds m) ((d.contDiffAt (o.mem_nhds m)).continuousAt.preimage_mem_nhds n))
  refine ⟨P,op,xp,T ∘ G,k.comp (d.mono (sub.trans inter_subset_left)) (fun y hy => (sub hy).2),?_⟩
  filter_upwards [r,eq] with y hy e
  exact (congrArg T hy).trans e

end Smooth

namespace Data

def Regular (p : Tile φ) :=
  ContinuousAt D.f p ∧ ∀ (l : ℕ) (s : Set (Euclidean l)) (g : s → Tile φ) (x : s),
    g x = p → ContinuousAt g x → (ambient Subtype.val s g x ↔ charts Y.smooth s (D.f ∘ g) x)

/-- Transfer continuity and plot equivalence through a local lift with analytic coordinate maps in both directions. -/
lemma model {p : Tile φ} {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : M → E) (hi : IsEmbedding i) (j : M → Y.X) (hj : Continuous j)
    (plots : ∀ z, matchesAt (ambient i) (charts Y.smooth) j z)
    (T : Plane → E) (S : E → Plane) (ht : ContDiffAt ℝ ω T p.val)
    (hs : ContDiffAt ℝ ω S (T p.val))
    (loc : ∀ᶠ q in 𝓝 p, S (T q.val) = q.val ∧ ∃ z, i z = T q.val ∧ D.f q = j z) :
    D.Regular p := by
  classical
  obtain ⟨z,_⟩ := loc.self_of_nhds.2
  have lifts : ∀ q : Tile φ, ∃ y, (∃ w, i w = T q.val ∧ D.f q = j w) →
      i y = T q.val ∧ D.f q = j y := by
    intro q
    by_cases h : ∃ w, i w = T q.val ∧ D.f q = j w
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨z,fun a => (h a).elim⟩
  choose y hy using lifts
  have e1 : T ∘ Subtype.val =ᶠ[𝓝 p] i ∘ y := loc.mono fun q h => (hy q h.2).1.symm
  have e2 : D.f =ᶠ[𝓝 p] j ∘ y := loc.mono fun q h => (hy q h.2).2
  constructor
  · have cy : ContinuousAt y p := hi.isInducing.continuousAt_iff.mpr
      ((ht.continuousAt.comp continuousAt_subtype_val).congr e1)
    exact (hj.continuousAt.comp cy).congr e2.symm
  intro l s g x hx cg
  subst p
  rw [DGlue.chartsCongr _ (e2.comp_tendsto cg)]
  refine Iff.trans ?_ (plots _ l s (y ∘ g) x rfl)
  constructor
  · intro a
    exact transport a ht (e1.comp_tendsto cg)
  · intro a
    have r : T (g x).val = i ((y ∘ g) x) := e1.eq_of_nhds
    rw [r] at hs
    apply transport a hs
    filter_upwards [cg.eventually loc] with w hw
    exact (congrArg S (hy _ hw.2).1).trans hw.1

lemma diskRegular (p : Tile φ) (h : ∀ᶠ q in 𝓝 p, 0 ≤ U q.val) : D.Regular p := by
  refine D.model (M := Disk 2) Subtype.val IsEmbedding.subtypeVal D.left
    (D.core.left.continuous.comp D.d.continuous) ?_ dv (fun x => (x 0,x 1)) ?_ ?_ ?_
  · intro z l s g x hx
    exact (D.fit.disk.1 _ _ _ _ _ hx).trans (D.core.disk_plots _ _ _ (D.d ∘ g) x rfl)
  · apply contDiffAt_euclidean.mpr
    intro i; fin_cases i
    · exact contDiffAt_fst
    · exact contDiffAt_snd
  · exact (contDiffAt_euclidean.mp contDiffAt_id 0).prodMk (contDiffAt_euclidean.mp contDiffAt_id 1)
  · filter_upwards [h] with q u
    exact ⟨rfl,⟨_,(disk_ok _).mpr u⟩,rfl,(D.spec q).1 _ rfl⟩

lemma bandRegular (p : Tile φ) (u : U p.val < 0) (v : 0 ≤ Vt p.val)
    (h : ∀ᶠ q in 𝓝 p, 0 ≤ Vt q.val) : D.Regular p := by
  obtain ⟨ξ,pos⟩ := posSign u.le v
  have a := v_ok.mp v
  have n : 1-p.val.2^2 ≠ 0 := by unfold c at a; nlinarith [abs_nonneg p.val.2,sq_abs p.val.2]
  have m : 2-L p.val.2 ≠ 0 := by linarith [(Lbounds a).2.1]
  refine D.model hv (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal) D.right
    (D.core.right.continuous.comp D.k.continuous) ?_ (bv b ξ) (rev b ξ) ?_ ?_ ?_
  · intro z l s g x hx
    exact (D.fit.band _ _ _ _ _ hx).trans (D.core.band_plots _ _ _ (D.k ∘ g) x rfl)
  · apply ContDiffAt.prodMk
    · apply contDiffAt_euclidean.mpr
      intro i; fin_cases i
      change ContDiffAt ℝ ω (fun q : Plane => (2*ξ.val 0-q.1)/(2-L q.2)) p.val
      unfold L at m ⊢; fun_prop (disch := first | exact n | exact m)
    · apply contDiffAt_euclidean.mpr
      intro i; fin_cases i
      change ContDiffAt ℝ ω (fun q : Plane => σ b (ξ.val 0)*q.2/c) p.val
      unfold c; fun_prop (disch := norm_num)
  · let t := fun x : V 1 × V 1 => σ b (ξ.val 0)*c*x.2 0
    have ht : t (bv b ξ p.val) = p.val.2 := congrArg Prod.snd (rev_bv b ξ _ v)
    have h1 : ContDiffAt ℝ ω (fun x : V 1 × V 1 => x.1 0) (bv b ξ p.val) :=
      contDiffAt_euclidean.mp contDiffAt_fst 0
    have h2 : ContDiffAt ℝ ω t (bv b ξ p.val) :=
      contDiffAt_const.mul (contDiffAt_euclidean.mp contDiffAt_snd 0)
    exact (contDiffAt_const.sub (h1.mul (contDiffAt_const.sub
      ((contDiffAt_const.sub (h2.pow 2)).sqrt (by dsimp; rw [ht]; exact n))))).prodMk h2
  · have C : Continuous (fun q : Tile φ => U q.val) := by unfold U; fun_prop
    have P : Continuous (fun q : Tile φ => ξ.val 0*q.val.1) := by fun_prop
    filter_upwards [h,C.continuousAt.eventually (gt_mem_nhds u),
      P.continuousAt.eventually (lt_mem_nhds pos)] with q w l s
    obtain ⟨x,t⟩ := bandLift b ξ q s (le_of_lt l) w
    exact ⟨rev_bv b ξ _ w,x,t,(D.spec q).2.1 ξ x s (le_of_lt l) w t⟩


lemma cornerRegular (p : Tile φ) (m : uv p.val ∈ square (D.ρ/2)) : D.Regular p := by
  obtain ⟨r,s⟩ := getSide b D.tiny m
  obtain ⟨a,d,_⟩ := corner_ok D.tiny m
  refine D.model (M := Rim 1 1 × D.R.domain) (fun x => (x.1.1.val,x.1.2.val,x.2.val))
    ?_ D.R.chart D.R.product.1.continuous D.R.product.2
    (fun q => (r.1.val,r.2.val,uv q)) (fun x => back b r x.2.2) ?_ ?_ ?_
  · exact (Homeomorph.prodAssoc (V 1) (V 1) Plane).isEmbedding.comp
      ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal)
  · unfold uv U Vt; fun_prop
  · unfold back X Z
    fun_prop (disch := first | exact a.ne' | exact d.ne')
  · have h1 : Continuous (fun q : Tile φ => |U q.val|) := by unfold U; fun_prop
    have h2 : Continuous (fun q : Tile φ => |Vt q.val|) := by unfold Vt; fun_prop
    have h3 : Continuous (fun q : Tile φ => r.1.val 0*q.val.1) := by fun_prop
    have h4 : Continuous (fun q : Tile φ => r.2.val 0*(σ b (r.1.val 0)*q.val.2)) := by fun_prop
    filter_upwards [h1.continuousAt.eventually (gt_mem_nhds m.1),
      h2.continuousAt.eventually (gt_mem_nhds m.2),
      h3.continuousAt.eventually (lt_mem_nhds s.1),
      h4.continuousAt.eventually (lt_mem_nhds s.2)] with q i j k l
    have t : Side b r q.val := ⟨k,l⟩
    exact ⟨back_uv t,(r,⟨_,D.domain q ⟨i,j⟩⟩),rfl,D.corner q r t ⟨i,j⟩⟩

def flip (b : Prop) [Decidable b] (ξ : Sphere 1) (p : Plane) : Plane :=
  (ξ.val 0*p.1,σ b (ξ.val 0)*p.2)

lemma twice (b : Prop) [Decidable b] (ξ : Sphere 1) (p : Plane) :
    flip b ξ (flip b ξ p) = p := by
  simp only [flip,← mul_assoc,← sq,sign_sq,σ_sq,one_mul]

lemma flipV (b : Prop) [Decidable b] (ξ : Sphere 1) (p : Plane) :
    Vt (flip b ξ p) = Vt p := by simp [flip,Vt,mul_pow,σ_sq]

lemma crossingRegular (p : Tile φ) (u : U p.val = 0) (v : 0 < Vt p.val) :
    D.Regular p := by
  obtain ⟨ξ,pos⟩ := posSign u.le v.le
  let T := flip b ξ
  have l : |(T p.val).2| < c := by
    have a : 0 < Vt (T p.val) := (flipV b ξ p.val).symm ▸ v
    unfold Vt c at a; unfold c; nlinarith [sq_abs (T p.val).2]
  have t : (T p.val).1 = L (T p.val).2 := by
    change ξ.val 0*p.val.1 = L (σ b (ξ.val 0)*p.val.2)
    rw [Lsign]
    obtain ⟨a,_,d⟩ := Lbounds (v_ok.mp v.le)
    have h : (ξ.val 0*p.val.1)^2 = p.val.1^2 := by rw [mul_pow,sign_sq,one_mul]
    unfold U at u; nlinarith
  obtain ⟨O,o,m,w,j,hj,le,ge⟩ := D.cross ξ _ l
  rw [← t,Prod.mk.eta] at m
  refine D.model (M := O) Subtype.val IsEmbedding.subtypeVal j hj.1.continuous hj.2 T T
    (by unfold T flip; fun_prop) (by unfold T flip; fun_prop) ?_
  have C : Continuous (fun q : Tile φ => T q.val) := by unfold T flip; fun_prop
  filter_upwards [C.continuousAt.eventually (o.eventually_mem m)] with q h
  let z : O := ⟨T q.val,h⟩
  refine ⟨twice b ξ q.val,z,rfl,?_⟩
  rcases le_total z.val.1 (L z.val.2) with i|i
  · obtain ⟨x,hx,eq⟩ := le z i
    have a : x.val = dv q.val := hx.trans (congrArg dv (twice b ξ q.val))
    exact ((D.spec q).1 x a).trans eq.symm
  obtain ⟨x,hx,hy,eq⟩ := ge z i
  have s := w z.property
  have a : 0 < ξ.val 0*q.val.1 := s.2.1
  have d : 0 ≤ Vt q.val := by rw [← flipV b ξ]; exact v_ok.mpr s.1.le
  have r : L z.val.2 = L q.val.2 := Lsign b ξ _
  have k : U q.val ≤ 0 := by
    rw [r] at i
    change L q.val.2 ≤ ξ.val 0*q.val.1 at i
    obtain ⟨l,_,n⟩ := Lbounds (v_ok.mp d)
    have h' : (ξ.val 0*q.val.1)^2 = q.val.1^2 := by rw [mul_pow,sign_sq,one_mul]
    unfold U; nlinarith
  have e' : hv x = bv b ξ q.val := by
    refine Prod.ext ?_ hy
    change x.1.val = _
    rw [hx,r,show z.val.1 = ξ.val 0*q.val.1 from rfl,
      show ξ.val 0*(2-ξ.val 0*q.val.1) = 2*ξ.val 0-q.val.1 by
        linear_combination -q.val.1 * sign_sq ξ]
    rfl
  exact ((D.spec q).2.1 ξ x a k d e').trans eq.symm


lemma regular (p : Tile φ) : D.Regular p := by
  have C : Continuous (fun q : Tile φ => U q.val) := by unfold U; fun_prop
  have B : Continuous (fun q : Tile φ => Vt q.val) := by unfold Vt; fun_prop
  by_cases m : uv p.val ∈ square (D.ρ/2)
  · exact D.cornerRegular p m
  have rp : 0 < D.ρ/2 := by linarith [D.es,D.he]
  rcases lt_trichotomy 0 (U p.val) with u|u|u
  · exact D.diskRegular p ((C.continuousAt.eventually (lt_mem_nhds u)).mono fun _ hx => le_of_lt hx)
  · rcases lt_or_ge 0 (Vt p.val) with v|v
    · exact D.crossingRegular p u.symm v
    have a : Vt p.val < -(2*e) := by
      by_contra! l
      apply m
      exact ⟨show |U p.val| < _ by rw [← u,abs_zero]; exact rp,
        show |Vt p.val| < _ by rw [abs_of_nonpos v]; linarith [D.es,D.he]⟩
    apply D.diskRegular
    filter_upwards [B.continuousAt.eventually (gt_mem_nhds a)] with q h
    change Vt q.val < -(2*e) at h
    by_contra! k
    have n := (small ((width_iff _).mp q.property.2) k (by linarith [D.he])).2
    linarith [neg_le_abs (Vt q.val)]
  have v : 0 ≤ Vt p.val := le_of_not_gt fun h => m (D.near p u h)
  apply D.bandRegular p u v
  rcases v.eq_or_lt with t|t
  · have a : U p.val < -(2*e) := by
      by_contra! l
      apply m
      exact ⟨show |U p.val| < _ by rw [abs_of_neg u]; linarith [D.es,D.he],
        show |Vt p.val| < _ by rw [← t,abs_zero]; exact rp⟩
    filter_upwards [C.continuousAt.eventually (gt_mem_nhds a)] with q h
    change U q.val < -(2*e) at h
    by_contra! k
    have n := (small ((width_iff _).mp q.property.2) (by linarith [D.he]) k).1
    linarith [neg_le_abs (U q.val)]
  · exact (B.continuousAt.eventually (lt_mem_nhds t)).mono fun _ hx => le_of_lt hx

include D in
lemma presentation : Presentation Y b φ := by
  exact ⟨D.f,continuous_iff_continuousAt.mpr fun p => (D.regular p).1,D.onto,
    fun l s g x => (D.regular (g x)).2 l s g x rfl,D.fibers⟩

end Data
end JointTopology.Bands.Planar.Paste

namespace JointTopology.Bands.Planar
universe u

theorem pasteTile_conditional : pasteTileType.{u} := by
  intro W Y a A b inst ρ _ hr e φ he es graph i j core d k fit cross
  exact (Paste.Data.mk (W := W) (Y := Y) (b := b) (φ := φ) a A ρ
    (lt_min_iff.mp hr).1 (lt_min_iff.mp hr).2 he es graph i j core d k fit cross).presentation

end JointTopology.Bands.Planar

theorem _root_.«JointTopology».«Bands».«Planar».«pasteTile» : _root_.«JointTopology».«Bands».«Planar».«pasteTileType» :=
  @_root_.«JointTopology».«Bands».«Planar».«pasteTile_conditional»
