import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelUpperBall
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperAttach
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperBall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRadialBall

noncomputable section
namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData FramedFilling Set Topology
open CancelData (Point H Q Y B)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)

def readPoint (x : m.Z) := m.atlas.decode (m.atlas.e m.i x).val

lemma read_inj : InjOn m.readPoint (m.atlas.e m.i).source :=
  fun _ hx _ hy h => (m.atlas.e m.i).injOn hx hy (Subtype.ext (m.atlas.decode.injective h))

def label (p : Prepared S.endMap N) (v : Disk q) := p.δ.val • v.val

lemma label_le (v : Disk q) : ‖label p v‖ ≤ p.δ.val := by
  rw [label,norm_smul,Real.norm_of_nonneg p.δ.property.1.le]
  exact mul_le_of_le_one_right p.δ.property.1.le v.property

lemma label_lt (v : Disk q) : ‖label p v‖ < 1/3 :=
  (label_le v).trans_lt (p.δ.property.2.trans (by norm_num))


open scoped ContDiff
class SmoothChoice (p : Prepared S.endMap N) where
  ball : Balls k q p.r p.w
  U : Set (V q × V (k+1))
  W : Set (V q × Radial.Space k)
  same : ∀ z : V q, ‖z‖ < p.ρ → ∀ v : V (k+1), ‖v‖ = 1 → ball.toBall z v = p.T.toBall z v
  openU : IsOpen U
  openW : IsOpen W
  memU : ∀ z : V q, ‖z‖ < p.ρ → ∀ v : V (k+1), ‖v‖ ≤ 1 → (z,v) ∈ U
  memW : ∀ z : V q, ‖z‖ < p.ρ → ∀ x ∈ B p.r p.w z, (z,x) ∈ W
  forward : ContDiffOn ℝ ∞ (Function.uncurry ball.toBall) U
  backward : ContDiffOn ℝ ∞ (Function.uncurry ball.inv) W

variable [SmoothChoice p]
open SmoothChoice
def point (p : Prepared S.endMap N) [SmoothChoice p] (v : Handle (k+1) q) : Point k q :=
  let b := (ball (p := p)).toBall (label p v.2) v.1.val
  (b.1,b.2,label p v.2)

lemma point_mem (v : Handle (k+1) q) :
    ((point p v).1,(point p v).2.1) ∈ B p.r p.w (label p v.2) :=
  ((ball (p := p)).forward _ (label_lt _) _ v.1.property).1

lemma point_cont : Continuous (point p) := by
  have c : Continuous (fun v : Handle (k+1) q => label p v.2) := by unfold label; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro v
  have h := ((ball (p := p)).forward _ (label_lt v.2) _ v.1.property).2.2.1.continuousAt.comp
    (f := fun w : Handle (k+1) q => (label p w.2,w.1.val)) (by fun_prop)
  exact h.fst.prodMk_nhds (h.snd.prodMk_nhds c.continuousAt)

lemma point_inj : Function.Injective (point p) := by
  rintro ⟨x,z⟩ ⟨y,w⟩ h
  have hz : z = w := Subtype.ext (smul_right_injective (V q) p.δ.property.1.ne'
    (congrArg (fun b : Point k q => b.2.2) h))
  subst w
  have e : (ball (p := p)).toBall (label p z) x.val = (ball (p := p)).toBall (label p z) y.val :=
    congrArg (fun b : Point k q => (b.1,b.2.1)) h
  have t := congrArg ((ball (p := p)).inv (label p z)) e
  rw [((ball (p := p)).forward _ (label_lt z) _ x.property).2.1,
      ((ball (p := p)).forward _ (label_lt z) _ y.property).2.1] at t
  exact Prod.ext (Subtype.ext t) rfl

lemma point_chart (v : Handle (k+1) q) :
    point p v ∈ m.readPoint '' (m.atlas.e m.i).source := by
  have t := label_le (p := p) v.2
  exact m.slices (label p v.2) (by nlinarith [norm_nonneg (label p v.2),p.w'.property])
    _ (point_mem v)

def block (v : Handle (k+1) q) : m.Z := (m.point_chart v).choose

lemma block_source (v : Handle (k+1) q) : m.block v ∈ (m.atlas.e m.i).source :=
  (m.point_chart v).choose_spec.1

lemma read_block (v : Handle (k+1) q) : m.readPoint (m.block v) = point p v :=
  (m.point_chart v).choose_spec.2

lemma block_inj : Function.Injective m.block := by
  intro x y h
  exact point_inj ((m.read_block x).symm.trans ((congrArg m.readPoint h).trans (m.read_block y)))

lemma block_wall (v : Wall (k+1) q) :
    m.block (HandleData.wall v) ∈ m.D₁ ∧
    m.R₁.upper.put (m.block (HandleData.wall v)) = D.outgoing.map (N.a v) := by
  obtain ⟨z,⟨hz,hc⟩,he,hw⟩ := m.wall v
  have eq : edge (ball (p := p)) p.δ.val v = edge p.T p.δ.val v :=
    same (p := p) _ ((label_le (p := p) v.2).trans_lt p.margin) _ v.1.property
  rw [← eq] at he
  rw [m.read_inj (m.block_source (HandleData.wall v)) hc ((m.read_block _).trans he.symm)]
  exact ⟨hz,hw⟩

lemma block_meet (v : Handle (k+1) q) : m.block v ∈ m.D₁ ↔ ∃ w, HandleData.wall w = v := by
  constructor
  · intro hv
    have h : point p v ∈ CancelData.firstRegion p.r p.w :=
      m.read_block v ▸ (show m.readPoint (m.block v) ∈ CancelData.firstRegion p.r p.w from
        (m.first _ (m.block_source v)).mp hv)
    have hw : p.w.val < 1/4 := by linarith [p.cut,p.small,p.w.property]
    have e := ((ball (p := p)).forward _ (label_lt (p := p) v.2) _ v.1.property).2.2.2
    rw [Radial.frontier_eq (k := k) _ _ _ hw (label_lt (p := p) v.2)] at e
    have hv' := point_mem (p := p) v
    exact ⟨(⟨v.1.val,e.mpr ⟨hv'.1,le_antisymm hv'.2 h⟩⟩,v.2),rfl⟩
  · rintro ⟨w,rfl⟩
    exact (m.block_wall w).1

lemma block_cont : Continuous m.block := by
  let e := m.atlas.e m.i
  have c : Continuous (e ∘ m.block) := by
    apply continuous_induced_rng.mpr
    have eq : Subtype.val ∘ e ∘ m.block = m.atlas.decode.symm ∘ point p := by
      funext v
      exact (m.atlas.decode.symm_apply_eq.mpr (m.read_block v).symm).symm
    rw [eq]
    exact m.atlas.decode.symm.continuous.comp point_cont
  apply continuous_iff_continuousAt.mpr
  intro v
  have h := (e.continuousAt_symm (e.map_source (m.block_source v))).comp
    (f := e ∘ m.block) c.continuousAt
  exact h.congr (Filter.Eventually.of_forall (fun w => e.left_inv (m.block_source w)))

lemma block_embedding : IsClosedEmbedding m.block := by
  let := m.S₀.topologicalManifold.hausdorff
  have diskCompact (n : ℕ) : CompactSpace (Disk n) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V n) 1)
  let _ := diskCompact (k+1)
  let _ := diskCompact q
  exact m.block_cont.isClosedEmbedding m.block_inj

lemma in_second (v : Handle (k+1) q) : m.block v ∈ m.D₂ := by
  apply (m.atlas.model m.i _ (m.block_source v) m.main).mpr
  change m.readPoint _ ∈ _
  rw [m.read_block]
  have h := point_mem (p := p) v
  have hy : Y (point p v) ≤ 3 := h.1
  simp only [CancelData.secondRegion,mem_ofPred_eq,ite_eq_left hy]
  apply le_trans _ ((p.r p.w'.val p.w'.property).choose_spec.2.2.2.2 _ _).1
  apply le_max_of_le_right
  change 0 ≤ p.δ.val^2 - ‖label p v.2‖^2
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (label_le _) 2)

/-- Exact range in the main chart, including both closed faces. -/
lemma block_range (x : m.Z) (hx : x ∈ (m.atlas.e m.i).source) :
    x ∈ range m.block ↔ Y (m.readPoint x) ≤ 3 ∧ H p.r p.w (m.readPoint x) ≤ 0 ∧
      0 ≤ Q p.δ (m.readPoint x) := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [m.read_block]
    have h := point_mem (p := p) v
    exact ⟨h.1,h.2,sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (label_le _) 2)⟩
  let y := m.readPoint x
  rintro ⟨hy,hh,hq⟩
  have hd := p.δ.property.1
  have hl : ‖y.2.2‖ ≤ p.δ.val := by
    change 0 ≤ p.δ.val^2 - ‖y.2.2‖^2 at hq
    nlinarith [norm_nonneg y.2.2]
  let z : Disk q := ⟨p.δ.val⁻¹ • y.2.2, by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_le_iff₀ hd,mul_one]
    exact hl⟩
  have hz : label p z = y.2.2 := smul_inv_smul₀ hd.ne' _
  have hb : (y.1,y.2.1) ∈ B p.r p.w y.2.2 := ⟨hy,hh⟩
  obtain ⟨hn,he,_⟩ := (ball (p := p)).backward y.2.2 (hl.trans_lt (p.δ.property.2.trans (by norm_num))) _ hb
  refine ⟨(⟨_,hn⟩,z),m.read_inj (m.block_source _) hx ?_⟩
  rw [m.read_block]
  change point p _ = y
  simp only [point,hz,he]

/-- On the sharp union the two maps agree exactly at the prescribed foot. -/
lemma sharp_meet (x : D.W.X) (v : Handle (k+1) q) :
    (∃ z ∈ m.D₁, m.R₁.upper.put z = x ∧ z = m.block v) ↔
      ∃ w, D.outgoing.map (N.a w) = x ∧ HandleData.wall w = v := by
  constructor
  · rintro ⟨z,hz,hx,rfl⟩
    obtain ⟨w,rfl⟩ := (m.block_meet v).mp hz
    exact ⟨w,(m.block_wall w).2.symm.trans hx,rfl⟩
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨_,(m.block_wall w).1,(m.block_wall w).2,rfl⟩

/-- The discrepancy of the rounded and sharp unions is confined to
the negative quadrant in a small product of the normal coordinates. -/
lemma excess (x : m.Z) (hx : x ∈ m.D₂) (ho : x ∉ m.D₁) (hb : x ∉ range m.block) :
    x ∈ (m.atlas.e m.i).source ∧ Y (m.readPoint x) ≤ 3 ∧
    H p.r p.w (m.readPoint x) ∈ Ioo (-(2*p.w'.val)) 0 ∧
    Q p.δ (m.readPoint x) ∈ Ioo (-(2*p.w'.val)) 0 ∧
    ‖(m.readPoint x).2.2‖ < p.ρ := by
  have hs := m.diff (show x ∈ m.D₂ \ m.D₁ from ⟨hx,ho⟩)
  let y := m.readPoint x
  let a₀ := H p.r p.w y
  let b₀ := Q p.δ y
  have ha : a₀ < 0 := lt_of_not_ge (fun h => ho ((m.first x hs).mpr h))
  have h : y ∈ CancelData.secondRegion p.r p.w p.w' p.δ :=
    (m.atlas.model m.i x hs m.main).mp hx
  have hy : Y y ≤ 3 := by
    by_contra hn
    simp only [CancelData.secondRegion,mem_ofPred_eq,ite_eq_right hn] at h
    exact ha.not_ge h
  have hq : b₀ < 0 := lt_of_not_ge fun ht => hb ((m.block_range x hs).mpr ⟨hy,ha.le,ht⟩)
  simp only [CancelData.secondRegion,mem_ofPred_eq,ite_eq_left hy] at h
  have hm := (p.r p.w'.val p.w'.property).choose_spec.2.2.2.2 a₀ b₀
  have hg : |a₀-b₀| < p.w'.val :=
    lt_of_not_ge fun ht => (max_lt ha hq).not_ge (h.trans_eq (hm.2.2.1 ht))
  have hu := h.trans hm.2.1
  have hh : -(2*p.w'.val) < a₀ ∧ -(2*p.w'.val) < b₀ := by
    rcases max_choice a₀ b₀ with hm' | hm' <;> rw [hm'] at hu <;>
      constructor <;> linarith [(abs_lt.mp hg).1,(abs_lt.mp hg).2,p.w'.property]
  refine ⟨hs,hy,⟨hh.1,ha⟩,⟨hh.2,hq⟩,?_⟩
  have ht : -(2*p.w'.val) < p.δ.val^2 - ‖y.2.2‖^2 := hh.2
  change ‖y.2.2‖ < p.ρ
  nlinarith [p.labelRoom,p.margin,p.δ.property.1,norm_nonneg y.2.2]

open scoped ContDiff
open Filter

/-- The open smooth extensions also give the two tests at the wall. -/
lemma block_tests (v : Handle (k+1) q) :
    matchesAt (handlePlots (k+1) q) (ambient m.readPoint) m.block v := by
  intro n s f x fx
  have hz := (label_le (p := p) (f x).2).trans_lt p.margin
  constructor
  · intro h
    let l := fun a : V (k+1) × V q => (p.δ.val • a.2,a.1)
    let g := fun a : V (k+1) × V q =>
      (((ball (p := p)).toBall (l a).1 a.1).1,((ball (p := p)).toBall (l a).1 a.1).2,(l a).1)
    have cl : ContDiff ℝ ∞ l := by unfold l; fun_prop
    have hg : ContDiffOn ℝ ∞ g (l ⁻¹' U (p := p)) := by
      have ht := (forward (p := p)).comp cl.contDiffOn (mapsTo_preimage l (U (p := p)))
      exact ht.fst.prodMk (ht.snd.prodMk cl.fst.contDiffOn)
    obtain ⟨W,o,b,t,c,e⟩ := Surgery.Radial.ambient_comp
      (i := fun w : Handle (k+1) q => (w.1.val,w.2.val)) (f := f) h
      ((openU (p := p)).preimage cl.continuous) (memU (p := p) _ hz _ (f x).1.property) hg
    exact ⟨W,o,b,t,c,e.trans (Eventually.of_forall (fun y => (m.read_block (f y)).symm))⟩
  · intro h
    let l := fun a : Point k q => (a.2.2,a.1,a.2.1)
    let g := fun a : Point k q => ((ball (p := p)).inv a.2.2 (a.1,a.2.1),p.δ.val⁻¹ • a.2.2)
    have cl : ContDiff ℝ ∞ l := by unfold l; fun_prop
    have hg : ContDiffOn ℝ ∞ g (l ⁻¹' W (p := p)) :=
      ((backward (p := p)).comp cl.contDiffOn (mapsTo_preimage l (W (p := p)))).prodMk
        (show ContDiffOn ℝ ∞ (fun a : Point k q => p.δ.val⁻¹ • a.2.2) _ by fun_prop)
    have hx : m.readPoint ((m.block ∘ f) x) ∈ l ⁻¹' W (p := p) := by
      rw [Function.comp_apply,m.read_block]
      exact memW (p := p) _ hz _ (point_mem (f x))
    obtain ⟨W,o,b,t,c,e⟩ := Surgery.Radial.ambient_comp
      (i := m.readPoint) (f := m.block ∘ f) h ((openW (p := p)).preimage cl.continuous) hx hg
    refine ⟨W,o,b,t,c,e.trans (Eventually.of_forall fun y => ?_)⟩
    change g (m.readPoint (m.block (f y))) = ((f y).1.val,(f y).2.val)
    rw [m.read_block]
    exact Prod.ext ((ball (p := p)).forward _ (label_lt (p := p) _) _ (f y).1.property).2.1
      (inv_smul_smul₀ p.δ.property.1.ne' _)

def sharp := m.D₁ ∪ range m.block
end JointTopology.Cancellation.SignedModel

namespace JointTopology.Cancellation.NormalRay
open HandleData Radial Set Filter Topology
open CancelData (Width Radius P H Y M Point)
open scoped ContDiff
open private maxPos pDeriv rescale from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRadialBall

variable {k q : ℕ} [NeZero k] [NeZero q]
variable (r : DRound.Rounding) (e : Width) (z : V q)

private lemma increase {a b c d : ℝ}
    (ha : b - a ≤ e.val → a < c) (hb : a - b ≤ e.val → b < d) :
    M r e a b < M r e c d := by
  have h := (r e.val e.property).choose_spec
  have m := h.2.2.2.2 a b
  have n := h.2.2.2.2 c d
  by_cases l : b - a ≤ e.val
  · by_cases u : a - b ≤ e.val
    · have h₁ := ha l
      have h₂ := hb u
      have t := h.2.1.dist_le_mul (a-b) (c-d)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at t
      have hle := (le_abs_self _).trans t
      unfold M DRound.smoothMax
      rcases le_total 0 (a-b-(c-d)) with hh|hh
      · rw [abs_of_nonneg hh] at hle
        linarith! only [hle,h₁,h₂]
      · rw [abs_of_nonpos hh] at hle
        linarith! only [hle,h₁,h₂]
    · exact (m.2.2.1 ((le_of_not_ge u).trans (le_abs_self _))).trans_lt
        (by rw [max_eq_left (by linarith [e.property])]; exact (ha l).trans_le ((le_max_left c d).trans n.1))
  · have u : a - b ≤ e.val := by linarith [e.property]
    exact (m.2.2.1 (by linarith [neg_le_abs (a-b)])).trans_lt
      (by rw [max_eq_right (by linarith [e.property])]; exact (hb u).trans_le ((le_max_right c d).trans n.1))

def sheet (z : V q) (x : Space k) := Y (x.1,x.2,z)

variable (he : e.val < 1/16)
include he in
private lemma active (x : Space k) (h : -(1/8) < level r e z x) :
    (P (x.1,x.2,z) - (-x.2) ≤ e.val → x.2 < 1) ∧
    (-x.2 - P (x.1,x.2,z) ≤ e.val → 1 < sheet z x) := by
  have hm := h.trans_le ((r e.val e.property).choose_spec.2.2.2.2
    (-x.2) (P (x.1,x.2,z))).2.1
  constructor
  · intro ha
    rcases max_choice (-x.2) (P (x.1,x.2,z)) with l|l <;> rw [l] at hm <;> linarith
  · intro hb
    have hP : -(1/2) < P (x.1,x.2,z) := by
      rcases max_choice (-x.2) (P (x.1,x.2,z)) with l|l <;> rw [l] at hm <;> linarith
    change -(1/2) < 1 - (sheet z x - 3)^2 - ‖z‖^2 at hP
    nlinarith [sq_nonneg (sheet z x - 1),sq_nonneg ‖z‖]

include he in
lemma slope (x : Space k) (hy : sheet z x < 3) (h : -(1/8) < level r e z x) :
    0 < deriv (fun t => level r e z (ray (x.1,x.2-1) t)) 1 := by
  have ha := (((hasDerivAt_id' (1 : ℝ)).mul_const (x.2-1)).const_add 1).neg
  apply maxPos r e ha (pDeriv z x)
  · simp only [Pi.neg_apply,ray,one_smul,one_mul,add_sub_cancel]
    intro hw
    linarith [(active r e z he x h).1 hw]
  · simp only [Pi.neg_apply,ray,one_smul,one_mul,add_sub_cancel]
    intro hw
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hy))
      (sub_pos.mpr (lt_add_of_lt_of_nonneg ((active r e z he x h).2 hw) (sq_nonneg _)))

include he in
lemma farther (x : Space k) (h : -(1/8) < level r e z x) {t : ℝ} (ht : 1 < t)
    (hy : sheet z (ray (x.1,x.2-1) t) < 3) :
    level r e z x < level r e z (ray (x.1,x.2-1) t) := by
  apply increase r e
  · intro ha
    change -x.2 < -(1+t*(x.2-1))
    nlinarith [(active r e z he x h).1 ha]
  · intro hb
    have hs := (active r e z he x h).2 hb
    have hk : sheet z x < sheet z (ray (x.1,x.2-1) t) := by
      have l := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hs)
      unfold sheet Y ray at *
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at *
      nlinarith [mul_nonneg (show 0 ≤ t^2-t by nlinarith) (sq_nonneg ‖x.1‖)]
    change 1 - (sheet z x - 3)^2 - ‖z‖^2 <
      1 - (sheet z (ray (x.1,x.2-1) t) - 3)^2 - ‖z‖^2
    nlinarith

def Root (v : Space k) (s t : ℝ) :=
  0 < t ∧ sheet z (ray v t) < 3 ∧ level r e z (ray v t) = s

include he in
lemma unique {v : Space k} {s a b : ℝ} (hs : -(1/8) < s)
    (ha : Root r e z v s a) (hb : Root r e z v s b) : a = b := by
  have excl {x y : ℝ} (hx : Root r e z v s x) (hy : Root r e z v s y) (lt : x < y) :
      False := by
    have eq := div_mul_cancel₀ y hx.1.ne'
    have c := farther r e z he (ray v x) (hx.2.2.symm ▸ hs) ((one_lt_div hx.1).mpr lt)
      (by rw [rescale,eq]; exact hy.2.1)
    rw [rescale,eq,hx.2.2,hy.2.2] at c
    exact (lt_irrefl _) c
  exact le_antisymm (le_of_not_gt (excl hb ha)) (le_of_not_gt (excl ha hb))

include he in
lemma center_low (k : ℕ) [NeZero k] : level r e z ((0,1) : Space k) < -(1/8) := by
  refine lt_of_le_of_lt ((r e.val e.property).choose_spec.2.2.2.2 (-1)
    (P ((0 : V k),1,z))).2.1 ?_
  rw [max_eq_left (by norm_num [P,Y]; nlinarith [sq_nonneg ‖z‖])]
  linarith

lemma inner {x : Space k} (hz : ‖z‖ < 1/3) (hy : sheet z x ≤ 3)
    (hh : level r e z x < 1/8) : sheet z x < 3 := by
  refine hy.lt_of_ne fun e₁ => ?_
  have b := (le_max_right _ _).trans_lt (((r e.val e.property).choose_spec.2.2.2.2
    (-x.2) (P (x.1,x.2,z))).1.trans_lt hh)
  change 1 - (sheet z x - 3)^2 - ‖z‖^2 < 1/8 at b
  rw [e₁] at b
  nlinarith [norm_nonneg z]

include he in
lemma exists_root (hz : ‖z‖ < 1/3) (v : Space k) (hv : 1/2 < sq v) (s : ℝ)
    (hs : |s| < 1/8) : ∃ t, Root r e z v s t := by
  let f := fun t => max (sheet z (ray v t) - 3) (level r e z (ray v t) - s)
  have c : Continuous f := by
    have cr : Continuous (ray v) := by unfold ray; fun_prop
    have cy : Continuous (sheet (k := k) z) := by unfold sheet Y; fun_prop
    exact ((cy.comp cr).sub continuous_const).max
      (((levelContinuous r e z).comp cr).sub continuous_const)
  have h0 : f 0 < 0 := by
    simp only [f,ray,zero_smul,zero_mul,add_zero,max_lt_iff,sub_neg]
    exact ⟨by norm_num [sheet,Y], (center_low r e z he k).trans (abs_lt.mp hs).1⟩
  have h10 : 0 ≤ f 10 := by
    by_contra! h
    obtain ⟨a,b⟩ := max_lt_iff.mp h
    have hy : sheet z (ray v 10) < 3 := sub_neg.mp a
    have hl : level r e z (ray v 10) < 1/8 := (sub_neg.mp b).trans (abs_lt.mp hs).2
    have l := (le_max_left _ _).trans_lt (((r e.val e.property).choose_spec.2.2.2.2
      (-(ray v 10).2) (P ((ray v 10).1,(ray v 10).2,z))).1.trans_lt hl)
    simp only [sheet,Y,ray,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hy l
    have u : v.2 < 1/5 := by nlinarith [sq_nonneg ‖v.1‖]
    have w : -(1/5) < v.2 := by linarith
    unfold Radial.sq at hv
    nlinarith [mul_pos (sub_pos.mpr u) (sub_pos.mpr w)]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 10 by norm_num)
    c.continuousOn (show (0:ℝ) ∈ Icc (f 0) (f 10) from ⟨h0.le,h10⟩)
  have hpos := ht.1.lt_of_ne (by rintro rfl; exact h0.ne eq)
  obtain ⟨a,b⟩ := max_le_iff.mp eq.le
  have hi := inner r e z hz (x := ray v t) (sub_nonpos.mp a)
    ((sub_nonpos.mp b).trans_lt (abs_lt.mp hs).2)
  exact ⟨t,hpos,hi,sub_eq_zero.mp ((max_eq_right_of_lt
    (show sheet z (ray v t)-3 < level r e z (ray v t)-s by
      have ht' := (sub_neg.mpr hi).trans_eq eq.symm
      exact (lt_max_iff.mp ht').resolve_left (lt_irrefl _))).symm.trans eq)⟩

def distance (v : Space k) (s : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, Root r e z v s t then h.choose else 0

include he in
lemma distance_spec (hz : ‖z‖ < 1/3) {v : Space k} (hv : 1/2 < sq v)
    {s : ℝ} (hs : |s| < 1/8) : Root r e z v s (distance r e z v s) := by
  have h := exists_root r e z he hz v hv s hs
  rw [distance,dite_eq_left h]
  exact h.choose_spec

abbrev Params (k q : ℕ) := V q × Space k × ℝ

def param (r : DRound.Rounding) (e : Width) (w : Params k q) :=
  distance r e w.1 w.2.1 w.2.2

def valid (k q : ℕ) : Set (Params k q) :=
  {w | ‖w.1‖ < 1/3 ∧ 1/2 < Radial.sq w.2.1 ∧ |w.2.2| < 1/8}

omit [NeZero k] [NeZero q] in
lemma valid_open : IsOpen (valid k q) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_const (smoothSq.continuous.comp continuous_snd.fst)).inter
      (isOpen_lt continuous_snd.snd.abs continuous_const))

include he in
lemma smooth_param : ContDiffOn ℝ ∞ (param (k := k) (q := q) r e) (valid k q) := by
  intro w hw
  let t := param r e w
  have h : Root r e w.1 w.2.1 w.2.2 t := distance_spec r e _ he hw.1 hw.2.1 hw.2.2
  let f := fun u : Params k q × ℝ =>
    level r e u.1.1 (ray u.1.2.1 (u.2*t)) - u.1.2.2
  have hf : ContDiff ℝ ∞ f := by
    refine ContDiff.sub ?_ (by fun_prop)
    apply (smoothLevel (k := k) (q := q) r e).comp
      (f := fun u : Params k q × ℝ => (u.1.1,ray u.1.2.1 (u.2*t)))
    unfold ray
    fun_prop
  have hf0 : f (w,1) = 0 := by simp only [f,one_mul,h.2.2,sub_self]
  have d : 0 < deriv (fun a => f (w,a)) 1 := by
    dsimp only [f]
    rw [deriv_sub_const]
    simpa only [rescale] using slope r e w.1 he _ h.2.1
      (h.2.2.symm ▸ (abs_lt.mp hw.2.2).1)
  obtain ⟨g,hg,cg,eg⟩ := scalarImplicit hf.contDiffAt d.ne'
  let l := fun v => g v * t
  have cl : ContDiffAt ℝ ∞ l w := cg.mul contDiffAt_const
  have ew : l w = t := by simp only [l,hg,one_mul]
  have cy : ContinuousAt (fun v => sheet v.1 (ray v.2.1 (l v))) w := by
    have hl := cl.continuousAt
    unfold sheet Y ray
    dsimp
    fun_prop
  have hy : sheet w.1 (ray w.2.1 (l w)) < 3 := ew.symm ▸ h.2.1
  apply ContDiffAt.contDiffWithinAt
  apply cl.congr_of_eventuallyEq
  filter_upwards [eg,valid_open.mem_nhds hw,cl.continuousAt.eventually
    (lt_mem_nhds (show 0 < l w by rw [ew]; exact h.1)),cy.eventually (gt_mem_nhds hy)]
    with v ev hv vp vy
  exact unique r e _ he (abs_lt.mp hv.2.2).1
    (distance_spec r e _ he hv.1 hv.2.1 hv.2.2) ⟨vp,vy,sub_eq_zero.mp (ev.trans hf0)⟩

def offset (x : Space k) : Space k := (x.1,x.2-1)

def place (x : Space k) (s : ℝ) : Space k :=
  let v := unit (offset x)
  ray v (distance r e z v s)

include he in
lemma offset_ne {x : Space k} (h : -(1/8) < level r e z x) : offset x ≠ 0 := by
  rintro heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  have hx : x = (0,1) := Prod.ext h1 (sub_eq_zero.mp h2)
  rw [hx] at h
  exact (center_low r e z he k).not_ge h.le

include he in
lemma place_spec (hz : ‖z‖ < 1/3) {x : Space k} (hx : offset x ≠ 0)
    {s : ℝ} (hs : |s| < 1/8) :
    sheet z (place r e z x s) < 3 ∧ level r e z (place r e z x s) = s ∧
      unit (offset (place r e z x s)) = unit (offset x) := by
  let v := unit (offset x)
  let t := distance r e z v s
  have hv : Radial.sq v = 1 := unit_sq hx
  have h : Root r e z v s t := distance_spec r e z he hz (by rw [hv]; norm_num) hs
  refine ⟨h.2.1,h.2.2,?_⟩
  have ho : offset (ray v t) = t • v := by simp [offset,ray]; rfl
  have hlen : len (t • v) = t := by rw [len,sq_smul,hv,mul_one,Real.sqrt_sq h.1.le]
  change unit (offset (ray v t)) = v
  rw [ho,unit,hlen,inv_smul_smul₀ h.1.ne']

include he in
lemma place_self (hz : ‖z‖ < 1/3) {x : Space k} (hx : sheet z x < 3)
    (hs : |level r e z x| < 1/8) : place r e z x (level r e z x) = x := by
  have hn := offset_ne r e z he (abs_lt.mp hs).1
  have h : ray (unit (offset x)) (len (offset x)) = x := by
    rw [← ray_add,decompose hn]
    simp [offset]
  have ht : Root r e z (unit (offset x)) (level r e z x) (len (offset x)) :=
    ⟨len_pos hn,by rwa [h],by rw [h]⟩
  have hu : 1/2 < Radial.sq (unit (offset x)) := by rw [unit_sq hn]; norm_num
  unfold place
  dsimp only
  rw [unique r e z he (abs_lt.mp hs).1 (distance_spec r e z he hz hu hs) ht,h]

include he in
lemma place_place (hz : ‖z‖ < 1/3) {x : Space k} (hx : offset x ≠ 0)
    {s : ℝ} (hs : |s| < 1/8) (t : ℝ) :
    place r e z (place r e z x s) t = place r e z x t := by
  have h := (place_spec r e z he hz hx hs).2.2
  exact congrArg (fun v => ray v (distance r e z v t)) h

include he in
lemma smooth_place (hz : ‖z‖ < 1/3) {x : Space k} (hx : offset x ≠ 0)
    {s : ℝ} (hs : |s| < 1/8) :
    ContDiffAt ℝ ∞ (fun w : Params k q => place r e w.1 w.2.1 w.2.2) (z,x,s) := by
  let v := fun w : Params k q => unit (offset w.2.1)
  let a : Params k q := (z,x,s)
  have hu : ContDiffAt ℝ ∞ unit (offset x) := by
    have hl := len_pos hx
    have hq : 0 < Radial.sq (offset x) := by rw [← len_sq]; exact sq_pos_of_pos hl
    exact ((smoothSq.contDiffAt.sqrt hq.ne').inv hl.ne').smul contDiffAt_id
  have cv : ContDiffAt ℝ ∞ v a :=
    hu.comp a (f := fun w : Params k q => offset w.2.1) (by unfold offset; fun_prop)
  have hv : (z,v a,s) ∈ valid k q :=
    ⟨hz,by change 1/2 < Radial.sq (unit (offset x)); rw [unit_sq hx]; norm_num,hs⟩
  have hd := ((smooth_param r e he).contDiffAt (valid_open.mem_nhds hv)).comp a
    (f := fun w : Params k q => (w.1,v w,w.2.2))
    (contDiffAt_fst.prodMk (cv.prodMk contDiffAt_snd.snd))
  exact (hd.smul cv.fst).prodMk (contDiffAt_const.add (hd.mul cv.snd))

open FramedFilling
open Surgery.Radial (normalizeV normalizeV_unit normalizeV_norm)
open CancelData (B)

abbrev Coordinates (k q : ℕ) := V (k+1) × V q × ℝ
variable {r e} (T : Balls k q r e)

def tube (r : DRound.Rounding) (e : Width) : Set (Point k q) :=
  {x | ‖x.2.2‖ < 1/3 ∧ Y x < 3 ∧ |H r e x| < 1/8}

def box (k q : ℕ) : Set (Coordinates k q) :=
  {w | ‖w.1‖ = 1 ∧ ‖w.2.1‖ < 1/3 ∧ |w.2.2| < 1/8}

def push (w : Coordinates k q) : Point k q :=
  let x := place r e w.2.1 (T.toBall w.2.1 (normalizeV w.1)) w.2.2
  (x.1,x.2,w.2.1)

def pull (x : Point k q) : Coordinates k q :=
  (T.inv x.2.2 (place r e x.2.2 (x.1,x.2.1) 0),x.2.2,H r e x)

include he in
lemma edge_level (hz : ‖z‖ < 1/3) {v : V (k+1)} (hv : ‖v‖ = 1) :
    sheet z (T.toBall z v) < 3 ∧ level r e z (T.toBall z v) = 0 := by
  have h := T.forward z hz v hv.le
  have hf := h.2.2.2.mp hv
  have hw : e.val < 1/4 := by linarith
  rw [frontier_eq r e z hw hz] at hf
  exact ⟨((basic k q r e hw z hz).2.2 _ h.1).1,hf.2⟩

include he in
lemma push_zero (hz : ‖z‖ < 1/3) {v : V (k+1)} (hv : ‖v‖ = 1) :
    push T (v,z,0) = ((T.toBall z v).1,(T.toBall z v).2,z) := by
  have h := edge_level z he T hz hv
  have hh := place_self r e z he hz h.1 (by rw [h.2]; norm_num)
  rw [h.2] at hh
  simp only [push,normalizeV_unit hv,hh]

include he in
lemma push_spec {w : Coordinates k q} (hw : w ∈ box k q) :
    push T w ∈ tube r e ∧ pull T (push T w) = w := by
  obtain ⟨hv,hz,hs⟩ := hw
  let b := T.toBall w.2.1 w.1
  have h := edge_level _ he T hz hv
  have hn := offset_ne r e _ he (x := b) (by rw [show level r e w.2.1 b = 0 from h.2]; norm_num)
  have hp := place_spec r e _ he hz hn hs
  have hb := place_self r e _ he hz h.1 (by rw [h.2]; norm_num)
  rw [h.2] at hb
  simp only [push,normalizeV_unit hv]
  refine ⟨⟨hz,hp.1,?_⟩,Prod.ext ?_ (Prod.ext rfl hp.2.1)⟩
  · exact (congrArg abs hp.2.1).trans_lt hs
  · change T.inv w.2.1 (place r e w.2.1 (place r e w.2.1 b w.2.2) 0) = w.1
    rw [place_place r e _ he hz hn hs]
    exact (congrArg (T.inv w.2.1) hb).trans (T.forward _ hz _ hv.le).2.1

include he in
lemma pull_spec {x : Point k q} (hx : x ∈ tube r e) :
    pull T x ∈ box k q ∧ push T (pull T x) = x := by
  obtain ⟨hz,hy,hs⟩ := hx
  let b : Space k := (x.1,x.2.1)
  let a := place r e x.2.2 b 0
  have hn := offset_ne r e x.2.2 he (x := b) (abs_lt.mp hs).1
  have h := place_spec r e _ he hz hn (s := 0) (by norm_num)
  have ha : a ∈ B r e x.2.2 := ⟨h.1.le,h.2.1.le⟩
  have hb := T.backward _ hz a ha
  have hv : ‖T.inv x.2.2 a‖ = 1 := by
    apply (T.forward _ hz _ hb.1).2.2.2.mpr
    rw [hb.2.1,frontier_eq _ _ _ (by linarith) hz]
    exact ⟨h.1.le,h.2.1⟩
  refine ⟨⟨hv,hz,hs⟩,?_⟩
  have hl : place r e x.2.2 a (H r e x) = b :=
    (place_place r e _ he hz hn (s := 0) (by norm_num) _).trans
      (place_self r e _ he hz (x := b) hy hs)
  change push T (T.inv x.2.2 a,x.2.2,H r e x) = x
  simp only [push,normalizeV_unit hv,hb.2.1,hl,b]

def expanded (k q : ℕ) : Set (Coordinates k q) :=
  {w | w.1 ≠ 0 ∧ ‖w.2.1‖ < 1/3 ∧ |w.2.2| < 1/8}

omit [NeZero k] [NeZero q] in
lemma expanded_open : IsOpen (expanded k q) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.snd.abs continuous_const))

omit [NeZero k] [NeZero q] in
lemma box_sub : box k q ⊆ expanded k q :=
  fun _ h => ⟨norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero),h.2⟩

lemma smoothH : ContDiff ℝ ∞ (@H k q _ _ r e) :=
  (smoothLevel (k := k) (q := q) r e).comp
    (f := fun x : Point k q => (x.2.2,x.1,x.2.1)) (by fun_prop)

lemma tube_open : IsOpen (tube (k := k) (q := q) r e) :=
  (isOpen_lt continuous_snd.snd.norm continuous_const).inter
    ((isOpen_lt (show Continuous (@Y k q _ _) by unfold Y; fun_prop) continuous_const).inter
      (isOpen_lt smoothH.continuous.abs continuous_const))

include he in
lemma smooth_push : ContDiffOn ℝ ∞ (push T) (expanded k q) := by
  intro w hw
  obtain ⟨hn,hz,hs⟩ := hw
  have hv := normalizeV_norm hn
  have h := edge_level _ he T hz hv
  have hu : ContDiffAt ℝ ∞ normalizeV w.1 :=
    ((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have hb := (T.forward _ hz _ hv.le).2.2.1.comp w
    (f := fun v : Coordinates k q => (v.2.1,normalizeV v.1))
    (contDiffAt_snd.fst.prodMk (hu.comp w contDiffAt_fst))
  have hne := offset_ne r e w.2.1 he (x := T.toBall w.2.1 (normalizeV w.1)) (by rw [h.2]; norm_num)
  have cp := (smooth_place r e _ he hz hne hs).comp w
    (f := fun v : Coordinates k q => (v.2.1,T.toBall v.2.1 (normalizeV v.1),v.2.2))
    (contDiffAt_snd.fst.prodMk (hb.prodMk contDiffAt_snd.snd))
  exact (cp.fst.prodMk (cp.snd.prodMk contDiffAt_snd.fst)).contDiffWithinAt

include he in
lemma smooth_pull : ContDiffOn ℝ ∞ (pull T) (tube r e) := by
  intro x hx
  obtain ⟨hz,_,hs⟩ := hx
  let b : Space k := (x.1,x.2.1)
  have hn := offset_ne r e x.2.2 he (x := b) (abs_lt.mp hs).1
  have h := place_spec r e _ he hz hn (s := 0) (by norm_num)
  have cp := (smooth_place r e _ he hz hn (s := 0) (by norm_num)).comp x
    (f := fun y : Point k q => (y.2.2,(y.1,y.2.1),0)) (by fun_prop)
  have ci := (T.backward _ hz (place r e x.2.2 b 0) ⟨h.1.le,h.2.1.le⟩).2.2.comp x
    (f := fun y : Point k q => (y.2.2,place r e y.2.2 (y.1,y.2.1) 0))
    (contDiffAt_snd.snd.prodMk cp)
  exact (ci.prodMk (contDiffAt_snd.snd.prodMk smoothH.contDiffAt)).contDiffWithinAt

include he in
def collar (he : e.val < 1/16) : box k q ≃ₜ tube (k := k) (q := q) r e where
  toFun w := ⟨push T w.val,(push_spec he T w.property).1⟩
  invFun x := ⟨pull T x.val,(pull_spec he T x.property).1⟩
  left_inv w := Subtype.ext (push_spec he T w.property).2
  right_inv x := Subtype.ext (pull_spec he T x.property).2
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
    ((smooth_push he T).continuousOn.mono box_sub)).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
    (smooth_pull he T).continuousOn).subtype_mk _

open CancelData (Q)
abbrev Pair (k q : ℕ) := V (k+1) × V q × Plane
variable (δ : Radius)

def width (δ : Radius) := δ.val^2/2

def normalBox (k q : ℕ) (δ : Radius) : Set (Pair k q) :=
  {w | ‖w.1‖ = 1 ∧ ‖w.2.1‖ = 1 ∧ w.2.2 ∈ square (width δ)}

def polar (δ : Radius) (w : Pair k q) : Coordinates k q :=
  (w.1,Real.sqrt (δ.val^2 - w.2.2.2) • w.2.1,w.2.2.1)

def normalPush (w : Pair k q) := push T (polar δ w)

def normalPull (x : Point k q) : Pair k q :=
  ((pull T x).1,normalizeV x.2.2,H r e x,Q δ x)

def neighborhood (r : DRound.Rounding) (e : Width) (δ : Radius) : Set (Point k q) :=
  {x | Y x < 3 ∧ (H r e x,Q δ x) ∈ square (width δ)}

lemma width_pos : 0 < width δ := half_pos (sq_pos_of_pos δ.property.1)

lemma width_small : width δ < 1/8 := by
  unfold width
  nlinarith [δ.property.1,δ.property.2]

lemma radius_bounds {b : ℝ} (hb : |b| < width δ) :
    0 < δ.val^2 - b ∧ δ.val^2 - b < (1/3:ℝ)^2 := by
  obtain ⟨l,u⟩ := abs_lt.mp hb
  unfold width at l u
  constructor <;> nlinarith [δ.property.1,δ.property.2]

omit [NeZero k] [NeZero q] in
lemma polar_spec {w : Pair k q} (hw : w ∈ normalBox k q δ) :
    polar δ w ∈ box k q ∧ ‖(polar δ w).2.1‖^2 = δ.val^2 - w.2.2.2 ∧
    normalizeV (polar δ w).2.1 = w.2.1 := by
  have hb := radius_bounds δ hw.2.2.2
  have hn : ‖(polar δ w).2.1‖ = Real.sqrt (δ.val^2 - w.2.2.2) := by
    simp only [polar,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),hw.2.1,mul_one]
  refine ⟨⟨hw.1,?_,hw.2.2.1.trans (width_small δ)⟩,by rw [hn,Real.sq_sqrt hb.1.le],?_⟩
  · rw [hn]
    exact (Real.sqrt_lt hb.1.le (by norm_num)).mpr hb.2
  · rw [normalizeV,hn]
    exact inv_smul_smul₀ (Real.sqrt_pos.mpr hb.1).ne' _

lemma labels_ne {x : Point k q} (hx : x ∈ neighborhood r e δ) :
    x.2.2 ≠ 0 ∧ ‖x.2.2‖ < 1/3 := by
  have h := radius_bounds δ (b := Q δ x) hx.2.2
  unfold Q at h
  rw [sub_sub_cancel] at h
  exact ⟨norm_ne_zero_iff.mp (by nlinarith [h.1]),by nlinarith [h.2]⟩

lemma neighborhood_sub : neighborhood (k := k) (q := q) r e δ ⊆ tube r e :=
  fun _ h => ⟨(labels_ne δ h).2,h.1,h.2.1.trans (width_small δ)⟩

include he in
lemma normalPush_spec {w : Pair k q} (hw : w ∈ normalBox k q δ) :
    normalPush T δ w ∈ neighborhood r e δ ∧ normalPull T δ (normalPush T δ w) = w := by
  obtain ⟨h,hq,hn⟩ := polar_spec δ hw
  have hp := push_spec he T h
  have hH : H r e (normalPush T δ w) = w.2.2.1 := congrArg (fun a => a.2.2) hp.2
  have hQ : Q δ (normalPush T δ w) = w.2.2.2 := by
    change δ.val^2 - ‖(polar δ w).2.1‖^2 = _
    rw [hq,sub_sub_cancel]
  exact ⟨⟨hp.1.2.1,by rw [hH,hQ]; exact hw.2.2⟩,
    Prod.ext (congrArg (fun a : Coordinates k q => a.1) hp.2) (Prod.ext hn (Prod.ext hH hQ))⟩

include he in
lemma normalPull_spec {x : Point k q} (hx : x ∈ neighborhood r e δ) :
    normalPull T δ x ∈ normalBox k q δ ∧ normalPush T δ (normalPull T δ x) = x := by
  have h := pull_spec he T (neighborhood_sub δ hx)
  have hn := (labels_ne δ hx).1
  refine ⟨⟨h.1.1,normalizeV_norm hn,hx.2⟩,?_⟩
  have eq : polar δ (normalPull T δ x) = pull T x := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change Real.sqrt (δ.val^2 - (δ.val^2 - ‖x.2.2‖^2)) • (‖x.2.2‖⁻¹ • x.2.2) = x.2.2
    rw [sub_sub_cancel,Real.sqrt_sq (norm_nonneg _),smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  exact (congrArg (push T) eq).trans h.2

def outer (δ : Radius) : Set (Pair k q) :=
  {w | 0 < δ.val^2 - w.2.2.2 ∧ polar δ w ∈ expanded k q}

omit [NeZero k] [NeZero q] in
lemma box_outer : normalBox k q δ ⊆ outer δ :=
  fun _ h => ⟨(radius_bounds δ h.2.2.2).1,box_sub (polar_spec δ h).1⟩

omit [NeZero k] [NeZero q] in
lemma outer_open : IsOpen (outer (k := k) (q := q) δ) := by
  have c : Continuous (polar (k := k) (q := q) δ) := by unfold polar; fun_prop
  exact (isOpen_lt continuous_const (continuous_const.sub continuous_snd.snd.snd)).inter
    (expanded_open.preimage c)

include he in
lemma smooth_normalPush : ContDiffOn ℝ ∞ (normalPush T δ) (outer δ) := by
  apply (smooth_push he T).comp (f := polar δ) _ (fun _ h => h.2)
  intro w hw
  have h : ContDiffAt ℝ ∞ (fun v : Pair k q => δ.val^2 - v.2.2.2) w := by fun_prop
  exact (contDiffAt_fst.prodMk (((h.sqrt hw.1.ne').smul contDiffAt_snd.fst).prodMk
    contDiffAt_snd.snd.fst)).contDiffWithinAt

lemma smoothQ : ContDiff ℝ ∞ (@Q k q _ _ δ) :=
  contDiff_const.sub (contDiff_snd.snd.norm_sq ℝ)

lemma neighborhood_open : IsOpen (neighborhood (k := k) (q := q) r e δ) :=
  (isOpen_lt (show Continuous (@Y k q _ _) by unfold Y; fun_prop) continuous_const).inter
    ((isOpen_lt (smoothH (r := r)).continuous.abs continuous_const).inter
      (isOpen_lt (smoothQ δ).continuous.abs continuous_const))

include he in
lemma smooth_normalPull : ContDiffOn ℝ ∞ (normalPull T δ) (neighborhood r e δ) := by
  intro x hx
  have hn := (labels_ne δ hx).1
  have hu : ContDiffAt ℝ ∞ normalizeV x.2.2 :=
    ((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have cp := (smooth_pull he T).contDiffAt (tube_open.mem_nhds (neighborhood_sub δ hx))
  exact (cp.fst.prodMk ((hu.comp x contDiffAt_snd.snd).prodMk
    (smoothH.contDiffAt.prodMk (smoothQ δ).contDiffAt))).contDiffWithinAt

def normalCoords {s : Set Plane} (w : Rim (k+1) q × s) : Pair k q :=
  (w.1.1.val,w.1.2.val,w.2.val)

def patch (s : Set Plane) (w : Rim (k+1) q × s) : Point k q :=
  normalPush T δ (normalCoords w)

omit [NeZero k] [NeZero q] in
lemma coords_mem {s : Set Plane} (hs : s ⊆ square (width δ)) (w : Rim (k+1) q × s) :
    normalCoords w ∈ normalBox k q δ :=
  ⟨w.1.1.property,w.1.2.property,hs w.2.property⟩

include he in
lemma patch_tests {s : Set Plane} (hs : s ⊆ square (width δ)) (w : Rim (k+1) q × s) :
    matchesAt (seamPlots (k+1) q s) (ambient id) (patch T δ s) w := by
  intro n S f x _
  have h (a) := coords_mem δ hs (f a)
  constructor
  · intro hf
    exact Surgery.Radial.ambient_comp (i := normalCoords) (f := f) hf (outer_open δ)
      (box_outer δ (h x)) (smooth_normalPush he T δ)
  · intro hf
    obtain ⟨U,o,m,g,c,b⟩ := Surgery.Radial.ambient_comp (i := id) (f := patch T δ s ∘ f)
      hf (neighborhood_open δ) (normalPush_spec he T δ (h x)).1 (smooth_normalPull he T δ)
    exact ⟨U,o,m,g,c,b.trans (Eventually.of_forall fun y => (normalPush_spec he T δ (h y)).2)⟩

def asRim {w : Pair k q} (hw : w ∈ normalBox k q δ) :
    Rim (k+1) q × square (width δ) :=
  ((⟨w.1,hw.1⟩,⟨w.2.1,hw.2.1⟩),⟨w.2.2,hw.2.2⟩)

def rimChart (he : e.val < 1/16) :
    (Rim (k+1) q × square (width δ)) ≃ₜ neighborhood (k := k) (q := q) r e δ where
  toFun w := ⟨patch T δ _ w,(normalPush_spec he T δ (coords_mem δ Subset.rfl w)).1⟩
  invFun x := asRim δ (normalPull_spec he T δ x.property).1
  left_inv w := by
    have h := (normalPush_spec he T δ (coords_mem δ Subset.rfl w)).2
    exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg (fun a => a.2.1) h))) (Subtype.ext (congrArg (fun a => a.2.2) h))
  right_inv x := Subtype.ext (normalPull_spec he T δ x.property).2
  continuous_toFun := ((smooth_normalPush he T δ).continuousOn.comp_continuous
    (show Continuous (normalCoords (k := k) (q := q) (s := square (width δ))) by
      unfold normalCoords; fun_prop)
    (fun w => box_outer δ (coords_mem δ Subset.rfl w))).subtype_mk _
  continuous_invFun := by
    have c := continuousOn_iff_continuous_domRestrict.mp
      (smooth_normalPull he T δ).continuousOn
    exact ((c.fst.subtype_mk _).prodMk (c.snd.fst.subtype_mk _)).prodMk
      (c.snd.snd.subtype_mk _)

include he in
lemma patch_open : IsOpenEmbedding (patch T δ (square (width δ))) :=
  (neighborhood_open (k := k) (q := q) (r := r) (e := e) δ).isOpenEmbedding_subtypeVal.comp
    (rimChart T δ he).isOpenEmbedding

include he in
lemma patch_normals {s : Set Plane} (hs : s ⊆ square (width δ)) (w : Rim (k+1) q × s) :
    (H r e (patch T δ s w),Q δ (patch T δ s w)) = w.2.val :=
  congrArg (fun a : Pair k q => a.2.2) (normalPush_spec he T δ (coords_mem δ hs w)).2

include he in
lemma patch_center {s : Set Plane} (w : Rim (k+1) q × s) (hw : w.2.val = (0,0)) :
    patch T δ s w =
      ((T.toBall (δ.val • w.1.2.val) w.1.1.val).1,
       (T.toBall (δ.val • w.1.2.val) w.1.1.val).2,δ.val • w.1.2.val) := by
  have hz : ‖δ.val • w.1.2.val‖ < 1/3 := by
    rw [norm_smul,Real.norm_of_nonneg δ.property.1.le,w.1.2.property,mul_one]
    exact δ.property.2.trans (by norm_num)
  unfold patch normalPush
  simp only [polar,normalCoords,hw,sub_zero,Real.sqrt_sq δ.property.1.le]
  exact push_zero _ he T hz w.1.1.property

end JointTopology.Cancellation.NormalRay

namespace JointTopology.Cancellation.Seam
open HandleData Corners Set Topology
open CancelData (Width)
open scoped ContDiff
open private move slide high low above diff_move sum_move inv_move cont_move oldGraph
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

variable (r : DRound.Rounding) (w : Width) (η : ℝ)

def peak (t : ℝ) := -|t|
def graph (t : ℝ) := -(r w.val w.property).choose t
def cap (t : ℝ) := peak t + η

lemma smooth_graph : ContDiff ℝ ∞ (graph r w) :=
  (r w.val w.property).choose_spec.1.neg

lemma graph_le (t : ℝ) : graph r w t ≤ peak t :=
  neg_le_neg ((r w.val w.property).choose_spec.2.2.1 t).1

lemma graph_tail {t : ℝ} (h : w.val ≤ |t|) : graph r w t = peak t :=
  congrArg Neg.neg (((r w.val w.property).choose_spec.2.2.1 t).2.2.2 h)

/-- Compare with the nearer endpoint of the interval of smoothing.
This sharper bound is needed for the label margin of SignedModel.slices. -/
lemma graph_floor {t : ℝ} (h : |t| < w.val) : |t| - 2*w.val ≤ graph r w t := by
  let φ := (r w.val w.property).choose
  have c := (r w.val w.property).choose_spec
  have aux (s : ℝ) (hs : |s| = w.val) (hd : |t-s| = w.val - |t|) :
      φ t ≤ 2*w.val - |t| := by
    have l := c.2.1.dist_le_mul t s
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,
      (c.2.2.1 s).2.2.2 hs.ge,hs,hd] at l
    change |φ t - w.val| ≤ w.val - |t| at l
    linarith [(abs_le.mp l).2]
  change _ ≤ -φ t
  rcases le_total 0 t with ht|ht
  · have u := aux w.val (abs_of_pos w.property) (by
      rw [abs_of_nonneg ht,abs_of_nonpos (sub_nonpos.mpr ((abs_lt.mp h).2.le))]
      ring)
    linarith
  · have u := aux (-w.val) (by rw [abs_neg,abs_of_pos w.property]) (by
      rw [abs_of_nonpos ht,abs_of_nonneg (sub_nonneg.mpr ((abs_lt.mp h).1.le))]
      ring)
    linarith

def band : Set Plane := {p | -w.val ≤ p.1 ∧ p.1 ≤ η ∧ -w.val ≤ p.2 ∧ p.2 ≤ η}

private lemma localized {a b : ℝ → ℝ}
    (ha : ∀ t, a t < cap η t) (hb : ∀ t, b t < cap η t)
    (ta : ∀ t, w.val ≤ |t| → a t = peak t)
    (tb : ∀ t, w.val ≤ |t| → b t = peak t)
    (fa : ∀ t, |t| < w.val → |t| - 2*w.val ≤ a t)
    {p : Plane} (hp : a (p.1-p.2) ≤ p.1+p.2) (hm : move (cap η) a b p ≠ p) :
    p ∈ band w η := by
  have ne : slide (cap η (p.1-p.2)) (a (p.1-p.2)) (b (p.1-p.2)) (p.1+p.2) ≠
      p.1+p.2 := by
    intro h
    have eq := sum_move (cap η) a b p
    rw [h] at eq
    have d := diff_move (cap η) a b p
    exact hm (Prod.ext (by linarith) (by linarith))
  have hc : p.1+p.2 < cap η (p.1-p.2) := lt_of_not_ge fun h => ne (high _ _ h)
  have ht : |p.1-p.2| < w.val := by
    by_contra! h
    have eq := (ta _ h).trans (tb _ h).symm
    apply ne
    rw [eq,low _ _ hc.le,div_self (sub_pos.mpr (hb _)).ne',one_mul,sub_sub_cancel]
  have hl := (fa _ ht).trans hp
  unfold cap peak at hc
  have hη : 0 < η := by simpa [cap] using
    (show peak w.val < cap η w.val by
      rw [← ta w.val (le_abs_self _)]
      exact ha _)
  have l := le_abs_self (p.1-p.2)
  have u := neg_le_abs (p.1-p.2)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma band_square {s : ℝ} (hw : w.val < s) (hη : η < s) : band w η ⊆ square s := by
  rintro p ⟨a,b,c,d⟩
  exact ⟨abs_lt.mpr ⟨by linarith,b.trans_lt hη⟩,abs_lt.mpr ⟨by linarith,d.trans_lt hη⟩⟩

variable {η}

def change (hη : 0 < η) : Plane ≃ₜ Plane :=
  let a := peak
  let b := graph r w
  have ha : ∀ t, a t < cap η t := fun _ => lt_add_of_pos_right _ hη
  have hb : ∀ t, b t < cap η t := fun t => (graph_le r w t).trans_lt (ha t)
  have ca : Continuous a := continuous_id.abs.neg
  have cb := (smooth_graph r w).continuous
  have cc : Continuous (cap η) := ca.add continuous_const
  ⟨⟨move (cap η) a b,move (cap η) b a,inv_move ha hb,inv_move hb ha⟩,
    cont_move cc ca cb ha,cont_move cc cb ca hb⟩

variable (hη : 0 < η)
include hη

lemma forward {p : Plane} (hp : peak (p.1-p.2) ≤ p.1+p.2) :
    let y := change r w hη p
    graph r w (y.1-y.2) ≤ y.1+y.2 ∧ (y ≠ p → p ∈ band w η) := by
  have ha : ∀ t, peak t < cap η t := fun _ => lt_add_of_pos_right _ hη
  have hb : ∀ t, graph r w t < cap η t := fun t => (graph_le r w t).trans_lt (ha t)
  let y := move (cap η) peak (graph r w) p
  refine ⟨show graph r w (y.1-y.2) ≤ y.1+y.2 from ?_,?_⟩
  · unfold y
    rw [diff_move,sum_move]
    exact above (ha _) (hb _) hp
  · exact localized w η ha hb (fun _ _ => rfl) (fun _ => graph_tail r w)
      (fun t h => by unfold peak; linarith) hp

lemma reverse {p : Plane} (hp : graph r w (p.1-p.2) ≤ p.1+p.2) :
    let y := (change r w hη).symm p
    peak (y.1-y.2) ≤ y.1+y.2 ∧ (y ≠ p → p ∈ band w η) := by
  have ha : ∀ t, peak t < cap η t := fun _ => lt_add_of_pos_right _ hη
  have hb : ∀ t, graph r w t < cap η t := fun t => (graph_le r w t).trans_lt (ha t)
  let y := move (cap η) (graph r w) peak p
  refine ⟨show peak (y.1-y.2) ≤ y.1+y.2 from ?_,?_⟩
  · unfold y
    rw [diff_move,sum_move]
    exact above (hb _) (ha _) hp
  · exact localized w η hb ha (fun _ => graph_tail r w) (fun _ _ => rfl)
      (fun _ => graph_floor r w) hp

end JointTopology.Cancellation.Seam

namespace JointTopology.Cancellation.Seam
open Set Topology Filter
universe u v
variable {X : Type v} {Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

/-- A patch in Z with coordinates in an arbitrary subspace of X. -/
structure Patch (X : Type v) (Z : Type u) [TopologicalSpace X] [TopologicalSpace Z] where
  U : Set Z
  V : Set X
  read : Z → X
  put : X → Z
  opened : IsOpen U
  maps : MapsTo read U V
  back : MapsTo put V U
  left : LeftInvOn put read U
  right : LeftInvOn read put V
  cont : ContinuousOn read U
  inv : ContinuousOn put V

namespace Patch

variable (c : Patch X Z) {A B : Set Z} {K : Set X} {f g : X → X}

/-- Conditions on the coordinate change only where the local region is defined. -/
structure Action (A B : Set Z) (K : Set X) (f : X → X) : Prop where
  outside : A \ c.U ⊆ B
  cont : Continuous f
  maps : ∀ z ∈ A ∩ c.U, f (c.read z) ∈ c.V
  image : ∀ z ∈ A ∩ c.U, c.put (f (c.read z)) ∈ B
  supported : ∀ z ∈ A ∩ c.U, f (c.read z) ≠ c.read z → c.read z ∈ K

open Classical in
def applyOn (f : X → X) (z : Z) := if z ∈ c.U then c.put (f (c.read z)) else z

variable {c}

lemma Action.mapsTo (h : c.Action A B K f) : MapsTo (c.applyOn f) A B := by
  intro z hz
  by_cases hu : z ∈ c.U
  · rw [applyOn,ite_eq_left hu]
    exact h.image z ⟨hz,hu⟩
  · rw [applyOn,ite_eq_right hu]
    exact h.outside ⟨hz,hu⟩

lemma Action.fixed (h : c.Action A B K f) {z : Z} (hz : z ∈ A) (hk : z ∉ c.put '' K) :
    c.applyOn f z = z := by
  by_cases hu : z ∈ c.U
  · have hf : f (c.read z) = c.read z := by
      by_contra hn
      exact hk ⟨_,h.supported z ⟨hz,hu⟩ hn,c.left hu⟩
    rw [applyOn,ite_eq_left hu,hf,c.left hu]
  · rw [applyOn,ite_eq_right hu]

lemma Action.continuous (h : c.Action A B K f) (hk : IsClosed (c.put '' K))
    (hs : K ⊆ c.V) : ContinuousOn (c.applyOn f) A := by
  intro z hz
  by_cases hu : z ∈ c.U
  · have hm : MapsTo (f ∘ c.read) (A ∩ c.U) c.V := fun x hx => h.maps x hx
    have hc := (c.inv.comp (h.cont.comp_continuousOn (c.cont.mono inter_subset_right)) hm)
      z ⟨hz,hu⟩
    rw [ContinuousWithinAt,nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (c.opened.mem_nhds hu))] at hc
    change ContinuousWithinAt (c.put ∘ f ∘ c.read) A z at hc
    exact hc.congr_of_eventuallyEq
      (by filter_upwards [mem_nhdsWithin_of_mem_nhds (c.opened.mem_nhds hu)] with x hx
          exact ite_eq_left hx) (ite_eq_left hu)
  · have hn : z ∉ c.put '' K := by
      rintro ⟨x,hx,rfl⟩
      exact hu (c.back (hs hx))
    exact continuousWithinAt_id.congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (hk.isOpen_compl.mem_nhds hn)] with x hx hx'
          exact h.fixed hx hx') (h.fixed hz hn)

lemma Action.left (h : c.Action A B K f) (hl : Function.LeftInverse g f) :
    LeftInvOn (c.applyOn g) (c.applyOn f) A := by
  intro z hz
  by_cases hu : z ∈ c.U
  · have hm := h.maps z ⟨hz,hu⟩
    rw [applyOn,applyOn,ite_eq_left hu,ite_eq_left (c.back hm),c.right hm,hl _,c.left hu]
  · simp [applyOn,hu]

def glue [T2Space Z] (h : c.Action A B K f) (i : c.Action B A K g)
    (hk : IsCompact K) (hs : K ⊆ c.V) (hl : Function.LeftInverse g f)
    (hr : Function.LeftInverse f g) : A ≃ₜ B :=
  let hc := (hk.image_of_continuousOn (c.inv.mono hs)).isClosed
  { toFun := fun z => ⟨_,h.mapsTo z.property⟩
    invFun := fun z => ⟨_,i.mapsTo z.property⟩
    left_inv := fun z => Subtype.ext (h.left hl z.property)
    right_inv := fun z => Subtype.ext (i.left hr z.property)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
      (h.continuous hc hs)).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
      (i.continuous hc hs)).subtype_mk _ }

end Patch
end JointTopology.Cancellation.Seam

namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData FramedFilling Set Topology Filter NormalRay
open CancelData (Point H Q Y B)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)

def mainChart : OpenPartialHomeomorph m.Z (Point k q) :=
  (m.atlas.e m.i).transHomeomorph ((Homeomorph.Set.univ _).trans m.atlas.decode.toHomeomorph)

lemma narrow (p : Prepared S.endMap N) : p.w.val < 1/16 := by
  linarith [p.cut,p.small]

lemma narrow₂ (p : Prepared S.endMap N) : 2*p.w'.val < width p.δ := by
  unfold width
  linarith [p.thin]

variable [SmoothChoice p]
open SmoothChoice
def rimPatch : Seam.Patch (NormalRay.Pair k q) m.Z where
  U := m.mainChart.source ∩ m.mainChart ⁻¹' neighborhood p.r p.w p.δ
  V := normalBox k q p.δ ∩ normalPush (ball (p := p)) p.δ ⁻¹' m.mainChart.target
  read := normalPull (ball (p := p)) p.δ ∘ m.mainChart
  put := m.mainChart.symm ∘ normalPush (ball (p := p)) p.δ
  opened := m.mainChart.continuousOn.isOpen_inter_preimage m.mainChart.open_source
    (neighborhood_open p.δ)
  maps := by
    rintro z ⟨hz,h⟩
    have hp := normalPull_spec (narrow p) (ball (p := p)) p.δ (x := m.mainChart z) h
    exact ⟨hp.1,show normalPush (ball (p := p)) p.δ (normalPull (ball (p := p)) p.δ (m.mainChart z)) ∈ _
      from hp.2.symm ▸ m.mainChart.map_source hz⟩
  back := by
    rintro w ⟨hw,h⟩
    refine ⟨m.mainChart.map_target h,?_⟩
    rw [mem_preimage,Function.comp_apply,m.mainChart.right_inv h]
    exact (normalPush_spec (narrow p) (ball (p := p)) p.δ hw).1
  left := by
    rintro z ⟨hz,h⟩
    simp only [Function.comp_apply,(normalPull_spec (narrow p) (ball (p := p)) p.δ
      (x := m.mainChart z) h).2,m.mainChart.left_inv hz]
  right := by
    rintro w ⟨hw,h⟩
    simp only [Function.comp_apply,m.mainChart.right_inv h,
      (normalPush_spec (narrow p) (ball (p := p)) p.δ hw).2]
  cont := (smooth_normalPull (narrow p) (ball (p := p)) p.δ).continuousOn.comp
    (m.mainChart.continuousOn.mono inter_subset_left) (fun _ h => h.2)
  inv := m.mainChart.symm.continuousOn.comp
    ((smooth_normalPush (narrow p) (ball (p := p)) p.δ).continuousOn.mono
      (inter_subset_left.trans (box_outer p.δ))) (fun _ h => h.2)

lemma sharp_local {z : m.Z} (hz : z ∈ m.rimPatch.U) :
    z ∈ m.sharp ↔ Seam.peak ((m.rimPatch.read z).2.2.1 - (m.rimPatch.read z).2.2.2) ≤
      (m.rimPatch.read z).2.2.1 + (m.rimPatch.read z).2.2.2 := by
  have hs : z ∈ (m.atlas.e m.i).source := hz.1
  have hy : Y (m.readPoint z) < 3 := hz.2.1
  rw [sharp,mem_union,m.first _ hs,m.block_range z hs]
  change (0 ≤ H p.r p.w (m.readPoint z) ∨ _) ↔
    -|H p.r p.w (m.readPoint z)-Q p.δ (m.readPoint z)| ≤
      H p.r p.w (m.readPoint z)+Q p.δ (m.readPoint z)
  rcases le_total (H p.r p.w (m.readPoint z)) (Q p.δ (m.readPoint z)) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    grind
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    grind

lemma second_local {z : m.Z} (hz : z ∈ m.rimPatch.U) :
    z ∈ m.D₂ ↔ Seam.graph p.r p.w' ((m.rimPatch.read z).2.2.1 - (m.rimPatch.read z).2.2.2) ≤
      (m.rimPatch.read z).2.2.1 + (m.rimPatch.read z).2.2.2 := by
  have hs : z ∈ (m.atlas.e m.i).source := hz.1
  have hy : Y (m.readPoint z) < 3 := hz.2.1
  rw [m.atlas.model m.i z hs m.main]
  change m.readPoint z ∈ CancelData.secondRegion p.r p.w p.w' p.δ ↔
    Seam.graph p.r p.w' (H p.r p.w (m.readPoint z)-Q p.δ (m.readPoint z)) ≤
      H p.r p.w (m.readPoint z)+Q p.δ (m.readPoint z)
  simp only [CancelData.secondRegion,mem_ofPred_eq,ite_eq_left hy.le,Seam.graph,
    CancelData.M,DRound.smoothMax]
  constructor <;> intro h <;> linarith

lemma sharp_sub : m.sharp ⊆ m.D₂ := by
  rintro x (h|⟨v,rfl⟩)
  · exact m.sub h
  · exact m.in_second v

lemma outside_patch : m.D₂ \ m.rimPatch.U ⊆ m.sharp := by
  rintro z ⟨hz,ho⟩
  by_contra hn
  have h := m.excess z hz (fun h => hn (.inl h)) (fun h => hn (.inr h))
  have hy := NormalRay.inner p.r p.w (m.readPoint z).2.2
    (x := ((m.readPoint z).1,(m.readPoint z).2.1)) (h.2.2.2.2.trans (by linarith [p.rhoSmall]))
    h.2.1 (h.2.2.1.2.trans (by norm_num))
  apply ho
  refine ⟨h.1,hy,abs_lt.mpr ?_,abs_lt.mpr ?_⟩
  · exact ⟨(neg_lt_neg (narrow₂ p)).trans h.2.2.1.1,h.2.2.1.2.trans (width_pos _)⟩
  · exact ⟨(neg_lt_neg (narrow₂ p)).trans h.2.2.2.1.1,h.2.2.2.1.2.trans (width_pos _)⟩

def supportBox (p : Prepared S.endMap N) (η : ℝ) : Set (NormalRay.Pair k q) :=
  {v | ‖v.1‖ = 1 ∧ ‖v.2.1‖ = 1 ∧ v.2.2 ∈ Seam.band p.w' η}

lemma compact_box (p : Prepared S.endMap N) (η : ℝ) : IsCompact (supportBox p η) := by
  have c (n : ℕ) : IsCompact {v : V n | ‖v‖ = 1} := by
    simpa [Metric.sphere] using! isCompact_sphere (0 : V n) 1
  have b : IsCompact (Seam.band p.w' η) := by
    have h := (isCompact_Icc (a := -p.w'.val) (b := η)).prod (isCompact_Icc (a := -p.w'.val) (b := η))
    convert h using 1
    ext v
    change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _))
    tauto
  exact (c (k+1)).prod ((c q).prod b)

lemma box_mem (p : Prepared S.endMap N) {η : ℝ} (hη : η < width p.δ) :
    supportBox p η ⊆ normalBox k q p.δ :=
  fun _ h => ⟨h.1,h.2.1,Seam.band_square p.w' η
    (by linarith [narrow₂ p,p.w'.property]) hη h.2.2⟩

lemma zero_box : supportBox p 0 ⊆ m.rimPatch.V := by
  intro v hv
  have hm := box_mem p (width_pos _) hv
  refine ⟨hm,?_⟩
  let x := normalPush (ball (p := p)) p.δ v
  have hp := normalPush_spec (narrow p) (ball (p := p)) p.δ hm
  have hh : H p.r p.w x = v.2.2.1 := congrArg (fun w => w.2.2.1) hp.2
  have hq : Q p.δ x = v.2.2.2 := congrArg (fun w => w.2.2.2) hp.2
  have hz : ‖x.2.2‖^2 ≤ p.δ.val^2 + p.w'.val := by
    unfold Q at hq
    linarith [hv.2.2.2.2.1]
  have hB : (x.1,x.2.1) ∈ B p.r p.w x.2.2 := ⟨hp.1.1.le,hh.trans_le hv.2.2.2.1⟩
  obtain ⟨y,hy,he⟩ := m.slices _ hz _ hB
  have e : m.mainChart y = x := he
  exact show x ∈ m.mainChart.target from e ▸ m.mainChart.map_source hy

/-- The positive side can be much shorter than the rounding width. -/
lemma room : ∃ η : ℝ, 0 < η ∧ η < p.w'.val ∧ supportBox p η ⊆ m.rimPatch.V := by
  let U := outer (k := k) (q := q) p.δ ∩ normalPush (ball (p := p)) p.δ ⁻¹' m.mainChart.target
  have ho : IsOpen U :=
    (smooth_normalPush (narrow p) (ball (p := p)) p.δ).continuousOn.isOpen_inter_preimage
      (outer_open p.δ) m.mainChart.open_target
  have h0 : supportBox p 0 ⊆ U := fun _ h =>
    ⟨box_outer _ (m.zero_box h).1,(m.zero_box h).2⟩
  obtain ⟨ε,hε,h⟩ := (compact_box p 0).exists_thickening_subset_open ho h0
  obtain ⟨η,hη,hs⟩ := exists_between (lt_min hε p.w'.property)
  refine ⟨η,hη,(lt_min_iff.mp hs).2,?_⟩
  intro v hv
  have hw : η < width p.δ := by linarith [(lt_min_iff.mp hs).2,narrow₂ p,p.w'.property]
  refine ⟨box_mem p hw hv,?_⟩
  have hl : v ∈ Metric.thickening ε (supportBox p 0) := by
    rw [Metric.mem_thickening_iff]
    obtain ⟨h₁,h₂,a,b,c,d⟩ := hv
    have hp : -p.w'.val ≤ 0 := neg_nonpos.mpr p.w'.property.le
    refine ⟨(v.1,v.2.1,min v.2.2.1 0,min v.2.2.2 0),
      ⟨h₁,h₂,le_min a hp,min_le_right _ _,le_min c hp,min_le_right _ _⟩,?_⟩
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
    have hd (t : ℝ) (ht : t ≤ η) : |t-min t 0| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      rcases min_choice t 0 with he|he <;> rw [he] <;> linarith [(lt_min_iff.mp hs).1]
    exact ⟨hε,hε,hd _ b,hd _ d⟩
  exact (h hl).2


def onNormals (f : Plane → Plane) (v : NormalRay.Pair k q) : NormalRay.Pair k q :=
  (v.1,v.2.1,f v.2.2)

def aboveGraph (profileA : ℝ → ℝ) (v : Plane) := profileA (v.1-v.2) ≤ v.1+v.2

variable {η : ℝ} (hη : 0 < η) (hs : supportBox p η ⊆ m.rimPatch.V)

private lemma slideAction {X Y : Set m.Z} {profileA b : ℝ → ℝ}
    (f : Plane ≃ₜ Plane) (ho : X \ m.rimPatch.U ⊆ Y)
    (hx : ∀ {z}, z ∈ m.rimPatch.U → (z ∈ X ↔ aboveGraph profileA (m.rimPatch.read z).2.2))
    (hy : ∀ {z}, z ∈ m.rimPatch.U → (z ∈ Y ↔ aboveGraph b (m.rimPatch.read z).2.2))
    (hf : ∀ {v}, aboveGraph profileA v → aboveGraph b (f v) ∧ (f v ≠ v → v ∈ Seam.band p.w' η))
    (hg : ∀ {v}, aboveGraph b v → aboveGraph profileA (f.symm v) ∧ (f.symm v ≠ v → v ∈ Seam.band p.w' η))
    (hr : supportBox p η ⊆ m.rimPatch.V) :
    m.rimPatch.Action X Y (supportBox p η) (onNormals f) := by
  have maps : ∀ z ∈ X ∩ m.rimPatch.U, onNormals f (m.rimPatch.read z) ∈ m.rimPatch.V := by
    rintro z ⟨hz,hu⟩
    have hv := m.rimPatch.maps hu
    let v := m.rimPatch.read z
    by_cases he : f v.2.2 = v.2.2
    · change (v.1,v.2.1,f v.2.2) ∈ _
      rw [he]
      exact hv
    apply hr
    refine ⟨hv.1.1,hv.1.2.1,(hg (hf ((hx hu).mp hz)).1).2 ?_⟩
    rw [f.symm_apply_apply]
    exact Ne.symm he
  refine ⟨ho,by unfold onNormals; fun_prop,maps,?_,?_⟩
  · rintro z ⟨hz,hu⟩
    have hv := maps z ⟨hz,hu⟩
    apply (hy (m.rimPatch.back hv)).mpr
    rw [m.rimPatch.right hv]
    exact (hf ((hx hu).mp hz)).1
  · rintro z ⟨hz,hu⟩ hn
    have hv := m.rimPatch.maps hu
    refine ⟨hv.1.1,hv.1.2.1,(hf ((hx hu).mp hz)).2 ?_⟩
    intro e
    apply hn
    unfold onNormals
    rw [e]

include hs in
lemma slideForward :
    m.rimPatch.Action m.sharp m.D₂ (supportBox p η) (onNormals (Seam.change p.r p.w' hη)) :=
  m.slideAction (profileA := Seam.peak) (b := Seam.graph p.r p.w') (Seam.change p.r p.w' hη)
    (fun _ h => m.sharp_sub h.1) m.sharp_local m.second_local
    (Seam.forward p.r p.w' hη) (Seam.reverse p.r p.w' hη) hs

include hs in
lemma slideReverse :
    m.rimPatch.Action m.D₂ m.sharp (supportBox p η) (onNormals (Seam.change p.r p.w' hη).symm) :=
  m.slideAction (profileA := Seam.graph p.r p.w') (b := Seam.peak) (Seam.change p.r p.w' hη).symm
    m.outside_patch m.second_local m.sharp_local
    (Seam.reverse p.r p.w' hη) (Seam.forward p.r p.w' hη) hs

def slide (hη : 0 < η) (hs : supportBox p η ⊆ m.rimPatch.V) : m.sharp ≃ₜ m.D₂ :=
  letI := m.S₀.topologicalManifold.hausdorff
  Seam.Patch.glue (m.slideForward hη hs) (m.slideReverse hη hs) (compact_box p η) hs
    (by intro x; simp [onNormals]) (by intro x; simp [onNormals])

lemma chooseSmooth (balls : smoothBallsType.{u}) (c : Collared C)
    (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) (p : Prepared S.endMap N) :
    Nonempty (SmoothChoice p) := by
  obtain ⟨T,U,W,h,o,b,f,g,i,j⟩ := balls c S hS p
  exact ⟨⟨T,U,W,h,o,b,f,g,i,j⟩⟩


variable {P : Closed.{u} d} {E : Cobordism A P}
variable (I : Enlarged m E) (e : m.sharp ≃ₜ m.D₂)

def footChart := m.D₁.domRestrict m.R₁.upper.put

def rounded := (m.D₂.domRestrict I.upper.put) ∘ e

lemma rounded_open : IsOpenEmbedding (m.rounded I e) :=
  I.upperProduct.1.comp e.isOpenEmbedding

def firstPart (z : m.D₁) : m.sharp := ⟨z.val,Or.inl z.property⟩
def secondPart (v : Handle (k+1) q) : m.sharp := ⟨m.block v,Or.inr ⟨v,rfl⟩⟩

def movedOld : D.W.X → E.W.X :=
  Function.extend m.footChart (m.rounded I e ∘ m.firstPart) I.j

def movedBlock := m.rounded I e ∘ m.secondPart

lemma moved_on (z : m.D₁) : m.movedOld I e (m.footChart z) = m.rounded I e (m.firstPart z) :=
  I.firstProduct.1.injective.extend_apply _ _ _

lemma moved_off {x : D.W.X} (hx : x ∉ range m.footChart) :
    m.movedOld I e x = I.j x :=
  Function.extend_apply' _ _ _ hx

lemma misses {x : D.W.X} (hx : x ∉ range m.footChart) (z : m.sharp) :
    m.movedOld I e x ≠ m.rounded I e z := by
  rw [m.moved_off I e hx]
  intro he
  have h := I.meet _ (e z).property ⟨x,he⟩
  exact hx ⟨⟨_,h⟩,I.inj ((I.agree _ h).trans he.symm)⟩

lemma moved_inj : Function.Injective (m.movedOld I e) := by
  intro x y he
  by_cases hx : x ∈ range m.footChart
  · obtain ⟨s,rfl⟩ := hx
    rw [m.moved_on] at he
    by_cases hy : y ∈ range m.footChart
    · obtain ⟨t,rfl⟩ := hy
      rw [m.moved_on] at he
      exact congrArg m.footChart (Subtype.ext (congrArg (fun z : m.sharp => z.val) ((m.rounded_open I e).injective he)))
    exact (m.misses I e hy _ he.symm).elim
  by_cases hy : y ∈ range m.footChart
  · obtain ⟨t,rfl⟩ := hy
    rw [m.moved_on] at he
    exact (m.misses I e hx _ he).elim
  rw [m.moved_off I e hx,m.moved_off I e hy] at he
  exact I.inj he

lemma moved_meet (x : D.W.X) (v : Handle (k+1) q) :
    m.movedOld I e x = m.movedBlock I e v ↔
      ∃ w, D.outgoing.map (N.a w) = x ∧ HandleData.wall w = v := by
  rw [← m.sharp_meet]
  constructor
  · intro he
    by_cases hx : x ∈ range m.footChart
    · obtain ⟨s,rfl⟩ := hx
      rw [m.moved_on] at he
      exact ⟨_,s.property,rfl,congrArg Subtype.val ((m.rounded_open I e).injective he)⟩
    exact (m.misses I e hx (m.secondPart v) he).elim
  · rintro ⟨z,hz,rfl,he⟩
    exact (m.moved_on I e ⟨z,hz⟩).trans (congrArg (m.rounded I e) (Subtype.ext he))

lemma moved_surj : Function.Surjective (Sum.elim (m.movedOld I e) (m.movedBlock I e)) := by
  intro y
  suffices y ∈ range (m.movedOld I e) ∨ y ∈ range (m.rounded I e) by
    rcases this with ⟨x,rfl⟩ | ⟨⟨z,hz⟩,rfl⟩
    · exact ⟨.inl x,rfl⟩
    rcases hz with h|⟨v,rfl⟩
    · exact ⟨.inl (m.footChart ⟨z,h⟩),m.moved_on I e _⟩
    exact ⟨.inr v,rfl⟩
  have hr (z : m.Z) (hz : z ∈ m.D₂) : I.upper.put z ∈ range (m.rounded I e) := by
    obtain ⟨v,hv⟩ := e.surjective ⟨z,hz⟩
    exact ⟨v,congrArg (m.D₂.domRestrict I.upper.put) hv⟩
  rcases I.cover y with ⟨x,rfl⟩ | ⟨z,hz,rfl⟩
  · by_cases hx : x ∈ range m.footChart
    · obtain ⟨z,rfl⟩ := hx
      right
      change I.j (m.R₁.upper.put z.val) ∈ _
      rw [I.agree _ z.property]
      exact hr _ (m.sub z.property)
    exact .inl ⟨x,m.moved_off I e hx⟩
  exact .inr (hr z hz.1)

lemma moved_cont (h : ∀ x ∉ range m.footChart, I.j =ᶠ[𝓝 x] m.movedOld I e) :
    Continuous (m.movedOld I e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ range m.footChart
  · obtain ⟨z,rfl⟩ := hx
    have ho : IsOpenEmbedding m.footChart := I.firstProduct.1
    apply ho.continuousAt_iff.mp
    rw [show m.movedOld I e ∘ m.footChart = m.rounded I e ∘ m.firstPart from
      funext (m.moved_on I e)]
    exact ((m.rounded_open I e).continuous.comp
      (show Continuous m.firstPart from continuous_subtype_val.subtype_mk _)).continuousAt
  exact I.embedding.continuous.continuousAt.congr (h x hx)

def pushoutOf (h : Continuous (m.movedOld I e)) :
    Pushout D.W E.W (D.outgoing.map ∘ N.a) := by
  letI := E.W.smooth.topologicalManifold.hausdorff
  letI := D.compact
  have diskCompact (n : ℕ) : CompactSpace (Disk n) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V n) 1)
  letI := diskCompact (k+1)
  letI := diskCompact q
  have hc : Continuous (m.movedBlock I e) :=
    (m.rounded_open I e).continuous.comp (m.block_cont.subtype_mk _)
  have hi : Function.Injective (m.movedBlock I e) :=
    (m.rounded_open I e).injective.comp (show Function.Injective m.secondPart from
      fun _ _ he => m.block_inj (congrArg (fun z : m.sharp => z.val) he))
  exact ⟨_,_,(h.isClosedEmbedding (m.moved_inj I e)).toIsEmbedding,
    (hc.isClosedEmbedding hi).toIsEmbedding,m.moved_meet I e,
    (h.sumElim hc).isClosedMap.isQuotientMap (h.sumElim hc) (m.moved_surj I e)⟩

lemma first_normal {v : NormalRay.Pair k q} (hv : v ∈ m.rimPatch.V) :
    m.rimPatch.put v ∈ m.D₁ ↔ 0 ≤ v.2.2.1 := by
  have hu := m.rimPatch.back hv
  rw [m.first _ hu.1]
  exact show 0 ≤ (m.rimPatch.read (m.rimPatch.put v)).2.2.1 ↔ _ by rw [m.rimPatch.right hv]

variable {η : ℝ} (hη : 0 < η) (hs : supportBox p η ⊆ m.rimPatch.V)

lemma moved_germ (x : D.W.X) (hx : x ∉ range m.footChart) :
    I.j =ᶠ[𝓝 x] m.movedOld I (m.slide hη hs) := by
  let := D.W.smooth.topologicalManifold.hausdorff
  let K := supportBox p η ∩ {v : NormalRay.Pair k q | 0 ≤ v.2.2.1}
  have hk : IsCompact K := (compact_box p η).inter_right
    (isClosed_le continuous_const continuous_snd.snd.fst)
  have hv : K ⊆ m.rimPatch.V := inter_subset_left.trans hs
  have hm : MapsTo m.rimPatch.put K m.D₁ :=
    fun _ h => (m.first_normal (hv h)).mpr h.2
  have hc := hk.image_of_continuousOn
    (m.R₁.upper.cont.comp (m.rimPatch.inv.mono hv) hm)
  have hn : x ∉ (m.R₁.upper.put ∘ m.rimPatch.put) '' K := by
    rintro ⟨v,hv,rfl⟩
    exact hx ⟨⟨_,hm hv⟩,rfl⟩
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy
  by_cases ha : y ∈ range m.footChart
  · obtain ⟨z,rfl⟩ := ha
    have hnot : z.val ∉ m.rimPatch.put '' supportBox p η := by
      rintro ⟨v,hv,he⟩
      apply hy
      refine ⟨v,⟨hv,(m.first_normal (hs hv)).mp (he.symm ▸ z.property)⟩,?_⟩
      exact congrArg m.R₁.upper.put he
    rw [m.moved_on]
    have he : (m.slide hη hs (m.firstPart z)).val = z.val :=
      (m.slideForward hη hs).fixed (m.firstPart z).property hnot
    exact (I.agree _ z.property).trans (congrArg I.upper.put he.symm)
  exact (m.moved_off I _ ha).symm

def installedPushout : Pushout D.W E.W (D.outgoing.map ∘ N.a) :=
  m.pushoutOf I (m.slide hη hs) (m.moved_cont I _ (m.moved_germ I hη hs))

omit [SmoothChoice p] in
lemma incoming_outside (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) (x : A.X) :
    D.incoming.map x ∉ range m.footChart := by
  rintro ⟨z,hz⟩
  have he : m.R₁.old (C.incoming.map x) = m.R₁.upper.put z.val :=
    (m.incoming x).eq_of_nhds.trans ((congrFun hS x).trans hz.symm)
  have hn := m.R₁.meet _ z.property ⟨_,he⟩
  have hl := m.R₁.inj ((m.R₁.same _ ⟨z.property,hn⟩).trans he.symm)
  have hb := (m.R₁.lowerBoundary _ ⟨z.property,hn⟩).mp (by
    rw [hl]; exact (C.incoming.incl x).property)
  have hf := (m.R₁.upperBoundary _ z.property).mp (by
    change m.R₁.upper.put z.val = _ at hz
    rw [hz]; exact (D.incoming.incl x).property)
  have out : D.incoming.map x ∈ range D.outgoing.map :=
    m.outgoing.subset ⟨_,⟨⟨z.property,hb.ge⟩,hf⟩,hz⟩
  obtain ⟨b,h⟩ := out
  exact disjoint_left.mp D.separate (mem_range_self x) ⟨b,Subtype.ext h⟩

lemma installed_incoming (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) (x : A.X) :
    I.j =ᶠ[𝓝 (D.incoming.map x)] (m.installedPushout I hη hs).old :=
  m.moved_germ I hη hs _ (m.incoming_outside hS x)

end JointTopology.Cancellation.SignedModel

namespace JointTopology.Cancellation.Seam
open HandleData Set Topology Corners
open private move slide low diff_move sum_move from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
variable (r : DRound.Rounding) (w : CancelData.Width) {η s : ℝ} (hη : 0 < η)

def region (s : ℝ) : Set Plane :=
  {v | v ∈ square s ∧ graph r w (v.1-v.2) ≤ v.1+v.2}

lemma angle_test (v : Plane) :
    (0 ≤ v.1 ∨ 0 ≤ v.2) ↔ peak (v.1-v.2) ≤ v.1+v.2 := by
  rw [peak,neg_le,le_abs]
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

lemma change_maps (hw : w.val < s) (ht : η < s) :
    MapsTo (change r w hη) (angle s) (region r w s) := by
  intro v hv
  have h := (forward r w hη ((angle_test v).mp hv.2)).1
  refine ⟨?_,h⟩
  by_cases he : change r w hη v = v
  · exact he.symm ▸ hv.1
  apply band_square w η hw ht
  apply (reverse r w hη h).2
  rw [Homeomorph.symm_apply_apply]
  exact Ne.symm he

lemma change_back (hw : w.val < s) (ht : η < s) :
    MapsTo (change r w hη).symm (region r w s) (angle s) := by
  intro v hv
  have h := (reverse r w hη (p := v) hv.2).1
  refine ⟨?_,(angle_test _).mpr h⟩
  by_cases he : (change r w hη).symm v = v
  · exact he.symm ▸ hv.1
  apply band_square w η hw ht
  apply (forward r w hη h).2
  rw [Homeomorph.apply_symm_apply]
  exact Ne.symm he

def squareChange (hw : w.val < s) (ht : η < s) : angle s ≃ₜ region r w s where
  toFun v := ⟨_,change_maps r w hη hw ht v.property⟩
  invFun v := ⟨_,change_back r w hη hw ht v.property⟩
  left_inv v := Subtype.ext ((change r w hη).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((change r w hη).apply_symm_apply v.val)
  continuous_toFun := ((change r w hη).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((change r w hη).symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma square_fixed (hw : w.val < s) (ht : η < s) {t : ℝ} (h₁ : w.val < t) (h₂ : η < t)
    (p : angle s) (hp : p.val ∉ square t) : (squareChange r w hη hw ht p).val = p.val := by
  by_contra hn
  exact hp (band_square w η h₁ h₂ ((forward r w hη ((angle_test _).mp p.property.2)).2 hn))

private lemma on_edge {a b c : ℝ} (h : a < c) : slide c a b a = b := by
  rw [low _ _ h.le,div_mul_cancel₀ _ (sub_pos.mpr h).ne',sub_sub_cancel]

lemma axes (hw : w.val < s) (ht : η < s) (p : angle s) :
    let t := p.val.1 - p.val.2
    let b := (squareChange r w hη hw ht p).val
    b.1 - b.2 = t ∧ (b.1 + b.2 = graph r w t ↔ p.val.1 + p.val.2 = -|t|) := by
  let f := change r w hη
  have hd : (f p).1 - (f p).2 = p.val.1 - p.val.2 :=
    diff_move (cap η) peak (graph r w) p.val
  have h (t) : peak t < cap η t := lt_add_of_pos_right _ hη
  refine ⟨hd,?_,?_⟩
  · intro he
    have e : (f.symm (f p)).1 + (f.symm (f p)).2 =
        slide (cap η ((f p).1-(f p).2)) (graph r w ((f p).1-(f p).2))
          (peak ((f p).1-(f p).2)) ((f p).1+(f p).2) :=
      sum_move (cap η) (graph r w) peak (f p)
    change (f p).1 + (f p).2 = graph r w (p.val.1-p.val.2) at he
    rw [f.symm_apply_apply,hd,he,on_edge ((graph_le r w _).trans_lt (h _))] at e
    exact e
  · intro he
    change p.val.1 + p.val.2 = peak (p.val.1 - p.val.2) at he
    change (move (cap η) peak (graph r w) p.val).1 +
      (move (cap η) peak (graph r w) p.val).2 = _
    rw [sum_move,he,on_edge (h _)]

end JointTopology.Cancellation.Seam

namespace JointTopology.Cancellation.Seam
open Set Topology
open scoped ContDiff

/-- Shrink the positive side of a symmetric interval without changing
the normals near the support of a sufficiently short slide. -/
lemma compress (r : DRound.Rounding) {s b : ℝ} (hb : 0 < b) (hs : b < s) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (∀ x ≤ b/4, f x = x) ∧ f s < b := by
  let a := b/4
  have ha : 0 < a := by unfold a; positivity
  let c := a/s
  have h : 0 < s := hb.trans hs
  have hc : 0 < c := div_pos ha h
  have hd : c < 1 := (div_lt_one h).mpr (by unfold a; linarith)
  obtain ⟨φ,_,_,_,cm,hm⟩ := r a ha
  let M := DRound.smoothMax φ
  let f := fun t => t - (1-c)*(M t (2*a) - 2*a)
  have cm' : ContDiff ℝ ∞ (fun t => M t (2*a)) :=
    cm.comp (contDiff_id.prodMk contDiff_const)
  have cf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have df (t : ℝ) : 0 < deriv f t := by
    have dm := (cm'.differentiable (by simp) t).hasDerivAt
    have d := (hasDerivAt_id' t).sub ((dm.sub_const (2*a)).const_mul (1-c))
    rw [show deriv f t = _ from d.deriv]
    have e : deriv (fun x => M x (2*a)) t ≤ 1 := by
      have h₀ := (hm t (2*a)).2.2.2.2
      unfold M
      linarith [h₀.1,h₀.2]
    exact sub_pos.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr hd.le) e).trans_lt
      (sub_lt_self _ hc))
  have mono := strictMono_of_deriv_pos df
  have fix (x : ℝ) (hx : x ≤ a) : f x = x := by
    have he : M x (2*a) = 2*a := ((hm x (2*a)).2.2.1
      (le_abs.mpr (.inr (by linarith)))).trans (max_eq_right (by linarith))
    simp [f,he]
  have tail (x : ℝ) (hx : 3*a ≤ x) : f x = c*x + (1-c)*(2*a) := by
    have he : M x (2*a) = x := ((hm x (2*a)).2.2.1
      (le_abs.mpr (.inl (by linarith)))).trans (max_eq_left (by linarith))
    unfold f
    rw [he]
    ring
  have onto : Function.Surjective f := by
    intro y
    let u := max (3*a) (y/c)
    have hu : 3*a ≤ u := le_max_left _ _
    have hy : y ≤ u*c := (div_le_iff₀ hc).mp (le_max_right _ _)
    have hl : min y a ≤ u := by linarith [min_le_right y a]
    apply intermediate_value_Icc hl cf.continuous.continuousOn
      (show y ∈ Icc (f (min y a)) (f u) from ?_) |>.imp
    · exact fun _ h => h.2
    rw [fix _ (min_le_right _ _),tail u hu]
    exact ⟨min_le_left _ _,by nlinarith⟩
  let F := (mono.orderIsoOfSurjective f onto).toHomeomorph
  refine ⟨F,mono,cf,F.contDiff_symm_deriv (f' := deriv f) (fun x => (df x).ne')
    (fun x => (cf.differentiable (by simp) x).hasDerivAt) cf,fix,?_⟩
  change f s < b
  rw [tail s (by unfold a; linarith),show c*s = a from div_mul_cancel₀ _ h.ne']
  have : b = 4*a := by unfold a; ring
  nlinarith

end JointTopology.Cancellation.Seam
namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData FramedFilling Set Topology Filter NormalRay
open CancelData (Point H Q Y B)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)
open scoped ContDiff
open SmoothChoice
variable [SmoothChoice p]

structure Window (m : SignedModel S p) [SmoothChoice p] where
  s : ℝ
  wide : p.w'.val < s
  η : ℝ
  pos : 0 < η
  short : η < p.w'.val
  fits : supportBox p η ⊆ m.rimPatch.V
  f : ℝ ≃ₜ ℝ
  mono : StrictMono f
  smooth : ContDiff ℝ ∞ f
  inverse : ContDiff ℝ ∞ f.symm
  fix : ∀ x ≤ η, f x = x
  space : ∀ v : NormalRay.Pair k q, ‖v.1‖ = 1 → ‖v.2.1‖ = 1 →
    v.2.2 ∈ square s → (v.1,v.2.1,f v.2.2.1,f v.2.2.2) ∈ m.rimPatch.V

lemma window : Nonempty (Window m) := by
  obtain ⟨b,hb,hb',hfit⟩ := m.room
  let T := ball (p := p)
  let U := outer (k := k) (q := q) p.δ ∩ normalPush T p.δ ⁻¹' m.mainChart.target
  have ho : IsOpen U :=
    (smooth_normalPush (narrow p) T p.δ).continuousOn.isOpen_inter_preimage
      (outer_open p.δ) m.mainChart.open_target
  have h0 : supportBox p b ⊆ U := fun _ h =>
    ⟨box_outer _ (hfit h).1,(hfit h).2⟩
  obtain ⟨ε,hε,h⟩ := (compact_box p b).exists_thickening_subset_open ho h0
  obtain ⟨s,hs,hu⟩ := exists_between (show p.w'.val < min (width p.δ) (p.w'.val+ε) by
    exact lt_min (by linarith [narrow₂ p,p.w'.property]) (by linarith))
  obtain ⟨hw,he⟩ := lt_min_iff.mp hu
  obtain ⟨f,hm,hf,hi,hfix,hl⟩ := Seam.compress p.r hb (hb'.trans hs)
  refine ⟨⟨s,hs,b/4,by positivity,by linarith,?_,f,hm,hf,hi,hfix,?_⟩⟩
  · rintro v ⟨hv,hz,a,b',c,d⟩
    exact hfit ⟨hv,hz,a,by linarith,c,by linarith⟩
  rintro v h₁ h₂ ⟨h₃,h₄⟩
  have bounds (x : ℝ) (hx : |x| < s) :
      |f x| < width p.δ ∧ max (f x) (-p.w'.val) ≤ b ∧
      |f x - max (f x) (-p.w'.val)| < ε := by
    obtain ⟨l,u⟩ := abs_lt.mp hx
    have lo := hm l
    rw [hfix _ (by linarith)] at lo
    have up := (hm u).trans hl
    refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,max_le up.le (by linarith),?_⟩
    rcases max_choice (f x) (-p.w'.val) with e|e
    · simpa [e] using hε
    · have hh := le_max_left (f x) (-p.w'.val)
      rw [e] at hh ⊢
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hx,lx,dx⟩ := bounds _ h₃
  obtain ⟨hy,ly,dy⟩ := bounds _ h₄
  refine ⟨⟨h₁,h₂,hx,hy⟩,?_⟩
  have ht : (v.1,v.2.1,f v.2.2.1,f v.2.2.2) ∈ Metric.thickening ε (supportBox p b) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(v.1,v.2.1,max (f v.2.2.1) (-p.w'.val),max (f v.2.2.2) (-p.w'.val)),
      ⟨h₁,h₂,le_max_right _ _,lx,le_max_right _ _,ly⟩,?_⟩
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
    exact ⟨hε,hε,dx,dy⟩
  exact (h ht).2

namespace Window
variable {m} (W : Window m)
def scale : Plane ≃ₜ Plane := W.f.prodCongr W.f
def coords (v : Rim (k+1) q × Plane) : NormalRay.Pair k q :=
  (v.1.1.val,v.1.2.val,W.scale v.2)
def put (v : Rim (k+1) q × Plane) := m.rimPatch.put (W.coords v)

lemma fits_coords (v : Rim (k+1) q × Plane) (hv : v.2 ∈ square W.s) :
    W.coords v ∈ m.rimPatch.V :=
  W.space (v.1.1.val,v.1.2.val,v.2) v.1.1.property v.1.2.property hv

lemma sign (x : ℝ) : 0 ≤ W.f x ↔ 0 ≤ x := by
  have ht := W.mono.le_iff_le (a := 0) (b := x)
  rwa [W.fix 0 W.pos.le] at ht

lemma scale_fixed (v : Plane) (h : v.1 ≤ W.η) (g : v.2 ≤ W.η) : W.scale v = v :=
  Prod.ext (W.fix _ h) (W.fix _ g)

omit [SmoothChoice p] in
lemma high_graph (v : Plane) (h : 0 < v.1 ∨ 0 < v.2) :
    Seam.graph p.r p.w' (v.1-v.2) < v.1 + v.2 := by
  apply (Seam.graph_le p.r p.w' _).trans_lt
  unfold Seam.peak
  rcases h with h|h
  · linarith [le_abs_self (v.1-v.2)]
  · linarith [neg_le_abs (v.1-v.2)]

lemma scale_graph (v : Plane) :
    (aboveGraph (Seam.graph p.r p.w') (W.scale v) ↔ aboveGraph (Seam.graph p.r p.w') v) ∧
    ((W.scale v).1 + (W.scale v).2 = Seam.graph p.r p.w' ((W.scale v).1-(W.scale v).2) ↔
      v.1 + v.2 = Seam.graph p.r p.w' (v.1-v.2)) := by
  by_cases h : v.1 ≤ W.η ∧ v.2 ≤ W.η
  · rw [W.scale_fixed v h.1 h.2]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have hp : 0 < v.1 ∨ 0 < v.2 := by
    by_contra! g
    exact h ⟨g.1.trans W.pos.le,g.2.trans W.pos.le⟩
  have hp' : 0 < (W.scale v).1 ∨ 0 < (W.scale v).2 := by
    have ht (x) (hx : 0 < x) : 0 < W.f x := (W.fix 0 W.pos.le) ▸ W.mono hx
    exact hp.imp (ht _) (ht _)
  have h₁ := high_graph (p := p) v hp
  have h₂ := high_graph (p := p) (W.scale v) hp'
  exact ⟨iff_of_true h₂.le h₁.le,iff_of_false h₂.ne' h₁.ne'⟩

lemma commutes (v : Plane) (hv : 0 ≤ v.1 ∨ 0 ≤ v.2) :
    Seam.change p.r p.w' W.pos (W.scale v) = W.scale (Seam.change p.r p.w' W.pos v) := by
  let F := Seam.change p.r p.w' W.pos
  have h := Seam.forward p.r p.w' W.pos ((Seam.angle_test v).mp hv)
  by_cases he : F v = v
  · change F (W.scale v) = W.scale (F v)
    rw [he]
    by_contra hn
    have hs : 0 ≤ (W.scale v).1 ∨ 0 ≤ (W.scale v).2 :=
      hv.imp (W.sign _).mpr (W.sign _).mpr
    have hb := (Seam.forward p.r p.w' W.pos ((Seam.angle_test _).mp hs)).2 hn
    have ht (x) (hx : W.f x ≤ W.η) : x ≤ W.η :=
      W.mono.le_iff_le.mp (hx.trans_eq (W.fix _ le_rfl).symm)
    rw [W.scale_fixed v (ht _ hb.2.1) (ht _ hb.2.2.2)] at hn
    exact hn he
  have hb := h.2 he
  have hc := (Seam.reverse p.r p.w' W.pos h.1).2 (by
    rw [Homeomorph.symm_apply_apply]; exact Ne.symm he)
  rw [W.scale_fixed v hb.2.1 hb.2.2.2,W.scale_fixed _ hc.2.1 hc.2.2.2]

lemma first_iff (v : Rim (k+1) q × Plane) (hv : v.2 ∈ square W.s) :
    W.put v ∈ m.D₁ ↔ 0 ≤ v.2.1 :=
  (m.first_normal (W.fits_coords v hv)).trans (W.sign _)

lemma second_iff (v : Rim (k+1) q × Plane) (hv : v.2 ∈ square W.s) :
    W.put v ∈ m.D₂ ↔ aboveGraph (Seam.graph p.r p.w') v.2 := by
  have h := W.fits_coords v hv
  unfold put
  rw [m.second_local (m.rimPatch.back h),m.rimPatch.right h]
  exact (W.scale_graph _).1

lemma block_iff (v : Rim (k+1) q × Plane) (hv : v.2 ∈ square W.s) :
    W.put v ∈ range m.block ↔ v.2.1 ≤ 0 ∧ 0 ≤ v.2.2 := by
  have h := W.fits_coords v hv
  have hu : W.put v ∈ m.rimPatch.U := m.rimPatch.back h
  rw [m.block_range _ hu.1,and_iff_right (show Y (m.readPoint (W.put v)) ≤ 3 from hu.2.1.le)]
  have ht := W.mono.le_iff_le (a := v.2.1) (b := 0)
  rw [W.fix _ W.pos.le] at ht
  change (m.rimPatch.read (m.rimPatch.put (W.coords v))).2.2.1 ≤ 0 ∧
    0 ≤ (m.rimPatch.read (m.rimPatch.put (W.coords v))).2.2.2 ↔ _
  rw [m.rimPatch.right h]
  exact and_congr ht (W.sign _)

lemma sharp_iff (v : Rim (k+1) q × Plane) (hv : v.2 ∈ square W.s) :
    W.put v ∈ m.sharp ↔ 0 ≤ v.2.1 ∨ 0 ≤ v.2.2 := by
  rw [sharp,mem_union,W.first_iff v hv,W.block_iff v hv]
  grind

lemma slide_put (v : Rim (k+1) q × Plane) (hv : v.2 ∈ square W.s)
    (ha : 0 ≤ v.2.1 ∨ 0 ≤ v.2.2) :
    (m.slide W.pos W.fits ⟨W.put v,(W.sharp_iff v hv).mpr ha⟩).val =
      W.put (v.1,Seam.change p.r p.w' W.pos v.2) := by
  have h := W.fits_coords v hv
  change m.rimPatch.applyOn (onNormals (Seam.change p.r p.w' W.pos)) (m.rimPatch.put (W.coords v)) = _
  rw [Seam.Patch.applyOn,ite_eq_left (m.rimPatch.back h),m.rimPatch.right h]
  exact congrArg m.rimPatch.put (Prod.ext rfl (Prod.ext rfl (W.commutes v.2 ha)))

end Window
end JointTopology.Cancellation.SignedModel
namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData FramedFilling Set Topology Filter NormalRay
open CancelData (Point H Q Y B)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)
variable [SmoothChoice p]
open scoped ContDiff
open SmoothManifolds ModelData SmoothChoice
section
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
lemma pullOpen {i : X → Y} {j : Y → Z} {T : Set Z} {g : X → T}
    (hi : IsEmbedding i) (hj : IsOpenEmbedding j)
    (he : ∀ x, (g x).val = j (i x)) (hr : ∀ y, j y ∈ T → y ∈ range i) :
    IsOpenEmbedding g := by
  have hg : Subtype.val ∘ g = j ∘ i := funext he
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (hg.symm ▸ hj.isEmbedding.comp hi),?_⟩
  rw [show range g = Subtype.val ⁻¹' range j from ?_]
  · exact hj.isOpen_range.preimage continuous_subtype_val
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(he x).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hr y (hy.symm ▸ z.property)
    exact ⟨x,Subtype.ext ((he x).trans hy)⟩

lemma plotComp {P : Plots X} {Q : Plots Y} {R : Plots Z}
    {i : X → Y} {j : Y → Z} (hi : openProduct P Q i) (hj : openProduct Q R j) :
    openProduct P R (j ∘ i) := by
  refine ⟨hj.1.comp hi.1,?_⟩
  intro z n s f x h
  exact (hi.2 _ n s f x h).trans (hj.2 _ n s (i ∘ f) x rfl)

omit [TopologicalSpace X] in
lemma ambientContinuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : X → F} {n} {s : Set (ModelData.Euclidean n)} {f : s → X} {x : s}
    (h : ambient i s f x) : ContinuousAt (i ∘ f) x := by
  obtain ⟨U,o,b,g,c,e⟩ := h
  exact ((c.continuousOn.continuousAt (o.mem_nhds b)).comp
    continuous_subtype_val.continuousAt).congr e

end

omit [SmoothChoice p] in
lemma main_test {n} {s : Set (ModelData.Euclidean n)} (f : s → m.Z) (x : s)
    (hf : ∀ y, f y ∈ (m.atlas.e m.i).source) :
    charts m.S₀ s f x ↔ ambient m.readPoint s f x := by
  refine (DGlue.testChart m.S₀ (m.atlas.valid m.i) s f x (hf x)).trans ?_
  constructor
  · rintro ⟨_,h⟩
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) m.atlas.decode.contDiff.contDiffOn
  intro h
  have ht : ambient (fun z => (m.atlas.e m.i z).val) s f x := by
    obtain ⟨U,o,b,g,c,e⟩ := Surgery.Radial.ambient_comp h isOpen_univ
      (mem_univ _) m.atlas.decode.symm.contDiff.contDiffOn
    exact ⟨U,o,b,g,c,e.trans (Eventually.of_forall fun y =>
      m.atlas.decode.symm_apply_apply (m.atlas.e m.i (f y)).val)⟩
  have hc : ContinuousAt (m.atlas.e m.i ∘ f) x :=
    IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr (ambientContinuous ht)
  exact ⟨(((m.atlas.e m.i).continuousAt_symm ((m.atlas.e m.i).map_source (hf x))).comp (f := m.atlas.e m.i ∘ f) hc).congr
    (Eventually.of_forall fun y => (m.atlas.e m.i).left_inv (hf y)),ht⟩

def spacePlots (T : Set m.Z) : Plots T :=
  fun s f t => charts m.S₀ s (Subtype.val ∘ f) t

def wholeBlock (v : Handle (k+1) q) : range m.block := ⟨_,mem_range_self v⟩

lemma wholeBlock_product :
    openProduct (handlePlots (k+1) q) (m.spacePlots (range m.block)) m.wholeBlock := by
  refine ⟨⟨IsEmbedding.subtypeVal.of_comp_iff.mp m.block_embedding.toIsEmbedding,?_⟩,?_⟩
  · rw [show range m.wholeBlock = univ by
          apply eq_univ_of_forall
          rintro ⟨_,v,rfl⟩
          exact ⟨v,rfl⟩]
    exact isOpen_univ
  intro z n s f x hx
  exact (m.block_tests _ n s f x hx).trans
    (m.main_test (m.block ∘ f) x (fun y => m.block_source _)).symm

def restore (z : range m.block) : Handle (k+1) q := z.property.choose
lemma block_restore (z : range m.block) : m.block (m.restore z) = z.val := z.property.choose_spec

lemma restore_product :
    openProduct (m.spacePlots (range m.block)) (handlePlots (k+1) q) m.restore := by
  have eq : m.wholeBlock ∘ m.restore = id := funext fun z => Subtype.ext (m.block_restore z)
  refine ⟨IsOpenEmbedding.of_comp _ m.wholeBlock_product.1 (by rw [eq]; exact .id),?_⟩
  intro z n s f x hx
  have h := m.wholeBlock_product.2 _ n s (m.restore ∘ f) x rfl
  rw [← Function.comp_assoc,eq,Function.id_comp] at h
  exact h.symm

omit [SmoothChoice p] in
lemma main_open {X : Type*} [TopologicalSpace X] {j : X → m.Z}
    (hs : ∀ x, j x ∈ m.mainChart.source) (ho : IsOpenEmbedding (m.readPoint ∘ j)) :
    IsOpenEmbedding j := by
  let f : X → m.mainChart.source := fun x => ⟨j x,hs x⟩
  have h : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f m.mainChart.isOpenEmbedding_restrict ho
  exact m.mainChart.open_source.isOpenEmbedding_subtypeVal.comp h

namespace Window
variable {m} (W : Window m)
def insert {T : Set Plane} (x : Rim (k+1) q × T) := (x.1,x.2.val)
def seam (T : Set Plane) := W.put ∘ insert (T := T)
def reparam {T : Set Plane} (hT : T ⊆ square W.s) (x : Rim (k+1) q × T) :
    Rim (k+1) q × square (width p.δ) := (x.1,⟨W.scale x.2.val,(W.fits_coords (insert x) (hT x.2.property)).1.2.2⟩)

lemma seam_read {T : Set Plane} (hT : T ⊆ square W.s) (x : Rim (k+1) q × T) :
    m.readPoint (W.seam T x) =
      NormalRay.patch (ball (p := p)) p.δ (square (width p.δ)) (W.reparam hT x) :=
  m.mainChart.right_inv (W.fits_coords (insert x) (hT x.2.property)).2

lemma seam_open : IsOpenEmbedding (W.seam (square W.s)) := by
  apply m.main_open (j := W.seam (square W.s)) (fun x => (m.rimPatch.back (W.fits_coords (insert x) x.2.property)).1)
  rw [show m.readPoint ∘ W.seam (square W.s) =
      NormalRay.patch (ball (p := p)) p.δ (square (width p.δ)) ∘ W.reparam Subset.rfl from
    funext (W.seam_read Subset.rfl)]
  apply (patch_open (narrow p) (ball (p := p)) p.δ).comp
  have op (s : ℝ) : IsOpen (square s) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  apply IsOpenEmbedding.of_comp _ (IsOpenEmbedding.id.prodMap
    (op (width p.δ)).isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap (W.scale.isOpenEmbedding.comp (op W.s).isOpenEmbedding_subtypeVal)

lemma reparam_tests {T : Set Plane} (hT : T ⊆ square W.s) (x : Rim (k+1) q × T) :
    matchesAt (seamPlots (k+1) q T) (seamPlots (k+1) q _) (W.reparam hT) x := by
  intro n s f y _
  let F (g : ℝ → ℝ) (z : NormalRay.Pair k q) := (z.1,z.2.1,g z.2.2.1,g z.2.2.2)
  have sm (g : ℝ → ℝ) (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (F g) := by unfold F; fun_prop
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp (i := normalCoords) (f := f)
      h isOpen_univ (mem_univ _) (sm _ W.smooth).contDiffOn
  intro h
  obtain ⟨U,o,b,l,c,e⟩ := Surgery.Radial.ambient_comp (i := normalCoords)
    (f := W.reparam hT ∘ f) h isOpen_univ (mem_univ _) (sm _ W.inverse).contDiffOn
  refine ⟨U,o,b,l,c,e.trans (Eventually.of_forall fun z => ?_)⟩
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (W.f.symm_apply_apply _) (W.f.symm_apply_apply _)))

def piece {T : Set Plane} {R : Set m.Z} (h : ∀ x, W.seam T x ∈ R) :
    Rim (k+1) q × T → R := fun x => ⟨_,h x⟩

lemma piece_product {T : Set Plane} {R : Set m.Z} (hT : T ⊆ square W.s)
    (h : ∀ x, W.seam T x ∈ R) (hr : ∀ x, W.seam (square W.s) x ∈ R → x.2.val ∈ T) :
    openProduct (seamPlots (k+1) q T) (m.spacePlots R) (W.piece h) := by
  constructor
  · have hi : IsEmbedding (inclusion hT) := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
    refine pullOpen (IsEmbedding.id.prodMap hi) W.seam_open (fun _ => rfl) ?_
    intro y hy
    exact ⟨(y.1,⟨y.2.val,hr y hy⟩),rfl⟩
  intro x n s f y he
  have hs (z) : W.seam T (f z) ∈ (m.atlas.e m.i).source :=
    (m.rimPatch.back (W.fits_coords (insert (f z)) (hT (f z).2.property))).1
  refine Iff.trans ?_ (m.main_test (W.seam T ∘ f) y hs).symm
  have e := (W.reparam_tests hT x n s f y he).trans
    (patch_tests (narrow p) (ball (p := p)) p.δ Subset.rfl _ n s (W.reparam hT ∘ f) y rfl)
  have eq : m.readPoint ∘ (W.seam T ∘ f) =
      id ∘ (NormalRay.patch (ball (p := p)) p.δ (square (width p.δ)) ∘ (W.reparam hT ∘ f)) :=
    funext fun z => W.seam_read hT (f z)
  unfold ambient
  rw [eq]
  exact e

variable {P : Closed.{u} d} {E : Cobordism A P} (I : Enlarged m E)

def region := Seam.region p.r p.w' W.s

lemma inFirst (x : Rim (k+1) q × leftHalf W.s) : W.seam _ x ∈ m.D₁ :=
  (W.first_iff (insert x) x.2.property.1).mpr x.2.property.2
lemma inBlock (x : Rim (k+1) q × quadrant W.s) : W.seam _ x ∈ range m.block :=
  (W.block_iff (insert x) x.2.property.1).mpr x.2.property.2
lemma inSecond (x : Rim (k+1) q × W.region) : W.seam _ x ∈ m.D₂ :=
  (W.second_iff (insert x) x.2.property.1).mpr x.2.property.2

def left := m.footChart ∘ W.piece W.inFirst
def right := m.restore ∘ W.piece W.inBlock
def chart := (m.D₂.domRestrict I.upper.put) ∘ W.piece W.inSecond

include I in
lemma leftProduct :
    openProduct (seamPlots (k+1) q _) (charts D.W.smooth) W.left :=
  plotComp (W.piece_product (fun _ h => h.1) W.inFirst
    (fun x h => ⟨x.2.property,(W.first_iff (insert x) x.2.property).mp h⟩)) I.firstProduct

lemma rightProduct :
    openProduct (seamPlots (k+1) q _) (handlePlots (k+1) q) W.right :=
  plotComp (W.piece_product (fun _ h => h.1) W.inBlock
    (fun x h => ⟨x.2.property,(W.block_iff (insert x) x.2.property).mp h⟩)) m.restore_product

lemma chartProduct :
    openProduct (seamPlots (k+1) q _) (charts E.W.smooth) (W.chart I) :=
  plotComp (W.piece_product (fun _ h => h.1) W.inSecond
    (fun x h => ⟨x.2.property,(W.second_iff (insert x) x.2.property).mp h⟩)) I.upperProduct

lemma seam_frontier (R : Set m.Z) (l : Plane → ℝ) (cl : Continuous l)
    (down : ∀ v : Plane, ∀ t : ℝ, 0 < t → l (v.1-t,v.2-t) < l v)
    (hr : ∀ x, W.seam (square W.s) x ∈ R ↔ 0 ≤ l x.2.val)
    (x : Rim (k+1) q × square W.s) (hx : W.seam _ x ∈ R) :
    W.seam _ x ∈ frontier R ↔ l x.2.val = 0 := by
  have hm := (hr x).mp hx
  rw [frontier,Set.mem_sdiff,and_iff_right (subset_closure hx),mem_interior_iff_mem_nhds,
    ← W.seam_open.map_nhds_eq,Filter.mem_map]
  constructor
  · intro hn
    apply le_antisymm _ hm
    by_contra! hp
    apply hn
    have c : Continuous (fun y : Rim (k+1) q × square W.s => l y.2.val) := by fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact (hr y).mpr hy.le
  intro he hn
  let g := fun t : ℝ => (x.2.val.1-t,x.2.val.2-t)
  have cg : Continuous g := by unfold g; fun_prop
  have g0 : g 0 = x.2.val := by simp [g]
  have op : IsOpen (square W.s) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  have ho : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ square W.s :=
    cg.continuousAt.eventually (op.eventually_mem (g0.symm ▸ x.2.property))
  classical
  let b : ℝ → square W.s := fun t => if h : g t ∈ square W.s then ⟨_,h⟩ else x.2
  have eq : ∀ᶠ t in 𝓝 (0:ℝ), g t = (b t).val := ho.mono fun t h => by simp [b,h]
  have hb : Tendsto b (𝓝 0) (𝓝 x.2) :=
    tendsto_subtype_rng.mpr (by rw [← g0]; exact (cg.tendsto 0).congr' eq)
  have hc : Tendsto (fun t => (x.1,b t)) (𝓝 0) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds hb
  obtain ⟨t,ht,ht',heq⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((show ∀ᶠ t in 𝓝 (0:ℝ), W.seam _ (x.1,b t) ∈ R from hc hn).and eq).filter_mono
      nhdsWithin_le_nhds)).exists
  have hp : 0 ≤ l (b t).val := (hr _).mp ht'
  rw [← heq] at hp
  exact (down x.2.val t ht).not_ge (he.trans_le hp)

lemma leftFace (x : Rim (k+1) q × leftHalf W.s) :
    W.left x ∈ boundary D.W.smooth ↔ x.2.val.1 = 0 :=
  (m.R₁.upperBoundary _ (W.inFirst x)).trans
    (W.seam_frontier m.D₁ Prod.fst continuous_fst (fun _ _ h => sub_lt_self _ h)
      (fun y => W.first_iff (insert y) y.2.property)
      (x.1,⟨x.2.val,x.2.property.1⟩) (W.inFirst x))

lemma graphFrontier (x : Rim (k+1) q × W.region) :
    W.seam _ x ∈ frontier m.D₂ ↔
      x.2.val.1+x.2.val.2 = Seam.graph p.r p.w' (x.2.val.1-x.2.val.2) := by
  let g := Seam.graph p.r p.w'
  let l := fun v : Plane => v.1+v.2-g (v.1-v.2)
  have c : Continuous g := (Seam.smooth_graph _ _).continuous
  have h : ∀ v : Plane, ∀ t : ℝ, 0 < t → l (v.1-t,v.2-t) < l v := by
    intro v t ht
    simp only [l,sub_sub_sub_cancel_right]
    linarith
  exact (W.seam_frontier m.D₂ l (by unfold l; fun_prop) h
    (fun y => (W.second_iff (insert y) y.2.property).trans sub_nonneg.symm)
    (x.1,⟨x.2.val,x.2.property.1⟩) (W.inSecond x)).trans sub_eq_zero

lemma right_block (x : Rim (k+1) q × quadrant W.s) : m.block (W.right x) = W.seam _ x :=
  m.block_restore _

lemma rightWall (x : Rim (k+1) q × quadrant W.s) :
    W.right x ∈ range HandleData.wall ↔ x.2.val.1 = 0 := by
  change (∃ w, HandleData.wall w = W.right x) ↔ _
  rw [← m.block_meet,W.right_block]
  exact (W.first_iff (insert x) x.2.property.1).trans
    ⟨fun h => le_antisymm x.2.property.2.1 h,fun h => h.ge⟩

lemma free_test (v : Handle (k+1) q) :
    v ∈ freeFace (k+1) q ↔ Q p.δ (m.readPoint (m.block v)) = 0 := by
  rw [m.read_block]
  change ‖v.2.val‖ = 1 ↔ p.δ.val^2 - ‖p.δ.val • v.2.val‖^2 = 0
  rw [norm_smul,Real.norm_of_nonneg p.δ.property.1.le,sub_eq_zero,mul_pow]
  constructor
  · intro h; rw [h,one_pow,mul_one]
  intro he
  have h : 1 = ‖v.2.val‖^2 := mul_left_cancel₀ (sq_pos_of_pos p.δ.property.1).ne'
    ((mul_one _).trans he)
  nlinarith [norm_nonneg v.2.val]

lemma rightFree (x : Rim (k+1) q × quadrant W.s) :
    W.right x ∈ freeFace (k+1) q ↔ x.2.val.2 = 0 := by
  rw [free_test (m := m),W.right_block]
  change (m.rimPatch.read (m.rimPatch.put (W.coords (insert x)))).2.2.2 = 0 ↔ _
  rw [m.rimPatch.right (W.fits_coords (insert x) x.2.property.1)]
  exact ⟨fun h => W.f.injective (h.trans (W.fix 0 W.pos.le).symm),
    fun h => (congrArg W.f h).trans (W.fix 0 W.pos.le)⟩

lemma center (x : Rim (k+1) q × quadrant W.s) (hx : x.2.val = (0,0)) :
    W.right x = HandleData.wall (rim x.1) := by
  apply m.block_inj
  rw [W.right_block]
  have hT : quadrant W.s ⊆ square W.s := fun _ h => h.1
  have h : (W.reparam hT x).2.val = (0,0) := by
    change W.scale x.2.val = _
    rw [hx]; exact W.scale_fixed _ W.pos.le W.pos.le
  apply m.read_inj (m.rimPatch.back (W.fits_coords (insert x) x.2.property.1)).1 (m.block_source _)
  change m.readPoint (W.seam _ x) = _
  rw [W.seam_read hT,m.read_block,patch_center (narrow p) _ _ _ h]
  rfl

def support := (p.w'.val + W.s)/2
lemma supported : p.w'.val < W.support := by unfold support; linarith [W.wide]
lemma small : W.support < W.s := by unfold support; linarith [W.wide]

def change := Seam.squareChange p.r p.w' W.pos W.wide (W.short.trans W.wide)
def pushed := m.installedPushout I W.pos W.fits

lemma oldChart (x : Rim (k+1) q × leftHalf W.s) :
    (W.pushed I).old (W.left x) =
      W.chart I (x.1,W.change ⟨x.2.val,x.2.property.1,Or.inl x.2.property.2⟩) := by
  refine (m.moved_on I (m.slide W.pos W.fits) (W.piece W.inFirst x)).trans ?_
  exact congrArg I.upper.put (W.slide_put (insert x) x.2.property.1 (.inl x.2.property.2))

lemma blockChart (x : Rim (k+1) q × quadrant W.s) :
    (W.pushed I).block (W.right x) =
      W.chart I (x.1,W.change ⟨x.2.val,x.2.property.1,Or.inr x.2.property.2.2⟩) := by
  have ha := Or.inr (a := 0 ≤ x.2.val.1) x.2.property.2.2
  have he : m.secondPart (W.right x) =
      ⟨W.put (insert x),(W.sharp_iff (insert x) x.2.property.1).mpr ha⟩ :=
    Subtype.ext (W.right_block x)
  exact (congrArg (m.rounded I (m.slide W.pos W.fits)) he).trans
    (congrArg I.upper.put (W.slide_put (insert x) x.2.property.1 ha))

def rounding : Rounding (W.pushed I) where
  radius := W.s
  support := W.support
  pos := p.w'.property.trans W.supported
  small := W.small
  graph := Seam.graph p.r p.w'
  smooth := Seam.smooth_graph _ _
  domain := W.region
  shape := rfl
  change := W.change
  fixed := Seam.square_fixed p.r p.w' W.pos W.wide (W.short.trans W.wide)
    W.supported (W.short.trans W.supported)
  chart := W.chart I
  product := W.chartProduct I
  left := W.left
  right := W.right
  leftProduct := W.leftProduct I
  rightProduct := W.rightProduct
  leftFace := W.leftFace
  rightWall := W.rightWall
  rightFree := W.rightFree
  center := W.center
  oldChart := W.oldChart I
  blockChart := W.blockChart I

end Window

variable {P : Closed.{u} d} {E : Cobordism A P} (I : Enlarged m E)
omit [SmoothChoice p] in
lemma upper_out (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) (z : m.Z) (hz : z ∈ m.D₂) :
    I.upper.put z ∈ range E.outgoing.map ↔ z ∈ frontier m.D₂ := by
  constructor
  · rintro ⟨x,hx⟩
    apply (I.boundary_test z hz).mp
    rw [← hx]
    exact (E.outgoing.incl x).property
  intro hf
  have hb := (I.boundary_test z hz).mpr hf
  have h : (⟨_,hb⟩ : boundary E.W.smooth) ∈ range E.incoming.incl ∪ range E.outgoing.incl :=
    E.cover.symm.subset (mem_univ _)
  rcases h with ⟨a,ha⟩|⟨a,ha⟩
  · have he : I.j (D.incoming.map a) = I.upper.put z :=
      (congrFun I.incoming a).trans (congrArg Subtype.val ha)
    have hm := I.meet z hz ⟨_,he⟩
    have eq := I.inj ((I.agree z hm).trans he.symm)
    exact (m.incoming_outside hS a ⟨⟨_,hm⟩,eq⟩).elim
  exact ⟨_,congrArg Subtype.val ha⟩

include I in
lemma framedFoot : framed D.W (D.outgoing.map ∘ N.a) := by
  let j : Wall (k+1) q → m.D₁ := fun w => ⟨_,(m.block_wall w).1⟩
  have he : D.outgoing.map ∘ N.a = m.footChart ∘ j :=
    funext fun w => (m.block_wall w).2.symm
  have hw : IsEmbedding (@HandleData.wall (k+1) q) := by
    have h : IsEmbedding (fun x : HandleData.Sphere (k+1) => (⟨x.val,x.property.le⟩ : Disk (k+1))) :=
      IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
    exact h.prodMap IsEmbedding.id
  have hj : IsEmbedding j :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (m.block_embedding.toIsEmbedding.comp hw)
  refine ⟨N.dim,?_,he.symm ▸ I.firstProduct.1.isEmbedding.comp hj,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (D.outgoing.incl (N.a z)).property
  rw [he]
  intro z n s f x hx
  exact ((m.block_tests _ n s (HandleData.wall ∘ f) x rfl).trans
    (m.main_test (m.block ∘ (HandleData.wall ∘ f)) x
      (fun _ => m.block_source _)).symm).trans (I.firstProduct.2 _ n s (j ∘ f) x rfl)

lemma blockMatches (v : Handle (k+1) q) :
    matchesAt (handlePlots (k+1) q) (charts E.W.smooth) (I.upper.put ∘ m.block) v := by
  let j := fun v => (⟨m.block v,m.in_second v⟩ : m.D₂)
  intro n s f x hx
  exact ((m.block_tests _ n s f x hx).trans
    (m.main_test (m.block ∘ f) x (fun _ => m.block_source _)).symm).trans
      (I.upperProduct.2 _ n s (j ∘ f) x rfl)

lemma matches_change {X : Type*} [TopologicalSpace X] {Q : Plots X}
    {i j : X → E.W.X} {x : X} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (he : i =ᶠ[𝓝 x] j) (h : matchesAt Q (charts E.W.smooth) i x) :
    matchesAt Q (charts E.W.smooth) j x := by
  intro n s f y hy
  rw [h n s f y hy]
  subst x
  constructor
  · intro t
    exact (DGlue.chartsCongr _ (he.comp_tendsto (hi.isInducing.continuousAt_iff.mpr t.1))).mp t
  intro t
  exact (DGlue.chartsCongr _ (he.comp_tendsto (hj.isInducing.continuousAt_iff.mpr t.1))).mpr t

end JointTopology.Cancellation.SignedModel
namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData FramedFilling Set Topology Filter NormalRay
open CancelData (Point H Q Y B)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)
variable [SmoothChoice p]
open SmoothChoice
namespace Window
variable {m} (W : Window m) {P : Closed.{u} d} {E : Cobordism A P} (I : Enlarged m E)

def K := m.rimPatch.put '' supportBox p W.η
lemma closedK : IsClosed W.K := by
  let := m.S₀.topologicalManifold.hausdorff
  exact ((compact_box p W.η).image_of_continuousOn (m.rimPatch.inv.mono W.fits)).isClosed

def send := m.rounded I (m.slide W.pos W.fits)

lemma unchanged (z : m.sharp) (hz : z.val ∉ W.K) :
    W.send I z = I.upper.put z.val :=
  congrArg I.upper.put ((m.slideForward W.pos W.fits).fixed z.property hz)

lemma outside {z : m.Z} (hz : z ∉ W.K) : z ∈ m.D₂ ↔ z ∈ m.sharp := by
  refine ⟨fun h => ?_,fun h => m.sharp_sub h⟩
  exact ((m.slideReverse W.pos W.fits).fixed h hz) ▸
    (m.slideReverse W.pos W.fits).mapsTo h

lemma in_K (z : m.sharp) (hz : z.val ∈ W.K) :
    ∃ x : Rim (k+1) q × angle W.s, W.seam _ x = z.val ∧ x.2.val ∈ square W.support := by
  obtain ⟨v,hv,he⟩ := hz
  have ht := Seam.band_square p.w' W.η W.supported (W.short.trans W.supported) hv.2.2
  have hu := Seam.band_square p.w' W.η W.wide (W.short.trans W.wide) hv.2.2
  let w : Rim (k+1) q := (⟨v.1,hv.1⟩,⟨v.2.1,hv.2.1⟩)
  have eq : W.put (w,v.2.2) = z.val := by
    change m.rimPatch.put (v.1,v.2.1,W.scale v.2.2) = _
    rw [W.scale_fixed _ hv.2.2.2.1 hv.2.2.2.2.2]
    exact he
  have ha := (W.sharp_iff (w,v.2.2) hu).mp (eq.symm ▸ z.property)
  exact ⟨(w,⟨_,hu,ha⟩),eq,ht⟩

lemma send_angle (z : m.sharp) (x : Rim (k+1) q × angle W.s) (he : W.seam _ x = z.val) :
    W.send I z = W.chart I (x.1,W.change x.2) := by
  have h : z = ⟨W.put (insert x),(W.sharp_iff (insert x) x.2.property.1).mpr x.2.property.2⟩ :=
    Subtype.ext he.symm
  exact (congrArg (W.send I) h).trans
    (congrArg I.upper.put (W.slide_put (insert x) x.2.property.1 x.2.property.2))

lemma zone (z : m.sharp) (hz : z.val ∈ W.K) : W.send I z ∈ (W.rounding I).zone := by
  obtain ⟨x,he,ht⟩ := W.in_K z hz
  refine ⟨(x.1,W.change x.2),?_,(W.send_angle I z x he).symm⟩
  change (W.change.symm (W.change x.2)).val ∈ square W.support
  rwa [Homeomorph.symm_apply_apply]

lemma old_on (z : m.D₁) : (W.pushed I).old (m.footChart z) = W.send I (m.firstPart z) :=
  m.moved_on I _ _

lemma old_fixed (z : m.D₁) (hz : z.val ∉ W.K) :
    (W.pushed I).old (m.footChart z) = I.upper.put z.val :=
  (W.old_on I z).trans (W.unchanged I _ hz)

lemma original (x : D.W.X) (h : (W.pushed I).old x ∉ (W.rounding I).zone) :
    matchesAt (charts D.W.smooth) (charts E.W.smooth) (W.pushed I).old x := by
  apply matches_change I.embedding (W.pushed I).oldEmb _ (I.matches_j x)
  by_cases hx : x ∈ range m.footChart
  · obtain ⟨z,rfl⟩ := hx
    have hz : z.val ∉ W.K := fun hk => h ((W.old_on I z).symm ▸ W.zone I (m.firstPart z) hk)
    have ho : IsOpenEmbedding m.footChart := I.firstProduct.1
    rw [← ho.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (W.closedK.isOpen_compl.eventually_mem hz)] with y hy
    exact (I.agree _ y.property).trans (W.old_fixed I y hy).symm
  exact m.moved_germ I W.pos W.fits _ hx

lemma added (v : Handle (k+1) q) (h : (W.pushed I).block v ∉ (W.rounding I).zone) :
    matchesAt (handlePlots (k+1) q) (charts E.W.smooth) (W.pushed I).block v := by
  have ho : IsEmbedding (fun u => (⟨m.block u,m.in_second u⟩ : m.D₂)) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp m.block_embedding.toIsEmbedding
  apply matches_change (I.upperProduct.1.isEmbedding.comp ho)
    (W.pushed I).blockEmb _ (m.blockMatches I v)
  have hv : m.block v ∉ W.K := fun hk => h (W.zone I (m.secondPart v) hk)
  filter_upwards [m.block_cont.continuousAt.eventually
    (W.closedK.isOpen_compl.eventually_mem hv)] with y hy
  exact (W.unchanged I (m.secondPart y) hy).symm

lemma sharp_frontier (x : Rim (k+1) q × angle W.s) :
    W.seam _ x ∈ frontier m.sharp ↔ x.2.val.1+x.2.val.2 = -|x.2.val.1-x.2.val.2| := by
  let l := fun v : Plane => v.1+v.2-Seam.peak (v.1-v.2)
  have h : ∀ v : Plane, ∀ t : ℝ, 0 < t → l (v.1-t,v.2-t) < l v := by
    intro v t ht
    simp only [l,sub_sub_sub_cancel_right]
    linarith
  exact (W.seam_frontier m.sharp l (by unfold l Seam.peak; fun_prop) h
    (fun y => (W.sharp_iff (insert y) y.2.property).trans
      ((Seam.angle_test y.2.val).trans sub_nonneg.symm))
    (x.1,⟨x.2.val,x.2.property.1⟩)
    ((W.sharp_iff (insert x) x.2.property.1).mpr x.2.property.2)).trans sub_eq_zero

variable (hS : S.glue.old ∘ C.incoming.map = D.incoming.map)
include hS in
lemma graph (x : Rim (k+1) q × W.region) :
    W.chart I x ∈ range E.outgoing.map ↔
      x.2.val.1+x.2.val.2 = Seam.graph p.r p.w' (x.2.val.1-x.2.val.2) :=
  (m.upper_out I hS _ (W.inSecond x)).trans (W.graphFrontier x)

omit [SmoothChoice p] in
lemma frontier_same {R T : Set m.Z} {z : m.Z} (hz : z ∈ R) (ht : z ∈ T)
    (h : ∀ᶠ y in 𝓝 z, y ∈ R ↔ y ∈ T) :
    z ∈ frontier R ↔ z ∈ frontier T := by
  simp only [frontier,Set.mem_sdiff,subset_closure hz,subset_closure ht,true_and,
    mem_interior_iff_mem_nhds]
  exact not_congr ⟨fun hn => h.mp (by filter_upwards [hn] with y hy e using e.mp hy),
    fun hn => h.mp (by filter_upwards [hn] with y hy e using e.mpr hy)⟩

include hS in
lemma sent_boundary (z : m.sharp) :
    W.send I z ∈ range E.outgoing.map ↔ z.val ∈ frontier m.sharp := by
  by_cases hk : z.val ∈ W.K
  · obtain ⟨x,he,_⟩ := W.in_K z hk
    rw [W.send_angle I z x he,W.graph I hS,← he,W.sharp_frontier]
    have h := Seam.axes p.r p.w' W.pos W.wide (W.short.trans W.wide) x.2
    change (W.change x.2).val.1+(W.change x.2).val.2 =
      Seam.graph p.r p.w' ((W.change x.2).val.1-(W.change x.2).val.2) ↔ _
    rw [show (W.change x.2).val.1-(W.change x.2).val.2 = _ from h.1]
    exact h.2
  rw [W.unchanged I _ hk,m.upper_out I hS _ (m.sharp_sub z.property)]
  apply frontier_same (m.sharp_sub z.property) z.property
  filter_upwards [W.closedK.isOpen_compl.mem_nhds hk] with y hy using W.outside hy

lemma rim_point (w : Rim (k+1) q) :
    m.block (HandleData.wall (rim w)) ∈ W.K ∧ m.block (HandleData.wall (rim w)) ∈ frontier m.sharp := by
  have hp := p.w'.property.trans W.wide
  have h0 : (0,0) ∈ square W.s := by simpa [square] using hp
  let x : Rim (k+1) q × quadrant W.s := (w,⟨(0,0),h0,le_rfl,le_rfl⟩)
  have he : m.block (HandleData.wall (rim w)) = W.seam _ x :=
    (congrArg m.block (W.center x rfl).symm).trans (W.right_block x)
  rw [he]
  constructor
  · refine ⟨(w.1.val,w.2.val,0,0),⟨w.1.property,w.2.property,?_,W.pos.le,?_,W.pos.le⟩,?_⟩
    · exact neg_nonpos.mpr p.w'.property.le
    · exact neg_nonpos.mpr p.w'.property.le
    · change _ = m.rimPatch.put (w.1.val,w.2.val,W.scale (0,0))
      rw [W.scale_fixed _ W.pos.le W.pos.le]
  apply (W.sharp_frontier (w,⟨(0,0),h0,.inl le_rfl⟩)).mpr
  simp

include W in
lemma block_frontier (v : Handle (k+1) q) :
    m.block v ∈ frontier m.sharp ↔ v ∈ freeFace (k+1) q := by
  have hs := m.block_source v
  have hm := (m.block_range _ hs).mp (mem_range_self v)
  have hy : Y (m.readPoint (m.block v)) < 3 := by
    rw [m.read_block]
    exact ((Radial.basic k q p.r p.w (by linarith [narrow p]) _
      (label_lt (p := p) v.2)).2.2 _ (point_mem v)).1
  constructor
  · intro hf
    rw [free_test (m := m)]
    apply le_antisymm _ hm.2.2
    by_contra! hp
    apply hf.2
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt m.readPoint (m.block v) := m.mainChart.continuousAt hs
    have cy : Continuous (@Y k q _ _) := by unfold Y; fun_prop
    filter_upwards [(m.atlas.e m.i).open_source.mem_nhds hs,
      (cy.continuousAt.comp hc).eventually (gt_mem_nhds hy),
      ((smoothQ p.δ).continuous.continuousAt.comp hc).eventually (lt_mem_nhds hp)] with z hz h₁ h₂
    rcases le_total 0 (H p.r p.w (m.readPoint z)) with h|h
    · exact Or.inl ((m.first _ hz).mpr h)
    exact Or.inr ((m.block_range _ hz).mpr ⟨h₁.le,h,h₂.le⟩)
  intro hv
  by_cases h : m.block v ∈ m.D₁
  · obtain ⟨w,rfl⟩ := (m.block_meet v).mp h
    exact (W.rim_point (w.1,⟨w.2.val,hv⟩)).2
  refine ⟨subset_closure (Or.inr (mem_range_self v)),?_⟩
  intro hi
  have hn : H p.r p.w (m.readPoint (m.block v)) < 0 :=
    lt_of_not_ge fun he => h ((m.first _ hs).mpr he)
  let y := m.readPoint (m.block v)
  have hyq : p.δ.val^2 - ‖y.2.2‖^2 = 0 := (free_test (m := m) v).mp hv
  have hyz : ‖y.2.2‖ = p.δ.val := by nlinarith [norm_nonneg y.2.2,p.δ.property.1]
  let g := fun t : ℝ => (y.1,y.2.1,(1+t) • y.2.2)
  have cg : Continuous g := by unfold g; fun_prop
  have he : g 0 = y := by simp [g]
  have tg : Tendsto g (𝓝[>] 0) (𝓝 y) := he ▸ (cg.tendsto 0).mono_left nhdsWithin_le_nhds
  have ho := m.mainChart.isOpen_image_source_inter (isOpen_interior (s := m.sharp))
  have hx : y ∈ m.mainChart '' (m.mainChart.source ∩ interior m.sharp) := ⟨_,⟨hs,hi⟩,rfl⟩
  have hn' : ∀ᶠ t in 𝓝[>] 0, H p.r p.w (g t) < 0 :=
    (((smoothH (r := p.r) (e := p.w)).continuous.tendsto y).comp tg).eventually (gt_mem_nhds hn)
  have hmem : ∀ᶠ t in 𝓝[>] 0, g t ∈ m.mainChart '' (m.mainChart.source ∩ interior m.sharp) :=
    tg.eventually (ho.eventually_mem hx)
  obtain ⟨t,ht,hn'',z,⟨hz,hz'⟩,eq⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (hn'.and hmem)).exists
  change m.readPoint z = g t at eq
  rcases interior_subset hz' with h₁ | h₂
  · exact hn''.not_ge (eq ▸ (show 0 ≤ H p.r p.w (m.readPoint z) from (m.first _ hz).mp h₁))
  have hq := ((m.block_range z hz).mp h₂).2.2
  rw [eq] at hq
  change 0 ≤ p.δ.val^2 - ‖(1+t) • y.2.2‖^2 at hq
  rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+t),hyz] at hq
  have hp : p.δ.val < (1+t)*p.δ.val := by nlinarith [p.δ.property.1]
  nlinarith [p.δ.property.1]

include hS in
lemma block_out (v : Handle (k+1) q) :
    (W.pushed I).block v ∈ range E.outgoing.map ↔ v ∈ freeFace (k+1) q :=
  (W.sent_boundary I hS (m.secondPart v)).trans (W.block_frontier v)

include hS in
lemma old_out (x : D.W.X) (hx : x ∉ range (D.outgoing.map ∘ N.a)) :
    (W.pushed I).old x ∈ range E.outgoing.map ↔ x ∈ range D.outgoing.map := by
  by_cases hm : x ∈ range m.footChart
  · obtain ⟨z,rfl⟩ := hm
    have hz : z.val ∉ range m.block := by
      rintro ⟨v,hv⟩
      obtain ⟨w,h,_⟩ := (m.sharp_meet (m.footChart z) v).mp ⟨_,z.property,rfl,hv.symm⟩
      exact hx ⟨w,h⟩
    have eq : z.val ∈ frontier m.sharp ↔ z.val ∈ frontier m.D₁ := by
      apply frontier_same (.inl z.property) z.property
      filter_upwards [m.block_embedding.isClosed_range.isOpen_compl.mem_nhds hz] with y hy
      exact or_iff_left hy
    rw [W.old_on I,W.sent_boundary I hS]
    refine eq.trans ?_
    rw [← m.R₁.upperBoundary _ z.property]
    constructor
    · intro hb
      have h : (⟨_,hb⟩ : boundary D.W.smooth) ∈ range D.incoming.incl ∪ range D.outgoing.incl :=
        D.cover.symm.subset (mem_univ _)
      rcases h with ⟨a,ha⟩ | ⟨b,hb⟩
      · exact (m.incoming_outside hS a ⟨z,congrArg Subtype.val ha.symm⟩).elim
      exact ⟨b,congrArg Subtype.val hb⟩
    · rintro ⟨b,hb⟩
      change m.footChart z ∈ _
      rw [← hb]
      exact (D.outgoing.incl b).property
  have hn : x ∉ range D.outgoing.map := by
    intro ht
    obtain ⟨z,⟨⟨hz,_⟩,_⟩,he⟩ := m.outgoing.symm.subset ht
    exact hm ⟨⟨_,hz⟩,he⟩
  refine iff_of_false ?_ hn
  rw [show (W.pushed I).old x = I.j x from m.moved_off I _ hm]
  rintro ⟨b,hb⟩
  have hd := I.reflect x hn (by rw [← hb]; exact (E.outgoing.incl b).property)
  have h : (⟨_,hd⟩ : boundary D.W.smooth) ∈ range D.incoming.incl ∪ range D.outgoing.incl :=
    D.cover.symm.subset (mem_univ _)
  rcases h with ⟨a,ha⟩ | ⟨c,hc⟩
  · have eq : E.incoming.map a = E.outgoing.map b :=
      (congrFun I.incoming a).symm.trans ((congrArg I.j (congrArg Subtype.val ha)).trans hb.symm)
    exact disjoint_left.mp E.separate (mem_range_self a) ⟨b,Subtype.ext eq.symm⟩
  exact hn ⟨c,congrArg Subtype.val hc⟩

include hS in
lemma cover :
    range E.outgoing.map =
    range (fun x : complement N => (W.pushed I).old (D.outgoing.map x.val)) ∪
    range (fun y : Wall q (k+1) => (W.pushed I).block (free y)) := by
  have eq (z) : (W.pushed I).old (D.outgoing.map (N.a z)) =
      (W.pushed I).block (HandleData.wall z) :=
    ((W.pushed I).meet _ _).mpr ⟨z,rfl,rfl⟩
  have add (v) (hv : (W.pushed I).block v ∈ range E.outgoing.map) :
      (W.pushed I).block v ∈ range (fun y : Wall q (k+1) => (W.pushed I).block (free y)) :=
    ⟨(⟨v.2.val,(W.block_out I hS v).mp hv⟩,v.1),rfl⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x|v,rfl⟩ := (W.pushed I).quotientMap.surjective y
    · change (W.pushed I).old x ∈ _ at hy ⊢
      by_cases hx : x ∈ range (D.outgoing.map ∘ N.a)
      · obtain ⟨z,rfl⟩ := hx
        rw [Function.comp_apply,eq] at hy ⊢
        exact .inr (add _ hy)
      obtain ⟨u,hu⟩ := (W.old_out I hS x hx).mp hy
      refine .inl ⟨⟨u,?_⟩,congrArg (W.pushed I).old hu⟩
      rintro ⟨z,_,rfl⟩
      exact hx ⟨z,hu⟩
    exact .inr (add _ hy)
  rintro (⟨x,rfl⟩|⟨v,rfl⟩)
  · by_cases hx : D.outgoing.map x.val ∈ range (D.outgoing.map ∘ N.a)
    · obtain ⟨z,hz⟩ := hx
      have he : N.a z = x.val := D.outgoing.embedding.2.1 (Subtype.ext hz)
      have h : ‖z.2.val‖ = 1 := le_antisymm z.2.property
        (le_of_not_gt fun ht => x.property ⟨z,ht,he⟩)
      change (W.pushed I).old (D.outgoing.map x.val) ∈ _
      rw [← he,eq]
      exact (W.block_out I hS _).mpr h
    exact (W.old_out I hS _ hx).mpr (mem_range_self _)
  exact (W.block_out I hS _).mpr v.1.property

end Window
end JointTopology.Cancellation.SignedModel
namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData FramedFilling Set Topology Filter NormalRay
open CancelData (Point H Q Y B)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)
variable [SmoothChoice p]
open SmoothChoice
namespace Window
variable {m} (W : Window m) {P : Closed.{u} d} {E : Cobordism A P} (I : Enlarged m E)
open scoped ContDiff

def radial (p : Prepared S.endMap N) [SmoothChoice p] (y : Wall (k+1) q × ℝ) :=
  push (ball (p := p)) (y.1.1.val,label p y.1.2,y.2)

def lift (y : Wall (k+1) q × ℝ) := m.mainChart.symm (radial p y)

lemma radial_zero (v : Wall (k+1) q) :
    radial p (v,0) = m.readPoint (m.block (HandleData.wall v)) := by
  rw [m.read_block]
  exact push_zero _ (narrow p) (ball (p := p)) (label_lt (p := p) v.2) v.1.property

lemma lift_zero (v : Wall (k+1) q) : lift (m := m) (v,0) = m.block (HandleData.wall v) := by
  unfold lift
  rw [radial_zero (m := m)]
  exact m.mainChart.left_inv (m.block_source _)

structure Strip (W : Window m) where
  U : Set (Wall (k+1) q)
  r : ℝ
  opened : IsOpen U
  pos : 0 < r
  inner : U ⊆ {v | ‖v.2.val‖ < 1}
  small : r ≤ 1/8
  target : ∀ v ∈ U, ∀ t : ℝ, |t| < r → radial p (v,t) ∈ m.mainChart.target
  away : ∀ v ∈ U, ∀ t : ℝ, |t| < r → lift (m := m) (v,t) ∉ W.K

lemma strip_exists (v : Wall (k+1) q) (hv : m.block (HandleData.wall v) ∉ W.K) :
    ∃ B : Strip W, v ∈ B.U := by
  have hi : ‖v.2.val‖ < 1 := v.2.property.lt_of_ne fun h =>
    hv (W.rim_point (v.1,⟨v.2.val,h⟩)).1
  have hc : ContinuousAt (radial p) (v,0) := by
    let l := fun y : Wall (k+1) q × ℝ => (y.1.1.val,label p y.1.2,y.2)
    have cl : Continuous l := by unfold l label; fun_prop
    have he : l (v,0) ∈ expanded k q := box_sub ⟨v.1.property,label_lt _,by norm_num [l]⟩
    exact ((smooth_push (narrow p) (ball (p := p))).continuousOn.continuousAt
      (expanded_open.mem_nhds he)).comp (f := l) cl.continuousAt
  have ht : radial p (v,0) ∈ m.mainChart.target := by
    rw [radial_zero (m := m)]
    exact m.mainChart.map_source (m.block_source _)
  have ho : IsOpen {x : Wall (k+1) q | ‖x.2.val‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hs := m.mainChart.isOpen_inter_preimage_symm W.closedK.isOpen_compl
  have hu : radial p (v,0) ∈ m.mainChart.target ∩ m.mainChart.symm ⁻¹' W.Kᶜ :=
    ⟨ht,show lift (m := m) (v,0) ∉ W.K from by rwa [lift_zero]⟩
  obtain ⟨U,V,o,hv',o',hz,h⟩ := mem_nhds_prod_iff'.mp (hc (hs.mem_nhds hu))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (o'.mem_nhds hz)
  have aux (w : Wall (k+1) q) (hw : w ∈ U) (t : ℝ) (ht : |t| < min ε (1/8)) :
      radial p (w,t) ∈ m.mainChart.target ∩ m.mainChart.symm ⁻¹' W.Kᶜ :=
    h (show (w,t) ∈ U ×ˢ V from ⟨hw,hsub (by simpa [Metric.mem_ball] using (lt_min_iff.mp ht).1)⟩)
  exact ⟨⟨U ∩ _,min ε (1/8),o.inter ho,lt_min hε (by norm_num),inter_subset_right,
    min_le_right _ _,fun w hw t ht => (aux w hw.1 t ht).1,
    fun w hw t ht => (aux w hw.1 t ht).2⟩,hv',hi⟩

namespace Strip
variable {W} (B : Strip W)

def embedWall (x : B.U) := (x.val.1,x.val.2.val)

lemma embedWall_open : IsOpenEmbedding B.embedWall := by
  let j : Wall (k+1) q → HandleData.Sphere (k+1) × V q := Prod.map id Subtype.val
  have hj : IsEmbedding j := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  obtain ⟨U,ho,he⟩ := hj.isInducing.isOpen_iff.mp B.opened
  refine ⟨hj.comp IsEmbedding.subtypeVal,?_⟩
  rw [show range B.embedWall = U ∩ {x | ‖x.2‖ < 1} from ?_]
  · exact ho.inter (isOpen_lt continuous_snd.norm continuous_const)
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨show x.val ∈ j ⁻¹' U from he.symm ▸ x.property,B.inner x.property⟩
  rintro ⟨hy,h⟩
  let w : Wall (k+1) q := (y.1,⟨y.2,h.le⟩)
  exact ⟨⟨w,he ▸ (show w ∈ j ⁻¹' U from hy)⟩,rfl⟩

def slot (x : Band B.U B.r) : box k q :=
  ⟨(x.1.val.1.val,label p x.1.val.2,x.2.val),x.1.val.1.property,label_lt _,
    (abs_lt.mpr x.2.property).trans_le B.small⟩

lemma slot_open : IsOpenEmbedding B.slot := by
  let j := fun y : box k q =>
    (((⟨y.val.1,y.property.1⟩ : HandleData.Sphere (k+1)),p.δ.val⁻¹ • y.val.2.1),y.val.2.2)
  have cj : Continuous j := by unfold j; fun_prop
  have ij : Function.Injective j := by
    intro x y h
    have e := congrArg (fun w => w.1.2) h
    have ht := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (congrArg (fun w => w.1.1.val) h)
      (Prod.ext (smul_right_injective (V q) (inv_ne_zero p.δ.property.1.ne') e)
        ht))
  have ho : IsOpenEmbedding (j ∘ B.slot) := by
    have eq : j ∘ B.slot = Prod.map B.embedWall (Subtype.val (p := fun x => x ∈ Ioo (-B.r) B.r)) := by
      funext x
      exact Prod.ext (Prod.ext rfl (inv_smul_smul₀ p.δ.property.1.ne' _)) rfl
    rw [eq]
    exact B.embedWall_open.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  refine ⟨IsEmbedding.of_comp (by unfold slot label; fun_prop) cj ho.isEmbedding,?_⟩
  rw [show range B.slot = j ⁻¹' range (j ∘ B.slot) from ?_]
  · exact ho.isOpen_range.preimage cj
  ext z
  exact ⟨by rintro ⟨v,rfl⟩; exact ⟨v,rfl⟩,by rintro ⟨v,h⟩; exact ⟨v,ij h⟩⟩

def full (x : Band B.U B.r) := lift (m := m) (x.1.val,x.2.val)
lemma full_source (x : Band B.U B.r) : B.full x ∈ m.mainChart.source :=
  m.mainChart.map_target (B.target _ x.1.property _ (abs_lt.mpr x.2.property))
lemma full_read (x : Band B.U B.r) : m.readPoint (B.full x) = push (ball (p := p)) (B.slot x).val :=
  m.mainChart.right_inv (B.target _ x.1.property _ (abs_lt.mpr x.2.property))

lemma full_open : IsOpenEmbedding B.full := by
  apply m.main_open B.full_source
  let e := collar (ball (p := p)) (narrow p)
  rw [show m.readPoint ∘ B.full = Subtype.val ∘ (e ∘ B.slot) from funext B.full_read]
  exact tube_open.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp B.slot_open)

lemma pull_full (x : Band B.U B.r) :
    pull (ball (p := p)) (m.readPoint (B.full x)) = (B.slot x).val := by
  rw [B.full_read]
  exact (push_spec (narrow p) _ (B.slot x).property).2

lemma full_first (x : Band B.U B.r) : B.full x ∈ m.D₁ ↔ 0 ≤ x.2.val := by
  rw [m.first _ (B.full_source x)]
  change 0 ≤ (pull (ball (p := p)) (m.readPoint (B.full x))).2.2 ↔ _
  rw [B.pull_full]
  rfl

lemma full_block (x : Band B.U B.r) : B.full x ∈ range m.block ↔ x.2.val ≤ 0 := by
  rw [m.block_range _ (B.full_source x)]
  have ht : H p.r p.w (m.readPoint (B.full x)) = x.2.val :=
    congrArg (fun w => w.2.2) (B.pull_full x)
  have hy : Y (m.readPoint (B.full x)) < 3 := by
    rw [B.full_read]
    exact (push_spec (narrow p) _ (B.slot x).property).1.2.1
  have hq : 0 ≤ Q p.δ (m.readPoint (B.full x)) := by
    rw [B.full_read]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (label_le (p := p) x.1.val.2) 2)
  rw [ht,and_iff_right hy.le,and_iff_left hq]

lemma full_sharp (x : Band B.U B.r) : B.full x ∈ m.sharp :=
  (le_total 0 x.2.val).imp (B.full_first x).mpr (B.full_block x).mpr

lemma full_away (x : Band B.U B.r) : B.full x ∉ W.K :=
  B.away _ x.1.property _ (abs_lt.mpr x.2.property)

lemma full_test (x : Band B.U B.r) :
    matchesAt (bandPlots _ _) (charts m.S₀) B.full x := by
  intro n s f y _
  refine Iff.trans ?_ (m.main_test (B.full ∘ f) y (fun _ => B.full_source _)).symm
  let scale (c : ℝ) (v : Coordinates k q) := (v.1,c • v.2.1,v.2.2)
  have smooth (c) : ContDiff ℝ ∞ (scale c) := by unfold scale; fun_prop
  constructor
  · intro h
    have ht : ambient (Subtype.val ∘ B.slot) s f y :=
      Surgery.Radial.ambient_comp (i := fun x : Band B.U B.r =>
        (x.1.val.1.val,x.1.val.2.val,x.2.val)) (f := f) h isOpen_univ
        (mem_univ _) (smooth p.δ.val).contDiffOn
    obtain ⟨U,o,b,g,c,e⟩ := Surgery.Radial.ambient_comp ht expanded_open
      (box_sub (B.slot (f y)).property) (smooth_push (narrow p) (ball (p := p)))
    exact ⟨U,o,b,g,c,e.trans (Eventually.of_forall fun z => (B.full_read _).symm)⟩
  intro h
  have hy : m.readPoint (B.full (f y)) ∈ tube p.r p.w := by
    rw [B.full_read]
    exact (push_spec (narrow p) _ (B.slot _).property).1
  have ht := Surgery.Radial.ambient_comp h tube_open hy (smooth_pull (narrow p) (ball (p := p)))
  obtain ⟨U,o,b,g,c,e⟩ := Surgery.Radial.ambient_comp ht isOpen_univ
    (mem_univ _) (smooth p.δ.val⁻¹).contDiffOn
  refine ⟨U,o,b,g,c,e.trans (Eventually.of_forall fun z => ?_)⟩
  change scale _ (pull _ (m.readPoint (B.full (f z)))) = _
  rw [B.pull_full]
  exact Prod.ext rfl (Prod.ext (inv_smul_smul₀ p.δ.property.1.ne' _) rfl)

abbrev Side := B.U × Ico (0:ℝ) B.r
def plus (x : B.Side) : Band B.U B.r := (x.1,⟨x.2.val,by
  exact ⟨(neg_neg_of_pos B.pos).trans_le x.2.property.1,x.2.property.2⟩⟩)
def minus (x : B.Side) : Band B.U B.r := (x.1,⟨-x.2.val,neg_lt_neg x.2.property.2,
  (neg_nonpos.mpr x.2.property.1).trans_lt B.pos⟩)

def sidePlots : Plots B.Side :=
  ambient (fun x => (x.1.val.1.val,x.1.val.2.val,x.2.val))

lemma minus_test (z : B.Side) : matchesAt B.sidePlots (bandPlots _ _) B.minus z := by
  intro n s f y _
  let flip := fun v : Coordinates k q => (v.1,v.2.1,-v.2.2)
  have sm : ContDiff ℝ ∞ flip := by unfold flip; fun_prop
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp (i := fun x : B.Side =>
      (x.1.val.1.val,x.1.val.2.val,x.2.val)) (f := f) h isOpen_univ (mem_univ _) sm.contDiffOn
  intro h
  obtain ⟨U,o,b,g,c,e⟩ := Surgery.Radial.ambient_comp (i := fun x : Band B.U B.r =>
    (x.1.val.1.val,x.1.val.2.val,x.2.val)) (f := B.minus ∘ f) h isOpen_univ
    (mem_univ _) sm.contDiffOn
  exact ⟨U,o,b,g,c,e.trans (Eventually.of_forall fun z =>
    Prod.ext rfl (Prod.ext rfl (neg_neg _)))⟩

def first (x : B.Side) : m.D₁ := ⟨_,(B.full_first (B.plus x)).mpr x.2.property.1⟩
def second (x : B.Side) : range m.block :=
  ⟨_,(B.full_block (B.minus x)).mpr (neg_nonpos.mpr x.2.property.1)⟩
def both (x : Band B.U B.r) : m.D₂ := ⟨_,m.sharp_sub (B.full_sharp x)⟩

lemma first_product : openProduct B.sidePlots (m.spacePlots _) B.first := by
  constructor
  · let g : Ico (0:ℝ) B.r → Ioo (-B.r) B.r := fun t =>
      ⟨t.val,(neg_neg_of_pos B.pos).trans_le t.property.1,t.property.2⟩
    have hg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
    have hi : IsEmbedding B.plus := IsEmbedding.id.prodMap hg
    apply pullOpen hi B.full_open (fun x => rfl)
    intro x hx
    exact ⟨(x.1,⟨x.2.val,(B.full_first _).mp hx,x.2.property.2⟩),rfl⟩
  intro z n s f x _
  exact B.full_test _ n s (B.plus ∘ f) x rfl

lemma second_product : openProduct B.sidePlots (m.spacePlots _) B.second := by
  constructor
  · let g : Ico (0:ℝ) B.r → Ioo (-B.r) B.r := fun t =>
      ⟨-t.val,neg_lt_neg t.property.2,(neg_nonpos.mpr t.property.1).trans_lt B.pos⟩
    have hg : IsEmbedding g := by
      apply IsEmbedding.subtypeVal.of_comp_iff.mp
      exact (Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal
    have hi : IsEmbedding B.minus := IsEmbedding.id.prodMap hg
    apply pullOpen hi B.full_open (fun x => rfl)
    intro x hx
    exact ⟨(x.1,⟨-x.2.val,neg_nonneg.mpr ((B.full_block _).mp hx),
      neg_lt.mp x.2.property.1⟩),Prod.ext rfl (Subtype.ext (neg_neg _))⟩
  intro z n s f x hx
  exact (B.minus_test z n s f x hx).trans (B.full_test _ n s (B.minus ∘ f) x rfl)

lemma both_product : openProduct (bandPlots _ _) (m.spacePlots _) B.both := by
  constructor
  · exact pullOpen IsEmbedding.id B.full_open (fun _ => rfl) (fun y _ => ⟨y,rfl⟩)
  exact B.full_test

lemma at_base (x : B.Side) (hx : x.2.val = 0) :
    m.footChart (B.first x) = D.outgoing.map (N.a x.1.val) ∧
      m.restore (B.second x) = HandleData.wall x.1.val := by
  constructor
  · change m.R₁.upper.put (lift (m := m) (x.1.val,x.2.val)) = _
    rw [hx,lift_zero]
    exact (m.block_wall _).2
  apply m.block_inj
  rw [m.block_restore]
  change lift (m := m) (x.1.val,-x.2.val) = _
  rw [hx,neg_zero,lift_zero]

lemma identities (x : B.Side) (t : Ioo (-B.r) B.r) (ht : x.2.val = t.val) :
    I.upper.put (B.full (x.1,t)) = (W.pushed I).old (m.footChart (B.first x)) ∧
      ∀ s : Ioo (-B.r) B.r, s.val = -t.val →
        I.upper.put (B.full (x.1,s)) = (W.pushed I).block (m.restore (B.second x)) := by
  constructor
  · rw [show (x.1,t) = B.plus x from Prod.ext rfl (Subtype.ext ht.symm)]
    exact (W.old_fixed I (B.first x) (B.full_away _)).symm
  intro s hs
  rw [show (x.1,s) = B.minus x from Prod.ext rfl
    (Subtype.ext (hs.trans (congrArg Neg.neg ht.symm)))]
  have he : m.secondPart (m.restore (B.second x)) =
      ⟨_,B.full_sharp (B.minus x)⟩ := Subtype.ext (m.block_restore _)
  exact (W.unchanged I _ (B.full_away (B.minus x))).symm.trans
    (congrArg (W.send I) he.symm)
end Strip

lemma glue (v : Wall (k+1) q)
    (hv : (W.pushed I).old ((D.outgoing.map ∘ N.a) v) ∉ (W.rounding I).zone) :
    signedPatch (W.pushed I) v := by
  have hn : m.block (HandleData.wall v) ∉ W.K := by
    intro h
    apply hv
    rw [((W.pushed I).meet _ (HandleData.wall v)).mpr ⟨v,rfl,rfl⟩]
    exact W.zone I (m.secondPart _) h
  obtain ⟨B,hB⟩ := W.strip_exists v hn
  exact ⟨B.U,B.r,B.opened,hB,B.pos,B.inner,_,_,_,
    plotComp B.both_product I.upperProduct,plotComp B.first_product I.firstProduct,
    plotComp B.second_product m.restore_product,B.at_base,B.identities I⟩

def attachment : Attachment D.W E.W (D.outgoing.map ∘ N.a) where
  toPushout := W.pushed I
  foot := m.framedFoot I
  rounding := W.rounding I
  original x h _ := W.original I x h
  added v h _ := W.added I v h
  glue := W.glue I

def marked (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    MarkedAttachment D E N where
  glue := W.attachment I
  cover := W.cover I hS
  axes := Seam.axes p.r p.w' W.pos W.wide (W.short.trans W.wide)
  graph := W.graph I hS

end Window

theorem installAttachment_conditional : smoothBallsType.{u} → installAttachmentType.{u} := by
  intro balls d k q hk hq A L M C D a N c S hS p m P E I
  obtain ⟨T⟩ := chooseSmooth balls c hS p
  let : SmoothChoice p := T
  obtain ⟨W⟩ := m.window
  exact ⟨W.marked I hS,m.installed_incoming I W.pos W.fits hS⟩

end JointTopology.Cancellation.SignedModel

section
universe manual_level0
theorem _root_.«JointTopology».«Cancellation».«SignedModel».«installAttachment» : _root_.«JointTopology».«Cancellation».«SignedModel».«installAttachmentType».{manual_level0} :=
  @_root_.«JointTopology».«Cancellation».«SignedModel».«installAttachment_conditional».{manual_level0} (@_root_.«JointTopology».«Cancellation».«SignedModel».«smoothBalls».{manual_level0})
end
